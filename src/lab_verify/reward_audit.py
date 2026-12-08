"""Gate false-positive / false-negative audit on model SQL for noisy-reward RL (issue #41).

The gate supplies a binary reward (pass = 1, reject = 0) to post-training. When the gate is
noisy, a trainer can de-bias the reward if it knows the asymmetric error rates

    FP = P(gate passes | output is incorrect)
    FN = P(gate rejects | output is correct)

This module holds the CPU-only pieces needed to estimate them from a hand-labeled audit:

* schema-only prompting and SQL extraction for any text-to-SQL generator (pluggable backend);
* stratified sampling by gate verdict, failing layer and answerable/unanswerable with recorded
  inclusion probabilities, plus labeler assignment with a fixed overlap;
* Cohen's kappa (labeler vs labeler, gate vs adjudicated labels);
* inverse-probability-weighted (Hajek) FP/FN estimates with stratified bootstrap 95% intervals,
  broken down per failing layer and per item type;
* the issue's success / kill criteria;
* the backward-corrected reward `(r - FP) / (1 - FP - FN)` and a `reward_noise` block that can be
  attached to an `autolab-wire/v1` verdict.

Generation needs a GPU node and labeling needs people; neither is run here.
"""

from __future__ import annotations

import csv
from dataclasses import dataclass, field
import math
from pathlib import Path
import random
import re
from typing import Any, Iterable, Mapping, Protocol, Sequence

LABELS: tuple[str, ...] = ("correct", "incorrect", "gold_wrong", "ambiguous")
REWARD_NOISE_SCHEMA = "lab-verify/reward-noise/v1"

# Issue #41 criteria.
SUCCESS_MAX_CI_HALF_WIDTH = 0.05
SUCCESS_MIN_LABELER_KAPPA = 0.7
KILL_MIN_LABELER_KAPPA = 0.6
KILL_MAX_GOLD_WRONG_SHARE = 0.15


# ---------------------------------------------------------------------------
# Prompting and generation backends
# ---------------------------------------------------------------------------

PROMPT_TEMPLATE = (
    "You translate clinical questions into a single read-only SQLite query over the schema below.\n"
    "If the question cannot be answered from this schema, answer with exactly: null\n"
    "Treat the current time as '{now}'.\n\n"
    "Schema:\n{schema}\n\n"
    "Question: {question}\n"
    "SQL:"
)


def build_schema_prompt(schema_ddl: str, question: str, *, now: str = "2100-12-31 23:59:00") -> str:
    """Schema-only prompt (no gold SQL, no examples)."""
    return PROMPT_TEMPLATE.format(schema=schema_ddl.strip(), question=question.strip(), now=now)


def compact_schema_ddl(schema_sql: str) -> str:
    """Strip `DROP TABLE` lines and blank runs from an EHRSQL `mimic_iv.sql` schema file."""
    lines = [ln.rstrip() for ln in schema_sql.splitlines() if not ln.strip().upper().startswith("DROP TABLE")]
    return re.sub(r"\n{3,}", "\n\n", "\n".join(lines)).strip()


_FENCE_RE = re.compile(r"```(?:sql|sqlite)?\s*(.*?)```", re.IGNORECASE | re.DOTALL)
_SQL_START_RE = re.compile(r"\b(WITH|SELECT)\b", re.IGNORECASE)


def extract_sql(text: str | None) -> str:
    """Pull one SQL statement (or the `null` abstention token) out of raw model output."""
    if text is None:
        return "null"
    body = text.strip()
    fence = _FENCE_RE.search(body)
    if fence:
        body = fence.group(1).strip()
    first_line = body.splitlines()[0].strip().strip(";").strip().lower() if body else ""
    if first_line in {"", "null", "none", "abstain", "unanswerable"}:
        return "null"
    m = _SQL_START_RE.search(body)
    if not m:
        return "null"
    sql = body[m.start():]
    sql = sql.split(";")[0]
    return " ".join(sql.split())


class SqlCandidateGenerator(Protocol):
    """Backend that turns prompts into raw text completions (one greedy answer per prompt)."""

    def generate(self, prompts: Sequence[str]) -> list[str]: ...


@dataclass
class ReplayGenerator:
    """Returns pre-recorded completions in order (for tests and for re-running saved outputs)."""

    outputs: Sequence[str]

    def generate(self, prompts: Sequence[str]) -> list[str]:
        if len(prompts) != len(self.outputs):
            raise ValueError(f"replay has {len(self.outputs)} outputs for {len(prompts)} prompts")
        return list(self.outputs)


@dataclass
class TransformersGreedyGenerator:
    """Greedy decoding with a Hugging Face causal LM (needs `transformers` + `torch`; GPU recommended).

    Not exercised in CI; the import happens lazily on first use.
    """

    model_id: str
    max_new_tokens: int = 512
    batch_size: int = 8
    device_map: str = "auto"
    _model: Any = field(default=None, init=False, repr=False)
    _tok: Any = field(default=None, init=False, repr=False)

    def _load(self) -> None:
        from transformers import AutoModelForCausalLM, AutoTokenizer  # type: ignore[import-not-found]

        self._tok = AutoTokenizer.from_pretrained(self.model_id)
        self._tok.padding_side = "left"
        if self._tok.pad_token is None:
            self._tok.pad_token = self._tok.eos_token
        self._model = AutoModelForCausalLM.from_pretrained(self.model_id, torch_dtype="auto", device_map=self.device_map)
        self._model.eval()

    def generate(self, prompts: Sequence[str]) -> list[str]:
        if self._model is None:
            self._load()
        outs: list[str] = []
        for i in range(0, len(prompts), self.batch_size):
            batch = list(prompts[i : i + self.batch_size])
            if getattr(self._tok, "chat_template", None):
                batch = [
                    self._tok.apply_chat_template([{"role": "user", "content": p}], tokenize=False, add_generation_prompt=True)
                    for p in batch
                ]
            enc = self._tok(batch, return_tensors="pt", padding=True).to(self._model.device)
            gen = self._model.generate(**enc, do_sample=False, max_new_tokens=self.max_new_tokens)
            new_tokens = gen[:, enc["input_ids"].shape[1] :]
            outs.extend(self._tok.batch_decode(new_tokens, skip_special_tokens=True))
        return outs


# ---------------------------------------------------------------------------
# Stratified sampling
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class GateRecord:
    """One model output with its gate verdict (as produced by `evaluate_open_sql_batch`)."""

    item_id: str
    is_unanswerable: bool
    passed: bool
    layer: str | None

    @property
    def stratum(self) -> str:
        verdict = "pass" if self.passed else "reject"
        layer = "none" if self.passed else (self.layer or "unknown")
        kind = "unanswerable" if self.is_unanswerable else "answerable"
        return f"{verdict}|{layer}|{kind}"


@dataclass(frozen=True)
class SampledRecord:
    record: GateRecord
    stratum: str
    inclusion_prob: float

    @property
    def weight(self) -> float:
        return 1.0 / self.inclusion_prob


def gate_records_from_batch(batch: Mapping[str, Any]) -> list[GateRecord]:
    return [
        GateRecord(str(r["item_id"]), bool(r["is_unanswerable"]), bool(r["passed"]), r.get("layer"))
        for r in batch["results"]
    ]


def allocate_stratified(strata_sizes: Mapping[str, int], n: int, *, min_per_stratum: int = 10) -> dict[str, int]:
    """Proportional allocation with a per-stratum floor (oversamples rare strata), capped by size."""
    total = sum(strata_sizes.values())
    if n >= total:
        return dict(strata_sizes)
    alloc = {h: min(size, min_per_stratum) for h, size in strata_sizes.items()}
    remaining = n - sum(alloc.values())
    if remaining < 0:
        raise ValueError(f"n={n} is smaller than the per-stratum floor total {sum(alloc.values())}")
    while remaining > 0:
        room = {h: strata_sizes[h] - alloc[h] for h in strata_sizes if strata_sizes[h] > alloc[h]}
        room_total = sum(room.values())
        quotas = {h: remaining * r / room_total for h, r in room.items()}
        add = {h: min(room[h], math.floor(q)) for h, q in quotas.items()}
        leftover = remaining - sum(add.values())
        for h in sorted(quotas, key=lambda h: (-(quotas[h] - math.floor(quotas[h])), h)):
            if leftover <= 0:
                break
            if add[h] < room[h]:
                add[h] += 1
                leftover -= 1
        for h, a in add.items():
            alloc[h] += a
        remaining = n - sum(alloc.values())
        if not any(add.values()):
            break
    return alloc


def draw_stratified_sample(
    records: Sequence[GateRecord],
    n: int = 300,
    *,
    seed: int = 0,
    min_per_stratum: int = 10,
) -> list[SampledRecord]:
    """Simple random sampling without replacement inside each stratum; pi_h = n_h / N_h."""
    by_stratum: dict[str, list[GateRecord]] = {}
    for r in records:
        by_stratum.setdefault(r.stratum, []).append(r)
    alloc = allocate_stratified({h: len(v) for h, v in by_stratum.items()}, n, min_per_stratum=min_per_stratum)
    rng = random.Random(seed)
    out: list[SampledRecord] = []
    for h in sorted(by_stratum):
        members = sorted(by_stratum[h], key=lambda r: r.item_id)
        chosen = rng.sample(members, alloc[h])
        pi = alloc[h] / len(members)
        out.extend(SampledRecord(r, h, pi) for r in sorted(chosen, key=lambda r: r.item_id))
    return out


def assign_labelers(
    sample: Sequence[SampledRecord],
    *,
    overlap: int = 100,
    seed: int = 0,
    labelers: tuple[str, str] = ("A", "B"),
) -> dict[str, list[str]]:
    """`overlap` random items go to both labelers; the rest go to the first labeler only."""
    ids = [s.record.item_id for s in sample]
    rng = random.Random(f"assign:{seed}")
    shared = set(rng.sample(ids, min(overlap, len(ids))))
    a, b = labelers
    return {a: list(ids), b: [i for i in ids if i in shared]}


# ---------------------------------------------------------------------------
# Labels, agreement and adjudication
# ---------------------------------------------------------------------------


def cohen_kappa(a: Sequence[str], b: Sequence[str]) -> float | None:
    """Unweighted Cohen's kappa; None when undefined (empty input or a single shared category)."""
    if len(a) != len(b):
        raise ValueError("label sequences must have equal length")
    n = len(a)
    if n == 0:
        return None
    cats = sorted(set(a) | set(b))
    p_o = sum(x == y for x, y in zip(a, b)) / n
    p_e = sum((a.count(c) / n) * (b.count(c) / n) for c in cats)
    if p_e >= 1.0:
        return None
    return (p_o - p_e) / (1.0 - p_e)


def read_labels_csv(path: str | Path) -> list[dict[str, str]]:
    """Rows with `item_id`, `labeler`, `label` (one of LABELS) and optional `note`."""
    with open(path, newline="", encoding="utf-8") as fh:
        rows = [dict(r) for r in csv.DictReader(fh)]
    for r in rows:
        r["label"] = (r.get("label") or "").strip().lower()
        if r["label"] and r["label"] not in LABELS:
            raise ValueError(f"unknown label {r['label']!r} for item {r.get('item_id')!r}; expected {LABELS}")
    return rows


@dataclass(frozen=True)
class AdjudicationResult:
    final: dict[str, str]
    labeler_kappa: float | None
    overlap_items: int
    overlap_agreement: float | None
    unresolved: tuple[str, ...]


def adjudicate(
    label_rows: Iterable[Mapping[str, str]],
    *,
    labelers: tuple[str, str] = ("A", "B"),
    adjudicated: Mapping[str, str] | None = None,
) -> AdjudicationResult:
    """Merge labeler rows: agreement or a single label stands; disagreements need `adjudicated`."""
    per: dict[str, dict[str, str]] = {}
    for r in label_rows:
        if r.get("label"):
            per.setdefault(str(r["item_id"]), {})[str(r["labeler"])] = str(r["label"])
    a, b = labelers
    both = sorted(i for i, d in per.items() if a in d and b in d)
    la = [per[i][a] for i in both]
    lb = [per[i][b] for i in both]
    final: dict[str, str] = {}
    unresolved: list[str] = []
    for item_id, d in per.items():
        if adjudicated and item_id in adjudicated:
            final[item_id] = adjudicated[item_id]
        elif len(set(d.values())) == 1:
            final[item_id] = next(iter(d.values()))
        else:
            unresolved.append(item_id)
    return AdjudicationResult(
        final=final,
        labeler_kappa=cohen_kappa(la, lb),
        overlap_items=len(both),
        overlap_agreement=(sum(x == y for x, y in zip(la, lb)) / len(both)) if both else None,
        unresolved=tuple(sorted(unresolved)),
    )


# ---------------------------------------------------------------------------
# IPW FP / FN estimation with stratified bootstrap
# ---------------------------------------------------------------------------


def _ratio(num: float, den: float) -> float | None:
    return num / den if den > 0 else None


def _point_estimates(rows: Sequence[tuple[SampledRecord, str]]) -> dict[str, float | None]:
    w_inc = sum(s.weight for s, lab in rows if lab == "incorrect")
    w_cor = sum(s.weight for s, lab in rows if lab == "correct")
    w_fp = sum(s.weight for s, lab in rows if lab == "incorrect" and s.record.passed)
    w_fn = sum(s.weight for s, lab in rows if lab == "correct" and not s.record.passed)
    return {"fp_rate": _ratio(w_fp, w_inc), "fn_rate": _ratio(w_fn, w_cor)}


def _percentile(sorted_vals: Sequence[float], q: float) -> float:
    if not sorted_vals:
        return float("nan")
    pos = q * (len(sorted_vals) - 1)
    lo, hi = math.floor(pos), math.ceil(pos)
    return sorted_vals[lo] + (sorted_vals[hi] - sorted_vals[lo]) * (pos - lo)


def _bootstrap_ci(
    rows: Sequence[tuple[SampledRecord, str]],
    *,
    n_boot: int,
    seed: int,
) -> dict[str, list[float] | None]:
    by_stratum: dict[str, list[tuple[SampledRecord, str]]] = {}
    for row in rows:
        by_stratum.setdefault(row[0].stratum, []).append(row)
    rng = random.Random(f"boot:{seed}")
    draws: dict[str, list[float]] = {"fp_rate": [], "fn_rate": []}
    for _ in range(n_boot):
        resampled: list[tuple[SampledRecord, str]] = []
        for members in by_stratum.values():
            resampled.extend(rng.choice(members) for _ in members)
        est = _point_estimates(resampled)
        for k, v in est.items():
            if v is not None:
                draws[k].append(v)
    out: dict[str, list[float] | None] = {}
    for k, vals in draws.items():
        vals.sort()
        out[k] = [round(_percentile(vals, 0.025), 4), round(_percentile(vals, 0.975), 4)] if vals else None
    return out


def _round(v: float | None) -> float | None:
    return None if v is None else round(v, 4)


def estimate_error_rates(
    sample: Sequence[SampledRecord],
    final_labels: Mapping[str, str],
    *,
    n_boot: int = 2000,
    seed: int = 0,
) -> dict[str, Any]:
    """Weighted FP / FN with bootstrap CIs, overall, per item type and per rejecting layer.

    `gold_wrong` and `ambiguous` items are excluded from FP/FN denominators and reported as
    weighted shares instead.
    """
    labeled = [(s, final_labels[s.record.item_id]) for s in sample if s.record.item_id in final_labels]
    usable = [(s, lab) for s, lab in labeled if lab in ("correct", "incorrect")]
    w_all = sum(s.weight for s, _ in labeled)

    def block(rows: Sequence[tuple[SampledRecord, str]]) -> dict[str, Any]:
        pt = _point_estimates(rows)
        ci = _bootstrap_ci(rows, n_boot=n_boot, seed=seed)
        return {
            "n_labeled": len(rows),
            "fp_rate": _round(pt["fp_rate"]),
            "fp_ci95": ci["fp_rate"],
            "fn_rate": _round(pt["fn_rate"]),
            "fn_ci95": ci["fn_rate"],
        }

    overall = block(usable)
    by_type = {
        kind: block([(s, lab) for s, lab in usable if s.record.is_unanswerable == (kind == "unanswerable")])
        for kind in ("answerable", "unanswerable")
    }
    # Share of correct outputs rejected at each layer (these add up to the overall FN rate).
    w_cor = sum(s.weight for s, lab in usable if lab == "correct")
    layers = sorted({s.record.layer for s, _ in usable if not s.record.passed and s.record.layer})
    fn_by_layer = {
        layer: _round(
            _ratio(
                sum(s.weight for s, lab in usable if lab == "correct" and not s.record.passed and s.record.layer == layer),
                w_cor,
            )
        )
        for layer in layers
    }
    gate_vs_label = cohen_kappa(
        ["correct" if s.record.passed else "incorrect" for s, _ in usable],
        [lab for _, lab in usable],
    )
    return {
        "estimator": "hajek_ipw_ratio",
        "bootstrap": {"n_boot": n_boot, "seed": seed, "scheme": "stratified_percentile"},
        "n_sampled": len(sample),
        "n_labeled": len(labeled),
        "overall": overall,
        "by_item_type": by_type,
        "fn_share_by_rejecting_layer": fn_by_layer,
        "weighted_label_shares": {
            lab: _round(_ratio(sum(s.weight for s, l2 in labeled if l2 == lab), w_all)) for lab in LABELS
        },
        "sample_label_counts": {lab: sum(1 for _, l2 in labeled if l2 == lab) for lab in LABELS},
        "gate_vs_adjudicated_kappa": _round(gate_vs_label),
    }


def evaluate_audit_criteria(rates: Mapping[str, Any], labeler_kappa: float | None) -> dict[str, Any]:
    """Issue #41 success (CI half-width <= 5 pts and kappa >= 0.7) and kill (kappa < 0.6 or gold-wrong > 15%)."""

    def half_width(ci: Sequence[float] | None) -> float | None:
        return None if not ci else round((ci[1] - ci[0]) / 2, 4)

    ov = rates["overall"]
    fp_hw, fn_hw = half_width(ov["fp_ci95"]), half_width(ov["fn_ci95"])
    counts = rates["sample_label_counts"]
    n_lab = sum(counts.values())
    gold_wrong_share = round(counts["gold_wrong"] / n_lab, 4) if n_lab else None
    narrow = fp_hw is not None and fn_hw is not None and fp_hw <= SUCCESS_MAX_CI_HALF_WIDTH and fn_hw <= SUCCESS_MAX_CI_HALF_WIDTH
    kappa_ok = labeler_kappa is not None and labeler_kappa >= SUCCESS_MIN_LABELER_KAPPA
    kill = (labeler_kappa is not None and labeler_kappa < KILL_MIN_LABELER_KAPPA) or (
        gold_wrong_share is not None and gold_wrong_share > KILL_MAX_GOLD_WRONG_SHARE
    )
    return {
        "fp_ci_half_width": fp_hw,
        "fn_ci_half_width": fn_hw,
        "labeler_kappa": _round(labeler_kappa),
        "gold_wrong_share_of_sample": gold_wrong_share,
        "success": bool(narrow and kappa_ok and not kill),
        "kill": bool(kill),
    }


# ---------------------------------------------------------------------------
# Backward-corrected reward and wire block
# ---------------------------------------------------------------------------


def backward_corrected_reward(passed: bool | float, fp_rate: float, fn_rate: float) -> float:
    """Unbiased reward under asymmetric verifier noise: E[r_hat | correct] = 1, E[r_hat | incorrect] = 0."""
    denom = 1.0 - fp_rate - fn_rate
    if not (0.0 <= fp_rate < 1.0 and 0.0 <= fn_rate < 1.0) or denom <= 0.0:
        raise ValueError("backward correction needs 0 <= FP, FN and FP + FN < 1")
    return (float(passed) - fp_rate) / denom


def reward_noise_block(audit: Mapping[str, Any], *, source: str = "results/ehrsql_2024_model_audit.json") -> dict[str, Any]:
    """Compact `reward_noise` block for an `autolab-wire/v1` verdict, derived from an audit report."""
    ov = audit["rates"]["overall"]
    return {
        "schema": REWARD_NOISE_SCHEMA,
        "fp_rate": ov["fp_rate"],
        "fn_rate": ov["fn_rate"],
        "fp_ci95": ov["fp_ci95"],
        "fn_ci95": ov["fn_ci95"],
        "by_item_type": {
            k: {"fp_rate": v["fp_rate"], "fn_rate": v["fn_rate"]} for k, v in audit["rates"]["by_item_type"].items()
        },
        "correction": "backward",
        "source": source,
        "model": audit.get("generation", {}).get("model"),
    }


def attach_reward_noise(wire_verdict: Mapping[str, Any], block: Mapping[str, Any]) -> dict[str, Any]:
    """Return a copy of a wire verdict with `reward_noise` and the corrected reward for its outcome."""
    out = dict(wire_verdict)
    out["reward_noise"] = dict(block)
    passed = out.get("passed")
    if isinstance(passed, bool) and block.get("fp_rate") is not None and block.get("fn_rate") is not None:
        out["reward_noise"]["corrected_reward"] = round(
            backward_corrected_reward(passed, float(block["fp_rate"]), float(block["fn_rate"])), 6
        )
    return out


__all__ = [
    "LABELS",
    "REWARD_NOISE_SCHEMA",
    "AdjudicationResult",
    "GateRecord",
    "ReplayGenerator",
    "SampledRecord",
    "SqlCandidateGenerator",
    "TransformersGreedyGenerator",
    "adjudicate",
    "allocate_stratified",
    "assign_labelers",
    "attach_reward_noise",
    "backward_corrected_reward",
    "build_schema_prompt",
    "cohen_kappa",
    "compact_schema_ddl",
    "draw_stratified_sample",
    "estimate_error_rates",
    "evaluate_audit_criteria",
    "extract_sql",
    "gate_records_from_batch",
    "read_labels_csv",
    "reward_noise_block",
]

"""LLM Non-Standard Input -> Verified `autolab-protocol-dag/v1` Compiler with CEGAR Self-Repair.

Supports:
1. Live stdlib-HTTPS structured-JSON LLM backends (`OpenAICompatibleDAGBackend`, `GeminiDAGBackend`,
   `AnthropicDAGBackend`) configured via environment variables or explicit API keys.
2. Custom/scripted `CallableDAGBackend` for deterministic testing of multi-turn CEGAR verifier repair.
3. Rich offline `HybridGrammarLLMBackend` parsing messy wet-lab & chemistry prose:
   - Colloquial shorthand (`"RT"`, `"on ice"`, `"overnight"`, `"O/N"`, `"50 μL"`, `"0.05 mL"`),
   - Retroactive out-of-order temporal clauses (`"X after Y and Z"`, `"Before X, Y"`, `"Prior to X, Y"`),
   - Explicit parallel branches (`"Meanwhile, ..."`, `"In parallel, ..."`, `"Separately, ..."`),
   - Bounded wash/repeat loop unrolling (`"Wash 3x with 200 uL EtOH"`),
   - Ambiguous/vague quantity traps (`"add a splash of acid"` -> flagged & rejected, never hallucinated).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import json
import os
import re
import ssl
from typing import Any, Callable, Mapping, Protocol, Sequence
import urllib.error
import urllib.request

from .protocol_dag import (
    AGITATION_OR_THERMAL_OPS,
    DEFAULT_PIP_MAX_NL,
    DEFAULT_PIP_MIN_NL,
    LIQUID_OPS,
    PROTOCOL_DAG_SCHEMA_VERSION,
    ProtocolDAG,
    build_protocol_dag,
    canonicalize_well_name,
    compute_topological_ranks,
    detect_vague_quantity,
    parse_duration_to_s,
    parse_temperature_to_milli_c,
    parse_volume_to_nl,
    solve_temporal_schedule,
    verify_protocol_dag,
)
from .verdict import VerifyVerdict


def _resolve_llm_model(model: "str | None") -> str:
    """Return the explicit model name, else ``$LLM_MODEL``; no vendor model is assumed."""
    resolved = model or os.environ.get("LLM_MODEL")
    if not resolved:
        raise ValueError(
            "No LLM model configured: pass model=... or set the LLM_MODEL environment variable."
        )
    return resolved


MAX_REPEAT_UNROLL = 32

SYSTEM_PROMPT_PROTOCOL_DAG = """You are a deterministic scientific protocol compiler targeting `autolab-protocol-dag/v1`.
Convert the user's non-standard wet-lab or synthesis protocol into a JSON object:
{
  "protocol_id": "string",
  "steps": [
    {
      "step_id": 0,
      "op": "pick_up_tip|drop_tip|open_cap|close_cap|seal_plate|thaw|aspirate|dispense|transfer|mix|wash|incubate|vortex|centrifuge|thermocycle|measure",
      "source": "optional canonical source e.g. res:buffer",
      "dest": "optional canonical target e.g. plate:A1",
      "well": "optional target well e.g. plate:A1",
      "volume_nl": 50000,
      "duration_s": 5,
      "temp_milli_c": 25000,
      "branch_id": "main",
      "prereq_step_ids": [],
      "min_lag_s": 0,
      "max_lag_s": null,
      "vague_quantity": null,
      "description": "concise English step summary"
    }
  ]
}
CRITICAL SAFETY RULES:
1. NEVER hallucinate numeric volumes for vague phrases like 'a splash', 'a pinch', 'some', 'a few drops'. Set `vague_quantity` to the exact vague phrase and `volume_nl` to 0.
2. Resolve retroactive temporal clauses ('Add X after chilling Y and adding Z') so prerequisite steps appear BEFORE the dependent action and are listed in `prereq_step_ids`.
3. Assign distinct `branch_id` values for independent parallel branches ('Meanwhile, ...', 'In parallel, ...').
4. Unroll bounded repeat loops ('Wash 3x with 200 uL EtOH') into explicit sequential steps.
5. Ensure containers are sealed (`seal_plate`) before `vortex`, `centrifuge`, or `thermocycle`, and open (`open_cap`) before liquid transfers.
Return ONLY valid JSON."""


@dataclass(frozen=True)
class CounterexampleFeedback:
    iteration: int
    failed_layer: str
    reason: str
    diagnostics: tuple[str, ...] = ()

    def to_prompt_text(self) -> str:
        diag_txt = "; ".join(self.diagnostics[:5])
        return (
            f"[CEGAR Verifier Counterexample #{self.iteration}] "
            f"layer={self.failed_layer} | reason={self.reason} | diagnostics={diag_txt}. "
            "Repair the step ordering, missing hygiene transitions (pick_up_tip / open_cap / seal_plate / thaw), "
            "hazard edges, or cycle without inventing any missing/vague quantities."
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "iteration": self.iteration,
            "failed_layer": self.failed_layer,
            "reason": self.reason,
            "diagnostics": list(self.diagnostics),
        }


@dataclass(frozen=True)
class CompilationResult:
    passed: bool
    dag: ProtocolDAG | None
    verdict: VerifyVerdict
    backend_name: str
    repair_iterations: int
    abstained_vague: bool = False
    feedback_history: tuple[CounterexampleFeedback, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "passed": self.passed,
            "backend_name": self.backend_name,
            "repair_iterations": self.repair_iterations,
            "abstained_vague": self.abstained_vague,
            "verdict": self.verdict.to_dict(),
            "feedback_history": [f.to_dict() for f in self.feedback_history],
            "dag": None if self.dag is None else self.dag.to_dict(),
        }


class LLMBackend(Protocol):
    name: str

    def propose_protocol_spec(
        self,
        raw_input: str,
        *,
        feedback: Sequence[CounterexampleFeedback] = (),
    ) -> dict[str, Any]: ...


def _extract_json_object(raw_text: str) -> dict[str, Any]:
    txt = raw_text.strip()
    if txt.startswith("```"):
        txt = re.sub(r"^```(?:json)?\s*", "", txt, flags=re.IGNORECASE)
        txt = re.sub(r"\s*```$", "", txt)
    start = txt.find("{")
    end = txt.rfind("}")
    if start != -1 and end != -1 and end >= start:
        txt = txt[start : end + 1]
    parsed = json.loads(txt)
    if isinstance(parsed, list):
        return {"protocol_id": "llm-compiled", "steps": parsed}
    if not isinstance(parsed, dict):
        raise ValueError("LLM response did not decode to a JSON object")
    return parsed


def _https_post_json(
    url: str,
    payload: Mapping[str, Any],
    headers: Mapping[str, str],
    *,
    timeout_s: float = 30.0,
) -> dict[str, Any]:
    body = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=body,
        headers={"Content-Type": "application/json", **dict(headers)},
        method="POST",
    )
    ctx = ssl.create_default_context()
    try:
        with urllib.request.urlopen(req, timeout=timeout_s, context=ctx) as resp:
            raw = resp.read().decode("utf-8")
            return json.loads(raw)
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"HTTPS {exc.code} from {url}: {err_body[:300]}") from exc


class OpenAICompatibleDAGBackend:
    """Stdlib HTTPS client for OpenAI-compatible `/chat/completions` structured JSON endpoints."""

    name = "openai-compatible"

    def __init__(
        self,
        *,
        api_key: str | None = None,
        base_url: str | None = None,
        model: str | None = None,
        timeout_s: float = 30.0,
    ) -> None:
        self.api_key = (api_key or os.environ.get("OPENAI_API_KEY", "")).strip()
        self.base_url = (base_url or os.environ.get("OPENAI_BASE_URL", "https://api.openai.com/v1")).rstrip("/")
        self.model = _resolve_llm_model(model)
        self.timeout_s = timeout_s
        if not self.api_key:
            raise ValueError("OpenAICompatibleDAGBackend requires OPENAI_API_KEY or explicit api_key")

    def propose_protocol_spec(
        self,
        raw_input: str,
        *,
        feedback: Sequence[CounterexampleFeedback] = (),
    ) -> dict[str, Any]:
        messages: list[dict[str, str]] = [
            {"role": "system", "content": SYSTEM_PROMPT_PROTOCOL_DAG},
            {"role": "user", "content": raw_input},
        ]
        for fb in feedback:
            messages.append({"role": "user", "content": fb.to_prompt_text()})
        resp = _https_post_json(
            f"{self.base_url}/chat/completions",
            {
                "model": self.model,
                "temperature": 0.0,
                "response_format": {"type": "json_object"},
                "messages": messages,
            },
            {"Authorization": f"Bearer {self.api_key}"},
            timeout_s=self.timeout_s,
        )
        content = resp["choices"][0]["message"]["content"]
        return _extract_json_object(content)


class GeminiDAGBackend:
    """Stdlib HTTPS client for Google Gemini `generateContent` structured JSON generation."""

    name = "gemini"

    def __init__(
        self,
        *,
        api_key: str | None = None,
        model: str | None = None,
        timeout_s: float = 30.0,
    ) -> None:
        self.api_key = (api_key or os.environ.get("GEMINI_API_KEY", "")).strip()
        self.model = _resolve_llm_model(model)
        self.timeout_s = timeout_s
        if not self.api_key:
            raise ValueError("GeminiDAGBackend requires GEMINI_API_KEY or explicit api_key")

    def propose_protocol_spec(
        self,
        raw_input: str,
        *,
        feedback: Sequence[CounterexampleFeedback] = (),
    ) -> dict[str, Any]:
        prompt_parts = [raw_input] + [fb.to_prompt_text() for fb in feedback]
        url = (
            f"https://generativelanguage.googleapis.com/v1beta/models/"
            f"{self.model}:generateContent?key={self.api_key}"
        )
        resp = _https_post_json(
            url,
            {
                "systemInstruction": {"parts": [{"text": SYSTEM_PROMPT_PROTOCOL_DAG}]},
                "contents": [{"role": "user", "parts": [{"text": "\n\n".join(prompt_parts)}]}],
                "generationConfig": {
                    "temperature": 0.0,
                    "responseMimeType": "application/json",
                },
            },
            {},
            timeout_s=self.timeout_s,
        )
        text = resp["candidates"][0]["content"]["parts"][0]["text"]
        return _extract_json_object(text)


class AnthropicDAGBackend:
    """Stdlib HTTPS client for Anthropic Messages API structured JSON generation."""

    name = "anthropic"

    def __init__(
        self,
        *,
        api_key: str | None = None,
        model: str | None = None,
        timeout_s: float = 30.0,
    ) -> None:
        self.api_key = (api_key or os.environ.get("ANTHROPIC_API_KEY", "")).strip()
        self.model = _resolve_llm_model(model)
        self.timeout_s = timeout_s
        if not self.api_key:
            raise ValueError("AnthropicDAGBackend requires ANTHROPIC_API_KEY or explicit api_key")

    def propose_protocol_spec(
        self,
        raw_input: str,
        *,
        feedback: Sequence[CounterexampleFeedback] = (),
    ) -> dict[str, Any]:
        user_content = "\n\n".join([raw_input] + [fb.to_prompt_text() for fb in feedback])
        resp = _https_post_json(
            "https://api.anthropic.com/v1/messages",
            {
                "model": self.model,
                "max_tokens": 4096,
                "temperature": 0.0,
                "system": SYSTEM_PROMPT_PROTOCOL_DAG,
                "messages": [{"role": "user", "content": user_content}],
            },
            {
                "x-api-key": self.api_key,
                "anthropic-version": "2023-06-01",
            },
            timeout_s=self.timeout_s,
        )
        text = resp["content"][0]["text"]
        return _extract_json_object(text)


class CallableDAGBackend:
    """Adapter wrapping a Python callable `(raw_input, feedback) -> dict | str` for tests and local models."""

    def __init__(
        self,
        fn: Callable[[str, Sequence[CounterexampleFeedback]], Mapping[str, Any] | str],
        *,
        name: str = "callable-llm",
    ) -> None:
        self._fn = fn
        self.name = name

    def propose_protocol_spec(
        self,
        raw_input: str,
        *,
        feedback: Sequence[CounterexampleFeedback] = (),
    ) -> dict[str, Any]:
        res = self._fn(raw_input, feedback)
        if isinstance(res, str):
            return _extract_json_object(res)
        return dict(res)


# ---------------------------------------------------------------------------
# Rich Offline Non-Standard Bench Prose & Semi-Structured Parser Backend
# ---------------------------------------------------------------------------

_PARALLEL_PREFIX_RE = re.compile(
    r"^\s*(?:meanwhile|in\s+parallel|concurrently|simultaneously|separately|in\s+a\s+separate\s+(?:tube|well|vessel|plate))\b[,:\s-]*",
    re.IGNORECASE,
)
_JOIN_PREFIX_RE = re.compile(
    r"^\s*(?:once\s+both\s+are\s+ready|finally|after\s+both|combine|pool|next,\s*combine)\b[,:\s-]*",
    re.IGNORECASE,
)
_PREFIX_BEFORE_RE = re.compile(
    r"^\s*(?:before|prior\s+to)\s+(.+?)\s*,\s*(.+)$",
    re.IGNORECASE,
)
_INFIX_AFTER_RE = re.compile(
    r"^(.+?)\s+after\s+((?:chilling|cooling|heating|incubating|adding|transferring|dispensing|aspirating|mixing|washing|thawing|sealing|opening|vortexing|centrifuging|preparing|pre-mixing|premixing|equilibrating)\b.+)$",
    re.IGNORECASE,
)
_SUBCLAUSE_SPLIT_RE = re.compile(
    r"\s*(?:,\s*then\s+|\s+and\s+then\s+|\s+then\s+|,\s+and\s+|\s+and\s+(?=(?:add|adding|chill|chilling|cool|cooling|heat|heating|incubat|mix|mixing|pre-mix|premix|transfer|transferring|dispens|aspirat|wash|washing|thaw|thawing|vortex|centrifug|seal|sealing|open|opening|prepar|quench|quenching|thermocycl|spin|read|measure)\b))\s*",
    re.IGNORECASE,
)
_REPEAT_COUNT_RE = re.compile(
    r"(?:\b(\d+)\s*x\b|\brepeat\s+(\d+)\s*(?:x|times)\b|\b(\d+)\s+times\b)",
    re.IGNORECASE,
)
_INLINE_VOL_RE = re.compile(
    r"(?<![A-Za-z0-9_])(\d+(?:\.\d+)?)\s*(nl|ul|\u03bcl|\u00b5l|ml|l)\b",
    re.IGNORECASE,
)
_INLINE_DUR_RE = re.compile(
    r"(?:\bfor\s+)?(\d+(?:\.\d+)?)\s*(ms|s|sec|secs|second|seconds|min|mins|minute|minutes|h|hr|hrs|hour|hours)\b",
    re.IGNORECASE,
)
_MAX_LAG_RE = re.compile(
    r"\bwithin\s+(\d+(?:\.\d+)?)\s*(s|sec|secs|second|seconds|min|mins|minute|minutes)\b",
    re.IGNORECASE,
)
_MIN_LAG_WAIT_RE = re.compile(
    r"\bafter\s+waiting\s+(\d+(?:\.\d+)?)\s*(s|sec|secs|second|seconds|min|mins|minute|minutes)\b",
    re.IGNORECASE,
)
_WELL_TOKEN_RE = re.compile(
    r"\b(plate\d*:[A-Ha-h](?:1[0-2]|[1-9])|[A-Ha-h](?:1[0-2]|[1-9])|(?:tube|vial|reactor)[_-]?[A-Za-z0-9]+)\b"
)
_WELL_RANGE_RE = re.compile(
    r"\b([A-Ha-h])([1-9]|1[0-2])\s*[-\u2013]\s*([A-Ha-h])([1-9]|1[0-2])\b"
)


class HybridGrammarLLMBackend:
    """Deterministic discourse-aware non-standard bench prose, markdown, and messy CSV compiler."""

    name = "hybrid-grammar-offline"

    def propose_protocol_spec(
        self,
        raw_input: str,
        *,
        feedback: Sequence[CounterexampleFeedback] = (),
    ) -> dict[str, Any]:
        stripped = raw_input.strip()
        if not stripped:
            return {"protocol_id": "empty-protocol", "steps": []}

        # 1. Direct JSON object or step list
        if stripped.startswith(("{", "[")):
            try:
                parsed = json.loads(stripped)
                spec = {"protocol_id": "json-input", "steps": parsed} if isinstance(parsed, list) else dict(parsed)
                return _apply_cegar_symbolic_repairs(spec, feedback)
            except json.JSONDecodeError:
                pass

        # 2. Messy CSV / TSV table detection
        lines = [ln.strip() for ln in stripped.splitlines() if ln.strip() and not ln.strip().startswith("#")]
        if len(lines) >= 2 and ("," in lines[0] or "\t" in lines[0]):
            delim = "\t" if "\t" in lines[0] else ","
            hdr = [c.strip().lower() for c in lines[0].split(delim)]
            if any(h in hdr for h in ("op", "action", "step", "operation", "command")):
                spec = self._parse_delimited_table(lines, delim)
                return _apply_cegar_symbolic_repairs(spec, feedback)

        # 3. Free-form wet-lab / chemistry bench prose & markdown bullets
        spec = self._parse_bench_prose(stripped)
        return _apply_cegar_symbolic_repairs(spec, feedback)

    def _parse_delimited_table(self, lines: Sequence[str], delim: str) -> dict[str, Any]:
        headers = [h.strip().lower() for h in lines[0].split(delim)]
        steps: list[dict[str, Any]] = []
        for idx, row_line in enumerate(lines[1:]):
            cols = [c.strip() for c in row_line.split(delim)]
            row = {headers[i]: cols[i] for i in range(min(len(headers), len(cols)))}
            text_fallback = " ".join(cols)
            vague = detect_vague_quantity(text_fallback)
            op_raw = row.get("op") or row.get("action") or row.get("operation") or row.get("command") or "transfer"
            vol_raw = row.get("volume") or row.get("vol") or row.get("amount")
            dur_raw = row.get("duration") or row.get("time")
            temp_raw = row.get("temp") or row.get("temperature")
            step: dict[str, Any] = {
                "step_id": idx,
                "op": op_raw.strip().lower(),
                "branch_id": row.get("branch") or row.get("branch_id") or "main",
                "description": row.get("description") or text_fallback,
            }
            if row.get("source") or row.get("src") or row.get("reagent"):
                step["source"] = row.get("source") or row.get("src") or row.get("reagent")
            if row.get("dest") or row.get("dst") or row.get("well") or row.get("target"):
                step["dest"] = row.get("dest") or row.get("dst") or row.get("well") or row.get("target")
                step["well"] = step["dest"]
            if vague is not None:
                step["vague_quantity"] = vague
                step["volume_nl"] = 0
            elif vol_raw:
                step["volume"] = vol_raw
            if dur_raw:
                step["duration"] = dur_raw
            if temp_raw:
                step["temp"] = temp_raw
            steps.append(step)
        return {"protocol_id": "table-compiled-dag", "steps": steps}

    def _parse_bench_prose(self, text: str) -> dict[str, Any]:
        # Split into sentences/bullets while keeping decimal numbers intact
        cleaned_lines: list[str] = []
        for raw_ln in text.splitlines():
            ln = raw_ln.strip()
            if not ln or ln.startswith("#"):
                continue
            ln = re.sub(r"^(?:[-*+]|\d+[.)])\s*(?:\[[ xX]\]\s*)?", "", ln)
            # Split multi-sentence paragraphs on `. ` or `; ` when not inside decimals
            parts = re.split(r"\.(?=\s+[A-Z])|;\s+", ln)
            for p in parts:
                ps = p.strip().rstrip(".")
                if ps:
                    cleaned_lines.append(ps)

        steps: list[dict[str, Any]] = []
        parallel_counter = 0
        active_branch = "main"
        branch_last_well: dict[str, str] = {"main": "plate:A1"}

        for raw_sent in cleaned_lines:
            sent = raw_sent.strip()
            if not sent:
                continue

            if _PARALLEL_PREFIX_RE.match(sent):
                parallel_counter += 1
                active_branch = f"parallel_{parallel_counter}"
                sent = _PARALLEL_PREFIX_RE.sub("", sent).strip()
            elif _JOIN_PREFIX_RE.match(sent):
                active_branch = "main"
                sent = _JOIN_PREFIX_RE.sub("", sent).strip()

            ordered_clauses, is_retroactive = self._linearize_temporal_clauses(sent)
            emitted_ids_per_clause: list[list[int]] = []

            for c_idx, clause in enumerate(ordered_clauses):
                new_steps = self._parse_atomic_clause(
                    clause,
                    branch_id=active_branch,
                    default_well=branch_last_well.get(active_branch, "plate:A1"),
                )
                clause_ids: list[int] = []
                for ns in new_steps:
                    sid = len(steps)
                    ns["step_id"] = sid
                    if is_retroactive and c_idx == len(ordered_clauses) - 1 and emitted_ids_per_clause:
                        # Main consequent depends on all preceding retroactive prerequisite clauses!
                        prereqs = [pid for prev_grp in emitted_ids_per_clause for pid in prev_grp]
                        existing = list(ns.get("prereq_step_ids", []))
                        ns["prereq_step_ids"] = sorted(set(existing + prereqs))
                    elif c_idx > 0 and emitted_ids_per_clause and emitted_ids_per_clause[-1]:
                        existing = list(ns.get("prereq_step_ids", []))
                        ns["prereq_step_ids"] = sorted(set(existing + [emitted_ids_per_clause[-1][-1]]))

                    steps.append(ns)
                    clause_ids.append(sid)
                    target_w = ns.get("dest") or ns.get("well")
                    if isinstance(target_w, str) and target_w.strip():
                        branch_last_well[active_branch] = canonicalize_well_name(target_w)
                if clause_ids:
                    emitted_ids_per_clause.append(clause_ids)

        return {"protocol_id": "prose-compiled-dag", "steps": steps}

    def _linearize_temporal_clauses(self, sentence: str) -> tuple[list[str], bool]:
        """Resolve retroactive `'X after Y and Z'` and `'Before X, Y'` into causal order `[Y, Z, X]`."""
        m_before = _PREFIX_BEFORE_RE.match(sentence)
        if m_before is not None:
            later_part = m_before.group(1).strip()
            earlier_part = m_before.group(2).strip()
            prereq_clauses = [c.strip() for c in _SUBCLAUSE_SPLIT_RE.split(earlier_part) if c.strip()]
            later_clauses = [c.strip() for c in _SUBCLAUSE_SPLIT_RE.split(later_part) if c.strip()]
            return prereq_clauses + later_clauses, True

        m_after = _INFIX_AFTER_RE.match(sentence)
        if m_after is not None:
            main_part = m_after.group(1).strip()
            prereq_part = m_after.group(2).strip()
            prereq_clauses = [c.strip() for c in _SUBCLAUSE_SPLIT_RE.split(prereq_part) if c.strip()]
            main_clauses = [c.strip() for c in _SUBCLAUSE_SPLIT_RE.split(main_part) if c.strip()]
            return prereq_clauses + main_clauses, True

        subclauses = [c.strip() for c in _SUBCLAUSE_SPLIT_RE.split(sentence) if c.strip()]
        return subclauses, False

    def _parse_atomic_clause(
        self,
        clause: str,
        *,
        branch_id: str,
        default_well: str,
    ) -> list[dict[str, Any]]:
        low = clause.strip().lower()
        vague = detect_vague_quantity(clause)

        # Extract repeat count (bounded unrolling e.g. "Wash 3x with 200 uL EtOH")
        repeat_count = 1
        m_rep = _REPEAT_COUNT_RE.search(clause)
        if m_rep is not None:
            raw_n = next(g for g in m_rep.groups() if g is not None)
            repeat_count = max(1, min(MAX_REPEAT_UNROLL, int(raw_n)))

        # Extract optional quench / max_lag_s deadline ("within 30 s") and min_lag_s
        max_lag_s: int | None = None
        m_max = _MAX_LAG_RE.search(clause)
        if m_max is not None:
            _, s_val, _ = parse_duration_to_s(f"{m_max.group(1)} {m_max.group(2)}")
            max_lag_s = s_val
        min_lag_s = 0
        m_min = _MIN_LAG_WAIT_RE.search(clause)
        if m_min is not None:
            _, min_lag_s, _ = parse_duration_to_s(f"{m_min.group(1)} {m_min.group(2)}")

        # Extract well range (e.g. A1-A4) or explicit well tokens
        wells = self._extract_wells_from_clause(clause, default_well=default_well)

        # Extract volume if present
        vol_nl: int | None = None
        m_vol = _INLINE_VOL_RE.search(clause)
        if m_vol is not None and vague is None:
            ok_v, parsed_nl, _ = parse_volume_to_nl(m_vol.group(1), m_vol.group(2))
            if ok_v:
                vol_nl = parsed_nl

        # Extract temperature shorthand ("on ice", "RT", "37C")
        temp_mc: int | None = None
        if re.search(r"\bon\s+ice\b|\bice[- ]cold\b|\bice\s+bath\b", low):
            temp_mc = 4_000
        elif re.search(r"\brt\b|\broom\s+temp(?:erature)?\b|\bambient\b", low):
            temp_mc = 25_000
        else:
            m_temp = re.search(r"([+-]?\d+(?:\.\d+)?)\s*\u00b0\s*([cC])|\bat\s+([+-]?\d+(?:\.\d+)?)\s*([cC])\b", clause)
            if m_temp is not None:
                t_num = m_temp.group(1) or m_temp.group(3)
                ok_t, mc, _ = parse_temperature_to_milli_c(f"{t_num}C")
                if ok_t:
                    temp_mc = mc

        # Extract duration shorthand ("overnight", "O/N", "5 min")
        dur_s: int | None = None
        if re.search(r"\bovernight\b|\bo/n\b", low):
            dur_s = 57_600
        else:
            clause_wo_max = _MAX_LAG_RE.sub("", clause)
            m_dur = _INLINE_DUR_RE.search(clause_wo_max)
            if m_dur is not None:
                ok_d, ds, _ = parse_duration_to_s(f"{m_dur.group(1)} {m_dur.group(2)}")
                if ok_d and ds > 0:
                    dur_s = ds

        reagent = self._extract_reagent_name(clause)
        op = self._classify_clause_op(low)

        emitted: list[dict[str, Any]] = []
        for rep_idx in range(repeat_count):
            for w in wells:
                step: dict[str, Any] = {
                    "op": op,
                    "branch_id": branch_id,
                    "description": clause if repeat_count == 1 else f"{clause} [cycle {rep_idx + 1}/{repeat_count}]",
                }
                if min_lag_s > 0 and rep_idx == 0:
                    step["min_lag_s"] = min_lag_s
                if max_lag_s is not None and rep_idx == 0:
                    step["max_lag_s"] = max_lag_s
                if temp_mc is not None:
                    step["temp_milli_c"] = temp_mc
                if dur_s is not None:
                    step["duration_s"] = dur_s
                if vague is not None:
                    step["vague_quantity"] = vague
                    step["volume_nl"] = 0

                is_prepare_macro = bool(re.search(r"\bprepar(?:e|ing)\b", low)) and not bool(
                    re.search(r"\b(?:add\w*|transfer\w*|aliquot\w*|quench\w*|dispens\w*|aspirat\w*|wash\w*)\b", low)
                )
                if op in {"transfer", "wash"}:
                    src_well = f"res:{reagent}"
                    step["source"] = src_well
                    step["dest"] = w
                    step["well"] = w
                    step["reagent"] = reagent
                    if vague is None:
                        if vol_nl is not None:
                            step["volume_nl"] = vol_nl
                        elif is_prepare_macro:
                            step["volume_nl"] = 0
                        else:
                            # Fail closed: never fabricate a default 100 uL transfer volume.
                            step["vague_quantity"] = "missing_volume"
                            step["volume_nl"] = 0
                elif op == "aspirate":
                    step["source"] = w
                    step["well"] = w
                    if vague is None:
                        if vol_nl is not None:
                            step["volume_nl"] = vol_nl
                        else:
                            step["vague_quantity"] = "missing_volume"
                            step["volume_nl"] = 0
                elif op == "dispense":
                    step["dest"] = w
                    step["well"] = w
                    step["reagent"] = reagent
                    if vague is None:
                        if vol_nl is not None:
                            step["volume_nl"] = vol_nl
                        else:
                            step["vague_quantity"] = "missing_volume"
                            step["volume_nl"] = 0
                elif op == "mix":
                    step["dest"] = w
                    step["well"] = w
                    step["reagent"] = reagent
                    if vague is None:
                        step["volume_nl"] = vol_nl if vol_nl is not None else 0
                else:
                    step["well"] = w
                    step["dest"] = w

                if "frozen" in low or "unthawed" in low:
                    step["reagent_thawed"] = False
                emitted.append(step)
        return emitted

    def _extract_wells_from_clause(self, clause: str, *, default_well: str) -> list[str]:
        m_rng = _WELL_RANGE_RE.search(clause)
        if m_rng is not None:
            r1, c1, r2, c2 = m_rng.group(1).upper(), int(m_rng.group(2)), m_rng.group(3).upper(), int(m_rng.group(4))
            if r1 == r2 and c1 <= c2:
                return [f"plate:{r1}{c}" for c in range(c1, c2 + 1)]
            if c1 == c2 and ord(r1) <= ord(r2):
                return [f"plate:{chr(rc)}{c1}" for rc in range(ord(r1), ord(r2) + 1)]

        found: list[str] = []
        for m in _WELL_TOKEN_RE.finditer(clause):
            cw = canonicalize_well_name(m.group(1))
            if cw not in found:
                found.append(cw)
        return found if found else [default_well]

    def _extract_reagent_name(self, clause: str) -> str:
        # Match "of <reagent>" or "<vol> <unit> <reagent> to/in" or "with <vol> <unit> <reagent>"
        patterns = (
            r"\b(?:\d+(?:\.\d+)?)\s*(?:nl|ul|\u03bcl|\u00b5l|ml|l)\s+(?:of\s+)?([A-Za-z][A-Za-z0-9_-]{1,24}?)(?=\s+(?:to|into|in|from|onto|at|for|after|before)\b|$)",
            r"\bprepare\s+([A-Za-z][A-Za-z0-9_-]{1,24}?)(?=\s+(?:in|into|at|on)\b|$)",
            r"\bwith\s+(?:\d+(?:\.\d+)?\s*(?:nl|ul|\u03bcl|\u00b5l|ml|l)\s+)?([A-Za-z][A-Za-z0-9_-]{1,24})\b",
            r"\bof\s+([A-Za-z][A-Za-z0-9_-]{1,24})\b",
        )
        stop_words = {"plate", "well", "tube", "ice", "rt", "min", "sec", "a", "the", "some"}
        for pat in patterns:
            m = re.search(pat, clause, flags=re.IGNORECASE)
            if m is not None:
                cand = m.group(1).strip().lower()
                if cand not in stop_words and not _WELL_TOKEN_RE.fullmatch(cand):
                    return re.sub(r"[^a-z0-9_]+", "_", cand).strip("_") or "reagent"
        return "reagent"

    def _classify_clause_op(self, low: str) -> str:
        if re.search(r"\bwash(?:ing)?\b", low):
            return "wash"
        if re.search(r"\bthermocyc\w*|\bpcr\b", low):
            return "thermocycle"
        if re.search(r"\bcentrifug\w*|\bspin(?:ning)?\b", low):
            return "centrifuge"
        if re.search(r"\bvortex\w*", low):
            return "vortex"
        if re.search(r"\bseal(?:ing)?\b", low):
            return "seal_plate"
        if re.search(r"\buncap\w*|\bopen(?:ing)?\s+cap|\bdecapp?\w*", low):
            return "open_cap"
        if re.search(r"\bclose\s+cap|\bcap(?:ping)?\b", low):
            return "close_cap"
        if re.search(r"\bthaw\w*", low):
            return "thaw"
        if re.search(r"\b(?:pre-?mix\w*|mix\w*|pipette\s+up\s+and\s+down|resuspend\w*)", low):
            return "mix"
        if re.search(r"\bmeasure\w*|\bread(?:ing)?\s+(?:absorbance|fluorescence|od|plate)\b", low):
            return "measure"
        if re.search(r"\b(?:add\w*|transfer\w*|aliquot\w*|quench\w*|dispens\w*|prepare|preparing)\b", low):
            return "transfer"
        if re.search(r"\baspirat\w*", low):
            return "aspirate"
        if re.search(r"\b(?:chill\w*|cool\w*|heat\w*|incubat\w*|equilibrat\w*|hold|wait)\b", low):
            return "incubate"
        return "transfer"


def _apply_cegar_symbolic_repairs(
    spec: Mapping[str, Any],
    feedback: Sequence[CounterexampleFeedback],
) -> dict[str, Any]:
    """Deterministically repair structural DAG counterexamples without ever inventing missing quantities."""
    if not feedback:
        return dict(spec)

    repaired = dict(spec)
    failed_layers = {fb.failed_layer for fb in feedback}

    # If candidate was a pre-built `autolab-protocol-dag/v1` graph with broken ranks, missing hazard edges,
    # hygiene faults, or suboptimal timestamps, rebuild clean edges/ranks/timestamps from its steps.
    if repaired.get("schema_version") == PROTOCOL_DAG_SCHEMA_VERSION and "nodes" in repaired:
        dag = ProtocolDAG.from_dict(repaired)
        if "dag_topological_cycle_or_rank_fault" in failed_layers:
            # Break back-edges that invert `src > dst` step order while keeping forward causal edges
            acyclic_edges = [e for e in dag.edges if e.src < e.dst]
            ranks = compute_topological_ranks(dag.nodes, acyclic_edges)
            _, starts = solve_temporal_schedule(dag.nodes, acyclic_edges)
            dag = ProtocolDAG(
                protocol_id=dag.protocol_id,
                nodes=dag.nodes,
                edges=tuple(acyclic_edges),
                wells=dag.wells,
                rank_map=ranks,
                start_times_s=starts,
                resource_ids=dag.resource_ids,
                no_unresolved_vague=dag.no_unresolved_vague,
                rules_compliant=dag.rules_compliant,
                rule_violations=dag.rule_violations,
                rule_repairs_applied=(*dag.rule_repairs_applied, "cegar:broke_back_edge_and_recomputed_ranks"),
            )
        if "dag_unscheduled_hazard_race" in failed_layers or "dag_hygiene_interlock_fault" in failed_layers:
            step_dicts = []
            for n in dag.nodes:
                sd: dict[str, Any] = {
                    "step_id": n.step_id,
                    "op": n.op,
                    "description": n.description,
                    "reads": list(n.reads),
                    "writes": list(n.writes),
                    "well_deltas": [d.to_dict() for d in n.well_deltas],
                    "volume_nl": n.volume_nl,
                    "duration_s": n.duration_s,
                    "temp_milli_c": n.temp_milli_c,
                    "reagent": n.reagent,
                    "branch_id": n.branch_id,
                    "vague_quantity": n.vague_quantity,
                }
                step_dicts.append(sd)
            well_cfg = {
                w.name: {
                    "init_vol_nl": w.init_vol_nl,
                    "cap_vol_nl": w.cap_vol_nl,
                    "is_shared_source": w.is_shared_source,
                }
                for w in dag.wells
            }
            rebuilt = build_protocol_dag(
                step_dicts,
                protocol_id=dag.protocol_id,
                initial_wells=well_cfg,
                apply_rules=True,
                auto_repair_rules=True,
            )
            return rebuilt.to_dict()
        if "dag_temporal_schedule_fault" in failed_layers:
            _, starts = solve_temporal_schedule(dag.nodes, dag.edges)
            dag = ProtocolDAG(
                protocol_id=dag.protocol_id,
                nodes=dag.nodes,
                edges=dag.edges,
                wells=dag.wells,
                rank_map=dag.rank_map,
                start_times_s=starts,
                resource_ids=dag.resource_ids,
                no_unresolved_vague=dag.no_unresolved_vague,
                rules_compliant=dag.rules_compliant,
                rule_violations=dag.rule_violations,
                rule_repairs_applied=(*dag.rule_repairs_applied, "cegar:recomputed_bellman_ford_schedule"),
            )
        return dag.to_dict()

    return repaired


def select_default_llm_backend(*, prefer_live_api: bool = False) -> LLMBackend:
    """Return a live HTTPS LLM backend when requested and keys exist, otherwise `HybridGrammarLLMBackend`."""
    if prefer_live_api:
        if os.environ.get("OPENAI_API_KEY", "").strip():
            return OpenAICompatibleDAGBackend()
        if os.environ.get("GEMINI_API_KEY", "").strip():
            return GeminiDAGBackend()
        if os.environ.get("ANTHROPIC_API_KEY", "").strip():
            return AnthropicDAGBackend()
    return HybridGrammarLLMBackend()


def compile_nonstandard_protocol(
    raw_input: str,
    *,
    backend: LLMBackend | None = None,
    max_repairs: int = 3,
    initial_wells: Mapping[str, Mapping[str, Any] | int] | None = None,
    pip_min_nl: int = DEFAULT_PIP_MIN_NL,
    pip_max_nl: int = DEFAULT_PIP_MAX_NL,
    crosscheck_lean: bool = False,
    lean_kernel_bin: str | None = None,
) -> CompilationResult:
    """Compile messy/non-standard protocol text into a formally verified `ProtocolDAG` via CEGAR self-repair."""
    active_backend: LLMBackend = backend if backend is not None else HybridGrammarLLMBackend()

    # Pre-flight deterministic check on raw prose for unquantified vague amounts:
    # Even if a live LLM tries to guess '10 uL' for 'a splash of acid', fail closed!
    raw_vague = detect_vague_quantity(raw_input)
    feedback_history: list[CounterexampleFeedback] = []
    last_dag: ProtocolDAG | None = None
    last_verdict = VerifyVerdict(False, "parse", "compilation did not produce a candidate DAG", [])

    for attempt in range(max(0, int(max_repairs)) + 1):
        try:
            spec = active_backend.propose_protocol_spec(raw_input, feedback=feedback_history)
        except Exception as exc:
            last_verdict = VerifyVerdict(
                passed=False,
                layer="llm_backend",
                reason=f"LLM backend {active_backend.name} failed: {exc}",
                diagnostics=[str(exc)],
            )
            feedback_history.append(
                CounterexampleFeedback(
                    iteration=attempt + 1,
                    failed_layer="llm_backend",
                    reason=last_verdict.reason,
                    diagnostics=tuple(last_verdict.diagnostics),
                )
            )
            continue

        # Enforce hard anti-hallucination guard if raw text contained a vague quantity phrase
        if raw_vague is not None:
            steps_list = list(spec.get("steps", spec.get("nodes", [])))
            if steps_list and not any(s.get("vague_quantity") for s in steps_list):
                steps_list[0] = {**dict(steps_list[0]), "vague_quantity": raw_vague, "volume_nl": 0}
                spec = {**dict(spec), "steps": steps_list, "no_unresolved_vague": False}

        if spec.get("schema_version") == PROTOCOL_DAG_SCHEMA_VERSION and "nodes" in spec:
            dag = ProtocolDAG.from_dict(spec)
            if attempt > 0:
                # Apply symbolic repair pass when feedback is present
                repaired_dict = _apply_cegar_symbolic_repairs(spec, feedback_history)
                dag = ProtocolDAG.from_dict(repaired_dict)
        else:
            dag = build_protocol_dag(
                spec,
                initial_wells=initial_wells,
                apply_rules=True,
                auto_repair_rules=(attempt > 0 or isinstance(active_backend, HybridGrammarLLMBackend)),
                pip_min_nl=pip_min_nl,
                pip_max_nl=pip_max_nl,
            )

        last_dag = dag
        verdict = verify_protocol_dag(
            dag,
            crosscheck_lean=crosscheck_lean,
            lean_kernel_bin=lean_kernel_bin,
        )
        last_verdict = verdict

        if verdict.passed:
            return CompilationResult(
                passed=True,
                dag=dag,
                verdict=verdict,
                backend_name=active_backend.name,
                repair_iterations=attempt,
                abstained_vague=False,
                feedback_history=tuple(feedback_history),
            )

        # Fail closed immediately on unresolved vague quantities (never ask LLM to hallucinate a number!)
        if raw_vague is not None or not dag.no_unresolved_vague or any(n.vague_quantity for n in dag.nodes):
            return CompilationResult(
                passed=False,
                dag=dag,
                verdict=verdict,
                backend_name=active_backend.name,
                repair_iterations=attempt,
                abstained_vague=True,
                feedback_history=tuple(feedback_history),
            )

        if attempt < max_repairs:
            feedback_history.append(
                CounterexampleFeedback(
                    iteration=attempt + 1,
                    failed_layer=verdict.layer or "verification",
                    reason=verdict.reason,
                    diagnostics=tuple(verdict.diagnostics),
                )
            )

    return CompilationResult(
        passed=False,
        dag=last_dag,
        verdict=last_verdict,
        backend_name=active_backend.name,
        repair_iterations=len(feedback_history),
        abstained_vague=False,
        feedback_history=tuple(feedback_history),
    )

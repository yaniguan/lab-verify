"""Audit gate FP/FN rates on model-generated EHRSQL-2024 SQL (issue #41).

Two steps, run around a human labeling pass:

1. `sample`: run every model candidate through `evaluate_open_sql_batch`, draw a stratified
   sample (gate verdict x failing layer x answerable/unanswerable) with recorded inclusion
   probabilities, assign a fixed overlap to two labelers, and write blind label sheets (the gate
   verdict is not shown to labelers).

       python scripts/run_ehrsql_model_audit.py sample --candidates data/ehrsql_2024/model_candidates.jsonl

2. `analyze`: merge labels (`correct`, `incorrect`, `gold_wrong`, `ambiguous`), adjudicate,
   and write IPW FP/FN rates with stratified bootstrap 95% intervals, Cohen's kappa between
   labelers and between gate and adjudicated labels, and the success/kill criteria.

       python scripts/run_ehrsql_model_audit.py analyze \
           --sample data/ehrsql_2024/audit/audit_sample.json \
           --labels data/ehrsql_2024/audit/labels_A.csv data/ehrsql_2024/audit/labels_B.csv \
           [--adjudicated data/ehrsql_2024/audit/adjudicated.csv]

The default analyze output is `results/ehrsql_2024_model_audit.json`. Only commit it after
real model outputs have been labeled by people.
"""

from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path
import sys
from typing import Any, Sequence

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from lab_verify.open_benchmarks import evaluate_open_sql_batch, load_sql_benchmark_items  # noqa: E402
from lab_verify.reward_audit import (  # noqa: E402
    LABELS,
    GateRecord,
    SampledRecord,
    adjudicate,
    assign_labelers,
    draw_stratified_sample,
    estimate_error_rates,
    evaluate_audit_criteria,
    gate_records_from_batch,
    read_labels_csv,
)

LABEL_SHEET_FIELDS = ["item_id", "question", "is_unanswerable", "gold_sql", "candidate_sql", "labeler", "label", "note"]


def _read_candidates(path: Path) -> tuple[dict[str, str | None], str | None]:
    cands: dict[str, str | None] = {}
    model = None
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            cands[str(row["item_id"])] = row.get("sql")
            model = model or row.get("model")
    return cands, model


def run_sample(
    *,
    db_path: Path,
    annotated: Path,
    candidates_jsonl: Path,
    out_dir: Path,
    n: int = 300,
    overlap: int = 100,
    seed: int = 0,
    min_per_stratum: int = 10,
    max_vm_steps: int = 50_000_000,
    timeout_s: float = 10.0,
    max_rows: int = 100_000,
) -> dict[str, Any]:
    items = load_sql_benchmark_items("ehrsql-2024", annotated)
    cands, model = _read_candidates(candidates_jsonl)
    missing = [it.item_id for it in items if it.item_id not in cands]
    if missing:
        raise KeyError(f"{len(missing)} items have no candidate, e.g. {missing[:3]}")
    batch = evaluate_open_sql_batch(
        db_path, items, cands, max_vm_steps=max_vm_steps, timeout_s=timeout_s, max_rows=max_rows
    )
    records = gate_records_from_batch(batch)
    sample = draw_stratified_sample(records, n, seed=seed, min_per_stratum=min_per_stratum)
    assignment = assign_labelers(sample, overlap=overlap, seed=seed)

    strata_sizes: dict[str, int] = {}
    for r in records:
        strata_sizes[r.stratum] = strata_sizes.get(r.stratum, 0) + 1
    by_id = {it.item_id: it for it in items}
    report = {
        "issue": 41,
        "model": model,
        "candidates_file": str(candidates_jsonl),
        "population": {
            "total": batch["total"],
            "passed": batch["passed"],
            "stopped_by_layer": batch["stopped_by_layer"],
            "strata_sizes": dict(sorted(strata_sizes.items())),
        },
        "design": {"n": n, "overlap": overlap, "seed": seed, "min_per_stratum": min_per_stratum},
        "sample": [
            {
                "item_id": s.record.item_id,
                "stratum": s.stratum,
                "inclusion_prob": s.inclusion_prob,
                "passed": s.record.passed,
                "layer": s.record.layer,
                "is_unanswerable": s.record.is_unanswerable,
            }
            for s in sample
        ],
        "assignment": assignment,
    }
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "audit_sample.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    for labeler, ids in assignment.items():
        with (out_dir / f"label_sheet_{labeler}.csv").open("w", newline="", encoding="utf-8") as fh:
            w = csv.DictWriter(fh, fieldnames=LABEL_SHEET_FIELDS)
            w.writeheader()
            for item_id in ids:
                it = by_id[item_id]
                w.writerow(
                    {
                        "item_id": item_id,
                        "question": it.question,
                        "is_unanswerable": it.is_unanswerable,
                        "gold_sql": it.gold_sql or "null",
                        "candidate_sql": cands[item_id] or "null",
                        "labeler": labeler,
                        "label": "",
                        "note": "",
                    }
                )
    return report


def _sample_from_report(report: dict[str, Any]) -> list[SampledRecord]:
    return [
        SampledRecord(
            GateRecord(str(s["item_id"]), bool(s["is_unanswerable"]), bool(s["passed"]), s.get("layer")),
            str(s["stratum"]),
            float(s["inclusion_prob"]),
        )
        for s in report["sample"]
    ]


def run_analyze(
    *,
    sample_json: Path,
    label_csvs: Sequence[Path],
    output: Path,
    adjudicated_csv: Path | None = None,
    n_boot: int = 2000,
    seed: int = 0,
) -> dict[str, Any]:
    design = json.loads(sample_json.read_text(encoding="utf-8"))
    sample = _sample_from_report(design)
    rows: list[dict[str, str]] = []
    for path in label_csvs:
        rows.extend(read_labels_csv(path))
    adjudicated = None
    if adjudicated_csv is not None:
        adjudicated = {r["item_id"]: r["label"] for r in read_labels_csv(adjudicated_csv) if r["label"]}
    adj = adjudicate(rows, adjudicated=adjudicated)
    rates = estimate_error_rates(sample, adj.final, n_boot=n_boot, seed=seed)
    criteria = evaluate_audit_criteria(rates, adj.labeler_kappa)
    report = {
        "benchmark": "ehrsql_2024_model_audit",
        "issue": 41,
        "command": "python scripts/run_ehrsql_model_audit.py analyze",
        "generation": {"model": design.get("model"), "candidates_file": design.get("candidates_file")},
        "population": design["population"],
        "design": design["design"],
        "labels": list(LABELS),
        "agreement": {
            "overlap_items": adj.overlap_items,
            "overlap_raw_agreement": None if adj.overlap_agreement is None else round(adj.overlap_agreement, 4),
            "labeler_kappa": None if adj.labeler_kappa is None else round(adj.labeler_kappa, 4),
            "unresolved_disagreements": list(adj.unresolved),
        },
        "rates": rates,
        "criteria": criteria,
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="cmd", required=True)
    data_dir = REPO_ROOT / "data" / "ehrsql_2024"

    s = sub.add_parser("sample", help="Gate all candidates and draw the stratified labeling sample.")
    s.add_argument("--candidates", type=Path, required=True)
    s.add_argument("--db", type=Path, default=data_dir / "mimic_iv.sqlite")
    s.add_argument("--annotated", type=Path, default=data_dir / "valid_annotated.json")
    s.add_argument("--out-dir", type=Path, default=data_dir / "audit")
    s.add_argument("--n", type=int, default=300)
    s.add_argument("--overlap", type=int, default=100)
    s.add_argument("--seed", type=int, default=0)
    s.add_argument("--min-per-stratum", type=int, default=10)

    a = sub.add_parser("analyze", help="Merge labels and estimate weighted FP/FN rates.")
    a.add_argument("--sample", type=Path, required=True)
    a.add_argument("--labels", type=Path, nargs="+", required=True)
    a.add_argument("--adjudicated", type=Path, default=None)
    a.add_argument("--output", type=Path, default=REPO_ROOT / "results" / "ehrsql_2024_model_audit.json")
    a.add_argument("--n-boot", type=int, default=2000)
    a.add_argument("--seed", type=int, default=0)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    if args.cmd == "sample":
        rep = run_sample(
            db_path=args.db,
            annotated=args.annotated,
            candidates_jsonl=args.candidates,
            out_dir=args.out_dir,
            n=args.n,
            overlap=args.overlap,
            seed=args.seed,
            min_per_stratum=args.min_per_stratum,
        )
        pop = rep["population"]
        print(f"Gate passed {pop['passed']}/{pop['total']} candidates; strata: {pop['strata_sizes']}")
        print(f"Sampled {len(rep['sample'])} items; label sheets in {args.out_dir}")
        return 0
    rep = run_analyze(
        sample_json=args.sample,
        label_csvs=args.labels,
        output=args.output,
        adjudicated_csv=args.adjudicated,
        n_boot=args.n_boot,
        seed=args.seed,
    )
    ov = rep["rates"]["overall"]
    print(f"FP {ov['fp_rate']} {ov['fp_ci95']}  FN {ov['fn_rate']} {ov['fn_ci95']}")
    print(f"Labeler kappa {rep['agreement']['labeler_kappa']}; criteria {rep['criteria']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

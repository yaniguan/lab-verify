"""Measure EHRSQL-2024 false accepts with FK-preserving distinguishing subsets (issue #40).

Requires the gitignored MIMIC-IV Demo v2.2 SQLite build and `valid_annotated.json` produced by
`python scripts/run_ehrsql_real.py` (this script never downloads anything).

Steps:
1. Snapshot `data/ehrsql_2024/mimic_iv.sqlite` and build 5 seeded FK-preserving ~5% subsets
   (plain, NULL, tie, date-boundary, all three) used as gate `counterexample_cons`.
2. Build an independent oracle pool of 20 subsets (disjoint seeds, same perturbation mixes).
3. Apply the 19 bug operators in `lab_verify.distinguishing_db` to all 931 answerable gold queries,
   keep mutants the oracle (full DB + pool) tells apart from gold, and report the false-accept
   rate of (a) the single full DB and (b) the full DB plus the 5 gate subsets.
4. Re-check gold-vs-gold (must stay 931/931) and runtime, and write
   `results/ehrsql_2024_distinguishing_db.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sqlite3
import sys
import time
from typing import Any, Sequence

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from lab_verify.distinguishing_db import (  # noqa: E402
    BUG_OPERATORS,
    DEFAULT_GATE_SUBSET_SPECS,
    build_counterexample_subsets,
    check_fk_consistency,
    evaluate_criteria,
    oracle_pool_specs,
    run_false_accept_experiment,
    snapshot_sqlite,
    uses_date_functions,
)
from lab_verify.open_benchmarks import load_sql_benchmark_items, verify_open_sql_item  # noqa: E402
from lab_verify.sql_gate import open_readonly_db  # noqa: E402

REFERENCE_RUNTIME_S = 14.631  # results/ehrsql_2024_real.json (full run incl. BIRD audit)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_distinguishing_db_benchmark(
    *,
    data_dir: Path,
    output_json: Path,
    fraction: float = 0.05,
    oracle_pool_size: int = 20,
    limit_items: int | None = None,
    max_vm_steps: int = 50_000_000,
    timeout_s: float = 10.0,
    max_rows: int = 100_000,
) -> dict[str, Any]:
    t_start = time.perf_counter()
    sqlite_path = data_dir / "mimic_iv.sqlite"
    annotated = data_dir / "valid_annotated.json"
    if not sqlite_path.exists() or not annotated.exists():
        raise FileNotFoundError(
            f"missing {sqlite_path} or {annotated}; run `python scripts/run_ehrsql_real.py` first"
        )

    items = [it for it in load_sql_benchmark_items("ehrsql-2024", annotated) if not it.is_unanswerable]
    if limit_items is not None:
        items = items[:limit_items]

    src = sqlite3.connect(f"file:{sqlite_path}?mode=ro", uri=True)
    try:
        snap = snapshot_sqlite(src)
    finally:
        src.close()

    t0 = time.perf_counter()
    gate_dbs = build_counterexample_subsets(snap, DEFAULT_GATE_SUBSET_SPECS, fraction=fraction)
    t_build_gate = time.perf_counter() - t0
    oracle_specs = oracle_pool_specs(oracle_pool_size)
    oracle_dbs = build_counterexample_subsets(snap, oracle_specs, fraction=fraction)

    def describe(dbs: Sequence[sqlite3.Connection], specs: Sequence[tuple[int, Sequence[str]]]) -> list[dict[str, Any]]:
        out = []
        for db, (seed, perts) in zip(dbs, specs):
            out.append(
                {
                    "seed": seed,
                    "perturbations": list(perts),
                    "total_rows": sum(
                        db.execute(f'SELECT COUNT(*) FROM "{n}"').fetchone()[0] for n in snap.tables
                    ),
                    "fk_violations": len(check_fk_consistency(db, snap)),
                }
            )
        return out

    gate_desc = describe(gate_dbs, DEFAULT_GATE_SUBSET_SPECS)
    oracle_desc = describe(oracle_dbs, oracle_specs)

    full_con, _ = open_readonly_db(sqlite_path)
    limits = {"max_vm_steps": max_vm_steps, "timeout_s": timeout_s, "max_rows": max_rows}
    try:
        exp_report = run_false_accept_experiment(
            full_con,
            items,
            gate_dbs=gate_dbs,
            oracle_dbs=oracle_dbs,
            verify_item=verify_open_sql_item,
            limits=limits,
            progress=lambda msg: print(f"  {msg}", file=sys.stderr, flush=True),
        )
    finally:
        full_con.close()
        for db in (*gate_dbs, *oracle_dbs):
            db.close()

    gvg = exp_report["gold_vs_gold"]
    criteria = evaluate_criteria(
        exp_report,
        baseline_runtime_s=gvg["single_db_runtime_seconds"],
        runtime_s=gvg["db_plus_subsets_runtime_seconds"] + t_build_gate,
    )
    date_fn_items = sum(uses_date_functions(it.gold_sql) for it in items)
    report: dict[str, Any] = {
        "benchmark": "ehrsql_2024_distinguishing_db",
        "issue": 40,
        "command": "python scripts/run_ehrsql_distinguishing_db.py",
        "inputs": {
            "database": "MIMIC-IV Clinical Database Demo v2.2 (built by scripts/run_ehrsql_real.py)",
            "database_total_rows": snap.total_rows(),
            "valid_annotated_sha256": _sha256(annotated),
            "answerable_items": len(items),
        },
        "execution_limits": limits,
        "gate_subsets": {
            "fraction": fraction,
            "anchor_table": "patients",
            "build_seconds": round(t_build_gate, 3),
            "subsets": gate_desc,
        },
        "oracle_pool": {"size": len(oracle_dbs), "subsets": oracle_desc},
        "bug_operators": [{"name": op.name, "bug_category": op.bug_category} for op in BUG_OPERATORS],
        "date_function_scope": {
            "gold_queries_using_strftime_datetime_date_julianday": date_fn_items,
            "share": round(date_fn_items / len(items), 4) if items else None,
        },
        **exp_report,
        "runtime_reference": {
            "ehrsql_2024_real_runtime_seconds": REFERENCE_RUNTIME_S,
            "note": (
                "14.631 s is the committed end-to-end run (gold-vs-gold, abstentions, BIRD audit) on a "
                "different machine; the criteria below compare single DB vs DB+subsets measured in this run."
            ),
        },
        "criteria": criteria,
        "runtime_seconds": round(time.perf_counter() - t_start, 3),
    }
    output_json.parent.mkdir(parents=True, exist_ok=True)
    output_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--data-dir", type=Path, default=REPO_ROOT / "data" / "ehrsql_2024")
    parser.add_argument(
        "--output", type=Path, default=REPO_ROOT / "results" / "ehrsql_2024_distinguishing_db.json"
    )
    parser.add_argument("--fraction", type=float, default=0.05)
    parser.add_argument("--oracle-pool-size", type=int, default=20)
    parser.add_argument("--limit-items", type=int, default=None, help="Debug: only the first N answerable items.")
    parser.add_argument("--max-vm-steps", type=int, default=50_000_000)
    parser.add_argument("--timeout-s", type=float, default=10.0)
    parser.add_argument("--max-rows", type=int, default=100_000)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    report = run_distinguishing_db_benchmark(
        data_dir=args.data_dir,
        output_json=args.output,
        fraction=args.fraction,
        oracle_pool_size=args.oracle_pool_size,
        limit_items=args.limit_items,
        max_vm_steps=args.max_vm_steps,
        timeout_s=args.timeout_s,
        max_rows=args.max_rows,
    )
    fa = report["false_accept"]
    gvg = report["gold_vs_gold"]
    mut = report["mutants"]
    print(
        f"Mutated gold: {mut['generated']} mutants, {mut['non_equivalent']} non-equivalent "
        f"({mut['equivalent_or_undetermined']} equivalent or undetermined)"
    )
    print(f"  False accepts, single DB:      {fa['single_db']}")
    print(f"  False accepts, DB + 5 subsets: {fa['db_plus_subsets']}")
    print(
        f"  Gold-vs-gold: single {gvg['single_db_passed']}/{gvg['answerable_total']} "
        f"({gvg['single_db_runtime_seconds']}s), +subsets {gvg['db_plus_subsets_passed']}/"
        f"{gvg['answerable_total']} ({gvg['db_plus_subsets_runtime_seconds']}s)"
    )
    print(f"  Criteria: {report['criteria']}")
    print(f"  Report written to: {args.output} ({report['runtime_seconds']}s)")
    return 0 if gvg["db_plus_subsets_passed"] == gvg["answerable_total"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

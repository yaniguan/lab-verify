"""Measure EHRSQL-2024 false accepts with query-aware distinguishing subsets (issue #46).

Requires the gitignored MIMIC-IV Demo v2.2 SQLite build and `valid_annotated.json` produced by
`python scripts/run_ehrsql_real.py` (this script never downloads anything).

Compares three gates on the 19 bug operators applied to all 931 answerable gold queries:
1. the full DB alone;
2. the full DB + the 5 random FK-preserving subsets of issue #40 (seeds 0-4);
3. the full DB + 5 query-aware subsets per gold query (same base seeds, plus every row reachable
   from the anchors that the query's literal predicates select, focused NULL / tie / date
   perturbations, and the `boundary` and `case` perturbations).

Mutants are labelled non-equivalent by three oracles: the issue #40 oracle (full DB + 20 random
subsets, seeds 1000-1019), a query-aware oracle (full DB + 20 query-aware subsets, seeds
2000-2019), and their union. Writes `results/ehrsql_2024_query_aware_db.json`; the issue #40
results file is left unchanged.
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
    DEFAULT_GATE_SUBSET_SPECS,
    build_counterexample_subsets,
    oracle_pool_specs,
    snapshot_sqlite,
)
from lab_verify.open_benchmarks import load_sql_benchmark_items, verify_open_sql_item  # noqa: E402
from lab_verify.query_aware_db import (  # noqa: E402
    QUERY_AWARE_GATE_SUBSET_SPECS,
    QueryAwareSubsetBuilder,
    SnapshotIndex,
    evaluate_query_aware_criteria,
    query_aware_oracle_specs,
    run_query_aware_experiment,
)
from lab_verify.sql_gate import open_readonly_db  # noqa: E402


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_query_aware_benchmark(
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
    random_gate = build_counterexample_subsets(snap, DEFAULT_GATE_SUBSET_SPECS, fraction=fraction)
    random_gate_build_s = time.perf_counter() - t0
    random_oracle_specs = oracle_pool_specs(oracle_pool_size)
    random_oracle = build_counterexample_subsets(snap, random_oracle_specs, fraction=fraction)

    index = SnapshotIndex(snap)
    t0 = time.perf_counter()
    gate_builder = QueryAwareSubsetBuilder(snap, QUERY_AWARE_GATE_SUBSET_SPECS, fraction=fraction, index=index)
    qa_gate_base_build_s = time.perf_counter() - t0
    qa_oracle_specs = query_aware_oracle_specs(oracle_pool_size)
    oracle_builder = QueryAwareSubsetBuilder(snap, qa_oracle_specs, fraction=fraction, index=index)

    full_con, _ = open_readonly_db(sqlite_path)
    limits = {"max_vm_steps": max_vm_steps, "timeout_s": timeout_s, "max_rows": max_rows}
    try:
        exp_report = run_query_aware_experiment(
            full_con,
            items,
            random_gate_dbs=random_gate,
            random_oracle_dbs=random_oracle,
            gate_builder=gate_builder,
            oracle_builder=oracle_builder,
            verify_item=verify_open_sql_item,
            limits=limits,
            progress=lambda msg: print(f"  {msg}", file=sys.stderr, flush=True),
        )
    finally:
        full_con.close()
        gate_builder.close()
        oracle_builder.close()
        for db in (*random_gate, *random_oracle):
            db.close()

    report: dict[str, Any] = {
        "benchmark": "ehrsql_2024_query_aware_db",
        "issue": 46,
        "command": "python scripts/run_ehrsql_query_aware_db.py",
        "inputs": {
            "database": "MIMIC-IV Clinical Database Demo v2.2 (built by scripts/run_ehrsql_real.py)",
            "database_total_rows": snap.total_rows(),
            "valid_annotated_sha256": _sha256(annotated),
            "answerable_items": len(items),
        },
        "execution_limits": limits,
        "random_gate_subsets": {
            "fraction": fraction,
            "specs": [{"seed": s, "perturbations": list(p)} for s, p in DEFAULT_GATE_SUBSET_SPECS],
            "build_seconds": round(random_gate_build_s, 3),
        },
        "query_aware_gate_subsets": {
            "fraction": fraction,
            "anchor_table": index.anchor,
            "max_pinned_anchors": 3,
            "max_sampled_anchors": 2,
            "specs": [{"seed": s, "perturbations": list(p)} for s, p in QUERY_AWARE_GATE_SUBSET_SPECS],
            "base_build_seconds": round(qa_gate_base_build_s, 3),
        },
        "oracles": {
            "random_oracle": {
                "description": "full DB + random subsets (issue #40 oracle)",
                "seeds": [s for s, _ in random_oracle_specs],
            },
            "query_aware_oracle": {
                "description": "full DB + query-aware subsets built per gold query",
                "seeds": [s for s, _ in qa_oracle_specs],
            },
            "union_oracle": {"description": "non-equivalent under either oracle"},
        },
        **exp_report,
        "criteria": evaluate_query_aware_criteria(exp_report),
        "runtime_seconds": round(time.perf_counter() - t_start, 3),
    }
    output_json.parent.mkdir(parents=True, exist_ok=True)
    output_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--data-dir", type=Path, default=REPO_ROOT / "data" / "ehrsql_2024")
    parser.add_argument(
        "--output", type=Path, default=REPO_ROOT / "results" / "ehrsql_2024_query_aware_db.json"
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
    report = run_query_aware_benchmark(
        data_dir=args.data_dir,
        output_json=args.output,
        fraction=args.fraction,
        oracle_pool_size=args.oracle_pool_size,
        limit_items=args.limit_items,
        max_vm_steps=args.max_vm_steps,
        timeout_s=args.timeout_s,
        max_rows=args.max_rows,
    )
    mut = report["mutants"]
    print(f"Mutated gold: {mut['generated']} mutants; non-equivalent by oracle: {mut['non_equivalent']}")
    for oracle, gates in report["false_accept"].items():
        print(f"  {oracle}:")
        for gate, r in gates.items():
            print(f"    {gate:<30} {r['false_accepts']}/{r['non_equivalent_mutants']} ({r['false_accept_rate']})")
    gvg = report["gold_vs_gold"]
    print(f"  Gold-vs-gold: {gvg}")
    print(f"  Criteria: {report['criteria']}")
    print(f"  Report written to: {args.output} ({report['runtime_seconds']}s)")
    ok = gvg["db_plus_query_aware_subsets_passed"] == gvg["answerable_total"]
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

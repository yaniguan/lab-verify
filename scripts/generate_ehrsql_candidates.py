"""Generate one greedy SQL answer per EHRSQL-2024 validation item from a schema-only prompt (issue #41).

Backends:
* `transformers`: any Hugging Face causal LM, e.g. `--model Qwen/Qwen2.5-Coder-7B-Instruct`.
  Needs `transformers`, `torch` and a GPU node; not run in CI.
* `replay`: re-read raw completions from a JSONL file (`{"item_id": ..., "raw_output": ...}`), e.g.
  outputs produced elsewhere, and re-apply SQL extraction.

Prompts contain only the EHRSQL `mimic_iv.sql` schema and the question (no gold, no examples).
Output: JSONL with `item_id`, `model`, `raw_output`, `sql` (the `null` token means abstention),
consumed by `scripts/run_ehrsql_model_audit.py sample`.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Sequence

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from lab_verify.open_benchmarks import load_sql_benchmark_items  # noqa: E402
from lab_verify.reward_audit import (  # noqa: E402
    ReplayGenerator,
    SqlCandidateGenerator,
    TransformersGreedyGenerator,
    build_schema_prompt,
    compact_schema_ddl,
    extract_sql,
)


def generate_candidates(
    *,
    annotated: Path,
    schema_sql: Path,
    generator: SqlCandidateGenerator,
    model_name: str,
    output: Path,
    limit: int | None = None,
) -> int:
    items = load_sql_benchmark_items("ehrsql-2024", annotated)
    if limit is not None:
        items = items[:limit]
    schema = compact_schema_ddl(schema_sql.read_text(encoding="utf-8"))
    prompts = [build_schema_prompt(schema, it.question) for it in items]
    raw = generator.generate(prompts)
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w", encoding="utf-8", newline="\n") as fh:
        for it, text in zip(items, raw):
            row = {"item_id": it.item_id, "model": model_name, "raw_output": text, "sql": extract_sql(text)}
            fh.write(json.dumps(row) + "\n")
    return len(items)


def _load_replay(path: Path, item_ids: Sequence[str]) -> ReplayGenerator:
    by_id = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            by_id[str(row["item_id"])] = str(row.get("raw_output", row.get("sql", "")))
    missing = [i for i in item_ids if i not in by_id]
    if missing:
        raise KeyError(f"replay file is missing {len(missing)} items, e.g. {missing[:3]}")
    return ReplayGenerator([by_id[i] for i in item_ids])


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--backend", choices=("transformers", "replay"), required=True)
    parser.add_argument("--model", default="Qwen/Qwen2.5-Coder-7B-Instruct")
    parser.add_argument("--replay-jsonl", type=Path, default=None)
    parser.add_argument("--data-dir", type=Path, default=REPO_ROOT / "data" / "ehrsql_2024")
    parser.add_argument("--output", type=Path, default=None, help="Default: <data-dir>/model_candidates.jsonl")
    parser.add_argument("--limit", type=int, default=None)
    parser.add_argument("--max-new-tokens", type=int, default=512)
    parser.add_argument("--batch-size", type=int, default=8)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    annotated = args.data_dir / "valid_annotated.json"
    schema_sql = args.data_dir / "mimic_iv.sql"
    output = args.output or (args.data_dir / "model_candidates.jsonl")
    generator: SqlCandidateGenerator
    if args.backend == "replay":
        if args.replay_jsonl is None:
            raise SystemExit("--replay-jsonl is required for --backend replay")
        items = load_sql_benchmark_items("ehrsql-2024", annotated)
        if args.limit is not None:
            items = items[: args.limit]
        generator = _load_replay(args.replay_jsonl, [it.item_id for it in items])
    else:
        generator = TransformersGreedyGenerator(
            args.model, max_new_tokens=args.max_new_tokens, batch_size=args.batch_size
        )
    n = generate_candidates(
        annotated=annotated,
        schema_sql=schema_sql,
        generator=generator,
        model_name=args.model,
        output=output,
        limit=args.limit,
    )
    print(f"Wrote {n} candidates to {output}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

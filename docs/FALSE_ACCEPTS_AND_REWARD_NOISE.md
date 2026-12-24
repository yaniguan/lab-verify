# False Accepts and Reward Noise on EHRSQL-2024

`results/ehrsql_2024_real.json` shows `931/931` gold-vs-gold passes on MIMIC-IV Demo v2.2, which rules out
false rejects on gold but says nothing about false accepts or about how the gate behaves on real model
output. Two pieces of tooling target those gaps.

## 1. Distinguishing-DB search (issue #40)

`src/lab_verify/distinguishing_db.py` + `scripts/run_ehrsql_distinguishing_db.py`

- **FK-preserving subsets.** `snapshot_sqlite` reads DDL, PK/UNIQUE/FK metadata and rows; `subset_rows`
  samples the anchor table (`patients`, picked automatically as the FK root with the most descendants),
  keeps every FK child whose parents survive (polymorphic FKs such as `cost.event_id` use any-of
  semantics), and closes dictionary tables (`d_icd_*`, `d_items`, `d_labitems`) upward over referenced
  codes plus a random share. `check_fk_consistency` verifies the result.
- **Perturbations** (seeded): `null` (20% of nullable non-key cells), `tie` (per-FK-group max/min copied
  onto other rows so `ORDER BY ... LIMIT` and `MAX/MIN` lookups hit ties), `date` (10% of timestamps
  snapped to boundaries around the EHRSQL anchor `2100-12-31 23:59:00`).
- **Gate DBs.** 5 subsets of ~5% rows (plain, NULL, tie, date, all three) passed to the existing
  `verify_open_sql_item(..., counterexample_cons=...)`.
- **Bug operators.** 19 sqlglot rewrites covering all 13 bug categories behind the 18 hand-written bug
  queries in `community_extensions/mutant_sql_synthesizer.py`, plus `missing_filter` from
  `demo/candidates.json`. Each operator rewrites the first applicable site; unchanged or unparseable
  mutants are dropped. A sqlglot round-trip of all 931 gold queries returns identical results on the
  full DB, so rendering does not change semantics.
- **Oracle.** A mutant counts as non-equivalent if the full DB or any of 20 independent FK-consistent
  subsets (seeds 1000-1019, same perturbation mixes) tells it apart from gold.

Measured with `python scripts/run_ehrsql_distinguishing_db.py` (`results/ehrsql_2024_distinguishing_db.json`):

| Setup | False accepts on non-equivalent mutated gold |
|---|---|
| (a) single full MIMIC-IV Demo DB | `195 / 1080` (`0.1806`) |
| (b) full DB + 5 FK-preserving subsets | `83 / 1080` (`0.0769`) |

- Mutants: `3503` generated, `1080` non-equivalent, `2423` equivalent or undetermined. `11` of the latter
  were still rejected by the gate subsets (a witness the oracle pool missed), so they are excluded from
  the denominator.
- Gold-vs-gold: `931/931` for both setups (no new false rejects).
- Runtime in this run: gold-vs-gold `8.779 s` single DB vs `9.296 s` with subsets, plus `1.285 s` to build
  the 5 subsets. The committed `14.631 s` reference is the full `run_ehrsql_real.py` run (including the
  BIRD audit) on a different machine, so it is not directly comparable.
- Bounded-checker scope: `634/931` (`0.681`) gold queries use `strftime`/`datetime`/`date`/`julianday`.
- Issue criteria: the false-accept rate is more than halved, gold-vs-gold stays `931/931`, and runtime is
  under 3x, so `success = true` and `kill = false` (the single DB rejects only `0.8194` of non-equivalent
  mutants, below the 0.97 kill threshold).

Known limits: there is no case-variant perturbation yet, so `eq_literal_to_like` mutants (case-sensitivity
bugs) are never witnessed. Date perturbations can break temporal consistency (e.g. `dischtime` before
`admittime`). No SMT/bounded checker is wired in yet.

## 2. Gate FP/FN audit on model SQL (issue #41)

`src/lab_verify/reward_audit.py`, `scripts/generate_ehrsql_candidates.py`, `scripts/run_ehrsql_model_audit.py`

1. Generate one greedy answer per validation item from a schema-only prompt (needs a GPU node):

   ```bash
   python scripts/generate_ehrsql_candidates.py --backend transformers --model Qwen/Qwen2.5-Coder-7B-Instruct
   ```

2. Gate every candidate with `evaluate_open_sql_batch`, draw a 300-item stratified sample (verdict x failing
   layer x answerable/unanswerable, inclusion probabilities recorded), and write blind label sheets with
   a 100-item overlap for two labelers:

   ```bash
   python scripts/run_ehrsql_model_audit.py sample --candidates data/ehrsql_2024/model_candidates.jsonl
   ```

3. After labeling (`correct`, `incorrect`, `gold_wrong`, `ambiguous`), estimate Hajek IPW FP and FN rates
   with stratified bootstrap 95% intervals, per item type and per rejecting layer, Cohen's kappa between
   labelers and between gate and adjudicated labels, and the issue's success/kill criteria:

   ```bash
   python scripts/run_ehrsql_model_audit.py analyze --sample data/ehrsql_2024/audit/audit_sample.json \
       --labels data/ehrsql_2024/audit/labels_A.csv data/ehrsql_2024/audit/labels_B.csv
   ```

`backward_corrected_reward(passed, fp, fn) = (r - fp) / (1 - fp - fn)` gives an unbiased reward under
asymmetric verifier noise, and `reward_noise_block` / `attach_reward_noise` produce a
`lab-verify/reward-noise/v1` block for an `autolab-wire/v1` verdict. No audit result is committed yet:
`results/ehrsql_2024_model_audit.json` should only be written after real model outputs have been labeled
by people.

## 3. Query-aware distinguishing subsets (issue #46)

`src/lab_verify/query_aware_db.py` + `scripts/run_ehrsql_query_aware_db.py`

The random subsets in section 1 sample `patients` uniformly, so a gold query pinned to one patient
rarely finds that patient in a 5% subset. The query-aware subsets read the gold query's literal key
predicates with sqlglot (`subject_id = N`, `hadm_id = N`, `itemid IN (...)`, `label = '...'`) and keep
the rows reachable from those anchors in every subset, next to the random share. The NULL / tie / date
perturbations are re-applied to the anchored rows, and two query-driven perturbations are added: a
`boundary` perturbation that sets `col` to the literal of each `col OP literal` comparison, and a
`case` perturbation that writes a case variant of a string literal. One of the 5 gate slots keeps the
plain random subset, because an absent pinned patient is itself a witness for some mutants. The oracle
pool is rebuilt the same way with disjoint seeds (2000-2019), so it is no longer blind to
patient-pinned mutants.

Measured with `python scripts/run_ehrsql_query_aware_db.py` (`results/ehrsql_2024_query_aware_db.json`,
`3503` mutants). False accepts on non-equivalent mutated gold:

| Gate | Random oracle (#40) | Query-aware oracle | Union oracle |
|---|---|---|---|
| (a) single full MIMIC-IV Demo DB | `195 / 1080` (`0.1806`) | `969 / 1854` (`0.5227`) | `979 / 1864` (`0.5252`) |
| (b) full DB + 5 random subsets (#40) | `83 / 1080` (`0.0769`) | `849 / 1854` (`0.4579`) | `859 / 1864` (`0.4608`) |
| (c) full DB + 5 query-aware subsets | `44 / 1080` (`0.0407`) | `343 / 1854` (`0.185`) | `352 / 1864` (`0.1888`) |

- The query-aware oracle moves `784` mutants from "equivalent or undetermined" under the random oracle
  to non-equivalent, which confirms that the random oracle under-counted non-equivalent mutants. The
  largest groups are `eq_literal_to_like` (`299`), `drop_where_conjunct` (`234`) and `drop_null_guard`
  (`126`).
- Under the random oracle, query-aware subsets cut the `83` residual false accepts to `44` (reduction
  `39`), so the kill criterion (reduction below `10`) does not apply.
- Under the query-aware oracle, the false-accept rate falls from `0.4579` with random subsets to
  `0.185` with query-aware subsets, which is less than half.
- `drop_null_guard` false accepts fall from `19/33` to `10/33` under the random oracle.
- Per operator under the random oracle, random subsets vs query-aware subsets: `drop_where_conjunct`
  `40/326` vs `16/326`, `gte_to_gt` `11/104` vs `8/104`, `invert_order_direction` `7/272` vs `2/272`.
- `eq_literal_to_like` has `0` non-equivalent mutants under the random oracle but `299` under the
  query-aware oracle; the query-aware subsets still accept `116/299` of them.
- Gold-vs-gold stays `931/931` for the single DB, the random subsets and the query-aware subsets.
- Runtime: gold-vs-gold verification takes `19.221 s` on the single DB and `19.245 s` with the
  query-aware subsets (ratio `1.001`); building the per-query subsets adds `27.315 s`, for a ratio of
  `2.422` including the build, under the 3x budget.
- Issue criteria: `success = true`, `kill = false`.

Remaining limits: `343/1854` non-equivalent mutants are still accepted under the query-aware oracle,
and the subsets are built per gold query, so they assume the gold query is available at gate time.

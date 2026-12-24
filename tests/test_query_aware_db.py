"""Tests for query-aware distinguishing subsets anchored on gold-query literals (issue #46)."""

from __future__ import annotations

import json
from pathlib import Path
import sqlite3
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from lab_verify.distinguishing_db import (  # noqa: E402
    DEFAULT_GATE_SUBSET_SPECS,
    build_counterexample_subsets,
    check_fk_consistency,
    distinguishes,
    materialize_subset,
    oracle_pool_specs,
    snapshot_sqlite,
    subset_rows,
)
from lab_verify.open_benchmarks import OpenSqlBenchmarkItem, verify_open_sql_item  # noqa: E402
from lab_verify.query_aware_db import (  # noqa: E402
    GATES,
    ORACLES,
    QUERY_AWARE_GATE_SUBSET_SPECS,
    QueryAwareSubsetBuilder,
    SnapshotIndex,
    evaluate_query_aware_criteria,
    extract_query_literals,
    query_aware_oracle_specs,
    resolve_query_focus,
    run_query_aware_experiment,
)
from test_distinguishing_db import LIMITS, _mini_clinical_db  # noqa: E402


@pytest.fixture(scope="module")
def snap():
    con = _mini_clinical_db()
    try:
        yield snapshot_sqlite(con)
    finally:
        con.close()


@pytest.fixture(scope="module")
def full(snap):
    con = materialize_subset(snap, {n: list(t.rows) for n, t in snap.tables.items()})
    yield con
    con.close()


def _rows_for(con: sqlite3.Connection, sql: str, *params) -> list[tuple]:
    return con.execute(sql, params).fetchall()


def test_extract_query_literals_reads_keys_comparisons_strings_and_null_tests():
    lits = extract_query_literals(
        "SELECT l.valuenum FROM labevents l JOIN admissions a ON a.hadm_id = l.hadm_id "
        "WHERE a.subject_id = 1003 AND l.itemid IN (901, 902) AND 40 <= a.age AND l.valuenum > -2.5 "
        "AND a.dischtime IS NOT NULL AND l.itemid IN (SELECT itemid FROM d_labitems WHERE label = 'lab 1')"
    )
    assert lits.tables == {"labevents", "admissions", "d_labitems"}
    assert ("subject_id", 1003) in lits.equalities
    assert ("itemid", 901) in lits.equalities and ("itemid", 902) in lits.equalities
    assert ("label", "lab 1") in lits.equalities
    assert lits.string_equalities == (("label", "lab 1"),)
    assert ("age", ">=", 40) in lits.comparisons  # literal-on-the-left comparison is flipped
    assert ("valuenum", ">", -2.5) in lits.comparisons
    assert lits.null_tested == {"dischtime"}
    assert extract_query_literals("SELECT FROM WHERE (").equalities == ()


def test_focus_pins_patient_selected_by_hadm_literal(snap):
    index = SnapshotIndex(snap)
    assert index.anchor == "patients"
    focus = resolve_query_focus(
        index, "SELECT AVG(labevents.valuenum) FROM labevents WHERE labevents.hadm_id = 5003", seed=0
    )
    assert focus.pinned_anchors == {3}  # patients row 3 is subject 1003, admission 5003
    assert focus.sampled_anchors == frozenset()
    lab = snap.tables["labevents"]
    hadm = lab.columns.index("hadm_id")
    assert {lab.rows[i][hadm] for i in focus.rows["labevents"]} == {5003}
    assert len(focus.rows["labevents"]) == 4
    # Only tables the query reads plus their FK ancestors and referenced dictionary rows.
    assert set(focus.rows) == {"labevents", "admissions", "patients", "d_labitems"}


def test_broad_predicates_sample_anchors_per_seed(snap):
    index = SnapshotIndex(snap)
    sql = "SELECT COUNT(*) FROM prescriptions WHERE prescriptions.drug = 'heparin'"
    picks = {resolve_query_focus(index, sql, seed=s).sampled_anchors for s in range(6)}
    assert all(len(p) == 2 and not (p & {-1}) for p in picks)
    assert len(picks) > 1  # different seeds see different matching patients
    assert resolve_query_focus(index, sql, seed=3) == resolve_query_focus(index, sql, seed=3)


def test_random_subsets_usually_miss_the_pinned_patient_but_query_aware_ones_keep_it(snap):
    sql = "SELECT AVG(labevents.valuenum) FROM labevents WHERE labevents.hadm_id = 5003"
    random_hits = 0
    for seed, _ in DEFAULT_GATE_SUBSET_SPECS:
        rows = subset_rows(snap, fraction=0.05, seed=seed)
        random_hits += any(r[1] == 1003 for r in rows["patients"])
    assert random_hits < len(DEFAULT_GATE_SUBSET_SPECS)

    builder = QueryAwareSubsetBuilder(snap, fraction=0.05)
    dbs = builder.build(sql)
    try:
        assert len(dbs) == len(QUERY_AWARE_GATE_SUBSET_SPECS)
        for db, (seed, kinds) in zip(dbs, QUERY_AWARE_GATE_SUBSET_SPECS):
            n = _rows_for(db, "SELECT COUNT(*) FROM labevents WHERE hadm_id = 5003")[0][0]
            if "unanchored" in kinds:
                # Identical to the random subset of the same seed (keeps "patient absent" witnesses).
                random_n = sum(r[2] == 5003 for r in subset_rows(snap, fraction=0.05, seed=seed)["labevents"])
                assert n == random_n
            else:
                assert n == 4
            assert check_fk_consistency(db, snap) == []
            with pytest.raises(sqlite3.DatabaseError):
                db.execute("DELETE FROM labevents")
    finally:
        for db in dbs:
            db.close()
        builder.close()


def test_boundary_perturbation_witnesses_gte_to_gt(snap, full):
    gold = "SELECT COUNT(*) FROM labevents WHERE labevents.hadm_id = 5001 AND labevents.valuenum >= 15.0"
    mutant = "SELECT COUNT(*) FROM labevents WHERE labevents.hadm_id = 5001 AND labevents.valuenum > 15.0"
    assert distinguishes(full, gold, mutant, limits=LIMITS) is False  # no row sits on the boundary

    builder = QueryAwareSubsetBuilder(snap, [(0, ("boundary",))], fraction=0.05)
    dbs = builder.build(gold)
    try:
        assert _rows_for(dbs[0], "SELECT COUNT(*) FROM labevents WHERE hadm_id = 5001 AND valuenum = 15.0")[0][0] >= 1
        item = OpenSqlBenchmarkItem("toy", "b", "toy", "boundary", gold)
        assert verify_open_sql_item(full, item, mutant, **LIMITS).passed is True
        v = verify_open_sql_item(full, item, mutant, counterexample_cons=dbs, **LIMITS)
        assert v.passed is False and "counterexample db #1" in v.reason
        assert verify_open_sql_item(full, item, gold, counterexample_cons=dbs, **LIMITS).passed is True
    finally:
        for db in dbs:
            db.close()
        builder.close()


def test_case_perturbation_witnesses_eq_literal_to_like(snap, full):
    gold = "SELECT COUNT(*) FROM prescriptions WHERE prescriptions.hadm_id = 5004 AND prescriptions.drug = 'heparin'"
    mutant = "SELECT COUNT(*) FROM prescriptions WHERE prescriptions.hadm_id = 5004 AND prescriptions.drug LIKE 'heparin'"
    assert distinguishes(full, gold, mutant, limits=LIMITS) is False

    builder = QueryAwareSubsetBuilder(snap, [(0, ("case",))], fraction=0.05)
    dbs = builder.build(gold)
    try:
        assert _rows_for(dbs[0], "SELECT COUNT(*) FROM prescriptions WHERE drug = 'HEPARIN'")[0][0] >= 1
        assert distinguishes(dbs[0], gold, mutant, limits=LIMITS) is True
    finally:
        for db in dbs:
            db.close()
        builder.close()


def test_guarded_null_columns_are_nulled_in_query_aware_oracle(snap, full):
    gold = (
        "SELECT COUNT(*) FROM admissions WHERE admissions.subject_id = 1001 "
        "AND admissions.dischtime IS NOT NULL"
    )
    mutant = "SELECT COUNT(*) FROM admissions WHERE admissions.subject_id = 1001"
    assert distinguishes(full, gold, mutant, limits=LIMITS) is False
    builder = QueryAwareSubsetBuilder(snap, query_aware_oracle_specs(10), fraction=0.05)
    dbs = builder.build(gold)
    try:
        assert any(distinguishes(db, gold, mutant, limits=LIMITS) for db in dbs)
    finally:
        for db in dbs:
            db.close()
        builder.close()


def test_unanchored_slot_keeps_absent_patient_witness(snap, full):
    # `COUNT(*) > 0` vs `COUNT(*) >= 0` only differ when the pinned patient has no rows.
    gold = "SELECT COUNT(*) > 0 FROM admissions WHERE admissions.subject_id = 1003"
    mutant = "SELECT COUNT(*) >= 0 FROM admissions WHERE admissions.subject_id = 1003"
    item = OpenSqlBenchmarkItem("toy", "e", "toy", "exists", gold)
    assert verify_open_sql_item(full, item, mutant, **LIMITS).passed is True
    builder = QueryAwareSubsetBuilder(snap, fraction=0.05)
    dbs = builder.build(gold)
    try:
        anchored = [db for db, (_, k) in zip(dbs, QUERY_AWARE_GATE_SUBSET_SPECS) if "unanchored" not in k]
        assert not any(distinguishes(db, gold, mutant, limits=LIMITS) for db in anchored)
        assert verify_open_sql_item(full, item, mutant, counterexample_cons=dbs, **LIMITS).passed is False
    finally:
        for db in dbs:
            db.close()
        builder.close()


def test_query_aware_seeds_are_disjoint_from_other_pools():
    qa = {s for s, _ in query_aware_oracle_specs(20)}
    assert qa.isdisjoint({s for s, _ in QUERY_AWARE_GATE_SUBSET_SPECS})
    assert qa.isdisjoint({s for s, _ in oracle_pool_specs(20)})
    with pytest.raises(ValueError):
        QueryAwareSubsetBuilder.__init__(object.__new__(QueryAwareSubsetBuilder), None, [(0, ("bogus",))])  # type: ignore[arg-type]


def test_query_aware_experiment_end_to_end_on_synthetic_schema(snap, full):
    golds = [
        "SELECT AVG(labevents.valuenum) FROM labevents WHERE labevents.hadm_id = 5003",
        "SELECT COUNT(*) FROM labevents WHERE labevents.hadm_id = 5001 AND labevents.valuenum >= 15.0",
        "SELECT COUNT(*) FROM admissions WHERE admissions.dischtime IS NULL AND admissions.age >= 40",
        "SELECT COUNT(*) FROM prescriptions WHERE prescriptions.hadm_id = 5004 AND prescriptions.drug = 'heparin'",
    ]
    items = [OpenSqlBenchmarkItem("toy", f"q{i}", "toy", f"q{i}", g) for i, g in enumerate(golds)]
    random_gate = build_counterexample_subsets(snap, DEFAULT_GATE_SUBSET_SPECS, fraction=0.05)
    random_oracle = build_counterexample_subsets(snap, oracle_pool_specs(5), fraction=0.05)
    index = SnapshotIndex(snap)
    gate_builder = QueryAwareSubsetBuilder(snap, fraction=0.05, index=index)
    oracle_builder = QueryAwareSubsetBuilder(snap, query_aware_oracle_specs(5), fraction=0.05, index=index)
    try:
        report = run_query_aware_experiment(
            full,
            items,
            random_gate_dbs=random_gate,
            random_oracle_dbs=random_oracle,
            gate_builder=gate_builder,
            oracle_builder=oracle_builder,
            verify_item=verify_open_sql_item,
            limits=LIMITS,
        )
    finally:
        gate_builder.close()
        oracle_builder.close()
        for db in (*random_gate, *random_oracle):
            db.close()

    gvg = report["gold_vs_gold"]
    assert all(gvg[f"{g}_passed"] == len(items) for g in GATES)
    mut = report["mutants"]
    for oracle in ORACLES:
        assert mut["non_equivalent"][oracle] + mut["equivalent_or_undetermined"][oracle] == mut["generated"]
        fa = report["false_accept"][oracle]
        assert fa["db_plus_random_subsets"]["false_accepts"] <= fa["single_db"]["false_accepts"]
        assert fa["db_plus_query_aware_subsets"]["false_accepts"] <= fa["single_db"]["false_accepts"]
    assert mut["non_equivalent"]["union_oracle"] >= max(
        mut["non_equivalent"]["random_oracle"], mut["non_equivalent"]["query_aware_oracle"]
    )
    moved = mut["moved_from_undetermined_to_non_equivalent"]
    assert moved["to_non_equivalent_by_query_aware_oracle"] == (
        mut["non_equivalent"]["union_oracle"] - mut["non_equivalent"]["random_oracle"]
    )
    # The boundary mutant (>= -> >) on q1 is caught only by the query-aware subsets.
    qa_fa = report["false_accept_by_operator"]["gte_to_gt"]["query_aware_oracle"]
    assert qa_fa["db_plus_query_aware_subsets"]["false_accepts"] == 0
    assert qa_fa["db_plus_query_aware_subsets"]["non_equivalent_mutants"] >= 1
    assert report["anchoring"]["items_with_pinned_anchors"] >= 3
    crit = evaluate_query_aware_criteria(report)
    assert crit["gold_vs_gold_no_false_rejects"] is True


def _fake_report(rnd_qa: int, qa_qa: int, rnd_cur: int, qa_cur: int, dng: tuple[int, int]) -> dict:
    def r(a: int, n: int = 100) -> dict:
        return {"false_accepts": a, "non_equivalent_mutants": n, "false_accept_rate": round(a / n, 4)}

    return {
        "gold_vs_gold": {
            "answerable_total": 10,
            "single_db_passed": 10,
            "db_plus_query_aware_subsets_passed": 10,
            "single_db_verify_runtime_seconds": 1.0,
            "db_plus_query_aware_subsets_verify_runtime_seconds": 1.5,
            "query_aware_subset_build_seconds": 2.0,
        },
        "false_accept": {
            "query_aware_oracle": {"db_plus_random_subsets": r(rnd_qa), "db_plus_query_aware_subsets": r(qa_qa)},
            "random_oracle": {"db_plus_random_subsets": r(rnd_cur), "db_plus_query_aware_subsets": r(qa_cur)},
        },
        "false_accept_by_operator": {
            "drop_null_guard": {
                "random_oracle": {"db_plus_random_subsets": r(dng[0], 33), "db_plus_query_aware_subsets": r(dng[1], 33)}
            }
        },
    }


def test_evaluate_query_aware_criteria_success_and_kill_paths():
    ok = evaluate_query_aware_criteria(_fake_report(20, 8, 83, 40, (19, 5)))
    assert ok["success"] is True and ok["kill"] is False
    assert ok["drop_null_guard_query_aware_subsets"] == "5/33"
    assert ok["runtime_ratio_verify_only"] == 1.5 and ok["runtime_under_3x_verify_only"] is True
    assert ok["runtime_ratio_including_per_query_build"] == 3.5
    assert ok["runtime_under_3x_including_per_query_build"] is False
    killed = evaluate_query_aware_criteria(_fake_report(20, 8, 83, 75, (19, 5)))
    assert killed["kill"] is True and killed["random_oracle_false_accept_reduction"] == 8
    not_halved = evaluate_query_aware_criteria(_fake_report(20, 11, 83, 40, (19, 5)))
    assert not_halved["success"] is False
    slow = _fake_report(20, 8, 83, 40, (19, 5))
    slow["gold_vs_gold"]["db_plus_query_aware_subsets_verify_runtime_seconds"] = 3.5
    slow_crit = evaluate_query_aware_criteria(slow)
    assert slow_crit["runtime_under_3x_verify_only"] is False and slow_crit["success"] is False


def test_committed_query_aware_report_is_self_consistent():
    path = REPO_ROOT / "results" / "ehrsql_2024_query_aware_db.json"
    assert path.exists(), "results/ehrsql_2024_query_aware_db.json must be committed"
    report = json.loads(path.read_text(encoding="utf-8"))
    assert report["issue"] == 46
    assert report["inputs"]["answerable_items"] == 931
    gvg = report["gold_vs_gold"]
    assert all(gvg[f"{g}_passed"] == 931 for g in GATES)
    mut = report["mutants"]
    for oracle in ORACLES:
        assert mut["non_equivalent"][oracle] + mut["equivalent_or_undetermined"][oracle] == mut["generated"]
        for gate in GATES:
            assert report["false_accept"][oracle][gate]["non_equivalent_mutants"] == mut["non_equivalent"][oracle]
    # The random-subset gate under the random oracle reproduces the committed issue #40 numbers.
    prior = json.loads((REPO_ROOT / "results" / "ehrsql_2024_distinguishing_db.json").read_text(encoding="utf-8"))
    rnd = report["false_accept"]["random_oracle"]
    assert rnd["single_db"] == prior["false_accept"]["single_db"]
    assert rnd["db_plus_random_subsets"] == prior["false_accept"]["db_plus_subsets"]
    assert report["criteria"] == evaluate_query_aware_criteria(report)

    doc = (REPO_ROOT / "docs" / "FALSE_ACCEPTS_AND_REWARD_NOISE.md").read_text(encoding="utf-8")
    for oracle in ("random_oracle", "query_aware_oracle"):
        for gate in GATES:
            r = report["false_accept"][oracle][gate]
            assert f"`{r['false_accepts']} / {r['non_equivalent_mutants']}`" in doc

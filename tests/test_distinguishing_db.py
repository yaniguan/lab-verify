"""Tests for FK-preserving distinguishing subsets and SQL bug operators (issue #40)."""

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
    BUG_OPERATORS,
    DEFAULT_GATE_SUBSET_SPECS,
    build_counterexample_subset,
    build_counterexample_subsets,
    check_fk_consistency,
    distinguishes,
    evaluate_criteria,
    materialize_subset,
    mutate_gold_sql,
    oracle_pool_specs,
    snapshot_sqlite,
    subset_rows,
    uses_date_functions,
    run_false_accept_experiment,
)
from lab_verify.open_benchmarks import OpenSqlBenchmarkItem, verify_open_sql_item  # noqa: E402

LIMITS = {"max_vm_steps": 5_000_000, "timeout_s": 5.0, "max_rows": 10_000}


def _mini_clinical_db() -> sqlite3.Connection:
    """MIMIC-shaped toy schema: anchor, child, grandchild, dictionary and a polymorphic FK."""
    con = sqlite3.connect(":memory:")
    con.executescript(
        """
        CREATE TABLE patients (row_id INT NOT NULL PRIMARY KEY, subject_id INT NOT NULL UNIQUE,
            gender VARCHAR(5) NOT NULL, dob TIMESTAMP(0) NOT NULL, dod TIMESTAMP(0));
        CREATE TABLE admissions (row_id INT NOT NULL PRIMARY KEY, subject_id INT NOT NULL,
            hadm_id INT NOT NULL UNIQUE, admittime TIMESTAMP(0) NOT NULL, dischtime TIMESTAMP(0),
            age INT NOT NULL, FOREIGN KEY(subject_id) REFERENCES patients(subject_id));
        CREATE TABLE d_labitems (row_id INT NOT NULL PRIMARY KEY, itemid INT NOT NULL UNIQUE,
            label VARCHAR(200));
        CREATE TABLE labevents (row_id INT NOT NULL PRIMARY KEY, subject_id INT NOT NULL,
            hadm_id INT NOT NULL, itemid INT NOT NULL, charttime TIMESTAMP(0), valuenum DOUBLE PRECISION,
            FOREIGN KEY(itemid) REFERENCES d_labitems(itemid),
            FOREIGN KEY(hadm_id) REFERENCES admissions(hadm_id));
        CREATE TABLE prescriptions (row_id INT NOT NULL PRIMARY KEY, subject_id INT NOT NULL,
            hadm_id INT NOT NULL, starttime TIMESTAMP(0) NOT NULL, drug VARCHAR(255) NOT NULL,
            FOREIGN KEY(hadm_id) REFERENCES admissions(hadm_id));
        CREATE TABLE cost (row_id INT NOT NULL PRIMARY KEY, hadm_id INT NOT NULL,
            event_type VARCHAR(20) NOT NULL, event_id INT NOT NULL, cost DOUBLE PRECISION NOT NULL,
            FOREIGN KEY(event_id) REFERENCES prescriptions(row_id),
            FOREIGN KEY(event_id) REFERENCES labevents(row_id),
            FOREIGN KEY(hadm_id) REFERENCES admissions(hadm_id));
        """
    )
    rid = 0
    for i in range(40):
        con.execute(
            "INSERT INTO patients VALUES (?, ?, ?, ?, NULL)",
            (i, 1000 + i, "m" if i % 2 else "f", f"20{40 + i % 50:02d}-01-01 00:00:00"),
        )
        con.execute(
            "INSERT INTO admissions VALUES (?, ?, ?, ?, ?, ?)",
            (i, 1000 + i, 5000 + i, "2100-03-01 08:00:00", None if i % 7 == 0 else "2100-03-09 08:00:00", 30 + i),
        )
    for j in range(30):
        con.execute("INSERT INTO d_labitems VALUES (?, ?, ?)", (j, 900 + j, f"lab {j}"))
    for i in range(40):
        for k in range(4):
            rid += 1
            con.execute(
                "INSERT INTO labevents VALUES (?, ?, ?, ?, ?, ?)",
                (rid, 1000 + i, 5000 + i, 900 + (i + k) % 5, f"2100-0{4 + k}-1{k} 10:00:00", float(10 * k + i % 3)),
            )
            con.execute(
                "INSERT INTO prescriptions VALUES (?, ?, ?, ?, ?)",
                (10_000 + rid, 1000 + i, 5000 + i, "2100-04-01 09:00:00", ["aspirin", "heparin"][k % 2]),
            )
            con.execute("INSERT INTO cost VALUES (?, ?, 'labevents', ?, ?)", (rid, 5000 + i, rid, 1.5 * k))
    con.commit()
    return con


@pytest.fixture(scope="module")
def snap():
    con = _mini_clinical_db()
    try:
        yield snapshot_sqlite(con)
    finally:
        con.close()


def test_snapshot_reads_keys_and_polymorphic_fks(snap):
    assert snap.order.index("patients") < snap.order.index("admissions") < snap.order.index("labevents")
    assert snap.order.index("prescriptions") < snap.order.index("cost")
    assert snap.tables["patients"].unique_cols == {"row_id", "subject_id"}
    assert len(snap.tables["cost"].fks["event_id"]) == 2
    assert snap.total_rows() == 40 + 40 + 30 + 160 * 3


@pytest.mark.parametrize("seed", [0, 1, 7])
def test_subset_is_fk_consistent_deterministic_and_small(snap, seed):
    rows_a = subset_rows(snap, fraction=0.1, seed=seed)
    rows_b = subset_rows(snap, fraction=0.1, seed=seed)
    assert rows_a == rows_b
    assert len(rows_a["patients"]) == 4
    con = materialize_subset(snap, rows_a)
    try:
        assert check_fk_consistency(con, snap) == []
        kept_subjects = {r[1] for r in rows_a["patients"]}
        assert {r[1] for r in rows_a["admissions"]} == kept_subjects
        # Every labevent of a kept admission survives (downward propagation is complete).
        kept_hadm = {r[2] for r in rows_a["admissions"]}
        assert len(rows_a["labevents"]) == 4 * len(kept_hadm)
        # Dictionary rows referenced by kept labevents are always present (upward closure).
        assert {r[3] for r in rows_a["labevents"]} <= {r[1] for r in rows_a["d_labitems"]}
        # Polymorphic cost.event_id rows survive because their labevents parents survive.
        assert len(rows_a["cost"]) == len(rows_a["labevents"])
    finally:
        con.close()


def test_subset_rejects_bad_fraction_and_anchor(snap):
    with pytest.raises(ValueError):
        subset_rows(snap, fraction=0.0)
    with pytest.raises(KeyError):
        subset_rows(snap, anchor_table="nope")


def test_perturbations_respect_constraints_and_create_probes(snap):
    plain = build_counterexample_subset(snap, seed=3, fraction=0.5, lock_readonly=False)
    pert = build_counterexample_subset(
        snap, seed=3, fraction=0.5, perturbations=("null", "tie", "date"), lock_readonly=False
    )
    try:
        assert check_fk_consistency(pert, snap) == []
        n_null_plain = plain.execute("SELECT COUNT(*) FROM labevents WHERE valuenum IS NULL").fetchone()[0]
        n_null = pert.execute("SELECT COUNT(*) FROM labevents WHERE valuenum IS NULL").fetchone()[0]
        assert n_null > n_null_plain
        # NOT NULL / key columns are never nulled.
        assert pert.execute("SELECT COUNT(*) FROM admissions WHERE admittime IS NULL").fetchone()[0] == 0
        assert pert.execute("SELECT COUNT(*) FROM cost WHERE cost IS NULL").fetchone()[0] == 0
        n_boundary = pert.execute(
            "SELECT COUNT(*) FROM labevents WHERE charttime IN ('2100-12-31 23:59:00', '2100-01-01 00:00:00', "
            "'2100-12-31 00:00:00', '2100-12-01 00:00:00', '2099-12-31 23:59:59', '2099-12-31 23:59:00', "
            "'2100-12-30 23:59:59', '2100-11-30 23:59:59', '2100-12-31 23:58:59')"
        ).fetchone()[0]
        assert n_boundary > 0
        with pytest.raises(ValueError):
            build_counterexample_subset(snap, seed=0, perturbations=("bogus",))
    finally:
        plain.close()
        pert.close()


def test_tie_perturbation_duplicates_group_extrema(snap):
    con = build_counterexample_subset(snap, seed=5, fraction=0.5, perturbations=("tie",), lock_readonly=False)
    try:
        dup_max = con.execute(
            "SELECT COUNT(*) FROM (SELECT hadm_id, MAX(valuenum) AS m FROM labevents GROUP BY hadm_id) g "
            "WHERE (SELECT COUNT(*) FROM labevents l WHERE l.hadm_id = g.hadm_id AND l.valuenum = g.m) >= 2"
        ).fetchone()[0]
        assert dup_max > 0
    finally:
        con.close()


def test_gate_subsets_are_read_only(snap):
    dbs = build_counterexample_subsets(snap, DEFAULT_GATE_SUBSET_SPECS, fraction=0.2)
    try:
        assert len(dbs) == 5
        with pytest.raises(sqlite3.DatabaseError):
            dbs[0].execute("DELETE FROM patients")
    finally:
        for db in dbs:
            db.close()


def test_oracle_pool_seeds_are_disjoint_from_gate_seeds():
    specs = oracle_pool_specs(20)
    assert len(specs) == 20
    assert not {s for s, _ in specs} & {s for s, _ in DEFAULT_GATE_SUBSET_SPECS}
    assert {tuple(p) for _, p in specs} == {tuple(p) for _, p in DEFAULT_GATE_SUBSET_SPECS}


@pytest.mark.parametrize(
    ("operator", "sql", "expected_fragment"),
    [
        ("count_distinct_to_count", "SELECT COUNT(DISTINCT a.x) FROM a", "COUNT(a.x)"),
        ("left_to_inner_join", "SELECT a.x FROM a LEFT JOIN b ON a.id = b.id", "INNER JOIN b"),
        ("count_col_to_count_star", "SELECT COUNT(a.x) FROM a", "COUNT(*)"),
        ("avg_to_sum_div_count_star", "SELECT AVG(a.x) FROM a", "CAST(SUM(a.x) AS REAL) / COUNT(*)"),
        ("avg_coalesce_zero", "SELECT AVG(a.x) FROM a", "AVG(COALESCE(a.x, 0))"),
        ("gte_to_gt", "SELECT a.x FROM a WHERE a.x >= 3", "a.x > 3"),
        ("lte_to_lt", "SELECT a.x FROM a WHERE a.x <= 3", "a.x < 3"),
        ("gt_to_gte", "SELECT a.x FROM a WHERE a.x > 3", "a.x >= 3"),
        ("lt_to_lte", "SELECT a.x FROM a WHERE a.x < 3", "a.x <= 3"),
        ("eq_literal_to_like", "SELECT a.x FROM a WHERE a.s = 'k'", "a.s LIKE 'k'"),
        ("drop_order_tiebreaker", "SELECT a.x FROM a ORDER BY a.x DESC, a.y", "ORDER BY a.x DESC"),
        ("invert_order_direction", "SELECT a.x FROM a ORDER BY a.x ASC LIMIT 1", "ORDER BY a.x DESC LIMIT 1"),
        ("drop_null_guard", "SELECT a.x FROM a WHERE a.y = 1 AND a.z IS NOT NULL", "WHERE a.y = 1"),
        ("drop_distinct", "SELECT DISTINCT a.x FROM a", "SELECT a.x FROM a"),
        ("max_to_sum", "SELECT MAX(a.x) FROM a", "SUM(a.x)"),
        ("min_to_sum", "SELECT MIN(a.x) FROM a", "SUM(a.x)"),
        (
            "left_join_filter_to_where",
            "SELECT a.x FROM a LEFT JOIN b ON a.id = b.id AND b.k = 1",
            "WHERE b.k = 1",
        ),
        ("null_as_match", "SELECT a.x FROM a WHERE a.x > 2", "(a.x > 2 OR a.x IS NULL)"),
        ("drop_where_conjunct", "SELECT a.x FROM a WHERE a.y = 1 AND a.z = 2", "WHERE a.y = 1"),
    ],
)
def test_each_bug_operator_rewrites_first_site(operator, sql, expected_fragment):
    op = next(o for o in BUG_OPERATORS if o.name == operator)
    mutants, dropped = mutate_gold_sql("i1", sql, [op])
    assert dropped == {"not_applicable": 0, "unchanged": 0, "parse_error": 0}
    assert len(mutants) == 1
    assert expected_fragment in mutants[0].mutant_sql
    assert mutants[0].bug_category == op.bug_category


def test_operator_set_covers_all_existing_bug_categories():
    from community_extensions.mutant_sql_synthesizer import build_sql_benchmark_candidates

    existing = {c.bug_category for c in build_sql_benchmark_candidates() if not c.is_semantically_equivalent}
    covered = {op.bug_category for op in BUG_OPERATORS}
    assert existing <= covered
    assert len({op.name for op in BUG_OPERATORS}) == len(BUG_OPERATORS) == 19


def test_mutate_drops_not_applicable_and_unparseable():
    mutants, dropped = mutate_gold_sql("i1", "SELECT a.x FROM a")
    assert mutants == []
    assert dropped["not_applicable"] == len(BUG_OPERATORS)
    mutants, dropped = mutate_gold_sql("i2", "SELECT (((")
    assert mutants == [] and dropped["parse_error"] == len(BUG_OPERATORS)


def test_uses_date_functions():
    assert uses_date_functions("SELECT strftime('%Y', t.c) FROM t")
    assert uses_date_functions("SELECT 1 FROM t WHERE datetime(t.c) > datetime('now')")
    assert not uses_date_functions("SELECT t.updated FROM t")


def test_null_subset_distinguishes_mutant_that_full_db_accepts():
    # The full DB has no NULL measurements, so AVG vs SUM/COUNT(*) agree there; a NULL probe tells them apart.
    full = sqlite3.connect(":memory:")
    full.executescript(
        "CREATE TABLE m (row_id INT PRIMARY KEY, g INT NOT NULL, v DOUBLE PRECISION);"
        "INSERT INTO m VALUES (1, 1, 2.0), (2, 1, 4.0), (3, 2, 6.0);"
    )
    probe = sqlite3.connect(":memory:")
    probe.executescript(
        "CREATE TABLE m (row_id INT PRIMARY KEY, g INT NOT NULL, v DOUBLE PRECISION);"
        "INSERT INTO m VALUES (1, 1, 2.0), (2, 1, NULL), (3, 2, 6.0);"
    )
    gold = "SELECT m.g, AVG(m.v) FROM m GROUP BY m.g"
    mutant = "SELECT m.g, SUM(m.v) / COUNT(*) FROM m GROUP BY m.g"
    assert distinguishes(full, gold, mutant, limits=LIMITS) is False
    assert distinguishes(probe, gold, mutant, limits=LIMITS) is True
    assert distinguishes(probe, "SELECT nope FROM m", mutant, limits=LIMITS) is None
    assert distinguishes(probe, gold, "SELECT nope FROM m", limits=LIMITS) is True

    item = OpenSqlBenchmarkItem("toy", "q1", "toy", "mean v per g", gold)
    assert verify_open_sql_item(full, item, mutant, **LIMITS).passed is True
    v = verify_open_sql_item(full, item, mutant, counterexample_cons=[probe], **LIMITS)
    assert v.passed is False and "counterexample db #1" in v.reason


def test_false_accept_experiment_end_to_end_on_synthetic_schema(snap):
    full = materialize_subset(snap, {n: list(t.rows) for n, t in snap.tables.items()})
    gate_dbs = build_counterexample_subsets(snap, DEFAULT_GATE_SUBSET_SPECS, fraction=0.25)
    oracle_dbs = build_counterexample_subsets(snap, oracle_pool_specs(5), fraction=0.25)
    golds = [
        "SELECT AVG(labevents.valuenum) FROM labevents WHERE labevents.hadm_id = 5003",
        "SELECT labevents.valuenum FROM labevents WHERE labevents.hadm_id = 5001 "
        "ORDER BY labevents.charttime DESC LIMIT 1",
        "SELECT COUNT(*) FROM admissions WHERE admissions.dischtime IS NULL AND admissions.age >= 40",
        "SELECT DISTINCT prescriptions.drug FROM prescriptions WHERE prescriptions.hadm_id = 5002",
    ]
    items = [OpenSqlBenchmarkItem("toy", f"q{i}", "toy", f"q{i}", g) for i, g in enumerate(golds)]
    try:
        report = run_false_accept_experiment(
            full, items, gate_dbs=gate_dbs, oracle_dbs=oracle_dbs, verify_item=verify_open_sql_item, limits=LIMITS
        )
    finally:
        for db in (full, *gate_dbs, *oracle_dbs):
            db.close()
    gvg = report["gold_vs_gold"]
    assert gvg["single_db_passed"] == gvg["db_plus_subsets_passed"] == len(items)
    mut = report["mutants"]
    assert mut["generated"] == mut["non_equivalent"] + mut["equivalent_or_undetermined"] > 0
    single = report["false_accept"]["single_db"]
    multi = report["false_accept"]["db_plus_subsets"]
    assert single["non_equivalent_mutants"] == multi["non_equivalent_mutants"] == mut["non_equivalent"]
    # Adding counterexample DBs can only reject more (the gate is fail-fast on the full DB first).
    assert multi["false_accepts"] <= single["false_accepts"]
    per_op_total = sum(v["single"]["non_equivalent_mutants"] for v in report["false_accept_by_operator"].values())
    assert per_op_total == mut["non_equivalent"]

    crit = evaluate_criteria(report, baseline_runtime_s=1.0, runtime_s=2.0)
    assert crit["gold_vs_gold_no_false_rejects"] is True
    assert crit["runtime_under_3x_baseline"] is True


def test_evaluate_criteria_kill_and_success_paths():
    base = {
        "gold_vs_gold": {"answerable_total": 10, "single_db_passed": 10, "db_plus_subsets_passed": 10},
        "false_accept": {
            "single_db": {"false_accept_rate": 0.2},
            "db_plus_subsets": {"false_accept_rate": 0.08},
        },
    }
    ok = evaluate_criteria(base, baseline_runtime_s=10.0, runtime_s=12.0)
    assert ok["success"] is True and ok["kill"] is False
    slow = evaluate_criteria(base, baseline_runtime_s=10.0, runtime_s=31.0)
    assert slow["success"] is False
    strong_single = dict(base, false_accept={"single_db": {"false_accept_rate": 0.02}, "db_plus_subsets": {"false_accept_rate": 0.02}})
    assert evaluate_criteria(strong_single, baseline_runtime_s=1.0, runtime_s=1.0)["kill"] is True
    regress = dict(base, gold_vs_gold={"answerable_total": 10, "single_db_passed": 10, "db_plus_subsets_passed": 9})
    assert evaluate_criteria(regress, baseline_runtime_s=1.0, runtime_s=1.0)["kill"] is True


def test_committed_distinguishing_db_report_is_self_consistent():
    path = REPO_ROOT / "results" / "ehrsql_2024_distinguishing_db.json"
    assert path.exists(), "results/ehrsql_2024_distinguishing_db.json must be committed"
    report = json.loads(path.read_text(encoding="utf-8"))
    assert report["command"] == "python scripts/run_ehrsql_distinguishing_db.py"
    gvg = report["gold_vs_gold"]
    assert gvg["answerable_total"] == 931
    assert gvg["single_db_passed"] == gvg["db_plus_subsets_passed"] == 931
    assert len(report["gate_subsets"]["subsets"]) == 5
    assert all(s["fk_violations"] == 0 for s in report["gate_subsets"]["subsets"])
    assert report["oracle_pool"]["size"] == 20
    mut = report["mutants"]
    assert mut["generated"] == mut["non_equivalent"] + mut["equivalent_or_undetermined"]
    for key in ("single_db", "db_plus_subsets"):
        fa = report["false_accept"][key]
        assert fa["non_equivalent_mutants"] == mut["non_equivalent"]
        assert fa["false_accept_rate"] == round(fa["false_accepts"] / fa["non_equivalent_mutants"], 4)
    assert report["false_accept"]["db_plus_subsets"]["false_accepts"] <= report["false_accept"]["single_db"]["false_accepts"]
    assert {op["name"] for op in report["bug_operators"]} == {op.name for op in BUG_OPERATORS}

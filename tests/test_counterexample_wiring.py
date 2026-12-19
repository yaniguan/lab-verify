"""Regression tests for issue #45: SQL reward/wire paths enforce counterexample DBs."""

import autolab_wire
from lab_verify.open_benchmarks import OpenSqlBenchmarkItem, evaluate_open_sql_batch
from lab_verify.sql_gate import build_counterexample_dbs, build_db


def test_wire_rejects_literal_and_null_unsafe_sql_via_counterexamples():
    q1_gold = "SELECT COUNT(*) FROM experiments WHERE status = 'done'"
    v_lit = autolab_wire._evaluate_readonly_sql({"sql_query": "SELECT 7", "gold_sql": q1_gold})
    assert v_lit.passed is False

    q4_gold = "SELECT AVG(yield_pct) FROM experiments WHERE yield_pct IS NOT NULL"
    v_null = autolab_wire._evaluate_readonly_sql(
        {"sql_query": "SELECT SUM(yield_pct) / COUNT(*) FROM experiments", "gold_sql": q4_gold}
    )
    assert v_null.passed is False


def test_evaluate_open_sql_batch_accepts_counterexample_cons():
    con = build_db()
    ce_cons = build_counterexample_dbs()
    try:
        item = OpenSqlBenchmarkItem(
            item_id="q1",
            dataset_id="synthetic",
            db_id="lab",
            question="How many done experiments?",
            gold_sql="SELECT COUNT(*) FROM experiments WHERE status = 'done'",
            is_unanswerable=False,
        )
        rep = evaluate_open_sql_batch(
            con,
            [item],
            {"q1": "SELECT 7"},
            counterexample_cons=ce_cons,
        )
        assert rep["passed"] == 0
    finally:
        con.close()
        for c in ce_cons:
            c.close()

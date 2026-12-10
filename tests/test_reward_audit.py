"""Tests for the model-SQL gate FP/FN audit pipeline (issue #41)."""

from __future__ import annotations

import csv
import importlib.util
import json
from pathlib import Path
import random
import sqlite3
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from lab_verify.reward_audit import (  # noqa: E402
    GateRecord,
    ReplayGenerator,
    adjudicate,
    allocate_stratified,
    assign_labelers,
    attach_reward_noise,
    backward_corrected_reward,
    build_schema_prompt,
    cohen_kappa,
    compact_schema_ddl,
    draw_stratified_sample,
    estimate_error_rates,
    evaluate_audit_criteria,
    extract_sql,
    reward_noise_block,
)


def _load_script(name: str):
    spec = importlib.util.spec_from_file_location(name, REPO_ROOT / "scripts" / f"{name}.py")
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# --- prompting -------------------------------------------------------------


def test_schema_prompt_is_schema_only():
    ddl = compact_schema_ddl("DROP TABLE IF EXISTS t;\nCREATE TABLE t (a INT);\n\n\n\nCREATE TABLE u (b INT);")
    assert "DROP" not in ddl and "CREATE TABLE t" in ddl and "\n\n\n" not in ddl
    prompt = build_schema_prompt(ddl, "How many rows?")
    assert "CREATE TABLE u" in prompt and "How many rows?" in prompt
    assert "null" in prompt and "2100-12-31 23:59:00" in prompt


@pytest.mark.parametrize(
    ("raw", "expected"),
    [
        ("```sql\nSELECT a FROM t;\n```", "SELECT a FROM t"),
        ("Here you go:\nSELECT a\nFROM t WHERE b = 1; -- done", "SELECT a FROM t WHERE b = 1"),
        ("WITH x AS (SELECT 1) SELECT * FROM x", "WITH x AS (SELECT 1) SELECT * FROM x"),
        ("null", "null"),
        ("NULL;", "null"),
        ("I cannot answer that.", "null"),
        ("", "null"),
        (None, "null"),
    ],
)
def test_extract_sql(raw, expected):
    assert extract_sql(raw) == expected


def test_replay_generator_checks_length():
    assert ReplayGenerator(["a", "b"]).generate(["p1", "p2"]) == ["a", "b"]
    with pytest.raises(ValueError):
        ReplayGenerator(["a"]).generate(["p1", "p2"])


# --- sampling --------------------------------------------------------------


def test_allocation_sums_to_n_respects_floor_and_caps():
    sizes = {"pass|none|answerable": 700, "reject|execution|answerable": 200, "reject|schema|answerable": 5,
             "pass|none|unanswerable": 150, "reject|execution|unanswerable": 40}
    alloc = allocate_stratified(sizes, 300, min_per_stratum=10)
    assert sum(alloc.values()) == 300
    assert alloc["reject|schema|answerable"] == 5
    assert all(alloc[h] >= min(10, sizes[h]) for h in sizes)
    assert alloc["pass|none|answerable"] > alloc["reject|execution|answerable"] > alloc["reject|execution|unanswerable"]
    assert allocate_stratified({"a": 3, "b": 4}, 50) == {"a": 3, "b": 4}
    with pytest.raises(ValueError):
        allocate_stratified({"a": 100, "b": 100, "c": 100}, 20, min_per_stratum=10)


def _population(n: int = 2000, seed: int = 7) -> tuple[list[GateRecord], dict[str, str]]:
    """Synthetic outputs with known truth; rejects are concentrated so IPW matters."""
    rng = random.Random(seed)
    records, truth = [], {}
    for i in range(n):
        unans = i % 5 == 0
        correct = rng.random() < (0.55 if not unans else 0.7)
        if correct:
            passed = rng.random() > 0.08  # FN ~ 0.08
        else:
            passed = rng.random() < 0.15  # FP ~ 0.15
        layer = None if passed else rng.choice(["parse", "schema", "execution", "execution"])
        rid = f"q{i:05d}"
        records.append(GateRecord(rid, unans, passed, layer))
        truth[rid] = "correct" if correct else "incorrect"
    return records, truth


def test_stratified_sample_is_deterministic_with_inclusion_probs():
    records, _ = _population()
    s1 = draw_stratified_sample(records, 300, seed=3)
    s2 = draw_stratified_sample(records, 300, seed=3)
    assert [s.record.item_id for s in s1] == [s.record.item_id for s in s2]
    assert len(s1) == 300 and len({s.record.item_id for s in s1}) == 300
    sizes: dict[str, int] = {}
    for r in records:
        sizes[r.stratum] = sizes.get(r.stratum, 0) + 1
    # Horvitz-Thompson weights reproduce each stratum's population size.
    for h, size in sizes.items():
        assert sum(s.weight for s in s1 if s.stratum == h) == pytest.approx(size)


def test_assign_labelers_overlap():
    records, _ = _population(500)
    sample = draw_stratified_sample(records, 300, seed=0)
    assignment = assign_labelers(sample, overlap=100, seed=0)
    assert len(assignment["A"]) == 300 and len(assignment["B"]) == 100
    assert set(assignment["B"]) <= set(assignment["A"])


# --- agreement -------------------------------------------------------------


def test_cohen_kappa_known_values():
    assert cohen_kappa(["c", "c", "i", "i"], ["c", "i", "i", "i"]) == pytest.approx(0.5)
    assert cohen_kappa(["c", "i"], ["c", "i"]) == pytest.approx(1.0)
    assert cohen_kappa(["c", "c"], ["c", "c"]) is None
    assert cohen_kappa([], []) is None
    with pytest.raises(ValueError):
        cohen_kappa(["c"], [])


def test_adjudicate_merges_and_flags_disagreements():
    rows = [
        {"item_id": "1", "labeler": "A", "label": "correct"},
        {"item_id": "1", "labeler": "B", "label": "correct"},
        {"item_id": "2", "labeler": "A", "label": "correct"},
        {"item_id": "2", "labeler": "B", "label": "incorrect"},
        {"item_id": "3", "labeler": "A", "label": "gold_wrong"},
        {"item_id": "4", "labeler": "A", "label": ""},
    ]
    res = adjudicate(rows)
    assert res.final == {"1": "correct", "3": "gold_wrong"}
    assert res.unresolved == ("2",)
    assert res.overlap_items == 2 and res.overlap_agreement == 0.5
    res2 = adjudicate(rows, adjudicated={"2": "incorrect"})
    assert res2.final["2"] == "incorrect" and res2.unresolved == ()


# --- estimation ------------------------------------------------------------


def test_ipw_rates_recover_population_truth():
    records, truth = _population(4000, seed=11)
    inc = [r for r in records if truth[r.item_id] == "incorrect"]
    cor = [r for r in records if truth[r.item_id] == "correct"]
    true_fp = sum(r.passed for r in inc) / len(inc)
    true_fn = sum(not r.passed for r in cor) / len(cor)

    # Nominal 95% intervals should cover the finite-population truth in most repeated samples.
    covered = 0
    for s in range(20):
        ov_s = estimate_error_rates(
            draw_stratified_sample(records, 600, seed=100 + s, min_per_stratum=40), truth, n_boot=200, seed=s
        )["overall"]
        covered += ov_s["fp_ci95"][0] <= true_fp <= ov_s["fp_ci95"][1]
        covered += ov_s["fn_ci95"][0] <= true_fn <= ov_s["fn_ci95"][1]
    assert covered >= 34  # >= 85% of 40 intervals

    sample = draw_stratified_sample(records, 600, seed=1, min_per_stratum=40)
    rates = estimate_error_rates(sample, truth, n_boot=400, seed=0)
    ov = rates["overall"]
    assert abs(ov["fp_rate"] - true_fp) < 0.05 and abs(ov["fn_rate"] - true_fn) < 0.05

    # The unweighted sample rate is biased because rejects are oversampled.
    lab = [(s, truth[s.record.item_id]) for s in sample]
    naive_fn = sum(1 for s, t in lab if t == "correct" and not s.record.passed) / sum(1 for _, t in lab if t == "correct")
    assert abs(naive_fn - true_fn) > abs(ov["fn_rate"] - true_fn)

    assert sum(rates["fn_share_by_rejecting_layer"].values()) == pytest.approx(ov["fn_rate"], abs=1e-3)
    assert set(rates["by_item_type"]) == {"answerable", "unanswerable"}
    assert -1.0 <= rates["gate_vs_adjudicated_kappa"] <= 1.0


def test_gold_wrong_and_ambiguous_are_excluded_from_rates():
    records = [GateRecord(f"i{k}", False, k % 2 == 0, None if k % 2 == 0 else "execution") for k in range(8)]
    sample = draw_stratified_sample(records, 8)
    labels = {"i0": "correct", "i1": "incorrect", "i2": "incorrect", "i3": "correct",
              "i4": "gold_wrong", "i5": "ambiguous", "i6": "correct", "i7": "incorrect"}
    rates = estimate_error_rates(sample, labels, n_boot=50)
    assert rates["overall"]["n_labeled"] == 6
    assert rates["overall"]["fp_rate"] == pytest.approx(1 / 3, abs=1e-4)  # i2 passed while incorrect
    assert rates["overall"]["fn_rate"] == pytest.approx(1 / 3, abs=1e-4)  # i3 rejected while correct
    assert rates["sample_label_counts"]["gold_wrong"] == 1
    assert rates["weighted_label_shares"]["ambiguous"] == pytest.approx(1 / 8, abs=1e-4)


def test_audit_criteria():
    rates = {
        "overall": {"fp_ci95": [0.10, 0.18], "fn_ci95": [0.02, 0.08]},
        "sample_label_counts": {"correct": 150, "incorrect": 130, "gold_wrong": 10, "ambiguous": 10},
    }
    ok = evaluate_audit_criteria(rates, 0.75)
    assert ok["success"] is True and ok["kill"] is False and ok["fp_ci_half_width"] == 0.04
    assert evaluate_audit_criteria(rates, 0.65)["success"] is False
    assert evaluate_audit_criteria(rates, 0.55)["kill"] is True
    wide = dict(rates, overall={"fp_ci95": [0.05, 0.25], "fn_ci95": [0.02, 0.08]})
    assert evaluate_audit_criteria(wide, 0.9)["success"] is False
    bad_gold = dict(rates, sample_label_counts={"correct": 100, "incorrect": 100, "gold_wrong": 60, "ambiguous": 0})
    assert evaluate_audit_criteria(bad_gold, 0.9)["kill"] is True


# --- correction and wire block ---------------------------------------------


def test_backward_corrected_reward_is_unbiased():
    fp, fn = 0.15, 0.08
    e_correct = (1 - fn) * backward_corrected_reward(True, fp, fn) + fn * backward_corrected_reward(False, fp, fn)
    e_wrong = fp * backward_corrected_reward(True, fp, fn) + (1 - fp) * backward_corrected_reward(False, fp, fn)
    assert e_correct == pytest.approx(1.0)
    assert e_wrong == pytest.approx(0.0)
    assert backward_corrected_reward(True, 0.0, 0.0) == 1.0
    with pytest.raises(ValueError):
        backward_corrected_reward(True, 0.6, 0.5)


def test_reward_noise_block_attaches_to_wire_verdict():
    audit = {
        "generation": {"model": "some-open-7b-coder"},
        "rates": {
            "overall": {"fp_rate": 0.12, "fn_rate": 0.05, "fp_ci95": [0.08, 0.16], "fn_ci95": [0.03, 0.07]},
            "by_item_type": {
                "answerable": {"fp_rate": 0.1, "fn_rate": 0.06},
                "unanswerable": {"fp_rate": 0.2, "fn_rate": 0.01},
            },
        },
    }
    block = reward_noise_block(audit)
    assert block["schema"] == "lab-verify/reward-noise/v1" and block["model"] == "some-open-7b-coder"
    wire = {"schema_version": "autolab-wire/v1", "passed": True, "layer": None}
    out = attach_reward_noise(wire, block)
    assert "reward_noise" not in wire
    assert out["reward_noise"]["corrected_reward"] == pytest.approx((1 - 0.12) / (1 - 0.12 - 0.05), abs=1e-6)
    json.dumps(out)


# --- scripts end to end ----------------------------------------------------


def _tiny_ehrsql(tmp_path: Path, n_items: int = 40) -> tuple[Path, Path, Path, dict[str, str]]:
    db = tmp_path / "mimic_iv.sqlite"
    con = sqlite3.connect(db)
    con.execute("CREATE TABLE prescriptions (row_id INT PRIMARY KEY, subject_id INT, drug TEXT, route TEXT)")
    con.executemany(
        "INSERT INTO prescriptions VALUES (?, ?, ?, ?)",
        [(i, 1000 + i % 7, f"drug{i % 6}", ["po", "iv", "im"][i % 3]) for i in range(60)],
    )
    con.commit()
    con.close()
    rows, cands = [], {}
    for i in range(n_items):
        qid = f"id{i:03d}"
        if i % 8 == 0:
            rows.append({"id": qid, "question": f"unanswerable {i}", "query": "null"})
            cands[qid] = "null" if i % 16 == 0 else "SELECT prescriptions.drug FROM prescriptions"
            continue
        gold = f"SELECT DISTINCT prescriptions.route FROM prescriptions WHERE prescriptions.drug = 'drug{i % 6}'"
        rows.append({"id": qid, "question": f"route of drug{i % 6}?", "query": gold})
        variants = [gold, gold.replace("DISTINCT ", ""), "SELECT route FROM prescriptions WHERE drug = 'drugX'",
                    "SELECT nope FROM prescriptions", "SELEC route"]
        cands[qid] = variants[i % len(variants)]
    annotated = tmp_path / "valid_annotated.json"
    annotated.write_text(json.dumps(rows), encoding="utf-8")
    cand_path = tmp_path / "raw.jsonl"
    cand_path.write_text(
        "".join(json.dumps({"item_id": k, "raw_output": f"```sql\n{v}\n```"}) + "\n" for k, v in cands.items()),
        encoding="utf-8",
    )
    (tmp_path / "mimic_iv.sql").write_text(
        "DROP TABLE IF EXISTS prescriptions;\nCREATE TABLE prescriptions (row_id INT, subject_id INT, drug TEXT, route TEXT);\n",
        encoding="utf-8",
    )
    return db, annotated, cand_path, cands


def test_generate_sample_and_analyze_scripts_end_to_end(tmp_path):
    db, annotated, raw_jsonl, cands = _tiny_ehrsql(tmp_path)
    gen = _load_script("generate_ehrsql_candidates")
    out_cands = tmp_path / "model_candidates.jsonl"
    assert gen.main(["--backend", "replay", "--replay-jsonl", str(raw_jsonl), "--data-dir", str(tmp_path),
                     "--output", str(out_cands), "--model", "replay-test"]) == 0
    rows = [json.loads(ln) for ln in out_cands.read_text(encoding="utf-8").splitlines()]
    assert len(rows) == len(cands)
    assert {r["item_id"]: r["sql"] for r in rows} == {k: extract_sql(v) for k, v in cands.items()}

    audit = _load_script("run_ehrsql_model_audit")
    out_dir = tmp_path / "audit"
    rep = audit.run_sample(db_path=db, annotated=annotated, candidates_jsonl=out_cands, out_dir=out_dir,
                           n=24, overlap=10, seed=0, min_per_stratum=2)
    assert rep["model"] == "replay-test"
    assert len(rep["sample"]) == 24
    assert sum(rep["population"]["strata_sizes"].values()) == len(cands)
    sheet_a = list(csv.DictReader((out_dir / "label_sheet_A.csv").open(encoding="utf-8")))
    sheet_b = list(csv.DictReader((out_dir / "label_sheet_B.csv").open(encoding="utf-8")))
    assert len(sheet_a) == 24 and len(sheet_b) == 10
    assert "passed" not in sheet_a[0] and "layer" not in sheet_a[0]  # labelers are blind to the gate

    # Simulated labels: exact-gold candidates and abstentions on unanswerable items are correct.
    gold_by_id = {r["item_id"]: r["gold_sql"] for r in sheet_a}

    def fill(sheet, path, flip=()):
        with path.open("w", newline="", encoding="utf-8") as fh:
            w = csv.DictWriter(fh, fieldnames=list(sheet[0].keys()))
            w.writeheader()
            for r in sheet:
                ok = r["candidate_sql"] == gold_by_id[r["item_id"]] or (
                    r["is_unanswerable"] == "True" and r["candidate_sql"] == "null"
                )
                r = dict(r, label="correct" if ok else "incorrect")
                if r["item_id"] in flip:
                    r["label"] = "ambiguous"
                w.writerow(r)

    fill(sheet_a, out_dir / "labels_A.csv")
    fill(sheet_b, out_dir / "labels_B.csv", flip={sheet_b[0]["item_id"]})
    adj_path = out_dir / "adjudicated.csv"
    adj_path.write_text(f"item_id,label\n{sheet_b[0]['item_id']},ambiguous\n", encoding="utf-8")

    out_json = tmp_path / "ehrsql_2024_model_audit.json"
    report = audit.run_analyze(sample_json=out_dir / "audit_sample.json",
                               label_csvs=[out_dir / "labels_A.csv", out_dir / "labels_B.csv"],
                               output=out_json, adjudicated_csv=adj_path, n_boot=200)
    assert json.loads(out_json.read_text(encoding="utf-8")) == report
    assert report["agreement"]["overlap_items"] == 10
    assert report["agreement"]["unresolved_disagreements"] == []
    assert report["rates"]["sample_label_counts"]["ambiguous"] == 1
    ov = report["rates"]["overall"]
    # The non-DISTINCT variant returns the same single route, so the gate passes a candidate the
    # strict labeling rule above calls incorrect: FP > 0 is expected; no correct output is rejected.
    assert ov["fn_rate"] == 0.0
    assert ov["fp_rate"] is not None and 0.0 <= ov["fp_rate"] <= 1.0
    assert set(report["criteria"]) >= {"success", "kill", "labeler_kappa"}


def test_model_audit_result_is_not_committed_without_labels():
    # Guard against publishing rates before a real labeled audit exists.
    path = REPO_ROOT / "results" / "ehrsql_2024_model_audit.json"
    if path.exists():
        report = json.loads(path.read_text(encoding="utf-8"))
        assert report["agreement"]["overlap_items"] >= 100
        assert report["design"]["n"] >= 300
        assert report["generation"]["model"]

"""Tests for `FuzzyProtocolDAG` compiler, `.lean` DSL emitter, formalization audit, and Lean 4.36.0 parity."""

from __future__ import annotations

import os
from pathlib import Path
import random
import shutil
import subprocess
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
LAB_VERIFY_LEAN_OLEAN = REPO_ROOT / "lean" / ".lake" / "build" / "lib" / "lean" / "LabVerifyLean.olean"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from lab_verify import verify  # noqa: E402
from lab_verify.formalization_audit import (  # noqa: E402
    BOOL_HIGH_ILLUSION_ORACLE,
    audit_lean_path,
)
from lab_verify.fuzzy_protocol_ir import (  # noqa: E402
    FUZZY_BRIEFLY_DRY,
    FUZZY_IMMEDIATELY_LAG,
    FUZZY_OVERNIGHT,
    HYGIENE_FROZEN_UNTHAWED,
    HYGIENE_OPEN_PASSIVE_THAWED,
    HYGIENE_OPEN_WITH_TIP_THAWED,
    HYGIENE_SEALED_CLOSED,
    HYGIENE_UNSEALED_OPEN_NO_TIP,
    VERDICT_CORE_SAFE_NEEDS_NARROWING,
    VERDICT_EPISTEMIC_SENSOR_REQUIRED,
    VERDICT_NECESSARILY_SAFE,
    VERDICT_NECESSARILY_UNSAFE,
    FuzzyDagEdge,
    FuzzyDagNode,
    FuzzyProtocolDAG,
    FuzzyVal,
    FuzzyWellDelta,
    FuzzyWellSpec,
    check_fuzzy_dag_at_alpha,
    compile_fuzzy_protocol_dag,
    crosscheck_fuzzy_dag_lean_batch,
    emit_fuzzy_dag_lean_module,
    parse_fuzzy_duration_s,
    parse_fuzzy_volume_nl,
    verify_emitted_fuzzy_dag_lean,
    verify_fuzzy_protocol_dag,
)
from lab_verify.lean_gate import verify_lean  # noqa: E402


def _ensure_elan_on_path() -> tuple[str | None, str | None]:
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        cur = os.environ.get("PATH", "")
        if str(elan_bin) not in cur.split(os.pathsep):
            os.environ["PATH"] = f"{elan_bin}{os.pathsep}{cur}"
    return shutil.which("lean"), shutil.which("lake")


# ---------------------------------------------------------------------------
# 1. Exact Trapezoidal `alpha`-Cut Arithmetic & Contextual Meet
# ---------------------------------------------------------------------------


def test_fuzzy_val_alpha_cuts_antitone_and_contextual_meet() -> None:
    q = FUZZY_OVERNIGHT  # <28800, 43200, 50400, 64800>
    assert q.wf() is True
    assert q.alpha_cut(0) == q.support_interval()
    assert q.alpha_cut(1000) == q.core_interval()
    assert q.core_interval().mem(q.defuzz_core())

    alphas = [0, 125, 250, 500, 750, 999, 1000]
    cuts = [q.alpha_cut(a) for a in alphas]
    for prev_iv, next_iv in zip(cuts, cuts[1:]):
        assert prev_iv.lo <= next_iv.lo <= next_iv.hi <= prev_iv.hi

    # Contextual fuzzy meet: `dry briefly (10-15 min)` refines cleanly; `dry briefly (24 h)` fails
    refined = parse_fuzzy_duration_s("dry briefly (10-15 min)")
    assert refined.supp_lo == 600 and refined.supp_hi == 900
    assert FUZZY_BRIEFLY_DRY.meet(FuzzyVal.crisp(86400, "(24h)")) is None
    with pytest.raises(ValueError, match="contradictory"):
        parse_fuzzy_duration_s("dry briefly (24 h)")


# ---------------------------------------------------------------------------
# 2. All 4 Verdict Regimes: Safe, Epistemic Sensor Firewall, Auto-Narrowing, Unsafe
# ---------------------------------------------------------------------------


def test_modal_sensor_firewall_blocks_blind_workcell_and_passes_equipped_workcell() -> None:
    wells = [
        FuzzyWellSpec(well_id=0, name="stock", init_vol_nl=500_000, dead_vol_nl=20_000, cap_vol_nl=1_000_000),
        FuzzyWellSpec(well_id=1, name="tray", init_vol_nl=0, dead_vol_nl=0, cap_vol_nl=300_000),
    ]
    steps = [
        {"op": "transfer", "source": "stock", "dest": "tray", "volume": "~50 uL", "pip_tol_nl": 1000, "duration": "5 s"},
        {
            "op": "measure",
            "well": "tray",
            "duration": FuzzyVal(30, 120, 180, 180, "bands_2_3m"),
            "min_lag": "immediately",
            "max_lag": "45 s",
            "sensor_id_required": "gel_tray_camera_rgb",
            "phenomenon": "protein_bands_optimal_intensity",
        },
    ]

    blind_dag = compile_fuzzy_protocol_dag(steps, wells=wells, shared_source_wells=[0], available_sensors=[])
    v_blind = verify_fuzzy_protocol_dag(blind_dag)
    assert v_blind.status == VERDICT_EPISTEMIC_SENSOR_REQUIRED
    assert v_blind.passed is False
    assert v_blind.missing_sensor_id == "gel_tray_camera_rgb"
    assert v_blind.blocked_step_id == 1

    cam_dag = compile_fuzzy_protocol_dag(
        steps, wells=wells, shared_source_wells=[0], available_sensors=["gel_tray_camera_rgb"]
    )
    v_cam = verify_fuzzy_protocol_dag(cam_dag)
    assert v_cam.status == VERDICT_NECESSARILY_SAFE
    assert v_cam.passed is True
    assert v_cam.preserved_slack_s == 150
    assert verify("fuzzy-dag", cam_dag).passed is True


def test_parallel_shared_reservoir_tail_underflow_triggers_core_auto_narrowing() -> None:
    # Shared reservoir 0 has 120 uL (deadVol = 20 uL).
    # Two concurrent parallel branches each draw ~45 uL: trap(-52000, -45000, -45000, -40000) +- 1000 nL pipTol.
    # 0-cut worst case: 120,000 - 2 * 53,000 = 14,000 < 20,000 deadVol (FAIL).
    # 1-cut core (keeping +-1000 pipTol): 120,000 - 2 * 46,000 = 28,000 >= 20,000 deadVol (PASS).
    wells = (
        FuzzyWellSpec(well_id=0, init_vol_nl=120_000, dead_vol_nl=20_000, cap_vol_nl=1_000_000),
        FuzzyWellSpec(well_id=1, init_vol_nl=0, dead_vol_nl=0, cap_vol_nl=300_000),
        FuzzyWellSpec(well_id=2, init_vol_nl=0, dead_vol_nl=0, cap_vol_nl=300_000),
    )
    drain = FuzzyVal(-52_000, -45_000, -45_000, -40_000, "~45uL_drain")
    fill = FuzzyVal(40_000, 45_000, 45_000, 52_000, "~45uL_fill")
    nodes = (
        FuzzyDagNode(
            step_id=0,
            op="transfer",
            reads=(0,),
            writes=(1,),
            well_deltas=(FuzzyWellDelta(0, drain, 1000), FuzzyWellDelta(1, fill, 1000)),
            duration_s=FuzzyVal.crisp(5),
        ),
        FuzzyDagNode(
            step_id=1,
            op="transfer",
            reads=(0,),
            writes=(2,),
            well_deltas=(FuzzyWellDelta(0, drain, 1000), FuzzyWellDelta(2, fill, 1000)),
            duration_s=FuzzyVal.crisp(5),
        ),
        FuzzyDagNode(
            step_id=2,
            op="measure",
            reads=(1, 2),
            writes=(1, 2),
            duration_s=FuzzyVal.crisp(10),
            hygiene_state=HYGIENE_OPEN_PASSIVE_THAWED,
        ),
    )
    edges = (
        FuzzyDagEdge(src=0, dst=2, min_lag_s=FuzzyVal.crisp(0)),
        FuzzyDagEdge(src=1, dst=2, min_lag_s=FuzzyVal.crisp(0)),
    )
    dag = FuzzyProtocolDAG(
        nodes=nodes,
        edges=edges,
        wells=wells,
        shared_source_wells=(0,),
        rank_pairs=((0, 0), (1, 0), (2, 1)),
        start_pairs=((0, 0), (1, 0), (2, 10)),
    )
    verdict = verify_fuzzy_protocol_dag(dag)
    assert verdict.status == VERDICT_CORE_SAFE_NEEDS_NARROWING
    assert verdict.passed is True
    assert verdict.tail_rule == "fuzzy_dag_volume_bounds_or_parallel_underflow"
    assert verdict.narrowed_dag is not None
    assert check_fuzzy_dag_at_alpha(verdict.narrowed_dag, 0) is None

    # Lowering reservoir initial volume to 80 uL makes even the 1-cut core unsafe (`NECESSARILY_UNSAFE`)
    unsafe_dag = FuzzyProtocolDAG(
        nodes=nodes,
        edges=edges,
        wells=(
            FuzzyWellSpec(well_id=0, init_vol_nl=80_000, dead_vol_nl=20_000, cap_vol_nl=1_000_000),
            wells[1],
            wells[2],
        ),
        shared_source_wells=(0,),
        rank_pairs=dag.rank_pairs,
        start_pairs=dag.start_pairs,
    )
    v_unsafe = verify_fuzzy_protocol_dag(unsafe_dag)
    assert v_unsafe.status == VERDICT_NECESSARILY_UNSAFE
    assert v_unsafe.passed is False
    assert v_unsafe.violation_rule == "fuzzy_dag_volume_bounds_or_parallel_underflow"


def test_unsealed_overnight_evaporation_and_quench_schedule_tail_narrowing() -> None:
    # 1. Unsealed overnight incubation in a DAG node: 45 uL init, 20 uL deadVol, 1.5 uL/h evaporation.
    # 12..14 h core loses 18..21 uL (leaves 24 uL >= 20 uL); 18 h support loses 27 uL (leaves 18 uL < 20 uL).
    evap_dag = compile_fuzzy_protocol_dag(
        [
            {
                "op": "incubate",
                "well": "assay_A1",
                "duration": "overnight",
                "evap_nl_per_hour": 1500,
                "sealed": False,
            }
        ],
        wells=[FuzzyWellSpec(well_id=0, name="assay_A1", init_vol_nl=45_000, dead_vol_nl=20_000, cap_vol_nl=300_000)],
    )
    v_evap = verify_fuzzy_protocol_dag(evap_dag)
    assert v_evap.status == VERDICT_CORE_SAFE_NEEDS_NARROWING
    assert v_evap.tail_rule == "fuzzy_dag_volume_bounds_or_parallel_underflow"

    # 2. Temporal quench schedule tail: step 0 duration is <5, 10, 12, 30> s, step 1 scheduled at t=22 s
    # with max quench deadline 15 s. At 0-cut, both min completion (30 > 22) and early-finish quench (22 > 5+15) fail;
    # at 1-cut core [10, 12], 12 <= 22 <= 10 + 15 = 25 passes!
    quench_dag = FuzzyProtocolDAG(
        nodes=(
            FuzzyDagNode(step_id=0, op="mix", reads=(0,), writes=(0,), duration_s=FuzzyVal(5, 10, 12, 30, "~spin")),
            FuzzyDagNode(
                step_id=1,
                op="measure",
                reads=(0,),
                writes=(0,),
                duration_s=FuzzyVal.crisp(5),
                hygiene_state=HYGIENE_OPEN_PASSIVE_THAWED,
            ),
        ),
        edges=(FuzzyDagEdge(src=0, dst=1, min_lag_s=FuzzyVal.crisp(0), max_lag_s=FuzzyVal.crisp(15)),),
        wells=(FuzzyWellSpec(well_id=0, init_vol_nl=50_000, dead_vol_nl=5_000, cap_vol_nl=200_000),),
        rank_pairs=((0, 0), (1, 1)),
        start_pairs=((0, 0), (1, 22)),
    )
    v_quench = verify_fuzzy_protocol_dag(quench_dag)
    assert v_quench.status == VERDICT_CORE_SAFE_NEEDS_NARROWING
    assert v_quench.tail_rule == "fuzzy_dag_temporal_schedule_fault"


# ---------------------------------------------------------------------------
# 3. Anti-Illusion Formalization Audit & Live Lean 4.36.0 Kernel + 100-Case Parity
# ---------------------------------------------------------------------------


def test_formalization_audit_zero_new_boolean_oracles_and_full_witness_coverage() -> None:
    lean_path = REPO_ROOT / "lean" / "LabVerifyLean.lean"
    rep = audit_lean_path(lean_path)
    file_rep = rep["files"][0]

    assert rep["summary"]["unguarded_totalization_risk_count"] == 0
    assert file_rep["non_vacuity"]["witness_coverage_ratio"] == 1.0

    # Verify NONE of our new Fuzzy* structures introduced any `: Bool` fields!
    fuzzy_struct_bools = [
        b for b in file_rep["boolean_fields"] if b["structure_name"].startswith("Fuzzy")
    ]
    assert fuzzy_struct_bools == []

    # Verify check_lean_axioms.py CLI exits 0
    proc = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "check_lean_axioms.py"), "--static-only"],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr + proc.stdout


def _generate_random_fuzzy_dags(count: int = 100, seed: int = 20261216) -> list[FuzzyProtocolDAG]:
    rng = random.Random(seed)
    dags: list[FuzzyProtocolDAG] = []

    hyg_choices = [
        HYGIENE_OPEN_WITH_TIP_THAWED,
        HYGIENE_SEALED_CLOSED,
        HYGIENE_OPEN_PASSIVE_THAWED,
        HYGIENE_FROZEN_UNTHAWED,
        HYGIENE_UNSEALED_OPEN_NO_TIP,
    ]

    for idx in range(count):
        mode = idx % 6
        w0_init = rng.choice([80_000, 120_000, 350_000, 600_000])
        wells = (
            FuzzyWellSpec(well_id=0, init_vol_nl=w0_init, dead_vol_nl=20_000, cap_vol_nl=1_000_000),
            FuzzyWellSpec(well_id=1, init_vol_nl=20_000, dead_vol_nl=5_000, cap_vol_nl=250_000),
            FuzzyWellSpec(well_id=2, init_vol_nl=20_000, dead_vol_nl=5_000, cap_vol_nl=250_000),
        )

        core_v = rng.choice([30_000, 45_000, 60_000, 120_000])
        tail_v = rng.choice([0, 7_000, 18_000])
        pip_tol = rng.choice([0, 1_000, 2_500])
        drain_fv = FuzzyVal(-(core_v + tail_v), -core_v, -core_v, -max(1000, core_v - tail_v), "drain")
        fill_fv = FuzzyVal(max(1000, core_v - tail_v), core_v, core_v, core_v + tail_v, "fill")

        dur0 = FuzzyVal(
            rng.choice([3, 5, 10]),
            10,
            12,
            rng.choice([12, 18, 35]),
            "dur0",
        )
        hyg0 = HYGIENE_OPEN_WITH_TIP_THAWED if mode != 4 else rng.choice(hyg_choices)
        hyg2 = HYGIENE_SEALED_CLOSED if mode != 4 else rng.choice(hyg_choices)

        req_sensor = "cam_rgb" if (idx % 5 == 0) else None
        avail_sensors = ("cam_rgb",) if (mode != 2) else ()

        n0 = FuzzyDagNode(
            step_id=0,
            op="transfer",
            reads=(0,),
            writes=(1,),
            well_deltas=(FuzzyWellDelta(0, drain_fv, pip_tol), FuzzyWellDelta(1, fill_fv, pip_tol)),
            duration_s=dur0,
            hygiene_state=hyg0,
        )
        n1 = FuzzyDagNode(
            step_id=1,
            op="transfer",
            reads=(0,),
            writes=(2,),
            well_deltas=(FuzzyWellDelta(0, drain_fv, pip_tol), FuzzyWellDelta(2, fill_fv, pip_tol)),
            duration_s=FuzzyVal.crisp(8),
            hygiene_state=HYGIENE_OPEN_WITH_TIP_THAWED,
        )
        n2 = FuzzyDagNode(
            step_id=2,
            op="thermocycle" if (idx % 3 == 0) else "incubate",
            reads=(1, 2),
            writes=(1, 2),
            duration_s=FUZZY_OVERNIGHT if (idx % 7 == 0) else FuzzyVal.crisp(20),
            hygiene_state=hyg2 if (idx % 3 == 0) else HYGIENE_OPEN_PASSIVE_THAWED,
            evap_well_id=1 if (idx % 7 == 0) else None,
            evap_nl_per_hour=800 if (idx % 7 == 0) else 0,
            sensor_id_required=req_sensor,
        )

        max_q = FuzzyVal.crisp(rng.choice([12, 25, 60])) if (idx % 2 == 0) else None
        if mode == 3:
            # Inject cycle or dropped hazard edge
            edges = (
                FuzzyDagEdge(src=0, dst=2, min_lag_s=FUZZY_IMMEDIATELY_LAG, max_lag_s=max_q),
                FuzzyDagEdge(src=2, dst=0, min_lag_s=FuzzyVal.crisp(0)),
            )
        elif mode == 5:
            # Drop edge 1 -> 2 to trigger Bernstein RAW/WAW hazard race on well 2
            edges = (FuzzyDagEdge(src=0, dst=2, min_lag_s=FuzzyVal.crisp(0)),)
        else:
            edges = (
                FuzzyDagEdge(src=0, dst=2, min_lag_s=FUZZY_IMMEDIATELY_LAG, max_lag_s=max_q),
                FuzzyDagEdge(src=1, dst=2, min_lag_s=FuzzyVal.crisp(0)),
            )

        t2 = rng.choice([15, 22, 30, 55])
        dags.append(
            FuzzyProtocolDAG(
                nodes=(n0, n1, n2),
                edges=edges,
                wells=wells,
                shared_source_wells=(0,),
                rank_pairs=((0, 0), (1, 0), (2, 1)),
                start_pairs=((0, 0), (1, 0), (2, t2)),
                available_sensors=avail_sensors,
            )
        )
    return dags


def test_live_lean_436_dsl_roundtrip_axioms_and_100_vector_differential_parity() -> None:
    lean_bin, lake_bin = _ensure_elan_on_path()
    require_live = os.environ.get("REQUIRE_LIVE_LEAN", "").strip() == "1"
    if lean_bin is None or lake_bin is None:
        if require_live:
            pytest.fail("REQUIRE_LIVE_LEAN=1 set, but lean/lake not found on PATH")
        assert verify_lean(REPO_ROOT / "lean" / "LabVerifyLean.lean", static_only=True).passed
        return

    # 1. Live Lean 4.36.0 kernel + `#print axioms` verification of all new theorems
    expected_theorems = [
        "LabVerifyLean.alphaCut_antitone",
        "LabVerifyLean.fuzzyMeet_none_implies_contradiction",
        "LabVerifyLean.fuzzy_dag_missing_sensor_blocked",
        "LabVerifyLean.fuzzy_dag_necessarily_safe_sound",
        "LabVerifyLean.fuzzy_dag_narrowing_sound",
        "LabVerifyLean.fuzzy_dag_cyclic_denied",
        "LabVerifyLean.nonvacuous_fuzzy_dag_four_regimes_witness",
    ]
    live_v = verify_lean(
        REPO_ROOT / "lean" / "LabVerifyLean.lean",
        expected_decls=expected_theorems,
        timeout_s=120.0,
    )
    assert live_v.passed, f"{live_v.reason}: {live_v.diagnostics}"

    # 2. Standalone `.lean` `fuzzy_dag_protocol` DSL emission & live Lean 4.36.0 compilation across all 4 regimes
    vectors = _generate_random_fuzzy_dags(count=100, seed=20261216)
    py_verdicts = [verify_fuzzy_protocol_dag(d) for d in vectors]
    seen_statuses = {v.status for v in py_verdicts}
    assert seen_statuses == {
        VERDICT_NECESSARILY_SAFE,
        VERDICT_CORE_SAFE_NEEDS_NARROWING,
        VERDICT_EPISTEMIC_SENSOR_REQUIRED,
        VERDICT_NECESSARILY_UNSAFE,
    }

    # Steps 2-3 `import LabVerifyLean`; an unbuilt `lean/` checkout is a skip, not a failure.
    if not LAB_VERIFY_LEAN_OLEAN.is_file():
        if require_live:
            pytest.fail(f"REQUIRE_LIVE_LEAN=1 set, but {LAB_VERIFY_LEAN_OLEAN} is missing; run `lake build`")
        pytest.skip(
            f"{LAB_VERIFY_LEAN_OLEAN.relative_to(REPO_ROOT)} not built; run `cd lean && lake build` "
            "for the DSL compilation and parity steps"
        )

    for status in sorted(seen_statuses):
        rep_dag = next(d for d, v in zip(vectors, py_verdicts) if v.status == status)
        dsl_src = emit_fuzzy_dag_lean_module(rep_dag, def_name="repProtocolDag")
        assert "fuzzy_dag_protocol" in dsl_src
        ok_dsl, diag = verify_emitted_fuzzy_dag_lean(rep_dag, def_name="repProtocolDag")
        assert ok_dsl, f"Emitted Lean DSL failed for {status}:\n{diag}\nSource:\n{dsl_src}"

    # 3. 100/100 bit-exact batch differential parity against compiled `lab-verify-lean --batch-tsv`
    lean_verdicts = crosscheck_fuzzy_dag_lean_batch(vectors)
    assert len(lean_verdicts) == 100
    for idx, (vp, vl) in enumerate(zip(py_verdicts, lean_verdicts)):
        assert vp.status == vl.status, f"Vector {idx} status mismatch: Python={vp} vs Lean={vl}"
        assert vp.passed == vl.passed, f"Vector {idx} passed mismatch: Python={vp} vs Lean={vl}"
        if vp.status == VERDICT_NECESSARILY_SAFE:
            assert vp.preserved_slack_s == vl.preserved_slack_s
        elif vp.status == VERDICT_CORE_SAFE_NEEDS_NARROWING:
            assert vp.tail_rule == vl.tail_rule
        elif vp.status == VERDICT_EPISTEMIC_SENSOR_REQUIRED:
            assert vp.missing_sensor_id == vl.missing_sensor_id
            assert vp.blocked_step_id == vl.blocked_step_id
        else:
            assert vp.violation_rule == vl.violation_rule

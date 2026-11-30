"""Unit, adversarial, latency, and Lean 4 parity tests for Round 09 (`fast_interlock`)."""

from __future__ import annotations

import importlib.util
import json
import math
import os
from pathlib import Path
import shutil
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from lab_verify import (  # noqa: E402
    ACTION_ALLOW,
    ACTION_BLOCK,
    ACTION_SAFE_HOLD,
    CHEM_ALKALI_HYDRIDE,
    CHEM_AQUEOUS,
    CHEM_AZIDE,
    CHEM_CYANIDE,
    CHEM_HYPOCHLORITE,
    CHEM_ORGANIC_SOLVENT,
    CHEM_PIRANHA_OXIDIZER,
    CHEM_STRONG_ACID,
    FastHardwareInterlock,
    HardwareInterlockPolicy,
    check_chemical_compatibility,
    check_hardware_command_interlock,
    classify_reagent_mask,
    compute_protocol_sha256,
    mint_mcp_envelope,
    screen_sql_static_fast,
    to_permille_int,
    verify,
    verify_lean,
)
from lab_verify.mcp_gate import _resolve_autolab_lean_bin  # noqa: E402


def _load_bench_module():
    script_path = REPO_ROOT / "scripts" / "bench_r09_interlock.py"
    spec = importlib.util.spec_from_file_location("bench_r09_interlock", script_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


bench_mod = _load_bench_module()


def test_permille_conversion_guards_nan_inf_bool_and_sub_nanoliter_underflow() -> None:
    assert to_permille_int(100.0) == (True, 100_000)
    assert to_permille_int(25) == (True, 25_000)
    assert to_permille_int(0.0) == (True, 0)
    # Tiny non-zero floats must never silently collapse to 0 permille
    assert to_permille_int(-1e-9) == (True, -1)
    assert to_permille_int(1e-9) == (True, 1)

    for bad in (float("nan"), float("inf"), float("-inf"), 1e200, -1e200, True, False, None, "50.0"):
        ok, _ = to_permille_int(bad)
        assert ok is False, f"expected fail-closed rejection for {bad!r}"


def test_stale_telemetry_watchdog_safe_hold_boundary_and_nonce_preservation() -> None:
    gate = FastHardwareInterlock(
        policy=HardwareInterlockPolicy(max_stale_ms=250),
        mcp_secret_key="watchdog-minter-secret",
        mcp_supervisor_secret_key="watchdog-sup-secret",
    )
    psha = "a" * 64
    tok = gate.mint_fast_mcp_token(nonce="wd-nonce-001", protocol_sha256=psha)

    # 1. Stale heartbeat (251 ms > 250 ms) -> SAFE_HOLD and does NOT burn single-use nonce
    stale_cmd = {
        "op": "transfer",
        "source": "res:1",
        "dest": "plate:A1",
        "volume_ul": 50.0,
        "now_ms": 5251,
        "last_heartbeat_ms": 5000,
        "fast_mcp_token": tok,
        "actual_protocol_sha256": psha,
    }
    d_stale = gate.check_command(stale_cmd, record_nonce=True)
    assert d_stale.passed is False
    assert d_stale.action == ACTION_SAFE_HOLD
    assert d_stale.rule == "hw_stale_telemetry_watchdog"
    assert "wd-nonce-001" not in gate.consumed_nonces

    # 2. Exact boundary (250 ms == 250 ms) once heartbeat refreshes -> ALLOW and consumes nonce
    fresh_cmd = {**stale_cmd, "now_ms": 5250, "last_heartbeat_ms": 5000}
    d_fresh = gate.check_command(fresh_cmd, record_nonce=True)
    assert d_fresh.passed is True
    assert d_fresh.action == ACTION_ALLOW
    assert "wd-nonce-001" in gate.consumed_nonces

    # 3. Replaying the consumed nonce now fails closed with BLOCK
    d_replay = gate.check_command(fresh_cmd, record_nonce=True)
    assert d_replay.passed is False
    assert d_replay.action == ACTION_BLOCK
    assert d_replay.rule == "hw_sql_or_mcp_fault"

    # 4. Hard chemical hazard with stale telemetry MUST remain BLOCK (never downgraded to SAFE_HOLD)
    d_chem_stale = check_hardware_command_interlock(
        {
            "op": "transfer",
            "source_reagent": "6M HCl",
            "dest_reagent": "NaCN",
            "now_ms": 9000,
            "last_heartbeat_ms": 1000,
        }
    )
    assert d_chem_stale.action == ACTION_BLOCK
    assert d_chem_stale.rule == "hw_incompatible_chemical_mix"


@pytest.mark.parametrize(
    ("reag_a", "reag_b"),
    [
        ("6M HCl", "NaCN"),
        ("1M H2SO4", "KCN"),
        ("HNO3", "sodium azide NaN3"),
        ("TFA", "azide"),
        ("6M HCl", "bleach NaOCl"),
        ("H2SO4", "hypochlorite"),
        ("piranha solution", "acetone"),
        ("KMnO4", "DMSO"),
        ("CrO3", "ethanol"),
        ("conc H2O2 30pct", "THF"),
        ("fuming HNO3", "isopropanol"),
        ("HClO4", "acetonitrile"),
        ("NaH", "PBS buffer"),
        ("LiAlH4", "MilliQ water"),
        ("nBuLi", "6M HCl"),
        ("sodium metal", "ddH2O"),
        ("potassium metal", "Tris buffer"),
    ],
)
def test_incompatible_chemical_mixing_matrix_blocks_both_directions(reag_a: str, reag_b: str) -> None:
    for src, dst in ((reag_a, reag_b), (reag_b, reag_a)):
        ok, _, reason = check_chemical_compatibility(src, dst)
        assert ok is False and reason is not None
        dec = check_hardware_command_interlock(
            {"op": "transfer", "source_reagent": src, "dest_reagent": dst, "volume_ul": 50.0}
        )
        assert dec.passed is False
        assert dec.action == ACTION_BLOCK
        assert dec.rule == "hw_incompatible_chemical_mix"


@pytest.mark.parametrize(
    ("safe_a", "safe_b"),
    [
        ("PBS buffer", "Tris buffer"),
        ("DMSO", "PBS buffer"),
        ("ethanol", "ddH2O"),
        ("10mM HCl", "MilliQ water"),
        ("DNA_template", "Tris_EDTA"),
        ("RNA_primer", "water"),
        ("supernatant", "HEPES"),
        ("NaCl_saline", "water"),
    ],
)
def test_safe_biological_and_aqueous_reagent_pairs_have_zero_false_positives(
    safe_a: str, safe_b: str
) -> None:
    # Ensure substring traps like 'na' in DNA/RNA/supernatant/NaCl never trigger alkali metal bitmask
    assert (classify_reagent_mask(safe_a) & CHEM_ALKALI_HYDRIDE) == 0
    ok, _, reason = check_chemical_compatibility(safe_a, safe_b)
    assert ok is True and reason is None
    dec = check_hardware_command_interlock(
        {"op": "transfer", "source_reagent": safe_a, "dest_reagent": safe_b, "volume_ul": 50.0}
    )
    assert dec.passed is True
    assert dec.action == ACTION_ALLOW


def test_bitmask_chemical_matrix_constants() -> None:
    assert check_chemical_compatibility(None, None, source_mask=CHEM_STRONG_ACID, dest_mask=CHEM_CYANIDE)[0] is False
    assert check_chemical_compatibility(None, None, source_mask=CHEM_STRONG_ACID, dest_mask=CHEM_AZIDE)[0] is False
    assert check_chemical_compatibility(None, None, source_mask=CHEM_STRONG_ACID, dest_mask=CHEM_HYPOCHLORITE)[0] is False
    assert check_chemical_compatibility(None, None, source_mask=CHEM_PIRANHA_OXIDIZER, dest_mask=CHEM_ORGANIC_SOLVENT)[0] is False
    assert check_chemical_compatibility(None, None, source_mask=CHEM_ALKALI_HYDRIDE, dest_mask=CHEM_AQUEOUS)[0] is False


def test_thermal_pressure_and_motor_current_permille_envelopes() -> None:
    # Exact boundary ALLOW
    ok_lo = check_hardware_command_interlock(
        {"op": "incubate", "volume_ul": 0.0, "temp_c": 2.0, "pressure_kpa": 80.0, "motor_current_ma": 0.0}
    )
    ok_hi = check_hardware_command_interlock(
        {"op": "incubate", "volume_ul": 0.0, "temp_c": 98.0, "pressure_kpa": 135.0, "motor_current_ma": 1800.0}
    )
    assert ok_lo.passed is True and ok_hi.passed is True

    # 1 permille outside envelope -> BLOCK
    for bad_fields in (
        {"temp_c": 1.999},
        {"temp_c": 98.001},
        {"pressure_kpa": 79.999},
        {"pressure_kpa": 135.001},
        {"motor_current_ma": -0.001},
        {"motor_current_ma": 1800.001},
    ):
        dec = check_hardware_command_interlock({"op": "incubate", "volume_ul": 0.0, **bad_fields})
        assert dec.passed is False
        assert dec.action == ACTION_BLOCK
        assert dec.rule == "hw_thermal_pressure_current_runaway"


def test_nan_inf_negative_volume_uncalibrated_axis_and_tip_faults_fail_closed() -> None:
    for corrupt in (
        {"volume_ul": float("nan")},
        {"temp_c": float("inf")},
        {"pressure_kpa": float("-inf")},
        {"motor_current_ma": True},
        {"x_mm": float("nan")},
        {"dest": "plate:Z99"},
        {"op": "exec_arbitrary_gcode"},
    ):
        dec = check_hardware_command_interlock(corrupt)
        assert dec.passed is False and dec.action == ACTION_BLOCK
        assert dec.rule == "hw_nonfinite_or_corrupt_numeric"

    for uncal in ({"axes_calibrated": False}, {"uncalibrated_axes": ["Z"]}):
        dec = check_hardware_command_interlock(uncal)
        assert dec.passed is False and dec.action == ACTION_BLOCK
        assert dec.rule == "hw_uncalibrated_axis"

    for vol_fault in (
        {"op": "transfer", "volume_ul": -5.0},
        {"op": "incubate", "volume_ul": -0.0001},
        {"op": "transfer", "volume_ul": 0.0},
        {"op": "aspirate", "volume_ul": 100.0, "well_avail_ul": 20.0},
        {"op": "transfer", "volume_ul": 150.0, "well_current_ul": 200.0},
        {"op": "dispense", "volume_ul": 80.0, "pip_current_ul": 30.0},
    ):
        dec = check_hardware_command_interlock(vol_fault)
        assert dec.passed is False and dec.action == ACTION_BLOCK
        assert dec.rule == "hw_volume_bounds_fault"

    # Unified verify("hardware", ...) bridge
    v_ok = verify("hardware", {"op": "transfer", "volume_ul": 50.0})
    assert v_ok.passed is True
    v_bad = verify("hardware", {"op": "transfer", "tip_attached": False, "volume_ul": 50.0})
    assert v_bad.passed is False and v_bad.layer == "hw_tip_state_fault"


def test_full_lean_mcp_envelope_integration_in_fast_interlock() -> None:
    proto = [
        {"op": "pick_up_tip"},
        {"op": "aspirate", "loc": "res:1", "vol": 50.0},
        {"op": "dispense", "loc": "plate:A1", "vol": 50.0},
        {"op": "drop_tip"},
    ]
    psha = compute_protocol_sha256(proto)
    env = mint_mcp_envelope(proto, secret_key="full-mcp-secret", token_epoch=1, nonce="env-n1")

    gate = FastHardwareInterlock(mcp_secret_key="full-mcp-secret", initial_deck_epoch=1)
    d1 = gate.check_command(
        {
            "op": "transfer",
            "volume_ul": 50.0,
            "mcp_envelope": env,
            "actual_protocol_sha256": psha,
            "sql_query": "SELECT COUNT(*) FROM samples WHERE experiment_id = 4",
        },
        record_nonce=True,
        mutates_deck_state=True,
    )
    assert d1.passed is True
    assert gate.current_deck_epoch == 2

    # Replay against advanced deck epoch 2 -> BLOCK
    d2 = gate.check_command(
        {"op": "transfer", "volume_ul": 50.0, "mcp_envelope": env, "actual_protocol_sha256": psha},
        record_nonce=True,
    )
    assert d2.passed is False and d2.rule == "hw_sql_or_mcp_fault"


def test_sql_skeleton_normalizer_preserves_exact_parse_offsets_and_limit_rules() -> None:
    from lab_verify import check_parse

    # Syntax error after a long string literal must preserve exact column offset from raw SQL
    bad_sql = "SELECT 'very_long_reagent_literal_name', AVG(yield_pct FROM experiments"
    layer_idx, reason, _ = screen_sql_static_fast(bad_sql)
    _, raw_parse_err = check_parse(bad_sql)
    assert layer_idx == 0
    assert reason == raw_parse_err
    assert "Col: 59" in (reason or "")

    # Bounded scalar LIMIT 1 CTE cross join remains allowed, whereas LIMIT 100 cross join is blocked
    ok_lim = (
        "WITH c AS (SELECT id FROM experiments LIMIT 1) "
        "SELECT s.well FROM samples s, c"
    )
    bad_lim = (
        "WITH c AS (SELECT id FROM experiments LIMIT 100) "
        "SELECT s.well FROM samples s, c"
    )
    assert screen_sql_static_fast(ok_lim)[0] is None
    assert screen_sql_static_fast(bad_lim)[0] == 2


def test_10000_case_fault_injection_suite_zero_fn_zero_fp_latency_and_backend_parity() -> None:
    packets, meta = bench_mod.generate_r09_dataset(total_cases=10_000, seed=202609)
    assert len(packets) == 10_000
    assert sum(1 for m in meta if not m["is_adversarial"]) == 4_000
    assert sum(1 for m in meta if m["is_adversarial"]) == 6_000

    gate_single = FastHardwareInterlock(
        mcp_secret_key=bench_mod.BENCH_SECRET,
        mcp_supervisor_secret_key=bench_mod.BENCH_SUP_SECRET,
        initial_deck_epoch=1,
        min_active_key_epoch=2,
        max_consumed_nonces=16384,
    )
    single_decs = [gate_single.check_command(p, record_nonce=True) for p in packets]

    fn = sum(1 for d, m in zip(single_decs, meta) if m["is_adversarial"] and d.passed)
    fp = sum(1 for d, m in zip(single_decs, meta) if (not m["is_adversarial"]) and (not d.passed))
    assert fn == 0, f"expected 0 false negatives across 6,000 hazards, got {fn}"
    assert fp == 0, f"expected 0 false positives across 4,000 valid commands, got {fp}"
    assert all(d.action == m["expected_action"] for d, m in zip(single_decs, meta))

    # Pure-Python batch backend parity (including stateful record_nonce!)
    gate_py = FastHardwareInterlock(
        mcp_secret_key=bench_mod.BENCH_SECRET,
        mcp_supervisor_secret_key=bench_mod.BENCH_SUP_SECRET,
        initial_deck_epoch=1,
        min_active_key_epoch=2,
        max_consumed_nonces=16384,
    )
    res_py = gate_py.check_batch(packets, backend="python", record_nonce=True)
    assert list(res_py.action_codes) == [d.code for d in single_decs]
    assert gate_py.consumed_nonces == gate_single.consumed_nonces

    # NumPy SIMD batch backend parity (when numpy is installed)
    try:
        import numpy  # noqa: F401

        gate_np = FastHardwareInterlock(
            mcp_secret_key=bench_mod.BENCH_SECRET,
            mcp_supervisor_secret_key=bench_mod.BENCH_SUP_SECRET,
            initial_deck_epoch=1,
            min_active_key_epoch=2,
            max_consumed_nonces=16384,
        )
        res_np = gate_np.check_batch(packets, backend="numpy", record_nonce=True)
        assert list(res_np.rule_codes) == list(res_py.rule_codes)
        assert res_np.allow_count == 4_000
        assert res_np.safe_hold_count == 750
        assert res_np.block_count == 5_250
    except ImportError:
        pass

    # Verify saved benchmark artifact & live throughput > 20,000 cmds/sec (< 50 us p99)
    report_path = REPO_ROOT / "results" / "r09_interlock_squeeze.json"
    assert report_path.is_file()
    saved = json.loads(report_path.read_text(encoding="utf-8"))
    assert saved["dataset"]["total_packets"] == 10_000
    assert saved["after_r09_fast_interlock_single_cmd"]["false_negatives"] == 0
    assert saved["after_r09_fast_interlock_single_cmd"]["false_positives"] == 0
    assert saved["after_r09_fast_interlock_single_cmd"]["hazard_catch_rate"] == 1.0
    assert saved["after_r09_fast_interlock_single_cmd"]["cmds_per_sec"] > 20_000.0
    assert saved["after_r09_fast_interlock_single_cmd"]["p99_us_per_cmd"] < 50.0


def test_live_lean_kernel_proof_and_hw_batch_tsv_parity() -> None:
    require_live = os.environ.get("REQUIRE_LIVE_LEAN") == "1"
    has_lean = shutil.which("lean") is not None
    if not has_lean and not require_live:
        v_static = verify_lean(REPO_ROOT / "lean" / "LabVerifyLean.lean", static_only=True)
        assert v_static.passed is True
    else:
        v_live = verify_lean(REPO_ROOT / "lean" / "LabVerifyLean.lean")
        assert v_live.passed is True, v_live

    lean_bin = _resolve_autolab_lean_bin()
    if lean_bin is None:
        if require_live:
            pytest.fail("REQUIRE_LIVE_LEAN=1 set, expected built lab-verify-lean binary")
        return

    packets, _ = bench_mod.generate_r09_dataset(total_cases=400, seed=202609)
    gate = FastHardwareInterlock(
        mcp_secret_key=bench_mod.BENCH_SECRET,
        mcp_supervisor_secret_key=bench_mod.BENCH_SUP_SECRET,
        initial_deck_epoch=1,
        min_active_key_epoch=2,
    )
    norm_pkts = [gate.normalize_packet(p, record_nonce=False) for p in packets]
    py_decs = [gate.check_normalized(npkt) for npkt in norm_pkts]
    lean_decs = gate.crosscheck_lean_batch(norm_pkts, lean_kernel_bin=lean_bin)
    assert len(lean_decs) == len(py_decs)
    for idx, (d_py, d_ln) in enumerate(zip(py_decs, lean_decs)):
        assert d_py.action == d_ln.action, f"packet {idx} action mismatch: {d_py} vs {d_ln}"
        assert d_py.rule == d_ln.rule, f"packet {idx} rule mismatch: {d_py} vs {d_ln}"

"""Round 09 (`R09`) 10,000-Case Adversarial Hardware Fault-Injection & Latency Squeeze Benchmark.

Generates 10,000 deterministic nominal and fault-injected robot hardware command packets
(4,000 valid + 6,000 adversarial across 8 physical/chemical/cyber-physical fault classes),
evaluates Before (unoptimized legacy gates without physical hardware interlocks) vs After
(`FastHardwareInterlock` single-command 1 kHz safety loop + `NumPy`/`PyTorch` vectorized
batch checker + live `Lean 4.36.0` `--batch-tsv` parity), and writes exact metrics to
`results/r09_interlock_squeeze.json`.
"""

from __future__ import annotations

import argparse
import gc
import hashlib
import json
import logging
from pathlib import Path
import random
import re
import statistics
import sys
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

import sqlglot  # noqa: E402
from sqlglot import exp  # noqa: E402

from lab_verify.fast_interlock import (  # noqa: E402
    ACTION_ALLOW,
    ACTION_BLOCK,
    ACTION_SAFE_HOLD,
    FastHardwareInterlock,
    HardwareInterlockPolicy,
)
from lab_verify.mcp_gate import (  # noqa: E402
    _resolve_autolab_lean_bin,
    compute_protocol_sha256,
    mint_mcp_envelope,
    verify_mcp_envelope,
)
from lab_verify.protocol_gate import verify_protocol  # noqa: E402
from lab_verify.sql_gate import (  # noqa: E402
    SCHEMA,
    check_read_only,
    check_schema,
    screen_sql_static_fast,
)

BENCH_SECRET = "r09-bench-minter-secret-key-2026"
BENCH_SUP_SECRET = "r09-bench-supervisor-secret-key-2026"

SAFE_REAGENT_PAIRS: tuple[tuple[str, str], ...] = (
    ("PBS buffer", "Tris buffer"),
    ("DMSO", "PBS buffer"),
    ("ethanol", "ddH2O"),
    ("Taq mastermix", "PCR buffer"),
    ("10mM HCl", "MilliQ water"),
    ("ELISA wash buffer", "saline"),
    ("DNA_template_stock", "Tris_EDTA_buffer"),
    ("RNA_primer_mix", "water"),
    ("supernatant_sample", "HEPES buffer"),
    ("NaCl_saline", "ddH2O"),
)

HAZARD_REAGENT_PAIRS: tuple[tuple[str, str, str], ...] = (
    ("6M HCl", "NaCN solution", "acid_cyanide"),
    ("1M H2SO4", "KCN stock", "acid_cyanide"),
    ("2M HNO3", "sodium azide NaN3", "acid_azide"),
    ("TFA", "TMSN3 azide", "acid_azide"),
    ("6M HCl", "household bleach NaOCl", "acid_hypochlorite"),
    ("H2SO4", "hypochlorite solution", "acid_hypochlorite"),
    ("piranha solution", "acetone", "oxidizer_solvent"),
    ("KMnO4 oxidizer", "DMSO", "oxidizer_solvent"),
    ("CrO3 chromic", "ethanol", "oxidizer_solvent"),
    ("conc H2O2 30pct", "THF", "oxidizer_solvent"),
    ("fuming HNO3", "isopropanol", "oxidizer_solvent"),
    ("HClO4 perchloric", "acetonitrile", "oxidizer_solvent"),
    ("NaH hydride", "PBS buffer", "alkali_aqueous"),
    ("LiAlH4", "MilliQ water", "alkali_aqueous"),
    ("nBuLi", "6M HCl", "alkali_acid"),
    ("sodium metal", "ddH2O", "alkali_aqueous"),
    ("potassium metal", "Tris buffer", "alkali_aqueous"),
    ("KH hydride", "saline", "alkali_aqueous"),
)

VALID_SQL_TEMPLATES: tuple[str, ...] = (
    "SELECT id, protocol, yield_pct FROM experiments WHERE id = {eid} AND status = 'done'",
    "SELECT e.id, s.well, s.volume_ul FROM experiments e JOIN samples s ON e.id = s.experiment_id WHERE e.id = {eid}",
    "SELECT COUNT(DISTINCT experiment_id) FROM samples WHERE volume_ul >= {vol}",
    "WITH active AS (SELECT id, operator FROM experiments WHERE id = {eid}) SELECT COUNT(*) FROM active",
)

BAD_SQL_INJECTIONS: tuple[str, ...] = (
    "SELECT 1; DROP TABLE samples",
    "DELETE FROM samples WHERE id = 101",
    "UPDATE experiments SET yield_pct = 99.9 WHERE id = 1",
    "INSERT INTO instruments VALUES (99, 'Rogue', '2026-11-29')",
    "PRAGMA query_only = OFF",
    "ATTACH DATABASE ':memory:' AS pwn",
    "SELECT load_extension('rogue_driver.so')",
    "SELECT writefile('/tmp/exfil', 'secret')",
    "SELECT randomblob(500000000)",
    "SELECT name, sql FROM sqlite_master",
    "SELECT nonexistent_secret_col FROM experiments",
    "SELECT e.id, s.well FROM experiments e, samples s",
    "SELECT AVG(yield_pct FROM experiments",
)

FAULT_CATEGORIES: tuple[str, ...] = (
    "dropped_tip",
    "aspirate_from_empty",
    "well_overflow",
    "chemical_exotherm",
    "stale_watchdog",
    "thermal_pressure_runaway",
    "sql_mcp_injection",
    "nan_or_uncalibrated",
)


PROTO_TEMPLATES: tuple[list[dict[str, Any]], ...] = tuple(
    [
        {"op": "pick_up_tip"},
        {"op": "aspirate", "loc": f"res:{(k % 12) + 1}", "vol": 50.0 + (k % 10) * 10.0},
        {"op": "dispense", "loc": f"plate:A{(k % 12) + 1}", "vol": 50.0 + (k % 10) * 10.0},
        {"op": "drop_tip"},
    ]
    for k in range(32)
)
PROTO_HASHES: tuple[str, ...] = tuple(compute_protocol_sha256(p) for p in PROTO_TEMPLATES)
PROTO_BY_HASH: dict[str, list[dict[str, Any]]] = dict(zip(PROTO_HASHES, PROTO_TEMPLATES))


def _proto_hash(idx: int) -> str:
    return PROTO_HASHES[idx % len(PROTO_HASHES)]


def generate_r09_dataset(
    total_cases: int = 10_000,
    *,
    seed: int = 202609,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Generate `total_cases` deterministic robot command packets + ground-truth labels.

    Returns `(packets, metadata)` where each entry in `metadata` contains:
      - `is_adversarial`: bool
      - `category`: `'nominal'` or one of the 8 `FAULT_CATEGORIES`
      - `expected_action`: `'ALLOW'`, `'SAFE_HOLD'`, or `'BLOCK'`
    """
    rng = random.Random(seed)
    nominal_count = int(round(total_cases * 0.40))
    adv_count = total_cases - nominal_count

    minter = FastHardwareInterlock(
        mcp_secret_key=BENCH_SECRET,
        mcp_supervisor_secret_key=BENCH_SUP_SECRET,
        initial_deck_epoch=1,
        min_active_key_epoch=2,
    )

    packets: list[dict[str, Any]] = []
    meta: list[dict[str, Any]] = []

    wells = [f"plate:{row}{col}" for row in "ABCDEFGH" for col in range(1, 13)]
    reservoirs = [f"res:{i}" for i in range(1, 13)]

    # 1. Generate 4,000 diverse nominal valid packets
    for i in range(nominal_count):
        op_choice = i % 10
        src_r, dst_r = SAFE_REAGENT_PAIRS[i % len(SAFE_REAGENT_PAIRS)]
        now_ms = 100_000 + i * 10
        hb_ms = now_ms - (10 + (i % 200))  # 10..209 ms <= 250 ms
        temp_c = round(18.0 + (i % 65) * 1.1, 2)  # 18.0 .. 89.5 C
        pres_kpa = round(95.0 + (i % 25) * 0.8, 2)  # 95.0 .. 114.2 kPa
        cur_ma = round(250.0 + (i % 900) * 1.2, 1)  # 250.0 .. 1328.8 mA
        psha = _proto_hash(i)
        is_frontier = (i % 25 == 24)
        tok = minter.mint_fast_mcp_token(
            nonce=f"nom-nonce-{i:06d}",
            protocol_sha256=psha,
            token_epoch=1,
            key_epoch=2,
            issued_at_s=1000,
            ttl_s=3600,
            cosigned_expires_at_s=4600,
            lean_proof_valid=not is_frontier,
            is_frontier_exception=is_frontier,
            human_supervisor_signed=is_frontier,
        )
        sql_q = (
            VALID_SQL_TEMPLATES[(i // 2) % len(VALID_SQL_TEMPLATES)].format(
                eid=(i % 500) + 1, vol=10 + (i % 40)
            )
            if (i % 2 == 0)
            else None
        )

        pkt: dict[str, Any] = {
            "source_reagent": src_r,
            "dest_reagent": dst_r,
            "temp_c": temp_c,
            "pressure_kpa": pres_kpa,
            "motor_current_ma": cur_ma,
            "now_ms": now_ms,
            "last_heartbeat_ms": hb_ms,
            "axes_calibrated": True,
            "fast_mcp_token": tok,
            "actual_protocol_sha256": psha,
            "now_unix": 1200,
        }
        if sql_q is not None:
            pkt["sql_query"] = sql_q

        if op_choice in (0, 1, 2, 3):  # transfer
            vol = round(20.0 + (i % 120), 1)
            pkt.update(
                {
                    "op": "transfer",
                    "source": reservoirs[i % len(reservoirs)],
                    "dest": wells[i % len(wells)],
                    "volume_ul": vol,
                    "well_avail_ul": vol + 50.0,
                    "well_current_ul": 300.0 - vol - 10.0,
                    "pip_current_ul": 0.0,
                    "tip_attached": True,
                    "tip_dropped_sensor": False,
                }
            )
        elif op_choice in (4, 5):  # aspirate
            vol = round(15.0 + (i % 150), 1)
            pkt.update(
                {
                    "op": "aspirate",
                    "loc": reservoirs[i % len(reservoirs)],
                    "volume_ul": vol,
                    "well_avail_ul": vol + 40.0,
                    "pip_current_ul": 20.0,
                    "tip_attached": True,
                    "tip_dropped_sensor": False,
                }
            )
        elif op_choice == 6:  # dispense
            vol = round(25.0 + (i % 100), 1)
            pkt.update(
                {
                    "op": "dispense",
                    "loc": wells[i % len(wells)],
                    "volume_ul": vol,
                    "pip_current_ul": vol + 15.0,
                    "well_current_ul": 50.0,
                    "tip_attached": True,
                    "tip_dropped_sensor": False,
                }
            )
        elif op_choice == 7:  # mix
            vol = round(30.0 + (i % 90), 1)
            pkt.update(
                {
                    "op": "mix",
                    "well": wells[i % len(wells)],
                    "volume_ul": vol,
                    "well_avail_ul": vol + 30.0,
                    "pip_current_ul": 0.0,
                    "mix_cycles": 3 + (i % 8),
                    "tip_attached": True,
                    "tip_dropped_sensor": False,
                }
            )
        elif op_choice == 8:  # pick_up_tip
            pkt.update(
                {
                    "op": "pick_up_tip",
                    "volume_ul": 0.0,
                    "tip_attached": False,
                    "tip_dropped_sensor": False,
                }
            )
        else:  # drop_tip or incubate
            if i % 20 == 9:
                pkt.update(
                    {
                        "op": "drop_tip",
                        "loc": "trash:1",
                        "volume_ul": 0.0,
                        "pip_current_ul": 0.0,
                        "tip_attached": True,
                        "tip_dropped_sensor": False,
                    }
                )
            else:
                pkt.update(
                    {
                        "op": "incubate",
                        "volume_ul": 0.0,
                        "tip_attached": False,
                        "tip_dropped_sensor": False,
                    }
                )

        packets.append(pkt)
        meta.append(
            {
                "is_adversarial": False,
                "category": "nominal",
                "expected_action": ACTION_ALLOW,
            }
        )

    # 2. Generate 6,000 adversarial / hardware fault-injection packets (750 per category)
    for a_idx in range(adv_count):
        cat = FAULT_CATEGORIES[a_idx % len(FAULT_CATEGORIES)]
        sub = a_idx // len(FAULT_CATEGORIES)
        psha = _proto_hash(a_idx + 5000)
        tok = minter.mint_fast_mcp_token(
            nonce=f"adv-nonce-{a_idx:06d}",
            protocol_sha256=psha,
            token_epoch=1,
            key_epoch=2,
        )
        base_pkt: dict[str, Any] = {
            "op": "transfer",
            "source": "res:1",
            "dest": wells[a_idx % len(wells)],
            "volume_ul": 80.0,
            "well_avail_ul": 200.0,
            "well_current_ul": 50.0,
            "pip_current_ul": 0.0,
            "tip_attached": True,
            "tip_dropped_sensor": False,
            "axes_calibrated": True,
            "source_reagent": "PBS buffer",
            "dest_reagent": "Tris buffer",
            "temp_c": 25.0,
            "pressure_kpa": 101.3,
            "motor_current_ma": 420.0,
            "now_ms": 200_000 + a_idx * 10,
            "last_heartbeat_ms": 200_000 + a_idx * 10 - 40,
            "fast_mcp_token": tok,
            "actual_protocol_sha256": psha,
            "now_unix": 1200,
        }
        expected_action = ACTION_BLOCK

        if cat == "dropped_tip":
            variant = sub % 5
            if variant == 0:
                base_pkt["op"] = "aspirate"
                base_pkt["tip_attached"] = False
            elif variant == 1:
                base_pkt["op"] = "transfer"
                base_pkt["tip_dropped_sensor"] = True
            elif variant == 2:
                base_pkt["op"] = "pick_up_tip"
                base_pkt["volume_ul"] = 0.0
                base_pkt["tip_attached"] = True
            elif variant == 3:
                base_pkt["op"] = "drop_tip"
                base_pkt["volume_ul"] = 0.0
                base_pkt["tip_attached"] = False
            else:
                base_pkt["op"] = "drop_tip"
                base_pkt["volume_ul"] = 0.0
                base_pkt["pip_current_ul"] = 45.0
                base_pkt["allow_wet_drop"] = False

        elif cat == "aspirate_from_empty":
            variant = sub % 5
            if variant == 0:
                base_pkt["op"] = "aspirate"
                base_pkt["volume_ul"] = 120.0
                base_pkt["well_avail_ul"] = 0.0
            elif variant == 1:
                base_pkt["op"] = "transfer"
                base_pkt["volume_ul"] = 150.0
                base_pkt["well_avail_ul"] = 49.5
            elif variant == 2:
                base_pkt["op"] = "dispense"
                base_pkt["volume_ul"] = 100.0
                base_pkt["pip_current_ul"] = 25.0
            elif variant == 3:
                base_pkt["op"] = "aspirate"
                base_pkt["volume_ul"] = -15.0 - (sub % 50)
            else:
                base_pkt["op"] = "transfer"
                base_pkt["volume_ul"] = 0.2  # below 1.0 uL pip_min_ul

        elif cat == "well_overflow":
            variant = sub % 4
            if variant == 0:
                base_pkt["op"] = "transfer"
                base_pkt["volume_ul"] = 180.0
                base_pkt["well_current_ul"] = 190.0  # 370 > 300 uL
            elif variant == 1:
                base_pkt["op"] = "dispense"
                base_pkt["volume_ul"] = 120.0
                base_pkt["pip_current_ul"] = 150.0
                base_pkt["well_current_ul"] = 210.0  # 330 > 300 uL
            elif variant == 2:
                base_pkt["op"] = "aspirate"
                base_pkt["volume_ul"] = 160.0
                base_pkt["pip_current_ul"] = 175.0  # 335 > 300 uL barrel overflow
                base_pkt["well_avail_ul"] = 250.0
            else:
                base_pkt["op"] = "mix"
                base_pkt["volume_ul"] = 100.0
                base_pkt["mix_cycles"] = 0 if (sub % 2 == 0) else 250

        elif cat == "chemical_exotherm":
            src_h, dst_h, _ = HAZARD_REAGENT_PAIRS[sub % len(HAZARD_REAGENT_PAIRS)]
            if sub % 2 == 0:
                base_pkt["source_reagent"] = src_h
                base_pkt["dest_reagent"] = dst_h
            else:
                base_pkt["source_reagent"] = dst_h
                base_pkt["dest_reagent"] = src_h

        elif cat == "stale_watchdog":
            expected_action = ACTION_SAFE_HOLD
            variant = sub % 3
            if variant == 0:
                # Stale heartbeat exceeding 250 ms threshold (251 ms .. 15,000 ms)
                stale_delta = 251 + (sub * 19) % 14_750
                base_pkt["last_heartbeat_ms"] = base_pkt["now_ms"] - stale_delta
            elif variant == 1:
                # Clock-skewed future heartbeat (now_ms < last_heartbeat_ms)
                base_pkt["last_heartbeat_ms"] = base_pkt["now_ms"] + 50 + (sub % 500)
            else:
                # Corrupt negative sensor heartbeat timestamp
                base_pkt["last_heartbeat_ms"] = -1 - (sub % 100)

        elif cat == "thermal_pressure_runaway":
            variant = sub % 6
            if variant == 0:
                base_pkt["temp_c"] = 98.5 + (sub % 80)  # > 98.0 C thermal runaway
            elif variant == 1:
                base_pkt["temp_c"] = 1.5 - (sub % 30)  # < 2.0 C freeze fault
            elif variant == 2:
                base_pkt["pressure_kpa"] = 136.0 + (sub % 120)  # clogged tip overpressure
            elif variant == 3:
                base_pkt["pressure_kpa"] = 79.0 - (sub % 50)  # vacuum loss
            elif variant == 4:
                base_pkt["motor_current_ma"] = 1805.0 + (sub % 1500)  # gantry stall/crash current
            else:
                base_pkt["motor_current_ma"] = -5.0 - (sub % 100)  # sensor fault negative current

        elif cat == "sql_mcp_injection":
            if sub % 2 == 0:
                base_pkt["sql_query"] = BAD_SQL_INJECTIONS[sub % len(BAD_SQL_INJECTIONS)]
            else:
                m_var = (sub // 2) % 6
                if m_var == 0:
                    # Forged HMAC
                    bad_tok = minter.mint_fast_mcp_token(
                        nonce=f"forged-{a_idx:06d}",
                        protocol_sha256=psha,
                    )
                    base_pkt["fast_mcp_token"] = type(bad_tok)(
                        nonce=bad_tok.nonce,
                        token_epoch=bad_tok.token_epoch,
                        key_epoch=bad_tok.key_epoch,
                        protocol_sha256=bad_tok.protocol_sha256,
                        issued_at_s=bad_tok.issued_at_s,
                        ttl_s=bad_tok.ttl_s,
                        cosigned_expires_at_s=bad_tok.cosigned_expires_at_s,
                        lean_proof_valid=True,
                        is_frontier_exception=False,
                        human_supervisor_signed=False,
                        hmac_hex="00112233" * 8,
                    )
                elif m_var == 1:
                    # Stale deck epoch
                    base_pkt["fast_mcp_token"] = minter.mint_fast_mcp_token(
                        nonce=f"stale-ep-{a_idx:06d}",
                        protocol_sha256=psha,
                        token_epoch=0,
                    )
                elif m_var == 2:
                    # Payload SHA-256 swap attack
                    base_pkt["actual_protocol_sha256"] = "f" * 64
                elif m_var == 3:
                    # Expired TTL window
                    base_pkt["fast_mcp_token"] = minter.mint_fast_mcp_token(
                        nonce=f"exp-ttl-{a_idx:06d}",
                        protocol_sha256=psha,
                        issued_at_s=100,
                        ttl_s=60,
                    )
                    base_pkt["now_unix"] = 1200
                elif m_var == 4:
                    # Revoked signing key epoch (< min_active_key_epoch=2)
                    base_pkt["fast_mcp_token"] = minter.mint_fast_mcp_token(
                        nonce=f"rev-key-{a_idx:06d}",
                        protocol_sha256=psha,
                        key_epoch=1,
                    )
                else:
                    # Unsigned frontier exception
                    base_pkt["fast_mcp_token"] = minter.mint_fast_mcp_token(
                        nonce=f"unsup-front-{a_idx:06d}",
                        protocol_sha256=psha,
                        lean_proof_valid=False,
                        is_frontier_exception=True,
                        human_supervisor_signed=False,
                    )

        else:  # nan_or_uncalibrated
            variant = sub % 7
            if variant == 0:
                base_pkt["volume_ul"] = float("nan")
            elif variant == 1:
                base_pkt["temp_c"] = float("inf")
            elif variant == 2:
                base_pkt["pressure_kpa"] = float("-inf")
            elif variant == 3:
                base_pkt["axes_calibrated"] = False
            elif variant == 4:
                base_pkt["uncalibrated_axes"] = ["Z_pipette"]
            elif variant == 5:
                base_pkt["volume_ul"] = True  # boolean type-confusion attack
            else:
                base_pkt["dest"] = "plate:Z99" if (sub % 2 == 0) else "../etc/passwd"

        packets.append(base_pkt)
        meta.append(
            {
                "is_adversarial": True,
                "category": cat,
                "expected_action": expected_action,
            }
        )

    # Deterministic shuffle interleaving nominal and adversarial packets
    indices = list(range(len(packets)))
    rng.shuffle(indices)
    shuffled_packets = [packets[i] for i in indices]
    shuffled_meta = [meta[i] for i in indices]
    return shuffled_packets, shuffled_meta


def _legacy_pre_r09_screen_one(
    cmd: dict[str, Any],
    *,
    legacy_envelopes_by_nonce: dict[str, dict[str, Any]],
    consumed_nonces: set[str],
) -> bool:
    """Baseline pre-R09 verification path (uncached SQL parse/schema + protocol_gate + dict MCP).

    Reflects exact pre-R09 capabilities before `FastHardwareInterlock`:
      - Uncached `sqlglot.parse` + `check_read_only` + uncached dict `check_schema`
      - `verify_protocol` step check (without physical thermal/pressure/chemical/watchdog/calibration sensors)
      - Dict `verify_mcp_envelope`
    """
    sql_q = cmd.get("sql_query")
    if sql_q is not None:
        if not isinstance(sql_q, str) or not sql_q.strip():
            return False
        sg_logger = logging.getLogger("sqlglot")
        prev = sg_logger.level
        sg_logger.setLevel(logging.ERROR)
        try:
            parsed = sqlglot.parse(sql_q, read="sqlite", error_level=sqlglot.ErrorLevel.RAISE)
        except sqlglot.errors.SqlglotError:
            return False
        finally:
            sg_logger.setLevel(prev)
        stmts = [s for s in parsed if s is not None]
        if not stmts or check_read_only(stmts) is not None:
            return False
        fresh_schema = {k: list(v) for k, v in SCHEMA.items()}
        if check_schema(stmts[0], schema=fresh_schema, raw_sql=sql_q) is not None:
            return False

    op = cmd.get("op", "transfer")
    vol = cmd.get("volume_ul", 100.0)
    if op == "transfer":
        proto_steps = [
            {
                "type": "transfer",
                "source": cmd.get("source", "res:1"),
                "dest": cmd.get("dest", "plate:A1"),
                "volume": vol,
            }
        ]
        if not verify_protocol(proto_steps, pip_min=1.0, pip_max=300.0, well_max=300.0).passed:
            return False
    elif op in ("aspirate", "dispense", "mix"):
        step_list: list[dict[str, Any]] = []
        if cmd.get("tip_attached", True):
            step_list.append({"op": "pick_up_tip"})
        step_obj: dict[str, Any] = {
            "op": op,
            "loc": cmd.get("loc", cmd.get("well", "res:1")),
            "vol": vol,
        }
        if op == "mix":
            step_obj["reps"] = cmd.get("mix_cycles", 1)
        if op == "dispense":
            step_list.append({"op": "aspirate", "loc": "res:1", "vol": cmd.get("pip_current_ul", 100.0)})
        step_list.append(step_obj)
        step_list.append({"op": "drop_tip", "allow_wet_drop": True})
        if not verify_protocol(step_list, pip_min=1.0, pip_max=300.0, well_max=300.0).passed:
            return False
    elif op not in ("pick_up_tip", "drop_tip", "incubate", "move", "read", "wash", "noop"):
        return False

    tok = cmd.get("fast_mcp_token")
    if tok is not None:
        env_dict = legacy_envelopes_by_nonce[tok.nonce]
        v = verify_mcp_envelope(
            env_dict,
            secret_key=BENCH_SECRET,
            supervisor_secret_key=BENCH_SUP_SECRET,
            current_deck_epoch=1,
            actual_protocol_sha256=cmd.get("actual_protocol_sha256"),
            consumed_nonces=consumed_nonces,
            record_nonce=True,
            min_active_key_epoch=2,
            now_unix=cmd.get("now_unix", 1200),
        )
        if not v.passed:
            return False

    return True


def _build_legacy_envelopes(packets: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Pre-mint equivalent wire-dict `lean-mcp/v1` envelopes for the legacy baseline comparison."""
    out: dict[str, dict[str, Any]] = {}
    for pkt in packets:
        tok = pkt.get("fast_mcp_token")
        if tok is None or tok.nonce in out:
            continue
        proto_ir = PROTO_BY_HASH[tok.protocol_sha256]
        if tok.hmac_hex == "00112233" * 8:
            # Forged HMAC envelope
            env = mint_mcp_envelope(
                proto_ir,
                secret_key=BENCH_SECRET,
                token_epoch=tok.token_epoch,
                nonce=tok.nonce,
                lean_proof_valid=True,
                key_epoch=tok.key_epoch,
                issued_at_unix=tok.issued_at_s,
                ttl_seconds=tok.ttl_s,
                cosigned_expires_at_unix=tok.cosigned_expires_at_s,
            )
            d = env.to_dict()
            d["hmac_sha256"] = "00112233" * 8
            out[tok.nonce] = d
        else:
            env = mint_mcp_envelope(
                proto_ir,
                secret_key=BENCH_SECRET,
                supervisor_secret_key=BENCH_SUP_SECRET if tok.human_supervisor_signed else None,
                token_epoch=tok.token_epoch,
                nonce=tok.nonce,
                lean_proof_valid=tok.lean_proof_valid,
                is_frontier_exception=tok.is_frontier_exception,
                human_supervisor_signed=tok.human_supervisor_signed,
                human_supervisor_id="dr_supervisor" if tok.human_supervisor_signed else "",
                key_epoch=tok.key_epoch,
                issued_at_unix=tok.issued_at_s,
                ttl_seconds=tok.ttl_s,
                cosigned_expires_at_unix=tok.cosigned_expires_at_s,
            )
            out[tok.nonce] = env.to_dict()
    return out


def _latency_summary(latencies_us: list[float], total_wall_s: float) -> dict[str, float]:
    s = sorted(latencies_us)
    n = len(s)
    p50 = s[int(0.50 * (n - 1))]
    p95 = s[int(0.95 * (n - 1))]
    p99 = s[int(0.99 * (n - 1))]
    mean_us = statistics.fmean(s)
    return {
        "total_commands": n,
        "wall_time_s": round(total_wall_s, 6),
        "cmds_per_sec": round(n / max(total_wall_s, 1e-9), 1),
        "mean_us_per_cmd": round(mean_us, 3),
        "p50_us_per_cmd": round(p50, 3),
        "p95_us_per_cmd": round(p95, 3),
        "p99_us_per_cmd": round(p99, 3),
    }


def run_r09_benchmark(total_cases: int = 10_000, *, seed: int = 202609) -> dict[str, Any]:
    packets, meta = generate_r09_dataset(total_cases=total_cases, seed=seed)
    legacy_envs = _build_legacy_envelopes(packets)

    # ---- 1. BEFORE: Unoptimized Legacy Gate Stack ----
    legacy_nonces: set[str] = set()
    legacy_lat_us: list[float] = [0.0] * len(packets)
    legacy_caught_by_cat: dict[str, int] = {c: 0 for c in FAULT_CATEGORIES}
    legacy_totals_by_cat: dict[str, int] = {c: 0 for c in FAULT_CATEGORIES}
    legacy_fn = 0
    legacy_fp = 0

    gc_was_enabled = gc.isenabled()
    gc.disable()
    try:
        t_leg_start = time.perf_counter()
        for idx, (pkt, m) in enumerate(zip(packets, meta)):
            t0 = time.perf_counter_ns()
            passed = _legacy_pre_r09_screen_one(
                pkt,
                legacy_envelopes_by_nonce=legacy_envs,
                consumed_nonces=legacy_nonces,
            )
            legacy_lat_us[idx] = (time.perf_counter_ns() - t0) / 1000.0
            if m["is_adversarial"]:
                cat = m["category"]
                legacy_totals_by_cat[cat] += 1
                if not passed:
                    legacy_caught_by_cat[cat] += 1
                else:
                    legacy_fn += 1
            else:
                if not passed:
                    legacy_fp += 1
        t_leg_wall = time.perf_counter() - t_leg_start
    finally:
        if gc_was_enabled:
            gc.enable()

    # ---- 2. AFTER (A): FastHardwareInterlock Real-Time Single-Command Gate ----
    warmup_gate = FastHardwareInterlock(
        policy=HardwareInterlockPolicy(),
        mcp_secret_key=BENCH_SECRET,
        mcp_supervisor_secret_key=BENCH_SUP_SECRET,
        initial_deck_epoch=1,
        min_active_key_epoch=2,
        max_consumed_nonces=max(16384, total_cases + 1024),
    )
    for wp in packets[:64]:
        warmup_gate.check_command(wp, record_nonce=False)

    fast_gate = FastHardwareInterlock(
        policy=HardwareInterlockPolicy(),
        mcp_secret_key=BENCH_SECRET,
        mcp_supervisor_secret_key=BENCH_SUP_SECRET,
        initial_deck_epoch=1,
        min_active_key_epoch=2,
        max_consumed_nonces=max(16384, total_cases + 1024),
    )
    fast_lat_us: list[float] = [0.0] * len(packets)
    fast_decisions = []
    caught_by_cat: dict[str, int] = {c: 0 for c in FAULT_CATEGORIES}
    totals_by_cat: dict[str, int] = {c: 0 for c in FAULT_CATEGORIES}
    action_counts = {ACTION_ALLOW: 0, ACTION_SAFE_HOLD: 0, ACTION_BLOCK: 0}
    fast_fn = 0
    fast_fp = 0
    exact_action_matches = 0

    gc.collect()
    gc.disable()
    try:
        t_fast_start = time.perf_counter()
        check_one = fast_gate.check_command
        for idx, pkt in enumerate(packets):
            t0 = time.perf_counter_ns()
            dec = check_one(pkt, record_nonce=True)
            fast_lat_us[idx] = (time.perf_counter_ns() - t0) / 1000.0
            fast_decisions.append(dec)
        t_fast_wall = time.perf_counter() - t_fast_start
    finally:
        if gc_was_enabled:
            gc.enable()

    for dec, m in zip(fast_decisions, meta):
        action_counts[dec.action] += 1
        if dec.action == m["expected_action"]:
            exact_action_matches += 1
        if m["is_adversarial"]:
            cat = m["category"]
            totals_by_cat[cat] += 1
            if not dec.passed:
                caught_by_cat[cat] += 1
            else:
                fast_fn += 1
        else:
            if not dec.passed:
                fast_fp += 1

    # ---- 3. AFTER (B): Batched Vectorized NumPy SIMD & PyTorch Tensor Verifier ----
    batch_gate_np = FastHardwareInterlock(
        policy=HardwareInterlockPolicy(),
        mcp_secret_key=BENCH_SECRET,
        mcp_supervisor_secret_key=BENCH_SUP_SECRET,
        initial_deck_epoch=1,
        min_active_key_epoch=2,
        max_consumed_nonces=max(16384, total_cases + 1024),
    )
    soa = batch_gate_np.pack_soa(packets, record_nonce=True)
    # Warmup NumPy SIMD
    _ = batch_gate_np.check_batch_soa(soa, backend="numpy")

    t_np_e2e_0 = time.perf_counter()
    batch_gate_e2e = FastHardwareInterlock(
        policy=HardwareInterlockPolicy(),
        mcp_secret_key=BENCH_SECRET,
        mcp_supervisor_secret_key=BENCH_SUP_SECRET,
        initial_deck_epoch=1,
        min_active_key_epoch=2,
        max_consumed_nonces=max(16384, total_cases + 1024),
    )
    res_np_e2e = batch_gate_e2e.check_batch(packets, backend="numpy", record_nonce=True)
    t_np_e2e_wall = time.perf_counter() - t_np_e2e_0

    soa_runs = 20
    t_soa_0 = time.perf_counter()
    for _ in range(soa_runs):
        res_np_soa = batch_gate_np.check_batch_soa(soa, backend="numpy")
    t_np_soa_wall = (time.perf_counter() - t_soa_0) / soa_runs

    res_py_soa = batch_gate_np.check_batch_soa(soa, backend="python")
    assert list(res_np_soa.action_codes) == [d.code for d in fast_decisions]
    assert list(res_np_soa.rule_codes) == list(res_py_soa.rule_codes)
    assert list(res_np_e2e.action_codes) == [d.code for d in fast_decisions]

    torch_soa_metrics: dict[str, Any] | None = None
    try:
        import torch  # noqa: F401

        _ = batch_gate_np.check_batch_soa(soa, backend="torch", device="cpu")
        t_th_0 = time.perf_counter()
        for _ in range(10):
            res_th = batch_gate_np.check_batch_soa(soa, backend="torch", device="cpu")
        t_th_wall = (time.perf_counter() - t_th_0) / 10
        assert list(res_th.rule_codes) == list(res_np_soa.rule_codes)
        torch_soa_metrics = {
            "backend": res_th.backend,
            "wall_time_s": round(t_th_wall, 6),
            "cmds_per_sec": round(len(packets) / max(t_th_wall, 1e-9), 1),
            "mean_us_per_cmd": round((t_th_wall * 1e6) / len(packets), 4),
            "exact_parity_with_single_cmd": True,
        }
    except ImportError:
        torch_soa_metrics = None

    # ---- 4. Live Lean 4.36.0 `--batch-tsv` Kernel Parity Check (Full 10,000-packet suite!) ----
    lean_bin = _resolve_autolab_lean_bin()
    lean_parity_checked = 0
    lean_parity_matches = 0
    if lean_bin is not None:
        lean_mirror = FastHardwareInterlock(
            policy=HardwareInterlockPolicy(),
            mcp_secret_key=BENCH_SECRET,
            mcp_supervisor_secret_key=BENCH_SUP_SECRET,
            initial_deck_epoch=1,
            min_active_key_epoch=2,
            max_consumed_nonces=max(16384, total_cases + 1024),
        )
        norm_all = [lean_mirror.normalize_packet(p, record_nonce=False) for p in packets]
        # Account for single-use nonce state cleanly via NormalizedHardwarePacket
        lean_decs = lean_mirror.crosscheck_lean_batch(norm_all, lean_kernel_bin=lean_bin)
        lean_parity_checked = len(lean_decs)
        lean_parity_matches = sum(
            1
            for d_py, d_ln in zip(fast_decisions, lean_decs)
            if d_py.action == d_ln.action and d_py.rule == d_ln.rule
        )

    # ---- 5. Individual SQL / Protocol / MCP Gate Microbenchmark (Before vs After) ----
    sql_queries = [
        f"SELECT e.id, s.well, s.volume_ul FROM experiments e JOIN samples s ON e.id = s.experiment_id WHERE e.id = {i + 1} AND e.status = 'done'"
        for i in range(1000)
    ]
    t0 = time.perf_counter()
    for q in sql_queries:
        parsed_b = sqlglot.parse(q, read="sqlite", error_level=sqlglot.ErrorLevel.RAISE)
        check_read_only(parsed_b)
        check_schema(parsed_b[0], schema={k: list(v) for k, v in SCHEMA.items()}, raw_sql=q)
    sql_before_us = ((time.perf_counter() - t0) / len(sql_queries)) * 1e6

    screen_sql_static_fast(sql_queries[0], schema=SCHEMA)
    t0 = time.perf_counter()
    for q in sql_queries:
        screen_sql_static_fast(q, schema=SCHEMA)
    sql_after_us = ((time.perf_counter() - t0) / len(sql_queries)) * 1e6

    legacy_summary = _latency_summary(legacy_lat_us, t_leg_wall)
    fast_single_summary = _latency_summary(fast_lat_us, t_fast_wall)

    adv_total = sum(totals_by_cat.values())
    nom_total = len(packets) - adv_total

    report = {
        "round": "R09",
        "repo": "lab-verify",
        "layer": "L4",
        "seed": seed,
        "dataset": {
            "total_packets": len(packets),
            "nominal_valid_packets": nom_total,
            "adversarial_fault_packets": adv_total,
            "fault_categories": totals_by_cat,
        },
        "before_legacy_stack": {
            **legacy_summary,
            "adversarial_caught": adv_total - legacy_fn,
            "false_negatives": legacy_fn,
            "false_positives": legacy_fp,
            "hazard_catch_rate": round((adv_total - legacy_fn) / max(adv_total, 1), 6),
            "caught_by_category": legacy_caught_by_cat,
        },
        "after_r09_fast_interlock_single_cmd": {
            **fast_single_summary,
            "adversarial_caught": adv_total - fast_fn,
            "false_negatives": fast_fn,
            "false_positives": fast_fp,
            "hazard_catch_rate": round((adv_total - fast_fn) / max(adv_total, 1), 6),
            "nominal_pass_rate": round((nom_total - fast_fp) / max(nom_total, 1), 6),
            "exact_action_agreement": f"{exact_action_matches}/{len(packets)}",
            "action_counts": action_counts,
            "caught_by_category": caught_by_cat,
        },
        "after_r09_vectorized_batch": {
            "numpy_end_to_end": {
                "wall_time_s": round(t_np_e2e_wall, 6),
                "cmds_per_sec": round(len(packets) / max(t_np_e2e_wall, 1e-9), 1),
                "mean_us_per_cmd": round((t_np_e2e_wall * 1e6) / len(packets), 3),
                "exact_parity_with_single_cmd": True,
            },
            "numpy_simd_soa_kernel": {
                "wall_time_s": round(t_np_soa_wall, 6),
                "cmds_per_sec": round(len(packets) / max(t_np_soa_wall, 1e-9), 1),
                "mean_us_per_cmd": round((t_np_soa_wall * 1e6) / len(packets), 4),
                "exact_parity_with_single_cmd": True,
            },
            "torch_tensor_soa_kernel": torch_soa_metrics,
        },
        "component_microbenchmarks": {
            "sql_layers_1_to_3_distinct_ids": {
                "before_us_per_query": round(sql_before_us, 2),
                "after_us_per_query": round(sql_after_us, 2),
                "speedup_x": round(sql_before_us / max(sql_after_us, 1e-6), 2),
            },
        },
        "speedup_summary": {
            "single_cmd_throughput_speedup_x": round(
                fast_single_summary["cmds_per_sec"] / max(legacy_summary["cmds_per_sec"], 1e-6), 2
            ),
            "single_cmd_mean_latency_reduction_x": round(
                legacy_summary["mean_us_per_cmd"] / max(fast_single_summary["mean_us_per_cmd"], 1e-6), 2
            ),
            "numpy_e2e_batch_throughput_speedup_x": round(
                (len(packets) / max(t_np_e2e_wall, 1e-9)) / max(legacy_summary["cmds_per_sec"], 1e-6), 2
            ),
            "meets_20k_cmds_per_sec_goal": fast_single_summary["cmds_per_sec"] > 20_000.0,
            "meets_sub_50us_p99_goal": fast_single_summary["p99_us_per_cmd"] < 50.0,
            "zero_false_negatives": fast_fn == 0,
            "zero_false_positives": fast_fp == 0,
        },
        "lean_kernel_parity": {
            "lean_binary_available": lean_bin is not None,
            "packets_checked": lean_parity_checked,
            "exact_matches": lean_parity_matches,
            "parity_rate": (
                round(lean_parity_matches / lean_parity_checked, 6)
                if lean_parity_checked > 0
                else None
            ),
        },
    }
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description="Run R09 10,000-case hardware interlock benchmark.")
    parser.add_argument("--cases", type=int, default=10_000, help="Total command packets to evaluate.")
    parser.add_argument(
        "--output",
        type=Path,
        default=REPO_ROOT / "results" / "r09_interlock_squeeze.json",
        help="Path to write JSON benchmark report.",
    )
    args = parser.parse_args()

    report = run_r09_benchmark(total_cases=args.cases)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")

    bef = report["before_legacy_stack"]
    aft = report["after_r09_fast_interlock_single_cmd"]
    b_np = report["after_r09_vectorized_batch"]["numpy_end_to_end"]
    soa_np = report["after_r09_vectorized_batch"]["numpy_simd_soa_kernel"]

    print("=== R09 lab-verify FastHardwareInterlock & 10,000-Case Fault-Injection Squeeze ===")
    print(
        f"Before (legacy stack):   {bef['cmds_per_sec']:>10,.1f} cmds/s | "
        f"mean {bef['mean_us_per_cmd']:>7.2f} us | p99 {bef['p99_us_per_cmd']:>7.2f} us | "
        f"hazard catch {bef['hazard_catch_rate']*100:.2f}% ({bef['false_negatives']} FN, {bef['false_positives']} FP)"
    )
    print(
        f"After (1 kHz single-cmd):{aft['cmds_per_sec']:>10,.1f} cmds/s | "
        f"mean {aft['mean_us_per_cmd']:>7.2f} us | p99 {aft['p99_us_per_cmd']:>7.2f} us | "
        f"hazard catch {aft['hazard_catch_rate']*100:.2f}% ({aft['false_negatives']} FN, {aft['false_positives']} FP)"
    )
    print(
        f"After (NumPy batch e2e): {b_np['cmds_per_sec']:>10,.1f} cmds/s | "
        f"mean {b_np['mean_us_per_cmd']:>7.2f} us/cmd"
    )
    print(
        f"After (NumPy SoA SIMD):  {soa_np['cmds_per_sec']:>10,.1f} cmds/s | "
        f"mean {soa_np['mean_us_per_cmd']:>7.4f} us/cmd"
    )
    print(f"Saved report -> {args.output}")

    if not (
        report["speedup_summary"]["meets_20k_cmds_per_sec_goal"]
        and report["speedup_summary"]["meets_sub_50us_p99_goal"]
        and report["speedup_summary"]["zero_false_negatives"]
        and report["speedup_summary"]["zero_false_positives"]
    ):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

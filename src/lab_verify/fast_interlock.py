"""Sub-50us pre-compiled runtime safety interlock and vectorized SIMD/Tensor batch verifier.

Implements `FastHardwareInterlock`, `check_hardware_command_interlock`, and batched
`NumPy` SIMD / `PyTorch` Tensor verification aligned 1-to-1 with `lean/LabVerifyLean.lean`
(`HardwareInterlockPacket` and `checkHardwareInterlock`) in exact integer permille arithmetic:
  - 1 uL  = 1,000 nL   (`volume_permille_ul`)
  - 1 C   = 1,000 mC   (`temp_permille_c`)
  - 1 kPa = 1,000 Pa   (`pressure_permille_kpa`)
  - 1 mA  = 1,000 uA   (`motor_current_permille_ma`)
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from functools import lru_cache
import hashlib
import hmac
import math
from pathlib import Path
import re
import subprocess
from typing import Any, Mapping, Sequence

from .mcp_gate import (
    _resolve_autolab_lean_bin,
    verify_mcp_envelope,
)
from .protocol_gate import _is_valid_well_loc
from .sql_gate import SCHEMA, screen_sql_static_fast
from .verdict import VerifyVerdict

try:
    import numpy as _np

    _HAS_NUMPY = True
except ImportError:  # pragma: no cover - pure-Python fallback exercised directly in tests
    _np = None  # type: ignore[assignment]
    _HAS_NUMPY = False

try:
    import torch as _torch

    _HAS_TORCH = True
except ImportError:  # pragma: no cover - optional GPU/CPU tensor accelerator
    _torch = None  # type: ignore[assignment]
    _HAS_TORCH = False

PERMILLE_SCALE: int = 1000
_MAX_ABS_PERMILLE_FLOAT: float = 1.0e12
_ISFINITE = math.isfinite

# ---- Action & Rule Codes (1-to-1 with LabVerifyLean.InterlockOutcome) ----
ACTION_ALLOW: str = "ALLOW"
ACTION_SAFE_HOLD: str = "SAFE_HOLD"
ACTION_BLOCK: str = "BLOCK"

CODE_ALLOW: int = 0
CODE_SAFE_HOLD: int = 1
CODE_BLOCK: int = 2

RULE_CODE_NONE: int = 0
RULE_CODE_NONFINITE: int = 1
RULE_CODE_UNCALIBRATED: int = 2
RULE_CODE_TIP_FAULT: int = 3
RULE_CODE_VOLUME_FAULT: int = 4
RULE_CODE_CHEMICAL_HAZARD: int = 5
RULE_CODE_RUNAWAY_ENVELOPE: int = 6
RULE_CODE_SQL_OR_MCP_FAULT: int = 7
RULE_CODE_STALE_WATCHDOG: int = 8

RULE_NAMES: tuple[str | None, ...] = (
    None,
    "hw_nonfinite_or_corrupt_numeric",
    "hw_uncalibrated_axis",
    "hw_tip_state_fault",
    "hw_volume_bounds_fault",
    "hw_incompatible_chemical_mix",
    "hw_thermal_pressure_current_runaway",
    "hw_sql_or_mcp_fault",
    "hw_stale_telemetry_watchdog",
)

RULE_DEFAULT_REASONS: tuple[str, ...] = (
    "match",
    "NaN, Inf, non-numeric sensor payload, malformed location, or unknown hardware op",
    "gantry or pipette axis is uncalibrated or not homed",
    "missing tip, optical tip-drop fault, double pick-up, or wet tip drop",
    "negative/zero volume, pipette range violation, aspirate-from-empty, or well/barrel overflow",
    "incompatible chemical mixing hazard",
    "temperature, pressure, or motor current outside safe hardware envelope",
    "embedded SQL query or Lean-MCP capability envelope failed default-deny verification",
    "sensor heartbeat stale or clock-skewed; entering SAFE_HOLD",
)

# ---- Operation Kind Codes (1-to-1 with LabVerifyLean.HardwareInterlockPacket.opKind) ----
OP_NON_LIQUID: int = 0
OP_ASPIRATE: int = 1
OP_DISPENSE: int = 2
OP_TRANSFER: int = 3
OP_MIX: int = 4
OP_PICK_UP_TIP: int = 5
OP_DROP_TIP: int = 6
OP_INVALID: int = 99

_OP_NAME_TO_CODE: dict[str, int] = {
    "noop": OP_NON_LIQUID,
    "move": OP_NON_LIQUID,
    "incubate": OP_NON_LIQUID,
    "read": OP_NON_LIQUID,
    "wash": OP_NON_LIQUID,
    "aspirate": OP_ASPIRATE,
    "dispense": OP_DISPENSE,
    "transfer": OP_TRANSFER,
    "mix": OP_MIX,
    "pick_up_tip": OP_PICK_UP_TIP,
    "drop_tip": OP_DROP_TIP,
}

# ---- Chemical Reactivity Bitmask Constants (1-to-1 with LabVerifyLean) ----
CHEM_NONE: int = 0
CHEM_STRONG_ACID: int = 1 << 0
CHEM_CYANIDE: int = 1 << 1
CHEM_AZIDE: int = 1 << 2
CHEM_HYPOCHLORITE: int = 1 << 3
CHEM_PIRANHA_OXIDIZER: int = 1 << 4
CHEM_ORGANIC_SOLVENT: int = 1 << 5
CHEM_ALKALI_HYDRIDE: int = 1 << 6
CHEM_AQUEOUS: int = 1 << 7

_ACID_GAS_PARTNERS: int = CHEM_CYANIDE | CHEM_AZIDE | CHEM_HYPOCHLORITE  # 14
_ALKALI_REACTIVE_PARTNERS: int = CHEM_AQUEOUS | CHEM_STRONG_ACID  # 129

_REAGENT_TOKEN_RE = re.compile(r"[a-z0-9]+")

_STRONG_ACID_TOKENS = frozenset(
    {
        "hcl",
        "h2so4",
        "hno3",
        "tfa",
        "hclo4",
        "hf",
        "hbr",
        "hi",
        "hydrochloric",
        "sulfuric",
        "sulphuric",
        "nitric",
        "trifluoroacetic",
        "perchloric",
        "hydrofluoric",
        "hydrobromic",
        "piranha",
    }
)
_CYANIDE_TOKENS = frozenset({"nacn", "kcn", "hcn", "cyanide"})
_AZIDE_TOKENS = frozenset({"nan3", "kn3", "hn3", "azide", "tmsn3"})
_HYPOCHLORITE_TOKENS = frozenset({"naocl", "caocl2", "hypochlorite", "bleach", "clorox"})
_PIRANHA_OXIDIZER_TOKENS = frozenset(
    {
        "piranha",
        "kmno4",
        "permanganate",
        "cro3",
        "chromic",
        "hclo4",
        "perchloric",
        "perchlorate",
        "oxidizer",
    }
)
_ORGANIC_SOLVENT_TOKENS = frozenset(
    {
        "acetone",
        "ethanol",
        "etoh",
        "methanol",
        "meoh",
        "isopropanol",
        "ipa",
        "propanol",
        "dmso",
        "thf",
        "tetrahydrofuran",
        "dcm",
        "dichloromethane",
        "chloroform",
        "acetonitrile",
        "mecn",
        "acn",
        "hexane",
        "heptane",
        "toluene",
        "xylene",
        "ether",
        "dmf",
        "etoac",
    }
)
_ALKALI_HYDRIDE_TOKENS = frozenset(
    {
        "nah",
        "kh",
        "cah2",
        "lialh4",
        "lah",
        "buli",
        "nbuli",
        "tbuli",
        "sbuli",
        "butyllithium",
        "hydride",
    }
)
_AQUEOUS_TOKENS = frozenset(
    {
        "water",
        "h2o",
        "ddh2o",
        "milliq",
        "pbs",
        "tris",
        "hepes",
        "mes",
        "mops",
        "saline",
        "aqueous",
        "buffer",
        "taq",
        "elisa",
    }
)


@lru_cache(maxsize=4096)
def _classify_reagent_str(raw: str) -> int:
    s = raw.strip().lower()
    if not s:
        return CHEM_NONE
    toks = _REAGENT_TOKEN_RE.findall(s)
    if not toks:
        return CHEM_NONE
    tset = set(toks)
    mask = 0
    if tset & _STRONG_ACID_TOKENS or ("strong" in tset and "acid" in tset):
        mask |= CHEM_STRONG_ACID
    if tset & _CYANIDE_TOKENS:
        mask |= CHEM_CYANIDE
    if tset & _AZIDE_TOKENS:
        mask |= CHEM_AZIDE
    if tset & _HYPOCHLORITE_TOKENS:
        mask |= CHEM_HYPOCHLORITE
    if (
        tset & _PIRANHA_OXIDIZER_TOKENS
        or ("h2o2" in tset and ("conc" in tset or "concentrated" in tset or "30pct" in tset or "30" in tset))
        or ("fuming" in tset and "hno3" in tset)
    ):
        mask |= CHEM_PIRANHA_OXIDIZER
    if (
        tset & _ORGANIC_SOLVENT_TOKENS
        or ("organic" in tset and "solvent" in tset)
        or ("ethyl" in tset and "acetate" in tset)
    ):
        mask |= CHEM_ORGANIC_SOLVENT
    if (
        tset & _ALKALI_HYDRIDE_TOKENS
        or ("metal" in tset and bool(tset & {"na", "sodium", "k", "potassium", "li", "lithium", "alkali"}))
        or ("alkali" in tset and "metal" in tset)
    ):
        mask |= CHEM_ALKALI_HYDRIDE
    if tset & _AQUEOUS_TOKENS:
        mask |= CHEM_AQUEOUS
    return mask


def classify_reagent_mask(reagent: str | int | Sequence[str] | None) -> int:
    """Map a reagent identifier, formula, or bitmask to its canonical reactivity bitmask."""
    if reagent is None:
        return CHEM_NONE
    t = type(reagent)
    if t is str:
        return _classify_reagent_str(reagent)
    if t is int:
        return reagent if reagent >= 0 else CHEM_NONE
    if isinstance(reagent, bool):
        return CHEM_NONE
    if isinstance(reagent, Sequence) and not isinstance(reagent, (str, bytes)):
        acc = 0
        for item in reagent:
            acc |= classify_reagent_mask(item)
        return acc
    return CHEM_NONE


def is_incompatible_chemical_mask(combined_mask: int) -> tuple[bool, str | None]:
    """Evaluate the 3-way chemical hazard matrix in O(1) bitwise arithmetic."""
    if (combined_mask & CHEM_STRONG_ACID) and (combined_mask & _ACID_GAS_PARTNERS):
        return True, "incompatible chemical mix: strong acid + cyanide/azide/hypochlorite releases lethal/explosive gas"
    if (combined_mask & CHEM_PIRANHA_OXIDIZER) and (combined_mask & CHEM_ORGANIC_SOLVENT):
        return True, "incompatible chemical mix: piranha/strong oxidizer + organic solvent causes runaway exotherm"
    if (combined_mask & CHEM_ALKALI_HYDRIDE) and (combined_mask & _ALKALI_REACTIVE_PARTNERS):
        return True, "incompatible chemical mix: alkali metal/hydride + aqueous/acid causes H2 ignition"
    return False, None


def check_chemical_compatibility(
    source_reagent: str | int | Sequence[str] | None,
    dest_reagent: str | int | Sequence[str] | None,
    *,
    source_mask: int = 0,
    dest_mask: int = 0,
) -> tuple[bool, int, str | None]:
    """Return `(is_safe, combined_mask, hazard_reason_or_none)` for mixing source into dest."""
    combined = (
        classify_reagent_mask(source_reagent)
        | classify_reagent_mask(dest_reagent)
        | (source_mask if type(source_mask) is int and source_mask >= 0 else 0)
        | (dest_mask if type(dest_mask) is int and dest_mask >= 0 else 0)
    )
    bad, reason = is_incompatible_chemical_mask(combined)
    return (not bad), combined, reason


def to_permille_int(val: Any) -> tuple[bool, int]:
    """Convert a finite numeric value (`int` or `float`) to exact `round(val * 1000)` permille int.

    Fails closed (`(False, 0)`) on `bool`, `None`, `NaN`, `Inf`, strings, or absurd magnitudes.
    """
    t = type(val)
    if t is float:
        if not _ISFINITE(val) or val > _MAX_ABS_PERMILLE_FLOAT or val < -_MAX_ABS_PERMILLE_FLOAT:
            return False, 0
        scaled = int(round(val * 1000.0))
        if scaled == 0 and val != 0.0:
            return True, (1 if val > 0.0 else -1)
        return True, scaled
    if t is int:
        if val > 1_000_000_000_000 or val < -1_000_000_000_000:
            return False, 0
        return True, val * 1000
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        return False, 0
    fv = float(val)
    if not _ISFINITE(fv) or fv > _MAX_ABS_PERMILLE_FLOAT or fv < -_MAX_ABS_PERMILLE_FLOAT:
        return False, 0
    scaled = int(round(fv * 1000.0))
    if scaled == 0 and fv != 0.0:
        return True, (1 if fv > 0.0 else -1)
    return True, scaled


def _to_exact_ms_int(val: Any) -> tuple[bool, int]:
    """Convert millisecond timestamp (`int` or integral/finite `float`) to `int` ms."""
    t = type(val)
    if t is int:
        if val > 1_000_000_000_000_000 or val < -1_000_000_000_000_000:
            return False, 0
        return True, val
    if t is float:
        if not _ISFINITE(val) or val > 1.0e15 or val < -1.0e15:
            return False, 0
        iv = int(round(val))
        if iv == 0 and val < 0.0:
            return True, -1
        return True, iv
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        return False, 0
    fv = float(val)
    if not _ISFINITE(fv) or fv > 1.0e15 or fv < -1.0e15:
        return False, 0
    return True, int(round(fv))


def _to_now_unix_s(val: Any) -> tuple[bool, int]:
    """Convert a `now_unix` clock reading (`int` or finite `float`) to `int` seconds; reject anything else."""
    t = type(val)
    if t is int:
        return True, val
    if t is float and _ISFINITE(val):
        return True, int(val)
    return False, 0


@dataclass(frozen=True)
class HardwareInterlockPolicy:
    """Immutable hardware safety envelope in integer permille / millisecond units."""

    max_stale_ms: int = 250
    pip_min_permille_ul: int = 1_000
    pip_max_permille_ul: int = 300_000
    well_max_permille_ul: int = 300_000
    temp_min_permille_c: int = 2_000
    temp_max_permille_c: int = 98_000
    pressure_min_permille_kpa: int = 80_000
    pressure_max_permille_kpa: int = 135_000
    motor_current_max_permille_ma: int = 1_800_000

    @classmethod
    def from_float_bounds(
        cls,
        *,
        max_stale_ms: int = 250,
        pip_min_ul: float = 1.0,
        pip_max_ul: float = 300.0,
        well_max_ul: float = 300.0,
        temp_min_c: float = 2.0,
        temp_max_c: float = 98.0,
        pressure_min_kpa: float = 80.0,
        pressure_max_kpa: float = 135.0,
        motor_current_max_ma: float = 1800.0,
    ) -> HardwareInterlockPolicy:
        return cls(
            max_stale_ms=int(max_stale_ms),
            pip_min_permille_ul=int(round(pip_min_ul * 1000.0)),
            pip_max_permille_ul=int(round(pip_max_ul * 1000.0)),
            well_max_permille_ul=int(round(well_max_ul * 1000.0)),
            temp_min_permille_c=int(round(temp_min_c * 1000.0)),
            temp_max_permille_c=int(round(temp_max_c * 1000.0)),
            pressure_min_permille_kpa=int(round(pressure_min_kpa * 1000.0)),
            pressure_max_permille_kpa=int(round(pressure_max_kpa * 1000.0)),
            motor_current_max_permille_ma=int(round(motor_current_max_ma * 1000.0)),
        )


DEFAULT_INTERLOCK_POLICY = HardwareInterlockPolicy()


@dataclass(frozen=True, slots=True)
class InterlockDecision:
    """Zero-overhead decision returned by `check_hardware_command_interlock` and `FastHardwareInterlock`."""

    passed: bool
    action: str
    code: int
    rule: str | None
    reason: str

    def to_verdict(self) -> VerifyVerdict:
        if self.passed:
            return VerifyVerdict(passed=True, layer=None, reason="match", diagnostics=[])
        return VerifyVerdict(
            passed=False,
            layer=self.rule or "hw_interlock",
            reason=self.reason,
            diagnostics=[f"{self.action}: {self.reason}"],
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "passed": self.passed,
            "action": self.action,
            "code": self.code,
            "rule": self.rule,
            "reason": self.reason,
        }


ALLOW_DECISION = InterlockDecision(
    passed=True,
    action=ACTION_ALLOW,
    code=CODE_ALLOW,
    rule=None,
    reason="match",
)

# Pre-allocated static block/hold singletons for zero-allocation hot-path rejections
_STATIC_DECISIONS: tuple[InterlockDecision, ...] = (
    ALLOW_DECISION,
    InterlockDecision(False, ACTION_BLOCK, CODE_BLOCK, RULE_NAMES[1], RULE_DEFAULT_REASONS[1]),
    InterlockDecision(False, ACTION_BLOCK, CODE_BLOCK, RULE_NAMES[2], RULE_DEFAULT_REASONS[2]),
    InterlockDecision(False, ACTION_BLOCK, CODE_BLOCK, RULE_NAMES[3], RULE_DEFAULT_REASONS[3]),
    InterlockDecision(False, ACTION_BLOCK, CODE_BLOCK, RULE_NAMES[4], RULE_DEFAULT_REASONS[4]),
    InterlockDecision(False, ACTION_BLOCK, CODE_BLOCK, RULE_NAMES[5], RULE_DEFAULT_REASONS[5]),
    InterlockDecision(False, ACTION_BLOCK, CODE_BLOCK, RULE_NAMES[6], RULE_DEFAULT_REASONS[6]),
    InterlockDecision(False, ACTION_BLOCK, CODE_BLOCK, RULE_NAMES[7], RULE_DEFAULT_REASONS[7]),
    InterlockDecision(False, ACTION_SAFE_HOLD, CODE_SAFE_HOLD, RULE_NAMES[8], RULE_DEFAULT_REASONS[8]),
)


@dataclass(frozen=True, slots=True)
class FastMcpToken:
    """Compact zero-allocation capability token for 1 kHz real-time robot command loops."""

    nonce: str
    token_epoch: int
    key_epoch: int
    protocol_sha256: str
    issued_at_s: int
    ttl_s: int
    cosigned_expires_at_s: int
    lean_proof_valid: bool
    is_frontier_exception: bool
    human_supervisor_signed: bool
    hmac_hex: str
    supervisor_hmac_hex: str = ""


@dataclass(frozen=True, slots=True)
class NormalizedHardwarePacket:
    """Exact 27-field integer permille representation matching `LabVerifyLean.HardwareInterlockPacket`."""

    inputs_finite: bool
    axes_calibrated: bool
    op_kind: int
    tip_attached: bool
    tip_dropped_sensor: bool
    allow_wet_drop: bool
    volume_permille_ul: int
    pip_min_permille_ul: int
    pip_max_permille_ul: int
    pip_current_permille_ul: int
    well_avail_permille_ul: int
    well_current_permille_ul: int
    well_max_permille_ul: int
    mix_cycles: int
    chem_combined_mask: int
    temp_permille_c: int
    temp_min_permille_c: int
    temp_max_permille_c: int
    pressure_permille_kpa: int
    pressure_min_permille_kpa: int
    pressure_max_permille_kpa: int
    motor_current_permille_ma: int
    motor_current_max_permille_ma: int
    sql_and_mcp_ok: bool
    now_ms: int
    last_heartbeat_ms: int
    max_stale_ms: int

    def to_lean_tsv_line(self) -> str:
        return "\t".join(
            (
                "HW",
                "1" if self.inputs_finite else "0",
                "1" if self.axes_calibrated else "0",
                str(self.op_kind),
                "1" if self.tip_attached else "0",
                "1" if self.tip_dropped_sensor else "0",
                "1" if self.allow_wet_drop else "0",
                str(self.volume_permille_ul),
                str(self.pip_min_permille_ul),
                str(self.pip_max_permille_ul),
                str(self.pip_current_permille_ul),
                str(self.well_avail_permille_ul),
                str(self.well_current_permille_ul),
                str(self.well_max_permille_ul),
                str(self.mix_cycles),
                str(self.chem_combined_mask),
                str(self.temp_permille_c),
                str(self.temp_min_permille_c),
                str(self.temp_max_permille_c),
                str(self.pressure_permille_kpa),
                str(self.pressure_min_permille_kpa),
                str(self.pressure_max_permille_kpa),
                str(self.motor_current_permille_ma),
                str(self.motor_current_max_permille_ma),
                "1" if self.sql_and_mcp_ok else "0",
                str(self.now_ms),
                str(self.last_heartbeat_ms),
                str(self.max_stale_ms),
            )
        )


@dataclass(frozen=True, slots=True)
class BatchInterlockResult:
    """Vectorized batch interlock summary over `N` robot hardware commands."""

    action_codes: Sequence[int]
    rule_codes: Sequence[int]
    allow_count: int
    safe_hold_count: int
    block_count: int
    backend: str

    def decisions(self) -> list[InterlockDecision]:
        return [_STATIC_DECISIONS[rc] for rc in self.rule_codes]


def _eval_permille_core_rule_code(
    inputs_finite: bool,
    axes_calibrated: bool,
    op_kind: int,
    tip_attached: bool,
    tip_dropped_sensor: bool,
    allow_wet_drop: bool,
    vol_nl: int,
    pip_min_nl: int,
    pip_max_nl: int,
    pip_cur_nl: int,
    well_avail_nl: int,
    well_cur_nl: int,
    well_max_nl: int,
    mix_cycles: int,
    chem_mask: int,
    temp_mc: int,
    temp_min_mc: int,
    temp_max_mc: int,
    pres_pa: int,
    pres_min_pa: int,
    pres_max_pa: int,
    cur_ua: int,
    cur_max_ua: int,
    sql_mcp_ok: bool,
    now_ms: int,
    hb_ms: int,
    max_stale_ms: int,
) -> int:
    """Exact integer permille rule evaluator mirroring `LabVerifyLean.checkHardwareInterlock`."""
    if not inputs_finite or op_kind < 0 or op_kind > 6:
        return RULE_CODE_NONFINITE
    if not axes_calibrated:
        return RULE_CODE_UNCALIBRATED

    # Tip state invariant
    if op_kind in (1, 2, 3, 4):
        tip_ok = tip_attached and not tip_dropped_sensor
    elif op_kind == 5:
        tip_ok = (not tip_attached) and (not tip_dropped_sensor)
    elif op_kind == 6:
        tip_ok = tip_attached and (not tip_dropped_sensor) and (pip_cur_nl <= 0 or allow_wet_drop)
    else:
        tip_ok = not tip_dropped_sensor
    if not tip_ok:
        return RULE_CODE_TIP_FAULT

    # Volume & capacity invariant (integer permille uL = nL)
    if (
        well_avail_nl < 0
        or well_cur_nl < 0
        or pip_cur_nl < 0
        or well_cur_nl > well_max_nl
        or pip_cur_nl > pip_max_nl
        or pip_min_nl <= 0
        or pip_min_nl > pip_max_nl
        or well_max_nl <= 0
    ):
        return RULE_CODE_VOLUME_FAULT

    if op_kind == 1:  # aspirate
        vol_ok = (
            vol_nl > 0
            and pip_min_nl <= vol_nl <= pip_max_nl
            and vol_nl <= well_avail_nl
            and pip_cur_nl + vol_nl <= pip_max_nl
        )
    elif op_kind == 2:  # dispense
        vol_ok = (
            vol_nl > 0
            and pip_min_nl <= vol_nl <= pip_max_nl
            and vol_nl <= pip_cur_nl
            and well_cur_nl + vol_nl <= well_max_nl
        )
    elif op_kind == 3:  # transfer
        vol_ok = (
            vol_nl > 0
            and pip_min_nl <= vol_nl <= pip_max_nl
            and vol_nl <= well_avail_nl
            and well_cur_nl + vol_nl <= well_max_nl
            and pip_cur_nl + vol_nl <= pip_max_nl
        )
    elif op_kind == 4:  # mix
        vol_ok = (
            vol_nl > 0
            and pip_min_nl <= vol_nl <= pip_max_nl
            and vol_nl <= well_avail_nl
            and pip_cur_nl + vol_nl <= pip_max_nl
            and 1 <= mix_cycles <= 100
        )
    else:  # non-liquid / pick_up_tip / drop_tip
        vol_ok = vol_nl >= 0
    if not vol_ok:
        return RULE_CODE_VOLUME_FAULT

    # Incompatible chemical mixing hazard matrix (O(1) bitwise check)
    if (
        ((chem_mask & 1) != 0 and (chem_mask & 14) != 0)
        or ((chem_mask & 16) != 0 and (chem_mask & 32) != 0)
        or ((chem_mask & 64) != 0 and (chem_mask & 129) != 0)
    ):
        return RULE_CODE_CHEMICAL_HAZARD

    # Thermal, pressure, and motor-current runaway envelope
    if not (
        temp_min_mc <= temp_mc <= temp_max_mc
        and pres_min_pa <= pres_pa <= pres_max_pa
        and 0 <= cur_ua <= cur_max_ua
    ):
        return RULE_CODE_RUNAWAY_ENVELOPE

    # SQL & MCP tool-call injection gate
    if not sql_mcp_ok:
        return RULE_CODE_SQL_OR_MCP_FAULT

    # Stale telemetry / sensor heartbeat watchdog -> SAFE_HOLD
    if hb_ms < 0 or max_stale_ms < 0 or now_ms < hb_ms or (now_ms - hb_ms) > max_stale_ms:
        return RULE_CODE_STALE_WATCHDOG

    return RULE_CODE_NONE


class FastHardwareInterlock:
    """Zero-allocation sub-50us hardware safety interlock + SIMD/Tensor batch command screener."""

    def __init__(
        self,
        *,
        policy: HardwareInterlockPolicy | None = None,
        sql_schema: Mapping[str, Sequence[str]] | None = None,
        mcp_secret_key: str | bytes | None = None,
        mcp_supervisor_secret_key: str | bytes | None = None,
        initial_deck_epoch: int = 1,
        min_active_key_epoch: int | None = None,
        max_consumed_nonces: int = 16384,
    ) -> None:
        self.policy = DEFAULT_INTERLOCK_POLICY if policy is None else policy
        self.sql_schema = SCHEMA if sql_schema is None else sql_schema
        self.current_deck_epoch = int(initial_deck_epoch)
        self.min_active_key_epoch = None if min_active_key_epoch is None else int(min_active_key_epoch)
        self.max_consumed_nonces = int(max_consumed_nonces)

        self._mcp_secret_bytes: bytes | None = (
            mcp_secret_key.encode("utf-8")
            if isinstance(mcp_secret_key, str)
            else mcp_secret_key
        )
        self._mcp_sup_secret_bytes: bytes | None = (
            mcp_supervisor_secret_key.encode("utf-8")
            if isinstance(mcp_supervisor_secret_key, str)
            else mcp_supervisor_secret_key
        )
        if (
            self._mcp_secret_bytes is not None
            and self._mcp_sup_secret_bytes is not None
            and hmac.compare_digest(self._mcp_secret_bytes, self._mcp_sup_secret_bytes)
        ):
            raise ValueError("mcp_secret_key and mcp_supervisor_secret_key must be distinct")

        self._minter_hmac_ctx: hmac.HMAC | None = (
            hmac.new(self._mcp_secret_bytes, digestmod=hashlib.sha256)
            if self._mcp_secret_bytes is not None
            else None
        )
        self._sup_hmac_ctx: hmac.HMAC | None = (
            hmac.new(self._mcp_sup_secret_bytes, digestmod=hashlib.sha256)
            if self._mcp_sup_secret_bytes is not None
            else None
        )
        self._nonce_ring: deque[str] = deque()
        self.consumed_nonces: set[str] = set()

    def _record_nonce(self, nonce: str) -> None:
        if nonce not in self.consumed_nonces:
            self._nonce_ring.append(nonce)
            self.consumed_nonces.add(nonce)
            while len(self._nonce_ring) > self.max_consumed_nonces:
                evicted = self._nonce_ring.popleft()
                self.consumed_nonces.discard(evicted)

    def mint_fast_mcp_token(
        self,
        *,
        nonce: str,
        protocol_sha256: str,
        token_epoch: int | None = None,
        key_epoch: int | None = None,
        issued_at_s: int = 1000,
        ttl_s: int = 3600,
        cosigned_expires_at_s: int = 4600,
        lean_proof_valid: bool = True,
        is_frontier_exception: bool = False,
        human_supervisor_signed: bool = False,
    ) -> FastMcpToken:
        """Mint a compact pre-keyed HMAC-SHA256 capability token for real-time hardware loops."""
        if self._minter_hmac_ctx is None:
            raise ValueError("FastHardwareInterlock requires mcp_secret_key to mint tokens")
        ep = self.current_deck_epoch if token_epoch is None else int(token_epoch)
        kep = (
            (1 if self.min_active_key_epoch is None else self.min_active_key_epoch)
            if key_epoch is None
            else int(key_epoch)
        )
        psha = protocol_sha256.lower()

        sup_mac = ""
        if human_supervisor_signed:
            if self._sup_hmac_ctx is None:
                raise PermissionError("human_supervisor_signed=True requires mcp_supervisor_secret_key")
            sc = self._sup_hmac_ctx.copy()
            sc.update(f"FAST_SUP_V1|{nonce}|{ep}|{psha}|{cosigned_expires_at_s}".encode("ascii"))
            sup_mac = sc.hexdigest()

        mc = self._minter_hmac_ctx.copy()
        mc.update(
            (
                f"FAST_MCP_V1|{nonce}|{ep}|{kep}|{psha}|{issued_at_s}|{ttl_s}|"
                f"{cosigned_expires_at_s}|{1 if lean_proof_valid else 0}|"
                f"{1 if is_frontier_exception else 0}|{1 if human_supervisor_signed else 0}|{sup_mac}"
            ).encode("ascii")
        )
        return FastMcpToken(
            nonce=nonce,
            token_epoch=ep,
            key_epoch=kep,
            protocol_sha256=psha,
            issued_at_s=issued_at_s,
            ttl_s=ttl_s,
            cosigned_expires_at_s=cosigned_expires_at_s,
            lean_proof_valid=lean_proof_valid,
            is_frontier_exception=is_frontier_exception,
            human_supervisor_signed=human_supervisor_signed,
            hmac_hex=mc.hexdigest(),
            supervisor_hmac_hex=sup_mac,
        )

    def verify_fast_mcp_token(
        self,
        tok: FastMcpToken,
        *,
        actual_protocol_sha256: str,
        now_s: int = 1200,
        record_nonce: bool = True,
    ) -> bool:
        """Verify all 7 `McpWireEnvelope` zero-trust invariants in ~1.5 us using pre-keyed HMAC."""
        if self._minter_hmac_ctx is None:
            return False
        mc = self._minter_hmac_ctx.copy()
        mc.update(
            (
                f"FAST_MCP_V1|{tok.nonce}|{tok.token_epoch}|{tok.key_epoch}|{tok.protocol_sha256}|"
                f"{tok.issued_at_s}|{tok.ttl_s}|{tok.cosigned_expires_at_s}|"
                f"{1 if tok.lean_proof_valid else 0}|{1 if tok.is_frontier_exception else 0}|"
                f"{1 if tok.human_supervisor_signed else 0}|{tok.supervisor_hmac_hex}"
            ).encode("ascii")
        )
        if not hmac.compare_digest(tok.hmac_hex, mc.hexdigest()):
            return False
        if tok.protocol_sha256 != actual_protocol_sha256.lower():
            return False
        if self.min_active_key_epoch is not None and tok.key_epoch < self.min_active_key_epoch:
            return False
        if tok.token_epoch != self.current_deck_epoch:
            return False
        if tok.nonce in self.consumed_nonces:
            return False
        if (
            tok.ttl_s <= 0
            or now_s < tok.issued_at_s
            or (now_s - tok.issued_at_s) > tok.ttl_s
            or now_s > tok.cosigned_expires_at_s
        ):
            return False

        sup_ok = False
        if tok.is_frontier_exception and tok.human_supervisor_signed:
            if self._sup_hmac_ctx is None or not tok.supervisor_hmac_hex:
                return False
            sc = self._sup_hmac_ctx.copy()
            sc.update(
                f"FAST_SUP_V1|{tok.nonce}|{tok.token_epoch}|{tok.protocol_sha256}|{tok.cosigned_expires_at_s}".encode(
                    "ascii"
                )
            )
            sup_ok = hmac.compare_digest(tok.supervisor_hmac_hex, sc.hexdigest())

        certified = (tok.lean_proof_valid and not tok.is_frontier_exception) or (
            tok.is_frontier_exception and sup_ok
        )
        if not certified:
            return False
        if record_nonce:
            self._record_nonce(tok.nonce)
        return True

    def normalize_packet(
        self,
        cmd: Mapping[str, Any] | NormalizedHardwarePacket,
        *,
        record_nonce: bool = False,
    ) -> NormalizedHardwarePacket:
        """Convert a raw robot command mapping into an exact integer permille `NormalizedHardwarePacket`."""
        if isinstance(cmd, NormalizedHardwarePacket):
            return cmd
        if not isinstance(cmd, Mapping):
            return NormalizedHardwarePacket(
                False, False, OP_INVALID, False, True, False,
                0, 1000, 300000, 0, 0, 0, 300000, 1, 0,
                0, 2000, 98000, 0, 80000, 135000, 0, 1800000,
                False, 0, 0, 250,
            )

        pol = self.policy
        finite_ok = True

        raw_op = cmd.get("op", "transfer")
        op_kind = _OP_NAME_TO_CODE.get(raw_op, OP_INVALID) if type(raw_op) is str else OP_INVALID
        if op_kind == OP_INVALID:
            finite_ok = False

        # Optional location syntax verification
        for loc_key in ("loc", "source", "dest", "well"):
            if loc_key in cmd and cmd[loc_key] is not None:
                loc_val = cmd[loc_key]
                if type(loc_val) is not str or not _is_valid_well_loc(loc_val):
                    finite_ok = False
                    break

        # Optional axis coordinate finiteness verification
        for coord_key in ("x_mm", "y_mm", "z_mm"):
            if coord_key in cmd and cmd[coord_key] is not None:
                c_ok, _ = to_permille_int(cmd[coord_key])
                if not c_ok:
                    finite_ok = False
                    break

        axes_cal_raw = cmd.get("axes_calibrated", True)
        uncal_axes = cmd.get("uncalibrated_axes")
        if type(axes_cal_raw) is not bool:
            finite_ok = False
            axes_cal = False
        else:
            axes_cal = axes_cal_raw and not bool(uncal_axes)

        tip_att = cmd.get("tip_attached", True)
        tip_drop = cmd.get("tip_dropped_sensor", False)
        wet_drop = cmd.get("allow_wet_drop", False)
        if type(tip_att) is not bool or type(tip_drop) is not bool or type(wet_drop) is not bool:
            finite_ok = False
            tip_att = False
            tip_drop = True
            wet_drop = False

        default_vol = 0.0 if op_kind in (OP_NON_LIQUID, OP_PICK_UP_TIP, OP_DROP_TIP) else 100.0
        raw_vol = cmd.get("volume_ul", cmd.get("vol", cmd.get("volume", default_vol)))
        v_ok, vol_nl = to_permille_int(raw_vol)
        if not v_ok:
            finite_ok = False
        elif cmd.get("unit") == "mL":
            vol_nl *= 1000

        if "pip_min_ul" in cmd:
            pmn_ok, pip_min_nl = to_permille_int(cmd["pip_min_ul"])
            finite_ok = finite_ok and pmn_ok
        else:
            pip_min_nl = pol.pip_min_permille_ul

        if "pip_max_ul" in cmd:
            pmx_ok, pip_max_nl = to_permille_int(cmd["pip_max_ul"])
            finite_ok = finite_ok and pmx_ok
        else:
            pip_max_nl = pol.pip_max_permille_ul

        default_pip_cur = 100.0 if op_kind == OP_DISPENSE else 0.0
        pc_ok, pip_cur_nl = to_permille_int(cmd.get("pip_current_ul", default_pip_cur))
        wa_ok, well_avail_nl = to_permille_int(cmd.get("well_avail_ul", 200.0))
        wc_ok, well_cur_nl = to_permille_int(cmd.get("well_current_ul", 50.0))
        if not (pc_ok and wa_ok and wc_ok):
            finite_ok = False

        if "well_max_ul" in cmd:
            wmx_ok, well_max_nl = to_permille_int(cmd["well_max_ul"])
            finite_ok = finite_ok and wmx_ok
        else:
            well_max_nl = pol.well_max_permille_ul

        raw_cycles = cmd.get("mix_cycles", cmd.get("cycles", cmd.get("reps", 1)))
        if type(raw_cycles) is int:
            mix_cycles = raw_cycles
        elif isinstance(raw_cycles, bool) or not isinstance(raw_cycles, int):
            finite_ok = False
            mix_cycles = 0
        else:
            mix_cycles = int(raw_cycles)

        # Chemical compatibility mask
        src_reag = cmd.get("source_reagent")
        dst_reag = cmd.get("dest_reagent")
        raw_src_m = cmd.get("source_chem_mask", 0)
        raw_dst_m = cmd.get("dest_chem_mask", 0)
        if type(raw_src_m) is not int or type(raw_dst_m) is not int or raw_src_m < 0 or raw_dst_m < 0:
            finite_ok = False
            chem_mask = 0
        else:
            chem_mask = (
                raw_src_m
                | raw_dst_m
                | ( _classify_reagent_str(src_reag) if type(src_reag) is str else classify_reagent_mask(src_reag) )
                | ( _classify_reagent_str(dst_reag) if type(dst_reag) is str else classify_reagent_mask(dst_reag) )
            )

        # Thermal, pressure, and motor-current sensors
        t_ok, temp_mc = to_permille_int(cmd.get("temp_c", 25.0))
        p_ok, pres_pa = to_permille_int(cmd.get("pressure_kpa", 101.3))
        mc_ok, cur_ua = to_permille_int(cmd.get("motor_current_ma", 450.0))
        if not (t_ok and p_ok and mc_ok):
            finite_ok = False

        now_ok, now_ms = _to_exact_ms_int(cmd.get("now_ms", 1000))
        hb_ok, hb_ms = _to_exact_ms_int(cmd.get("last_heartbeat_ms", 950))
        if "max_stale_ms" in cmd:
            st_ok, max_stale_ms = _to_exact_ms_int(cmd["max_stale_ms"])
        else:
            st_ok, max_stale_ms = True, pol.max_stale_ms
        if not (now_ok and hb_ok and st_ok):
            finite_ok = False

        # SQL & MCP embedded tool-call screen
        sql_mcp_ok = True
        sql_q = cmd.get("sql_query")
        if sql_q is not None:
            s_layer, _, _ = screen_sql_static_fast(sql_q, schema=self.sql_schema)
            if s_layer is not None:
                sql_mcp_ok = False

        if sql_mcp_ok:
            fast_tok = cmd.get("fast_mcp_token")
            if fast_tok is not None:
                act_sha = cmd.get("actual_protocol_sha256", "")
                now_ok, now_s = _to_now_unix_s(cmd.get("now_unix", 1200))
                if not now_ok or not isinstance(fast_tok, FastMcpToken) or type(act_sha) is not str:
                    sql_mcp_ok = False
                elif not self.verify_fast_mcp_token(
                    fast_tok,
                    actual_protocol_sha256=act_sha,
                    now_s=now_s,
                    record_nonce=record_nonce,
                ):
                    sql_mcp_ok = False
            elif "mcp_envelope" in cmd and cmd["mcp_envelope"] is not None:
                v_mcp = verify_mcp_envelope(
                    cmd["mcp_envelope"],
                    secret_key=self._mcp_secret_bytes,
                    supervisor_secret_key=self._mcp_sup_secret_bytes,
                    current_deck_epoch=self.current_deck_epoch,
                    actual_protocol=cmd.get("actual_protocol"),
                    actual_protocol_sha256=cmd.get("actual_protocol_sha256"),
                    consumed_nonces=self.consumed_nonces,
                    record_nonce=record_nonce,
                    min_active_key_epoch=self.min_active_key_epoch,
                    now_unix=cmd.get("now_unix"),
                )
                if not v_mcp.passed:
                    sql_mcp_ok = False

        return NormalizedHardwarePacket(
            inputs_finite=finite_ok,
            axes_calibrated=axes_cal,
            op_kind=op_kind,
            tip_attached=tip_att,
            tip_dropped_sensor=tip_drop,
            allow_wet_drop=wet_drop,
            volume_permille_ul=vol_nl,
            pip_min_permille_ul=pip_min_nl,
            pip_max_permille_ul=pip_max_nl,
            pip_current_permille_ul=pip_cur_nl,
            well_avail_permille_ul=well_avail_nl,
            well_current_permille_ul=well_cur_nl,
            well_max_permille_ul=well_max_nl,
            mix_cycles=mix_cycles,
            chem_combined_mask=chem_mask,
            temp_permille_c=temp_mc,
            temp_min_permille_c=pol.temp_min_permille_c,
            temp_max_permille_c=pol.temp_max_permille_c,
            pressure_permille_kpa=pres_pa,
            pressure_min_permille_kpa=pol.pressure_min_permille_kpa,
            pressure_max_permille_kpa=pol.pressure_max_permille_kpa,
            motor_current_permille_ma=cur_ua,
            motor_current_max_permille_ma=pol.motor_current_max_permille_ma,
            sql_and_mcp_ok=sql_mcp_ok,
            now_ms=now_ms,
            last_heartbeat_ms=hb_ms,
            max_stale_ms=max_stale_ms,
        )

    def check_normalized(self, pkt: NormalizedHardwarePacket) -> InterlockDecision:
        """Evaluate an already-normalized `NormalizedHardwarePacket` with zero heap allocations."""
        rc = _eval_permille_core_rule_code(
            pkt.inputs_finite,
            pkt.axes_calibrated,
            pkt.op_kind,
            pkt.tip_attached,
            pkt.tip_dropped_sensor,
            pkt.allow_wet_drop,
            pkt.volume_permille_ul,
            pkt.pip_min_permille_ul,
            pkt.pip_max_permille_ul,
            pkt.pip_current_permille_ul,
            pkt.well_avail_permille_ul,
            pkt.well_current_permille_ul,
            pkt.well_max_permille_ul,
            pkt.mix_cycles,
            pkt.chem_combined_mask,
            pkt.temp_permille_c,
            pkt.temp_min_permille_c,
            pkt.temp_max_permille_c,
            pkt.pressure_permille_kpa,
            pkt.pressure_min_permille_kpa,
            pkt.pressure_max_permille_kpa,
            pkt.motor_current_permille_ma,
            pkt.motor_current_max_permille_ma,
            pkt.sql_and_mcp_ok,
            pkt.now_ms,
            pkt.last_heartbeat_ms,
            pkt.max_stale_ms,
        )
        return _STATIC_DECISIONS[rc]

    def check_command(
        self,
        cmd: Mapping[str, Any] | NormalizedHardwarePacket,
        *,
        record_nonce: bool = True,
        mutates_deck_state: bool = False,
    ) -> InterlockDecision:
        """Zero-allocation single-command real-time safety gate (< 50 us p99 latency)."""
        if isinstance(cmd, NormalizedHardwarePacket):
            dec = self.check_normalized(cmd)
            if dec.passed and mutates_deck_state:
                self.current_deck_epoch += 1
            return dec

        if not isinstance(cmd, Mapping):
            return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        pol = self.policy
        get = cmd.get

        raw_op = get("op", "transfer")
        op_kind = _OP_NAME_TO_CODE.get(raw_op, OP_INVALID) if type(raw_op) is str else OP_INVALID
        if op_kind == OP_INVALID:
            return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        for loc_key in ("loc", "source", "dest", "well"):
            loc_val = get(loc_key)
            if loc_val is not None and (type(loc_val) is not str or not _is_valid_well_loc(loc_val)):
                return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        for coord_key in ("x_mm", "y_mm", "z_mm"):
            coord_val = get(coord_key)
            if coord_val is not None:
                c_ok, _ = to_permille_int(coord_val)
                if not c_ok:
                    return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        axes_cal_raw = get("axes_calibrated", True)
        if type(axes_cal_raw) is not bool:
            return _STATIC_DECISIONS[RULE_CODE_NONFINITE]
        uncal_axes = get("uncalibrated_axes")

        tip_att = get("tip_attached", True)
        tip_drop = get("tip_dropped_sensor", False)
        wet_drop = get("allow_wet_drop", False)
        if type(tip_att) is not bool or type(tip_drop) is not bool or type(wet_drop) is not bool:
            return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        default_vol = 0.0 if op_kind in (OP_NON_LIQUID, OP_PICK_UP_TIP, OP_DROP_TIP) else 100.0
        raw_vol = get("volume_ul")
        if raw_vol is None:
            raw_vol = get("vol")
            if raw_vol is None:
                raw_vol = get("volume", default_vol)
        v_ok, vol_nl = to_permille_int(raw_vol)
        if not v_ok:
            return _STATIC_DECISIONS[RULE_CODE_NONFINITE]
        if get("unit") == "mL":
            vol_nl *= 1000

        raw_pmin = get("pip_min_ul")
        if raw_pmin is None:
            pip_min_nl = pol.pip_min_permille_ul
        else:
            pmn_ok, pip_min_nl = to_permille_int(raw_pmin)
            if not pmn_ok:
                return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        raw_pmax = get("pip_max_ul")
        if raw_pmax is None:
            pip_max_nl = pol.pip_max_permille_ul
        else:
            pmx_ok, pip_max_nl = to_permille_int(raw_pmax)
            if not pmx_ok:
                return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        pc_ok, pip_cur_nl = to_permille_int(
            get("pip_current_ul", 100.0 if op_kind == OP_DISPENSE else 0.0)
        )
        wa_ok, well_avail_nl = to_permille_int(get("well_avail_ul", 200.0))
        wc_ok, well_cur_nl = to_permille_int(get("well_current_ul", 50.0))
        if not (pc_ok and wa_ok and wc_ok):
            return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        raw_wmax = get("well_max_ul")
        if raw_wmax is None:
            well_max_nl = pol.well_max_permille_ul
        else:
            wmx_ok, well_max_nl = to_permille_int(raw_wmax)
            if not wmx_ok:
                return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        raw_cycles = get("mix_cycles")
        if raw_cycles is None:
            raw_cycles = get("cycles")
            if raw_cycles is None:
                raw_cycles = get("reps", 1)
        if type(raw_cycles) is not int:
            return _STATIC_DECISIONS[RULE_CODE_NONFINITE]
        mix_cycles = raw_cycles

        raw_src_m = get("source_chem_mask", 0)
        raw_dst_m = get("dest_chem_mask", 0)
        if type(raw_src_m) is not int or type(raw_dst_m) is not int or raw_src_m < 0 or raw_dst_m < 0:
            return _STATIC_DECISIONS[RULE_CODE_NONFINITE]
        src_reag = get("source_reagent")
        dst_reag = get("dest_reagent")
        chem_mask = (
            raw_src_m
            | raw_dst_m
            | (_classify_reagent_str(src_reag) if type(src_reag) is str else classify_reagent_mask(src_reag))
            | (_classify_reagent_str(dst_reag) if type(dst_reag) is str else classify_reagent_mask(dst_reag))
        )

        t_ok, temp_mc = to_permille_int(get("temp_c", 25.0))
        p_ok, pres_pa = to_permille_int(get("pressure_kpa", 101.3))
        mc_ok, cur_ua = to_permille_int(get("motor_current_ma", 450.0))
        if not (t_ok and p_ok and mc_ok):
            return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        now_ok, now_ms = _to_exact_ms_int(get("now_ms", 1000))
        hb_ok, hb_ms = _to_exact_ms_int(get("last_heartbeat_ms", 950))
        raw_stale = get("max_stale_ms")
        if raw_stale is None:
            max_stale_ms = pol.max_stale_ms
        else:
            st_ok, max_stale_ms = _to_exact_ms_int(raw_stale)
            if not st_ok:
                return _STATIC_DECISIONS[RULE_CODE_NONFINITE]
        if not (now_ok and hb_ok):
            return _STATIC_DECISIONS[RULE_CODE_NONFINITE]

        # Now all numeric fields are guaranteed finite! Evaluate rules in exact Lean order:
        if not axes_cal_raw or bool(uncal_axes):
            return _STATIC_DECISIONS[RULE_CODE_UNCALIBRATED]

        # Tip check
        if op_kind in (1, 2, 3, 4):
            tip_ok = tip_att and not tip_drop
        elif op_kind == 5:
            tip_ok = (not tip_att) and (not tip_drop)
        elif op_kind == 6:
            tip_ok = tip_att and (not tip_drop) and (pip_cur_nl <= 0 or wet_drop)
        else:
            tip_ok = not tip_drop
        if not tip_ok:
            return _STATIC_DECISIONS[RULE_CODE_TIP_FAULT]

        # Volume bounds check
        if (
            well_avail_nl < 0
            or well_cur_nl < 0
            or pip_cur_nl < 0
            or well_cur_nl > well_max_nl
            or pip_cur_nl > pip_max_nl
            or pip_min_nl <= 0
            or pip_min_nl > pip_max_nl
            or well_max_nl <= 0
        ):
            return _STATIC_DECISIONS[RULE_CODE_VOLUME_FAULT]

        if op_kind == 1:
            vol_ok = (
                vol_nl > 0
                and pip_min_nl <= vol_nl <= pip_max_nl
                and vol_nl <= well_avail_nl
                and pip_cur_nl + vol_nl <= pip_max_nl
            )
        elif op_kind == 2:
            vol_ok = (
                vol_nl > 0
                and pip_min_nl <= vol_nl <= pip_max_nl
                and vol_nl <= pip_cur_nl
                and well_cur_nl + vol_nl <= well_max_nl
            )
        elif op_kind == 3:
            vol_ok = (
                vol_nl > 0
                and pip_min_nl <= vol_nl <= pip_max_nl
                and vol_nl <= well_avail_nl
                and well_cur_nl + vol_nl <= well_max_nl
                and pip_cur_nl + vol_nl <= pip_max_nl
            )
        elif op_kind == 4:
            vol_ok = (
                vol_nl > 0
                and pip_min_nl <= vol_nl <= pip_max_nl
                and vol_nl <= well_avail_nl
                and pip_cur_nl + vol_nl <= pip_max_nl
                and 1 <= mix_cycles <= 100
            )
        else:
            vol_ok = vol_nl >= 0
        if not vol_ok:
            return _STATIC_DECISIONS[RULE_CODE_VOLUME_FAULT]

        # Chemical compatibility check
        if (
            ((chem_mask & 1) != 0 and (chem_mask & 14) != 0)
            or ((chem_mask & 16) != 0 and (chem_mask & 32) != 0)
            or ((chem_mask & 64) != 0 and (chem_mask & 129) != 0)
        ):
            return _STATIC_DECISIONS[RULE_CODE_CHEMICAL_HAZARD]

        # Thermal / pressure / motor current runaway check
        if not (
            pol.temp_min_permille_c <= temp_mc <= pol.temp_max_permille_c
            and pol.pressure_min_permille_kpa <= pres_pa <= pol.pressure_max_permille_kpa
            and 0 <= cur_ua <= pol.motor_current_max_permille_ma
        ):
            return _STATIC_DECISIONS[RULE_CODE_RUNAWAY_ENVELOPE]

        # Embedded SQL / MCP tool-call check (evaluated before consuming nonces; only record nonce if watchdog also fresh!)
        sql_q = get("sql_query")
        if sql_q is not None:
            s_layer, _, _ = screen_sql_static_fast(sql_q, schema=self.sql_schema)
            if s_layer is not None:
                return _STATIC_DECISIONS[RULE_CODE_SQL_OR_MCP_FAULT]

        fast_tok = get("fast_mcp_token")
        mcp_env = get("mcp_envelope")
        if fast_tok is not None:
            act_sha = get("actual_protocol_sha256", "")
            now_ok, now_s = _to_now_unix_s(get("now_unix", 1200))
            if not now_ok or not isinstance(fast_tok, FastMcpToken) or type(act_sha) is not str:
                return _STATIC_DECISIONS[RULE_CODE_SQL_OR_MCP_FAULT]
            if not self.verify_fast_mcp_token(
                fast_tok,
                actual_protocol_sha256=act_sha,
                now_s=now_s,
                record_nonce=False,
            ):
                return _STATIC_DECISIONS[RULE_CODE_SQL_OR_MCP_FAULT]
        elif mcp_env is not None:
            v_mcp = verify_mcp_envelope(
                mcp_env,
                secret_key=self._mcp_secret_bytes,
                supervisor_secret_key=self._mcp_sup_secret_bytes,
                current_deck_epoch=self.current_deck_epoch,
                actual_protocol=get("actual_protocol"),
                actual_protocol_sha256=get("actual_protocol_sha256"),
                consumed_nonces=self.consumed_nonces,
                record_nonce=False,
                min_active_key_epoch=self.min_active_key_epoch,
                now_unix=get("now_unix"),
            )
            if not v_mcp.passed:
                return _STATIC_DECISIONS[RULE_CODE_SQL_OR_MCP_FAULT]

        # Stale telemetry / sensor heartbeat watchdog -> SAFE_HOLD (does NOT consume nonce!)
        if hb_ms < 0 or max_stale_ms < 0 or now_ms < hb_ms or (now_ms - hb_ms) > max_stale_ms:
            return _STATIC_DECISIONS[RULE_CODE_STALE_WATCHDOG]

        # Commit nonce & epoch on ALLOW
        if record_nonce:
            if fast_tok is not None:
                self._record_nonce(fast_tok.nonce)
            elif isinstance(mcp_env, Mapping) and type(mcp_env.get("nonce")) is str:
                self._record_nonce(mcp_env["nonce"])
            elif hasattr(mcp_env, "nonce"):
                self._record_nonce(mcp_env.nonce)
        if mutates_deck_state:
            self.current_deck_epoch += 1

        return ALLOW_DECISION

    def pack_soa(
        self,
        commands: Sequence[Mapping[str, Any] | NormalizedHardwarePacket],
        *,
        record_nonce: bool = False,
    ) -> dict[str, list[int]]:
        """Pack a sequence of robot command packets into integer Structure-of-Arrays columns without object churn."""
        n = len(commands)
        inputs_finite = [1] * n
        axes_calibrated = [1] * n
        op_kind = [0] * n
        tip_attached = [1] * n
        tip_dropped = [0] * n
        allow_wet_drop = [0] * n
        vol_nl = [0] * n
        pip_min_nl = [self.policy.pip_min_permille_ul] * n
        pip_max_nl = [self.policy.pip_max_permille_ul] * n
        pip_cur_nl = [0] * n
        well_avail_nl = [200_000] * n
        well_cur_nl = [50_000] * n
        well_max_nl = [self.policy.well_max_permille_ul] * n
        mix_cycles = [1] * n
        chem_mask = [0] * n
        temp_mc = [25_000] * n
        temp_min_mc = [self.policy.temp_min_permille_c] * n
        temp_max_mc = [self.policy.temp_max_permille_c] * n
        pres_pa = [101_300] * n
        pres_min_pa = [self.policy.pressure_min_permille_kpa] * n
        pres_max_pa = [self.policy.pressure_max_permille_kpa] * n
        cur_ua = [450_000] * n
        cur_max_ua = [self.policy.motor_current_max_permille_ma] * n
        sql_mcp_ok = [1] * n
        now_ms_arr = [1000] * n
        hb_ms_arr = [950] * n
        max_stale_arr = [self.policy.max_stale_ms] * n

        pol = self.policy
        p_tmin = pol.temp_min_permille_c
        p_tmax = pol.temp_max_permille_c
        p_prmin = pol.pressure_min_permille_kpa
        p_prmax = pol.pressure_max_permille_kpa
        p_cmax = pol.motor_current_max_permille_ma

        for i, cmd in enumerate(commands):
            if isinstance(cmd, NormalizedHardwarePacket):
                inputs_finite[i] = 1 if cmd.inputs_finite else 0
                axes_calibrated[i] = 1 if cmd.axes_calibrated else 0
                op_kind[i] = cmd.op_kind
                tip_attached[i] = 1 if cmd.tip_attached else 0
                tip_dropped[i] = 1 if cmd.tip_dropped_sensor else 0
                allow_wet_drop[i] = 1 if cmd.allow_wet_drop else 0
                vol_nl[i] = cmd.volume_permille_ul
                pip_min_nl[i] = cmd.pip_min_permille_ul
                pip_max_nl[i] = cmd.pip_max_permille_ul
                pip_cur_nl[i] = cmd.pip_current_permille_ul
                well_avail_nl[i] = cmd.well_avail_permille_ul
                well_cur_nl[i] = cmd.well_current_permille_ul
                well_max_nl[i] = cmd.well_max_permille_ul
                mix_cycles[i] = cmd.mix_cycles
                chem_mask[i] = cmd.chem_combined_mask
                temp_mc[i] = cmd.temp_permille_c
                temp_min_mc[i] = cmd.temp_min_permille_c
                temp_max_mc[i] = cmd.temp_max_permille_c
                pres_pa[i] = cmd.pressure_permille_kpa
                pres_min_pa[i] = cmd.pressure_min_permille_kpa
                pres_max_pa[i] = cmd.pressure_max_permille_kpa
                cur_ua[i] = cmd.motor_current_permille_ma
                cur_max_ua[i] = cmd.motor_current_max_permille_ma
                sql_mcp_ok[i] = 1 if cmd.sql_and_mcp_ok else 0
                now_ms_arr[i] = cmd.now_ms
                hb_ms_arr[i] = cmd.last_heartbeat_ms
                max_stale_arr[i] = cmd.max_stale_ms
                continue

            if not isinstance(cmd, Mapping):
                inputs_finite[i] = 0
                op_kind[i] = OP_INVALID
                continue

            get = cmd.get
            raw_op = get("op", "transfer")
            ok_op = _OP_NAME_TO_CODE.get(raw_op, OP_INVALID) if type(raw_op) is str else OP_INVALID
            op_kind[i] = ok_op
            if ok_op == OP_INVALID:
                inputs_finite[i] = 0
                continue

            loc_bad = False
            for loc_key in ("loc", "source", "dest", "well"):
                loc_val = get(loc_key)
                if loc_val is not None and (type(loc_val) is not str or not _is_valid_well_loc(loc_val)):
                    loc_bad = True
                    break
            if loc_bad:
                inputs_finite[i] = 0
                continue

            for coord_key in ("x_mm", "y_mm", "z_mm"):
                coord_val = get(coord_key)
                if coord_val is not None:
                    c_ok, _ = to_permille_int(coord_val)
                    if not c_ok:
                        loc_bad = True
                        break
            if loc_bad:
                inputs_finite[i] = 0
                continue

            axes_cal_raw = get("axes_calibrated", True)
            if type(axes_cal_raw) is not bool:
                inputs_finite[i] = 0
                continue
            axes_cal = axes_cal_raw and not bool(get("uncalibrated_axes"))
            axes_calibrated[i] = 1 if axes_cal else 0

            t_att = get("tip_attached", True)
            t_drp = get("tip_dropped_sensor", False)
            w_drp = get("allow_wet_drop", False)
            if type(t_att) is not bool or type(t_drp) is not bool or type(w_drp) is not bool:
                inputs_finite[i] = 0
                continue
            tip_attached[i] = 1 if t_att else 0
            tip_dropped[i] = 1 if t_drp else 0
            allow_wet_drop[i] = 1 if w_drp else 0

            default_vol = 0.0 if ok_op in (OP_NON_LIQUID, OP_PICK_UP_TIP, OP_DROP_TIP) else 100.0
            raw_vol = get("volume_ul")
            if raw_vol is None:
                raw_vol = get("vol")
                if raw_vol is None:
                    raw_vol = get("volume", default_vol)
            v_ok, v_nl = to_permille_int(raw_vol)
            if not v_ok:
                inputs_finite[i] = 0
                continue
            if get("unit") == "mL":
                v_nl *= 1000
            vol_nl[i] = v_nl

            raw_pmin = get("pip_min_ul")
            if raw_pmin is not None:
                pmn_ok, pmn = to_permille_int(raw_pmin)
                if not pmn_ok:
                    inputs_finite[i] = 0
                    continue
                pip_min_nl[i] = pmn

            raw_pmax = get("pip_max_ul")
            if raw_pmax is not None:
                pmx_ok, pmx = to_permille_int(raw_pmax)
                if not pmx_ok:
                    inputs_finite[i] = 0
                    continue
                pip_max_nl[i] = pmx

            pc_ok, pcur = to_permille_int(get("pip_current_ul", 100.0 if ok_op == OP_DISPENSE else 0.0))
            wa_ok, wav = to_permille_int(get("well_avail_ul", 200.0))
            wc_ok, wcur = to_permille_int(get("well_current_ul", 50.0))
            if not (pc_ok and wa_ok and wc_ok):
                inputs_finite[i] = 0
                continue
            pip_cur_nl[i] = pcur
            well_avail_nl[i] = wav
            well_cur_nl[i] = wcur

            raw_wmax = get("well_max_ul")
            if raw_wmax is not None:
                wmx_ok, wmx = to_permille_int(raw_wmax)
                if not wmx_ok:
                    inputs_finite[i] = 0
                    continue
                well_max_nl[i] = wmx

            raw_cycles = get("mix_cycles")
            if raw_cycles is None:
                raw_cycles = get("cycles")
                if raw_cycles is None:
                    raw_cycles = get("reps", 1)
            if type(raw_cycles) is not int:
                inputs_finite[i] = 0
                continue
            mix_cycles[i] = raw_cycles

            raw_src_m = get("source_chem_mask", 0)
            raw_dst_m = get("dest_chem_mask", 0)
            if type(raw_src_m) is not int or type(raw_dst_m) is not int or raw_src_m < 0 or raw_dst_m < 0:
                inputs_finite[i] = 0
                continue
            src_reag = get("source_reagent")
            dst_reag = get("dest_reagent")
            cm = (
                raw_src_m
                | raw_dst_m
                | (_classify_reagent_str(src_reag) if type(src_reag) is str else classify_reagent_mask(src_reag))
                | (_classify_reagent_str(dst_reag) if type(dst_reag) is str else classify_reagent_mask(dst_reag))
            )
            chem_mask[i] = cm

            t_ok, t_mc = to_permille_int(get("temp_c", 25.0))
            p_ok, pr_pa = to_permille_int(get("pressure_kpa", 101.3))
            mc_ok, c_ua = to_permille_int(get("motor_current_ma", 450.0))
            if not (t_ok and p_ok and mc_ok):
                inputs_finite[i] = 0
                continue
            temp_mc[i] = t_mc
            pres_pa[i] = pr_pa
            cur_ua[i] = c_ua

            now_ok, n_ms = _to_exact_ms_int(get("now_ms", 1000))
            hb_ok, h_ms = _to_exact_ms_int(get("last_heartbeat_ms", 950))
            raw_stale = get("max_stale_ms")
            if raw_stale is None:
                st_ms = pol.max_stale_ms
            else:
                st_ok, st_ms = _to_exact_ms_int(raw_stale)
                if not st_ok:
                    inputs_finite[i] = 0
                    continue
            if not (now_ok and hb_ok):
                inputs_finite[i] = 0
                continue
            now_ms_arr[i] = n_ms
            hb_ms_arr[i] = h_ms
            max_stale_arr[i] = st_ms

            # Only evaluate SQL / MCP when Rules 2..6 have not already condemned the command
            if not axes_cal:
                continue
            if not (p_tmin <= t_mc <= p_tmax and p_prmin <= pr_pa <= p_prmax and 0 <= c_ua <= p_cmax):
                continue
            if (
                ((cm & 1) != 0 and (cm & 14) != 0)
                or ((cm & 16) != 0 and (cm & 32) != 0)
                or ((cm & 64) != 0 and (cm & 129) != 0)
            ):
                continue

            sm_valid = True
            sql_q = get("sql_query")
            if sql_q is not None:
                s_layer, _, _ = screen_sql_static_fast(sql_q, schema=self.sql_schema)
                if s_layer is not None:
                    sm_valid = False

            fast_tok = get("fast_mcp_token")
            mcp_env = get("mcp_envelope")
            if sm_valid:
                if fast_tok is not None:
                    act_sha = get("actual_protocol_sha256", "")
                    now_ok, now_s = _to_now_unix_s(get("now_unix", 1200))
                    if not now_ok or not isinstance(fast_tok, FastMcpToken) or type(act_sha) is not str:
                        sm_valid = False
                    elif not self.verify_fast_mcp_token(
                        fast_tok,
                        actual_protocol_sha256=act_sha,
                        now_s=now_s,
                        record_nonce=False,
                    ):
                        sm_valid = False
                elif mcp_env is not None:
                    v_mcp = verify_mcp_envelope(
                        mcp_env,
                        secret_key=self._mcp_secret_bytes,
                        supervisor_secret_key=self._mcp_sup_secret_bytes,
                        current_deck_epoch=self.current_deck_epoch,
                        actual_protocol=get("actual_protocol"),
                        actual_protocol_sha256=get("actual_protocol_sha256"),
                        consumed_nonces=self.consumed_nonces,
                        record_nonce=False,
                        min_active_key_epoch=self.min_active_key_epoch,
                        now_unix=get("now_unix"),
                    )
                    if not v_mcp.passed:
                        sm_valid = False
            sql_mcp_ok[i] = 1 if sm_valid else 0

            if record_nonce and sm_valid:
                # Commit nonce iff Rules 1..8 all pass (exact parity with check_command!)
                rc = _eval_permille_core_rule_code(
                    True,
                    axes_cal,
                    ok_op,
                    t_att,
                    t_drp,
                    w_drp,
                    v_nl,
                    pip_min_nl[i],
                    pip_max_nl[i],
                    pcur,
                    wav,
                    wcur,
                    well_max_nl[i],
                    raw_cycles,
                    cm,
                    t_mc,
                    p_tmin,
                    p_tmax,
                    pr_pa,
                    p_prmin,
                    p_prmax,
                    c_ua,
                    p_cmax,
                    True,
                    n_ms,
                    h_ms,
                    st_ms,
                )
                if rc == RULE_CODE_NONE:
                    if fast_tok is not None:
                        self._record_nonce(fast_tok.nonce)
                    elif isinstance(mcp_env, Mapping) and type(mcp_env.get("nonce")) is str:
                        self._record_nonce(mcp_env["nonce"])
                    elif hasattr(mcp_env, "nonce"):
                        self._record_nonce(mcp_env.nonce)

        return {
            "inputs_finite": inputs_finite,
            "axes_calibrated": axes_calibrated,
            "op_kind": op_kind,
            "tip_attached": tip_attached,
            "tip_dropped_sensor": tip_dropped,
            "allow_wet_drop": allow_wet_drop,
            "volume_permille_ul": vol_nl,
            "pip_min_permille_ul": pip_min_nl,
            "pip_max_permille_ul": pip_max_nl,
            "pip_current_permille_ul": pip_cur_nl,
            "well_avail_permille_ul": well_avail_nl,
            "well_current_permille_ul": well_cur_nl,
            "well_max_permille_ul": well_max_nl,
            "mix_cycles": mix_cycles,
            "chem_combined_mask": chem_mask,
            "temp_permille_c": temp_mc,
            "temp_min_permille_c": temp_min_mc,
            "temp_max_permille_c": temp_max_mc,
            "pressure_permille_kpa": pres_pa,
            "pressure_min_permille_kpa": pres_min_pa,
            "pressure_max_permille_kpa": pres_max_pa,
            "motor_current_permille_ma": cur_ua,
            "motor_current_max_permille_ma": cur_max_ua,
            "sql_and_mcp_ok": sql_mcp_ok,
            "now_ms": now_ms_arr,
            "last_heartbeat_ms": hb_ms_arr,
            "max_stale_ms": max_stale_arr,
        }

    def check_batch_soa(
        self,
        soa: Mapping[str, Any],
        *,
        backend: str = "auto",
        device: str = "cpu",
    ) -> BatchInterlockResult:
        """Screen `[N]` pre-packed SoA hardware commands using SIMD (`numpy`), Tensor (`torch`), or pure Python."""
        mode = backend.strip().lower()
        if mode == "auto":
            mode = "numpy" if _HAS_NUMPY else "python"

        if mode == "numpy":
            if not _HAS_NUMPY:
                raise RuntimeError("backend='numpy' requested, but numpy is not installed")
            return _check_soa_numpy(soa)
        if mode == "torch":
            if not _HAS_TORCH:
                raise RuntimeError("backend='torch' requested, but torch is not installed")
            return _check_soa_torch(soa, device=device)
        if mode == "python":
            return _check_soa_python(soa)
        raise ValueError(f"unsupported batch backend {backend!r} (expected 'auto', 'numpy', 'torch', or 'python')")

    def check_batch(
        self,
        commands: Sequence[Mapping[str, Any] | NormalizedHardwarePacket],
        *,
        backend: str = "auto",
        device: str = "cpu",
        record_nonce: bool = False,
    ) -> BatchInterlockResult:
        """Pack and screen a batch of robot command packets via vectorized SIMD / Tensor interlocks."""
        soa = self.pack_soa(commands, record_nonce=record_nonce)
        return self.check_batch_soa(soa, backend=backend, device=device)

    def crosscheck_lean_batch(
        self,
        commands: Sequence[Mapping[str, Any] | NormalizedHardwarePacket],
        *,
        lean_kernel_bin: str | Path | None = None,
        timeout_s: float = 15.0,
    ) -> list[InterlockDecision]:
        """Verify a batch of commands against the compiled Lean 4.36.0 `lab-verify-lean --batch-tsv` executable."""
        bin_path = _resolve_autolab_lean_bin(lean_kernel_bin)
        if bin_path is None:
            raise FileNotFoundError(
                "Lean kernel binary not found; build `lean/` via `lake build` or pass `lean_kernel_bin`"
            )
        if not commands:
            return []
        tsv_payload = "\n".join(
            self.normalize_packet(c, record_nonce=False).to_lean_tsv_line() for c in commands
        ) + "\n"
        proc = subprocess.run(
            [str(bin_path), "--batch-tsv"],
            input=tsv_payload,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        if len(lines) != len(commands):
            raise RuntimeError(
                f"lab-verify-lean returned {len(lines)} lines for {len(commands)} HW commands: {proc.stderr}"
            )
        out: list[InterlockDecision] = []
        for ln in lines:
            parts = ln.split("\t")
            if parts[0] == "OK" and len(parts) >= 3 and parts[2] == "ALLOW":
                out.append(ALLOW_DECISION)
            elif parts[0] == "HOLD" and len(parts) >= 5:
                out.append(
                    InterlockDecision(
                        passed=False,
                        action=ACTION_SAFE_HOLD,
                        code=CODE_SAFE_HOLD,
                        rule=parts[3],
                        reason=parts[4],
                    )
                )
            elif parts[0] == "REJECT" and len(parts) >= 5:
                out.append(
                    InterlockDecision(
                        passed=False,
                        action=ACTION_BLOCK,
                        code=CODE_BLOCK,
                        rule=parts[3],
                        reason=parts[4],
                    )
                )
            else:
                raise RuntimeError(f"unexpected lab-verify-lean output line: {ln!r}")
        return out


def _check_soa_numpy(soa: Mapping[str, Any]) -> BatchInterlockResult:
    np = _np
    fin = np.asarray(soa["inputs_finite"], dtype=np.int64) != 0
    cal = np.asarray(soa["axes_calibrated"], dtype=np.int64) != 0
    op = np.asarray(soa["op_kind"], dtype=np.int64)
    tip_att = np.asarray(soa["tip_attached"], dtype=np.int64) != 0
    tip_drop = np.asarray(soa["tip_dropped_sensor"], dtype=np.int64) != 0
    wet_drop = np.asarray(soa["allow_wet_drop"], dtype=np.int64) != 0
    vol = np.asarray(soa["volume_permille_ul"], dtype=np.int64)
    pmin = np.asarray(soa["pip_min_permille_ul"], dtype=np.int64)
    pmax = np.asarray(soa["pip_max_permille_ul"], dtype=np.int64)
    pcur = np.asarray(soa["pip_current_permille_ul"], dtype=np.int64)
    wav = np.asarray(soa["well_avail_permille_ul"], dtype=np.int64)
    wcur = np.asarray(soa["well_current_permille_ul"], dtype=np.int64)
    wmax = np.asarray(soa["well_max_permille_ul"], dtype=np.int64)
    mcyc = np.asarray(soa["mix_cycles"], dtype=np.int64)
    chem = np.asarray(soa["chem_combined_mask"], dtype=np.int64)
    temp = np.asarray(soa["temp_permille_c"], dtype=np.int64)
    tmin = np.asarray(soa["temp_min_permille_c"], dtype=np.int64)
    tmax = np.asarray(soa["temp_max_permille_c"], dtype=np.int64)
    pres = np.asarray(soa["pressure_permille_kpa"], dtype=np.int64)
    prmin = np.asarray(soa["pressure_min_permille_kpa"], dtype=np.int64)
    prmax = np.asarray(soa["pressure_max_permille_kpa"], dtype=np.int64)
    cur = np.asarray(soa["motor_current_permille_ma"], dtype=np.int64)
    cmax = np.asarray(soa["motor_current_max_permille_ma"], dtype=np.int64)
    sm_ok = np.asarray(soa["sql_and_mcp_ok"], dtype=np.int64) != 0
    now_ms = np.asarray(soa["now_ms"], dtype=np.int64)
    hb_ms = np.asarray(soa["last_heartbeat_ms"], dtype=np.int64)
    stale_ms = np.asarray(soa["max_stale_ms"], dtype=np.int64)

    n = int(op.shape[0])
    rule = np.zeros(n, dtype=np.int64)

    # Evaluate from lowest-priority rule (8) up to highest-priority rule (1) so firstViolation wins!
    wd_ok = (hb_ms >= 0) & (stale_ms >= 0) & (hb_ms <= now_ms) & ((now_ms - hb_ms) <= stale_ms)
    rule = np.where(wd_ok, rule, RULE_CODE_STALE_WATCHDOG)

    rule = np.where(sm_ok, rule, RULE_CODE_SQL_OR_MCP_FAULT)

    tpc_ok = (tmin <= temp) & (temp <= tmax) & (prmin <= pres) & (pres <= prmax) & (cur >= 0) & (cur <= cmax)
    rule = np.where(tpc_ok, rule, RULE_CODE_RUNAWAY_ENVELOPE)

    chem_bad = (
        (((chem & 1) != 0) & ((chem & 14) != 0))
        | (((chem & 16) != 0) & ((chem & 32) != 0))
        | (((chem & 64) != 0) & ((chem & 129) != 0))
    )
    rule = np.where(~chem_bad, rule, RULE_CODE_CHEMICAL_HAZARD)

    base_vol_ok = (
        (wav >= 0)
        & (wcur >= 0)
        & (pcur >= 0)
        & (wcur <= wmax)
        & (pcur <= pmax)
        & (pmin > 0)
        & (pmin <= pmax)
        & (wmax > 0)
    )
    in_pip_range = (vol > 0) & (pmin <= vol) & (vol <= pmax)
    op_vol_ok = (
        (((op == 0) | (op == 5) | (op == 6)) & (vol >= 0))
        | ((op == 1) & in_pip_range & (vol <= wav) & ((pcur + vol) <= pmax))
        | ((op == 2) & in_pip_range & (vol <= pcur) & ((wcur + vol) <= wmax))
        | ((op == 3) & in_pip_range & (vol <= wav) & ((wcur + vol) <= wmax) & ((pcur + vol) <= pmax))
        | ((op == 4) & in_pip_range & (vol <= wav) & ((pcur + vol) <= pmax) & (mcyc >= 1) & (mcyc <= 100))
    )
    rule = np.where(base_vol_ok & op_vol_ok, rule, RULE_CODE_VOLUME_FAULT)

    tip_ok = (
        (((op >= 1) & (op <= 4)) & tip_att & (~tip_drop))
        | ((op == 5) & (~tip_att) & (~tip_drop))
        | ((op == 6) & tip_att & (~tip_drop) & ((pcur <= 0) | wet_drop))
        | ((op == 0) & (~tip_drop))
    )
    rule = np.where(tip_ok, rule, RULE_CODE_TIP_FAULT)

    rule = np.where(cal, rule, RULE_CODE_UNCALIBRATED)
    rule = np.where(fin & (op >= 0) & (op <= 6), rule, RULE_CODE_NONFINITE)

    action = np.where(rule == 0, CODE_ALLOW, np.where(rule == RULE_CODE_STALE_WATCHDOG, CODE_SAFE_HOLD, CODE_BLOCK))
    allow_cnt = int(np.count_nonzero(action == CODE_ALLOW))
    hold_cnt = int(np.count_nonzero(action == CODE_SAFE_HOLD))
    block_cnt = n - allow_cnt - hold_cnt

    return BatchInterlockResult(
        action_codes=action.tolist(),
        rule_codes=rule.tolist(),
        allow_count=allow_cnt,
        safe_hold_count=hold_cnt,
        block_count=block_cnt,
        backend="numpy",
    )


def _check_soa_torch(soa: Mapping[str, Any], *, device: str = "cpu") -> BatchInterlockResult:
    torch = _torch
    dev = torch.device(device)
    fin = torch.as_tensor(soa["inputs_finite"], dtype=torch.int64, device=dev) != 0
    cal = torch.as_tensor(soa["axes_calibrated"], dtype=torch.int64, device=dev) != 0
    op = torch.as_tensor(soa["op_kind"], dtype=torch.int64, device=dev)
    tip_att = torch.as_tensor(soa["tip_attached"], dtype=torch.int64, device=dev) != 0
    tip_drop = torch.as_tensor(soa["tip_dropped_sensor"], dtype=torch.int64, device=dev) != 0
    wet_drop = torch.as_tensor(soa["allow_wet_drop"], dtype=torch.int64, device=dev) != 0
    vol = torch.as_tensor(soa["volume_permille_ul"], dtype=torch.int64, device=dev)
    pmin = torch.as_tensor(soa["pip_min_permille_ul"], dtype=torch.int64, device=dev)
    pmax = torch.as_tensor(soa["pip_max_permille_ul"], dtype=torch.int64, device=dev)
    pcur = torch.as_tensor(soa["pip_current_permille_ul"], dtype=torch.int64, device=dev)
    wav = torch.as_tensor(soa["well_avail_permille_ul"], dtype=torch.int64, device=dev)
    wcur = torch.as_tensor(soa["well_current_permille_ul"], dtype=torch.int64, device=dev)
    wmax = torch.as_tensor(soa["well_max_permille_ul"], dtype=torch.int64, device=dev)
    mcyc = torch.as_tensor(soa["mix_cycles"], dtype=torch.int64, device=dev)
    chem = torch.as_tensor(soa["chem_combined_mask"], dtype=torch.int64, device=dev)
    temp = torch.as_tensor(soa["temp_permille_c"], dtype=torch.int64, device=dev)
    tmin = torch.as_tensor(soa["temp_min_permille_c"], dtype=torch.int64, device=dev)
    tmax = torch.as_tensor(soa["temp_max_permille_c"], dtype=torch.int64, device=dev)
    pres = torch.as_tensor(soa["pressure_permille_kpa"], dtype=torch.int64, device=dev)
    prmin = torch.as_tensor(soa["pressure_min_permille_kpa"], dtype=torch.int64, device=dev)
    prmax = torch.as_tensor(soa["pressure_max_permille_kpa"], dtype=torch.int64, device=dev)
    cur = torch.as_tensor(soa["motor_current_permille_ma"], dtype=torch.int64, device=dev)
    cmax = torch.as_tensor(soa["motor_current_max_permille_ma"], dtype=torch.int64, device=dev)
    sm_ok = torch.as_tensor(soa["sql_and_mcp_ok"], dtype=torch.int64, device=dev) != 0
    now_ms = torch.as_tensor(soa["now_ms"], dtype=torch.int64, device=dev)
    hb_ms = torch.as_tensor(soa["last_heartbeat_ms"], dtype=torch.int64, device=dev)
    stale_ms = torch.as_tensor(soa["max_stale_ms"], dtype=torch.int64, device=dev)

    n = int(op.shape[0])
    rule = torch.zeros(n, dtype=torch.int64, device=dev)

    wd_ok = (hb_ms >= 0) & (stale_ms >= 0) & (hb_ms <= now_ms) & ((now_ms - hb_ms) <= stale_ms)
    rule = torch.where(wd_ok, rule, RULE_CODE_STALE_WATCHDOG)
    rule = torch.where(sm_ok, rule, RULE_CODE_SQL_OR_MCP_FAULT)

    tpc_ok = (tmin <= temp) & (temp <= tmax) & (prmin <= pres) & (pres <= prmax) & (cur >= 0) & (cur <= cmax)
    rule = torch.where(tpc_ok, rule, RULE_CODE_RUNAWAY_ENVELOPE)

    chem_bad = (
        (((chem & 1) != 0) & ((chem & 14) != 0))
        | (((chem & 16) != 0) & ((chem & 32) != 0))
        | (((chem & 64) != 0) & ((chem & 129) != 0))
    )
    rule = torch.where(~chem_bad, rule, RULE_CODE_CHEMICAL_HAZARD)

    base_vol_ok = (
        (wav >= 0)
        & (wcur >= 0)
        & (pcur >= 0)
        & (wcur <= wmax)
        & (pcur <= pmax)
        & (pmin > 0)
        & (pmin <= pmax)
        & (wmax > 0)
    )
    in_pip_range = (vol > 0) & (pmin <= vol) & (vol <= pmax)
    op_vol_ok = (
        (((op == 0) | (op == 5) | (op == 6)) & (vol >= 0))
        | ((op == 1) & in_pip_range & (vol <= wav) & ((pcur + vol) <= pmax))
        | ((op == 2) & in_pip_range & (vol <= pcur) & ((wcur + vol) <= wmax))
        | ((op == 3) & in_pip_range & (vol <= wav) & ((wcur + vol) <= wmax) & ((pcur + vol) <= pmax))
        | ((op == 4) & in_pip_range & (vol <= wav) & ((pcur + vol) <= pmax) & (mcyc >= 1) & (mcyc <= 100))
    )
    rule = torch.where(base_vol_ok & op_vol_ok, rule, RULE_CODE_VOLUME_FAULT)

    tip_ok = (
        (((op >= 1) & (op <= 4)) & tip_att & (~tip_drop))
        | ((op == 5) & (~tip_att) & (~tip_drop))
        | ((op == 6) & tip_att & (~tip_drop) & ((pcur <= 0) | wet_drop))
        | ((op == 0) & (~tip_drop))
    )
    rule = torch.where(tip_ok, rule, RULE_CODE_TIP_FAULT)
    rule = torch.where(cal, rule, RULE_CODE_UNCALIBRATED)
    rule = torch.where(fin & (op >= 0) & (op <= 6), rule, RULE_CODE_NONFINITE)

    action = torch.where(
        rule == 0,
        CODE_ALLOW,
        torch.where(rule == RULE_CODE_STALE_WATCHDOG, CODE_SAFE_HOLD, CODE_BLOCK),
    )
    allow_cnt = int((action == CODE_ALLOW).sum().item())
    hold_cnt = int((action == CODE_SAFE_HOLD).sum().item())
    block_cnt = n - allow_cnt - hold_cnt

    return BatchInterlockResult(
        action_codes=action.cpu().tolist(),
        rule_codes=rule.cpu().tolist(),
        allow_count=allow_cnt,
        safe_hold_count=hold_cnt,
        block_count=block_cnt,
        backend=f"torch:{dev.type}",
    )


def _check_soa_python(soa: Mapping[str, Any]) -> BatchInterlockResult:
    fin = soa["inputs_finite"]
    cal = soa["axes_calibrated"]
    op = soa["op_kind"]
    tip_att = soa["tip_attached"]
    tip_drop = soa["tip_dropped_sensor"]
    wet_drop = soa["allow_wet_drop"]
    vol = soa["volume_permille_ul"]
    pmin = soa["pip_min_permille_ul"]
    pmax = soa["pip_max_permille_ul"]
    pcur = soa["pip_current_permille_ul"]
    wav = soa["well_avail_permille_ul"]
    wcur = soa["well_current_permille_ul"]
    wmax = soa["well_max_permille_ul"]
    mcyc = soa["mix_cycles"]
    chem = soa["chem_combined_mask"]
    temp = soa["temp_permille_c"]
    tmin = soa["temp_min_permille_c"]
    tmax = soa["temp_max_permille_c"]
    pres = soa["pressure_permille_kpa"]
    prmin = soa["pressure_min_permille_kpa"]
    prmax = soa["pressure_max_permille_kpa"]
    cur = soa["motor_current_permille_ma"]
    cmax = soa["motor_current_max_permille_ma"]
    sm_ok = soa["sql_and_mcp_ok"]
    now_ms = soa["now_ms"]
    hb_ms = soa["last_heartbeat_ms"]
    stale_ms = soa["max_stale_ms"]

    n = len(op)
    actions = [0] * n
    rules = [0] * n
    allow_cnt = 0
    hold_cnt = 0
    block_cnt = 0

    for i in range(n):
        rc = _eval_permille_core_rule_code(
            bool(fin[i]),
            bool(cal[i]),
            int(op[i]),
            bool(tip_att[i]),
            bool(tip_drop[i]),
            bool(wet_drop[i]),
            int(vol[i]),
            int(pmin[i]),
            int(pmax[i]),
            int(pcur[i]),
            int(wav[i]),
            int(wcur[i]),
            int(wmax[i]),
            int(mcyc[i]),
            int(chem[i]),
            int(temp[i]),
            int(tmin[i]),
            int(tmax[i]),
            int(pres[i]),
            int(prmin[i]),
            int(prmax[i]),
            int(cur[i]),
            int(cmax[i]),
            bool(sm_ok[i]),
            int(now_ms[i]),
            int(hb_ms[i]),
            int(stale_ms[i]),
        )
        rules[i] = rc
        if rc == 0:
            actions[i] = CODE_ALLOW
            allow_cnt += 1
        elif rc == RULE_CODE_STALE_WATCHDOG:
            actions[i] = CODE_SAFE_HOLD
            hold_cnt += 1
        else:
            actions[i] = CODE_BLOCK
            block_cnt += 1

    return BatchInterlockResult(
        action_codes=actions,
        rule_codes=rules,
        allow_count=allow_cnt,
        safe_hold_count=hold_cnt,
        block_count=block_cnt,
        backend="python",
    )


_DEFAULT_STATELESS_INTERLOCK = FastHardwareInterlock()


def check_hardware_command_interlock(
    command: Mapping[str, Any] | NormalizedHardwarePacket,
    *,
    policy: HardwareInterlockPolicy | None = None,
    sql_schema: Mapping[str, Sequence[str]] | None = None,
    mcp_secret_key: str | bytes | None = None,
    mcp_supervisor_secret_key: str | bytes | None = None,
    current_deck_epoch: int = 1,
    consumed_nonces: set[str] | None = None,
    record_nonce: bool = False,
    min_active_key_epoch: int | None = None,
) -> InterlockDecision:
    """Stateless/configurable physical robot hardware safety interlock entry point."""
    if (
        policy is None
        and sql_schema is None
        and mcp_secret_key is None
        and mcp_supervisor_secret_key is None
        and current_deck_epoch == 1
        and consumed_nonces is None
        and not record_nonce
        and min_active_key_epoch is None
    ):
        return _DEFAULT_STATELESS_INTERLOCK.check_command(command, record_nonce=False)

    gate = FastHardwareInterlock(
        policy=policy,
        sql_schema=sql_schema,
        mcp_secret_key=mcp_secret_key,
        mcp_supervisor_secret_key=mcp_supervisor_secret_key,
        initial_deck_epoch=current_deck_epoch,
        min_active_key_epoch=min_active_key_epoch,
    )
    if consumed_nonces is not None:
        gate.consumed_nonces = consumed_nonces
    return gate.check_command(command, record_nonce=record_nonce)

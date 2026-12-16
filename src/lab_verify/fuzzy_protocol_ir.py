"""Verifiable Fuzzy-Modal Protocol DAG Intermediate Representation (`FuzzyProtocolDAG`).

Eliminates premature defuzzification and raw `: Bool` vague-flag illusions
(`ProtocolDAGCheck.noUnresolvedVague`) by preserving exact fixed-point trapezoidal
fuzzy numbers (`FuzzyVal`), outward-rounded permille `alpha`-cuts (`0..1000`),
parallel-branch conservative min/max volume bounds over causal DAGs, fuzzy temporal
difference-bound schedule witnesses, and phenomenological modal sensor contracts.

Maintains 100% bit-exact differential parity with `LabVerifyLean.verifyFuzzyProtocolDAG`
in `lean/LabVerifyLean.lean` and emits standalone `.lean` protocol modules in the
embedded `fuzzy_dag_protocol` Lean 4 DSL.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Any

from .mcp_gate import _resolve_autolab_lean_bin
from .protocol_dag import STEP_OP_CODES

FUZZY_DAG_SCHEMA_VERSION = "autolab-fuzzy-protocol-dag/v1"

# Algebraic hygiene state codes matching `LabVerifyLean.HygieneState.ofCode`
HYGIENE_OPEN_WITH_TIP_THAWED = "openWithTipThawed"
HYGIENE_SEALED_CLOSED = "sealedClosed"
HYGIENE_OPEN_PASSIVE_THAWED = "openPassiveThawed"
HYGIENE_FROZEN_UNTHAWED = "frozenUnthawed"
HYGIENE_UNSEALED_OPEN_NO_TIP = "unsealedOpenNoTip"

HYGIENE_STATE_CODES: dict[str, int] = {
    HYGIENE_OPEN_WITH_TIP_THAWED: 0,
    HYGIENE_SEALED_CLOSED: 1,
    HYGIENE_OPEN_PASSIVE_THAWED: 2,
    HYGIENE_FROZEN_UNTHAWED: 3,
    HYGIENE_UNSEALED_OPEN_NO_TIP: 4,
}

VERDICT_NECESSARILY_SAFE = "NECESSARILY_SAFE"
VERDICT_CORE_SAFE_NEEDS_NARROWING = "CORE_SAFE_NEEDS_NARROWING"
VERDICT_EPISTEMIC_SENSOR_REQUIRED = "EPISTEMIC_SENSOR_REQUIRED"
VERDICT_NECESSARILY_UNSAFE = "NECESSARILY_UNSAFE"

_OP_CODE_TO_LEAN: dict[int, str] = {
    0: ".pickUpTip",
    1: ".dropTip",
    2: ".openCap",
    3: ".closeCap",
    4: ".sealPlate",
    5: ".thaw",
    6: ".aspirate",
    7: ".dispense",
    8: ".transfer",
    9: ".mix",
    10: ".wash",
    11: ".incubate",
    12: ".vortex",
    13: ".centrifuge",
    14: ".thermocycle",
    15: ".measure",
}

_LIQUID_OPS = frozenset({"aspirate", "dispense", "transfer", "mix", "wash"})
_AGITATION_OR_THERMAL_OPS = frozenset({"vortex", "centrifuge", "thermocycle"})
_ASPIRATE_LIKE_OPS = frozenset({"aspirate", "transfer", "mix", "wash"})


def _ensure_elan_on_path() -> tuple[str | None, str | None]:
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        cur = os.environ.get("PATH", "")
        if str(elan_bin) not in cur.split(os.pathsep):
            os.environ["PATH"] = f"{elan_bin}{os.pathsep}{cur}"
    return shutil.which("lean"), shutil.which("lake")


def _lean_int_lit(v: int) -> str:
    return f"({v} : Int)" if v < 0 else str(v)


def _escape_lean_str(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


# ---------------------------------------------------------------------------
# 1. Exact Fixed-Point Intervals & Trapezoidal Fuzzy Numbers
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FuzzyInterval:
    """Closed integer interval `[lo, hi]` in exact scaled physical units (`nL`, `s`, `0.1 C`)."""

    lo: int
    hi: int

    def mem(self, x: int) -> bool:
        return self.lo <= x <= self.hi

    def add(self, other: FuzzyInterval) -> FuzzyInterval:
        return FuzzyInterval(self.lo + other.lo, self.hi + other.hi)

    def sub(self, other: FuzzyInterval) -> FuzzyInterval:
        return FuzzyInterval(self.lo - other.hi, self.hi - other.lo)

    def intersect(self, other: FuzzyInterval) -> FuzzyInterval | None:
        lo = max(self.lo, other.lo)
        hi = min(self.hi, other.hi)
        return FuzzyInterval(lo, hi) if lo <= hi else None


@dataclass(frozen=True)
class FuzzyVal:
    """Trapezoidal fuzzy quantity `<supp_lo, core_lo, core_hi, supp_hi>` over exact integers."""

    supp_lo: int
    core_lo: int
    core_hi: int
    supp_hi: int
    label: str = "crisp"

    def wf(self) -> bool:
        return self.supp_lo <= self.core_lo <= self.core_hi <= self.supp_hi

    @classmethod
    def crisp(cls, v: int, label: str = "crisp") -> FuzzyVal:
        iv = int(v)
        return cls(iv, iv, iv, iv, label=label)

    @classmethod
    def with_tol(cls, v: int, tol: int, label: str = "tol") -> FuzzyVal:
        iv = int(v)
        t = max(0, int(tol))
        return cls(iv - t, iv, iv, iv + t, label=label)

    def negate(self, label: str | None = None) -> FuzzyVal:
        """Exact signed negation `-[a, b, c, d] = [-d, -c, -b, -a]`."""
        lbl = label if label is not None else f"-{self.label}"
        return FuzzyVal(-self.supp_hi, -self.core_hi, -self.core_lo, -self.supp_lo, label=lbl)

    def core_interval(self) -> FuzzyInterval:
        return FuzzyInterval(self.core_lo, self.core_hi)

    def support_interval(self) -> FuzzyInterval:
        return FuzzyInterval(self.supp_lo, self.supp_hi)

    def defuzz_core(self) -> int:
        return (self.core_lo + self.core_hi) // 2

    def alpha_cut(self, alpha_permille: int) -> FuzzyInterval:
        """Outward-rounded integer `alpha`-cut matching `LabVerifyLean.FuzzyVal.alphaCut`."""
        if alpha_permille < 0:
            raise ValueError("alpha_permille must be non-negative")
        a = min(int(alpha_permille), 1000)
        lo = self.supp_lo + ((self.core_lo - self.supp_lo) * a) // 1000
        hi = self.supp_hi - ((self.supp_hi - self.core_hi) * a) // 1000
        return FuzzyInterval(lo, hi)

    def meet(self, other: FuzzyVal) -> FuzzyVal | None:
        """Contextual fuzzy meet (`q1 ⊓ q2`), returning `None` when supports are disjoint."""
        supp = self.support_interval().intersect(other.support_interval())
        if supp is None:
            return None
        core = self.core_interval().intersect(other.core_interval())
        lbl = f"{self.label}⊓{other.label}"
        if core is not None:
            return FuzzyVal(
                supp_lo=supp.lo,
                core_lo=max(supp.lo, core.lo),
                core_hi=min(supp.hi, core.hi),
                supp_hi=supp.hi,
                label=lbl,
            )
        return FuzzyVal(
            supp_lo=supp.lo,
            core_lo=supp.lo,
            core_hi=supp.hi,
            supp_hi=supp.hi,
            label=lbl,
        )

    def clamp_to_core(self) -> FuzzyVal:
        return FuzzyVal(
            supp_lo=self.core_lo,
            core_lo=self.core_lo,
            core_hi=self.core_hi,
            supp_hi=self.core_hi,
            label=f"{self.label}[core]",
        )

    def to_lean_dsl(self) -> str:
        if self.supp_lo == self.core_lo == self.core_hi == self.supp_hi:
            return f"fdag_qty% crisp({_lean_int_lit(self.core_lo)})"
        for dsl_ident, lex_val in _DSL_LEXICON_TOKENS.items():
            if (
                self.supp_lo == lex_val.supp_lo
                and self.core_lo == lex_val.core_lo
                and self.core_hi == lex_val.core_hi
                and self.supp_hi == lex_val.supp_hi
            ):
                return f"fdag_qty% ~{dsl_ident}"
        return (
            f"fdag_qty% trap({_lean_int_lit(self.supp_lo)}, {_lean_int_lit(self.core_lo)}, "
            f"{_lean_int_lit(self.core_hi)}, {_lean_int_lit(self.supp_hi)}; "
            f'"{_escape_lean_str(self.label)}")'
        )

    def to_tsv_trap(self) -> str:
        return f"{self.supp_lo}:{self.core_lo}:{self.core_hi}:{self.supp_hi}"


# Grounded wet-lab fuzzy lexicon (exact `nL`, `s`, `0.1 C`)
FUZZY_ROOM_TEMP = FuzzyVal(180, 210, 240, 270, label="~RT")
FUZZY_COLD_ROOM = FuzzyVal(20, 35, 50, 80, label="~cold_room")
FUZZY_ON_ICE = FuzzyVal(0, 0, 20, 40, label="~on_ice")
FUZZY_BODY_37C = FuzzyVal(365, 368, 372, 375, label="~37C")
FUZZY_OVERNIGHT = FuzzyVal(28800, 43200, 50400, 64800, label="~overnight(8-18h)")
FUZZY_BRIEFLY_WASH = FuzzyVal(10, 20, 45, 90, label="~briefly_wash")
FUZZY_BRIEFLY_DRY = FuzzyVal(180, 600, 900, 1200, label="~briefly_dry")
FUZZY_IMMEDIATELY_LAG = FuzzyVal(0, 0, 5, 15, label="~immediately")

_DSL_LEXICON_TOKENS: dict[str, FuzzyVal] = {
    "roomTemp": FUZZY_ROOM_TEMP,
    "coldRoom": FUZZY_COLD_ROOM,
    "onIce": FUZZY_ON_ICE,
    "body37C": FUZZY_BODY_37C,
    "overnight": FUZZY_OVERNIGHT,
    "brieflyWash": FUZZY_BRIEFLY_WASH,
    "brieflyDry": FUZZY_BRIEFLY_DRY,
    "immediately": FUZZY_IMMEDIATELY_LAG,
}

FUZZY_LEXICON: dict[str, FuzzyVal] = {
    "rt": FUZZY_ROOM_TEMP,
    "~rt": FUZZY_ROOM_TEMP,
    "room temperature": FUZZY_ROOM_TEMP,
    "room_temp": FUZZY_ROOM_TEMP,
    "cold room": FUZZY_COLD_ROOM,
    "~cold_room": FUZZY_COLD_ROOM,
    "on ice": FUZZY_ON_ICE,
    "~on_ice": FUZZY_ON_ICE,
    "37c": FUZZY_BODY_37C,
    "~37c": FUZZY_BODY_37C,
    "overnight": FUZZY_OVERNIGHT,
    "~overnight": FUZZY_OVERNIGHT,
    "o/n": FUZZY_OVERNIGHT,
    "briefly": FUZZY_BRIEFLY_WASH,
    "~briefly": FUZZY_BRIEFLY_WASH,
    "briefly_wash": FUZZY_BRIEFLY_WASH,
    "briefly_dry": FUZZY_BRIEFLY_DRY,
    "dry briefly": FUZZY_BRIEFLY_DRY,
    "immediately": FUZZY_IMMEDIATELY_LAG,
    "~immediately": FUZZY_IMMEDIATELY_LAG,
}

_UNIT_SEC: dict[str, float] = {
    "s": 1.0,
    "sec": 1.0,
    "secs": 1.0,
    "second": 1.0,
    "seconds": 1.0,
    "m": 60.0,
    "min": 60.0,
    "mins": 60.0,
    "minute": 60.0,
    "minutes": 60.0,
    "h": 3600.0,
    "hr": 3600.0,
    "hrs": 3600.0,
    "hour": 3600.0,
    "hours": 3600.0,
}

_UNIT_NL: dict[str, float] = {
    "nl": 1.0,
    "ul": 1000.0,
    "\u03bcl": 1000.0,
    "\u00b5l": 1000.0,
    "ml": 1_000_000.0,
}

_PAREN_RANGE_RE = re.compile(
    r"\(\s*(\d+(?:\.\d+)?)\s*(?:-\s*(\d+(?:\.\d+)?))?\s*([A-Za-z\u03bc\u00b5]+)\s*\)"
)
_APPROX_QTY_RE = re.compile(
    r"^(~|approx\.?\s*|about\s*|roughly\s*)?(\d+(?:\.\d+)?)\s*([A-Za-z\u03bc\u00b5]+)?$",
    re.IGNORECASE,
)


def parse_fuzzy_duration_s(raw: int | float | str | FuzzyVal) -> FuzzyVal:
    """Parse crisp, approximate (`~5 min`), lexical (`overnight`), or hinted (`dry briefly (10-15 min)`) durations."""
    if isinstance(raw, FuzzyVal):
        return raw
    if isinstance(raw, (int, float)):
        return FuzzyVal.crisp(round(float(raw)))

    text = raw.strip()
    hint_val: FuzzyVal | None = None
    hint_m = _PAREN_RANGE_RE.search(text)
    base_text = text
    if hint_m is not None:
        lo_f = float(hint_m.group(1))
        hi_f = float(hint_m.group(2)) if hint_m.group(2) is not None else lo_f
        u = hint_m.group(3).lower()
        scale = _UNIT_SEC.get(u)
        if scale is None:
            raise ValueError(f"unsupported duration unit in hint: {hint_m.group(0)!r}")
        lo_s = round(lo_f * scale)
        hi_s = round(hi_f * scale)
        hint_val = FuzzyVal(lo_s, lo_s, hi_s, hi_s, label=hint_m.group(0))
        base_text = (text[: hint_m.start()] + text[hint_m.end() :]).strip()

    norm = " ".join(base_text.lower().split())
    if norm in FUZZY_LEXICON:
        prior = FUZZY_LEXICON[norm]
        if hint_val is None:
            return prior
        merged = prior.meet(hint_val)
        if merged is None:
            raise ValueError(
                f"contradictory fuzzy duration modifier and parenthetical hint: {raw!r}"
            )
        return merged

    m = _APPROX_QTY_RE.match(base_text)
    if m is not None:
        is_approx = m.group(1) is not None
        val_f = float(m.group(2))
        unit = (m.group(3) or "s").lower()
        scale = _UNIT_SEC.get(unit)
        if scale is None:
            raise ValueError(f"unsupported duration unit in {raw!r}")
        center = round(val_f * scale)
        if is_approx:
            core_pad = max(1, round(center * 0.05))
            supp_pad = max(2, round(center * 0.20))
            base_fv = FuzzyVal(
                max(0, center - supp_pad),
                max(0, center - core_pad),
                center + core_pad,
                center + supp_pad,
                label=text,
            )
        else:
            base_fv = FuzzyVal.crisp(center, label=text)
        if hint_val is not None:
            merged = base_fv.meet(hint_val)
            if merged is None:
                raise ValueError(f"contradictory duration and hint: {raw!r}")
            return merged
        return base_fv

    raise ValueError(f"unrecognized fuzzy duration expression: {raw!r}")


def parse_fuzzy_volume_nl(raw: int | float | str | FuzzyVal) -> FuzzyVal:
    """Parse crisp (`50 uL`) or approximate (`~45 uL`) liquid volume into exact integer `nL`."""
    if isinstance(raw, FuzzyVal):
        return raw
    if isinstance(raw, (int, float)):
        return FuzzyVal.crisp(round(float(raw)))

    text = raw.strip()
    m = _APPROX_QTY_RE.match(text)
    if m is None:
        raise ValueError(f"unrecognized fuzzy volume expression: {raw!r}")
    is_approx = m.group(1) is not None
    val_f = float(m.group(2))
    unit = (m.group(3) or "nl").lower()
    scale = _UNIT_NL.get(unit)
    if scale is None:
        raise ValueError(f"unsupported volume unit in {raw!r}")
    center = round(val_f * scale)
    if is_approx:
        core_pad = max(1, round(center * 0.02))
        supp_pad = max(1, round(center * 0.12))
        return FuzzyVal(
            max(0, center - supp_pad),
            max(0, center - core_pad),
            center + core_pad,
            center + supp_pad,
            label=text,
        )
    return FuzzyVal.crisp(center, label=text)


# ---------------------------------------------------------------------------
# 2. `FuzzyProtocolDAG` Data Structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FuzzyWellSpec:
    well_id: int
    init_vol_nl: int
    cap_vol_nl: int
    dead_vol_nl: int = 0
    name: str = ""


@dataclass(frozen=True)
class FuzzyWellDelta:
    well_id: int
    delta_vol_nl: FuzzyVal
    pip_tol_nl: int = 0


@dataclass(frozen=True)
class FuzzyDagNode:
    step_id: int
    op: str
    reads: tuple[int, ...] = ()
    writes: tuple[int, ...] = ()
    well_deltas: tuple[FuzzyWellDelta, ...] = ()
    duration_s: FuzzyVal = field(default_factory=lambda: FuzzyVal.crisp(1))
    hygiene_state: str = HYGIENE_OPEN_WITH_TIP_THAWED
    evap_well_id: int | None = None
    evap_nl_per_hour: int = 0
    sensor_id_required: str | None = None
    phenomenon_label: str | None = None


@dataclass(frozen=True)
class FuzzyDagEdge:
    src: int
    dst: int
    min_lag_s: FuzzyVal = field(default_factory=lambda: FuzzyVal.crisp(0))
    max_lag_s: FuzzyVal | None = None


@dataclass(frozen=True)
class FuzzyProtocolDAG:
    nodes: tuple[FuzzyDagNode, ...]
    edges: tuple[FuzzyDagEdge, ...]
    wells: tuple[FuzzyWellSpec, ...]
    shared_source_wells: tuple[int, ...] = ()
    rank_pairs: tuple[tuple[int, int], ...] = ()
    start_pairs: tuple[tuple[int, int], ...] = ()
    available_sensors: tuple[str, ...] = ()
    schema_version: str = FUZZY_DAG_SCHEMA_VERSION

    def rank_of(self, step_id: int) -> int:
        for k, v in self.rank_pairs:
            if k == step_id:
                return v
        return 0

    def start_of(self, step_id: int) -> int:
        for k, v in self.start_pairs:
            if k == step_id:
                return v
        return 0

    def dur_of(self, step_id: int) -> FuzzyVal:
        for n in self.nodes:
            if n.step_id == step_id:
                return n.duration_s
        return FuzzyVal.crisp(0)


@dataclass(frozen=True)
class FuzzyDagVerdict:
    status: str
    passed: bool
    preserved_slack_s: int = 0
    tail_rule: str | None = None
    narrowed_dag: FuzzyProtocolDAG | None = None
    missing_sensor_id: str | None = None
    blocked_step_id: int | None = None
    violation_rule: str | None = None
    violation_detail: str | None = None


# ---------------------------------------------------------------------------
# 3. Exact `alpha`-Cut Abstract DAG Evaluator & 4-Valued Verifier
# ---------------------------------------------------------------------------


def _dag_has_causal_path(edges: Sequence[FuzzyDagEdge], fuel: int, u: int, v: int) -> bool:
    def _reach(rem: int, src: int, dst: int) -> bool:
        if src == dst:
            return True
        if rem == 0:
            return False
        return any(e.src == src and _reach(rem - 1, e.dst, dst) for e in edges)

    return any(e.src == u and _reach(fuel, e.dst, v) for e in edges)


def check_fuzzy_dag_well_formed(dag: FuzzyProtocolDAG) -> bool:
    if not dag.nodes:
        return False
    seen_ids: set[int] = set()
    for n in dag.nodes:
        if n.step_id in seen_ids:
            return False
        seen_ids.add(n.step_id)
        if n.op not in STEP_OP_CODES or n.hygiene_state not in HYGIENE_STATE_CODES:
            return False
        if not n.duration_s.wf() or not all(d.delta_vol_nl.wf() for d in n.well_deltas):
            return False
    for e in dag.edges:
        if e.src not in seen_ids or e.dst not in seen_ids:
            return False
        if not e.min_lag_s.wf():
            return False
        if e.max_lag_s is not None and not e.max_lag_s.wf():
            return False
    return True


def find_undischarged_modal_sensor(
    nodes: Sequence[FuzzyDagNode], available_sensors: Sequence[str]
) -> tuple[int, str] | None:
    avail = set(available_sensors)
    for n in nodes:
        if n.sensor_id_required is not None and n.sensor_id_required not in avail:
            return (n.step_id, n.sensor_id_required)
    return None


def check_fuzzy_node_hygiene(n: FuzzyDagNode) -> bool:
    if n.op in _LIQUID_OPS:
        return n.hygiene_state == HYGIENE_OPEN_WITH_TIP_THAWED
    if n.op in _AGITATION_OR_THERMAL_OPS:
        return n.hygiene_state == HYGIENE_SEALED_CLOSED
    if n.op in _ASPIRATE_LIKE_OPS:
        return n.hygiene_state == HYGIENE_OPEN_WITH_TIP_THAWED
    return n.hygiene_state != HYGIENE_FROZEN_UNTHAWED


def _is_fuzzy_pure_shared_drain(
    shared_sources: Sequence[int], n: FuzzyDagNode, wid: int
) -> bool:
    if wid not in shared_sources or wid in n.writes:
        return False
    for d in n.well_deltas:
        if d.well_id == wid:
            tol = max(0, d.pip_tol_nl)
            if d.delta_vol_nl.supp_hi + tol > 0:
                return False
    return True


def _fuzzy_node_effective_writes(n: FuzzyDagNode) -> list[int]:
    delta_wids = [
        d.well_id
        for d in n.well_deltas
        if d.delta_vol_nl.supp_lo != 0 or d.delta_vol_nl.supp_hi != 0 or d.pip_tol_nl != 0
    ]
    if (
        n.evap_well_id is not None
        and n.evap_nl_per_hour > 0
        and n.hygiene_state != HYGIENE_SEALED_CLOSED
    ):
        delta_wids = [n.evap_well_id, *delta_wids]
    return [*n.writes, *delta_wids]


def _has_fuzzy_resource_conflict(
    shared_sources: Sequence[int], u: FuzzyDagNode, v: FuzzyDagNode
) -> bool:
    u_writes = _fuzzy_node_effective_writes(u)
    v_writes = _fuzzy_node_effective_writes(v)
    candidates = [*u_writes, *u.reads, *v_writes, *v.reads]
    for r in candidates:
        uw = r in u_writes
        vw = r in v_writes
        ur = r in u.reads
        vr = r in v.reads
        haz = (uw and vr) or (ur and vw) or (uw and vw)
        if haz and not (
            _is_fuzzy_pure_shared_drain(shared_sources, u, r)
            and _is_fuzzy_pure_shared_drain(shared_sources, v, r)
        ):
            return True
    return False


def check_fuzzy_hazard_confluence(
    nodes: Sequence[FuzzyDagNode],
    edges: Sequence[FuzzyDagEdge],
    shared_sources: Sequence[int] = (),
) -> bool:
    fuel = len(nodes) + len(edges)
    for u in nodes:
        for v in nodes:
            if u.step_id == v.step_id:
                continue
            if _has_fuzzy_resource_conflict(shared_sources, u, v):
                if not (
                    _dag_has_causal_path(edges, fuel, u.step_id, v.step_id)
                    or _dag_has_causal_path(edges, fuel, v.step_id, u.step_id)
                ):
                    return False
    return True


def fuzzy_node_well_delta_at_alpha(
    alpha_permille: int, n: FuzzyDagNode, wid: int
) -> FuzzyInterval:
    acc = FuzzyInterval(0, 0)
    for d in n.well_deltas:
        if d.well_id == wid:
            iv = d.delta_vol_nl.alpha_cut(alpha_permille)
            tol = max(0, d.pip_tol_nl)
            acc = acc.add(FuzzyInterval(iv.lo - tol, iv.hi + tol))
    if (
        n.evap_well_id == wid
        and n.hygiene_state != HYGIENE_SEALED_CLOSED
        and n.evap_nl_per_hour > 0
    ):
        dur_iv = n.duration_s.alpha_cut(alpha_permille)
        evap_lo = (n.evap_nl_per_hour * max(0, dur_iv.lo)) // 3600
        evap_hi = (n.evap_nl_per_hour * max(0, dur_iv.hi) + 3599) // 3600
        acc = acc.add(FuzzyInterval(-evap_hi, -evap_lo))
    return acc


def _fuzzy_node_touches_well(n: FuzzyDagNode, wid: int) -> bool:
    if any(d.well_id == wid for d in n.well_deltas):
        return True
    return (
        n.evap_well_id == wid
        and n.evap_nl_per_hour > 0
        and n.hygiene_state != HYGIENE_SEALED_CLOSED
    )


def fuzzy_step_min_vol_at_alpha(
    alpha_permille: int,
    nodes: Sequence[FuzzyDagNode],
    edges: Sequence[FuzzyDagEdge],
    w: FuzzyWellSpec,
    s: FuzzyDagNode,
) -> int:
    fuel = len(nodes) + len(edges)
    ancestors = [
        u
        for u in nodes
        if u.step_id != s.step_id and _dag_has_causal_path(edges, fuel, u.step_id, s.step_id)
    ]
    parallel = [
        p
        for p in nodes
        if p.step_id != s.step_id
        and not _dag_has_causal_path(edges, fuel, p.step_id, s.step_id)
        and not _dag_has_causal_path(edges, fuel, s.step_id, p.step_id)
    ]
    anc_lo = sum(fuzzy_node_well_delta_at_alpha(alpha_permille, u, w.well_id).lo for u in ancestors)
    par_neg = sum(
        min(0, fuzzy_node_well_delta_at_alpha(alpha_permille, p, w.well_id).lo) for p in parallel
    )
    self_lo = fuzzy_node_well_delta_at_alpha(alpha_permille, s, w.well_id).lo
    return w.init_vol_nl + anc_lo + par_neg + self_lo


def fuzzy_step_max_vol_at_alpha(
    alpha_permille: int,
    nodes: Sequence[FuzzyDagNode],
    edges: Sequence[FuzzyDagEdge],
    w: FuzzyWellSpec,
    s: FuzzyDagNode,
) -> int:
    fuel = len(nodes) + len(edges)
    ancestors = [
        u
        for u in nodes
        if u.step_id != s.step_id and _dag_has_causal_path(edges, fuel, u.step_id, s.step_id)
    ]
    parallel = [
        p
        for p in nodes
        if p.step_id != s.step_id
        and not _dag_has_causal_path(edges, fuel, p.step_id, s.step_id)
        and not _dag_has_causal_path(edges, fuel, s.step_id, p.step_id)
    ]
    anc_hi = sum(fuzzy_node_well_delta_at_alpha(alpha_permille, u, w.well_id).hi for u in ancestors)
    par_pos = sum(
        max(0, fuzzy_node_well_delta_at_alpha(alpha_permille, p, w.well_id).hi) for p in parallel
    )
    self_hi = fuzzy_node_well_delta_at_alpha(alpha_permille, s, w.well_id).hi
    return w.init_vol_nl + anc_hi + par_pos + self_hi


def check_fuzzy_dag_volume_at_alpha(
    alpha_permille: int,
    nodes: Sequence[FuzzyDagNode],
    edges: Sequence[FuzzyDagEdge],
    wells: Sequence[FuzzyWellSpec],
) -> bool:
    declared_ids = {w.well_id for w in wells}
    for n in nodes:
        if any(d.well_id not in declared_ids for d in n.well_deltas):
            return False
        if n.evap_well_id is not None and n.evap_well_id not in declared_ids:
            return False
    for w in wells:
        if not (0 <= w.dead_vol_nl <= w.init_vol_nl <= w.cap_vol_nl):
            return False
        fin_lo = w.init_vol_nl + sum(
            fuzzy_node_well_delta_at_alpha(alpha_permille, n, w.well_id).lo for n in nodes
        )
        fin_hi = w.init_vol_nl + sum(
            fuzzy_node_well_delta_at_alpha(alpha_permille, n, w.well_id).hi for n in nodes
        )
        if not (w.dead_vol_nl <= fin_lo and fin_hi <= w.cap_vol_nl):
            return False
        for s in nodes:
            if _fuzzy_node_touches_well(s, w.well_id):
                lo = fuzzy_step_min_vol_at_alpha(alpha_permille, nodes, edges, w, s)
                hi = fuzzy_step_max_vol_at_alpha(alpha_permille, nodes, edges, w, s)
                if not (w.dead_vol_nl <= lo and hi <= w.cap_vol_nl):
                    return False
    return True


def check_fuzzy_temporal_schedule_at_alpha(
    alpha_permille: int, dag: FuzzyProtocolDAG
) -> bool:
    for e in dag.edges:
        src_start = dag.start_of(e.src)
        dst_start = dag.start_of(e.dst)
        dur_iv = dag.dur_of(e.src).alpha_cut(alpha_permille)
        min_lag_iv = e.min_lag_s.alpha_cut(alpha_permille)
        if src_start + dur_iv.hi + min_lag_iv.hi > dst_start:
            return False
        if e.max_lag_s is not None:
            max_lag_iv = e.max_lag_s.alpha_cut(alpha_permille)
            if dst_start > src_start + dur_iv.lo + max_lag_iv.lo:
                return False
    return True


def check_fuzzy_dag_at_alpha(
    dag: FuzzyProtocolDAG, alpha_permille: int = 0
) -> tuple[str, str] | None:
    """Exact mirror of `LabVerifyLean.checkFuzzyDAGAtAlpha`."""
    if not check_fuzzy_dag_well_formed(dag):
        return (
            "fuzzy_dag_well_formed_graph",
            "fuzzy protocol DAG is empty, has duplicate step IDs, dangling edges, or malformed fuzzy trapezoids",
        )
    if not all(dag.rank_of(e.src) < dag.rank_of(e.dst) for e in dag.edges):
        return (
            "fuzzy_dag_topological_cycle_or_rank_fault",
            "topological rank witness failed (directed cycle or rank(src) >= rank(dst))",
        )
    if not check_fuzzy_hazard_confluence(dag.nodes, dag.edges, dag.shared_source_wells):
        return (
            "fuzzy_dag_unscheduled_hazard_race",
            "conflicting RAW/WAR/WAW operations on a shared well lack causal ordering",
        )
    if not all(check_fuzzy_node_hygiene(n) for n in dag.nodes):
        return (
            "fuzzy_dag_hygiene_interlock_fault",
            "step hygiene state violates liquid tip/open-cap, sealed thermal/agitation, or thaw interlock",
        )
    if not check_fuzzy_dag_volume_at_alpha(alpha_permille, dag.nodes, dag.edges, dag.wells):
        return (
            "fuzzy_dag_volume_bounds_or_parallel_underflow",
            "fuzzy α-cut well volume underflows deadVolNl, overflows capVolNl, or exhausts parallel shared reservoir",
        )
    if not check_fuzzy_temporal_schedule_at_alpha(alpha_permille, dag):
        return (
            "fuzzy_dag_temporal_schedule_fault",
            "schedule witness violates α-cut minimum incubation lag or maximum quench deadline",
        )
    return None


def narrow_fuzzy_dag_to_core(dag: FuzzyProtocolDAG) -> FuzzyProtocolDAG:
    """Clamp fuzzy linguistic spreads to `[core_lo, core_hi]` while keeping hardware `pip_tol_nl`."""
    narrowed_nodes = tuple(
        FuzzyDagNode(
            step_id=n.step_id,
            op=n.op,
            reads=n.reads,
            writes=n.writes,
            well_deltas=tuple(
                FuzzyWellDelta(
                    well_id=d.well_id,
                    delta_vol_nl=d.delta_vol_nl.clamp_to_core(),
                    pip_tol_nl=d.pip_tol_nl,
                )
                for d in n.well_deltas
            ),
            duration_s=n.duration_s.clamp_to_core(),
            hygiene_state=n.hygiene_state,
            evap_well_id=n.evap_well_id,
            evap_nl_per_hour=n.evap_nl_per_hour,
            sensor_id_required=n.sensor_id_required,
            phenomenon_label=n.phenomenon_label,
        )
        for n in dag.nodes
    )
    narrowed_edges = tuple(
        FuzzyDagEdge(
            src=e.src,
            dst=e.dst,
            min_lag_s=e.min_lag_s.clamp_to_core(),
            max_lag_s=None if e.max_lag_s is None else e.max_lag_s.clamp_to_core(),
        )
        for e in dag.edges
    )
    return FuzzyProtocolDAG(
        nodes=narrowed_nodes,
        edges=narrowed_edges,
        wells=dag.wells,
        shared_source_wells=dag.shared_source_wells,
        rank_pairs=dag.rank_pairs,
        start_pairs=dag.start_pairs,
        available_sensors=dag.available_sensors,
        schema_version=dag.schema_version,
    )


def fuzzy_dag_total_slack_s(nodes: Sequence[FuzzyDagNode]) -> int:
    total = 0
    for n in nodes:
        spread = n.duration_s.supp_hi - n.duration_s.supp_lo
        if spread > 0:
            total += spread
    return total


def verify_fuzzy_protocol_dag(dag: FuzzyProtocolDAG) -> FuzzyDagVerdict:
    """Exact 4-valued mirror of `LabVerifyLean.verifyFuzzyProtocolDAG`."""
    missing = find_undischarged_modal_sensor(dag.nodes, dag.available_sensors)
    if missing is not None:
        sid, sensor_id = missing
        return FuzzyDagVerdict(
            status=VERDICT_EPISTEMIC_SENSOR_REQUIRED,
            passed=False,
            missing_sensor_id=sensor_id,
            blocked_step_id=sid,
        )

    support_viol = check_fuzzy_dag_at_alpha(dag, alpha_permille=0)
    if support_viol is None:
        return FuzzyDagVerdict(
            status=VERDICT_NECESSARILY_SAFE,
            passed=True,
            preserved_slack_s=fuzzy_dag_total_slack_s(dag.nodes),
        )

    narrowed = narrow_fuzzy_dag_to_core(dag)
    core_viol = check_fuzzy_dag_at_alpha(narrowed, alpha_permille=0)
    if core_viol is None:
        return FuzzyDagVerdict(
            status=VERDICT_CORE_SAFE_NEEDS_NARROWING,
            passed=True,
            tail_rule=support_viol[0],
            narrowed_dag=narrowed,
        )

    return FuzzyDagVerdict(
        status=VERDICT_NECESSARILY_UNSAFE,
        passed=False,
        violation_rule=core_viol[0],
        violation_detail=core_viol[1],
    )


# ---------------------------------------------------------------------------
# 4. High-Level Fuzzy Protocol DAG Compiler
# ---------------------------------------------------------------------------


def compile_fuzzy_protocol_dag(
    raw_steps: Sequence[Mapping[str, Any]],
    *,
    wells: Sequence[FuzzyWellSpec],
    edges: Sequence[FuzzyDagEdge] | None = None,
    shared_source_wells: Sequence[int] = (),
    available_sensors: Sequence[str] = (),
) -> FuzzyProtocolDAG:
    """Compile high-level fuzzy wet-lab step dicts into a scheduled `FuzzyProtocolDAG`."""
    well_by_name: dict[str, int] = {w.name: w.well_id for w in wells if w.name}
    well_ids = {w.well_id for w in wells}

    def _resolve_wid(ref: int | str) -> int:
        if isinstance(ref, int):
            if ref not in well_ids:
                raise ValueError(f"undeclared well_id {ref}")
            return ref
        if ref in well_by_name:
            return well_by_name[ref]
        if ref.isdigit() and int(ref) in well_ids:
            return int(ref)
        raise ValueError(f"undeclared well reference {ref!r}")

    built_nodes: list[FuzzyDagNode] = []
    for idx, step in enumerate(raw_steps):
        sid = int(step.get("step_id", idx))
        op = str(step["op"]).strip()
        dur = parse_fuzzy_duration_s(step.get("duration", 1))
        pip_tol_nl = int(step.get("pip_tol_nl", 0))
        sensor_req = step.get("sensor_id_required")
        phenom = step.get("phenomenon")

        reads: list[int] = [_resolve_wid(r) for r in step.get("reads", ())]
        writes: list[int] = [_resolve_wid(w) for w in step.get("writes", ())]
        deltas: list[FuzzyWellDelta] = []

        if op == "transfer":
            src_id = _resolve_wid(step["source"])
            dst_id = _resolve_wid(step["dest"])
            vol_fv = parse_fuzzy_volume_nl(step["volume"])
            if src_id not in reads:
                reads.append(src_id)
            if dst_id not in writes:
                writes.append(dst_id)
            if src_id not in shared_source_wells and src_id not in writes:
                writes.append(src_id)
            deltas.append(FuzzyWellDelta(src_id, vol_fv.negate(), pip_tol_nl=pip_tol_nl))
            deltas.append(FuzzyWellDelta(dst_id, vol_fv, pip_tol_nl=pip_tol_nl))
            default_hyg = HYGIENE_OPEN_WITH_TIP_THAWED
        elif op in _AGITATION_OR_THERMAL_OPS:
            if "well" in step:
                wid = _resolve_wid(step["well"])
                if wid not in reads:
                    reads.append(wid)
                if wid not in writes:
                    writes.append(wid)
            default_hyg = HYGIENE_SEALED_CLOSED
        elif op in _LIQUID_OPS:
            if "well" in step:
                wid = _resolve_wid(step["well"])
                if wid not in reads:
                    reads.append(wid)
                if wid not in writes:
                    writes.append(wid)
            default_hyg = HYGIENE_OPEN_WITH_TIP_THAWED
        else:
            if "well" in step:
                wid = _resolve_wid(step["well"])
                if wid not in reads:
                    reads.append(wid)
                if wid not in writes:
                    writes.append(wid)
            default_hyg = (
                HYGIENE_SEALED_CLOSED
                if bool(step.get("sealed", False))
                else HYGIENE_OPEN_PASSIVE_THAWED
            )

        for raw_d in step.get("well_deltas", ()):
            deltas.append(
                FuzzyWellDelta(
                    well_id=_resolve_wid(raw_d["well"]),
                    delta_vol_nl=parse_fuzzy_volume_nl(raw_d["delta_vol_nl"]),
                    pip_tol_nl=int(raw_d.get("pip_tol_nl", pip_tol_nl)),
                )
            )

        evap_wid = _resolve_wid(step["well"]) if ("evap_nl_per_hour" in step and "well" in step) else None
        evap_rate = int(step.get("evap_nl_per_hour", 0))
        hyg = str(step.get("hygiene_state", default_hyg))

        built_nodes.append(
            FuzzyDagNode(
                step_id=sid,
                op=op,
                reads=tuple(reads),
                writes=tuple(writes),
                well_deltas=tuple(deltas),
                duration_s=dur,
                hygiene_state=hyg,
                evap_well_id=evap_wid,
                evap_nl_per_hour=evap_rate,
                sensor_id_required=None if sensor_req is None else str(sensor_req),
                phenomenon_label=None if phenom is None else str(phenom),
            )
        )

    if edges is not None:
        built_edges = list(edges)
    else:
        # Synthesize minimal hazard-ordered causal edges in declaration order
        built_edges = []
        for j, nj in enumerate(built_nodes):
            for i in range(j - 1, -1, -1):
                ni = built_nodes[i]
                if _has_fuzzy_resource_conflict(shared_source_wells, ni, nj):
                    if not _dag_has_causal_path(built_edges, len(built_nodes) + len(built_edges), ni.step_id, nj.step_id):
                        min_lag = parse_fuzzy_duration_s(raw_steps[j].get("min_lag", 0))
                        max_lag_raw = raw_steps[j].get("max_lag")
                        max_lag = None if max_lag_raw is None else parse_fuzzy_duration_s(max_lag_raw)
                        built_edges.append(
                            FuzzyDagEdge(src=ni.step_id, dst=nj.step_id, min_lag_s=min_lag, max_lag_s=max_lag)
                        )

    # Compute topological ranks and conservative `0`-cut earliest valid start times
    node_map = {n.step_id: n for n in built_nodes}
    in_deg = {n.step_id: 0 for n in built_nodes}
    preds: dict[int, list[FuzzyDagEdge]] = {n.step_id: [] for n in built_nodes}
    succs: dict[int, list[int]] = {n.step_id: [] for n in built_nodes}
    for e in built_edges:
        if e.src in in_deg and e.dst in in_deg:
            in_deg[e.dst] += 1
            preds[e.dst].append(e)
            succs[e.src].append(e.dst)

    queue = sorted([sid for sid, deg in in_deg.items() if deg == 0])
    topo_order: list[int] = []
    ranks: dict[int, int] = {sid: 0 for sid in in_deg}
    while queue:
        u = queue.pop(0)
        topo_order.append(u)
        for v in succs[u]:
            ranks[v] = max(ranks[v], ranks[u] + 1)
            in_deg[v] -= 1
            if in_deg[v] == 0:
                queue.append(v)
                queue.sort()

    starts: dict[int, int] = {n.step_id: 0 for n in built_nodes}
    for sid in topo_order:
        req = 0
        for e in preds[sid]:
            dur_hi = node_map[e.src].duration_s.supp_hi
            lag_hi = e.min_lag_s.supp_hi
            req = max(req, starts[e.src] + max(0, dur_hi) + max(0, lag_hi))
        starts[sid] = req

    return FuzzyProtocolDAG(
        nodes=tuple(built_nodes),
        edges=tuple(built_edges),
        wells=tuple(wells),
        shared_source_wells=tuple(shared_source_wells),
        rank_pairs=tuple(sorted(ranks.items())),
        start_pairs=tuple(sorted(starts.items())),
        available_sensors=tuple(available_sensors),
    )


# ---------------------------------------------------------------------------
# 5. Embedded Lean 4 DSL Protocol Emitter & Live Kernel / TSV Parity Checkers
# ---------------------------------------------------------------------------


def emit_fuzzy_dag_lean_module(
    dag: FuzzyProtocolDAG,
    *,
    def_name: str = "generatedFuzzyDag",
    include_verdict_guard: bool = True,
) -> str:
    """Emit a standalone Lean 4.36.0 module defining `dag` via the `fuzzy_dag_protocol` DSL."""
    wells_lines = [
        f"      {{ wellId := {w.well_id}, initVolNl := {_lean_int_lit(w.init_vol_nl)}, "
        f"deadVolNl := {_lean_int_lit(w.dead_vol_nl)}, capVolNl := {_lean_int_lit(w.cap_vol_nl)} }}"
        for w in dag.wells
    ]

    nodes_lines: list[str] = []
    for n in dag.nodes:
        op_lean = _OP_CODE_TO_LEAN[STEP_OP_CODES[n.op]]
        rs = ", ".join(str(x) for x in n.reads)
        ws = ", ".join(str(x) for x in n.writes)
        ds = ", ".join(
            f"{{ wellId := {d.well_id}, deltaVolNl := {d.delta_vol_nl.to_lean_dsl()}, "
            f"pipTolNl := {_lean_int_lit(d.pip_tol_nl)} }}"
            for d in n.well_deltas
        )
        ev_w = "none" if n.evap_well_id is None else f"some {n.evap_well_id}"
        sens = (
            "none"
            if n.sensor_id_required is None
            else f'some "{_escape_lean_str(n.sensor_id_required)}"'
        )
        phen = (
            "none"
            if n.phenomenon_label is None
            else f'some "{_escape_lean_str(n.phenomenon_label)}"'
        )
        nodes_lines.append(
            f"      {{ stepId := {n.step_id}, op := {op_lean}, reads := [{rs}], writes := [{ws}], "
            f"wellDeltas := [{ds}], durationS := {n.duration_s.to_lean_dsl()}, "
            f"hygieneState := .{n.hygiene_state}, evapWellIdOpt := {ev_w}, "
            f"evapNlPerHour := {_lean_int_lit(n.evap_nl_per_hour)}, "
            f"sensorIdRequired := {sens}, phenomenonLabel := {phen} }}"
        )

    edges_lines: list[str] = []
    for e in dag.edges:
        max_opt = "none" if e.max_lag_s is None else f"some ({e.max_lag_s.to_lean_dsl()})"
        edges_lines.append(
            f"      {{ src := {e.src}, dst := {e.dst}, minLagS := {e.min_lag_s.to_lean_dsl()}, "
            f"maxLagSOpt := {max_opt} }}"
        )

    shared_str = ", ".join(str(x) for x in dag.shared_source_wells)
    ranks_str = ", ".join(f"({k}, {v})" for k, v in dag.rank_pairs)
    starts_str = ", ".join(f"({k}, {v})" for k, v in dag.start_pairs)
    sensors_str = ", ".join(f'"{_escape_lean_str(s)}"' for s in dag.available_sensors)

    lines = [
        "import LabVerifyLean",
        "open LabVerifyLean",
        "",
        f"def {def_name} : FuzzyProtocolDAG :=",
        "  fuzzy_dag_protocol",
        "    with_wells [",
        ",\n".join(wells_lines),
        "    ]",
        "    with_nodes [",
        ",\n".join(nodes_lines),
        "    ]",
        "    with_edges [",
        ",\n".join(edges_lines),
        "    ]",
        f"    shared_wells [{shared_str}]",
        f"    topo_ranks [{ranks_str}]",
        f"    schedule_starts [{starts_str}]",
        f"    mounted_sensors [{sensors_str}]",
    ]

    if include_verdict_guard:
        verdict = verify_fuzzy_protocol_dag(dag)
        lines.append("")
        if verdict.status == VERDICT_NECESSARILY_SAFE:
            lines.append(
                f"#guard match verifyFuzzyProtocolDAG {def_name} with\n"
                f"  | .necessarilySafe slack => slack == {_lean_int_lit(verdict.preserved_slack_s)}\n"
                f"  | _ => false"
            )
        elif verdict.status == VERDICT_CORE_SAFE_NEEDS_NARROWING:
            lines.append(
                f"#guard match verifyFuzzyProtocolDAG {def_name} with\n"
                f'  | .coreSafeNeedsNarrowing rule nd => rule == "{verdict.tail_rule}" && (checkFuzzyDAGAtAlpha 0 nd).isNone\n'
                f"  | _ => false"
            )
        elif verdict.status == VERDICT_EPISTEMIC_SENSOR_REQUIRED:
            lines.append(
                f"#guard match verifyFuzzyProtocolDAG {def_name} with\n"
                f'  | .epistemicSensorRequired sid st => sid == "{_escape_lean_str(verdict.missing_sensor_id or "")}" && st == {verdict.blocked_step_id}\n'
                f"  | _ => false"
            )
        else:
            lines.append(
                f"#guard match verifyFuzzyProtocolDAG {def_name} with\n"
                f'  | .necessarilyUnsafe v => v.rule == "{verdict.violation_rule}"\n'
                f"  | _ => false"
            )

    return "\n".join(lines) + "\n"


def verify_emitted_fuzzy_dag_lean(
    dag: FuzzyProtocolDAG,
    *,
    def_name: str = "generatedFuzzyDag",
    timeout_s: float = 60.0,
) -> tuple[bool, str]:
    """Compile an emitted `.lean` `fuzzy_dag_protocol` DSL file with live Lean 4.36.0 (`lake env lean`)."""
    lean_bin, lake_bin = _ensure_elan_on_path()
    if lean_bin is None or lake_bin is None:
        raise RuntimeError("Lean 4 toolchain (`lean`/`lake`) not found on PATH")

    lean_dir = Path(__file__).resolve().parents[2] / "lean"
    module_src = emit_fuzzy_dag_lean_module(dag, def_name=def_name, include_verdict_guard=True)
    with tempfile.TemporaryDirectory(prefix="fuzzy_dag_dsl_") as tmp_dir:
        lean_file = Path(tmp_dir) / "GeneratedFuzzyProtocol.lean"
        lean_file.write_text(module_src, encoding="utf-8", newline="\n")
        proc = subprocess.run(
            [lake_bin, "env", lean_bin, str(lean_file)],
            cwd=str(lean_dir),
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        diag = (proc.stdout + "\n" + proc.stderr).strip()
        return (proc.returncode == 0 and "warning:" not in diag.lower(), diag)


def serialize_fuzzy_dag_tsv_line(dag: FuzzyProtocolDAG) -> str:
    """Serialize `FuzzyProtocolDAG` into the 8-column `FDAG` TSV wire format for `lab-verify-lean --batch-tsv`."""
    sens_col = ",".join(dag.available_sensors) if dag.available_sensors else "_"
    shared_col = ",".join(str(x) for x in dag.shared_source_wells) if dag.shared_source_wells else "_"
    wells_col = (
        ";".join(
            f"{w.well_id},{w.init_vol_nl},{w.dead_vol_nl},{w.cap_vol_nl}" for w in dag.wells
        )
        if dag.wells
        else "_"
    )

    node_items: list[str] = []
    for n in dag.nodes:
        op_code = STEP_OP_CODES.get(n.op, 999)
        hyg_code = HYGIENE_STATE_CODES.get(n.hygiene_state, 999)
        r_str = "+".join(str(x) for x in n.reads) if n.reads else "_"
        w_str = "+".join(str(x) for x in n.writes) if n.writes else "_"
        d_str = (
            "+".join(
                f"{d.well_id}@{d.delta_vol_nl.to_tsv_trap()}@{d.pip_tol_nl}"
                for d in n.well_deltas
            )
            if n.well_deltas
            else "_"
        )
        ev_w = "_" if n.evap_well_id is None else str(n.evap_well_id)
        sens_s = "_" if n.sensor_id_required is None else n.sensor_id_required
        node_items.append(
            f"{n.step_id},{op_code},{r_str},{w_str},{d_str},{n.duration_s.to_tsv_trap()},"
            f"{hyg_code},{ev_w},{n.evap_nl_per_hour},{sens_s}"
        )
    nodes_col = ";".join(node_items) if node_items else "_"

    edge_items: list[str] = []
    for e in dag.edges:
        max_s = "_" if e.max_lag_s is None else e.max_lag_s.to_tsv_trap()
        edge_items.append(f"{e.src},{e.dst},{e.min_lag_s.to_tsv_trap()},{max_s}")
    edges_col = ";".join(edge_items) if edge_items else "_"

    ranks_col = ";".join(f"{k}:{v}" for k, v in dag.rank_pairs) if dag.rank_pairs else "_"
    starts_col = ";".join(f"{k}:{v}" for k, v in dag.start_pairs) if dag.start_pairs else "_"

    return "\t".join(
        ["FDAG", sens_col, shared_col, wells_col, nodes_col, edges_col, ranks_col, starts_col]
    )


def crosscheck_fuzzy_dag_lean_batch(
    dags: Sequence[FuzzyProtocolDAG],
    *,
    lean_kernel_bin: Path | None = None,
    timeout_s: float = 30.0,
) -> list[FuzzyDagVerdict]:
    """Evaluate a batch of `FuzzyProtocolDAG` packets via compiled `lab-verify-lean --batch-tsv`."""
    if not dags:
        return []
    _ensure_elan_on_path()
    bin_path = lean_kernel_bin or _resolve_autolab_lean_bin()
    if bin_path is None or not Path(bin_path).is_file():
        raise RuntimeError("compiled `lab-verify-lean` binary not found; run `cd lean && lake build`")

    payload = "\n".join(serialize_fuzzy_dag_tsv_line(d) for d in dags) + "\n"
    proc = subprocess.run(
        [str(bin_path), "--batch-tsv"],
        input=payload,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    out_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if len(out_lines) != len(dags):
        raise RuntimeError(
            f"expected {len(dags)} FDAG TSV responses, got {len(out_lines)}: {proc.stdout}\n{proc.stderr}"
        )

    verdicts: list[FuzzyDagVerdict] = []
    for dag, ln in zip(dags, out_lines):
        parts = ln.split("\t")
        if len(parts) >= 4 and parts[0] == "OK" and parts[2] == VERDICT_NECESSARILY_SAFE:
            verdicts.append(
                FuzzyDagVerdict(
                    status=VERDICT_NECESSARILY_SAFE,
                    passed=True,
                    preserved_slack_s=int(parts[3]),
                )
            )
        elif len(parts) >= 4 and parts[0] == "OK" and parts[2] == VERDICT_CORE_SAFE_NEEDS_NARROWING:
            verdicts.append(
                FuzzyDagVerdict(
                    status=VERDICT_CORE_SAFE_NEEDS_NARROWING,
                    passed=True,
                    tail_rule=parts[3],
                    narrowed_dag=narrow_fuzzy_dag_to_core(dag),
                )
            )
        elif len(parts) >= 5 and parts[0] == "REJECT" and parts[2] == VERDICT_EPISTEMIC_SENSOR_REQUIRED:
            verdicts.append(
                FuzzyDagVerdict(
                    status=VERDICT_EPISTEMIC_SENSOR_REQUIRED,
                    passed=False,
                    missing_sensor_id=parts[3],
                    blocked_step_id=int(parts[4]),
                )
            )
        elif len(parts) >= 5 and parts[0] == "REJECT" and parts[2] == VERDICT_NECESSARILY_UNSAFE:
            verdicts.append(
                FuzzyDagVerdict(
                    status=VERDICT_NECESSARILY_UNSAFE,
                    passed=False,
                    violation_rule=parts[3],
                    violation_detail=parts[4],
                )
            )
        else:
            raise RuntimeError(f"unexpected FDAG TSV line from lab-verify-lean: {ln!r}")
    return verdicts

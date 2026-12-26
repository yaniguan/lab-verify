"""Canonical `autolab-protocol-dag/v1` representation, SSA/Bernstein builder, deterministic rules, and formal verifier.

Matches `LabVerifyLean.verifyProtocolDAG` (`lean/LabVerifyLean.lean`) bit-for-bit over exact integer
nanoliters (`1 uL = 1,000 nL`) and integer seconds (`s`).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any, Mapping, Sequence

from .mcp_gate import _resolve_autolab_lean_bin
from .verdict import VerifyVerdict

PROTOCOL_DAG_SCHEMA_VERSION = "autolab-protocol-dag/v1"

STEP_OP_CODES: dict[str, int] = {
    "pick_up_tip": 0,
    "drop_tip": 1,
    "open_cap": 2,
    "close_cap": 3,
    "seal_plate": 4,
    "thaw": 5,
    "aspirate": 6,
    "dispense": 7,
    "transfer": 8,
    "mix": 9,
    "wash": 10,
    "incubate": 11,
    "vortex": 12,
    "centrifuge": 13,
    "thermocycle": 14,
    "measure": 15,
}
CODE_TO_STEP_OP: dict[int, str] = {v: k for k, v in STEP_OP_CODES.items()}

LIQUID_OPS: frozenset[str] = frozenset({"aspirate", "dispense", "transfer", "mix", "wash"})
AGITATION_OR_THERMAL_OPS: frozenset[str] = frozenset({"vortex", "centrifuge", "thermocycle"})
ASPIRATE_LIKE_OPS: frozenset[str] = frozenset({"aspirate", "transfer", "mix", "wash"})

DEFAULT_WELL_CAPACITY_NL = 300_000  # 300 uL standard 96-well plate well
DEFAULT_RESERVOIR_INIT_NL = 5_000_000  # 5,000 uL (5 mL) stock trough default
DEFAULT_RESERVOIR_CAP_NL = 15_000_000  # 15,000 uL (15 mL) trough capacity
DEFAULT_WASTE_CAP_NL = 50_000_000  # 50 mL liquid waste trough
DEFAULT_PIP_MIN_NL = 1_000  # 1 uL
DEFAULT_PIP_MAX_NL = 1_000_000  # 1,000 uL

_VOLUME_STR_RE = re.compile(
    r"^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+))\s*(nl|ul|\u03bcl|\u00b5l|ml|l)\s*$",
    re.IGNORECASE,
)
_DURATION_STR_RE = re.compile(
    r"^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+))\s*(ms|s|sec|secs|second|seconds|m|min|mins|minute|minutes|h|hr|hrs|hour|hours)\s*$",
    re.IGNORECASE,
)
_TEMP_STR_RE = re.compile(
    r"^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+))\s*\u00b0?\s*([ckf]?)\s*$",
    re.IGNORECASE,
)

VAGUE_QUANTITY_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"\ba\s+splash(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\bsplashes\s+of\b", re.IGNORECASE),
    re.compile(r"\ba\s+pinch(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\ba\s+dash(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\ba\s+dab(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\ba\s+scoop(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\ba\s+spatula\s+tip(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\ba\s+few\s+drops(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\bseveral\s+drops(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\b1\s*[-–]\s*2\s+drops(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\ba\s+drop\s+or\s+two\b", re.IGNORECASE),
    re.compile(r"\ba\s+drop\s+of\b", re.IGNORECASE),
    re.compile(r"\bgenerous\s+amount(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\bliberal\s+amount(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\b(?:small|tiny|minimal|trace)\s+amount(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\benough\s+to\s+(?:cover|submerge|wet)\b", re.IGNORECASE),
    re.compile(r"\bsufficient\s+to\s+(?:cover|submerge)\b", re.IGNORECASE),
    re.compile(r"\bplenty\s+of\b", re.IGNORECASE),
    re.compile(r"\bunmeasured\b", re.IGNORECASE),
    re.compile(r"\ba\s+bit\s+of\b", re.IGNORECASE),
    re.compile(r"\ba\s+little\s+bit(?:\s+of)?\b", re.IGNORECASE),
    re.compile(r"\bsome\s+(?:acid|base|buffer|enzyme|solvent|water|reagent|ethanol|etoh|pbs|dmso|thf|hcl|media|medium|lysate|acetone)\b", re.IGNORECASE),
    re.compile(r"\bto\s+taste\b", re.IGNORECASE),
    re.compile(r"\bas\s+(?:needed|required)\b", re.IGNORECASE),
    re.compile(r"\bq\.?s\.?\b", re.IGNORECASE),
)


def is_shared_source_name(name: str) -> bool:
    low = name.strip().lower()
    return low.startswith(("res:", "reservoir:", "stock:", "trough:", "reagent:"))


def is_waste_name(name: str) -> bool:
    low = name.strip().lower()
    return low in {"waste", "trash", "trash:1", "sink"} or low.startswith("waste:")


def canonicalize_well_name(raw: str) -> str:
    s = raw.strip()
    if not s:
        return "plate:A1"
    if ":" in s:
        prefix, rest = s.split(":", 1)
        p_low = prefix.strip().lower()
        if p_low in {"res", "reservoir", "stock", "trough", "reagent"}:
            return f"{p_low}:{rest.strip()}"
        if p_low in {"waste", "trash"}:
            return f"{p_low}:{rest.strip()}"
        if re.match(r"^[A-Ha-h](?:1[0-2]|[1-9])$", rest.strip()):
            return f"{p_low}:{rest.strip().upper()}"
        return f"{p_low}:{rest.strip()}"
    if s.lower() in {"waste", "trash", "sink"}:
        return "waste"
    if re.match(r"^[A-Ha-h](?:1[0-2]|[1-9])$", s):
        return f"plate:{s.upper()}"
    if re.match(r"^(?:tube|vial|reactor)[_-]?[A-Za-z0-9]+$", s, re.IGNORECASE):
        return f"vessel:{s.lower()}"
    return f"res:{re.sub(r'[^a-zA-Z0-9_]+', '_', s.lower()).strip('_') or 'stock'}"


def detect_vague_quantity(text: str) -> str | None:
    for pat in VAGUE_QUANTITY_PATTERNS:
        m = pat.search(text)
        if m is not None:
            return m.group(0).strip()
    return None


def parse_volume_to_nl(value: Any, unit: str | None = None) -> tuple[bool, int, str | None]:
    """Convert numeric or string volume into exact integer nanoliters (`1 uL = 1,000 nL`)."""
    if isinstance(value, bool) or value is None:
        return False, 0, f"invalid volume value {value!r}"
    if isinstance(value, (int, float)):
        fval = float(value)
        if not math.isfinite(fval):
            return False, 0, f"non-finite volume {value!r}"
        eff_unit = (unit or "uL").strip().lower()
        scale = _volume_unit_scale_nl(eff_unit)
        if scale is None:
            return False, 0, f"unsupported volume unit {unit!r}"
        nl = int(round(fval * scale))
        if nl == 0 and fval != 0.0:
            nl = 1 if fval > 0.0 else -1
        return True, nl, None
    if isinstance(value, str):
        vague = detect_vague_quantity(value)
        if vague is not None:
            return False, 0, f"vague quantity {vague!r} cannot be canonicalized"
        m = _VOLUME_STR_RE.match(value)
        if m is not None:
            num = float(m.group(1))
            if not math.isfinite(num):
                return False, 0, f"non-finite volume {value!r}"
            scale = _volume_unit_scale_nl(m.group(2).lower())
            assert scale is not None
            nl = int(round(num * scale))
            return True, nl, None
        try:
            num = float(value.strip())
            if not math.isfinite(num):
                return False, 0, f"non-finite volume {value!r}"
            scale = _volume_unit_scale_nl((unit or "uL").strip().lower())
            if scale is None:
                return False, 0, f"unsupported volume unit {unit!r}"
            return True, int(round(num * scale)), None
        except ValueError:
            return False, 0, f"unparseable volume {value!r}"
    return False, 0, f"unsupported volume type {type(value).__name__}"


def _volume_unit_scale_nl(unit_low: str) -> float | None:
    if unit_low == "nl":
        return 1.0
    if unit_low in {"ul", "\u03bcl", "\u00b5l"}:
        return 1_000.0
    if unit_low == "ml":
        return 1_000_000.0
    if unit_low == "l":
        return 1_000_000_000.0
    return None


def parse_duration_to_s(value: Any, unit: str | None = None) -> tuple[bool, int, str | None]:
    """Canonicalize benchtop duration shorthand (`'O/N'`, `'overnight'`, `'5 min'`) to integer seconds."""
    if isinstance(value, bool) or value is None:
        return False, 0, f"invalid duration {value!r}"
    if isinstance(value, (int, float)):
        fval = float(value)
        if not math.isfinite(fval) or fval < 0.0:
            return False, 0, f"negative or non-finite duration {value!r}"
        mult = _duration_unit_scale_s((unit or "s").strip().lower())
        if mult is None:
            return False, 0, f"unsupported duration unit {unit!r}"
        return True, max(0, int(round(fval * mult))), None
    if isinstance(value, str):
        low = value.strip().lower()
        if low in {"overnight", "o/n", "on", "o.n."}:
            return True, 57_600, None  # 16 hours standard overnight bench incubation
        if low in {"immediate", "immediately", "now"}:
            return True, 0, None
        m = _DURATION_STR_RE.match(low)
        if m is not None:
            fval = float(m.group(1))
            if not math.isfinite(fval) or fval < 0.0:
                return False, 0, f"negative or non-finite duration {value!r}"
            mult = _duration_unit_scale_s(m.group(2).lower())
            assert mult is not None
            return True, max(0, int(round(fval * mult))), None
        try:
            fval = float(low)
            if not math.isfinite(fval) or fval < 0.0:
                return False, 0, f"negative or non-finite duration {value!r}"
            return True, max(0, int(round(fval))), None
        except ValueError:
            return False, 0, f"unparseable duration {value!r}"
    return False, 0, f"unsupported duration type {type(value).__name__}"


def _duration_unit_scale_s(unit_low: str) -> float | None:
    if unit_low == "ms":
        return 0.001
    if unit_low in {"s", "sec", "secs", "second", "seconds"}:
        return 1.0
    if unit_low in {"m", "min", "mins", "minute", "minutes"}:
        return 60.0
    if unit_low in {"h", "hr", "hrs", "hour", "hours"}:
        return 3600.0
    return None


def parse_temperature_to_milli_c(value: Any) -> tuple[bool, int, str | None]:
    """Canonicalize benchtop temperature shorthand (`'RT'`, `'on ice'`, `'37C'`) to integer milli-Celsius."""
    if isinstance(value, bool) or value is None:
        return False, 25_000, f"invalid temperature {value!r}"
    if isinstance(value, (int, float)):
        fval = float(value)
        if not math.isfinite(fval):
            return False, 25_000, f"non-finite temperature {value!r}"
        return True, int(round(fval * 1_000.0)), None
    if isinstance(value, str):
        low = value.strip().lower()
        if low in {"rt", "room temp", "room temperature", "ambient"}:
            return True, 25_000, None
        if low in {"ice", "on ice", "ice bath", "ice-cold", "chilled on ice"}:
            return True, 4_000, None
        if low in {"boil", "boiling"}:
            return True, 100_000, None
        m = _TEMP_STR_RE.match(low)
        if m is not None:
            fval = float(m.group(1))
            if not math.isfinite(fval):
                return False, 25_000, f"non-finite temperature {value!r}"
            scale_u = m.group(2).lower() or "c"
            if scale_u == "c":
                return True, int(round(fval * 1_000.0)), None
            if scale_u == "k":
                return True, int(round((fval - 273.15) * 1_000.0)), None
            if scale_u == "f":
                return True, int(round(((fval - 32.0) * 5.0 / 9.0) * 1_000.0)), None
        return False, 25_000, f"unparseable temperature {value!r}"
    return False, 25_000, f"unsupported temperature type {type(value).__name__}"


@dataclass(frozen=True)
class WellDeltaSpec:
    well: str
    well_id: int
    delta_vol_nl: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "well": self.well,
            "well_id": self.well_id,
            "delta_vol_nl": self.delta_vol_nl,
        }


@dataclass(frozen=True)
class WellDeclaration:
    name: str
    well_id: int
    init_vol_nl: int
    cap_vol_nl: int
    is_shared_source: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "well_id": self.well_id,
            "init_vol_nl": self.init_vol_nl,
            "cap_vol_nl": self.cap_vol_nl,
            "is_shared_source": self.is_shared_source,
        }


@dataclass(frozen=True)
class ProtocolStepNode:
    step_id: int
    op: str
    description: str = ""
    reads: tuple[str, ...] = ()
    writes: tuple[str, ...] = ()
    well_deltas: tuple[WellDeltaSpec, ...] = ()
    volume_nl: int = 0
    duration_s: int = 1
    temp_milli_c: int | None = None
    reagent: str | None = None
    branch_id: str = "main"
    needs_tip: bool = False
    needs_open_cap: bool = False
    needs_sealed: bool = False
    tip_mounted: bool = True
    cap_open: bool = True
    container_sealed: bool = False
    reagent_thawed: bool = True
    vague_quantity: str | None = None
    metadata: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "step_id": self.step_id,
            "op": self.op,
            "description": self.description,
            "reads": list(self.reads),
            "writes": list(self.writes),
            "well_deltas": [d.to_dict() for d in self.well_deltas],
            "volume_nl": self.volume_nl,
            "duration_s": self.duration_s,
            "temp_milli_c": self.temp_milli_c,
            "reagent": self.reagent,
            "branch_id": self.branch_id,
            "needs_tip": self.needs_tip,
            "needs_open_cap": self.needs_open_cap,
            "needs_sealed": self.needs_sealed,
            "tip_mounted": self.tip_mounted,
            "cap_open": self.cap_open,
            "container_sealed": self.container_sealed,
            "reagent_thawed": self.reagent_thawed,
        }
        if self.vague_quantity is not None:
            out["vague_quantity"] = self.vague_quantity
        if self.metadata:
            out["metadata"] = dict(self.metadata)
        return out


@dataclass(frozen=True)
class DependencyEdge:
    src: int
    dst: int
    hazard: str = "RAW"
    resource: str = ""
    min_lag_s: int = 0
    max_lag_s: int | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "src": self.src,
            "dst": self.dst,
            "hazard": self.hazard,
            "resource": self.resource,
            "min_lag_s": self.min_lag_s,
            "max_lag_s": self.max_lag_s,
        }


@dataclass(frozen=True)
class DAGAnalysisReport:
    node_count: int
    edge_count: int
    hasse_edge_count: int
    wavefronts: tuple[tuple[int, ...], ...]
    depth: int
    max_parallel_width: int
    serial_duration_s: int
    critical_path_makespan_s: int
    parallel_speedup: float
    critical_path_nodes: tuple[int, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "node_count": self.node_count,
            "edge_count": self.edge_count,
            "hasse_edge_count": self.hasse_edge_count,
            "wavefronts": [list(layer) for layer in self.wavefronts],
            "depth": self.depth,
            "max_parallel_width": self.max_parallel_width,
            "serial_duration_s": self.serial_duration_s,
            "critical_path_makespan_s": self.critical_path_makespan_s,
            "parallel_speedup": round(self.parallel_speedup, 6),
            "critical_path_nodes": list(self.critical_path_nodes),
        }


@dataclass(frozen=True)
class ProtocolDAG:
    protocol_id: str
    nodes: tuple[ProtocolStepNode, ...]
    edges: tuple[DependencyEdge, ...]
    wells: tuple[WellDeclaration, ...]
    rank_map: dict[int, int]
    start_times_s: dict[int, int]
    resource_ids: dict[str, int] = field(default_factory=dict)
    no_unresolved_vague: bool = True
    rules_compliant: bool = True
    rule_violations: tuple[str, ...] = ()
    rule_repairs_applied: tuple[str, ...] = ()
    schema_version: str = PROTOCOL_DAG_SCHEMA_VERSION

    @property
    def shared_source_well_ids(self) -> tuple[int, ...]:
        return tuple(w.well_id for w in self.wells if w.is_shared_source)

    def analyze(self) -> DAGAnalysisReport:
        return analyze_protocol_dag(self)

    def transitive_reduction(self) -> tuple[DependencyEdge, ...]:
        return compute_transitive_reduction(self.nodes, self.edges)

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "protocol_id": self.protocol_id,
            "nodes": [n.to_dict() for n in self.nodes],
            "edges": [e.to_dict() for e in self.edges],
            "wells": [w.to_dict() for w in self.wells],
            "rank_map": {str(k): int(v) for k, v in sorted(self.rank_map.items())},
            "start_times_s": {str(k): int(v) for k, v in sorted(self.start_times_s.items())},
            "resource_ids": {str(k): int(v) for k, v in sorted(self.resource_ids.items())},
            "no_unresolved_vague": self.no_unresolved_vague,
            "rules_compliant": self.rules_compliant,
            "rule_violations": list(self.rule_violations),
            "rule_repairs_applied": list(self.rule_repairs_applied),
            "analysis": self.analyze().to_dict(),
        }

    def to_json(self, *, indent: int | None = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent, sort_keys=True)

    def sha256(self) -> str:
        canonical_payload = {
            "schema_version": self.schema_version,
            "protocol_id": self.protocol_id,
            "nodes": [n.to_dict() for n in self.nodes],
            "edges": [e.to_dict() for e in self.edges],
            "wells": [w.to_dict() for w in self.wells],
            "rank_map": {str(k): int(v) for k, v in sorted(self.rank_map.items())},
            "start_times_s": {str(k): int(v) for k, v in sorted(self.start_times_s.items())},
        }
        encoded = json.dumps(canonical_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        return hashlib.sha256(encoded).hexdigest()

    @classmethod
    def from_dict(cls, raw: Mapping[str, Any]) -> ProtocolDAG:
        wells = tuple(
            WellDeclaration(
                name=str(w["name"]),
                well_id=int(w["well_id"]),
                init_vol_nl=int(w["init_vol_nl"]),
                cap_vol_nl=int(w["cap_vol_nl"]),
                is_shared_source=bool(w.get("is_shared_source", False)),
            )
            for w in raw.get("wells", [])
        )
        nodes = tuple(
            ProtocolStepNode(
                step_id=int(n["step_id"]),
                op=str(n["op"]),
                description=str(n.get("description", "")),
                reads=tuple(str(r) for r in n.get("reads", [])),
                writes=tuple(str(w) for w in n.get("writes", [])),
                well_deltas=tuple(
                    WellDeltaSpec(
                        well=str(d["well"]),
                        well_id=int(d["well_id"]),
                        delta_vol_nl=int(d["delta_vol_nl"]),
                    )
                    for d in n.get("well_deltas", [])
                ),
                volume_nl=int(n.get("volume_nl", 0)),
                duration_s=int(n.get("duration_s", 1)),
                temp_milli_c=None if n.get("temp_milli_c") is None else int(n["temp_milli_c"]),
                reagent=None if n.get("reagent") is None else str(n["reagent"]),
                branch_id=str(n.get("branch_id", "main")),
                needs_tip=bool(n.get("needs_tip", False)),
                needs_open_cap=bool(n.get("needs_open_cap", False)),
                needs_sealed=bool(n.get("needs_sealed", False)),
                tip_mounted=bool(n.get("tip_mounted", True)),
                cap_open=bool(n.get("cap_open", True)),
                container_sealed=bool(n.get("container_sealed", False)),
                reagent_thawed=bool(n.get("reagent_thawed", True)),
                vague_quantity=n.get("vague_quantity"),
                metadata=dict(n.get("metadata", {})),
            )
            for n in raw.get("nodes", [])
        )
        edges = tuple(
            DependencyEdge(
                src=int(e["src"]),
                dst=int(e["dst"]),
                hazard=str(e.get("hazard", "RAW")),
                resource=str(e.get("resource", "")),
                min_lag_s=int(e.get("min_lag_s", 0)),
                max_lag_s=None if e.get("max_lag_s") is None else int(e["max_lag_s"]),
            )
            for e in raw.get("edges", [])
        )
        res_ids = {str(k): int(v) for k, v in raw.get("resource_ids", {}).items()}
        if not res_ids:
            res_ids = _build_resource_id_table(wells, nodes)
        return cls(
            protocol_id=str(raw.get("protocol_id", "protocol-dag")),
            nodes=nodes,
            edges=edges,
            wells=wells,
            rank_map={int(k): int(v) for k, v in raw.get("rank_map", {}).items()},
            start_times_s={int(k): int(v) for k, v in raw.get("start_times_s", {}).items()},
            resource_ids=res_ids,
            no_unresolved_vague=bool(raw.get("no_unresolved_vague", True)),
            rules_compliant=bool(raw.get("rules_compliant", True)),
            rule_violations=tuple(str(x) for x in raw.get("rule_violations", [])),
            rule_repairs_applied=tuple(str(x) for x in raw.get("rule_repairs_applied", [])),
            schema_version=str(raw.get("schema_version", PROTOCOL_DAG_SCHEMA_VERSION)),
        )

    def to_mermaid(self) -> str:
        lines = ["flowchart TD"]
        for n in self.nodes:
            vol_txt = f" {n.volume_nl / 1000.0:g} uL" if n.volume_nl > 0 else ""
            t_start = self.start_times_s.get(n.step_id, 0)
            label = f"S{n.step_id}: {n.op}{vol_txt} (t={t_start}s, d={n.duration_s}s)"
            safe_lbl = label.replace('"', "'")
            lines.append(f'  S{n.step_id}["{safe_lbl}"]')
        for e in self.edges:
            lag_parts = [e.hazard]
            if e.min_lag_s > 0:
                lag_parts.append(f"min={e.min_lag_s}s")
            if e.max_lag_s is not None:
                lag_parts.append(f"max={e.max_lag_s}s")
            edge_lbl = " ".join(p for p in lag_parts if p)
            lines.append(f'  S{e.src} -->|"{edge_lbl}"| S{e.dst}')
        return "\n".join(lines)

    def to_dot(self) -> str:
        lines = [f'digraph "{self.protocol_id}" {{', "  rankdir=TB;"]
        for n in self.nodes:
            vol_txt = f" {n.volume_nl / 1000.0:g}uL" if n.volume_nl > 0 else ""
            t_start = self.start_times_s.get(n.step_id, 0)
            lbl = f"S{n.step_id}: {n.op}{vol_txt}\\nt={t_start}s ({n.duration_s}s)"
            lines.append(f'  S{n.step_id} [shape=box, label="{lbl}"];')
        for e in self.edges:
            extra = f", max={e.max_lag_s}s" if e.max_lag_s is not None else ""
            lbl = f"{e.hazard} (min={e.min_lag_s}s{extra})"
            lines.append(f'  S{e.src} -> S{e.dst} [label="{lbl}"];')
        lines.append("}")
        return "\n".join(lines)

    def to_lean_tsv_line(self) -> str:
        """Serialize `ProtocolDAG` into the 9-column `DAG` batch TSV wire format of `lab-verify-lean`."""
        res_map = dict(self.resource_ids) if self.resource_ids else _build_resource_id_table(self.wells, self.nodes)
        vague_flag = "1" if self.no_unresolved_vague else "0"
        rules_flag = "1" if self.rules_compliant else "0"
        shared_str = (
            ",".join(str(wid) for wid in self.shared_source_well_ids)
            if self.shared_source_well_ids
            else "_"
        )
        wells_str = (
            ";".join(f"{w.well_id},{w.init_vol_nl},{w.cap_vol_nl}" for w in self.wells)
            if self.wells
            else "_"
        )
        node_items: list[str] = []
        for n in self.nodes:
            op_code = STEP_OP_CODES.get(n.op, 99)
            r_ids = [str(res_map[r]) for r in n.reads if r in res_map]
            w_ids = [str(res_map[w]) for w in n.writes if w in res_map]
            d_items = [f"{d.well_id}:{d.delta_vol_nl}" for d in n.well_deltas]
            node_items.append(
                ",".join(
                    [
                        str(n.step_id),
                        str(op_code),
                        "+".join(r_ids) if r_ids else "_",
                        "+".join(w_ids) if w_ids else "_",
                        "+".join(d_items) if d_items else "_",
                        str(max(0, int(n.duration_s))),
                        "1" if n.needs_tip else "0",
                        "1" if n.needs_open_cap else "0",
                        "1" if n.needs_sealed else "0",
                        "1" if n.tip_mounted else "0",
                        "1" if n.cap_open else "0",
                        "1" if n.container_sealed else "0",
                        "1" if n.reagent_thawed else "0",
                    ]
                )
            )
        nodes_str = ";".join(node_items) if node_items else "_"
        edge_items: list[str] = []
        for e in self.edges:
            max_str = "_" if e.max_lag_s is None else str(e.max_lag_s)
            edge_items.append(f"{e.src},{e.dst},{max(0, int(e.min_lag_s))},{max_str}")
        edges_str = ";".join(edge_items) if edge_items else "_"
        ranks_str = (
            ";".join(f"{k}:{v}" for k, v in sorted(self.rank_map.items()))
            if self.rank_map
            else "_"
        )
        starts_str = (
            ";".join(f"{k}:{v}" for k, v in sorted(self.start_times_s.items()))
            if self.start_times_s
            else "_"
        )
        return "\t".join(
            [
                "DAG",
                vague_flag,
                rules_flag,
                shared_str,
                wells_str,
                nodes_str,
                edges_str,
                ranks_str,
                starts_str,
            ]
        )


def _build_resource_id_table(
    wells: Sequence[WellDeclaration],
    nodes: Sequence[ProtocolStepNode],
) -> dict[str, int]:
    mapping: dict[str, int] = {}
    max_wid = -1
    for w in wells:
        mapping[w.name] = w.well_id
        if w.well_id > max_wid:
            max_wid = w.well_id
    next_id = max(1000, max_wid + 1)
    for n in nodes:
        for d in n.well_deltas:
            if d.well not in mapping:
                mapping[d.well] = d.well_id
                if d.well_id >= next_id:
                    next_id = d.well_id + 1
        for res in (*n.reads, *n.writes):
            if res not in mapping:
                mapping[res] = next_id
                next_id += 1
    return mapping


# ---------------------------------------------------------------------------
# Deterministic Rule Engine (6 Canonical Wet-Lab & Chemical Rules)
# ---------------------------------------------------------------------------


class UnitCanonicalizationRule:
    """Rule 1: Canonicalize shorthand volumes (`nL`), durations (`s`), and temperatures (`mC`)."""

    name = "unit_canonicalization"

    def apply(
        self,
        raw_steps: Sequence[Mapping[str, Any]],
    ) -> tuple[list[dict[str, Any]], list[str], list[str]]:
        normalized: list[dict[str, Any]] = []
        violations: list[str] = []
        repairs: list[str] = []

        for idx, raw in enumerate(raw_steps):
            step = dict(raw)
            sid = int(step.get("step_id", idx))
            op = str(step.get("op") or step.get("type") or "incubate").strip().lower()
            op = _canonical_op_name(op)
            step["op"] = op

            # Volume canonicalization
            if "volume_nl" in step and step["volume_nl"] is not None and not isinstance(step["volume_nl"], bool):
                try:
                    vnl = int(step["volume_nl"])
                    if vnl < 0:
                        violations.append(f"step {sid}: negative volume_nl {vnl}")
                    step["volume_nl"] = vnl
                except (TypeError, ValueError):
                    violations.append(f"step {sid}: invalid volume_nl {step['volume_nl']!r}")
                    step["volume_nl"] = 0
            elif any(k in step for k in ("volume", "vol", "volume_ul")):
                raw_v = step.get("volume", step.get("vol", step.get("volume_ul")))
                unit = step.get("unit")
                if "volume_ul" in step and unit is None:
                    unit = "uL"
                ok, vnl, err = parse_volume_to_nl(raw_v, unit)
                if not ok:
                    if err and "vague quantity" in err:
                        step["vague_quantity"] = detect_vague_quantity(str(raw_v)) or str(raw_v)
                    else:
                        violations.append(f"step {sid}: {err}")
                    step["volume_nl"] = 0
                else:
                    if vnl < 0:
                        violations.append(f"step {sid}: negative volume {vnl} nL")
                    elif op in LIQUID_OPS and vnl == 0:
                        violations.append(f"step {sid}: zero liquid volume on {op}")
                    step["volume_nl"] = vnl
                    if isinstance(raw_v, str) or unit in {"mL", "L", "\u03bcL", "\u00b5L"}:
                        repairs.append(f"step {sid}: canonicalized volume {raw_v!r} -> {vnl} nL")
            else:
                step["volume_nl"] = int(step.get("volume_nl", 0))
                if op in LIQUID_OPS and not step.get("vague_quantity") and not step.get("well_deltas"):
                    violations.append(f"step {sid}: liquid op {op!r} missing explicit volume")

            # Duration canonicalization
            if "duration_s" in step and isinstance(step["duration_s"], int) and not isinstance(step["duration_s"], bool):
                if step["duration_s"] < 0:
                    violations.append(f"step {sid}: negative duration_s {step['duration_s']}")
            elif any(k in step for k in ("duration", "duration_s", "time")):
                raw_d = step.get("duration", step.get("duration_s", step.get("time")))
                ok_d, dur_s, err_d = parse_duration_to_s(raw_d, step.get("duration_unit"))
                if not ok_d:
                    violations.append(f"step {sid}: {err_d}")
                    step["duration_s"] = 1
                else:
                    step["duration_s"] = max(1, dur_s) if dur_s > 0 else (1 if op != "incubate" else 0)
                    if isinstance(raw_d, str):
                        repairs.append(f"step {sid}: canonicalized duration {raw_d!r} -> {step['duration_s']} s")
            else:
                step["duration_s"] = _default_op_duration_s(op)

            # Temperature canonicalization
            if any(k in step for k in ("temp", "temperature", "temp_c")) and step.get("temp_milli_c") is None:
                raw_t = step.get("temp", step.get("temperature", step.get("temp_c")))
                if raw_t is not None:
                    ok_t, mc, err_t = parse_temperature_to_milli_c(raw_t)
                    if not ok_t:
                        violations.append(f"step {sid}: {err_t}")
                    else:
                        step["temp_milli_c"] = mc
                        if isinstance(raw_t, str):
                            repairs.append(f"step {sid}: canonicalized temperature {raw_t!r} -> {mc} mC")

            normalized.append(step)
        return normalized, violations, repairs


class NoVagueQuantityRule:
    """Rule 2: Deterministically reject ambiguous/unquantified wet-lab amounts without hallucinating."""

    name = "no_vague_quantity"

    def apply(
        self,
        steps: Sequence[dict[str, Any]],
    ) -> tuple[bool, list[str]]:
        violations: list[str] = []
        for idx, step in enumerate(steps):
            sid = int(step.get("step_id", idx))
            vague = step.get("vague_quantity")
            if vague:
                violations.append(f"step {sid}: unresolved vague quantity {vague!r}")
                continue
            desc = str(step.get("description", ""))
            detected = detect_vague_quantity(desc)
            if detected is not None:
                step["vague_quantity"] = detected
                violations.append(f"step {sid}: vague quantity phrase {detected!r} in description")
        return len(violations) == 0, violations


class RetroactiveClauseOrderRule:
    """Rule 3: Reorder steps and synthesize causal edges when retroactive prerequisites appear after main action."""

    name = "retroactive_clause_order"

    def apply(
        self,
        steps: Sequence[dict[str, Any]],
        *,
        auto_repair: bool = True,
    ) -> tuple[list[dict[str, Any]], list[str], list[str]]:
        out = [dict(s) for s in steps]
        violations: list[str] = []
        repairs: list[str] = []

        # Check explicit `after_steps` / `prereq_step_ids` where prerequisite has a higher index than consumer
        id_to_pos = {int(s.get("step_id", idx)): idx for idx, s in enumerate(out)}
        needs_sort = False
        for idx, s in enumerate(out):
            sid = int(s.get("step_id", idx))
            prereqs = [int(p) for p in s.get("prereq_step_ids", s.get("after_step_ids", []))]
            for pid in prereqs:
                if pid in id_to_pos and id_to_pos[pid] > idx:
                    if auto_repair:
                        needs_sort = True
                        repairs.append(
                            f"reordered retroactive prerequisite step {pid} before dependent step {sid}"
                        )
                    else:
                        violations.append(
                            f"step {sid} appears before its retroactive prerequisite step {pid}"
                        )

        if needs_sort and auto_repair:
            out = _toposort_step_dicts_with_prereqs(out)
        return out, violations, repairs


class TipHygieneRule:
    """Rule 4: Enforce tip attachment before liquid ops and prevent cross-reagent contamination."""

    name = "tip_hygiene"

    def apply(
        self,
        steps: Sequence[dict[str, Any]],
        *,
        auto_repair: bool = True,
    ) -> tuple[list[dict[str, Any]], list[str], list[str]]:
        out: list[dict[str, Any]] = []
        violations: list[str] = []
        repairs: list[str] = []

        has_explicit_tip_ops = any(str(s.get("op")) in {"pick_up_tip", "drop_tip"} for s in steps)
        tip_mounted = not has_explicit_tip_ops
        active_reagent: str | None = None

        for idx, orig in enumerate(steps):
            s = dict(orig)
            op = str(s.get("op", "incubate"))
            sid = int(s.get("step_id", idx))

            if op == "pick_up_tip":
                if tip_mounted and has_explicit_tip_ops:
                    if auto_repair:
                        out.append({"op": "drop_tip", "description": "auto-drop used tip before pick_up_tip", "branch_id": s.get("branch_id", "main"), "duration_s": 2, "tip_mounted": True})
                        repairs.append(f"inserted drop_tip before double pick_up_tip at step {sid}")
                    else:
                        violations.append(f"step {sid}: pick_up_tip while tip already mounted")
                tip_mounted = True
                active_reagent = None
                s["tip_mounted"] = True
                out.append(s)
                continue

            if op == "drop_tip":
                if not tip_mounted and has_explicit_tip_ops:
                    if auto_repair:
                        repairs.append(f"skipped redundant drop_tip at step {sid}")
                        continue
                    violations.append(f"step {sid}: drop_tip without mounted tip")
                s["tip_mounted"] = tip_mounted
                tip_mounted = False
                active_reagent = None
                out.append(s)
                continue

            if op in LIQUID_OPS:
                s["needs_tip"] = True
                step_reag = str(s.get("reagent") or s.get("source") or "")
                explicit_tip_flag = s.get("tip_mounted")

                if explicit_tip_flag is False:
                    if auto_repair:
                        s["tip_mounted"] = True
                        tip_mounted = True
                        repairs.append(f"step {sid}: mounted clean tip before {op}")
                    else:
                        violations.append(f"step {sid}: {op} attempted without mounted tip")
                elif has_explicit_tip_ops and not tip_mounted:
                    if auto_repair:
                        out.append({"op": "pick_up_tip", "description": f"auto-pick tip for {op}", "branch_id": s.get("branch_id", "main"), "duration_s": 2, "tip_mounted": False})
                        tip_mounted = True
                        s["tip_mounted"] = True
                        active_reagent = step_reag
                        repairs.append(f"inserted pick_up_tip before {op} at step {sid}")
                    else:
                        s["tip_mounted"] = False
                        violations.append(f"step {sid}: {op} without prior pick_up_tip")
                elif (
                    active_reagent
                    and step_reag
                    and active_reagent != step_reag
                    and s.get("reuse_dirty_tip") is True
                ):
                    if auto_repair:
                        s["reuse_dirty_tip"] = False
                        s["tip_mounted"] = True
                        repairs.append(
                            f"step {sid}: enforced fresh tip switch between {active_reagent!r} and {step_reag!r}"
                        )
                    else:
                        violations.append(
                            f"step {sid}: cross-reagent tip contamination ({active_reagent!r} -> {step_reag!r})"
                        )
                else:
                    s["tip_mounted"] = True
                    active_reagent = step_reag or active_reagent

            out.append(s)
        return out, violations, repairs


class CapSealThermalRule:
    """Rule 5: Enforce open cap before pipetting, sealed vessel before vortex/centrifuge/thermocycle, and thaw before aspirate."""

    name = "cap_seal_thermal"

    def apply(
        self,
        steps: Sequence[dict[str, Any]],
        *,
        auto_repair: bool = True,
    ) -> tuple[list[dict[str, Any]], list[str], list[str]]:
        out: list[dict[str, Any]] = []
        violations: list[str] = []
        repairs: list[str] = []

        well_sealed: dict[str, bool] = {}
        well_cap_open: dict[str, bool] = {}
        well_thawed: dict[str, bool] = {}

        for idx, orig in enumerate(steps):
            s = dict(orig)
            op = str(s.get("op", "incubate"))
            sid = int(s.get("step_id", idx))
            target_wells = _extract_step_target_wells(s)
            branch = str(s.get("branch_id", "main"))

            if op == "open_cap":
                for w in target_wells:
                    well_cap_open[w] = True
                    well_sealed[w] = False
                s["cap_open"] = True
                s["container_sealed"] = False
                out.append(s)
                continue

            if op in {"close_cap", "seal_plate"}:
                for w in target_wells:
                    well_cap_open[w] = False
                    well_sealed[w] = True
                s["cap_open"] = False
                s["container_sealed"] = True
                out.append(s)
                continue

            if op == "thaw":
                for w in target_wells:
                    well_thawed[w] = True
                s["reagent_thawed"] = True
                out.append(s)
                continue

            if op in LIQUID_OPS:
                s["needs_open_cap"] = True
                # Check frozen reagent source
                if op in ASPIRATE_LIKE_OPS and s.get("reagent_thawed") is False:
                    if auto_repair:
                        src_w = canonicalize_well_name(str(s.get("source") or (target_wells[0] if target_wells else "res:stock")))
                        out.append(
                            {
                                "op": "thaw",
                                "well": src_w,
                                "description": f"auto-thaw {src_w} prior to {op}",
                                "duration_s": 120,
                                "branch_id": branch,
                                "reagent_thawed": True,
                            }
                        )
                        well_thawed[src_w] = True
                        s["reagent_thawed"] = True
                        repairs.append(f"inserted thaw on {src_w} before {op} at step {sid}")
                    else:
                        violations.append(f"step {sid}: {op} from frozen/unthawed reagent")

                is_closed = (
                    s.get("cap_open") is False
                    or s.get("container_sealed") is True
                    or any(well_sealed.get(w, False) or not well_cap_open.get(w, True) for w in target_wells)
                )
                if is_closed:
                    if auto_repair:
                        for w in target_wells:
                            if well_sealed.get(w, False) or not well_cap_open.get(w, True):
                                out.append(
                                    {
                                        "op": "open_cap",
                                        "well": w,
                                        "description": f"auto-open cap on {w} before {op}",
                                        "duration_s": 2,
                                        "branch_id": branch,
                                        "cap_open": True,
                                        "container_sealed": False,
                                    }
                                )
                                well_cap_open[w] = True
                                well_sealed[w] = False
                        s["cap_open"] = True
                        s["container_sealed"] = False
                        repairs.append(f"step {sid}: opened cap/unsealed container before {op}")
                    else:
                        violations.append(f"step {sid}: {op} attempted on capped or sealed container")
                else:
                    s["cap_open"] = True
                    s["container_sealed"] = False

            elif op in AGITATION_OR_THERMAL_OPS:
                s["needs_sealed"] = True
                explicitly_unsealed = (
                    s.get("container_sealed") is False
                    and "container_sealed" in orig
                ) or (s.get("cap_open") is True and "cap_open" in orig)
                currently_open = any(not well_sealed.get(w, False) for w in target_wells)
                if explicitly_unsealed or currently_open:
                    if auto_repair:
                        seal_target = target_wells[0] if target_wells else "plate:A1"
                        out.append(
                            {
                                "op": "seal_plate",
                                "wells": list(target_wells) if target_wells else [seal_target],
                                "well": seal_target,
                                "description": f"auto-seal vessel before {op}",
                                "duration_s": 3,
                                "branch_id": branch,
                                "cap_open": False,
                                "container_sealed": True,
                            }
                        )
                        for w in (target_wells or [seal_target]):
                            well_sealed[w] = True
                            well_cap_open[w] = False
                        s["cap_open"] = False
                        s["container_sealed"] = True
                        repairs.append(f"inserted seal_plate before {op} at step {sid}")
                    else:
                        s["cap_open"] = True
                        s["container_sealed"] = False
                        violations.append(f"step {sid}: {op} requires sealed/closed container")
                else:
                    s["cap_open"] = False
                    s["container_sealed"] = True

            out.append(s)
        return out, violations, repairs


class PipetteCapacityRule:
    """Rule 6: Enforce pipette volume bounds (`[pip_min_nl, pip_max_nl]`), splitting multi-stroke transfers in repair mode."""

    def __init__(
        self,
        *,
        pip_min_nl: int = DEFAULT_PIP_MIN_NL,
        pip_max_nl: int = DEFAULT_PIP_MAX_NL,
    ) -> None:
        self.pip_min_nl = pip_min_nl
        self.pip_max_nl = pip_max_nl

    def apply(
        self,
        steps: Sequence[dict[str, Any]],
        *,
        auto_repair: bool = True,
    ) -> tuple[list[dict[str, Any]], list[str], list[str]]:
        out: list[dict[str, Any]] = []
        violations: list[str] = []
        repairs: list[str] = []

        for idx, orig in enumerate(steps):
            s = dict(orig)
            op = str(s.get("op", "incubate"))
            sid = int(s.get("step_id", idx))
            vnl = int(s.get("volume_nl", 0))

            if op in LIQUID_OPS and not s.get("vague_quantity") and vnl > 0:
                if vnl < self.pip_min_nl:
                    violations.append(
                        f"step {sid}: volume {vnl} nL below pipette minimum {self.pip_min_nl} nL"
                    )
                    out.append(s)
                    continue
                if vnl > self.pip_max_nl:
                    if auto_repair and op in {"transfer", "dispense", "aspirate"}:
                        strokes = math.ceil(vnl / self.pip_max_nl)
                        base_chunk = vnl // strokes
                        rem = vnl % strokes
                        for k in range(strokes):
                            chunk = base_chunk + (1 if k < rem else 0)
                            sub = dict(s)
                            sub["volume_nl"] = chunk
                            sub["description"] = (
                                f"{s.get('description', op)} [stroke {k + 1}/{strokes}]".strip()
                            )
                            out.append(sub)
                        repairs.append(
                            f"step {sid}: split {vnl} nL {op} into {strokes} strokes <= {self.pip_max_nl} nL"
                        )
                        continue
                    violations.append(
                        f"step {sid}: volume {vnl} nL exceeds pipette maximum {self.pip_max_nl} nL"
                    )

            out.append(s)
        return out, violations, repairs


class DeterministicRuleEngine:
    """Composable deterministic pre-verification rule pipeline."""

    def __init__(
        self,
        *,
        pip_min_nl: int = DEFAULT_PIP_MIN_NL,
        pip_max_nl: int = DEFAULT_PIP_MAX_NL,
        auto_repair: bool = True,
    ) -> None:
        self.auto_repair = auto_repair
        self.unit_rule = UnitCanonicalizationRule()
        self.vague_rule = NoVagueQuantityRule()
        self.retro_rule = RetroactiveClauseOrderRule()
        self.tip_rule = TipHygieneRule()
        self.seal_rule = CapSealThermalRule()
        self.pipette_rule = PipetteCapacityRule(pip_min_nl=pip_min_nl, pip_max_nl=pip_max_nl)

    def run(
        self,
        raw_steps: Sequence[Mapping[str, Any]],
    ) -> tuple[list[dict[str, Any]], bool, bool, list[str], list[str]]:
        steps, v1, r1 = self.unit_rule.apply(raw_steps)
        no_vague, v2 = self.vague_rule.apply(steps)
        steps, v3, r3 = self.retro_rule.apply(steps, auto_repair=self.auto_repair)
        steps, v4, r4 = self.tip_rule.apply(steps, auto_repair=self.auto_repair)
        steps, v5, r5 = self.seal_rule.apply(steps, auto_repair=self.auto_repair)
        steps, v6, r6 = self.pipette_rule.apply(steps, auto_repair=self.auto_repair)

        violations = v1 + v2 + v3 + v4 + v5 + v6
        repairs = r1 + r3 + r4 + r5 + r6
        for new_idx, st in enumerate(steps):
            st["step_id"] = new_idx
        rules_ok = len(v1 + v3 + v4 + v5 + v6) == 0
        return steps, no_vague, rules_ok, violations, repairs


# ---------------------------------------------------------------------------
# SSA / Bernstein Dependency Builder, Hasse Reduction & Bellman-Ford Solver
# ---------------------------------------------------------------------------


def _canonical_op_name(op: str) -> str:
    aliases = {
        "pickup_tip": "pick_up_tip",
        "pick_tip": "pick_up_tip",
        "droptip": "drop_tip",
        "open": "open_cap",
        "uncap": "open_cap",
        "decapping": "open_cap",
        "close": "close_cap",
        "cap": "close_cap",
        "seal": "seal_plate",
        "pipette": "transfer",
        "add": "transfer",
        "aliquot": "transfer",
        "chill": "incubate",
        "heat": "incubate",
        "cool": "incubate",
        "hold": "incubate",
        "wait": "incubate",
        "stir": "mix",
        "spin": "centrifuge",
        "pcr": "thermocycle",
        "read": "measure",
        "detect": "measure",
    }
    # Fail closed: never silently coerce unknown operations into "incubate".
    return aliases.get(op, op)


def _default_op_duration_s(op: str) -> int:
    defaults = {
        "pick_up_tip": 2,
        "drop_tip": 2,
        "open_cap": 2,
        "close_cap": 2,
        "seal_plate": 3,
        "thaw": 120,
        "aspirate": 4,
        "dispense": 4,
        "transfer": 5,
        "mix": 8,
        "wash": 12,
        "incubate": 60,
        "vortex": 15,
        "centrifuge": 60,
        "thermocycle": 1800,
        "measure": 10,
    }
    return defaults.get(op, 5)


def _extract_step_target_wells(step: Mapping[str, Any]) -> list[str]:
    wells: list[str] = []
    if isinstance(step.get("wells"), Sequence) and not isinstance(step.get("wells"), (str, bytes)):
        for w in step["wells"]:
            cw = canonicalize_well_name(str(w))
            if cw not in wells and not is_shared_source_name(cw) and not is_waste_name(cw):
                wells.append(cw)
    for key in ("dest", "well", "loc", "target", "vessel"):
        val = step.get(key)
        if isinstance(val, str) and val.strip():
            cw = canonicalize_well_name(val)
            if cw not in wells and not is_shared_source_name(cw) and not is_waste_name(cw):
                wells.append(cw)
    if not wells:
        src = step.get("source")
        if isinstance(src, str) and src.strip():
            cw = canonicalize_well_name(src)
            if cw not in wells and not is_shared_source_name(cw) and not is_waste_name(cw):
                wells.append(cw)
    return wells


def _toposort_step_dicts_with_prereqs(steps: list[dict[str, Any]]) -> list[dict[str, Any]]:
    n = len(steps)
    old_ids = [int(s.get("step_id", i)) for i, s in enumerate(steps)]
    id_to_idx = {oid: i for i, oid in enumerate(old_ids)}
    adj: dict[int, list[int]] = {i: [] for i in range(n)}
    indeg = [0] * n
    for i, s in enumerate(steps):
        prereqs = [int(p) for p in s.get("prereq_step_ids", s.get("after_step_ids", []))]
        for pid in prereqs:
            if pid in id_to_idx and id_to_idx[pid] != i:
                u = id_to_idx[pid]
                adj[u].append(i)
                indeg[i] += 1
    ready = [i for i in range(n) if indeg[i] == 0]
    order: list[int] = []
    while ready:
        ready.sort()
        u = ready.pop(0)
        order.append(u)
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                ready.append(v)
    if len(order) < n:
        for i in range(n):
            if i not in order:
                order.append(i)
    reordered: list[dict[str, Any]] = []
    old_to_new: dict[int, int] = {}
    for new_pos, old_pos in enumerate(order):
        old_to_new[old_ids[old_pos]] = new_pos
    for new_pos, old_pos in enumerate(order):
        cp = dict(steps[old_pos])
        old_p = [int(p) for p in cp.get("prereq_step_ids", cp.get("after_step_ids", []))]
        cp["prereq_step_ids"] = [old_to_new[p] for p in old_p if p in old_to_new]
        cp.pop("after_step_ids", None)
        cp["step_id"] = new_pos
        reordered.append(cp)
    return reordered


def build_protocol_dag(
    steps_or_spec: Sequence[Mapping[str, Any]] | Mapping[str, Any],
    *,
    protocol_id: str = "protocol-dag",
    initial_wells: Mapping[str, Mapping[str, Any] | int] | None = None,
    apply_rules: bool = True,
    auto_repair_rules: bool = True,
    pip_min_nl: int = DEFAULT_PIP_MIN_NL,
    pip_max_nl: int = DEFAULT_PIP_MAX_NL,
    reduce_transitive: bool = True,
) -> ProtocolDAG:
    """Compile a step list or structured spec into a canonical `autolab-protocol-dag/v1` `ProtocolDAG`."""
    if isinstance(steps_or_spec, Mapping):
        if steps_or_spec.get("schema_version") == PROTOCOL_DAG_SCHEMA_VERSION and "nodes" in steps_or_spec:
            return ProtocolDAG.from_dict(steps_or_spec)
        raw_steps = list(steps_or_spec.get("steps", []))
        protocol_id = str(steps_or_spec.get("protocol_id", protocol_id))
        if initial_wells is None and isinstance(steps_or_spec.get("wells"), Mapping):
            initial_wells = steps_or_spec["wells"]
    else:
        raw_steps = list(steps_or_spec)

    if apply_rules:
        engine = DeterministicRuleEngine(
            pip_min_nl=pip_min_nl,
            pip_max_nl=pip_max_nl,
            auto_repair=auto_repair_rules,
        )
        proc_steps, no_vague, rules_ok, violations, repairs = engine.run(raw_steps)
    else:
        proc_steps = [dict(s, step_id=i) for i, s in enumerate(raw_steps)]
        no_vague = not any(bool(s.get("vague_quantity")) for s in proc_steps)
        rules_ok = True
        violations = []
        repairs = []

    well_specs_by_name: dict[str, dict[str, Any]] = {}
    if initial_wells:
        for raw_name, cfg in initial_wells.items():
            cname = canonicalize_well_name(raw_name)
            if isinstance(cfg, int):
                well_specs_by_name[cname] = {
                    "init_vol_nl": cfg,
                    "cap_vol_nl": max(cfg, DEFAULT_RESERVOIR_CAP_NL if is_shared_source_name(cname) else DEFAULT_WELL_CAPACITY_NL),
                    "is_shared_source": is_shared_source_name(cname),
                }
            else:
                init_nl = int(cfg.get("init_vol_nl", int(round(float(cfg.get("init_vol_ul", 0.0)) * 1_000))))
                default_cap = (
                    DEFAULT_RESERVOIR_CAP_NL
                    if is_shared_source_name(cname)
                    else (DEFAULT_WASTE_CAP_NL if is_waste_name(cname) else DEFAULT_WELL_CAPACITY_NL)
                )
                cap_nl = int(cfg.get("cap_vol_nl", int(round(float(cfg.get("cap_vol_ul", default_cap / 1_000.0)) * 1_000))))
                well_specs_by_name[cname] = {
                    "init_vol_nl": init_nl,
                    "cap_vol_nl": cap_nl,
                    "is_shared_source": bool(cfg.get("is_shared_source", is_shared_source_name(cname))),
                }

    def _ensure_well(wname: str) -> int:
        if wname not in well_specs_by_name:
            shared = is_shared_source_name(wname)
            waste = is_waste_name(wname)
            well_specs_by_name[wname] = {
                "init_vol_nl": DEFAULT_RESERVOIR_INIT_NL if shared else 0,
                "cap_vol_nl": DEFAULT_RESERVOIR_CAP_NL if shared else (DEFAULT_WASTE_CAP_NL if waste else DEFAULT_WELL_CAPACITY_NL),
                "is_shared_source": shared,
            }
        if "well_id" not in well_specs_by_name[wname]:
            well_specs_by_name[wname]["well_id"] = sum(1 for v in well_specs_by_name.values() if "well_id" in v)
        return int(well_specs_by_name[wname]["well_id"])

    for wname in list(well_specs_by_name.keys()):
        _ensure_well(wname)

    nodes: list[ProtocolStepNode] = []
    explicit_prereqs: dict[int, list[tuple[int, int, int | None]]] = {}
    has_tip_ops = any(str(s.get("op")) in {"pick_up_tip", "drop_tip"} for s in proc_steps)

    for idx, s in enumerate(proc_steps):
        sid = int(s.get("step_id", idx))
        op = _canonical_op_name(str(s.get("op", "incubate")).lower())
        vnl = int(s.get("volume_nl", 0))
        dur_s = max(0, int(s.get("duration_s", _default_op_duration_s(op))))
        branch = str(s.get("branch_id", "main"))

        reads: list[str] = [str(r) for r in s.get("reads", [])]
        writes: list[str] = [str(w) for w in s.get("writes", [])]
        deltas: list[WellDeltaSpec] = []

        if "well_deltas" in s and s["well_deltas"]:
            for d in s["well_deltas"]:
                cw = canonicalize_well_name(str(d["well"]))
                wid = _ensure_well(cw)
                dv = int(d["delta_vol_nl"])
                deltas.append(WellDeltaSpec(well=cw, well_id=wid, delta_vol_nl=dv))
        elif op == "transfer":
            src = canonicalize_well_name(str(s.get("source", s.get("reagent", "res:stock"))))
            dst = canonicalize_well_name(str(s.get("dest", s.get("well", "plate:A1"))))
            src_id = _ensure_well(src)
            dst_id = _ensure_well(dst)
            if vnl != 0:
                deltas.append(WellDeltaSpec(well=src, well_id=src_id, delta_vol_nl=-vnl))
                deltas.append(WellDeltaSpec(well=dst, well_id=dst_id, delta_vol_nl=vnl))
            if src not in reads:
                reads.append(src)
            if not well_specs_by_name[src]["is_shared_source"] and src not in writes:
                writes.append(src)
            if dst not in writes:
                writes.append(dst)
        elif op == "aspirate":
            loc = canonicalize_well_name(str(s.get("source", s.get("loc", s.get("well", "res:stock")))))
            lid = _ensure_well(loc)
            if vnl != 0:
                deltas.append(WellDeltaSpec(well=loc, well_id=lid, delta_vol_nl=-vnl))
            if loc not in reads:
                reads.append(loc)
            if not well_specs_by_name[loc]["is_shared_source"] and loc not in writes:
                writes.append(loc)
            if has_tip_ops and "pipette:barrel" not in writes:
                writes.append("pipette:barrel")
        elif op == "dispense":
            loc = canonicalize_well_name(str(s.get("dest", s.get("loc", s.get("well", "plate:A1")))))
            lid = _ensure_well(loc)
            if vnl != 0:
                deltas.append(WellDeltaSpec(well=loc, well_id=lid, delta_vol_nl=vnl))
            if loc not in writes:
                writes.append(loc)
            if has_tip_ops and "pipette:barrel" not in reads:
                reads.append("pipette:barrel")
            if has_tip_ops and "pipette:barrel" not in writes:
                writes.append("pipette:barrel")
        elif op == "wash":
            src = canonicalize_well_name(str(s.get("source", s.get("reagent", "res:wash_buffer"))))
            dst = canonicalize_well_name(str(s.get("dest", s.get("well", "plate:A1"))))
            waste = "waste"
            src_id = _ensure_well(src)
            dst_id = _ensure_well(dst)
            waste_id = _ensure_well(waste)
            if vnl != 0:
                # Net volume in washed well returns to pre-wash baseline while reagent flows src -> waste
                deltas.append(WellDeltaSpec(well=src, well_id=src_id, delta_vol_nl=-vnl))
                deltas.append(WellDeltaSpec(well=waste, well_id=waste_id, delta_vol_nl=vnl))
                _ = dst_id
            if src not in reads:
                reads.append(src)
            if dst not in reads:
                reads.append(dst)
            if dst not in writes:
                writes.append(dst)
        elif op in {"mix", "incubate", "vortex", "centrifuge", "thermocycle", "open_cap", "close_cap", "seal_plate", "thaw"}:
            targets = _extract_step_target_wells(s)
            if not targets and s.get("well"):
                targets = [canonicalize_well_name(str(s["well"]))]
            if not targets:
                targets = ["plate:A1"]
            for tw in targets:
                _ensure_well(tw)
                if tw not in reads:
                    reads.append(tw)
                if tw not in writes:
                    writes.append(tw)
        elif op == "measure":
            targets = _extract_step_target_wells(s) or ["plate:A1"]
            for tw in targets:
                _ensure_well(tw)
                if tw not in reads:
                    reads.append(tw)
        elif op in {"pick_up_tip", "drop_tip"}:
            tip_res = f"pipette:tip:{branch}"
            if tip_res not in writes:
                writes.append(tip_res)

        if has_tip_ops and op in LIQUID_OPS:
            tip_res = f"pipette:tip:{branch}"
            if tip_res not in reads:
                reads.append(tip_res)

        if s.get("module"):
            mod_res = f"module:{str(s['module']).strip().lower()}"
            if mod_res not in writes:
                writes.append(mod_res)

        min_lag_in = int(s.get("min_lag_s", 0))
        max_lag_in = None if s.get("max_lag_s") is None else int(s["max_lag_s"])
        for pid in s.get("prereq_step_ids", []):
            explicit_prereqs.setdefault(sid, []).append((int(pid), min_lag_in, max_lag_in))

        node = ProtocolStepNode(
            step_id=sid,
            op=op,
            description=str(s.get("description", "")),
            reads=tuple(reads),
            writes=tuple(writes),
            well_deltas=tuple(deltas),
            volume_nl=vnl,
            duration_s=dur_s,
            temp_milli_c=None if s.get("temp_milli_c") is None else int(s["temp_milli_c"]),
            reagent=None if s.get("reagent") is None else str(s["reagent"]),
            branch_id=branch,
            needs_tip=bool(s.get("needs_tip", op in LIQUID_OPS)),
            needs_open_cap=bool(s.get("needs_open_cap", op in LIQUID_OPS)),
            needs_sealed=bool(s.get("needs_sealed", op in AGITATION_OR_THERMAL_OPS)),
            tip_mounted=bool(s.get("tip_mounted", True)),
            cap_open=bool(s.get("cap_open", op not in AGITATION_OR_THERMAL_OPS and op not in {"close_cap", "seal_plate"})),
            container_sealed=bool(s.get("container_sealed", op in AGITATION_OR_THERMAL_OPS or op in {"close_cap", "seal_plate"})),
            reagent_thawed=bool(s.get("reagent_thawed", True)),
            vague_quantity=s.get("vague_quantity"),
            metadata={
                k: v
                for k, v in s.items()
                if k in {"min_lag_s", "max_lag_s", "quench_deadline_s"}
            },
        )
        nodes.append(node)

    wells = tuple(
        WellDeclaration(
            name=wname,
            well_id=int(cfg["well_id"]),
            init_vol_nl=int(cfg["init_vol_nl"]),
            cap_vol_nl=int(cfg["cap_vol_nl"]),
            is_shared_source=bool(cfg["is_shared_source"]),
        )
        for wname, cfg in sorted(well_specs_by_name.items(), key=lambda kv: int(kv[1]["well_id"]))
    )
    res_ids = _build_resource_id_table(wells, nodes)
    shared_names = {w.name for w in wells if w.is_shared_source}

    # SSA / Bernstein RAW, WAR, WAW dependency edge synthesis
    raw_edges = synthesize_ssa_hazard_edges(
        nodes,
        shared_source_names=shared_names,
        explicit_prereqs=explicit_prereqs,
    )
    final_edges = compute_transitive_reduction(nodes, raw_edges) if reduce_transitive else tuple(raw_edges)
    rank_map = compute_topological_ranks(nodes, final_edges)
    _, start_times_s = solve_temporal_schedule(nodes, final_edges)

    return ProtocolDAG(
        protocol_id=protocol_id,
        nodes=tuple(nodes),
        edges=final_edges,
        wells=wells,
        rank_map=rank_map,
        start_times_s=start_times_s,
        resource_ids=res_ids,
        no_unresolved_vague=no_vague,
        rules_compliant=rules_ok,
        rule_violations=tuple(violations),
        rule_repairs_applied=tuple(repairs),
    )


def _is_pure_shared_drain_py(
    shared_names: set[str],
    well_id_to_name: dict[int, str],
    node: ProtocolStepNode,
    res_name: str,
) -> bool:
    if res_name not in shared_names:
        return False
    if res_name in node.writes:
        return False
    for d in node.well_deltas:
        d_name = well_id_to_name.get(d.well_id, d.well)
        if d_name == res_name and d.delta_vol_nl > 0:
            return False
    return True


def _effective_write_names(node: ProtocolStepNode) -> list[str]:
    out = list(node.writes)
    for d in node.well_deltas:
        if d.delta_vol_nl != 0 and d.well not in out:
            out.append(d.well)
    return out


def synthesize_ssa_hazard_edges(
    nodes: Sequence[ProtocolStepNode],
    *,
    shared_source_names: set[str] | None = None,
    explicit_prereqs: Mapping[int, Sequence[tuple[int, int, int | None]]] | None = None,
) -> tuple[DependencyEdge, ...]:
    """Construct causal Bernstein RAW/WAR/WAW + explicit temporal edges across `nodes`."""
    shared = shared_source_names or set()
    wid_to_name = {d.well_id: d.well for n in nodes for d in n.well_deltas}
    edge_map: dict[tuple[int, int], DependencyEdge] = {}

    def _add_edge(
        u: int,
        v: int,
        hazard: str,
        resource: str,
        min_lag_s: int = 0,
        max_lag_s: int | None = None,
    ) -> None:
        if u == v:
            return
        key = (u, v)
        existing = edge_map.get(key)
        if existing is None:
            edge_map[key] = DependencyEdge(
                src=u,
                dst=v,
                hazard=hazard,
                resource=resource,
                min_lag_s=max(0, min_lag_s),
                max_lag_s=max_lag_s,
            )
        else:
            merged_min = max(existing.min_lag_s, max(0, min_lag_s))
            if existing.max_lag_s is None:
                merged_max = max_lag_s
            elif max_lag_s is None:
                merged_max = existing.max_lag_s
            else:
                merged_max = min(existing.max_lag_s, max_lag_s)
            edge_map[key] = DependencyEdge(
                src=u,
                dst=v,
                hazard=existing.hazard,
                resource=existing.resource or resource,
                min_lag_s=merged_min,
                max_lag_s=merged_max,
            )

    last_writer: dict[str, int] = {}
    readers_since_write: dict[str, list[int]] = {}

    for node in nodes:
        sid = node.step_id
        r_set = list(node.reads)
        w_set = _effective_write_names(node)
        step_min_lag = int(node.metadata.get("min_lag_s", 0))
        step_max_lag = (
            int(node.metadata["max_lag_s"])
            if node.metadata.get("max_lag_s") is not None
            else (
                int(node.metadata["quench_deadline_s"])
                if node.metadata.get("quench_deadline_s") is not None
                else None
            )
        )

        # RAW: prior writer -> current reader
        for res in r_set:
            if res in last_writer:
                prev_w = last_writer[res]
                prev_node = next(n for n in nodes if n.step_id == prev_w)
                if not (
                    _is_pure_shared_drain_py(shared, wid_to_name, prev_node, res)
                    and _is_pure_shared_drain_py(shared, wid_to_name, node, res)
                ):
                    _add_edge(prev_w, sid, "RAW", res, step_min_lag, step_max_lag)

        # WAR & WAW: prior readers/writer -> current writer
        for res in w_set:
            for prev_r in readers_since_write.get(res, []):
                if prev_r != sid:
                    prev_node = next(n for n in nodes if n.step_id == prev_r)
                    if not (
                        _is_pure_shared_drain_py(shared, wid_to_name, prev_node, res)
                        and _is_pure_shared_drain_py(shared, wid_to_name, node, res)
                    ):
                        _add_edge(prev_r, sid, "WAR", res, step_min_lag, step_max_lag)
            if res in last_writer and last_writer[res] != sid:
                prev_w = last_writer[res]
                prev_node = next(n for n in nodes if n.step_id == prev_w)
                if not (
                    _is_pure_shared_drain_py(shared, wid_to_name, prev_node, res)
                    and _is_pure_shared_drain_py(shared, wid_to_name, node, res)
                ):
                    _add_edge(prev_w, sid, "WAW", res, step_min_lag, step_max_lag)

        for res in r_set:
            if not _is_pure_shared_drain_py(shared, wid_to_name, node, res):
                readers_since_write.setdefault(res, []).append(sid)
        for res in w_set:
            if not _is_pure_shared_drain_py(shared, wid_to_name, node, res):
                last_writer[res] = sid
                readers_since_write[res] = []

    if explicit_prereqs:
        for dst_id, prereq_list in explicit_prereqs.items():
            for src_id, min_l, max_l in prereq_list:
                _add_edge(src_id, dst_id, "TEMPORAL", "explicit", min_l, max_l)

    return tuple(sorted(edge_map.values(), key=lambda e: (e.src, e.dst)))


def compute_transitive_reduction(
    nodes: Sequence[ProtocolStepNode],
    edges: Sequence[DependencyEdge],
) -> tuple[DependencyEdge, ...]:
    """Compute transitive reduction (Hasse skeleton) while preserving any edge carrying tight lag bounds."""
    node_ids = {n.step_id for n in nodes}
    adj: dict[int, set[int]] = {nid: set() for nid in node_ids}
    for e in edges:
        if e.src in adj and e.dst in adj and e.src != e.dst:
            adj[e.src].add(e.dst)

    # Check if Cycle exists; if cyclic, return original edges untouched so verifier catches the cycle!
    ranks = compute_topological_ranks(nodes, edges)
    if any(ranks.get(e.src, 0) >= ranks.get(e.dst, 0) for e in edges):
        return tuple(edges)

    # Compute reachability excluding direct edge `(u, v)`
    dur_map = {n.step_id: n.duration_s for n in nodes}
    kept: list[DependencyEdge] = []
    for e in edges:
        # Never drop an edge with an explicit max_lag_s deadline!
        if e.max_lag_s is not None:
            kept.append(e)
            continue
        # BFS / longest min-lag path through indirect paths u -> w ->* v
        best_indirect: dict[int, int] = {}
        stack = [w for w in adj.get(e.src, ()) if w != e.dst]
        for w in stack:
            cand = dur_map.get(e.src, 0)
            best_indirect[w] = max(best_indirect.get(w, -1), cand)
        # Topological traversal from e.src's neighbors
        ordered_after = sorted(node_ids, key=lambda nid: ranks.get(nid, 0))
        edge_lookup = {(x.src, x.dst): x for x in edges}
        reach: dict[int, int] = {}
        for w in adj.get(e.src, ()):
            if w != e.dst:
                ew = edge_lookup[(e.src, w)]
                reach[w] = dur_map.get(e.src, 0) + ew.min_lag_s
        for mid in ordered_after:
            if mid not in reach:
                continue
            for nxt in adj.get(mid, ()):
                em = edge_lookup[(mid, nxt)]
                cand_lag = reach[mid] + dur_map.get(mid, 0) + em.min_lag_s
                if cand_lag > reach.get(nxt, -1):
                    reach[nxt] = cand_lag
        if e.dst in reach and reach[e.dst] >= dur_map.get(e.src, 0) + e.min_lag_s:
            # Redundant transitive edge whose min-lag is already implied by indirect path
            continue
        kept.append(e)
    return tuple(kept)


def compute_topological_ranks(
    nodes: Sequence[ProtocolStepNode],
    edges: Sequence[DependencyEdge],
) -> dict[int, int]:
    """Compute minimum topological layer rank `rank(u) >= 0` (`rank(src) < rank(dst)` iff acyclic)."""
    node_ids = [n.step_id for n in nodes]
    adj: dict[int, list[int]] = {nid: [] for nid in node_ids}
    indeg: dict[int, int] = {nid: 0 for nid in node_ids}
    for e in edges:
        if e.src in adj and e.dst in adj:
            adj[e.src].append(e.dst)
            indeg[e.dst] += 1

    rank: dict[int, int] = {nid: 0 for nid in node_ids}
    ready = sorted([nid for nid, deg in indeg.items() if deg == 0])
    visited = 0
    while ready:
        u = ready.pop(0)
        visited += 1
        for v in adj[u]:
            if rank[u] + 1 > rank[v]:
                rank[v] = rank[u] + 1
            indeg[v] -= 1
            if indeg[v] == 0:
                ready.append(v)
                ready.sort()

    if visited < len(node_ids):
        # Graph contains a cycle; rank witness intentionally leaves cycle edge(s) failing `rank(src) < rank(dst)`
        return rank
    return rank


def solve_temporal_schedule(
    nodes: Sequence[ProtocolStepNode],
    edges: Sequence[DependencyEdge],
) -> tuple[bool, dict[int, int]]:
    """Solve difference-bound constraints (`min_lag_s` & `max_lag_s`) via monotone max-plus Bellman-Ford."""
    node_ids = [n.step_id for n in nodes]
    dur_map = {n.step_id: max(0, int(n.duration_s)) for n in nodes}
    start_s: dict[int, int] = {nid: 0 for nid in node_ids}
    if not node_ids:
        return True, start_s

    max_iters = len(node_ids) + 1
    feasible = True
    for it in range(max_iters + 1):
        changed = False
        for e in edges:
            if e.src not in dur_map or e.dst not in dur_map:
                continue
            d_src = dur_map[e.src]
            # 1. Minimum lag: start[dst] >= start[src] + dur[src] + min_lag_s
            req_dst = start_s[e.src] + d_src + max(0, int(e.min_lag_s))
            if req_dst > start_s[e.dst]:
                start_s[e.dst] = req_dst
                changed = True
            # 2. Maximum lag (quench deadline): start[dst] <= start[src] + dur[src] + max_lag_s
            #    <=> start[src] >= start[dst] - dur[src] - max_lag_s
            if e.max_lag_s is not None:
                req_src = start_s[e.dst] - d_src - int(e.max_lag_s)
                if req_src > start_s[e.src]:
                    start_s[e.src] = req_src
                    changed = True
        if not changed:
            break
        if it == max_iters:
            feasible = False
    return feasible, start_s


def analyze_protocol_dag(dag: ProtocolDAG) -> DAGAnalysisReport:
    """Compute parallel wavefronts, critical-path makespan, and parallelism speedup."""
    if not dag.nodes:
        return DAGAnalysisReport(
            node_count=0,
            edge_count=0,
            hasse_edge_count=0,
            wavefronts=(),
            depth=0,
            max_parallel_width=0,
            serial_duration_s=0,
            critical_path_makespan_s=0,
            parallel_speedup=1.0,
            critical_path_nodes=(),
        )

    layers: dict[int, list[int]] = {}
    for n in dag.nodes:
        r = dag.rank_map.get(n.step_id, 0)
        layers.setdefault(r, []).append(n.step_id)
    wavefronts = tuple(tuple(sorted(layers[r])) for r in sorted(layers))
    max_width = max((len(w) for w in wavefronts), default=0)

    serial_dur = sum(max(0, n.duration_s) for n in dag.nodes) + sum(max(0, e.min_lag_s) for e in dag.edges)
    makespan = max(
        (dag.start_times_s.get(n.step_id, 0) + max(0, n.duration_s) for n in dag.nodes),
        default=0,
    )

    # Reconstruct a critical path achieving makespan
    dur_map = {n.step_id: max(0, n.duration_s) for n in dag.nodes}
    pred_on_cp: dict[int, int] = {}
    for e in dag.edges:
        if (
            e.src in dur_map
            and e.dst in dur_map
            and dag.start_times_s.get(e.src, 0) + dur_map[e.src] + max(0, e.min_lag_s)
            == dag.start_times_s.get(e.dst, 0)
        ):
            pred_on_cp[e.dst] = e.src

    sink_id = max(
        dag.nodes,
        key=lambda n: (dag.start_times_s.get(n.step_id, 0) + dur_map[n.step_id], n.step_id),
    ).step_id
    cp_rev = [sink_id]
    seen_cp = {sink_id}
    cur = sink_id
    while cur in pred_on_cp and pred_on_cp[cur] not in seen_cp:
        cur = pred_on_cp[cur]
        seen_cp.add(cur)
        cp_rev.append(cur)
    cp_nodes = tuple(reversed(cp_rev))

    hasse = compute_transitive_reduction(dag.nodes, dag.edges)
    speedup = float(serial_dur) / float(max(1, makespan)) if makespan > 0 else 1.0
    return DAGAnalysisReport(
        node_count=len(dag.nodes),
        edge_count=len(dag.edges),
        hasse_edge_count=len(hasse),
        wavefronts=wavefronts,
        depth=len(wavefronts),
        max_parallel_width=max_width,
        serial_duration_s=serial_dur,
        critical_path_makespan_s=makespan,
        parallel_speedup=speedup,
        critical_path_nodes=cp_nodes,
    )


# ---------------------------------------------------------------------------
# Formal Verifier Matching `LabVerifyLean.verifyProtocolDAG` Bit-for-Bit
# ---------------------------------------------------------------------------


def check_node_hygiene(node: ProtocolStepNode) -> bool:
    is_liq = node.op in LIQUID_OPS
    is_agit = node.op in AGITATION_OR_THERMAL_OPS
    is_asp = node.op in ASPIRATE_LIKE_OPS

    tip_ok = node.tip_mounted if (is_liq or node.needs_tip) else True
    cap_ok = (node.cap_open and not node.container_sealed) if (is_liq or node.needs_open_cap) else True
    seal_ok = (node.container_sealed and not node.cap_open) if (is_agit or node.needs_sealed) else True
    thaw_ok = node.reagent_thawed if is_asp else True
    return bool(tip_ok and cap_ok and seal_ok and thaw_ok)


def _compute_causal_reachability(
    node_ids: Sequence[int],
    edges: Sequence[DependencyEdge],
) -> dict[int, set[int]]:
    """Compute non-empty directed path reachability `u ->+ v` matching `LabVerifyLean.dagHasCausalPath`."""
    fuel = len(node_ids) + len(edges)
    adj: dict[int, list[int]] = {}
    for e in edges:
        adj.setdefault(e.src, []).append(e.dst)

    reachable_from: dict[int, set[int]] = {}
    all_srcs = set(node_ids) | {e.src for e in edges}
    for u in all_srcs:
        frontier = list(adj.get(u, ()))
        reached: set[int] = set(frontier)
        steps = 0
        while frontier and steps < fuel:
            nxt_frontier: list[int] = []
            for cur in frontier:
                for dst in adj.get(cur, ()):
                    if dst not in reached:
                        reached.add(dst)
                        nxt_frontier.append(dst)
            frontier = nxt_frontier
            steps += 1
        reachable_from[u] = reached
    return reachable_from


def verify_protocol_dag(
    dag_or_path: ProtocolDAG | Mapping[str, Any] | Sequence[Mapping[str, Any]] | str | Path,
    *,
    crosscheck_lean: bool = False,
    lean_kernel_bin: str | Path | None = None,
) -> VerifyVerdict:
    """Formally verify a `ProtocolDAG` across all 7 default-deny invariants matching `LabVerifyLean`."""
    dag: ProtocolDAG
    if isinstance(dag_or_path, ProtocolDAG):
        dag = dag_or_path
    elif isinstance(dag_or_path, Path):
        try:
            payload = json.loads(dag_or_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            return VerifyVerdict(False, "parse", f"invalid DAG JSON: {exc}", [str(exc)])
        dag = build_protocol_dag(payload, apply_rules=False)
    elif isinstance(dag_or_path, str):
        cand = Path(dag_or_path)
        if "\n" not in dag_or_path and cand.exists() and cand.is_file():
            try:
                payload = json.loads(cand.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError) as exc:
                return VerifyVerdict(False, "parse", f"invalid DAG JSON: {exc}", [str(exc)])
        else:
            try:
                payload = json.loads(dag_or_path)
            except json.JSONDecodeError as exc:
                return VerifyVerdict(False, "parse", f"invalid DAG JSON: {exc}", [str(exc)])
        dag = build_protocol_dag(payload, apply_rules=False)
    elif isinstance(dag_or_path, Mapping):
        if dag_or_path.get("schema_version") == PROTOCOL_DAG_SCHEMA_VERSION and "nodes" in dag_or_path:
            dag = ProtocolDAG.from_dict(dag_or_path)
        else:
            dag = build_protocol_dag(dag_or_path, apply_rules=False)
    elif isinstance(dag_or_path, Sequence):
        dag = build_protocol_dag(dag_or_path, apply_rules=False)
    else:
        return VerifyVerdict(False, "parse", f"unsupported DAG input {type(dag_or_path).__name__}", [])

    # 1. Well-formed non-empty graph with unique step IDs and valid edge endpoints
    step_ids = [n.step_id for n in dag.nodes]
    step_id_set = set(step_ids)
    has_unique_ids = len(step_ids) == len(step_id_set)
    valid_ops = all(n.op in STEP_OP_CODES for n in dag.nodes)
    edges_exist = all(e.src in step_id_set and e.dst in step_id_set for e in dag.edges)
    if not dag.nodes or not has_unique_ids or not valid_ops or not edges_exist:
        return VerifyVerdict(
            passed=False,
            layer="dag_well_formed_graph",
            reason="protocol DAG is empty, has duplicate step IDs, unknown op, or dangling edge endpoints",
            diagnostics=list(dag.rule_violations),
        )

    # 2. Deterministic unit, pipette-bound, and no-vague-quantity rule gate
    has_node_vague = any(bool(n.vague_quantity) for n in dag.nodes)
    if not dag.no_unresolved_vague or has_node_vague or not dag.rules_compliant:
        detail = (
            dag.rule_violations[0]
            if dag.rule_violations
            else "protocol failed deterministic unit, pipette range, or vague-quantity rule check"
        )
        return VerifyVerdict(
            passed=False,
            layer="dag_deterministic_rule_violation",
            reason=detail,
            diagnostics=list(dag.rule_violations) or [detail],
        )

    # 3. Topological rank certificate (`forall e in edges, rank(e.src) < rank(e.dst)`)
    for e in dag.edges:
        r_src = dag.rank_map.get(e.src, 0)
        r_dst = dag.rank_map.get(e.dst, 0)
        if not (r_src < r_dst):
            msg = (
                f"topological rank witness failed on edge {e.src} -> {e.dst} "
                f"(rank({e.src})={r_src} >= rank({e.dst})={r_dst})"
            )
            return VerifyVerdict(
                passed=False,
                layer="dag_topological_cycle_or_rank_fault",
                reason=msg,
                diagnostics=[msg],
            )

    # Build resource ID map matching `LabVerifyLean`
    res_map = dict(dag.resource_ids) if dag.resource_ids else _build_resource_id_table(dag.wells, dag.nodes)
    shared_ids = set(dag.shared_source_well_ids)
    reach = _compute_causal_reachability(step_ids, dag.edges)

    def _eff_writes_ids(n: ProtocolStepNode) -> list[int]:
        out = [res_map[w] for w in n.writes if w in res_map]
        out.extend(d.well_id for d in n.well_deltas if d.delta_vol_nl != 0)
        return out

    def _reads_ids(n: ProtocolStepNode) -> list[int]:
        return [res_map[r] for r in n.reads if r in res_map]

    def _is_pure_shared_drain_id(n: ProtocolStepNode, rid: int) -> bool:
        if rid not in shared_ids:
            return False
        if any(res_map.get(w) == rid for w in n.writes):
            return False
        return all(d.delta_vol_nl <= 0 for d in n.well_deltas if d.well_id == rid)

    def _has_conflict(u: ProtocolStepNode, v: ProtocolStepNode) -> bool:
        uw = _eff_writes_ids(u)
        vw = _eff_writes_ids(v)
        ur = _reads_ids(u)
        vr = _reads_ids(v)
        uw_s, vw_s, ur_s, vr_s = set(uw), set(vw), set(ur), set(vr)
        for r in uw + ur + vw + vr:
            raw_war_waw = (r in uw_s and r in vr_s) or (r in ur_s and r in vw_s) or (r in uw_s and r in vw_s)
            if raw_war_waw and not (_is_pure_shared_drain_id(u, r) and _is_pure_shared_drain_id(v, r)):
                return True
        return False

    # 4. Bernstein hazard completeness & confluence
    for u in dag.nodes:
        for v in dag.nodes:
            if u.step_id == v.step_id:
                continue
            if _has_conflict(u, v):
                ordered = (v.step_id in reach.get(u.step_id, set())) or (
                    u.step_id in reach.get(v.step_id, set())
                )
                if not ordered:
                    msg = (
                        f"conflicting RAW/WAR/WAW operations between step {u.step_id} ({u.op}) "
                        f"and step {v.step_id} ({v.op}) lack causal ordering"
                    )
                    return VerifyVerdict(
                        passed=False,
                        layer="dag_unscheduled_hazard_race",
                        reason=msg,
                        diagnostics=[msg],
                    )

    # 5. Physical hygiene interlocks
    for n in dag.nodes:
        if not check_node_hygiene(n):
            msg = (
                f"step {n.step_id} ({n.op}) failed hygiene interlock "
                f"(tip={n.tip_mounted}, cap_open={n.cap_open}, sealed={n.container_sealed}, thawed={n.reagent_thawed})"
            )
            return VerifyVerdict(
                passed=False,
                layer="dag_hygiene_interlock_fault",
                reason=msg,
                diagnostics=[msg],
            )

    # 6. Well volume bounds & parallel shared-source capacity
    declared_wids = {w.well_id for w in dag.wells}
    for n in dag.nodes:
        for d in n.well_deltas:
            if d.well_id not in declared_wids:
                msg = f"step {n.step_id} mutates undeclared well_id {d.well_id} ({d.well})"
                return VerifyVerdict(
                    passed=False,
                    layer="dag_volume_bounds_or_shared_source_fault",
                    reason=msg,
                    diagnostics=[msg],
                )

    def _step_delta(n: ProtocolStepNode, wid: int) -> int:
        return sum(d.delta_vol_nl for d in n.well_deltas if d.well_id == wid)

    for w in dag.wells:
        if not (0 <= w.init_vol_nl <= w.cap_vol_nl):
            msg = f"well {w.name} initial volume {w.init_vol_nl} nL outside [0, {w.cap_vol_nl}]"
            return VerifyVerdict(
                passed=False,
                layer="dag_volume_bounds_or_shared_source_fault",
                reason=msg,
                diagnostics=[msg],
            )
        final_vol = w.init_vol_nl + sum(_step_delta(n, w.well_id) for n in dag.nodes)
        if not (0 <= final_vol <= w.cap_vol_nl):
            msg = f"well {w.name} final volume {final_vol} nL outside [0, {w.cap_vol_nl}]"
            return VerifyVerdict(
                passed=False,
                layer="dag_volume_bounds_or_shared_source_fault",
                reason=msg,
                diagnostics=[msg],
            )
        for s in dag.nodes:
            sd = _step_delta(s, w.well_id)
            if sd == 0:
                continue
            anc_sum = sum(
                _step_delta(u, w.well_id)
                for u in dag.nodes
                if u.step_id != s.step_id and s.step_id in reach.get(u.step_id, set())
            )
            par_nodes = [
                p
                for p in dag.nodes
                if p.step_id != s.step_id
                and s.step_id not in reach.get(p.step_id, set())
                and p.step_id not in reach.get(s.step_id, set())
            ]
            par_neg = sum(
                d for d in (_step_delta(p, w.well_id) for p in par_nodes) if d < 0
            )
            par_pos = sum(
                d for d in (_step_delta(p, w.well_id) for p in par_nodes) if d > 0
            )
            lo = w.init_vol_nl + anc_sum + par_neg + sd
            hi = w.init_vol_nl + anc_sum + par_pos + sd
            if lo < 0 or hi > w.cap_vol_nl:
                msg = (
                    f"well {w.name} at step {s.step_id} envelope [{lo}, {hi}] nL "
                    f"violates [0, {w.cap_vol_nl}] nL"
                )
                return VerifyVerdict(
                    passed=False,
                    layer="dag_volume_bounds_or_shared_source_fault",
                    reason=msg,
                    diagnostics=[msg],
                )

    # 7. Temporal schedule witness (`min_lag_s` and optional `max_lag_s` quench deadline)
    dur_by_id = {n.step_id: n.duration_s for n in dag.nodes}
    for e in dag.edges:
        finish_src = dag.start_times_s.get(e.src, 0) + dur_by_id.get(e.src, 0)
        start_dst = dag.start_times_s.get(e.dst, 0)
        if finish_src + e.min_lag_s > start_dst:
            msg = (
                f"edge {e.src} -> {e.dst} violates min_lag_s={e.min_lag_s}s "
                f"(finish_src={finish_src}s, start_dst={start_dst}s)"
            )
            return VerifyVerdict(
                passed=False,
                layer="dag_temporal_schedule_fault",
                reason=msg,
                diagnostics=[msg],
            )
        if e.max_lag_s is not None and start_dst > finish_src + e.max_lag_s:
            msg = (
                f"edge {e.src} -> {e.dst} exceeds max_lag_s={e.max_lag_s}s quench deadline "
                f"(finish_src={finish_src}s, start_dst={start_dst}s)"
            )
            return VerifyVerdict(
                passed=False,
                layer="dag_temporal_schedule_fault",
                reason=msg,
                diagnostics=[msg],
            )

    if crosscheck_lean:
        lean_verdicts = crosscheck_protocol_dag_lean_batch([dag], lean_kernel_bin=lean_kernel_bin)
        return lean_verdicts[0]

    return VerifyVerdict(passed=True, layer=None, reason="match", diagnostics=[])


def crosscheck_protocol_dag_lean_batch(
    dags: Sequence[ProtocolDAG],
    *,
    lean_kernel_bin: str | Path | None = None,
    timeout_s: float = 30.0,
) -> list[VerifyVerdict]:
    """Cross-check a batch of `ProtocolDAG` packets against compiled `lab-verify-lean --batch-tsv`."""
    if not dags:
        return []
    resolved: Path | None
    if lean_kernel_bin is not None:
        cand = Path(lean_kernel_bin)
        resolved = cand.resolve() if cand.is_file() else (Path(w).resolve() if (w := shutil.which(str(lean_kernel_bin))) else None)
    else:
        resolved = _resolve_autolab_lean_bin()

    if resolved is None:
        return [
            VerifyVerdict(
                passed=False,
                layer="execution",
                reason="compiled lab-verify-lean binary not found for DAG kernel cross-check",
                diagnostics=["run `cd lean && lake build` first"],
            )
            for _ in dags
        ]

    payload = "\n".join(d.to_lean_tsv_line() for d in dags) + "\n"
    proc = subprocess.run(
        [str(resolved), "--batch-tsv"],
        input=payload,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != len(dags):
        err = (proc.stderr or proc.stdout).strip() or f"expected {len(dags)} TSV lines, got {len(lines)}"
        raise RuntimeError(f"lab-verify-lean DAG batch mismatch: {err}")

    verdicts: list[VerifyVerdict] = []
    for ln in lines:
        parts = ln.split("\t")
        if parts[0] == "OK":
            verdicts.append(VerifyVerdict(passed=True, layer=None, reason="match", diagnostics=[]))
        else:
            # REJECT \t dag \t BLOCK \t <rule> \t <detail>
            rule = parts[3] if len(parts) > 3 else "dag_kernel_reject"
            detail = parts[4] if len(parts) > 4 else ln
            verdicts.append(VerifyVerdict(passed=False, layer=rule, reason=detail, diagnostics=[ln]))
    return verdicts

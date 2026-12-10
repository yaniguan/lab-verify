"""Format front ends that lower structured protocol formats into a `ProtocolDAG`.

Supported formats:

1. Opentrons JSON (`commands` v6/v7/v8) or structured step lists;
2. `REHEARSAL` TSV lines (or the equivalent `wells`/`steps` dict);
3. XDL (Chemical Description Language) XML procedures;
4. ELN / ORD-style reaction action lists;
5. free text, which is routed to `compile_nonstandard_protocol`.

`compile_any_protocol` detects the format, lowers it and returns the DAG
together with the `verify_protocol_dag` verdict.
"""

from __future__ import annotations

from dataclasses import replace
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence
import xml.etree.ElementTree as ET

from .llm_dag_compiler import compile_nonstandard_protocol
from .protocol_dag import (
    PROTOCOL_DAG_SCHEMA_VERSION,
    ProtocolDAG,
    build_protocol_dag,
    detect_vague_quantity,
    parse_duration_to_s,
    parse_volume_to_nl,
    verify_protocol_dag,
)
from .verdict import VerifyVerdict

__all__ = [
    "compile_any_protocol",
    "compile_eln_to_dag",
    "compile_opentrons_to_dag",
    "compile_rehearsal_to_dag",
    "compile_xdl_to_dag",
    "detect_protocol_format",
]

DEFAULT_VESSEL_CAP_NL = 50_000_000  # 50 mL synthesis flask / reactor
DEFAULT_RESERVOIR_INIT_NL = 25_000_000  # 25 mL reagent stock for synthesis formats
DEFAULT_RESERVOIR_CAP_NL = 100_000_000  # 100 mL reagent stock capacity
FRONTEND_PIP_MIN_NL = 1_000  # 1 uL
FRONTEND_PIP_MAX_NL = 50_000_000  # 50 mL ceiling across liquid handling and synthesis
DEFAULT_PIP_MIN_NL = FRONTEND_PIP_MIN_NL
DEFAULT_PIP_MAX_NL = FRONTEND_PIP_MAX_NL
MAX_UNROLL_STEPS = 32


def _canonicalize_resource_name(raw: str) -> str:
    s = raw.strip()
    if not s:
        return "plate:A1"
    if ":" in s:
        prefix, rest = s.split(":", 1)
        p_low = prefix.strip().lower()
        r_clean = rest.strip()
        if p_low in {"res", "reservoir", "stock", "trough", "reagent"}:
            return f"{p_low}:{r_clean}"
        if p_low in {"waste", "trash"}:
            return f"{p_low}:{r_clean}"
        if p_low == "vessel":
            return f"vessel:{r_clean.lower()}"
        if re.match(r"^[A-Ha-h](?:1[0-2]|[1-9])$", r_clean):
            return f"{p_low}:{r_clean.upper()}"
        return f"{p_low}:{r_clean}"
    if s.lower() in {"waste", "trash", "sink"}:
        return "waste"
    if re.match(r"^[A-Ha-h](?:1[0-2]|[1-9])$", s):
        return f"plate:{s.upper()}"
    if re.match(r"^(?:reactor|flask|funnel|sep_funnel|filter|rotavap|vial|tube)[A-Za-z0-9_-]*$", s, re.IGNORECASE):
        return f"vessel:{s.lower()}"
    return f"res:{re.sub(r'[^a-zA-Z0-9_]+', '_', s.lower()).strip('_') or 'stock'}"




def _build(
    steps_or_spec: Sequence[Mapping[str, Any]] | Mapping[str, Any],
    *,
    protocol_id: str,
    initial_wells: Mapping[str, Mapping[str, Any] | int] | None = None,
    pip_min_nl: int = FRONTEND_PIP_MIN_NL,
    pip_max_nl: int = FRONTEND_PIP_MAX_NL,
    extra_rule_violations: Sequence[str] = (),
) -> ProtocolDAG:
    wells: dict[str, Mapping[str, Any] | int] = dict(initial_wells or {})
    raw_steps = steps_or_spec.get("steps", []) if isinstance(steps_or_spec, Mapping) else steps_or_spec
    for step in raw_steps:
        src = step.get("source") if isinstance(step, Mapping) else None
        if isinstance(src, str) and src.startswith("res:") and src not in wells:
            # Reagent stocks named only inside actions get the same defaults as declared ones.
            wells[src] = {
                "init_vol_nl": DEFAULT_RESERVOIR_INIT_NL,
                "cap_vol_nl": DEFAULT_RESERVOIR_CAP_NL,
                "is_shared_source": True,
            }
    dag = build_protocol_dag(
        steps_or_spec,
        protocol_id=protocol_id,
        initial_wells=wells or None,
        pip_min_nl=pip_min_nl,
        pip_max_nl=pip_max_nl,
    )
    if extra_rule_violations:
        dag = replace(
            dag,
            rules_compliant=False,
            rule_violations=tuple(dag.rule_violations) + tuple(extra_rule_violations),
        )
    return dag


def compile_opentrons_to_dag(
    payload: Mapping[str, Any] | Sequence[Mapping[str, Any]],
    *,
    protocol_id: str | None = None,
) -> ProtocolDAG:
    """Compile Opentrons JSON (`commands` v6/v7/v8) or structured step dicts into a `ProtocolDAG`."""
    if isinstance(payload, Sequence):
        return _build(payload, protocol_id=protocol_id or "opentrons-steps")
    if "steps" in payload and "commands" not in payload:
        return _build(
            payload,
            protocol_id=protocol_id or str(payload.get("protocol_id", "opentrons-steps")),
        )

    pid = protocol_id or str(payload.get("metadata", {}).get("protocolName", "opentrons-json"))
    labware_roles: dict[str, str] = {}
    for lw_id, lw_info in payload.get("labware", {}).items():
        if isinstance(lw_info, Mapping):
            lname = str(lw_info.get("loadName", lw_info.get("definitionId", lw_id))).lower()
            if "reservoir" in lname or "trough" in lname:
                labware_roles[str(lw_id)] = "res"
            elif "trash" in lname:
                labware_roles[str(lw_id)] = "waste"
            else:
                labware_roles[str(lw_id)] = str(lw_id)

    initial_wells: dict[str, dict[str, Any]] = {}
    steps: list[dict[str, Any]] = []
    pending_aspirate: dict[str, tuple[str, int]] = {}

    for cmd in payload.get("commands", []):
        ctype = str(cmd.get("commandType", cmd.get("command", "")))
        params = dict(cmd.get("params", {}))
        res = dict(cmd.get("result", {}))

        if ctype == "loadLabware":
            lw_id = str(res.get("labwareId") or params.get("labwareId") or params.get("loadName", "plate"))
            lname = str(params.get("loadName", "")).lower()
            if "reservoir" in lname or "trough" in lname:
                labware_roles[lw_id] = "res"
            elif "trash" in lname:
                labware_roles[lw_id] = "waste"
            else:
                labware_roles[lw_id] = lw_id
            continue

        if ctype in {"loadPipette", "loadModule", "loadLiquid", "home"}:
            continue

        pip_id = str(params.get("pipetteId", "p1"))
        lw_id = str(params.get("labwareId", "plate"))
        well_name = str(params.get("wellName", "A1"))
        role = labware_roles.get(lw_id, lw_id)
        loc = (
            f"res:{lw_id}_{well_name}"
            if role == "res"
            else ("waste" if role == "waste" else f"{role}:{well_name}")
        )
        if role == "res":
            initial_wells.setdefault(
                loc,
                {"init_vol_nl": DEFAULT_RESERVOIR_INIT_NL, "cap_vol_nl": DEFAULT_RESERVOIR_CAP_NL, "is_shared_source": True},
            )

        if ctype == "pickUpTip":
            continue
        if ctype == "dropTip":
            pending_aspirate.pop(pip_id, None)
            continue
        if ctype == "aspirate":
            vol_nl = int(round(float(params.get("volume", 50.0)) * 1_000))
            pending_aspirate[pip_id] = (loc, vol_nl)
            continue
        if ctype == "dispense":
            vol_nl = int(round(float(params.get("volume", 50.0)) * 1_000))
            if pip_id in pending_aspirate and pending_aspirate[pip_id][1] == vol_nl:
                src_loc, _ = pending_aspirate.pop(pip_id)
                steps.append(
                    {
                        "op": "transfer",
                        "source": src_loc,
                        "dest": loc,
                        "volume_nl": vol_nl,
                        "branch_id": role,
                        "description": f"Opentrons transfer {vol_nl / 1000.0:g} uL {src_loc} -> {loc}",
                    }
                )
            else:
                steps.append({"op": "dispense", "dest": loc, "volume_nl": vol_nl, "branch_id": role})
            continue
        if ctype == "mix":
            vol_nl = int(round(float(params.get("volume", 50.0)) * 1_000))
            steps.append({"op": "mix", "well": loc, "volume_nl": vol_nl, "branch_id": role})
            continue
        if ctype in {"waitForDuration", "delay"}:
            secs = int(round(float(params.get("seconds", params.get("wait", 10.0)))))
            steps.append({"op": "incubate", "well": loc, "duration_s": max(1, secs), "branch_id": role})
            continue
        if ctype == "thermocycler/closeLid":
            steps.append({"op": "seal_plate", "well": loc, "branch_id": role})
            continue
        if ctype == "thermocycler/openLid":
            steps.append({"op": "open_cap", "well": loc, "branch_id": role})
            continue
        if ctype in {"thermocycler/runProfile", "thermocycler/setTargetBlockTemperature"}:
            steps.append({"op": "thermocycle", "well": loc, "duration_s": 600, "branch_id": role})
            continue
        if "ShakeSpeed" in ctype:
            steps.append({"op": "vortex", "well": loc, "duration_s": 30, "branch_id": role})

    return _build(
        steps,
        protocol_id=pid,
        initial_wells=initial_wells,
    )


def compile_rehearsal_to_dag(
    tsv_or_spec: str | Mapping[str, Any],
    *,
    protocol_id: str | None = None,
) -> ProtocolDAG:
    """Compile a `REHEARSAL` TSV line or `(wells, steps)` dict into a `ProtocolDAG`."""
    extra_violations: list[str] = []
    initial_wells: dict[str, dict[str, Any]] = {}
    pip_min_nl = DEFAULT_PIP_MIN_NL
    pip_max_nl = DEFAULT_PIP_MAX_NL

    if isinstance(tsv_or_spec, str):
        parts = tsv_or_spec.strip().split("\t")
        if len(parts) != 7 or parts[0] != "REHEARSAL":
            raise ValueError(f"expected 7-column REHEARSAL TSV line, got {len(parts)} columns")
        pip_min_nl = int(parts[1]) * 100
        pip_max_nl = int(parts[2]) * 100
        proto_hash = int(parts[3])
        failed_hashes = {int(x) for x in parts[4].split(",") if x.strip()}
        if proto_hash in failed_hashes:
            extra_violations.append(f"REHEARSAL protocol hash {proto_hash} is quarantined in failed_hashes")

        well_tokens = [w for w in parts[5].split(";") if w.strip()]
        raw_wells: list[dict[str, Any]] = []
        for wt in well_tokens:
            wf = wt.split(":")
            raw_wells.append(
                {
                    "wellId": int(wf[0]),
                    "vol": int(wf[1]),
                    "cap": int(wf[2]),
                    "deadVol": int(wf[3]),
                    "soluteAmt": int(wf[4]),
                    "hasBuffer": wf[5] == "1",
                    "hasSample": wf[6] == "1",
                    "frozen": wf[7] == "1",
                    "sealed": wf[8] == "1",
                }
            )
        raw_steps: list[tuple[Any, ...]] = []
        for st_tok in parts[6].split(";"):
            if not st_tok.strip():
                continue
            sf = st_tok.split(":")
            raw_steps.append((sf[0], *(int(x) for x in sf[1:])))
        pid = protocol_id or f"rehearsal-{proto_hash}"
    else:
        pip_min_nl = int(tsv_or_spec.get("pip_min", 10)) * 100
        pip_max_nl = int(tsv_or_spec.get("pip_max", 3000)) * 100
        proto_hash = int(tsv_or_spec.get("proto_hash", 1))
        failed_hashes = {int(x) for x in tsv_or_spec.get("failed_hashes", ())}
        if proto_hash in failed_hashes:
            extra_violations.append(f"REHEARSAL protocol hash {proto_hash} is quarantined in failed_hashes")
        raw_wells = list(tsv_or_spec["wells"])
        raw_steps = [tuple(st) for st in tsv_or_spec["steps"]]
        pid = protocol_id or f"rehearsal-{proto_hash}"

    well_names: dict[int, str] = {}
    for w in raw_wells:
        wid = int(w["wellId"])
        is_stock = bool(w.get("hasBuffer")) and not bool(w.get("hasSample")) and int(w["vol"]) > 0
        wname = f"res:w{wid}" if is_stock else f"plate:W{wid}"
        well_names[wid] = wname
        initial_wells[wname] = {
            "init_vol_nl": int(w["vol"]) * 100,
            "cap_vol_nl": int(w["cap"]) * 100,
            "is_shared_source": is_stock,
            "frozen": bool(w.get("frozen", False)),
            "sealed": bool(w.get("sealed", False)),
        }

    # Group clean-tip transfer segments (`pick ... drop`) into distinct branches so independent
    # destination wells expose parallel wavefronts!
    steps: list[dict[str, Any]] = []
    seg_idx = 0
    for st in raw_steps:
        op = str(st[0])
        if op == "pick":
            seg_idx += 1
            continue
        if op == "drop":
            continue
        branch = f"seg_{seg_idx}"
        if op == "xfer":
            _, s_id, d_id, v_tenth = st
            steps.append(
                {
                    "op": "transfer",
                    "source": well_names.get(int(s_id), f"plate:W{s_id}"),
                    "dest": well_names.get(int(d_id), f"plate:W{d_id}"),
                    "volume_nl": int(v_tenth) * 100,
                    "branch_id": branch,
                    "description": f"REHEARSAL xfer {int(v_tenth) / 10.0:g} uL W{s_id} -> W{d_id}",
                }
            )
        elif op == "mix":
            _, w_id, v_tenth, reps = st
            steps.append(
                {
                    "op": "mix",
                    "well": well_names.get(int(w_id), f"plate:W{w_id}"),
                    "volume_nl": int(v_tenth) * 100,
                    "duration_s": max(2, int(reps) * 2),
                    "branch_id": branch,
                }
            )
        elif op == "inc":
            _, w_id, temp_c, dur_s = st
            steps.append(
                {
                    "op": "incubate",
                    "well": well_names.get(int(w_id), f"plate:W{w_id}"),
                    "temp_milli_c": int(temp_c) * 1_000,
                    "duration_s": int(dur_s),
                    "branch_id": branch,
                }
            )
        elif op == "seal":
            _, w_id = st
            steps.append(
                {
                    "op": "seal_plate",
                    "well": well_names.get(int(w_id), f"plate:W{w_id}"),
                    "branch_id": branch,
                }
            )
        elif op == "thaw":
            _, w_id = st
            steps.append(
                {
                    "op": "thaw",
                    "well": well_names.get(int(w_id), f"plate:W{w_id}"),
                    "branch_id": branch,
                }
            )

    return _build(
        steps,
        protocol_id=pid,
        initial_wells=initial_wells,
        pip_min_nl=pip_min_nl,
        pip_max_nl=pip_max_nl,
        extra_rule_violations=extra_violations,
    )


def compile_xdl_to_dag(
    xml_text: str,
    *,
    protocol_id: str | None = None,
) -> ProtocolDAG:
    """Safely parse a Chemical Description Language (`XDL`) XML procedure into a `ProtocolDAG`."""
    if re.search(r"<!(?:DOCTYPE|ENTITY)\b", xml_text, flags=re.IGNORECASE):
        raise ValueError("unsafe XML DOCTYPE/ENTITY declaration rejected in XDL input")

    root = ET.fromstring(xml_text)
    if root.tag.lower().endswith("synthesis"):
        synthesis_node = root
    else:
        found_syn = root.find(".//Synthesis")
        synthesis_node = found_syn if found_syn is not None else root
    pid = protocol_id or str(synthesis_node.attrib.get("id", "xdl-synthesis"))

    initial_wells: dict[str, dict[str, Any]] = {}
    for comp in synthesis_node.findall(".//Hardware/Component"):
        cid = comp.attrib.get("id")
        if cid:
            vname = _canonicalize_resource_name(f"vessel:{cid}")
            max_v_str = comp.attrib.get("max_volume", "50 mL")
            ok_c, cap_nl, _ = parse_volume_to_nl(max_v_str)
            initial_wells[vname] = {
                "init_vol_nl": 0,
                "cap_vol_nl": cap_nl if ok_c else DEFAULT_VESSEL_CAP_NL,
                "is_shared_source": False,
            }

    for reag in synthesis_node.findall(".//Reagents/Reagent"):
        rid = reag.attrib.get("id") or reag.attrib.get("name")
        if rid:
            rname = _canonicalize_resource_name(f"res:{rid}")
            initial_wells[rname] = {
                "init_vol_nl": DEFAULT_RESERVOIR_INIT_NL,
                "cap_vol_nl": DEFAULT_RESERVOIR_CAP_NL,
                "is_shared_source": True,
            }

    found_proc = synthesis_node.find(".//Procedure")
    proc_el = found_proc if found_proc is not None else synthesis_node
    steps: list[dict[str, Any]] = []

    def _emit_xdl_element(el: ET.Element, branch_prefix: str) -> None:
        tag = el.tag.split("}")[-1]
        tl = tag.lower()
        if tl in {"procedure", "prep", "reaction", "workup"}:
            for child in el:
                _emit_xdl_element(child, tl)
            return
        if tl == "repeat":
            reps = max(1, min(MAX_UNROLL_STEPS, int(el.attrib.get("repeats", el.attrib.get("cycles", "1")))))
            for _ in range(reps):
                for child in el:
                    _emit_xdl_element(child, branch_prefix)
            return

        attr = el.attrib
        vessel_raw = attr.get("vessel") or attr.get("to_vessel") or attr.get("rotavap_name") or "reactor"
        vessel = _canonicalize_resource_name(f"vessel:{vessel_raw}")
        branch = f"{branch_prefix}:{vessel}"
        repeats = max(1, min(MAX_UNROLL_STEPS, int(attr.get("repeat", attr.get("repeats", "1")))))

        max_lag_s: int | None = None
        if attr.get("quench_within") or attr.get("max_lag"):
            _, ml_s, _ = parse_duration_to_s(attr.get("quench_within") or attr.get("max_lag"))
            max_lag_s = ml_s

        for _ in range(repeats):
            if tl == "add":
                reag = attr.get("reagent", "reagent")
                vol_str = attr.get("volume", attr.get("amount", "1 mL"))
                vague = detect_vague_quantity(vol_str)
                st: dict[str, Any] = {
                    "op": "transfer",
                    "source": _canonicalize_resource_name(f"res:{reag}"),
                    "dest": vessel,
                    "reagent": reag,
                    "branch_id": branch,
                    "description": f"XDL Add {vol_str} {reag} to {vessel}",
                }
                if vague:
                    st["vague_quantity"] = vague
                    st["volume_nl"] = 0
                else:
                    st["volume"] = vol_str
                if attr.get("time"):
                    st["duration"] = attr["time"]
                if max_lag_s is not None:
                    st["max_lag_s"] = max_lag_s
                steps.append(st)
            elif tl == "transfer":
                from_v = _canonicalize_resource_name(f"vessel:{attr.get('from_vessel', 'source_flask')}")
                to_v = _canonicalize_resource_name(f"vessel:{attr.get('to_vessel', vessel_raw)}")
                steps.append(
                    {
                        "op": "transfer",
                        "source": from_v,
                        "dest": to_v,
                        "volume": attr.get("volume", "5 mL"),
                        "branch_id": branch,
                        "max_lag_s": max_lag_s,
                        "description": f"XDL Transfer {from_v} -> {to_v}",
                    }
                )
            elif tl in {"heatchill", "heatchilltotemp"}:
                steps.append(
                    {
                        "op": "incubate",
                        "vessel": vessel,
                        "temp": attr.get("temp", "25 C"),
                        "duration": attr.get("time", "10 min"),
                        "branch_id": branch,
                        "description": f"XDL HeatChill {vessel} at {attr.get('temp', 'RT')}",
                    }
                )
            elif tl in {"stir", "startstir"}:
                steps.append(
                    {
                        "op": "mix",
                        "vessel": vessel,
                        "volume": attr.get("volume", "1 mL"),
                        "duration": attr.get("time", "5 min"),
                        "branch_id": branch,
                        "description": f"XDL Stir {vessel}",
                    }
                )
            elif tl in {"washsolid", "wash"}:
                solv = attr.get("solvent", attr.get("reagent", "EtOH"))
                steps.append(
                    {
                        "op": "wash",
                        "source": _canonicalize_resource_name(f"res:{solv}"),
                        "dest": vessel,
                        "volume": attr.get("volume", "5 mL"),
                        "branch_id": branch,
                        "description": f"XDL WashSolid {vessel} with {solv}",
                    }
                )
            elif tl in {"centrifuge"}:
                steps.append({"op": "centrifuge", "vessel": vessel, "duration": attr.get("time", "2 min"), "branch_id": branch})
            elif tl in {"wait", "evaporate", "filter", "separate"}:
                steps.append({"op": "incubate", "vessel": vessel, "duration": attr.get("time", "5 min"), "branch_id": branch, "description": f"XDL {tag} {vessel}"})

    _emit_xdl_element(proc_el, "proc")
    return _build(
        steps,
        protocol_id=pid,
        initial_wells=initial_wells,
    )


def compile_eln_to_dag(
    eln_record: Mapping[str, Any] | Sequence[Mapping[str, Any]],
    *,
    protocol_id: str | None = None,
) -> ProtocolDAG:
    """Compile structured ELN / ORD-style reaction action lists into a `ProtocolDAG`."""
    if isinstance(eln_record, Sequence):
        actions = list(eln_record)
        pid = protocol_id or "eln-reaction"
        vessels_cfg: Mapping[str, Any] = {}
    else:
        actions = list(eln_record.get("actions", eln_record.get("reaction_steps", [])))
        pid = protocol_id or str(eln_record.get("reaction_id", eln_record.get("id", "eln-reaction")))
        vessels_cfg = eln_record.get("vessels", {})

    initial_wells: dict[str, dict[str, Any]] = {}
    if isinstance(vessels_cfg, Mapping):
        for vname, vinfo in vessels_cfg.items():
            cv = _canonicalize_resource_name(f"vessel:{vname}" if ":" not in vname else vname)
            if isinstance(vinfo, Mapping):
                ok_c, cap_nl, _ = parse_volume_to_nl(vinfo.get("capacity", "50 mL"))
                ok_i, init_nl, _ = parse_volume_to_nl(vinfo.get("initial_volume", "0 mL"))
                initial_wells[cv] = {
                    "init_vol_nl": init_nl if ok_i else 0,
                    "cap_vol_nl": cap_nl if ok_c else DEFAULT_VESSEL_CAP_NL,
                    "is_shared_source": False,
                }

    steps: list[dict[str, Any]] = []
    for idx, act in enumerate(actions):
        atype = str(act.get("action_type", act.get("type", act.get("op", "ADD")))).strip().upper()
        vessel_raw = str(act.get("vessel", act.get("well", "reactor_1")))
        vessel = _canonicalize_resource_name(vessel_raw if ":" in vessel_raw else f"vessel:{vessel_raw}")
        cond = act.get("conditions", {}) if isinstance(act.get("conditions"), Mapping) else {}
        amt = act.get("amount", {}) if isinstance(act.get("amount"), Mapping) else {}

        vol_val = act.get("volume", amt.get("volume", act.get("amount") if not isinstance(act.get("amount"), Mapping) else None))
        dur_val = act.get("duration", cond.get("duration", act.get("time")))
        temp_val = act.get("temperature", cond.get("temperature", act.get("temp")))
        reag = str(act.get("reagent", act.get("chemical", act.get("material", "reagent"))))
        max_lag_raw = act.get("quench_deadline", act.get("max_lag", cond.get("max_lag")))
        max_lag_s: int | None = None
        if max_lag_raw is not None:
            ok_m, ms, _ = parse_duration_to_s(max_lag_raw)
            if ok_m:
                max_lag_s = ms

        branch = str(act.get("branch_id", vessel))
        if atype in {"ADD", "QUENCH", "TRANSFER", "DISPENSE"}:
            src_raw = act.get("source_vessel")
            src = (
                _canonicalize_resource_name(f"vessel:{src_raw}" if ":" not in str(src_raw) else str(src_raw))
                if src_raw
                else _canonicalize_resource_name(f"res:{reag}")
            )
            st: dict[str, Any] = {
                "step_id": idx,
                "op": "transfer",
                "source": src,
                "dest": vessel,
                "reagent": reag,
                "branch_id": branch,
                "description": f"ELN {atype} {reag} -> {vessel}",
            }
            if vol_val is not None:
                vague = detect_vague_quantity(str(vol_val))
                if vague:
                    st["vague_quantity"] = vague
                    st["volume_nl"] = 0
                else:
                    st["volume"] = vol_val
            else:
                st["volume"] = "1 mL"
            if dur_val is not None:
                st["duration"] = dur_val
            if temp_val is not None:
                st["temp"] = temp_val
            if max_lag_s is not None:
                st["max_lag_s"] = max_lag_s
            steps.append(st)
        elif atype in {"STIR", "MIX", "AGITATE"}:
            steps.append({"step_id": idx, "op": "mix", "vessel": vessel, "volume": vol_val or "1 mL", "duration": dur_val or "5 min", "temp": temp_val, "branch_id": branch})
        elif atype in {"WASH"}:
            steps.append({"step_id": idx, "op": "wash", "source": _canonicalize_resource_name(f"res:{reag}"), "dest": vessel, "volume": vol_val or "5 mL", "branch_id": branch})
        elif atype in {"TEMPERATURE", "HEAT_CHILL", "WAIT", "HOLD", "CONCENTRATE"}:
            steps.append({"step_id": idx, "op": "incubate", "vessel": vessel, "duration": dur_val or "10 min", "temp": temp_val, "branch_id": branch})
        elif atype == "CENTRIFUGE":
            steps.append({"step_id": idx, "op": "centrifuge", "vessel": vessel, "duration": dur_val or "2 min", "branch_id": branch})
        elif atype == "VORTEX":
            steps.append({"step_id": idx, "op": "vortex", "vessel": vessel, "duration": dur_val or "30 s", "branch_id": branch})
        elif atype in {"SAMPLE", "MEASURE", "ANALYZE"}:
            steps.append({"step_id": idx, "op": "measure", "vessel": vessel, "duration": dur_val or "10 s", "branch_id": branch})
        else:
            steps.append({"step_id": idx, "op": "incubate", "vessel": vessel, "duration": dur_val or "1 min", "branch_id": branch})

    return _build(
        steps,
        protocol_id=pid,
        initial_wells=initial_wells,
    )


def detect_protocol_format(raw: str | Mapping[str, Any] | Sequence[Any]) -> str:
    """Detect which of the five supported protocol formats `raw` belongs to."""
    if isinstance(raw, Mapping):
        if raw.get("schema_version") == PROTOCOL_DAG_SCHEMA_VERSION and "nodes" in raw:
            return "dag"
        if "commands" in raw and ("labware" in raw or "pipettes" in raw or "schemaVersion" in raw):
            return "opentrons"
        if "actions" in raw or "reaction_steps" in raw or "reaction_id" in raw:
            return "eln"
        if "wells" in raw and "steps" in raw and raw["steps"] and isinstance(raw["steps"][0], (list, tuple)):
            return "rehearsal"
        return "opentrons"
    if isinstance(raw, Sequence) and not isinstance(raw, (str, bytes)):
        if raw and isinstance(raw[0], Mapping) and ("action_type" in raw[0] or "vessel" in raw[0]):
            return "eln"
        return "opentrons"

    s = str(raw).strip()
    if s.startswith("REHEARSAL\t"):
        return "rehearsal"
    if s.startswith("<") and ("<Synthesis" in s or "<Procedure" in s or "<XDL" in s):
        return "xdl"
    if s.startswith(("{", "[")):
        try:
            parsed = json.loads(s)
            return detect_protocol_format(parsed)
        except json.JSONDecodeError:
            pass
    return "prose"


def compile_any_protocol(
    source: str | Path | Mapping[str, Any] | Sequence[Any],
    *,
    fmt: str = "auto",
    protocol_id: str | None = None,
    max_repairs: int = 3,
) -> tuple[ProtocolDAG, VerifyVerdict]:
    """Route any of the five supported protocol formats into a verified `ProtocolDAG`."""
    raw_input: str | Mapping[str, Any] | Sequence[Any]
    if isinstance(source, Path):
        raw_input = source.read_text(encoding="utf-8")
    elif isinstance(source, str) and "\n" not in source and not source.strip().startswith(("{", "[", "<", "REHEARSAL\t")):
        cand = Path(source)
        raw_input = cand.read_text(encoding="utf-8") if (cand.exists() and cand.is_file()) else source
    else:
        raw_input = source

    detected = detect_protocol_format(raw_input) if fmt == "auto" else fmt.strip().lower()

    if detected == "dag":
        obj = json.loads(raw_input) if isinstance(raw_input, str) else raw_input
        assert isinstance(obj, Mapping)
        dag = ProtocolDAG.from_dict(obj)
        return dag, verify_protocol_dag(dag)

    if detected == "rehearsal":
        obj_r = json.loads(raw_input) if (isinstance(raw_input, str) and raw_input.lstrip().startswith("{")) else raw_input
        assert isinstance(obj_r, (str, Mapping))
        dag = compile_rehearsal_to_dag(obj_r, protocol_id=protocol_id)
        return dag, verify_protocol_dag(dag)

    if detected == "xdl":
        assert isinstance(raw_input, str)
        dag = compile_xdl_to_dag(raw_input, protocol_id=protocol_id)
        return dag, verify_protocol_dag(dag)

    if detected == "eln":
        obj_e = json.loads(raw_input) if isinstance(raw_input, str) else raw_input
        assert isinstance(obj_e, (Mapping, Sequence))
        dag = compile_eln_to_dag(obj_e, protocol_id=protocol_id)
        return dag, verify_protocol_dag(dag)

    if detected == "opentrons":
        obj_o = json.loads(raw_input) if isinstance(raw_input, str) else raw_input
        assert isinstance(obj_o, (Mapping, Sequence))
        dag = compile_opentrons_to_dag(obj_o, protocol_id=protocol_id)
        return dag, verify_protocol_dag(dag)

    # Non-standard free text, markdown or messy CSV: CEGAR prose compiler.
    res = compile_nonstandard_protocol(str(raw_input), max_repairs=max_repairs)
    if res.dag is None:
        empty = ProtocolDAG(
            protocol_id=protocol_id or "failed-prose",
            nodes=(),
            edges=(),
            wells=(),
            rank_map={},
            start_times_s={},
            no_unresolved_vague=not res.abstained_vague,
            rules_compliant=False,
            rule_violations=(res.verdict.reason,),
        )
        return empty, res.verdict
    return res.dag, res.verdict

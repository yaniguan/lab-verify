"""Tests for `lab_verify.format_frontends` (structured protocol formats -> ProtocolDAG)."""

from __future__ import annotations

import json

import pytest

from lab_verify.format_frontends import (
    compile_any_protocol,
    compile_eln_to_dag,
    compile_opentrons_to_dag,
    compile_rehearsal_to_dag,
    compile_xdl_to_dag,
    detect_protocol_format,
)


def _rehearsal_tsv(failed_hashes: str = "") -> str:
    wells = ";".join(
        [
            "1:2500:3000:50:0:1:0:0:0",
            "2:0:3000:50:0:0:0:0:0",
            "3:0:3000:50:0:0:0:0:0",
        ]
    )
    steps = ";".join(["pick", "xfer:1:2:1000", "drop", "pick", "xfer:1:3:800", "seal:3", "inc:3:95:180", "drop"])
    return "\t".join(["REHEARSAL", "100", "3000", "404", failed_hashes, wells, steps])


OPENTRONS = {
    "schemaVersion": 7,
    "metadata": {"protocolName": "Parallel Mastermix Prep"},
    "labware": {
        "trough1": {"loadName": "nest_12_reservoir_15ml"},
        "plateA": {"loadName": "corning_96_wellplate_360ul_flat"},
        "plateB": {"loadName": "corning_96_wellplate_360ul_flat"},
    },
    "pipettes": {"p300": {"name": "p300_single_gen2"}},
    "commands": [
        {"commandType": "pickUpTip", "params": {"pipetteId": "p300", "labwareId": "tips", "wellName": "A1"}},
        {"commandType": "aspirate", "params": {"pipetteId": "p300", "labwareId": "trough1", "wellName": "A1", "volume": 60}},
        {"commandType": "dispense", "params": {"pipetteId": "p300", "labwareId": "plateA", "wellName": "A1", "volume": 60}},
        {"commandType": "dropTip", "params": {"pipetteId": "p300", "labwareId": "trash", "wellName": "A1"}},
        {"commandType": "pickUpTip", "params": {"pipetteId": "p300", "labwareId": "tips", "wellName": "A2"}},
        {"commandType": "aspirate", "params": {"pipetteId": "p300", "labwareId": "trough1", "wellName": "A1", "volume": 60}},
        {"commandType": "dispense", "params": {"pipetteId": "p300", "labwareId": "plateB", "wellName": "B1", "volume": 60}},
        {"commandType": "dropTip", "params": {"pipetteId": "p300", "labwareId": "trash", "wellName": "A1"}},
        {"commandType": "thermocycler/closeLid", "params": {"labwareId": "plateA", "wellName": "A1"}},
        {"commandType": "thermocycler/runProfile", "params": {"labwareId": "plateA", "wellName": "A1"}},
    ],
}

XDL = """<Synthesis id="amide-coupling">
  <Hardware>
    <Component id="reactor1" type="reactor" max_volume="50 mL" />
    <Component id="flask_b" type="flask" max_volume="25 mL" />
  </Hardware>
  <Reagents>
    <Reagent id="THF" />
    <Reagent id="amine" />
    <Reagent id="EtOH" />
  </Reagents>
  <Procedure>
    <Prep>
      <Add vessel="reactor1" reagent="THF" volume="10 mL" time="30 s" />
      <Add vessel="flask_b" reagent="amine" volume="5 mL" time="30 s" />
    </Prep>
    <Reaction>
      <Transfer from_vessel="flask_b" to_vessel="reactor1" volume="5 mL" />
      <HeatChill vessel="reactor1" temp="0 C" time="5 min" />
      <Stir vessel="reactor1" volume="2 mL" time="10 min" />
    </Reaction>
    <Workup>
      <Repeat repeats="2">
        <WashSolid vessel="reactor1" solvent="EtOH" volume="5 mL" />
      </Repeat>
      <Centrifuge vessel="reactor1" time="2 min" />
    </Workup>
  </Procedure>
</Synthesis>"""

ELN = {
    "reaction_id": "rxn-grignard-01",
    "vessels": {
        "reactor_main": {"capacity": "50 mL", "initial_volume": "0 mL"},
        "quench_pot": {"capacity": "25 mL", "initial_volume": "0 mL"},
    },
    "actions": [
        {"action_type": "ADD", "vessel": "reactor_main", "reagent": "THF", "amount": {"volume": "10 mL"}, "duration": "10 s"},
        {"action_type": "ADD", "vessel": "quench_pot", "reagent": "NH4Cl", "amount": {"volume": "5 mL"}, "duration": "45 s"},
        {"action_type": "QUENCH", "source_vessel": "quench_pot", "vessel": "reactor_main", "reagent": "NH4Cl", "volume": "5 mL", "quench_deadline": "15 s"},
        {"action_type": "STIR", "vessel": "reactor_main", "conditions": {"temperature": "RT", "duration": "5 min"}},
        {"action_type": "SAMPLE", "vessel": "reactor_main"},
    ],
}


def test_detect_protocol_format_routes_all_five_formats() -> None:
    assert detect_protocol_format(OPENTRONS) == "opentrons"
    assert detect_protocol_format(json.dumps(OPENTRONS)) == "opentrons"
    assert detect_protocol_format(_rehearsal_tsv()) == "rehearsal"
    assert detect_protocol_format(XDL) == "xdl"
    assert detect_protocol_format(ELN) == "eln"
    assert detect_protocol_format("Add 50 uL buffer to A1.") == "prose"


def test_opentrons_json_compiles_parallel_plate_prep() -> None:
    dag, verdict = compile_any_protocol(json.dumps(OPENTRONS))
    assert verdict.passed is True, verdict
    assert dag.analyze().max_parallel_width >= 2
    assert compile_opentrons_to_dag(OPENTRONS).protocol_id == "Parallel Mastermix Prep"


def test_rehearsal_tsv_lowering_and_quarantined_hash() -> None:
    dag, verdict = compile_any_protocol(_rehearsal_tsv())
    assert verdict.passed is True, verdict
    assert dag.nodes[0].volume_nl == 100_000
    assert dag.analyze().max_parallel_width >= 2

    bad = compile_rehearsal_to_dag(_rehearsal_tsv("404,999"))
    assert bad.rules_compliant is False
    assert any("quarantined" in v for v in bad.rule_violations)
    _, bad_verdict = compile_any_protocol(_rehearsal_tsv("404,999"))
    assert bad_verdict.passed is False


def test_xdl_procedure_unrolls_repeat_and_rejects_doctype() -> None:
    dag, verdict = compile_any_protocol(XDL)
    assert verdict.passed is True, verdict
    assert dag.analyze().max_parallel_width >= 2
    assert sum(1 for n in dag.nodes if n.op == "wash") == 2
    with pytest.raises(ValueError, match="DOCTYPE"):
        compile_xdl_to_dag('<!DOCTYPE foo [<!ENTITY xxe "bad">]><Synthesis><Procedure/></Synthesis>')


def test_eln_reaction_actions_compile() -> None:
    dag, verdict = compile_any_protocol(ELN)
    assert verdict.passed is True, verdict
    assert compile_eln_to_dag(ELN).protocol_id == "rxn-grignard-01"


def test_prose_routes_to_cegar_compiler_and_vague_amounts_fail_closed() -> None:
    _, verdict = compile_any_protocol("Add a splash of acid to A1.")
    assert verdict.passed is False
    _, xdl_verdict = compile_any_protocol(
        "<Synthesis><Procedure><Add vessel='r1' reagent='HCl' volume='a few drops'/></Procedure></Synthesis>"
    )
    assert xdl_verdict.passed is False

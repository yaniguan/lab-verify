"""Unit, adversarial, CEGAR LLM-compiler, and 160-vector Lean 4.36.0 parity tests for `ProtocolDAG`."""

from __future__ import annotations

import io
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Sequence
from unittest.mock import patch

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
LAB_VERIFY_LEAN_OLEAN = REPO_ROOT / "lean" / ".lake" / "build" / "lib" / "lean" / "LabVerifyLean.olean"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from lab_verify import (  # noqa: E402
    PROTOCOL_DAG_SCHEMA_VERSION,
    STEP_OP_CODES,
    AnthropicDAGBackend,
    CallableDAGBackend,
    CounterexampleFeedback,
    DependencyEdge,
    DeterministicRuleEngine,
    GeminiDAGBackend,
    HybridGrammarLLMBackend,
    OpenAICompatibleDAGBackend,
    ProtocolDAG,
    ProtocolStepNode,
    WellDeclaration,
    WellDeltaSpec,
    build_protocol_dag,
    compile_nonstandard_protocol,
    crosscheck_protocol_dag_lean_batch,
    parse_duration_to_s,
    parse_temperature_to_milli_c,
    parse_volume_to_nl,
    solve_temporal_schedule,
    verify,
    verify_lean,
    verify_protocol_dag,
)
from lab_verify.cli import main as cli_main  # noqa: E402
from lab_verify.mcp_gate import _resolve_autolab_lean_bin  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Deterministic Rules: Units, Vague Quantities, Hygiene, Pipette Splitting
# ---------------------------------------------------------------------------


def test_unit_shorthand_canonicalization_to_exact_integers() -> None:
    assert parse_volume_to_nl("50 \u03bcL") == (True, 50_000, None)
    assert parse_volume_to_nl("50 \u00b5L") == (True, 50_000, None)
    assert parse_volume_to_nl("0.05 mL") == (True, 50_000, None)
    assert parse_volume_to_nl(25.5, "uL") == (True, 25_500, None)
    assert parse_volume_to_nl("a splash of acid")[0] is False

    assert parse_duration_to_s("5 min") == (True, 300, None)
    assert parse_duration_to_s("overnight") == (True, 57_600, None)
    assert parse_duration_to_s("O/N") == (True, 57_600, None)
    assert parse_duration_to_s("1.5 hr") == (True, 5_400, None)

    assert parse_temperature_to_milli_c("RT") == (True, 25_000, None)
    assert parse_temperature_to_milli_c("on ice") == (True, 4_000, None)
    assert parse_temperature_to_milli_c("37\u00b0C") == (True, 37_000, None)
    assert parse_temperature_to_milli_c("-20 C") == (True, -20_000, None)


def test_pipette_capacity_rule_splits_large_strokes_and_rejects_subminimum() -> None:
    dag_split = build_protocol_dag(
        [{"op": "transfer", "source": "res:pbs", "dest": "plate:A1", "volume": "250 uL"}],
        pip_min_nl=20_000,
        pip_max_nl=100_000,
        auto_repair_rules=True,
    )
    assert len(dag_split.nodes) == 3
    assert sum(n.volume_nl for n in dag_split.nodes) == 250_000
    assert all(20_000 <= n.volume_nl <= 100_000 for n in dag_split.nodes)
    assert verify_protocol_dag(dag_split).passed is True

    dag_too_small = build_protocol_dag(
        [{"op": "transfer", "source": "res:pbs", "dest": "plate:A1", "volume": "5 uL"}],
        pip_min_nl=20_000,
        pip_max_nl=300_000,
        auto_repair_rules=True,
    )
    v_small = verify_protocol_dag(dag_too_small)
    assert v_small.passed is False
    assert v_small.layer == "dag_deterministic_rule_violation"


def test_tip_and_cap_seal_thermal_rules_insert_interlocks_and_catch_violations() -> None:
    raw_steps = [
        {"op": "transfer", "source": "res:mastermix", "dest": "plate:A1", "volume": "50 uL"},
        {"op": "thermocycle", "well": "plate:A1", "duration": "20 min", "temp": "95C"},
        {"op": "measure", "well": "plate:A1"},
    ]
    # Audit-only mode (`auto_repair=False`) flags unsealed thermocycle
    engine_strict = DeterministicRuleEngine(auto_repair=False)
    _, _, rules_ok, violations, _ = engine_strict.run(raw_steps)
    assert rules_ok is False
    assert any("thermocycle requires sealed/closed container" in v for v in violations)

    # Auto-repair mode inserts `seal_plate` prior to `thermocycle`
    dag_repaired = build_protocol_dag(raw_steps, auto_repair_rules=True)
    ops = [n.op for n in dag_repaired.nodes]
    assert ops == ["transfer", "seal_plate", "thermocycle", "measure"]
    assert verify_protocol_dag(dag_repaired).passed is True


# ---------------------------------------------------------------------------
# 2. Non-Standard Bench Prose: Retroactive, Parallel, Wash Unroll, Vague Trap
# ---------------------------------------------------------------------------


def test_retroactive_clause_orders_chill_and_buffer_before_enzyme() -> None:
    prose = (
        "Add 20 uL enzyme to A1 after chilling A1 on ice for 5 min "
        "and adding 80 uL buffer to A1."
    )
    res = compile_nonstandard_protocol(prose)
    assert res.passed is True, res.verdict
    assert res.dag is not None
    dag = res.dag

    assert len(dag.nodes) == 3
    n0, n1, n2 = dag.nodes
    # Prerequisite 1: chill A1 on ice (4 C) for 5 min (300 s)
    assert n0.op == "incubate"
    assert n0.temp_milli_c == 4_000
    assert n0.duration_s == 300
    # Prerequisite 2: add 80 uL buffer to A1
    assert n1.op == "transfer"
    assert n1.volume_nl == 80_000
    assert n1.reagent == "buffer"
    # Consequent: add 20 uL enzyme to A1 AFTER both prerequisites!
    assert n2.op == "transfer"
    assert n2.volume_nl == 20_000
    assert n2.reagent == "enzyme"

    assert dag.rank_map[n0.step_id] < dag.rank_map[n2.step_id]
    assert dag.rank_map[n1.step_id] < dag.rank_map[n2.step_id]
    assert dag.start_times_s[n2.step_id] >= dag.start_times_s[n0.step_id] + 300


def test_meanwhile_parallel_branches_and_bounded_wash_unrolling() -> None:
    prose = """
    - Add 50 \u03bcL sample to A1 and incubate A1 at RT for 2 min.
    - Meanwhile, prepare substrate in B1 by adding 0.05 mL substrate to B1 and mixing 40 uL in B1 for 10 s.
    - Wash A1 3x with 200 uL EtOH.
    - Centrifuge A1 for 1 min.
    """
    res = compile_nonstandard_protocol(prose)
    assert res.passed is True, res.verdict
    assert res.dag is not None
    dag = res.dag
    report = dag.analyze()

    # Parallel branch B1 runs concurrently with A1 (`max_parallel_width >= 2`, `speedup > 1.0`)
    assert report.max_parallel_width >= 2
    assert report.parallel_speedup > 1.0

    # 3x wash unrolled into 3 explicit wash steps, and seal_plate auto-inserted before centrifuge
    wash_nodes = [n for n in dag.nodes if n.op == "wash"]
    assert len(wash_nodes) == 3
    assert all(w.volume_nl == 200_000 for w in wash_nodes)
    assert any(n.op == "seal_plate" for n in dag.nodes)
    assert dag.nodes[-1].op == "centrifuge"


@pytest.mark.parametrize(
    "vague_prose",
    [
        "Add a splash of acid to A1 and mix for 10 s.",
        "Transfer a pinch of NaCl to B2.",
        "Add some buffer to A1 before incubating at 37\u00b0C for 5 min.",
        "Dispense a few drops of EtOH to A3.",
    ],
)
def test_vague_quantity_traps_never_hallucinate_and_fail_closed(vague_prose: str) -> None:
    res = compile_nonstandard_protocol(vague_prose, max_repairs=3)
    assert res.passed is False
    assert res.abstained_vague is True
    assert res.verdict.layer == "dag_deterministic_rule_violation"

    # Even if an adversarial/hallucinating LLM backend invents `15000 nL` for 'a splash of acid',
    # `compile_nonstandard_protocol` pre-flight guard still blocks it!
    hallucinating_llm = CallableDAGBackend(
        lambda _raw, _fb: {
            "protocol_id": "hallucinated",
            "steps": [{"op": "transfer", "source": "res:acid", "dest": "plate:A1", "volume_nl": 15_000}],
        },
        name="hallucinating-mock-llm",
    )
    res_halluc = compile_nonstandard_protocol(vague_prose, backend=hallucinating_llm, max_repairs=3)
    assert res_halluc.passed is False
    assert res_halluc.abstained_vague is True
    assert res_halluc.verdict.layer == "dag_deterministic_rule_violation"


# ---------------------------------------------------------------------------
# 3. CEGAR Self-Repair Loop & Live HTTPS LLM Provider Payload Tests
# ---------------------------------------------------------------------------


def test_cegar_self_repair_loop_fixes_cycle_and_missing_hygiene_from_counterexamples() -> None:
    calls: list[Sequence[CounterexampleFeedback]] = []

    def scripted_llm(_raw: str, feedback: Sequence[CounterexampleFeedback]) -> dict[str, Any]:
        calls.append(tuple(feedback))
        if len(feedback) == 0:
            # Round 0: LLM emits a broken cyclic DAG (0 -> 1 and 1 -> 0)
            clean = build_protocol_dag(
                [
                    {"op": "transfer", "source": "res:buf", "dest": "plate:A1", "volume_nl": 50_000},
                    {"op": "mix", "well": "plate:A1", "volume_nl": 30_000},
                ]
            ).to_dict()
            clean["edges"].append({"src": 1, "dst": 0, "hazard": "TEMPORAL", "resource": "bad", "min_lag_s": 0, "max_lag_s": None})
            return clean
        if len(feedback) == 1:
            assert feedback[0].failed_layer == "dag_topological_cycle_or_rank_fault"
            # Round 1: LLM removes cycle but forgets `seal_plate` before `vortex` in raw DAG dict
            unsealed = build_protocol_dag(
                [
                    {"op": "transfer", "source": "res:buf", "dest": "plate:A1", "volume_nl": 50_000},
                    {"op": "vortex", "well": "plate:A1", "duration_s": 10, "container_sealed": False, "cap_open": True},
                ],
                apply_rules=False,
            ).to_dict()
            return unsealed
        # Round 2: LLM responds to `dag_hygiene_interlock_fault` counterexample by adding `seal_plate`
        assert feedback[-1].failed_layer == "dag_hygiene_interlock_fault"
        return {
            "protocol_id": "repaired-after-cegar",
            "steps": [
                {"op": "transfer", "source": "res:buf", "dest": "plate:A1", "volume_nl": 50_000},
                {"op": "seal_plate", "well": "plate:A1"},
                {"op": "vortex", "well": "plate:A1", "duration_s": 10},
            ],
        }

    backend = CallableDAGBackend(scripted_llm, name="scripted-cegar-llm")
    # With `max_repairs=0`, Round 0 fails closed on the cycle
    res_no_repair = compile_nonstandard_protocol("Add 50 uL buf to A1 and vortex.", backend=backend, max_repairs=0)
    assert res_no_repair.passed is False
    assert res_no_repair.verdict.layer == "dag_topological_cycle_or_rank_fault"

    # With `max_repairs=3`, CEGAR repairs across rounds and succeeds
    calls.clear()
    res_ok = compile_nonstandard_protocol("Add 50 uL buf to A1 and vortex.", backend=backend, max_repairs=3)
    assert res_ok.passed is True
    assert res_ok.repair_iterations >= 1
    assert len(res_ok.feedback_history) >= 1


def test_openai_gemini_and_anthropic_https_backends_parse_structured_json() -> None:
    sample_step_json = json.dumps(
        {
            "protocol_id": "api-dag",
            "steps": [{"op": "transfer", "source": "res:water", "dest": "plate:A1", "volume_nl": 50_000}],
        }
    )

    class _FakeHttpResp(io.BytesIO):
        def __enter__(self) -> _FakeHttpResp:
            return self

        def __exit__(self, *args: Any) -> None:
            self.close()

    # 1. OpenAI-compatible
    oai_payload = json.dumps({"choices": [{"message": {"content": sample_step_json}}]}).encode("utf-8")
    with patch("urllib.request.urlopen", return_value=_FakeHttpResp(oai_payload)):
        oai = OpenAICompatibleDAGBackend(api_key="sk-test-oai", base_url="https://api.example.org/v1")
        res_oai = compile_nonstandard_protocol("Transfer 50 uL water to A1.", backend=oai)
        assert res_oai.passed is True

    # 2. Gemini
    gem_payload = json.dumps(
        {"candidates": [{"content": {"parts": [{"text": f"```json\n{sample_step_json}\n```"}]}}]}
    ).encode("utf-8")
    with patch("urllib.request.urlopen", return_value=_FakeHttpResp(gem_payload)):
        gem = GeminiDAGBackend(api_key="gem-test-key")
        res_gem = compile_nonstandard_protocol("Transfer 50 uL water to A1.", backend=gem)
        assert res_gem.passed is True

    # 3. Anthropic
    ant_payload = json.dumps({"content": [{"type": "text", "text": sample_step_json}]}).encode("utf-8")
    with patch("urllib.request.urlopen", return_value=_FakeHttpResp(ant_payload)):
        ant = AnthropicDAGBackend(api_key="ant-test-key")
        res_ant = compile_nonstandard_protocol("Transfer 50 uL water to A1.", backend=ant)
        assert res_ant.passed is True


# ---------------------------------------------------------------------------
# 4. Bellman-Ford Quench Deadlines, Bernstein Confluence & Formal Rejections
# ---------------------------------------------------------------------------


def test_bellman_ford_delays_fast_exotherm_branch_to_meet_quench_max_lag() -> None:
    # Step 0 (5s) produces reactive intermediate in A1 requiring quench Step 2 within max_lag_s=10s.
    # Step 1 (60s) prepares quench solution in B1 in parallel (`1 -> 2`).
    # Naive `start[0]=0, start[1]=0, start[2]=60` violates `max_lag_s=10` (60 > 5 + 10).
    # Bellman-Ford delays Step 0 to `start[0]=45` (`finish[0]=50`, `start[2]=60 <= 50 + 10`)!
    nodes = (
        ProtocolStepNode(
            step_id=0,
            op="transfer",
            reads=("res:reagent_a",),
            writes=("plate:A1",),
            well_deltas=(
                WellDeltaSpec("res:reagent_a", 0, -50_000),
                WellDeltaSpec("plate:A1", 2, 50_000),
            ),
            volume_nl=50_000,
            duration_s=5,
        ),
        ProtocolStepNode(
            step_id=1,
            op="transfer",
            reads=("res:quench_stock",),
            writes=("plate:B1",),
            well_deltas=(
                WellDeltaSpec("res:quench_stock", 1, -50_000),
                WellDeltaSpec("plate:B1", 3, 50_000),
            ),
            volume_nl=50_000,
            duration_s=60,
        ),
        ProtocolStepNode(
            step_id=2,
            op="transfer",
            reads=("plate:B1",),
            writes=("plate:B1", "plate:A1"),
            well_deltas=(
                WellDeltaSpec("plate:B1", 3, -50_000),
                WellDeltaSpec("plate:A1", 2, 50_000),
            ),
            volume_nl=50_000,
            duration_s=5,
        ),
    )
    edges = (
        DependencyEdge(src=0, dst=2, hazard="RAW", resource="plate:A1", min_lag_s=0, max_lag_s=10),
        DependencyEdge(src=1, dst=2, hazard="RAW", resource="plate:B1", min_lag_s=0, max_lag_s=None),
    )
    wells = (
        WellDeclaration("res:reagent_a", 0, 500_000, 1_000_000, is_shared_source=True),
        WellDeclaration("res:quench_stock", 1, 500_000, 1_000_000, is_shared_source=True),
        WellDeclaration("plate:A1", 2, 0, 300_000, is_shared_source=False),
        WellDeclaration("plate:B1", 3, 0, 300_000, is_shared_source=False),
    )
    feasible, starts = solve_temporal_schedule(nodes, edges)
    assert feasible is True
    assert starts[0] == 45
    assert starts[1] == 0
    assert starts[2] == 60

    dag_ok = ProtocolDAG(
        protocol_id="staggered-quench",
        nodes=nodes,
        edges=edges,
        wells=wells,
        rank_map={0: 0, 1: 0, 2: 1},
        start_times_s=starts,
    )
    assert verify_protocol_dag(dag_ok).passed is True

    # Naive schedule (`start[0]=0, start[2]=60`) is rejected for violating `max_lag_s=10`!
    dag_naive_broken = ProtocolDAG(
        protocol_id="broken-quench",
        nodes=nodes,
        edges=edges,
        wells=wells,
        rank_map={0: 0, 1: 0, 2: 1},
        start_times_s={0: 0, 1: 0, 2: 60},
    )
    v_broken = verify_protocol_dag(dag_naive_broken)
    assert v_broken.passed is False
    assert v_broken.layer == "dag_temporal_schedule_fault"


def test_parallel_shared_source_underflow_and_missing_hazard_race_caught() -> None:
    # Two parallel branches each draw 60 uL from shared reservoir `res:enz` holding only 100 uL!
    dag_shared_underflow = build_protocol_dag(
        [
            {"op": "transfer", "source": "res:enz", "dest": "plate:A1", "volume": "60 uL", "branch_id": "b1"},
            {"op": "transfer", "source": "res:enz", "dest": "plate:B1", "volume": "60 uL", "branch_id": "b2"},
        ],
        initial_wells={"res:enz": {"init_vol_nl": 100_000, "cap_vol_nl": 500_000, "is_shared_source": True}},
    )
    v_under = verify_protocol_dag(dag_shared_underflow)
    assert v_under.passed is False
    assert v_under.layer == "dag_volume_bounds_or_shared_source_fault"

    # Dropping the WAW causal edge between two transfers into `plate:A1` triggers `dag_unscheduled_hazard_race`
    dag_seq = build_protocol_dag(
        [
            {"op": "transfer", "source": "res:buf", "dest": "plate:A1", "volume": "50 uL"},
            {"op": "transfer", "source": "res:enz", "dest": "plate:A1", "volume": "20 uL"},
        ]
    )
    assert verify_protocol_dag(dag_seq).passed is True
    dag_racy = ProtocolDAG(
        protocol_id="racy-a1",
        nodes=dag_seq.nodes,
        edges=(),
        wells=dag_seq.wells,
        rank_map={0: 0, 1: 0},
        start_times_s={0: 0, 1: 0},
        resource_ids=dag_seq.resource_ids,
    )
    v_race = verify_protocol_dag(dag_racy)
    assert v_race.passed is False
    assert v_race.layer == "dag_unscheduled_hazard_race"


# ---------------------------------------------------------------------------
# 5. CLI, Export Formats (JSON, Mermaid, DOT), and Unified `verify("dag", ...)`
# ---------------------------------------------------------------------------


def test_cli_dag_compile_verify_mermaid_dot_and_unified_verify(tmp_path: Path, capsys: Any) -> None:
    note_file = tmp_path / "bench_note.md"
    note_file.write_text(
        "- Add 50 uL buffer to A1.\n"
        "- Meanwhile, add 50 uL substrate to B1.\n"
        "- Seal plate A1 and thermocycle A1 for 10 min.\n",
        encoding="utf-8",
    )
    out_dag = tmp_path / "compiled_dag.json"

    rc_comp = cli_main(["dag-compile", str(note_file), "-o", str(out_dag), "--json"])
    assert rc_comp == 0
    comp_json = json.loads(capsys.readouterr().out)
    assert comp_json["passed"] is True
    assert out_dag.is_file()

    rc_ver = cli_main(["dag-verify", str(out_dag), "--json"])
    assert rc_ver == 0
    ver_json = json.loads(capsys.readouterr().out)
    assert ver_json["passed"] is True

    rc_flag = cli_main(["--protocol-dag", str(out_dag)])
    assert rc_flag == 0
    capsys.readouterr()

    loaded = ProtocolDAG.from_dict(json.loads(out_dag.read_text(encoding="utf-8")))
    assert loaded.schema_version == PROTOCOL_DAG_SCHEMA_VERSION
    assert "flowchart TD" in loaded.to_mermaid()
    assert "digraph" in loaded.to_dot()
    assert len(loaded.sha256()) == 64
    assert verify("dag", loaded).passed is True


# ---------------------------------------------------------------------------
# 6. >= 150-Vector Live Python <-> Lean 4.36.0 (`#eval` + `--batch-tsv`) Parity
# ---------------------------------------------------------------------------


def _generate_parity_dag_vectors(total_cases: int = 150, seed: int = 202612) -> list[ProtocolDAG]:
    rng = random.Random(seed)
    vectors: list[ProtocolDAG] = []

    for idx in range(total_cases):
        mode = idx % 10
        vol1 = rng.randint(10, 80) * 1_000
        vol2 = rng.randint(10, 80) * 1_000
        dur1 = rng.randint(2, 20)
        dur2 = rng.randint(2, 20)

        base = build_protocol_dag(
            [
                {"op": "transfer", "source": "res:stock", "dest": "plate:A1", "volume_nl": vol1, "duration_s": dur1, "branch_id": "b1"},
                {"op": "transfer", "source": "res:stock", "dest": "plate:B1", "volume_nl": vol2, "duration_s": dur2, "branch_id": "b2"},
                {"op": "seal_plate", "wells": ["plate:A1", "plate:B1"], "duration_s": 3},
                {"op": "thermocycle", "wells": ["plate:A1", "plate:B1"], "duration_s": 30},
            ],
            protocol_id=f"parity-{idx:03d}",
            initial_wells={
                "res:stock": {"init_vol_nl": 500_000, "cap_vol_nl": 1_000_000, "is_shared_source": True},
                "plate:A1": {"init_vol_nl": 0, "cap_vol_nl": 300_000, "is_shared_source": False},
                "plate:B1": {"init_vol_nl": 0, "cap_vol_nl": 300_000, "is_shared_source": False},
            },
        )

        if mode in (0, 1, 2, 3):
            # Clean valid parallel / diamond / quench DAGs (40% of suite)
            if mode == 3:
                # Valid tight quench deadline
                edges_q = tuple(
                    DependencyEdge(e.src, e.dst, e.hazard, e.resource, e.min_lag_s, 25 if e.src == 0 else e.max_lag_s)
                    for e in base.edges
                )
                _, starts_q = solve_temporal_schedule(base.nodes, edges_q)
                vectors.append(
                    ProtocolDAG(
                        base.protocol_id, base.nodes, edges_q, base.wells, base.rank_map, starts_q, base.resource_ids
                    )
                )
            else:
                vectors.append(base)
        elif mode == 4:
            # Structural fault: dangling edge endpoint
            bad_edges = (*base.edges, DependencyEdge(src=0, dst=99, hazard="RAW", resource="plate:A1"))
            vectors.append(
                ProtocolDAG(base.protocol_id, base.nodes, bad_edges, base.wells, base.rank_map, base.start_times_s, base.resource_ids)
            )
        elif mode == 5:
            # Deterministic rule / vague quantity flag
            vectors.append(
                ProtocolDAG(
                    base.protocol_id,
                    base.nodes,
                    base.edges,
                    base.wells,
                    base.rank_map,
                    base.start_times_s,
                    base.resource_ids,
                    no_unresolved_vague=(idx % 2 == 0),
                    rules_compliant=(idx % 2 != 0),
                )
            )
        elif mode == 6:
            # Cycle / rank inversion (`3 -> 0`)
            cyc_edges = (*base.edges, DependencyEdge(src=3, dst=0, hazard="TEMPORAL", resource="cycle"))
            vectors.append(
                ProtocolDAG(base.protocol_id, base.nodes, cyc_edges, base.wells, base.rank_map, base.start_times_s, base.resource_ids)
            )
        elif mode == 7:
            # Missing hazard edge (`0 -> 2` dropped so `transfer A1` and `seal A1` race)
            dropped = tuple(e for e in base.edges if not (e.src == 0 and e.dst == 2))
            vectors.append(
                ProtocolDAG(base.protocol_id, base.nodes, dropped, base.wells, base.rank_map, base.start_times_s, base.resource_ids)
            )
        elif mode == 8:
            # Hygiene fault (missing tip, closed cap, unsealed thermocycle, or frozen aspirate)
            sub = (idx // 10) % 4
            mut_nodes = list(base.nodes)
            if sub == 0:
                mut_nodes[0] = ProtocolStepNode(**{**mut_nodes[0].__dict__, "tip_mounted": False})
            elif sub == 1:
                mut_nodes[0] = ProtocolStepNode(**{**mut_nodes[0].__dict__, "cap_open": False})
            elif sub == 2:
                mut_nodes[3] = ProtocolStepNode(**{**mut_nodes[3].__dict__, "container_sealed": False, "cap_open": True})
            else:
                mut_nodes[1] = ProtocolStepNode(**{**mut_nodes[1].__dict__, "reagent_thawed": False})
            vectors.append(
                ProtocolDAG(base.protocol_id, tuple(mut_nodes), base.edges, base.wells, base.rank_map, base.start_times_s, base.resource_ids)
            )
        elif mode == 9:
            # Alternate between parallel shared-source underflow and max_lag_s quench deadline violation
            if (idx // 10) % 2 == 0:
                scarce_wells = (
                    WellDeclaration("res:stock", 0, (vol1 + vol2) - 5_000, 1_000_000, is_shared_source=True),
                    base.wells[1],
                    base.wells[2],
                )
                vectors.append(
                    ProtocolDAG(base.protocol_id, base.nodes, base.edges, scarce_wells, base.rank_map, base.start_times_s, base.resource_ids)
                )
            else:
                tight_edges = tuple(
                    DependencyEdge(
                        src=e.src,
                        dst=e.dst,
                        hazard=e.hazard,
                        resource=e.resource,
                        min_lag_s=e.min_lag_s,
                        max_lag_s=2 if e.src == 0 else e.max_lag_s,
                    )
                    for e in base.edges
                )
                late_starts = {**base.start_times_s, 2: base.start_times_s[0] + dur1 + 50, 3: base.start_times_s[0] + dur1 + 80}
                vectors.append(
                    ProtocolDAG(base.protocol_id, base.nodes, tight_edges, base.wells, base.rank_map, late_starts, base.resource_ids)
                )

    return vectors


def _dag_to_lean_expr(dag: ProtocolDAG) -> str:
    res_map = dag.resource_ids
    op_names = {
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

    def _b(val: bool) -> str:
        return "true" if val else "false"

    def _int_lit(val: int) -> str:
        return f"({val} : Int)" if val < 0 else f"{val}"

    nodes_lean: list[str] = []
    for n in dag.nodes:
        op_lit = op_names[STEP_OP_CODES[n.op]]
        rs = ", ".join(str(res_map[r]) for r in n.reads if r in res_map)
        ws = ", ".join(str(res_map[w]) for w in n.writes if w in res_map)
        ds = ", ".join(
            f"{{ wellId := {d.well_id}, deltaVolNl := {_int_lit(d.delta_vol_nl)} }}"
            for d in n.well_deltas
        )
        nodes_lean.append(
            f"{{ stepId := {n.step_id}, op := {op_lit}, reads := [{rs}], writes := [{ws}], "
            f"wellDeltas := [{ds}], deltaVolNl := {_int_lit(n.volume_nl)}, durationS := {n.duration_s}, "
            f"needsTip := {_b(n.needs_tip)}, needsOpenCap := {_b(n.needs_open_cap)}, "
            f"needsSealed := {_b(n.needs_sealed)}, tipMounted := {_b(n.tip_mounted)}, "
            f"capOpen := {_b(n.cap_open)}, containerSealed := {_b(n.container_sealed)}, "
            f"reagentThawed := {_b(n.reagent_thawed)} }}"
        )

    edges_lean = ", ".join(
        f"{{ src := {e.src}, dst := {e.dst}, minLagS := {e.min_lag_s}, "
        f"maxLagSOpt := {'none' if e.max_lag_s is None else f'some {e.max_lag_s}'} }}"
        for e in dag.edges
    )
    wells_lean = ", ".join(
        f"{{ wellId := {w.well_id}, initVolNl := {_int_lit(w.init_vol_nl)}, capVolNl := {_int_lit(w.cap_vol_nl)} }}"
        for w in dag.wells
    )
    shared_lean = ", ".join(str(x) for x in dag.shared_source_well_ids)
    ranks_lean = ", ".join(f"({k}, {v})" for k, v in sorted(dag.rank_map.items()))
    starts_lean = ", ".join(f"({k}, {v})" for k, v in sorted(dag.start_times_s.items()))

    return (
        f"{{ nodes := [{', '.join(nodes_lean)}], edges := [{edges_lean}], wells := [{wells_lean}], "
        f"sharedSourceWells := [{shared_lean}], rankPairs := [{ranks_lean}], startPairs := [{starts_lean}], "
        f"noUnresolvedVague := {_b(dag.no_unresolved_vague)}, rulesCompliant := {_b(dag.rules_compliant)} }}"
    )


def test_150_vector_python_to_lean_batch_tsv_and_eval_parity() -> None:
    vectors = _generate_parity_dag_vectors(total_cases=150, seed=202612)
    assert len(vectors) == 150
    py_verdicts = [verify_protocol_dag(d) for d in vectors]

    passed_count = sum(1 for v in py_verdicts if v.passed)
    failed_count = sum(1 for v in py_verdicts if not v.passed)
    assert passed_count == 60
    assert failed_count == 90

    require_live = os.environ.get("REQUIRE_LIVE_LEAN") == "1"
    has_lean = shutil.which("lean") is not None
    lake_bin = shutil.which("lake")

    if not has_lean and not require_live:
        assert verify_lean(REPO_ROOT / "lean" / "LabVerifyLean.lean", static_only=True).passed is True
        return

    # 1. Verify LabVerifyLean.lean compiles with zero sorry & zero disallowed axioms
    v_lean = verify_lean(REPO_ROOT / "lean" / "LabVerifyLean.lean")
    assert v_lean.passed is True, v_lean

    # 2. Verify 150/150 bit-exact parity via compiled `lab-verify-lean --batch-tsv`
    lean_bin = _resolve_autolab_lean_bin()
    if lean_bin is not None:
        tsv_verdicts = crosscheck_protocol_dag_lean_batch(vectors, lean_kernel_bin=lean_bin)
        assert len(tsv_verdicts) == 150
        for idx, (vp, vl) in enumerate(zip(py_verdicts, tsv_verdicts)):
            assert vp.passed == vl.passed, f"TSV vector {idx} pass mismatch: {vp} vs {vl}"
            assert vp.layer == vl.layer, f"TSV vector {idx} rule mismatch: {vp} vs {vl}"
    elif require_live:
        pytest.fail("REQUIRE_LIVE_LEAN=1 set, expected built lab-verify-lean binary")

    # 3. Verify >= 100 (`120`) direct Lean 4 `#eval` expressions against `LabVerifyLean.verifyProtocolDAG`
    if lake_bin is not None:
        # `import LabVerifyLean` needs the built module; an unbuilt `lean/` checkout is a skip, not a failure.
        if not LAB_VERIFY_LEAN_OLEAN.is_file():
            if require_live:
                pytest.fail(f"REQUIRE_LIVE_LEAN=1 set, but {LAB_VERIFY_LEAN_OLEAN} is missing; run `lake build`")
            pytest.skip(
                f"{LAB_VERIFY_LEAN_OLEAN.relative_to(REPO_ROOT)} not built; run `cd lean && lake build` "
                "for the `#eval` parity step"
            )
        eval_count = 120
        eval_lines = [
            "import LabVerifyLean",
            "open LabVerifyLean",
            "def fmtVerdict : Option RegimeViolation -> String",
            '  | none => "ALLOW"',
            '  | some v => "BLOCK:" ++ v.rule',
        ]
        for i in range(eval_count):
            expr = _dag_to_lean_expr(vectors[i])
            eval_lines.append(f"#eval fmtVerdict (verifyProtocolDAG ({expr}))")

        with tempfile.TemporaryDirectory(prefix="dag_lean_eval_") as tmp_dir:
            eval_file = Path(tmp_dir) / "DagEvalParity.lean"
            eval_file.write_text("\n".join(eval_lines) + "\n", encoding="utf-8", newline="\n")
            proc = subprocess.run(
                [lake_bin, "env", "lean", str(eval_file)],
                cwd=str(REPO_ROOT / "lean"),
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            assert proc.returncode == 0, f"Lean #eval parity script failed:\n{proc.stderr}\n{proc.stdout}"
            raw_eval_out = [
                ln.strip().strip('"')
                for ln in proc.stdout.splitlines()
                if ln.strip()
            ]
            assert len(raw_eval_out) == eval_count
            for i in range(eval_count):
                expected = "ALLOW" if py_verdicts[i].passed else f"BLOCK:{py_verdicts[i].layer}"
                assert raw_eval_out[i] == expected, f"#eval vector {i}: got {raw_eval_out[i]!r}, expected {expected!r}"


def test_fail_closed_unknown_op_missing_volume_and_vague_terms() -> None:
    from lab_verify.llm_dag_compiler import HybridGrammarLLMBackend
    from lab_verify.protocol_dag import _canonical_op_name, detect_vague_quantity

    # Unknown op must never silently coerce to "incubate"
    assert _canonical_op_name("nonexistent_robot_op") == "nonexistent_robot_op"
    assert _canonical_op_name("spin") == "centrifuge"

    # Expanded vague terms aligned with auto-lab catalog/fuzzy_lexicon_v1.json
    for phrase in (
        "Add a scoop of NaCl",
        "Add a spatula tip of catalyst",
        "Add a dab of oil",
        "Add a minimal amount of DMSO",
        "Add enough to submerge the slice",
        "Add reagent as required",
        "Add some thf to flask A1",
    ):
        assert detect_vague_quantity(phrase) is not None, f"Missed vague phrase: {phrase}"

    # Missing volume on transfer/dispense/aspirate must fail closed instead of fabricating 100/50 uL
    backend = HybridGrammarLLMBackend()
    steps = backend._parse_atomic_clause("Transfer buffer to A1", branch_id="main", default_well="plate:A1")
    assert len(steps) == 1
    assert steps[0]["volume_nl"] == 0
    assert steps[0]["vague_quantity"] == "missing_volume"

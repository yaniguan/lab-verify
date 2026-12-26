"""Tests for `EpistemicBoundary.lean` proofs and `lab_verify.formalization_audit`."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest
from lab_verify.formalization_audit import (
    BOOL_HIGH_ILLUSION_ORACLE,
    BOOL_INTERNAL_STATE_BIT,
    BOOL_MECHANICAL_CERT_BIT,
    EMPIRICAL_WETLAB_ONLY,
    LEAN_DEDUCTIVE,
    TACIT_ASSUMPTION_DEPENDENT,
    THM_GENUINE_DEDUCTIVE,
    THM_NONVACUITY_OR_COUNTEREXAMPLE,
    THM_SHALLOW_BOOL_PROJECTION,
    TOT_UNGUARDED_DIV_ZERO,
    TOT_UNGUARDED_NAT_SUB,
    audit_lean_path,
    audit_lean_source,
    audit_protocol_claims,
    classify_protocol_claim,
)
from lab_verify.formalization_audit import (
    main as audit_cli_main,
)
from lab_verify.lean_gate import verify_lean

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_EPISTEMIC_DIR = REPO_ROOT / "lean_epistemic"
EPISTEMIC_LEAN_FILE = LEAN_EPISTEMIC_DIR / "EpistemicBoundary.lean"


def _ensure_elan_on_path() -> tuple[str | None, str | None]:
    """Locate `lean` and `lake`, adding `~/.elan/bin` to PATH if present."""
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        cur_path = os.environ.get("PATH", "")
        if str(elan_bin) not in cur_path.split(os.pathsep):
            os.environ["PATH"] = f"{elan_bin}{os.pathsep}{cur_path}"
    return shutil.which("lean"), shutil.which("lake")


def test_epistemic_boundary_lean_static_and_kernel_verification(tmp_path: Path) -> None:
    """Verify `EpistemicBoundary.lean` passes static checks, axiom audit, and isolated `lake build`."""
    assert EPISTEMIC_LEAN_FILE.is_file()
    assert (LEAN_EPISTEMIC_DIR / "lakefile.toml").is_file()
    assert (LEAN_EPISTEMIC_DIR / "lean-toolchain").read_text(encoding="utf-8").strip() == (
        "leanprover/lean4:v4.36.0"
    )

    required_decls = [
        "EpistemicBoundary.nat_floor_solute_loss_counterexample",
        "EpistemicBoundary.exact_transfer_conserves_volume_and_solute",
        "EpistemicBoundary.nonvacuous_exact_dilution_witness",
        "EpistemicBoundary.boolean_surrogate_unsound_under_hallucinated_flag",
        "EpistemicBoundary.unformalizable_bio_claim_cannot_be_deductively_certified",
        "EpistemicBoundary.nonvacuous_three_way_epistemic_partition_witness",
    ]

    static_verdict = verify_lean(EPISTEMIC_LEAN_FILE, static_only=True)
    assert static_verdict.passed, static_verdict.diagnostics

    lean_bin, lake_bin = _ensure_elan_on_path()
    require_live = os.environ.get("REQUIRE_LIVE_LEAN", "").strip() == "1"
    if lean_bin is None or lake_bin is None:
        if require_live:
            pytest.fail("REQUIRE_LIVE_LEAN=1 set, but lean/lake binaries were not found on PATH")
        pytest.skip("Lean 4 toolchain not installed locally; static verification passed")

    has_checker = shutil.which("leanchecker") is not None
    live_verdict = verify_lean(
        EPISTEMIC_LEAN_FILE,
        expected_decls=required_decls,
        run_leanchecker=has_checker,
        timeout_s=120.0,
    )
    assert live_verdict.passed, f"{live_verdict.reason}: {live_verdict.diagnostics}"

    # Run `lake build` inside an isolated tmp_path copy so working tree stays 100% clean for CI
    isolated_proj = tmp_path / "lean_epistemic"
    shutil.copytree(LEAN_EPISTEMIC_DIR, isolated_proj)
    proc = subprocess.run(
        [lake_bin, "build"],
        cwd=str(isolated_proj),
        capture_output=True,
        text=True,
        timeout=120.0,
        check=False,
    )
    assert proc.returncode == 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}"
    assert "warning:" not in (proc.stdout + proc.stderr).lower()
    assert not (LEAN_EPISTEMIC_DIR / ".lake").exists()


def test_audit_epistemic_boundary_distinguishes_legacy_from_repaired() -> None:
    """`formalization_audit` flags `legacy*` totalizations while certifying `exactTransferStep` safe."""
    report = audit_lean_path(EPISTEMIC_LEAN_FILE)
    summary = report["summary"]
    assert summary["file_count"] == 1
    assert summary["theorem_count"] >= 12
    assert summary["genuine_deductive_count"] >= 6
    assert summary["witness_or_counterexample_thm_count"] >= 5
    assert "nonvacuous_exact_dilution_witness" in summary["explicit_nonvacuity_theorems"]
    assert (
        "nonvacuous_three_way_epistemic_partition_witness"
        in summary["explicit_nonvacuity_theorems"]
    )

    file_rep = report["files"][0]
    tot_by_decl: dict[str, list[dict[str, object]]] = {}
    for item in file_rep["totalization_findings"]:
        tot_by_decl.setdefault(str(item["enclosing_decl"]), []).append(item)

    assert any(f["is_unguarded_risk"] for f in tot_by_decl["legacyMovedSolute"])
    assert any(f["is_unguarded_risk"] for f in tot_by_decl["legacyTakeFromWell"])
    assert "exactTransferStep" in tot_by_decl
    assert all(not f["is_unguarded_risk"] for f in tot_by_decl["exactTransferStep"])


def test_audit_detects_shallow_boolean_wrappers_and_unguarded_totalization() -> None:
    """Synthetic Lean module with boolean illusions, unguarded `/` & `-`, and zero non-vacuity witnesses."""
    synthetic_lean = """
    namespace IllusionDemo

    structure BioPacket where
      isSterile : Bool
      cellViable : Bool
      hmacAuthentic : Bool
      sealed : Bool

    def badDilute (sol v vol : Nat) : Nat :=
      (sol * v) / vol - 5

    def checkBio (p : BioPacket) : Option String :=
      if p.isSterile && p.cellViable && p.hmacAuthentic && p.sealed then none
      else some "denied"

    theorem unsterile_denied (p : BioPacket) (h : p.isSterile = false) :
        checkBio p ≠ none := by
      simp [checkBio, h]

    end IllusionDemo
    """
    rep = audit_lean_source(synthetic_lean, file_label="IllusionDemo.lean")
    assert rep.theorem_count == 1
    assert rep.shallow_boolean_projection_count == 1
    assert rep.theorems[0].classification == THM_SHALLOW_BOOL_PROJECTION

    tiers = {b.field_name: b.tier for b in rep.boolean_fields}
    assert tiers["isSterile"] == BOOL_HIGH_ILLUSION_ORACLE
    assert tiers["cellViable"] == BOOL_HIGH_ILLUSION_ORACLE
    assert tiers["hmacAuthentic"] == BOOL_MECHANICAL_CERT_BIT
    assert tiers["sealed"] == BOOL_INTERNAL_STATE_BIT

    tot_cats = {t.category for t in rep.totalization_findings}
    assert TOT_UNGUARDED_DIV_ZERO in tot_cats
    assert TOT_UNGUARDED_NAT_SUB in tot_cats
    assert rep.unguarded_totalization_risk_count == 2
    assert rep.non_vacuity.gates_missing_positive_witness == ["checkBio"]
    assert rep.non_vacuity.witness_coverage_ratio == 0.0


def test_audit_recognizes_genuine_inductive_and_nonvacuous_theorems() -> None:
    """Inductive list sum invariant + explicit `nonvacuous_*` witness are classified accurately."""
    genuine_lean = """
    namespace GenuineDemo

    def totalVol : List Nat → Nat
      | [] => 0
      | x :: xs => x + totalVol xs

    theorem totalVol_append (xs ys : List Nat) :
        totalVol (xs ++ ys) = totalVol xs + totalVol ys := by
      induction xs with
      | nil => simp [totalVol]
      | cons x rest ih =>
        simp [totalVol, ih]
        omega

    theorem nonvacuous_totalVol_witness :
        ∃ xs : List Nat, 0 < totalVol xs :=
      ⟨[10, 20], by decide⟩

    end GenuineDemo
    """
    rep = audit_lean_source(genuine_lean, file_label="GenuineDemo.lean")
    by_name = {t.name: t.classification for t in rep.theorems}
    assert by_name["totalVol_append"] == THM_GENUINE_DEDUCTIVE
    assert by_name["nonvacuous_totalVol_witness"] == THM_NONVACUITY_OR_COUNTEREXAMPLE
    assert rep.unguarded_totalization_risk_count == 0


def test_audit_lab_verify_main_lean_zero_unguarded_totalizations() -> None:
    """Existing `lean/LabVerifyLean.lean` has zero unguarded totalization risks and 100% gate `#guard` coverage."""
    lv_lean = REPO_ROOT / "lean" / "LabVerifyLean.lean"
    rep = audit_lean_path(lv_lean)
    assert rep["summary"]["unguarded_totalization_risk_count"] == 0
    assert rep["summary"]["total_guards"] >= 20
    assert rep["files"][0]["non_vacuity"]["witness_coverage_ratio"] == 1.0


def test_three_way_protocol_claim_epistemic_partition() -> None:
    """Protocol claims route cleanly into `LEAN_DEDUCTIVE`, `TACIT_ASSUMPTION_DEPENDENT`, and `EMPIRICAL_WETLAB_ONLY`."""
    c_ded = classify_protocol_claim(
        "Protocol DAG topological acyclicity and Bernstein RAW/WAR/WAW hazard commutativity."
    )
    assert c_ded.epistemic_stratum == LEAN_DEDUCTIVE
    assert c_ded.formalizable_in_lean is True
    assert c_ded.required_empirical_oracle is None

    c_tacit = classify_protocol_claim(
        "Serial dilution concentration monotonicity across plate rows after 3 mix strokes."
    )
    assert c_tacit.epistemic_stratum == TACIT_ASSUMPTION_DEPENDENT
    assert len(c_tacit.tacit_assumptions) >= 2

    c_bio = classify_protocol_claim(
        "HEK293 cell viability >= 90% and absence of capillary meniscus pinning at Bo < 5 in 1536-well plates."
    )
    assert c_bio.epistemic_stratum == EMPIRICAL_WETLAB_ONLY
    assert c_bio.formalizable_in_lean is False
    assert c_bio.required_empirical_oracle is not None

    batch = audit_protocol_claims(
        [c_ded.claim_text, c_tacit.claim_text, c_bio.claim_text]
    )
    assert batch["stratum_counts"] == {
        LEAN_DEDUCTIVE: 1,
        TACIT_ASSUMPTION_DEPENDENT: 1,
        EMPIRICAL_WETLAB_ONLY: 1,
    }


def test_cli_json_and_strict_totalization_exit_codes(
    capsys: pytest.CaptureFixture[str],
) -> None:
    """CLI `python -m lab_verify.formalization_audit` emits valid JSON and honors `--fail-on-unguarded-totalization`."""
    rc_ok = audit_cli_main(
        [
            "--lean-path",
            str(REPO_ROOT / "lean" / "LabVerifyLean.lean"),
            "--demo-claims",
            "--json",
            "--fail-on-unguarded-totalization",
        ]
    )
    assert rc_ok == 0
    out = json.loads(capsys.readouterr().out)
    assert out["schema_version"] == "lab-verify-formalization-audit/v1"
    assert out["protocol_claim_partition"]["total_claims"] >= 7

    # EpistemicBoundary.lean intentionally includes the `legacyTakeFromWell` counterexample
    rc_legacy = audit_cli_main(
        [
            "--lean-path",
            str(EPISTEMIC_LEAN_FILE),
            "--fail-on-unguarded-totalization",
        ]
    )
    assert rc_legacy == 1
    _ = capsys.readouterr()


def test_print_axioms_parser_joins_wrapped_axiom_lists() -> None:
    """Long `#print axioms` lists wrap across lines in newer Lean releases; each must still count."""
    from lab_verify.lean_gate import _audit_print_axioms_output

    output = (
        "'M.short' depends on axioms: [propext]\n"
        "'M.wrapped' depends on axioms: [propext,\n"
        " Classical.choice,\n"
        " Quot.sound]\n"
        "'M.pure' does not depend on any axioms\n"
        "'M.bad' depends on axioms: [propext,\n"
        " sorryAx]\n"
    )
    violations, reported = _audit_print_axioms_output(output, ["M.short", "M.wrapped", "M.pure", "M.bad"])
    assert reported == {"M.short", "M.wrapped", "M.pure", "M.bad"}
    assert len(violations) == 1
    assert "M.bad" in violations[0] and "sorryAx" in violations[0]

    truncated, reported_trunc = _audit_print_axioms_output("'M.cut' depends on axioms: [propext,\n", ["M.cut"])
    assert "M.cut" not in reported_trunc
    assert any("missing `#print axioms`" in v for v in truncated)

"""Audit Lean 4.36.0 formalizations in `lab-verify` for axioms, totalization safety, and `#guard` coverage."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import sys
import types

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

# Register package namespace without pulling optional `sqlglot` when running standalone
if "lab_verify" not in sys.modules:
    _pkg = types.ModuleType("lab_verify")
    _pkg.__path__ = [str(SRC_DIR / "lab_verify")]  # type: ignore[attr-defined]
    sys.modules["lab_verify"] = _pkg

from lab_verify.formalization_audit import audit_lean_path  # noqa: E402
from lab_verify.lean_gate import ALLOWED_LEAN_AXIOMS, verify_lean  # noqa: E402


def _ensure_elan_on_path() -> tuple[str | None, str | None]:
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        cur = os.environ.get("PATH", "")
        if str(elan_bin) not in cur.split(os.pathsep):
            os.environ["PATH"] = f"{elan_bin}{os.pathsep}{cur}"
    return shutil.which("lean"), shutil.which("lake")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify zero sorry, zero custom axioms, and 100% gate witness coverage on LabVerifyLean."
    )
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Run static token/audit checks without invoking the live Lean 4 kernel.",
    )
    args = parser.parse_args(argv)

    lean_bin, _ = _ensure_elan_on_path()
    live_mode = (not args.static_only) and (lean_bin is not None)

    targets = [
        (
            REPO_ROOT / "lean" / "LabVerifyLean.lean",
            True,
            [
                "LabVerifyLean.verifyProtocolDAG_ok_iff",
                "LabVerifyLean.alphaCut_antitone",
                "LabVerifyLean.fuzzy_dag_missing_sensor_blocked",
                "LabVerifyLean.fuzzy_dag_necessarily_safe_sound",
                "LabVerifyLean.fuzzy_dag_narrowing_sound",
            ],
        ),
        (
            REPO_ROOT / "lean_epistemic" / "EpistemicBoundary.lean",
            False,
            [
                "EpistemicBoundary.exact_transfer_conserves_volume_and_solute",
                "EpistemicBoundary.nonvacuous_three_way_epistemic_partition_witness",
            ],
        ),
    ]

    for lean_file, enforce_zero_totalization, expected_decls in targets:
        if not lean_file.is_file():
            print(f"ERROR: missing Lean file {lean_file}", file=sys.stderr)
            return 1

        verdict = verify_lean(
            lean_file,
            expected_decls=expected_decls,
            static_only=not live_mode,
            timeout_s=120.0,
        )
        if not verdict.passed:
            print(
                f"ERROR: {lean_file.name} failed verification ({verdict.reason}): {verdict.diagnostics}",
                file=sys.stderr,
            )
            return 1

        report = audit_lean_path(lean_file)
        file_rep = report["files"][0]
        cov = float(file_rep["non_vacuity"]["witness_coverage_ratio"])
        unguarded = int(report["summary"]["unguarded_totalization_risk_count"])

        if enforce_zero_totalization and unguarded != 0:
            print(
                f"ERROR: {lean_file.name} has {unguarded} unguarded totalization risk(s)",
                file=sys.stderr,
            )
            return 1
        if enforce_zero_totalization and cov < 1.0:
            missing = file_rep["non_vacuity"]["gates_missing_positive_witness"]
            print(
                f"ERROR: {lean_file.name} witness_coverage_ratio={cov} < 1.0 (missing: {missing})",
                file=sys.stderr,
            )
            return 1

        mode_str = "live Lean 4 kernel + #print axioms" if live_mode else "static-only"
        print(
            f"OK: {lean_file.name} verified ({mode_str}; allowed_axioms={sorted(ALLOWED_LEAN_AXIOMS)}; "
            f"theorems={file_rep['theorem_count']}; guards={file_rep['non_vacuity']['guard_count']}; "
            f"witness_coverage_ratio={cov:.2f})"
        )

    return 0


if __name__ == "__main__":
    raise SystemExit(main())

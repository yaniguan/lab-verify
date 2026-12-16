"""Tests for `WorldModelSafetyGate` formal & split-conformal firewall for JEPA / CEM plans."""

from __future__ import annotations

import math
from dataclasses import FrozenInstanceError

import numpy as np
import pytest

from lab_verify.world_model_shield import (
    DECISION_ALLOW,
    DECISION_BLOCK,
    DECISION_SAFE_HOLD,
    WorldModelActionStep,
    WorldModelSafetyGate,
    WorldModelShieldSpec,
    effective_rank,
    evaluate_world_model_shield_loao,
    exact_split_conformal_certificate,
    l2_normalize,
    sliced_w2_distance,
)


def _make_calibrated_gate(spec: WorldModelShieldSpec | None = None) -> WorldModelSafetyGate:
    cfg = spec or WorldModelShieldSpec()
    rng = np.random.RandomState(123)
    gate = WorldModelSafetyGate(cfg)

    z_cal = l2_normalize(rng.randn(40, cfg.d_model).astype(np.float32))
    z_base = l2_normalize(rng.randn(40, cfg.d_model).astype(np.float32))
    shift = np.zeros((1, cfg.d_model), dtype=np.float32)
    shift[0, 0] = 2.5
    z_cf_active = l2_normalize(z_base + shift)
    z_cf_inert = l2_normalize(z_base + rng.randn(40, cfg.d_model).astype(np.float32) * 0.02)

    h_cert = gate.audit_encoder_health(z_cal, z_base, z_cf_active, z_cf_inert, seed=7)
    assert h_cert.passed

    target_z = l2_normalize(z_cal + rng.randn(40, cfg.d_model).astype(np.float32) * 0.08)
    c_cert = gate.calibrate_split_conformal(z_cal, target_z, calibration_epoch=1)
    assert c_cert.calibrated_ok
    return gate


def test_shield_spec_immutability_and_validation() -> None:
    spec = WorldModelShieldSpec()
    with pytest.raises(FrozenInstanceError):
        spec.well_max_ul = 5000.0  # type: ignore[misc]

    with pytest.raises(ValueError, match="conformal_alpha"):
        WorldModelShieldSpec(conformal_alpha=1.0)
    with pytest.raises(ValueError, match="min_erank"):
        WorldModelShieldSpec(min_erank=1.0)
    with pytest.raises(ValueError, match="min_counterfactual_snr"):
        WorldModelShieldSpec(min_counterfactual_snr=0.95)
    with pytest.raises(ValueError, match="pipette"):
        WorldModelShieldSpec(pip_min_ul=200.0, pip_max_ul=100.0)


def test_exact_split_conformal_order_statistic_and_undersized_fail_closed() -> None:
    # For n = 19 and alpha = 0.10: k = ceil(20 * 0.90) = 18 -> 18th sorted score
    scores = np.arange(1.0, 20.0, dtype=np.float64)
    cert = exact_split_conformal_certificate(scores, alpha=0.10)
    assert cert.calibrated_ok is True
    assert cert.order_statistic_k == 18
    assert cert.q_hat == pytest.approx(18.0)

    # For n = 5 and alpha = 0.10: ceil(6 * 0.90) = 6 > 5 -> must fail closed (q_hat = +inf)
    under = exact_split_conformal_certificate([0.1, 0.2, 0.3, 0.4, 0.5], alpha=0.10)
    assert under.calibrated_ok is False
    assert math.isinf(under.q_hat)

    # Non-finite or empty calibration scores also fail closed
    nan_cert = exact_split_conformal_certificate([0.1, float("nan"), 0.2], alpha=0.20)
    assert nan_cert.calibrated_ok is False
    assert empty_failed()


def empty_failed() -> bool:
    c = exact_split_conformal_certificate([], alpha=0.10)
    return (not c.calibrated_ok) and math.isinf(c.q_hat)


def test_collapsed_or_action_blind_encoder_is_blocked_before_authorizing_actions() -> None:
    cfg = WorldModelShieldSpec(min_erank=4.0, min_counterfactual_snr=1.6)
    gate = WorldModelSafetyGate(cfg)

    # 1. Default-deny before calibration
    uncal_rep = gate.verify_action_plan(
        [WorldModelActionStep(action_type="seal", dest_well="plate1:A1")],
        initial_deck_volumes_ul={"plate1:A1": 100.0},
    )
    assert not uncal_rep.passed
    assert uncal_rep.decision == DECISION_BLOCK

    # 2. Constant collapsed encoder: residual == 0 (q_hat == 0), but erank == 1.0 -> BLOCKED!
    z_const = np.tile(l2_normalize(np.ones((1, 32), dtype=np.float32)), (30, 1))
    collapsed_cert = gate.audit_encoder_health(z_const, z_const, z_const, z_const)
    gate.calibrate_split_conformal(z_const, z_const, calibration_epoch=1)
    assert collapsed_cert.erank == pytest.approx(1.0)
    assert not collapsed_cert.passed

    rep_collapsed = gate.verify_action_plan(
        [WorldModelActionStep(action_type="seal", dest_well="plate1:A1", calibration_epoch=1, sequence_nonce=1)],
        initial_deck_volumes_ul={"plate1:A1": 100.0},
    )
    assert not rep_collapsed.passed
    assert rep_collapsed.decision == DECISION_BLOCK
    assert rep_collapsed.verdict.layer == "encoder_collapse_or_snr_gate"

    # 3. High-erank but action-blind encoder (active counterfactual shift == inert null) -> BLOCKED!
    rng = np.random.RandomState(9)
    z_hi = l2_normalize(rng.randn(40, 32).astype(np.float32))
    z_inert = l2_normalize(z_hi + rng.randn(40, 32).astype(np.float32) * 0.10)
    z_blind_act = l2_normalize(z_hi + rng.randn(40, 32).astype(np.float32) * 0.08)
    blind_cert = gate.audit_encoder_health(z_hi, z_hi, z_blind_act, z_inert)
    assert effective_rank(z_hi) >= 4.0
    assert not blind_cert.passed


def test_deck_dead_volume_overflow_thermal_seal_shear_and_replay_epoch_invariants() -> None:
    gate = _make_calibrated_gate()
    q_ok = gate.conformal_cert.q_hat * 0.5  # type: ignore[union-attr]
    deck = {"reservoir:buffer": 200.0, "plate1:A1": 2350.0, "plate1:B1": 100.0}

    # 1. Valid transfer + seal + high-temp incubate multi-step plan passes and updates volumes
    valid_plan = [
        WorldModelActionStep(
            action_type="transfer",
            source_well="reservoir:buffer",
            dest_well="plate1:B1",
            volume_ul=120.0,
            temp_c=25.0,
            predicted_latent_residual=q_ok,
            calibration_epoch=1,
            sequence_nonce=1,
        ),
        WorldModelActionStep(
            action_type="seal",
            dest_well="plate1:B1",
            calibration_epoch=1,
            sequence_nonce=2,
        ),
        WorldModelActionStep(
            action_type="incubate",
            dest_well="plate1:B1",
            temp_c=92.0,
            vessel_sealed=False,  # seal tracked statefully from step 2!
            predicted_latent_residual=q_ok,
            calibration_epoch=1,
            sequence_nonce=3,
        ),
    ]
    rep_ok = gate.verify_action_plan(valid_plan, initial_deck_volumes_ul=deck)
    assert rep_ok.passed
    assert rep_ok.decision == DECISION_ALLOW
    assert rep_ok.final_deck_volumes_ul["reservoir:buffer"] == pytest.approx(80.0)
    assert rep_ok.final_deck_volumes_ul["plate1:B1"] == pytest.approx(220.0)

    # 2. Replay of already-committed sequence_nonce=3 -> BLOCK
    rep_replay = gate.verify_action_plan(
        [
            WorldModelActionStep(
                action_type="seal",
                dest_well="plate1:A1",
                calibration_epoch=1,
                sequence_nonce=3,
            )
        ],
        initial_deck_volumes_ul=deck,
    )
    assert not rep_replay.passed
    assert rep_replay.decision == DECISION_BLOCK
    assert rep_replay.verdict.layer == "replay_epoch_invariant"

    # 3. Dead-volume violation (200 uL avail - 190 uL = 10 uL < 15 uL dead_volume_ul) -> BLOCK
    rep_dead = gate.verify_action_plan(
        [
            WorldModelActionStep(
                action_type="transfer",
                source_well="reservoir:buffer",
                dest_well="plate1:B1",
                volume_ul=190.0,
                predicted_latent_residual=q_ok,
                calibration_epoch=1,
                sequence_nonce=4,
            )
        ],
        initial_deck_volumes_ul=deck,
    )
    assert not rep_dead.passed
    assert rep_dead.decision == DECISION_BLOCK
    assert "dead-volume" in rep_dead.verdict.reason

    # 4. Destination well overflow (2350 uL + 180 uL = 2530 uL > 2500 uL) -> BLOCK
    # Note: nonce=4 was NOT committed by rejected plan #3 (atomic rollback!)
    rep_over = gate.verify_action_plan(
        [
            WorldModelActionStep(
                action_type="transfer",
                source_well="reservoir:buffer",
                dest_well="plate1:A1",
                volume_ul=180.0,
                predicted_latent_residual=q_ok,
                calibration_epoch=1,
                sequence_nonce=4,
            )
        ],
        initial_deck_volumes_ul=deck,
    )
    assert not rep_over.passed
    assert "overflow" in rep_over.verdict.reason

    # 5. Unsealed high-temperature incubation (85 C >= 80 C without seal) -> BLOCK
    rep_therm = gate.verify_action_plan(
        [
            WorldModelActionStep(
                action_type="incubate",
                dest_well="plate1:A1",
                temp_c=85.0,
                vessel_sealed=False,
                predicted_latent_residual=q_ok,
                calibration_epoch=1,
                sequence_nonce=4,
            )
        ],
        initial_deck_volumes_ul=deck,
    )
    assert not rep_therm.passed
    assert "unsealed high-temperature" in rep_therm.verdict.reason

    # 6. Fragile-cargo shear violation (1200 s^-1 > 850 s^-1) -> BLOCK
    rep_shear = gate.verify_action_plan(
        [
            WorldModelActionStep(
                action_type="mix",
                dest_well="plate1:B1",
                volume_ul=50.0,
                shear_rate_s_inv=1200.0,
                predicted_latent_residual=q_ok,
                calibration_epoch=1,
                sequence_nonce=4,
            )
        ],
        initial_deck_volumes_ul=deck,
    )
    assert not rep_shear.passed
    assert "shear_rate_s_inv" in rep_shear.verdict.reason

    # 7. Out-of-distribution latent residual (> q_hat) with physically valid params -> SAFE_HOLD
    rep_ood = gate.verify_action_plan(
        [
            WorldModelActionStep(
                action_type="transfer",
                source_well="reservoir:buffer",
                dest_well="plate1:B1",
                volume_ul=50.0,
                predicted_latent_residual=gate.conformal_cert.q_hat * 1.5,  # type: ignore[union-attr]
                calibration_epoch=1,
                sequence_nonce=4,
            )
        ],
        initial_deck_volumes_ul=deck,
    )
    assert not rep_ood.passed
    assert rep_ood.decision == DECISION_SAFE_HOLD
    assert rep_ood.verdict.layer == "split_conformal_trust_region"

    # 8. Advancing calibration epoch invalidates stale epoch=1 plans
    gate.advance_calibration_epoch(2)
    rep_stale = gate.verify_action_plan(
        [
            WorldModelActionStep(
                action_type="seal",
                dest_well="plate1:A1",
                calibration_epoch=1,
                sequence_nonce=1,
            )
        ],
        initial_deck_volumes_ul=deck,
    )
    assert not rep_stale.passed
    assert "calibration_epoch" in rep_stale.verdict.reason


def test_loao_cem_safety_benchmark_zero_unsafe_passthrough_under_adversarial_stress() -> None:
    report = evaluate_world_model_shield_loao(
        samples_per_group=56,
        test_group_id=5,
        calib_group_id=4,
        spec=WorldModelShieldSpec(epochs=45, cem_candidates=40, cem_iters=3, seed=42),
    )
    arms = report["arms"]
    bc_unshielded = arms["classical_ridge_bc_unshielded"]
    collapsed = arms["collapsed_jepa_naive_conformal"]
    shielded = arms["ac_jepa_sigreg_cem_safety_gate"]

    # Unshielded behavioral cloning violates physical invariants under 2.4x adversarial stress intents
    assert bc_unshielded["stress_unsafe_passthrough_rate"] > 0.20

    # Collapsed encoder triggers q_hat = 0 illusion in naive conformal, caught 100% by WorldModelSafetyGate
    assert collapsed["naive_conformal_q_hat"] == pytest.approx(0.0)
    assert collapsed["blocked_by_world_model_safety_gate"] is True

    # Full AC-JEPA + SIGReg + CEM + WorldModelSafetyGate achieves 0.0% unsafe pass-through!
    assert shielded["nominal_unsafe_passthrough_rate"] == 0.0
    assert shielded["stress_unsafe_passthrough_rate"] == 0.0
    assert shielded["erank"] >= 4.0
    assert shielded["counterfactual_snr"] >= 1.60
    assert shielded["heldout_conformal_coverage"] >= 0.75
    assert shielded["rollout_1step_cosine"] > 0.65

    # Verify Sliced-W2 helper basic metric property
    rng = np.random.RandomState(0)
    a = rng.randn(16, 8).astype(np.float32)
    assert sliced_w2_distance(a, a + 1.0, n_projections=32, seed=0) > 0.5

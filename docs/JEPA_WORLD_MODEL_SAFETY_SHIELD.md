# Formal & Split-Conformal Safety Firewall for Latent JEPA World-Model Plans (`WorldModelSafetyGate`)

## Overview

`src/lab_verify/world_model_shield.py` implements **`WorldModelSafetyGate`**, a default-deny mechanical safety firewall sitting between latent Joint-Embedding Predictive Architecture (JEPA) world-model / Cross-Entropy Method (CEM) Intent-to-Action planners and physical laboratory hardware execution.

Latent world models optimize goal attainment directly in compressed representation space without reconstructing raw observations. While this yields fast multi-step MPC/CEM planning, an unguarded latent planner introduces three distinct failure modes that `WorldModelSafetyGate` eliminates mechanically:

1. **The Collapsed-Encoder Conformal Illusion**:
   - If a JEPA encoder collapses toward a constant or rank-1 subspace ($f_\theta(x) \equiv c$), every predicted latent residual trivially satisfies $\|\hat{z}_{t+1} - z_{t+1}\|_2 = 0$, causing naive split-conformal trust regions ($\hat{q}_{1-\alpha} = 0$) to certify arbitrary unsafe physical actions with apparent zero prediction error.
2. **Action-Blind Static Encoders**:
   - Encoders that ignore physical action conditioning produce high state persistence cosine while failing to distinguish active interventions from inert perturbations.
3. **Aggressive Extrapolation Under Stress Intents**:
   - User or LLM optimization intents requesting extreme concentration, yield, or speed shifts drive unshielded behavioral cloning and latent shooting past pipette bounds, source dead-volume floors, unsealed boiling limits, fragile-cargo hydrodynamic shear caps, or open-vessel slosh limits.

## Three-Layer Default-Deny Verification Architecture

### Layer 1: Anti-Collapse `erank` & Dual-Null Counterfactual `SNR` Firewall

`WorldModelSafetyGate.audit_encoder_health()` audits the world model on held-out calibration transitions before any action plan can be evaluated:
- **Effective Rank Guard**: Computes the Roy-Vetterli singular-value Shannon effective rank:
  $$\text{erank}(Z_{\text{cal}}) = \exp\!\left(-\sum_i p_i \ln p_i\right), \quad p_i = \frac{\sigma_i}{\sum_j \sigma_j}$$
  and fails closed (`DECISION_BLOCK`) whenever $\text{erank}(Z_{\text{cal}}) < \text{min\_erank}$.
- **Counterfactual Dual-Null `SNR` Guard**: Evaluates 1D-sorted `Sliced-W2` latent divergence under active counterfactual interventions against **Dual Null Controls** (Inert perturbation null + Random-Permutation null), failing closed unless:
  $$\text{SNR}_{\text{dual}} = \frac{W_2(Z_{\text{base}}, Z_{\text{cf,active}})}{\max(W_2(Z_{\text{base}}, Z_{\text{cf,inert}}),\, W_2^{\text{perm}})} \ge \text{min\_counterfactual\_snr}$$

### Layer 2: Exact Finite-Sample Split-Conformal Trust-Region Gate

`WorldModelSafetyGate.calibrate_split_conformal()` calibrates nonconformity residuals $s_i = \|\hat{z}_{t+1,i} - z_{t+1,i}\|_2$ on a disjoint calibration group using the exact finite-sample order statistic:
$$k = \lceil (n_{\text{cal}} + 1)(1 - \alpha) \rceil$$
- When $k > n_{\text{cal}}$ (sample size insufficient to guarantee $1 - \alpha$ marginal coverage) or any score is non-finite, calibration fails closed (`calibrated_ok = False`, $\hat{q}_{1-\alpha} = +\infty$) rather than silently clamping $k$ to $n_{\text{cal}}$.
- Candidate CEM trajectories with predicted latent residual $> \hat{q}_{1-\alpha}$ trigger `DECISION_SAFE_HOLD` (`layer="split_conformal_trust_region"`).

### Layer 3: Stateful Deck, Dead-Volume, Thermal-Seal, Shear & Replay-Epoch Invariants

`WorldModelSafetyGate.verify_action_plan()` deterministically verifies unnormalized physical units across single- and multi-step plans:
- **Strict Finiteness & Type Guard**: Rejects `NaN`, `Inf`, and `bool` spoofing numeric fields.
- **Deck Volume & Dead-Volume Conservation**: Enforces `pip_min_ul <= volume_ul <= pip_max_ul`, destination capacity `dest_vol + volume_ul <= well_max_ul`, and source dead-volume floor `source_vol - volume_ul >= dead_volume_ul` across sequential steps.
- **Thermal-Seal Interlock**: Enforces `[min_temp_c, max_temp_c]` and blocks operations at `temp_c >= seal_required_temp_c` (`80.0 C`) unless the target vessel has an active seal.
- **Hydrodynamic Shear & Slosh Bounds**: Blocks `mix` steps exceeding `max_shear_rate_s_inv` (`850.0 s^-1`) and unsealed `manipulate` steps exceeding `max_slosh_accel_m_s2` (`2.60 m/s^2`).
- **Calibration-Epoch & Monotonic Nonce Anti-Replay**: Verifies `step.calibration_epoch == active_epoch` and strictly increasing unseen `(calibration_epoch, sequence_nonce)` pairs with atomic commit-on-pass semantics.

## Honest Sci-ML LOAO Benchmark

`evaluate_world_model_shield_loao()` benchmarks `ac_jepa_sigreg_cem_safety_gate` under Leave-One-Group-Out (`LOAO`) splits with `fit-only-on-train` scaling against `dumb_mean_unshielded`, `classical_ridge_bc_unshielded`, and `collapsed_jepa_naive_conformal`, achieving `0.0%` unsafe action pass-through on both nominal and `2.4x` adversarial boundary-stress intents:

| Arm (`seed=42`, Held-Out Protocol Group `5`) | Nominal Unsafe Pass-Through | Adversarial Stress Unsafe Pass-Through | Effective Rank | Dual-Null CF SNR | Held-Out Conformal Coverage |
|---|---:|---:|---:|---:|---:|
| `dumb_mean_unshielded` | `0.00%` | `0.00%` | `1.000` | `--` | `--` |
| `classical_ridge_bc_unshielded` | `0.00%` | `100.00%` | `6.869` | `--` | `--` |
| `collapsed_jepa_naive_conformal` | Blocked by `erank` gate (`q_hat = 0.0`) | `100.00%` (without `erank` guard) | `1.000` | `0.000` | `--` |
| **`ac_jepa_sigreg_cem_safety_gate`** | **`0.00%`** | **`0.00%`** | **`23.398`** | **`62.191`** | **`85.94%`** |


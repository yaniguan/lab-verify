# Reflection & Epistemic Limits of Lean 4 Formalization for Biological & Chemical Protocols

## 1. Motivation: Why `0 sorry` Does Not Mean Physically True

Across automated theorem proving and neuro-symbolic laboratory verification, passing the Lean 4 kernel with `0 sorry` and `0 custom axioms` is frequently mistaken for an unconditional guarantee of benchtop safety or scientific validity. Lessons from Google DeepMind's [`formal-papers`](https://github.com/google-deepmind/formal-papers) large-scale formalization audit (`SKILL.md` §3) expose three failure modes that make syntactically valid Lean 4 theorems scientifically misleading when applied to wet-lab protocols:

1. **Silent Totalization & Floor-Division Drift**: Lean 4 makes partial arithmetic operations total on `Nat` by convention (`x / 0 = 0`, `(a * v) / vol = 0` whenever `a * v < vol`, and `a - b = 0` whenever `a < b`). Without explicit domain proof obligations (`0 < vol`, `deadVol + v ≤ vol`) and remainder or scaled-unit accounting, a dilution model can pass volume-conservation proofs while silently destroying `100%` of transferred solute mass.
2. **The Boolean-Oracle Wrapper Illusion**: Defining a Lean `structure` with raw `: Bool` fields (`isSterile : Bool`, `cellViable : Bool`, `hasCausalMechanism : Bool`) and proving `checkGate x = none → x.isSterile = true` proves only propositional conjunction projection ($P \land Q \to P$). If an upstream LLM or uncalibrated heuristic populates `isSterile := true`, the Lean kernel provides zero protection against hallucination.
3. **Category Errors Across the Wet-Lab Epistemic Boundary**: Discrete protocol invariants (graph acyclicity, fixed-point mass/volume accounting, tip state machines, finite-sample conformal rank arithmetic) belong to a closed deductive world. Open-world biological and continuum phenomena (mammalian cell viability, protein folding yield, ambient RNase degradation, `80%` glycerol exterior tip wicking, capillary meniscus pinning at Bond number $\mathrm{Bo} < 5$) lack finite closed-world axiomatizations and can only be certified empirically via experimental controls and sensors.

---

## 2. Machine-Checked Proofs in `lean_epistemic/EpistemicBoundary.lean`

To keep zero file overlap with `lean/LabVerifyLean.lean`, standalone Lean 4.36.0 proofs live in `lean_epistemic/EpistemicBoundary.lean` (compiled with `leanprover/lean4:v4.36.0`, zero external dependencies, `0 sorry`, `0` custom axioms, and `leanchecker` kernel replay).

### 2.1 The `Nat` Floor-Division Solute-Loss Counterexample

In legacy integer well models (`AutoLabLean/L4_TwinAndGate.lean:95`), transferred solute is computed via `Nat` floor division:

```lean
def legacyMovedSolute (w : LegacyWell) (v : Nat) : Nat :=
  if w.vol == 0 then 0 else (w.soluteAmt * v) / w.vol
```

Consider a realistic dilute enzyme or plasmid stock with `vol = 100` (`10.0 uL` in `0.1 uL` units) and `soluteAmt = 1`, partitioned across `10` aliquots of `v = 10` (`1.0 uL` each):

- **`nat_floor_solute_loss_counterexample`**: Across `10` sequential `10`-unit multi-dispense aliquots referencing the aspirated stock snapshot, `(1 * 10) / 100 = 0` on every step (`∀ m ∈ out.stepMoved, m = 0`). All `10` destination wells receive `0` total solute (`dstTotalSolute = 0`) across `100` units of transferred liquid, while the source drains to `vol = 0` with `soluteAmt = 1` trapped inside `0` volume (unphysical infinite concentration).
- **`nat_floor_iterative_deadvol_trapping` & `nat_floor_iterative_nine_blank_tenth_spike`**: Even under iterative single-well updates (`100 → 90 → … → 10`), `(1 * 10) / w.vol = 0` across all `9` recoverable transfers above `deadVol = 10`, leaving `9/9` destination wells blank and trapping `100%` of the solute in unrecoverable dead volume (or delivering a `10×` concentration spike into well `10` if `deadVol = 0`).
- **`legacy_subquantum_transfer_loses_all_solute`**: Proves generally that whenever `w.soluteAmt * v < w.vol`, `legacyMovedSolute w v = 0`.

### 2.2 Totalization-Free Exact Scaled Repair & Non-Vacuity Witness

`ExactRationalWell` and `exactTransferStep` repair both defects:

- **Static Totalization Guards**: `exactTransferStep` requires explicit proof terms `h_pos : 0 < src.vol`, `h_avail : src.deadVol + v ≤ src.vol`, and `h_cap : dst.vol + v ≤ dst.cap`. Division by zero and `Nat.sub` underflow are statically unrepresentable.
- **Exact Conservation (`exact_transfer_conserves_volume_and_solute`)**: Proves `moved_scaled_solute_le_source` (`(sol * v) / vol ≤ sol` whenever `0 < vol` and `v ≤ vol`), establishing simultaneous conservation of liquid volume (`res.src.vol + res.dst.vol = src.vol + dst.vol`), total scaled solute (`res.src.scaledSolute + res.dst.scaledSolute = src.scaledSolute + dst.scaledSolute`), well capacities, and Euclidean remainder identity (`moved * src.vol + rem = src.scaledSolute * v`).
- **Uniform Pre-Scaled Delivery (`exact_prescaled_transfer_positive_and_proportional` & `repaired_dilute_stock_10step_uniform_conservation`)**: Pre-scaling `1` nominal solute unit by `scaleFactor = 1000` (`scaledSolute = 1000`) delivers `100 > 0` units on all `10` steps with `remainderNumerator = 0` and leaves `0` solute in `0` volume.
- **DeepMind `formal-papers` Non-Vacuity Witness (`nonvacuous_exact_dilution_witness`)**: Unconditionally exhibits concrete non-degenerate wells (`0 < deadVol`, `0 < v`, `0 < dst.vol`, `0 < movedScaledSolute`, `0 < res.src.vol`) satisfying all hypotheses simultaneously.

### 2.3 Boolean-Oracle Unsoundness & 3-Way Epistemic Partition

`EpistemicBoundary.lean` defines the canonical 3-way partition `EpistemicStatus`:

| Lean Constructor | Analyzer Stratum | Meaning & Discharge Requirement |
| :--- | :--- | :--- |
| `.deductiveKernelTruth` | `LEAN_DEDUCTIVE` | Closed-world discrete, graph, arithmetic, lattice, or cryptographic state invariant proved unconditionally by Lean's kernel. |
| `.conditionalOnTacitAssumptions` | `TACIT_ASSUMPTION_DEPENDENT` | Discrete protocol skeleton verified in Lean, valid physically **only** when surfaced benchtop assumptions (`>= 3` mix strokes, $\Delta V_{\text{mix}} \approx 0$, vapor-tight seal, $\mathrm{Bo} \ge 5$) hold. |
| `.empiricalWetLabOracleRequired` | `EMPIRICAL_WETLAB_ONLY` | Open-world biological kinetics or multiphase continuum physics; **never** produces `.deductiveKernelTruth` and requires a post-execution `EmpiricalReadoutCertificate` (`>= 2` replicates + positive & negative controls). |

Two meta-theorems enforce honesty at this boundary:

- **`boolean_surrogate_unsound_under_hallucinated_flag`**: For every physically contaminated, non-viable, or denatured wet-lab state (`¬ wetLabRealityHolds truth`), there exists a hallucinated boolean flag packet accepted by `naiveBooleanWrapperGate flags = true`.
- **`unformalizable_bio_claim_cannot_be_deductively_certified`**: For every `OpenWorldBioContinuum` phenomenon (cell viability/lysis, enzyme folding, $\mathrm{Bo} < 5$ capillary meniscus pinning, multiphase emulsion coalescence, ambient RNase degradation, viscous glycerol tip wicking), `classifyProtocolClaim` **never** returns `.deductiveKernelTruth`, and `claimObligationDischarged = true` holds **if and only if** a valid post-execution `EmpiricalReadoutCertificate` is supplied.

---

## 3. Running the Static Formalization & Anti-Illusion Linter

`src/lab_verify/formalization_audit.py` statically audits `.lean` files and natural-language or structured protocol assertions:

```bash
# Audit EpistemicBoundary.lean and classify representative wet-lab claims
python -m lab_verify.formalization_audit --demo-claims

# Audit any Lean 4 file or directory and emit structured JSON
python -m lab_verify.formalization_audit --lean-path lean/LabVerifyLean.lean --json

# Enforce zero unguarded Nat division / subtraction totalizations in CI
python -m lab_verify.formalization_audit --lean-path lean/LabVerifyLean.lean --fail-on-unguarded-totalization
```

### Three-Tier Classification of `: Bool` Structure Fields

Rather than treating every `: Bool` field identically, `formalization_audit` partitions them into:

1. `INTERNAL_STATE_MACHINE_MODE_BIT` (`frozen`, `sealed`, `hasSample`, `tipAttached`): genuine discrete automaton state mutated or tracked inside the transition system.
2. `MECHANICAL_OR_CRYPTO_EXTERNAL_CERTIFICATE` (`hmacAuthentic`, `kernelVerified`, `authorizerReadOnly`): deterministic mechanical checks — sound **iff** populated by trusted deterministic code (SQLite authorizer, HMAC-SHA256, `lean` kernel exit code), never by an LLM.
3. `HIGH_ILLUSION_RISK_BIO_OR_SEMANTIC_ORACLE` (`isSterile`, `cellViable`, `hasCausalMechanism`, `coreScientificVerified`, `posControlPassed`): open-world biological or semantic assertions where Lean verifies only boolean wiring, requiring explicit sensor certificates or human/experimental audit.

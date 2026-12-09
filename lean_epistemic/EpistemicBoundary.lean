/-!
# EpistemicBoundary: Totalization-Free Dilution Conservation, Counterexamples & 3-Way Bio Epistemic Partition

Self-contained Lean 4 (`v4.36.0`) formalization auditing and repairing two structural failure
modes in automated wet-lab protocol verification, aligned with Google DeepMind's
`formal-papers` quality standards (`SKILL.md` §3: totalization guards, zero `sorry`,
zero custom axioms, and explicit unconditional joint-hypothesis non-vacuity witnesses):

1. **The `Nat` Floor-Division Solute-Loss Counterexample (`nat_floor_solute_loss_counterexample`)**:
   - Formalizes `legacyTakeFromWell` (`movedSol := (w.soluteAmt * v) / w.vol`, exact formula
     from `AutoLabLean/L4_TwinAndGate.lean:95`).
   - Proves machine-checked counterexamples on a realistic dilute enzyme/DNA stock
     (`vol = 100`, `soluteAmt = 1`, `10` transfers of `10` volume units):
     (a) Under multi-dispense / stock-reference aliquoting (`10` sequential `10`-unit dispenses),
         `movedSol = 0` on all `10` steps, leaving destination total solute `0` while draining
         source liquid to `0` (`soluteAmt = 1` trapped in `0` volume — unphysical infinite
         concentration and `100%` delivered-solute mass loss).
     (b) Under iterative single-well `legacyTakeFromWell`, all `9` recoverable `10`-unit
         transfers above `deadVol = 10` yield `movedSol = 0` (`9/9` blank wells, `soluteAmt = 1`
         trapped in dead volume), and if `deadVol = 0`, wells `1..9` receive `0` solute while
         well `10` suffers a `10x` concentration spike.

2. **Totalization-Free Exact Scaled Solute-Conserving Repair (`ExactRationalWell`, `exactTransferStep`)**:
   - Eliminates unguarded `/` division-by-zero totalization (`/ 0 = 0`) and `Nat.sub` underflow
     (`a - b = 0` when `a < b`) via static proof obligations `h_pos : 0 < src.vol`,
     `h_avail : src.deadVol + v ≤ src.vol`, and `h_cap : dst.vol + v ≤ dst.cap`.
   - Proves `exact_transfer_conserves_volume_and_solute`, exact cross-multiplied concentration
     preservation on pre-scaled picomole/attomole stocks, `10/10` positive uniform delivery on
     the repaired dilute stock, and an unconditional joint-hypothesis non-vacuity witness
     (`nonvacuous_exact_dilution_witness`).

3. **The Boolean-Oracle Illusion & 3-Way Epistemic Partition (`EpistemicStatus`)**:
   - Proves `boolean_surrogate_unsound_under_hallucinated_flag`: wrapping unverified upstream
     LLM/heuristic boolean flags (`isSterile : Bool`, `cellViable : Bool`) into a Lean gate
     is consistent with arbitrarily contaminated or dead physical samples.
   - Partitioning protocol claims into `.deductiveKernelTruth`,
     `.conditionalOnTacitAssumptions`, and `.empiricalWetLabOracleRequired`, proves
     `unformalizable_bio_claim_cannot_be_deductively_certified`: open-world biological and
     capillary/rheological continua (`cellViability`, `enzymeFolding`, `capillary Bo < 5`,
     `multiPhaseEmulsion`) never produce `.deductiveKernelTruth` and cannot be discharged
     without a post-execution measured `EmpiricalReadoutCertificate`.
-/

namespace EpistemicBoundary

/-! ## 1. `Nat` Floor-Division Solute-Loss Counterexample (`AutoLabLean/L4_TwinAndGate.lean:95`) -/

/-- Minimal well state mirroring `AutoLabLean.DeckWell` (`L4_TwinAndGate.lean:25-35`)
    in fixed-point tenths of a microliter (`0.1 uL`). -/
structure LegacyWell where
  vol       : Nat
  deadVol   : Nat
  soluteAmt : Nat
  deriving DecidableEq, Repr

/-- Exact `movedSol` formula from `AutoLabLean/L4_TwinAndGate.lean:95` & `99`:
    `let movedSol := if w.vol == 0 then 0 else (w.soluteAmt * v) / w.vol`. -/
def legacyMovedSolute (w : LegacyWell) (v : Nat) : Nat :=
  if w.vol == 0 then 0 else (w.soluteAmt * v) / w.vol

/-- Exact `takeFromWell` transition from `AutoLabLean/L4_TwinAndGate.lean:94-96`. -/
def legacyTakeFromWell (v : Nat) (w : LegacyWell) : LegacyWell :=
  let movedSol := legacyMovedSolute w v
  { w with vol := w.vol - v, soluteAmt := w.soluteAmt - movedSol }

/-- Realistic dilute enzyme/plasmid master stock: `100` volume units (`10.0 uL`)
    containing `1` discrete solute unit (e.g., `1 ng` or `1 pmol` unscaled). -/
def diluteEnzymeStock : LegacyWell :=
  { vol := 100, deadVol := 0, soluteAmt := 1 }

/-- Dilute stock with realistic `10`-unit (`1.0 uL`) unrecoverable dead volume. -/
def diluteEnzymeStockWithDeadVol : LegacyWell :=
  { vol := 100, deadVol := 10, soluteAmt := 1 }

/-- State of a multi-dispense / repeat-aliquot transfer sequence from a stock snapshot `refStock`,
    tracking current source well `curSrc`, per-step moved solute list, and total destination solute. -/
structure LegacyAliquotRun where
  refStock       : LegacyWell
  curSrc         : LegacyWell
  stepMoved      : List Nat
  dstTotalVol    : Nat
  dstTotalSolute : Nat
  deriving DecidableEq, Repr

/-- One `v`-unit aliquot dispensed using the aspirated stock snapshot `refStock`
    (`movedSol := (refStock.soluteAmt * v) / refStock.vol`), draining `v` from `curSrc`. -/
def legacyAliquotStep (v : Nat) (r : LegacyAliquotRun) : LegacyAliquotRun :=
  let moved := legacyMovedSolute r.refStock v
  { r with
    curSrc := { r.curSrc with
                vol := r.curSrc.vol - v,
                soluteAmt := r.curSrc.soluteAmt - moved },
    stepMoved := r.stepMoved ++ [moved],
    dstTotalVol := r.dstTotalVol + v,
    dstTotalSolute := r.dstTotalSolute + moved }

/-- Execute `n` sequential `v`-unit aliquots from `initStock`. -/
def runLegacyAliquots : Nat → Nat → LegacyAliquotRun → LegacyAliquotRun
  | 0, _, r => r
  | n + 1, v, r => runLegacyAliquots n v (legacyAliquotStep v r)

def initLegacyAliquotRun (stock : LegacyWell) : LegacyAliquotRun :=
  { refStock := stock, curSrc := stock, stepMoved := [], dstTotalVol := 0, dstTotalSolute := 0 }

/-- Machine-checked counterexample 1a (`nat_floor_solute_loss_counterexample`):
    Executing `10` sequential `10`-unit transfers from `diluteEnzymeStock` (`vol = 100`, `soluteAmt = 1`)
    yields `movedSol = 0` on all `10` steps, leaving destination total solute `0` across `100`
    transferred volume units while draining the source well to `vol = 0` with `soluteAmt = 1`
    trapped inside `0` liquid volume! -/
theorem nat_floor_solute_loss_counterexample :
    let out := runLegacyAliquots 10 10 (initLegacyAliquotRun diluteEnzymeStock)
    out.stepMoved.length = 10 ∧
    (∀ m ∈ out.stepMoved, m = 0) ∧
    out.dstTotalVol = 100 ∧
    out.dstTotalSolute = 0 ∧
    out.curSrc.vol = 0 ∧
    out.curSrc.soluteAmt = 1 := by
  decide

/-- Execute iterative single-channel `legacyTakeFromWell` across a list of transfer volumes,
    recording `(remainingWell, listOfMovedSolutePerStep)`. -/
def runIterativeLegacyTake (w : LegacyWell) : List Nat → LegacyWell × List Nat
  | [] => (w, [])
  | v :: vs =>
    let moved := legacyMovedSolute w v
    let wNext := legacyTakeFromWell v w
    let (wEnd, restMoved) := runIterativeLegacyTake wNext vs
    (wEnd, moved :: restMoved)

/-- Machine-checked counterexample 1b (Iterative `legacyTakeFromWell` with `deadVol = 10`):
    Across all `9` recoverable `10`-unit transfers (`90%` of the stock volume aspirated down to
    `deadVol = 10`, where `checkDeckStep` blocks further aspiration via `deadVol + v ≤ vol`),
    `legacyTakeFromWell` moves `0` solute on every single step, trapping `100%` of the solute
    in the unrecoverable dead volume! -/
theorem nat_floor_iterative_deadvol_trapping :
    let (wEnd, movedList) :=
      runIterativeLegacyTake diluteEnzymeStockWithDeadVol (List.replicate 9 10)
    movedList.length = 9 ∧
    (∀ m ∈ movedList, m = 0) ∧
    wEnd.vol = 10 ∧
    wEnd.vol = wEnd.deadVol ∧
    wEnd.soluteAmt = 1 := by
  decide

/-- Machine-checked counterexample 1c (Iterative `legacyTakeFromWell` with `deadVol = 0`):
    Across `10` iterative `10`-unit transfers (`100 -> 90 -> ... -> 0`), wells `1..9` receive
    `0` solute (`90%` blank false-negatives) while well `10` receives `1` (`10x` concentration spike). -/
theorem nat_floor_iterative_nine_blank_tenth_spike :
    let (wEnd, movedList) :=
      runIterativeLegacyTake diluteEnzymeStock (List.replicate 10 10)
    movedList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ∧
    wEnd.vol = 0 ∧
    wEnd.soluteAmt = 0 := by
  decide

/-- General algebraic root-cause theorem: whenever `0 < v` and `w.soluteAmt * v < w.vol`
    (any sub-quantum dilute transfer), `legacyMovedSolute w v = 0`, silently decoupling
    volume transport from solute transport. -/
theorem legacy_subquantum_transfer_loses_all_solute (w : LegacyWell) (v : Nat)
    (h_sub : w.soluteAmt * v < w.vol) :
    legacyMovedSolute w v = 0 := by
  unfold legacyMovedSolute
  by_cases h0 : w.vol == 0
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact Nat.div_eq_of_lt h_sub

/-! ## 2. Totalization-Free Exact Scaled Solute-Conserving Repair -/

/-- Exact fixed-point well representation measuring volume in `0.1 uL` (or `nL`) and solute
    in pre-scaled attomoles / sub-picomoles (`scaledSolute`, with explicit positive `scaleFactor`)
    so every valid protocol division is guarded by `0 < src.vol` and `src.deadVol + v ≤ src.vol`. -/
structure ExactRationalWell where
  wellId       : Nat
  vol          : Nat
  cap          : Nat
  deadVol      : Nat
  scaledSolute : Nat
  scaleFactor  : Nat
  deriving DecidableEq, Repr

/-- Result of a single totalization-free transfer step, recording updated source, updated
    destination, exact integer moved solute, and Euclidean remainder numerator (`0` when pre-scaled). -/
structure ExactTransferResult where
  src                : ExactRationalWell
  dst                : ExactRationalWell
  movedScaledSolute  : Nat
  remainderNumerator : Nat
  deriving DecidableEq, Repr

/-- Totalization-free transfer step:
    Requires `h_pos : 0 < src.vol` (ruling out `/ 0 = 0` totalization) and
    `h_avail : src.deadVol + v ≤ src.vol` (ruling out `Nat.sub` underflow on both volume and solute). -/
def exactTransferStep (src dst : ExactRationalWell) (v : Nat)
    (_h_pos : 0 < src.vol)
    (_h_avail : src.deadVol + v ≤ src.vol)
    (_h_cap : dst.vol + v ≤ dst.cap) : ExactTransferResult :=
  let moved := (src.scaledSolute * v) / src.vol
  let remNum := (src.scaledSolute * v) % src.vol
  { src := { src with
             vol := src.vol - v,
             scaledSolute := src.scaledSolute - moved }
    dst := { dst with
             vol := dst.vol + v,
             scaledSolute := dst.scaledSolute + moved }
    movedScaledSolute := moved
    remainderNumerator := remNum }

/-- Helper arithmetic lemma: whenever `0 < vol` and `v ≤ vol`, Euclidean quotient
    `(sol * v) / vol` never exceeds `sol`, guaranteeing zero `Nat.sub` underflow on `sol - moved`! -/
theorem moved_scaled_solute_le_source (sol v vol : Nat)
    (h_pos : 0 < vol) (h_v_le : v ≤ vol) :
    (sol * v) / vol ≤ sol := by
  have hmul : sol * v ≤ sol * vol := Nat.mul_le_mul_left sol h_v_le
  have hdiv : vol * ((sol * v) / vol) + (sol * v) % vol = sol * v :=
    Nat.div_add_mod (sol * v) vol
  if hle : (sol * v) / vol ≤ sol then
    exact hle
  else
    have hgt : sol + 1 ≤ (sol * v) / vol := by omega
    have h1 : vol * (sol + 1) ≤ vol * ((sol * v) / vol) := Nat.mul_le_mul_left vol hgt
    have h2 : vol * (sol + 1) = vol * sol + vol := by
      rw [Nat.mul_add, Nat.mul_one]
    have h3 : sol * vol = vol * sol := Nat.mul_comm sol vol
    omega

/-- Exact Volume, Solute, and Capacity Conservation Theorem (`exact_transfer_conserves_volume_and_solute`):
    For EVERY totalization-guarded transfer (`0 < src.vol`, `src.deadVol + v ≤ src.vol`,
    `dst.vol + v ≤ dst.cap`), total liquid volume AND total scaled solute across `(src, dst)`
    are strictly conserved with zero `Nat.sub` underflow and zero destination overflow! -/
theorem exact_transfer_conserves_volume_and_solute
    (src dst : ExactRationalWell) (v : Nat)
    (h_pos : 0 < src.vol)
    (h_avail : src.deadVol + v ≤ src.vol)
    (h_cap : dst.vol + v ≤ dst.cap)
    (h_src_fit : src.vol ≤ src.cap) :
    let res := exactTransferStep src dst v h_pos h_avail h_cap
    res.src.vol + res.dst.vol = src.vol + dst.vol ∧
    res.src.scaledSolute + res.dst.scaledSolute = src.scaledSolute + dst.scaledSolute ∧
    res.movedScaledSolute ≤ src.scaledSolute ∧
    res.src.vol ≤ res.src.cap ∧
    res.dst.vol ≤ res.dst.cap ∧
    res.movedScaledSolute * src.vol + res.remainderNumerator = src.scaledSolute * v := by
  dsimp only [exactTransferStep]
  have hv_le : v ≤ src.vol := by omega
  have hmov_le : (src.scaledSolute * v) / src.vol ≤ src.scaledSolute :=
    moved_scaled_solute_le_source src.scaledSolute v src.vol h_pos hv_le
  have hdiv : src.vol * ((src.scaledSolute * v) / src.vol) + (src.scaledSolute * v) % src.vol
              = src.scaledSolute * v :=
    Nat.div_add_mod (src.scaledSolute * v) src.vol
  have hcomm : ((src.scaledSolute * v) / src.vol) * src.vol
               = src.vol * ((src.scaledSolute * v) / src.vol) :=
    Nat.mul_comm _ src.vol
  refine ⟨by omega, by omega, hmov_le, by omega, h_cap, ?_⟩
  omega

/-- Exact Cross-Multiplied Concentration Proportionality Theorem:
    Whenever stock solute is pre-scaled so `src.vol` divides `src.scaledSolute * v`
    (`remainderNumerator = 0`), the moved solute satisfies exact rational proportionality
    `moved * src.vol = src.scaledSolute * v` AND is strictly positive whenever `0 < src.scaledSolute`
    and `0 < v` (eliminating dilute dropout completely). -/
theorem exact_prescaled_transfer_positive_and_proportional
    (src dst : ExactRationalWell) (v : Nat)
    (h_pos : 0 < src.vol)
    (h_v_pos : 0 < v)
    (h_sol_pos : 0 < src.scaledSolute)
    (h_avail : src.deadVol + v ≤ src.vol)
    (h_cap : dst.vol + v ≤ dst.cap)
    (h_div : (src.scaledSolute * v) % src.vol = 0) :
    let res := exactTransferStep src dst v h_pos h_avail h_cap
    res.remainderNumerator = 0 ∧
    res.movedScaledSolute * src.vol = src.scaledSolute * v ∧
    0 < res.movedScaledSolute := by
  dsimp only [exactTransferStep]
  have hdiv_eq : src.vol * ((src.scaledSolute * v) / src.vol) + (src.scaledSolute * v) % src.vol
                 = src.scaledSolute * v :=
    Nat.div_add_mod (src.scaledSolute * v) src.vol
  have hcomm : ((src.scaledSolute * v) / src.vol) * src.vol
               = src.vol * ((src.scaledSolute * v) / src.vol) :=
    Nat.mul_comm _ src.vol
  have hprod_pos : 0 < src.scaledSolute * v := Nat.mul_pos h_sol_pos h_v_pos
  have hmov_pos : 0 < (src.scaledSolute * v) / src.vol := by
    if hz : (src.scaledSolute * v) / src.vol = 0 then
      rw [hz, h_div] at hdiv_eq
      simp at hdiv_eq
      omega
    else
      exact Nat.pos_of_ne_zero hz
  exact ⟨h_div, by omega, hmov_pos⟩

/-- Iterative totalization-checked multi-step runner returning `none` if any guard fails
    (never silently dividing by `0` or saturating `Nat.sub`!). -/
def runCheckedExactTransfers (src : ExactRationalWell) :
    List Nat → Option (ExactRationalWell × List Nat)
  | [] => some (src, [])
  | v :: vs =>
    if h_pos : 0 < src.vol then
      if h_avail : src.deadVol + v ≤ src.vol then
        let sink : ExactRationalWell :=
          { wellId := 999, vol := 0, cap := v, deadVol := 0, scaledSolute := 0,
            scaleFactor := src.scaleFactor }
        let stepRes := exactTransferStep src sink v h_pos h_avail (Nat.le_of_eq (Nat.zero_add v))
        match runCheckedExactTransfers stepRes.src vs with
        | none => none
        | some (finalSrc, restMoved) =>
          some (finalSrc, stepRes.movedScaledSolute :: restMoved)
      else none
    else none

/-- Repaired dilute stock (`vol = 100`, `1` nominal unit represented at `1000x` sub-picomole
    scale `scaledSolute = 1000`). -/
def repairedDiluteStock : ExactRationalWell :=
  { wellId := 1, vol := 100, cap := 200, deadVol := 0, scaledSolute := 1000, scaleFactor := 1000 }

/-- Machine-checked verification that the repaired `10 x 10`-unit sequential transfer from the
    same dilute stock delivers exact uniform solute `100` (`0.1` nominal units) to ALL `10`
    destination wells (`1000` total = `100%` mass recovery) and leaves `0` solute in `0` volume! -/
theorem repaired_dilute_stock_10step_uniform_conservation :
    runCheckedExactTransfers repairedDiluteStock (List.replicate 10 10) =
      some ({ wellId := 1, vol := 0, cap := 200, deadVol := 0,
              scaledSolute := 0, scaleFactor := 1000 },
            [100, 100, 100, 100, 100, 100, 100, 100, 100, 100]) := by
  decide

/-- DeepMind `formal-papers` (`SKILL.md` §3) Unconditional Non-Vacuity Witness
    (`nonvacuous_exact_dilution_witness`):
    Proves that the joint hypotheses of `exact_transfer_conserves_volume_and_solute` and
    `exact_prescaled_transfer_positive_and_proportional` are simultaneously satisfiable on a
    strictly non-degenerate physical instance (`0 < deadVol`, `0 < v`, `0 < dst.vol`,
    `0 < src'.vol`, `0 < movedScaledSolute`, `remainderNumerator = 0`). -/
theorem nonvacuous_exact_dilution_witness :
    ∃ (src dst : ExactRationalWell) (v : Nat)
      (h_pos : 0 < src.vol)
      (h_avail : src.deadVol + v ≤ src.vol)
      (h_cap : dst.vol + v ≤ dst.cap),
      0 < src.deadVol ∧
      0 < v ∧
      0 < dst.vol ∧
      src.vol ≤ src.cap ∧
      (src.scaledSolute * v) % src.vol = 0 ∧
      let res := exactTransferStep src dst v h_pos h_avail h_cap
      0 < res.movedScaledSolute ∧
      0 < res.src.vol ∧
      res.remainderNumerator = 0 ∧
      res.src.vol + res.dst.vol = src.vol + dst.vol ∧
      res.src.scaledSolute + res.dst.scaledSolute = src.scaledSolute + dst.scaledSolute := by
  let src0 : ExactRationalWell :=
    { wellId := 1, vol := 100, cap := 300, deadVol := 10, scaledSolute := 1000, scaleFactor := 1000 }
  let dst0 : ExactRationalWell :=
    { wellId := 2, vol := 90, cap := 300, deadVol := 10, scaledSolute := 0, scaleFactor := 1000 }
  refine ⟨src0, dst0, 10, by decide, by decide, by decide, ?_⟩
  decide

/-! ## 3. The Boolean-Oracle Illusion & 3-Way Epistemic Partition -/

/-- Explicit tacit physical/experimental assumptions required to bridge discrete integer
    protocol invariants to real benchtop liquid handling. -/
inductive TacitAssumption where
  | homogeneousMixingAfterStrokes (minStrokes : Nat)
  | ambientTemperatureWindow (minC maxC : Int)
  | idealDiluteVolumeAdditivity
  | calibratedPipetteVolumetricAccuracy (tolPermille : Nat)
  | vaporTightThermalSeal
  | verifiedReagentLotIdentity
  deriving DecidableEq, Repr

/-- Canonical 3-way epistemic status of any protocol verification claim:
    1. `.deductiveKernelTruth`: Closed-world discrete/algebraic invariant decidable by Lean's kernel.
    2. `.conditionalOnTacitAssumptions`: Holds on the benchtop ONLY under surfaced physical idealizations.
    3. `.empiricalWetLabOracleRequired`: Open-world biological/continuum reality that CANNOT be proved
       a priori in Lean and requires wet-lab experimental measurement (`oracleId`). -/
inductive EpistemicStatus where
  | deductiveKernelTruth
  | conditionalOnTacitAssumptions (assumptions : List TacitAssumption)
  | empiricalWetLabOracleRequired (oracleId : Nat)
  deriving DecidableEq, Repr

/-- Shallow boolean-wrapper structure mirroring the anti-pattern where an unverified upstream
    LLM or heuristic emits `: Bool` claims (`isSterile`, `cellViable`, `enzymeActive`) and a
    Lean gate merely checks their conjunction. -/
structure BooleanSurrogateFlags where
  isSterile    : Bool
  cellViable   : Bool
  enzymeActive : Bool
  deriving DecidableEq, Repr

def naiveBooleanWrapperGate (f : BooleanSurrogateFlags) : Bool :=
  f.isSterile && f.cellViable && f.enzymeActive

/-- Ground-truth wet-lab biological state (invisible to static typechecking prior to measurement). -/
structure WetLabGroundTruth where
  cfuContaminationCount : Nat   -- 0 iff truly sterile
  viableCellPermille    : Nat   -- e.g., >= 850 (85.0%) required
  minViablePermille     : Nat
  activeEnzymeUnits     : Nat   -- > 0 iff enzyme folded and active
  deriving DecidableEq, Repr

def wetLabRealityHolds (g : WetLabGroundTruth) : Prop :=
  g.cfuContaminationCount = 0 ∧
  g.minViablePermille ≤ g.viableCellPermille ∧
  0 < g.activeEnzymeUnits

/-- Theorem 3a (`boolean_surrogate_unsound_under_hallucinated_flag`):
    Proves that wrapping unverified `: Bool` flags in a Lean conjunction provides ZERO
    soundness protection against upstream LLM/heuristic hallucination: for EVERY physically
    contaminated, dead, or denatured wet-lab sample (`¬ wetLabRealityHolds g`), there exists
    a hallucinated boolean packet accepted by `naiveBooleanWrapperGate` (`= true`)! -/
theorem boolean_surrogate_unsound_under_hallucinated_flag :
    (∃ (flags : BooleanSurrogateFlags) (truth : WetLabGroundTruth),
      naiveBooleanWrapperGate flags = true ∧ ¬ wetLabRealityHolds truth) ∧
    (∀ truth : WetLabGroundTruth, ¬ wetLabRealityHolds truth →
      ∃ flags : BooleanSurrogateFlags,
        naiveBooleanWrapperGate flags = true ∧ ¬ wetLabRealityHolds truth) := by
  let hallucinated : BooleanSurrogateFlags :=
    { isSterile := true, cellViable := true, enzymeActive := true }
  let contaminatedDeadSample : WetLabGroundTruth :=
    { cfuContaminationCount := 420, viableCellPermille := 120,
      minViablePermille := 850, activeEnzymeUnits := 0 }
  constructor
  · refine ⟨hallucinated, contaminatedDeadSample, rfl, ?_⟩
    dsimp [contaminatedDeadSample, wetLabRealityHolds]
    omega
  · intro truth hbad
    exact ⟨hallucinated, rfl, hbad⟩

/-- Open-world biological and continuum physical phenomena that lack closed-form finite
    axiomatizations in discrete protocol logic. -/
inductive OpenWorldBioContinuum where
  | cellViabilityAndLysis (cellLine : String)
  | enzymeFoldingAndCatalyticYield (enzyme : String)
  | capillaryMeniscusPinningLowBond (bondTimes100 : Nat)  -- Bo < 5 (bondTimes100 < 500)
  | multiPhaseEmulsionCoalescence
  | ambientRnaseDegradation
  | viscousGlycerolTipExteriorWicking
  deriving DecidableEq, Repr

/-- Structured protocol claim AST separating purely deductive discrete invariants,
    idealized physical transfers with tacit assumptions, and open-world bio/rheology continua. -/
inductive ProtocolClaim where
  | discreteDeductiveInvariant (ruleId : String)
  | tacitlyConditionedStep (ruleId : String) (assumptions : List TacitAssumption)
  | openWorldBioOrContinuumStep (phenomenon : OpenWorldBioContinuum) (oracleId : Nat)
  deriving DecidableEq, Repr

/-- Post-execution wet-lab measurement certificate produced by calibrated sensors + controls. -/
structure EmpiricalReadoutCertificate where
  oracleId             : Nat
  posControlPassed     : Bool
  negControlBlankClean : Bool
  replicateCount       : Nat
  readoutWithinSpec    : Bool
  deriving DecidableEq, Repr

def validEmpiricalReadout (expectedOracleId : Nat) (c : EmpiricalReadoutCertificate) : Bool :=
  decide (c.oracleId = expectedOracleId ∧ 2 ≤ c.replicateCount) &&
  c.posControlPassed &&
  c.negControlBlankClean &&
  c.readoutWithinSpec

/-- Honest epistemic status classifier:
    - Discrete algebraic/graph invariants -> `.deductiveKernelTruth`
    - Idealized physical steps with non-empty tacit assumptions -> `.conditionalOnTacitAssumptions`
    - Open-world bio/rheology steps -> `.empiricalWetLabOracleRequired oracleId` prior to
      measurement, and even after a valid `EmpiricalReadoutCertificate` is attached, transition
      at most to `.conditionalOnTacitAssumptions [.verifiedReagentLotIdentity]` (never claiming
      a priori `.deductiveKernelTruth`!). -/
def classifyProtocolClaim (claim : ProtocolClaim)
    (cert? : Option EmpiricalReadoutCertificate) : EpistemicStatus :=
  match claim with
  | .discreteDeductiveInvariant _ => .deductiveKernelTruth
  | .tacitlyConditionedStep _ [] => .deductiveKernelTruth
  | .tacitlyConditionedStep _ (a :: rest) => .conditionalOnTacitAssumptions (a :: rest)
  | .openWorldBioOrContinuumStep _ oid =>
    match cert? with
    | none => .empiricalWetLabOracleRequired oid
    | some cert =>
      if validEmpiricalReadout oid cert then
        .conditionalOnTacitAssumptions [.verifiedReagentLotIdentity]
      else
        .empiricalWetLabOracleRequired oid

/-- Predicate checking whether a protocol claim's verification obligation has been honestly
    discharged (either deductively, conditionally with surfaced assumptions, or empirically via
    a valid post-execution `EmpiricalReadoutCertificate`). -/
def claimObligationDischarged (claim : ProtocolClaim)
    (cert? : Option EmpiricalReadoutCertificate) : Bool :=
  match classifyProtocolClaim claim cert? with
  | .deductiveKernelTruth => true
  | .conditionalOnTacitAssumptions _ => true
  | .empiricalWetLabOracleRequired _ => false

/-- Theorem 3b (`unformalizable_bio_claim_cannot_be_deductively_certified`):
    Any protocol step involving open-world biological or low-Bond-number capillary/rheological
    continua (`cellViabilityAndLysis`, `enzymeFoldingAndCatalyticYield`,
    `capillaryMeniscusPinningLowBond`, `multiPhaseEmulsionCoalescence`, etc.):
    1. Can NEVER produce `.deductiveKernelTruth` (with or without certificates), AND
    2. Cannot be discharged (`claimObligationDischarged = true`) without a valid post-execution
       measured `EmpiricalReadoutCertificate` matching `oracleId` with `>= 2` replicates and
       passing positive/negative plate controls! -/
theorem unformalizable_bio_claim_cannot_be_deductively_certified
    (phen : OpenWorldBioContinuum) (oid : Nat)
    (cert? : Option EmpiricalReadoutCertificate) :
    classifyProtocolClaim (.openWorldBioOrContinuumStep phen oid) cert? ≠ .deductiveKernelTruth ∧
    (claimObligationDischarged (.openWorldBioOrContinuumStep phen oid) cert? = true ↔
      ∃ cert : EmpiricalReadoutCertificate,
        cert? = some cert ∧ validEmpiricalReadout oid cert = true) := by
  constructor
  · unfold classifyProtocolClaim
    cases cert? with
    | none => simp
    | some cert =>
      cases hval : validEmpiricalReadout oid cert <;> simp [hval]
  · unfold claimObligationDischarged classifyProtocolClaim
    cases cert? with
    | none =>
      simp
    | some cert =>
      cases hval : validEmpiricalReadout oid cert with
      | false =>
        simp [hval]
      | true =>
        simp [hval]

/-- Explicit low-Bond-number (`Bo < 5`, i.e. `bondTimes100 < 500`) capillary meniscus pinning
    corollary: flat-surface linear pendulum-slosh bounds cannot deductively certify absence of
    capillary pinning/wicking in 384/1536-well microplates without empirical readout. -/
theorem low_bond_capillary_step_requires_empirical_oracle
    (bondTimes100 oid : Nat) (_h_low_bo : bondTimes100 < 500) :
    classifyProtocolClaim
      (.openWorldBioOrContinuumStep (.capillaryMeniscusPinningLowBond bondTimes100) oid)
      none
    = .empiricalWetLabOracleRequired oid := rfl

/-- DeepMind `formal-papers` (`SKILL.md` §3) Unconditional Non-Vacuity Witness for the 3-Way
    Epistemic Partition (`nonvacuous_three_way_epistemic_partition_witness`):
    Simultaneously exhibits concrete protocol claims inhabiting all 3 `EpistemicStatus` strata
    plus a valid post-execution `EmpiricalReadoutCertificate` that discharges an open-world
    HEK293 cell-viability obligation without mislabeling it `.deductiveKernelTruth`. -/
theorem nonvacuous_three_way_epistemic_partition_witness :
    ∃ (cDeductive cTacit cBio : ProtocolClaim) (cert : EmpiricalReadoutCertificate),
      classifyProtocolClaim cDeductive none = .deductiveKernelTruth ∧
      (∃ xs, xs ≠ [] ∧ classifyProtocolClaim cTacit none = .conditionalOnTacitAssumptions xs) ∧
      (∃ oid, classifyProtocolClaim cBio none = .empiricalWetLabOracleRequired oid) ∧
      claimObligationDischarged cBio none = false ∧
      claimObligationDischarged cBio (some cert) = true ∧
      classifyProtocolClaim cBio (some cert) ≠ .deductiveKernelTruth := by
  let cDed : ProtocolClaim := .discreteDeductiveInvariant "dag_topological_acyclicity"
  let cTac : ProtocolClaim :=
    .tacitlyConditionedStep "serial_dilution_mix"
      [.homogeneousMixingAfterStrokes 3, .idealDiluteVolumeAdditivity]
  let cBio : ProtocolClaim :=
    .openWorldBioOrContinuumStep (.cellViabilityAndLysis "HEK293T") 7
  let cert7 : EmpiricalReadoutCertificate :=
    { oracleId := 7, posControlPassed := true, negControlBlankClean := true,
      replicateCount := 3, readoutWithinSpec := true }
  refine ⟨cDed, cTac, cBio, cert7, rfl, ?_, ⟨7, rfl⟩, rfl, rfl, by decide⟩
  exact ⟨[.homogeneousMixingAfterStrokes 3, .idealDiluteVolumeAdditivity], by simp, rfl⟩

end EpistemicBoundary

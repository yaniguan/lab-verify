# `FuzzyProtocolDAG`: Verifiable Fuzzy-Modal Protocol DAG Intermediate Representation

## 1. Eliminating Premature Defuzzification & Boolean Vague-Flag Illusions

Earlier `ProtocolDAGCheck` verification (`Section 4` of `lean/LabVerifyLean.lean`) modeled step durations, well volume deltas, and temporal edge lags as crisp integers accompanied by an external boolean flag `noUnresolvedVague : Bool`. When natural-language SOPs or LLM compilers translated epistemically fuzzy expressions (such as `"incubate overnight"`, `"transfer ~45 uL"`, `"immediately add quench"`, or `"incubate until protein bands appear"`) into single crisp numbers before reaching Lean 4, two verification failures occurred:

1. **Hidden Tail Underflows & Overflows (`Π(Safe) = 1, N(Safe) < 1`)**: Point estimates (e.g. `12 h` for `"overnight"`, or `45 uL` nominal aspiration) pass crisp checks while `0`-cut plausible support tails (`18 h` unsealed evaporation or parallel shared-reservoir draws with `±pipTolNl` hardware tolerances) breach `deadVolNl` or `capVolNl`.
2. **Epistemic Blindness**: A raw `: Bool` flag cannot verify whether an open-world phenomenological stopping condition (`"until bands reach optimal contrast"`) is backed by a live physical sensor on the target workcell.

`FuzzyProtocolDAG` (`Section 5` of `lean/LabVerifyLean.lean` and `src/lab_verify/fuzzy_protocol_ir.py`) replaces `noUnresolvedVague : Bool` with exact fixed-point trapezoidal fuzzy quantities, outward-rounded permille `α`-cut abstract interpretation, parallel-branch conservative causal DAG volume bounds, and an explicit modal sensor capability firewall.

---

## 2. Mathematical Model & Lean 4.36.0 Formalization

### 2.1 Fixed-Point Trapezoidal Fuzzy Numbers & Outward-Rounded `α`-Cuts

All physical quantities are represented in exact integers (`1 nL`, `1 s`, `0.1 °C`) with zero floating-point operations:

```lean
structure FuzzyVal where
  suppLo : Int
  coreLo : Int
  coreHi : Int
  suppHi : Int
  label  : String := "crisp"
```

For confidence level `alphaPermille ∈ [0, 1000]` (`0‰` = full support `[suppLo, suppHi]`, `1000‰` = canonical `1`-cut core `[coreLo, coreHi]`):

$$[\tilde{q}]_\alpha = \left[\, \text{suppLo} + \left\lfloor \frac{(\text{coreLo} - \text{suppLo})\min(\alpha, 1000)}{1000} \right\rfloor,\; \text{suppHi} - \left\lfloor \frac{(\text{suppHi} - \text{coreHi})\min(\alpha, 1000)}{1000} \right\rfloor \,\right]$$

Because non-negative numerators divided by `1000` round downward, the lower bound rounds down and the upper bound rounds up, guaranteeing conservative outer enclosure at every `α`. `LabVerifyLean.alphaCut_antitone` machine-checks antitone interval nesting:

$$0 \le \alpha_1 \le \alpha_2 \le 1000 \implies [\tilde{q}]_{\alpha_2} \subseteq [\tilde{q}]_{\alpha_1}$$

### 2.2 Parallel-Branch Conservative `α`-Cut Volume Envelopes

For any causal DAG `(nodes, edges)` and declared well `w : FuzzyWellSpec`, each step `n` induces a signed `α`-cut volume delta interval `fuzzyNodeWellDeltaAtAlpha α n w.wellId` combining:
- Fuzzy liquid transfers/aspirations/dispenses expanded outward by irreducible hardware pipette tolerance `±max(0, pipTolNl)`, and
- Unsealed thermal evaporation `[-evapHi, -evapLo]` whenever `n.hygieneState ≠ .sealedClosed` and `n.evapNlPerHour > 0`.

At any step `s` touching well `w`, `LabVerifyLean` partitions `nodes \ {s}` using bounded-fuel causal reachability into **causal ancestors** (`u ->+ s`) and **concurrent parallel branches** (`u ∥ s`):

$$\text{MinVol}_\alpha(w, s) = V_{\text{init}}(w) + \sum_{u \prec s} \Delta_\alpha(u, w).\text{lo} + \sum_{p \parallel s} \min\big(0, \Delta_\alpha(p, w).\text{lo}\big) + \Delta_\alpha(s, w).\text{lo}$$

$$\text{MaxVol}_\alpha(w, s) = V_{\text{init}}(w) + \sum_{u \prec s} \Delta_\alpha(u, w).\text{hi} + \sum_{p \parallel s} \max\big(0, \Delta_\alpha(p, w).\text{hi}\big) + \Delta_\alpha(s, w).\text{hi}$$

Every touched step and the final DAG state must satisfy `w.deadVolNl ≤ MinVol` and `MaxVol ≤ w.capVolNl`.

### 2.3 Fuzzy Difference-Bound Temporal Schedule Witness

Along every causal edge `e = (src -> dst)` with schedule witness `startPairs`:
- **Minimum wait / completion envelope**: `start(src) + [dur(src)]_α.hi + [e.minLagS]_α.hi ≤ start(dst)`
- **Maximum quench / degradation deadline** (when `e.maxLagSOpt = some mq`): `start(dst) ≤ start(src) + [dur(src)]_α.lo + [mq]_α.lo`

Both inequalities are monotone under `α`-cut narrowing (`α = 0 -> 1000`).

### 2.4 Modal Sensor Capability Firewall & 4-Valued `Π / N` Verdict

`verifyFuzzyProtocolDAG` returns a 4-valued algebraic verdict (`FuzzyDagVerdict`):

| Verdict | Mathematical Regime | Compiler / Interlock Semantics |
| :--- | :--- | :--- |
| `epistemicSensorRequired sid stepId` | Undischarged `□_sensor` obligation | Blocks open-loop compilation when `sensorIdRequired = some sid` is absent from `availableSensors`. |
| `necessarilySafe slackS` | `N(Safe) = 1, Π(Safe) = 1` | Full `0`-cut support passes all 6 DAG gates; preserves `slackS` seconds of scheduling flexibility. |
| `coreSafeNeedsNarrowing rule narrowedDag` | `Π(Safe) = 1, N(Safe) < 1` | `0`-cut tail fails `rule`, but clamping fuzzy spreads to `[coreLo, coreHi]` (retaining `±pipTolNl`) passes full `0`-cut verification. |
| `necessarilyUnsafe violation` | `Π(Safe) = 0, N(Safe) = 0` | Even the `1`-cut core violates acyclicity, Bernstein hazard confluence, hygiene, volume, or quench bounds. |

---

## 3. Machine-Checked Theorems (`0 sorry`, `0` Custom Axioms)

All theorems in `lean/LabVerifyLean.lean` depend exclusively on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) and introduce **zero** raw `: Bool` struct fields:

- `LabVerifyLean.alphaCut_antitone`: Proves `[q]_{a2} ⊆ [q]_{a1}` for all `a1 ≤ a2` on well-formed `FuzzyVal`.
- `LabVerifyLean.fuzzyMeet_none_implies_contradiction`: Proves `FuzzyVal.meet q1 q2 = none` implies disjoint physical supports.
- `LabVerifyLean.fuzzy_dag_missing_sensor_blocked`: Proves any undischarged `sensorIdRequired` unconditionally produces `.epistemicSensorRequired`.
- `LabVerifyLean.fuzzy_dag_necessarily_safe_sound`: Proves `.necessarilySafe` implies modal sensor discharge and `checkFuzzyDAGAtAlpha 0 dag = none` across all 6 sub-gates.
- `LabVerifyLean.fuzzy_dag_narrowing_sound`: Proves `.coreSafeNeedsNarrowing` implies the synthesized `narrowFuzzyProtocolDAGToCore dag` passes full `0`-cut verification.
- `LabVerifyLean.fuzzy_dag_cyclic_denied`: Proves no cyclic `FuzzyProtocolDAG` can ever be classified as `.necessarilySafe` or `.coreSafeNeedsNarrowing`.

---

## 4. Embedded Lean 4 DSL & Python Differential Pipeline

Protocols can be authored directly or emitted via `emit_fuzzy_dag_lean_module(dag)` in the native `fuzzy_dag_protocol` Lean 4 DSL:

```lean
import LabVerifyLean
open LabVerifyLean

def silverStainDag : FuzzyProtocolDAG :=
  fuzzy_dag_protocol
    with_wells [
      { wellId := 0, initVolNl := 500000, deadVolNl := 20000, capVolNl := 1000000 },
      { wellId := 1, initVolNl := 0, deadVolNl := 0, capVolNl := 300000 }
    ]
    with_nodes [
      { stepId := 0, op := .transfer, reads := [0], writes := [1],
        wellDeltas := [
          { wellId := 0, deltaVolNl := fdag_qty% trap((-52000 : Int), (-50000 : Int), (-50000 : Int), (-48000 : Int); "~50uL"), pipTolNl := 1000 },
          { wellId := 1, deltaVolNl := fdag_qty% trap(48000, 50000, 50000, 52000; "~50uL"), pipTolNl := 1000 }
        ],
        durationS := fdag_qty% crisp(5), hygieneState := .openWithTipThawed },
      { stepId := 1, op := .measure, reads := [1], writes := [1],
        durationS := fdag_qty% trap(30, 120, 180, 180; "bands_2_to_3_min"),
        hygieneState := .openPassiveThawed,
        sensorIdRequired := some "gel_tray_camera_rgb",
        phenomenonLabel := some "protein_bands_optimal_intensity" }
    ]
    with_edges [
      { src := 0, dst := 1, minLagS := fdag_qty% ~immediately, maxLagSOpt := some (fdag_qty% crisp(30)) }
    ]
    shared_wells [0]
    topo_ranks [(0, 0), (1, 1)]
    schedule_starts [(0, 0), (1, 20)]
    mounted_sensors ["gel_tray_camera_rgb"]
```

Run verification and axiom audits locally with:

```bash
cd lean && lake build
python scripts/check_lean_axioms.py
REQUIRE_LIVE_LEAN=1 pytest -v tests/test_fuzzy_protocol_ir.py
```

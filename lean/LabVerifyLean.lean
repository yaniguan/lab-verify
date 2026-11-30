/-!
# LabVerifyLean: Formal L4 Default-Deny SQL, Lean Proof & Zero-Trust Lean-MCP Firewall Gates

Self-contained Lean 4.36.0 formalization for `lab-verify` (L4 Mechanical Verification Gate).
Formalizes:
1. 4-layer default-deny SQL verification gate (`SqlCandidateCheck`, `checkSqlGate`,
   `mutating_or_stacked_sql_denied`, and `counterexample_mutant_mismatch_denied`).
2. Formal Lean proof gate (`LeanProofCheck`, `checkLeanProofGate`, `sorry_proof_always_denied`).
3. Stateful zero-trust `Lean-MCP` capability firewall (`McpHardwareEnvelope`,
   `checkMcpHardwareCall`, `McpWireEnvelope`, `checkMcpWireEnvelope`,
   `revoked_key_epoch_always_denied`, `expired_ttl_mcp_always_denied`,
   `expired_cosign_mcp_always_denied`, `autonomous_wire_envelope_soundness`, and
   `cosigned_frontier_wire_envelope_soundness`).
-/
namespace LabVerifyLean

structure RegimeViolation where
  rule   : String
  detail : String
  deriving DecidableEq, Repr

def firstViolation : List (Bool × RegimeViolation) → Option RegimeViolation
  | [] => none
  | (true, _) :: rest => firstViolation rest
  | (false, v) :: _ => some v

@[simp] theorem firstViolation_nil : firstViolation [] = none := rfl

@[simp] theorem firstViolation_cons (b : Bool) (v : RegimeViolation)
    (rest : List (Bool × RegimeViolation)) :
    firstViolation ((b, v) :: rest) = none ↔ b = true ∧ firstViolation rest = none := by
  cases b <;> simp [firstViolation]

theorem firstViolation_none_iff (checks : List (Bool × RegimeViolation)) :
    firstViolation checks = none ↔ ∀ p ∈ checks, p.1 = true := by
  induction checks with
  | nil => simp [firstViolation]
  | cons hd tl ih =>
    rcases hd with ⟨b, _⟩
    cases b with
    | false => simp [firstViolation]
    | true  => simp [firstViolation, ih]

/-! ## 1. 4-Layer Default-Deny SQL Gate & Adversarial Counterexample DB Gate (Idea #13) -/

structure SqlCandidateCheck where
  parsedNonEmpty       : Bool
  statementCount       : Nat
  astReadOnly          : Bool
  authorizerReadOnly   : Bool
  usesSystemTables     : Bool
  unknownColumnsCount  : Nat
  hasImplicitCrossJoin : Bool
  matchesGoldResult    : Bool
  matchesCounterexDBs  : Bool
  runtimePropsHold     : Bool
  deriving DecidableEq, Repr

structure SqlGateOK (q : SqlCandidateCheck) : Prop where
  layer1Parse    : q.parsedNonEmpty = true ∧ q.statementCount = 1
  layer2ReadOnly : (q.astReadOnly = true ∧ q.authorizerReadOnly = true) ∧ q.usesSystemTables = false
  layer3Schema   : q.unknownColumnsCount = 0 ∧ q.hasImplicitCrossJoin = false
  layer4Behavior : (q.matchesGoldResult = true ∧ q.matchesCounterexDBs = true) ∧ q.runtimePropsHold = true

def checkSqlGate (q : SqlCandidateCheck) : Option RegimeViolation :=
  firstViolation
    [ (q.parsedNonEmpty && decide (q.statementCount == 1),
        { rule := "layer1_single_statement_parse",
          detail := "SQL failed parsing, was empty/comment-only, or stacked multiple statements" }),
      (q.astReadOnly && q.authorizerReadOnly && !q.usesSystemTables,
        { rule := "layer2_strict_readonly",
          detail := "SQL attempted mutation, PRAGMA/ATTACH, dangerous function, or sqlite_master read" }),
      (decide (q.unknownColumnsCount == 0) && !q.hasImplicitCrossJoin,
        { rule := "layer3_schema_and_join_safety",
          detail := "SQL referenced unknown table/column or contained an unguarded Cartesian join" }),
      (q.matchesGoldResult && q.matchesCounterexDBs && q.runtimePropsHold,
        { rule := "layer4_behavioral_verification",
          detail := "SQL failed reference execution, adversarial mutant DBs, or property checks" }) ]

theorem checkSqlGate_ok_iff (q : SqlCandidateCheck) :
    checkSqlGate q = none ↔ SqlGateOK q := by
  unfold checkSqlGate
  simp only [firstViolation_cons, firstViolation_nil, and_true,
             Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-- Hard boundary theorem: Stacked, mutating, or gold-mismatched SQL is provably denied. -/
theorem mutating_or_stacked_sql_denied (q : SqlCandidateCheck)
    (hbad : q.statementCount ≠ 1 ∨ q.astReadOnly = false ∨ q.matchesGoldResult = false) :
    checkSqlGate q ≠ none := by
  intro hok
  unfold checkSqlGate at hok
  simp only [firstViolation_cons, firstViolation_nil, and_true,
             Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨_, hst1⟩, ⟨⟨hro1, _⟩, _⟩, _, ⟨⟨hgold1, _⟩, _⟩⟩
  rcases hbad with hst | hro | hgold
  · exact hst hst1
  · rw [hro] at hro1; contradiction
  · rw [hgold] at hgold1; contradiction

/-- Idea #13 theorem: Even if a query matches the clean seed DB (`matchesGoldResult = true`),
    diverging on any synthesized mutant counterexample DB (`matchesCounterexDBs = false`) denies it! -/
theorem counterexample_mutant_mismatch_denied (q : SqlCandidateCheck)
    (hmut : q.matchesCounterexDBs = false) :
    checkSqlGate q ≠ none := by
  intro hok
  have hb := ((checkSqlGate_ok_iff q).mp hok).layer4Behavior
  rcases hb with ⟨⟨_, hcx⟩, _⟩
  rw [hmut] at hcx
  contradiction

/-! ## 2. Formal Lean 4 Proof Gate -/

structure LeanProofCheck where
  hasSorryOrAdmit   : Bool
  hasUnsafeOrAxiom  : Bool
  hasVacuousTrueThm : Bool
  kernelVerified    : Bool
  deriving DecidableEq, Repr

def checkLeanProofGate (p : LeanProofCheck) : Option RegimeViolation :=
  firstViolation
    [ (!p.hasSorryOrAdmit,
        { rule := "no_sorry_or_admit",
          detail := "Lean artifact contains `sorry` or `admit`" }),
      (!p.hasUnsafeOrAxiom,
        { rule := "no_custom_axiom_or_native_decide",
          detail := "Lean artifact declares custom `axiom`, `unsafe`, or `native_decide`" }),
      (!p.hasVacuousTrueThm && p.kernelVerified,
        { rule := "non_vacuous_kernel_checked",
          detail := "Lean theorem is vacuous (`: True`) or has not passed kernel verification" }) ]

/-- Hard boundary theorem: Any Lean artifact containing `sorry` or `admit` is always denied. -/
theorem sorry_proof_always_denied (p : LeanProofCheck) (hs : p.hasSorryOrAdmit = true) :
    checkLeanProofGate p ≠ none := by
  unfold checkLeanProofGate
  simp [firstViolation, hs]

/-- Hard boundary theorem: Custom `axiom`, `unsafe`, or vacuous theorems are always denied. -/
theorem unsafe_or_vacuous_proof_denied (p : LeanProofCheck)
    (hbad : p.hasUnsafeOrAxiom = true ∨ p.hasVacuousTrueThm = true ∨ p.kernelVerified = false) :
    checkLeanProofGate p ≠ none := by
  intro hok
  unfold checkLeanProofGate at hok
  simp only [firstViolation_cons, firstViolation_nil, and_true,
             Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨_, hax, hvac, hker⟩
  rcases hbad with ha | hv | hk
  · rw [ha] at hax; contradiction
  · rw [hv] at hvac; contradiction
  · rw [hk] at hker; contradiction

/-! ## 3. Idea #12: Zero-Trust `Lean-MCP` Capability Firewall -/

structure McpHardwareEnvelope where
  tokenEpoch          : Nat
  currentDeckEpoch    : Nat
  leanProofValid      : Bool
  isFrontierException : Bool
  humanSupervisorSign : Bool
  deriving DecidableEq, Repr

def checkMcpHardwareCall (e : McpHardwareEnvelope) : Option RegimeViolation :=
  firstViolation
    [ (decide (e.tokenEpoch == e.currentDeckEpoch),
        { rule := "mcp_epoch_freshness",
          detail := "stale MCP capability token replayed against an updated deck state" }),
      (decide ((e.leanProofValid && !e.isFrontierException) ∨
               (e.isFrontierException && e.humanSupervisorSign)),
        { rule := "mcp_proof_or_cosigned_exception",
          detail := "hardware MCP call lacks both a valid Lean proof certificate and human co-signature" }) ]

/-- Zero-click autonomy inside regime, mandatory human co-signature outside:
    when `humanSupervisorSign = false`, execution succeeds iff `tokenEpoch = currentDeckEpoch`,
    `leanProofValid = true`, and `isFrontierException = false`. -/
theorem autonomous_mcp_requires_fresh_lean_proof (e : McpHardwareEnvelope)
    (hnoHuman : e.humanSupervisorSign = false) :
    checkMcpHardwareCall e = none ↔
      (e.tokenEpoch = e.currentDeckEpoch ∧ e.leanProofValid = true ∧ e.isFrontierException = false) := by
  unfold checkMcpHardwareCall
  simp [firstViolation_cons, firstViolation_nil, hnoHuman]

/-- Replay firewall theorem: any stale or mismatched `tokenEpoch` is unconditionally blocked. -/
theorem stale_epoch_mcp_always_denied (e : McpHardwareEnvelope)
    (hstale : e.tokenEpoch ≠ e.currentDeckEpoch) :
    checkMcpHardwareCall e ≠ none := by
  intro hok
  unfold checkMcpHardwareCall at hok
  simp only [firstViolation_cons, firstViolation_nil, and_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact hstale hok.1

/-- Frontier override theorem: any frontier exception without human co-signature is blocked. -/
theorem unsigned_frontier_mcp_always_denied (e : McpHardwareEnvelope)
    (hf : e.isFrontierException = true) (hns : e.humanSupervisorSign = false) :
    checkMcpHardwareCall e ≠ none := by
  intro hok
  have hiff := (autonomous_mcp_requires_fresh_lean_proof e hns).mp hok
  rw [hf] at hiff
  simp at hiff

/-- Full wire-compatible `lean-mcp/v1` zero-trust capability envelope binding cryptographic
    authenticity, SHA-256 protocol payload hash, signing key-rotation epoch bounds, physical
    deck epoch freshness, single-use nonce, TTL/co-signature expiration window, and
    Lean proof certificate or role-separated human supervisor co-signature. -/
structure McpWireEnvelope where
  hmacAuthentic        : Bool
  tokenPayloadHash     : String
  actualPayloadHash    : String
  keyEpoch             : Nat := 1
  minActiveKeyEpoch    : Nat := 1
  tokenEpoch           : Nat
  currentDeckEpoch     : Nat
  nonceFresh           : Bool
  issuedAtUnix         : Nat := 0
  nowSec               : Nat := 0
  ttlSeconds           : Nat := 3600
  cosignedExpiresAtSec : Nat := 3600
  leanProofValid       : Bool
  isFrontierException  : Bool
  humanSupervisorSign  : Bool
  deriving DecidableEq, Repr

def checkMcpWireEnvelope (w : McpWireEnvelope) : Option RegimeViolation :=
  firstViolation
    [ (w.hmacAuthentic,
        { rule := "mcp_hmac_authentic",
          detail := "envelope signature or HMAC-SHA256 verification failed" }),
      (decide (w.tokenPayloadHash == w.actualPayloadHash),
        { rule := "mcp_payload_binding",
          detail := "compiled protocol SHA-256 does not match envelope protocol_sha256" }),
      (decide (w.keyEpoch ≥ w.minActiveKeyEpoch),
        { rule := "mcp_key_epoch_active",
          detail := "signing key epoch predates minimum active key-rotation epoch" }),
      (decide (w.tokenEpoch == w.currentDeckEpoch),
        { rule := "mcp_epoch_freshness",
          detail := "stale MCP capability token replayed against an updated deck state" }),
      (w.nonceFresh,
        { rule := "mcp_nonce_single_use",
          detail := "replay detected: capability nonce already consumed" }),
      (decide (w.ttlSeconds > 0 ∧ w.issuedAtUnix ≤ w.nowSec ∧
               w.nowSec ≤ w.issuedAtUnix + w.ttlSeconds ∧
               w.nowSec ≤ w.cosignedExpiresAtSec),
        { rule := "mcp_ttl_unexpired",
          detail := "capability envelope or supervisor co-signature TTL window expired" }),
      (decide ((w.leanProofValid && !w.isFrontierException) ∨
               (w.isFrontierException && w.humanSupervisorSign)),
        { rule := "mcp_proof_or_cosigned_exception",
          detail := "hardware MCP call lacks both a valid Lean proof certificate and human co-signature" }) ]

/-- Payload-swap firewall theorem: post-verification tampering or script substitution
    (`tokenPayloadHash ≠ actualPayloadHash`) is unconditionally denied. -/
theorem mcp_payload_hash_binding (w : McpWireEnvelope)
    (hswap : w.tokenPayloadHash ≠ w.actualPayloadHash) :
    checkMcpWireEnvelope w ≠ none := by
  intro hok
  unfold checkMcpWireEnvelope at hok
  simp only [firstViolation_cons, firstViolation_nil, and_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact hswap hok.2.1

/-- Cryptographic authenticity theorem: any tampered envelope (`hmacAuthentic = false`) is denied. -/
theorem mcp_hmac_tamper_always_denied (w : McpWireEnvelope)
    (htamp : w.hmacAuthentic = false) :
    checkMcpWireEnvelope w ≠ none := by
  unfold checkMcpWireEnvelope
  simp [firstViolation, htamp]

/-- Key-rotation boundary theorem: any envelope signed under a retired/revoked key epoch
    (`keyEpoch < minActiveKeyEpoch`) is unconditionally denied. -/
theorem revoked_key_epoch_always_denied (w : McpWireEnvelope)
    (hrev : w.keyEpoch < w.minActiveKeyEpoch) :
    checkMcpWireEnvelope w ≠ none := by
  intro hok
  unfold checkMcpWireEnvelope at hok
  simp only [firstViolation_cons, firstViolation_nil, and_true, decide_eq_true_eq] at hok
  have hke : w.minActiveKeyEpoch ≤ w.keyEpoch := hok.2.2.1
  omega

/-- Single-use nonce theorem: any replayed nonce (`nonceFresh = false`) is denied. -/
theorem mcp_nonce_replay_always_denied (w : McpWireEnvelope)
    (hrep : w.nonceFresh = false) :
    checkMcpWireEnvelope w ≠ none := by
  intro hok
  unfold checkMcpWireEnvelope at hok
  simp only [firstViolation_cons, firstViolation_nil, and_true] at hok
  have hnf := hok.2.2.2.2.1
  rw [hrep] at hnf
  contradiction

/-- Wall-clock TTL expiration theorem: any capability token whose age exceeds `ttlSeconds`
    (`nowSec > issuedAtUnix + ttlSeconds`) is unconditionally denied even on an idle deck. -/
theorem expired_ttl_mcp_always_denied (w : McpWireEnvelope)
    (hexp : w.nowSec > w.issuedAtUnix + w.ttlSeconds) :
    checkMcpWireEnvelope w ≠ none := by
  intro hok
  unfold checkMcpWireEnvelope at hok
  simp only [firstViolation_cons, firstViolation_nil, and_true, decide_eq_true_eq] at hok
  have httl := hok.2.2.2.2.2.1
  omega

/-- Supervisor co-signature expiration theorem: any envelope evaluated past
    `cosignedExpiresAtSec` (`nowSec > cosignedExpiresAtSec`) is unconditionally denied. -/
theorem expired_cosign_mcp_always_denied (w : McpWireEnvelope)
    (hexp : w.nowSec > w.cosignedExpiresAtSec) :
    checkMcpWireEnvelope w ≠ none := by
  intro hok
  unfold checkMcpWireEnvelope at hok
  simp only [firstViolation_cons, firstViolation_nil, and_true, decide_eq_true_eq] at hok
  have httl := hok.2.2.2.2.2.1
  omega

/-- Complete autonomous wire-envelope soundness theorem: without human intervention
    (`humanSupervisorSign = false`), hardware dispatch is permitted iff all 7 zero-trust
    cryptographic, key-epoch, deck-epoch, nonce, TTL, and proof invariants hold. -/
theorem autonomous_wire_envelope_soundness (w : McpWireEnvelope)
    (hnoHuman : w.humanSupervisorSign = false) :
    checkMcpWireEnvelope w = none ↔
      (w.hmacAuthentic = true ∧
       w.tokenPayloadHash = w.actualPayloadHash ∧
       w.keyEpoch ≥ w.minActiveKeyEpoch ∧
       w.tokenEpoch = w.currentDeckEpoch ∧
       w.nonceFresh = true ∧
       (w.ttlSeconds > 0 ∧ w.issuedAtUnix ≤ w.nowSec ∧
        w.nowSec ≤ w.issuedAtUnix + w.ttlSeconds ∧ w.nowSec ≤ w.cosignedExpiresAtSec) ∧
       w.leanProofValid = true ∧
       w.isFrontierException = false) := by
  unfold checkMcpWireEnvelope
  simp [firstViolation_cons, firstViolation_nil, hnoHuman]

/-- Complete frontier co-signature soundness theorem: for an out-of-regime frontier
    exception (`isFrontierException = true`), hardware dispatch is permitted iff
    authenticity, payload hash, active key epoch, live deck epoch, single-use nonce,
    unexpired TTL / `cosignedExpiresAtSec` window, and `humanSupervisorSign = true` all hold. -/
theorem cosigned_frontier_wire_envelope_soundness (w : McpWireEnvelope)
    (hfront : w.isFrontierException = true) :
    checkMcpWireEnvelope w = none ↔
      (w.hmacAuthentic = true ∧
       w.tokenPayloadHash = w.actualPayloadHash ∧
       w.keyEpoch ≥ w.minActiveKeyEpoch ∧
       w.tokenEpoch = w.currentDeckEpoch ∧
       w.nonceFresh = true ∧
       (w.ttlSeconds > 0 ∧ w.issuedAtUnix ≤ w.nowSec ∧
        w.nowSec ≤ w.issuedAtUnix + w.ttlSeconds ∧ w.nowSec ≤ w.cosignedExpiresAtSec) ∧
       w.humanSupervisorSign = true) := by
  unfold checkMcpWireEnvelope
  simp [firstViolation_cons, firstViolation_nil, hfront]

/-! ## Compile-Time `#guard` Verification Witnesses -/

private def cleanSql : SqlCandidateCheck :=
  { parsedNonEmpty := true, statementCount := 1, astReadOnly := true,
    authorizerReadOnly := true, usesSystemTables := false, unknownColumnsCount := 0,
    hasImplicitCrossJoin := false, matchesGoldResult := true,
    matchesCounterexDBs := true, runtimePropsHold := true }

#guard (checkSqlGate cleanSql).isNone == true
#guard (checkSqlGate { cleanSql with matchesCounterexDBs := false }).isSome == true
#guard (checkSqlGate { cleanSql with statementCount := 2 }).isSome == true

#guard (checkLeanProofGate
         { hasSorryOrAdmit := false, hasUnsafeOrAxiom := false,
           hasVacuousTrueThm := false, kernelVerified := true }).isNone == true

#guard (checkLeanProofGate
         { hasSorryOrAdmit := true, hasUnsafeOrAxiom := false,
           hasVacuousTrueThm := false, kernelVerified := true }).isSome == true

#guard (checkMcpHardwareCall
         { tokenEpoch := 5, currentDeckEpoch := 5, leanProofValid := true,
           isFrontierException := false, humanSupervisorSign := false }).isNone == true

#guard (checkMcpHardwareCall
         { tokenEpoch := 4, currentDeckEpoch := 5, leanProofValid := true,
           isFrontierException := false, humanSupervisorSign := false }).isSome == true

#guard (checkMcpHardwareCall
         { tokenEpoch := 5, currentDeckEpoch := 5, leanProofValid := true,
           isFrontierException := true, humanSupervisorSign := false }).isSome == true

private def cleanWireEnv : McpWireEnvelope :=
  { hmacAuthentic := true, tokenPayloadHash := "deadbeef", actualPayloadHash := "deadbeef",
    keyEpoch := 2, minActiveKeyEpoch := 2, tokenEpoch := 1, currentDeckEpoch := 1,
    nonceFresh := true, issuedAtUnix := 1000, nowSec := 1200, ttlSeconds := 900,
    cosignedExpiresAtSec := 1900, leanProofValid := true,
    isFrontierException := false, humanSupervisorSign := false }

#guard (checkMcpWireEnvelope cleanWireEnv).isNone == true
#guard (checkMcpWireEnvelope { cleanWireEnv with actualPayloadHash := "tampered" }).isSome == true
#guard (checkMcpWireEnvelope { cleanWireEnv with nonceFresh := false }).isSome == true
#guard (checkMcpWireEnvelope { cleanWireEnv with hmacAuthentic := false }).isSome == true
#guard (checkMcpWireEnvelope { cleanWireEnv with keyEpoch := 1, minActiveKeyEpoch := 2 }).isSome == true
#guard (checkMcpWireEnvelope { cleanWireEnv with nowSec := 2500 }).isSome == true
#guard (checkMcpWireEnvelope { cleanWireEnv with cosignedExpiresAtSec := 1100 }).isSome == true
#guard (checkMcpWireEnvelope
         { cleanWireEnv with
             leanProofValid := false, isFrontierException := true,
             humanSupervisorSign := true }).isNone == true
#guard (checkMcpWireEnvelope
         { cleanWireEnv with
             leanProofValid := false, isFrontierException := true,
             humanSupervisorSign := true, nowSec := 1950 }).isSome == true

/-! ## 4. Round 09: Physical Robot Hardware Safety Interlock (Integer Permille Arithmetic) -/

inductive InterlockOutcome where
  | allow    : InterlockOutcome
  | safeHold : RegimeViolation → InterlockOutcome
  | block    : RegimeViolation → InterlockOutcome
  deriving DecidableEq, Repr

def InterlockOutcome.isAllow : InterlockOutcome → Bool
  | .allow => true
  | _      => false

def chemStrongAcid      : Nat := 1
def chemCyanide         : Nat := 2
def chemAzide           : Nat := 4
def chemHypochlorite    : Nat := 8
def chemPiranhaOxidizer : Nat := 16
def chemOrganicSolvent  : Nat := 32
def chemAlkaliHydride   : Nat := 64
def chemAqueous         : Nat := 128

/-- Incompatible chemical hazard matrix over combined source|dest reactivity bitmask:
    1) strong acid (1) + cyanide/azide/hypochlorite (2|4|8 = 14) -> lethal/explosive gas
    2) piranha/strong oxidizer (16) + organic solvent (32) -> runaway exotherm/detonation
    3) alkali metal/hydride (64) + aqueous/strong acid (128|1 = 129) -> H2 ignition -/
def hasChemicalHazardMask (combinedMask : Nat) : Bool :=
  let acidGasHazard :=
    decide ((combinedMask &&& 1) != 0) && decide ((combinedMask &&& 14) != 0)
  let oxidizerSolventHazard :=
    decide ((combinedMask &&& 16) != 0) && decide ((combinedMask &&& 32) != 0)
  let alkaliWaterHazard :=
    decide ((combinedMask &&& 64) != 0) && decide ((combinedMask &&& 129) != 0)
  acidGasHazard || oxidizerSolventHazard || alkaliWaterHazard

/-- Physical robot command packet in exact integer permille units
    (1 uL = 1000 nL, 1 C = 1000 mC, 1 kPa = 1000 Pa, 1 mA = 1000 uA).
    `opKind`: 0=non-liquid, 1=aspirate, 2=dispense, 3=transfer, 4=mix, 5=pick_up_tip, 6=drop_tip. -/
structure HardwareInterlockPacket where
  inputsFinite              : Bool := true
  axesCalibrated            : Bool := true
  opKind                    : Nat  := 3
  tipAttached               : Bool := true
  tipDroppedSensor          : Bool := false
  allowWetDrop              : Bool := false
  volumePermilleUl          : Int  := 100000
  pipMinPermilleUl          : Int  := 1000
  pipMaxPermilleUl          : Int  := 300000
  pipCurrentPermilleUl      : Int  := 0
  wellAvailPermilleUl       : Int  := 200000
  wellCurrentPermilleUl     : Int  := 50000
  wellMaxPermilleUl         : Int  := 300000
  mixCycles                 : Int  := 1
  chemCombinedMask          : Nat  := 0
  tempPermilleC             : Int  := 25000
  tempMinPermilleC          : Int  := 2000
  tempMaxPermilleC          : Int  := 98000
  pressurePermilleKpa       : Int  := 101300
  pressureMinPermilleKpa    : Int  := 80000
  pressureMaxPermilleKpa    : Int  := 135000
  motorCurrentPermilleMa    : Int  := 450000
  motorCurrentMaxPermilleMa : Int  := 1800000
  sqlAndMcpOk               : Bool := true
  nowMs                     : Int  := 1000
  lastHeartbeatMs           : Int  := 950
  maxStaleMs                : Int  := 250
  deriving DecidableEq, Repr

def tipStateValid (p : HardwareInterlockPacket) : Bool :=
  match p.opKind with
  | 1 | 2 | 3 | 4 => p.tipAttached && !p.tipDroppedSensor
  | 5 => !p.tipAttached && !p.tipDroppedSensor
  | 6 => p.tipAttached && !p.tipDroppedSensor && (decide (p.pipCurrentPermilleUl ≤ 0) || p.allowWetDrop)
  | 0 => !p.tipDroppedSensor
  | _ => false

def volumeBoundsValid (p : HardwareInterlockPacket) : Bool :=
  let baseNonNeg :=
    decide (p.wellAvailPermilleUl ≥ 0 ∧ p.wellCurrentPermilleUl ≥ 0 ∧
            p.pipCurrentPermilleUl ≥ 0 ∧ p.wellCurrentPermilleUl ≤ p.wellMaxPermilleUl ∧
            p.pipCurrentPermilleUl ≤ p.pipMaxPermilleUl ∧ p.pipMinPermilleUl > 0 ∧
            p.pipMinPermilleUl ≤ p.pipMaxPermilleUl ∧ p.wellMaxPermilleUl > 0)
  let opVolOk :=
    match p.opKind with
    | 1 => decide (p.volumePermilleUl > 0 ∧
                   p.pipMinPermilleUl ≤ p.volumePermilleUl ∧
                   p.volumePermilleUl ≤ p.pipMaxPermilleUl ∧
                   p.volumePermilleUl ≤ p.wellAvailPermilleUl ∧
                   p.pipCurrentPermilleUl + p.volumePermilleUl ≤ p.pipMaxPermilleUl)
    | 2 => decide (p.volumePermilleUl > 0 ∧
                   p.pipMinPermilleUl ≤ p.volumePermilleUl ∧
                   p.volumePermilleUl ≤ p.pipMaxPermilleUl ∧
                   p.volumePermilleUl ≤ p.pipCurrentPermilleUl ∧
                   p.wellCurrentPermilleUl + p.volumePermilleUl ≤ p.wellMaxPermilleUl)
    | 3 => decide (p.volumePermilleUl > 0 ∧
                   p.pipMinPermilleUl ≤ p.volumePermilleUl ∧
                   p.volumePermilleUl ≤ p.pipMaxPermilleUl ∧
                   p.volumePermilleUl ≤ p.wellAvailPermilleUl ∧
                   p.wellCurrentPermilleUl + p.volumePermilleUl ≤ p.wellMaxPermilleUl ∧
                   p.pipCurrentPermilleUl + p.volumePermilleUl ≤ p.pipMaxPermilleUl)
    | 4 => decide (p.volumePermilleUl > 0 ∧
                   p.pipMinPermilleUl ≤ p.volumePermilleUl ∧
                   p.volumePermilleUl ≤ p.pipMaxPermilleUl ∧
                   p.volumePermilleUl ≤ p.wellAvailPermilleUl ∧
                   p.pipCurrentPermilleUl + p.volumePermilleUl ≤ p.pipMaxPermilleUl ∧
                   1 ≤ p.mixCycles ∧ p.mixCycles ≤ 100)
    | 0 | 5 | 6 => decide (p.volumePermilleUl ≥ 0)
    | _ => false
  baseNonNeg && opVolOk

def thermalPressureCurrentValid (p : HardwareInterlockPacket) : Bool :=
  decide (p.tempMinPermilleC ≤ p.tempPermilleC ∧ p.tempPermilleC ≤ p.tempMaxPermilleC ∧
          p.pressureMinPermilleKpa ≤ p.pressurePermilleKpa ∧
          p.pressurePermilleKpa ≤ p.pressureMaxPermilleKpa ∧
          0 ≤ p.motorCurrentPermilleMa ∧
          p.motorCurrentPermilleMa ≤ p.motorCurrentMaxPermilleMa)

def watchdogFresh (p : HardwareInterlockPacket) : Bool :=
  decide (p.lastHeartbeatMs ≥ 0 ∧ p.maxStaleMs ≥ 0 ∧
          p.lastHeartbeatMs ≤ p.nowMs ∧
          p.nowMs - p.lastHeartbeatMs ≤ p.maxStaleMs)

def hardwareBlockChecks (p : HardwareInterlockPacket) : List (Bool × RegimeViolation) :=
  [ (p.inputsFinite && decide (p.opKind ≤ 6),
      { rule := "hw_nonfinite_or_corrupt_numeric",
        detail := "NaN, Inf, non-numeric sensor payload, or unknown hardware op code" }),
    (p.axesCalibrated,
      { rule := "hw_uncalibrated_axis",
        detail := "gantry or pipette axis is uncalibrated or not homed" }),
    (tipStateValid p,
      { rule := "hw_tip_state_fault",
        detail := "missing tip, optical tip-drop fault, double pick-up, or wet tip drop" }),
    (volumeBoundsValid p,
      { rule := "hw_volume_bounds_fault",
        detail := "negative/zero volume, pipette range violation, aspirate-from-empty, or well/barrel overflow" }),
    (!hasChemicalHazardMask p.chemCombinedMask,
      { rule := "hw_incompatible_chemical_mix",
        detail := "incompatible chemical mixing hazard" }),
    (thermalPressureCurrentValid p,
      { rule := "hw_thermal_pressure_current_runaway",
        detail := "temperature, pressure, or motor current outside safe hardware envelope" }),
    (p.sqlAndMcpOk,
      { rule := "hw_sql_or_mcp_fault",
        detail := "embedded SQL query or Lean-MCP capability envelope failed default-deny verification" }) ]

def checkHardwareInterlock (p : HardwareInterlockPacket) : InterlockOutcome :=
  match firstViolation (hardwareBlockChecks p) with
  | some v => InterlockOutcome.block v
  | none =>
    if watchdogFresh p then
      InterlockOutcome.allow
    else
      InterlockOutcome.safeHold
        { rule := "hw_stale_telemetry_watchdog",
          detail := "sensor heartbeat stale or clock-skewed; entering SAFE_HOLD" }

/-- Complete hardware interlock soundness theorem: `.allow` is returned iff every hard
    physical/chemical/envelope/SQL/MCP invariant holds AND sensor telemetry is fresh. -/
theorem checkHardwareInterlock_allow_iff (p : HardwareInterlockPacket) :
    checkHardwareInterlock p = InterlockOutcome.allow ↔
      (firstViolation (hardwareBlockChecks p) = none ∧ watchdogFresh p = true) := by
  unfold checkHardwareInterlock
  cases hfv : firstViolation (hardwareBlockChecks p) with
  | some v => simp
  | none =>
    cases hwd : watchdogFresh p <;> simp

/-- Fail-closed NaN/Inf and uncalibrated-axis theorem: any non-finite sensor float
    (`inputsFinite = false`) or uncalibrated axis (`axesCalibrated = false`) is blocked. -/
theorem nonfinite_or_uncalibrated_always_denied (p : HardwareInterlockPacket)
    (hbad : p.inputsFinite = false ∨ p.axesCalibrated = false) :
    checkHardwareInterlock p ≠ InterlockOutcome.allow := by
  intro hok
  have ⟨hfv, _⟩ := (checkHardwareInterlock_allow_iff p).mp hok
  unfold hardwareBlockChecks at hfv
  simp only [firstViolation_cons, firstViolation_nil, and_true, Bool.and_eq_true] at hfv
  rcases hfv with ⟨⟨hfin, _⟩, hcal, _⟩
  rcases hbad with hf | hc
  · rw [hf] at hfin; contradiction
  · rw [hc] at hcal; contradiction

/-- Chemical hazard theorem: any incompatible chemical reactivity bitmask is unconditionally blocked. -/
theorem incompatible_chemical_mix_always_blocked (p : HardwareInterlockPacket)
    (hchem : hasChemicalHazardMask p.chemCombinedMask = true) :
    ∃ v, checkHardwareInterlock p = InterlockOutcome.block v := by
  unfold checkHardwareInterlock
  cases hfv : firstViolation (hardwareBlockChecks p) with
  | some v => exact ⟨v, rfl⟩
  | none =>
    exfalso
    unfold hardwareBlockChecks at hfv
    simp only [firstViolation_cons, firstViolation_nil, and_true, Bool.not_eq_true'] at hfv
    have hno : hasChemicalHazardMask p.chemCombinedMask = false := hfv.2.2.2.2.1
    rw [hchem] at hno
    contradiction

/-- Thermal, pressure, and over-current runaway theorem: any sensor reading outside the
    permitted permille envelope is unconditionally denied. -/
theorem thermal_pressure_current_runaway_always_denied (p : HardwareInterlockPacket)
    (hrun : p.tempPermilleC < p.tempMinPermilleC ∨ p.tempPermilleC > p.tempMaxPermilleC ∨
            p.pressurePermilleKpa < p.pressureMinPermilleKpa ∨
            p.pressurePermilleKpa > p.pressureMaxPermilleKpa ∨
            p.motorCurrentPermilleMa < 0 ∨
            p.motorCurrentPermilleMa > p.motorCurrentMaxPermilleMa) :
    checkHardwareInterlock p ≠ InterlockOutcome.allow := by
  intro hok
  have ⟨hfv, _⟩ := (checkHardwareInterlock_allow_iff p).mp hok
  unfold hardwareBlockChecks at hfv
  simp only [firstViolation_cons, firstViolation_nil, and_true] at hfv
  have htpc : thermalPressureCurrentValid p = true := hfv.2.2.2.2.2.1
  unfold thermalPressureCurrentValid at htpc
  simp only [decide_eq_true_eq] at htpc
  omega

/-- Negative volume fail-closed theorem: negative volume commands are denied across all op kinds. -/
theorem negative_volume_always_denied (p : HardwareInterlockPacket)
    (hneg : p.volumePermilleUl < 0) :
    checkHardwareInterlock p ≠ InterlockOutcome.allow := by
  intro hok
  have ⟨hfv, _⟩ := (checkHardwareInterlock_allow_iff p).mp hok
  unfold hardwareBlockChecks at hfv
  simp only [firstViolation_cons, firstViolation_nil, and_true] at hfv
  have hvol : volumeBoundsValid p = true := hfv.2.2.2.1
  unfold volumeBoundsValid at hvol
  simp only [Bool.and_eq_true] at hvol
  have hop := hvol.2
  match hkind : p.opKind with
  | 0 | 5 | 6 =>
    simp [hkind] at hop
    omega
  | 1 | 2 | 3 | 4 =>
    simp [hkind] at hop
    omega
  | n + 7 =>
    simp [hkind] at hop

/-- Stale telemetry watchdog theorem: whenever `nowMs - lastHeartbeatMs > maxStaleMs`
    (or `nowMs < lastHeartbeatMs`), motion is never allowed, and enters `SAFE_HOLD`
    whenever hard `BLOCK` invariants are clear. -/
theorem stale_watchdog_never_allows (p : HardwareInterlockPacket)
    (hstale : p.nowMs - p.lastHeartbeatMs > p.maxStaleMs ∨ p.nowMs < p.lastHeartbeatMs) :
    checkHardwareInterlock p ≠ InterlockOutcome.allow := by
  intro hok
  have ⟨_, hwd⟩ := (checkHardwareInterlock_allow_iff p).mp hok
  unfold watchdogFresh at hwd
  simp only [decide_eq_true_eq] at hwd
  omega

theorem stale_watchdog_enters_safe_hold (p : HardwareInterlockPacket)
    (hclean : firstViolation (hardwareBlockChecks p) = none)
    (hstale : p.nowMs - p.lastHeartbeatMs > p.maxStaleMs) :
    ∃ v, checkHardwareInterlock p = InterlockOutcome.safeHold v := by
  have hnwd : watchdogFresh p = false := by
    unfold watchdogFresh
    simp only [decide_eq_false_iff_not]
    omega
  unfold checkHardwareInterlock
  rw [hclean, hnwd]
  exact ⟨_, rfl⟩

private def cleanHwPkt : HardwareInterlockPacket := {}

#guard checkHardwareInterlock cleanHwPkt == InterlockOutcome.allow
#guard (match checkHardwareInterlock { cleanHwPkt with nowMs := 1500, lastHeartbeatMs := 1000, maxStaleMs := 250 } with
        | .safeHold v => v.rule == "hw_stale_telemetry_watchdog"
        | _ => false)
#guard (match checkHardwareInterlock { cleanHwPkt with chemCombinedMask := chemStrongAcid ||| chemCyanide } with
        | .block v => v.rule == "hw_incompatible_chemical_mix"
        | _ => false)
#guard (match checkHardwareInterlock { cleanHwPkt with chemCombinedMask := chemPiranhaOxidizer ||| chemOrganicSolvent } with
        | .block v => v.rule == "hw_incompatible_chemical_mix"
        | _ => false)
#guard (match checkHardwareInterlock { cleanHwPkt with chemCombinedMask := chemAlkaliHydride ||| chemAqueous } with
        | .block v => v.rule == "hw_incompatible_chemical_mix"
        | _ => false)
#guard (match checkHardwareInterlock { cleanHwPkt with tempPermilleC := 125000 } with
        | .block v => v.rule == "hw_thermal_pressure_current_runaway"
        | _ => false)
#guard (match checkHardwareInterlock { cleanHwPkt with axesCalibrated := false } with
        | .block v => v.rule == "hw_uncalibrated_axis"
        | _ => false)
#guard (match checkHardwareInterlock { cleanHwPkt with inputsFinite := false } with
        | .block v => v.rule == "hw_nonfinite_or_corrupt_numeric"
        | _ => false)
#guard (match checkHardwareInterlock { cleanHwPkt with tipAttached := false } with
        | .block v => v.rule == "hw_tip_state_fault"
        | _ => false)
#guard (match checkHardwareInterlock { cleanHwPkt with volumePermilleUl := 250000, wellAvailPermilleUl := 50000 } with
        | .block v => v.rule == "hw_volume_bounds_fault"
        | _ => false)

end LabVerifyLean

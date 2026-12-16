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

/-! ## Section 4 (Round 10): Formal Protocol Step DAG Verification Gate (`ProtocolDAGCheck` / `verifyProtocolDAG`) -/

inductive StepOp where
  | pickUpTip   : StepOp
  | dropTip     : StepOp
  | openCap     : StepOp
  | closeCap    : StepOp
  | sealPlate   : StepOp
  | thaw        : StepOp
  | aspirate    : StepOp
  | dispense    : StepOp
  | transfer    : StepOp
  | mix         : StepOp
  | wash        : StepOp
  | incubate    : StepOp
  | vortex      : StepOp
  | centrifuge  : StepOp
  | thermocycle : StepOp
  | measure     : StepOp
  deriving DecidableEq, Repr

def StepOp.ofCode : Nat → Option StepOp
  | 0  => some .pickUpTip
  | 1  => some .dropTip
  | 2  => some .openCap
  | 3  => some .closeCap
  | 4  => some .sealPlate
  | 5  => some .thaw
  | 6  => some .aspirate
  | 7  => some .dispense
  | 8  => some .transfer
  | 9  => some .mix
  | 10 => some .wash
  | 11 => some .incubate
  | 12 => some .vortex
  | 13 => some .centrifuge
  | 14 => some .thermocycle
  | 15 => some .measure
  | _  => none

def StepOp.isLiquidOp : StepOp → Bool
  | .aspirate | .dispense | .transfer | .mix | .wash => true
  | _ => false

def StepOp.isAgitationOrThermal : StepOp → Bool
  | .vortex | .centrifuge | .thermocycle => true
  | _ => false

def StepOp.isAspirateLike : StepOp → Bool
  | .aspirate | .transfer | .mix | .wash => true
  | _ => false

structure WellDelta where
  wellId     : Nat
  deltaVolNl : Int
  deriving DecidableEq, Repr

structure WellSpec where
  wellId    : Nat
  initVolNl : Int
  capVolNl  : Int
  deriving DecidableEq, Repr

structure ProtocolStepNode where
  stepId          : Nat
  op              : StepOp
  reads           : List Nat := []
  writes          : List Nat := []
  wellDeltas      : List WellDelta := []
  deltaVolNl      : Int := 0
  durationS       : Nat := 1
  needsTip        : Bool := false
  needsOpenCap    : Bool := false
  needsSealed     : Bool := false
  tipMounted      : Bool := true
  capOpen         : Bool := true
  containerSealed : Bool := false
  reagentThawed   : Bool := true
  deriving DecidableEq, Repr

structure DagEdge where
  src        : Nat
  dst        : Nat
  minLagS    : Nat := 0
  maxLagSOpt : Option Nat := none
  deriving DecidableEq, Repr

/-- Non-empty directed causal path in a protocol step dependency graph. -/
inductive DagPath (edges : List DagEdge) : Nat → Nat → Prop where
  | single {e : DagEdge} (he : e ∈ edges) : DagPath edges e.src e.dst
  | cons   {e : DagEdge} {w : Nat} (he : e ∈ edges) (rest : DagPath edges e.dst w) :
      DagPath edges e.src w

/-- 1. Executable topological rank certificate checker (`∀ e ∈ edges, rank e.src < rank e.dst`). -/
def checkTopologicalRank (edges : List DagEdge) (rank : Nat → Nat) : Bool :=
  edges.all (fun e => decide (rank e.src < rank e.dst))

/-- Strict monotonicity along any non-empty directed path under a valid topological rank witness. -/
theorem topological_rank_strict_path (edges : List DagEdge) (rank : Nat → Nat)
    (hrank : checkTopologicalRank edges rank = true)
    {u v : Nat} (hp : DagPath edges u v) :
    rank u < rank v := by
  unfold checkTopologicalRank at hrank
  simp only [List.all_eq_true, decide_eq_true_eq] at hrank
  induction hp with
  | single he => exact hrank _ he
  | cons he _ ih =>
    have hstep := hrank _ he
    omega

/-- Irreflexivity theorem: no node can reach itself along a non-empty directed path when
    `checkTopologicalRank edges rank = true`. -/
theorem topological_rank_irreflexive (edges : List DagEdge) (rank : Nat → Nat)
    (hrank : checkTopologicalRank edges rank = true) (u : Nat) :
    ¬ DagPath edges u u := by
  intro hcycle
  have hlt := topological_rank_strict_path edges rank hrank hcycle
  omega

/-- Global acyclicity theorem: impossible for any directed cycle to exist in `edges`. -/
theorem acyclic_of_topological_rank (edges : List DagEdge) (rank : Nat → Nat)
    (hrank : checkTopologicalRank edges rank = true) :
    ∀ u : Nat, ¬ DagPath edges u u :=
  fun u => topological_rank_irreflexive edges rank hrank u

/-- Bounded-fuel executable reachability over `edges`. -/
def dagReachableAux (edges : List DagEdge) : Nat → Nat → Nat → Bool
  | 0, src, dst => decide (src == dst)
  | fuel + 1, src, dst =>
    decide (src == dst) ||
    edges.any (fun e => decide (e.src == src) && dagReachableAux edges fuel e.dst dst)

/-- Non-empty causal path checker (`u ->+ v` within `fuel + 1` hops). -/
def dagHasCausalPath (edges : List DagEdge) (fuel : Nat) (u v : Nat) : Bool :=
  edges.any (fun e => decide (e.src == u) && dagReachableAux edges fuel e.dst v)

theorem dagReachableAux_sound (edges : List DagEdge) :
    ∀ (fuel src dst : Nat),
      dagReachableAux edges fuel src dst = true →
      src = dst ∨ DagPath edges src dst
  | 0, src, dst, h => by
    simp only [dagReachableAux, decide_eq_true_eq, beq_iff_eq] at h
    exact Or.inl h
  | fuel + 1, src, dst, h => by
    simp only [dagReachableAux, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
               List.any_eq_true, Bool.and_eq_true] at h
    rcases h with heq | ⟨e, he, hsrc, hrec⟩
    · exact Or.inl heq
    · subst hsrc
      rcases dagReachableAux_sound edges fuel e.dst dst hrec with heq2 | hp
      · subst heq2
        exact Or.inr (DagPath.single he)
      · exact Or.inr (DagPath.cons he hp)

theorem dagHasCausalPath_sound (edges : List DagEdge) (fuel u v : Nat)
    (h : dagHasCausalPath edges fuel u v = true) :
    DagPath edges u v := by
  unfold dagHasCausalPath at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨e, he, hsrc, hrec⟩
  subst hsrc
  rcases dagReachableAux_sound edges fuel e.dst v hrec with heq | hp
  · subst heq
    exact DagPath.single he
  · exact DagPath.cons he hp

/-- 2. Physical deck well-state updates & Bernstein hazard confluence. -/
structure WellPhysicalState where
  volNl    : Int := 0
  capOpen  : Bool := true
  sealed   : Bool := false
  thawed   : Bool := true
  reagMask : Nat := 0
  deriving DecidableEq, Repr

abbrev DeckState := Nat → WellPhysicalState

structure StepWellEffect where
  wellId      : Nat
  deltaVolNl  : Int := 0
  setCapOpen  : Option Bool := none
  setSealed   : Option Bool := none
  setThawed   : Option Bool := none
  addReagMask : Nat := 0
  deriving DecidableEq, Repr

def applyWellEffect (st : WellPhysicalState) (eff : StepWellEffect) : WellPhysicalState :=
  { volNl    := st.volNl + eff.deltaVolNl
    capOpen  := eff.setCapOpen.getD st.capOpen
    sealed   := eff.setSealed.getD st.sealed
    thawed   := eff.setThawed.getD st.thawed
    reagMask := st.reagMask ||| eff.addReagMask }

def execDeckStep (deck : DeckState) (eff : StepWellEffect) : DeckState :=
  fun w => if w == eff.wellId then applyWellEffect (deck w) eff else deck w

/-- Commutativity theorem: executing two hazard-independent steps on disjoint wells (`w1 ≠ w2`)
    in either topological order yields the exact same physical deck state. -/
theorem disjoint_steps_commute (deck : DeckState) (eff1 eff2 : StepWellEffect)
    (hdisj : eff1.wellId ≠ eff2.wellId) :
    execDeckStep (execDeckStep deck eff1) eff2 = execDeckStep (execDeckStep deck eff2) eff1 := by
  funext w
  unfold execDeckStep
  by_cases hw1 : w = eff1.wellId
  · simp [hw1, hdisj]
  · by_cases hw2 : w = eff2.wellId
    · simp [hw2, hdisj.symm]
    · simp [hw1, hw2]

def isPureSharedDrain (sharedSources : List Nat) (n : ProtocolStepNode) (wid : Nat) : Bool :=
  sharedSources.any (fun s => decide (s == wid)) &&
  !(n.writes.any (fun w => decide (w == wid))) &&
  n.wellDeltas.all (fun d => if d.wellId == wid then decide (d.deltaVolNl ≤ 0) else true)

def nodeEffectiveWrites (n : ProtocolStepNode) : List Nat :=
  n.writes ++ (n.wellDeltas.filter (fun d => decide (d.deltaVolNl != 0)) |>.map (·.wellId))

def conflictsOnResource (sharedSources : List Nat) (u v : ProtocolStepNode) (r : Nat) : Bool :=
  let uWrites := (nodeEffectiveWrites u).any (fun x => decide (x == r))
  let vWrites := (nodeEffectiveWrites v).any (fun x => decide (x == r))
  let uReads  := u.reads.any (fun x => decide (x == r))
  let vReads  := v.reads.any (fun x => decide (x == r))
  let rawOrWarOrWaw := (uWrites && vReads) || (uReads && vWrites) || (uWrites && vWrites)
  rawOrWarOrWaw && !(isPureSharedDrain sharedSources u r && isPureSharedDrain sharedSources v r)

def hasResourceConflict (sharedSources : List Nat) (u v : ProtocolStepNode) : Bool :=
  let candidates := nodeEffectiveWrites u ++ u.reads ++ nodeEffectiveWrites v ++ v.reads
  candidates.any (conflictsOnResource sharedSources u v)

/-- Bernstein hazard completeness checker: every conflicting RAW/WAR/WAW step pair must be
    causally ordered by a directed path in `edges`. -/
def checkHazardConfluence (nodes : List ProtocolStepNode) (edges : List DagEdge)
    (sharedSources : List Nat := []) : Bool :=
  let fuel := nodes.length + edges.length
  nodes.all (fun u =>
    nodes.all (fun v =>
      if u.stepId == v.stepId then
        true
      else if hasResourceConflict sharedSources u v then
        dagHasCausalPath edges fuel u.stepId v.stepId ||
        dagHasCausalPath edges fuel v.stepId u.stepId
      else
        true))

/-- 3. Hygiene interlocks, step-by-step well volume bounds, and parallel shared-source capacity. -/
def checkNodeHygiene (n : ProtocolStepNode) : Bool :=
  let tipOk  := if n.op.isLiquidOp || n.needsTip then n.tipMounted else true
  let capOk  := if n.op.isLiquidOp || n.needsOpenCap then n.capOpen && !n.containerSealed else true
  let sealOk := if n.op.isAgitationOrThermal || n.needsSealed then n.containerSealed && !n.capOpen else true
  let thawOk := if n.op.isAspirateLike then n.reagentThawed else true
  tipOk && capOk && sealOk && thawOk

def checkDAGHygieneSafety (nodes : List ProtocolStepNode) : Bool :=
  nodes.all checkNodeHygiene

def stepWellDelta (n : ProtocolStepNode) (wid : Nat) : Int :=
  n.wellDeltas.foldl (fun acc d => if d.wellId == wid then acc + d.deltaVolNl else acc) 0

def sumNodesWellDelta (ns : List ProtocolStepNode) (wid : Nat) : Int :=
  ns.foldl (fun acc n => acc + stepWellDelta n wid) 0

def sumNodesNegDelta (ns : List ProtocolStepNode) (wid : Nat) : Int :=
  ns.foldl (fun acc n =>
    let d := stepWellDelta n wid
    if d < 0 then acc + d else acc) 0

def sumNodesPosDelta (ns : List ProtocolStepNode) (wid : Nat) : Int :=
  ns.foldl (fun acc n =>
    let d := stepWellDelta n wid
    if d > 0 then acc + d else acc) 0

def stepMinAfterVol (nodes : List ProtocolStepNode) (edges : List DagEdge)
    (w : WellSpec) (s : ProtocolStepNode) : Int :=
  let fuel := nodes.length + edges.length
  let ancestors := nodes.filter (fun u =>
    decide (u.stepId != s.stepId) && dagHasCausalPath edges fuel u.stepId s.stepId)
  let parallel := nodes.filter (fun p =>
    decide (p.stepId != s.stepId) &&
    !dagHasCausalPath edges fuel p.stepId s.stepId &&
    !dagHasCausalPath edges fuel s.stepId p.stepId)
  w.initVolNl + sumNodesWellDelta ancestors w.wellId +
    sumNodesNegDelta parallel w.wellId + stepWellDelta s w.wellId

def stepMaxAfterVol (nodes : List ProtocolStepNode) (edges : List DagEdge)
    (w : WellSpec) (s : ProtocolStepNode) : Int :=
  let fuel := nodes.length + edges.length
  let ancestors := nodes.filter (fun u =>
    decide (u.stepId != s.stepId) && dagHasCausalPath edges fuel u.stepId s.stepId)
  let parallel := nodes.filter (fun p =>
    decide (p.stepId != s.stepId) &&
    !dagHasCausalPath edges fuel p.stepId s.stepId &&
    !dagHasCausalPath edges fuel s.stepId p.stepId)
  w.initVolNl + sumNodesWellDelta ancestors w.wellId +
    sumNodesPosDelta parallel w.wellId + stepWellDelta s w.wellId

def finalWellVol (nodes : List ProtocolStepNode) (w : WellSpec) : Int :=
  w.initVolNl + sumNodesWellDelta nodes w.wellId

def allReferencedWellsDeclared (nodes : List ProtocolStepNode) (wells : List WellSpec) : Bool :=
  nodes.all (fun n =>
    n.wellDeltas.all (fun d => wells.any (fun w => decide (w.wellId == d.wellId))))

def checkWellBoundsOnDAG (nodes : List ProtocolStepNode) (edges : List DagEdge)
    (w : WellSpec) : Bool :=
  let initOk := decide (0 ≤ w.initVolNl ∧ w.initVolNl ≤ w.capVolNl)
  let finalVol := finalWellVol nodes w
  let finalOk := decide (0 ≤ finalVol ∧ finalVol ≤ w.capVolNl)
  let stepsOk := nodes.all (fun s =>
    if stepWellDelta s w.wellId != 0 then
      let lo := stepMinAfterVol nodes edges w s
      let hi := stepMaxAfterVol nodes edges w s
      decide (0 ≤ lo ∧ hi ≤ w.capVolNl)
    else
      true)
  initOk && finalOk && stepsOk

def checkDAGVolumeSafety (nodes : List ProtocolStepNode) (edges : List DagEdge)
    (wells : List WellSpec) : Bool :=
  allReferencedWellsDeclared nodes wells &&
  wells.all (checkWellBoundsOnDAG nodes edges)

def checkDAGVolumeAndHygieneSafety (nodes : List ProtocolStepNode) (edges : List DagEdge)
    (wells : List WellSpec) : Bool :=
  checkDAGHygieneSafety nodes && checkDAGVolumeSafety nodes edges wells

/-- 4. Temporal difference-bound schedule witness (`minLagS` and optional `maxLagS` quench deadline). -/
def checkEdgeTemporalLag (durOf : Nat → Nat) (startS : Nat → Nat) (e : DagEdge) : Bool :=
  let finishSrc := startS e.src + durOf e.src
  let minOk := decide (finishSrc + e.minLagS ≤ startS e.dst)
  let maxOk := match e.maxLagSOpt with
    | none => true
    | some maxLag => decide (startS e.dst ≤ finishSrc + maxLag)
  minOk && maxOk

def checkTemporalScheduleWitness (edges : List DagEdge)
    (durOf : Nat → Nat) (startS : Nat → Nat) : Bool :=
  edges.all (checkEdgeTemporalLag durOf startS)

/-- Soundness of temporal schedule witness: every edge satisfies both minimum incubation lag
    and any maximum quench/transfer deadline. -/
theorem temporal_schedule_witness_sound (edges : List DagEdge)
    (durOf : Nat → Nat) (startS : Nat → Nat)
    (hok : checkTemporalScheduleWitness edges durOf startS = true) :
    ∀ e ∈ edges,
      startS e.src + durOf e.src + e.minLagS ≤ startS e.dst ∧
      (∀ maxLag, e.maxLagSOpt = some maxLag →
        startS e.dst ≤ startS e.src + durOf e.src + maxLag) := by
  intro e he
  unfold checkTemporalScheduleWitness at hok
  simp only [List.all_eq_true] at hok
  have heok := hok e he
  unfold checkEdgeTemporalLag at heok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heok
  rcases heok with ⟨hmin, hmax⟩
  refine ⟨hmin, ?_⟩
  intro maxLag hopt
  rw [hopt] at hmax
  simp only [decide_eq_true_eq] at hmax
  exact hmax

def hasUniqueStepIds : List ProtocolStepNode → Bool
  | [] => true
  | n :: rest => !(rest.any (fun m => decide (m.stepId == n.stepId))) && hasUniqueStepIds rest

def allEdgeEndpointsExist (nodes : List ProtocolStepNode) (edges : List DagEdge) : Bool :=
  edges.all (fun e =>
    nodes.any (fun n => decide (n.stepId == e.src)) &&
    nodes.any (fun n => decide (n.stepId == e.dst)))

def lookupNatPair (pairs : List (Nat × Nat)) (key : Nat) : Nat :=
  match pairs.find? (fun p => p.1 == key) with
  | some (_, v) => v
  | none => 0

def nodeDuration (nodes : List ProtocolStepNode) (sid : Nat) : Nat :=
  match nodes.find? (fun n => n.stepId == sid) with
  | some n => n.durationS
  | none => 0

/-- Complete finite certificate packet for `autolab-protocol-dag/v1` verification. -/
structure ProtocolDAGCheck where
  nodes             : List ProtocolStepNode
  edges             : List DagEdge
  wells             : List WellSpec
  sharedSourceWells : List Nat := []
  rankPairs         : List (Nat × Nat) := []
  startPairs        : List (Nat × Nat) := []
  noUnresolvedVague : Bool := true
  rulesCompliant    : Bool := true
  deriving DecidableEq, Repr

def ProtocolDAGCheck.rankOf (dag : ProtocolDAGCheck) : Nat → Nat :=
  lookupNatPair dag.rankPairs

def ProtocolDAGCheck.startOf (dag : ProtocolDAGCheck) : Nat → Nat :=
  lookupNatPair dag.startPairs

def ProtocolDAGCheck.durOf (dag : ProtocolDAGCheck) : Nat → Nat :=
  nodeDuration dag.nodes

def protocolDAGChecks (dag : ProtocolDAGCheck) : List (Bool × RegimeViolation) :=
  [ (!dag.nodes.isEmpty && hasUniqueStepIds dag.nodes && allEdgeEndpointsExist dag.nodes dag.edges,
      { rule := "dag_well_formed_graph",
        detail := "protocol DAG is empty, has duplicate step IDs, or has dangling edge endpoints" }),
    (dag.noUnresolvedVague && dag.rulesCompliant,
      { rule := "dag_deterministic_rule_violation",
        detail := "protocol failed deterministic unit, pipette range, or vague-quantity rule check" }),
    (checkTopologicalRank dag.edges dag.rankOf,
      { rule := "dag_topological_cycle_or_rank_fault",
        detail := "topological rank witness failed (cycle or inverted causal edge rank(src) >= rank(dst))" }),
    (checkHazardConfluence dag.nodes dag.edges dag.sharedSourceWells,
      { rule := "dag_unscheduled_hazard_race",
        detail := "conflicting RAW/WAR/WAW operations on a shared well or actuator lack causal ordering" }),
    (checkDAGHygieneSafety dag.nodes,
      { rule := "dag_hygiene_interlock_fault",
        detail := "liquid step missing tip or open cap, unsealed vortex/centrifuge/thermocycle, or unthawed aspirate" }),
    (checkDAGVolumeSafety dag.nodes dag.edges dag.wells,
      { rule := "dag_volume_bounds_or_shared_source_fault",
        detail := "well volume underflow, overflow, undeclared well, or parallel shared-source exhaustion" }),
    (checkTemporalScheduleWitness dag.edges dag.durOf dag.startOf,
      { rule := "dag_temporal_schedule_fault",
        detail := "schedule witness violates minimum incubation lag or maximum quench deadline" }) ]

def verifyProtocolDAG (dag : ProtocolDAGCheck) : Option RegimeViolation :=
  firstViolation (protocolDAGChecks dag)

/-- Top-level DAG gate soundness: `verifyProtocolDAG dag = none` iff all 7 structural,
    deterministic-rule, topological, hazard-confluence, hygiene, volume, and temporal gates pass. -/
theorem verifyProtocolDAG_ok_iff (dag : ProtocolDAGCheck) :
    verifyProtocolDAG dag = none ↔
      ((!dag.nodes.isEmpty && hasUniqueStepIds dag.nodes &&
          allEdgeEndpointsExist dag.nodes dag.edges) = true ∧
       (dag.noUnresolvedVague && dag.rulesCompliant) = true ∧
       checkTopologicalRank dag.edges dag.rankOf = true ∧
       checkHazardConfluence dag.nodes dag.edges dag.sharedSourceWells = true ∧
       checkDAGHygieneSafety dag.nodes = true ∧
       checkDAGVolumeSafety dag.nodes dag.edges dag.wells = true ∧
       checkTemporalScheduleWitness dag.edges dag.durOf dag.startOf = true) := by
  unfold verifyProtocolDAG protocolDAGChecks
  simp only [firstViolation_cons, firstViolation_nil, and_true]

/-- Boundary denial theorem 1: Any protocol DAG containing a directed cycle (`DagPath dag.edges u u`)
    is unconditionally rejected regardless of what rank witness is supplied. -/
theorem cyclic_protocol_dag_denied (dag : ProtocolDAGCheck) (u : Nat)
    (hcycle : DagPath dag.edges u u) :
    verifyProtocolDAG dag ≠ none := by
  intro hok
  have hrank := ((verifyProtocolDAG_ok_iff dag).mp hok).2.2.1
  exact topological_rank_irreflexive dag.edges dag.rankOf hrank u hcycle

/-- Boundary denial theorem 2: Any DAG missing a causal ordering path between two distinct steps
    with a conflicting read/write or write/write resource access is unconditionally rejected. -/
theorem unscheduled_hazard_race_denied (dag : ProtocolDAGCheck)
    (u v : ProtocolStepNode) (hu : u ∈ dag.nodes) (hv : v ∈ dag.nodes)
    (hne : u.stepId ≠ v.stepId)
    (hconf : hasResourceConflict dag.sharedSourceWells u v = true)
    (hnoUV : ¬ DagPath dag.edges u.stepId v.stepId)
    (hnoVU : ¬ DagPath dag.edges v.stepId u.stepId) :
    verifyProtocolDAG dag ≠ none := by
  intro hok
  have hhaz := ((verifyProtocolDAG_ok_iff dag).mp hok).2.2.2.1
  unfold checkHazardConfluence at hhaz
  simp only [List.all_eq_true] at hhaz
  have hp := hhaz u hu v hv
  cases huv : dagHasCausalPath dag.edges (dag.nodes.length + dag.edges.length) u.stepId v.stepId
  · cases hvu : dagHasCausalPath dag.edges (dag.nodes.length + dag.edges.length) v.stepId u.stepId
    · simp [hne, hconf, huv, hvu] at hp
    · exact hnoVU (dagHasCausalPath_sound dag.edges _ v.stepId u.stepId hvu)
  · exact hnoUV (dagHasCausalPath_sound dag.edges _ u.stepId v.stepId huv)

/-- Boundary denial theorem 3a: Any well initial, final, or step/parallel-branch volume underflow
    or overflow is unconditionally rejected. -/
theorem underflow_or_overflow_dag_denied (dag : ProtocolDAGCheck)
    (w : WellSpec) (hw : w ∈ dag.wells)
    (hbad : w.initVolNl < 0 ∨ w.initVolNl > w.capVolNl ∨
            finalWellVol dag.nodes w < 0 ∨ finalWellVol dag.nodes w > w.capVolNl ∨
            ∃ s ∈ dag.nodes, stepWellDelta s w.wellId ≠ 0 ∧
              (stepMinAfterVol dag.nodes dag.edges w s < 0 ∨
               stepMaxAfterVol dag.nodes dag.edges w s > w.capVolNl)) :
    verifyProtocolDAG dag ≠ none := by
  intro hok
  have hvol := ((verifyProtocolDAG_ok_iff dag).mp hok).2.2.2.2.2.1
  unfold checkDAGVolumeSafety at hvol
  simp only [Bool.and_eq_true, List.all_eq_true] at hvol
  have hwok := hvol.2 w hw
  unfold checkWellBoundsOnDAG at hwok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwok
  rcases hwok with ⟨⟨hinit, hfin⟩, hsteps⟩
  rcases hbad with hi0 | hi1 | hf0 | hf1 | ⟨s, hs, hnz, hstepbad⟩
  · omega
  · omega
  · omega
  · omega
  · have hsok := hsteps s hs
    simp [hnz] at hsok
    omega

/-- Boundary denial theorem 3b: Any step violating tip, open-cap, sealed-container, or thawed
    reagent hygiene interlocks (`checkNodeHygiene n = false`) is unconditionally rejected. -/
theorem hygiene_violation_dag_denied (dag : ProtocolDAGCheck)
    (n : ProtocolStepNode) (hn : n ∈ dag.nodes)
    (hbad : checkNodeHygiene n = false) :
    verifyProtocolDAG dag ≠ none := by
  intro hok
  have hhyg := ((verifyProtocolDAG_ok_iff dag).mp hok).2.2.2.2.1
  unfold checkDAGHygieneSafety at hhyg
  simp only [List.all_eq_true] at hhyg
  have hnok := hhyg n hn
  rw [hbad] at hnok
  contradiction

/-- Boundary denial theorem 4: Any DAG whose schedule witness exceeds an edge's `maxLagS`
    (e.g. exotherm quench deadline) is unconditionally rejected. -/
theorem violated_max_lag_denied (dag : ProtocolDAGCheck)
    (e : DagEdge) (he : e ∈ dag.edges) (maxLag : Nat)
    (hmax : e.maxLagSOpt = some maxLag)
    (hviol : dag.startOf e.dst > dag.startOf e.src + dag.durOf e.src + maxLag) :
    verifyProtocolDAG dag ≠ none := by
  intro hok
  have htemp := ((verifyProtocolDAG_ok_iff dag).mp hok).2.2.2.2.2.2
  have ⟨_, hdeadline⟩ :=
    temporal_schedule_witness_sound dag.edges dag.durOf dag.startOf htemp e he
  have hle := hdeadline maxLag hmax
  omega

/-- Compile-time `#guard` witnesses for `verifyProtocolDAG`. -/
private def sampleCleanDag : ProtocolDAGCheck :=
  { nodes :=
      [ { stepId := 0, op := .transfer, reads := [0], writes := [1, 100],
          wellDeltas := [{ wellId := 0, deltaVolNl := -50000 }, { wellId := 1, deltaVolNl := 50000 }],
          deltaVolNl := 50000, durationS := 5, tipMounted := true, capOpen := true,
          containerSealed := false, reagentThawed := true },
        { stepId := 1, op := .transfer, reads := [0], writes := [2, 101],
          wellDeltas := [{ wellId := 0, deltaVolNl := -50000 }, { wellId := 2, deltaVolNl := 50000 }],
          deltaVolNl := 50000, durationS := 5, tipMounted := true, capOpen := true,
          containerSealed := false, reagentThawed := true },
        { stepId := 2, op := .sealPlate, reads := [1, 2], writes := [1, 2],
          wellDeltas := [], durationS := 3, tipMounted := false, capOpen := false,
          containerSealed := true, reagentThawed := true },
        { stepId := 3, op := .thermocycle, reads := [1, 2], writes := [1, 2],
          wellDeltas := [], durationS := 60, needsSealed := true, tipMounted := false,
          capOpen := false, containerSealed := true, reagentThawed := true } ]
    edges :=
      [ { src := 0, dst := 2, minLagS := 0, maxLagSOpt := some 30 },
        { src := 1, dst := 2, minLagS := 0, maxLagSOpt := some 30 },
        { src := 2, dst := 3, minLagS := 2, maxLagSOpt := none } ]
    wells :=
      [ { wellId := 0, initVolNl := 500000, capVolNl := 1000000 },
        { wellId := 1, initVolNl := 0, capVolNl := 300000 },
        { wellId := 2, initVolNl := 0, capVolNl := 300000 } ]
    sharedSourceWells := [0]
    rankPairs := [(0, 0), (1, 0), (2, 1), (3, 2)]
    startPairs := [(0, 0), (1, 0), (2, 10), (3, 15)] }

#guard (verifyProtocolDAG sampleCleanDag).isNone == true
#guard checkTopologicalRank sampleCleanDag.edges sampleCleanDag.rankOf == true
#guard checkHazardConfluence sampleCleanDag.nodes sampleCleanDag.edges sampleCleanDag.sharedSourceWells == true
#guard checkNodeHygiene ({ stepId := 0, op := .transfer, tipMounted := true, capOpen := true, containerSealed := false, reagentThawed := true }) == true
#guard checkDAGHygieneSafety sampleCleanDag.nodes == true
#guard checkWellBoundsOnDAG sampleCleanDag.nodes sampleCleanDag.edges ({ wellId := 0, initVolNl := 500000, capVolNl := 1000000 }) == true
#guard checkDAGVolumeSafety sampleCleanDag.nodes sampleCleanDag.edges sampleCleanDag.wells == true
#guard checkDAGVolumeAndHygieneSafety sampleCleanDag.nodes sampleCleanDag.edges sampleCleanDag.wells == true
-- Cycle rejection
#guard (match verifyProtocolDAG { sampleCleanDag with
          edges := sampleCleanDag.edges ++ [{ src := 3, dst := 0 }] } with
        | some v => v.rule == "dag_topological_cycle_or_rank_fault"
        | none => false)
-- Race condition rejection (dropping causal edge 0 -> 2 between conflicting writes on well 1)
#guard (match verifyProtocolDAG { sampleCleanDag with
          edges := [{ src := 1, dst := 2, minLagS := 0, maxLagSOpt := some 30 },
                    { src := 2, dst := 3, minLagS := 2, maxLagSOpt := none }] } with
        | some v => v.rule == "dag_unscheduled_hazard_race"
        | none => false)
-- Shared-source parallel underflow rejection (reservoir 0 has only 80 uL, two parallel branches draw 50 uL each)
#guard (match verifyProtocolDAG { sampleCleanDag with
          wells := [{ wellId := 0, initVolNl := 80000, capVolNl := 1000000 },
                    { wellId := 1, initVolNl := 0, capVolNl := 300000 },
                    { wellId := 2, initVolNl := 0, capVolNl := 300000 }] } with
        | some v => v.rule == "dag_volume_bounds_or_shared_source_fault"
        | none => false)
-- Hygiene rejection (unsealed thermocycle)
#guard (match verifyProtocolDAG { sampleCleanDag with
          nodes := sampleCleanDag.nodes.take 3 ++
            [{ stepId := 3, op := .thermocycle, reads := [1, 2], writes := [1, 2],
               durationS := 60, needsSealed := true, tipMounted := false,
               capOpen := true, containerSealed := false, reagentThawed := true }] } with
        | some v => v.rule == "dag_hygiene_interlock_fault"
        | none => false)
-- Quench / maxLagS deadline violation rejection
#guard (match verifyProtocolDAG { sampleCleanDag with
          startPairs := [(0, 0), (1, 0), (2, 50), (3, 60)] } with
        | some v => v.rule == "dag_temporal_schedule_fault"
        | none => false)
-- Vague quantity / deterministic rule rejection
#guard (match verifyProtocolDAG { sampleCleanDag with noUnresolvedVague := false } with
        | some v => v.rule == "dag_deterministic_rule_violation"
        | none => false)

/-! ## Section 5: `FuzzyProtocolDAG` Verifiable Fuzzy-Modal DAG IR (`α`-Cuts, Parallel Bounds & Sensor Firewall) -/

/-- Exact fixed-point closed integer interval `[lo, hi]` (nanoliters `nL`, seconds `s`, tenths of `°C`). -/
@[ext]
structure FuzzyInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def FuzzyInterval.mem (x : Int) (iv : FuzzyInterval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

def FuzzyInterval.add (a b : FuzzyInterval) : FuzzyInterval :=
  { lo := a.lo + b.lo, hi := a.hi + b.hi }

def FuzzyInterval.sub (a b : FuzzyInterval) : FuzzyInterval :=
  let loBound : Int := a.lo - b.hi
  let hiBound : Int := a.hi - b.lo
  { lo := loBound, hi := hiBound }

def FuzzyInterval.intersect (a b : FuzzyInterval) : Option FuzzyInterval :=
  if max a.lo b.lo ≤ min a.hi b.hi then
    some { lo := max a.lo b.lo, hi := min a.hi b.hi }
  else
    none

theorem fuzzyInterval_add_mem_sound {a b : FuzzyInterval} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (a.add b).mem (x + y) := by
  simp only [FuzzyInterval.mem, FuzzyInterval.add] at *
  omega

theorem fuzzyInterval_sub_mem_sound {a b : FuzzyInterval} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (a.sub b).mem (x - y) := by
  simp only [FuzzyInterval.mem, FuzzyInterval.sub] at *
  omega

theorem fuzzyInterval_intersect_none_disjoint {a b : FuzzyInterval}
    (hnone : FuzzyInterval.intersect a b = none) :
    ∀ x : Int, ¬(a.mem x ∧ b.mem x) := by
  unfold FuzzyInterval.intersect at hnone
  split at hnone
  · contradiction
  · intro x ⟨hxa, hxb⟩
    simp only [FuzzyInterval.mem] at hxa hxb
    omega

/-- Trapezoidal fuzzy quantity `⟨suppLo, coreLo, coreHi, suppHi⟩` over exact scaled integers:
    - `[coreLo, coreHi]` (`α = 1000‰`) is the `1`-cut canonical core.
    - `[suppLo, suppHi]` (`α = 0‰`) is the `0`-cut plausible support envelope. -/
structure FuzzyVal where
  suppLo : Int
  coreLo : Int
  coreHi : Int
  suppHi : Int
  label  : String := "crisp"
  deriving DecidableEq, Repr

def FuzzyVal.wfB (q : FuzzyVal) : Bool :=
  decide (q.suppLo ≤ q.coreLo ∧ q.coreLo ≤ q.coreHi ∧ q.coreHi ≤ q.suppHi)

def FuzzyVal.crisp (v : Int) (lbl : String := "crisp") : FuzzyVal :=
  { suppLo := v, coreLo := v, coreHi := v, suppHi := v, label := lbl }

def FuzzyVal.withTol (v tol : Int) (lbl : String := "tol") : FuzzyVal :=
  let t : Int := if 0 ≤ tol then tol else 0
  { suppLo := v - t, coreLo := v, coreHi := v, suppHi := v + t, label := lbl }

def FuzzyVal.coreInterval (q : FuzzyVal) : FuzzyInterval :=
  { lo := q.coreLo, hi := q.coreHi }

def FuzzyVal.supportInterval (q : FuzzyVal) : FuzzyInterval :=
  { lo := q.suppLo, hi := q.suppHi }

def FuzzyVal.defuzzCore (q : FuzzyVal) : Int :=
  (q.coreLo + q.coreHi) / 2

/-- Conservative outward-rounded permille `α`-cut (`alphaPermille ∈ 0..1000`). -/
def FuzzyVal.alphaCut (q : FuzzyVal) (alphaPermille : Nat) : FuzzyInterval :=
  { lo := q.suppLo + ((q.coreLo - q.suppLo) * min (alphaPermille : Int) 1000) / 1000
    hi := q.suppHi - ((q.suppHi - q.coreHi) * min (alphaPermille : Int) 1000) / 1000 }

theorem alphaCut_zero (q : FuzzyVal) :
    q.alphaCut 0 = q.supportInterval := by
  have hm0 : min ((0 : Nat) : Int) 1000 = 0 := by decide
  ext <;> simp only [FuzzyVal.alphaCut, FuzzyVal.supportInterval, hm0,
                     Int.mul_zero, Int.zero_ediv, Int.add_zero, Int.sub_zero]

theorem alphaCut_thousand (q : FuzzyVal) :
    q.alphaCut 1000 = q.coreInterval := by
  have h1 : ((q.coreLo - q.suppLo) * 1000) / 1000 = q.coreLo - q.suppLo :=
    Int.mul_ediv_cancel (q.coreLo - q.suppLo) (by decide)
  have h2 : ((q.suppHi - q.coreHi) * 1000) / 1000 = q.suppHi - q.coreHi :=
    Int.mul_ediv_cancel (q.suppHi - q.coreHi) (by decide)
  have hm : min ((1000 : Nat) : Int) 1000 = 1000 := by decide
  ext <;> simp only [FuzzyVal.alphaCut, FuzzyVal.coreInterval, hm, h1, h2] <;> omega

/-- Fundamental Antitone Nesting Theorem of `α`-cuts:
    Higher confidence `a2 ≥ a1` yields a nested sub-interval `[q]_{a2} ⊆ [q]_{a1}`. -/
theorem alphaCut_antitone (q : FuzzyVal) (hwf : q.wfB = true)
    {a1 a2 : Nat} (hle : a1 ≤ a2) :
    ∀ x : Int, (q.alphaCut a2).mem x → (q.alphaCut a1).mem x := by
  simp only [FuzzyVal.wfB, decide_eq_true_eq] at hwf
  intro x hx
  simp only [FuzzyVal.alphaCut, FuzzyInterval.mem] at *
  have hmle : min (a1 : Int) 1000 ≤ min (a2 : Int) 1000 := by omega
  have hd1 : 0 ≤ q.coreLo - q.suppLo := by omega
  have hd2 : 0 ≤ q.suppHi - q.coreHi := by omega
  have hmul1 : (q.coreLo - q.suppLo) * min (a1 : Int) 1000 ≤
               (q.coreLo - q.suppLo) * min (a2 : Int) 1000 :=
    Int.mul_le_mul_of_nonneg_left hmle hd1
  have hmul2 : (q.suppHi - q.coreHi) * min (a1 : Int) 1000 ≤
               (q.suppHi - q.coreHi) * min (a2 : Int) 1000 :=
    Int.mul_le_mul_of_nonneg_left hmle hd2
  have hdiv1 : ((q.coreLo - q.suppLo) * min (a1 : Int) 1000) / 1000 ≤
               ((q.coreLo - q.suppLo) * min (a2 : Int) 1000) / 1000 :=
    Int.ediv_le_ediv (by decide) hmul1
  have hdiv2 : ((q.suppHi - q.coreHi) * min (a1 : Int) 1000) / 1000 ≤
               ((q.suppHi - q.coreHi) * min (a2 : Int) 1000) / 1000 :=
    Int.ediv_le_ediv (by decide) hmul2
  omega

theorem defuzzCore_mem_core (q : FuzzyVal) (hwf : q.wfB = true) :
    q.coreInterval.mem q.defuzzCore := by
  simp only [FuzzyVal.wfB, decide_eq_true_eq] at hwf
  simp only [FuzzyVal.coreInterval, FuzzyVal.defuzzCore, FuzzyInterval.mem]
  omega

theorem defuzzCore_mem_support (q : FuzzyVal) (hwf : q.wfB = true) :
    q.supportInterval.mem q.defuzzCore := by
  have hcore := defuzzCore_mem_core q hwf
  rw [← alphaCut_thousand q] at hcore
  have h0 := alphaCut_antitone q hwf (a1 := 0) (a2 := 1000) (by decide) q.defuzzCore hcore
  rwa [alphaCut_zero q] at h0

/-- Contextual fuzzy meet (`q1 ⊓ q2`) combining a linguistic modifier with a parenthetical range hint. -/
def FuzzyVal.meet (q1 q2 : FuzzyVal) : Option FuzzyVal :=
  match FuzzyInterval.intersect q1.supportInterval q2.supportInterval with
  | none => none
  | some supp =>
    match FuzzyInterval.intersect q1.coreInterval q2.coreInterval with
    | some core =>
      some { suppLo := supp.lo, coreLo := max supp.lo core.lo,
             coreHi := min supp.hi core.hi, suppHi := supp.hi,
             label := q1.label ++ "⊓" ++ q2.label }
    | none =>
      some { suppLo := supp.lo, coreLo := supp.lo,
             coreHi := supp.hi, suppHi := supp.hi,
             label := q1.label ++ "⊓" ++ q2.label }

theorem fuzzyMeet_none_implies_contradiction {q1 q2 : FuzzyVal}
    (hnone : FuzzyVal.meet q1 q2 = none) :
    ∀ x : Int, ¬(q1.supportInterval.mem x ∧ q2.supportInterval.mem x) := by
  unfold FuzzyVal.meet at hnone
  cases hs : FuzzyInterval.intersect q1.supportInterval q2.supportInterval with
  | none => exact fuzzyInterval_intersect_none_disjoint hs
  | some supp =>
    rw [hs] at hnone
    cases hc : FuzzyInterval.intersect q1.coreInterval q2.coreInterval <;>
      simp [hc] at hnone

def clampFuzzyToCore (q : FuzzyVal) : FuzzyVal :=
  { suppLo := q.coreLo, coreLo := q.coreLo, coreHi := q.coreHi, suppHi := q.coreHi,
    label := q.label ++ "[core]" }

theorem clampFuzzyToCore_wf (q : FuzzyVal) (hwf : q.wfB = true) :
    (clampFuzzyToCore q).wfB = true := by
  simp [FuzzyVal.wfB, clampFuzzyToCore] at *
  omega

/-- Grounded wet-lab fuzzy lexicon constants (exact `nL`, `s`, `0.1 °C`). -/
def fuzzyRoomTemp : FuzzyVal :=
  { suppLo := 180, coreLo := 210, coreHi := 240, suppHi := 270, label := "~RT" }

def fuzzyColdRoom : FuzzyVal :=
  { suppLo := 20, coreLo := 35, coreHi := 50, suppHi := 80, label := "~cold_room" }

def fuzzyOnIce : FuzzyVal :=
  { suppLo := 0, coreLo := 0, coreHi := 20, suppHi := 40, label := "~on_ice" }

def fuzzyBody37C : FuzzyVal :=
  { suppLo := 365, coreLo := 368, coreHi := 372, suppHi := 375, label := "~37C" }

def fuzzyOvernight : FuzzyVal :=
  { suppLo := 28800, coreLo := 43200, coreHi := 50400, suppHi := 64800, label := "~overnight(8-18h)" }

def fuzzyBrieflyWash : FuzzyVal :=
  { suppLo := 10, coreLo := 20, coreHi := 45, suppHi := 90, label := "~briefly_wash" }

def fuzzyBrieflyDry : FuzzyVal :=
  { suppLo := 180, coreLo := 600, coreHi := 900, suppHi := 1200, label := "~briefly_dry" }

def fuzzyImmediatelyLag : FuzzyVal :=
  { suppLo := 0, coreLo := 0, coreHi := 5, suppHi := 15, label := "~immediately" }

/-- Algebraic hygiene interlock mode eliminating raw `: Bool` state projections. -/
inductive HygieneState where
  | openWithTipThawed
  | sealedClosed
  | openPassiveThawed
  | frozenUnthawed
  | unsealedOpenNoTip
  deriving DecidableEq, Repr

def HygieneState.ofCode : Nat → Option HygieneState
  | 0 => some .openWithTipThawed
  | 1 => some .sealedClosed
  | 2 => some .openPassiveThawed
  | 3 => some .frozenUnthawed
  | 4 => some .unsealedOpenNoTip
  | _ => none

/-- Well specification with explicit dead-volume reserve `deadVolNl` and capacity `capVolNl`. -/
structure FuzzyWellSpec where
  wellId    : Nat
  initVolNl : Int
  deadVolNl : Int := 0
  capVolNl  : Int
  deriving DecidableEq, Repr

/-- Signed fuzzy volume transfer/drain delta with irreducible metrological `±pipTolNl`. -/
structure FuzzyWellDelta where
  wellId     : Nat
  deltaVolNl : FuzzyVal
  pipTolNl   : Int := 0
  deriving DecidableEq, Repr

/-- Causal DAG step node carrying fuzzy duration, fuzzy volume deltas, hygiene enum, and modal sensor contract. -/
structure FuzzyDagNode where
  stepId           : Nat
  op               : StepOp
  reads            : List Nat := []
  writes           : List Nat := []
  wellDeltas       : List FuzzyWellDelta := []
  durationS        : FuzzyVal := FuzzyVal.crisp 1
  hygieneState     : HygieneState := .openWithTipThawed
  evapWellIdOpt    : Option Nat := none
  evapNlPerHour    : Int := 0
  sensorIdRequired : Option String := none
  phenomenonLabel  : Option String := none
  deriving DecidableEq, Repr

/-- Causal DAG dependency edge with fuzzy minimum wait `minLagS` and optional fuzzy maximum quench deadline `maxLagSOpt`. -/
structure FuzzyDagEdge where
  src        : Nat
  dst        : Nat
  minLagS    : FuzzyVal := FuzzyVal.crisp 0
  maxLagSOpt : Option FuzzyVal := none
  deriving DecidableEq, Repr

/-- Complete verifiable fuzzy-modal DAG packet (replaces `ProtocolDAGCheck.noUnresolvedVague : Bool`). -/
structure FuzzyProtocolDAG where
  nodes             : List FuzzyDagNode
  edges             : List FuzzyDagEdge
  wells             : List FuzzyWellSpec
  sharedSourceWells : List Nat := []
  rankPairs         : List (Nat × Nat) := []
  startPairs        : List (Nat × Nat) := []
  availableSensors  : List String := []
  deriving DecidableEq, Repr

/-- 4-valued Possibility (`Π`) / Necessity (`N`) & Epistemic Sensor verification verdict. -/
inductive FuzzyDagVerdict where
  | necessarilySafe (preservedSlackS : Int)
  | coreSafeNeedsNarrowing (tailRule : String) (narrowedDag : FuzzyProtocolDAG)
  | epistemicSensorRequired (missingSensorId : String) (stepId : Nat)
  | necessarilyUnsafe (violation : RegimeViolation)
  deriving DecidableEq, Repr

def fuzzyEdgesToSimple (edges : List FuzzyDagEdge) : List DagEdge :=
  edges.map (fun e => { src := e.src, dst := e.dst })

def FuzzyProtocolDAG.rankOf (dag : FuzzyProtocolDAG) : Nat → Nat :=
  lookupNatPair dag.rankPairs

def FuzzyProtocolDAG.startOf (dag : FuzzyProtocolDAG) : Nat → Nat :=
  lookupNatPair dag.startPairs

def fuzzyNodeDuration (nodes : List FuzzyDagNode) (sid : Nat) : FuzzyVal :=
  match nodes.find? (fun n => n.stepId == sid) with
  | some n => n.durationS
  | none => FuzzyVal.crisp 0

def FuzzyProtocolDAG.durOf (dag : FuzzyProtocolDAG) : Nat → FuzzyVal :=
  fuzzyNodeDuration dag.nodes

def hasUniqueFuzzyStepIds : List FuzzyDagNode → Bool
  | [] => true
  | n :: rest => !(rest.any (fun m => decide (m.stepId == n.stepId))) && hasUniqueFuzzyStepIds rest

def allFuzzyEdgeEndpointsExist (nodes : List FuzzyDagNode) (edges : List FuzzyDagEdge) : Bool :=
  edges.all (fun e =>
    nodes.any (fun n => decide (n.stepId == e.src)) &&
    nodes.any (fun n => decide (n.stepId == e.dst)))

def fuzzyNodeTrapezoidsWf (n : FuzzyDagNode) : Bool :=
  n.durationS.wfB && n.wellDeltas.all (fun d => d.deltaVolNl.wfB)

def fuzzyEdgeTrapezoidsWf (e : FuzzyDagEdge) : Bool :=
  e.minLagS.wfB &&
  match e.maxLagSOpt with
  | none => true
  | some mq => mq.wfB

def checkFuzzyDagWellFormed (dag : FuzzyProtocolDAG) : Bool :=
  !dag.nodes.isEmpty &&
  hasUniqueFuzzyStepIds dag.nodes &&
  allFuzzyEdgeEndpointsExist dag.nodes dag.edges &&
  dag.nodes.all fuzzyNodeTrapezoidsWf &&
  dag.edges.all fuzzyEdgeTrapezoidsWf

/-- Locate the first node whose phenomenological `sensorIdRequired` is absent from `availableSensors`. -/
def findUndischargedModalSensorOnNode (availableSensors : List String) (n : FuzzyDagNode) :
    Option (Nat × String) :=
  match n.sensorIdRequired with
  | none => none
  | some sid =>
    if availableSensors.any (fun s => s == sid) then none
    else some (n.stepId, sid)

def findUndischargedModalSensor (nodes : List FuzzyDagNode) (availableSensors : List String) :
    Option (Nat × String) :=
  nodes.findSome? (findUndischargedModalSensorOnNode availableSensors)

def checkFuzzyModalSensors (nodes : List FuzzyDagNode) (availableSensors : List String) : Bool :=
  (findUndischargedModalSensor nodes availableSensors).isNone

/-- Algebraic hygiene interlock check over `HygieneState`. -/
def checkFuzzyNodeHygiene (n : FuzzyDagNode) : Bool :=
  if n.op.isLiquidOp then
    decide (n.hygieneState == .openWithTipThawed)
  else if n.op.isAgitationOrThermal then
    decide (n.hygieneState == .sealedClosed)
  else if n.op.isAspirateLike then
    decide (n.hygieneState == .openWithTipThawed)
  else
    decide (n.hygieneState != .frozenUnthawed)

def checkFuzzyDAGHygiene (nodes : List FuzzyDagNode) : Bool :=
  nodes.all checkFuzzyNodeHygiene

def isFuzzyPureSharedDrain (sharedSources : List Nat) (n : FuzzyDagNode) (wid : Nat) : Bool :=
  sharedSources.any (fun s => decide (s == wid)) &&
  !(n.writes.any (fun w => decide (w == wid))) &&
  n.wellDeltas.all (fun d =>
    if d.wellId == wid then
      let tol : Int := max 0 d.pipTolNl
      decide (d.deltaVolNl.suppHi + tol ≤ 0)
    else
      true)

def fuzzyNodeDeltaWells (n : FuzzyDagNode) : List Nat :=
  let deltaWids := n.wellDeltas.filter (fun d =>
      decide (d.deltaVolNl.suppLo != 0 || d.deltaVolNl.suppHi != 0 || d.pipTolNl != 0))
    |>.map (·.wellId)
  match n.evapWellIdOpt with
  | some ew => if 0 < n.evapNlPerHour && n.hygieneState != .sealedClosed then ew :: deltaWids else deltaWids
  | none => deltaWids

def fuzzyNodeEffectiveWrites (n : FuzzyDagNode) : List Nat :=
  n.writes ++ fuzzyNodeDeltaWells n

def fuzzyConflictsOnResource (sharedSources : List Nat) (u v : FuzzyDagNode) (r : Nat) : Bool :=
  let uWrites := (fuzzyNodeEffectiveWrites u).any (fun x => decide (x == r))
  let vWrites := (fuzzyNodeEffectiveWrites v).any (fun x => decide (x == r))
  let uReads  := u.reads.any (fun x => decide (x == r))
  let vReads  := v.reads.any (fun x => decide (x == r))
  let rawOrWarOrWaw := (uWrites && vReads) || (uReads && vWrites) || (uWrites && vWrites)
  rawOrWarOrWaw && !(isFuzzyPureSharedDrain sharedSources u r && isFuzzyPureSharedDrain sharedSources v r)

def hasFuzzyResourceConflict (sharedSources : List Nat) (u v : FuzzyDagNode) : Bool :=
  let candidates := fuzzyNodeEffectiveWrites u ++ u.reads ++ fuzzyNodeEffectiveWrites v ++ v.reads
  candidates.any (fuzzyConflictsOnResource sharedSources u v)

def checkFuzzyHazardConfluence (nodes : List FuzzyDagNode) (edges : List FuzzyDagEdge)
    (sharedSources : List Nat := []) : Bool :=
  let simpleEdges := fuzzyEdgesToSimple edges
  let fuel := nodes.length + simpleEdges.length
  nodes.all (fun u =>
    nodes.all (fun v =>
      if u.stepId == v.stepId then
        true
      else if hasFuzzyResourceConflict sharedSources u v then
        dagHasCausalPath simpleEdges fuel u.stepId v.stepId ||
        dagHasCausalPath simpleEdges fuel v.stepId u.stepId
      else
        true))

/-- Effective `α`-cut signed volume delta interval `[lo - tol, hi + tol]` for a single `FuzzyWellDelta`. -/
def fuzzyDeltaIntervalAtAlpha (alphaPermille : Nat) (d : FuzzyWellDelta) : FuzzyInterval :=
  let iv := d.deltaVolNl.alphaCut alphaPermille
  let tol : Int := max 0 d.pipTolNl
  { lo := iv.lo - tol, hi := iv.hi + tol }

/-- Signed unsealed evaporation volume delta `[-evapHi, -evapLo]` on well `wid` at confidence `α`. -/
def fuzzyEvapSignedAtAlpha (alphaPermille : Nat) (n : FuzzyDagNode) (wid : Nat) : FuzzyInterval :=
  match n.evapWellIdOpt with
  | none => { lo := 0, hi := 0 }
  | some ew =>
    if ew != wid || n.hygieneState == .sealedClosed || n.evapNlPerHour ≤ 0 then
      { lo := 0, hi := 0 }
    else
      let durIv := n.durationS.alphaCut alphaPermille
      let evapLo : Int := (n.evapNlPerHour * max 0 durIv.lo) / 3600
      let evapHi : Int := (n.evapNlPerHour * max 0 durIv.hi + 3599) / 3600
      { lo := -evapHi, hi := -evapLo }

/-- Net signed `α`-cut volume delta interval of node `n` on well `wid`. -/
def fuzzyNodeWellDeltaAtAlpha (alphaPermille : Nat) (n : FuzzyDagNode) (wid : Nat) : FuzzyInterval :=
  let initIv : FuzzyInterval := { lo := 0, hi := 0 }
  let base : FuzzyInterval := n.wellDeltas.foldl (fun (acc : FuzzyInterval) d =>
    if d.wellId == wid then FuzzyInterval.add acc (fuzzyDeltaIntervalAtAlpha alphaPermille d) else acc)
    initIv
  FuzzyInterval.add base (fuzzyEvapSignedAtAlpha alphaPermille n wid)

def fuzzyNodeTouchesWell (n : FuzzyDagNode) (wid : Nat) : Bool :=
  n.wellDeltas.any (fun d => decide (d.wellId == wid)) ||
  match n.evapWellIdOpt with
  | some ew => decide (ew == wid) && decide (0 < n.evapNlPerHour) && decide (n.hygieneState != .sealedClosed)
  | none => false

def sumFuzzyNodesLo (alphaPermille : Nat) (ns : List FuzzyDagNode) (wid : Nat) : Int :=
  ns.foldl (fun acc n => acc + (fuzzyNodeWellDeltaAtAlpha alphaPermille n wid).lo) 0

def sumFuzzyNodesHi (alphaPermille : Nat) (ns : List FuzzyDagNode) (wid : Nat) : Int :=
  ns.foldl (fun acc n => acc + (fuzzyNodeWellDeltaAtAlpha alphaPermille n wid).hi) 0

def sumFuzzyParallelNegLo (alphaPermille : Nat) (ns : List FuzzyDagNode) (wid : Nat) : Int :=
  ns.foldl (fun acc n =>
    let dLo : Int := (fuzzyNodeWellDeltaAtAlpha alphaPermille n wid).lo
    if dLo < 0 then acc + dLo else acc) 0

def sumFuzzyParallelPosHi (alphaPermille : Nat) (ns : List FuzzyDagNode) (wid : Nat) : Int :=
  ns.foldl (fun acc n =>
    let dHi : Int := (fuzzyNodeWellDeltaAtAlpha alphaPermille n wid).hi
    if dHi > 0 then acc + dHi else acc) 0

/-- Parallel-branch conservative minimum volume on well `w` immediately after step `s` at `α`-cut. -/
def fuzzyStepMinVolAtAlpha (alphaPermille : Nat) (nodes : List FuzzyDagNode)
    (edges : List FuzzyDagEdge) (w : FuzzyWellSpec) (s : FuzzyDagNode) : Int :=
  let simpleEdges := fuzzyEdgesToSimple edges
  let fuel := nodes.length + simpleEdges.length
  let ancestors := nodes.filter (fun u =>
    decide (u.stepId != s.stepId) && dagHasCausalPath simpleEdges fuel u.stepId s.stepId)
  let parallel := nodes.filter (fun p =>
    decide (p.stepId != s.stepId) &&
    !dagHasCausalPath simpleEdges fuel p.stepId s.stepId &&
    !dagHasCausalPath simpleEdges fuel s.stepId p.stepId)
  w.initVolNl +
    sumFuzzyNodesLo alphaPermille ancestors w.wellId +
    sumFuzzyParallelNegLo alphaPermille parallel w.wellId +
    (fuzzyNodeWellDeltaAtAlpha alphaPermille s w.wellId).lo

/-- Parallel-branch conservative maximum volume on well `w` immediately after step `s` at `α`-cut. -/
def fuzzyStepMaxVolAtAlpha (alphaPermille : Nat) (nodes : List FuzzyDagNode)
    (edges : List FuzzyDagEdge) (w : FuzzyWellSpec) (s : FuzzyDagNode) : Int :=
  let simpleEdges := fuzzyEdgesToSimple edges
  let fuel := nodes.length + simpleEdges.length
  let ancestors := nodes.filter (fun u =>
    decide (u.stepId != s.stepId) && dagHasCausalPath simpleEdges fuel u.stepId s.stepId)
  let parallel := nodes.filter (fun p =>
    decide (p.stepId != s.stepId) &&
    !dagHasCausalPath simpleEdges fuel p.stepId s.stepId &&
    !dagHasCausalPath simpleEdges fuel s.stepId p.stepId)
  w.initVolNl +
    sumFuzzyNodesHi alphaPermille ancestors w.wellId +
    sumFuzzyParallelPosHi alphaPermille parallel w.wellId +
    (fuzzyNodeWellDeltaAtAlpha alphaPermille s w.wellId).hi

def fuzzyFinalWellIntervalAtAlpha (alphaPermille : Nat) (nodes : List FuzzyDagNode)
    (w : FuzzyWellSpec) : FuzzyInterval :=
  { lo := w.initVolNl + sumFuzzyNodesLo alphaPermille nodes w.wellId
    hi := w.initVolNl + sumFuzzyNodesHi alphaPermille nodes w.wellId }

def allFuzzyReferencedWellsDeclared (nodes : List FuzzyDagNode) (wells : List FuzzyWellSpec) : Bool :=
  nodes.all (fun n =>
    n.wellDeltas.all (fun d => wells.any (fun w => decide (w.wellId == d.wellId))) &&
    match n.evapWellIdOpt with
    | none => true
    | some ew => wells.any (fun w => decide (w.wellId == ew)))

def checkFuzzyWellBoundsAtAlpha (alphaPermille : Nat) (nodes : List FuzzyDagNode)
    (edges : List FuzzyDagEdge) (w : FuzzyWellSpec) : Bool :=
  let initOk := decide (0 ≤ w.deadVolNl ∧ w.deadVolNl ≤ w.initVolNl ∧ w.initVolNl ≤ w.capVolNl)
  let finIv := fuzzyFinalWellIntervalAtAlpha alphaPermille nodes w
  let finalOk := decide (w.deadVolNl ≤ finIv.lo ∧ finIv.hi ≤ w.capVolNl)
  let stepsOk := nodes.all (fun s =>
    if fuzzyNodeTouchesWell s w.wellId then
      let lo := fuzzyStepMinVolAtAlpha alphaPermille nodes edges w s
      let hi := fuzzyStepMaxVolAtAlpha alphaPermille nodes edges w s
      decide (w.deadVolNl ≤ lo ∧ hi ≤ w.capVolNl)
    else
      true)
  initOk && finalOk && stepsOk

def checkFuzzyDAGVolumeAtAlpha (alphaPermille : Nat) (nodes : List FuzzyDagNode)
    (edges : List FuzzyDagEdge) (wells : List FuzzyWellSpec) : Bool :=
  allFuzzyReferencedWellsDeclared nodes wells &&
  wells.all (checkFuzzyWellBoundsAtAlpha alphaPermille nodes edges)

/-- Conservative `α`-cut temporal difference-bound check along edge `e`:
    `start(src) + [dur(src)]_α.hi + [minLag]_α.hi ≤ start(dst)` and
    (if `maxLagSOpt = some mq`) `start(dst) ≤ start(src) + [dur(src)]_α.lo + [mq]_α.lo`. -/
def checkFuzzyEdgeTemporalAtAlpha (alphaPermille : Nat) (durOf : Nat → FuzzyVal)
    (startS : Nat → Nat) (e : FuzzyDagEdge) : Bool :=
  let srcStart : Int := (startS e.src : Int)
  let dstStart : Int := (startS e.dst : Int)
  let durIv := (durOf e.src).alphaCut alphaPermille
  let minLagIv := e.minLagS.alphaCut alphaPermille
  let minOk := decide (srcStart + durIv.hi + minLagIv.hi ≤ dstStart)
  let maxOk := match e.maxLagSOpt with
    | none => true
    | some maxQ => decide (dstStart ≤ srcStart + durIv.lo + (maxQ.alphaCut alphaPermille).lo)
  minOk && maxOk

def checkFuzzyTemporalScheduleAtAlpha (alphaPermille : Nat) (edges : List FuzzyDagEdge)
    (durOf : Nat → FuzzyVal) (startS : Nat → Nat) : Bool :=
  edges.all (checkFuzzyEdgeTemporalAtAlpha alphaPermille durOf startS)

def fuzzyProtocolDAGChecksAtAlpha (alphaPermille : Nat) (dag : FuzzyProtocolDAG) :
    List (Bool × RegimeViolation) :=
  [ (checkFuzzyDagWellFormed dag,
      { rule := "fuzzy_dag_well_formed_graph",
        detail := "fuzzy protocol DAG is empty, has duplicate step IDs, dangling edges, or malformed fuzzy trapezoids" }),
    (checkTopologicalRank (fuzzyEdgesToSimple dag.edges) dag.rankOf,
      { rule := "fuzzy_dag_topological_cycle_or_rank_fault",
        detail := "topological rank witness failed (directed cycle or rank(src) >= rank(dst))" }),
    (checkFuzzyHazardConfluence dag.nodes dag.edges dag.sharedSourceWells,
      { rule := "fuzzy_dag_unscheduled_hazard_race",
        detail := "conflicting RAW/WAR/WAW operations on a shared well lack causal ordering" }),
    (checkFuzzyDAGHygiene dag.nodes,
      { rule := "fuzzy_dag_hygiene_interlock_fault",
        detail := "step hygiene state violates liquid tip/open-cap, sealed thermal/agitation, or thaw interlock" }),
    (checkFuzzyDAGVolumeAtAlpha alphaPermille dag.nodes dag.edges dag.wells,
      { rule := "fuzzy_dag_volume_bounds_or_parallel_underflow",
        detail := "fuzzy α-cut well volume underflows deadVolNl, overflows capVolNl, or exhausts parallel shared reservoir" }),
    (checkFuzzyTemporalScheduleAtAlpha alphaPermille dag.edges dag.durOf dag.startOf,
      { rule := "fuzzy_dag_temporal_schedule_fault",
        detail := "schedule witness violates α-cut minimum incubation lag or maximum quench deadline" }) ]

def checkFuzzyDAGAtAlpha (alphaPermille : Nat) (dag : FuzzyProtocolDAG) : Option RegimeViolation :=
  firstViolation (fuzzyProtocolDAGChecksAtAlpha alphaPermille dag)

/-- Auto-narrowing transformation clamping fuzzy linguistic spreads to `[coreLo, coreHi]` while
    preserving irreducible hardware metrological tolerances `±pipTolNl`. -/
def narrowFuzzyWellDeltaToCore (d : FuzzyWellDelta) : FuzzyWellDelta :=
  { d with deltaVolNl := clampFuzzyToCore d.deltaVolNl }

def narrowFuzzyNodeToCore (n : FuzzyDagNode) : FuzzyDagNode :=
  { n with
    wellDeltas := n.wellDeltas.map narrowFuzzyWellDeltaToCore
    durationS  := clampFuzzyToCore n.durationS }

def narrowFuzzyEdgeToCore (e : FuzzyDagEdge) : FuzzyDagEdge :=
  { e with
    minLagS    := clampFuzzyToCore e.minLagS
    maxLagSOpt := e.maxLagSOpt.map clampFuzzyToCore }

def narrowFuzzyProtocolDAGToCore (dag : FuzzyProtocolDAG) : FuzzyProtocolDAG :=
  { dag with
    nodes := dag.nodes.map narrowFuzzyNodeToCore
    edges := dag.edges.map narrowFuzzyEdgeToCore }

def fuzzyDagTotalSlackS (nodes : List FuzzyDagNode) : Int :=
  nodes.foldl (fun acc n =>
    let spread : Int := n.durationS.suppHi - n.durationS.suppLo
    if 0 < spread then acc + spread else acc) 0

/-- 4-valued `FuzzyProtocolDAG` verifier with modal sensor firewall and core auto-narrowing. -/
def verifyFuzzyProtocolDAG (dag : FuzzyProtocolDAG) : FuzzyDagVerdict :=
  match findUndischargedModalSensor dag.nodes dag.availableSensors with
  | some (sid, missingSensor) => .epistemicSensorRequired missingSensor sid
  | none =>
    match checkFuzzyDAGAtAlpha 0 dag with
    | none => .necessarilySafe (fuzzyDagTotalSlackS dag.nodes)
    | some supportViol =>
      let narrowed := narrowFuzzyProtocolDAGToCore dag
      match checkFuzzyDAGAtAlpha 0 narrowed with
      | none => .coreSafeNeedsNarrowing supportViol.rule narrowed
      | some coreViol => .necessarilyUnsafe coreViol

/-! ### Machine-Checked Soundness & Boundary Denial Theorems for `FuzzyProtocolDAG` -/

theorem checkFuzzyDAGAtAlpha_none_iff (alphaPermille : Nat) (dag : FuzzyProtocolDAG) :
    checkFuzzyDAGAtAlpha alphaPermille dag = none ↔
      (checkFuzzyDagWellFormed dag = true ∧
       checkTopologicalRank (fuzzyEdgesToSimple dag.edges) dag.rankOf = true ∧
       checkFuzzyHazardConfluence dag.nodes dag.edges dag.sharedSourceWells = true ∧
       checkFuzzyDAGHygiene dag.nodes = true ∧
       checkFuzzyDAGVolumeAtAlpha alphaPermille dag.nodes dag.edges dag.wells = true ∧
       checkFuzzyTemporalScheduleAtAlpha alphaPermille dag.edges dag.durOf dag.startOf = true) := by
  unfold checkFuzzyDAGAtAlpha fuzzyProtocolDAGChecksAtAlpha
  simp only [firstViolation_cons, firstViolation_nil, and_true]

theorem findUndischargedModalSensor_some_of_mem
    (nodes : List FuzzyDagNode) (availableSensors : List String)
    (n : FuzzyDagNode) (sensorId : String)
    (hmem : n ∈ nodes)
    (hreq : n.sensorIdRequired = some sensorId)
    (hmiss : availableSensors.any (fun s => s == sensorId) = false) :
    ∃ sid missingSid, findUndischargedModalSensor nodes availableSensors = some (sid, missingSid) := by
  unfold findUndischargedModalSensor
  induction nodes with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.findSome?_cons]
    cases hhd : findUndischargedModalSensorOnNode availableSensors hd with
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
    | none =>
      cases hmem with
      | head _ =>
        simp [findUndischargedModalSensorOnNode, hreq, hmiss] at hhd
      | tail _ htl => exact ih htl

/-- Theorem 1 (Epistemic Sensor Firewall): Any `FuzzyProtocolDAG` containing a node with an
    undischarged `sensorIdRequired` is unconditionally blocked as `.epistemicSensorRequired`
    and can NEVER return `.necessarilySafe` or `.coreSafeNeedsNarrowing`. -/
theorem fuzzy_dag_missing_sensor_blocked
    (dag : FuzzyProtocolDAG) (n : FuzzyDagNode) (sensorId : String)
    (hmem : n ∈ dag.nodes)
    (hreq : n.sensorIdRequired = some sensorId)
    (hmiss : dag.availableSensors.any (fun s => s == sensorId) = false) :
    ∃ missingSid stepId,
      verifyFuzzyProtocolDAG dag = .epistemicSensorRequired missingSid stepId := by
  unfold verifyFuzzyProtocolDAG
  rcases findUndischargedModalSensor_some_of_mem dag.nodes dag.availableSensors n sensorId hmem hreq hmiss
    with ⟨sid, missingSid, hfind⟩
  rw [hfind]
  exact ⟨missingSid, sid, rfl⟩

/-- Theorem 2 (`0`-Cut Necessity Soundness): Whenever `verifyFuzzyProtocolDAG` returns
    `.necessarilySafe slack`, all modal sensor obligations are discharged and all 6 structural,
    topological, Bernstein hazard-confluence, hygiene, parallel `0`-cut volume, and `0`-cut
    temporal schedule gates hold across the full support envelope. -/
theorem fuzzy_dag_necessarily_safe_sound
    (dag : FuzzyProtocolDAG) {slack : Int}
    (hok : verifyFuzzyProtocolDAG dag = .necessarilySafe slack) :
    checkFuzzyModalSensors dag.nodes dag.availableSensors = true ∧
    checkFuzzyDAGAtAlpha 0 dag = none ∧
    slack = fuzzyDagTotalSlackS dag.nodes := by
  unfold verifyFuzzyProtocolDAG at hok
  cases hsens : findUndischargedModalSensor dag.nodes dag.availableSensors with
  | some pair =>
    rw [hsens] at hok
    contradiction
  | none =>
    rw [hsens] at hok
    cases h0 : checkFuzzyDAGAtAlpha 0 dag with
    | none =>
      rw [h0] at hok
      injection hok with hslack
      refine ⟨?_, rfl, hslack.symm⟩
      simp [checkFuzzyModalSensors, hsens]
    | some sv =>
      rw [h0] at hok
      dsimp only [] at hok
      cases hnar : checkFuzzyDAGAtAlpha 0 (narrowFuzzyProtocolDAGToCore dag) <;>
        (rw [hnar] at hok; contradiction)

/-- Theorem 3 (Core Auto-Narrowing Soundness): Whenever `verifyFuzzyProtocolDAG` returns
    `.coreSafeNeedsNarrowing rule narrowed`, all modal sensor obligations are discharged and
    the narrowed DAG `narrowed = narrowFuzzyProtocolDAGToCore dag` passes full `0`-cut safety
    verification (`checkFuzzyDAGAtAlpha 0 narrowed = none`). -/
theorem fuzzy_dag_narrowing_sound
    (dag : FuzzyProtocolDAG) {rule : String} {narrowed : FuzzyProtocolDAG}
    (hok : verifyFuzzyProtocolDAG dag = .coreSafeNeedsNarrowing rule narrowed) :
    narrowed = narrowFuzzyProtocolDAGToCore dag ∧
    checkFuzzyModalSensors dag.nodes dag.availableSensors = true ∧
    checkFuzzyDAGAtAlpha 0 narrowed = none := by
  unfold verifyFuzzyProtocolDAG at hok
  cases hsens : findUndischargedModalSensor dag.nodes dag.availableSensors with
  | some pair =>
    rw [hsens] at hok
    contradiction
  | none =>
    rw [hsens] at hok
    cases h0 : checkFuzzyDAGAtAlpha 0 dag with
    | none =>
      rw [h0] at hok
      contradiction
    | some sv =>
      rw [h0] at hok
      dsimp only [] at hok
      cases hnar : checkFuzzyDAGAtAlpha 0 (narrowFuzzyProtocolDAGToCore dag) with
      | none =>
        rw [hnar] at hok
        injection hok with _ hdag
        subst hdag
        refine ⟨rfl, ?_, hnar⟩
        simp [checkFuzzyModalSensors, hsens]
      | some cv =>
        rw [hnar] at hok
        contradiction

theorem fuzzyEdgesToSimple_narrow (edges : List FuzzyDagEdge) :
    fuzzyEdgesToSimple (edges.map narrowFuzzyEdgeToCore) = fuzzyEdgesToSimple edges := by
  induction edges with
  | nil => rfl
  | cons hd tl ih =>
    simp [fuzzyEdgesToSimple, narrowFuzzyEdgeToCore]

/-- Boundary denial theorem: Any `FuzzyProtocolDAG` whose edges contain a directed cycle is never
    classified as `.necessarilySafe` or `.coreSafeNeedsNarrowing`. -/
theorem fuzzy_dag_cyclic_denied
    (dag : FuzzyProtocolDAG) (u : Nat)
    (hcycle : DagPath (fuzzyEdgesToSimple dag.edges) u u) :
    (∀ slack, verifyFuzzyProtocolDAG dag ≠ .necessarilySafe slack) ∧
    (∀ rule narrowed, verifyFuzzyProtocolDAG dag ≠ .coreSafeNeedsNarrowing rule narrowed) := by
  constructor
  · intro slack hsafe
    have ⟨_, h0, _⟩ := fuzzy_dag_necessarily_safe_sound dag hsafe
    have hrank := ((checkFuzzyDAGAtAlpha_none_iff 0 dag).mp h0).2.1
    exact topological_rank_irreflexive (fuzzyEdgesToSimple dag.edges) dag.rankOf hrank u hcycle
  · intro rule narrowed hnar
    have ⟨heq, _, h0nar⟩ := fuzzy_dag_narrowing_sound dag hnar
    subst heq
    have hrank := ((checkFuzzyDAGAtAlpha_none_iff 0 (narrowFuzzyProtocolDAGToCore dag)).mp h0nar).2.1
    simp only [narrowFuzzyProtocolDAGToCore, FuzzyProtocolDAG.rankOf] at hrank
    rw [fuzzyEdgesToSimple_narrow] at hrank
    exact topological_rank_irreflexive (fuzzyEdgesToSimple dag.edges) dag.rankOf hrank u hcycle

/-! ### Embedded Lean 4 `fuzzy_dag_protocol` Syntax & Hygienic Macros -/

section FuzzyDagDSL

declare_syntax_cat fdag_qty
syntax "crisp(" term ")"                                   : fdag_qty
syntax "tol(" term:max "+-" term:max ")"                   : fdag_qty
syntax "trap(" term "," term "," term "," term ";" str ")" : fdag_qty
syntax "~" ident                                           : fdag_qty

syntax "fdag_qty%" fdag_qty : term

macro_rules
  | `(fdag_qty% crisp($e))      => `(FuzzyVal.crisp $e)
  | `(fdag_qty% tol($v +- $t))  => `(FuzzyVal.withTol $v $t)
  | `(fdag_qty% trap($a, $b, $c, $d; $lbl)) =>
      `({ suppLo := $a, coreLo := $b, coreHi := $c, suppHi := $d, label := $lbl : FuzzyVal })
  | `(fdag_qty% ~roomTemp)      => `(fuzzyRoomTemp)
  | `(fdag_qty% ~coldRoom)      => `(fuzzyColdRoom)
  | `(fdag_qty% ~onIce)         => `(fuzzyOnIce)
  | `(fdag_qty% ~body37C)       => `(fuzzyBody37C)
  | `(fdag_qty% ~overnight)     => `(fuzzyOvernight)
  | `(fdag_qty% ~brieflyWash)   => `(fuzzyBrieflyWash)
  | `(fdag_qty% ~brieflyDry)    => `(fuzzyBrieflyDry)
  | `(fdag_qty% ~immediately)   => `(fuzzyImmediatelyLag)

macro "fuzzy_dag_protocol "
    "with_wells " "[" ws:term,* "]"
    "with_nodes " "[" ns:term,* "]"
    "with_edges " "[" es:term,* "]"
    "shared_wells " "[" shs:term,* "]"
    "topo_ranks " "[" rks:term,* "]"
    "schedule_starts " "[" sts:term,* "]"
    "mounted_sensors " "[" sns:term,* "]" : term =>
  `({ wells := [ $[$ws],* ]
      nodes := [ $[$ns],* ]
      edges := [ $[$es],* ]
      sharedSourceWells := [ $[$shs],* ]
      rankPairs := [ $[$rks],* ]
      startPairs := [ $[$sts],* ]
      availableSensors := [ $[$sns],* ] : FuzzyProtocolDAG })

end FuzzyDagDSL

/-! ### Compile-Time `#guard` & Non-Vacuity Witnesses for `FuzzyProtocolDAG` -/

private def sampleFuzzySafeDag : FuzzyProtocolDAG :=
  fuzzy_dag_protocol
    with_wells [
      { wellId := 0, initVolNl := 500000, deadVolNl := 20000, capVolNl := 1000000 },
      { wellId := 1, initVolNl := 0,      deadVolNl := 0,     capVolNl := 300000 },
      { wellId := 2, initVolNl := 0,      deadVolNl := 0,     capVolNl := 300000 }
    ]
    with_nodes [
      { stepId := 0, op := .transfer, reads := [0], writes := [1],
        wellDeltas := [
          { wellId := 0, deltaVolNl := fdag_qty% trap(-52000, -50000, -50000, -48000; "~50uL_drain"), pipTolNl := 1000 },
          { wellId := 1, deltaVolNl := fdag_qty% trap(48000, 50000, 50000, 52000; "~50uL_fill"), pipTolNl := 1000 }
        ],
        durationS := fdag_qty% trap(4, 5, 6, 8; "~5s_xfer"),
        hygieneState := .openWithTipThawed },
      { stepId := 1, op := .transfer, reads := [0], writes := [2],
        wellDeltas := [
          { wellId := 0, deltaVolNl := fdag_qty% trap(-52000, -50000, -50000, -48000; "~50uL_drain"), pipTolNl := 1000 },
          { wellId := 2, deltaVolNl := fdag_qty% trap(48000, 50000, 50000, 52000; "~50uL_fill"), pipTolNl := 1000 }
        ],
        durationS := fdag_qty% trap(4, 5, 6, 8; "~5s_xfer"),
        hygieneState := .openWithTipThawed },
      { stepId := 2, op := .measure, reads := [1, 2], writes := [1, 2],
        durationS := fdag_qty% trap(30, 120, 180, 180; "bands_2_to_3_min"),
        hygieneState := .openPassiveThawed,
        sensorIdRequired := some "gel_tray_camera_rgb",
        phenomenonLabel := some "protein_bands_optimal_intensity" }
    ]
    with_edges [
      { src := 0, dst := 2, minLagS := fdag_qty% ~immediately, maxLagSOpt := some (fdag_qty% crisp(40)) },
      { src := 1, dst := 2, minLagS := fdag_qty% ~immediately, maxLagSOpt := some (fdag_qty% crisp(40)) }
    ]
    shared_wells [0]
    topo_ranks [(0, 0), (1, 0), (2, 1)]
    schedule_starts [(0, 0), (1, 0), (2, 25)]
    mounted_sensors ["gel_tray_camera_rgb"]

/-- Parallel reservoir tail-underflow DAG (`Π(Safe) = 1`, `N(Safe) < 1`):
    Reservoir 0 holds `120,000 nL` (`deadVolNl = 20,000 nL`).
    Two parallel transfers each draw `trap(-52000, -45000, -45000, -40000)` (`±1,000 nL` pipTol):
    - At `0`-cut Support (`α = 0‰`), parallel drain is `-53,000 * 2 = -106,000 nL`, leaving `14,000 nL < 20,000 nL`!
    - At `1`-cut Core (`α = 1000‰`), parallel drain is `-46,000 * 2 = -92,000 nL`, leaving `28,000 nL ≥ 20,000 nL`! -/
private def sampleFuzzyCoreSafeParallelDag : FuzzyProtocolDAG :=
  { sampleFuzzySafeDag with
    wells := [
      { wellId := 0, initVolNl := 120000, deadVolNl := 20000, capVolNl := 1000000 },
      { wellId := 1, initVolNl := 0,      deadVolNl := 0,     capVolNl := 300000 },
      { wellId := 2, initVolNl := 0,      deadVolNl := 0,     capVolNl := 300000 }
    ]
    nodes := [
      { stepId := 0, op := .transfer, reads := [0], writes := [1],
        wellDeltas := [
          { wellId := 0, deltaVolNl := fdag_qty% trap(-52000, -45000, -45000, -40000; "~45uL_drain"), pipTolNl := 1000 },
          { wellId := 1, deltaVolNl := fdag_qty% trap(40000, 45000, 45000, 52000; "~45uL_fill"), pipTolNl := 1000 }
        ],
        durationS := fdag_qty% crisp(5),
        hygieneState := .openWithTipThawed },
      { stepId := 1, op := .transfer, reads := [0], writes := [2],
        wellDeltas := [
          { wellId := 0, deltaVolNl := fdag_qty% trap(-52000, -45000, -45000, -40000; "~45uL_drain"), pipTolNl := 1000 },
          { wellId := 2, deltaVolNl := fdag_qty% trap(40000, 45000, 45000, 52000; "~45uL_fill"), pipTolNl := 1000 }
        ],
        durationS := fdag_qty% crisp(5),
        hygieneState := .openWithTipThawed },
      { stepId := 2, op := .measure, reads := [1, 2], writes := [1, 2],
        durationS := fdag_qty% crisp(10),
        hygieneState := .openPassiveThawed }
    ] }

#guard checkFuzzyDagWellFormed sampleFuzzySafeDag == true
#guard checkFuzzyModalSensors sampleFuzzySafeDag.nodes sampleFuzzySafeDag.availableSensors == true
#guard checkFuzzyNodeHygiene ({ stepId := 0, op := .transfer, hygieneState := .openWithTipThawed }) == true
#guard checkFuzzyDAGHygiene sampleFuzzySafeDag.nodes == true
#guard checkFuzzyHazardConfluence sampleFuzzySafeDag.nodes sampleFuzzySafeDag.edges sampleFuzzySafeDag.sharedSourceWells == true
#guard checkFuzzyWellBoundsAtAlpha 0 sampleFuzzySafeDag.nodes sampleFuzzySafeDag.edges ({ wellId := 0, initVolNl := 500000, deadVolNl := 20000, capVolNl := 1000000 }) == true
#guard checkFuzzyDAGVolumeAtAlpha 0 sampleFuzzySafeDag.nodes sampleFuzzySafeDag.edges sampleFuzzySafeDag.wells == true
#guard checkFuzzyEdgeTemporalAtAlpha 0 sampleFuzzySafeDag.durOf sampleFuzzySafeDag.startOf ({ src := 0, dst := 2, minLagS := fdag_qty% ~immediately, maxLagSOpt := some (fdag_qty% crisp(40)) }) == true
#guard checkFuzzyTemporalScheduleAtAlpha 0 sampleFuzzySafeDag.edges sampleFuzzySafeDag.durOf sampleFuzzySafeDag.startOf == true
#guard (checkFuzzyDAGAtAlpha 0 sampleFuzzySafeDag).isNone == true
#guard (match verifyFuzzyProtocolDAG sampleFuzzySafeDag with
        | .necessarilySafe slack => slack == 158
        | _ => false) == true
-- Missing camera sensor triggers epistemicSensorRequired
#guard (match verifyFuzzyProtocolDAG { sampleFuzzySafeDag with availableSensors := [] } with
        | .epistemicSensorRequired sid stepId => sid == "gel_tray_camera_rgb" && stepId == 2
        | _ => false)
-- Parallel shared-reservoir tail underflow triggers coreSafeNeedsNarrowing and auto-narrows cleanly
#guard (match verifyFuzzyProtocolDAG sampleFuzzyCoreSafeParallelDag with
        | .coreSafeNeedsNarrowing rule narrowed =>
            rule == "fuzzy_dag_volume_bounds_or_parallel_underflow" &&
            (checkFuzzyDAGAtAlpha 0 narrowed).isNone
        | _ => false)
-- Even core underflows reservoir (only 80 uL initial, two 45 uL parallel drains) -> necessarilyUnsafe
#guard (match verifyFuzzyProtocolDAG { sampleFuzzyCoreSafeParallelDag with
          wells := [
            { wellId := 0, initVolNl := 80000, deadVolNl := 20000, capVolNl := 1000000 },
            { wellId := 1, initVolNl := 0,     deadVolNl := 0,     capVolNl := 300000 },
            { wellId := 2, initVolNl := 0,     deadVolNl := 0,     capVolNl := 300000 }
          ] } with
        | .necessarilyUnsafe v => v.rule == "fuzzy_dag_volume_bounds_or_parallel_underflow"
        | _ => false)

theorem nonvacuous_fuzzy_dag_four_regimes_witness :
    ∃ (dSafe dCore dSens dUnsafe : FuzzyProtocolDAG),
      (∃ s, verifyFuzzyProtocolDAG dSafe = .necessarilySafe s) ∧
      (∃ r nd, verifyFuzzyProtocolDAG dCore = .coreSafeNeedsNarrowing r nd) ∧
      (∃ sid st, verifyFuzzyProtocolDAG dSens = .epistemicSensorRequired sid st) ∧
      (∃ v, verifyFuzzyProtocolDAG dUnsafe = .necessarilyUnsafe v) :=
  ⟨sampleFuzzySafeDag,
   sampleFuzzyCoreSafeParallelDag,
   { sampleFuzzySafeDag with availableSensors := [] },
   { sampleFuzzyCoreSafeParallelDag with
     wells := [ { wellId := 0, initVolNl := 80000, deadVolNl := 20000, capVolNl := 1000000 },
                { wellId := 1, initVolNl := 0, deadVolNl := 0, capVolNl := 300000 },
                { wellId := 2, initVolNl := 0, deadVolNl := 0, capVolNl := 300000 } ] },
   ⟨158, by decide⟩,
   ⟨"fuzzy_dag_volume_bounds_or_parallel_underflow", narrowFuzzyProtocolDAGToCore sampleFuzzyCoreSafeParallelDag, by decide⟩,
   ⟨"gel_tray_camera_rgb", 2, by decide⟩,
   ⟨{ rule := "fuzzy_dag_volume_bounds_or_parallel_underflow",
      detail := "fuzzy α-cut well volume underflows deadVolNl, overflows capVolNl, or exhausts parallel shared reservoir" }, by decide⟩⟩

end LabVerifyLean

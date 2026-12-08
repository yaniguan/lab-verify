"""Static epistemic & anti-illusion auditor for Lean 4 bio/protocol formalizations.

Inspired by Google DeepMind's ``formal-papers`` quality-assurance standards
(``SKILL.md`` section 3: explicit non-vacuity witnesses and totalization guards),
this module audits ``.lean`` formalizations and wet-lab protocol claims across five
orthogonal dimensions:

  (a) **Genuinely Formalized Deductive Core**:
      Distinguishes inductive conservation laws, finite-sample conformal order-statistic
      bounds, graph/poset acyclicity, Bernstein hazard commutativity, bit-exact
      quantization arithmetic, and algebraic lattices from shallow boolean-flag
      projection lemmas.
  (b) **Shallow Boolean-Oracle Stand-Ins**:
      Detects ``structure`` ``: Bool`` fields routed directly into gate conjunctions
      without algebraic derivation, partitioning them into internal state-machine mode
      bits, external mechanical/cryptographic check bits, and high-illusion-risk
      biological/semantic boolean oracles.
  (c) **Unguarded Totalization Risks**:
      Detects Lean ``Nat`` integer floor division (``/``) and ``Nat`` saturating
      subtraction (``-``) lacking proof hypotheses (``0 < denom``, ``b <= a``) or
      suffering from sub-quantum dilute floor truncation.
  (d) **Non-Vacuity Witness Coverage**:
      Measures ``#guard`` positive/negative witnesses and explicit existential
      ``nonvacuous_*`` joint-hypothesis witnesses against custom ``check*`` gates.
  (e) **Fundamentally Unformalizable Wet-Lab / Bio Boundaries**:
      Classifies protocol claims into ``LEAN_DEDUCTIVE``, ``TACIT_ASSUMPTION_DEPENDENT``,
      and ``EMPIRICAL_WETLAB_ONLY`` so open-world biological/rheological continua are
      routed to wet-lab controls and sensors rather than hallucinated boolean wrappers.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from .lean_gate import strip_lean_comments

# ---------------------------------------------------------------------------
# Epistemic claim classification constants
# ---------------------------------------------------------------------------

LEAN_DEDUCTIVE = "LEAN_DEDUCTIVE"
TACIT_ASSUMPTION_DEPENDENT = "TACIT_ASSUMPTION_DEPENDENT"
EMPIRICAL_WETLAB_ONLY = "EMPIRICAL_WETLAB_ONLY"

EPISTEMIC_STRATA: tuple[str, ...] = (
    LEAN_DEDUCTIVE,
    TACIT_ASSUMPTION_DEPENDENT,
    EMPIRICAL_WETLAB_ONLY,
)

# Boolean-field classification tiers
BOOL_INTERNAL_STATE_BIT = "INTERNAL_STATE_MACHINE_MODE_BIT"
BOOL_MECHANICAL_CERT_BIT = "MECHANICAL_OR_CRYPTO_EXTERNAL_CERTIFICATE"
BOOL_HIGH_ILLUSION_ORACLE = "HIGH_ILLUSION_RISK_BIO_OR_SEMANTIC_ORACLE"

# Theorem deductive depth tiers
THM_GENUINE_DEDUCTIVE = "GENUINE_ALGEBRAIC_OR_INDUCTIVE"
THM_BICONDITIONAL_SPEC = "BICONDITIONAL_GATE_SPEC_EQUIVALENCE"
THM_SHALLOW_BOOL_PROJECTION = "SHALLOW_BOOLEAN_GATE_PROJECTION"
THM_NONVACUITY_OR_COUNTEREXAMPLE = "NONVACUITY_OR_COUNTEREXAMPLE_WITNESS"

# Totalization risk categories
TOT_UNGUARDED_DIV_ZERO = "UNGUARDED_DIV_BY_ZERO"
TOT_FLOOR_TRUNCATION = "FLOOR_DIVISION_TRUNCATION_RISK"
TOT_GUARDED_EXACT_OR_CEIL_DIV = "GUARDED_EXACT_OR_CEILING_DIVISION"
TOT_UNGUARDED_NAT_SUB = "UNGUARDED_NAT_SUBTRACTION"
TOT_GUARDED_NAT_SUB = "GUARDED_NAT_SUBTRACTION"

_INTERNAL_STATE_BOOL_NAMES: frozenset[str] = frozenset(
    {
        "frozen",
        "sealed",
        "hasbuffer",
        "hassample",
        "touchedbuffer",
        "touchedsample",
        "piphasbuf",
        "piphassamp",
        "touchbuf",
        "touchsamp",
        "airdispense",
        "iswaste",
        "isreagentstock",
        "rawaudiosaved",
        "fortraining",
        "commercial",
        "commercialmode",
        "isdirectbuy",
        "seenbefore",
        "isfrontierexception",
        "usedaspointprediction",
        "allowwetdrop",
        "tipattached",
    }
)

_MECHANICAL_CERT_BOOL_NAMES: frozenset[str] = frozenset(
    {
        "hmacauthentic",
        "noncefresh",
        "kernelverified",
        "hassorryoradmit",
        "hasunsafeoraxiom",
        "hasvacuoustruethm",
        "leanproofvalid",
        "parsednonempty",
        "astreadonly",
        "authorizerreadonly",
        "usessystemtables",
        "hasimplicitcrossjoin",
        "httpsonly",
        "noprivateip",
        "spdxknown",
        "inputsfinite",
        "axescalibrated",
        "tipdroppedsensor",
        "sqlandmcpok",
        "humansupervisorsign",
        "oraclefieldstripped",
        "costcomplete",
        "isusdpergram",
        "allleavesinstock",
    }
)

_HIGH_ILLUSION_BIO_OR_SEMANTIC_PATTERNS: tuple[str, ...] = (
    "sterile",
    "viable",
    "viability",
    "folded",
    "enzyme",
    "lysis",
    "rnase",
    "emulsion",
    "meniscus",
    "wicking",
    "homogeneous",
    "firstprinciple",
    "causalmechanism",
    "corescientificverified",
    "poscontrolpassed",
    "negcontrolblankclean",
    "signalaboveactivity",
    "readoutwithinspec",
    "tactileseated",
    "acousticnormal",
    "scorecalibok",
    "hasdiscriminatingexperiment",
    "bottomtracereviewed",
    "analogbottomtraceloaded",
    "microrehearsalpass",
    "toolspecsqueried",
    "twindryruncertified",
    "attributioncertified",
    "contradictedbynewer",
    "schedulewindowsrespected",
    "pregatecertified",
    "bondisacyclic",
    "matchescounterexdbs",
    "matchesgoldresult",
    "runtimepropshold",
)

# Protocol claim classification rules: (pattern, tacit_assumptions / required_oracles)
_EMPIRICAL_WETLAB_RULES: tuple[tuple[re.Pattern[str], str, str], ...] = (
    (
        re.compile(
            r"\b(cell\s+viab\w*|hek\d*|cho\b|jurkat|hela|lysis\s+efficien\w*|transfection|apoptosis|cfu\b|steril\w*)\b",
            re.IGNORECASE,
        ),
        "live_cell_biology_and_membrane_integrity",
        "Trypan-blue / Calcein-AM live-dead cytometry + matched vehicle & positive-lysis control wells (>= 2 biological replicates)",
    ),
    (
        re.compile(
            r"\b(enzyme\s+fold\w*|protein\s+fold\w*|catalytic\s+yield|protein\s+activity|michaelis|k_?cat|denatur\w*|aggrega\w*)\b",
            re.IGNORECASE,
        ),
        "macromolecular_folding_and_catalytic_kinetics",
        "Fluorometric / spectrophotometric activity progression curve against denatured-enzyme blank & reference standard",
    ),
    (
        re.compile(
            r"\b(rnase|dnase|nuclease\s+degrad\w*|off[- ]target\s+cleavage|crispr\s+efficien\w*|pcr\s+amplification\s+yield|primer\s+dimer)\b",
            re.IGNORECASE,
        ),
        "nucleic_acid_degradation_and_hybridization_kinetics",
        "Capillary electrophoresis (Bioanalyzer/TapeStation) RIN / amplicon band check + no-template control (NTC)",
    ),
    (
        re.compile(
            r"\b(bo\s*<\s*5|low[- ]bond|capillary\s+pin\w*|meniscus\s+pin\w*|384[- ]well\s+meniscus|1536[- ]well|contact[- ]angle\s+hysteresis)\b",
            re.IGNORECASE,
        ),
        "low_bond_number_capillary_free_surface_continua",
        "Optical meniscus / capacitive liquid-level sensing (cLLD) + gravimetric microbalance check at Bo < 5",
    ),
    (
        re.compile(
            r"\b(glycerol\w*\s+wick\w*|tip[- ]exterior\s+wick\w*|viscous\s+droplet|emulsion|coalescen\w*|phase[- ]separat\w*|foaming|bubble\s+nucleat\w*|cavitation)\b",
            re.IGNORECASE,
        ),
        "multiphase_non_newtonian_rheology_and_wetting",
        "In-line pipette pressure-trace aspiration diagnostics + gravimetric dispense verification",
    ),
    (
        re.compile(
            r"\b(polymorph|xrd\s+phase|ghost[- ]peak|antibody\s+cross[- ]reactiv\w*|ic50|ec50|binding\s+affinit\w*|k_?d\b|solubility\s+yield)\b",
            re.IGNORECASE,
        ),
        "open_world_chemical_phase_or_binding_affinity",
        "Orthogonal analytical characterization (LC-MS / 1H-NMR / Raman / SPR) with precursor overlap < threshold",
    ),
)

_TACIT_ASSUMPTION_RULES: tuple[tuple[re.Pattern[str], list[str]], ...] = (
    (
        re.compile(
            r"\b(serial\s+dilut\w*|concentration\s+monoton\w*|uniform\s+mix\w*|\bmix\b.*\bstrokes?\b|\bmix\b.*\breps?\b|aliquot\s+concentration)\b",
            re.IGNORECASE,
        ),
        [
            "Homogeneous well concentration achieved after >= 3 pipette mix strokes (zero stratification)",
            "Ideal dilute-solution volume additivity (excess volume of mixing dV_mix approx 0)",
            "Calibrated piston volumetric accuracy within tolerance across [pipMin, pipMax]",
        ],
    ),
    (
        re.compile(
            r"\b(seal\w*.*incubat\w*|incubat\w*.*\b(8\d|9\d)\s*c\b|evaporation\s+guard|thermal\s+cycl\w*|\brt\b|room\s+temperature)\b",
            re.IGNORECASE,
        ),
        [
            "Vapor-tight plate seal integrity with zero pinhole edge leakage during >= 80 C heating",
            "Uniform thermal-block well-to-well heat transfer and controlled ambient RT (22 +- 3 C)",
        ],
    ),
    (
        re.compile(
            r"\b(pendulum[- ]slosh|slosh\s+bound|lateral\s+accel\w*|swept[- ]segment\s+clearance|obstacle\s+clearance)\b",
            re.IGNORECASE,
        ),
        [
            "Macro-well gravity-dominated regime (Bond number Bo >= 5) where linear inviscid flat-meniscus model holds",
            "Rigid calibrated labware geometry matching CAD AABB within < 0.5 mm seating tolerance",
        ],
    ),
    (
        re.compile(
            r"\b(conformal\s+prediction|conformal\s+rank|split[- ]conformal|knn\s+trust)\b",
            re.IGNORECASE,
        ),
        [
            "Finite-sample exchangeability between calibration molecules/claims and deployment queries within tau_dist",
        ],
    ),
)

_DEDUCTIVE_LEAN_RULES: tuple[tuple[re.Pattern[str], str], ...] = (
    (
        re.compile(
            r"\b(dag\b|topological|acyclic\w*|bernstein|raw/war/waw|hazard\s+commut\w*|precedence|bellman[- ]ford|sweep[- ]line|mutual\s+exclusion)\b",
            re.IGNORECASE,
        ),
        "Finite graph / poset acyclicity, Bernstein hazard independence, and temporal interval algebra",
    ),
    (
        re.compile(
            r"\b(volume\s+conservation|liquid\s+conservation|well\s+capacity|dead[- ]volume|tip\s+lifecycle|pick_?up_?tip|drop_?tip|tip[- ]rack\s+depletion)\b",
            re.IGNORECASE,
        ),
        "Discrete fixed-point volume accounting, capacity inequalities, and finite-state tip automaton",
    ),
    (
        re.compile(
            r"\b(heavy[- ]atom\s+conservation|stoichiometr\w*|elemental\s+balance|si\s+unit|dimensional\s+analysis|spdx\s+license\s+lattice|splitguard)\b",
            re.IGNORECASE,
        ),
        "Exact integer vector conservation, dimensional group algebra, and finite distributive lattice theory",
    ),
    (
        re.compile(
            r"\b(int4|nibble\s+pack\w*|two's[- ]complement|sequence\s+pack\w*|block[- ]diagonal\s+attention|nonce\s+fresh\w*|epoch\s+fresh\w*)\b",
            re.IGNORECASE,
        ),
        "Bit-exact finite machine arithmetic, interval disjointness, and replay-counter state transitions",
    ),
)


# ---------------------------------------------------------------------------
# Audit dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DeductiveTheoremFinding:
    file: str
    line: int
    name: str
    classification: str
    subcategory: str
    has_universal_quantifier: bool
    uses_induction_or_recursion: bool
    uses_arithmetic_or_order_solver: bool
    summary: str


@dataclass(frozen=True)
class BooleanOracleFinding:
    file: str
    line: int
    structure_name: str
    field_name: str
    tier: str
    used_in_gate_conjunction: bool
    rationale: str


@dataclass(frozen=True)
class TotalizationRiskFinding:
    file: str
    line: int
    enclosing_decl: str
    operator: str
    category: str
    is_unguarded_risk: bool
    snippet: str
    remediation: str


@dataclass(frozen=True)
class NonVacuityCoverage:
    guard_count: int
    positive_guard_count: int
    negative_guard_count: int
    explicit_nonvacuity_theorems: list[str]
    custom_gate_functions: list[str]
    gates_with_positive_witness: list[str]
    gates_missing_positive_witness: list[str]
    witness_coverage_ratio: float


@dataclass(frozen=True)
class ProtocolClaimClassification:
    claim_text: str
    epistemic_stratum: str
    domain_category: str
    formalizable_in_lean: bool
    tacit_assumptions: list[str] = field(default_factory=list)
    required_empirical_oracle: str | None = None
    rationale: str = ""


@dataclass
class LeanFileAuditReport:
    path: str
    line_count: int
    theorem_count: int
    genuine_deductive_count: int
    biconditional_spec_count: int
    shallow_boolean_projection_count: int
    witness_or_counterexample_thm_count: int
    structure_count: int
    bool_field_count: int
    high_illusion_bool_oracle_count: int
    mechanical_cert_bool_count: int
    internal_state_bool_count: int
    totalization_point_count: int
    unguarded_totalization_risk_count: int
    non_vacuity: NonVacuityCoverage
    theorems: list[DeductiveTheoremFinding]
    boolean_fields: list[BooleanOracleFinding]
    totalization_findings: list[TotalizationRiskFinding]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


# ---------------------------------------------------------------------------
# Lean 4 line-preserving comment stripper & block parsers
# ---------------------------------------------------------------------------


def _strip_comments_preserve_lines(source: str) -> list[str]:
    """Strip Lean comments and string interiors while preserving exact 1-based line alignment."""
    stripped = strip_lean_comments(source)
    return stripped.splitlines()


_TOP_DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|example|#guard|#print)\b"
    r"(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?"
)


@dataclass
class _DeclBlock:
    kind: str
    name: str
    start_line: int
    end_line: int
    lines: list[str]

    @property
    def text(self) -> str:
        return "\n".join(self.lines)


def _extract_decl_blocks(clean_lines: Sequence[str]) -> list[_DeclBlock]:
    """Partition comment-stripped Lean lines into top-level declaration blocks."""
    blocks: list[_DeclBlock] = []
    current: _DeclBlock | None = None
    non_empty_indents = [
        len(ln) - len(ln.lstrip(" "))
        for ln in clean_lines
        if ln.strip()
    ]
    base_indent = min(non_empty_indents) if non_empty_indents else 0

    for idx, line in enumerate(clean_lines, start=1):
        stripped = line.strip()
        if not stripped:
            if current is not None:
                current.lines.append(line)
                current.end_line = idx
            continue

        if stripped.startswith(("namespace ", "section", "end", "open ", "import ")):
            if current is not None:
                blocks.append(current)
                current = None
            continue

        m = _TOP_DECL_START_RE.match(line)
        # Top-level declarations start within base_indent..base_indent+2
        indent = len(line) - len(line.lstrip(" "))
        if m is not None and indent <= base_indent + 2:
            if current is not None:
                blocks.append(current)
            kind = m.group(1)
            name = m.group(2) or f"<{kind}@L{idx}>"
            current = _DeclBlock(
                kind=kind,
                name=name,
                start_line=idx,
                end_line=idx,
                lines=[line],
            )
        elif current is not None:
            current.lines.append(line)
            current.end_line = idx

    if current is not None:
        blocks.append(current)
    return blocks


def _split_signature_and_proof(block_text: str) -> tuple[str, str]:
    """Split a Lean theorem/def block at its declaration-level `:=` (outside `{}`, `()`, `[]`)."""
    by_m = re.search(r":=\s*by\b", block_text)
    if by_m is not None:
        return block_text[: by_m.start()], block_text[by_m.start() + 2 :]

    depth = 0
    i = 0
    n = len(block_text)
    while i < n - 1:
        ch = block_text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and block_text[i : i + 2] == ":=":
            # Skip `let x := ...` inside theorem statements
            prefix_line = block_text[:i].rsplit("\n", 1)[-1]
            if not re.search(r"\blet\b", prefix_line):
                return block_text[:i], block_text[i + 2 :]
        i += 1

    idx = block_text.rfind(":=")
    if idx == -1:
        return block_text, ""
    return block_text[:idx], block_text[idx + 2 :]


def _split_header_and_type(sig: str) -> tuple[str, str]:
    """Split a Lean declaration signature at its top-level `:` (depth 0, ignoring `:=`)."""
    depth = 0
    i = 0
    n = len(sig)
    while i < n:
        ch = sig[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and (i + 1 >= n or sig[i + 1] != "="):
            return sig[:i], sig[i + 1 :]
        i += 1
    return sig, ""


# ---------------------------------------------------------------------------
# (a) Deductive Core vs Shallow Boolean Projection Classifier
# ---------------------------------------------------------------------------


def _classify_theorem_block(file_label: str, blk: _DeclBlock) -> DeductiveTheoremFinding:
    sig, body = _split_signature_and_proof(blk.text)
    full = blk.text
    lower_name = blk.name.lower()

    header_before_colon, concl_type = _split_header_and_type(sig)
    has_decl_params = bool(re.search(r"[\(\{][^)\}]*:\s*[^)\}]*[\)\}]", header_before_colon))
    has_univ_params = has_decl_params or ("∀" in concl_type and not re.search(r"\blet\b", concl_type))
    uses_ground_decide_only = (
        not has_decl_params
        and re.fullmatch(r"\s*(?:by\s+)?(?:decide|rfl)\s*", body) is not None
    )

    is_existential_witness = (
        "nonvacuous" in lower_name
        or "witness" in lower_name
        or "counterexample" in lower_name
        or (
            not has_decl_params
            and re.search(r"^\s*(?:let\s+[^∃]+)?∃\b", concl_type) is not None
        )
    )

    uses_induction = bool(
        re.search(r"\binduction\b", body)
        or (blk.name and re.search(rf"\b{re.escape(blk.name)}\b", body))
    )
    uses_arith_or_order = bool(
        re.search(
            r"\b(omega|Nat\.div_add_mod|Nat\.mod_lt|Nat\.mul_|Nat\.div_|Int\.mul_|"
            r"UInt8|shiftRight|shiftLeft|&&&|\|\|\||sumAtoms|totalWellsVol|totalWellsSolute|"
            r"conformalRank|halfStepSweepUM|nearestGridIndex|distributeTotalAspirated|"
            r"packIntoContext|sumSliceLens|sumMemoryTokens|moved_scaled_solute_le_source)\b",
            full,
        )
    )
    uses_graph_or_lattice = bool(
        re.search(
            r"\b(dagEdgeSatisfied|pairDisjointOK|allPairsDisjoint|slicesDisjoint|"
            r"listsDisjoint|splitGuard|bandOutsideSpeech|slotsValidAndDistinct|"
            r"LicenseClass\.conj|LicenseClass\.disj|effectiveLicense|sweepLine|"
            r"allowBlockDiagAttn|findWell_update_ne|mem_updateWell)\b",
            full,
        )
    )
    is_iff_spec = ("↔" in sig) and ("_iff" in lower_name or "soundness" in lower_name)

    if is_existential_witness or uses_ground_decide_only:
        subcat = (
            "counterexample_proof"
            if ("counterexample" in lower_name or "trap" in lower_name or "spike" in lower_name)
            else "non_vacuity_witness"
        )
        return DeductiveTheoremFinding(
            file=file_label,
            line=blk.start_line,
            name=blk.name,
            classification=THM_NONVACUITY_OR_COUNTEREXAMPLE,
            subcategory=subcat,
            has_universal_quantifier=has_univ_params,
            uses_induction_or_recursion=uses_induction,
            uses_arithmetic_or_order_solver=uses_arith_or_order,
            summary="Concrete machine-checked joint-hypothesis witness or counterexample",
        )

    if uses_induction:
        subcat = (
            "conservation_law"
            if any(k in lower_name for k in ("conserv", "sum", "budget", "deplet"))
            else "inductive_invariant"
        )
        return DeductiveTheoremFinding(
            file=file_label,
            line=blk.start_line,
            name=blk.name,
            classification=THM_GENUINE_DEDUCTIVE,
            subcategory=subcat,
            has_universal_quantifier=True,
            uses_induction_or_recursion=True,
            uses_arithmetic_or_order_solver=uses_arith_or_order,
            summary="Structural induction establishing unbounded multi-step invariant or conservation law",
        )

    if uses_arith_or_order or uses_graph_or_lattice:
        if any(k in lower_name for k in ("conserv", "underflow", "overflow", "capacity", "budget")):
            subcat = "conservation_law"
        elif uses_graph_or_lattice:
            subcat = "graph_poset_interval_or_lattice"
        else:
            subcat = "order_statistic_or_fixed_point_algebra"
        return DeductiveTheoremFinding(
            file=file_label,
            line=blk.start_line,
            name=blk.name,
            classification=THM_GENUINE_DEDUCTIVE,
            subcategory=subcat,
            has_universal_quantifier=has_univ_params,
            uses_induction_or_recursion=False,
            uses_arithmetic_or_order_solver=uses_arith_or_order,
            summary="Non-trivial arithmetic, order-statistic, interval/DAG, or lattice deduction",
        )

    # Check if the theorem has `<` or `≤` or `+` or `*` relational reasoning in its signature
    has_numeric_rel_in_sig = bool(re.search(r"(<|≤|≥|>|\+|\*)", sig.replace("→", " ").replace("↔", " ")))
    if has_numeric_rel_in_sig and not re.search(r"=\s*(true|false)\b", sig):
        return DeductiveTheoremFinding(
            file=file_label,
            line=blk.start_line,
            name=blk.name,
            classification=THM_GENUINE_DEDUCTIVE,
            subcategory="relational_boundary_theorem",
            has_universal_quantifier=has_univ_params,
            uses_induction_or_recursion=False,
            uses_arithmetic_or_order_solver=True,
            summary="Quantitative inequality boundary deduction",
        )

    if is_iff_spec:
        return DeductiveTheoremFinding(
            file=file_label,
            line=blk.start_line,
            name=blk.name,
            classification=THM_BICONDITIONAL_SPEC,
            subcategory="biconditional_spec_equivalence",
            has_universal_quantifier=has_univ_params,
            uses_induction_or_recursion=False,
            uses_arithmetic_or_order_solver=False,
            summary="Executable Bool checker <-> declarative Prop specification equivalence",
        )

    # Check if this is an epistemic meta-theorem over inductive ADTs (e.g. classifyProtocolClaim)
    if re.search(r"\bcases\b", body) and not re.search(r"firstViolation", full):
        return DeductiveTheoremFinding(
            file=file_label,
            line=blk.start_line,
            name=blk.name,
            classification=THM_GENUINE_DEDUCTIVE,
            subcategory="adt_epistemic_or_state_partition",
            has_universal_quantifier=has_univ_params,
            uses_induction_or_recursion=False,
            uses_arithmetic_or_order_solver=False,
            summary="Case-exhaustive algebraic data type partition / state-transition theorem",
        )

    return DeductiveTheoremFinding(
        file=file_label,
        line=blk.start_line,
        name=blk.name,
        classification=THM_SHALLOW_BOOL_PROJECTION,
        subcategory="boolean_flag_gate_projection",
        has_universal_quantifier=has_univ_params,
        uses_induction_or_recursion=False,
        uses_arithmetic_or_order_solver=False,
        summary="Projects or negates pre-computed `: Bool` struct field(s) through `firstViolation` conjunction",
    )


# ---------------------------------------------------------------------------
# (b) Shallow Boolean-Oracle Stand-In Detector
# ---------------------------------------------------------------------------

_STRUCT_FIELD_RE = re.compile(
    r"^\s*([A-Za-z_][A-Za-z0-9_']*)\s*:\s*Bool(?:\s*:=\s*(?:true|false))?\s*$"
)


def _classify_bool_field(field_name: str) -> tuple[str, str]:
    norm = field_name.lower()
    if norm in _INTERNAL_STATE_BOOL_NAMES:
        return (
            BOOL_INTERNAL_STATE_BIT,
            "Discrete automaton / configuration mode bit tracked by internal state transitions",
        )
    if any(pat in norm for pat in _HIGH_ILLUSION_BIO_OR_SEMANTIC_PATTERNS):
        return (
            BOOL_HIGH_ILLUSION_ORACLE,
            "Open-world biological, physical, or semantic oracle passed as raw `: Bool`; Lean proves conjunction projection, not empirical truth",
        )
    if norm in _MECHANICAL_CERT_BOOL_NAMES:
        return (
            BOOL_MECHANICAL_CERT_BIT,
            "Boolean summary of an external deterministic/cryptographic check (sound iff populated by trusted mechanical verifier, never by LLM)",
        )
    return (
        BOOL_HIGH_ILLUSION_ORACLE,
        "Uninterpreted `: Bool` assumption field crossing the FFI boundary without internal algebraic derivation in Lean",
    )


def _audit_boolean_fields(
    file_label: str,
    blocks: Sequence[_DeclBlock],
    full_stripped_source: str,
) -> list[BooleanOracleFinding]:
    findings: list[BooleanOracleFinding] = []
    def_texts = "\n".join(b.text for b in blocks if b.kind in {"def", "abbrev"})

    for blk in blocks:
        if blk.kind != "structure":
            continue
        for offset, line in enumerate(blk.lines):
            m = _STRUCT_FIELD_RE.match(line)
            if m is None:
                continue
            fname = m.group(1)
            line_no = blk.start_line + offset
            used_in_gate = bool(re.search(rf"\.\s*{re.escape(fname)}\b", def_texts))
            tier, rationale = _classify_bool_field(fname)
            findings.append(
                BooleanOracleFinding(
                    file=file_label,
                    line=line_no,
                    structure_name=blk.name,
                    field_name=fname,
                    tier=tier,
                    used_in_gate_conjunction=used_in_gate and (
                        "firstViolation" in full_stripped_source or "&&" in def_texts
                    ),
                    rationale=rationale,
                )
            )
    return findings


# ---------------------------------------------------------------------------
# (c) Unguarded Totalization Risk Detector (`/` and `Nat` `-`)
# ---------------------------------------------------------------------------

_INT_TYPE_DECL_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*:\s*Int\b")


def _collect_int_typed_fields(blocks: Sequence[_DeclBlock]) -> set[str]:
    int_fields: set[str] = set()
    for blk in blocks:
        for m in _INT_TYPE_DECL_RE.finditer(blk.text):
            int_fields.add(m.group(1))
    return int_fields


def _audit_totalization_points(
    file_label: str,
    blocks: Sequence[_DeclBlock],
) -> list[TotalizationRiskFinding]:
    findings: list[TotalizationRiskFinding] = []
    int_fields = _collect_int_typed_fields(blocks)

    for blk in blocks:
        if blk.kind not in {"def", "abbrev"}:
            continue
        sig, _ = _split_signature_and_proof(blk.text)
        has_pos_proof_param = bool(
            re.search(r"0\s*<\s*[A-Za-z0-9_.']+", sig)
            or re.search(r"[A-Za-z0-9_.']+\s*≠\s*0", sig)
        )
        has_le_proof_param = bool(
            re.search(r"[A-Za-z0-9_.']+\s*(?:\+\s*[A-Za-z0-9_.']+\s*)?[≤<]\s*[A-Za-z0-9_.']+", sig)
        )
        tracks_mod_remainder = "%" in blk.text

        for offset, line in enumerate(blk.lines):
            line_no = blk.start_line + offset
            stripped = line.strip()
            if not stripped:
                continue

            # 1. Check division `/` (excluding `/-`, `-/`, `/--`)
            for div_m in re.finditer(r"(?<![/-])/ (?=[A-Za-z0-9_(])|(?<![/-])/(?=[A-Za-z0-9_(])", line):
                rhs = line[div_m.end() :].strip()
                rhs_tok_m = re.match(r"\(?([A-Za-z0-9_.']+)", rhs)
                rhs_tok = rhs_tok_m.group(1) if rhs_tok_m else ""
                is_const_pos = rhs_tok.isdigit() and int(rhs_tok) > 0

                has_runtime_zero_branch = bool(
                    re.search(r"\bif\b[^:\n]*(?:==\s*0|=\s*0)\b", blk.text)
                )
                is_ceiling_formula = bool(
                    re.search(r"\+\s*(?:\d+|2\s*\*\s*\w+|\w+)\s*(?:-\s*1)?\s*\)\s*/", line)
                )

                if is_const_pos:
                    if is_ceiling_formula:
                        cat = TOT_GUARDED_EXACT_OR_CEIL_DIV
                        is_risk = False
                        rem = "Constant positive denominator with outward ceiling rounding"
                    else:
                        cat = TOT_FLOOR_TRUNCATION
                        is_risk = False
                        rem = "Constant positive denominator avoids `/ 0`, though floor rounding truncates fractional permille"
                elif has_pos_proof_param:
                    cat = TOT_GUARDED_EXACT_OR_CEIL_DIV
                    is_risk = not tracks_mod_remainder and not is_ceiling_formula
                    rem = (
                        "Statically guarded by `0 < denom` proof obligation and `%` remainder accounting"
                        if not is_risk
                        else "Guarded against `/ 0` by `0 < denom`, but verify remainder truncation"
                    )
                elif has_runtime_zero_branch:
                    if is_ceiling_formula:
                        cat = TOT_GUARDED_EXACT_OR_CEIL_DIV
                        is_risk = False
                        rem = "Zero-denominator guarded by runtime `if == 0` branch with conservative ceiling numerator"
                    else:
                        cat = TOT_FLOOR_TRUNCATION
                        is_risk = True
                        rem = (
                            "Runtime `if == 0 then 0` relies on totalized fallback AND `Nat` floor division "
                            "`(solute * v) / vol` silently zeroes out dilute sub-quantum transfers (`solute * v < vol`)"
                        )
                else:
                    cat = TOT_UNGUARDED_DIV_ZERO
                    is_risk = True
                    rem = (
                        "Unguarded `Nat` division relies on Lean's totalization `x / 0 = 0`; "
                        "add proof parameter `h_pos : 0 < denom` or explicit `Option`/`Except` return"
                    )

                findings.append(
                    TotalizationRiskFinding(
                        file=file_label,
                        line=line_no,
                        enclosing_decl=blk.name,
                        operator="/",
                        category=cat,
                        is_unguarded_risk=is_risk,
                        snippet=stripped,
                        remediation=rem,
                    )
                )

            # 2. Check binary subtraction `-` on `Nat` (ignore `->`, `-15000` unary negative literals, `Int` fields)
            for sub_m in re.finditer(r"([A-Za-z0-9_.)']+)\s+-\s+([A-Za-z0-9_.(']+)", line):
                lhs_raw = sub_m.group(1).strip("()")
                rhs_raw = sub_m.group(2).strip("()")
                lhs_field = lhs_raw.split(".")[-1]
                rhs_field = rhs_raw.split(".")[-1]
                if lhs_field in int_fields or rhs_field in int_fields or ": Int" in blk.text:
                    continue

                has_local_le_branch = bool(
                    re.search(
                        rf"\b(?:if\b[^\n]*(?:≤|<=|<|>)|{re.escape(rhs_field)}\s*≤\s*{re.escape(lhs_field)})",
                        blk.text,
                    )
                )
                if has_le_proof_param or has_local_le_branch:
                    findings.append(
                        TotalizationRiskFinding(
                            file=file_label,
                            line=line_no,
                            enclosing_decl=blk.name,
                            operator="Nat.sub (-)",
                            category=TOT_GUARDED_NAT_SUB,
                            is_unguarded_risk=False,
                            snippet=stripped,
                            remediation="Guarded by local inequality branch or `<=` proof obligation preventing `Nat.sub` saturation",
                        )
                    )
                else:
                    findings.append(
                        TotalizationRiskFinding(
                            file=file_label,
                            line=line_no,
                            enclosing_decl=blk.name,
                            operator="Nat.sub (-)",
                            category=TOT_UNGUARDED_NAT_SUB,
                            is_unguarded_risk=True,
                            snippet=stripped,
                            remediation=(
                                f"`{lhs_raw} - {rhs_raw}` on `Nat` silently truncates to `0` when `{lhs_raw} < {rhs_raw}` "
                                "if invoked without an enclosing `<=` proof obligation"
                            ),
                        )
                    )

    return findings


# ---------------------------------------------------------------------------
# (d) Non-Vacuity Witness Coverage Auditor (DeepMind `formal-papers` §3)
# ---------------------------------------------------------------------------


def _audit_non_vacuity(
    blocks: Sequence[_DeclBlock],
    theorems: Sequence[DeductiveTheoremFinding],
    extra_witness_sources: Sequence[str] = (),
) -> NonVacuityCoverage:
    guard_blocks = [b for b in blocks if b.kind == "#guard"]
    extra_clean = "\n".join(strip_lean_comments(src) for src in extra_witness_sources)
    extra_guards = [
        ln.strip()
        for ln in extra_clean.splitlines()
        if ln.strip().startswith("#guard ")
    ]

    all_guard_texts = [b.text for b in guard_blocks] + extra_guards
    pos_guards = 0
    neg_guards = 0
    for gtxt in all_guard_texts:
        if any(
            tok in gtxt
            for tok in (".isNone == true", ".isNone", ".isOk == true", ".allow", "== true")
        ) and ".isSome" not in gtxt and "!= " not in gtxt and "hasRehearsalErrRule" not in gtxt:
            pos_guards += 1
        elif any(tok in gtxt for tok in (".isSome", ".block", ".safeHold", "== false", "== 0", "ErrRule")):
            neg_guards += 1
        else:
            pos_guards += 1

    explicit_nonvac_thms = [
        t.name
        for t in theorems
        if t.classification == THM_NONVACUITY_OR_COUNTEREXAMPLE
        and "nonvacuous" in t.name.lower()
    ]

    custom_gates = [
        b.name
        for b in blocks
        if b.kind == "def"
        and (
            b.name.startswith("check")
            or b.name.startswith("classify")
            or b.name.startswith("attribute")
            or b.name.startswith("verify")
        )
    ]

    combined_witness_corpus = (
        "\n".join(all_guard_texts)
        + "\n"
        + "\n".join(
            b.text
            for b in blocks
            if b.kind in {"theorem", "lemma", "example"}
            and ("nonvacuous" in b.name.lower() or "witness" in b.name.lower())
        )
        + "\n"
        + extra_clean
    )

    covered_gates: list[str] = []
    missing_gates: list[str] = []
    for gname in custom_gates:
        # Either directly exercised in a witness/#guard or invoked inside `verifyCycle`/`checkAllStaticGates`
        direct = re.search(rf"\b{re.escape(gname)}\b", combined_witness_corpus) is not None
        via_cycle = (
            re.search(r"\bverifyCycle\b", combined_witness_corpus) is not None
            and any(
                b.kind == "def"
                and b.name in {"checkAllStaticGates", "verifyCycle"}
                and re.search(rf"\b{re.escape(gname)}\b", b.text) is not None
                for b in blocks
            )
        )
        if direct or via_cycle:
            covered_gates.append(gname)
        else:
            missing_gates.append(gname)

    ratio = (
        round(len(covered_gates) / len(custom_gates), 4)
        if custom_gates
        else (1.0 if (all_guard_texts or explicit_nonvac_thms) else 0.0)
    )

    return NonVacuityCoverage(
        guard_count=len(guard_blocks),
        positive_guard_count=pos_guards,
        negative_guard_count=neg_guards,
        explicit_nonvacuity_theorems=explicit_nonvac_thms,
        custom_gate_functions=custom_gates,
        gates_with_positive_witness=covered_gates,
        gates_missing_positive_witness=missing_gates,
        witness_coverage_ratio=ratio,
    )


# ---------------------------------------------------------------------------
# Public File & Directory Audit Entrypoints
# ---------------------------------------------------------------------------


def audit_lean_source(
    source: str,
    *,
    file_label: str = "<memory>.lean",
    extra_witness_sources: Sequence[str] = (),
) -> LeanFileAuditReport:
    """Run the 4-part DeepMind `formal-papers`-inspired static audit on a Lean 4 file."""
    raw_lines = source.splitlines()
    clean_lines = _strip_comments_preserve_lines(source)
    stripped_full = "\n".join(clean_lines)
    blocks = _extract_decl_blocks(clean_lines)

    theorems = [
        _classify_theorem_block(file_label, b)
        for b in blocks
        if b.kind in {"theorem", "lemma"}
    ]
    bool_findings = _audit_boolean_fields(file_label, blocks, stripped_full)
    tot_findings = _audit_totalization_points(file_label, blocks)
    non_vac = _audit_non_vacuity(blocks, theorems, extra_witness_sources=extra_witness_sources)

    struct_count = sum(1 for b in blocks if b.kind == "structure")
    genuine_cnt = sum(1 for t in theorems if t.classification == THM_GENUINE_DEDUCTIVE)
    bicond_cnt = sum(1 for t in theorems if t.classification == THM_BICONDITIONAL_SPEC)
    shallow_cnt = sum(1 for t in theorems if t.classification == THM_SHALLOW_BOOL_PROJECTION)
    witness_cnt = sum(
        1 for t in theorems if t.classification == THM_NONVACUITY_OR_COUNTEREXAMPLE
    )

    high_bool_cnt = sum(1 for b in bool_findings if b.tier == BOOL_HIGH_ILLUSION_ORACLE)
    mech_bool_cnt = sum(1 for b in bool_findings if b.tier == BOOL_MECHANICAL_CERT_BIT)
    state_bool_cnt = sum(1 for b in bool_findings if b.tier == BOOL_INTERNAL_STATE_BIT)
    unguarded_tot_cnt = sum(1 for t in tot_findings if t.is_unguarded_risk)

    return LeanFileAuditReport(
        path=file_label,
        line_count=len(raw_lines),
        theorem_count=len(theorems),
        genuine_deductive_count=genuine_cnt,
        biconditional_spec_count=bicond_cnt,
        shallow_boolean_projection_count=shallow_cnt,
        witness_or_counterexample_thm_count=witness_cnt,
        structure_count=struct_count,
        bool_field_count=len(bool_findings),
        high_illusion_bool_oracle_count=high_bool_cnt,
        mechanical_cert_bool_count=mech_bool_cnt,
        internal_state_bool_count=state_bool_cnt,
        totalization_point_count=len(tot_findings),
        unguarded_totalization_risk_count=unguarded_tot_cnt,
        non_vacuity=non_vac,
        theorems=theorems,
        boolean_fields=bool_findings,
        totalization_findings=tot_findings,
    )


def audit_lean_path(target: str | Path) -> dict[str, Any]:
    """Audit a single `.lean` file or all `.lean` files recursively inside a directory."""
    p = Path(target).resolve()
    if p.is_file():
        files = [p]
        base = p.parent
    elif p.is_dir():
        files = sorted(
            f for f in p.rglob("*.lean") if ".lake" not in f.parts
        )
        base = p
    else:
        raise FileNotFoundError(f"Lean path does not exist: {target}")

    sources = {f: f.read_text(encoding="utf-8") for f in files}
    reports: list[LeanFileAuditReport] = []
    for f in files:
        other_sources = [txt for k, txt in sources.items() if k != f]
        rel = str(f.relative_to(base)).replace("\\", "/") if f != base else f.name
        reports.append(
            audit_lean_source(
                sources[f],
                file_label=rel,
                extra_witness_sources=other_sources,
            )
        )

    summary = {
        "target": str(p),
        "file_count": len(reports),
        "total_lines": sum(r.line_count for r in reports),
        "theorem_count": sum(r.theorem_count for r in reports),
        "genuine_deductive_count": sum(r.genuine_deductive_count for r in reports),
        "biconditional_spec_count": sum(r.biconditional_spec_count for r in reports),
        "shallow_boolean_projection_count": sum(
            r.shallow_boolean_projection_count for r in reports
        ),
        "witness_or_counterexample_thm_count": sum(
            r.witness_or_counterexample_thm_count for r in reports
        ),
        "bool_field_count": sum(r.bool_field_count for r in reports),
        "high_illusion_bool_oracle_count": sum(
            r.high_illusion_bool_oracle_count for r in reports
        ),
        "mechanical_cert_bool_count": sum(
            r.mechanical_cert_bool_count for r in reports
        ),
        "internal_state_bool_count": sum(
            r.internal_state_bool_count for r in reports
        ),
        "totalization_point_count": sum(r.totalization_point_count for r in reports),
        "unguarded_totalization_risk_count": sum(
            r.unguarded_totalization_risk_count for r in reports
        ),
        "total_guards": sum(r.non_vacuity.guard_count for r in reports),
        "explicit_nonvacuity_theorems": [
            thm
            for r in reports
            for thm in r.non_vacuity.explicit_nonvacuity_theorems
        ],
    }
    return {
        "schema_version": "lab-verify-formalization-audit/v1",
        "summary": summary,
        "files": [r.to_dict() for r in reports],
    }


# ---------------------------------------------------------------------------
# (e) Epistemic Protocol Claim Classifier
# ---------------------------------------------------------------------------


def classify_protocol_claim(claim_text: str) -> ProtocolClaimClassification:
    """Classify a protocol verification claim into its honest epistemic stratum.

    Priority order is conservative (fail-closed against formalization illusions):
      1. Any open-world biological, kinetic, thermodynamic, or low-Bond-number (`Bo < 5`)
         multiphase continuum dependency -> ``EMPIRICAL_WETLAB_ONLY``.
      2. Physical liquid-handling, thermal, slosh, or conformal-exchangeability steps whose
         discrete model relies on benchtop idealizations -> ``TACIT_ASSUMPTION_DEPENDENT``.
      3. Closed-world discrete accounting, graph/DAG acyclicity, Bernstein hazards,
         stoichiometric integer conservation, bit-exact arithmetic -> ``LEAN_DEDUCTIVE``.
    """
    clean = " ".join(claim_text.strip().split())
    if not clean:
        raise ValueError("claim_text must be non-empty")

    for regex, domain_cat, oracle_spec in _EMPIRICAL_WETLAB_RULES:
        if regex.search(clean):
            return ProtocolClaimClassification(
                claim_text=clean,
                epistemic_stratum=EMPIRICAL_WETLAB_ONLY,
                domain_category=domain_cat,
                formalizable_in_lean=False,
                tacit_assumptions=[],
                required_empirical_oracle=oracle_spec,
                rationale=(
                    "Depends on open-world biological kinetics or multi-phase continuum physics "
                    "lacking a closed-world finite axiomatization; cannot produce deductive Lean "
                    "kernel truth without a post-execution EmpiricalReadoutCertificate."
                ),
            )

    matched_assumptions: list[str] = []
    for regex, assumptions in _TACIT_ASSUMPTION_RULES:
        if regex.search(clean):
            for item in assumptions:
                if item not in matched_assumptions:
                    matched_assumptions.append(item)

    if matched_assumptions:
        return ProtocolClaimClassification(
            claim_text=clean,
            epistemic_stratum=TACIT_ASSUMPTION_DEPENDENT,
            domain_category="idealized_physical_or_statistical_bridge",
            formalizable_in_lean=True,
            tacit_assumptions=matched_assumptions,
            required_empirical_oracle=None,
            rationale=(
                "Discrete mathematical skeleton is verifiable in Lean 4, but physical benchtop "
                "validity holds conditionally on explicit mixing, sealing, macro-gravity, or "
                "exchangeability assumptions."
            ),
        )

    for regex, rationale in _DEDUCTIVE_LEAN_RULES:
        if regex.search(clean):
            return ProtocolClaimClassification(
                claim_text=clean,
                epistemic_stratum=LEAN_DEDUCTIVE,
                domain_category="closed_world_discrete_deductive_invariant",
                formalizable_in_lean=True,
                tacit_assumptions=[],
                required_empirical_oracle=None,
                rationale=rationale,
            )

    # Default fail-safe: unrecognized wet-lab assertions require explicit assumption review
    return ProtocolClaimClassification(
        claim_text=clean,
        epistemic_stratum=TACIT_ASSUMPTION_DEPENDENT,
        domain_category="unclassified_protocol_assertion",
        formalizable_in_lean=False,
        tacit_assumptions=[
            "Domain-specific physical/chemical preconditions must be surfaced before formalization"
        ],
        required_empirical_oracle="Manual experimental control review",
        rationale="Claim does not match a closed-world discrete invariant; fail-closed against unverified formalization.",
    )


def audit_protocol_claims(claims: Sequence[str]) -> dict[str, Any]:
    """Classify a batch of protocol claims across the 3 epistemic strata."""
    classified = [classify_protocol_claim(c) for c in claims if c.strip()]
    counts = {s: 0 for s in EPISTEMIC_STRATA}
    for item in classified:
        counts[item.epistemic_stratum] += 1
    return {
        "total_claims": len(classified),
        "stratum_counts": counts,
        "claims": [asdict(item) for item in classified],
    }


DEFAULT_DEMO_PROTOCOL_CLAIMS: tuple[str, ...] = (
    "Protocol DAG topological rank tau(u) < tau(v) and Bernstein RAW/WAR/WAW hazard freedom across vessel accesses.",
    "Discrete pipette volume conservation, well capacity bounds, and tip pick_up_tip / drop_tip state machine.",
    "Serial dilution concentration monotonicity across 8 plate rows with 3 pipette mix strokes per transfer.",
    "Open-meniscus linear pendulum-slosh lateral acceleration cap across 96-well plate transport.",
    "HEK293T cell viability >= 90% and lysis efficiency after detergent buffer addition.",
    "Capillary meniscus pinning and droplet spill absence in 1536-well microplates at low-Bond Bo < 5.",
    "80% glycerol tip-exterior wicking and ambient RNase degradation during RNA extraction.",
)


# ---------------------------------------------------------------------------
# CLI Entrypoint (`python -m lab_verify.formalization_audit`)
# ---------------------------------------------------------------------------


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m lab_verify.formalization_audit",
        description=(
            "Audit Lean 4 protocol formalizations for genuine deductive depth, "
            "shallow boolean-oracle wrappers, unguarded totalizations, non-vacuity "
            "witnesses, and unformalizable wet-lab bio boundaries."
        ),
    )
    repo_root = Path(__file__).resolve().parents[2]
    default_target = repo_root / "lean_epistemic" / "EpistemicBoundary.lean"
    parser.add_argument(
        "--lean-path",
        type=Path,
        default=default_target,
        help="Path to a .lean file or directory of .lean files to audit.",
    )
    parser.add_argument(
        "--claim",
        action="append",
        default=[],
        help="Protocol claim string to classify (may be passed multiple times).",
    )
    parser.add_argument(
        "--demo-claims",
        action="store_true",
        help="Include built-in representative wet-lab protocol claims across all 3 strata.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit full machine-readable JSON audit output.",
    )
    parser.add_argument(
        "--fail-on-unguarded-totalization",
        action="store_true",
        help="Exit non-zero if any unguarded `/` or `Nat.sub` totalization risk is detected.",
    )
    args = parser.parse_args(argv)

    lean_report = audit_lean_path(args.lean_path)
    claims_to_run = list(args.claim)
    if args.demo_claims or not claims_to_run:
        claims_to_run.extend(DEFAULT_DEMO_PROTOCOL_CLAIMS)
    claim_report = audit_protocol_claims(claims_to_run)

    payload = {
        **lean_report,
        "protocol_claim_partition": claim_report,
    }

    if args.json:
        print(json.dumps(payload, indent=2))
    else:
        s = lean_report["summary"]
        print(f"=== Lean 4 Formalization Epistemic Audit: {s['target']} ===")
        print(
            f"Files: {s['file_count']} | Lines: {s['total_lines']} | Theorems: {s['theorem_count']}"
        )
        print(
            f"  Genuine Deductive Theorems      : {s['genuine_deductive_count']}\n"
            f"  Biconditional Spec Equivalences : {s['biconditional_spec_count']}\n"
            f"  Shallow Boolean Projections     : {s['shallow_boolean_projection_count']}\n"
            f"  Non-Vacuity / Counterex Thms    : {s['witness_or_counterexample_thm_count']}"
        )
        print(
            f"  Struct `: Bool` Fields          : {s['bool_field_count']} "
            f"(high-illusion={s['high_illusion_bool_oracle_count']}, "
            f"mechanical-cert={s['mechanical_cert_bool_count']}, "
            f"state-bit={s['internal_state_bool_count']})"
        )
        print(
            f"  Totalization Points (`/`, `-`)  : {s['totalization_point_count']} "
            f"(unguarded-risk={s['unguarded_totalization_risk_count']})"
        )
        print(
            f"  Compile-Time `#guard`s          : {s['total_guards']} | "
            f"Explicit Non-Vacuity Thms: {len(s['explicit_nonvacuity_theorems'])}"
        )
        print("\n=== Protocol Claim 3-Way Epistemic Partition ===")
        for stratum, cnt in claim_report["stratum_counts"].items():
            print(f"  {stratum:28s}: {cnt}")

    if (
        args.fail_on_unguarded_totalization
        and lean_report["summary"]["unguarded_totalization_risk_count"] > 0
    ):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

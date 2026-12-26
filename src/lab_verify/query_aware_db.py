"""Query-aware distinguishing subsets anchored on gold-query literals (issue #46).

The random subsets in `distinguishing_db` sample the anchor table (`patients`) uniformly, so a gold
query pinned to one patient (`subject_id = 10016810`) sees that patient in a 5% subset with
probability ~0.05; when the patient is absent, gold and mutant both return empty and the subset
carries no information. This module builds, per gold query:

1. A seeded random base subset (exactly as in `distinguishing_db`), plus every row reachable from
   the anchor rows that the query's literal key predicates select (`subject_id = N`,
   `hadm_id = N`, `itemid IN (...)`, `label = '...'`, ...). Predicates that match many anchors
   (e.g. a lab label) contribute a seeded sample of `max_sampled_anchors` anchors instead.
2. The base subset's NULL / tie / date perturbations re-applied to the anchored rows, with NULLs
   placed preferentially on columns the query guards with `IS [NOT] NULL`.
3. Two query-driven perturbations:
   - `boundary`: for each `col OP literal` in the query, set `col` to the literal exactly on a few
     anchored rows (preferring rows that already satisfy the query's equality literals), so
     `>=` vs `>` and dropped conjuncts are witnessed;
   - `case`: for each `col = 'string'`, rewrite another reachable row's `col` to a case variant of
     the literal, so `=` vs case-insensitive `LIKE` is witnessed.

One slot (`unanchored`) keeps the plain random subset, because a pinned patient being absent is
itself a witness (e.g. `COUNT(*) > 0` vs `COUNT(*) >= 0`).

The result is a list of read-only in-memory SQLite connections usable as `counterexample_cons`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import random
import sqlite3
import time
from typing import Any, Callable, Iterable, Mapping, Sequence

import sqlglot
from sqlglot import exp

from .distinguishing_db import (
    BUG_OPERATORS,
    BugOperator,
    DatabaseSnapshot,
    TableSnapshot,
    _NUM_TYPE_RE,
    _INT_TYPE_RE,
    _TS_TYPE_RE,
    _default_anchor,
    _dictionary_tables,
    _mutable_columns,
    _pk_col,
    _Rate,
    build_counterexample_subset,
    DEFAULT_DATE_BOUNDARIES,
    distinguishes,
    mutate_gold_sql,
)
from .sql_gate import lock_connection_readonly

QUERY_PERTURBATION_KINDS: tuple[str, ...] = ("unanchored", "null", "tie", "date", "boundary", "case")

# Slot 0 stays the plain random subset without anchored rows (`unanchored`): when the pinned patient
# is absent, existence checks such as `COUNT(*) > 0` vs `COUNT(*) >= 0` differ, and anchoring would
# hide that witness. The other slots anchor on the query literals.
QUERY_AWARE_GATE_SUBSET_SPECS: tuple[tuple[int, tuple[str, ...]], ...] = (
    (0, ("unanchored",)),
    (1, ("null",)),
    (2, ("tie", "case")),
    (3, ("date", "boundary")),
    (4, ("null", "tie", "date", "boundary", "case")),
)


def query_aware_oracle_specs(n: int = 20, *, base_seed: int = 2000) -> list[tuple[int, tuple[str, ...]]]:
    """Seeds disjoint from the gate (0-4) and the random oracle (1000+), same 5 perturbation mixes."""
    mixes = [p for _, p in QUERY_AWARE_GATE_SUBSET_SPECS]
    return [(base_seed + i, tuple(mixes[i % len(mixes)])) for i in range(n)]


# ---------------------------------------------------------------------------
# Literal extraction
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class QueryLiterals:
    """Column/literal facts read from one gold query (column names are lowercased, unqualified)."""

    tables: frozenset[str] = frozenset()
    equalities: tuple[tuple[str, Any], ...] = ()  # col = lit, col IN (lit, ...)
    comparisons: tuple[tuple[str, str, Any], ...] = ()  # (col, op, lit), literal on the right
    string_equalities: tuple[tuple[str, str], ...] = ()
    null_tested: frozenset[str] = frozenset()
    columns: frozenset[str] | None = frozenset()  # every referenced column; None if `*` is selected
    order_columns: frozenset[str] = frozenset()  # columns under ORDER BY, MIN or MAX (tie targets)


_FLIP = {exp.GT: "<", exp.GTE: "<=", exp.LT: ">", exp.LTE: ">="}
_OP = {exp.GT: ">", exp.GTE: ">=", exp.LT: "<", exp.LTE: "<="}


def _literal_value(node: exp.Expression) -> Any:
    if isinstance(node, exp.Neg) and isinstance(node.this, exp.Literal) and not node.this.is_string:
        val = _literal_value(node.this)
        return None if val is None else -val
    if not isinstance(node, exp.Literal):
        return None
    if node.is_string:
        return str(node.this)
    text = str(node.this)
    try:
        return int(text)
    except ValueError:
        try:
            return float(text)
        except ValueError:
            return None


def extract_query_literals(sql: str) -> QueryLiterals:
    """Collect equality, comparison, string-equality and NULL-test literals from `sql`."""
    try:
        tree = sqlglot.parse_one(sql, read="sqlite")
    except sqlglot.errors.ParseError:
        return QueryLiterals()
    tables = frozenset(t.name.lower() for t in tree.find_all(exp.Table) if t.name)
    eqs: list[tuple[str, Any]] = []
    cmps: list[tuple[str, str, Any]] = []
    strs: list[tuple[str, str]] = []
    nulls: set[str] = set()
    for node in tree.walk():
        if isinstance(node, exp.EQ):
            col, lit = node.this, node.expression
            if not isinstance(col, exp.Column):
                col, lit = lit, col
            val = _literal_value(lit) if isinstance(col, exp.Column) else None
            if val is not None:
                eqs.append((col.name.lower(), val))
                if isinstance(val, str):
                    strs.append((col.name.lower(), val))
        elif isinstance(node, exp.In) and isinstance(node.this, exp.Column):
            for e in node.expressions:
                val = _literal_value(e)
                if val is not None:
                    eqs.append((node.this.name.lower(), val))
        elif type(node) in _OP:
            if isinstance(node.this, exp.Column):
                val = _literal_value(node.expression)
                if val is not None:
                    cmps.append((node.this.name.lower(), _OP[type(node)], val))
            elif isinstance(node.expression, exp.Column):
                val = _literal_value(node.this)
                if val is not None:
                    cmps.append((node.expression.name.lower(), _FLIP[type(node)], val))
        elif isinstance(node, exp.Is) and isinstance(node.expression, exp.Null) and isinstance(node.this, exp.Column):
            nulls.add(node.this.name.lower())
    return QueryLiterals(
        tables=tables,
        equalities=tuple(dict.fromkeys(eqs)),
        comparisons=tuple(dict.fromkeys(cmps)),
        string_equalities=tuple(dict.fromkeys(strs)),
        null_tested=frozenset(nulls),
        columns=None if any(isinstance(n, exp.Star) for n in tree.walk()) and not any(
            isinstance(n, exp.Count) and isinstance(n.this, exp.Star) for n in tree.walk()
        ) else frozenset(c.name.lower() for c in tree.find_all(exp.Column)),
        order_columns=frozenset(
            c.name.lower()
            for n in tree.find_all(exp.Order, exp.Min, exp.Max)
            for c in n.find_all(exp.Column)
        ),
    )


# ---------------------------------------------------------------------------
# Snapshot indexes and anchor closure
# ---------------------------------------------------------------------------


@dataclass
class SnapshotIndex:
    """Lookups over a `DatabaseSnapshot`: `(table, column) -> value -> row indices`, the anchor rows
    each row hangs off, and per-anchor FK closures. All are built lazily and cached."""

    snap: DatabaseSnapshot
    anchor: str = ""
    dictionaries: set[str] = field(default_factory=set)
    _idx: dict[tuple[str, str], dict[Any, list[int]]] = field(default_factory=dict)
    _row_anchors: dict[str, list[frozenset[int]]] = field(default_factory=dict)
    _anchor_closure: dict[int, dict[str, list[int]]] = field(default_factory=dict)
    _anchor_sets: dict[str, "_QueryAnchors"] = field(default_factory=dict)

    def __post_init__(self) -> None:
        self.anchor = self.anchor or _default_anchor(self.snap)
        self.dictionaries = _dictionary_tables(self.snap, self.anchor)

    def lookup(self, table: str, col: str, value: Any) -> list[int]:
        key = (table, col)
        if key not in self._idx:
            t = self.snap.tables[table]
            ci = t.columns.index(col)
            index: dict[Any, list[int]] = {}
            for i, row in enumerate(t.rows):
                index.setdefault(row[ci], []).append(i)
            self._idx[key] = index
        return self._idx[key].get(value, [])

    def column_owner_tables(self, col: str, restrict: Iterable[str] | None = None) -> list[str]:
        allowed = None if restrict is None else set(restrict)
        out = []
        for name, t in self.snap.tables.items():
            if allowed is not None and name.lower() not in allowed:
                continue
            if any(c.lower() == col for c in t.columns):
                out.append(name)
        return out

    def real_col(self, table: str, col: str) -> str:
        return next(c for c in self.snap.tables[table].columns if c.lower() == col)

    def row_anchors(self, table: str) -> list[frozenset[int]]:
        """For every row of `table`, the anchor rows reached by following non-dictionary FKs up."""
        if table in self._row_anchors:
            return self._row_anchors[table]
        t = self.snap.tables[table]
        if table == self.anchor:
            out = [frozenset((i,)) for i in range(len(t.rows))]
        else:
            out = []
            parents = [
                (t.columns.index(from_col), ref_table, ref_col)
                for from_col, refs in t.fks.items()
                for ref_table, ref_col in refs
                if ref_table not in self.dictionaries and ref_table != table
            ]
            parent_maps = {(rt, rc): self.row_anchors(rt) for _, rt, rc in parents}
            for row in t.rows:
                acc: set[int] = set()
                for ci, rt, rc in parents:
                    pmap = parent_maps[(rt, rc)]
                    for j in self.lookup(rt, rc, row[ci]):
                        acc |= pmap[j]
                out.append(frozenset(acc))
        self._row_anchors[table] = out
        return out

    def anchors_of(self, table: str, rows: Iterable[int]) -> set[int]:
        """Anchor row indices reached by following FKs upward from `rows` of `table`."""
        ra = self.row_anchors(table)
        out: set[int] = set()
        for i in rows:
            out |= ra[i]
        return out

    def children_of_dictionary(self, table: str, rows: Iterable[int]) -> dict[str, list[int]]:
        """Rows in FK child tables that reference the given dictionary rows."""
        t = self.snap.tables[table]
        rows = list(rows)
        out: dict[str, list[int]] = {}
        for child in self.snap.tables.values():
            for from_col, refs in child.fks.items():
                for ref_table, ref_col in refs:
                    if ref_table != table:
                        continue
                    ci = t.columns.index(ref_col)
                    for i in rows:
                        out.setdefault(child.name, []).extend(self.lookup(child.name, from_col, t.rows[i][ci]))
        return out

    def anchor_closure(self, anchor_row: int) -> dict[str, list[int]]:
        """Rows kept by the `subset_rows` keep rule when only `anchor_row` is sampled, plus the
        dictionary rows they reference."""
        if anchor_row in self._anchor_closure:
            return self._anchor_closure[anchor_row]
        snap = self.snap
        kept: dict[str, list[int]] = {self.anchor: [anchor_row]}
        kept_values: dict[tuple[str, str], set[Any]] = {}

        def remember(t: TableSnapshot, idxs: list[int]) -> None:
            for ci, col in enumerate(t.columns):
                kept_values[(t.name, col)] = {t.rows[i][ci] for i in idxs}

        remember(snap.tables[self.anchor], kept[self.anchor])
        needed: dict[tuple[str, str], set[Any]] = {}
        for name in snap.order:
            t = snap.tables[name]
            if name == self.anchor or name in self.dictionaries or not t.fks:
                continue
            checks: list[tuple[int, list[set[Any]]]] = []
            for from_col, refs in t.fks.items():
                live = [r for r in refs if r[0] not in self.dictionaries]
                if live:
                    checks.append((t.columns.index(from_col), [kept_values.get(r, set()) for r in live]))
            if not checks:
                continue
            ra = self.row_anchors(name)
            cand = [i for i in range(len(t.rows)) if anchor_row in ra[i]]
            sel = [i for i in cand if all(any(t.rows[i][ci] in s for s in sets) for ci, sets in checks)]
            kept[name] = sel
            remember(t, sel)
            for from_col, refs in t.fks.items():
                ci = t.columns.index(from_col)
                for ref in refs:
                    if ref[0] in self.dictionaries:
                        needed.setdefault(ref, set()).update(t.rows[i][ci] for i in sel)
        for (tbl, col), vals in needed.items():
            rows: set[int] = set(kept.get(tbl, []))
            for v in vals:
                rows.update(self.lookup(tbl, col, v))
            kept[tbl] = sorted(rows)
        self._anchor_closure[anchor_row] = kept
        return kept

    def required_tables(self, tables: Iterable[str]) -> set[str]:
        """`tables` plus every table they reach through FKs (parents must exist for FK consistency)."""
        out: set[str] = set()
        stack = [n for n in self.snap.tables if n.lower() in {x.lower() for x in tables}]
        while stack:
            name = stack.pop()
            if name in out:
                continue
            out.add(name)
            for refs in self.snap.tables[name].fks.values():
                stack.extend(rt for rt, _ in refs if rt not in out)
        return out

    def query_anchors(self, sql: str, *, max_pinned_anchors: int) -> "_QueryAnchors":
        key = f"{max_pinned_anchors}\0{sql}"
        if key not in self._anchor_sets:
            self._anchor_sets[key] = _resolve_query_anchors(self, sql, max_pinned_anchors=max_pinned_anchors)
        return self._anchor_sets[key]


@dataclass(frozen=True)
class _QueryAnchors:
    literals: QueryLiterals
    pinned: frozenset[int]
    broad: tuple[tuple[int, ...], ...]  # anchors of predicates too broad to pin; sampled per seed
    literal_rows: Mapping[str, frozenset[int]]
    tables: frozenset[str]  # tables to materialize: query tables + their FK ancestors + dictionaries


def _resolve_query_anchors(index: SnapshotIndex, sql: str, *, max_pinned_anchors: int) -> _QueryAnchors:
    lits = extract_query_literals(sql)
    pinned: set[int] = set()
    broad: list[tuple[int, ...]] = []
    literal_rows: dict[str, set[int]] = {}
    for col, val in lits.equalities:
        for table in index.column_owner_tables(col, lits.tables | {index.anchor.lower()}):
            hits = index.lookup(table, index.real_col(table, col), val)
            if not hits:
                continue
            if table in index.dictionaries:
                literal_rows.setdefault(table, set()).update(hits)
                anchors: set[int] = set()
                for child, rows in index.children_of_dictionary(table, hits).items():
                    anchors |= index.anchors_of(child, rows)
            else:
                anchors = index.anchors_of(table, hits)
            if not anchors:
                continue
            if len(anchors) <= max_pinned_anchors:
                pinned |= anchors
            else:
                broad.append(tuple(sorted(anchors)))
    tables = index.required_tables(lits.tables)
    return _QueryAnchors(
        literals=lits,
        pinned=frozenset(pinned),
        broad=tuple(dict.fromkeys(broad)),
        literal_rows={k: frozenset(v) for k, v in literal_rows.items()},
        tables=frozenset(tables),
    )


@dataclass(frozen=True)
class QueryFocus:
    """Rows the query-aware subset adds and perturbs for one gold query."""

    literals: QueryLiterals
    pinned_anchors: frozenset[int]
    sampled_anchors: frozenset[int]
    rows: Mapping[str, Sequence[int]]  # table -> snapshot row indices (anchored closure + literal rows)


def resolve_query_focus(
    index: SnapshotIndex,
    sql: str,
    *,
    seed: int,
    max_pinned_anchors: int = 3,
    max_sampled_anchors: int = 2,
) -> QueryFocus:
    """Map the literal predicates of `sql` to anchor rows and their FK closure.

    A predicate that selects at most `max_pinned_anchors` anchors (patient / admission ids) pins
    all of them; broader ones (`label = 'glucose'`) share a `seed`-dependent sample of at most
    `max_sampled_anchors` anchors, so different subsets see different matching patients. Only tables the
    query reads, their FK ancestors, and the dictionary rows they reference are included.
    """
    qa = index.query_anchors(sql, max_pinned_anchors=max_pinned_anchors)
    rng = random.Random(f"anchor:{seed}")
    sampled: set[int] = set()
    # One anchor per broad predicate (round robin) until `max_sampled_anchors` are chosen.
    pools = [list(c) for c in qa.broad]
    while pools and len(sampled) < max_sampled_anchors:
        for pool in pools:
            free = [a for a in pool if a not in sampled and a not in qa.pinned]
            if free and len(sampled) < max_sampled_anchors:
                sampled.add(rng.choice(free))
        pools = [p for p in pools if any(a not in sampled and a not in qa.pinned for a in p)]
    rows: dict[str, set[int]] = {}
    for a in sorted(qa.pinned | sampled):
        for table, idxs in index.anchor_closure(a).items():
            if table in qa.tables:
                rows.setdefault(table, set()).update(idxs)
    for table, idxs in qa.literal_rows.items():
        rows.setdefault(table, set()).update(idxs)
    return QueryFocus(
        literals=qa.literals,
        pinned_anchors=qa.pinned,
        sampled_anchors=frozenset(sampled - qa.pinned),
        rows={k: sorted(v) for k, v in rows.items() if v},
    )


# ---------------------------------------------------------------------------
# Focused perturbations
# ---------------------------------------------------------------------------


def _focus_pks(snap: DatabaseSnapshot, focus: QueryFocus) -> dict[str, list[Any]]:
    """Primary keys of the anchored rows in tables the query reads (only those can change its result)."""
    out: dict[str, list[Any]] = {}
    for name, idxs in focus.rows.items():
        if name.lower() not in focus.literals.tables:
            continue
        t = snap.tables[name]
        pk = _pk_col(t)
        if pk is None:
            continue
        ci = t.columns.index(pk)
        out[name] = [t.rows[i][ci] for i in idxs]
    return out


def _chunks(keys: Sequence[Any], n: int = 500) -> Iterable[Sequence[Any]]:
    for i in range(0, len(keys), n):
        yield keys[i : i + n]


def _focus_nulls(
    con: sqlite3.Connection,
    snap: DatabaseSnapshot,
    pks: Mapping[str, Sequence[Any]],
    focus: QueryFocus,
    rng: random.Random,
    *,
    rate: float = 0.2,
    guarded_rate: float = 0.5,
) -> int:
    changed = 0
    for name, keys in pks.items():
        t = snap.tables[name]
        pk = _pk_col(t)
        for i in _safe_columns(snap, t, focus.literals.columns):
            if t.notnull[i]:
                continue
            col = t.columns[i]
            r = guarded_rate if col.lower() in focus.literals.null_tested else rate
            pick = [(k,) for k in keys if rng.random() < r]
            con.executemany(f'UPDATE "{name}" SET "{col}" = NULL WHERE "{pk}" = ?', pick)
            changed += len(pick)
    return changed


def _focus_ties(
    con: sqlite3.Connection,
    snap: DatabaseSnapshot,
    pks: Mapping[str, Sequence[Any]],
    focus: QueryFocus,
    rng: random.Random,
) -> int:
    changed = 0
    for name, keys in pks.items():
        t = snap.tables[name]
        pk = _pk_col(t)
        group_col = next(iter(sorted(t.fks)), None)
        if group_col is None or len(keys) < 3:
            continue
        for i in _safe_columns(snap, t, focus.literals.order_columns):
            ctype = t.col_types[i]
            if not (_NUM_TYPE_RE.search(ctype) or _TS_TYPE_RE.search(ctype) or _INT_TYPE_RE.search(ctype)):
                continue
            col = t.columns[i]
            groups: dict[Any, list[tuple[Any, Any]]] = {}
            for chunk in _chunks(list(keys)):
                ph = ", ".join("?" for _ in chunk)
                for g, k, v in con.execute(
                    f'SELECT "{group_col}", "{pk}", "{col}" FROM "{name}" '
                    f'WHERE "{pk}" IN ({ph}) AND "{col}" IS NOT NULL',
                    tuple(chunk),
                ):
                    groups.setdefault(g, []).append((k, v))
            updates: list[tuple[Any, Any]] = []
            for g in sorted(groups, key=repr):
                members = sorted(groups[g], key=lambda m: repr(m[0]))
                if len(members) < 3:
                    continue
                hi = max(members, key=lambda m: (m[1], m[0]))
                lo = min(members, key=lambda m: (m[1], m[0]))
                others = [m for m in members if m[0] not in (hi[0], lo[0])]
                if len(others) >= 2:
                    a, b = rng.sample(others, 2)
                    updates += [(hi[1], a[0]), (lo[1], b[0])]
            con.executemany(f'UPDATE "{name}" SET "{col}" = ? WHERE "{pk}" = ?', updates)
            changed += len(updates)
    return changed


def _focus_dates(
    con: sqlite3.Connection,
    snap: DatabaseSnapshot,
    pks: Mapping[str, Sequence[Any]],
    focus: QueryFocus,
    rng: random.Random,
    *,
    rate: float = 0.2,
    boundaries: Sequence[str] = DEFAULT_DATE_BOUNDARIES,
) -> int:
    changed = 0
    for name, keys in pks.items():
        t = snap.tables[name]
        pk = _pk_col(t)
        for i in _safe_columns(snap, t, focus.literals.columns):
            if not _TS_TYPE_RE.search(t.col_types[i]):
                continue
            col = t.columns[i]
            updates = [(rng.choice(boundaries), k) for k in keys if rng.random() < rate]
            con.executemany(f'UPDATE "{name}" SET "{col}" = ? WHERE "{pk}" = ?', updates)
            changed += len(updates)
    return changed


def _safe_columns(snap: DatabaseSnapshot, t: TableSnapshot, used: frozenset[str] | None = None) -> list[int]:
    """`_mutable_columns` minus columns other tables reference (e.g. `d_icd_diagnoses.icd_code`),
    so focused edits never orphan FK children; restricted to `used` column names when given."""
    referenced = {col for refs in (x.fks.values() for x in snap.tables.values()) for r in refs for tbl, col in r if tbl == t.name}
    return [
        i
        for i in _mutable_columns(t)
        if t.columns[i] not in referenced and (used is None or t.columns[i].lower() in used)
    ]


def _value_cols(snap: DatabaseSnapshot, t: TableSnapshot) -> dict[str, int]:
    return {t.columns[i].lower(): i for i in _safe_columns(snap, t)}


def _best_matching_rows(
    t: TableSnapshot, idxs: Sequence[int], lits: QueryLiterals, *, skip_col: str
) -> list[int]:
    """Rows of `idxs` matching the most of the query's equality literals on `t` (other than
    `skip_col`), so edits land on rows the query actually reads (e.g. the pinned admission)."""
    lowered = [c.lower() for c in t.columns]
    eq_by_col: dict[int, set[Any]] = {}
    for col, val in lits.equalities:
        if col != skip_col and col in lowered:
            eq_by_col.setdefault(lowered.index(col), set()).add(val)

    def score(i: int) -> int:
        return sum(t.rows[i][ci] in vals for ci, vals in eq_by_col.items())

    best = max((score(i) for i in idxs), default=0)
    return [i for i in idxs if score(i) == best]


def _focus_boundaries(
    con: sqlite3.Connection,
    snap: DatabaseSnapshot,
    focus: QueryFocus,
    rng: random.Random,
    *,
    rows_per_literal: int = 3,
) -> int:
    """Set `col` to the literal exactly on a few anchored rows for each `col OP literal`."""
    changed = 0
    for col, _op, val in focus.literals.comparisons:
        for name, idxs in focus.rows.items():
            t = snap.tables[name]
            pk = _pk_col(t)
            vcols = _value_cols(snap, t)
            if pk is None or col not in vcols or name.lower() not in focus.literals.tables:
                continue
            ci_pk = t.columns.index(pk)
            pool = _best_matching_rows(t, idxs, focus.literals, skip_col=col)
            pick = rng.sample(pool, min(rows_per_literal, len(pool)))
            con.executemany(
                f'UPDATE "{name}" SET "{t.columns[vcols[col]]}" = ? WHERE "{pk}" = ?',
                [(val, t.rows[i][ci_pk]) for i in pick],
            )
            changed += len(pick)
    return changed


def _case_variant(s: str) -> str | None:
    for v in (s.upper(), s.lower(), s.swapcase()):
        if v != s:
            return v
    return None


def _focus_case_variants(
    con: sqlite3.Connection,
    snap: DatabaseSnapshot,
    focus: QueryFocus,
    rng: random.Random,
    *,
    rows_per_literal: int = 2,
) -> int:
    """Rewrite another reachable row's `col` to a case variant of each `col = 'literal'`."""
    changed = 0
    for col, val in focus.literals.string_equalities:
        variant = _case_variant(val)
        if variant is None:
            continue
        for name, idxs in focus.rows.items():
            t = snap.tables[name]
            pk = _pk_col(t)
            vcols = _value_cols(snap, t)
            if pk is None or col not in vcols or name.lower() not in focus.literals.tables:
                continue
            ci, ci_pk = vcols[col], t.columns.index(pk)
            pool = [i for i in idxs if isinstance(t.rows[i][ci], str) and t.rows[i][ci] != val]
            pool = _best_matching_rows(t, pool, focus.literals, skip_col=col)
            pick = rng.sample(pool, min(rows_per_literal, len(pool)))
            for i in pick:
                try:
                    con.execute(f'UPDATE "{name}" SET "{t.columns[ci]}" = ? WHERE "{pk}" = ?', (variant, t.rows[i][ci_pk]))
                    changed += 1
                except sqlite3.IntegrityError:
                    continue
    return changed


# ---------------------------------------------------------------------------
# Building per-query subsets
# ---------------------------------------------------------------------------


class QueryAwareSubsetBuilder:
    """Build per-gold-query counterexample DBs on top of seeded random base subsets.

    Each base subset (`seed`, base perturbations among null/tie/date) is materialized once and
    copied with the SQLite backup API for every query, so per-query cost is the anchored-row
    insert plus the focused perturbations.
    """

    def __init__(
        self,
        snap: DatabaseSnapshot,
        specs: Sequence[tuple[int, Sequence[str]]] = QUERY_AWARE_GATE_SUBSET_SPECS,
        *,
        fraction: float = 0.05,
        anchor_table: str | None = None,
        index: SnapshotIndex | None = None,
    ) -> None:
        for _, kinds in specs:
            bad = [k for k in kinds if k not in QUERY_PERTURBATION_KINDS]
            if bad:
                raise ValueError(f"unknown perturbation(s) {bad}; expected {QUERY_PERTURBATION_KINDS}")
        self.snap = snap
        self.specs = [(s, tuple(p)) for s, p in specs]
        self.index = index or SnapshotIndex(snap, anchor=anchor_table or "")
        self._bases = [
            build_counterexample_subset(
                snap,
                seed=s,
                fraction=fraction,
                perturbations=[k for k in p if k in ("null", "tie", "date")],
                anchor_table=self.index.anchor,
                lock_readonly=False,
            )
            for s, p in self.specs
        ]

    def close(self) -> None:
        for con in self._bases:
            con.close()

    def build(self, gold_sql: str) -> list[sqlite3.Connection]:
        """Return one locked read-only connection per spec for `gold_sql` (caller closes them)."""
        out = []
        for (seed, kinds), base in zip(self.specs, self._bases):
            focus = None if "unanchored" in kinds else resolve_query_focus(self.index, gold_sql, seed=seed)
            con = sqlite3.connect(":memory:", check_same_thread=False)
            base.backup(con)
            if focus is not None:
                apply_query_focus(con, self.snap, focus, kinds, seed=seed)
            lock_connection_readonly(con)
            out.append(con)
        return out


def apply_query_focus(
    con: sqlite3.Connection,
    snap: DatabaseSnapshot,
    focus: QueryFocus,
    kinds: Sequence[str],
    *,
    seed: int,
) -> dict[str, int]:
    """Insert the anchored rows (keeping rows already present) and apply `kinds` to them."""
    for name in snap.order:
        idxs = focus.rows.get(name)
        if not idxs:
            continue
        t = snap.tables[name]
        ph = ", ".join("?" for _ in t.columns)
        con.executemany(f'INSERT OR IGNORE INTO "{name}" VALUES ({ph})', [t.rows[i] for i in idxs])
    pks = _focus_pks(snap, focus)
    rng = random.Random(f"focus:{seed}")
    changed: dict[str, int] = {}
    for kind in kinds:
        if kind == "null":
            changed[kind] = _focus_nulls(con, snap, pks, focus, rng)
        elif kind == "tie":
            changed[kind] = _focus_ties(con, snap, pks, focus, rng)
        elif kind == "date":
            changed[kind] = _focus_dates(con, snap, pks, focus, rng)
        elif kind == "boundary":
            changed[kind] = _focus_boundaries(con, snap, focus, rng)
        elif kind == "case":
            changed[kind] = _focus_case_variants(con, snap, focus, rng)
        else:
            raise ValueError(f"unknown perturbation {kind!r}; expected one of {QUERY_PERTURBATION_KINDS}")
    con.commit()
    return changed


# ---------------------------------------------------------------------------
# Experiment: random vs query-aware subsets under random and query-aware oracles
# ---------------------------------------------------------------------------

GATES: tuple[str, ...] = ("single_db", "db_plus_random_subsets", "db_plus_query_aware_subsets")
ORACLES: tuple[str, ...] = ("random_oracle", "query_aware_oracle", "union_oracle")


def run_query_aware_experiment(
    full_con: sqlite3.Connection,
    items: Sequence[Any],
    *,
    random_gate_dbs: Sequence[sqlite3.Connection],
    random_oracle_dbs: Sequence[sqlite3.Connection],
    gate_builder: QueryAwareSubsetBuilder,
    oracle_builder: QueryAwareSubsetBuilder,
    verify_item: Callable[..., Any],
    limits: Mapping[str, Any],
    operators: Sequence[BugOperator] = BUG_OPERATORS,
    progress: Callable[[str], None] | None = None,
) -> dict[str, Any]:
    """Measure false accepts of three gates (full DB alone, + 5 random subsets, + 5 query-aware
    subsets) on mutated gold, labelled non-equivalent by three oracles: the full DB + random pool
    (the issue #40 oracle), the full DB + query-aware pool, and their union."""
    gate_kwargs = {k: limits[k] for k in ("max_vm_steps", "timeout_s", "max_rows") if k in limits}
    times = {"single_db": 0.0, "db_plus_random_subsets": 0.0, "db_plus_query_aware_subsets": 0.0}
    build_gate_s = build_oracle_s = 0.0
    gvg = {g: 0 for g in GATES}
    rates = {o: {g: _Rate() for g in GATES} for o in ORACLES}
    per_op = {op.name: {o: {g: _Rate() for g in GATES} for o in ORACLES} for op in operators}
    moved = {"to_non_equivalent_by_query_aware_oracle": 0, "by_operator": {op.name: 0 for op in operators}}
    undetermined = {o: 0 for o in ORACLES}
    drop_totals = {"not_applicable": 0, "unchanged": 0, "parse_error": 0}
    n_mutants = 0
    focus_stats = {"pinned": 0, "sampled_only": 0, "none": 0}
    examples: list[dict[str, Any]] = []

    for n_item, it in enumerate(items, 1):
        focus = resolve_query_focus(gate_builder.index, it.gold_sql, seed=gate_builder.specs[0][0])
        focus_stats["pinned" if focus.pinned_anchors else "sampled_only" if focus.sampled_anchors else "none"] += 1

        t0 = time.perf_counter()
        qa_gate = gate_builder.build(it.gold_sql)
        build_gate_s += time.perf_counter() - t0
        mutants, dropped = mutate_gold_sql(it.item_id, it.gold_sql, operators)
        for k, v in dropped.items():
            drop_totals[k] += v
        qa_oracle: list[sqlite3.Connection] = []
        if mutants:
            t0 = time.perf_counter()
            qa_oracle = oracle_builder.build(it.gold_sql)
            build_oracle_s += time.perf_counter() - t0
        try:
            for gate, extra in (
                ("single_db", None),
                ("db_plus_random_subsets", random_gate_dbs),
                ("db_plus_query_aware_subsets", qa_gate),
            ):
                t0 = time.perf_counter()
                ok = verify_item(full_con, it, it.gold_sql, counterexample_cons=extra, **gate_kwargs).passed
                times[gate] += time.perf_counter() - t0
                gvg[gate] += int(bool(ok))

            for m in mutants:
                n_mutants += 1
                hit_full = distinguishes(full_con, m.gold_sql, m.mutant_sql, limits=gate_kwargs)
                hit_random = bool(hit_full) or any(
                    distinguishes(db, m.gold_sql, m.mutant_sql, limits=gate_kwargs) for db in random_oracle_dbs
                )
                hit_qa = bool(hit_full) or any(
                    distinguishes(db, m.gold_sql, m.mutant_sql, limits=gate_kwargs) for db in qa_oracle
                )
                labels = {"random_oracle": hit_random, "query_aware_oracle": hit_qa, "union_oracle": hit_random or hit_qa}

                v_single = verify_item(full_con, it, m.mutant_sql, **gate_kwargs)
                verdicts = {"single_db": v_single, "db_plus_random_subsets": v_single, "db_plus_query_aware_subsets": v_single}
                if v_single.passed:
                    verdicts["db_plus_random_subsets"] = verify_item(
                        full_con, it, m.mutant_sql, counterexample_cons=random_gate_dbs, **gate_kwargs
                    )
                    verdicts["db_plus_query_aware_subsets"] = verify_item(
                        full_con, it, m.mutant_sql, counterexample_cons=qa_gate, **gate_kwargs
                    )

                if hit_qa and not hit_random:
                    moved["to_non_equivalent_by_query_aware_oracle"] += 1
                    moved["by_operator"][m.operator] += 1
                for oracle, hit in labels.items():
                    if not hit:
                        undetermined[oracle] += 1
                        continue
                    for gate, v in verdicts.items():
                        for r in (rates[oracle][gate], per_op[m.operator][oracle][gate]):
                            r.total += 1
                            r.accepted += int(bool(v.passed))
                if (
                    hit_random
                    and verdicts["db_plus_random_subsets"].passed
                    and not verdicts["db_plus_query_aware_subsets"].passed
                    and len(examples) < 5
                ):
                    examples.append(
                        {
                            "item_id": m.item_id,
                            "operator": m.operator,
                            "mutant_sql": m.mutant_sql,
                            "reason": verdicts["db_plus_query_aware_subsets"].reason,
                        }
                    )
        finally:
            for db in (*qa_gate, *qa_oracle):
                db.close()
        if progress and n_item % 100 == 0:
            progress(f"{n_item}/{len(items)} items, {n_mutants} mutants evaluated")

    def rate_dict(d: Mapping[str, _Rate]) -> dict[str, Any]:
        return {g: r.to_dict() for g, r in d.items()}

    return {
        "gold_vs_gold": {
            "answerable_total": len(items),
            **{f"{g}_passed": gvg[g] for g in GATES},
            **{f"{g}_verify_runtime_seconds": round(times[g], 3) for g in GATES},
            "query_aware_subset_build_seconds": round(build_gate_s, 3),
        },
        "anchoring": {
            "items_with_pinned_anchors": focus_stats["pinned"],
            "items_with_only_sampled_anchors": focus_stats["sampled_only"],
            "items_without_literal_anchors": focus_stats["none"],
        },
        "mutants": {
            "generated": n_mutants,
            "dropped": drop_totals,
            "non_equivalent": {o: rates[o]["single_db"].total for o in ORACLES},
            "equivalent_or_undetermined": undetermined,
            "moved_from_undetermined_to_non_equivalent": moved,
            "query_aware_oracle_build_seconds": round(build_oracle_s, 3),
        },
        "false_accept": {o: rate_dict(rates[o]) for o in ORACLES},
        "false_accept_by_operator": {
            op: {o: rate_dict(d[o]) for o in ("random_oracle", "query_aware_oracle")} for op, d in per_op.items()
        },
        "examples_caught_only_by_query_aware_subsets": examples,
    }


def evaluate_query_aware_criteria(report: Mapping[str, Any]) -> dict[str, Any]:
    """Apply the issue #46 success and kill criteria to a measured report."""
    fa = report["false_accept"]
    gvg = report["gold_vs_gold"]
    qa_oracle = fa["query_aware_oracle"]
    rnd_rate = qa_oracle["db_plus_random_subsets"]["false_accept_rate"]
    qa_rate = qa_oracle["db_plus_query_aware_subsets"]["false_accept_rate"]
    halved = rnd_rate is not None and qa_rate is not None and (rnd_rate == 0 or qa_rate <= rnd_rate / 2)

    cur = fa["random_oracle"]
    reduction = cur["db_plus_random_subsets"]["false_accepts"] - cur["db_plus_query_aware_subsets"]["false_accepts"]
    dng = report["false_accept_by_operator"]["drop_null_guard"]["random_oracle"]
    dng_rnd = dng["db_plus_random_subsets"]
    dng_qa = dng["db_plus_query_aware_subsets"]

    single_t = gvg["single_db_verify_runtime_seconds"]
    qa_verify_t = gvg["db_plus_query_aware_subsets_verify_runtime_seconds"]
    qa_total_t = qa_verify_t + gvg["query_aware_subset_build_seconds"]
    gold_ok = gvg["db_plus_query_aware_subsets_passed"] == gvg["single_db_passed"] == gvg["answerable_total"]
    # Gate runtime is verification time; per-query subset construction is reported separately.
    runtime_ok = bool(single_t and qa_verify_t <= 3 * single_t)
    return {
        "query_aware_oracle_rate_random_subsets": rnd_rate,
        "query_aware_oracle_rate_query_aware_subsets": qa_rate,
        "query_aware_subsets_halve_false_accept_rate": bool(halved),
        "drop_null_guard_random_subsets": f"{dng_rnd['false_accepts']}/{dng_rnd['non_equivalent_mutants']}",
        "drop_null_guard_query_aware_subsets": f"{dng_qa['false_accepts']}/{dng_qa['non_equivalent_mutants']}",
        "drop_null_guard_improved": dng_qa["false_accepts"] < dng_rnd["false_accepts"],
        "gold_vs_gold_no_false_rejects": bool(gold_ok),
        "runtime_ratio_verify_only": round(qa_verify_t / single_t, 3) if single_t else None,
        "runtime_ratio_including_per_query_build": round(qa_total_t / single_t, 3) if single_t else None,
        "runtime_under_3x_verify_only": runtime_ok,
        "runtime_under_3x_including_per_query_build": bool(single_t and qa_total_t <= 3 * single_t),
        "random_oracle_false_accept_reduction": reduction,
        "kill": bool(reduction < 10),
        "success": bool(halved and dng_qa["false_accepts"] < dng_rnd["false_accepts"] and gold_ok and runtime_ok),
    }


__all__ = [
    "GATES",
    "ORACLES",
    "QUERY_AWARE_GATE_SUBSET_SPECS",
    "QUERY_PERTURBATION_KINDS",
    "QueryAwareSubsetBuilder",
    "QueryFocus",
    "QueryLiterals",
    "SnapshotIndex",
    "apply_query_focus",
    "evaluate_query_aware_criteria",
    "extract_query_literals",
    "query_aware_oracle_specs",
    "resolve_query_focus",
    "run_query_aware_experiment",
]

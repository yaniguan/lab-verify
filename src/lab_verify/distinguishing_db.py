"""Distinguishing-database search for measuring SQL false accepts on real schemas (issue #40).

A single seed database can only show that a gate has no false *rejects*: comparing gold with
itself always passes. To estimate false *accepts*, this module:

1. Builds small FK-preserving subsets of any SQLite database (anchor-table sampling with
   downward FK propagation and upward closure for dictionary tables), with seeded NULL, tie and
   date-boundary perturbations, so they can be passed to `verify_open_sql_item` /
   `verify_sql` as `counterexample_cons`.
2. Applies 19 deterministic SQL bug operators (re-implementations of the 13 bug categories
   behind the 18 hand-written bug queries in `community_extensions/mutant_sql_synthesizer.py`,
   plus the "missing filter" label from `demo/candidates.json`) to gold queries.
3. Labels each mutant non-equivalent when any database in an independent oracle pool (the full
   database plus N random FK-consistent subsets) tells it apart from gold, and reports the
   false-accept rate of the gate with and without the counterexample subsets.

No SMT solver is used; a bounded checker is a follow-up once the multi-DB step is measured.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import random
import re
import sqlite3
import time
from typing import Any, Callable, Iterable, Mapping, Sequence

import sqlglot
from sqlglot import exp

from .sql_gate import (
    ExecutionLimitError,
    check_parse,
    compare_results,
    lock_connection_readonly,
    run,
)

PERTURBATION_KINDS: tuple[str, ...] = ("null", "tie", "date")

# EHRSQL-2024 anchors "now" at 2100-12-31 23:59:00 (see `postprocess_ehrsql_sql`).
DEFAULT_TIME_ANCHOR = "2100-12-31 23:59:00"
DEFAULT_DATE_BOUNDARIES: tuple[str, ...] = (
    "2100-12-31 23:59:00",
    "2100-12-31 23:58:59",
    "2100-12-31 00:00:00",
    "2100-12-30 23:59:59",
    "2100-12-01 00:00:00",
    "2100-11-30 23:59:59",
    "2100-01-01 00:00:00",
    "2099-12-31 23:59:59",
    "2099-12-31 23:59:00",
)

# (seed, perturbations) for the 5 gate subsets: plain, NULL, tie, date, and all three.
DEFAULT_GATE_SUBSET_SPECS: tuple[tuple[int, tuple[str, ...]], ...] = (
    (0, ()),
    (1, ("null",)),
    (2, ("tie",)),
    (3, ("date",)),
    (4, ("null", "tie", "date")),
)

_TS_TYPE_RE = re.compile(r"TIME|DATE", re.IGNORECASE)
_NUM_TYPE_RE = re.compile(r"REAL|FLOA|DOUB|NUM|DEC", re.IGNORECASE)
_INT_TYPE_RE = re.compile(r"INT", re.IGNORECASE)


# ---------------------------------------------------------------------------
# Schema snapshot and FK-preserving subsets
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TableSnapshot:
    name: str
    create_sql: str
    columns: tuple[str, ...]
    col_types: tuple[str, ...]
    notnull: tuple[bool, ...]
    pk_cols: frozenset[str]
    unique_cols: frozenset[str]
    # from_col -> ((ref_table, ref_col), ...); several refs on one column are polymorphic (any-of).
    fks: Mapping[str, tuple[tuple[str, str], ...]]
    rows: tuple[tuple[Any, ...], ...]


@dataclass
class DatabaseSnapshot:
    """In-memory copy of every user table, its DDL, keys and rows."""

    tables: dict[str, TableSnapshot] = field(default_factory=dict)
    order: list[str] = field(default_factory=list)

    @property
    def referenced_tables(self) -> set[str]:
        return {ref for t in self.tables.values() for refs in t.fks.values() for ref, _ in refs}

    def total_rows(self) -> int:
        return sum(len(t.rows) for t in self.tables.values())


def snapshot_sqlite(con: sqlite3.Connection) -> DatabaseSnapshot:
    """Read DDL, PK/UNIQUE/FK metadata and rows of every user table from `con`."""
    cur = con.cursor()
    names = [
        (str(r[0]), str(r[1]))
        for r in cur.execute(
            "SELECT name, sql FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%' ORDER BY rowid"
        ).fetchall()
    ]
    snap = DatabaseSnapshot()
    for name, create_sql in names:
        info = cur.execute(f'PRAGMA table_info("{name}")').fetchall()
        columns = tuple(str(c[1]) for c in info)
        unique_cols: set[str] = set()
        for idx in cur.execute(f'PRAGMA index_list("{name}")').fetchall():
            if int(idx[2]):
                idx_cols = cur.execute(f'PRAGMA index_info("{idx[1]}")').fetchall()
                if len(idx_cols) == 1:
                    unique_cols.add(str(idx_cols[0][2]))
        fks: dict[str, list[tuple[str, str]]] = {}
        for fk in cur.execute(f'PRAGMA foreign_key_list("{name}")').fetchall():
            fks.setdefault(str(fk[3]), []).append((str(fk[2]), str(fk[4])))
        snap.tables[name] = TableSnapshot(
            name=name,
            create_sql=create_sql,
            columns=columns,
            col_types=tuple(str(c[2] or "").upper() for c in info),
            notnull=tuple(bool(c[3]) for c in info),
            pk_cols=frozenset(str(c[1]) for c in info if int(c[5])),
            unique_cols=frozenset(unique_cols),
            fks={k: tuple(v) for k, v in fks.items()},
            rows=tuple(cur.execute(f'SELECT * FROM "{name}"').fetchall()),
        )
    snap.order = _topological_order(snap)
    return snap


def _topological_order(snap: DatabaseSnapshot) -> list[str]:
    visited: set[str] = set()
    order: list[str] = []

    def visit(name: str) -> None:
        if name in visited or name not in snap.tables:
            return
        visited.add(name)
        for refs in snap.tables[name].fks.values():
            for ref_table, _ in refs:
                if ref_table != name:
                    visit(ref_table)
        order.append(name)

    for name in snap.tables:
        visit(name)
    return order


def _default_anchor(snap: DatabaseSnapshot) -> str:
    """Pick the FK-free referenced table with the most descendants (e.g. `patients` in MIMIC-IV)."""
    children: dict[str, set[str]] = {n: set() for n in snap.tables}
    for t in snap.tables.values():
        for refs in t.fks.values():
            for ref_table, _ in refs:
                if ref_table in children and ref_table != t.name:
                    children[ref_table].add(t.name)

    def descendants(name: str) -> int:
        seen: set[str] = set()
        stack = [name]
        while stack:
            for c in children[stack.pop()]:
                if c not in seen:
                    seen.add(c)
                    stack.append(c)
        return len(seen)

    roots = [n for n, t in snap.tables.items() if not t.fks and n in snap.referenced_tables]
    if not roots:
        raise ValueError("database has no FK-referenced root table to anchor a subset on")
    return max(roots, key=lambda n: (descendants(n), -len(snap.tables[n].rows), n))


def _dictionary_tables(snap: DatabaseSnapshot, anchor: str) -> set[str]:
    """FK-free referenced tables other than the anchor (code lookups such as `d_labitems`)."""
    return {n for n, t in snap.tables.items() if not t.fks and n != anchor and n in snap.referenced_tables}


def subset_rows(
    snap: DatabaseSnapshot,
    *,
    fraction: float = 0.05,
    seed: int = 0,
    anchor_table: str | None = None,
) -> dict[str, list[tuple[Any, ...]]]:
    """Select an FK-consistent row subset.

    The anchor table is sampled at `fraction`; every FK child row is kept iff, for each FK column,
    at least one referenced (non-dictionary) parent row was kept. Dictionary tables keep every row
    a kept child references plus a `fraction` sample of the rest; unrelated tables are sampled.
    """
    if not 0.0 < fraction <= 1.0:
        raise ValueError("fraction must be in (0, 1]")
    rng = random.Random(seed)
    anchor = anchor_table or _default_anchor(snap)
    if anchor not in snap.tables:
        raise KeyError(f"anchor table {anchor!r} not in database")
    dictionaries = _dictionary_tables(snap, anchor)

    kept: dict[str, list[tuple[Any, ...]]] = {}
    kept_values: dict[tuple[str, str], set[Any]] = {}
    needed: dict[tuple[str, str], set[Any]] = {}

    def remember(table: TableSnapshot, rows: list[tuple[Any, ...]]) -> None:
        for c_idx, col in enumerate(table.columns):
            kept_values[(table.name, col)] = {r[c_idx] for r in rows}

    for name in snap.order:
        t = snap.tables[name]
        if name in dictionaries:
            continue
        if name == anchor or not t.fks:
            rows = list(t.rows)
            k = max(1, round(fraction * len(rows))) if rows else 0
            chosen = sorted(rng.sample(range(len(rows)), k))
            sel = [rows[i] for i in chosen]
        else:
            col_idx = {c: i for i, c in enumerate(t.columns)}
            checks: list[tuple[int, list[set[Any]]]] = []
            for from_col, refs in t.fks.items():
                parent_sets = [kept_values.get(r, set()) for r in refs if r[0] not in dictionaries]
                if parent_sets:
                    checks.append((col_idx[from_col], parent_sets))
            sel = [
                row
                for row in t.rows
                if all(any(row[i] in s for s in sets) for i, sets in checks)
            ]
        kept[name] = sel
        remember(t, sel)
        col_idx = {c: i for i, c in enumerate(t.columns)}
        for from_col, refs in t.fks.items():
            for ref in refs:
                if ref[0] in dictionaries:
                    needed.setdefault(ref, set()).update(r[col_idx[from_col]] for r in sel)

    for name in sorted(dictionaries):
        t = snap.tables[name]
        col_idx = {c: i for i, c in enumerate(t.columns)}
        req = [(col_idx[col], vals) for (tbl, col), vals in needed.items() if tbl == name]
        sel = [
            row
            for row in t.rows
            if any(row[i] in vals for i, vals in req) or rng.random() < fraction
        ]
        kept[name] = sel
        remember(t, sel)
    return kept


def materialize_subset(snap: DatabaseSnapshot, rows: Mapping[str, Sequence[tuple[Any, ...]]]) -> sqlite3.Connection:
    """Create a writable in-memory SQLite DB with the snapshot DDL and `rows`."""
    con = sqlite3.connect(":memory:", check_same_thread=False)
    # Polymorphic FKs (e.g. MIMIC `cost.event_id`) cannot be enforced by SQLite; consistency is
    # guaranteed by `subset_rows` and checked by `check_fk_consistency`.
    con.execute("PRAGMA foreign_keys = OFF")
    for name in snap.order:
        con.execute(snap.tables[name].create_sql)
    for name in snap.order:
        t = snap.tables[name]
        data = rows.get(name, ())
        if data:
            ph = ", ".join("?" for _ in t.columns)
            con.executemany(f'INSERT INTO "{name}" VALUES ({ph})', data)
    con.commit()
    return con


def check_fk_consistency(con: sqlite3.Connection, snap: DatabaseSnapshot) -> list[str]:
    """Return FK violations (any-of semantics for polymorphic FK columns)."""
    errors: list[str] = []
    for t in snap.tables.values():
        for from_col, refs in t.fks.items():
            conds = " OR ".join(
                f'EXISTS (SELECT 1 FROM "{rt}" p WHERE p."{rc}" = c."{from_col}")' for rt, rc in refs
            )
            n = con.execute(
                f'SELECT COUNT(*) FROM "{t.name}" c WHERE c."{from_col}" IS NOT NULL AND NOT ({conds})'
            ).fetchone()[0]
            if n:
                errors.append(f"{t.name}.{from_col}: {n} orphan rows")
    return errors


def _mutable_columns(t: TableSnapshot) -> list[int]:
    fk_cols = set(t.fks)
    return [
        i
        for i, c in enumerate(t.columns)
        if c not in t.pk_cols and c not in t.unique_cols and c not in fk_cols and not c.endswith("_id")
    ]


def _pk_col(t: TableSnapshot) -> str | None:
    return next(iter(t.pk_cols)) if len(t.pk_cols) == 1 else None


def perturb_nulls(con: sqlite3.Connection, snap: DatabaseSnapshot, *, seed: int, rate: float = 0.2) -> int:
    """Set a `rate` share of nullable non-key cells to NULL. Returns cells changed."""
    rng = random.Random(f"null:{seed}")
    changed = 0
    for t in snap.tables.values():
        pk = _pk_col(t)
        if pk is None:
            continue
        for i in _mutable_columns(t):
            if t.notnull[i]:
                continue
            col = t.columns[i]
            keys = [r[0] for r in con.execute(f'SELECT "{pk}" FROM "{t.name}" WHERE "{col}" IS NOT NULL')]
            pick = [k for k in keys if rng.random() < rate]
            con.executemany(f'UPDATE "{t.name}" SET "{col}" = NULL WHERE "{pk}" = ?', [(k,) for k in pick])
            changed += len(pick)
    con.commit()
    return changed


def perturb_ties(con: sqlite3.Connection, snap: DatabaseSnapshot, *, seed: int) -> int:
    """Within each FK group (e.g. per `hadm_id`), copy the max and min of every numeric or timestamp
    value column onto another row, so ORDER BY ... LIMIT and MAX/MIN lookups hit ties."""
    rng = random.Random(f"tie:{seed}")
    changed = 0
    for t in snap.tables.values():
        pk = _pk_col(t)
        if pk is None:
            continue
        group_col = next(iter(sorted(t.fks)), None)
        for i in _mutable_columns(t):
            ctype = t.col_types[i]
            if not (_NUM_TYPE_RE.search(ctype) or _TS_TYPE_RE.search(ctype) or _INT_TYPE_RE.search(ctype)):
                continue
            col = t.columns[i]
            grp = f'"{group_col}"' if group_col else "1"
            rows = con.execute(
                f'SELECT {grp}, "{pk}", "{col}" FROM "{t.name}" WHERE "{col}" IS NOT NULL ORDER BY "{pk}"'
            ).fetchall()
            groups: dict[Any, list[tuple[Any, Any]]] = {}
            for g, k, v in rows:
                groups.setdefault(g, []).append((k, v))
            updates: list[tuple[Any, Any]] = []
            for members in groups.values():
                if len(members) < 3:
                    continue
                hi = max(members, key=lambda m: (m[1], m[0]))
                lo = min(members, key=lambda m: (m[1], m[0]))
                others = [m for m in members if m[0] not in (hi[0], lo[0])]
                if len(others) >= 2:
                    a, b = rng.sample(others, 2)
                    updates += [(hi[1], a[0]), (lo[1], b[0])]
            con.executemany(f'UPDATE "{t.name}" SET "{col}" = ? WHERE "{pk}" = ?', updates)
            changed += len(updates)
    con.commit()
    return changed


def perturb_date_boundaries(
    con: sqlite3.Connection,
    snap: DatabaseSnapshot,
    *,
    seed: int,
    rate: float = 0.1,
    boundaries: Sequence[str] = DEFAULT_DATE_BOUNDARIES,
) -> int:
    """Snap a `rate` share of timestamp cells to calendar boundaries around the time anchor."""
    rng = random.Random(f"date:{seed}")
    changed = 0
    for t in snap.tables.values():
        pk = _pk_col(t)
        if pk is None:
            continue
        for i in _mutable_columns(t):
            if not _TS_TYPE_RE.search(t.col_types[i]):
                continue
            col = t.columns[i]
            keys = [r[0] for r in con.execute(f'SELECT "{pk}" FROM "{t.name}" ORDER BY "{pk}"')]
            updates = [(rng.choice(boundaries), k) for k in keys if rng.random() < rate]
            con.executemany(f'UPDATE "{t.name}" SET "{col}" = ? WHERE "{pk}" = ?', updates)
            changed += len(updates)
    con.commit()
    return changed


_PERTURBERS: dict[str, Callable[..., int]] = {
    "null": perturb_nulls,
    "tie": perturb_ties,
    "date": perturb_date_boundaries,
}


def build_counterexample_subset(
    snap: DatabaseSnapshot,
    *,
    seed: int,
    fraction: float = 0.05,
    perturbations: Iterable[str] = (),
    anchor_table: str | None = None,
    lock_readonly: bool = True,
) -> sqlite3.Connection:
    """Build one seeded FK-preserving subset with the requested perturbations applied."""
    con = materialize_subset(snap, subset_rows(snap, fraction=fraction, seed=seed, anchor_table=anchor_table))
    for kind in perturbations:
        if kind not in _PERTURBERS:
            raise ValueError(f"unknown perturbation {kind!r}; expected one of {PERTURBATION_KINDS}")
        _PERTURBERS[kind](con, snap, seed=seed)
    if lock_readonly:
        lock_connection_readonly(con)
    return con


def build_counterexample_subsets(
    snap: DatabaseSnapshot,
    specs: Sequence[tuple[int, Sequence[str]]] = DEFAULT_GATE_SUBSET_SPECS,
    *,
    fraction: float = 0.05,
    anchor_table: str | None = None,
) -> list[sqlite3.Connection]:
    """Build the gate's counterexample DBs (default: 5 subsets: plain, NULL, tie, date, all)."""
    return [
        build_counterexample_subset(snap, seed=s, fraction=fraction, perturbations=p, anchor_table=anchor_table)
        for s, p in specs
    ]


def oracle_pool_specs(n: int = 20, *, base_seed: int = 1000) -> list[tuple[int, tuple[str, ...]]]:
    """Seeds disjoint from the gate subsets, cycling over the same 5 perturbation mixes."""
    mixes = [p for _, p in DEFAULT_GATE_SUBSET_SPECS]
    return [(base_seed + i, tuple(mixes[i % len(mixes)])) for i in range(n)]


# ---------------------------------------------------------------------------
# SQL bug operators
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BugOperator:
    name: str
    bug_category: str
    apply: Callable[[exp.Expression], bool]


def _first(tree: exp.Expression, pred: Callable[[exp.Expression], bool]) -> exp.Expression | None:
    for node in tree.walk():
        if pred(node):
            return node
    return None


def _op_count_distinct_to_count(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Count) and isinstance(n.this, exp.Distinct))
    if node is None or not node.this.expressions:
        return False
    node.set("this", node.this.expressions[0].copy())
    return True


def _op_left_to_inner_join(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Join) and str(n.args.get("side") or "").upper() == "LEFT")
    if node is None:
        return False
    node.set("side", None)
    node.set("kind", "INNER")
    return True


def _op_count_col_to_count_star(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Count) and isinstance(n.this, exp.Column))
    if node is None:
        return False
    node.set("this", exp.Star())
    return True


def _op_avg_to_sum_div_count_star(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Avg))
    if node is None:
        return False
    node.replace(exp.Div(this=exp.Sum(this=node.this.copy()), expression=exp.Count(this=exp.Star())))
    return True


def _op_avg_coalesce_zero(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Avg) and not isinstance(n.this, exp.Coalesce))
    if node is None:
        return False
    node.set("this", exp.Coalesce(this=node.this.copy(), expressions=[exp.Literal.number(0)]))
    return True


def _swap_cmp(src: type[exp.Expression], dst: type[exp.Expression]) -> Callable[[exp.Expression], bool]:
    def apply(tree: exp.Expression) -> bool:
        node = _first(tree, lambda n: type(n) is src)
        if node is None:
            return False
        node.replace(dst(this=node.this.copy(), expression=node.expression.copy()))
        return True

    return apply


def _is_string_literal(n: exp.Expression | None) -> bool:
    return isinstance(n, exp.Literal) and n.is_string


def _op_eq_literal_to_like(tree: exp.Expression) -> bool:
    node = _first(
        tree,
        lambda n: isinstance(n, exp.EQ) and isinstance(n.this, exp.Column) and _is_string_literal(n.expression),
    )
    if node is None:
        return False
    node.replace(exp.Like(this=node.this.copy(), expression=node.expression.copy()))
    return True


def _op_drop_order_tiebreaker(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Order) and len(n.expressions) > 1)
    if node is None:
        return False
    node.set("expressions", [e.copy() for e in node.expressions[:-1]])
    return True


def _op_invert_order_direction(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Ordered) and isinstance(n.parent, exp.Order))
    if node is None:
        return False
    desc = not bool(node.args.get("desc"))
    node.set("desc", desc)
    # SQLite default NULL placement for the new direction (NULLs smallest), so no NULLS clause is rendered.
    node.set("nulls_first", not desc)
    return True


def _is_null_test(n: exp.Expression) -> bool:
    inner = n.this if isinstance(n, exp.Not) else n
    return isinstance(inner, exp.Is) and isinstance(inner.expression, exp.Null)


def _op_drop_null_guard(tree: exp.Expression) -> bool:
    node = _first(
        tree,
        lambda n: isinstance(n, (exp.And, exp.Or)) and (_is_null_test(n.this) or _is_null_test(n.expression)),
    )
    if node is None:
        return False
    keep = node.expression if _is_null_test(node.this) else node.this
    node.replace(keep.copy())
    return True


def _op_drop_distinct(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Select) and n.args.get("distinct") is not None)
    if node is None:
        return False
    node.set("distinct", None)
    return True


def _op_max_to_sum(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Max))
    if node is None:
        return False
    node.replace(exp.Sum(this=node.this.copy()))
    return True


def _op_min_to_sum(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Min))
    if node is None:
        return False
    node.replace(exp.Sum(this=node.this.copy()))
    return True


def _op_left_join_filter_to_where(tree: exp.Expression) -> bool:
    node = _first(
        tree,
        lambda n: isinstance(n, exp.Join)
        and str(n.args.get("side") or "").upper() == "LEFT"
        and isinstance(n.args.get("on"), exp.And),
    )
    if node is None:
        return False
    select = node.find_ancestor(exp.Select)
    if select is None:
        return False
    on = node.args["on"]
    moved = on.expression.copy()
    node.set("on", on.this.copy())
    select.where(moved, copy=False)
    return True


_CMP_TYPES = (exp.GT, exp.GTE, exp.LT, exp.LTE)


def _op_null_as_match(tree: exp.Expression) -> bool:
    node = _first(
        tree,
        lambda n: isinstance(n, _CMP_TYPES) and isinstance(n.this, exp.Column) and isinstance(n.expression, exp.Literal),
    )
    if node is None:
        return False
    col = node.this.copy()
    node.replace(exp.Paren(this=exp.Or(this=node.copy(), expression=exp.Is(this=col, expression=exp.Null()))))
    return True


def _op_drop_where_conjunct(tree: exp.Expression) -> bool:
    node = _first(tree, lambda n: isinstance(n, exp.Where) and isinstance(n.this, exp.And))
    if node is None:
        return False
    node.set("this", node.this.this.copy())
    return True


BUG_OPERATORS: tuple[BugOperator, ...] = (
    BugOperator("count_distinct_to_count", "count_vs_count_distinct", _op_count_distinct_to_count),
    BugOperator("left_to_inner_join", "inner_vs_left_join", _op_left_to_inner_join),
    BugOperator("count_col_to_count_star", "count_star_on_left_join", _op_count_col_to_count_star),
    BugOperator("avg_to_sum_div_count_star", "avg_null_denominator_trap", _op_avg_to_sum_div_count_star),
    BugOperator("avg_coalesce_zero", "avg_coalesce_null_as_zero", _op_avg_coalesce_zero),
    BugOperator("gte_to_gt", "strict_gt_boundary_off_by_one", _swap_cmp(exp.GTE, exp.GT)),
    BugOperator("lte_to_lt", "strict_gt_boundary_off_by_one", _swap_cmp(exp.LTE, exp.LT)),
    BugOperator("gt_to_gte", "strict_gt_boundary_off_by_one", _swap_cmp(exp.GT, exp.GTE)),
    BugOperator("lt_to_lte", "strict_gt_boundary_off_by_one", _swap_cmp(exp.LT, exp.LTE)),
    BugOperator("eq_literal_to_like", "case_sensitive_predicate", _op_eq_literal_to_like),
    BugOperator("drop_order_tiebreaker", "tie_breaking_order_bug", _op_drop_order_tiebreaker),
    BugOperator("invert_order_direction", "tie_breaking_order_bug", _op_invert_order_direction),
    BugOperator("drop_null_guard", "three_valued_null_neq_trap", _op_drop_null_guard),
    BugOperator("drop_distinct", "missing_distinct_on_join", _op_drop_distinct),
    BugOperator("max_to_sum", "sum_fanout_vs_max", _op_max_to_sum),
    BugOperator("min_to_sum", "sum_fanout_vs_max", _op_min_to_sum),
    BugOperator("left_join_filter_to_where", "where_clause_nullifies_left_join", _op_left_join_filter_to_where),
    BugOperator("null_as_match", "null_measurement_misclassified", _op_null_as_match),
    BugOperator("drop_where_conjunct", "missing_filter", _op_drop_where_conjunct),
)


@dataclass(frozen=True)
class MutatedGold:
    item_id: str
    operator: str
    bug_category: str
    gold_sql: str
    mutant_sql: str


def render_sqlite(tree: exp.Expression) -> str:
    return tree.sql(dialect="sqlite")


def mutate_gold_sql(
    item_id: str,
    gold_sql: str,
    operators: Sequence[BugOperator] = BUG_OPERATORS,
) -> tuple[list[MutatedGold], dict[str, int]]:
    """Apply each operator at its first applicable site.

    Returns the kept mutants and drop counts (`not_applicable`, `unchanged`, `parse_error`).
    Mutants are compared against the sqlglot rendering of the unmutated gold, so pure formatting
    differences never count as a mutation.
    """
    dropped = {"not_applicable": 0, "unchanged": 0, "parse_error": 0}
    try:
        base = sqlglot.parse_one(gold_sql, read="sqlite")
    except sqlglot.errors.ParseError:
        dropped["parse_error"] += len(operators)
        return [], dropped
    base_sql = render_sqlite(base)
    out: list[MutatedGold] = []
    for op in operators:
        tree = base.copy()
        if not op.apply(tree):
            dropped["not_applicable"] += 1
            continue
        mutant = render_sqlite(tree)
        if mutant == base_sql:
            dropped["unchanged"] += 1
            continue
        _, err = check_parse(mutant)
        if err:
            dropped["parse_error"] += 1
            continue
        out.append(MutatedGold(item_id, op.name, op.bug_category, gold_sql, mutant))
    return out, dropped


# ---------------------------------------------------------------------------
# Distinguishing oracle and false-accept experiment
# ---------------------------------------------------------------------------

_DATE_FN_RE = re.compile(r"\b(strftime|datetime|date|julianday|time)\s*\(", re.IGNORECASE)


def uses_date_functions(sql: str) -> bool:
    return bool(_DATE_FN_RE.search(sql))


def distinguishes(
    con: sqlite3.Connection,
    gold_sql: str,
    cand_sql: str,
    *,
    limits: Mapping[str, Any],
) -> bool | None:
    """True if `con` tells `cand_sql` apart from `gold_sql`; None if gold itself fails on `con`."""
    try:
        gold = run(con, gold_sql, **limits)
    except (ExecutionLimitError, sqlite3.Error):
        return None
    try:
        got = run(con, cand_sql, **limits)
    except (ExecutionLimitError, sqlite3.Error):
        return True
    return compare_results(got, gold, con=con, gold_sql=gold_sql, **limits) is not None


@dataclass
class _Rate:
    accepted: int = 0
    total: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "false_accepts": self.accepted,
            "non_equivalent_mutants": self.total,
            "false_accept_rate": round(self.accepted / self.total, 4) if self.total else None,
        }


def run_false_accept_experiment(
    full_con: sqlite3.Connection,
    items: Sequence[Any],
    *,
    gate_dbs: Sequence[sqlite3.Connection],
    oracle_dbs: Sequence[sqlite3.Connection],
    verify_item: Callable[..., Any],
    limits: Mapping[str, Any],
    operators: Sequence[BugOperator] = BUG_OPERATORS,
    progress: Callable[[str], None] | None = None,
) -> dict[str, Any]:
    """Measure gate false accepts on non-equivalent mutated gold, single DB vs DB + subsets.

    `items` are answerable `OpenSqlBenchmarkItem`s; `verify_item` is `verify_open_sql_item`
    (injected so the experiment can be driven with a stub in tests).
    """
    gate_kwargs = {k: limits[k] for k in ("max_vm_steps", "timeout_s", "max_rows") if k in limits}
    run_limits = dict(gate_kwargs)

    # Gold-vs-gold false rejects and runtime for both gate setups.
    t0 = time.perf_counter()
    single_ok = sum(bool(verify_item(full_con, it, it.gold_sql, **gate_kwargs).passed) for it in items)
    t_single = time.perf_counter() - t0
    t0 = time.perf_counter()
    multi_ok = sum(
        bool(verify_item(full_con, it, it.gold_sql, counterexample_cons=gate_dbs, **gate_kwargs).passed)
        for it in items
    )
    t_multi = time.perf_counter() - t0

    mutants: list[MutatedGold] = []
    drop_totals = {"not_applicable": 0, "unchanged": 0, "parse_error": 0}
    for it in items:
        kept, dropped = mutate_gold_sql(it.item_id, it.gold_sql, operators)
        mutants.extend(kept)
        for k, v in dropped.items():
            drop_totals[k] += v

    by_id = {it.item_id: it for it in items}
    overall_single, overall_multi = _Rate(), _Rate()
    per_op: dict[str, dict[str, _Rate]] = {op.name: {"single": _Rate(), "multi": _Rate()} for op in operators}
    per_date: dict[str, dict[str, _Rate]] = {k: {"single": _Rate(), "multi": _Rate()} for k in ("date_fn", "no_date_fn")}
    equivalent_or_undetermined = 0
    witnessed_only_by_gate_subsets = 0
    t_mut_single = t_mut_multi = 0.0
    examples: list[dict[str, Any]] = []

    for n_done, m in enumerate(mutants, 1):
        it = by_id[m.item_id]
        oracle_hit = any(distinguishes(db, m.gold_sql, m.mutant_sql, limits=run_limits) for db in (full_con, *oracle_dbs))

        t0 = time.perf_counter()
        v_single = verify_item(full_con, it, m.mutant_sql, **gate_kwargs)
        t_mut_single += time.perf_counter() - t0
        if v_single.passed:
            t0 = time.perf_counter()
            v_multi = verify_item(full_con, it, m.mutant_sql, counterexample_cons=gate_dbs, **gate_kwargs)
            t_mut_multi += time.perf_counter() - t0
        else:
            v_multi = v_single

        if not oracle_hit:
            equivalent_or_undetermined += 1
            if not v_multi.passed:
                witnessed_only_by_gate_subsets += 1
            continue

        date_key = "date_fn" if uses_date_functions(m.gold_sql) else "no_date_fn"
        for rate, verdict in ((overall_single, v_single), (overall_multi, v_multi)):
            rate.total += 1
            rate.accepted += int(bool(verdict.passed))
        for key, verdict in (("single", v_single), ("multi", v_multi)):
            per_op[m.operator][key].total += 1
            per_op[m.operator][key].accepted += int(bool(verdict.passed))
            per_date[date_key][key].total += 1
            per_date[date_key][key].accepted += int(bool(verdict.passed))
        if v_single.passed and not v_multi.passed and len(examples) < 5:
            examples.append(
                {"item_id": m.item_id, "operator": m.operator, "mutant_sql": m.mutant_sql, "reason": v_multi.reason}
            )
        if progress and n_done % 250 == 0:
            progress(f"{n_done}/{len(mutants)} mutants evaluated")

    return {
        "gold_vs_gold": {
            "answerable_total": len(items),
            "single_db_passed": single_ok,
            "db_plus_subsets_passed": multi_ok,
            "single_db_runtime_seconds": round(t_single, 3),
            "db_plus_subsets_runtime_seconds": round(t_multi, 3),
        },
        "mutants": {
            "generated": len(mutants),
            "dropped": drop_totals,
            "non_equivalent": overall_single.total,
            "equivalent_or_undetermined": equivalent_or_undetermined,
            "rejected_by_gate_subsets_but_not_oracle": witnessed_only_by_gate_subsets,
            "single_db_runtime_seconds": round(t_mut_single, 3),
            "db_plus_subsets_extra_runtime_seconds": round(t_mut_multi, 3),
        },
        "false_accept": {
            "single_db": overall_single.to_dict(),
            "db_plus_subsets": overall_multi.to_dict(),
        },
        "false_accept_by_operator": {
            op: {k: r.to_dict() for k, r in d.items()} for op, d in per_op.items()
        },
        "false_accept_by_date_function_use": {
            k: {kk: r.to_dict() for kk, r in d.items()} for k, d in per_date.items()
        },
        "examples_caught_only_by_subsets": examples,
    }


def evaluate_criteria(
    report: Mapping[str, Any],
    *,
    baseline_runtime_s: float,
    runtime_s: float,
) -> dict[str, Any]:
    """Apply the issue #40 success / kill criteria to a measured report."""
    fa = report["false_accept"]
    gvg = report["gold_vs_gold"]
    single = fa["single_db"]["false_accept_rate"]
    multi = fa["db_plus_subsets"]["false_accept_rate"]
    no_new_false_rejects = gvg["db_plus_subsets_passed"] == gvg["single_db_passed"] == gvg["answerable_total"]
    halved = single is not None and multi is not None and (single == 0 or multi <= single / 2)
    under_3x = runtime_s <= 3 * baseline_runtime_s
    single_reject = None if single is None else round(1 - single, 4)
    kill = (single_reject is not None and single_reject >= 0.97) or not no_new_false_rejects
    return {
        "single_db_reject_rate_on_non_equivalent": single_reject,
        "subsets_halve_false_accept_rate": halved,
        "gold_vs_gold_no_false_rejects": no_new_false_rejects,
        "runtime_under_3x_baseline": under_3x,
        "success": bool(halved and no_new_false_rejects and under_3x),
        "kill": bool(kill),
    }


__all__ = [
    "BUG_OPERATORS",
    "BugOperator",
    "DEFAULT_GATE_SUBSET_SPECS",
    "DatabaseSnapshot",
    "MutatedGold",
    "PERTURBATION_KINDS",
    "build_counterexample_subset",
    "build_counterexample_subsets",
    "check_fk_consistency",
    "distinguishes",
    "evaluate_criteria",
    "materialize_subset",
    "mutate_gold_sql",
    "oracle_pool_specs",
    "perturb_date_boundaries",
    "perturb_nulls",
    "perturb_ties",
    "run_false_accept_experiment",
    "snapshot_sqlite",
    "subset_rows",
    "uses_date_functions",
]

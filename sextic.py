#!/usr/bin/env python3
"""Decide whether a sextic with rational coefficients is solvable by radicals,
and if it is, produce a radical expression for its roots.

Theory.  A solvable transitive permutation group of degree 6 is imprimitive
(solvable primitive groups have prime-power degree), and conversely every
imprimitive group of degree 6 sits inside S3 wr S2 (order 72) or S2 wr S3
(order 48), which are solvable.  So an irreducible sextic f is solvable exactly
when its roots can be partitioned compatibly with the Galois group, into

  * two blocks of three:  f = g * g' over a quadratic field Q(sqrt d), with g
    a cubic and g' its conjugate; the roots follow from Cardano's formula over
    Q(sqrt d);  or
  * three blocks of two:  f(x) = prod_w (x^2 - a(w) x + b(w)) over the roots w
    of a cubic W with rational coefficients; solve W by Cardano, then use the
    quadratic formula.

Method.  The candidate partitions (10 of the first kind, 15 of the second) are
tested with resolvents whose integer coefficients are recovered from
high-precision roots, as in quintic.py.  A partition that is found is then
turned into the exact decomposition above and *verified symbolically*: the
product g * g' (or the resultant of W with the quadratic) is expanded in exact
arithmetic and compared with f.  The solvable verdict therefore rests on an
exact identity, not on numerics.  The name of the Galois group (one of the 16
transitive groups of degree 6) comes from SymPy's resolvent method and must
agree with the block structure found here.

Reducible sextics are solved factor by factor; a factor of degree 5 goes
through quintic.py and may be unsolvable.
"""
from __future__ import annotations

import argparse
import functools
import itertools
import re
import sys
from dataclasses import dataclass, field
from math import gcd
from typing import Optional, Sequence

import mpmath as mp
import sympy as sp

import quintic
from quintic import (PrecisionError, _OMEGA, _PHIS, _cbrt_real, _cubic_roots, _fmt_num, _is_square, _mpq, _polyroots,
                     _quartic_roots, _real_sign, _round_int, _split_square, _sqrt_real, _tidy, _to_rational)

__all__ = ["solve_sextic", "report", "SexticResult", "GROUPS"]

_x, _y, _X, _t = sp.symbols("x y X t")
W_SYM = sp.Symbol("w")
OMEGA_SYM = sp.Symbol("omega")
_OMEGA_BAR = sp.conjugate(_OMEGA)

# The 16 transitive groups of degree 6, keyed by SymPy's names.
GROUPS = {
    "C6": dict(latex="C_6", order=6, solvable=True, t=1, description="cyclic group"),
    "S3": dict(latex="S_3", order=6, solvable=True, t=2, description="symmetric group S3 acting on itself"),
    "D6": dict(latex="D_6", order=12, solvable=True, t=3, description="dihedral group"),
    "A4": dict(latex="A_4", order=12, solvable=True, t=4, description="alternating group A4"),
    "G18": dict(latex="C_3 \\times S_3", order=18, solvable=True, t=5, description="C3 x S3"),
    "A4xC2": dict(latex="A_4 \\times C_2", order=24, solvable=True, t=6, description="A4 x C2"),
    "S4p": dict(latex="S_4^{+}", order=24, solvable=True, t=7, description="S4, even permutations only"),
    "S4m": dict(latex="S_4^{-}", order=24, solvable=True, t=8, description="S4, with odd permutations"),
    "G36m": dict(latex="S_3 \\times S_3", order=36, solvable=True, t=9, description="S3 x S3"),
    "G36p": dict(latex="C_3^2 \\rtimes C_4", order=36, solvable=True, t=10, description="Frobenius-type group 3^2:4"),
    "S4xC2": dict(latex="S_4 \\times C_2", order=48, solvable=True, t=11, description="S2 wr S3"),
    "PSL2F5": dict(latex="\\mathrm{PSL}_2(\\mathbb{F}_5)", order=60, solvable=False, t=12, description="isomorphic to A5"),
    "G72": dict(latex="S_3 \\wr S_2", order=72, solvable=True, t=13, description="S3 wr S2"),
    "PGL2F5": dict(latex="\\mathrm{PGL}_2(\\mathbb{F}_5)", order=120, solvable=False, t=14, description="isomorphic to S5"),
    "A6": dict(latex="A_6", order=360, solvable=False, t=15, description="alternating group"),
    "S6": dict(latex="S_6", order=720, solvable=False, t=16, description="symmetric group"),
}


def _triple_partitions():
    out = []
    for combo in itertools.combinations(range(1, 6), 2):
        b1 = (0,) + combo
        out.append((b1, tuple(i for i in range(6) if i not in b1)))
    return out


def _matchings(items=tuple(range(6))):
    if not items:
        return [()]
    first, rest = items[0], items[1:]
    out = []
    for j in rest:
        remaining = tuple(v for v in rest if v != j)
        out += [((first, j),) + m for m in _matchings(remaining)]
    return out


TRIPLES = _triple_partitions()      # 10 partitions into two blocks of three
PAIRS = _matchings()                # 15 partitions into three blocks of two


@dataclass
class SexticResult:
    coeffs: list
    poly: sp.Poly
    irreducible: bool
    solvable: bool
    factors: list = field(default_factory=list)
    galois_group: Optional[str] = None          # key of GROUPS (irreducible only)
    real_root_count: Optional[int] = None
    numeric_roots: list = field(default_factory=list)
    roots: Optional[list] = None                # exact radical expressions, aligned with numeric_roots
    structure: Optional[str] = None             # "triples" or "pairs": the decomposition used
    structures: list = field(default_factory=list)   # every kind of block system that exists
    detail: dict = field(default_factory=dict)  # data of the decomposition used (see _build_*)
    lines: list = field(default_factory=list)   # [(label, sympy expr in named symbols)]
    where: list = field(default_factory=list)   # [(symbol, sympy expr)]
    parts: list = field(default_factory=list)   # reducible case: one dict per factor
    discriminant: Optional[sp.Rational] = None
    scale: Optional[int] = None
    resolvents: dict = field(default_factory=dict)
    # with_action=True: how the Galois group permutes the roots as listed in numeric_roots
    action: Optional[dict] = None               # {"generators": [...], "elements": [...] or None}
    blocks: dict = field(default_factory=dict)  # {"triples": [partition, ...], "pairs": [partition, ...]}
    max_error: Optional[sp.Float] = None
    precision: Optional[int] = None
    notes: list = field(default_factory=list)


# --------------------------------------------------------------------------
# Block systems from resolvents
# --------------------------------------------------------------------------
def _block_sum(t, blocks):
    return sum(mp.fprod(t[i] for i in b) for b in blocks)


def _block_systems(y, partitions, tol):
    """Partitions of the roots that the Galois group preserves.

    theta = sum over blocks of the product of the block is fixed exactly by the
    stabiliser of the partition, so its conjugates are indexed by the
    partitions and prod (X - theta) has integer coefficients.  A simple integer
    root proves that the group preserves that partition; no integer root at
    all proves that it preserves none of this shape.  Returns (partitions,
    info) where info records the resolvent used."""
    first = None
    for name, phi in _PHIS:
        t = [phi(v) for v in y]
        thetas = [_block_sum(t, p) for p in partitions]
        c = [mp.mpf(1)]
        for th in thetas:
            c = [(c[i] if i < len(c) else 0) - (th * c[i - 1] if i > 0 else 0) for i in range(len(c) + 1)]
        G = sp.Poly([_round_int(v, tol) for v in c], _X)
        if first is None:
            first = G
        hits = []
        for idx, th in enumerate(thetas):
            n = int(mp.nint(mp.re(th)))
            if abs(th - n) < tol and G.eval(n) == 0:
                hits.append((idx, n))
        if not hits:
            return [], {"resolvent": first, "transform": name, "roots": []}
        dG = G.diff()
        simple = [(idx, n) for idx, n in hits if dG.eval(n) != 0]
        if simple:
            return [partitions[i] for i, _ in simple], {"resolvent": G, "transform": name, "roots": [n for _, n in simple]}
    raise RuntimeError("every Tschirnhaus transformation gave a repeated resolvent root")


# --------------------------------------------------------------------------
# The Galois group as permutations of the listed roots
# --------------------------------------------------------------------------
_COMPOSITION = {"PSL2F5": ["A_5"], "PGL2F5": ["C_2", "A_5"], "A6": ["A_6"], "S6": ["C_2", "A_6"]}
_MONOMIALS = ((1, 2, 3, 4, 5, 0), (5, 3, 1, 0, 2, 4), (2, 0, 5, 1, 4, 3))   # exponent vectors with trivial stabiliser


@functools.lru_cache(maxsize=None)
def _group_data(name: str):
    """(generators, conjugates) for the transitive group `name` in SymPy's
    standard embedding.  conjugates lists every conjugate subgroup of S6 as
    (set of elements, conjugated generators); it is None for the normal
    subgroups A6 and S6, where there is nothing to choose."""
    from sympy.combinatorics.galois import S6TransitiveSubgroups
    G = S6TransitiveSubgroups[name].get_perm_group()
    pad = lambda p: tuple(p.array_form) + tuple(range(p.size, 6))          # noqa: E731
    gens = [pad(g) for g in G.generators]
    if name in ("A6", "S6"):
        return gens, None
    elems = [pad(p) for p in G.elements]
    found = {}
    for g in itertools.permutations(range(6)):
        inv = [0] * 6
        for i, v in enumerate(g):
            inv[v] = i
        conj = lambda h: tuple(g[h[inv[i]]] for i in range(6))            # noqa: E731
        K = frozenset(conj(h) for h in elems)
        if K not in found:
            found[K] = [conj(h) for h in gens]
    return gens, list(found.items())


@functools.lru_cache(maxsize=None)
def composition_factors(name: str):
    """LaTeX names of the composition factors of the group, top to bottom."""
    if name in _COMPOSITION:
        return list(_COMPOSITION[name])
    from sympy.combinatorics.galois import S6TransitiveSubgroups
    orders = [H.order() for H in S6TransitiveSubgroups[name].get_perm_group().composition_series()]
    return [f"C_{orders[i] // orders[i + 1]}" for i in range(len(orders) - 1)]


def warm_group_tables() -> None:
    """Build the conjugate tables once (a server does this before forking workers)."""
    for name in GROUPS:
        _group_data(name)
        composition_factors(name)


def _root_action(y, name: str, tol):
    """The conjugate of the named group that is the Galois group for the roots
    in the order y.  For a subgroup K, F_K = sum over k in K of a monomial with
    trivial stabiliser is fixed by exactly K, so F_K evaluated at the roots is
    a rational integer when the Galois group lies in K.  Returns None unless
    exactly one conjugate survives."""
    gens, conjugates = _group_data(name)
    if conjugates is None:
        return {"generators": [list(g) for g in gens], "elements": None}
    # The true group passes every test; special polynomials (roots of unity, pure
    # radicals) let wrong conjugates pass some of them by coincidence, so tests
    # with different monomials and Tschirnhaus transformations are intersected.
    survivors = conjugates
    for (_, phi), exps in itertools.product(_PHIS[1:], _MONOMIALS):
        t = [phi(v) for v in y]
        power = [[v ** e for e in range(6)] for v in t]
        keep = []
        for K, kgens in survivors:
            F = sum(mp.fprod(power[k[i]][exps[i]] for i in range(6)) for k in K)
            if abs(F - mp.nint(mp.re(F))) < tol:
                keep.append((K, kgens))
        survivors = keep
        if len(survivors) <= 1:
            break
    if len(survivors) != 1:
        return None
    K, kgens = survivors[0]
    return {"generators": [list(g) for g in kgens], "elements": [list(k) for k in sorted(K)]}


def _preserves(perm, partition) -> bool:
    blocks = {frozenset(b) for b in partition}
    return all(frozenset(perm[i] for i in b) in blocks for b in partition)


# --------------------------------------------------------------------------
# Arithmetic in Q(sqrt d): elements are pairs (u, v) = u + v sqrt(d)
# --------------------------------------------------------------------------
def _qf_mul(a, b, d):
    return (a[0] * b[0] + d * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _qf_add(*items):
    return (sum(i[0] for i in items), sum(i[1] for i in items))


def _qf_scale(a, r):
    return (a[0] * r, a[1] * r)


def _cube_root(A, real: bool):
    """Cube root of the constant A with a positive rational cube pulled out.
    Real cube root when A is real, principal otherwise."""
    coeff, rest = sp.factor_terms(A).as_coeff_Mul()
    outer, inner = sp.Integer(1), A
    if coeff.is_Rational and coeff != 0:
        c = abs(coeff)
        full = int(c.p) * int(c.q) ** 2                    # |coeff| = full / q^3
        k = 1
        for p, e in sp.factorint(full, limit=10**5).items():
            k *= int(p) ** (e // 3)
        outer = sp.Rational(k, int(c.q))
        inner = sp.expand(sp.sign(coeff) * sp.Integer(full // k**3) * rest)
    root = _cbrt_real(inner) if real else sp.cbrt(inner)
    third = sp.Rational(1, 3)                                # principal cube roots of +-i, written out
    root = root.subs({(-sp.I) ** third: (sp.sqrt(3) - sp.I) / 2, sp.I ** third: (sp.sqrt(3) + sp.I) / 2})
    return outer * root


def _qf_sqrt(a, d):
    """Square root of a = (alpha, beta) inside Q(sqrt d) as a pair, or None if it is not a square there."""
    alpha, beta = a
    if beta == 0:
        for cand, as_v in ((alpha, False), (alpha / d, True)):          # r^2 = alpha  or  (s sqrt d)^2 = alpha
            if cand >= 0 and _is_square(int(cand.p)) and _is_square(int(cand.q)):
                r = sp.sqrt(cand)
                return (sp.Integer(0), r) if as_v else (r, sp.Integer(0))
        return None
    inner = alpha * alpha - d * beta * beta                               # (r^2 - d s^2)^2
    if inner < 0 or not (_is_square(int(inner.p)) and _is_square(int(inner.q))):
        return None
    for sign in (1, -1):
        r2 = (alpha + sign * sp.sqrt(inner)) / 2
        if r2 > 0 and _is_square(int(r2.p)) and _is_square(int(r2.q)):
            r = sp.sqrt(r2)
            return (r, beta / (2 * r))
    return None


def _is_real_value(expr) -> bool:
    return abs(sp.im(sp.N(expr, 60))) < sp.Float("1e-45")


# --------------------------------------------------------------------------
# Two blocks of three: f = g * conj(g) over Q(sqrt d)
# --------------------------------------------------------------------------
def _build_triples(y, h, blocks, lead, tol):
    def esym(block):
        a, b, c = (y[i] for i in block)
        return (a + b + c, a * b + a * c + b * c, a * b * c)

    E1, E2 = esym(blocks[0]), esym(blocks[1])
    S = [_round_int(E1[j] + E2[j], tol) for j in range(3)]
    N = [_round_int(E1[j] * E2[j], tol) for j in range(3)]
    disc = [S[j] ** 2 - 4 * N[j] for j in range(3)]
    ref = next((j for j in range(3) if disc[j] != 0), None)
    if ref is None:
        raise RuntimeError("the two cubic factors coincide")
    a_ref, d = _split_square(abs(disc[ref]))
    d = d if disc[ref] > 0 else -d
    if d == 1:
        raise RuntimeError("block cubics are rational although f is irreducible")
    rt = mp.sqrt(mp.mpf(d))                               # principal: i sqrt|d| for d < 0
    e = []
    for j in range(3):
        u = sp.Rational(S[j], 2)
        if disc[j] == 0:
            e.append((u, sp.Integer(0)))
            continue
        ratio = sp.Rational(disc[j], disc[ref])
        if ratio < 0 or not (_is_square(int(ratio.p)) and _is_square(int(ratio.q))):
            raise RuntimeError("block invariants do not share a quadratic field")
        m = sp.sqrt(ratio) * a_ref / 2
        sign = 1 if abs(E1[j] - (_mpq(u) + _mpq(m) * rt)) <= abs(E1[j] - (_mpq(u) - _mpq(m) * rt)) else -1
        e.append((u, sign * m))

    # exact certificate in the monic integer model: g(y) * conj g(y) == h(y)
    g = [(sp.Integer(1), sp.Integer(0)), _qf_scale(e[0], -1), e[1], _qf_scale(e[2], -1)]
    gbar = [(u, -v) for u, v in g]
    prod = [(sp.Integer(0), sp.Integer(0))] * 7
    for i, a in enumerate(g):
        for j, b in enumerate(gbar):
            prod[i + j] = _qf_add(prod[i + j], _qf_mul(a, b, d))
    if any(v != 0 for _, v in prod) or [u for u, _ in prod] != [sp.Integer(c) for c in h]:
        raise PrecisionError

    # monic cubic in x = y / lead:  x^3 + c1 x^2 + c2 x + c3
    c1, c2, c3 = (_qf_scale(g[k], sp.Rational(1, lead**k)) for k in (1, 2, 3))
    third = sp.Rational(1, 3)
    p = _qf_add(c2, _qf_scale(_qf_mul(c1, c1, d), -third))
    c1c = _qf_mul(_qf_mul(c1, c1, d), c1, d)
    q = _qf_add(_qf_scale(c1c, sp.Rational(2, 27)), _qf_scale(_qf_mul(c1, c2, d), -third), c3)
    D = _qf_add(_qf_scale(_qf_mul(q, q, d), sp.Rational(1, 4)), _qf_scale(_qf_mul(_qf_mul(p, p, d), p, d), sp.Rational(1, 27)))
    root_d = sp.sqrt(d)

    halves = []
    for sign in (1, -1):
        ex = lambda el: el[0] + sign * el[1] * root_d            # noqa: E731
        exact = _qf_sqrt(D, d)
        if exact is not None:                                    # the discriminant is a square in Q(sqrt d)
            sq = ex(exact)
        elif D[1] == 0:
            sq = sp.sqrt(D[0])
        elif d > 0:
            val = ex(D)
            sq = sp.sqrtdenest(sp.sqrt(val)) if _real_sign(val) >= 0 else sp.I * sp.sqrtdenest(sp.sqrt(-val))
        else:
            sq = sp.sqrt(sp.expand(ex(D)))
        A = sp.expand(-ex(q) / 2 + sq)
        if abs(sp.N(A, 60)) < sp.Float("1e-45"):
            A = sp.expand(-ex(q) / 2 - sq)
        C = _cube_root(A, _is_real_value(A))
        m, n = ex(_qf_scale(c1, -third)), ex(_qf_scale(p, -third))
        halves.append({"sign": sign, "m": m, "n": n, "C": C,
                       "cubic": _x**3 + ex(c1) * _x**2 + ex(c2) * _x + ex(c3)})

    roots, lines, where = [], [], [(OMEGA_SYM, _OMEGA)]
    for half, name in zip(halves, ("C_{+}", "C_{-}")):
        Csym = sp.Symbol(name)
        where.append((Csym, half["C"]))
        for k, (w, wi, wname) in enumerate(((1, 1, 1), (_OMEGA, _OMEGA_BAR, OMEGA_SYM), (_OMEGA_BAR, _OMEGA, OMEGA_SYM**2))):
            full = half["m"] + w * half["C"] + (half["n"] * wi / half["C"] if half["n"] != 0 else 0)
            shown = half["m"] + wname * Csym + (half["n"] / (wname * Csym) if half["n"] != 0 else 0)
            roots.append(full)
            lines.append(shown)
    return {"kind": "triples", "d": d, "cubics": [hh["cubic"] for hh in halves], "roots": roots, "lines": lines, "where": where}


# --------------------------------------------------------------------------
# Three blocks of two: f(x) = prod over W(w) = 0 of (x^2 - a(w) x + b(w))
# --------------------------------------------------------------------------
def _build_pairs(y, h, matching, lead, tol):
    s = [y[a] + y[b] for a, b in matching]
    p = [y[a] * y[b] for a, b in matching]
    sep = mp.mpf(10) ** (-(mp.mp.dps // 4))
    for ls, lp in ((1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (2, 1), (1, 3), (3, 1)):
        w = [ls * s[k] + lp * p[k] for k in range(3)]
        if min(abs(w[i] - w[j]) for i in range(3) for j in range(i)) > sep:
            break
    else:
        raise RuntimeError("could not find a generator of the cubic subfield")
    Wc = [1, _round_int(-(w[0] + w[1] + w[2]), tol), _round_int(w[0] * w[1] + w[0] * w[2] + w[1] * w[2], tol),
          _round_int(-(w[0] * w[1] * w[2]), tol)]
    W = sp.Poly(Wc, _t)
    disc = int(W.discriminant())
    if disc == 0:
        raise PrecisionError

    # a(w_k) = s_k and b(w_k) = p_k by interpolation; disc * coefficient is an integer
    V = mp.matrix([[1, wk, wk * wk] for wk in w])
    def interpolate(values):
        sol = mp.lu_solve(V, mp.matrix(values))
        return sp.Poly([sp.Rational(_round_int(disc * sol[i], tol), disc) for i in (2, 1, 0)], _t)
    a, b = interpolate(s), interpolate(p)

    # exact certificate: Res_t(W(t), y^2 - a(t) y + b(t)) == h(y)
    quad = sp.Poly(_y**2 - a.as_expr() * _y + b.as_expr(), _y, _t)
    if sp.Poly(sp.resultant(W.as_expr(), quad.as_expr(), _t), _y) != sp.Poly(h, _y):
        raise PrecisionError

    # in x = y / lead:  x^2 - A(w) x + B(w),  discriminant Delta(w) reduced modulo W
    A = sp.Poly(a.as_expr() / lead, _t)
    B = sp.Poly(b.as_expr() / lead**2, _t)
    Delta = (A * A - 4 * B).rem(W)
    w_exprs = _cubic_roots(*[sp.Integer(c) for c in Wc])

    roots, lines, where = [], [], []
    for k, wk in enumerate(w_exprs):
        wsym = sp.Symbol(f"w_{k}")
        where.append((wsym, wk))
        Ak, Dk = A.as_expr().subs(_t, wk), Delta.as_expr().subs(_t, wk)
        root = _sqrt_real(Dk) if _is_real_value(Dk) else sp.sqrt(Dk)
        shown = sp.sqrt(Delta.as_expr().subs(_t, wsym))
        for sign in (1, -1):
            roots.append((Ak + sign * root) / 2)
            lines.append((A.as_expr().subs(_t, wsym) + sign * shown) / 2)
    return {"kind": "pairs", "W": W, "a": A, "b": B, "delta": Delta, "roots": roots, "lines": lines, "where": where}


# --------------------------------------------------------------------------
# Irreducible sextics
# --------------------------------------------------------------------------
def _match(exprs, numeric, digits):
    """Pair each exact expression with a distinct numerical root; returns the
    reordered numerical roots and the worst error."""
    left = list(numeric)
    ordered, worst = [], mp.mpf(0)
    for e in exprs:
        ev = sp.N(e, digits + 10)
        v = mp.mpc(str(sp.re(ev)), str(sp.im(ev)))
        best = min(left, key=lambda z: abs(z - v))
        worst = max(worst, abs(best - v))
        left.remove(best)
        ordered.append(best)
    return ordered, worst


def _sympy_group(poly: sp.Poly) -> Optional[str]:
    try:
        from sympy.polys.numberfields.galoisgroups import galois_group
        return galois_group(poly, by_name=True)[0].name
    except Exception:                                      # noqa: BLE001 - the name is optional
        return None


def _attach_action(res: SexticResult, y_ordered, tol) -> None:
    """Fill res.action and res.blocks for the roots in their final order."""
    if res.galois_group is None:
        return
    res.blocks = {"triples": _block_systems(y_ordered, TRIPLES, tol)[0], "pairs": _block_systems(y_ordered, PAIRS, tol)[0]}
    action = _root_action(y_ordered, res.galois_group, tol)
    if action is not None:
        every = [p for kind in res.blocks.values() for p in kind]
        if not all(_preserves(g, p) for g in action["generators"] for p in every):
            action = None                                  # inconsistent with the block systems: do not show it
    res.action = action


def _analyze_irreducible(res: SexticResult, a: Sequence[int], with_action: bool = False) -> None:
    dps = mp.mp.dps
    tol = mp.mpf(10) ** (-(dps // 3))
    lead = a[0]
    h = [1] + [a[k] * lead ** (k - 1) for k in range(1, 7)]      # monic integer model, roots y = lead * x
    y = _polyroots(h)
    res.scale, res.precision = lead, dps
    res.discriminant = sp.discriminant(res.poly)
    res.real_root_count = sum(1 for v in y if abs(mp.im(v)) < tol)

    triples, info3 = _block_systems(y, TRIPLES, tol)
    pairs, info2 = _block_systems(y, PAIRS, tol)
    res.resolvents = {"triples": info3, "pairs": info2}
    res.structures = (["triples"] if triples else []) + (["pairs"] if pairs else [])
    res.solvable = bool(triples or pairs)

    name = _sympy_group(res.poly)
    if name is not None and GROUPS[name]["solvable"] != res.solvable:
        raise RuntimeError(f"block structure and SymPy's Galois group ({name}) disagree")
    res.galois_group = name

    xs = [v / lead for v in y]
    if not res.solvable:
        res.numeric_roots = xs
        if with_action:
            _attach_action(res, y, tol)
        return

    candidates = []
    if triples:
        candidates.append(_build_triples(y, h, triples[0], lead, tol))
    if pairs:
        candidates.append(_build_pairs(y, h, pairs[0], lead, tol))
    best = min(candidates, key=lambda c: sum(sp.count_ops(r) for r in c["roots"]))
    digits = min(dps, 60)
    ordered, worst = _match(best["roots"], xs, digits)
    if worst > mp.mpf(10) ** (-(digits - 20)):
        raise PrecisionError
    res.structure, res.detail = best["kind"], best
    res.roots, res.lines, res.where = best["roots"], best["lines"], best["where"]
    res.numeric_roots = ordered
    res.max_error = sp.Float(str(worst), 5)
    if with_action:
        _attach_action(res, [v * lead for v in ordered], tol)


# --------------------------------------------------------------------------
# Reducible sextics
# --------------------------------------------------------------------------
def _analyze_reducible(res: SexticResult) -> None:
    res.roots, res.numeric_roots, res.parts = [], [], []
    solvable, worst = True, sp.Float(0)
    for fac, mult in res.factors:
        deg = fac.degree()
        part = {"factor": fac, "multiplicity": mult, "group": None, "roots": None}
        numeric = list(fac.nroots(n=50, maxsteps=500))
        if deg == 5:
            sub = quintic.solve_quintic(fac.all_coeffs())
            part["group"] = sub.galois_group
            if sub.solvable:
                part["roots"] = list(sub.roots)
        elif deg == 4:
            part["roots"] = [_tidy(r) for r in _quartic_roots(*fac.all_coeffs())]
        elif deg == 3:
            part["roots"] = [_tidy(r) for r in _cubic_roots(*fac.all_coeffs())]
        else:
            part["roots"] = [_tidy(r) for r in sp.roots(fac, multiple=True)]
        if part["roots"] is None:
            solvable = False
            res.numeric_roots += numeric * mult
        else:
            left = list(numeric)
            for r in part["roots"]:
                v = sp.N(r, 50)
                best = min(left, key=lambda t: abs(t - v))
                worst = max(worst, abs(best - v))
                left.remove(best)
                res.numeric_roots += [best] * mult
            if worst > sp.Float("1e-30"):
                raise RuntimeError(f"radical expressions for {fac.as_expr()} failed the numerical check")
            res.roots += [(r, mult) for r in part["roots"]]
        res.parts.append(part)
    res.solvable = solvable
    res.max_error = sp.Float(worst, 5)
    res.numeric_roots = [sp.re(v) if abs(sp.im(v)) < sp.Float("1e-25") else v for v in res.numeric_roots]
    res.real_root_count = sum(1 for v in res.numeric_roots if sp.im(v) == 0)
    degs = " * ".join(str(f.degree()) + (f"^{m}" if m > 1 else "") for f, m in res.factors)
    if solvable:
        res.notes.append(f"Reducible over Q (factor degrees {degs}); every factor is solvable by radicals.")
    else:
        res.notes.append(f"Reducible over Q (factor degrees {degs}), but the quintic factor is not solvable by radicals.")


# --------------------------------------------------------------------------
# Public entry point
# --------------------------------------------------------------------------
def solve_sextic(coeffs: Sequence, max_precision: int = 20000, with_action: bool = False) -> SexticResult:
    """Analyse a6 x^6 + ... + a0 with rational coefficients (a6..a0).

    with_action=True also works out how the Galois group permutes the roots
    in the order they are returned (res.action, res.blocks)."""
    if len(coeffs) != 7:
        raise ValueError("expected seven coefficients a6 a5 a4 a3 a2 a1 a0")
    q = [_to_rational(c) for c in coeffs]
    if q[0] == 0:
        raise ValueError("leading coefficient a6 is zero: not a sextic")
    poly = sp.Poly(q, _x, domain="QQ")
    _, factors = poly.factor_list()
    irreducible = len(factors) == 1 and factors[0][1] == 1
    if not irreducible:
        res = SexticResult(coeffs=q, poly=poly, irreducible=False, solvable=False, factors=factors)
        _analyze_reducible(res)
        return res

    den = sp.ilcm(*[c.q for c in q])
    a = [int(c * den) for c in q]
    g = gcd(*a)
    a = [v // g for v in a]
    if a[0] < 0:
        a = [-v for v in a]
    h_max = max(abs(a[k]) * a[0] ** (k - 1) for k in range(1, 7))
    dps = 100 + int(40 * mp.log10(h_max + 2))
    while True:
        try:
            with mp.workdps(dps):
                res = SexticResult(coeffs=q, poly=poly, irreducible=True, solvable=False, factors=factors)
                _analyze_irreducible(res, a, with_action)
                cut = mp.mpf(10) ** (-(dps // 3))
                res.numeric_roots = [
                    sp.Float(str(mp.re(v)), 30) + sp.I * sp.Float(str(mp.im(v)), 30) if abs(mp.im(v)) > cut
                    else sp.Float(str(mp.re(v)), 30) for v in res.numeric_roots]
            return res
        except PrecisionError:
            dps *= 2
            if dps > max_precision:
                raise RuntimeError("could not certify the computation; raise max_precision") from None


# --------------------------------------------------------------------------
# Command line
# --------------------------------------------------------------------------
def _show(label, expr, style):
    if style == "latex":
        return f"{label} = {sp.latex(expr)}"
    if style == "plain":
        return f"{label} = {sp.sstr(expr)}"
    return quintic._show(label, expr, "pretty")


def structure_text(res: SexticResult) -> str:
    if res.structure == "triples":
        return (f"Over Q(sqrt({res.detail['d']})) the sextic is the product of two conjugate cubics; "
                "each is solved by Cardano's formula.")
    return ("The roots pair up: f(x) is the product of x^2 - a(w) x + b(w) over the three roots w of the cubic "
            f"{sp.sstr(res.detail['W'].as_expr())} = 0; solve the cubic, then three quadratics.")


def report(res: SexticResult, style: str = "pretty", digits: int = 20) -> str:
    out = [f"f(x) = {sp.latex(res.poly.as_expr()) if style == 'latex' else sp.sstr(res.poly.as_expr())}", ""]
    if res.irreducible:
        out.append("Irreducible over Q.")
        if res.galois_group:
            g = GROUPS[res.galois_group]
            out.append(f"Galois group: {res.galois_group} (6T{g['t']}), {g['description']}, order {g['order']}")
    else:
        out.append("Factorisation over Q: " + " * ".join(
            f"({sp.sstr(f.as_expr())})" + (f"^{m}" if m > 1 else "") for f, m in res.factors))
    out += ["", "SOLVABLE BY RADICALS: " + ("YES" if res.solvable else "NO")]
    out += ["  " + n for n in res.notes]
    if res.irreducible and res.solvable:
        out += ["  " + structure_text(res), "", "Roots:", ""]
        for i, line in enumerate(res.lines):
            out += [quintic._indent(_show(f"x{i}", line, style), 2), ""]
        out += ["where", ""]
        for sym, expr in res.where:
            out += [quintic._indent(_show(str(sym), expr, style), 2), ""]
    elif not res.irreducible:
        i = 0
        for part in res.parts:
            if part["roots"] is None:
                out += ["", f"  The factor {sp.sstr(part['factor'].as_expr())} has Galois group {part['group']}: no radical form."]
                continue
            for r in part["roots"]:
                out += ["", quintic._indent(_show(f"x{i}", r, style), 2)]
                i += 1
        out.append("")
    else:
        out += ["", "No expression in radicals exists for the roots."]
    out.append("Numerical values:")
    out += [f"  x{i} ~ {_fmt_num(v, digits)}" for i, v in enumerate(res.numeric_roots)]
    if res.max_error is not None and res.solvable:
        places = 45 if res.max_error < sp.Float("1e-45") else int(-sp.log(res.max_error, 10))
        out += ["", f"Check: the radical expressions agree with the numerical roots to {places} decimal places."]
    return "\n".join(out)


_NUMBER = re.compile(r"^[+-]?(\d+(\.\d*)?|\.\d+)([eE][+-]?\d+)?(/\d+)?$")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Decide whether a sextic is solvable by radicals and, if so, solve it.")
    ap.add_argument("coeffs", nargs=7, metavar="A", help="a6 a5 a4 a3 a2 a1 a0 (integers, fractions or decimals)")
    ap.add_argument("--format", choices=("pretty", "plain", "latex"), default="pretty")
    ap.add_argument("--digits", type=int, default=20)
    argv = list(sys.argv[1:] if argv is None else argv)
    nums = [t for t in argv if _NUMBER.match(t)]
    args = ap.parse_args([t for t in argv if not _NUMBER.match(t)] + ["--"] + nums)
    try:
        res = solve_sextic(args.coeffs)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(report(res, style=args.format, digits=args.digits))
    return 0


if __name__ == "__main__":
    sys.exit(main())

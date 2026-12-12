#!/usr/bin/env python3
"""Decide whether an octic with rational coefficients is solvable by radicals,
identify its Galois group among the 50 transitive groups of degree 8, and write
the roots in radicals when it is solvable.

Solvability.  Of the 50 groups, 45 are solvable.  Every imprimitive one is: it
preserves either four blocks of two roots (and lies in S2 wr S4, order 384) or
two blocks of four (and lies in S4 wr S2, order 1152).  Of the seven primitive
groups only C2^3:C7 = AGL(1,8) and C2^3:(C7:C3) = AGammaL(1,8) are solvable;
PSL(2,7), PGL(2,7), AGL(3,2), A8 and S8 are not.

Galois group.  The group is found by descending through the lattice of
transitive groups (Stauduhar's method).  Suppose the group G is known to lie
in K, for the roots in some order, and let M be a maximal transitive subgroup
of K.  octic_groups.py supplies a polynomial F in the roots whose stabiliser
in K is exactly M; its images F_1 .. F_k under K (k = [K:M]) are permuted by
G, so prod (X - F_i) has integer coefficients.  If no F_i is an integer, G lies
in no conjugate of M.  If some F_i is an integer n and no other F_j equals n,
G lies in the conjugate of M that fixes F_i, and the roots are reordered
accordingly.  That F_i equals n exactly is certified by the size of the
integer prod (n - F_j): it is computed to be smaller than 1 in absolute value,
so it is 0.  Three exact shortcuts avoid most of the numerical work:
Dedekind's theorem (factor degrees modulo p are cycle types of G, which rules
out every M that lacks such a type), the discriminant (G lies in A8 exactly
when it is a square), and repeated values are separated by a Tschirnhaus
transformation.  When no maximal subgroup survives, G = K, and the final
ordering shows exactly which permutations of the roots belong to G.

Radical formulas.
  * four blocks of two:  f(x) = prod_w (x^2 - a(w) x + b(w)) over the roots w
    of a quartic W; solve W by Ferrari, then four quadratics.
  * two blocks of four (and no blocks of two):  f = g * g' over a quadratic
    field Q(sqrt d) with g a quartic; Ferrari's method over Q(sqrt d).
  * the two primitive solvable groups:  with V = C2^3 acting regularly, the
    seven sums theta_c = sum_v c(v) x_v over the non-trivial characters c of V
    have squares that are the roots of a septic with group C7 or C7:C3, which
    septic.py solves; then x_v = (sum of the roots + sum_c c(v) theta_c) / 8.
Each decomposition is verified in exact arithmetic (a resultant, or a product
in Q(sqrt d)), and every formula is checked numerically against the roots.

Reducible octics are handled factor by factor with the solvers for degrees
1 to 7.
"""
from __future__ import annotations

import argparse
import functools
import re
import sys
from dataclasses import dataclass, field
from math import gcd, log2
from typing import Optional, Sequence

import mpmath as mp
import sympy as sp

import octic_groups as og
import quintic
import septic
import sextic
from quintic import (PrecisionError, _PHIS, _cubic_roots, _fmt_num, _mpq, _polyroots, _quartic_roots, _round_int,
                     _split_square, _sqrt_real, _tidy, _to_rational)
from septic import _integer_scale, _is_square, cycle_pattern
from sextic import _cube_root, _is_real_value, _qf_add, _qf_mul, _qf_scale, _qf_sqrt

__all__ = ["solve_octic", "report", "OcticResult", "GROUPS"]

_x, _y, _X, _t = sp.symbols("x y X t")

GROUPS = {g.key: dict(latex=g.latex, text=g.text, order=g.order, solvable=g.solvable, t=g.t, description=g.description,
                      factors=g.factors, library_name=g.library_name) for g in og.GROUPS}
PRIME_LIMIT = 400
# Tschirnhaus transformations.  Pure equations x^8 = c make every invariant of degree
# not divisible by 8 vanish, so the list has to reach high degrees.
PHIS = list(_PHIS) + [
    ("y^4 + y", lambda y: y**4 + y),
    ("y^5 + y^2", lambda y: y**5 + y * y),
    ("y^6 + y^5 + y", lambda y: y**6 + y**5 + y),
    ("y^7 + 2y^6 + y^3 + y", lambda y: y**7 + 2 * y**6 + y**3 + y),
    ("y^7 - y^5 + 2y^4 + y^2", lambda y: y**7 - y**5 + 2 * y**4 + y * y),
    ("y^7 + y^6 - 3y^5 + y^4 + 2y^3 - y^2 + y", lambda y: y**7 + y**6 - 3 * y**5 + y**4 + 2 * y**3 - y * y + y),
]


@dataclass
class OcticResult:
    coeffs: list
    poly: sp.Poly
    irreducible: bool
    solvable: bool
    factors: list = field(default_factory=list)
    galois_group: Optional[str] = None          # "8T1" .. "8T50" (irreducible only)
    real_root_count: Optional[int] = None
    numeric_roots: list = field(default_factory=list)
    roots: Optional[list] = None                # radical expressions aligned with numeric_roots (None for the affine form)
    structure: Optional[str] = None             # "pairs", "quads" or "affine": the decomposition used
    detail: dict = field(default_factory=dict)
    lines: list = field(default_factory=list)   # the eight roots in named symbols
    where: list = field(default_factory=list)   # [(symbol, expression)]
    inner: Optional[septic.SepticResult] = None  # affine form: the septic whose roots are the squares
    parts: list = field(default_factory=list)   # reducible case: one dict per factor
    discriminant: Optional[sp.Rational] = None
    scale: Optional[int] = None
    precision: Optional[int] = None
    # certificates
    patterns: list = field(default_factory=list)   # [(p, factor degrees mod p)], one per cycle type seen
    steps: list = field(default_factory=list)      # the descent: dicts from, to, index, even, value, transform, e
    excluded: list = field(default_factory=list)   # why each maximal subgroup of the final group is ruled out
    action: Optional[dict] = None                  # generators, elements, blocks for the roots as listed
    max_error: Optional[sp.Float] = None
    notes: list = field(default_factory=list)


# --------------------------------------------------------------------------
# roots to any precision, in a fixed order
# --------------------------------------------------------------------------
class _Roots:
    def __init__(self, h):
        self.h = [int(c) for c in h]
        n = len(self.h) - 1
        self.dh = [c * (n - i) for i, c in enumerate(self.h[:-1])]
        self.base = None
        self.base_dps = 0
        self.cache = {}
        self.max_dps = 0

    def at(self, dps: int):
        """The roots to dps digits (use them inside mp.workdps(dps))."""
        dps = 1 << max(6, int(dps - 1).bit_length())            # 64, 128, 256, ...
        self.max_dps = max(self.max_dps, dps)
        if dps in self.cache:
            return self.cache[dps]
        if self.base is None:
            size = sum(len(str(abs(c))) for c in self.h)
            self.base_dps = 80 + 2 * size
            with mp.workdps(self.base_dps):
                self.base = _polyroots(self.h)
        with mp.workdps(dps + 20):
            y = [mp.mpc(v) for v in self.base]
            if dps + 20 > self.base_dps - 20:
                for _ in range(int(log2((dps + 20) / (self.base_dps - 30))) + 3):
                    y = [v - mp.polyval(self.h, v) / mp.polyval(self.dh, v) for v in y]
                if max(abs(mp.polyval(self.h, v)) for v in y) > mp.mpf(10) ** (-(dps // 2)):
                    raise RuntimeError("could not refine the roots")
        self.cache[dps] = y
        return y


# --------------------------------------------------------------------------
# the descent
# --------------------------------------------------------------------------
def _act(p, e):
    """Exponent vector of the monomial x^e after x_i -> x_p(i)."""
    out = [0] * 8
    for i, v in enumerate(e):
        out[p[i]] = v
    return tuple(out)


@functools.lru_cache(maxsize=None)
def _edge_images(t: int, idx: int):
    """The [K:M] images of the invariant of the idx-th maximal subgroup M of K = 8Tt:
    a list of (tau, monomials), identity first, where the monomials (each a tuple of
    (variable, exponent)) sum to the image fixed by tau M tau^-1."""
    K = og.group(t)
    edge = K.maximal[idx]
    M = og.group(edge["t"])
    rho, e = edge["rho"], edge["e"]
    orbit = frozenset(_act(og.conjugate(rho, m), e) for m in M.elements)
    images = {orbit: og.IDENTITY}
    frontier = [orbit]
    while frontier:
        nxt = []
        for o in frontier:
            for g in K.generators:
                img = frozenset(_act(g, v) for v in o)
                if img not in images:
                    images[img] = og.mul(g, images[o])
                    nxt.append(img)
        frontier = nxt
    if len(images) != edge["index"]:
        raise RuntimeError(f"8T{t}: invariant for 8T{edge['t']} has {len(images)} images, expected {edge['index']}")
    return [(tau, tuple(tuple((i, k) for i, k in enumerate(v) if k) for v in sorted(o))) for o, tau in images.items()]


def _values(images, a):
    top = max(k for _, vecs in images for vec in vecs for _, k in vec)
    pw = [[mp.mpf(1)] for _ in a]
    for i, v in enumerate(a):
        for _ in range(top):
            pw[i].append(pw[i][-1] * v)
    out = []
    for _, vecs in images:
        total = mp.mpf(0)
        for vec in vecs:
            term = pw[vec[0][0]][vec[0][1]]
            for i, k in vec[1:]:
                term = term * pw[i][k]
            total += term
        out.append(total)
    return out


def _test_edge(roots: _Roots, order, t: int, idx: int):
    """Does the group, known to lie in K = 8Tt for the roots in this order, lie in a
    K-conjugate of the idx-th maximal subgroup?  Returns (tau, n, transformation) for a
    certified simple integer value, or None when no image of the invariant is an integer."""
    images = _edge_images(t, idx)
    for name, phi in PHIS:
        dps = 64
        while True:
            with mp.workdps(dps):
                y = roots.at(dps)
                vals = _values(images, [phi(y[i]) for i in order])
                size = int(mp.log10(max(abs(v) for v in vals) + 1))
            if size + 50 <= dps:
                break
            dps = size + 70
        with mp.workdps(dps):
            near = [(k, int(mp.nint(mp.re(v)))) for k, v in enumerate(vals) if abs(v - mp.nint(mp.re(v))) < mp.mpf("1e-20")]
            if not near:
                return None
            repeated = False
            for k, n in near:
                if any(j != k and abs(v - n) < mp.mpf("1e-15") for j, v in enumerate(vals)):
                    repeated = True
                    continue
                # |prod over the other images of (n - F_j)|, as a power of ten
                span = int(sum(mp.log10(max(abs(n - v), 1)) for j, v in enumerate(vals) if j != k)) + 1
                hi = size + span + 60
                with mp.workdps(hi):
                    yh = roots.at(hi)
                    exact = _values([images[k]], [phi(yh[i]) for i in order])[0]
                    if abs(exact - n) < mp.mpf(10) ** (-(span + 25)):
                        return images[k][0], n, name
            if not repeated:
                return None
    raise RuntimeError("every Tschirnhaus transformation gave a repeated value")


def _descend(roots: _Roots, square: bool, patterns):
    """(t, order, steps, excluded): the group is exactly 8Tt acting on the positions of
    the roots listed in `order`."""
    seen = {}
    for p, pat in patterns:
        seen.setdefault(pat, p)

    def blocker(t):
        types = og.types_of(t)
        for pat, p in seen.items():
            if pat not in types:
                return p, pat
        return None

    t, order, steps = 50, list(range(8)), []
    while True:
        K = og.group(t)
        excluded, nxt = [], None
        if square and not K.even:
            edge = next((e for e in K.maximal if e["even"]), None)
            if edge is None:
                raise RuntimeError(f"square discriminant, but the even part of {K.key} is not transitive")
            nxt = (edge, og.IDENTITY, None, None)
        else:
            for idx, edge in enumerate(K.maximal):
                M = og.group(edge["t"])
                row = {"t": edge["t"], "index": edge["index"], "conjugates": edge.get("conjugates")}
                if not square and M.even:
                    excluded.append(dict(row, why="parity"))
                    continue
                b = blocker(edge["t"])
                if b is not None:
                    excluded.append(dict(row, why="type", prime=b[0], pattern=b[1]))
                    continue
                hit = _test_edge(roots, order, t, idx)
                if hit is None:
                    excluded.append(dict(row, why="resolvent", e=edge["e"]))
                    continue
                nxt = (edge,) + hit
                break
        if nxt is None:
            return t, order, steps, excluded
        edge, tau, n, name = nxt
        pi = og.mul(tau, edge["rho"])
        order = [order[pi[i]] for i in range(8)]
        steps.append({"from": t, "to": edge["t"], "index": edge["index"], "even": edge["even"], "value": n,
                      "transform": name, "e": edge["e"]})
        t = edge["t"]


def galois_group(a: Sequence[int], limit: int = PRIME_LIMIT):
    """Galois group of an irreducible octic with integer coefficients: (key, certificate dict)."""
    res = OcticResult(coeffs=list(a), poly=sp.Poly(a, _x), irreducible=True, solvable=False)
    order, _ = _identify(res, list(a))
    return res.galois_group, {"patterns": res.patterns, "steps": res.steps, "excluded": res.excluded, "order": order}


def _identify(res: OcticResult, a):
    first = a[0]
    lead = _integer_scale(a)
    if any(a[k] * lead**k % first for k in range(1, 9)):
        raise RuntimeError("integer model is not integral")
    h = [1] + [a[k] * lead**k // first for k in range(1, 9)]
    disc = int(sp.Poly(a, _x).discriminant())
    square = _is_square(disc)
    seen = {}
    for p in sp.primerange(2, PRIME_LIMIT):
        if first % p == 0 or disc % p == 0:
            continue
        pat = cycle_pattern(a, p)
        if pat is not None:
            seen.setdefault(pat, p)
    res.patterns = sorted(((p, pat) for pat, p in seen.items()))
    roots = _Roots(h)
    t, order, res.steps, res.excluded = _descend(roots, square, res.patterns)
    res.galois_group = og.group(t).key
    res.scale = lead
    res.precision = roots.max_dps or None
    return order, (roots, h, lead)


# --------------------------------------------------------------------------
# radical formulas
# --------------------------------------------------------------------------
def _tidy_safe(expr):
    """quintic._tidy, giving up quietly where SymPy's denesting cannot compare non-real numbers."""
    try:
        return _tidy(expr)
    except (TypeError, ValueError, NotImplementedError):
        return expr


def _sqrt_branch(expr):
    """Principal square root with the branch made explicit for real arguments."""
    if _is_real_value(expr):
        return _sqrt_real(expr)
    return sp.sqrt(expr)


def _poly_from_roots(values, tol):
    c = [mp.mpf(1)]
    for v in values:
        c = [(c[i] if i < len(c) else 0) - (v * c[i - 1] if i > 0 else 0) for i in range(len(c) + 1)]
    return [_round_int(v, tol) for v in c]


_COMBOS = ((1, 0), (0, -1), (0, 1), (1, 1), (1, -1), (1, 2), (2, 1), (1, -2), (2, -1), (1, 3), (3, 1), (1, -3), (3, -1))


def _pairs_field(y, matching, tol):
    """The quartic W whose roots generate the field of the four blocks, with the
    values w_k and the sums and products of the pairs."""
    s = [y[a] + y[b] for a, b in matching]
    p = [y[a] * y[b] for a, b in matching]
    sep = mp.mpf(10) ** (-(mp.mp.dps // 4))
    for ls, lp in _COMBOS:
        w = [ls * s[k] + lp * p[k] for k in range(4)]
        if min(abs(w[i] - w[j]) for i in range(4) for j in range(i)) > sep:
            return _poly_from_roots(w, tol), w, s, p
    raise RuntimeError("could not find a generator of the quartic subfield")


def _build_pairs(y, h, matching, lead, tol):
    """f(x) = prod over W(w) = 0 of (x^2 - A(w) x + B(w))."""
    Wc, w, s, p = _pairs_field(y, matching, tol)
    W = sp.Poly(Wc, _t)
    disc = int(W.discriminant())
    if disc == 0:
        raise PrecisionError
    V = mp.matrix([[1, wk, wk * wk, wk**3] for wk in w])

    def interpolate(values):
        sol = mp.lu_solve(V, mp.matrix(values))
        return sp.Poly([sp.Rational(_round_int(disc * sol[i], tol), disc) for i in (3, 2, 1, 0)], _t)

    a, b = interpolate(s), interpolate(p)
    # exact certificate: Res_t(W(t), y^2 - a(t) y + b(t)) == h(y)
    quad = _y**2 - a.as_expr() * _y + b.as_expr()
    if sp.Poly(sp.resultant(W.as_expr(), quad, _t), _y) != sp.Poly(h, _y):
        raise PrecisionError

    A = sp.Poly(a.as_expr() / lead, _t)
    B = sp.Poly(b.as_expr() / lead**2, _t)
    half = A * sp.Rational(1, 2)
    quarter = (half * half - B).rem(W)                      # (A/2)^2 - B: the roots are A/2 +- sqrt(quarter)
    w_exprs = [_tidy_safe(r) for r in _quartic_roots(*[sp.Integer(c) for c in Wc])]

    roots, lines, where = [], [], []
    for k, wk in enumerate(w_exprs):
        wsym = sp.Symbol(f"w_{k}")
        where.append((wsym, wk))
        hk, qk = half.as_expr().subs(_t, wk), quarter.as_expr().subs(_t, wk)
        root = _sqrt_branch(qk)
        shown = sp.sqrt(quarter.as_expr().subs(_t, wsym))
        for sign in (1, -1):
            roots.append(hk + sign * root)       # no denesting here: SymPy's sqrtdenest can stall on non-real radicands
            lines.append(half.as_expr().subs(_t, wsym) + sign * shown)
    return {"kind": "pairs", "W": W, "a": A, "b": B, "quarter": quarter, "roots": roots, "lines": lines, "where": where}


def _build_quads(y, h, blocks, lead, tol):
    """f = g * conj(g) over Q(sqrt d), each quartic solved by Ferrari's method."""
    def esym(block):
        c = [mp.mpf(1)]
        for i in block:
            c = [(c[k] if k < len(c) else 0) + (y[i] * c[k - 1] if k > 0 else 0) for k in range(len(c) + 1)]
        return c[1:]

    E1, E2 = esym(blocks[0]), esym(blocks[1])
    S = [_round_int(E1[j] + E2[j], tol) for j in range(4)]
    Nn = [_round_int(E1[j] * E2[j], tol) for j in range(4)]
    disc = [S[j] ** 2 - 4 * Nn[j] for j in range(4)]
    ref = next((j for j in range(4) if disc[j] != 0), None)
    if ref is None:
        raise RuntimeError("the two quartic factors coincide")
    a_ref, d = _split_square(abs(disc[ref]))
    d = d if disc[ref] > 0 else -d
    if d == 1:
        raise RuntimeError("block quartics are rational although f is irreducible")
    rt = mp.sqrt(mp.mpf(d))
    e = []
    for j in range(4):
        u = sp.Rational(S[j], 2)
        if disc[j] == 0:
            e.append((u, sp.Integer(0)))
            continue
        ratio = sp.Rational(disc[j], disc[ref])
        if ratio < 0 or not (_is_square(int(ratio.p)) and _is_square(int(ratio.q))):
            raise PrecisionError
        m = sp.sqrt(ratio) * a_ref / 2
        sign = 1 if abs(E1[j] - (_mpq(u) + _mpq(m) * rt)) <= abs(E1[j] - (_mpq(u) - _mpq(m) * rt)) else -1
        e.append((u, sign * m))

    # exact certificate in the monic integer model: g(y) * conj g(y) == h(y)
    g = [(sp.Integer(1), sp.Integer(0)), _qf_scale(e[0], -1), e[1], _qf_scale(e[2], -1), e[3]]
    gbar = [(u, -v) for u, v in g]
    prod = [(sp.Integer(0), sp.Integer(0))] * 9
    for i, ca in enumerate(g):
        for j, cb in enumerate(gbar):
            prod[i + j] = _qf_add(prod[i + j], _qf_mul(ca, cb, d))
    if any(v != 0 for _, v in prod) or [u for u, _ in prod] != [sp.Integer(c) for c in h]:
        raise PrecisionError

    mulq = lambda *items: functools.reduce(lambda p_, q_: _qf_mul(p_, q_, d), items)        # noqa: E731
    R = sp.Rational
    b, c, dd, ee = (_qf_scale(g[k], R(1, lead**k)) for k in (1, 2, 3, 4))
    p = _qf_add(c, _qf_scale(mulq(b, b), R(-3, 8)))
    q = _qf_add(dd, _qf_scale(mulq(b, c), R(-1, 2)), _qf_scale(mulq(b, b, b), R(1, 8)))
    r = _qf_add(ee, _qf_scale(mulq(b, dd), R(-1, 4)), _qf_scale(mulq(b, b, c), R(1, 16)), _qf_scale(mulq(b, b, b, b), R(-3, 256)))
    root_d = sp.sqrt(d)
    roots, lines, where, quartics = [], [], [], []
    for sign, tag in ((1, "+"), (-1, "-")):
        ex = lambda el: el[0] + sign * el[1] * root_d            # noqa: E731
        shift = ex(_qf_scale(b, R(-1, 4)))
        quartics.append(_x**4 + ex(b) * _x**3 + ex(c) * _x**2 + ex(dd) * _x + ex(ee))
        if q == (0, 0):
            # biquadratic in x - shift
            delta = _qf_add(mulq(p, p), _qf_scale(r, -4))
            exact = _qf_sqrt(delta, d)
            sq = ex(exact) if exact is not None else _sqrt_branch(sp.expand(ex(delta)))
            for s2 in (1, -1):
                z = sp.expand((-ex(p) + s2 * sq) / 2)
                zsym = sp.Symbol(f"z_{{{tag}{'+' if s2 > 0 else '-'}}}")
                where.append((zsym, z))
                val = _sqrt_branch(z)
                for s3 in (1, -1):
                    roots.append(shift + s3 * val)
                    lines.append(shift + s3 * sp.sqrt(zsym))
            continue
        # resolvent cubic m^3 + p m^2 + (p^2/4 - r) m - q^2/8 = 0, by Cardano over Q(sqrt d)
        c2, c1, c0 = p, _qf_add(_qf_scale(mulq(p, p), R(1, 4)), _qf_scale(r, -1)), _qf_scale(mulq(q, q), R(-1, 8))
        P = _qf_add(c1, _qf_scale(mulq(c2, c2), R(-1, 3)))
        Q = _qf_add(_qf_scale(mulq(c2, c2, c2), R(2, 27)), _qf_scale(mulq(c2, c1), R(-1, 3)), c0)
        D = _qf_add(_qf_scale(mulq(Q, Q), R(1, 4)), _qf_scale(mulq(P, P, P), R(1, 27)))
        exact = _qf_sqrt(D, d)
        if exact is not None:
            sq = ex(exact)
        elif D[1] == 0:
            sq = sp.sqrt(D[0])
        else:
            sq = _sqrt_branch(sp.expand(ex(D)))
        A = sp.expand(-ex(Q) / 2 + sq)
        if abs(sp.N(A, 60)) < sp.Float("1e-45"):
            A = sp.expand(-ex(Q) / 2 - sq)
        C = _cube_root(A, _is_real_value(A))
        Csym, msym, Ssym = (sp.Symbol(f"{n}_{{{tag}}}") for n in "CmS")
        base = ex(_qf_scale(c2, R(-1, 3)))
        if P == (0, 0):
            m, m_shown = base + C, base + Csym
        else:
            m, m_shown = base + C - ex(P) / (3 * C), base + Csym - ex(P) / (3 * Csym)
        Sv = _sqrt_branch(2 * m)
        where += [(Csym, C), (msym, m_shown), (Ssym, sp.sqrt(2 * msym))]
        for eps in (1, -1):
            inner = -2 * ex(p) - 2 * m - eps * 2 * ex(q) / Sv
            wv = _sqrt_branch(inner)
            shown = sp.sqrt(-2 * ex(p) - 2 * msym - eps * 2 * ex(q) / Ssym)
            for s3 in (1, -1):
                roots.append(shift + (eps * Sv + s3 * wv) / 2)
                lines.append(shift + (eps * Ssym + s3 * shown) / 2)
    return {"kind": "quads", "d": d, "quartics": quartics, "roots": roots, "lines": lines, "where": where}


def _build_affine(y, lead, tol):
    """The primitive solvable groups.  y (roots of the monic integer model) is ordered so
    that the group is 8T25 or 8T36 on the positions.  Returns the integer septic whose
    roots are the squares of theta_c / q, where theta_c = sum_v c(v) y_v, with the
    theta_c / q, the characters and the integer q."""
    T = og.group(25)
    V = [og.IDENTITY] + [p for p in T.elements if p != og.IDENTITY and og.mul(p, p) == og.IDENTITY]
    if len(V) != 8:
        raise RuntimeError("translation subgroup not found")
    basis = [V[1]]
    for v in V[2:]:
        if len(og.closure(basis + [v])) > len(og.closure(basis)):
            basis.append(v)
    coords = {}
    for bits in range(8):
        v = og.IDENTITY
        for k in range(3):
            if bits >> k & 1:
                v = og.mul(v, basis[k])
        coords[v[0]] = bits                                   # point v(0) <-> vector bits
    chi = lambda c, point: -1 if bin(c & coords[point]).count("1") % 2 else 1      # noqa: E731
    theta = {c: sum(chi(c, i) * y[i] for i in range(8)) for c in range(1, 8)}
    ints = _poly_from_roots([theta[c] ** 2 for c in range(1, 8)], tol)     # integer septic with roots theta_c^2
    # theta_c / q is still an algebraic integer for the largest q with q^(2k) dividing the k-th coefficient;
    # dividing it out keeps the septic, and the precision it needs, small
    q = 1
    for p in (2, 3, 5, 7, 11, 13):
        while all(ints[k] % (q * p) ** (2 * k) == 0 for k in range(1, 8)):
            q *= p
    return [ints[k] // q ** (2 * k) for k in range(8)], {c: v / q for c, v in theta.items()}, chi, q


# --------------------------------------------------------------------------
# Irreducible octics
# --------------------------------------------------------------------------
def _match_indices(exprs, numeric, digits):
    """For each exact expression the index of the numerical root it equals, and the worst error."""
    left = set(range(len(numeric)))
    picked, worst = [], mp.mpf(0)
    for e in exprs:
        ev = sp.N(e, digits + 10)
        v = mp.mpc(str(sp.re(ev)), str(sp.im(ev)))
        best = min(left, key=lambda j: abs(numeric[j] - v))
        worst = max(worst, abs(numeric[best] - v))
        left.remove(best)
        picked.append(best)
    return picked, worst


def _floats(values, cut):
    return [sp.Float(str(mp.re(v)), 30) + sp.I * sp.Float(str(mp.im(v)), 30) if abs(mp.im(v)) > cut
            else sp.Float(str(mp.re(v)), 30) for v in values]


def _weight(Wc):
    return (sum(1 for c in Wc[1:] if c), sum(len(str(abs(c))) for c in Wc))


def _analyze_irreducible(res: OcticResult, a: Sequence[int]) -> None:
    res.discriminant = sp.discriminant(res.poly)
    res.real_root_count = int(sp.Poly(a, _x).count_roots())
    order, (roots, h, lead) = _identify(res, a)
    G = og.BY_KEY[res.galois_group]
    res.solvable = G.solvable

    # the group on the original numbering: root order[i] sits at position i
    def lift(g):
        out = [0] * 8
        for i in range(8):
            out[order[i]] = order[g[i]]
        return tuple(out)

    gens = [lift(g) for g in G.generators]
    systems = [tuple(tuple(sorted(order[i] for i in block)) for block in system) for system in G.blocks]
    pair_systems = [s for s in systems if len(s) == 4]
    quad_systems = [s for s in systems if len(s) == 2]

    h_max = max(abs(c) for c in h)
    dps = 100 + int(40 * mp.log10(h_max + 2))
    final = list(range(8))
    while True:
        try:
            with mp.workdps(dps):
                tol = mp.mpf(10) ** (-(dps // 3))
                y = roots.at(dps)
                xs = [v / lead for v in y]
                if not res.solvable:
                    break
                digits = min(dps, 60)
                if pair_systems:
                    ranked = sorted(pair_systems, key=lambda s: _weight(_pairs_field(y, s, tol)[0]))
                    builds = [_build_pairs(y, h, s, lead, tol) for s in ranked[:2]]
                    best = min(builds, key=lambda c: sum(sp.count_ops(r) for r in c["roots"]))
                elif quad_systems:
                    best = _build_quads(y, h, quad_systems[0], lead, tol)
                else:
                    yo = [y[i] for i in order]
                    coeffs, theta, chi, q = _build_affine(yo, lead, tol)
                    inner = septic.solve_septic(coeffs)
                    if not (inner.irreducible and inner.solvable and inner.galois_group in ("C7", "F21")):
                        raise PrecisionError
                    numeric_b = [mp.mpf(str(sp.re(v))) for v in inner.numeric_roots]
                    signs, used = {}, {}
                    for c in range(1, 8):
                        k = min(range(7), key=lambda j: abs(numeric_b[j] - theta[c] ** 2))
                        if k in used or abs(numeric_b[k] - theta[c] ** 2) > mp.mpf("1e-20") * (1 + abs(theta[c]) ** 2):
                            raise PrecisionError
                        used[k] = c
                        principal = mp.sqrt(numeric_b[k]) if numeric_b[k] > 0 else mp.mpc(0, mp.sqrt(-numeric_b[k]))
                        signs[c] = (k, 1 if abs(theta[c] - principal) < abs(theta[c] + principal) else -1)
                    const = sp.Rational(-a[1], 8 * a[0])
                    scale = sp.Rational(8 * lead, q)
                    s_sym = [sp.Symbol(f"s_{k}") for k in range(7)]
                    b_sym = [sp.Symbol(f"b_{k}") for k in range(7)]
                    s_num = [mp.sqrt(v) if v > 0 else mp.mpc(0, mp.sqrt(-v)) for v in numeric_b]
                    lines, worst = [], mp.mpf(0)
                    for i in range(8):                               # position i holds the root order[i]
                        total, val = sp.Integer(0), mp.mpf(0)
                        for c in range(1, 8):
                            k, sg = signs[c]
                            total += sg * chi(c, i) * s_sym[k]
                            val += sg * chi(c, i) * s_num[k]
                        lines.append(const + (total if scale == 1 else sp.Mul(1 / scale, total, evaluate=False)))
                        worst = max(worst, abs(_mpq(const) + val / _mpq(scale) - xs[order[i]]))
                    if worst > mp.mpf("1e-20") * (1 + max(abs(v) for v in xs)):
                        raise RuntimeError("the affine form failed the numerical check")
                    best = {"kind": "affine", "roots": None, "lines": lines, "septic": sp.Poly(coeffs, _t), "scale": scale,
                            "where": [(s_sym[k], sp.sqrt(b_sym[k])) for k in range(7)], "negative": [v < 0 for v in numeric_b]}
                    res.inner = inner
                    final = list(order)
                    res.max_error = sp.Float(str(worst), 5)
                if best["roots"] is not None:
                    final, worst = _match_indices(best["roots"], xs, digits)
                    if worst > mp.mpf(10) ** (-(digits - 20)):
                        raise PrecisionError
                    res.max_error = sp.Float(str(worst), 5)
                res.structure, res.detail = best["kind"], best
                res.roots, res.lines, res.where = best["roots"], best["lines"], best["where"]
                break
        except PrecisionError:
            dps *= 2
            if dps > 20000:
                raise RuntimeError("could not certify the computation") from None
    with mp.workdps(dps):
        res.numeric_roots = _floats([xs[j] for j in final], mp.mpf(10) ** (-(dps // 3)))
    res.precision = max(res.precision or 0, dps)

    # the action on the roots as finally listed
    pos = [0] * 8
    for i, j in enumerate(final):
        pos[j] = i

    def relabel(g):
        out = [0] * 8
        for j in range(8):
            out[pos[j]] = pos[g[j]]
        return out

    gens = [relabel(g) for g in gens]
    relabel_system = lambda s: sorted(sorted(pos[j] for j in block) for block in s)          # noqa: E731
    res.action = {
        "generators": gens,
        "elements": [list(p) for p in sorted(og.closure([tuple(g) for g in gens]))] if G.order <= 64 else None,
        "blocks": {"pairs": [relabel_system(s) for s in pair_systems], "quads": [relabel_system(s) for s in quad_systems]},
    }


# --------------------------------------------------------------------------
# Reducible octics
# --------------------------------------------------------------------------
def _analyze_reducible(res: OcticResult) -> None:
    res.roots, res.numeric_roots, res.parts = [], [], []
    solvable, worst = True, sp.Float(0)
    for fac, mult in res.factors:
        deg = fac.degree()
        part = {"factor": fac, "multiplicity": mult, "group": None, "roots": None}
        if deg == 7:
            sub = septic.solve_septic(fac.all_coeffs())
            part["group"] = sub.galois_group
            if sub.solvable:
                part["roots"] = list(sub.radical_roots)
        elif deg == 6:
            sub = sextic.solve_sextic(fac.all_coeffs())
            part["group"] = sub.galois_group
            if sub.solvable:
                part["roots"] = list(sub.roots)
        elif deg == 5:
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
        numeric = list(fac.nroots(n=50, maxsteps=500))
        if part["roots"] is None:
            solvable = False
            res.numeric_roots += numeric * mult
        else:
            left = list(numeric)
            for r in part["roots"]:
                v = sp.N(r, 50)
                best = min(left, key=lambda z: abs(z - v))
                worst = max(worst, abs(best - v))
                left.remove(best)
                res.numeric_roots += [best] * mult
            if worst > sp.Float("1e-25"):
                raise RuntimeError(f"radical expressions for {fac.as_expr()} failed the numerical check")
            res.roots += [(r, mult) for r in part["roots"]]
        res.parts.append(part)
    res.solvable = solvable
    res.max_error = sp.Float(worst, 5)
    res.numeric_roots = [sp.re(v) if abs(sp.im(v)) < sp.Float("1e-25") else v for v in res.numeric_roots]
    res.real_root_count = sum(1 for v in res.numeric_roots if sp.im(v) == 0)
    degs = " * ".join(str(f.degree()) + (f"^{m}" if m > 1 else "") for f, m in res.factors)
    res.notes.append(f"Reducible over Q (factor degrees {degs}); " + (
        "every factor is solvable by radicals." if solvable else "one factor is not solvable by radicals."))


# --------------------------------------------------------------------------
# Public entry point
# --------------------------------------------------------------------------
def solve_octic(coeffs: Sequence) -> OcticResult:
    """Analyse a8 x^8 + ... + a0 with rational coefficients (a8..a0)."""
    if len(coeffs) != 9:
        raise ValueError("expected nine coefficients a8 ... a0")
    if not og.LATTICE_LOADED:
        raise RuntimeError("data/octic_groups.json is missing: run build_octic_groups.py")
    q = [_to_rational(c) for c in coeffs]
    if q[0] == 0:
        raise ValueError("leading coefficient a8 is zero: not an octic")
    poly = sp.Poly(q, _x, domain="QQ")
    _, factors = poly.factor_list()
    irreducible = len(factors) == 1 and factors[0][1] == 1
    res = OcticResult(coeffs=q, poly=poly, irreducible=irreducible, solvable=False, factors=factors)
    if not irreducible:
        _analyze_reducible(res)
        return res
    den = sp.ilcm(*[c.q for c in q])
    a = [int(c * den) for c in q]
    g = gcd(*a)
    a = [v // g for v in a]
    if a[0] < 0:
        a = [-v for v in a]
    _analyze_irreducible(res, a)
    return res


def warm_tables() -> None:
    og.warm_tables()
    for g in og.GROUPS:
        for idx, edge in enumerate(g.maximal):
            if not edge["even"]:
                _edge_images(g.t, idx)


def structure_text(res: OcticResult) -> str:
    if res.structure == "pairs":
        return ("The roots pair up: f(x) is the product of x^2 - a(w) x + b(w) over the four roots w of the quartic "
                f"{sp.sstr(res.detail['W'].as_expr())} = 0; solve the quartic, then four quadratics.")
    if res.structure == "quads":
        return (f"Over Q(sqrt({res.detail['d']})) the octic is the product of two conjugate quartics; "
                "each is solved by Ferrari's method.")
    return ("The group is primitive and affine: each root is a rational number plus a signed sum of seven square roots "
            f"s_k = sqrt(b_k), where b_0 .. b_6 are the roots of the solvable septic {sp.sstr(res.detail['septic'].as_expr())} = 0.")


# --------------------------------------------------------------------------
# Command line
# --------------------------------------------------------------------------
def report(res: OcticResult, digits: int = 20) -> str:
    out = [f"f(x) = {sp.sstr(res.poly.as_expr())}", ""]
    if res.irreducible:
        g = GROUPS[res.galois_group]
        G = og.BY_KEY[res.galois_group]
        out += ["Irreducible over Q.",
                f"Galois group: {res.galois_group} ({G.library_name}), {g['description']}, order {g['order']}"]
        for s in res.steps:
            how = "square discriminant" if s["even"] else f"resolvent of degree {s['index']} has the simple integer root {s['value']}"
            out.append(f"  8T{s['from']} -> 8T{s['to']}: {how}")
        for e in res.excluded:
            why = {"parity": "the discriminant is not a square", "resolvent": f"the resolvent of degree {e['index']} has no integer root"}.get(e["why"])
            if e["why"] == "type":
                why = f"factor degrees {e['pattern']} modulo {e['prime']}"
            out.append(f"  not in 8T{e['t']}: {why}")
    else:
        out.append("Factorisation over Q: " + " * ".join(
            f"({sp.sstr(f.as_expr())})" + (f"^{m}" if m > 1 else "") for f, m in res.factors))
    out += ["", "SOLVABLE BY RADICALS: " + ("YES" if res.solvable else "NO")]
    out += ["  " + n for n in res.notes]
    if res.irreducible and res.solvable:
        out += ["  " + structure_text(res), "", "Roots:", ""]
        for i, line in enumerate(res.lines):
            out.append(f"  x{i} = {sp.sstr(line)}")
        out += ["", "where", ""]
        for sym, expr in res.where:
            out.append(f"  {sym} = {sp.sstr(expr)}")
        if res.inner is not None:
            out += ["", "and b_0 .. b_6 in radicals:", ""] + ["  " + ln for ln in septic.report(res.inner, digits).split("\n")[6:]]
    elif not res.irreducible:
        i = 0
        for part in res.parts:
            if part["roots"] is None:
                out += ["", f"  The factor {sp.sstr(part['factor'].as_expr())} has Galois group {part['group']}: no radical form."]
                continue
            for r in part["roots"]:
                out += ["", f"  x{i} = {sp.sstr(r)}"]
                i += 1
    out += ["", "Numerical values:"] + [f"  x{i} ~ {_fmt_num(v, digits)}" for i, v in enumerate(res.numeric_roots)]
    return "\n".join(out)


_NUMBER = re.compile(r"^[+-]?(\d+(\.\d*)?|\.\d+)([eE][+-]?\d+)?(/\d+)?$")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Decide whether an octic is solvable by radicals and name its Galois group.")
    ap.add_argument("coeffs", nargs=9, metavar="A", help="a8 ... a0 (integers, fractions or decimals)")
    ap.add_argument("--digits", type=int, default=20)
    argv = list(sys.argv[1:] if argv is None else argv)
    nums = [t for t in argv if _NUMBER.match(t)]
    args = ap.parse_args([t for t in argv if not _NUMBER.match(t)] + ["--"] + nums)
    try:
        res = solve_octic(args.coeffs)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(report(res, digits=args.digits))
    return 0


if __name__ == "__main__":
    sys.exit(main())

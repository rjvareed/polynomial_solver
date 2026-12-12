#!/usr/bin/env python3
"""Decide whether a decic (degree 10) with rational coefficients is solvable by
radicals, identify its Galois group among the 45 transitive groups of degree 10,
and write the roots in radicals when it is solvable.

Solvability.  Of the 45 groups, 24 are solvable, and all of those are
imprimitive: the nine primitive groups (A5, S5, PSL(2,9), PGL(2,9), M10, S6,
PGammaL(2,9), A10, S10) are not solvable.  A solvable group preserves five
blocks of two roots (and then lies in C2 wr F20, order 640) or two blocks of
five (and then lies in F20 wr C2, order 800), or both.

Galois group.  As for octics and nonics (see octic.py): a descent through the
lattice of transitive groups with relative resolvents, where factor degrees
modulo primes and the discriminant rule out most maximal subgroups exactly.

Radical formulas.
  * five blocks of two:  f(x) = prod_w (x^2 - a(w) x + b(w)) over the roots w
    of a solvable quintic W; the quintic solver gives w, the quadratic formula
    gives x.
  * two blocks of five only:  f = g * conj(g) with g a quintic over Q(sqrt D)
    whose group over that field lies in F20.  Number the roots of g so that a
    5-cycle of the group is x_k -> x_(k+1) and put r_j = sum_k zeta^(jk) x_k
    (Lagrange resolvents).  u = r_j^5 + r_(5-j)^5 and n = r_j r_(5-j) depend
    only on the pair {j, 5-j}; the two pairs are conjugate over Q(sqrt D), so
    u and n lie in a quadratic extension of it.  Then
    r_j^5 = (u + sqrt(u^2 - 4 n^5)) / 2, r_(5-j) = n / r_j and
    x_k = (sum of the roots of g + sum_j zeta^(-jk) r_j) / 5.
Both decompositions are verified in exact arithmetic (a resultant, a product
over Q(sqrt D)); every formula is checked numerically against the roots.

Reducible decics are handled factor by factor with the solvers for degrees
1 to 9.
"""
from __future__ import annotations

import argparse
import functools
import re
import sys
from dataclasses import dataclass, field
from fractions import Fraction
from math import gcd
from typing import Optional, Sequence

import mpmath as mp
import sympy as sp

import decic_groups as dg
import nonic
import octic
import quintic
import septic
import sextic
from nonic import PHIS as _PHIS9
from nonic import _float_values, evaluate_lines, octic_roots
from octic import _COMBOS, _floats, _poly_from_roots, _Roots, _values, _weight
from quintic import _ZETA_POWERS, PrecisionError, _cubic_roots, _fmt_num, _mpq, _quartic_roots, _round_int, _split_square, _tidy
from quintic import _to_rational
from septic import _integer_scale, _is_square, cycle_pattern
from sextic import _qf_add, _qf_mul, _qf_scale, _qf_sqrt

__all__ = ["solve_decic", "report", "DecicResult", "GROUPS"]

N = 10
_x, _y, _t = sp.symbols("x y t")
ZETA_SYM = sp.Symbol("zeta")

GROUPS = {g.key: dict(latex=g.latex, text=g.text, order=g.order, solvable=g.solvable, t=g.t, description=g.description,
                      factors=g.factors, library_name=g.library_name) for g in dg.GROUPS}
PRIME_LIMIT = 400
# Tschirnhaus transformations.  Pure equations x^10 = c make every invariant of degree
# not divisible by 10 vanish, so the list has to reach degree 9.
PHIS = list(_PHIS9) + [
    ("y^9 + y^4", lambda y: y**9 + y**4),
    ("y^9 - 2y^8 + y^6 + y^3", lambda y: y**9 - 2 * y**8 + y**6 + y**3),
    ("y^9 + y^8 - y^7 + 2y^5 + y^2 + y", lambda y: y**9 + y**8 - y**7 + 2 * y**5 + y * y + y),
]


@dataclass
class DecicResult:
    coeffs: list
    poly: sp.Poly
    irreducible: bool
    solvable: bool
    factors: list = field(default_factory=list)
    galois_group: Optional[str] = None          # "10T1" .. "10T45" (irreducible only)
    real_root_count: Optional[int] = None
    numeric_roots: list = field(default_factory=list)
    roots: Optional[list] = None                # reducible case only: [(expression, multiplicity)]
    structure: Optional[str] = None             # "pairs" or "halves": the decomposition used
    detail: dict = field(default_factory=dict)
    lines: list = field(default_factory=list)   # the ten roots in named symbols
    where: list = field(default_factory=list)   # [(symbol, expression)]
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
# the descent (the method of octic.py, on the lattice of degree 10)
# --------------------------------------------------------------------------
def _act(p, e):
    """Exponent vector of the monomial x^e after x_i -> x_p(i)."""
    out = [0] * N
    for i, v in enumerate(e):
        out[p[i]] = v
    return tuple(out)


@functools.lru_cache(maxsize=None)
def _edge_images(t: int, idx: int):
    """The [K:M] images of the invariant of the idx-th maximal subgroup M of K = 10Tt:
    a list of (tau, monomials), identity first, where the monomials (each a tuple of
    (variable, exponent)) sum to the image fixed by tau M tau^-1."""
    K = dg.group(t)
    edge = K.maximal[idx]
    M = dg.group(edge["t"])
    rho, e = edge["rho"], edge["e"]
    orbit = frozenset(_act(dg.conjugate(rho, m), e) for m in M.elements)
    images = {orbit: dg.IDENTITY}
    frontier = [orbit]
    while frontier:
        nxt = []
        for o in frontier:
            for g in K.generators:
                img = frozenset(_act(g, v) for v in o)
                if img not in images:
                    images[img] = dg.mul(g, images[o])
                    nxt.append(img)
        frontier = nxt
    if len(images) != edge["index"]:
        raise RuntimeError(f"10T{t}: invariant for 10T{edge['t']} has {len(images)} images, expected {edge['index']}")
    return [(tau, tuple(tuple((i, k) for i, k in enumerate(v) if k) for v in sorted(o))) for o, tau in images.items()]


def _test_edge(roots: _Roots, order, t: int, idx: int):
    """Does the group, known to lie in K = 10Tt for the roots in this order, lie in a
    K-conjugate of the idx-th maximal subgroup?  Returns (tau, n, transformation) for a
    certified simple integer value, or None when no image of the invariant is an integer.

    The images are first evaluated in double precision with a rigorous error bound; only
    those that could be integers are computed again with mpmath."""
    images = _edge_images(t, idx)
    for name, phi in PHIS:
        with mp.workdps(64):
            y = roots.at(64)
            arg = [phi(y[i]) for i in order]
            try:
                quick = _float_values(images, [complex(v) for v in arg])
            except OverflowError:
                quick = None
        if quick is not None:
            cand = [k for k, (v, err) in enumerate(quick) if abs(v - round(v.real)) <= err]
            if not cand:
                return None
            rough = [mp.mpc(v) for v, _ in quick]
        else:
            cand = list(range(len(images)))
            rough = None
        sub = [images[k] for k in cand]
        dps = 64
        while True:
            with mp.workdps(dps):
                y = roots.at(dps)
                vals = _values(sub, [phi(y[i]) for i in order])
                size = int(mp.log10(max(abs(v) for v in vals) + 1))
            if size + 50 <= dps:
                break
            dps = size + 70
        if rough is None:
            rough = vals
        with mp.workdps(dps):
            near = [(k, int(mp.nint(mp.re(v)))) for k, v in zip(cand, vals) if abs(v - mp.nint(mp.re(v))) < mp.mpf("1e-20")]
            if not near:
                return None
            repeated = False
            for k, n in near:
                # an image that is not a candidate is not an integer, so only candidates can repeat n
                if any(j != k and abs(v - n) < mp.mpf("1e-15") for j, v in zip(cand, vals)):
                    repeated = True
                    continue
                # |prod over the other images of (n - F_j)|, as a power of ten
                span = int(sum(mp.log10(max(abs(n - v), 1)) for j, v in enumerate(rough) if j != k)) + 4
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
    """(t, order, steps, excluded): the group is exactly 10Tt acting on the positions of
    the roots listed in `order`."""
    seen = {}
    for p, pat in patterns:
        seen.setdefault(pat, p)

    def blocker(t):
        types = dg.types_of(t)
        for pat, p in seen.items():
            if pat not in types:
                return p, pat
        return None

    t, order, steps = dg.TOP, list(range(N)), []
    while True:
        K = dg.group(t)
        excluded, nxt = [], None
        if square and not K.even:
            edge = next((e for e in K.maximal if e["even"]), None)
            if edge is None:
                raise RuntimeError(f"square discriminant, but the even part of {K.key} is not transitive")
            nxt = (edge, dg.IDENTITY, None, None)
        else:
            for idx, edge in enumerate(K.maximal):
                M = dg.group(edge["t"])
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
        pi = dg.mul(tau, edge["rho"])
        order = [order[pi[i]] for i in range(N)]
        steps.append({"from": t, "to": edge["t"], "index": edge["index"], "even": edge["even"], "value": n,
                      "transform": name, "e": edge["e"]})
        t = edge["t"]


def galois_group(a: Sequence[int]):
    """Galois group of an irreducible decic with integer coefficients: (key, certificate dict)."""
    res = DecicResult(coeffs=list(a), poly=sp.Poly(a, _x), irreducible=True, solvable=False)
    order, _ = _identify(res, list(a))
    return res.galois_group, {"patterns": res.patterns, "steps": res.steps, "excluded": res.excluded, "order": order}


def _identify(res: DecicResult, a):
    first = a[0]
    lead = _integer_scale(a)
    if any(a[k] * lead**k % first for k in range(1, N + 1)):
        raise RuntimeError("integer model is not integral")
    h = [1] + [a[k] * lead**k // first for k in range(1, N + 1)]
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
    res.galois_group = dg.group(t).key
    res.scale = lead
    res.precision = roots.max_dps or None
    return order, (roots, h, lead)


# --------------------------------------------------------------------------
# five blocks of two: f(x) = prod over W(w) = 0 of (x^2 - a(w) x + b(w)), W a solvable quintic
# --------------------------------------------------------------------------
def _pairs_field(y, matching, tol):
    """The lightest quintic W whose roots generate the field of the five blocks, with the
    values w_k and the sums and products of the pairs."""
    s = [y[a] + y[b] for a, b in matching]
    p = [y[a] * y[b] for a, b in matching]
    sep = mp.mpf(10) ** (-(mp.mp.dps // 4))
    found = []
    for ls, lp in _COMBOS:
        w = [ls * s[k] + lp * p[k] for k in range(5)]
        if min(abs(w[i] - w[j]) for i in range(5) for j in range(i)) > sep:
            found.append((_poly_from_roots(w, tol), w))
    if not found:
        raise RuntimeError("could not find a generator of the quintic subfield")
    Wc, w = min(found, key=lambda c: _weight(c[0]))
    return Wc, w, s, p


def _build_pairs(y, h, matching, lead, tol):
    Wc, w, s, p = _pairs_field(y, matching, tol)
    W = sp.Poly(Wc, _t)
    disc = int(W.discriminant())
    if disc == 0:
        raise PrecisionError
    V = mp.matrix([[wk**j for j in range(5)] for wk in w])

    def interpolate(values):
        sol = mp.lu_solve(V, mp.matrix(values))
        return sp.Poly([sp.Rational(_round_int(disc * sol[i], tol), disc) for i in range(4, -1, -1)], _t)

    a, b = interpolate(s), interpolate(p)
    # exact certificate: Res_t(W(t), y^2 - a(t) y + b(t)) == h(y)
    quad = _y**2 - a.as_expr() * _y + b.as_expr()
    if sp.Poly(sp.resultant(W.as_expr(), quad, _t), _y) != sp.Poly(h, _y):
        raise PrecisionError

    A = sp.Poly(a.as_expr() / lead, _t)
    B = sp.Poly(b.as_expr() / lead**2, _t)
    half = A * sp.Rational(1, 2)
    quarter = (half * half - B).rem(W)                      # (A/2)^2 - B: the roots are A/2 +- sqrt(quarter)

    sub = quintic.solve_quintic(Wc)
    if not sub.solvable or not sub.terms:
        raise RuntimeError("the quintic of the five blocks is not solvable")
    where = [(ZETA_SYM, _ZETA_POWERS[1])]
    rho = {}
    for term in sub.terms:
        rho[term.j] = sp.Symbol(f"rho_{term.j}")
        where.append((rho[term.j], term.expr))
    # root m of W is  constant + sum_j zeta^(k_j - j m) rho_j;  find which block it belongs to
    left = list(range(5))
    w_shown = [None] * 5
    for m in range(5):
        v = sub.numeric_roots[m]                          # a SymPy number with 30 digits
        v = mp.mpc(str(sp.re(v)), str(sp.im(v)))
        k = min(left, key=lambda i: abs(w[i] - v))
        if abs(w[k] - v) > mp.mpf("1e-25") * (1 + abs(v)):      # the quintic solver works to its own precision
            raise PrecisionError
        left.remove(k)
        w_shown[k] = sub.constant + sum(ZETA_SYM ** ((term.k - term.j * m) % 5) * rho[term.j] for term in sub.terms)
    lines = []
    for k in range(5):
        wsym = sp.Symbol(f"w_{k}")
        where.append((wsym, w_shown[k]))
        shown = sp.sqrt(quarter.as_expr().subs(_t, wsym))
        for sign in (1, -1):
            lines.append(half.as_expr().subs(_t, wsym) + sign * shown)
    return {"kind": "pairs", "W": W, "a": A, "b": B, "quarter": quarter, "lines": lines, "where": where,
            "quintic_group": sub.galois_group, "matching": [tuple(m) for m in matching]}


# --------------------------------------------------------------------------
# two blocks of five: f = g * conj(g) over Q(sqrt D), Lagrange resolvents for each quintic
# --------------------------------------------------------------------------
@functools.lru_cache(maxsize=None)
def block_cycles(t: int):
    """For a solvable group with two blocks of five: each block as a list of positions in a
    cyclic order that an element of the group rotates."""
    G = dg.group(t)
    out = []
    for block in G.halves:
        members = set(block)
        for p in G.elements:
            cyc = [block[0]]
            while len(cyc) < 5 and p[cyc[-1]] in members and p[cyc[-1]] not in cyc:
                cyc.append(p[cyc[-1]])
            if len(cyc) == 5 and p[cyc[-1]] == cyc[0]:
                out.append(tuple(cyc))
                break
        else:
            raise RuntimeError(f"{G.key}: no 5-cycle on a block")
    return tuple(out)


def _rational(v, tol):
    """The rational number that v is, to nearly full precision."""
    if abs(mp.im(v)) > tol * (1 + abs(v)):
        raise PrecisionError
    x = mp.re(v)
    q = Fraction(mp.nstr(x, mp.mp.dps)).limit_denominator(10 ** (mp.mp.dps // 6))
    if abs(x - mp.mpf(q.numerator) / q.denominator) > mp.mpf(10) ** (-(mp.mp.dps // 2)) * (1 + abs(x)):
        raise PrecisionError
    return sp.Rational(q.numerator, q.denominator)


def _esym(values):
    c = [mp.mpf(1)]
    for v in values:
        c = [(c[k] if k < len(c) else 0) + (v * c[k - 1] if k > 0 else 0) for k in range(len(c) + 1)]
    return c[1:]


def _build_halves(yo, G, h, lead, tol):
    """yo: roots of the monic integer model, ordered so that the group is G on the positions."""
    cycles = block_cycles(G.t)
    zero = mp.mpf(10) ** (-(mp.mp.dps // 4))
    snap = lambda v: mp.mpf(mp.re(v)) if abs(mp.im(v)) <= zero * (1 + abs(mp.re(v))) else v      # noqa: E731

    # the quadratic field, and g with coefficients in it
    E = [_esym([yo[i] for i in cyc]) for cyc in cycles]
    S = [_round_int(E[0][j] + E[1][j], tol) for j in range(5)]
    Nn = [_round_int(E[0][j] * E[1][j], tol) for j in range(5)]
    ref = next((j for j in range(5) if S[j] ** 2 != 4 * Nn[j]), None)
    if ref is None:
        raise RuntimeError("the two quintic factors coincide")
    first = S[ref] ** 2 - 4 * Nn[ref]
    D = _split_square(abs(first))[1] * (1 if first > 0 else -1)
    if D == 1:
        raise RuntimeError("block quintics are rational although f is irreducible")
    rt = mp.sqrt(mp.mpf(D))
    root_d = sp.sqrt(D)

    def in_k(v0, v1):
        """v0 = a + b sqrt(D) on the first block and its conjugate v1 on the second: (a, b)."""
        return _rational((v0 + v1) / 2, tol), _rational((v0 - v1) / (2 * rt), tol)

    kx = lambda el, sign: el[0] + sign * el[1] * root_d                      # noqa: E731
    kn = lambda el, sign: _mpq(el[0]) + sign * _mpq(el[1]) * rt              # noqa: E731
    e = [in_k(E[0][j], E[1][j]) for j in range(5)]
    # exact certificate in the monic integer model: g(y) * conj g(y) == h(y)
    g = [(sp.Integer(1), sp.Integer(0))] + [_qf_scale(e[j], (-1) ** (j + 1)) for j in range(5)]
    prod = [(sp.Integer(0), sp.Integer(0))] * (N + 1)
    for i, ca in enumerate(g):
        for j, cb in enumerate(g):
            prod[i + j] = _qf_add(prod[i + j], _qf_mul(ca, (cb[0], -cb[1]), D))
    if any(v != 0 for _, v in prod) or [u for u, _ in prod] != [sp.Integer(c) for c in h]:
        raise PrecisionError
    quintics = [sum(kx(_qf_scale(g[k], sp.Rational(1, lead**k)), sign) * _x ** (5 - k) for k in range(6)) for sign in (1, -1)]

    # Lagrange resolvents; r / s is still an algebraic integer for the largest s with
    # s^(5k) dividing the k-th coefficient of prod (Y - r^5)
    zeta = mp.expjpi(mp.mpf(2) / 5)
    zp = [zeta**k for k in range(5)]
    r = [{j: sum(zp[(j * k) % 5] * yo[cyc[k]] for k in range(5)) for j in range(1, 5)} for cyc in cycles]
    ints = _poly_from_roots([rb[j] ** 5 for rb in r for j in range(1, 5)], tol)
    s = 1
    for prime in (2, 3, 5, 7, 11, 13):
        while all(ints[k] % (s * prime) ** (5 * k) == 0 for k in range(1, 9)):
            s *= prime
    r = [{j: v / s for j, v in rb.items()} for rb in r]

    live = []                                            # per block: the pairs {j, 5 - j} that do not vanish
    for rb in r:
        live.append([{"j": j, "u": snap(rb[j] ** 5 + rb[5 - j] ** 5), "n": snap(rb[j] * rb[5 - j])}
                     for j in (1, 2) if max(abs(rb[j]), abs(rb[5 - j])) > zero])
    m = len(live[0])
    if m == 0 or len(live[1]) != m:
        raise RuntimeError("degenerate resolvents")
    for block in live:
        for pair in block:
            if abs(pair["n"]) <= zero:
                pair["n"] = mp.mpf(0)

    # u and n as elements of Q(sqrt D)(w): per block and pair, expressions in the symbol w_k
    field = None
    if m == 2:
        for lu, ln in ((1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (2, 1), (1, -2), (2, -1), (1, 3), (3, 1)):
            w = [[lu * pair["u"] + ln * pair["n"] for pair in block] for block in live]
            if all(abs(wb[0] - wb[1]) > zero * (1 + abs(wb[0])) for wb in w):
                break
        else:
            raise RuntimeError("could not find a generator of the resolvent field")
        T = in_k(w[0][0] + w[0][1], w[1][0] + w[1][1])
        Nw = in_k(w[0][0] * w[0][1], w[1][0] * w[1][1])
        delta = _qf_add(_qf_mul(T, T, D), _qf_scale(Nw, -4))
        inside = _qf_sqrt(delta, D)                      # the two pairs are not conjugate over Q(sqrt D)
        line = lambda key: (in_k(*[(b[0][key] - b[1][key]) / (wb[0] - wb[1]) for b, wb in zip(live, w)]),      # noqa: E731
                            in_k(*[(b[1][key] * wb[0] - b[0][key] * wb[1]) / (wb[0] - wb[1]) for b, wb in zip(live, w)]))
        field = {"plain": (lu, ln) == (1, 0), "T": T, "delta": delta, "inside": inside, "w": w,
                 "u": line("u"), "n": line("n")}          # u = slope * w + constant, likewise n
    else:
        direct = {key: in_k(live[0][0][key], live[1][0][key]) for key in ("u", "n")}

    where = [(ZETA_SYM, _ZETA_POWERS[1])]
    lines = [None] * N
    exponents = [None] * N
    factor = sp.Rational(s, 5 * lead)
    zpow = [sp.Integer(1)] + [ZETA_SYM**k for k in range(1, 5)]
    count = 0
    shown = [None] * N                                   # per position: (constant, [(a, pair number, has R)])
    for b, sign in ((0, 1), (1, -1)):
        terms = []                                       # (j, k, T symbol, R symbol or None, pair number)
        for i, pair in enumerate(live[b]):
            wsym, usym, nsym, dsym, tsym, rsym = (sp.Symbol(f"{name}_{count}") for name in "wundTR")
            count += 1
            if field is None:
                where.append((usym, kx(direct["u"], sign)))
                n_shown = kx(direct["n"], sign)
            else:
                if field["inside"] is not None:
                    d_shown, d_num = kx(field["inside"], sign), kn(field["inside"], sign)
                else:
                    d_shown = sp.sqrt(kx(field["delta"], sign))
                    d_num = mp.sqrt(snap(kn(field["delta"], sign)))
                t_num, wv = kn(field["T"], sign), field["w"][b][i]
                eps = 1 if abs(wv - (t_num + d_num) / 2) <= abs(wv - (t_num - d_num) / 2) else -1
                if abs(wv - (t_num + eps * d_num) / 2) > tol * (1 + abs(wv)):
                    raise PrecisionError
                w_shown = sp.expand((kx(field["T"], sign) + eps * d_shown) / 2)
                if field["plain"]:
                    usym = wsym = sp.Symbol(f"u_{count - 1}")
                    where.append((usym, w_shown))
                else:
                    where.append((wsym, w_shown))
                    slope, const = field["u"]
                    where.append((usym, sp.expand(kx(slope, sign)) * wsym + kx(const, sign)))
                slope, const = field["n"]
                n_shown = sp.expand(kx(slope, sign)) * wsym + kx(const, sign)
            j = pair["j"]
            if pair["n"] == 0:
                # one of the two resolvents vanishes: the other is a fifth root of u
                if n_shown != 0:
                    raise PrecisionError
                z = pair["u"]
                where.append((tsym, sp.root(usym, 5)))
                rsym = None
            else:
                where.append((nsym, n_shown))
                where.append((dsym, sp.sqrt(usym**2 - 4 * nsym**5)))
                where.append((tsym, sp.root((usym + dsym) / 2, 5)))
                where.append((rsym, nsym / tsym))
                z = snap((pair["u"] + mp.sqrt(snap(pair["u"] ** 2 - 4 * pair["n"] ** 5))) / 2)
            jj = j if abs(r[b][j] ** 5 - z) <= abs(r[b][5 - j] ** 5 - z) else 5 - j
            Tn = mp.root(z, 5)                           # principal, like the symbolic fifth root
            k = min(range(5), key=lambda q: abs(r[b][jj] - zp[q] * Tn))
            if abs(r[b][jj] - zp[k] * Tn) > mp.mpf(10) ** (-(mp.mp.dps // 3)) * (1 + abs(Tn)):
                raise PrecisionError
            terms.append((jj, k, tsym, rsym, count - 1))
        const = kx(_qf_scale(e[0], sp.Rational(1, 5 * lead)), sign)
        for pos_in_cycle, position in enumerate(cycles[b]):
            total, row = sp.Integer(0), []
            for jj, k, tsym, rsym, number in terms:
                a = (k - jj * pos_in_cycle) % 5
                row.append((a, number, rsym is not None))
                total += zpow[a] * tsym
                if rsym is not None:
                    total += zpow[(-a) % 5] * rsym
            exponents[position] = [a for a, _, _ in row]
            shown[position] = (const, row)
            lines[position] = const + (total if factor == 1 else sp.Mul(factor, total, evaluate=False))
    # exponents[i][k] = a means that root i contains zeta^a T + zeta^(-a) R for the k-th pair of its block
    return {"kind": "halves", "D": D, "quintics": quintics, "lines": lines, "where": where, "cycles": [list(c) for c in cycles],
            "pairs": m, "exponents": exponents, "shown": shown, "factor": factor, "scale": s,
            "extension": None if field is None or field["inside"] is not None else kx(field["delta"], 1)}


def _match(values, numeric):
    """For each value the index of the nearest unused numerical root, and the worst distance."""
    left = set(range(len(numeric)))
    picked, worst = [], mp.mpf(0)
    for v in values:
        best = min(left, key=lambda j: abs(numeric[j] - v))
        worst = max(worst, abs(numeric[best] - v))
        left.remove(best)
        picked.append(best)
    return picked, worst


# --------------------------------------------------------------------------
# Irreducible decics
# --------------------------------------------------------------------------
def _analyze_irreducible(res: DecicResult, a: Sequence[int]) -> None:
    res.discriminant = sp.discriminant(res.poly)
    res.real_root_count = int(sp.Poly(a, _x).count_roots())
    order, (roots, h, lead) = _identify(res, a)
    G = dg.BY_KEY[res.galois_group]
    res.solvable = G.solvable

    # the group on the original numbering: root order[i] sits at position i
    def lift(g):
        out = [0] * N
        for i in range(N):
            out[order[i]] = order[g[i]]
        return tuple(out)

    gens = [lift(g) for g in G.generators]
    systems = [tuple(tuple(sorted(order[i] for i in block)) for block in system) for system in G.blocks]
    pair_systems = [s for s in systems if len(s[0]) == 2]
    cycles = None

    h_max = max(abs(c) for c in h)
    dps = 100 + int(40 * mp.log10(h_max + 2))
    final = list(range(N))
    while True:
        try:
            with mp.workdps(dps):
                tol = mp.mpf(10) ** (-(dps // 3))
                y = roots.at(dps)
                xs = [v / lead for v in y]
                if not res.solvable:
                    break
                digits = min(dps, 60)
                limit = mp.mpf(10) ** (-(digits - 20)) * (1 + max(abs(v) for v in xs))
                if pair_systems:
                    system = min(pair_systems, key=lambda s: _weight(_pairs_field(y, s, tol)[0]))
                    best = _build_pairs(y, h, system, lead, tol)
                    values = evaluate_lines(best["lines"], best["where"], digits)
                    final, worst = _match(values, xs)
                    if worst > limit:
                        raise PrecisionError
                else:
                    best = _build_halves([y[i] for i in order], G, h, lead, tol)
                    values = evaluate_lines(best["lines"], best["where"], digits)
                    worst = max(abs(values[i] - xs[order[i]]) for i in range(N))
                    if worst > limit:
                        raise PrecisionError
                    final = list(order)
                    cycles = best["cycles"]
                res.max_error = sp.Float(str(worst), 5)
                res.structure, res.detail = best["kind"], best
                res.lines, res.where = best["lines"], best["where"]
                break
        except PrecisionError:
            dps *= 2
            if dps > 20000:
                raise RuntimeError("could not certify the computation") from None
    with mp.workdps(dps):
        res.numeric_roots = _floats([xs[j] for j in final], mp.mpf(10) ** (-(dps // 3)))
    res.precision = max(res.precision or 0, dps)

    # the action on the roots as finally listed
    pos = [0] * N
    for i, j in enumerate(final):
        pos[j] = i

    def relabel(g):
        out = [0] * N
        for j in range(N):
            out[pos[j]] = pos[g[j]]
        return out

    gens = [relabel(g) for g in gens]
    listed = lambda size: [sorted(sorted(pos[j] for j in block) for block in s) for s in systems if len(s[0]) == size]   # noqa: E731
    pairs = listed(2)
    pairs.sort(key=lambda s: s != [[2 * k, 2 * k + 1] for k in range(5)])      # the system the formula uses comes first
    res.action = {
        "generators": gens,
        "elements": [list(p) for p in sorted(dg.closure([tuple(g) for g in gens]))] if G.order <= 100 else None,
        "blocks": {"pairs": pairs, "halves": listed(5)},
        # two blocks of five: each block in the cyclic order used by the formula (position i holds root i here)
        "cycles": cycles,
    }


# --------------------------------------------------------------------------
# Reducible decics
# --------------------------------------------------------------------------
def nonic_roots(sub: nonic.NonicResult):
    """(radical expressions for the roots of a solvable irreducible nonic, their numerical
    values or None).  The affine form is given in named symbols; substituting the definitions
    gives explicit expressions, and the values come from the definitions directly."""
    if sub.roots is not None:
        return list(sub.roots), None
    env = {}
    for sym, expr in sub.where:
        env[sym] = expr.subs(env)
    with mp.workdps(70):                                   # evaluate_lines returns mpmath numbers at the working precision
        values = [sp.Float(str(mp.re(v)), 50) + sp.I * sp.Float(str(mp.im(v)), 50)
                  for v in evaluate_lines(sub.lines, sub.where, 50)]
    return [line.subs(env) for line in sub.lines], values


def _analyze_reducible(res: DecicResult) -> None:
    res.roots, res.numeric_roots, res.parts = [], [], []
    solvable, worst = True, sp.Float(0)
    for fac, mult in res.factors:
        deg = fac.degree()
        part = {"factor": fac, "multiplicity": mult, "group": None, "roots": None}
        values = None
        if deg == 9:
            sub = nonic.solve_nonic(fac.all_coeffs())
            part["group"] = sub.galois_group
            if sub.solvable:
                part["roots"], values = nonic_roots(sub)
        elif deg == 8:
            sub = octic.solve_octic(fac.all_coeffs())
            part["group"] = sub.galois_group
            if sub.solvable:
                part["roots"], values = octic_roots(sub)
        elif deg == 7:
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
            for k, r in enumerate(part["roots"]):
                v = values[k] if values is not None else sp.N(r, 50)
                best = min(left, key=lambda z: abs(z - v))
                worst = max(worst, abs(best - v))
                left.remove(best)
                res.numeric_roots += [best] * mult
            if worst > sp.Float("1e-20"):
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
def solve_decic(coeffs: Sequence) -> DecicResult:
    """Analyse a10 x^10 + ... + a0 with rational coefficients (a10..a0)."""
    if len(coeffs) != N + 1:
        raise ValueError("expected eleven coefficients a10 ... a0")
    if not dg.LATTICE_LOADED:
        raise RuntimeError("data/decic_groups.json is missing: run build_decic_groups.py")
    q = [_to_rational(c) for c in coeffs]
    if q[0] == 0:
        raise ValueError("leading coefficient a10 is zero: not a decic")
    poly = sp.Poly(q, _x, domain="QQ")
    _, factors = poly.factor_list()
    irreducible = len(factors) == 1 and factors[0][1] == 1
    res = DecicResult(coeffs=q, poly=poly, irreducible=irreducible, solvable=False, factors=factors)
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
    dg.warm_tables()
    for g in dg.GROUPS:
        for idx, edge in enumerate(g.maximal):
            if not edge["even"]:
                _edge_images(g.t, idx)
        if g.solvable and g.halves and not g.pairs:
            block_cycles(g.t)


def structure_text(res: DecicResult) -> str:
    if res.structure == "pairs":
        return ("The roots fall into five blocks of two: f(x) is the product of x^2 - a(w) x + b(w) over the five roots w "
                f"of the solvable quintic {sp.sstr(res.detail['W'].as_expr())} = 0; solve it with fifth roots, then five "
                "quadratics.")
    return (f"The roots fall into two blocks of five: f = g * conj(g) over Q(sqrt({res.detail['D']})), and each quintic is "
            "solved with Lagrange resolvents: a root is an element of that field plus a sum of fifth roots T and n / T, "
            "where T^5 is a root of z^2 - u z + n^5.")


# --------------------------------------------------------------------------
# Command line
# --------------------------------------------------------------------------
def report(res: DecicResult, digits: int = 20) -> str:
    out = [f"f(x) = {sp.sstr(res.poly.as_expr())}", ""]
    if res.irreducible:
        g = GROUPS[res.galois_group]
        G = dg.BY_KEY[res.galois_group]
        out += ["Irreducible over Q.",
                f"Galois group: {res.galois_group} ({G.library_name}), {g['description']}"
                + ("" if "order" in g["description"] else f", order {g['order']}")]
        for s in res.steps:
            how = "square discriminant" if s["even"] else f"resolvent of degree {s['index']} has the simple integer root {s['value']}"
            out.append(f"  10T{s['from']} -> 10T{s['to']}: {how}")
        for e in res.excluded:
            why = {"parity": "the discriminant is not a square", "resolvent": f"the resolvent of degree {e['index']} has no integer root"}.get(e["why"])
            if e["why"] == "type":
                why = f"factor degrees {e['pattern']} modulo {e['prime']}"
            out.append(f"  not in 10T{e['t']}: {why}")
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
    ap = argparse.ArgumentParser(description="Decide whether a decic is solvable by radicals and name its Galois group.")
    ap.add_argument("coeffs", nargs=N + 1, metavar="A", help="a10 ... a0 (integers, fractions or decimals)")
    ap.add_argument("--digits", type=int, default=20)
    argv = list(sys.argv[1:] if argv is None else argv)
    nums = [t for t in argv if _NUMBER.match(t)]
    args = ap.parse_args([t for t in argv if not _NUMBER.match(t)] + ["--"] + nums)
    try:
        res = solve_decic(args.coeffs)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(report(res, digits=args.digits))
    return 0


if __name__ == "__main__":
    sys.exit(main())

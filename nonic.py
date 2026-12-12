#!/usr/bin/env python3
"""Decide whether a nonic (degree 9) with rational coefficients is solvable by
radicals, identify its Galois group among the 34 transitive groups of degree 9,
and write the roots in radicals when it is solvable.

Solvability.  Of the 34 groups, 30 are solvable.  Every imprimitive one is: it
preserves three blocks of three roots and so lies in S3 wr S3 (order 1296).  Of
the eleven primitive groups the seven inside AGL(2,3) (order 432) are solvable;
PSL(2,8), PGammaL(2,8), A9 and S9 are not.

Galois group.  As for octics (see octic.py): a descent through the lattice of
transitive groups with relative resolvents, where factor degrees modulo primes
and the discriminant rule out most maximal subgroups exactly.

Radical formulas.
  * three blocks of three:  f(x) = prod_w (x^3 - a(w) x^2 + b(w) x - c(w)) over
    the roots w of a cubic W; Cardano for W, then Cardano again over Q(w).
  * the primitive solvable groups:  the translations V = C3^2 of the affine
    plane F3^2 act regularly on the roots.  For a non-trivial character c of V
    put theta_c = sum_v c(v) x_v (a Lagrange resolvent).  The eight characters
    form four pairs {c, 1/c}; u = theta_c^3 + theta_{1/c}^3 and
    n = theta_c theta_{1/c} depend only on the pair, the four values of u are
    the roots of a quartic over Q, and n is a polynomial in u.  So
    theta_c^3 = (u + sqrt(u^2 - 4 n^3)) / 2, theta_{1/c} = n / theta_c, and
    x_v = (sum of the roots + sum_c conj(c(v)) theta_c) / 9.
The first decomposition is verified in exact arithmetic (a resultant); every
formula is checked numerically against the roots.

Reducible nonics are handled factor by factor with the solvers for degrees
1 to 8.
"""
from __future__ import annotations

import argparse
import functools
import re
import sys
from dataclasses import dataclass, field
from math import gcd
from typing import Optional, Sequence

import mpmath as mp
import sympy as sp

import nonic_groups as ng
import octic
import quintic
import septic
import sextic
from lowdegree import _factor_roots
from octic import PHIS as _PHIS8
from octic import _floats, _match_indices, _poly_from_roots, _Roots, _sqrt_branch, _tidy_safe, _values, _weight
from quintic import _OMEGA, PrecisionError, _cbrt_real, _cubic_roots, _fmt_num, _mpq, _quartic_roots, _round_int, _tidy, _to_rational
from septic import _integer_scale, _is_square, cycle_pattern
from sextic import OMEGA_SYM, _is_real_value

__all__ = ["solve_nonic", "report", "NonicResult", "GROUPS"]

N = 9
_x, _y, _t = sp.symbols("x y t")

GROUPS = {g.key: dict(latex=g.latex, text=g.text, order=g.order, solvable=g.solvable, t=g.t, description=g.description,
                      factors=g.factors, library_name=g.library_name) for g in ng.GROUPS}
PRIME_LIMIT = 400
# Tschirnhaus transformations.  Pure equations x^9 = c make every invariant of degree
# not divisible by 9 vanish, so the list has to reach degree 8.
PHIS = list(_PHIS8) + [
    ("y^8 + y^3", lambda y: y**8 + y**3),
    ("y^8 - 2y^7 + y^5 + y^2", lambda y: y**8 - 2 * y**7 + y**5 + y * y),
    ("y^8 + y^7 - y^6 + 2y^4 + y", lambda y: y**8 + y**7 - y**6 + 2 * y**4 + y),
]
_OMEGA_BAR = sp.conjugate(_OMEGA)


@dataclass
class NonicResult:
    coeffs: list
    poly: sp.Poly
    irreducible: bool
    solvable: bool
    factors: list = field(default_factory=list)
    galois_group: Optional[str] = None          # "9T1" .. "9T34" (irreducible only)
    real_root_count: Optional[int] = None
    numeric_roots: list = field(default_factory=list)
    roots: Optional[list] = None                # radical expressions aligned with numeric_roots (None for the affine form)
    structure: Optional[str] = None             # "triples" or "affine": the decomposition used
    detail: dict = field(default_factory=dict)
    lines: list = field(default_factory=list)   # the nine roots in named symbols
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
# the descent (the method of octic.py, on the lattice of degree 9)
# --------------------------------------------------------------------------
def _act(p, e):
    """Exponent vector of the monomial x^e after x_i -> x_p(i)."""
    out = [0] * N
    for i, v in enumerate(e):
        out[p[i]] = v
    return tuple(out)


@functools.lru_cache(maxsize=None)
def _edge_images(t: int, idx: int):
    """The [K:M] images of the invariant of the idx-th maximal subgroup M of K = 9Tt:
    a list of (tau, monomials), identity first, where the monomials (each a tuple of
    (variable, exponent)) sum to the image fixed by tau M tau^-1."""
    K = ng.group(t)
    edge = K.maximal[idx]
    M = ng.group(edge["t"])
    rho, e = edge["rho"], edge["e"]
    orbit = frozenset(_act(ng.conjugate(rho, m), e) for m in M.elements)
    images = {orbit: ng.IDENTITY}
    frontier = [orbit]
    while frontier:
        nxt = []
        for o in frontier:
            for g in K.generators:
                img = frozenset(_act(g, v) for v in o)
                if img not in images:
                    images[img] = ng.mul(g, images[o])
                    nxt.append(img)
        frontier = nxt
    if len(images) != edge["index"]:
        raise RuntimeError(f"9T{t}: invariant for 9T{edge['t']} has {len(images)} images, expected {edge['index']}")
    return [(tau, tuple(tuple((i, k) for i, k in enumerate(v) if k) for v in sorted(o))) for o, tau in images.items()]


def _float_values(images, a):
    """Double-precision values of the images with an error bound for each, or None when
    the values are too large for doubles to resolve integers."""
    top = max(k for _, vecs in images for vec in vecs for _, k in vec)
    pw = []
    for v in a:
        row = [1 + 0j]
        for _ in range(top):
            row.append(row[-1] * v)
        pw.append(row)
    out = []
    for _, vecs in images:
        total, mag = 0j, 0.0
        for vec in vecs:
            term = pw[vec[0][0]][vec[0][1]]
            for i, k in vec[1:]:
                term *= pw[i][k]
            total += term
            mag += abs(term)
        err = 1e-12 * mag + 1e-12
        if err > 0.2:
            return None
        out.append((total, err))
    return out


def _test_edge(roots: _Roots, order, t: int, idx: int):
    """Does the group, known to lie in K = 9Tt for the roots in this order, lie in a
    K-conjugate of the idx-th maximal subgroup?  Returns (tau, n, transformation) for a
    certified simple integer value, or None when no image of the invariant is an integer.

    The images are first evaluated in double precision with a rigorous error bound; only
    those that could be integers are computed again with mpmath."""
    images = _edge_images(t, idx)
    for name, phi in PHIS:
        with mp.workdps(64):
            y = roots.at(64)
            arg = [phi(y[i]) for i in order]
            quick = _float_values(images, [complex(v) for v in arg])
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
    """(t, order, steps, excluded): the group is exactly 9Tt acting on the positions of
    the roots listed in `order`."""
    seen = {}
    for p, pat in patterns:
        seen.setdefault(pat, p)

    def blocker(t):
        types = ng.types_of(t)
        for pat, p in seen.items():
            if pat not in types:
                return p, pat
        return None

    t, order, steps = ng.TOP, list(range(N)), []
    while True:
        K = ng.group(t)
        excluded, nxt = [], None
        if square and not K.even:
            edge = next((e for e in K.maximal if e["even"]), None)
            if edge is None:
                raise RuntimeError(f"square discriminant, but the even part of {K.key} is not transitive")
            nxt = (edge, ng.IDENTITY, None, None)
        else:
            for idx, edge in enumerate(K.maximal):
                M = ng.group(edge["t"])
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
        pi = ng.mul(tau, edge["rho"])
        order = [order[pi[i]] for i in range(N)]
        steps.append({"from": t, "to": edge["t"], "index": edge["index"], "even": edge["even"], "value": n,
                      "transform": name, "e": edge["e"]})
        t = edge["t"]


def galois_group(a: Sequence[int]):
    """Galois group of an irreducible nonic with integer coefficients: (key, certificate dict)."""
    res = NonicResult(coeffs=list(a), poly=sp.Poly(a, _x), irreducible=True, solvable=False)
    order, _ = _identify(res, list(a))
    return res.galois_group, {"patterns": res.patterns, "steps": res.steps, "excluded": res.excluded, "order": order}


def _identify(res: NonicResult, a):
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
    res.galois_group = ng.group(t).key
    res.scale = lead
    res.precision = roots.max_dps or None
    return order, (roots, h, lead)


# --------------------------------------------------------------------------
# three blocks of three: f(x) = prod over W(w) = 0 of (x^3 - a(w) x^2 + b(w) x - c(w))
# --------------------------------------------------------------------------
_COMBOS3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0), (1, 0, 1), (0, 1, 1), (1, 0, -1), (0, 1, -1),
            (2, 1, 0), (1, 2, 0), (1, 1, 1), (2, 0, 1), (1, 2, 3), (3, 1, 2))


def _triples_field(y, system, tol):
    """The cubic W whose roots generate the field of the three blocks, with the values
    w_k and the elementary symmetric functions of each block."""
    e = []
    for block in system:
        a, b, c = (y[i] for i in block)
        e.append((a + b + c, a * b + a * c + b * c, a * b * c))
    sep = mp.mpf(10) ** (-(mp.mp.dps // 4))
    for combo in _COMBOS3:
        w = [sum(l * v for l, v in zip(combo, e[k])) for k in range(3)]
        if min(abs(w[0] - w[1]), abs(w[0] - w[2]), abs(w[1] - w[2])) > sep:
            return _poly_from_roots(w, tol), w, e
    raise RuntimeError("could not find a generator of the cubic subfield")


def _build_triples(y, h, system, lead, tol):
    Wc, w, e = _triples_field(y, system, tol)
    W = sp.Poly(Wc, _t)
    disc = int(W.discriminant())
    if disc == 0:
        raise PrecisionError
    V = mp.matrix([[1, wk, wk * wk] for wk in w])

    def interpolate(j):
        sol = mp.lu_solve(V, mp.matrix([e[k][j] for k in range(3)]))
        return sp.Poly([sp.Rational(_round_int(disc * sol[i], tol), disc) for i in (2, 1, 0)], _t)

    a, b, c = interpolate(0), interpolate(1), interpolate(2)
    # exact certificate: Res_t(W(t), y^3 - a(t) y^2 + b(t) y - c(t)) == h(y)
    cubic = _y**3 - a.as_expr() * _y**2 + b.as_expr() * _y - c.as_expr()
    if sp.Poly(sp.resultant(W.as_expr(), cubic, _t), _y) != sp.Poly(h, _y):
        raise PrecisionError

    # in x = y / lead:  x^3 - A x^2 + B x - C;  with x = A/3 + u:  u^3 + p u + q = 0
    A = sp.Poly(a.as_expr() / lead, _t)
    B = sp.Poly(b.as_expr() / lead**2, _t)
    C = sp.Poly(c.as_expr() / lead**3, _t)
    third = sp.Rational(1, 3)
    p = (B - A * A * third).rem(W)
    q = (A * B * third - C - A * A * A * sp.Rational(2, 27)).rem(W)
    D = (q * q * sp.Rational(1, 4) + p * p * p * sp.Rational(1, 27)).rem(W)
    w_exprs = [_tidy_safe(r) for r in _cubic_roots(*[sp.Integer(v) for v in Wc])]

    roots, lines, where = [], [], [(OMEGA_SYM, _OMEGA)]
    for k, wk in enumerate(w_exprs):
        wsym, csym = sp.Symbol(f"w_{k}"), sp.Symbol(f"C_{k}")
        where.append((wsym, wk))
        at = lambda poly, v: poly.as_expr().subs(_t, v)                   # noqa: E731
        shift, shift_shown = at(A, wk) * third, at(A, wsym) * third
        if p.is_zero:
            rad, rad_shown = -at(q, wk), -at(q, wsym)
        else:
            rad, rad_shown = -at(q, wk) / 2 + _sqrt_branch(at(D, wk)), -at(q, wsym) / 2 + sp.sqrt(at(D, wsym))
        Cv = _cbrt_real(rad) if _is_real_value(rad) else sp.cbrt(rad)
        where.append((csym, sp.cbrt(rad_shown)))
        for zeta, zinv, zsym in ((1, 1, 1), (_OMEGA, _OMEGA_BAR, OMEGA_SYM), (_OMEGA_BAR, _OMEGA, OMEGA_SYM**2)):
            if p.is_zero:
                roots.append(shift + zeta * Cv)
                lines.append(shift_shown + zsym * csym)
            else:
                roots.append(shift + zeta * Cv - at(p, wk) * zinv / (3 * Cv))
                lines.append(shift_shown + zsym * csym - at(p, wsym) / (3 * zsym * csym))
    return {"kind": "triples", "W": W, "a": A, "b": B, "c": C, "p": p, "q": q, "D": D, "roots": roots, "lines": lines,
            "where": where}


# --------------------------------------------------------------------------
# the primitive solvable groups: Lagrange resolvents for the translations C3^2
# --------------------------------------------------------------------------
_DIRECTIONS = ((1, 0), (0, 1), (1, 1), (1, 2))            # one character from each pair {c, -c}
_COMBOS2 = ((1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (2, 1), (1, -2), (2, -1), (1, 3), (3, 1), (1, -3), (3, -1))


def plane_coordinates(G: ng.Group):
    """For a primitive solvable group: the point of the plane F3^2 at each position, so
    that the normal subgroup C3^2 acts by translations."""
    v1, v2 = G.translations
    coords = [None] * N
    for a in range(3):
        for b in range(3):
            p = ng.IDENTITY
            for _ in range(a):
                p = ng.mul(v1, p)
            for _ in range(b):
                p = ng.mul(v2, p)
            coords[p[0]] = (a, b)
    return coords


def _build_affine(yo, G, const, lead, tol):
    """yo: roots of the monic integer model, ordered so that the group is G on the positions."""
    coords = plane_coordinates(G)
    omega = mp.exp(2j * mp.pi / 3)
    pw = [mp.mpf(1), omega, omega * omega]
    dot = lambda c, i: (c[0] * coords[i][0] + c[1] * coords[i][1]) % 3          # noqa: E731
    chars = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    theta = {c: sum(pw[dot(c, i)] * yo[i] for i in range(N)) for c in chars}
    # prod (Y - theta_c^3) has integer coefficients; theta_c / s is still an algebraic integer
    # for the largest s with s^(3k) dividing the k-th coefficient
    ints = _poly_from_roots([theta[c] ** 3 for c in chars], tol)
    s = 1
    for prime in (2, 3, 5, 7, 11, 13):
        while all(ints[k] % (s * prime) ** (3 * k) == 0 for k in range(1, 9)):
            s *= prime
    theta = {c: v / s for c, v in theta.items()}
    zero = mp.mpf(10) ** (-(mp.mp.dps // 4))
    snap = lambda v: mp.mpf(mp.re(v)) if abs(mp.im(v)) <= zero * (1 + abs(mp.re(v))) else v      # noqa: E731
    live = [c for c in _DIRECTIONS if abs(theta[c]) > zero]
    if len(live) < 2:
        raise RuntimeError("degenerate resolvents")
    neg = lambda c: ((-c[0]) % 3, (-c[1]) % 3)                                  # noqa: E731
    u = [snap(theta[c] ** 3 + theta[neg(c)] ** 3) for c in live]
    n = [snap(theta[c] * theta[neg(c)]) for c in live]
    m = len(live)
    for lu, ln in _COMBOS2:
        w = [lu * u[k] + ln * n[k] for k in range(m)]
        if min(abs(w[i] - w[j]) for i in range(m) for j in range(i)) > zero:
            break
    else:
        raise RuntimeError("could not find a generator of the resolvent field")
    Wc = _poly_from_roots(w, tol)
    W = sp.Poly(Wc, _t)
    disc = int(W.discriminant())
    if disc == 0:
        raise PrecisionError
    V = mp.matrix([[wk**j for j in range(m)] for wk in w])

    def interpolate(values):
        sol = mp.lu_solve(V, mp.matrix(values))
        return sp.Poly([sp.Rational(_round_int(disc * sol[i], tol), disc) for i in range(m - 1, -1, -1)], _t)

    U, Nn = interpolate(u), interpolate(n)
    Delta = (U * U - 4 * Nn * Nn * Nn).rem(W)

    # the roots of W in radicals, matched to the directions
    exprs = []
    for fac, _ in W.factor_list()[1]:
        found = _factor_roots(fac)
        exprs += [_tidy_safe(r) for r in found] if fac.degree() > 2 else list(found)
    digits = min(mp.mp.dps, 60)
    left = list(range(m))
    w_expr = [None] * m
    for ex in exprs:
        ev = sp.N(ex, digits + 10)
        v = mp.mpc(str(sp.re(ev)), str(sp.im(ev)))
        k = min(left, key=lambda j: abs(w[j] - v))
        if abs(w[k] - v) > mp.mpf(10) ** (-(digits - 20)) * (1 + abs(v)):
            raise PrecisionError
        left.remove(k)
        w_expr[k] = ex

    at = lambda poly, v: poly.as_expr().subs(_t, v)                             # noqa: E731
    where = [(OMEGA_SYM, _OMEGA)]
    plain_u = (lu, ln) == (1, 0)
    terms = []                                           # per direction: (character c, j, T symbol, R symbol)
    for k, c in enumerate(live):
        wsym, usym, nsym, dsym, tsym, rsym = (sp.Symbol(f"{name}_{k}") for name in "wundTR")
        if plain_u:
            usym = wsym
        where.append((wsym, w_expr[k]))
        if not plain_u:
            where.append((usym, at(U, wsym)))
        where.append((nsym, at(Nn, wsym)))
        where.append((dsym, sp.sqrt(at(Delta, wsym))))
        where.append((tsym, sp.cbrt((usym + dsym) / 2)))
        where.append((rsym, nsym / tsym))
        # principal roots; a radicand that is real is made exactly real first, so that
        # rounding noise cannot push it across the branch cut
        z = snap((u[k] + mp.sqrt(snap(u[k] ** 2 - 4 * n[k] ** 3))) / 2)
        cc = c if abs(theta[c] ** 3 - z) <= abs(theta[neg(c)] ** 3 - z) else neg(c)
        T = mp.root(z, 3)                                 # principal, like the symbolic cube root
        j = min(range(3), key=lambda r: abs(theta[cc] - pw[r] * T))
        if abs(theta[cc] - pw[j] * T) > mp.mpf(10) ** (-(mp.mp.dps // 3)) * (1 + abs(T)):
            raise PrecisionError
        terms.append((cc, j, tsym, rsym))
    factor = sp.Rational(s, 9 * lead)
    wpow = [sp.Integer(1), OMEGA_SYM, OMEGA_SYM**2]
    lines, exponents = [], []
    for i in range(N):
        total, row = sp.Integer(0), []
        for cc, j, tsym, rsym in terms:
            a = (j - dot(cc, i)) % 3
            row.append(a)
            total += wpow[a] * tsym + wpow[(-a) % 3] * rsym
        exponents.append(row)
        lines.append(const + (total if factor == 1 else sp.Mul(factor, total, evaluate=False)))
    # exponents[i][k] = a means that root i contains omega^a T_k + omega^(-a) R_k
    return {"kind": "affine", "W": W, "U": U, "N": Nn, "Delta": Delta, "scale": 1 / factor, "roots": None, "lines": lines,
            "where": where, "coords": coords, "directions": len(live), "exponents": exponents, "const": const,
            "factor": factor}


def evaluate_lines(lines, where, digits=50):
    """Numerical values of the named-symbol formulas, following the definitions in order.
    Square, cube and fifth roots are principal; a radicand whose imaginary part is rounding noise
    is treated as real, which is what the exact value is."""
    eps = sp.Float(10) ** (-digits)

    def snap(v):
        re, im = sp.re(v), sp.im(v)
        return re if abs(im) <= eps * (1 + abs(re)) else v

    env = {}
    for sym, expr in where:
        if expr.is_Pow and expr.exp in (sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 5)):
            arg = snap(sp.N(expr.base.subs(env), digits + 15))
            env[sym] = sp.N(sp.Pow(arg, expr.exp), digits + 15)
        else:
            env[sym] = snap(sp.N(expr.subs(env), digits + 15))
    out = []
    for line in lines:
        v = sp.N(line.subs(env), digits + 15)
        out.append(mp.mpc(str(sp.re(v)), str(sp.im(v))))
    return out


# --------------------------------------------------------------------------
# Irreducible nonics
# --------------------------------------------------------------------------
def _analyze_irreducible(res: NonicResult, a: Sequence[int]) -> None:
    res.discriminant = sp.discriminant(res.poly)
    res.real_root_count = int(sp.Poly(a, _x).count_roots())
    order, (roots, h, lead) = _identify(res, a)
    G = ng.BY_KEY[res.galois_group]
    res.solvable = G.solvable

    # the group on the original numbering: root order[i] sits at position i
    def lift(g):
        out = [0] * N
        for i in range(N):
            out[order[i]] = order[g[i]]
        return tuple(out)

    gens = [lift(g) for g in G.generators]
    systems = [tuple(tuple(sorted(order[i] for i in block)) for block in system) for system in G.blocks]
    coords = None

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
                if systems:
                    ranked = sorted(systems, key=lambda s: _weight(_triples_field(y, s, tol)[0]))
                    builds = [_build_triples(y, h, s, lead, tol) for s in ranked[:2]]
                    best = min(builds, key=lambda c: sum(sp.count_ops(r) for r in c["roots"]))
                    final, worst = _match_indices(best["roots"], xs, digits)
                    if worst > mp.mpf(10) ** (-(digits - 20)):
                        raise PrecisionError
                else:
                    best = _build_affine([y[i] for i in order], G, sp.Rational(-a[1], 9 * a[0]), lead, tol)
                    values = evaluate_lines(best["lines"], best["where"], digits)
                    worst = max(abs(values[i] - xs[order[i]]) for i in range(N))
                    if worst > mp.mpf(10) ** (-(digits - 20)) * (1 + max(abs(v) for v in xs)):
                        raise PrecisionError
                    final = list(order)
                    coords = best["coords"]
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
    pos = [0] * N
    for i, j in enumerate(final):
        pos[j] = i

    def relabel(g):
        out = [0] * N
        for j in range(N):
            out[pos[j]] = pos[g[j]]
        return out

    gens = [relabel(g) for g in gens]
    res.action = {
        "generators": gens,
        "elements": [list(p) for p in sorted(ng.closure([tuple(g) for g in gens]))] if G.order <= 81 else None,
        "blocks": {"triples": [sorted(sorted(pos[j] for j in block) for block in s) for s in systems]},
        "plane": [list(c) for c in coords] if coords else None,       # affine form: root i is the point plane[i] of F3^2
    }


# --------------------------------------------------------------------------
# Reducible nonics
# --------------------------------------------------------------------------
def octic_roots(sub: octic.OcticResult):
    """(radical expressions for the roots of a solvable irreducible octic, their numerical
    values or None).  The primitive solvable octics have roots that are sums of square roots
    of the roots b_k of a septic; evaluating those long expressions root by root is slow, so
    the values are computed from the seven numbers b_k instead."""
    if sub.roots is not None:
        return list(sub.roots), None
    b = list(sub.inner.radical_roots)                      # affine form: square roots of the roots of a septic
    index = lambda sym: int(str(sym).split("_")[1])        # noqa: E731
    exact = {sym: sp.sqrt(b[index(sym)]) for sym, _ in sub.where}
    numeric = {}
    for sym, _ in sub.where:
        v = sp.N(b[index(sym)], 60)
        v = sp.re(v) if abs(sp.im(v)) < sp.Float("1e-40") else v      # the b_k are real; keep the branch of the root exact
        numeric[sym] = sp.sqrt(v)
    return [line.subs(exact) for line in sub.lines], [sp.N(line.subs(numeric), 50) for line in sub.lines]


def _analyze_reducible(res: NonicResult) -> None:
    res.roots, res.numeric_roots, res.parts = [], [], []
    solvable, worst = True, sp.Float(0)
    for fac, mult in res.factors:
        deg = fac.degree()
        part = {"factor": fac, "multiplicity": mult, "group": None, "roots": None}
        values = None
        if deg == 8:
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
def solve_nonic(coeffs: Sequence) -> NonicResult:
    """Analyse a9 x^9 + ... + a0 with rational coefficients (a9..a0)."""
    if len(coeffs) != N + 1:
        raise ValueError("expected ten coefficients a9 ... a0")
    if not ng.LATTICE_LOADED:
        raise RuntimeError("data/nonic_groups.json is missing: run build_nonic_groups.py")
    q = [_to_rational(c) for c in coeffs]
    if q[0] == 0:
        raise ValueError("leading coefficient a9 is zero: not a nonic")
    poly = sp.Poly(q, _x, domain="QQ")
    _, factors = poly.factor_list()
    irreducible = len(factors) == 1 and factors[0][1] == 1
    res = NonicResult(coeffs=q, poly=poly, irreducible=irreducible, solvable=False, factors=factors)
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
    ng.warm_tables()
    for g in ng.GROUPS:
        for idx, edge in enumerate(g.maximal):
            if not edge["even"]:
                _edge_images(g.t, idx)
        if g.solvable and g.primitive:
            g.translations                                   # noqa: B018


def structure_text(res: NonicResult) -> str:
    if res.structure == "triples":
        return ("The roots fall into three blocks of three: f(x) is the product of x^3 - a(w) x^2 + b(w) x - c(w) over the "
                f"three roots w of the cubic {sp.sstr(res.detail['W'].as_expr())} = 0; solve it by Cardano's formula, "
                "then three more cubics.")
    return ("The group is primitive and affine: the roots are the points of the plane over F3, and each root is a rational "
            f"number plus a sum of {2 * res.detail['directions']} cube roots T_k and n_k / T_k, where T_k^3 is a root of "
            f"z^2 - u z + n^3 and u runs over the roots of {sp.sstr(res.detail['W'].as_expr())} = 0.")


# --------------------------------------------------------------------------
# Command line
# --------------------------------------------------------------------------
def report(res: NonicResult, digits: int = 20) -> str:
    out = [f"f(x) = {sp.sstr(res.poly.as_expr())}", ""]
    if res.irreducible:
        g = GROUPS[res.galois_group]
        G = ng.BY_KEY[res.galois_group]
        out += ["Irreducible over Q.",
                f"Galois group: {res.galois_group} ({G.library_name}), {g['description']}, order {g['order']}"]
        for s in res.steps:
            how = "square discriminant" if s["even"] else f"resolvent of degree {s['index']} has the simple integer root {s['value']}"
            out.append(f"  9T{s['from']} -> 9T{s['to']}: {how}")
        for e in res.excluded:
            why = {"parity": "the discriminant is not a square", "resolvent": f"the resolvent of degree {e['index']} has no integer root"}.get(e["why"])
            if e["why"] == "type":
                why = f"factor degrees {e['pattern']} modulo {e['prime']}"
            out.append(f"  not in 9T{e['t']}: {why}")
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
    ap = argparse.ArgumentParser(description="Decide whether a nonic is solvable by radicals and name its Galois group.")
    ap.add_argument("coeffs", nargs=N + 1, metavar="A", help="a9 ... a0 (integers, fractions or decimals)")
    ap.add_argument("--digits", type=int, default=20)
    argv = list(sys.argv[1:] if argv is None else argv)
    nums = [t for t in argv if _NUMBER.match(t)]
    args = ap.parse_args([t for t in argv if not _NUMBER.match(t)] + ["--"] + nums)
    try:
        res = solve_nonic(args.coeffs)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(report(res, digits=args.digits))
    return 0


if __name__ == "__main__":
    sys.exit(main())

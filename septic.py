#!/usr/bin/env python3
"""Decide whether a septic with rational coefficients is solvable by radicals,
identify its Galois group, and write the roots in radicals when it is solvable.

Seven is prime, so the theory mirrors the quintic.  The transitive groups of
degree 7 are

    C7 (7), D7 (14), F21 = C7:C3 (21), F42 = AGL(1,7) (42)      solvable
    PSL(3,2) (168), A7 (2520), S7 (5040)                         not solvable

and an irreducible septic is solvable exactly when its group lies in a
conjugate of F42 (Galois).

Not solvable.  Every non-identity element of AGL(1,7) has cycle type 7, 6+1,
3+3+1 or 2+2+2+1.  If f mod p (p not dividing the discriminant) has factor
degrees of any other shape, Dedekind's theorem puts an element of that cycle
type in the group, which is therefore not solvable.  This is exact and cheap,
and settles almost every unsolvable septic.  The group is then S7 if the
discriminant is not a square; otherwise A7 if some cycle type does not occur in
PSL(3,2); otherwise the degree-30 resolvent of the Fano-plane cubic
sum over lines of x_a x_b x_c decides between PSL(3,2) and A7.

Solvable.  theta = sum_i y_i^2 (y_{i+1} y_{i-1} + y_{i+2} y_{i-2} + y_{i+3} y_{i-3})
is fixed by exactly AGL(1,7), so it has 120 conjugates under S7.  As for the
quintic, the integer resolvent of degree 120 is recovered from high-precision
roots; a simple integer root proves the group lies in F42 and gives the
heptagonal ordering of the roots.  The six numbers A_a = sum_i y_i^2 y_{i+a}
are permuted by the quotient G/C7 inside (Z/7)^*, so the degree of the
irreducible factors of prod (X - A_a) is |G|/7, which names the group.

Radical formula.  With zeta = exp(2 pi i/7) and the heptagonal ordering, the
Lagrange resolvents r_j = sum_i y_i zeta^(i j) satisfy r_j^7 = R_j, and the
Galois group permutes R_1..R_6 through multiplication of the index by a
subgroup of (Z/7)^*.  The pairs {j, -j} are blocks, so s = R_j + R_-j and
p = R_j R_-j (three of each) are either rational or the roots of a cyclic
cubic W; they are recovered exactly, s = a(w), p = b(w) with W(w) = 0.  Then

    R_j, R_-j = ( a(w) +- sqrt(a(w)^2 - 4 b(w)) ) / 2,      w by Cardano,
    x_m = -a6/(7 a7) + (1/(7 a7)) * sum_j zeta^(-j m) R_j^(1/7).

Reducible septics are handled factor by factor with the solvers for degrees
1 to 6, so their roots do come out in radicals whenever every factor is
solvable.
"""
from __future__ import annotations

import argparse
import cmath
import functools
import itertools
import re
import sys
from dataclasses import dataclass, field
from math import gcd, isqrt, pi
from typing import Optional, Sequence

import mpmath as mp
import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_ddf_zassenhaus, gf_from_int_poly, gf_monic, gf_sqf_p

import quintic
import sextic
from quintic import (PrecisionError, _PHIS, _cubic_roots, _fmt_num, _mpq, _polyroots, _quartic_roots, _real_sign,
                     _round_int, _tidy, _to_rational)

__all__ = ["solve_septic", "report", "SepticResult", "GROUPS"]

# The degree-120 resolvent has integer coefficients with thousands of digits; Python's
# default cap on int <-> str conversion (4300 digits) would get in the way.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

_x, _X, _t = sp.symbols("x X t")
W_SYMS = [sp.Symbol(f"w_{k}") for k in range(3)]

GROUPS = {
    "C7": dict(latex="C_7", order=7, solvable=True, t=1, description="cyclic group", factors=["C_7"]),
    "D7": dict(latex="D_7", order=14, solvable=True, t=2, description="dihedral group", factors=["C_2", "C_7"]),
    "F21": dict(latex="C_7 \\rtimes C_3", order=21, solvable=True, t=3, description="Frobenius group of order 21",
                factors=["C_3", "C_7"]),
    "F42": dict(latex="F_{42}", order=42, solvable=True, t=4, description="Frobenius group AGL(1,7)",
                factors=["C_2", "C_3", "C_7"]),
    "PSL32": dict(latex="\\mathrm{PSL}_3(\\mathbb{F}_2)", order=168, solvable=False, t=5,
                  description="simple group of order 168, the symmetries of the Fano plane",
                  factors=["\\mathrm{PSL}_3(\\mathbb{F}_2)"]),
    "A7": dict(latex="A_7", order=2520, solvable=False, t=6, description="alternating group", factors=["A_7"]),
    "S7": dict(latex="S_7", order=5040, solvable=False, t=7, description="symmetric group", factors=["C_2", "A_7"]),
}
# multiplier a generating the image of G in (Z/7)^*, by |G|/7
_MULTIPLIER = {1: 1, 2: 6, 3: 2, 6: 3}
_BY_QUOTIENT = {1: "C7", 2: "D7", 3: "F21", 6: "F42"}

AGL_TYPES = {(1,) * 7, (7,), (6, 1), (3, 3, 1), (2, 2, 2, 1)}
PSL_TYPES = {(1,) * 7, (7,), (4, 2, 1), (3, 3, 1), (2, 2, 1, 1, 1)}
FANO = tuple((i, (i + 1) % 7, (i + 3) % 7) for i in range(7))        # lines of the Fano plane on Z/7
_ORDERINGS = [(0, 1) + p for p in itertools.permutations(range(2, 7))]  # one per coset of AGL(1,7): 120


@functools.lru_cache(maxsize=None)
def _fano_systems():
    """The 30 ways to put a Fano plane on seven labelled points, each as
    (set of lines, permutation g with lines = g(standard lines))."""
    found = {}
    for g in itertools.permutations(range(7)):
        lines = frozenset(frozenset(g[i] for i in line) for line in FANO)
        found.setdefault(lines, g)
    return list(found.items())


@functools.lru_cache(maxsize=None)
def _psl_generators():
    """Generators of the automorphism group of the standard Fano plane."""
    standard = frozenset(frozenset(line) for line in FANO)
    rot = tuple((i + 1) % 7 for i in range(7))
    dbl = tuple((2 * i) % 7 for i in range(7))
    for g in itertools.permutations(range(7)):                 # an involution completes the generating set
        if g != tuple(range(7)) and all(g[g[i]] == i for i in range(7)) \
                and frozenset(frozenset(g[i] for i in line) for line in FANO) == standard:
            return [rot, dbl, g]
    raise RuntimeError("no involution of the Fano plane found")


@functools.lru_cache(maxsize=None)
def zeta7_powers():
    """zeta^0 .. zeta^6 for zeta = exp(2 pi i/7), written in radicals (from the sextic solver)."""
    out = [sp.Integer(1)] + [None] * 6
    for expr in sextic.solve_sextic([1] * 7).roots:
        v = complex(sp.N(expr, 30))
        k = round(cmath.phase(v) * 7 / (2 * pi)) % 7
        if out[k] is not None or abs(v - cmath.exp(2j * pi * k / 7)) > 1e-12:
            raise RuntimeError("could not identify the seventh roots of unity")
        out[k] = expr
    return out


def warm_tables() -> None:
    _fano_systems()
    _psl_generators()
    zeta7_powers()


@dataclass
class SepticResult:
    coeffs: list
    poly: sp.Poly
    irreducible: bool
    solvable: bool
    factors: list = field(default_factory=list)
    galois_group: Optional[str] = None
    real_root_count: Optional[int] = None
    numeric_roots: list = field(default_factory=list)   # solvable irreducible: in heptagonal order
    roots: Optional[list] = None                        # reducible case only: [(expr, multiplicity)]
    parts: list = field(default_factory=list)           # reducible case: one dict per factor
    discriminant: Optional[sp.Rational] = None
    scale: Optional[int] = None
    precision: Optional[int] = None
    # certificates
    outside: Optional[tuple] = None        # (p, cycle type) with a type that AGL(1,7) does not contain
    not_psl: Optional[tuple] = None        # (p, cycle type) with a type that PSL(3,2) does not contain
    resolvent_root: Optional[int] = None   # simple integer root of the degree-120 resolvent
    resolvent_transform: str = "y"
    quotient_poly: Optional[sp.Poly] = None    # prod (X - A_a), a = 1..6
    quotient_order: Optional[int] = None       # |G| / 7
    fano_value: Optional[int] = None           # simple integer root of the degree-30 resolvent
    fano_lines: Optional[list] = None          # the seven lines, as triples of root indices
    action: Optional[dict] = None
    # radical formula (irreducible solvable):  x_m = constant + sum_j zeta^(k_j - j m) * coeff_j * radicand_j^(1/7)
    constant: Optional[sp.Rational] = None
    terms: list = field(default_factory=list)       # dicts: j, coeff, k, radicand (in the symbols w_k), full
    where: list = field(default_factory=list)       # [(w_k symbol, Cardano expression)]
    cubic: Optional[sp.Poly] = None                 # the cyclic cubic W, when one is needed
    radical_roots: Optional[list] = None            # the seven roots written out in full
    max_error: Optional[sp.Float] = None
    notes: list = field(default_factory=list)


# --------------------------------------------------------------------------
# exact helpers
# --------------------------------------------------------------------------
def cycle_pattern(a, p):
    """Degrees of the irreducible factors of a mod p, or None if p divides the
    leading coefficient or the reduction is not squarefree."""
    if a[0] % p == 0:
        return None
    g = gf_monic(gf_from_int_poly(a, p), p, ZZ)[1]
    if not gf_sqf_p(g, p, ZZ):
        return None
    out = []
    for h, d in gf_ddf_zassenhaus(g, p, ZZ):
        out += [d] * ((len(h) - 1) // d)
    return tuple(sorted(out, reverse=True))


def _integer_scale(a) -> int:
    """Smallest positive L for which y = L x is an algebraic integer, i.e. for
    which a_k L^k / a_0 is an integer for every k (a_0 the leading coefficient).
    Far smaller than the leading coefficient itself when that is a prime power."""
    L = 1
    for p in sp.primefactors(a[0]):
        def val(n):
            v = 0
            while n % p == 0:
                n //= p
                v += 1
            return v
        v0, e = val(a[0]), 0
        for k in range(1, len(a)):
            if a[k] != 0:
                e = max(e, -((val(a[k]) - v0) // k))           # ceil((v0 - v_k) / k)
        L *= p ** e
    return L


def _is_square(n: int) -> bool:
    return n >= 0 and isqrt(n) ** 2 == n


def _resolvent(values, tol):
    """Integer polynomial prod (X - v) for the given conjugate values."""
    c = [mp.mpf(1)]
    for v in values:
        c = [(c[i] if i < len(c) else 0) - (v * c[i - 1] if i > 0 else 0) for i in range(len(c) + 1)]
    return sp.Poly([_round_int(v, tol) for v in c], _X)


def _simple_integer_roots(G, values, tol):
    """(index, n) for the values that are simple integer roots of G; also whether any integer root exists."""
    hits = []
    for idx, v in enumerate(values):
        n = int(mp.nint(mp.re(v)))
        if abs(v - n) < tol and G.eval(n) == 0:
            hits.append((idx, n))
    dG = G.diff()
    return [(i, n) for i, n in hits if dG.eval(n) != 0], bool(hits)


def _theta(t, o):
    return sum(t[o[i]] ** 2 * sum(t[o[(i + k) % 7]] * t[o[(i - k) % 7]] for k in (1, 2, 3)) for i in range(7))


# --------------------------------------------------------------------------
# numerical stages
# --------------------------------------------------------------------------
def _find_agl_ordering(y, tol):
    """Ordering of the roots on which the group acts through AGL(1,7), from a
    simple integer root of the degree-120 resolvent; None if there is no
    integer root (the group is then not solvable)."""
    for name, phi in _PHIS:
        t = [phi(v) for v in y]
        thetas = [_theta(t, o) for o in _ORDERINGS]
        G = _resolvent(thetas, tol)
        simple, any_root = _simple_integer_roots(G, thetas, tol)
        if not any_root:
            return None, None, name
        if simple:
            idx, n = simple[0]
            return _ORDERINGS[idx], n, name
    raise RuntimeError("every Tschirnhaus transformation gave a repeated resolvent root")


def _quotient(yo, tol):
    """prod (X - A_a) with A_a = sum_i t_i^2 t_{i+a}; its irreducible factors all have degree |G|/7."""
    for _, phi in _PHIS:
        t = [phi(v) for v in yo]
        values = [sum(t[i] ** 2 * t[(i + a) % 7] for i in range(7)) for a in range(1, 7)]
        S = _resolvent(values, tol)
        if S.gcd(S.diff()).degree() == 0:                  # squarefree: the six values are distinct
            degrees = {f.degree() for f, _ in S.factor_list()[1]}
            if len(degrees) != 1:
                raise RuntimeError("quotient resolvent has factors of different degrees")
            return S, degrees.pop()
    raise RuntimeError("could not separate the conjugates of the quotient invariant")


def _find_fano(y, tol):
    """A Fano-plane structure on the roots preserved by the group (a simple
    integer root of the degree-30 resolvent), or None."""
    systems = _fano_systems()
    for _, phi in _PHIS:
        t = [phi(v) for v in y]
        values = [sum(mp.fprod(t[i] for i in line) for line in lines) for lines, _ in systems]
        G = _resolvent(values, tol)
        simple, any_root = _simple_integer_roots(G, values, tol)
        if not any_root:
            return None
        if simple:
            idx, n = simple[0]
            return systems[idx], n
    raise RuntimeError("every Tschirnhaus transformation gave a repeated Fano resolvent root")


# --------------------------------------------------------------------------
# Radical formula
# --------------------------------------------------------------------------
def _near_int(z, tol):
    n = int(mp.nint(mp.re(z)))
    return n if abs(z - n) < tol else None


def _radical_terms(yo, lead, tol):
    """Exact seventh-root terms from the roots in heptagonal order.

    With rho_j = r_j / (7 a7), so that x_m = constant + sum_j zeta^(-j m) rho_j, the
    numbers  s = rho_j^7 + rho_-j^7  and  w = rho_j rho_-j  (one of each per pair
    {j, -j}) are either rational or conjugate in a cyclic cubic field, and

        rho_j^7, rho_-j^7 = ( s +- sqrt(s^2 - 4 w^7) ) / 2.

    Returns (terms, where, W): each term is rho_j = zeta^k * sign * radicand^(1/7),
    where lists the Cardano expressions of the cubic's roots, and W is that cubic."""
    zeta = mp.expjpi(mp.mpf(2) / 7)
    r = {j: sum(yo[i] * zeta ** ((i * j) % 7) for i in range(7)) for j in range(1, 7)}
    R = {j: r[j] ** 7 for j in r}
    pairs = [(1, 6), (2, 5), (3, 4)]
    c = 7 * lead

    def real(v):
        if abs(mp.im(v)) > tol * (1 + abs(v)):
            raise PrecisionError
        return mp.re(v)

    # algebraic integers: S = r_j^7 + r_-j^7 and T = r_j r_-j
    S = [real(R[a] + R[b]) for a, b in pairs]
    T = [real(r[a] * r[b]) for a, b in pairs]

    def cubic(v):
        return sp.Poly([1, _round_int(-(v[0] + v[1] + v[2]), tol), _round_int(v[0] * v[1] + v[0] * v[2] + v[1] * v[2], tol),
                        _round_int(-(v[0] * v[1] * v[2]), tol)], _t, domain="QQ")

    cS, cT = cubic(S), cubic(T)
    gen = "T" if cT.is_irreducible else "S" if cS.is_irreducible else None
    where, per_pair, W_out = [], [], None
    if gen is not None:
        g_vals, Wg = (T, cT) if gen == "T" else (S, cS)
        disc = int(Wg.discriminant())
        V = mp.matrix([[1, v, v * v] for v in g_vals])

        def interpolate(values, strict=True):
            sol = mp.lu_solve(V, mp.matrix(values))
            ints = [_near_int(disc * sol[i], tol) for i in (2, 1, 0)]
            if any(n is None for n in ints):
                if strict:
                    raise PrecisionError
                return None
            return sp.Poly([sp.Rational(n, disc) for n in ints], _t, domain="QQ")

        A = interpolate(S)                                  # S = A(g)
        B = interpolate(T)                                  # T = B(g)
        P = sp.Poly(B.as_expr() ** 7, _t, domain="QQ").rem(Wg)
        # exact check against the integer sextic prod (X - R_j)
        sextic_R = _resolvent([R[j] for j in range(1, 7)], tol)
        check = sp.Poly(sp.resultant(Wg.as_expr(), _X**2 - A.as_expr() * _X + P.as_expr(), _t), _X)
        if check != sextic_R:
            raise PrecisionError
        Delta = (A * A - 4 * P).rem(Wg)
        root_poly, root_unit = None, None                   # is +-Delta a square in Q(g)?
        d_num = [mp.polyval([_mpq(q) for q in Delta.all_coeffs()], v) for v in g_vals] if not Delta.is_zero else [mp.mpf(0)] * 3
        for unit, sgn in ((sp.Integer(1), 1), (sp.I, -1)):
            if Delta.is_zero or any(sgn * d < 0 for d in d_num):
                continue
            q = [mp.sqrt(sgn * d) for d in d_num]
            for e2, e3 in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                v = interpolate([q[0], e2 * q[1], e3 * q[2]], strict=False)
                if v is not None and (v * v - sgn * Delta).rem(Wg).is_zero:
                    root_poly, root_unit = v, unit
                    break
            if root_poly is not None:
                break
        # change variable to w = g / scale so that everything is at the size of the roots
        scale = sp.Integer(c) ** (2 if gen == "T" else 7)
        sub = scale * _t
        W_out = sp.Poly(Wg.as_expr().subs(_t, sub) / scale**3, _t, domain="QQ")
        rescale = lambda poly, power: sp.Poly(poly.as_expr().subs(_t, sub) / sp.Integer(c) ** power, _t, domain="QQ")   # noqa: E731
        A_w, B_w, D_w = rescale(A, 7), rescale(B, 2), rescale(Delta, 14)
        root_w = rescale(root_poly, 7) if root_poly is not None else None
        exprs = _cubic_roots(*W_out.all_coeffs())
        left = list(exprs)
        for k in range(3):                                  # which Cardano expression is w_k?
            target = sp.Float(mp.nstr(g_vals[k] / _mpq(scale), 40), 40)
            best = min(left, key=lambda e: abs(sp.N(e, 40) - target))
            left.remove(best)
            where.append((W_SYMS[k], best))
            per_pair.append({"A": A_w, "B": B_w, "Delta": D_w, "root": root_w, "unit": root_unit, "w": W_SYMS[k],
                             "w_num": g_vals[k] / _mpq(scale), "w_expr": best})
    else:
        if any(f.degree() > 1 for f, _ in cS.factor_list()[1] + cT.factor_list()[1]):
            raise RuntimeError("unexpected factorisation of the resolvent cubics")
        for k in range(3):                                  # every s and w is rational
            A_w = sp.Poly([sp.Rational(_round_int(S[k], tol), c**7)], _t, domain="QQ")
            B_w = sp.Poly([sp.Rational(_round_int(T[k], tol), c**2)], _t, domain="QQ")
            per_pair.append({"A": A_w, "B": B_w, "Delta": A_w * A_w - 4 * sp.Poly(B_w.as_expr() ** 7, _t, domain="QQ"),
                             "root": None, "unit": None, "w": None, "w_num": mp.mpf(0), "w_expr": None})

    terms = []
    for (ja, jb), info in zip(pairs, per_pair):
        A, B, Delta = info["A"], info["B"], info["Delta"]
        at = lambda poly, wk=info["w_num"]: mp.polyval([_mpq(q) for q in poly.all_coeffs()], wk)        # noqa: E731
        sym_w = info["w"] if info["w"] is not None else sp.Integer(0)
        full_w = info["w_expr"] if info["w_expr"] is not None else sp.Integer(0)
        if B.is_zero:                                       # one resolvent of the pair vanishes
            if A.is_zero:
                continue
            choices = [(ja if abs(R[ja]) >= abs(R[jb]) else jb, True)]
        else:
            choices = [(ja, False), (jb, False)]
        U = A * sp.Rational(1, 2)
        for j, single in choices:
            target = R[j] / mp.mpf(c) ** 7

            def build(sign):
                """(value, expression in w_k, expression written out) of (s + sign * sqrt(s^2 - 4 w^7)) / 2."""
                if single:
                    return at(A), A.as_expr().subs(_t, sym_w), A.as_expr().subs(_t, full_w)
                if Delta.is_zero:
                    return at(U), U.as_expr().subs(_t, sym_w), U.as_expr().subs(_t, full_w)
                if info["root"] is not None:
                    half = info["root"] * sp.Rational(1, 2)
                    unit_num = mp.mpc(0, 1) if info["unit"] == sp.I else 1
                    root_num = unit_num * at(half)
                    root_sym = info["unit"] * half.as_expr().subs(_t, sym_w)
                    root_full = info["unit"] * half.as_expr().subs(_t, full_w)
                else:
                    quarter = Delta * sp.Rational(1, 4)
                    d = at(quarter)
                    if d >= 0:
                        root_num = mp.sqrt(d)
                        root_sym, root_full = sp.sqrt(quarter.as_expr().subs(_t, sym_w)), sp.sqrt(quarter.as_expr().subs(_t, full_w))
                    else:
                        root_num = mp.mpc(0, mp.sqrt(-d))
                        root_sym = sp.I * sp.sqrt((-quarter).as_expr().subs(_t, sym_w))
                        root_full = sp.I * sp.sqrt((-quarter).as_expr().subs(_t, full_w))
                return (at(U) + sign * root_num, U.as_expr().subs(_t, sym_w) + sign * root_sym,
                        U.as_expr().subs(_t, full_w) + sign * root_full)

            plus, minus = build(1), build(-1)
            E_num, E_sym, E_full = plus if abs(target - plus[0]) <= abs(target - minus[0]) else minus
            loose = mp.mpf(10) ** (-(mp.mp.dps // 6))
            if abs(E_num - target) > loose * (1 + abs(target)):
                raise PrecisionError
            sign = 1
            if abs(mp.im(target)) <= tol * (1 + abs(target)) and mp.re(target) < 0:
                sign, E_num, E_sym, E_full = -1, -E_num, -E_sym, -E_full
            ratio = r[j] / c / (sign * mp.root(E_num, 7))
            k = int(mp.nint(mp.arg(ratio) * 7 / (2 * mp.pi))) % 7
            if abs(ratio - zeta**k) > loose:
                raise PrecisionError
            terms.append({"j": j, "coeff": sp.Integer(sign), "k": k, "radicand": sp.expand(E_sym), "full": E_full})
    terms.sort(key=lambda t: t["j"])
    return terms, where, W_out


def _closure(generators, limit=6000):
    n = len(generators[0])
    seen = {tuple(range(n))}
    frontier = list(seen)
    while frontier and len(seen) <= limit:
        nxt = []
        for p in frontier:
            for g in generators:
                q = tuple(g[i] for i in p)
                if q not in seen:
                    seen.add(q)
                    nxt.append(q)
        frontier = nxt
    return sorted(seen)


# --------------------------------------------------------------------------
# Irreducible septics
# --------------------------------------------------------------------------
def _assemble_roots(res: SepticResult, a) -> None:
    """Write the seven roots out in full and check them against the numerical roots."""
    Z = zeta7_powers()
    res.constant = sp.Rational(-a[1], 7 * a[0])
    res.radical_roots = []
    worst = sp.Float(0)
    for m in range(7):
        expr = res.constant
        for t in res.terms:
            expr += Z[(t["k"] - t["j"] * m) % 7] * t["coeff"] * sp.root(t["full"], 7)
        res.radical_roots.append(expr)
        worst = max(worst, abs(sp.N(expr, 45) - res.numeric_roots[m]))
    if worst > sp.Float("1e-22"):
        raise RuntimeError("radical expressions failed the numerical check")
    res.max_error = sp.Float(worst, 5)


def _analyze_irreducible(res: SepticResult, a: Sequence[int]) -> None:
    first = a[0]
    lead = _integer_scale(a)                                   # roots of the monic integer model are y = lead * x
    h = [1] + [a[k] * lead**k // first for k in range(1, 8)]
    if any(a[k] * lead**k % first for k in range(1, 8)):
        raise RuntimeError("integer model is not integral")
    disc = int(sp.Poly(a, _x).discriminant())
    res.scale = lead
    res.discriminant = sp.discriminant(res.poly)
    res.real_root_count = int(sp.Poly(a, _x).count_roots())
    square = _is_square(disc)

    # exact, cheap evidence from reductions modulo primes
    for p in sp.primerange(2, 600):
        if first % p == 0 or disc % p == 0:
            continue
        pat = cycle_pattern(a, p)
        if pat is None:
            continue
        if res.outside is None and pat not in AGL_TYPES:
            res.outside = (p, pat)
        if res.not_psl is None and pat not in PSL_TYPES:
            res.not_psl = (p, pat)
        if res.outside and (res.not_psl or not square):
            break

    def numerics(job, start):
        """Run job(y, tol) with increasing precision until its integers are certified."""
        dps = start
        while True:
            try:
                with mp.workdps(dps):
                    out = job(_polyroots(h), mp.mpf(10) ** (-(dps // 3)))
                res.precision = max(res.precision or 0, dps)
                return out
            except PrecisionError:
                dps *= 2
                if dps > 40000:
                    raise RuntimeError("could not certify the computation") from None

    bound = 2 * max(abs(h[k]) ** (1 / k) for k in range(1, 8)) + 1      # Fujiwara bound on the roots
    log_b = float(mp.log10(bound))
    plain = lambda y, tol: [sp.Float(str(mp.re(v / lead)), 30) + sp.I * sp.Float(str(mp.im(v / lead)), 30)    # noqa: E731
                            if abs(mp.im(v)) > tol else sp.Float(str(mp.re(v / lead)), 30) for v in y]

    if res.outside is None:
        # every cycle type seen fits AGL(1,7): look for the heptagonal ordering
        def solvable_job(y, tol):
            ordering, n, name = _find_agl_ordering(y, tol)
            if ordering is None:
                return None
            real = [i for i in ordering if abs(mp.im(y[i])) < tol]
            if len(real) == 1:                                   # put the real root at position 0
                pos = ordering.index(real[0])
                ordering = ordering[pos:] + ordering[:pos]
            yo = [y[i] for i in ordering]
            S, m = _quotient(yo, tol)
            return n, name, S, m, plain(yo, tol), _radical_terms(yo, lead, tol)

        found = numerics(solvable_job, 120 + int(120 * (1.7 + 4 * log_b)))
        if found is not None:
            (res.resolvent_root, res.resolvent_transform, res.quotient_poly, res.quotient_order, res.numeric_roots,
             (res.terms, res.where, res.cubic)) = found
            m = res.quotient_order
            _assemble_roots(res, a)
            if (m in (1, 3)) != square:
                raise RuntimeError("quotient order and discriminant parity disagree")
            res.solvable, res.galois_group = True, _BY_QUOTIENT[m]
            a_mul = _MULTIPLIER[m]
            gens = [tuple((i + 1) % 7 for i in range(7))] + ([tuple((a_mul * i) % 7 for i in range(7))] if m > 1 else [])
            res.action = {"generators": [list(g) for g in gens], "elements": [list(e) for e in _closure(gens)],
                          "edges": [[i, (i + 1) % 7] for i in range(7)], "lines": []}
            return

    # not solvable
    res.solvable = False
    if not square:
        res.galois_group = "S7"
        res.numeric_roots = numerics(plain, 60)
        res.action = {"generators": [[1, 2, 3, 4, 5, 6, 0], [1, 0, 2, 3, 4, 5, 6]], "elements": None, "edges": [], "lines": []}
        return
    if res.not_psl is not None:
        res.galois_group = "A7"
    else:
        def fano_job(y, tol):
            return _find_fano(y, tol), plain(y, tol)
        fano, roots = numerics(fano_job, 80 + int(30 * (0.9 + 3 * log_b)))
        if fano is None:
            res.galois_group = "A7"
        else:
            (lines, g), value = fano
            res.galois_group, res.fano_value, res.numeric_roots = "PSL32", value, roots
            res.fano_lines = sorted(sorted(line) for line in lines)
            inv = [0] * 7
            for i, v in enumerate(g):
                inv[v] = i
            gens = [[g[s[inv[i]]] for i in range(7)] for s in _psl_generators()]     # conjugate the standard generators
            # home[root] = heptagon vertex, chosen so that the lines are {v, v+1, v+3}
            res.action = {"generators": gens, "elements": None, "edges": [], "lines": res.fano_lines, "home": inv}
            return
    res.numeric_roots = numerics(plain, 60)
    res.action = {"generators": [[1, 2, 3, 4, 5, 6, 0], [1, 2, 0, 3, 4, 5, 6]], "elements": None, "edges": [], "lines": []}


# --------------------------------------------------------------------------
# Reducible septics
# --------------------------------------------------------------------------
def _analyze_reducible(res: SepticResult) -> None:
    res.roots, res.numeric_roots, res.parts = [], [], []
    solvable, worst = True, sp.Float(0)
    for fac, mult in res.factors:
        deg = fac.degree()
        part = {"factor": fac, "multiplicity": mult, "group": None, "roots": None}
        if deg == 6:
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
            if worst > sp.Float("1e-30"):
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
def solve_septic(coeffs: Sequence) -> SepticResult:
    """Analyse a7 x^7 + ... + a0 with rational coefficients (a7..a0)."""
    if len(coeffs) != 8:
        raise ValueError("expected eight coefficients a7 ... a0")
    q = [_to_rational(c) for c in coeffs]
    if q[0] == 0:
        raise ValueError("leading coefficient a7 is zero: not a septic")
    poly = sp.Poly(q, _x, domain="QQ")
    _, factors = poly.factor_list()
    irreducible = len(factors) == 1 and factors[0][1] == 1
    res = SepticResult(coeffs=q, poly=poly, irreducible=irreducible, solvable=False, factors=factors)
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
    if res.solvable:
        res.notes.append("Exactly one real root: x0 is a sum of real seventh roots." if res.real_root_count == 1 else
                         "All seven roots are real (casus irreducibilis): the seventh roots are principal complex roots.")
    return res


# --------------------------------------------------------------------------
# Command line
# --------------------------------------------------------------------------
def report(res: SepticResult, digits: int = 20) -> str:
    out = [f"f(x) = {sp.sstr(res.poly.as_expr())}", ""]
    if res.irreducible:
        g = GROUPS[res.galois_group]
        out += ["Irreducible over Q.", f"Galois group: {res.galois_group} (7T{g['t']}), {g['description']}, order {g['order']}"]
    else:
        out.append("Factorisation over Q: " + " * ".join(
            f"({sp.sstr(f.as_expr())})" + (f"^{m}" if m > 1 else "") for f, m in res.factors))
    out += ["", "SOLVABLE BY RADICALS: " + ("YES" if res.solvable else "NO")]
    out += ["  " + n for n in res.notes]
    if res.irreducible and res.solvable:
        out.append(f"  The degree-120 resolvent has the simple rational root {res.resolvent_root}; "
                   f"the quotient G/C7 has order {res.quotient_order}.")
        out += ["", "Roots, with zeta = exp(2 pi i/7):", ""]
        for m in range(7):
            parts = [] if res.constant == 0 else [str(res.constant)]
            for t in res.terms:
                e = (t["k"] - t["j"] * m) % 7
                parts.append(("" if e == 0 else "zeta*" if e == 1 else f"zeta^{e}*") + f"rho{t['j']}")
            out.append(f"  x{m} = " + " + ".join(parts))
        out += ["", "where", ""]
        for t in res.terms:
            out.append(f"  rho{t['j']} = {sp.sstr(t['coeff'] * sp.root(t['radicand'], 7))}")
        for sym, expr in res.where:
            out.append(f"  {sym} = {sp.sstr(expr)}")
        if res.cubic is not None:
            out.append(f"  (w_0, w_1, w_2 are the roots of {sp.sstr(res.cubic.as_expr())} = 0, and rho_j * rho_(7-j) is one of them)")
    elif res.irreducible:
        p, pat = res.outside
        out.append(f"  Modulo {p} the factor degrees are {pat}, a cycle type that no solvable group of degree 7 contains.")
    else:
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
    ap = argparse.ArgumentParser(description="Decide whether a septic is solvable by radicals and name its Galois group.")
    ap.add_argument("coeffs", nargs=8, metavar="A", help="a7 ... a0 (integers, fractions or decimals)")
    ap.add_argument("--digits", type=int, default=20)
    argv = list(sys.argv[1:] if argv is None else argv)
    nums = [t for t in argv if _NUMBER.match(t)]
    args = ap.parse_args([t for t in argv if not _NUMBER.match(t)] + ["--"] + nums)
    try:
        res = solve_septic(args.coeffs)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(report(res, digits=args.digits))
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Classify every monic integer quintic x^5 + a4 x^4 + ... + a0 with |a_i| <= H.

Writes data/quintics.json with
  * exact counts of each class (reducible, S5, A5, F20, D5, C5) by height and
    number of real roots, and
  * every irreducible quintic whose group is not S5, plus the S5 quintics with
    five real roots and a small sample of the rest.

Usage:  .venv/bin/python build_database.py [H] [processes] [--degree 5|6|7|8|9] [--extras-only]

With --degree 6 the same is done for monic sextics (data/sextics.json); see
classify6 below for how the 16 transitive groups of degree 6 are told apart.
With --degree 7 it is done for monic septics (data/septics.json, classify7),
and the members of the generator families of degree 7 are appended as extra
records marked "x": 1 (they lie outside the fully classified range).
With --degree 8 it is done for monic octics (data/octics.json, classify8), with
extra records for the generator families and for the groups that do not occur
in the range, and with --degree 9 for monic nonics (data/nonics.json,
classify9) in the same way.  --extras-only recomputes just the extra records.

Method.  Most quintics are settled without the full solver: for primes p not
dividing the discriminant, the degrees of the factors of f mod p are the cycle
type of an element of the Galois group (Dedekind).  A factor pattern (5) proves
irreducibility; a pattern (3,1,1), (3,2) or (2,1,1,1) is impossible inside F20,
so an irreducible f showing one has group A5 (square discriminant) or S5.
Everything else goes through quintic.solve_quintic.
"""
from __future__ import annotations

import datetime
import itertools
import json
import multiprocessing
import sys
from collections import Counter
from math import isqrt
from pathlib import Path

import sympy as sp
from sympy.polys.densetools import dup_eval
from sympy.polys.domains import ZZ
from sympy.polys.euclidtools import dup_discriminant
from sympy.polys.galoistools import gf_ddf_zassenhaus, gf_from_int_poly, gf_sqf_p

import decic
import decic_groups
import nonic
import nonic_groups
import octic
import octic_groups
import quintic
import septic
import sextic

PRIMES = [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]
NOT_IN_F20 = {(3, 1, 1), (3, 2), (2, 1, 1, 1)}
_x = sp.Symbol("x")


def pattern(c, p):
    """Degrees of the irreducible factors of c mod p (None if not squarefree mod p)."""
    g = gf_from_int_poly(c, p)
    if len(g) != len(c) or not gf_sqf_p(g, p, ZZ):
        return None
    out = []
    for h, d in gf_ddf_zassenhaus(g, p, ZZ):
        out += [d] * ((len(h) - 1) // d)
    return tuple(sorted(out, reverse=True))


def has_rational_root(c):
    a0 = abs(c[-1])
    for d in range(1, a0 + 1):
        if a0 % d == 0 and (dup_eval(c, d, ZZ) == 0 or dup_eval(c, -d, ZZ) == 0):
            return True
    return False


def classify(c):
    """-> (class, real roots or None, extra dict or None)"""
    if c[5] == 0 or has_rational_root(c):
        return "reducible", None, None
    disc = int(dup_discriminant([ZZ(v) for v in c], ZZ))
    if disc == 0:
        return "reducible", None, None
    seen5 = outside = False
    for p in PRIMES:
        if disc % p == 0:
            continue
        pat = pattern(c, p)
        if pat == (5,):
            seen5 = True
        elif pat in NOT_IN_F20:
            outside = True
        if seen5 and outside:
            break
    poly = sp.Poly(c, _x)
    if not seen5 and not poly.is_irreducible:
        return "reducible", None, None
    real = 3 if disc < 0 else int(poly.count_roots())
    if outside:
        return ("A5" if disc > 0 and isqrt(disc) ** 2 == disc else "S5"), real, None
    res = quintic.solve_quintic(c)
    extra = None
    if res.solvable:
        nested = any(t.radicand.has(sp.Pow) and any(
            a.is_Pow and a.exp == sp.Rational(1, 2) and a.base.has(sp.Pow) for a in sp.preorder_traversal(t.radicand))
            for t in res.terms)
        extra = {"k": int(sum(sp.count_ops(t.radicand) for t in res.terms)), "t": len(res.terms), "n": bool(nested)}
    return res.galois_group, int(res.real_root_count), extra


def canonical(a4, a3, a2, a1, a0):
    """One representative of {f(x), -f(-x)}; returns weight 1 (self-paired), 2, or 0 (skip)."""
    key = (a4, a2, a0)
    if key == (0, 0, 0):
        return 1
    return 2 if key > (-a4, -a2, -a0) else 0


def work(args):
    H, a4, a3 = args
    stats = Counter()
    keep = []
    rng = range(-H, H + 1)
    for a2, a1, a0 in itertools.product(rng, rng, rng):
        w = canonical(a4, a3, a2, a1, a0)
        if not w:
            continue
        c = [1, a4, a3, a2, a1, a0]
        h = max(abs(v) for v in c[1:])
        cls, real, extra = classify(c)
        stats[(h, cls, real)] += w
        if cls != "reducible":
            rec = {"c": c[1:], "g": cls, "r": real, "h": h}
            if extra:
                rec.update(extra)
            if cls != "S5" or real == 5 or h <= 2:
                keep.append(rec)
                if w == 2:
                    twin = dict(rec, c=[-a4, a3, -a2, a1, -a0])
                    keep.append(twin)
    return stats, keep


# --------------------------------------------------------------------------
# Sextics
# --------------------------------------------------------------------------
PRIMES6 = PRIMES + [83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
# cycle types of PGL2(F5) and PSL2(F5) acting on the six points of the projective line
PGL_TYPES = {(1, 1, 1, 1, 1, 1), (5, 1), (4, 1, 1), (2, 2, 1, 1), (2, 2, 2), (3, 3), (6,)}
PSL_TYPES = {(1, 1, 1, 1, 1, 1), (5, 1), (2, 2, 1, 1), (3, 3)}


def _subset_sums(pat):
    sums = {0}
    for d in pat:
        sums |= {v + d for v in sums}
    return {v for v in sums if 0 < v < 6}


def classify6(c):
    """-> (class, real roots or None, extra dict or None) for a monic integer sextic.

    Irreducibility is proved when the factor degrees modulo different primes
    admit no common proper sub-degree.  An irreducible sextic showing a (5,1)
    pattern has a 5-cycle in its group, hence is one of the four unsolvable
    groups; a cycle type that PGL2(F5) (resp. PSL2(F5)) does not contain then
    pins it to S6 (resp. A6, when the discriminant is a square).  Everything
    else - in particular every solvable candidate - goes through sextic.py."""
    if c[6] == 0 or has_rational_root(c):
        return "reducible", None, None
    disc = int(dup_discriminant([ZZ(v) for v in c], ZZ))
    if disc == 0:
        return "reducible", None, None
    allowed, five, types = {1, 2, 3, 4, 5}, False, set()
    for p in PRIMES6:
        if disc % p == 0:
            continue
        pat = pattern(c, p)
        types.add(pat)
        allowed &= _subset_sums(pat)
        five = five or pat == (5, 1)
        if not allowed and five and types - PGL_TYPES:
            break
    poly = sp.Poly(c, _x)
    if allowed and not poly.is_irreducible:
        return "reducible", None, None
    real = int(poly.count_roots())
    if five:
        if disc > 0 and isqrt(disc) ** 2 == disc:
            if types - PSL_TYPES:
                return "A6", real, None
        elif types - PGL_TYPES:
            return "S6", real, None
    res = sextic.solve_sextic(c)
    if res.galois_group is None:
        raise RuntimeError(f"no group name for {c}")
    extra = None
    if res.solvable:
        k = sum(sp.count_ops(e) for _, e in res.where) + sum(sp.count_ops(e) for e in res.lines)
        extra = {"k": int(k), "s": res.structure, "b": "".join(n[0] for n in res.structures)}
    return res.galois_group, real, extra


def work6(args):
    H, a5, a4 = args
    stats, keep = Counter(), []
    rng = range(-H, H + 1)
    for a3, a2, a1, a0 in itertools.product(rng, rng, rng, rng):
        odd = (a5, a3, a1)                                 # f(x) and f(-x) differ in these signs
        if odd == (0, 0, 0):
            w = 1
        elif odd > (-a5, -a3, -a1):
            w = 2
        else:
            continue
        c = [1, a5, a4, a3, a2, a1, a0]
        h = max(abs(v) for v in c[1:])
        cls, real, extra = classify6(c)
        stats[(h, cls, real)] += w
        if cls != "reducible" and (cls != "S6" or real == 6 or h <= 2):
            rec = {"c": c[1:], "g": cls, "r": real, "h": h}
            if extra:
                rec.update(extra)
            keep.append(rec)
            if w == 2:
                keep.append(dict(rec, c=[-a5, a4, -a3, a2, -a1, a0]))
    return stats, keep


# --------------------------------------------------------------------------
# Septics
# --------------------------------------------------------------------------
PRIMES7 = [p for p in sp.primerange(3, 200)]
# even cycle types that only A7 has, among the transitive groups inside A7
_ODD7 = lambda pat: (7 - len(pat)) % 2 == 1                 # noqa: E731


def _subset_sums7(pat):
    sums = {0}
    for d in pat:
        sums |= {v + d for v in sums}
    return {v for v in sums if 0 < v < 7}


def _septic_extra(res):
    k = sum(sp.count_ops(t["radicand"]) for t in res.terms) + sum(sp.count_ops(e) for _, e in res.where)
    return {"k": int(k), "t": len(res.terms), "q": res.cubic is not None}


def classify7(c):
    """-> (class, real roots or None, extra dict or None) for a monic integer septic.

    The transitive groups of degree 7 are C7 < D7, F21 < F42 = AGL(1,7),
    PSL(3,2), A7 and S7.  Irreducibility is proved as for sextics.  An odd cycle
    type puts the group among D7, F42 and S7, and a type that AGL(1,7) does not
    contain then leaves S7: that settles almost every septic after a few
    primes.  With a square discriminant, a type that PSL(3,2) does not contain
    gives A7.  Everything else goes through septic.py."""
    if c[7] == 0 or has_rational_root(c):
        return "reducible", None, None
    allowed, odd, out_agl, out_psl = {1, 2, 3, 4, 5, 6}, False, False, False
    used = 0
    for p in PRIMES7:
        pat = pattern(c, p)
        if pat is None:
            continue
        used += 1
        allowed &= _subset_sums7(pat)
        odd = odd or _ODD7(pat)
        out_agl = out_agl or pat not in septic.AGL_TYPES
        out_psl = out_psl or pat not in septic.PSL_TYPES
        if not allowed and odd and out_agl:
            break
        if used == 12 and allowed:                             # probably reducible: settle it exactly
            break
    poly = sp.Poly(c, _x)
    if allowed and not poly.is_irreducible:
        return "reducible", None, None
    real = int(poly.count_roots())
    if odd and out_agl:
        return "S7", real, None
    disc = int(dup_discriminant([ZZ(v) for v in c], ZZ))
    square = disc > 0 and isqrt(disc) ** 2 == disc
    if not allowed or used < len(PRIMES7):                     # the loop stopped early: look at every prime
        for p in PRIMES7:
            pat = pattern(c, p)
            if pat is not None:
                out_agl = out_agl or pat not in septic.AGL_TYPES
                out_psl = out_psl or pat not in septic.PSL_TYPES
    if not square and out_agl:
        return "S7", real, None
    if square and out_psl:
        return "A7", real, None
    res = septic.solve_septic(c)
    if res.galois_group is None or res.real_root_count != real:
        raise RuntimeError(f"no consistent answer for {c}")
    return res.galois_group, real, (_septic_extra(res) if res.solvable else None)


def work7(args):
    H, a6, a5 = args
    stats, keep = Counter(), []
    rng = range(-H, H + 1)
    for a4, a3, a2, a1, a0 in itertools.product(rng, rng, rng, rng, rng):
        even = (a6, a4, a2, a0)                            # f(x) and -f(-x) differ in these signs
        if even == (0, 0, 0, 0):
            w = 1
        elif even > (-a6, -a4, -a2, -a0):
            w = 2
        else:
            continue
        c = [1, a6, a5, a4, a3, a2, a1, a0]
        h = max(abs(v) for v in c[1:])
        cls, real, extra = classify7(c)
        stats[(h, cls, real)] += w
        if cls != "reducible" and (cls != "S7" or real == 7 or h <= 2):
            rec = {"c": c[1:], "g": cls, "r": real, "h": h}
            if extra:
                rec.update(extra)
            keep.append(rec)
            if w == 2:
                keep.append(dict(rec, c=[-a6, a5, -a4, a3, -a2, a1, -a0]))
    return stats, keep


PERIOD_CONDUCTORS = [29, 43, 49, 71, 113, 127, 197, 211, 239, 281, 337, 379, 421, 449, 463, 491]


def period_polynomial(n, m=7):
    """Polynomial of the m Gaussian periods of conductor n, a prime = 1 mod m (or 49 for m = 7)."""
    units = [k for k in range(1, n) if sp.igcd(k, n) == 1]
    g = next(u for u in units if u > 1 and sp.n_order(u, n) == len(units))
    zeta = sp.exp(2 * sp.pi * sp.I / n)
    etas = [sum(zeta ** pow(g, i + m * j, n) for j in range(len(units) // m)) for i in range(m)]
    poly = sp.Poly(sp.prod(_x - sp.N(e, 60) for e in etas), _x)
    coeffs = [sp.nsimplify(sp.re(v), rational=False).round() for v in poly.all_coeffs()]
    assert all(abs(sp.N(v, 60) - c) < sp.Float("1e-30") for v, c in zip(poly.all_coeffs(), coeffs)), n
    return [int(c) for c in coeffs]


def _family_candidates():
    """(family name, coefficients) for the generator families of static/explore.js."""
    for a in (-3, -2, -1, 1, 2, 3):
        for b in range(-12, 13):
            yield "De Moivre", [1, 0, -7 * a, 0, 14 * a * a, 0, -7 * a**3, -b]
    for a in range(-60, 61):
        yield "pure", [1, 0, 0, 0, 0, 0, 0, -a]
    for s in range(-3, 4):
        for n in (-3, -2, -1, 1, 2, 3):
            a = s * s + s * n + 2 * n * n
            yield "order 21", [1, 0, -7 * a, 0, 14 * a * a, 0, -7 * a**3, -(a**3) * (2 * s + n)]
    for n in PERIOD_CONDUCTORS:
        yield "Gaussian periods", period_polynomial(n)


def _family_record(item):
    name, c = item
    res = septic.solve_septic(c)
    if not res.irreducible:
        return None
    if not res.solvable:
        raise RuntimeError(f"family member {c} is not solvable")
    rec = {"c": c[1:], "g": res.galois_group, "r": int(res.real_root_count), "h": max(abs(v) for v in c[1:])}
    rec.update(_septic_extra(res))
    rec.update(x=1, f=name)
    return rec


def family_members7(H, stored, procs=None):
    """Members of the degree-7 generator families whose coefficients exceed H
    (those within the bound are in the classified range already)."""
    have = {tuple(r["c"]) for r in stored}
    todo, seen = [], set()
    for name, c in _family_candidates():
        key = tuple(c[1:])
        if key in have or key in seen or max(abs(v) for v in key) <= H:
            continue
        seen.add(key)
        todo.append((name, c))
    with multiprocessing.Pool(procs or max(1, multiprocessing.cpu_count() - 2)) as pool:
        out = [r for r in pool.map(_family_record, todo, chunksize=1) if r is not None]
    out.sort(key=lambda r: (r["h"], sum(abs(v) for v in r["c"]), r["c"]))
    return out


# --------------------------------------------------------------------------
# Octics
# --------------------------------------------------------------------------
PRIMES8 = [p for p in sp.primerange(3, 200)]
# For each cycle type, which maximal transitive subgroups of S8 it rules out:
# 1 = A8 (the type is odd), 2 = S4 wr S2, 4 = S2 wr S4, 8 = PGL(2,7).
_MASK8 = {pat: (1 if pat not in octic_groups.EVEN_TYPES else 0) | sum(
    bit for bit, t in ((2, 47), (4, 44), (8, 43)) if pat not in octic_groups.types_of(t)) for pat in octic_groups.ALL_TYPES}


def _subset_sums8(pat):
    sums = {0}
    for d in pat:
        sums |= {v + d for v in sums}
    return {v for v in sums if 0 < v < 8}


def classify8(c):
    """-> (class, real roots or None, None) for a monic integer octic.

    A proper transitive subgroup of S8 lies in A8, S4 wr S2, S2 wr S4 or
    PGL(2,7).  Factor degrees modulo primes are cycle types of the group, so an
    irreducible octic that shows, for each of the four, a type it does not
    contain has group S8: that settles almost every octic after a few primes.
    Everything else goes through octic.py, which names the group exactly."""
    if c[8] == 0 or has_rational_root(c):
        return "reducible", None, None
    allowed, mask, used = {1, 2, 3, 4, 5, 6, 7}, 0, 0
    for p in PRIMES8:
        pat = pattern(c, p)
        if pat is None:
            continue
        used += 1
        allowed &= _subset_sums8(pat)
        mask |= _MASK8[pat]
        if not allowed and mask == 15:
            break
        if used == 12 and allowed:                             # reducible or imprimitive: settle it exactly
            break
    poly = sp.Poly(c, _x)
    if allowed and not poly.is_irreducible:
        return "reducible", None, None
    real = int(poly.count_roots())
    if mask == 15:
        return "8T50", real, None
    key, _ = octic.galois_group(c)
    return key, real, None


def work8(args):
    H, a7, a6 = args
    stats, keep = Counter(), []
    rng = range(-H, H + 1)
    for a5, a4, a3, a2, a1, a0 in itertools.product(rng, rng, rng, rng, rng, rng):
        odd = (a7, a5, a3, a1)                             # f(x) and f(-x) differ in these signs
        if odd == (0, 0, 0, 0):
            w = 1
        elif odd > (-a7, -a5, -a3, -a1):
            w = 2
        else:
            continue
        c = [1, a7, a6, a5, a4, a3, a2, a1, a0]
        h = max(abs(v) for v in c[1:])
        cls, real, extra = classify8(c)
        stats[(h, cls, real)] += w
        if cls != "reducible" and (cls != "8T50" or real == 8 or h <= 1):
            rec = {"c": c[1:], "g": cls, "r": real, "h": h}
            keep.append(rec)
            if w == 2:
                keep.append(dict(rec, c=[-a7, a6, -a5, a4, -a3, a2, -a1, a0]))
    return stats, keep


# ---- generator families of degree 8 (static/explore.js) ----------------------
PERIOD_CONDUCTORS8 = [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257]
AFFINE_CONDUCTORS = [29, 43, 71]               # cyclic septic fields, for the group of order 56
AFFINE_DEMOIVRE = [8, 22]                      # x^7 - 14x^5 + 56x^3 - 56x - b has group C7:C3, for order 168
AFFINE_SHIFTS = list(range(-4, 5))


def _septic_cycle(kind, n):
    """Roots r_0 .. r_6 of a septic with group C7 (Gaussian periods of conductor n) or
    C7:C3 (a De Moivre septic), numbered so that the group acts by i -> a i + b."""
    import mpmath as mp
    if kind == "periods":
        units = [k for k in range(1, n) if sp.igcd(k, n) == 1]
        g = next(u for u in units if u > 1 and sp.n_order(u, n) == len(units))
        return [sum(mp.cos(2 * mp.pi * pow(g, i + 7 * j, n) / n) for j in range(len(units) // 7)) for i in range(7)]
    phi = mp.acos(mp.mpf(n) / (2 * mp.sqrt(2) ** 7))                # x_k = 2 sqrt(2) cos((phi + 2 pi k) / 7)
    return [2 * mp.sqrt(2) * mp.cos((phi + 2 * mp.pi * k) / 7) for k in range(7)]


def affine_octic(kind, n, t):
    """An octic with primitive solvable Galois group, from a septic field.

    With g_i = t - r_i and b_i = g_i g_{i+1} g_{i+2} g_{i+4} (indices mod 7), the product
    b_i b_{i+1} b_{i+3} is the square of N / g_{i+6}, N = g_0 ... g_6.  So the square roots
    s_i = sqrt(b_i) can be chosen with s_i s_{i+1} s_{i+3} = N / g_{i+6}; there are eight
    such choices, and the eight sums s_0 + ... + s_6 are the roots of an octic with integer
    coefficients, whose group is C2^3:C7 or C2^3:(C7:C3).  The octic is returned after the
    substitution x -> c x with c as large as integrality allows."""
    import mpmath as mp
    with mp.workdps(150):
        r = _septic_cycle(kind, n)
        g = [t - v for v in r]
        N = mp.fprod(g)
        theta = [mp.sqrt(g[i] * g[(i + 1) % 7] * g[(i + 2) % 7] * g[(i + 4) % 7]) for i in range(7)]
        tol = mp.mpf(10) ** -80
        signs = [s for s in itertools.product((1, -1), repeat=7) if all(
            abs(s[i] * s[(i + 1) % 7] * s[(i + 3) % 7] * theta[i] * theta[(i + 1) % 7] * theta[(i + 3) % 7] - N / g[(i + 6) % 7]) < tol
            for i in range(7))]
        assert len(signs) == 8, (kind, n, t)
        c = [mp.mpf(1)]
        for s in signs:
            v = sum(s[i] * theta[i] for i in range(7))
            c = [(c[i] if i < len(c) else 0) - (v * c[i - 1] if i > 0 else 0) for i in range(len(c) + 1)]
        out = [int(mp.nint(mp.re(v))) for v in c]
        assert all(abs(v - k) < tol for v, k in zip(c, out)), (kind, n, t)
    scale = 1
    for p in (2, 3, 5, 7, 11, 13):
        while all(out[k] % (scale * p) ** k == 0 for k in range(1, 9)):
            scale *= p
    return [out[k] // scale**k for k in range(9)]


def affine_table():
    """Every member offered by the two affine families: {"kind:n:t": coefficients}."""
    table = {}
    for kind, values in (("periods", AFFINE_CONDUCTORS), ("demoivre", AFFINE_DEMOIVRE)):
        for n in values:
            for t in AFFINE_SHIFTS:
                table[f"{kind}:{n}:{t}"] = affine_octic(kind, n, t)
    return table


# Groups that do not occur among the octics with |a_i| <= 4 and are not covered by a
# family: examples found by sampling structured octics (each is re-classified when the
# extras are built, and the tests check them independently).
EXAMPLES8 = {
    "8T1": [[1, 0, -8, 0, 20, 0, -16, 0, 2]],                                        # real subfield of Q(zeta_32)
    "8T5": [[1, 0, -12, 0, 36, 0, -36, 0, 9], [1, 0, 12, 0, 36, 0, 36, 0, 9]],     # Dedekind's quaternion field
    "8T7": [[1, 0, -10, 0, -10, 0, 10, 0, 5], [1, 0, -8, 0, -12, 0, 0, 0, 2]],     # sqrt of an element of a cyclic quartic field
    "8T12": [[1, 0, 9, 0, 23, 0, 14, 0, 1]],                                         # the classical SL(2,3) octic
    "8T25": [[1, 1, 0, 0, 0, 0, 29, 0, 29], [1, -3, 9, -15, 23, -21, 18, -7, 2]],
    "8T33": [[1, 0, -12, -16, 102, 96, -460, -144, 801], [1, 0, 24, -16, 120, -192, 800, -576, 288]],
    "8T34": [[1, 0, 36, 4, 270, 72, 760, 324, 756], [1, 0, 36, 32, 270, 576, 1012, 2592, 2457]],
    "8T37": [[1, -4, 7, -7, 7, -7, 7, 5, 1]],                                        # PSL(2,7)
}


def _family_candidates8():
    for n in PERIOD_CONDUCTORS8:
        yield "Gaussian periods", None, period_polynomial(n, 8)
    for key, c in affine_table().items():
        yield ("primitive, order 56" if key.startswith("periods") else "primitive, order 168"), None, c
    for a in range(-60, 61):
        yield "pure", None, [1, 0, 0, 0, 0, 0, 0, 0, -a]
    for key, polys in EXAMPLES8.items():
        for c in polys:
            yield "example", key, list(c)


def _family_record8(item):
    name, expected, c = item
    poly = sp.Poly(c, _x)
    if c[-1] == 0 or not poly.is_irreducible:
        return None
    key, _ = octic.galois_group(c)
    if expected is not None and key != expected:
        raise RuntimeError(f"example {c} has group {key}, expected {expected}")
    if not octic_groups.BY_KEY[key].solvable and name != "example":
        raise RuntimeError(f"family member {c} is not solvable")
    return {"c": c[1:], "g": key, "r": int(poly.count_roots()), "h": max(abs(v) for v in c[1:]), "x": 1, "f": name}


def family_members8(H, stored, procs=None):
    """Octics stored beyond the classified range: members of the generator families
    with larger coefficients, and examples of the groups that are otherwise missing."""
    have = {tuple(r["c"]) for r in stored}
    todo, seen = [], set()
    for name, expected, c in _family_candidates8():
        key = tuple(c[1:])
        if key in have or key in seen or max(abs(v) for v in key) <= H:
            continue
        seen.add(key)
        todo.append((name, expected, c))
    with multiprocessing.Pool(procs or max(1, multiprocessing.cpu_count() - 2)) as pool:
        out = [r for r in pool.map(_family_record8, todo, chunksize=1) if r is not None]
    out.sort(key=lambda r: (r["h"], sum(abs(v) for v in r["c"]), r["c"]))
    return out


# --------------------------------------------------------------------------
# Nonics
# --------------------------------------------------------------------------
PRIMES9 = [p for p in sp.primerange(3, 200)]
# For each cycle type, which maximal transitive subgroups it rules out.  Of S9:
# 1 = A9 (the type is odd), 2 = S3 wr S3, 4 = AGL(2,3).  Of A9: 8 = PGammaL(2,8),
# 16 = the even part of S3 wr S3, 32 = ASL(2,3).
_MASK9 = {pat: (1 if pat not in nonic_groups.EVEN_TYPES else 0) | sum(
    bit for bit, t in ((2, 31), (4, 26), (8, 32), (16, 30), (32, 23)) if pat not in nonic_groups.types_of(t))
    for pat in nonic_groups.ALL_TYPES}


def _subset_sums9(pat):
    sums = {0}
    for d in pat:
        sums |= {v + d for v in sums}
    return {v for v in sums if 0 < v < 9}


def classify9(c):
    """-> (class, real roots or None, None) for a monic integer nonic.

    A proper transitive subgroup of S9 lies in A9, S3 wr S3 or AGL(2,3).  Factor
    degrees modulo primes are cycle types of the group, so an irreducible nonic
    that shows, for each of the three, a type it does not contain has group S9:
    that settles almost every nonic after a few primes.  In the same way a
    square discriminant together with types outside PGammaL(2,8), the even part
    of S3 wr S3 and ASL(2,3) gives A9.  Everything else goes through nonic.py,
    which names the group exactly."""
    if c[9] == 0 or has_rational_root(c):
        return "reducible", None, None
    allowed, mask, used = {1, 2, 3, 4, 5, 6, 7, 8}, 0, 0
    complete = True
    for p in PRIMES9:
        pat = pattern(c, p)
        if pat is None:
            continue
        used += 1
        allowed &= _subset_sums9(pat)
        mask |= _MASK9[pat]
        if not allowed and mask & 7 == 7:
            break
        if used == 12 and allowed:                             # reducible or imprimitive: settle it exactly
            complete = False
            break
    poly = sp.Poly(c, _x)
    if allowed and not poly.is_irreducible:
        return "reducible", None, None
    real = int(poly.count_roots())
    if mask & 7 == 7:
        return "9T34", real, None
    if complete and mask & 57 == 56:
        disc = int(dup_discriminant([ZZ(v) for v in c], ZZ))
        if disc > 0 and isqrt(disc) ** 2 == disc:
            return "9T33", real, None
    key, _ = nonic.galois_group(c)
    return key, real, None


def work9(args):
    H, a8, a7, a6 = args
    stats, keep = Counter(), []
    rng = range(-H, H + 1)
    for a5, a4, a3, a2, a1, a0 in itertools.product(rng, rng, rng, rng, rng, rng):
        even = (a8, a6, a4, a2, a0)                        # f(x) and -f(-x) differ in these signs
        if even == (0, 0, 0, 0, 0):
            w = 1
        elif even > (-a8, -a6, -a4, -a2, -a0):
            w = 2
        else:
            continue
        c = [1, a8, a7, a6, a5, a4, a3, a2, a1, a0]
        h = max(abs(v) for v in c[1:])
        cls, real, extra = classify9(c)
        stats[(h, cls, real)] += w
        if cls != "reducible" and (cls != "9T34" or real == 9 or h <= 1):
            rec = {"c": c[1:], "g": cls, "r": real, "h": h}
            keep.append(rec)
            if w == 2:
                keep.append(dict(rec, c=[-a8, a7, -a6, a5, -a4, a3, -a2, a1, -a0]))
    return stats, keep


# ---- generator families of degree 9 (static/explore.js) ----------------------
PERIOD_CONDUCTORS9 = [19, 27, 37, 73, 109, 127, 163, 181, 199]
PRIMITIVE_QUARTIC = [5, 13, 17]                # conductors of cyclic quartic fields, for the group of order 36
PRIMITIVE_OCTIC = [17, 41]                     # conductors of cyclic octic fields, for the group of order 72
PRIMITIVE_SHIFTS = [-1, 0, 1, 2]


def division_nonic(A, t, s):
    """The nonic whose roots are the x-coordinates of the nine points P with 3P = Q on the
    elliptic curve y^2 = x^3 + A x + B through Q = (t, s), i.e. B = s^2 - t^3 - A t:
    x psi_3^2 - psi_2 psi_4 - t psi_3^2 with the division polynomials psi_n."""
    B = s * s - t**3 - A * t
    psi3 = sp.Poly(3 * _x**4 + 6 * A * _x**2 + 12 * B * _x - A * A, _x)
    psi24 = sp.Poly(8 * (_x**3 + A * _x + B) * (_x**6 + 5 * A * _x**4 + 20 * B * _x**3 - 5 * A * A * _x**2
                                                 - 4 * A * B * _x - 8 * B * B - A**3), _x)
    return [int(c) for c in (sp.Poly(_x, _x) * psi3 * psi3 - psi24 - t * psi3 * psi3).all_coeffs()]


def shanks_pair(a, b):
    """The nonic with roots alpha_i + beta_j for the roots of the cyclic cubics
    x^3 - a x^2 - (a + 3) x - 1 and x^3 - b x^2 - (b + 3) x - 1."""
    y = sp.Symbol("y")
    f = _x**3 - a * _x**2 - (a + 3) * _x - 1
    g = (y - _x) ** 3 - b * (y - _x) ** 2 - (b + 3) * (y - _x) - 1
    return [int(c) for c in sp.Poly(sp.resultant(f, g, _x), y).all_coeffs()]


def _mat_mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) % 3 for j in range(2)) for i in range(2))


def _mat_inverse(A):
    d = (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % 3           # 1 or 2, its own inverse modulo 3
    return ((A[1][1] * d % 3, -A[0][1] * d % 3), (-A[1][0] * d % 3, A[0][0] * d % 3))


def primitive_nonic(m, n, t, u):
    """A nonic with primitive solvable Galois group C3^2:C4 (m = 4) or C3^2:C8 (m = 8), from
    the cyclic field of degree m and prime conductor n.

    Let eta_0 .. eta_{m-1} be its Gaussian periods, permuted in a cycle by sigma, let w be a
    primitive cube root of unity and gamma_j = t + eta_j + u w, gamma'_j = t + eta_j + u w^2.
    Let sigma act on the plane F3^2 through a matrix M of order m.  For a vector v put
    B_v = prod_j gamma_j^a gamma'_j^b with (a, b) = (0, 0), (1, 2) or (2, 1) when the first
    coordinate of M^-j v is 0, 1 or 2.  Then B_v B_w = B_{v+w} c^3 with c an explicit product
    of the gamma, so cube roots theta_v of the B_v can be chosen with
    theta_v theta_w = theta_{v+w} c; there are nine such choices, and the nine sums of the
    theta_v over v != 0 are the roots of a nonic with integer coefficients.  It is returned
    after the substitution x -> c x with c as large as integrality allows."""
    import mpmath as mp
    E = {0: (0, 0), 1: (1, 2), 2: (2, 1)}
    M = ((0, 1), (1, 1)) if m == 8 else ((0, 1), (2, 0))
    mats = [((1, 0), (0, 1))]
    for _ in range(m - 1):
        mats.append(_mat_mul(M, mats[-1]))
    inv = [_mat_inverse(P) for P in mats]
    f = lambda j, v: (inv[j][0][0] * v[0] + inv[j][0][1] * v[1]) % 3                # noqa: E731
    V = [(a, b) for a in range(3) for b in range(3)]
    with mp.workdps(600):
        g = next(k for k in range(2, n) if sp.n_order(k, n) == n - 1)
        eta = [sum(mp.exp(2j * mp.pi * pow(g, i + m * k, n) / n) for k in range((n - 1) // m)) for i in range(m)]
        w = mp.exp(2j * mp.pi / 3)
        gam = [t + eta[j] + u * w for j in range(m)]
        gam2 = [t + eta[j] + u * w * w for j in range(m)]

        def B(v):
            out = mp.mpf(1)
            for j in range(m):
                a, b = E[f(j, v)]
                out *= gam[j] ** a * gam2[j] ** b
            return out

        def carry(v, x):
            s = ((v[0] + x[0]) % 3, (v[1] + x[1]) % 3)
            out = mp.mpf(1)
            for j in range(m):
                a = E[f(j, v)][0] + E[f(j, x)][0] - E[f(j, s)][0]
                b = E[f(j, v)][1] + E[f(j, x)][1] - E[f(j, s)][1]
                out *= gam[j] ** (a // 3) * gam2[j] ** (b // 3)
            return s, out

        theta = {(0, 0): mp.mpf(1), (1, 0): mp.root(B((1, 0)), 3), (0, 1): mp.root(B((0, 1)), 3)}
        for v in [(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2)]:
            for x in [(1, 0), (0, 1)]:
                s, c = carry(v, x)
                if s not in theta:
                    theta[s] = theta[v] * theta[x] / c
        tol = mp.mpf(10) ** -200
        assert all(abs(theta[v] ** 3 - B(v)) < tol * (1 + abs(B(v))) for v in V), (m, n, t, u)
        roots = [sum(w ** ((i * v[0] + j * v[1]) % 3) * theta[v] for v in V if v != (0, 0)) for i in range(3) for j in range(3)]
        c = [mp.mpf(1)]
        for r in roots:
            c = [(c[i] if i < len(c) else 0) - (r * c[i - 1] if i > 0 else 0) for i in range(len(c) + 1)]
        out = [int(mp.nint(mp.re(v))) for v in c]
        assert all(abs(v - k) < tol for v, k in zip(c, out)), (m, n, t, u)
    scale = 1
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        while all(out[k] % (scale * p) ** k == 0 for k in range(1, 10)):
            scale *= p
    return [out[k] // scale**k for k in range(10)]


def primitive_table():
    """Every member offered by the two tabulated primitive families: {"m:n:t": coefficients}."""
    table = {}
    for m, values in ((4, PRIMITIVE_QUARTIC), (8, PRIMITIVE_OCTIC)):
        for n in values:
            for t in PRIMITIVE_SHIFTS:
                table[f"{m}:{n}:{t}"] = primitive_nonic(m, n, t, 1)
    return table


# Groups that do not occur among the nonics with |a_i| <= 3 and are not covered by a
# family (and C3^2:C4, whose family members have large coefficients).  The polynomials
# for 9T9, 9T14, 9T23, 9T27 and 9T32 are number fields listed under that group in the
# LMFDB.  The others were found by sampling structured nonics: the Hilbert class field
# of Q(sqrt(-199)) for D9, cyclic cubic extensions of cyclic cubic fields for 9T6, 9T7
# and 9T17, cubics in x^3 for 9T11, and a norm from a cubic field for 9T25.  Each is
# re-classified when the extras are built, and the tests check them independently.
EXAMPLES9 = {
    "9T3": [[1, -1, 0, -3, 0, 0, 3, 3, 5, 1]],
    "9T6": [[1, 3, -10, -42, -28, 28, 28, -2, -6, -1], [1, 6, 2, -28, -28, 28, 42, 10, -3, -1]],
    "9T7": [[1, -3, -21, 0, 78, 69, -21, -39, -12, -1], [1, 12, 39, 21, -69, -78, 0, 21, 3, -1]],
    "9T9": [[1, -3, 0, 12, -9, -27, 27, 54, 0, -27]],                                # 9.1.2565164201769.3
    "9T11": [[1, 0, 0, -5, 0, 0, -1, 0, 0, -1], [1, 0, 0, -1, 0, 0, 5, 0, 0, 1]],
    "9T14": [[1, -3, 12, -12, 12, -12, 12, -12, 9, -3], [1, -2, -4, 16, 10, -28, 20, 32, -23, 6]],   # 9.1.990677827584.1, 9.1.7644119040000.1
    "9T17": [[1, 4, -2, -22, -14, 22, 20, -2, -5, -1], [1, 5, 2, -20, -22, 14, 22, 2, -4, -1]],
    "9T23": [[1, -3, 0, 1, 15, -13, -3, 0, 4, -1], [1, -3, 6, 0, 15, 15, 27, 21, 15, 7]],    # 9.1.89526025681.1, 9.1.817583065209.1
    "9T25": [[1, 0, 0, 0, -9, 9, -12, 18, -9, 1]],
    "9T27": [[1, -3, 0, 12, -14, -2, 0, 12, 1, 1], [1, 0, 4, 0, -10, -12, 0, 12, 10, 4]],     # 9.1.79082438656.1, 9.1.2671367962624.1
    "9T32": [[1, -4, 10, -16, 20, -22, 22, -16, 8, -2], [1, -3, 3, 2, -3, -3, 8, -3, 0, 1]],  # 9.1.22663495936.1, 9.1.69257922561.1
}


def _family_candidates9():
    for n in PERIOD_CONDUCTORS9:
        yield "Gaussian periods", None, period_polynomial(n, 9)
    for a in range(-1, 7):
        for b in range(a + 1, 7):
            yield "two cyclic cubics", None, shanks_pair(a, b)
    for key, c in primitive_table().items():
        yield ("primitive, order 36" if key.startswith("4:") else "primitive, order 72"), None, c
    for A in range(-3, 4):
        for t in range(-2, 3):
            for s in range(0, 4):
                B = s * s - t**3 - A * t
                if 4 * A**3 + 27 * B * B != 0:
                    yield "three-division", None, division_nonic(A, t, s)
    for a in (-3, -2, -1, 1, 2, 3):
        for b in range(-12, 13):
            yield "De Moivre", None, [1, 0, -9 * a, 0, 27 * a * a, 0, -30 * a**3, 0, 9 * a**4, -b]
    for a in range(-60, 61):
        yield "pure", None, [1, 0, 0, 0, 0, 0, 0, 0, 0, -a]
    for key, polys in EXAMPLES9.items():
        for c in polys:
            yield "example", key, list(c)


def _family_record9(item):
    name, expected, c = item
    poly = sp.Poly(c, _x)
    if c[-1] == 0 or not poly.is_irreducible:
        return None
    key, _ = nonic.galois_group(c)
    if expected is not None and key != expected:
        raise RuntimeError(f"example {c} has group {key}, expected {expected}")
    if not nonic_groups.BY_KEY[key].solvable and name != "example":
        raise RuntimeError(f"family member {c} is not solvable")
    return {"c": c[1:], "g": key, "r": int(poly.count_roots()), "h": max(abs(v) for v in c[1:]), "x": 1, "f": name}


def family_members9(H, stored, procs=None):
    """Nonics stored beyond the classified range: members of the generator families
    with larger coefficients, and examples of the groups that are otherwise missing."""
    have = {tuple(r["c"]) for r in stored}
    todo, seen = [], set()
    for name, expected, c in _family_candidates9():
        key = tuple(c[1:])
        if key in have or key in seen or max(abs(v) for v in key) <= H:
            continue
        seen.add(key)
        todo.append((name, expected, c))
    with multiprocessing.Pool(procs or max(1, multiprocessing.cpu_count() - 2)) as pool:
        out = [r for r in pool.map(_family_record9, todo, chunksize=1) if r is not None]
    out.sort(key=lambda r: (r["h"], sum(abs(v) for v in r["c"]), r["c"]))
    return out

# --------------------------------------------------------------------------
# Decics
# --------------------------------------------------------------------------
PRIMES10 = [p for p in sp.primerange(3, 200)]
# For each cycle type, which maximal transitive subgroups it rules out.  Of S10:
# 1 = A10 (the type is odd), 2 = S5 wr C2, 4 = C2 wr S5, 8 = PGammaL(2,9).  Of A10:
# 16 = the even part of S5 wr C2, 32 = the even part of C2 wr S5, 64 = M10.
_MASK10 = {pat: (1 if pat not in decic_groups.EVEN_TYPES else 0) | sum(
    bit for bit, t in ((2, 43), (4, 39), (8, 35), (16, 42), (32, 37), (64, 31)) if pat not in decic_groups.types_of(t))
    for pat in decic_groups.ALL_TYPES}


def _subset_sums10(pat):
    sums = {0}
    for d in pat:
        sums |= {v + d for v in sums}
    return {v for v in sums if 0 < v < 10}


def classify10(c):
    """-> (class, real roots or None, None) for a monic integer decic.

    A proper transitive subgroup of S10 lies in A10, S5 wr C2, C2 wr S5 or
    PGammaL(2,9).  Factor degrees modulo primes are cycle types of the group, so
    an irreducible decic that shows, for each of the four, a type it does not
    contain has group S10: that settles almost every decic after a few primes.
    In the same way a square discriminant together with types outside the even
    parts of the two wreath products and outside M10 gives A10.  Everything else
    goes through decic.py, which names the group exactly."""
    if c[10] == 0 or has_rational_root(c):
        return "reducible", None, None
    allowed, mask, used = set(range(1, 10)), 0, 0
    complete = True
    for p in PRIMES10:
        pat = pattern(c, p)
        if pat is None:
            continue
        used += 1
        allowed &= _subset_sums10(pat)
        mask |= _MASK10[pat]
        if not allowed and mask & 15 == 15:
            break
        if used == 12 and allowed:                             # reducible or imprimitive: settle it exactly
            complete = False
            break
    poly = sp.Poly(c, _x)
    if allowed and not poly.is_irreducible:
        return "reducible", None, None
    real = int(poly.count_roots())
    if mask & 15 == 15:
        return "10T45", real, None
    if complete and mask & 113 == 112:
        disc = int(dup_discriminant([ZZ(v) for v in c], ZZ))
        if disc > 0 and isqrt(disc) ** 2 == disc:
            return "10T44", real, None
    key, _ = decic.galois_group(c)
    return key, real, None


def work10(args):
    H, a9, a8, a7 = args
    stats, keep = Counter(), []
    rng = range(-H, H + 1)
    for a6, a5, a4, a3, a2, a1, a0 in itertools.product(rng, rng, rng, rng, rng, rng, rng):
        odd = (a9, a7, a5, a3, a1)                         # f(x) and f(-x) differ in these signs
        if odd == (0, 0, 0, 0, 0):
            w = 1
        elif odd > (-a9, -a7, -a5, -a3, -a1):
            w = 2
        else:
            continue
        c = [1, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0]
        h = max(abs(v) for v in c[1:])
        cls, real, extra = classify10(c)
        stats[(h, cls, real)] += w
        if cls != "reducible" and (cls != "10T45" or real == 10 or h <= 1):
            rec = {"c": c[1:], "g": cls, "r": real, "h": h}
            keep.append(rec)
            if w == 2:
                keep.append(dict(rec, c=[-a9, a8, -a7, a6, -a5, a4, -a3, a2, -a1, a0]))
    return stats, keep


# ---- generator families of degree 10 (static/explore.js) ---------------------
# Polynomials are lists of integers, lowest degree first, until the final reversal.
PERIOD_CONDUCTORS10 = [11, 31, 41, 61, 71, 101, 131, 151, 181, 191]
QUADRATIC_FIELDS = [2, 3, 5, 6, 7, -1, -2, -3]


def _pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def _padd(p, q, k=1):
    r = [0] * max(len(p), len(q))
    for i, a in enumerate(p):
        r[i] += a
    for j, b in enumerate(q):
        r[j] += k * b
    return r


def demoivre5(a, b):
    """De Moivre's quintic x^5 - 5a x^3 + 5a^2 x - b: solvable for all a and b."""
    return [-b, 5 * a * a, 0, -5 * a, 0, 1]


def brumer5(s, t):
    """Brumer's quintic, with Galois group D5 for general s and t."""
    return [t, s, t * t - t - 2 * s - 1, s - t + 3, t - 3, 1]


def lehmer5(u, v, d):
    """Emma Lehmer's cyclic quintic with parameter n = u + v sqrt(d), as (P, Q): the quintic is
    P + sqrt(d) Q.  With v = 0 it is the quintic over Q, cyclic for every n."""
    mul = lambda x, y: (x[0] * y[0] + d * x[1] * y[1], x[0] * y[1] + x[1] * y[0])      # noqa: E731
    n = (u, v)
    n2 = mul(n, n)
    n3 = mul(n2, n)
    n4 = mul(n3, n)
    comb = lambda *terms: tuple(sum(c * x[i] for c, x in terms) for i in (0, 1))          # noqa: E731
    one = (1, 0)
    cs = [one, comb((1, n3), (4, n2), (10, n), (10, one)), comb((1, n4), (5, n3), (11, n2), (15, n), (5, one)),
          comb((-2, n3), (-6, n2), (-10, n), (-10, one)), n2, one]
    return [c[0] for c in cs], [c[1] for c in cs]


def norm10(P, Q, d):
    """(P + sqrt(d) Q)(P - sqrt(d) Q), highest degree first."""
    return _padd(_pmul(P, P), _pmul(Q, Q), -d)[::-1]


def quintic_in_square(g, c=0):
    """g(x^2 - c) for a quintic g."""
    out, power = [0], [1]
    for coefficient in g:
        out = _padd(out, power, coefficient)
        power = _pmul(power, [-c, 0, 1])
    return out[::-1]


def demoivre10(a, b):
    """x = u + a/u with u^10 a root of t^2 - b t + a^10."""
    return [1, 0, -10 * a, 0, 35 * a**2, 0, -50 * a**3, 0, 25 * a**4, 0, -2 * a**5 - b]


def shifted10(g, d):
    """The decic with roots alpha + sqrt(d) and alpha - sqrt(d), alpha a root of the quintic g."""
    taylor = []                                            # g(x + y) = sum_k taylor[k](x) y^k
    for k in range(6):
        taylor.append([sp.binomial(i, k) * g[i] for i in range(k, 6)])
    P, Q = [0], [0]
    for k, t in enumerate(taylor):
        if k % 2 == 0:
            P = _padd(P, t, d ** (k // 2))
        else:
            Q = _padd(Q, t, d ** (k // 2))
    return [int(v) for v in norm10(P, Q, d)]


def pair_sums10(g):
    """The decic whose roots are the ten sums of two roots of the monic quintic g: power
    sums of the sums, then Newton's identities."""
    c = g[::-1]                                            # 1, c1, ..., c5
    p = [5]
    for k in range(1, 11):
        total = -k * c[k] if k <= 5 else 0
        for i in range(1, min(k, 6)):
            if k - i >= 1:
                total -= c[i] * p[k - i]
        p.append(total)
    P = [10]
    for k in range(1, 11):
        total = sum(sp.binomial(k, m) * p[m] * p[k - m] for m in range(k + 1))
        P.append((total - 2**k * p[k]) // 2)
    e = [1]
    for k in range(1, 11):
        e.append(sum((1 if i % 2 else -1) * e[k - i] * P[i] for i in range(1, k + 1)) // k)
    return [int(v) if k % 2 == 0 else int(-v) for k, v in enumerate(e)]


def family10(name, *args):
    """Coefficients (highest degree first) of a member of a decic family of static/explore.js."""
    if name == "quad-x5":
        a, b = args
        return [1, 0, 0, 0, 0, a, 0, 0, 0, 0, b]
    if name == "pure10":
        return [1] + [0] * 9 + [-args[0]]
    if name == "demoivre-x2":
        return quintic_in_square(demoivre5(*args))
    if name == "demoivre10":
        return demoivre10(*args)
    if name == "periods10":
        return period_polynomial(args[0], 10)
    if name == "cyclic-x2":
        n, c = args
        return quintic_in_square(lehmer5(n, 0, 1)[0], c)
    if name == "cyclic-quadratic":
        a, b, d = args
        return norm10(*lehmer5(a, b, d), d)
    if name == "dihedral-quadratic":
        a, b, c, d = args                                  # s = a + b sqrt(d), t = c
        return norm10(brumer5(a, c), [0, b, -2 * b, b], d)
    if name == "demoivre-quadratic":
        a, b, c, d = args                                  # x^5 - 5a x^3 + 5a^2 x - (b + c sqrt(d))
        return norm10(demoivre5(a, b), [-c], d)
    if name == "dihedral10":
        s, t, d = args
        return shifted10(brumer5(s, t), d)
    if name == "pairsum10":
        return pair_sums10(demoivre5(*args))
    raise ValueError(name)


# Groups that do not occur among the decics with |a_i| <= 2 and are not covered by a
# family.  The polynomials for 10T18, 10T28, 10T30, 10T31 and 10T35 are number fields
# listed under that group in the LMFDB.  The others were found by sampling structured
# decics: differences and sums of two roots of a quintic (10T2, 10T7), quintics in x^2
# and norms from quintic fields (10T11, 10T16), the ten ways to split the roots of a
# sextic into two triples (10T26, 10T32), and norms of quintics over a quadratic field
# (the rest; for 10T33 a solvable trinomial x^5 + ax + b with a, b in Q(sqrt 2), for
# 10T42 a quintic whose discriminant generates a cyclic quartic field).  Each is
# re-classified when the extras are built, and the tests check them independently.
EXAMPLES10 = {
    "10T2": [[1, 0, 6, 0, 25, 0, 48, 0, 64, 0, 47], [1, 0, -2, 0, -9, 0, 57, 0, -69, 0, 47]],
    "10T7": [[1, -4, 6, -2, -1, -22, 40, -16, 12, -24, 8]],
    "10T11": [[1, 0, 1, 0, 0, 0, 0, 0, -4, 0, 4], [1, 0, 4, 0, -6, 0, 16, 0, -15, 0, 4]],
    "10T12": [[1, 0, -4, 0, 13, 0, -8, 0, -4, 0, -2], [1, -2, 10, -10, 13, -8, 13, -10, 10, -2, 1]],
    "10T16": [[1, 0, -5, 0, 10, 0, -10, 0, 16, 0, 32], [1, 0, 10, 0, 40, 0, 80, 0, 75, 0, 10]],
    "10T18": [[1, -2, 2, 4, 14, -16, -8, -4, 16, -12, 4], [1, -1, -8, 7, 18, -17, -4, 26, 0, -12, -2]],   # 10.2.144649306296576.1, 10.2.9040581643536.1
    "10T20": [[1, 0, -10, 0, 35, -4, -50, 20, 25, -20, -92]],
    "10T26": [[1, -1, 9, -6, -3, -9, -96, -3, -18, -8, -1]],
    "10T28": [[1, -2, -1, 0, 4, -8, -4, 0, 12, 8, 4], [1, -2, 2, -4, 6, -4, -6, -4, 13, -2, 4]],          # 10.2.841813590016.1, 10.2.2073600000000.1
    "10T30": [[1, -3, 1, 5, -3, 2, -1, -5, 2, 1, 1], [1, -2, 9, 0, 0, 0, 0, 0, -7, 14, -7]],              # 10.0.245929148263683.1, 10.2.55267035185152.1
    "10T31": [[1, -2, 3, 0, 12, -24, -12, 0, 36, -8, -20], [1, -1, -6, 12, 0, 0, 72, -72, 36, -36, -72]],  # 10.2.1014454095446016.2, 10.2.5572562780160000.7
    "10T32": [[1, 0, -9, 0, 27, -2, -27, 9, 0, -8, 1]],
    "10T33": [[1, 0, 0, 0, 360, 4288, 0, 0, 169600, 1085440, 4775936]],
    "10T35": [[1, -4, 6, 0, 0, 0, 0, 0, -6, -8, -4], [1, -2, 3, -4, 0, 8, -7, -2, 7, -4, 1]],             # 10.2.338151365148672.3, 10.0.662747776000.1
    "10T41": [[1, 2, 2, -2, 1, -6, 2, 0, 4, 0, 1], [1, 2, 1, 0, 1, -2, 3, 0, -5, 6, -3]],
    "10T42": [[1, 2, 3, 0, 8, -8, -4, 16, -2, -4, 2]],
}


def _family_candidates10():
    for a in range(-9, 10):
        for b in range(-9, 10):
            yield "quadratic in x^5", None, family10("quad-x5", a, b)
    for a in range(-60, 61):
        yield "pure", None, family10("pure10", a)
    for a in (-2, -1, 1, 2):
        for b in range(-12, 13):
            yield "De Moivre quintic in x^2", None, family10("demoivre-x2", a, b)
            yield "De Moivre", None, family10("demoivre10", a, b)
            yield "sums of two roots", None, family10("pairsum10", a, b)
    for n in PERIOD_CONDUCTORS10:
        yield "Gaussian periods", None, family10("periods10", n)
    for n in range(-4, 5):
        for c in range(-4, 5):
            yield "cyclic quintic in x^2", None, family10("cyclic-x2", n, c)
    for d in QUADRATIC_FIELDS:
        for a in range(-2, 3):
            for b in (1, 2):
                yield "cyclic quintic over a quadratic field", None, family10("cyclic-quadratic", a, b, d)
        for a in range(-2, 3):
            for c in range(-2, 3):
                yield "dihedral quintic over a quadratic field", None, family10("dihedral-quadratic", a, 1, c, d)
        for a in (-1, 1, 2):
            for b in range(-3, 4):
                yield "De Moivre quintic over a quadratic field", None, family10("demoivre-quadratic", a, b, 1, d)
        for s in range(-2, 3):
            for t in range(-2, 3):
                yield "dihedral quintic plus a square root", None, family10("dihedral10", s, t, d)
    for key, polys in EXAMPLES10.items():
        for c in polys:
            yield "example", key, list(c)


def _family_record10(item):
    name, expected, c = item
    poly = sp.Poly(c, _x)
    if c[-1] == 0 or not poly.is_irreducible:
        return None
    key, _ = decic.galois_group(c)
    if expected is not None and key != expected:
        raise RuntimeError(f"example {c} has group {key}, expected {expected}")
    if not decic_groups.BY_KEY[key].solvable and name != "example":
        raise RuntimeError(f"family member {c} is not solvable")
    return {"c": c[1:], "g": key, "r": int(poly.count_roots()), "h": max(abs(v) for v in c[1:]), "x": 1, "f": name}


def family_members10(H, stored, procs=None):
    """Decics stored beyond the classified range: members of the generator families
    with larger coefficients, and examples of the groups that are otherwise missing."""
    have = {tuple(r["c"]) for r in stored}
    todo, seen = [], set()
    for name, expected, c in _family_candidates10():
        key = tuple(c[1:])
        if key in have or key in seen or max(abs(v) for v in key) <= H:
            continue
        seen.add(key)
        todo.append((name, expected, c))
    with multiprocessing.Pool(procs or max(1, multiprocessing.cpu_count() - 2)) as pool:
        out = [r for r in pool.map(_family_record10, todo, chunksize=1) if r is not None]
    out.sort(key=lambda r: (r["h"], sum(abs(v) for v in r["c"]), r["c"]))
    return out


def main():
    argv = sys.argv[1:]
    degree = 5
    if "--degree" in argv:
        pos = argv.index("--degree")
        degree = int(argv[pos + 1])
        argv = argv[:pos] + argv[pos + 2:]
    if degree not in (5, 6, 7, 8, 9, 10):
        sys.exit("--degree must be 5, 6, 7, 8, 9 or 10")
    extras_only = "--extras-only" in argv
    args = [v for v in argv if v != "--extras-only"]
    path = Path(__file__).resolve().parent / "data" / {5: "quintics.json", 6: "sextics.json", 7: "septics.json", 8: "octics.json", 9: "nonics.json",
                                                         10: "decics.json"}[degree]
    if extras_only:                                        # recompute only the family members (degrees 7 and 8)
        data = json.loads(path.read_text())
        data["polys"] = [r for r in data["polys"] if not r.get("x")]
        data["polys"] += {7: family_members7, 8: family_members8, 9: family_members9, 10: family_members10}[degree](
            data["height"], data["polys"])
        path.write_text(json.dumps(data, separators=(",", ":")))
        print("stored", len(data["polys"]), "->", path)
        return
    H = int(args[0]) if args else {5: 10, 6: 5, 7: 5, 8: 4, 9: 3, 10: 2}[degree]
    procs = int(args[1]) if len(args) > 1 else max(1, multiprocessing.cpu_count() - 2)
    top = {8: "8T50", 9: "9T34", 10: "10T45"}.get(degree, f"S{degree}")
    worker = {5: work, 6: work6, 7: work7, 8: work8, 9: work9, 10: work10}[degree]
    rng = range(-H, H + 1)
    jobs = [(H, a, b) for a in rng for b in rng]
    if degree in (9, 10):
        jobs = [(H, a, b, c) for a in rng for b in rng for c in rng]
    stats, polys = Counter(), []
    with multiprocessing.Pool(procs) as pool:
        for i, (s, keep) in enumerate(pool.imap_unordered(worker, jobs, chunksize=2 if degree == 5 else 1), 1):
            stats.update(s)
            polys.extend(keep)
            if i % 40 == 0 or (degree >= 9 and i % 10 == 0):
                print(f"{i}/{len(jobs)} blocks, {len(polys)} kept", flush=True)

    # S5 examples: keep every one with five real roots up to a cap, and a small sample of the others
    order = lambda r: (r["h"], sum(abs(v) for v in r["c"]), r["c"])
    polys.sort(key=order)
    out, s5_seen = [], Counter()
    for r in polys:
        if r["g"] == top:
            s5_seen[r["r"]] += 1
            if s5_seen[r["r"]] > (2000 if r["r"] == degree else 150):
                continue
        out.append(r)
    table = [{"h": h, "class": cls, "real": real, "count": n} for (h, cls, real), n in sorted(
        stats.items(), key=lambda kv: (kv[0][0], kv[0][1], kv[0][2] or 0))]
    total = sum(stats.values())
    assert total == (2 * H + 1) ** degree, (total, (2 * H + 1) ** degree)
    if degree == 7:
        out += family_members7(H, out)
    if degree == 8:
        out += family_members8(H, out)
    if degree == 9:
        out += family_members9(H, out)
    if degree == 10:
        out += family_members10(H, out)
    path.write_text(json.dumps({
        "degree": degree, "height": H, "total": total, "generated": datetime.date.today().isoformat(),
        "stats": table, "polys": out}, separators=(",", ":")))
    by_class = Counter()
    for (h, cls, real), n in stats.items():
        by_class[cls] += n
    print("total", total, dict(by_class), "stored", len(out), "->", path)


if __name__ == "__main__":
    main()

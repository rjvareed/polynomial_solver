#!/usr/bin/env python3
"""Decide whether a quintic with rational coefficients is solvable by radicals,
and if it is, produce and simplify a radical expression for its roots.

Method (see README.md for references):

1.  Factor over Q.  A reducible quintic is always solvable (every factor has
    degree <= 4); its factors are solved with the classical formulas.

2.  For an irreducible quintic, rescale to a monic integer model h(y) and form
    the sextic resolvent of the F20-invariant

        theta = sum_i  y_i^2 (y_{i+1} y_{i-1} + y_{i+2} y_{i-2})

    (Dummit 1991).  Its coefficients are rational integers, so they are
    recovered exactly from high-precision roots.  The quintic is solvable iff
    the resolvent has a rational (= integer) root.  A *simple* integer root
    also pins down a pentagonal ordering of the roots on which the Galois group
    acts as a subgroup of F20 = AGL(1,5).  A repeated rational root would be
    inconclusive, so in that case a Tschirnhaus transformation is applied first.

3.  With that ordering, the Lagrange resolvents r_j = sum_i y_i zeta^(i j)
    satisfy r_j^5 = R_j, where R_1..R_4 are the roots of a quartic over Q with
    cyclic Galois group.  R_1+R_4, R_1*R_4 (and the 2,3 analogues) lie in a
    quadratic field Q(sqrt d) and are recovered exactly, giving each R_j as a
    nested square root.  Then

        x_m = -a4/(5 a5) + (1/(5 a5)) * sum_j zeta^(-j m) * R_j^(1/5).

4.  Simplification: rational fifth powers are pulled out of the radicands,
    nested square roots are denested where possible, and when the quintic has
    exactly one real root all four fifth roots are arranged to be real.

The final radical expressions are checked numerically against the roots.
"""
from __future__ import annotations

import argparse
import itertools
import re
import sys
from dataclasses import dataclass, field
from math import gcd, isqrt
from typing import Optional, Sequence

import mpmath as mp
import sympy as sp

__all__ = ["solve_quintic", "report", "prove", "compact_roots", "QuinticResult", "RadicalTerm"]

_x = sp.Symbol("x")
_X = sp.Symbol("X")

# zeta^k for zeta = exp(2 pi i / 5), written in radicals.
_S5 = sp.sqrt(5)
_ZETA_POWERS = [
    sp.Integer(1),
    (-1 + _S5) / 4 + sp.I * sp.sqrt(10 + 2 * _S5) / 4,
    (-1 - _S5) / 4 + sp.I * sp.sqrt(10 - 2 * _S5) / 4,
    (-1 - _S5) / 4 - sp.I * sp.sqrt(10 - 2 * _S5) / 4,
    (-1 + _S5) / 4 - sp.I * sp.sqrt(10 + 2 * _S5) / 4,
]

# One ordering per coset of F20 in S5 (F20 is sharply 2-transitive, so fixing
# the roots in positions 0 and 1 gives a transversal).
_ORDERINGS = [(0, 1) + p for p in itertools.permutations((2, 3, 4))]

# Tschirnhaus transformations tried in turn; the identity practically always works.
_PHIS = [
    ("y", lambda y: y),
    ("y^2 + y", lambda y: y * y + y),
    ("y^2 - y", lambda y: y * y - y),
    ("y^2 + 2y", lambda y: y * y + 2 * y),
    ("y^3 + y", lambda y: y**3 + y),
    ("y^3 + y^2", lambda y: y**3 + y * y),
    ("y^3 - 2y", lambda y: y**3 - 2 * y),
]


class PrecisionError(Exception):
    """Working precision was too low to certify an integer; retry with more."""


# --------------------------------------------------------------------------
# Result containers
# --------------------------------------------------------------------------
@dataclass
class RadicalTerm:
    """One summand  zeta^k * coeff * radicand^(1/5)  of the root formula."""

    j: int                 # index of the Lagrange resolvent (1..4)
    coeff: sp.Rational     # rational prefactor, sign included
    radicand: sp.Expr      # positive real, or complex (principal fifth root)
    k: int                 # exponent of zeta attached to this term for the root x_0

    @property
    def expr(self) -> sp.Expr:
        return self.coeff * sp.root(self.radicand, 5)


@dataclass
class QuinticResult:
    coeffs: list                         # rational coefficients a5..a0
    poly: sp.Poly
    irreducible: bool
    solvable: bool
    galois_group: Optional[str] = None   # for irreducible quintics
    factors: list = field(default_factory=list)       # [(Poly, multiplicity)]
    roots: Optional[list] = None         # exact radical expressions (solvable only)
    numeric_roots: list = field(default_factory=list)
    # irreducible solvable case: x_m = constant + sum_j zeta^(k_j - j m) * term_j
    constant: Optional[sp.Rational] = None
    terms: list = field(default_factory=list)
    real_root_count: Optional[int] = None
    resolvent: Optional[sp.Poly] = None          # sextic resolvent of the monic integer model
    resolvent_root: Optional[int] = None
    resolvent_transform: str = "y"
    scale: Optional[int] = None                  # model roots are y = scale * x
    discriminant: Optional[sp.Integer] = None
    # square-discriminant case: (A - B)^2 for A = sum y_i^2 y_{i+1}, B = sum y_i^2 y_{i-1}
    delta_square: Optional[int] = None
    delta_transform: str = "y"
    max_error: Optional[sp.Float] = None         # max |radical - numeric root|
    precision: Optional[int] = None
    notes: list = field(default_factory=list)


# --------------------------------------------------------------------------
# Small exact helpers
# --------------------------------------------------------------------------
def _to_rational(c) -> sp.Rational:
    if isinstance(c, str):
        c = c.strip()
    try:
        r = sp.Rational(c) if isinstance(c, str) else sp.nsimplify(c, rational=True)
    except (TypeError, ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"cannot read coefficient {c!r} as a rational number") from exc
    if not isinstance(r, sp.Rational):
        raise ValueError(f"coefficient {c!r} is not a rational number")
    return r


def _is_square(n: int) -> bool:
    return n >= 0 and isqrt(n) ** 2 == n


def _split_square(n: int):
    """n >= 0  ->  (a, d) with n == a^2 d; d is squarefree up to what trial
    division to 10^6 (plus a perfect-square test on the cofactor) can see."""
    if n == 0:
        return 0, 1
    if _is_square(n):
        return isqrt(n), 1
    a, d = 1, 1
    for p, e in sp.factorint(n, limit=10**6).items():
        p = int(p)
        if not sp.isprime(p) and _is_square(p):
            p, e = isqrt(p), 2 * e
        a *= p ** (e // 2)
        d *= p ** (e % 2)
    return a, d


def _valuation(q: sp.Rational, p: int) -> int:
    n, dn, v = abs(int(q.p)), int(q.q), 0
    while n % p == 0:
        n //= p
        v += 1
    while dn % p == 0:
        dn //= p
        v -= 1
    return v


def _fifth_power_content(U, V, A, B) -> sp.Rational:
    """Largest rational lam (up to unfactored large primes) such that
    U/lam^5, V/lam^5, A/lam^10, B/lam^10 are all integers, where the number
    in question is  U + V sqrt(d) +- sqrt(A + B sqrt(d))."""
    items = [(q, 5) for q in (U, V) if q != 0] + [(q, 10) for q in (A, B) if q != 0]
    if not items:
        return sp.Integer(1)
    primes, g = set(), 0
    for q, _ in items:
        g = gcd(g, abs(int(q.p)))
        primes |= {int(p) for p in sp.factorint(int(q.q))}
    primes |= {int(p) for p in sp.factorint(g, limit=10**6) if sp.isprime(p)}
    lam = sp.Integer(1)
    for p in primes:
        lam *= sp.Rational(p) ** min(_valuation(q, p) // w for q, w in items)
    return lam


def _mpq(q) -> mp.mpf:
    q = sp.Rational(q)
    return mp.mpf(int(q.p)) / int(q.q)


def _round_int(z, tol) -> int:
    n = int(mp.nint(mp.re(z)))
    if abs(z - n) > tol:
        raise PrecisionError
    return n


def _polyroots(h: Sequence[int]):
    dps = mp.mp.dps
    for steps, extra in ((200, 2 * dps), (1000, 6 * dps), (5000, 20 * dps)):
        try:
            return mp.polyroots([mp.mpf(c) for c in h], maxsteps=steps, extraprec=extra)
        except mp.libmp.NoConvergence:
            continue
    raise PrecisionError


def _theta(t, o):
    return sum(
        t[o[i]] ** 2
        * (t[o[(i + 1) % 5]] * t[o[(i - 1) % 5]] + t[o[(i + 2) % 5]] * t[o[(i - 2) % 5]])
        for i in range(5)
    )


def _sextic_resolvent(t, tol):
    """Integer resolvent prod (X - theta_k) and the six theta values."""
    thetas = [_theta(t, o) for o in _ORDERINGS]
    c = [mp.mpf(1)]
    for th in thetas:
        c = [(c[i] if i < len(c) else 0) - (th * c[i - 1] if i > 0 else 0) for i in range(len(c) + 1)]
    return sp.Poly([_round_int(v, tol) for v in c], _X), thetas


# --------------------------------------------------------------------------
# Irreducible quintics
# --------------------------------------------------------------------------
def _find_f20_ordering(y, tol):
    """Return (ordering | None, resolvent for phi = id, integer root | None, phi name)."""
    first = None
    for name, phi in _PHIS:
        G, thetas = _sextic_resolvent([phi(v) for v in y], tol)
        if first is None:
            first = G
        hits = []
        for idx, th in enumerate(thetas):
            n = int(mp.nint(mp.re(th)))
            if abs(th - n) < tol and G.eval(n) == 0:
                hits.append((idx, n))
        if not hits:
            # A subgroup of (a conjugate of) F20 always fixes one theta, so no
            # rational root means the group is A5 or S5 -- for any phi.
            return None, first, None, name
        dG = G.diff()
        simple = [(idx, n) for idx, n in hits if dG.eval(n) != 0]
        if simple:
            idx, n = simple[0]
            return _ORDERINGS[idx], (first if name == "y" else G), n, name
    raise RuntimeError("every Tschirnhaus transformation gave a repeated resolvent root")


def _c5_or_d5(yo, tol):
    """Group is inside D5 for the cyclic ordering yo; decide between C5 and D5.
    Returns (name, delta^2, transformation name) where delta = A - B below."""
    for name, phi in _PHIS:
        t = [phi(v) for v in yo]
        A = sum(t[i] ** 2 * t[(i + 1) % 5] for i in range(5))
        B = sum(t[i] ** 2 * t[(i - 1) % 5] for i in range(5))
        S, P = _round_int(A + B, tol), _round_int(A * B, tol)
        delta = S * S - 4 * P          # (A - B)^2: a rational square iff the reflection is absent
        if delta != 0:
            return ("C5" if _is_square(delta) else "D5"), delta, name
    raise RuntimeError("could not separate C5 from D5")


def _closest_sign(target, base, delta):
    """+1 or -1, whichever of base + delta / base - delta is closer to target."""
    return 1 if abs(target - (base + delta)) <= abs(target - (base - delta)) else -1


def _radical_terms(r, lead, tol):
    """Exact fifth-root terms from numeric Lagrange resolvents r[1..4]."""
    zeta = mp.expjpi(mp.mpf(2) / 5)
    R = {j: r[j] ** 5 for j in range(1, 5)}
    s1, s2 = R[1] + R[4], R[2] + R[3]
    p1, p2 = R[1] * R[4], R[2] * R[3]
    T, N = _round_int(s1 + s2, tol), _round_int(s1 * s2, tol)
    P, Pi = _round_int(p1 + p2, tol), _round_int(p1 * p2, tol)
    disc_s, disc_p = T * T - 4 * N, P * P - 4 * Pi
    if disc_s < 0 or disc_p < 0:
        raise RuntimeError("unexpected complex quadratic subfield")
    a_s, d_s = _split_square(disc_s)
    a_p, d_p = _split_square(disc_p)

    # s1 = us + vs sqrt(d),  p1 = up + vp sqrt(d)
    half = sp.Rational(1, 2)
    if d_s == 1 and d_p == 1:
        d = 1
        us = (T + _closest_sign(s1, mp.mpf(T) / 2, mp.mpf(a_s) / 2) * a_s) * half
        up = (P + _closest_sign(p1, mp.mpf(P) / 2, mp.mpf(a_p) / 2) * a_p) * half
        vs = vp = sp.Integer(0)
    elif d_s != 1:
        d = d_s
        rt = mp.sqrt(d)
        us, vs = T * half, _closest_sign(s1, mp.mpf(T) / 2, a_s * rt / 2) * a_s * half
        if d_p == 1:
            up, vp = (P + _closest_sign(p1, mp.mpf(P) / 2, mp.mpf(a_p) / 2) * a_p) * half, sp.Integer(0)
        else:
            ratio = sp.Rational(disc_p, disc_s)
            if not (_is_square(int(ratio.p)) and _is_square(int(ratio.q))):
                raise RuntimeError("resolvent quantities do not share a quadratic field")
            rho = sp.Rational(isqrt(int(ratio.p)), isqrt(int(ratio.q)))
            vp_abs = rho * a_s * half
            up, vp = P * half, _closest_sign(p1, mp.mpf(P) / 2, _mpq(vp_abs) * rt) * vp_abs
    else:
        d = d_p
        rt = mp.sqrt(d)
        us, vs = (T + _closest_sign(s1, mp.mpf(T) / 2, mp.mpf(a_s) / 2) * a_s) * half, sp.Integer(0)
        up, vp = P * half, _closest_sign(p1, mp.mpf(P) / 2, a_p * rt / 2) * a_p * half

    sqrt_d_sym = sp.sqrt(d)
    sqrt_d_num = mp.sqrt(d)
    pairs = {1: (us, vs, up, vp), 2: (T - us, -vs, P - up, -vp)}

    terms = []
    for j0, (su, sv, pu, pv) in pairs.items():
        s_num = _mpq(su) + _mpq(sv) * sqrt_d_num
        p_num = _mpq(pu) + _mpq(pv) * sqrt_d_num
        scale_chk = 1 + abs(s_num) + abs(p_num)
        if abs(s_num - (R[j0] + R[5 - j0])) > tol * scale_chk or abs(p_num - R[j0] * R[5 - j0]) > tol * scale_chk:
            raise PrecisionError
        # R_j, R_{5-j} = s/2 +- sqrt(D)/2,  D = s^2 - 4p = Du + Dv sqrt(d)
        Du, Dv = su * su + d * sv * sv - 4 * pu, 2 * su * sv - 4 * pv
        U, V, A, B = su / 2, sv / 2, Du / 4, Dv / 4
        if pu == 0 and pv == 0:
            # one of the two is exactly 0, the other is s
            big = j0 if abs(R[j0]) >= abs(R[5 - j0]) else 5 - j0
            specs = [] if (su == 0 and sv == 0) else [(big, su, sv, sp.Integer(0), sp.Integer(0), 0)]
        else:
            if B == 0 and A >= 0 and _is_square(int(A.p)) and _is_square(int(A.q)):
                # sqrt(D)/2 is rational: fold it into U
                w = sp.Rational(isqrt(int(A.p)), isqrt(int(A.q)))
                eps = _closest_sign(R[j0], s_num / 2, _mpq(w))
                specs = [(j0, U + eps * w, V, sp.Integer(0), sp.Integer(0), 0),
                         (5 - j0, U - eps * w, V, sp.Integer(0), sp.Integer(0), 0)]
            else:
                w_num = mp.sqrt(_mpq(A) + _mpq(B) * sqrt_d_num)   # principal; A + B sqrt(d) is real
                eps = _closest_sign(R[j0], s_num / 2, w_num)
                specs = [(j0, U, V, A, B, eps), (5 - j0, U, V, A, B, -eps)]

        for j, U_, V_, A_, B_, eps in specs:
            lam = _fifth_power_content(U_, V_, A_, B_)
            Ui, Vi, Ai, Bi = U_ / lam**5, V_ / lam**5, A_ / lam**10, B_ / lam**10
            inner_num = _mpq(Ai) + _mpq(Bi) * sqrt_d_num
            # sqrt(Ai + Bi sqrt d) = sq * sqrt((Ai + Bi sqrt d) / sq^2)
            sq = _split_square(gcd(abs(int(Ai)), abs(int(Bi))))[0] if eps else 1
            if eps == 0:
                W_sym, W_num = sp.Integer(0), mp.mpf(0)
            elif inner_num >= 0:
                W_sym = sq * sp.sqrtdenest(sp.sqrt(Ai / sq**2 + Bi / sq**2 * sqrt_d_sym))
                W_num = mp.sqrt(inner_num)
            else:
                W_sym = sp.I * sq * sp.sqrtdenest(sp.sqrt(-Ai / sq**2 - Bi / sq**2 * sqrt_d_sym))
                W_num = mp.mpc(0, mp.sqrt(-inner_num))
            E_sym = Ui + Vi * sqrt_d_sym + eps * W_sym
            E_num = _mpq(Ui) + _mpq(Vi) * sqrt_d_num + eps * W_num
            if abs(E_num * _mpq(lam) ** 5 - R[j]) > tol * (1 + abs(R[j])):
                raise PrecisionError
            sign = 1
            if mp.im(E_num) == 0 and mp.re(E_num) < 0:
                sign, E_sym, E_num = -1, -E_sym, -E_num
            E_sym = sp.expand(E_sym)
            base = sign * _mpq(lam) * mp.root(E_num, 5)
            ratio = r[j] / base
            k = int(mp.nint(mp.arg(ratio) * 5 / (2 * mp.pi))) % 5
            if abs(ratio - zeta**k) > mp.mpf(10) ** (-mp.mp.dps // 4):
                raise PrecisionError
            terms.append(RadicalTerm(j=j, coeff=sign * lam / (5 * lead), radicand=E_sym, k=k))
    terms.sort(key=lambda t: t.j)
    return terms


def _analyze_irreducible(res: QuinticResult, a: Sequence[int]) -> None:
    dps = mp.mp.dps
    tol = mp.mpf(10) ** (-(dps // 3))
    lead = a[0]
    h = [1, a[1], a[2] * lead, a[3] * lead**2, a[4] * lead**3, a[5] * lead**4]
    y = _polyroots(h)
    res.scale = lead
    res.precision = dps
    res.discriminant = sp.discriminant(res.poly)
    disc_h = int(sp.discriminant(sp.Poly(h, _x)))

    ordering, G, n, phi_name = _find_f20_ordering(y, tol)
    res.resolvent, res.resolvent_root, res.resolvent_transform = G, n, phi_name
    real = [i for i in range(5) if abs(mp.im(y[i])) < tol]
    res.real_root_count = len(real)

    if ordering is None:
        res.solvable = False
        res.galois_group = "A5" if _is_square(disc_h) else "S5"
        res.numeric_roots = [v / lead for v in y]
        return

    if len(real) == 1:
        # put the real root first: then every Lagrange resolvent r_j is real
        pos = ordering.index(real[0])
        ordering = ordering[pos:] + ordering[:pos]
    elif len(real) != 5:
        raise RuntimeError("a solvable irreducible quintic has 1 or 5 real roots")
    yo = [y[i] for i in ordering]

    res.solvable = True
    if _is_square(disc_h):
        res.galois_group, res.delta_square, res.delta_transform = _c5_or_d5(yo, tol)
    else:
        res.galois_group = "F20"

    zeta = mp.expjpi(mp.mpf(2) / 5)
    r = {j: sum(yo[i] * zeta ** ((i * j) % 5) for i in range(5)) for j in range(1, 5)}
    res.terms = _radical_terms(r, lead, tol)
    res.constant = sp.Rational(-a[1], 5 * lead)
    res.numeric_roots = [v / lead for v in yo]

    res.roots = []
    for m in range(5):
        e = res.constant
        for t in res.terms:
            e += _ZETA_POWERS[(t.k - t.j * m) % 5] * t.expr
        res.roots.append(e)

    # numerical confirmation of the closed forms
    digits = min(dps, 60)
    worst = mp.mpf(0)
    for e, v in zip(res.roots, res.numeric_roots):
        ev = sp.N(e, digits + 10)
        worst = max(worst, abs(mp.mpc(str(sp.re(ev)), str(sp.im(ev))) - v))
    if worst > mp.mpf(10) ** (-(digits - 15)):
        raise PrecisionError
    res.max_error = sp.Float(str(worst), 5)


# --------------------------------------------------------------------------
# Reducible quintics
# --------------------------------------------------------------------------
def _tidy(expr: sp.Expr) -> sp.Expr:
    """Cheap exact rewrites (denesting, rationalising) for small expressions;
    a rewrite is kept only if it is shorter and numerically identical."""
    if sp.count_ops(expr) > 60:
        return expr
    best = expr
    for f in (sp.sqrtdenest, sp.radsimp):
        cand = f(expr)
        if cand.has(sp.nan, sp.zoo) or abs(sp.N(cand - expr, 40)) > 1e-30:
            continue
        if sp.count_ops(cand) < sp.count_ops(best):
            best = cand
    return best


_OMEGA = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2


def _real_sign(expr) -> int:
    """Sign of a real-valued constant expression (evaluated numerically)."""
    v = sp.re(sp.N(expr, 60))
    return 0 if abs(v) < sp.Float("1e-45") else (1 if v > 0 else -1)


def _sqrt_real(expr) -> sp.Expr:
    """sqrt of a real-valued expression with the branch made explicit, so that
    numerical noise in an (exactly zero) imaginary part cannot flip it."""
    sgn = _real_sign(expr)
    if sgn == 0:
        return sp.Integer(0)
    return sp.sqrt(expr) if sgn > 0 else sp.I * sp.sqrt(-expr)


def _cbrt_real(expr) -> sp.Expr:
    sgn = _real_sign(expr)
    if sgn == 0:
        return sp.Integer(0)
    return sp.cbrt(expr) if sgn > 0 else -sp.cbrt(-expr)


def _cubic_roots(a, b, c, d):
    """Cardano for a squarefree cubic over Q.  One real root: real cube roots.
    Three real roots (casus irreducibilis): conjugate principal cube roots."""
    P = (3 * a * c - b * b) / (3 * a * a)
    Q = (2 * b**3 - 9 * a * b * c + 27 * a * a * d) / (27 * a**3)
    D = Q * Q / 4 + P**3 / 27
    shift = -b / (3 * a)
    if D > 0:
        u, v = _cbrt_real(-Q / 2 + sp.sqrt(D)), _cbrt_real(-Q / 2 - sp.sqrt(D))
    elif D < 0:
        u, v = sp.cbrt(-Q / 2 + sp.I * sp.sqrt(-D)), sp.cbrt(-Q / 2 - sp.I * sp.sqrt(-D))
    else:
        raise ValueError("cubic has a repeated root")
    wb = sp.conjugate(_OMEGA)
    return [shift + u + v, shift + _OMEGA * u + wb * v, shift + wb * u + _OMEGA * v]


def _quartic_roots(a, b, c, d, e):
    """Ferrari for an irreducible quartic over Q, using a positive real root m
    of the resolvent cubic so that every square root has an explicit branch."""
    b, c, d, e = b / a, c / a, d / a, e / a
    p = c - 3 * b * b / 8
    q = d - b * c / 2 + b**3 / 8
    r = e - b * d / 4 + b * b * c / 16 - 3 * b**4 / 256
    shift = -b / 4
    if q == 0:
        # biquadratic in y = x - shift:  y^2 = (-p +- sqrt(p^2 - 4r)) / 2
        disc = p * p - 4 * r
        out = []
        for sg in (1, -1):
            z = (-p + sg * sp.sqrt(disc)) / 2
            y = sp.sqrtdenest(_sqrt_real(z) if disc >= 0 else sp.sqrt(z))
            out += [shift + y, shift - y]
        return out
    # resolvent cubic  m^3 + p m^2 + (p^2/4 - r) m - q^2/8 = 0  has a positive real root
    cubic = sp.Poly([1, p, p * p / 4 - r, -q * q / 8], _x, domain="QQ")
    rational = [m for m in sp.roots(cubic, filter="Q") if m > 0]
    if rational:
        m = min(rational, key=lambda t: (sp.count_ops(sp.sqrt(2 * t)), t))
    else:
        cands = _cubic_roots(*cubic.all_coeffs()) if cubic.is_irreducible else sp.roots(cubic, multiple=True)
        m = next(t for t in cands if abs(sp.im(sp.N(t, 60))) < sp.Float("1e-45") and _real_sign(t) > 0)
    S = sp.sqrt(2 * m)
    out = []
    for eps in (1, -1):
        w = _sqrt_real(-2 * p - 2 * m - eps * 2 * q / S)
        if rational:
            w = sp.sqrtdenest(w)
        out += [shift + (eps * S + w) / 2, shift + (eps * S - w) / 2]
    return out


def _analyze_reducible(res: QuinticResult) -> None:
    res.solvable = True
    res.roots = []
    worst = sp.Float(0)
    for fac, mult in res.factors:
        cs = fac.all_coeffs()
        if fac.degree() == 3:
            rs = _cubic_roots(*cs)
        elif fac.degree() == 4:
            rs = _quartic_roots(*cs)
        else:
            rs = sp.roots(fac, multiple=True)
        rs = [_tidy(r) for r in rs]
        # confirm: the expressions match the numerical roots of the factor one-to-one
        numeric = list(fac.nroots(n=50, maxsteps=500))
        if len(rs) != fac.degree():
            raise RuntimeError(f"failed to solve factor {fac.as_expr()}")
        for r in rs:
            v = sp.N(r, 50)
            best = min(numeric, key=lambda t: abs(t - v))
            worst = max(worst, abs(best - v))
            numeric.remove(best)
        if worst > sp.Float("1e-35"):
            raise RuntimeError(f"radical expressions for {fac.as_expr()} failed the numerical check")
        res.roots.extend(rs * mult)
    res.max_error = sp.Float(worst, 5)
    res.numeric_roots = [sp.N(r, 30) for r in res.roots]
    res.numeric_roots = [sp.re(v) if abs(sp.im(v)) < sp.Float("1e-25") else v for v in res.numeric_roots]
    res.real_root_count = sum(1 for v in res.numeric_roots if sp.im(v) == 0)
    degs = " * ".join(str(f.degree()) + (f"^{m}" if m > 1 else "") for f, m in res.factors)
    res.notes.append(f"Reducible over Q (factor degrees {degs}); every factor has degree <= 4, "
                     "so the classical formulas apply.")


# --------------------------------------------------------------------------
# Public entry point
# --------------------------------------------------------------------------
def solve_quintic(coeffs: Sequence, max_precision: int = 20000) -> QuinticResult:
    """Analyse  a5 x^5 + a4 x^4 + a3 x^3 + a2 x^2 + a1 x + a0  (rational coefficients).

    ``coeffs`` lists a5..a0 as ints, Fractions, or strings like "3/4" or "0.25".
    """
    if len(coeffs) != 6:
        raise ValueError("expected six coefficients a5 a4 a3 a2 a1 a0")
    q = [_to_rational(c) for c in coeffs]
    if q[0] == 0:
        raise ValueError("leading coefficient a5 is zero: not a quintic")
    poly = sp.Poly(q, _x, domain="QQ")
    _, factors = poly.factor_list()
    irreducible = len(factors) == 1 and factors[0][1] == 1
    res = QuinticResult(coeffs=q, poly=poly, irreducible=irreducible, solvable=False, factors=factors)

    if not irreducible:
        _analyze_reducible(res)
        return res

    den = sp.ilcm(*[c.q for c in q])
    a = [int(c * den) for c in q]
    g = gcd(*a)
    a = [v // g for v in a]
    if a[0] < 0:
        a = [-v for v in a]
    lead = a[0]
    h_max = max(abs(a[1]), abs(a[2] * lead), abs(a[3] * lead**2), abs(a[4] * lead**3), abs(a[5] * lead**4))
    dps = 80 + int(32 * mp.log10(h_max + 2))
    while True:
        try:
            with mp.workdps(dps):
                fresh = QuinticResult(coeffs=q, poly=poly, irreducible=True, solvable=False, factors=factors)
                _analyze_irreducible(fresh, a)
                # values leave the high-precision context as sympy numbers
                fresh.numeric_roots = [
                    sp.Float(str(mp.re(v)), 30) + sp.I * sp.Float(str(mp.im(v)), 30)
                    if abs(mp.im(v)) > mp.mpf(10) ** (-(dps // 3)) else sp.Float(str(mp.re(v)), 30)
                    for v in fresh.numeric_roots
                ]
            break
        except PrecisionError:
            dps *= 2
            if dps > max_precision:
                raise RuntimeError("could not certify the computation; raise max_precision") from None
    res = fresh
    if res.solvable:
        if res.real_root_count == 5:
            res.notes.append("All five roots are real (casus irreducibilis): any radical expression "
                             "must pass through non-real numbers, so the fifth roots below are "
                             "principal complex roots.")
        else:
            res.notes.append("Exactly one real root: x0 below is written with real radicals only.")
    return res


def prove(res: QuinticResult, timeout: int = 120) -> Optional[bool]:
    """Exact check that the radical expression for x0 is a root: compute its
    minimal polynomial symbolically and compare with f.  Returns True/False,
    or None if SymPy did not finish within ``timeout`` seconds (the algebra on
    nested fifth roots can be slow; the numerical check is unaffected)."""
    import signal

    if not (res.irreducible and res.solvable):
        return None

    def _alarm(*_):
        raise TimeoutError

    old_handler = signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(max(1, int(timeout)))
    try:
        mpoly = sp.Poly(sp.minimal_polynomial(res.roots[0], _x), _x, domain="QQ")
        return mpoly == res.poly.monic()
    except TimeoutError:
        return None
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old_handler)


# --------------------------------------------------------------------------
# Command line
# --------------------------------------------------------------------------
_GROUP_INFO = {
    "C5": "C5, cyclic of order 5",
    "D5": "D5, dihedral of order 10",
    "F20": "F20 = AGL(1,5), Frobenius group of order 20",
    "A5": "A5, alternating group of order 60 (simple, not solvable)",
    "S5": "S5, symmetric group of order 120 (not solvable)",
}


def _fmt(expr, style: str) -> str:
    if style == "latex":
        return sp.latex(expr)
    if style == "plain":
        return sp.sstr(expr)
    return sp.pretty(expr, use_unicode=True, wrap_line=False)


def _show(label: str, expr, style: str) -> str:
    """'label = expr', with the label placed on the baseline of 2-D output."""
    if style != "pretty":
        return f"{label} = {_fmt(expr, style)}"
    from sympy.printing.pretty.pretty import PrettyPrinter
    form = PrettyPrinter({"use_unicode": True, "wrap_line": False})._print(expr)
    lines = form.render(wrap_line=False).split("\n")
    pad = " " * (len(label) + 3)
    return "\n".join((f"{label} = " if i == form.baseline else pad) + ln for i, ln in enumerate(lines))


_SUP = {1: "", 2: "\u00b2", 3: "\u00b3", 4: "\u2074"}
_SUB = {1: "\u2081", 2: "\u2082", 3: "\u2083", 4: "\u2084"}


def _rho_name(j: int, style: str) -> str:
    return {"pretty": "\u03c1" + _SUB[j], "plain": f"rho{j}", "latex": f"\\rho_{{{j}}}"}[style]


def _symbolic_root(res: QuinticResult, m: int, style: str) -> str:
    """x_m as a combination of the fifth roots rho_j and powers of zeta."""
    parts = []
    for t in res.terms:
        e = (t.k - t.j * m) % 5
        rho = _rho_name(t.j, style)
        if e == 0:
            parts.append(rho)
        elif style == "pretty":
            parts.append("\u03b6" + _SUP[e] + rho)
        elif style == "plain":
            parts.append(("zeta*" if e == 1 else f"zeta^{e}*") + rho)
        else:
            parts.append(("\\zeta " if e == 1 else f"\\zeta^{{{e}}} ") + rho)
    body = " + ".join(parts) if parts else "0"
    if res.constant != 0:
        c = sp.latex(res.constant) if style == "latex" else str(res.constant)
        body = f"{c} + {body}"
    return f"x{m} = {body}"


def _fmt_num(v, digits: int) -> str:
    v = sp.N(v, digits)
    re, im = sp.re(v), sp.im(v)
    if im == 0:
        return f"{sp.N(re, digits)}"
    return f"{sp.N(re, digits)} {'+' if im > 0 else '-'} {sp.N(abs(im), digits)} i"


def report(res: QuinticResult, style: str = "pretty", digits: int = 20, verbose: bool = False,
           expand_all: bool = False) -> str:
    out = []
    estyle = "latex" if style == "latex" else "plain"
    out.append(f"f(x) = {_fmt(res.poly.as_expr(), estyle)}")
    out.append("")
    if not res.irreducible:
        lc = res.poly.LC() / sp.Mul(*[f.LC() ** m for f, m in res.factors])
        pieces = [] if lc == 1 else [_fmt(lc, estyle)]
        for f, m in res.factors:
            body = _fmt(f.as_expr(), estyle)
            if f.as_expr().is_Add:
                body = f"({body})"
            pieces.append(body if m == 1 else (f"{body}^{{{m}}}" if style == "latex" else f"{body}^{m}"))
        out.append("Factorisation over Q: " + (" " if style == "latex" else " * ").join(pieces))
    else:
        out.append("Irreducible over Q.")
        out.append(f"Galois group: {_GROUP_INFO[res.galois_group]}")
    out.append("")
    out.append("SOLVABLE BY RADICALS: " + ("YES" if res.solvable else "NO"))
    for n in res.notes:
        out.append("  " + n)

    if verbose and res.irreducible:
        out.append("")
        out.append(f"  discriminant of f: {res.discriminant}")
        out.append(f"  monic integer model: h(y) with y = {res.scale} x")
        out.append(f"  sextic resolvent of h: {sp.sstr(res.resolvent.as_expr())}")
        if res.resolvent_root is None:
            out.append("  it has no rational root, so the Galois group is not contained in F20")
        else:
            extra = "" if res.resolvent_transform == "y" else f" (after Tschirnhaus transformation {res.resolvent_transform})"
            out.append(f"  rational root of the resolvent{extra}: {res.resolvent_root}")
        out.append(f"  working precision: {res.precision} digits")

    if not res.solvable:
        out.append("")
        out.append("No expression in radicals exists for the roots. Numerical values:")
        for i, v in enumerate(res.numeric_roots):
            out.append(f"  x{i} ~ {_fmt_num(v, digits)}")
        return "\n".join(out)

    out.append("")
    if res.irreducible:
        zname = {"pretty": "\u03b6", "plain": "zeta", "latex": "\\zeta"}[style]
        out.append(f"Roots, with {zname} = exp(2 pi i/5) = (sqrt(5) - 1)/4 + i sqrt(10 + 2 sqrt(5))/4:")
        out.append("")
        for m in range(5):
            out.append("  " + _symbolic_root(res, m, style))
        out.append("")
        out.append("where")
        out.append("")
        for t in res.terms:
            out.append(_indent(_show(_rho_name(t.j, style), t.expr, style), 2))
            out.append("")
        if all(t.k == 0 for t in res.terms):
            closed = _indent(_show("x0", res.constant + sum(t.expr for t in res.terms), style), 2)
            if style != "pretty" or max(map(len, closed.split("\n"))) <= 100:
                out.append("Real root in closed form:")
                out.append("")
                out.append(closed)
                out.append("")
        if expand_all:
            out.append(f"All roots with {zname} written out:")
            out.append("")
            for m, e in enumerate(res.roots):
                out.append(_indent(_show(f"x{m}", e, style), 2))
                out.append("")
    else:
        out.append("Roots:")
        out.append("")
        shown, defs = compact_roots(res.roots)
        for m, e in enumerate(shown):
            out.append(_indent(_show(f"x{m}", e, style), 2))
            out.append("")
        if defs:
            out.append("where")
            out.append("")
            for sym, e in defs:
                out.append(_indent(_show(str(sym), e, style), 2))
                out.append("")
    out.append("Numerical values:")
    for i, v in enumerate(res.numeric_roots):
        out.append(f"  x{i} ~ {_fmt_num(v, digits)}")
    if res.max_error is not None:
        out.append("")
        places = 45 if res.max_error < sp.Float("1e-45") else int(-sp.log(res.max_error, 10))
        out.append(f"Check: the radical expressions agree with the numerical roots to {places} decimal places.")
    return "\n".join(out)


def compact_roots(roots):
    """(roots, definitions): long Cardano/Ferrari output is rewritten with its
    shared sub-expressions named t0, t1, ...; short output is returned as is."""
    if max(sp.count_ops(e) for e in roots) <= 40:
        return list(roots), []
    defs, shown = sp.cse(list(roots), symbols=sp.numbered_symbols("t"), order="none")
    return shown, list(defs)


def _indent(s: str, n: int) -> str:
    return "\n".join(" " * n + ln for ln in s.split("\n"))


_NUMBER = re.compile(r"^[+-]?(\d+(\.\d*)?|\.\d+)([eE][+-]?\d+)?(/\d+)?$")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Decide whether a5 x^5 + a4 x^4 + a3 x^3 + a2 x^2 + a1 x + a0 is solvable by "
                    "radicals and, if so, print simplified radical expressions for its roots.")
    ap.add_argument("coeffs", nargs=6, metavar="A", help="a5 a4 a3 a2 a1 a0 (integers, fractions like 3/4, or decimals)")
    ap.add_argument("--format", choices=("pretty", "plain", "latex"), default="pretty", help="how to print expressions")
    ap.add_argument("--digits", type=int, default=20, help="digits for numerical values (default 20)")
    ap.add_argument("--all-roots", action="store_true", help="also print every root with zeta written in radicals")
    ap.add_argument("-v", "--verbose", action="store_true", help="show the resolvent and other intermediate data")
    ap.add_argument("--cross-check", action="store_true", help="compare the Galois group with sympy.galois_group")
    argv = list(sys.argv[1:] if argv is None else argv)
    # "-1/3" and "-0.5" look like options to argparse; pass numbers through after "--"
    nums = [t for t in argv if _NUMBER.match(t)]
    ap.add_argument("--prove", action="store_true",
                    help="additionally prove the result exactly via a symbolic minimal polynomial (can be slow)")
    ap.add_argument("--prove-timeout", type=int, default=120, metavar="SEC", help="time limit for --prove (default 120)")
    args = ap.parse_args([t for t in argv if not _NUMBER.match(t)] + ["--"] + nums)
    try:
        res = solve_quintic(args.coeffs)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(report(res, style=args.format, digits=args.digits, verbose=args.verbose, expand_all=args.all_roots))
    if args.prove and res.irreducible and res.solvable:
        verdict = prove(res, args.prove_timeout)
        print("\nExact proof (minimal polynomial of x0 equals f/a5): "
              + {True: "verified", False: "FAILED", None: f"not finished within {args.prove_timeout}s"}[verdict])
        if verdict is False:
            return 1
    if args.cross_check and res.irreducible:
        from sympy.polys.numberfields.galoisgroups import galois_group
        name, _ = galois_group(res.poly, by_name=True)
        ok = {"M20": "F20"}.get(name.name, name.name) == res.galois_group   # sympy calls F20 "M20"
        print(f"\nCross-check with sympy.galois_group: {name.name}  ->  {'agrees' if ok else 'DISAGREES'}")
        if not ok:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

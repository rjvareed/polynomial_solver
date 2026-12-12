"""Solvability by radicals for polynomials of degree 11 and more, when a general argument settles it.

Degrees 1 to 10 have complete solvers in this project.  Above that there is no table of
groups to descend through, so this module gives one of three verdicts for each irreducible
factor: solvable, not solvable, or undecided.  Every verdict other than "undecided" is a
proof, built from the following tools.

Shapes that are solvable by construction
    * a x^n + b and, more generally, De Moivre (Dickson) polynomials D_n(x + s, alpha) = t,
      whose roots are u + alpha/u with u^n a root of a quadratic;
    * cyclotomic polynomials and the minimal polynomials of 2 cos(2 pi/m);
    * compositions f = g(h_1(h_2(...))) in which g is solvable and every inner layer has degree
      at most 4 or is itself of De Moivre type;
    * f(x) = x^m g(x + c/x): solvable exactly when g is.

Proofs that there is no formula
    * factor degrees modulo primes are cycle types of elements of the Galois group.  They can
      prove that the group is primitive, and (Jordan, 1873) that it contains A_n;
    * a primitive solvable group has prime-power degree p^k and consists of affine maps of
      F_p^k (Galois), so each power of each element fixes 0 or a power of p points;
    * a composition or reciprocal reduction whose outer polynomial is not solvable, or a
      composition in which the symmetries of a single block already form an unsolvable group.

Prime degree p
    * Galois: solvable exactly when the group lies in AGL(1, p);
    * Burnside (1911): a transitive group of prime degree is solvable or doubly transitive.
      A factor of the resolvent with roots x_i + c x_j (ordered pairs) rules out double transitivity.

What is left undecided: irreducible polynomials whose group is imprimitive but does not come
from a composition, primitive groups of prime-power degree that pass the affine test, and
prime degree p when everything points to the full group AGL(1, p).
"""
from __future__ import annotations

import argparse
import math
import time
from collections import Counter
from dataclasses import dataclass, field
from functools import lru_cache
from typing import Optional, Sequence

import mpmath as mp
import sympy as sp
from sympy import ZZ
from sympy.polys.galoistools import gf_ddf_zassenhaus, gf_degree, gf_from_int_poly, gf_monic, gf_sqf_p

__all__ = ["solve_general", "GeneralResult", "Finding", "MAX_DEGREE", "decompose"]

MAX_DEGREE = 60
PRIME_LIMIT = 120              # primes used for cycle types, at most
PRIME_SECONDS = 6.0            # ... and no longer than this
BURNSIDE_MAX_PRIME = 31        # Burnside's test builds a resolvent of degree p(p-1) ...
BURNSIDE_BUILD = 2.5e9         # ... unless degree^2 * (bits per coefficient) exceeds this (about 6 seconds)
BURNSIDE_LIFT = 3e8            # ... and tries subgroups of order d while d^2 p^4 * (bits per root) stays below this

_x = sp.Symbol("x")
_y = sp.Symbol("y")
L = sp.latex

_QUINTIC = {"C5": ("C_5", 5), "D5": ("D_5", 10), "F20": ("F_{20}", 20), "A5": ("A_5", 60), "S5": ("S_5", 120)}


# --------------------------------------------------------------------------
# Results
# --------------------------------------------------------------------------
@dataclass
class Finding:
    """What is known about one irreducible polynomial."""
    poly: sp.Poly
    verdict: str                                   # "solvable" | "unsolvable" | "undecided"
    method: str                                    # short tag naming the argument used
    summary: str                                   # one paragraph, with $...$ LaTeX
    group: Optional[dict] = None                   # {"name", "latex", "order", "description"}
    steps: list = field(default_factory=list)      # proof steps: {"title", "body"}
    recipe: list = field(default_factory=list)     # how to write the roots: {"text"} or {"tex"}
    links: list = field(default_factory=list)      # polynomials worth opening: {"label", "coeffs", "note"}
    evidence: Optional[dict] = None                # cycle-type statistics, for undecided cases

    @property
    def degree(self) -> int:
        return self.poly.degree()


@dataclass
class GeneralResult:
    coeffs: list
    poly: sp.Poly
    irreducible: bool
    factors: list                                  # [(Poly, multiplicity)]
    parts: list                                    # [Finding], one per distinct factor
    verdict: str
    numeric_roots: list
    real_root_count: int
    notes: list = field(default_factory=list)

    @property
    def degree(self) -> int:
        return self.poly.degree()

    @property
    def solvable(self) -> Optional[bool]:
        return {"solvable": True, "unsolvable": False}.get(self.verdict)


# --------------------------------------------------------------------------
# Small helpers
# --------------------------------------------------------------------------
def _coeff_text(poly: sp.Poly) -> list:
    return [str(c) for c in poly.all_coeffs()]


def _link(poly: sp.Poly, note: str = "", var: str = "x") -> dict:
    return {"label": L(poly.as_expr().subs(_x, sp.Symbol(var))), "coeffs": _coeff_text(poly), "note": note}


def _order_text(n: int) -> str:
    if n < 10**15:
        return f"{n:,}"
    digits = len(str(n)) - 1
    return f"≈ {n / 10**digits:.2f} × 10^{digits}"


def _group(name: str, latex: str, order: Optional[int], description: str) -> dict:
    return {"name": name, "latex": latex, "order": None if order is None else _order_text(order), "description": description}


def _primitive_integer(poly: sp.Poly) -> list:
    q = poly.all_coeffs()
    den = sp.ilcm(*[sp.Rational(c).q for c in q])
    a = [int(sp.Rational(c) * den) for c in q]
    g = math.gcd(*a)
    a = [v // g for v in a]
    return [-v for v in a] if a[0] < 0 else a


def _monic_model(a: Sequence[int]) -> list:
    """h(y) = a_n^(n-1) f(y / a_n): monic, integral, same splitting field."""
    n = len(a) - 1
    return [1] + [a[k] * a[0] ** (k - 1) for k in range(1, n + 1)]


def _is_square(v) -> bool:
    v = sp.Rational(v)
    if v < 0:
        return False
    return sp.integer_nthroot(int(v.p), 2)[1] and sp.integer_nthroot(int(v.q), 2)[1]


def _prime_power(n: int):
    """(p, k) with n = p^k, or None."""
    fac = sp.factorint(n)
    if len(fac) != 1:
        return None
    (p, k), = fac.items()
    return p, k


def _lcm(values) -> int:
    return math.lcm(*[int(v) for v in values])


def _signed(v) -> str:
    """'+ 3' or '- 3': a term to append to a LaTeX sum."""
    v = sp.Rational(v)
    return f"{'-' if v < 0 else '+'} {L(abs(v))}"


def _degrees_text(t) -> str:
    c = Counter(t)
    return ", ".join(str(d) if m == 1 else f"{d}^{{{m}}}" for d, m in sorted(c.items(), reverse=True))


def _type_tex(t) -> str:
    return "$" + _degrees_text(t) + "$"


# --------------------------------------------------------------------------
# Cycle types from factorisations modulo primes
# --------------------------------------------------------------------------
def cycle_type(a: Sequence[int], p: int):
    """Degrees of the irreducible factors of f modulo p (largest first), or None when p divides
    the leading coefficient or f has a repeated factor modulo p.  By Dedekind's theorem the
    Galois group contains a permutation with these cycle lengths."""
    if a[0] % p == 0:
        return None
    g = gf_monic(gf_from_int_poly(list(a), p), p, ZZ)[1]
    if not gf_sqf_p(g, p, ZZ):
        return None
    out = []
    for h, d in gf_ddf_zassenhaus(g, p, ZZ):
        out += [d] * (gf_degree(h) // d)
    return tuple(sorted(out, reverse=True))


def _take(items, k, need):
    """Remove cycles whose lengths are multiples of k and add up to `need`; yield what is left."""
    def rec(i, need, kept):
        if need == 0:
            yield tuple(kept) + items[i:]
            return
        if i == len(items):
            return
        ell, cnt = items[i]
        most = min(cnt, need // ell) if ell % k == 0 else 0
        for use in range(most, -1, -1):
            left = cnt - use
            yield from rec(i + 1, need - use * ell, kept + ([(ell, left)] if left else []))
    yield from rec(0, need, [])


@lru_cache(maxsize=None)
def _fits_counts(items, b: int) -> bool:
    if not items:
        return True
    (ell, cnt), rest = items[0], items[1:]
    base = (((ell, cnt - 1),) if cnt > 1 else ()) + rest
    for k in sp.divisors(ell):
        need = k * b - ell
        if need < 0:
            continue
        for remaining in _take(base, k, need):
            if _fits_counts(remaining, b):
                return True
    return False


def fits_blocks(t, b: int) -> bool:
    """Could a permutation with cycle lengths t preserve a partition into blocks of size b?
    Such a permutation moves whole blocks; where it cycles k blocks, the cycles on their k*b
    points all have length divisible by k."""
    return _fits_counts(tuple(sorted(Counter(t).items(), reverse=True)), b)


def jordan_prime(t, n: int):
    """A prime q <= n - 3 such that a power of a permutation with cycle lengths t is a q-cycle."""
    for q in sorted(set(t), reverse=True):
        if q <= n - 3 and sp.isprime(q) and sum(1 for ell in t if ell % q == 0) == 1:
            return q
    return None


def affine_violation(t, p: int):
    """(e, fixed) such that the e-th power of a permutation with cycle lengths t fixes a number
    of points that is neither 0 nor a power of p; None if there is no such power."""
    order = _lcm(t)
    for e in sp.divisors(order):
        fixed = sum(ell for ell in t if e % ell == 0)
        if fixed == 0:
            continue
        while fixed % p == 0:
            fixed //= p
        if fixed != 1:
            return e, sum(ell for ell in t if e % ell == 0)
    return None


def _is_odd(t) -> bool:
    return sum(ell - 1 for ell in t) % 2 == 1


def _at(w) -> str:
    """Where a factorisation was taken: a prime, or (prime, residue of y) for one block of a composition."""
    if isinstance(w, tuple):
        return f"modulo ${w[0]}$ at $y \\equiv {w[1]}$"
    return f"modulo ${w}$"


@dataclass
class _Scan:
    n: int
    seen: int = 0                                  # factorisations used
    counts: Counter = field(default_factory=Counter)
    blocks: dict = field(default_factory=dict)     # block size -> (where, type) ruling it out, or None
    jordan: Optional[tuple] = None                 # (where, type, q)
    odd: Optional[tuple] = None                    # (where, type)
    affine: Optional[tuple] = None                 # (where, type, e, fixed)
    full: Optional[tuple] = None                   # (where,) with a single factor
    largest_prime: Optional[int] = None

    def __post_init__(self):
        self.blocks = {b: None for b in sp.divisors(self.n) if 1 < b < self.n}
        self._pk = _prime_power(self.n)

    @property
    def primitive(self) -> bool:
        return all(v is not None for v in self.blocks.values())

    def add(self, w, t) -> None:
        self.seen += 1
        self.largest_prime = w[0] if isinstance(w, tuple) else w
        fresh = t not in self.counts
        self.counts[t] += 1
        if not fresh:
            return
        n = self.n
        for b, why in self.blocks.items():
            if why is None and not fits_blocks(t, b):
                self.blocks[b] = (w, t)
        if self.jordan is None:
            q = jordan_prime(t, n)
            if q:
                self.jordan = (w, t, q)
        if self.odd is None and _is_odd(t):
            self.odd = (w, t)
        if self._pk and self.affine is None:
            bad = affine_violation(t, self._pk[0])
            if bad:
                self.affine = (w, t) + bad
        if self.full is None and t == (n,):
            self.full = (w,)


def scan_primes(a: Sequence[int], limit: int = PRIME_LIMIT, seconds: float = PRIME_SECONDS) -> _Scan:
    """Cycle types of Frobenius elements: factor degrees of f modulo successive primes."""
    s = _Scan(n=len(a) - 1)
    start, since_jordan = time.perf_counter(), 0
    for p in sp.primerange(2, 20000):
        t = cycle_type(a, p)
        if t is None:
            continue
        s.add(p, t)
        if s.jordan and s.primitive:
            since_jordan += 1
            if s.odd or since_jordan >= 25:
                break
        if s.seen >= limit or time.perf_counter() - start > seconds:
            break
    return s


def _mod(coeffs, p: int) -> list:
    return [int(c.p) * pow(int(c.q), -1, p) % p for c in coeffs]


def scan_fibres(prefix: sp.Poly, h: sp.Poly, limit: int = PRIME_LIMIT, seconds: float = 3.0) -> _Scan:
    """Cycle types inside one block of prefix(h(x)).  For a prime p and a root b of prefix modulo p,
    the Frobenius element fixes the block {x : h(x) = y} with y = b, and permutes it with cycle
    lengths the factor degrees of h(x) - b modulo p."""
    comp = _primitive_integer(sp.Poly(prefix.as_expr().subs(_x, h.as_expr()), _x, domain="QQ"))
    pc, hc = [sp.Rational(c) for c in prefix.all_coeffs()], [sp.Rational(c) for c in h.all_coeffs()]
    dens = sp.ilcm(*[c.q for c in pc + hc]) * int(pc[0].p) * int(hc[0].p)
    s = _Scan(n=h.degree())
    start = time.perf_counter()
    for p in sp.primerange(2, 3000):
        if dens % p == 0 or comp[0] % p == 0:
            continue
        if not gf_sqf_p(gf_from_int_poly(comp, p), p, ZZ):
            continue
        pm, hm = _mod(pc, p), _mod(hc, p)
        for b in range(p):
            v = 0
            for c in pm:
                v = (v * b + c) % p
            if v:
                continue
            t = cycle_type(hm[:-1] + [(hm[-1] - b) % p], p)
            if t is not None:
                s.add((p, b), t)
        if (s.jordan and s.primitive) or s.seen >= limit or time.perf_counter() - start > seconds:
            break
    return s


# --------------------------------------------------------------------------
# Shapes
# --------------------------------------------------------------------------
def dickson(n: int, alpha) -> sp.Poly:
    """D_n(x, alpha): D_0 = 2, D_1 = x, D_n = x D_(n-1) - alpha D_(n-2).  D_n(u + alpha/u) = u^n + (alpha/u)^n."""
    a, b = sp.Poly(2, _x, domain="QQ"), sp.Poly(_x, _x, domain="QQ")
    for _ in range(n - 1):
        a, b = b, sp.Poly(_x, _x, domain="QQ") * b - alpha * a
    return b if n >= 1 else a


def dickson_form(poly: sp.Poly):
    """(a, s, alpha, c) with poly = a (D_n(x + s, alpha) + c), or None.  alpha = 0 is a (x + s)^n + a c."""
    n = poly.degree()
    if n < 2:
        return None
    a = poly.LC()
    s = poly.all_coeffs()[1] / (n * a)
    g = sp.Poly(poly.as_expr().subs(_x, _x - s) / a, _x, domain="QQ")
    co = g.all_coeffs()
    alpha = -co[2] / n
    rest = g - dickson(n, alpha)
    if rest.degree() > 0:
        return None
    return a, s, alpha, rest.as_expr()


def _numeric_roots(poly: sp.Poly, digits: int = 30) -> list:
    for steps in (200, 2000, 20000):
        try:
            return list(poly.nroots(n=digits, maxsteps=steps))
        except sp.polys.polyerrors.PolynomialError:
            raise
        except Exception:                               # noqa: BLE001 - NoConvergence: try harder
            continue
    raise RuntimeError("the numerical root finder did not converge")


def _matches(values, poly: sp.Poly) -> bool:
    left = [complex(v) for v in _numeric_roots(poly, 30)]
    scale = 1 + max(abs(v) for v in left)
    for v in values:
        v = complex(v)
        best = min(left, key=lambda z: abs(z - v))
        if abs(best - v) > 1e-9 * scale:
            return False
        left.remove(best)
    return True


def _shift_tex(s) -> str:
    return "" if s == 0 else L(-s) + " + "


def _dickson_roots(n: int, s, alpha, t, var: str = "x", index: str = "j"):
    """(LaTeX lines, numerical values) for the solutions z of D_n(z + s, alpha) = t, t rational."""
    with mp.workdps(40):
        zeta = mp.e ** (2j * mp.pi / n)
        tf = mp.mpf(int(t.p)) / int(t.q)
        if alpha == 0:
            if t > 0:
                lines = [rf"{var}_{{{index}}} = {_shift_tex(s)}\zeta^{{{index}}}\,{L(sp.root(t, n))}",
                         rf"\zeta = e^{{2\pi i/{n}}},\qquad {index} = 0, \dots, {n - 1}"]
                base = mp.root(tf, n)
            else:
                lines = [rf"{var}_{{{index}}} = {_shift_tex(s)}\omega^{{2{index}+1}}\,{L(sp.root(-t, n))}",
                         rf"\omega = e^{{\pi i/{n}}},\qquad {index} = 0, \dots, {n - 1}"]
                base = mp.root(-tf, n) * mp.e ** (1j * mp.pi / n)
            values = [base * zeta**j - mp.mpf(int(s.p)) / int(s.q) for j in range(n)]
            return lines, values
        delta = t**2 / 4 - alpha**n
        inside = t / 2 + sp.sqrt(delta)
        af = mp.mpf(int(alpha.p)) / int(alpha.q)
        U = mp.root(tf / 2 + mp.sqrt(mp.mpf(int(delta.p)) / int(delta.q)), n)
        lines = [rf"{var}_{{{index}}} = {_shift_tex(s)}\zeta^{{{index}}}\,U + \frac{{{L(alpha)}}}{{\zeta^{{{index}}}\,U}}",
                 rf"U = {L(sp.root(inside, n, evaluate=False))},\qquad \zeta = e^{{2\pi i/{n}}},\qquad {index} = 0, \dots, {n - 1}"]
        values = [zeta**j * U + af / (zeta**j * U) - mp.mpf(int(s.p)) / int(s.q) for j in range(n)]
        return lines, values


def _try_dickson(poly: sp.Poly) -> Optional[Finding]:
    form = dickson_form(poly)
    if form is None:
        return None
    n = poly.degree()
    a, s, alpha, c = form
    t = -sp.Rational(c)
    s, alpha = sp.Rational(s), sp.Rational(alpha)
    lines, values = _dickson_roots(n, s, alpha, t)
    if not _matches(values, poly):
        raise RuntimeError("the closed formula failed its numerical check")
    z = "x" if s == 0 else rf"\left(x {_signed(s)}\right)"
    arg = "x" if s == 0 else f"x {_signed(s)}"
    if alpha == 0:
        shape = rf"${L(a) if a != 1 else ''}{z}^{{{n}}} = {L(a * t)}$"
        summary = (f"The equation is {shape}: a pure equation. Its roots are the ${n}$ complex ${n}$-th roots of one "
                   "rational number, so they are radicals by definition.")
        steps = [{"title": "A pure equation", "body":
                  f"Dividing by the leading coefficient, $f = 0$ reads ${z}^{{{n}}} = {L(t)}$. Every root is an "
                  f"${n}$-th root of ${L(t)}$, and any two of them differ by a factor that is a root of unity."},
                 {"title": "Roots of unity are radicals", "body":
                  f"Gauss showed that every root of unity can be written with radicals. So all ${n}$ roots are "
                  "radical expressions, which is what solvable by radicals means."}]
        method = "pure"
    else:
        v = "x" if s == 0 else "z"
        lead = "This is" if s == 0 else f"After the substitution $z = {arg}$ this is"
        summary = (f"{lead} De Moivre's equation of degree ${n}$: $D_{{{n}}}({v}) = {L(t)}$ with parameter "
                   f"$\\alpha = {L(alpha)}$. Writing ${v} = u + \\alpha/u$ turns it into a quadratic equation for $u^{{{n}}}$.")
        steps = [{"title": "De Moivre's shape", "body":
                  f"Let $D_k(z)$ be the polynomials defined by $D_0 = 2$, $D_1 = z$ and "
                  f"$D_k = z\\,D_{{k-1}} - \\alpha\\,D_{{k-2}}$ with $\\alpha = {L(alpha)}$. Expanding $D_{{{n}}}$ shows that "
                  f"$f(x) = {L(a) if a != 1 else ''}\\left(D_{{{n}}}({arg}) {_signed(-t)}\\right)$ exactly."},
                 {"title": "The substitution", "body":
                  f"These polynomials satisfy $D_{{{n}}}(u + \\alpha/u) = u^{{{n}}} + (\\alpha/u)^{{{n}}}$. So $f = 0$ becomes "
                  f"$w + \\alpha^{{{n}}}/w = {L(t)}$ for $w = u^{{{n}}}$, a quadratic equation with solutions "
                  f"$w = {L(t / 2)} \\pm {L(sp.sqrt(t**2 / 4 - alpha**n))}$."},
                 {"title": "Every root is a radical expression", "body":
                  f"Taking an ${n}$-th root of $w$ gives $u$, and ${v} = u + \\alpha/u$. The ${n}$ choices of the root give "
                  f"the ${n}$ roots of $f$. The formula was also checked numerically against the roots."}]
        method = "demoivre"
    return Finding(poly, "solvable", method, summary, steps=steps,
                   recipe=[{"tex": line} for line in lines])


@lru_cache(maxsize=None)
def _totient_inverse(n: int) -> tuple:
    return tuple(m for m in range(1, 2 * n * n + 7) if sp.totient(m) == n)


def _pmul(u, v):
    out = [0] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        if a:
            for j, b in enumerate(v):
                out[i + j] += a * b
    return out


def reciprocal_form(poly: sp.Poly):
    """(c, g) with poly(x) = x^m g(x + c/x), deg g = m = n/2; None if there is no such c."""
    n = poly.degree()
    if n % 2 or n < 2:
        return None
    m = n // 2
    a = [sp.Rational(v) for v in poly.all_coeffs()[::-1]]        # a[k] = coefficient of x^k
    if a[0] == 0:
        return None
    ratio = a[0] / a[n]
    cands = []
    num, ok1 = sp.integer_nthroot(abs(int(ratio.p)), m)
    den, ok2 = sp.integer_nthroot(int(ratio.q), m)
    if ok1 and ok2:
        c = sp.Rational(num, den)
        if ratio > 0:
            cands.append(c)
            if m % 2 == 0:
                cands.append(-c)
        elif m % 2 == 1:
            cands.append(-c)
    for c in cands:
        if any(a[n - k] * c ** (m - k) != a[k] for k in range(m)):
            continue
        powers = [[sp.Integer(1)]]                               # powers[j] = (x^2 + c)^j
        for _ in range(m):
            powers.append(_pmul(powers[-1], [c, 0, 1]))
        rest, g = list(a), [0] * (m + 1)
        for j in range(m, -1, -1):                               # x^(m-j) (x^2 + c)^j has top term x^(m+j)
            g[j] = rest[m + j]
            if g[j]:
                for i, v in enumerate(powers[j]):
                    rest[m - j + i] -= g[j] * v
        if not any(rest):
            return c, sp.Poly(g[::-1], _x, domain="QQ")
    return None


def _unfold(a: Sequence[int]) -> list:
    """Coefficients (highest first) of x^n f(x + 1/x) for f with integer coefficients a (highest first)."""
    n = len(a) - 1
    out = [0] * (2 * n + 1)
    power = [1]                                                  # (x^2 + 1)^j
    for j in range(n + 1):
        cj = a[n - j]                                            # coefficient of y^j
        if cj:
            for i, v in enumerate(power):
                out[n - j + i] += cj * v
        power = _pmul(power, [1, 0, 1])
    return out[::-1]


def _try_cyclotomic(poly: sp.Poly, a: Sequence[int]) -> Optional[Finding]:
    n = poly.degree()
    if a[0] != 1 or abs(a[1]) > 1:                      # the roots of unity of order m add up to 0 or +-1
        return None
    monic = sp.Poly(a, _x, domain="ZZ")
    for m in _totient_inverse(n) if abs(a[-1]) == 1 else ():
        if sp.Poly(sp.cyclotomic_poly(m, _x), _x, domain="ZZ") == monic:
            group = _group(f"U{m}", rf"(\mathbb{{Z}}/{m}\mathbb{{Z}})^{{\times}}", n, "abelian group: the units modulo " + str(m))
            return Finding(poly, "solvable", "cyclotomic",
                           f"This is the cyclotomic polynomial $\\Phi_{{{m}}}$: its roots are the primitive ${m}$-th roots "
                           "of unity. Its Galois group is abelian, and every abelian group is solvable.",
                           group=group,
                           steps=[{"title": "A cyclotomic polynomial", "body":
                                   f"$f = \\Phi_{{{m}}}$, the polynomial whose roots are the numbers $e^{{2\\pi i k/{m}}}$ with "
                                   f"$k$ coprime to ${m}$. It has degree $\\varphi({m}) = {n}$ and is irreducible."},
                                  {"title": "The Galois group is abelian", "body":
                                   f"Each symmetry sends $\\zeta = e^{{2\\pi i/{m}}}$ to a power $\\zeta^k$, and such maps commute. "
                                   f"The group is $(\\mathbb{{Z}}/{m}\\mathbb{{Z}})^{{\\times}}$, of order ${n}$."},
                                  {"title": "Abelian groups are solvable", "body":
                                   "An abelian group is built from cyclic groups of prime order, which is exactly the "
                                   "condition for the roots to be expressible in radicals (Gauss carried this out for "
                                   "roots of unity in 1801)."}],
                           recipe=[{"tex": rf"x_k = e^{{2\pi i k/{m}}},\qquad \gcd(k, {m}) = 1"},
                                   {"text": "Each of these is a radical expression, although a long one: writing it out "
                                            f"needs roots of the orders that divide ${n}$."}])
    unfolded = sp.Poly(_unfold(a), _x, domain="ZZ")
    for m in _totient_inverse(2 * n):
        if m >= 3 and sp.Poly(sp.cyclotomic_poly(m, _x), _x, domain="ZZ") == unfolded:
            group = _group(f"U{m}/pm", rf"(\mathbb{{Z}}/{m}\mathbb{{Z}})^{{\times}}/\{{\pm 1\}}", n,
                           f"abelian group: the units modulo {m}, up to sign")
            return Finding(poly, "solvable", "real-cyclotomic",
                           f"This is the minimal polynomial of $2\\cos(2\\pi/{m})$. Its roots are the numbers "
                           f"$2\\cos(2\\pi k/{m})$ with $k$ coprime to ${m}$, and its Galois group is abelian, hence solvable.",
                           group=group,
                           steps=[{"title": "Roots that are cosines", "body":
                                   f"The cyclotomic polynomial satisfies $\\Phi_{{{m}}}(z) = z^{{{n}}} f(z + 1/z)$ exactly. So the "
                                   f"roots of $f$ are $\\zeta^k + \\zeta^{{-k}} = 2\\cos(2\\pi k/{m})$ for $\\zeta = e^{{2\\pi i/{m}}}$ and "
                                   f"$k$ coprime to ${m}$."},
                                  {"title": "The Galois group is abelian", "body":
                                   f"The roots lie in the field generated by $\\zeta$, whose Galois group "
                                   f"$(\\mathbb{{Z}}/{m}\\mathbb{{Z}})^{{\\times}}$ is abelian. The group of $f$ is the quotient by "
                                   f"$\\pm 1$, of order ${n}$."},
                                  {"title": "Abelian groups are solvable", "body":
                                   "So the roots are expressible in radicals."}],
                           recipe=[{"tex": rf"x_k = 2\cos\!\left(\tfrac{{2\pi k}}{{{m}}}\right) = \zeta^k + \zeta^{{-k}},"
                                           rf"\qquad \zeta = e^{{2\pi i/{m}}},\quad \gcd(k, {m}) = 1"},
                                   {"text": "All the roots are real, so any radical expression for them has to pass through "
                                            "complex numbers."}])
    return None


# --------------------------------------------------------------------------
# Degrees 1 to 10: the complete solvers
# --------------------------------------------------------------------------
def _small(poly: sp.Poly) -> Finding:
    n = poly.degree()
    coeffs = poly.all_coeffs()
    link = [_link(poly, "full analysis")]
    if n <= 4:
        import lowdegree
        res = lowdegree.solve_low(coeffs)
        g = lowdegree.GROUPS.get(res.galois_group) if res.galois_group else None
        group = _group(res.galois_group, g["latex"], g["order"], g["description"]) if g else None
        return Finding(poly, "solvable", "small",
                       "Every equation of degree at most four is solvable by radicals.", group=group, links=link)
    if n == 5:
        import quintic
        res = quintic.solve_quintic(coeffs)
        latex, order = _QUINTIC[res.galois_group]
        group = _group(res.galois_group, latex, order, "")
    else:
        import decic
        import nonic
        import octic
        import septic
        import sextic
        module, solve = {6: (sextic, sextic.solve_sextic), 7: (septic, septic.solve_septic), 8: (octic, octic.solve_octic),
                         9: (nonic, nonic.solve_nonic), 10: (decic, decic.solve_decic)}[n]
        res = solve(coeffs)
        g = module.GROUPS[res.galois_group]
        group = _group(res.galois_group, g["latex"], g["order"], g.get("description", ""))
    verdict = "solvable" if res.solvable else "unsolvable"
    summary = (f"Its Galois group is ${group['latex']}$, of order {group['order']}, which is "
               + ("solvable." if res.solvable else "not solvable."))
    return Finding(poly, verdict, "small", summary, group=group, links=link)


# --------------------------------------------------------------------------
# Compositions and reciprocal polynomials
# --------------------------------------------------------------------------
def right_factor(poly: sp.Poly, s: int):
    """(g, h) with poly = g(h), h monic of degree s with h(0) = 0; None if there is no such h.

    Kozen and Landau: h is determined by the top s coefficients of poly.  With r = deg(poly) / s, the reversed
    polynomial of h is the r-th root of the reversed polynomial of poly as a power series, to s terms.  Then
    poly is written in base h, and the decomposition exists exactly when every digit is a constant."""
    n = poly.degree()
    r = n // s
    a = [sp.Rational(v) for v in poly.all_coeffs()]
    c = [v / a[0] for v in a[:s]]                             # 1 + c_1 t + ... : the reversed polynomial, to s terms
    u = [sp.Integer(1)]
    alpha = sp.Rational(1, r)
    for k in range(1, s):
        u.append(sum((alpha * j - (k - j)) * c[j] * u[k - j] for j in range(1, k + 1)) / k)
    h = sp.Poly(u + [0], _x, domain="QQ")
    digits, q = [], poly
    while not q.is_zero:
        q, rem = q.div(h)
        if rem.degree() > 0:
            return None
        digits.append(rem.as_expr())
    return sp.Poly(digits[::-1], _x, domain="QQ"), h


def decompose(poly: sp.Poly) -> list:
    """A complete functional decomposition [g, h_1, ..., h_k] with poly = g(h_1(...h_k(x))): every piece has
    degree at least 2 and is itself indecomposable.  [poly] if poly is indecomposable."""
    n = poly.degree()
    for s in sp.divisors(n)[1:-1]:
        found = right_factor(poly, s)
        if found:
            return decompose(found[0]) + decompose(found[1])
    return [poly]


def _layer(h: sp.Poly):
    """How h(z) = y is solved for z: ("formula", name), ("pure", form), ("demoivre", form) or None."""
    d = h.degree()
    form = dickson_form(h)
    if form is not None and form[2] == 0:
        return "pure", form
    if d <= 4:
        return "formula", {1: "a linear equation", 2: "the quadratic formula", 3: "Cardano's formula", 4: "Ferrari's method"}[d]
    if form is not None:
        return "demoivre", form
    return None


def _try_tower(poly: sp.Poly, depth: int) -> Optional[Finding]:
    pieces = decompose(poly)
    if len(pieces) < 2:
        return None
    check = pieces[-1].as_expr()
    for p in reversed(pieces[:-1]):
        check = p.as_expr().subs(_x, check)
    if sp.Poly(check, _x, domain="QQ") != poly:
        raise RuntimeError("the decomposition does not compose back to f")
    outer, inner = pieces[0], pieces[1:]
    kinds = [_layer(h) for h in inner]
    base = analyze(outer, depth + 1)
    names = ["g"] + [f"h_{{{i}}}" for i in range(1, len(inner) + 1)]
    chain = " \\circ ".join(names)
    listing = ",\\quad ".join(f"{nm}(x) = {L(p.as_expr())}" for nm, p in zip(names, pieces))
    steps = [{"title": "A composition", "body":
              f"$f = {chain}$, that is, $f(x) = g(h_1(" + ("\\cdots" if len(inner) > 1 else "x") + f"))$, with $${listing}$$"
              "Multiplying this out gives $f$ exactly."}]
    gdesc = (f"Galois group ${base.group['latex']}$" if base.group else "a Galois group that was not identified")
    links = [_link(outer, "the outer polynomial g", "y")]
    if base.verdict == "unsolvable":
        steps += [{"title": "The outer polynomial is not solvable", "body":
                   f"$g$ is irreducible of degree ${outer.degree()}$ and has {gdesc}, which is not solvable. "
                   + base.summary},
                  {"title": "So neither is f", "body":
                   "If $x$ is a root of $f$ then $y = h_1(\\cdots(x))$ is a root of $g$, and $y$ is a polynomial "
                   "expression in $x$. A radical formula for $x$ would therefore give one for $y$, and there is none."}]
        return Finding(poly, "unsolvable", "tower",
                       f"The polynomial is a composition $f = {chain}$, and already the outer polynomial $g$ of degree "
                       f"${outer.degree()}$ is not solvable by radicals: it has {gdesc}. Every root of $g$ is a polynomial "
                       "expression in a root of $f$, so $f$ cannot be solvable either.",
                       steps=steps, links=links)
    opaque = [i for i, k in enumerate(kinds) if k is None]
    if base.verdict == "solvable" and not opaque:
        recipe = [{"text": f"Let $y_0$ run over the ${outer.degree()}$ roots of $g(y) = {L(outer.as_expr().subs(_x, _y))} = 0$, "
                           "which are radical expressions" + (" (open it below for the formulas)." if outer.degree() > 1 else ".")}]
        prev = "y_0"
        body = []
        for i, (h, kind) in enumerate(zip(inner, kinds), start=1):
            var = "x" if i == len(inner) else f"y_{{{i}}}"
            d = h.degree()
            if kind[0] == "formula":
                recipe.append({"text": f"Solve ${L(h.as_expr().subs(_x, sp.Symbol('z')))} = {prev}$ for $z$ with {kind[1]}; "
                                       f"call the solutions ${var}$."})
                if d == 2:
                    a2, b2, c2 = h.all_coeffs()
                    recipe.append({"tex": rf"{var} = \frac{{{L(-b2)} \pm \sqrt{{{L(b2**2 - 4 * a2 * c2)} {_signed(4 * a2)}\,{prev}}}}}{{{L(2 * a2)}}}"})
                body.append(f"$h_{{{i}}}$ has degree ${d}$, so $h_{{{i}}}(z) = y$ is solved by {kind[1]} whatever $y$ is.")
            else:
                a, s, alpha, c = kind[1]
                T = rf"\tfrac{{{prev}}}{{{L(a)}}}" if a != 1 else prev
                if c != 0:
                    T += " " + _signed(-c)
                if alpha == 0:
                    recipe.append({"tex": rf"{var} = {_shift_tex(s)}\zeta^{{j}}\,\sqrt[{d}]{{{T}}},\qquad \zeta = e^{{2\pi i/{d}}},\quad j = 0, \dots, {d - 1}"})
                    body.append(f"$h_{{{i}}}(z) = y$ is a pure equation of degree ${d}$: its solutions are ${d}$-th roots.")
                else:
                    recipe.append({"tex": rf"{var} = {_shift_tex(s)}\zeta^{{j}}\,U + \frac{{{L(alpha)}}}{{\zeta^{{j}}\,U}},\qquad "
                                          rf"U = \sqrt[{d}]{{\tfrac{{T}}{{2}} + \sqrt{{\tfrac{{T^2}}{{4}} - {L(alpha**d)}}}}},\qquad T = {T}"})
                    recipe.append({"tex": rf"\zeta = e^{{2\pi i/{d}}},\qquad j = 0, \dots, {d - 1}"})
                    body.append(f"$h_{{{i}}}(z) = y$ is De Moivre's equation of degree ${d}$: the substitution "
                                f"$z = u + \\alpha/u$ reduces it to a quadratic in $u^{{{d}}}$.")
            prev = var
        steps += [{"title": "The outer polynomial is solvable", "body":
                   f"$g$ has degree ${outer.degree()}$" + (f" and {gdesc}" if outer.degree() > 1 else "") + ". " + base.summary},
                  {"title": "Each inner layer is solved by radicals", "body": " ".join(body)},
                  {"title": "So f is solvable", "body":
                   "Start from a root of $g$ and solve the layers one after the other. Every step adds only radicals, "
                   f"and the ${poly.degree()}$ numbers obtained are exactly the roots of $f$."}]
        return Finding(poly, "solvable", "tower",
                       f"The polynomial is a composition $f = {chain}$. The outer polynomial $g$ of degree ${outer.degree()}$ is "
                       "solvable by radicals, and each inner layer is solved by a formula, so the roots of $f$ are found "
                       "one layer at a time.",
                       steps=steps, recipe=recipe, links=links if outer.degree() > 1 else [])
    for i in opaque:
        h = inner[i]
        prefix = pieces[0]
        for q in pieces[1:i + 1]:
            prefix = sp.Poly(prefix.as_expr().subs(_x, q.as_expr()), _x, domain="QQ")
        fib = scan_fibres(prefix, h)
        if not fib.primitive:
            continue
        tag, argument = _primitive_argument(fib, "$H$")
        if tag is None:
            continue
        d = h.degree()
        upto = "g" if i == 0 else " \\circ ".join(names[:i + 1])
        last = i == len(inner) - 1
        steps += [{"title": "The symmetries of one block", "body":
                   f"Let $y$ be a root of $P = {upto}$, of degree ${prefix.degree()}$. "
                   + (f"The ${d}$ roots $x$ of $f$ with $h_{{{i + 1}}}(x) = y$ form a block." if last else
                      f"The ${d}$ solutions $z$ of $h_{{{i + 1}}}(z) = y$ are polynomial expressions in the roots of $f$, and "
                      f"they form a block of roots of $P \\circ h_{{{i + 1}}}$.")
                   + " The symmetries that fix $y$ permute this block; call the group of permutations they produce $H$. "
                   "If the Galois group of $f$ were solvable, $H$ would be solvable too, because $H$ is obtained from a "
                   "subgroup by forgetting part of its action."},
                  {"title": "Elements of H", "body":
                   f"Take a prime $p$ and a root $b$ of $P$ modulo $p$. Then the factor degrees of $h_{{{i + 1}}}(x) - b$ modulo "
                   "$p$ are the cycle lengths of an element of $H$ (Dedekind's theorem, applied to the Frobenius element, "
                   "which fixes $y$)."},
                  _primitive_step(fib, "roots in the block", "$H$")] + argument
        steps.append({"title": "So f is not solvable", "body":
                      "$H$ is not solvable, hence neither is the Galois group of $f$: the roots cannot be written with radicals."})
        return Finding(poly, "unsolvable", "tower-block",
                       f"The polynomial is a composition $f = {chain}$, so its roots come in blocks of ${d}$ on which "
                       f"$h_{{{i + 1}}}$ is constant. The symmetries that preserve one block already permute it through a group "
                       "that is not solvable" + (f" (it contains $A_{{{d}}}$)" if tag == "jordan" else "") + ", so $f$ is not solvable by radicals.",
                       steps=steps, links=links)
    why = []
    if base.verdict == "undecided":
        why.append(f"the outer polynomial $g$ of degree ${outer.degree()}$ could not be decided")
    for i in opaque:
        why.append(f"the layer $h_{{{i + 1}}}$ of degree ${inner[i].degree()}$ has no general formula")
    steps += [{"title": "Where the argument stops", "body":
               "A composition is solvable when the outer polynomial is solvable and every inner equation "
               "$h(z) = y$ can be solved by radicals. Here " + " and ".join(why) + "."}]
    return Finding(poly, "undecided", "tower",
                   f"The polynomial is a composition $f = {chain}$, but that does not settle the question: " + " and ".join(why) + ".",
                   steps=steps, links=links)


def _try_reciprocal(poly: sp.Poly, depth: int) -> Optional[Finding]:
    form = reciprocal_form(poly)
    if form is None:
        return None
    c, g = form
    m = g.degree()
    base = analyze(g, depth + 1)
    sub = f"x + {L(c)}/x" if c != 1 else "x + 1/x"
    if c < 0:
        sub = f"x - {L(-c)}/x" if c != -1 else "x - 1/x"
    gdesc = (f"Galois group ${base.group['latex']}$" if base.group else "a Galois group that was not identified")
    steps = [{"title": "A reciprocal polynomial", "body":
              f"The coefficients of $f$ read the same forwards and backwards" + ("" if c == 1 else f" up to powers of ${L(c)}$")
              + f", and $f(x) = x^{{{m}}}\\,g\\!\\left({sub}\\right)$ exactly, with $$g(y) = {L(g.as_expr().subs(_x, _y))}$$"}]
    links = [_link(g, "the reduced polynomial g", "y")]
    if base.verdict == "unsolvable":
        steps += [{"title": "The reduced polynomial is not solvable", "body":
                   f"$g$ is irreducible of degree ${m}$ and has {gdesc}, which is not solvable. " + base.summary},
                  {"title": "So neither is f", "body":
                   f"If $x$ is a root of $f$ then $y = {sub}$ is a root of $g$. A radical formula for $x$ would give one "
                   "for $y$, and there is none."}]
        return Finding(poly, "unsolvable", "reciprocal",
                       f"Substituting $y = {sub}$ halves the degree: $f(x) = x^{{{m}}} g(y)$. The polynomial $g$ of degree ${m}$ "
                       f"is not solvable by radicals (it has {gdesc}), and each of its roots is a rational expression in a root of $f$.",
                       steps=steps, links=links)
    if base.verdict == "solvable":
        steps += [{"title": "The reduced polynomial is solvable", "body":
                   f"$g$ has degree ${m}$ and {gdesc}. " + base.summary},
                  {"title": "So f is solvable", "body":
                   f"For each root $y$ of $g$, the equation ${sub} = y$ is the quadratic $x^2 - yx {_signed(c)} = 0$. "
                   f"Its two solutions, taken over the ${m}$ roots of $g$, are the ${2 * m}$ roots of $f$."}]
        return Finding(poly, "solvable", "reciprocal",
                       f"Substituting $y = {sub}$ halves the degree: $f(x) = x^{{{m}}} g(y)$. The polynomial $g$ of degree ${m}$ "
                       "is solvable by radicals, and $x$ is recovered from $y$ with the quadratic formula.",
                       steps=steps, links=links,
                       recipe=[{"text": f"Let $y$ run over the ${m}$ roots of $g(y) = {L(g.as_expr().subs(_x, _y))} = 0$, which are "
                                        "radical expressions (open it below for the formulas). Then"},
                               {"tex": rf"x = \frac{{y \pm \sqrt{{y^2 {_signed(-4 * c)}}}}}{{2}}"}])
    steps += [{"title": "Where the argument stops", "body":
               f"$f$ is solvable exactly when $g$ is, and $g$, of degree ${m}$, could not be decided."}]
    return Finding(poly, "undecided", "reciprocal",
                   f"Substituting $y = {sub}$ halves the degree, and $f$ is solvable exactly when the reduced polynomial $g$ of "
                   f"degree ${m}$ is. That polynomial could not be decided.",
                   steps=steps, links=links, evidence=base.evidence)


# --------------------------------------------------------------------------
# Primitive groups: Jordan's theorem and the affine test
# --------------------------------------------------------------------------
def _primitive_step(scan: _Scan, what: str = "roots", group: str = "the Galois group") -> dict:
    n = scan.n
    if not scan.blocks:
        return {"title": "No smaller blocks" if what != "roots" else "The group is primitive", "body":
                f"${n}$ is prime, so ${n}$ {what} cannot be divided into blocks of equal size at all: a transitive group of "
                "prime degree is primitive."}
    rows = []
    for b, (w, t) in sorted(scan.blocks.items()):
        rows.append(f"blocks of ${b}$: {_at(w)} the factor degrees are {_type_tex(t)}")
    return {"title": "No smaller blocks" if what != "roots" else "The group is primitive", "body":
            f"Suppose the symmetries preserved a division of the ${n}$ {what} into blocks of equal size. A permutation that "
            "does so moves whole blocks; where it cycles $k$ blocks of size $b$, its cycles on those $kb$ roots all have "
            f"length divisible by $k$. The factor degrees found above are the cycle lengths of elements of {group}, and for "
            "each possible block size one of them cannot be arranged that way: " + "; ".join(rows)
            + ". So no division into blocks is preserved: the group is primitive."}


def _primitive_argument(scan: _Scan, name: str = "the group"):
    """Steps proving that a primitive group with these elements is not solvable, with a tag
    ("jordan", "primitive" or "affine"); (None, None) when the elements do not show it."""
    n = scan.n
    pk = _prime_power(n)
    if scan.jordan and n >= 5:
        w, t, q = scan.jordan
        power = _lcm([ell for ell in t if ell != q])
        return "jordan", [
            {"title": f"A ${q}$-cycle", "body":
             f"{_at(w).capitalize()} the factor degrees are {_type_tex(t)}, so {name} contains a permutation $\\sigma$ with "
             f"those cycle lengths. " + (f"Its power $\\sigma^{{{power}}}$" if power > 1 else "It") + f" moves only the ${q}$ "
             f"roots of the cycle of length ${q}$: a single ${q}$-cycle."},
            {"title": "Jordan's theorem", "body":
             f"A primitive group of degree $n$ that contains a cycle of prime length at most $n - 3$ contains the "
             f"alternating group $A_n$ (Jordan, 1873). Here $n = {n}$ and the cycle has length ${q}$, so {name} is "
             f"$A_{{{n}}}$ or $S_{{{n}}}$."}]
    if pk is None:
        return "primitive", [
            {"title": f"${n}$ is not a prime power", "body":
             "Galois proved that a primitive solvable group acts on a set whose size is a power of a prime: the points of "
             f"a vector space over a finite field. ${n}$ is not a prime power, so this primitive group is not solvable."}]
    if scan.affine:
        p, k = pk
        w, t, e, fixed = scan.affine
        space = f"\\mathbb{{F}}_{{{p}}}^{{{k}}}" if k > 1 else f"\\mathbb{{F}}_{{{p}}}"
        return "affine", [
            {"title": "An element that is not an affine map", "body":
             f"{_at(w).capitalize()} the factor degrees are {_type_tex(t)}, so {name} contains a permutation $\\sigma$ with "
             "those cycle lengths. " + (f"Its power $\\sigma^{{{e}}}$ fixes" if e > 1 else "It fixes")
             + f" exactly ${fixed}$ of the ${n}$ roots."},
            {"title": "Galois's criterion", "body":
             f"A primitive solvable group of degree ${n}" + (f" = {p}^{{{k}}}$" if k > 1 else "$")
             + f" consists of affine maps $v \\mapsto Av + b$ of ${space}$ (Galois). The points fixed by an affine map form an "
             f"affine subspace, so their number is $0$ or a power of ${p}$. ${fixed}$ is neither, so the group is not solvable."
             + (" For prime degree this is Galois's original statement: in a solvable group, only the identity "
                "fixes two roots." if k == 1 else "")}]
    return None, None


def _try_primitive(poly: sp.Poly, a: Sequence[int], scan: _Scan) -> Optional[Finding]:
    n = scan.n
    if not scan.primitive:
        return None
    tag, argument = _primitive_argument(scan, "the Galois group")
    if tag is None:
        return None
    steps = [{"title": "Irreducible", "body":
              "$f$ does not factor over the rationals" + (f" (it is already irreducible {_at(scan.full[0])})" if scan.full else "")
              + ", so its Galois group permutes the roots transitively. By Dedekind's theorem, the degrees of the factors of "
              "$f$ modulo a prime are the cycle lengths of an element of the Galois group."},
             _primitive_step(scan)] + argument
    if tag == "jordan":
        if scan.odd:
            w2, t2 = scan.odd
            even = False
            steps.append({"title": "An odd permutation", "body":
                          f"{_at(w2).capitalize()} the factor degrees are {_type_tex(t2)}, an odd permutation. So the group is "
                          f"not inside $A_{{{n}}}$: it is $S_{{{n}}}$."})
        else:
            even = _is_square(sp.discriminant(sp.Poly(a, _x)))
            steps.append({"title": "The discriminant", "body":
                          "The discriminant of $f$ is " + ("a perfect square, so every symmetry is an even permutation: the "
                          f"group is $A_{{{n}}}$." if even else f"not a square, so the group is not inside $A_{{{n}}}$: it is $S_{{{n}}}$.")})
        fact = math.factorial(n)
        group = (_group(f"A{n}", f"A_{{{n}}}", fact // 2, "alternating group (simple)") if even
                 else _group(f"S{n}", f"S_{{{n}}}", fact, "symmetric group"))
        steps.append({"title": "Not solvable", "body":
                      f"$A_{{{n}}}$ is a simple group that is not abelian" + ("" if even else f", and it sits inside $S_{{{n}}}$")
                      + ". A solvable group has no such piece, so by Galois's theorem the roots of $f$ cannot be written "
                      "with radicals."})
        return Finding(poly, "unsolvable", "jordan",
                       f"Its Galois group is ${group['latex']}$: " + ("every even permutation" if even else "every permutation")
                       + f" of the ${n}$ roots is a symmetry. This group is not solvable, so no expression built from the "
                       "coefficients with arithmetic and roots of any degree equals a root of this polynomial.",
                       group=group, steps=steps)
    steps.append({"title": "Not solvable", "body": "By Galois's theorem the roots of $f$ cannot be written with radicals."})
    if tag == "primitive":
        return Finding(poly, "unsolvable", "primitive",
                       f"Its Galois group is primitive: no division of the ${n}$ roots into blocks is preserved. A primitive "
                       f"solvable group only exists when the number of roots is a power of a prime, and ${n}$ is not. "
                       "The group itself was not identified.",
                       steps=steps)
    p = _prime_power(n)[0]
    fixed = scan.affine[3]
    return Finding(poly, "unsolvable", "affine",
                   f"Its Galois group is primitive and contains a permutation that fixes exactly ${fixed}$ roots. In a "
                   f"primitive solvable group of degree ${n}$ every element is an affine map, which fixes $0$ or a power "
                   f"of ${p}$ points. So the group is not solvable. It was not identified.",
                   steps=steps)


# --------------------------------------------------------------------------
# Prime degree: Burnside's theorem
# --------------------------------------------------------------------------
def _refined_roots(h: Sequence[int], dps: int) -> list:
    """The roots of the integer polynomial h (square-free) to the working precision: a rough solve, then Newton."""
    n = len(h) - 1
    dh = [c * (n - k) for k, c in enumerate(h[:-1])]
    roots = [mp.mpc(mp.mpf(str(sp.re(v))), mp.mpf(str(sp.im(v)))) for v in _numeric_roots(sp.Poly(h, _x), 30)]
    steps, have = 1, 25
    while have < dps:
        steps, have = steps + 1, have * 2
    for _ in range(steps):
        roots = [r - mp.polyval(h, r) / mp.polyval(dh, r) for r in roots]
    return roots


def pair_resolvent(h: Sequence[int], max_work: Optional[float] = None):
    """(c, R, bits): R is the integer polynomial (coefficients highest first) with roots r_i + c r_j over the
    ordered pairs of different roots of the monic integer polynomial h, for an integer c that makes them
    distinct; bits bounds the size of its coefficients.  Built from numerical roots in fixed-point arithmetic
    and rounded.  None if no c works; R is None if degree^2 * bits exceeds max_work."""
    n = len(h) - 1
    rough = [complex(v) for v in _numeric_roots(sp.Poly(h, _x), 20)]
    size = 1 + max(abs(v) for v in rough)
    for c in (2, 3, -2, 5, -3):
        vals = [rough[i] + c * rough[j] for i in range(n) for j in range(n) if i != j]
        if min(abs(vals[i] - vals[j]) for i in range(len(vals)) for j in range(i + 1, len(vals))) > 1e-7 * size:
            break
    else:
        return None
    N = n * (n - 1)
    bits = int(sum(math.log2(1 + abs(v)) for v in vals)) + 192   # every coefficient is below prod (1 + |root|)
    if max_work is not None and N * N * bits > max_work:
        return c, None, bits
    dps = int(bits * 0.30103) + 30
    one = 1 << bits
    with mp.workdps(dps):
        r = _refined_roots(h, dps)
        vals = [r[i] + c * r[j] for i in range(n) for j in range(n) if i != j]
        tol = mp.mpf(10) ** (-dps // 2)
        fx = lambda v: int(mp.nint(v * one))                     # noqa: E731
        reals = [v for v in vals if abs(v.imag) < tol]
        upper = [v for v in vals if v.imag >= tol]
        if len(reals) + 2 * len(upper) != N:
            raise RuntimeError("the roots do not pair up under complex conjugation")
        leaves = [[one, -fx(v.real)] for v in reals] + [[one, -fx(2 * v.real), fx(v.real**2 + v.imag**2)] for v in upper]
    while len(leaves) > 1:                                       # product tree, fixed point with `bits` fractional bits
        nxt = []
        for k in range(0, len(leaves) - 1, 2):
            nxt.append([w >> bits for w in _pmul(leaves[k], leaves[k + 1])])
        if len(leaves) % 2:
            nxt.append(leaves[-1])
        leaves = nxt
    out = []
    for w in leaves[0]:
        q = (w + (one >> 1)) >> bits
        if abs(w - (q << bits)) > one >> 64:
            raise RuntimeError("a resolvent coefficient is not an integer")
        out.append(q)
    return c, out, bits


class _Lifted:
    """Arithmetic in W = (Z/m)[t]/(h) for a monic integer polynomial h that is irreducible modulo the prime
    ell, with m a power of ell.  Elements are lists of p integers, lowest degree first."""

    def __init__(self, h: Sequence[int], ell: int):
        self.p = len(h) - 1
        self.ell = ell
        self.high = list(h)                                      # highest degree first
        self.low = list(h[::-1][:-1])                            # t^p = -sum low[j] t^j
        self.dh = [c * (self.p - k) for k, c in enumerate(h[:-1])]

    def mul(self, u, v, m):
        p = self.p
        prod = [0] * (2 * p - 1)
        for i, a in enumerate(u):
            if a:
                for j, b in enumerate(v):
                    prod[i + j] += a * b
        low = self.low
        for i in range(2 * p - 2, p - 1, -1):
            c = prod[i] % m
            if c:
                for j in range(p):
                    prod[i - p + j] -= c * low[j]
        return [w % m for w in prod[:p]]

    def horner(self, coeffs, y, m):
        """coeffs (integers, highest degree first) evaluated at the element y."""
        acc = [coeffs[0] % m] + [0] * (self.p - 1)
        for c in coeffs[1:]:
            acc = self.mul(acc, y, m)
            acc[0] = (acc[0] + c) % m
        return acc

    def compose(self, u, y, m):
        """The element u, read as a polynomial in t, evaluated at the element y."""
        acc = [0] * self.p
        for c in reversed(u):
            acc = self.mul(acc, y, m)
            acc[0] = (acc[0] + c) % m
        return acc

    def lift_root(self, y0, exponent: int):
        """The root of h in W modulo ell^exponent that reduces to y0 modulo ell (Newton's method)."""
        from sympy.polys.galoistools import gf_gcdex, gf_strip
        ell, p = self.ell, self.p
        d0 = self.horner(self.dh, y0, ell)
        hb = gf_from_int_poly(self.high, ell)
        sgcd, _, g = gf_gcdex(gf_strip(d0[::-1]), hb, ell, ZZ)
        if g != [1]:
            raise RuntimeError("the derivative is not invertible")
        inv = ([0] * (p - len(sgcd)) + list(sgcd))[::-1]
        schedule = [exponent]
        while schedule[-1] > 1:
            schedule.append((schedule[-1] + 1) // 2)
        y = list(y0)
        for e in reversed(schedule[:-1]):
            m = ell**e
            hy = self.horner(self.high, y, m)
            step = self.mul(hy, inv, m)
            y = [(a - b) % m for a, b in zip(y, step)]
            dy = self.horner(self.dh, y, m)
            corr = self.mul(dy, inv, m)
            corr = [(-v) % m for v in corr]
            corr[0] = (corr[0] + 2) % m
            inv = self.mul(inv, corr, m)
        return y

    def min_poly(self, e, m):
        """Monic polynomial of degree p over Z/m (highest degree first) that vanishes at e; None if 1, e, ...,
        e^(p-1) are dependent modulo ell."""
        p, ell = self.p, self.ell
        powers, cur = [], [1] + [0] * (p - 1)
        for _ in range(p + 1):
            powers.append(cur)
            cur = self.mul(cur, e, m)
        rows = [[powers[j][i] for j in range(p)] + [(-powers[p][i]) % m] for i in range(p)]
        for col in range(p):
            piv = next((r for r in range(col, p) if rows[r][col] % ell), None)
            if piv is None:
                return None
            rows[col], rows[piv] = rows[piv], rows[col]
            inv = pow(rows[col][col], -1, m)
            rows[col] = [v * inv % m for v in rows[col]]
            pivot = rows[col]
            for r in range(p):
                f = rows[r][col]
                if r != col and f:
                    rows[r] = [(v - f * w) % m for v, w in zip(rows[r], pivot)]
        return [1] + [rows[i][p] for i in range(p - 1, -1, -1)]


def _divides(T: Sequence[int], R: Sequence[int]) -> bool:
    """Does the monic integer polynomial T divide R exactly?  (Coefficients highest degree first.)"""
    r, dt = list(R), len(T) - 1
    for i in range(len(R) - dt):
        q = r[i]
        if q:
            for j in range(1, dt + 1):
                r[i + j] -= q * T[j]
    return not any(r[len(R) - dt:])


def affine_orbit_factor(h: Sequence[int], c: int, R: Sequence[int], candidates: Sequence[int]):
    """Look for a factor of R (see pair_resolvent) of the shape an affine Galois group C_p : C_d gives.

    Modulo a prime ell for which h stays irreducible, the Frobenius element is a p-cycle sigma, and it lifts
    to an automorphism of W = Z_ell[t]/(h).  Label the roots t_k = sigma^k(t).  If the Galois group consists
    of the maps k -> a k + b with a in the subgroup of order d of (Z/p)^x, then the pairs (t_i, t_j) with
    j - i in that subgroup form one orbit, and the product over those k of the minimal polynomials of
    t + c t_k is a factor of R with integer coefficients.  That product is computed modulo a power of ell
    larger than twice any coefficient it could have, read as an integer polynomial, and tested by exact
    division.  The candidates d are tried in turn; returns (d, ell, factor) for the first that works."""
    from sympy.polys.galoistools import gf_pow_mod
    p = len(h) - 1
    rough = [complex(v) for v in _numeric_roots(sp.Poly(h, _x), 20)]
    reach = (1 + abs(c)) * max(abs(v) for v in rough) + 1.001
    for ell in sp.primerange(p + 1, 20000):
        if cycle_type(h, ell) != (p,) or not gf_sqf_p(gf_from_int_poly(list(R), ell), ell, ZZ):
            continue
        break
    else:
        return None
    W = _Lifted(h, ell)
    hb = gf_from_int_poly(list(h), ell)
    frob = gf_pow_mod([1, 0], ell, hb, ell, ZZ)                  # t^ell: the Frobenius image of t modulo ell
    frob = ([0] * (p - len(frob)) + list(frob))[::-1]
    g = sp.primitive_root(p)
    cache = {}
    for d in candidates:
        exponent = int((p * d * math.log2(reach) + 40) / math.log2(ell)) + 2     # ell^exponent > 2 * (largest coefficient)
        m = ell**exponent
        if exponent not in cache:                                # sigma(t), sigma^2(t), ... modulo ell^exponent, on demand
            cache.clear()
            cache[exponent] = {0: [0, 1] + [0] * (p - 2), 1: W.lift_root(frob, exponent)}
        images = cache[exponent]

        def image(k):
            top = max(images)
            while top < k:
                images[top + 1] = W.compose(images[1], images[top], m)
                top += 1
            return images[k]

        T = [1]
        for i in range(d):
            k = pow(g, i * (p - 1) // d, p)
            e = [(u + c * v) % m for u, v in zip(images[0], image(k))]
            mk = W.min_poly(e, m)
            if mk is None:
                T = None
                break
            T = [v % m for v in _pmul(T, mk)]
        if T is None:
            continue
        T = [v - m if v > m // 2 else v for v in T]
        if _divides(T, R):
            return d, ell, T
    return None


def _affine_group(p: int, d: int) -> dict:
    if d == 1:
        return _group(f"C{p}", f"C_{{{p}}}", p, "cyclic group")
    if d == 2:
        return _group(f"D{p}", f"D_{{{p}}}", 2 * p, "dihedral group")
    return _group(f"F{p * d}", rf"C_{{{p}}} \rtimes C_{{{d}}}", p * d, f"Frobenius group of order {p * d}")


def _lagrange_recipe(p: int) -> list:
    return [{"text": f"The roots can be written with radicals. Label them $x_0, \\dots, x_{{{p - 1}}}$ so that a symmetry of "
                     f"order ${p}$ shifts the labels by one. With $\\zeta = e^{{2\\pi i/{p}}}$, the ${p}$-th powers of the "
                     f"numbers $r_j = \\sum_k \\zeta^{{jk}} x_k$ lie in a field of degree dividing ${p - 1}$ over "
                     "$\\mathbb{Q}(\\zeta)$, and"},
            {"tex": rf"x_k = \frac{{1}}{{{p}}}\sum_{{j=0}}^{{{p - 1}}} \zeta^{{-jk}}\, r_j"},
            {"text": "This tool does not write the formula out in this degree."}]


def _try_burnside(poly: sp.Poly, a: Sequence[int], scan: _Scan):
    """(Finding or None, status).  With no verdict, status says why: "full" (the elements seen leave only the
    whole of AGL(1, p) as a solvable candidate, and that group is doubly transitive), "open" (no smaller
    candidate passed the test), "heavy" (the computation would take too long) or "skipped" (degree too large)."""
    p = scan.n
    if p > BURNSIDE_MAX_PRIME:
        return None, "skipped"
    # an element with one fixed root and cycles of length m lies in a point stabiliser, whose order d it divides
    m0 = _lcm([t[0] for t in scan.counts if t[-1] == 1 and t[0] != 1] or [1])
    candidates = [d for d in sp.divisors(p - 1) if d % m0 == 0 and d < p - 1]
    if not candidates:
        return None, "full"
    h = _monic_model(a)
    built = pair_resolvent(h, BURNSIDE_BUILD)
    if built is None or built[1] is None:
        return None, "heavy"
    c, R, bits = built
    # lifting costs about d^2 p^4 times the size of one root; leave out candidates that would take too long
    cheap = [d for d in candidates if d * d * p**4 * bits / (p * (p - 1)) <= BURNSIDE_LIFT]
    found = affine_orbit_factor(h, c, R, cheap) if cheap else None
    if found is None:
        return None, "open" if cheap == candidates else "heavy"
    d, ell, F = found
    model = " (for the model of $f$ with leading coefficient 1)" if a[0] != 1 else ""
    N = p * (p - 1)
    group = _affine_group(p, d)
    smaller = [k for k in candidates if k < d]
    steps = [{"title": "Irreducible, of prime degree", "body":
              "$f$ does not factor over the rationals" + (f" (it is already irreducible {_at(scan.full[0])})" if scan.full else "")
              + f", and its degree ${p}$ is prime."},
             {"title": "Ordered pairs of roots", "body":
              f"Form the polynomial $R$ of degree ${p} \\cdot {p - 1} = {N}$ whose roots are the numbers $x_i {_signed(c)}\\,x_j$ "
              f"for all ordered pairs of different roots of $f$. Its coefficients are integers{model}, and its roots are "
              f"all different. $R$ has a factor of degree ${len(F) - 1}$ with integer coefficients. The factor was computed "
              f"${ell}$-adically, from the roots of $f$ in the unramified extension of $\\mathbb{{Q}}_{{{ell}}}$ of degree ${p}$, "
              "and confirmed by exact division."},
             {"title": "Burnside's theorem", "body":
              "A transitive permutation group of prime degree is either doubly transitive or solvable (Burnside, 1911). "
              "Doubly transitive means that every ordered pair of roots can be carried to every other, which would make "
              "$R$ irreducible. It is not, so the Galois group is solvable."},
             {"title": "The shape of the group", "body":
              f"A solvable transitive group of prime degree $p$ lies in the affine group $\\mathrm{{AGL}}(1, p)$ of maps "
              f"$k \\mapsto ak + b$ modulo $p$ (Galois): it is $C_{{{p}}} \\rtimes C_d$, where $d$ divides ${p - 1}$ and is the "
              f"number of symmetries that fix a given root. The roots of the factor found are the pairs whose labels differ "
              f"by an element of the subgroup of order ${d}$ of the non-zero residues, so $d$ divides ${d}$."
              + (f" The elements seen modulo primes show that $d$ is a multiple of ${m0}$." if m0 > 1 else "")
              + (" The same test fails for $d = " + ", ".join(map(str, smaller)) + "$." if smaller else "")
              + f" So $d = {d}$ and the group is ${group['latex']}$, of order ${p * d}$."}]
    return Finding(poly, "solvable", "burnside",
                   f"The degree ${p}$ is prime, and the symmetries of the roots do not carry every ordered pair of roots to "
                   f"every other. By a theorem of Burnside the Galois group is then solvable: it is ${group['latex']}$, a "
                   f"group of affine maps $k \\mapsto ak + b$ modulo ${p}$.",
                   group=group, steps=steps, recipe=_lagrange_recipe(p)), ""


# --------------------------------------------------------------------------
# One irreducible polynomial
# --------------------------------------------------------------------------
def _evidence(scan: _Scan) -> dict:
    top = scan.counts.most_common(8)
    return {"primes": int(scan.seen), "largest_prime": int(scan.largest_prime) if scan.largest_prime else None,
            "types": [{"degrees": _degrees_text(t), "count": c} for t, c in top],
            "distinct": len(scan.counts),
            "primitive": scan.primitive,
            "max_order": max((_lcm(t) for t in scan.counts), default=1)}


def _undecided(poly: sp.Poly, a: Sequence[int], scan: _Scan, earlier: Optional[Finding], status: str = "") -> Finding:
    n = scan.n
    ev = _evidence(scan)
    pk = _prime_power(n)
    steps = [{"title": "Irreducible", "body": "$f$ does not factor over the rationals, so there is no smaller equation to solve first."}]
    if earlier is not None:
        steps += earlier.steps
    steps.append({"title": "No special shape", "body":
                  "The polynomial is not a pure equation, a De Moivre equation or a cyclotomic polynomial"
                  + ("." if earlier is not None else ", it is not a composition of smaller polynomials, and it is not reciprocal.")})
    if earlier is not None:
        summary = earlier.summary
    elif sp.isprime(n):
        p = n
        steps.append({"title": "Prime degree", "body":
                      f"The factor degrees of $f$ modulo {ev['primes']} primes are all of the kinds a solvable group of degree "
                      f"${p}$ allows: a single cycle of length ${p}$, or one fixed root with the rest in cycles of equal length. "
                      "A group that is not solvable would show another pattern for a good share of the primes, so the "
                      "group is very probably solvable."})
        if status in ("open", "full"):
            steps.append({"title": "Why this is not a proof", "body":
                          "Burnside's theorem proves solvability when some ordered pair of roots cannot be carried to some "
                          "other. " + (
                              f"Here the elements found fix one root and have orders with least common multiple ${p - 1}$. So if "
                              f"the group is solvable, it is the whole affine group $\\mathrm{{AGL}}(1, {p})$ of order "
                              f"${p * (p - 1)}$, and that group does carry every ordered pair to every other."
                              if status == "full" else
                              f"Here no proper subgroup of the affine group $\\mathrm{{AGL}}(1, {p})$ passed that test, which "
                              "leaves the whole affine group, and it carries every ordered pair to every other.")
                          + " Proving that the Galois group is no larger than the affine group needs a resolvent with "
                          f"$({p} - 2)! = {math.factorial(p - 2):,}$ values, which is out of reach here."})
            summary = (f"Undecided, but very probably solvable. Every factorisation modulo a prime that was tried fits the "
                       f"affine group $\\mathrm{{AGL}}(1, {p})$ of order ${p * (p - 1)}$, which is solvable. Proving that the "
                       "Galois group is no larger than that is beyond the general tests used above degree 10.")
        else:
            steps.append({"title": "Why this is not a proof", "body":
                          "Factor degrees modulo primes can show that a group is large, never that it is small. The test "
                          "that proves solvability in prime degree, Burnside's theorem applied to pairs of roots, "
                          + (f"is only run up to degree ${BURNSIDE_MAX_PRIME}$." if status == "skipped" else
                             "was not run to the end: for a polynomial of this degree with coefficients this large it "
                             "takes too long.")})
            summary = ("Undecided, but very probably solvable. Every factorisation modulo a prime that was tried fits a "
                       f"group of affine maps modulo ${p}$, which is solvable. That is evidence, not a proof.")
    elif scan.primitive and pk:
        p, k = pk
        steps.append(_primitive_step(scan))
        steps.append({"title": "Where the argument stops", "body":
                      f"The group is primitive and ${n} = {p}^{{{k}}}$ is a prime power, so it could be a solvable group of "
                      f"affine maps of $\\mathbb{{F}}_{{{p}}}^{{{k}}}$. No element found contradicts that, and none proves it."})
        summary = (f"Undecided. The Galois group is primitive, and every factorisation modulo a prime that was tried is "
                   f"consistent with a solvable group of affine maps on ${p}^{{{k}}}$ points. That is evidence, not a proof.")
    else:
        open_blocks = [b for b, v in scan.blocks.items() if v is None]
        steps.append({"title": "Where the argument stops", "body":
                      f"The factor degrees of $f$ modulo {ev['primes']} primes never rule out that the symmetries preserve a "
                      "division of the roots into blocks of size " + ", ".join(f"${b}$" for b in open_blocks) + ". Groups "
                      "of that kind can be solvable or not, and telling them apart needs the full subgroup analysis "
                      "that this tool only has for degrees up to 10."})
        summary = (f"Undecided. The Galois group very probably preserves a division of the ${n}$ roots into blocks, and none "
                   "of the general arguments applies to it. It may or may not be solvable.")
    return Finding(poly, "undecided", "none" if earlier is None else earlier.method, summary, steps=steps,
                   links=earlier.links if earlier is not None else [], evidence=ev)


def analyze(poly: sp.Poly, depth: int = 0) -> Finding:
    """Decide, if possible, whether an irreducible polynomial over Q is solvable by radicals."""
    n = poly.degree()
    if n <= 10:
        return _small(poly)
    a = _primitive_integer(poly)
    found = _try_cyclotomic(poly, a) or _try_dickson(poly)
    if found:
        return found
    earlier = None
    for attempt in (_try_tower, _try_reciprocal):
        found = attempt(poly, depth)
        if found and found.verdict != "undecided":
            return found
        earlier = earlier or found
    if earlier is not None:                              # blocks are certain: the primitive tests cannot apply
        scan = scan_primes(a, limit=40, seconds=2.0)
        return _undecided(poly, a, scan, earlier)
    scan = scan_primes(a)
    found = _try_primitive(poly, a, scan)
    if found:
        return found
    status = ""
    if sp.isprime(n):
        found, status = _try_burnside(poly, a, scan)
        if found:
            return found
    return _undecided(poly, a, scan, None, status)


# --------------------------------------------------------------------------
# Public entry point
# --------------------------------------------------------------------------
def _to_rational(c):
    try:
        return sp.Rational(str(c))
    except (TypeError, ValueError) as exc:
        raise ValueError(f"not a rational number: {c!r}") from exc


def solve_general(coeffs: Sequence) -> GeneralResult:
    """Analyse a polynomial of degree 11 to MAX_DEGREE with rational coefficients, highest degree first."""
    q = [_to_rational(c) for c in coeffs]
    n = len(q) - 1
    if q[0] == 0:
        raise ValueError(f"leading coefficient is zero: the degree is not {n}")
    if not 11 <= n <= MAX_DEGREE:
        raise ValueError(f"expected a polynomial of degree 11 to {MAX_DEGREE}")
    poly = sp.Poly(q, _x, domain="QQ")
    _, factors = poly.factor_list()
    factors.sort(key=lambda fm: (fm[0].degree(), [abs(c) for c in fm[0].all_coeffs()]))
    irreducible = len(factors) == 1 and factors[0][1] == 1
    parts = [analyze(f) for f, _ in factors]
    if any(p.verdict == "unsolvable" for p in parts):
        verdict = "unsolvable"
    elif all(p.verdict == "solvable" for p in parts):
        verdict = "solvable"
    else:
        verdict = "undecided"
    numeric = []
    for f, m in factors:
        vals = _numeric_roots(f, 30)
        vals = [sp.re(v) if abs(sp.im(v)) < sp.Float("1e-25") else v for v in vals]
        numeric += [v for v in vals for _ in range(m)]
    real = int(sum(m * f.count_roots() for f, m in factors))
    res = GeneralResult(coeffs=q, poly=poly, irreducible=irreducible, factors=factors, parts=parts, verdict=verdict,
                        numeric_roots=numeric, real_root_count=real)
    if not irreducible:
        degs = " * ".join(str(f.degree()) + (f"^{m}" if m > 1 else "") for f, m in factors)
        res.notes.append(f"Reducible over Q (factor degrees {degs}).")
    return res


def report(res: GeneralResult) -> str:
    lines = [f"f(x) = {res.poly.as_expr()}", f"degree {res.degree}, verdict: {res.verdict.upper()}"]
    lines += res.notes
    for part in res.parts:
        head = f"  degree {part.degree}: {part.verdict}" + (f", group {part.group['name']}" if part.group else "")
        lines.append(head + f"  [{part.method}]")
        lines.append("    " + part.summary.replace("$", ""))
        for item in part.recipe:
            lines.append("    " + (item.get("tex") or item.get("text", "")).replace("$", ""))
    return "\n".join(lines)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Solvable by radicals? Degrees 11 and up, when a general argument decides it.")
    ap.add_argument("coeffs", nargs="+", help="coefficients, highest degree first")
    args = ap.parse_args(argv)
    try:
        res = solve_general(args.coeffs)
    except ValueError as exc:
        ap.error(str(exc))
    print(report(res))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

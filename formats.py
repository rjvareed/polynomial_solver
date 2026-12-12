"""Exact representations of the roots that exist for every quintic, solvable or not.

* RootOf: each root named as the k-th root of f, pinned down by a certified
  isolating interval (real roots) or rectangle (non-real roots) with rational
  endpoints, computed in exact arithmetic by SymPy's root isolation.
* Decimals to any requested number of digits.
* For quintics of the form x^5 + p x + q (Bring-Jerrard form): one root as a
  generalised hypergeometric function, and, when p > 0, as a Bring radical.
  Both are evaluated and checked against the polynomial before being reported.
"""
from __future__ import annotations

import mpmath as mp
import sympy as sp

_x = sp.Symbol("x")
L = sp.latex
MAX_DIGITS = 2000


def _frac(q) -> str:
    q = sp.Rational(q)
    if q.q == 1:
        return str(q.p)
    return (r"-" if q < 0 else "") + rf"\tfrac{{{abs(q.p)}}}{{{q.q}}}"


def _decimal(v, digits: int) -> str:
    zero = sp.Float(10) ** (-(digits - 2))
    re, im = sp.re(v), sp.im(v)
    re_text = "0" if abs(re) < zero else str(sp.Float(re, digits))
    if abs(im) < zero:
        return re_text
    im_text = f"{sp.Float(abs(im), digits)} i"
    return ("-" if im < 0 else "") + im_text if re_text == "0" else f"{re_text} {'+' if im > 0 else '-'} {im_text}"


def _boxes(poly: sp.Poly, eps):
    """Isolating boxes for all distinct roots, with multiplicities.  SymPy isolates
    non-real roots only for square-free input, so each square-free factor is done
    separately."""
    reals, complexes = [], []
    for part, mult in poly.sqf_list()[1]:
        r, c = part.intervals(all=True, eps=eps)
        reals += [(a, b, mult) for (a, b), _ in r]
        complexes += [(sp.re(lo), sp.re(hi), sp.im(lo), sp.im(hi), mult) for (lo, hi), _ in c]
    return reals, complexes


def _disjoint(reals, complexes) -> bool:
    spans = sorted((a, b) for a, b, _ in reals)
    if any(spans[i][1] >= spans[i + 1][0] for i in range(len(spans) - 1)):
        return False
    for i, p in enumerate(complexes):
        for q in complexes[i + 1:]:
            if p[0] <= q[1] and q[0] <= p[1] and p[2] <= q[3] and q[2] <= p[3]:
                return False
    return True


def _isolate(poly: sp.Poly, digits: int):
    eps = sp.Rational(1, 10**4)
    reals, complexes = _boxes(poly, eps)
    while not _disjoint(reals, complexes):
        eps /= 1000
        reals, complexes = _boxes(poly, eps)
    reals.sort(key=lambda t: t[0])
    complexes.sort(key=lambda t: (t[0], abs(t[2] + t[3]), t[2]))
    approx = list(poly.sqf_part().nroots(n=digits + 10, maxsteps=5000))
    tiny = sp.Float(10) ** (-(digits // 2 + 5))
    out, k = [], 0

    def take(pred):
        hits = [v for v in approx if pred(v)]
        if len(hits) != 1:
            raise RuntimeError("root isolation and numerical roots disagree")
        approx.remove(hits[0])
        return hits[0]

    for a, b, m in reals:
        v = take(lambda z: abs(sp.im(z)) < tiny and a - tiny <= sp.re(z) <= b + tiny)
        box = f"x = {_frac(a)}" if a == b else rf"{_frac(a)} \le x \le {_frac(b)}"
        out.append({"index": k, "multiplicity": m, "real": True, "interval": box, "decimal": _decimal(sp.re(v), digits)})
        k += 1
    for a, b, c, d, m in complexes:
        v = take(lambda z: a - tiny <= sp.re(z) <= b + tiny and c - tiny <= sp.im(z) <= d + tiny)
        box = (rf"{_frac(a)} \le \operatorname{{Re}} x \le {_frac(b)},\quad "
               rf"{_frac(c)} \le \operatorname{{Im}} x \le {_frac(d)}")
        out.append({"index": k, "multiplicity": m, "real": False, "interval": box, "decimal": _decimal(v, digits)})
        k += 1
    return out


def _mpq(q) -> mp.mpf:
    q = sp.Rational(q)
    return mp.mpf(int(q.p)) / int(q.q)


def _special_functions(q):
    """Hypergeometric and Bring-radical forms for a5 x^5 + a1 x + a0 (a1, a0 non-zero)."""
    info = {"trinomial": False, "hypergeometric": None, "bring": None, "reason": None}
    if len(q) != 6:
        info["reason"] = "offered for quintics only"
        return info
    if any(c != 0 for c in q[1:4]):
        info["reason"] = "the polynomial has x⁴, x³ or x² terms, so it is not in the form x⁵ + px + q"
        return info
    if q[4] == 0 or q[5] == 0:
        info["reason"] = "the polynomial is x⁵ + q or has the root 0, so no special function is needed"
        return info
    info["trinomial"] = True
    p, c = q[4] / q[0], q[5] / q[0]
    info["p"], info["q"] = L(p), L(c)
    z = -3125 * c**4 / (256 * p**5)
    with mp.workdps(60):
        pf, cf = _mpq(p), _mpq(c)
        scale = 1 + abs(pf) + abs(cf)
        try:
            fifth = [mp.mpf(k) / 5 for k in (1, 2, 3, 4)]
            val = -(cf / pf) * mp.hyper(fifth, [mp.mpf(1) / 2, mp.mpf(3) / 4, mp.mpf(5) / 4], _mpq(z))
            if abs(val**5 + pf * val + cf) < mp.mpf(10) ** -35 * scale * (1 + abs(val)) ** 5:
                text = mp.nstr(val.real, 30) if abs(mp.im(val)) < mp.mpf(10) ** -40 else (
                    f"{mp.nstr(val.real, 30)} {'+' if val.imag > 0 else '-'} {mp.nstr(abs(val.imag), 30)} i")
                info["hypergeometric"] = {
                    "latex": (rf"x = {L(-c / p)}\;{{}}_4F_3\!\left(\tfrac15,\tfrac25,\tfrac35,\tfrac45;\ "
                              rf"\tfrac12,\tfrac34,\tfrac54;\ {L(z)}\right)"),
                    "value": text,
                    "inside_disc": bool(abs(z) < 1),
                }
        except Exception:                                  # noqa: BLE001 - simply not offered
            pass
        if p > 0:
            arg = c * p ** sp.Rational(-5, 4)
            a = _mpq(c) / pf ** (mp.mpf(5) / 4)
            t = mp.findroot(lambda u: u**5 + u + a, -a / (1 + abs(a)) if a else 0, tol=mp.mpf(10) ** -50, maxsteps=200)
            val = pf ** (mp.mpf(1) / 4) * t
            if abs(val**5 + pf * val + cf) < mp.mpf(10) ** -35 * scale * (1 + abs(val)) ** 5:
                lead = "" if p == 1 else L(sp.root(p, 4)) + r"\;"
                info["bring"] = {"latex": rf"x = {lead}\operatorname{{BR}}\!\left({L(sp.nsimplify(arg))}\right)",
                                 "value": mp.nstr(val, 30)}
        else:
            info["bring_reason"] = "p is negative, so the Bring radical would need a complex argument"
    return info


def exact_formats(coeffs, digits: int = 50) -> dict:
    digits = max(10, min(int(digits), MAX_DIGITS))
    q = [sp.Rational(c) for c in coeffs]
    poly = sp.Poly(q, _x, domain="QQ")
    return {
        "polynomial": L(poly.as_expr()),
        "digits": digits,
        "roots": _isolate(poly, digits),
        "special": _special_functions(q),
    }

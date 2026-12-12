"""Polynomial-specific proofs of the solver's verdict.

build_proof(res) returns a list of steps, each {"title": ..., "body": ...} where
the body is prose with inline LaTeX between dollar signs.  Every step is
checked for the polynomial at hand before it is stated: Eisenstein primes are
tested, factorisations modulo p are computed, the number of real roots comes
from Sturm's theorem, and so on.  The proof picked is the most elementary one
that applies.
"""
from __future__ import annotations

from math import gcd, isqrt

import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_ddf_zassenhaus, gf_from_int_poly, gf_monic, gf_sqf_p

_x = sp.Symbol("x")
L = sp.latex

ORDER = {"C5": 5, "D5": 10, "F20": 20, "A5": 60, "S5": 120}
GROUP_TEX = {"C5": "C_5", "D5": "D_5", "F20": "F_{20}", "A5": "A_5", "S5": "S_5"}
GALOIS = ("A polynomial is solvable by radicals exactly when its Galois group is a solvable group "
          "(Galois's theorem).")


# --------------------------------------------------------------------------
# exact ingredients
# --------------------------------------------------------------------------
def integer_model(coeffs):
    """Primitive integer coefficients (positive leading coefficient) with the same roots."""
    den = sp.ilcm(*[sp.Rational(c).q for c in coeffs])
    a = [int(sp.Rational(c) * den) for c in coeffs]
    g = gcd(*a)
    a = [v // g for v in a]
    return [-v for v in a] if a[0] < 0 else a


def cycle_pattern(a, p):
    """Degrees of the irreducible factors of a mod p, or None if p divides the
    leading coefficient or the reduction has a repeated factor."""
    if a[0] % p == 0:
        return None
    g = gf_monic(gf_from_int_poly(a, p), p, ZZ)[1]
    if not gf_sqf_p(g, p, ZZ):
        return None
    out = []
    for h, d in gf_ddf_zassenhaus(g, p, ZZ):
        out += [d] * ((len(h) - 1) // d)
    return tuple(sorted(out, reverse=True))


def mod_factorisation(a, p) -> str:
    """LaTeX of the factorisation of a modulo p, with coefficients in 0..p-1."""
    lc, factors = sp.Poly(a, _x, domain=sp.GF(p, symmetric=False)).factor_list()
    factors = sorted(factors, key=lambda fm: (fm[0].degree(), str(fm[0].as_expr())))
    parts = [] if lc == 1 else [str(int(lc))]
    for f, m in factors:
        body = rf"\left({L(f.as_expr())}\right)"
        parts.append(body if m == 1 else f"{body}^{{{m}}}")
    return r"\,".join(parts)


def eisenstein(a):
    """(p, shift, coefficients of f(x + shift)) if Eisenstein applies after a small shift."""
    base = sp.Poly(a, _x)
    for c in (0, 1, -1, 2, -2, 3, -3):
        g = [int(v) for v in base.shift(c).all_coeffs()]
        common = gcd(*g[1:])
        if common in (0, 1):
            continue
        for p in sp.primefactors(common):
            if g[0] % p and g[-1] % (p * p):
                return p, c, g
    return None


def find_prime(a, disc, wanted, limit=1000):
    """Smallest prime p (not dividing the leading coefficient or the discriminant)
    whose factorisation pattern is in ``wanted``; returns (p, pattern) or None."""
    for p in sp.primerange(2, limit):
        if a[0] % p == 0 or disc % p == 0:
            continue
        pat = cycle_pattern(a, p)
        if pat in wanted:
            return p, pat
    return None


def _is_square(n: int) -> bool:
    return n >= 0 and isqrt(n) ** 2 == n


def _degrees(pattern) -> str:
    return ", ".join(str(d) for d in pattern)


# --------------------------------------------------------------------------
# proof assembly
# --------------------------------------------------------------------------
def _irreducibility(a, disc):
    F = L(sp.Poly(a, _x).as_expr())
    eis = eisenstein(a)
    tail = (" Consequently the Galois group $G$ permutes the five roots transitively, so $5$ divides $|G|$ "
            "and, by Cauchy's theorem, $G$ contains an element of order 5, which must be a 5-cycle.")
    if eis:
        p, c, g = eis
        if c == 0:
            body = (f"Every coefficient of $f$ other than the leading one is divisible by ${p}$, the leading "
                    f"coefficient is not, and the constant term ${a[-1]}$ is not divisible by ${p}^2 = {p * p}$. "
                    f"By Eisenstein's criterion with $p = {p}$, $f$ is irreducible over $\\mathbb{{Q}}$.")
        else:
            shift = f"x {'+' if c > 0 else '-'} {abs(c)}"
            body = (f"Substituting $x \\mapsto {shift}$ gives $g(x) = f({shift}) = {L(sp.Poly(g, _x).as_expr())}$. "
                    f"Every coefficient of $g$ other than the leading one is divisible by ${p}$, the leading coefficient "
                    f"is not, and the constant term ${g[-1]}$ is not divisible by ${p * p}$. By Eisenstein's criterion "
                    f"with $p = {p}$, $g$ is irreducible, and therefore so is $f$.")
        return {"title": f"Irreducibility (Eisenstein, p = {p})", "body": body + tail}
    hit = find_prime(a, disc, {(5,)})
    if hit:
        p = hit[0]
        body = (f"Reduce the coefficients modulo ${p}$. Over the field $\\mathbb{{F}}_{{{p}}}$ the polynomial "
                f"${F}$ has no root and no quadratic factor, so it is irreducible there. A factorisation of $f$ "
                f"over $\\mathbb{{Q}}$ would reduce to a factorisation modulo ${p}$ (the leading coefficient is not "
                f"divisible by ${p}$), so $f$ is irreducible over $\\mathbb{{Q}}$.")
        return {"title": f"Irreducibility (reduction modulo {p})", "body": body + tail}
    return {"title": "Irreducibility",
            "body": "Exact factorisation over $\\mathbb{Q}$ shows that $f$ has no rational root and no quadratic "
                    "factor, so it is irreducible." + tail}


def _not_solvable_steps(res, a, disc):
    steps = [_irreducibility(a, disc)]
    real = res.real_root_count
    galois_s5 = {"title": "S₅ is not a solvable group",
                 "body": "The only normal subgroups of $S_5$ are $1$, $A_5$ and $S_5$. Since $A_5$ is simple and "
                         "non-abelian, $S_5$ has no chain of normal subgroups with abelian quotients."}
    final = {"title": "Conclusion",
             "body": GALOIS + " The Galois group of $f$ is not solvable, so no root of $f$ can be written using "
                     "the coefficients, the four arithmetic operations and $n$-th roots."}

    if res.galois_group == "S5":
        if real == 3:
            approx = ",\\; ".join(L(sp.N(v, 5)) for v in res.numeric_roots if sp.im(v) == 0)
            steps.append({"title": "Complex conjugation gives a transposition",
                          "body": f"By Sturm's theorem $f$ has exactly three real roots (near ${approx}$), so its "
                                  "other two roots are a pair of complex conjugates. Complex conjugation maps the "
                                  "splitting field to itself, fixes the three real roots and exchanges the other two: "
                                  "$G$ contains a transposition."})
        else:
            hit = find_prime(a, disc, {(2, 1, 1, 1), (3, 2)})
            if not hit:
                return _resolvent_route(res, a, disc, steps, galois_s5, final)
            p, pat = hit
            how = ("$G$ contains a transposition." if pat == (2, 1, 1, 1) else
                   "$G$ contains a 3-cycle times a disjoint 2-cycle, and the cube of that element is a transposition.")
            steps.append({"title": f"Reduction modulo {p} gives a transposition",
                          "body": f"The prime ${p}$ does not divide the discriminant, and "
                                  f"$$f \\equiv {mod_factorisation(a, p)} \\pmod{{{p}}}$$ with irreducible factors of "
                                  f"degrees ${_degrees(pat)}$. By Dedekind's theorem $G$ contains a permutation of the "
                                  f"roots with that cycle type, so {how}"})
        steps.append({"title": "A 5-cycle and a transposition generate S₅",
                      "body": "Because 5 is prime, a subgroup of $S_5$ that contains a 5-cycle and a transposition "
                              "is all of $S_5$. Hence $G = S_5$, of order 120."})
        return steps + [galois_s5, final]

    # A5
    root = isqrt(disc)
    steps.append({"title": "The discriminant is a perfect square",
                  "body": f"The discriminant is $D = {disc} = {root}^2$. Its square root "
                          "$\\prod_{i<j}(x_i - x_j)$ is then rational, so every element of $G$ fixes it; an odd "
                          "permutation would change its sign. Hence $G \\subseteq A_5$."})
    hit = find_prime(a, disc, {(3, 1, 1)})
    if not hit:
        return _resolvent_route(res, a, disc, steps, None, final)
    p, pat = hit
    steps.append({"title": f"Reduction modulo {p} gives a 3-cycle",
                  "body": f"The prime ${p}$ does not divide $D$, and $$f \\equiv {mod_factorisation(a, p)} "
                          f"\\pmod{{{p}}}$$ with irreducible factors of degrees ${_degrees(pat)}$. By Dedekind's "
                          "theorem $G$ contains a 3-cycle."})
    steps.append({"title": "The group is A₅",
                  "body": "$|G|$ is divisible by 5 and by 3, hence by 15. Every proper subgroup of $A_5$ has order "
                          "at most 12, so $G = A_5$, of order 60."})
    steps.append({"title": "A₅ is not a solvable group",
                  "body": "$A_5$ is simple and non-abelian: it has no normal subgroups besides $1$ and itself, so "
                          "it has no chain of normal subgroups with abelian quotients."})
    return steps + [final]


def _resolvent_text(res):
    model = "f" if res.scale == 1 else f"h(y) = {res.scale}^4 f(y/{res.scale})"
    roots = ("the roots" if res.scale == 1 else f"the roots $y_i = {res.scale}\\,x_i$ of the monic integer polynomial ${model}$")
    extra = "" if res.resolvent_transform == "y" else (
        f" (computed for the transformed roots $t_i = \\varphi(y_i)$ with $\\varphi(y) = {res.resolvent_transform}$)")
    return (f"Number {roots} $y_0,\\dots,y_4$ and put $$\\theta = \\sum_{{i=0}}^{{4}} y_i^2\\,"
            "(y_{i+1}y_{i-1} + y_{i+2}y_{i-2})\\qquad(\\text{indices mod }5).$$ The permutations that fix $\\theta$ "
            "form a copy of the Frobenius group $F_{20}$ (the maps $i \\mapsto ai+b$), so $\\theta$ takes six values "
            f"under $S_5$. They are the roots of the sextic resolvent{extra} $$R(X) = {L(res.resolvent.as_expr())},$$ "
            "whose coefficients are integers.")


def _resolvent_route(res, a, disc, steps, galois_s5, final):
    steps.append({"title": "The sextic resolvent has no rational root",
                  "body": _resolvent_text(res) + " A rational root of $R$ would be an integer dividing its constant "
                          "term, and none of those is a root. If $G$ were contained in a conjugate of $F_{20}$ it "
                          "would fix one of the six values of $\\theta$, making it rational. So $G$ is not contained "
                          "in $F_{20}$, and the only other transitive subgroups of $S_5$ are $A_5$ and $S_5$."})
    if res.galois_group == "S5":
        steps.append({"title": "The group is S₅",
                      "body": f"The discriminant $D = {disc}$ is not a perfect square, so $G$ contains an odd "
                              "permutation. Hence $G = S_5$."})
        return steps + [galois_s5, final]
    steps.append({"title": "The group is A₅, which is not solvable",
                  "body": "The discriminant is a perfect square, so $G \\subseteq A_5$; hence $G = A_5$, which is "
                          "simple and non-abelian."})
    return steps + [final]


def _solvable_steps(res, a, disc):
    steps = [_irreducibility(a, disc)]
    n = res.resolvent_root
    steps.append({"title": "The sextic resolvent has a rational root",
                  "body": _resolvent_text(res) + f" Here $R({n}) = 0$, and ${n}$ is a simple root. Every element of "
                          f"$G$ fixes the rational number $\\theta = {n}$, and because the root is simple only one "
                          "of the six conjugates of $F_{20}$ does so. Hence $G \\subseteq F_{20}$ for this numbering "
                          "of the roots."})
    g = res.galois_group
    if g == "F20":
        steps.append({"title": "The group is F₂₀",
                      "body": f"The discriminant $D = {disc}$ is not a perfect square, so $G$ contains an odd "
                              "permutation. The transitive subgroups of $F_{20}$ are $C_5$, $D_5$ and $F_{20}$, and "
                              "the first two consist of even permutations. Hence $G = F_{20}$, of order 20."})
    else:
        body = (f"The discriminant is $D = {disc} = {isqrt(disc)}^2$, a perfect square, so every element of $G$ is "
                "an even permutation: $G \\subseteq F_{20} \\cap A_5 = D_5$. ")
        if res.real_root_count == 1:
            body += ("Since $f$ has non-real roots, complex conjugation is an element of $G$ of order 2, and $C_5$ "
                     "has no such element. Hence $G = D_5$, of order 10.")
        else:
            ds = res.delta_square
            pre = ("With the roots numbered as above, let $A = \\sum y_i^2 y_{i+1}$ and $B = \\sum y_i^2 y_{i-1}$. "
                   "Rotations fix $A$ and $B$ and reflections swap them, so $\\delta = A - B$ is fixed by $C_5$ and "
                   f"negated by every reflection. Here $\\delta^2 = {ds}$")
            if res.delta_transform != "y":
                pre = pre.replace("let $A", "replace each $y_i$ by $" + res.delta_transform.replace("y", "y_i")
                                  + "$ and let $A")
            if g == "C5":
                body += pre + (f"$ = {isqrt(ds)}^2$, so $\\delta = \\pm{isqrt(ds)}$ is a non-zero rational number. "
                               "A reflection in $G$ would send it to $-\\delta \\ne \\delta$, which is impossible for "
                               "a rational number. So $G$ contains no reflection: $G = C_5$, of order 5.")
            else:
                body += pre + (", which is not a perfect square, so $\\delta$ is irrational and some element of "
                               "$G$ moves it. $C_5$ fixes $\\delta$, so $G \\ne C_5$: $G = D_5$, of order 10.")
        steps.append({"title": f"The group is {'C₅' if g == 'C5' else 'D₅'}", "body": body})
    chain = {"C5": "$C_5$ is cyclic, hence abelian, hence solvable.",
             "D5": "$D_5 \\triangleright C_5 \\triangleright 1$ is a chain of normal subgroups with quotients "
                   "$C_2$ and $C_5$, both abelian.",
             "F20": "$F_{20} \\triangleright D_5 \\triangleright C_5 \\triangleright 1$ is a chain in which each "
                    "group is normal in the previous one, with quotients $C_2$, $C_2$ and $C_5$, all abelian."}[g]
    steps.append({"title": "The group is solvable", "body": chain})
    quotient = {"C5": "the fifth roots of unity", "D5": "one square root", "F20": "a square root of a square root"}[g]
    steps.append({"title": "Conclusion",
                  "body": GALOIS + " So the roots of $f$ are expressible by radicals, and the formula above does "
                          f"it explicitly: the quotient $G/C_5$ accounts for {quotient} inside the radicands, and "
                          "the normal subgroup $C_5$ for the fifth roots $\\rho_j$, which are the Lagrange "
                          "resolvents $\\sum_i \\zeta^{ij} y_i$ of the roots."})
    return steps


def _reducible_steps(res):
    lc = res.poly.LC() / sp.Mul(*[f.LC() ** m for f, m in res.factors])
    parts = [] if lc == 1 else [L(lc)]
    for f, m in res.factors:
        body = rf"\left({L(f.as_expr())}\right)" if f.as_expr().is_Add else L(f.as_expr())
        parts.append(body if m == 1 else f"{body}^{{{m}}}")
    degrees = sorted({f.degree() for f, _ in res.factors}, reverse=True)
    top = degrees[0]
    series = {1: "Its roots are rational.",
              2: "Quadratics are solved by the quadratic formula.",
              3: "$S_3 \\triangleright A_3 \\triangleright 1$ has abelian quotients $C_2$, $C_3$.",
              4: "$S_4 \\triangleright A_4 \\triangleright V_4 \\triangleright 1$ has abelian quotients "
                 "$C_2$, $C_3$, $C_2 \\times C_2$."}[top]
    return [
        {"title": "Factorisation over the rationals",
         "body": f"$$f(x) = {r'\,'.join(parts)}.$$ Expanding the right-hand side confirms it, and each factor is "
                 "irreducible over $\\mathbb{Q}$."},
        {"title": "Every factor has a solvable Galois group",
         "body": f"The factors have degree at most ${top}$, so the Galois group of each one is a subgroup of "
                 f"$S_{{{top}}}$, which is solvable. {series} Subgroups of solvable groups are solvable."},
        {"title": "Conclusion",
         "body": GALOIS + " Each factor is solvable by radicals, so every root of $f$ is a radical expression; "
                 "they are listed above, obtained from the quadratic, Cardano and Ferrari formulas."},
    ]


def build_proof(res) -> dict:
    """Proof steps plus the summary facts shown next to the verdict."""
    real = res.real_root_count
    facts = {"real": real, "nonreal": 5 - real, "order": ORDER.get(res.galois_group)}
    if not res.irreducible:
        return {"heading": "Proof of solvability", "steps": _reducible_steps(res), "facts": facts}
    a = integer_model(res.coeffs)
    disc = int(sp.Poly(a, _x).discriminant())
    facts["discriminant_square"] = _is_square(disc)
    steps = _solvable_steps(res, a, disc) if res.solvable else _not_solvable_steps(res, a, disc)
    if [sp.Rational(v) for v in a] != [sp.Rational(c) for c in res.coeffs]:
        steps[0]["body"] = (f"Rescaling does not change the roots, so from here on $f$ denotes the integer "
                            f"polynomial ${L(sp.Poly(a, _x).as_expr())}$. ") + steps[0]["body"]
    heading = "Proof of solvability" if res.solvable else "Proof of insolvability"
    return {"heading": heading, "steps": steps, "facts": facts}


# ==========================================================================
# Sextics
# ==========================================================================
def _subset_sums(pattern, degree):
    sums = {0}
    for d in pattern:
        sums |= {s + d for s in sums}
    return {s for s in sums if 0 < s < degree}


def _irreducibility_sextic(a, disc):
    """Irreducibility of a sextic: Eisenstein, a prime modulo which it stays
    irreducible, or two primes whose factor degrees are incompatible."""
    tail = " Consequently the Galois group $G$ permutes the six roots transitively."
    eis = eisenstein(a)
    if eis:
        p, c, g = eis
        if c == 0:
            body = (f"Every coefficient of $f$ other than the leading one is divisible by ${p}$, the leading "
                    f"coefficient is not, and the constant term ${a[-1]}$ is not divisible by ${p * p}$. "
                    f"By Eisenstein's criterion with $p = {p}$, $f$ is irreducible over $\\mathbb{{Q}}$.")
        else:
            shift = f"x {'+' if c > 0 else '-'} {abs(c)}"
            body = (f"Substituting $x \\mapsto {shift}$ gives $g(x) = f({shift}) = {L(sp.Poly(g, _x).as_expr())}$. "
                    f"Every coefficient of $g$ other than the leading one is divisible by ${p}$, the leading "
                    f"coefficient is not, and the constant term ${g[-1]}$ is not divisible by ${p * p}$. By "
                    f"Eisenstein's criterion with $p = {p}$, $g$ is irreducible, and therefore so is $f$.")
        return {"title": f"Irreducibility (Eisenstein, p = {p})", "body": body + tail}

    seen, allowed = [], set(range(1, 6))
    for p in sp.primerange(2, 400):
        if a[0] % p == 0 or disc % p == 0:
            continue
        pat = cycle_pattern(a, p)
        if pat is None:
            continue
        if pat == (6,):
            return {"title": f"Irreducibility (reduction modulo {p})",
                    "body": f"Modulo ${p}$ the polynomial is irreducible: it has no factor of degree 1, 2 or 3 over "
                            f"$\\mathbb{{F}}_{{{p}}}$. A factorisation over $\\mathbb{{Q}}$ would reduce to one "
                            f"modulo ${p}$, so $f$ is irreducible over $\\mathbb{{Q}}$." + tail}
        narrowed = allowed & _subset_sums(pat, 6)
        if narrowed != allowed:
            seen.append((p, pat))
            allowed = narrowed
        if not allowed:
            parts = "; ".join(f"modulo ${p}$ the irreducible factors have degrees ${_degrees(pat)}$" for p, pat in seen)
            return {"title": "Irreducibility (reduction modulo primes)",
                    "body": f"A factor of $f$ over $\\mathbb{{Q}}$ of degree $k$ would give, modulo any prime not "
                            f"dividing the leading coefficient, a product of irreducible factors of total degree $k$. "
                            f"Here {parts}. No $k$ between 1 and 5 can be formed from the degrees in every one of "
                            "these lists, so $f$ is irreducible over $\\mathbb{Q}$." + tail}
    return {"title": "Irreducibility",
            "body": "Exact factorisation over $\\mathbb{Q}$ shows that $f$ has no factor of degree 1, 2 or 3, so it "
                    "is irreducible." + tail}


def _sextic_group_sentence(res):
    import sextic
    g = sextic.GROUPS[res.galois_group]
    return (f"Further resolvents (Cohen's algorithm, as implemented in SymPy) identify the group as "
            f"${g['latex']}$, the transitive group 6T{g['t']} of order {g['order']}.")


def _sextic_solvable_steps(res, a, disc):
    lc = L(res.poly.LC())
    lead = "" if res.poly.LC() == 1 else lc + r"\,"
    steps = [_irreducibility_sextic(a, disc)]
    det = res.detail
    if res.structure == "triples":
        d = det["d"]
        g_plus = L(sp.collect(sp.expand(det["cubics"][0]), _x))
        steps.append({"title": "The sextic splits into two cubics over a quadratic field",
                      "body": f"Over $\\mathbb{{Q}}(\\sqrt{{{d}}})$, $$f(x) = {lead}g_+(x)\\,g_-(x),\\qquad g_+(x) = "
                              f"{g_plus},$$ where $g_-$ is obtained from $g_+$ by replacing $\\sqrt{{{d}}}$ with "
                              f"$-\\sqrt{{{d}}}$" + (f" (here $\\sqrt{{{d}}} = i\\sqrt{{{-d}}}$)" if d < 0 else "")
                              + ". Multiplying the two cubics out confirms the identity exactly."})
        steps.append({"title": "The Galois group preserves two blocks of three roots",
                      "body": "Every automorphism either fixes $\\sqrt{" + str(d) + "}$ or negates it, so it maps the "
                              "three roots of $g_+$ among themselves or onto the three roots of $g_-$. Hence "
                              "$G \\subseteq S_3 \\wr S_2$, a group of order 72. " + (
                                  _sextic_group_sentence(res) if res.galois_group else "")})
        steps.append({"title": "The group is solvable",
                      "body": "$S_3 \\wr S_2 \\triangleright S_3 \\times S_3 \\triangleright C_3 \\times C_3 "
                              "\\triangleright 1$ is a chain of normal subgroups with abelian quotients $C_2$, "
                              "$C_2 \\times C_2$ and $C_3 \\times C_3$, and every subgroup of a solvable group is solvable."})
        how = (f"Cardano's formula applies to a cubic over any field of characteristic 0, so each of $g_+$ and "
               f"$g_-$ is solved by a square root and a cube root over $\\mathbb{{Q}}(\\sqrt{{{d}}})$. That is the "
               "formula above: $C_\\pm$ is the cube root for $g_\\pm$, and $\\omega$ runs through the cube roots of unity.")
    else:
        W = L(det["W"].as_expr().subs(sp.Symbol("t"), sp.Symbol("w")))
        a_tex = L(det["a"].as_expr().subs(sp.Symbol("t"), sp.Symbol("w")))
        b_tex = L(det["b"].as_expr().subs(sp.Symbol("t"), sp.Symbol("w")))
        steps.append({"title": "The sextic is a product of three quadratics over a cubic field",
                      "body": f"Let $W(w) = {W}$, an irreducible cubic, and put $a(w) = {a_tex}$, $b(w) = {b_tex}$. "
                              f"Then $$f(x) = {lead}\\prod_{{W(w)=0}} \\bigl(x^2 - a(w)\\,x + b(w)\\bigr),$$ the product "
                              "running over the three roots of $W$. The right-hand side is the resultant of $W(w)$ "
                              "and $x^2 - a(w)x + b(w)$ with respect to $w$, and computing it reproduces $f$ exactly."})
        steps.append({"title": "The Galois group preserves three blocks of two roots",
                      "body": "Every automorphism permutes the three roots of $W$ and therefore the three quadratic "
                              "factors, so it maps each pair of roots onto a pair. Hence $G \\subseteq S_2 \\wr S_3$, "
                              "a group of order 48. " + (_sextic_group_sentence(res) if res.galois_group else "")})
        steps.append({"title": "The group is solvable",
                      "body": "$S_2 \\wr S_3 = C_2^3 \\rtimes S_3 \\triangleright C_2^3 \\rtimes C_3 \\triangleright "
                              "C_2^3 \\triangleright 1$ is a chain of normal subgroups with abelian quotients $C_2$, "
                              "$C_3$ and $C_2^3$, and every subgroup of a solvable group is solvable."})
        how = ("Cardano's formula gives the three roots $w_0, w_1, w_2$ of $W$, and the quadratic formula then gives "
               "the two roots of each factor $x^2 - a(w_k)x + b(w_k)$. That is the formula above.")
    steps.append({"title": "Conclusion",
                  "body": GALOIS + " So the roots of $f$ are expressible by radicals, and here the construction is "
                          "explicit. " + how})
    return steps


def _sextic_unsolvable_steps(res, a, disc):
    import sextic
    steps = [_irreducibility_sextic(a, disc)]
    g = sextic.GROUPS.get(res.galois_group or "", None)
    five = find_prime(a, disc, {(5, 1)})
    block_fact = ("A solvable transitive group of degree 6 cannot be primitive (solvable primitive groups have "
                  "prime-power degree, a theorem of Galois). So it would permute two blocks of three roots, or "
                  "three blocks of two, and would lie in $S_3 \\wr S_2$ (order 72) or $S_2 \\wr S_3$ (order 48).")
    if five:
        p, pat = five
        steps.append({"title": f"Reduction modulo {p} gives a 5-cycle",
                      "body": f"The prime ${p}$ does not divide the discriminant, and $$f \\equiv "
                              f"{mod_factorisation(a, p)} \\pmod{{{p}}}$$ with irreducible factors of degrees "
                              f"${_degrees(pat)}$. By Dedekind's theorem $G$ contains a 5-cycle, so $5$ divides $|G|$."})
        steps.append({"title": "A solvable group of degree 6 has no element of order 5",
                      "body": block_fact + " Neither 72 nor 48 is divisible by 5, so $G$ is not solvable."})
    else:
        steps.append({"title": "No block system",
                      "body": "The resolvents for the 10 partitions of the roots into two triples and the 15 partitions "
                              "into three pairs have no rational root, so $G$ preserves no such partition. "
                              + block_fact + " Hence $G$ is not solvable."})
    if g:
        name = res.galois_group
        ident = None
        if five and name == "S6":
            hit = find_prime(a, disc, {(2, 1, 1, 1, 1), (3, 2, 1)})
            if hit:
                p, pat = hit
                how = "a transposition" if pat == (2, 1, 1, 1, 1) else "a permutation of type $3 \\cdot 2 \\cdot 1$, whose cube is a transposition"
                ident = (f"The 5-cycle fixes one root and moves the other five cyclically, so $G$ is doubly "
                         f"transitive. Modulo ${p}$, $f \\equiv {mod_factorisation(a, p)}$, which gives {how}. A doubly "
                         "transitive group containing a transposition is the full symmetric group: $G = S_6$, of order 720.")
        if five and name == "A6" and _is_square(disc):
            hit = find_prime(a, disc, {(3, 1, 1, 1)})
            if hit:
                p = hit[0]
                ident = (f"The discriminant ${disc} = {isqrt(disc)}^2$ is a square, so $G \\subseteq A_6$. The 5-cycle "
                         f"makes $G$ doubly transitive, hence primitive, and modulo ${p}$, $f \\equiv "
                         f"{mod_factorisation(a, p)}$ gives a 3-cycle. A primitive group containing a 3-cycle contains "
                         "the alternating group (Jordan), so $G = A_6$, of order 360.")
        steps.append({"title": "Which group it is",
                      "body": ident or (_sextic_group_sentence(res) + f" It is {g['description']}.")})
    steps.append({"title": "Conclusion",
                  "body": GALOIS + " The Galois group of $f$ is not solvable, so no root of $f$ can be written using "
                          "the coefficients, the four arithmetic operations and $n$-th roots."})
    return steps


def _sextic_reducible_steps(res):
    lc = res.poly.LC() / sp.Mul(*[f.LC() ** m for f, m in res.factors])
    parts = [] if lc == 1 else [L(lc)]
    for f, m in res.factors:
        body = rf"\left({L(f.as_expr())}\right)" if f.as_expr().is_Add else L(f.as_expr())
        parts.append(body if m == 1 else f"{body}^{{{m}}}")
    steps = [{"title": "Factorisation over the rationals",
              "body": f"$$f(x) = {r'\,'.join(parts)}.$$ Expanding the right-hand side confirms it, and each factor is "
                      "irreducible over $\\mathbb{Q}$."}]
    quintic_part = next((p for p in res.parts if p["factor"].degree() == 5), None)
    if quintic_part is None:
        steps.append({"title": "Every factor has a solvable Galois group",
                      "body": "The factors have degree at most 4, so the Galois group of each is a subgroup of $S_4$, "
                              "which is solvable: $S_4 \\triangleright A_4 \\triangleright V_4 \\triangleright 1$ has "
                              "abelian quotients."})
    else:
        gname = GROUP_TEX[quintic_part["group"]]
        verdict = "solvable" if quintic_part["roots"] is not None else "not solvable"
        steps.append({"title": f"The quintic factor has Galois group {quintic_part['group']}",
                      "body": f"The factor ${L(quintic_part['factor'].as_expr())}$ is an irreducible quintic with Galois "
                              f"group ${gname}$, which is {verdict}. Entering that factor on its own in quintic mode "
                              "shows the full proof."})
    if res.solvable:
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " Each factor is solvable by radicals, so every root of $f$ is a radical expression."})
    else:
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " The rational root is of course expressible, but the five roots of the quintic "
                              "factor are not: $f$ is not solvable by radicals."})
    return steps


def build_sextic_proof(res) -> dict:
    import sextic
    real = res.real_root_count
    order = sextic.GROUPS[res.galois_group]["order"] if res.galois_group else None
    facts = {"real": real, "nonreal": 6 - real, "order": order}
    heading = "Proof of solvability" if res.solvable else "Proof of insolvability"
    if not res.irreducible:
        return {"heading": heading, "steps": _sextic_reducible_steps(res), "facts": facts}
    a = integer_model(res.coeffs)
    disc = int(sp.Poly(a, _x).discriminant())
    facts["discriminant_square"] = _is_square(disc)
    steps = _sextic_solvable_steps(res, a, disc) if res.solvable else _sextic_unsolvable_steps(res, a, disc)
    if [sp.Rational(v) for v in a] != [sp.Rational(c) for c in res.coeffs]:
        steps[0]["body"] = (f"Rescaling does not change the roots, so in the reductions modulo primes below $f$ stands "
                            f"for the integer polynomial ${L(sp.Poly(a, _x).as_expr())}$. ") + steps[0]["body"]
    return {"heading": heading, "steps": steps, "facts": facts}


# ==========================================================================
# Degrees 1 to 4
# ==========================================================================
def _irreducibility_low(a, disc, degree):
    """Irreducibility of a cubic or quartic."""
    tail = f" Consequently the Galois group $G$ permutes the {['', '', 'two', 'three', 'four'][degree]} roots transitively."
    if degree == 3:
        lead, const = abs(a[0]), abs(a[-1])
        cands = sorted({sp.Rational(p, q) for p in sp.divisors(const) for q in sp.divisors(lead)}) if const else []
        shown = ", ".join(L(c) for c in cands[:8]) + (", \\dots" if len(cands) > 8 else "")
        return {"title": "Irreducibility (rational root test)",
                "body": "A cubic that factors over $\\mathbb{Q}$ has a rational root, and by the rational root theorem "
                        f"such a root would be $\\pm$ one of ${shown}$. None of these is a root, so $f$ is "
                        "irreducible over $\\mathbb{Q}$." + tail}
    eis = eisenstein(a)
    if eis and eis[1] == 0:
        p = eis[0]
        return {"title": f"Irreducibility (Eisenstein, p = {p})",
                "body": f"Every coefficient of $f$ other than the leading one is divisible by ${p}$, the leading "
                        f"coefficient is not, and the constant term ${a[-1]}$ is not divisible by ${p * p}$. By "
                        f"Eisenstein's criterion $f$ is irreducible over $\\mathbb{{Q}}$." + tail}
    hit = find_prime(a, disc, {(4,)}, limit=200)
    if hit:
        p = hit[0]
        return {"title": f"Irreducibility (reduction modulo {p})",
                "body": f"Modulo ${p}$ the polynomial has no root and no quadratic factor, so it is irreducible over "
                        f"$\\mathbb{{F}}_{{{p}}}$, and therefore over $\\mathbb{{Q}}$." + tail}
    return {"title": "Irreducibility",
            "body": "Exact factorisation over $\\mathbb{Q}$ shows that $f$ has no rational root and no quadratic "
                    "factor, so it is irreducible." + tail}


def _square_text(disc) -> str:
    disc = sp.Rational(disc)
    return f"{L(disc)} = \\left({L(sp.sqrt(disc))}\\right)^2"


def build_low_proof(res) -> dict:
    """Proof that a polynomial of degree at most 4 is solvable, with its Galois group."""
    import lowdegree
    n = res.degree
    real = res.real_root_count
    order = lowdegree.GROUPS[res.galois_group]["order"] if res.galois_group else None
    facts = {"real": real, "nonreal": n - real, "order": order}
    heading = "Proof of solvability"
    if n == 1:
        a, b = res.coeffs
        return {"heading": heading, "facts": facts, "steps": [
            {"title": "A linear equation", "body": f"$f(x) = 0$ means $x = {L(-b / a)}$. No radicals are needed."}]}
    if not res.irreducible:
        steps = _reducible_steps(res)
        steps[-1]["body"] = GALOIS + " Each factor is solvable by radicals, so every root of $f$ is a radical expression."
        return {"heading": heading, "steps": steps, "facts": facts}

    a = integer_model(res.coeffs)
    disc = int(sp.Poly(a, _x).discriminant())
    D = res.discriminant
    square = _is_square(disc)
    g = res.galois_group
    steps = []
    if n == 2:
        steps.append({"title": "Irreducibility",
                      "body": f"The discriminant $D = b^2 - 4ac = {L(D)}$ is not the square of a rational number, so "
                              "the roots $\\dfrac{-b \\pm \\sqrt{D}}{2a}$ are irrational and $f$ is irreducible over "
                              "$\\mathbb{Q}$."})
        steps.append({"title": "The group is C₂",
                      "body": "The splitting field is $\\mathbb{Q}(\\sqrt{D})$, of degree 2. Its only non-trivial "
                              "automorphism sends $\\sqrt{D}$ to $-\\sqrt{D}$ and swaps the two roots: $G = C_2$."})
        steps.append({"title": "Conclusion",
                      "body": "$C_2$ is abelian, hence solvable, and the quadratic formula expresses the roots with one "
                              "square root."})
        return {"heading": heading, "steps": steps, "facts": facts}

    steps.append(_irreducibility_low(a, disc, n))
    if n == 3:
        if g == "A3":
            body = (f"The discriminant is $D = {_square_text(D)}$, a perfect square. Then "
                    "$\\sqrt{D} = \\pm\\prod_{i<j}(x_i - x_j)$ is rational and fixed by $G$, so $G$ contains only even "
                    "permutations: $G = A_3 = C_3$, of order 3.")
        else:
            body = (f"The discriminant $D = {L(D)}$ is not a perfect square, so some element of $G$ is an odd "
                    "permutation. The only transitive subgroups of $S_3$ are $A_3$ and $S_3$, hence $G = S_3$, of order 6.")
        steps.append({"title": f"The group is {'C₃' if g == 'A3' else 'S₃'}", "body": body})
        steps.append({"title": "The group is solvable",
                      "body": "$S_3 \\triangleright A_3 \\triangleright 1$ has abelian quotients $C_2$ and $C_3$."
                      if g == "S3" else "$C_3$ is cyclic, hence abelian, hence solvable."})
        tail = (" Here all three roots are real, so the cube roots in the formula are necessarily complex "
                "(the casus irreducibilis)." if real == 3 else "")
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " Cardano's formula carries this out: a square root for the quotient "
                              "$G/C_3$ (the square root of the discriminant, up to a factor) and a cube root for "
                              "$C_3$." + tail})
        return {"heading": heading, "steps": steps, "facts": facts}

    # quartics
    rc = res.resolvent_cubic
    rc_tex = L(rc.as_expr())
    rc_factors = rc.factor_list()[1]
    rational = sum(m for f, m in rc_factors if f.degree() == 1)
    intro = ("Let $\\theta_1 = x_1x_2 + x_3x_4$, $\\theta_2 = x_1x_3 + x_2x_4$, $\\theta_3 = x_1x_4 + x_2x_3$. They are "
             f"the roots of the resolvent cubic $$R(t) = {rc_tex},$$ and $G$ permutes them through the quotient "
             "$S_4 / V_4 \\cong S_3$. ")
    disc_text = (f"The discriminant $D = {_square_text(D)}$ is a perfect square, so $G \\subseteq A_4$."
                 if square else f"The discriminant $D = {L(D)}$ is not a perfect square, so $G \\not\\subseteq A_4$.")
    if rational == 0:
        body = intro + ("$R$ is irreducible over $\\mathbb{Q}$, so $G$ acts transitively on the three $\\theta_i$ and "
                        "$3$ divides $|G|$; the transitive subgroups of $S_4$ with that property are $A_4$ and $S_4$. "
                        + disc_text + (" Hence $G = A_4$, of order 12." if g == "A4" else " Hence $G = S_4$, of order 24."))
    elif rational == 3:
        body = intro + ("$R$ has three rational roots, so $G$ fixes every $\\theta_i$ and lies in $V_4$; being "
                        "transitive, $G = V_4$, the Klein four-group.")
    else:
        root = next(-f.all_coeffs()[1] / f.all_coeffs()[0] for f, m in rc_factors if f.degree() == 1)
        body = intro + (f"$R$ has exactly one rational root, $t = {L(root)}$, so $G$ fixes one $\\theta_i$ but not all "
                        "three: $G$ lies in a dihedral group $D_4$ and not in $V_4$, which leaves $D_4$ and $C_4$. "
                        + ("Over $\\mathbb{Q}(\\sqrt{D})$ the quartic stays irreducible, which happens for $D_4$ and "
                           "not for $C_4$. Hence $G = D_4$, of order 8." if g == "D4" else
                           "Over $\\mathbb{Q}(\\sqrt{D})$ the quartic factors into two quadratics, which happens for "
                           "$C_4$ and not for $D_4$. Hence $G = C_4$, of order 4."))
    label = {"V": "V₄", "C4": "C₄", "D4": "D₄", "A4": "A₄", "S4": "S₄"}[g]
    steps.append({"title": f"The group is {label}", "body": body})
    steps.append({"title": "The group is solvable",
                  "body": "$S_4 \\triangleright A_4 \\triangleright V_4 \\triangleright 1$ has abelian quotients $C_2$, "
                          "$C_3$ and $C_2 \\times C_2$, and every subgroup of a solvable group is solvable."})
    steps.append({"title": "Conclusion",
                  "body": GALOIS + " Ferrari's method carries this out: solve the resolvent cubic by Cardano's "
                          "formula, then two quadratics whose coefficients involve one of its roots."})
    return {"heading": heading, "steps": steps, "facts": facts}


# ==========================================================================
# Septics
# ==========================================================================
_PRIME_DEGREE = ("A transitive solvable group of prime degree $p$ is conjugate to a subgroup of $\\mathrm{AGL}(1,p)$, the "
                 "maps $i \\mapsto ai + b$ on $\\mathbb{Z}/p$ (Galois). For $p = 7$ every such map other than the identity "
                 "fixes at most one point, and has cycle type $7$, $6{+}1$, $3{+}3{+}1$ or $2{+}2{+}2{+}1$.")


def _type_text(pat) -> str:
    return "{+}".join(str(d) for d in pat)


def _irreducibility_septic(a, disc):
    tail = (" Consequently the Galois group $G$ permutes the seven roots transitively, so $7$ divides $|G|$ and $G$ "
            "contains a 7-cycle.")
    eis = eisenstein(a)
    if eis:
        p, c, g = eis
        if c == 0:
            body = (f"Every coefficient of $f$ other than the leading one is divisible by ${p}$, the leading "
                    f"coefficient is not, and the constant term ${a[-1]}$ is not divisible by ${p * p}$. "
                    f"By Eisenstein's criterion with $p = {p}$, $f$ is irreducible over $\\mathbb{{Q}}$.")
        else:
            shift = f"x {'+' if c > 0 else '-'} {abs(c)}"
            body = (f"Substituting $x \\mapsto {shift}$ gives $g(x) = f({shift}) = {L(sp.Poly(g, _x).as_expr())}$. "
                    f"Every coefficient of $g$ other than the leading one is divisible by ${p}$, the leading "
                    f"coefficient is not, and the constant term ${g[-1]}$ is not divisible by ${p * p}$. By "
                    f"Eisenstein's criterion with $p = {p}$, $g$ is irreducible, and therefore so is $f$.")
        return {"title": f"Irreducibility (Eisenstein, p = {p})", "body": body + tail}
    hit = find_prime(a, disc, {(7,)})
    if hit:
        p = hit[0]
        return {"title": f"Irreducibility (reduction modulo {p})",
                "body": f"Modulo ${p}$ the polynomial is irreducible: it has no factor of degree 1, 2 or 3 over "
                        f"$\\mathbb{{F}}_{{{p}}}$. A factorisation over $\\mathbb{{Q}}$ would reduce to one modulo "
                        f"${p}$, so $f$ is irreducible over $\\mathbb{{Q}}$." + tail}
    return {"title": "Irreducibility",
            "body": "Exact factorisation over $\\mathbb{Q}$ shows that $f$ has no factor of degree 1, 2 or 3, so it "
                    "is irreducible." + tail}


def _septic_unsolvable_steps(res, a, disc):
    import septic
    steps = [_irreducibility_septic(a, disc)]
    real = res.real_root_count
    if real in (3, 5):
        steps.append({"title": "Complex conjugation fixes several roots",
                      "body": f"By Sturm's theorem $f$ has exactly {real} real roots. Complex conjugation is therefore "
                              f"an element of $G$ that fixes {real} roots and swaps the remaining {7 - real} in pairs: "
                              "it is not the identity, yet it fixes more than one root."})
    elif res.outside is None:
        steps.append({"title": "The degree-120 resolvent has no rational root",
                      "body": "The expression $\\theta = \\sum_i y_i^2(y_{i+1}y_{i-1} + y_{i+2}y_{i-2} + y_{i+3}y_{i-3})$ "
                              "is fixed by exactly $\\mathrm{AGL}(1,7)$, and none of its 120 conjugate values is rational. "
                              "So $G$ lies in no conjugate of $\\mathrm{AGL}(1,7)$."})
    else:
        p, pat = res.outside
        ones = sum(1 for d in pat if d == 1)
        what = (f"it fixes {ones} roots without being the identity" if ones >= 2 else
                f"its cycle type ${_type_text(pat)}$ is not one of the four listed below")
        steps.append({"title": f"Reduction modulo {p} gives a forbidden permutation",
                      "body": f"The prime ${p}$ does not divide the discriminant, and $$f \\equiv "
                              f"{mod_factorisation(a, p)} \\pmod{{{p}}}$$ with irreducible factors of degrees "
                              f"${_degrees(pat)}$. By Dedekind's theorem $G$ contains a permutation with that cycle "
                              f"type: {what}."})
    steps.append({"title": "No solvable group of degree 7 contains such an element",
                  "body": _PRIME_DEGREE + " The element just found does not fit, so $G$ is not solvable."})

    name = res.galois_group
    families = ("The transitive groups of degree 7 that are not solvable are $\\mathrm{PSL}_3(\\mathbb{F}_2)$ (order "
                "168), $A_7$ and $S_7$. ")
    if name == "S7":
        if real == 5:
            body = ("Complex conjugation swaps just two roots: it is a transposition. Because 7 is prime, a 7-cycle and "
                    "a transposition generate the whole symmetric group: $G = S_7$, of order 5040.")
        else:
            body = families + (f"The first two consist of even permutations, and the discriminant ${disc}$ is not a "
                               "perfect square, so $G$ contains an odd permutation: $G = S_7$, of order 5040.")
    elif name == "A7":
        body = families + f"The discriminant ${disc} = {isqrt(disc)}^2$ is a perfect square, so $G \\subseteq A_7$. "
        if res.not_psl:
            p, pat = res.not_psl
            body += (f"Modulo ${p}$ the factor degrees are ${_degrees(pat)}$, a cycle type that does not occur in "
                     "$\\mathrm{PSL}_3(\\mathbb{F}_2)$, whose elements have types $7$, $4{+}2{+}1$, $3{+}3{+}1$ and "
                     "$2{+}2{+}1{+}1{+}1$. Hence $G = A_7$, of order 2520.")
        else:
            body += ("The degree-30 resolvent of the Fano-plane cubic has no rational root, so $G$ preserves no Fano "
                     "plane on the roots and is not $\\mathrm{PSL}_3(\\mathbb{F}_2)$. Hence $G = A_7$, of order 2520.")
    else:
        lines = ",\\ ".join("\\{" + ",".join(f"x_{i}" for i in line) + "\\}" for line in res.fano_lines)
        body = (f"The discriminant ${disc} = {isqrt(disc)}^2$ is a perfect square, so $G \\subseteq A_7$. Take the seven "
                f"triples $${lines}$$ of roots: any two share exactly one root, so they are the lines of a Fano plane. "
                f"The sum of the products $x_ax_bx_c$ over these lines equals ${res.fano_value}$, a rational number, "
                "and it is a simple root of the degree-30 resolvent formed from the 30 possible Fano planes. The cubic is "
                "fixed by exactly the 168 permutations that map lines to lines, so $G \\subseteq \\mathrm{PSL}_3(\\mathbb{F}_2)$. "
                "The proper transitive subgroups of that group are solvable and $G$ is not: $G = \\mathrm{PSL}_3(\\mathbb{F}_2)$.")
    steps.append({"title": "Which group it is", "body": body})
    why = {"S7": "Its only proper non-trivial normal subgroup is $A_7$, which is simple and non-abelian.",
           "A7": "$A_7$ is simple and non-abelian.",
           "PSL32": "$\\mathrm{PSL}_3(\\mathbb{F}_2)$ is a simple group of order 168."}[name]
    steps.append({"title": "Conclusion",
                  "body": GALOIS + " " + why + " So no root of $f$ can be written using the coefficients, the four "
                          "arithmetic operations and $n$-th roots."})
    return steps


def _septic_solvable_steps(res, a, disc):
    import septic
    steps = [_irreducibility_septic(a, disc)]
    scale = "" if res.scale == 1 else f" of the monic integer polynomial obtained from $y = {res.scale}x$"
    extra = "" if res.resolvent_transform == "y" else (
        f" (computed for the transformed roots $\\varphi(y_i)$ with $\\varphi(y) = {res.resolvent_transform}$)")
    steps.append({"title": "The degree-120 resolvent has a rational root",
                  "body": f"Number the roots{scale} $y_0,\\dots,y_6$ and put $$\\theta = \\sum_{{i=0}}^{{6}} y_i^2\\,"
                          "(y_{i+1}y_{i-1} + y_{i+2}y_{i-2} + y_{i+3}y_{i-3})\\qquad(\\text{indices mod }7).$$ The "
                          "permutations fixing $\\theta$ are exactly the 42 maps $i \\mapsto ai + b$ of "
                          "$\\mathrm{AGL}(1,7)$, so $\\theta$ takes $5040/42 = 120$ values under $S_7$, the roots of a "
                          f"resolvent of degree 120 with integer coefficients{extra}. For the numbering used on this "
                          f"page $\\theta = {res.resolvent_root}$, and it is a simple root of that resolvent. Every "
                          "element of $G$ fixes this rational number, and simplicity means only one conjugate of "
                          "$\\mathrm{AGL}(1,7)$ does: $G \\subseteq \\mathrm{AGL}(1,7) = F_{42}$."})
    m = res.quotient_order
    g = septic.GROUPS[res.galois_group]
    S = L(sp.factor(res.quotient_poly.as_expr()))
    parity = (f"This agrees with the discriminant ${disc}$ being {'a perfect square' if m in (1, 3) else 'not a perfect square'}."
              )
    steps.append({"title": f"The group has order {7 * m}",
                  "body": "The rotations $i \\mapsto i + b$ fix each of the six numbers $A_a = \\sum_i y_i^2\\,y_{i+a}$ "
                          "($a = 1,\\dots,6$), and a map $i \\mapsto ci + b$ sends $A_a$ to $A_{ca}$. So $G$ permutes "
                          "them through its quotient $G/C_7 \\subseteq (\\mathbb{Z}/7)^{\\times}$, which acts without "
                          f"fixed points. They are the roots of $$\\prod_{{a=1}}^{{6}} (X - A_a) = {S},$$ whose "
                          f"irreducible factors over $\\mathbb{{Q}}$ have degree ${m}$. Hence $|G/C_7| = {m}$ and "
                          f"$G = {g['latex']}$, of order {g['order']}. " + parity})
    chain = ("$C_7$ is cyclic, hence abelian, hence solvable." if m == 1 else
             f"$G \\triangleright C_7 \\triangleright 1$ is a chain of normal subgroups whose quotients, cyclic of order "
             f"${m}$ and of order 7, are abelian.")
    steps.append({"title": "The group is solvable", "body": chain})
    steps.append({"title": "Conclusion",
                  "body": GALOIS + " So the roots of $f$ are expressible by radicals, and the formula above does it "
                          "explicitly. The $\\rho_j$ are the Lagrange resolvents $\\sum_i \\zeta^{ij} y_i$ divided by "
                          "7 (and by the leading coefficient). The products $\\rho_j\\rho_{7-j}$ and the sums "
                          "$\\rho_j^7 + \\rho_{7-j}^7$ lie in a field of degree 1 or 3 over $\\mathbb{Q}$, which is "
                          "where the cube roots come from; a square root then separates $\\rho_j^7$ from "
                          "$\\rho_{7-j}^7$, and a seventh root finishes."})
    return steps


def _septic_reducible_steps(res):
    import sextic
    lc = res.poly.LC() / sp.Mul(*[f.LC() ** m for f, m in res.factors])
    parts = [] if lc == 1 else [L(lc)]
    for f, m in res.factors:
        body = rf"\left({L(f.as_expr())}\right)" if f.as_expr().is_Add else L(f.as_expr())
        parts.append(body if m == 1 else f"{body}^{{{m}}}")
    steps = [{"title": "Factorisation over the rationals",
              "body": f"$$f(x) = {r'\,'.join(parts)}.$$ Expanding the right-hand side confirms it, and each factor is "
                      "irreducible over $\\mathbb{Q}$."}]
    big = [p for p in res.parts if p["factor"].degree() >= 5]
    if not big:
        steps.append({"title": "Every factor has a solvable Galois group",
                      "body": "The factors have degree at most 4, so the Galois group of each is a subgroup of $S_4$, "
                              "which is solvable: $S_4 \\triangleright A_4 \\triangleright V_4 \\triangleright 1$ has "
                              "abelian quotients."})
    for p in big:
        deg = p["factor"].degree()
        tex = GROUP_TEX[p["group"]] if deg == 5 else sextic.GROUPS[p["group"]]["latex"]
        verdict = "solvable" if p["roots"] is not None else "not solvable"
        steps.append({"title": f"The factor of degree {deg}",
                      "body": f"The factor ${L(p['factor'].as_expr())}$ is irreducible with Galois group ${tex}$, which "
                              f"is {verdict}. Entering that factor on its own shows the full proof."})
    steps.append({"title": "Conclusion",
                  "body": GALOIS + (" Each factor is solvable by radicals, so every root of $f$ is a radical expression."
                                    if res.solvable else
                                    " One factor has a group that is not solvable, so its roots cannot be written "
                                    "in radicals: $f$ is not solvable by radicals.")})
    return steps


def build_septic_proof(res) -> dict:
    import septic
    real = res.real_root_count
    order = septic.GROUPS[res.galois_group]["order"] if res.galois_group else None
    facts = {"real": real, "nonreal": 7 - real, "order": order}
    heading = "Proof of solvability" if res.solvable else "Proof of insolvability"
    if not res.irreducible:
        return {"heading": heading, "steps": _septic_reducible_steps(res), "facts": facts}
    a = integer_model(res.coeffs)
    disc = int(sp.Poly(a, _x).discriminant())
    facts["discriminant_square"] = _is_square(disc)
    steps = _septic_solvable_steps(res, a, disc) if res.solvable else _septic_unsolvable_steps(res, a, disc)
    if [sp.Rational(v) for v in a] != [sp.Rational(c) for c in res.coeffs]:
        steps[0]["body"] = (f"Rescaling does not change the roots, so in the reductions modulo primes below $f$ stands "
                            f"for the integer polynomial ${L(sp.Poly(a, _x).as_expr())}$. ") + steps[0]["body"]
    return {"heading": heading, "steps": steps, "facts": facts}


# ==========================================================================
# Octics
# ==========================================================================
def _irreducibility_octic(a, disc, n=8, word="eight"):
    """Irreducibility of an octic (or, with n = 9 or 10, a nonic or decic): Eisenstein, a prime modulo
    which it stays irreducible, or primes whose factor degrees are incompatible."""
    tail = f" Consequently the Galois group $G$ permutes the {word} roots transitively."
    eis = eisenstein(a)
    if eis:
        p, c, g = eis
        if c == 0:
            body = (f"Every coefficient of $f$ other than the leading one is divisible by ${p}$, the leading "
                    f"coefficient is not, and the constant term ${a[-1]}$ is not divisible by ${p * p}$. "
                    f"By Eisenstein's criterion with $p = {p}$, $f$ is irreducible over $\\mathbb{{Q}}$.")
        else:
            shift = f"x {'+' if c > 0 else '-'} {abs(c)}"
            body = (f"Substituting $x \\mapsto {shift}$ gives $g(x) = f({shift}) = {L(sp.Poly(g, _x).as_expr())}$. "
                    f"Every coefficient of $g$ other than the leading one is divisible by ${p}$, the leading "
                    f"coefficient is not, and the constant term ${g[-1]}$ is not divisible by ${p * p}$. By "
                    f"Eisenstein's criterion with $p = {p}$, $g$ is irreducible, and therefore so is $f$.")
        return {"title": f"Irreducibility (Eisenstein, p = {p})", "body": body + tail}
    seen, allowed = [], set(range(1, n))
    for p in sp.primerange(2, 400):
        if a[0] % p == 0 or disc % p == 0:
            continue
        pat = cycle_pattern(a, p)
        if pat is None:
            continue
        if pat == (n,):
            return {"title": f"Irreducibility (reduction modulo {p})",
                    "body": f"Modulo ${p}$ the polynomial is irreducible: it has no factor of degree 1 to {n // 2} over "
                            f"$\\mathbb{{F}}_{{{p}}}$. A factorisation over $\\mathbb{{Q}}$ would reduce to one "
                            f"modulo ${p}$, so $f$ is irreducible over $\\mathbb{{Q}}$." + tail}
        narrowed = allowed & _subset_sums(pat, n)
        if narrowed != allowed:
            seen.append((p, pat))
            allowed = narrowed
        if not allowed:
            parts = "; ".join(f"modulo ${p}$ the irreducible factors have degrees ${_degrees(pat)}$" for p, pat in seen)
            return {"title": "Irreducibility (reduction modulo primes)",
                    "body": f"A factor of $f$ over $\\mathbb{{Q}}$ of degree $k$ would give, modulo any prime not "
                            f"dividing the leading coefficient, a product of irreducible factors of total degree $k$. "
                            f"Here {parts}. No $k$ between 1 and {n - 1} can be formed from the degrees in every one of "
                            "these lists, so $f$ is irreducible over $\\mathbb{Q}$." + tail}
    return {"title": "Irreducibility",
            "body": f"Exact factorisation over $\\mathbb{{Q}}$ shows that $f$ has no factor of degree 1 to {n // 2}, so "
                    "it is irreducible." + tail}


def _octic_name(t) -> str:
    import octic_groups as og
    g = og.group(t)
    return f"${g.latex}$" if not g.named else f"${g.latex}$ ($8\\mathrm{{T}}{t}$)"


def _monomial(e) -> str:
    return "".join(f"y_{{{i}}}" + (f"^{{{k}}}" if k > 1 else "") for i, k in enumerate(e) if k)


def _why_not(row, disc, namer=None) -> str:
    name = (namer or _octic_name)(row["t"])
    if row["why"] == "parity":
        return (f"{name} consists of even permutations, but the discriminant is not a perfect square, so $G$ "
                "contains an odd permutation.")
    if row["why"] == "type":
        return (f"{name}: modulo ${row['prime']}$ the irreducible factors of $f$ have degrees "
                f"${_degrees(row['pattern'])}$, so by Dedekind's theorem $G$ contains a permutation with cycle type "
                f"${_type_text(row['pattern'])}$, and this subgroup contains none.")
    return (f"{name}: the invariant built from ${_monomial(row['e'])}$ takes ${row['index']}$ values on the roots, "
            "and none of them is an integer; if $G$ lay in a conjugate of this subgroup, one would be.")


_UNSOLVABLE_TEXT = {
    50: "$S_8 \\triangleright A_8 \\triangleright 1$, and $A_8$ is a non-abelian simple group of order 20160",
    49: "$A_8$ is a non-abelian simple group of order 20160",
    48: ("The eight translations form a normal subgroup $C_2^3$, and the quotient is $\\mathrm{GL}_3(\\mathbb{F}_2) = "
         "\\mathrm{PSL}_3(\\mathbb{F}_2)$, a non-abelian simple group of order 168"),
    43: ("$\\mathrm{PGL}_2(\\mathbb{F}_7) \\triangleright \\mathrm{PSL}_2(\\mathbb{F}_7) \\triangleright 1$, and "
         "$\\mathrm{PSL}_2(\\mathbb{F}_7)$ is a non-abelian simple group of order 168"),
    37: "$\\mathrm{PSL}_2(\\mathbb{F}_7)$ is a non-abelian simple group of order 168",
}


def _octic_steps(res, a, disc):
    import octic_groups as og
    G = og.BY_KEY[res.galois_group]
    steps = [_irreducibility_octic(a, disc)]
    scale = "" if res.scale == 1 else f" of the monic integer polynomial obtained from $y = {res.scale}x$"
    steps.append({"title": "How the group is found",
                  "body": "There are exactly 50 transitive permutation groups of degree 8, and all the subgroup "
                          "relations between them are known. The proof walks down this lattice. Suppose $G$ is known "
                          f"to lie in a group $K$, for some numbering $y_0,\\dots,y_7$ of the roots{scale}. Any smaller "
                          "transitive group lies in a maximal transitive subgroup $M$ of $K$, and each $M$ is tested "
                          "by one of three exact arguments. (a) Dedekind: the degrees of the irreducible factors of $f$ "
                          "modulo a prime not dividing the discriminant are the cycle type of an element of $G$. "
                          "(b) Parity: $G$ consists of even permutations exactly when the discriminant is a perfect "
                          "square. (c) Resolvent: take a polynomial $F$ in the roots that is fixed by $M$ and by no "
                          "other element of $K$; its $[K:M]$ images under $K$ are permuted by $G$ and are algebraic "
                          "integers, so an image fixed by all of $G$ is an ordinary integer. If none is an integer, "
                          "$G$ lies in no conjugate of $M$. If one image equals an integer $n$ and no other does, "
                          "$G$ lies in the conjugate of $M$ fixing that image, and the roots are renumbered so that "
                          "this conjugate is $M$ itself."})
    if res.steps:
        lines = []
        for s in res.steps:
            src, dst = _octic_name(s["from"]), _octic_name(s["to"])
            if s["even"]:
                lines.append(f"$G \\subseteq$ {src} and the discriminant ${disc}$ is a perfect square, so $G$ lies in "
                             f"the even permutations of that group, which form {dst}.")
            else:
                via = "" if s["transform"] == "y" else (
                    f", evaluated at the transformed roots $\\varphi(y_i)$ with $\\varphi(y) = {s['transform']}$ so that "
                    "its values are distinct")
                lines.append(f"From {src} to {dst}, of index ${s['index']}$: $F$ is the sum of the images of "
                             f"${_monomial(s['e'])}$ under the subgroup{via}. Of its ${s['index']}$ values, exactly one "
                             f"is the integer ${s['value']}$. So $G \\subseteq$ {dst}.")
        steps.append({"title": "Descending the lattice",
                      "body": " ".join(f"({i}) {ln}" for i, ln in enumerate(lines, 1)) +
                              " The integer values are certified exactly: the product of the differences between $n$ "
                              "and all the values of $F$ is an integer, and it is computed to be smaller than 1 in "
                              "absolute value, so it is 0."})
    name = _octic_name(G.t)
    if res.excluded:
        body = (f"The maximal transitive subgroups of {name} fall into ${len(res.excluded)}$ "
                f"class{'es' if len(res.excluded) != 1 else ''} up to conjugacy, and $G$ lies in none of them. " +
                " ".join(f"({i}) {_why_not(r, disc)}" for i, r in enumerate(res.excluded, 1)))
    else:
        body = (f"{name} has no proper transitive subgroup at all"
                + (": it has order 8 and acts regularly on the eight roots." if G.order == 8 else "."))
    steps.append({"title": "Nothing smaller is possible",
                  "body": body + f" Therefore $G = {G.latex}$, {G.description}, of order ${G.order}$."})

    if not res.solvable:
        steps.append({"title": "The group is not solvable",
                      "body": _UNSOLVABLE_TEXT[G.t] + ". A solvable group has only cyclic composition factors, so $G$ "
                              "is not solvable."})
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " Hence no root of $f$ can be written with rational numbers, arithmetic and "
                                       "roots of any degree."})
        return steps

    lab = lambda block: "\\{" + ", ".join(f"x_{{{i}}}" for i in block) + "\\}"      # noqa: E731
    runs = []
    for f in G.factors:                                       # "7 x C_2, 2 x C_3" rather than a long list
        if runs and runs[-1][0] == f:
            runs[-1][1] += 1
        else:
            runs.append([f, 1])
    factors = ", ".join(f"${n} \\times {f}$" if n > 1 else f"${f}$" for f, n in runs)      # separate formulas, so the line can wrap
    if res.structure == "pairs":
        system = res.action["blocks"]["pairs"][0]
        steps.append({"title": "The group is solvable",
                      "body": "With the roots numbered as on this page, every element of $G$ permutes the four pairs "
                              f"{', '.join('$' + lab(b) + '$' for b in system)} among themselves. The permutations with this "
                              "property form the wreath product $C_2 \\wr S_4 = C_2^4 \\rtimes S_4$ of order 384: the "
                              "normal subgroup $C_2^4$ swaps roots inside pairs and the quotient $S_4$ permutes the "
                              "pairs. Both are solvable, so $C_2 \\wr S_4$ is, and so is its subgroup $G$. The "
                              f"composition factors of $G$ are {factors}."})
        W = L(res.detail["W"].as_expr().subs(sp.Symbol("t"), sp.Symbol("w")))
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " The formula above follows the blocks. The sum and product of each pair lie "
                              f"in the quartic field generated by a root $w$ of ${W}$, and $$f(x) = c\\prod_{{W(w)=0}} "
                              "\\bigl(x^2 - a(w)\\,x + b(w)\\bigr)$$ with $a$, $b$ polynomials with rational "
                              "coefficients and $c$ the leading coefficient; this identity was verified in exact "
                              "arithmetic (as a resultant). Ferrari's method solves the quartic and the quadratic "
                              "formula does the rest."})
    elif res.structure == "quads":
        system = res.action["blocks"]["quads"][0]
        d = res.detail["d"]
        steps.append({"title": "The group is solvable",
                      "body": "With the roots numbered as on this page, every element of $G$ either preserves or "
                              f"swaps the two sets ${lab(system[0])}$ and ${lab(system[1])}$. The permutations with "
                              "this property form the wreath product $S_4 \\wr C_2 = (S_4 \\times S_4) \\rtimes C_2$ "
                              "of order 1152, which is solvable because $S_4$ is. So its subgroup $G$ is solvable. "
                              f"The composition factors of $G$ are {factors}."})
        steps.append({"title": "Conclusion",
                      "body": GALOIS + f" The formula above follows the blocks. Over $\\mathbb{{Q}}(\\sqrt{{{d}}})$ the "
                              "polynomial is the product of two quartics, one for each block, conjugate to each other; "
                              "this factorisation was verified in exact arithmetic. Each quartic is solved by Ferrari's "
                              f"method with coefficients in $\\mathbb{{Q}}(\\sqrt{{{d}}})$: a cube root $C_\\pm$ gives a "
                              "root $m_\\pm$ of its resolvent cubic, and two further square roots give the roots."})
    else:
        import septic
        inner = septic.GROUPS[res.inner.galois_group]
        steps.append({"title": "The group is solvable",
                      "body": "$G$ preserves no partition of the roots into blocks: it is primitive. It contains a "
                              "normal subgroup $V \\cong C_2^3$ of eight commuting permutations, which acts on the roots "
                              "as the translations of the three-dimensional space $\\mathbb{F}_2^3$, and the quotient "
                              f"$G/V$ is ${inner['latex']}$. Both are solvable, so $G$ is. The composition factors of "
                              f"$G$ are {factors}."})
        B = L(res.detail["septic"].as_expr().subs(sp.Symbol("t"), sp.Symbol("b")))
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " The formula above comes from the translations. Label the roots by the vectors "
                              "$v \\in \\mathbb{F}_2^3$. For each of the seven non-zero linear forms $c$ the signed sum "
                              "$\\theta_c = \\sum_v (-1)^{c(v)} y_v$ is sent to $\\pm\\theta_c$ by every translation, "
                              "so $\\theta_c^2$ is fixed by $V$, and $G/V$ permutes the seven squares transitively. "
                              f"They are the roots of $${B} = 0,$$ a septic with Galois group ${inner['latex']}$, which "
                              "is solved with seventh roots. Adding the $\\theta_c$ with the right signs and dividing "
                              "by 8 recovers each root."})
    return steps


def _octic_reducible_steps(res):
    import septic
    import sextic
    lc = res.poly.LC() / sp.Mul(*[f.LC() ** m for f, m in res.factors])
    parts = [] if lc == 1 else [L(lc)]
    for f, m in res.factors:
        body = rf"\left({L(f.as_expr())}\right)" if f.as_expr().is_Add else L(f.as_expr())
        parts.append(body if m == 1 else f"{body}^{{{m}}}")
    steps = [{"title": "Factorisation over the rationals",
              "body": f"$$f(x) = {r'\,'.join(parts)}.$$ Expanding the right-hand side confirms it, and each factor is "
                      "irreducible over $\\mathbb{Q}$."}]
    big = [p for p in res.parts if p["factor"].degree() >= 5]
    if not big:
        steps.append({"title": "Every factor has a solvable Galois group",
                      "body": "The factors have degree at most 4, so the Galois group of each is a subgroup of $S_4$, "
                              "which is solvable: $S_4 \\triangleright A_4 \\triangleright V_4 \\triangleright 1$ has "
                              "abelian quotients."})
    for p in big:
        deg = p["factor"].degree()
        if deg == 9:
            import nonic
            tex = nonic.GROUPS[p["group"]]["latex"]
        elif deg == 8:
            import octic
            tex = octic.GROUPS[p["group"]]["latex"]
        else:
            tex = (GROUP_TEX[p["group"]] if deg == 5 else sextic.GROUPS[p["group"]]["latex"] if deg == 6
                   else septic.GROUPS[p["group"]]["latex"])
        verdict = "solvable" if p["roots"] is not None else "not solvable"
        steps.append({"title": f"The factor of degree {deg}",
                      "body": f"The factor ${L(p['factor'].as_expr())}$ is irreducible with Galois group ${tex}$, which "
                              f"is {verdict}. Entering that factor on its own shows the full proof."})
    steps.append({"title": "Conclusion",
                  "body": GALOIS + (" Each factor is solvable by radicals, so every root of $f$ is a radical expression."
                                    if res.solvable else
                                    " One factor has a group that is not solvable, so its roots cannot be written "
                                    "in radicals: $f$ is not solvable by radicals.")})
    return steps


def build_octic_proof(res) -> dict:
    import octic
    real = res.real_root_count
    order = octic.GROUPS[res.galois_group]["order"] if res.galois_group else None
    facts = {"real": real, "nonreal": 8 - real, "order": order}
    heading = "Proof of solvability" if res.solvable else "Proof of insolvability"
    if not res.irreducible:
        return {"heading": heading, "steps": _octic_reducible_steps(res), "facts": facts}
    a = integer_model(res.coeffs)
    disc = int(sp.Poly(a, _x).discriminant())
    facts["discriminant_square"] = _is_square(disc)
    steps = _octic_steps(res, a, disc)
    if [sp.Rational(v) for v in a] != [sp.Rational(c) for c in res.coeffs]:
        steps[0]["body"] = (f"Rescaling does not change the roots, so in the reductions modulo primes below $f$ stands "
                            f"for the integer polynomial ${L(sp.Poly(a, _x).as_expr())}$. ") + steps[0]["body"]
    return {"heading": heading, "steps": steps, "facts": facts}


# ==========================================================================
# Nonics
# ==========================================================================
def _nonic_name(t) -> str:
    import nonic_groups as ng
    g = ng.group(t)
    return f"${g.latex}$" if not g.named else f"${g.latex}$ ($9\\mathrm{{T}}{t}$)"


_UNSOLVABLE_TEXT9 = {
    34: "$S_9 \\triangleright A_9 \\triangleright 1$, and $A_9$ is a non-abelian simple group of order 181440",
    33: "$A_9$ is a non-abelian simple group of order 181440",
    32: ("$\\mathrm{P\\Gamma L}_2(\\mathbb{F}_8) \\triangleright \\mathrm{PSL}_2(\\mathbb{F}_8) \\triangleright 1$ with "
         "quotient $C_3$, and $\\mathrm{PSL}_2(\\mathbb{F}_8)$ is a non-abelian simple group of order 504"),
    27: "$\\mathrm{PSL}_2(\\mathbb{F}_8)$ is a non-abelian simple group of order 504",
}


def _nonic_steps(res, a, disc):
    import nonic_groups as ng
    G = ng.BY_KEY[res.galois_group]
    steps = [_irreducibility_octic(a, disc, 9, "nine")]
    scale = "" if res.scale == 1 else f" of the monic integer polynomial obtained from $y = {res.scale}x$"
    steps.append({"title": "How the group is found",
                  "body": "There are exactly 34 transitive permutation groups of degree 9, and all the subgroup "
                          "relations between them are known. The proof walks down this lattice. Suppose $G$ is known "
                          f"to lie in a group $K$, for some numbering $y_0,\\dots,y_8$ of the roots{scale}. Any smaller "
                          "transitive group lies in a maximal transitive subgroup $M$ of $K$, and each $M$ is tested "
                          "by one of three exact arguments. (a) Dedekind: the degrees of the irreducible factors of $f$ "
                          "modulo a prime not dividing the discriminant are the cycle type of an element of $G$. "
                          "(b) Parity: $G$ consists of even permutations exactly when the discriminant is a perfect "
                          "square. (c) Resolvent: take a polynomial $F$ in the roots that is fixed by $M$ and by no "
                          "other element of $K$; its $[K:M]$ images under $K$ are permuted by $G$ and are algebraic "
                          "integers, so an image fixed by all of $G$ is an ordinary integer. If none is an integer, "
                          "$G$ lies in no conjugate of $M$. If one image equals an integer $n$ and no other does, "
                          "$G$ lies in the conjugate of $M$ fixing that image, and the roots are renumbered so that "
                          "this conjugate is $M$ itself."})
    if res.steps:
        lines = []
        for s in res.steps:
            src, dst = _nonic_name(s["from"]), _nonic_name(s["to"])
            if s["even"]:
                lines.append(f"$G \\subseteq$ {src} and the discriminant ${disc}$ is a perfect square, so $G$ lies in "
                             f"the even permutations of that group, which form {dst}.")
            else:
                via = "" if s["transform"] == "y" else (
                    f", evaluated at the transformed roots $\\varphi(y_i)$ with $\\varphi(y) = {s['transform']}$ so that "
                    "its values are distinct")
                lines.append(f"From {src} to {dst}, of index ${s['index']}$: $F$ is the sum of the images of "
                             f"${_monomial(s['e'])}$ under the subgroup{via}. Of its ${s['index']}$ values, exactly one "
                             f"is the integer ${s['value']}$. So $G \\subseteq$ {dst}.")
        steps.append({"title": "Descending the lattice",
                      "body": " ".join(f"({i}) {ln}" for i, ln in enumerate(lines, 1)) +
                              " The integer values are certified exactly: the product of the differences between $n$ "
                              "and all the values of $F$ is an integer, and it is computed to be smaller than 1 in "
                              "absolute value, so it is 0."})
    name = _nonic_name(G.t)
    if res.excluded:
        body = (f"The maximal transitive subgroups of {name} fall into ${len(res.excluded)}$ "
                f"class{'es' if len(res.excluded) != 1 else ''} up to conjugacy, and $G$ lies in none of them. " +
                " ".join(f"({i}) {_why_not(r, disc, _nonic_name)}" for i, r in enumerate(res.excluded, 1)))
    else:
        body = f"{name} has no proper transitive subgroup at all: it has order 9 and acts regularly on the nine roots."
    steps.append({"title": "Nothing smaller is possible",
                  "body": body + f" Therefore $G = {G.latex}$, {G.description}, of order ${G.order}$."})

    if not res.solvable:
        steps.append({"title": "The group is not solvable",
                      "body": _UNSOLVABLE_TEXT9[G.t] + ". A solvable group has only cyclic composition factors, so $G$ "
                              "is not solvable."})
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " Hence no root of $f$ can be written with rational numbers, arithmetic and "
                                       "roots of any degree."})
        return steps

    lab = lambda block: "\\{" + ", ".join(f"x_{{{i}}}" for i in block) + "\\}"      # noqa: E731
    runs = []
    for f in G.factors:
        if runs and runs[-1][0] == f:
            runs[-1][1] += 1
        else:
            runs.append([f, 1])
    factors = ", ".join(f"${n} \\times {f}$" if n > 1 else f"${f}$" for f, n in runs)
    if res.structure == "triples":
        system = res.action["blocks"]["triples"][0]
        steps.append({"title": "The group is solvable",
                      "body": "With the roots numbered as on this page, every element of $G$ permutes the three triples "
                              f"{', '.join('$' + lab(b) + '$' for b in system)} among themselves. The permutations with this "
                              "property form the wreath product $S_3 \\wr S_3 = S_3^3 \\rtimes S_3$ of order 1296: the "
                              "normal subgroup $S_3^3$ permutes roots inside the triples and the quotient $S_3$ permutes "
                              "the triples. Both are solvable, so $S_3 \\wr S_3$ is, and so is its subgroup $G$. The "
                              f"composition factors of $G$ are {factors}."})
        W = L(res.detail["W"].as_expr().subs(sp.Symbol("t"), sp.Symbol("w")))
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " The formula above follows the blocks. The sum, the sum of pairwise products "
                              "and the product of each triple lie in the cubic field generated by a root $w$ of "
                              f"${W}$, and $$f(x) = c\\prod_{{W(w)=0}} \\bigl(x^3 - a(w)\\,x^2 + b(w)\\,x - c(w)\\bigr)$$ "
                              "with $a$, $b$, $c$ polynomials with rational coefficients and the constant in front the "
                              "leading coefficient; this identity was verified in exact arithmetic (as a resultant). "
                              "Cardano's formula solves the cubic for $w$. Each factor is then a cubic with "
                              "coefficients in $\\mathbb{Q}(w)$: putting $x = a(w)/3 + u$ turns it into $u^3 + pu + q = 0$, "
                              "$C$ is a cube root of $-q/2 + \\sqrt{q^2/4 + p^3/27}$, and $u = \\zeta C - p/(3\\zeta C)$ "
                              "for the three cube roots of unity $\\zeta$."})
    else:
        m = res.detail["directions"]
        W = L(res.detail["W"].as_expr().subs(sp.Symbol("t"), sp.Symbol("w")))
        steps.append({"title": "The group is solvable",
                      "body": "$G$ preserves no partition of the roots into blocks: it is primitive. It contains a "
                              "normal subgroup $V \\cong C_3^2$ of nine commuting permutations, which acts on the roots "
                              "as the translations of the plane $\\mathbb{F}_3^2$, and the quotient $G/V$ of order "
                              f"${G.order // 9}$ is a group of linear maps of that plane, a subgroup of "
                              "$\\mathrm{GL}_2(\\mathbb{F}_3)$. That group has order 48 and is solvable, so $G$ is "
                              f"solvable. The composition factors of $G$ are {factors}."})
        degrees = [f.degree() for f, _ in res.detail["W"].factor_list()[1]]
        method = ("the quadratic formula" if max(degrees) <= 2 else "Cardano's formula" if max(degrees) == 3
                  else "Ferrari's method")
        some = ("the four pairs" if m == 4 else f"the pairs; here the resolvents of ${4 - m}$ of the four pairs vanish, "
                f"leaving ${m}$")
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " The formula above comes from the translations. Label the roots by the points "
                              "$v$ of the plane. For each of the eight non-trivial characters $\\chi$ of $V$ "
                              "(homomorphisms to the cube roots of unity) the Lagrange resolvent "
                              "$\\theta_\\chi = \\sum_v \\chi(v)\\,y_v$ is multiplied by a cube root of unity by every "
                              "translation, so $\\theta_\\chi^3$ is fixed by $V$. The characters come in four pairs "
                              "$\\{\\chi, \\bar\\chi\\}$, and $u = \\theta_\\chi^3 + \\theta_{\\bar\\chi}^3$ and "
                              f"$n = \\theta_\\chi\\theta_{{\\bar\\chi}}$ are fixed by $V$ too, while $G$ permutes {some}. "
                              f"So $u$ and $n$ are polynomials in a root $w$ of $${W} = 0,$$ which has rational "
                              f"coefficients and is solved by {method}. Then $\\theta_\\chi^3$ is a root of "
                              "$z^2 - uz + n^3$, $\\theta_{\\bar\\chi} = n/\\theta_\\chi$, and adding the resolvents "
                              "with the right cube roots of unity and dividing by 9 recovers each root. The square and "
                              "cube roots are principal values; the formula was checked numerically against the roots."})
    return steps


def build_nonic_proof(res) -> dict:
    import nonic
    real = res.real_root_count
    order = nonic.GROUPS[res.galois_group]["order"] if res.galois_group else None
    facts = {"real": real, "nonreal": 9 - real, "order": order}
    heading = "Proof of solvability" if res.solvable else "Proof of insolvability"
    if not res.irreducible:
        return {"heading": heading, "steps": _octic_reducible_steps(res), "facts": facts}
    a = integer_model(res.coeffs)
    disc = int(sp.Poly(a, _x).discriminant())
    facts["discriminant_square"] = _is_square(disc)
    steps = _nonic_steps(res, a, disc)
    if [sp.Rational(v) for v in a] != [sp.Rational(c) for c in res.coeffs]:
        steps[0]["body"] = (f"Rescaling does not change the roots, so in the reductions modulo primes below $f$ stands "
                            f"for the integer polynomial ${L(sp.Poly(a, _x).as_expr())}$. ") + steps[0]["body"]
    return {"heading": heading, "steps": steps, "facts": facts}


# ==========================================================================
# Decics
# ==========================================================================
def _decic_name(t) -> str:
    import decic_groups as dg
    g = dg.group(t)
    return f"${g.latex}$ ($10\\mathrm{{T}}{t}$)" if g.named else f"${g.latex}$"


_A6_TEXT = ("$\\mathrm{PSL}_2(\\mathbb{F}_9)$, which is isomorphic to $A_6$ and is a non-abelian simple group of order 360")
_UNSOLVABLE_TEXT10 = {
    45: "$S_{10} \\triangleright A_{10} \\triangleright 1$, and $A_{10}$ is a non-abelian simple group of order 1814400",
    44: "$A_{10}$ is a non-abelian simple group of order 1814400",
    35: "$G$ has a normal subgroup of index 4 equal to " + _A6_TEXT,
    32: "$G \\cong S_6$ has a normal subgroup of index 2 equal to " + _A6_TEXT,
    31: "$G$ has a normal subgroup of index 2 equal to " + _A6_TEXT,
    30: "$G$ has a normal subgroup of index 2 equal to " + _A6_TEXT,
    26: "$G$ is " + _A6_TEXT,
    13: "$S_5 \\triangleright A_5 \\triangleright 1$, and $A_5$ is a non-abelian simple group of order 60",
    7: "$A_5$ is a non-abelian simple group of order 60",
}


def _restricted_order(G, block):
    """Order of the group that the stabiliser of a block induces on it."""
    members = set(block)
    return len({tuple(p[i] for i in block) for p in G.elements if p[block[0]] in members})


def _decic_unsolvable_text(G, res) -> str:
    if G.t in _UNSOLVABLE_TEXT10:
        return _UNSOLVABLE_TEXT10[G.t]
    lab = lambda block: "\\{" + ", ".join(f"x_{{{i}}}" for i in block) + "\\}"      # noqa: E731
    if G.pairs:
        where = {i: k for k, b in enumerate(G.pairs) for i in b}
        image = len({tuple(where[p[b[0]]] for b in G.pairs) for p in G.elements})
        system = res.action["blocks"]["pairs"][0]
        name = "A_5" if image == 60 else "S_5"
        return ("With the roots numbered as on this page, every element of $G$ permutes the five pairs "
                f"{', '.join('$' + lab(b) + '$' for b in system)} among themselves, and the permutations of the five pairs "
                f"obtained this way form the group ${name}$. So ${name}$ is a quotient of $G$, and it contains the "
                "non-abelian simple group $A_5$ of order 60")
    system = res.action["blocks"]["halves"][0]
    name = "A_5" if _restricted_order(G, G.halves[0]) == 60 else "S_5"
    return ("With the roots numbered as on this page, every element of $G$ keeps or swaps the two blocks "
            f"{' and '.join('$' + lab(b) + '$' for b in system)}. The elements keeping them form a subgroup of index 2, "
            f"and they permute the five roots of the first block as the group ${name}$. So a subgroup of $G$ has "
            f"${name}$ as a quotient, and ${name}$ contains the non-abelian simple group $A_5$ of order 60")


def _decic_steps(res, a, disc):
    import decic_groups as dg
    G = dg.BY_KEY[res.galois_group]
    steps = [_irreducibility_octic(a, disc, 10, "ten")]
    scale = "" if res.scale == 1 else f" of the monic integer polynomial obtained from $y = {res.scale}x$"
    steps.append({"title": "How the group is found",
                  "body": "There are exactly 45 transitive permutation groups of degree 10, and all the subgroup "
                          "relations between them are known. The proof walks down this lattice. Suppose $G$ is known "
                          f"to lie in a group $K$, for some numbering $y_0,\\dots,y_9$ of the roots{scale}. Any smaller "
                          "transitive group lies in a maximal transitive subgroup $M$ of $K$, and each $M$ is tested "
                          "by one of three exact arguments. (a) Dedekind: the degrees of the irreducible factors of $f$ "
                          "modulo a prime not dividing the discriminant are the cycle type of an element of $G$. "
                          "(b) Parity: $G$ consists of even permutations exactly when the discriminant is a perfect "
                          "square. (c) Resolvent: take a polynomial $F$ in the roots that is fixed by $M$ and by no "
                          "other element of $K$; its $[K:M]$ images under $K$ are permuted by $G$ and are algebraic "
                          "integers, so an image fixed by all of $G$ is an ordinary integer. If none is an integer, "
                          "$G$ lies in no conjugate of $M$. If one image equals an integer $n$ and no other does, "
                          "$G$ lies in the conjugate of $M$ fixing that image, and the roots are renumbered so that "
                          "this conjugate is $M$ itself."})
    if res.steps:
        lines = []
        for s in res.steps:
            src, dst = _decic_name(s["from"]), _decic_name(s["to"])
            if s["even"]:
                lines.append(f"$G \\subseteq$ {src} and the discriminant ${disc}$ is a perfect square, so $G$ lies in "
                             f"the even permutations of that group, which form {dst}.")
            else:
                via = "" if s["transform"] == "y" else (
                    f", evaluated at the transformed roots $\\varphi(y_i)$ with $\\varphi(y) = {s['transform']}$ so that "
                    "its values are distinct")
                count = (f"Of its ${s['index']}$ values, exactly one is" if s["index"] > 2
                         else "It has two values, and exactly one of them is")
                lines.append(f"From {src} to {dst}, of index ${s['index']}$: $F$ is the sum of the images of "
                             f"${_monomial(s['e'])}$ under the subgroup{via}. {count} the integer ${s['value']}$. "
                             f"So $G \\subseteq$ {dst}.")
        steps.append({"title": "Descending the lattice",
                      "body": " ".join(f"({i}) {ln}" for i, ln in enumerate(lines, 1)) +
                              " The integer values are certified exactly: the product of the differences between $n$ "
                              "and all the values of $F$ is an integer, and it is computed to be smaller than 1 in "
                              "absolute value, so it is 0."})
    name = _decic_name(G.t)
    if res.excluded:
        body = (f"The maximal transitive subgroups of {name} fall into ${len(res.excluded)}$ "
                f"class{'es' if len(res.excluded) != 1 else ''} up to conjugacy, and $G$ lies in none of them. " +
                " ".join(f"({i}) {_why_not(r, disc, _decic_name)}" for i, r in enumerate(res.excluded, 1)))
    else:
        body = f"{name} has no proper transitive subgroup at all."
    steps.append({"title": "Nothing smaller is possible",
                  "body": body + f" Therefore $G = {G.latex}$, {G.description}, of order ${G.order}$."})

    if not res.solvable:
        steps.append({"title": "The group is not solvable",
                      "body": _decic_unsolvable_text(G, res) + ". A solvable group has only cyclic composition factors, "
                              "and so do its subgroups and quotients, so $G$ is not solvable."})
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " Hence no root of $f$ can be written with rational numbers, arithmetic and "
                                       "roots of any degree."})
        return steps

    lab = lambda block: "\\{" + ", ".join(f"x_{{{i}}}" for i in block) + "\\}"      # noqa: E731
    runs = []
    for f in G.factors:
        if runs and runs[-1][0] == f:
            runs[-1][1] += 1
        else:
            runs.append([f, 1])
    factors = ", ".join(f"${n} \\times {f}$" if n > 1 else f"${f}$" for f, n in runs)
    det = res.detail
    if res.structure == "pairs":
        system = res.action["blocks"]["pairs"][0]
        inner = GROUP_TEX[det["quintic_group"]]
        inner_order = {"C5": 5, "D5": 10, "F20": 20}[det["quintic_group"]]
        quotient = ("the Frobenius group $F_{20}$ of order 20" if inner_order == 20
                    else f"${inner}$ of order ${inner_order}$, a subgroup of the Frobenius group $F_{{20}}$")
        steps.append({"title": "The group is solvable",
                      "body": "With the roots numbered as on this page, every element of $G$ permutes the five pairs "
                              f"{', '.join('$' + lab(b) + '$' for b in system)} among themselves. The elements that keep "
                              "every pair in place can only swap the two roots inside pairs, so they form a subgroup of "
                              f"$C_2^5$, which is abelian. The quotient is the group in which $G$ permutes the five "
                              f"pairs: {quotient}, which is solvable. So $G$ is solvable. The composition factors of $G$ "
                              f"are {factors}."})
        W = L(det["W"].as_expr().subs(sp.Symbol("t"), sp.Symbol("w")))
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " The formula above follows the blocks. The sum and the product of each pair lie "
                              f"in the quintic field generated by a root $w$ of $${W} = 0,$$ and "
                              "$$f(x) = c\\prod_{W(w)=0} \\bigl(x^2 - a(w)\\,x + b(w)\\bigr)$$ with $a$, $b$ polynomials with "
                              "rational coefficients and the constant in front the leading coefficient; this identity was "
                              f"verified in exact arithmetic (as a resultant). The quintic has Galois group ${inner}$, so it "
                              "is solvable: its roots are $w = c + \\sum_j \\zeta^{k}\\rho_j$ with $\\rho_j$ fifth roots "
                              "(Lagrange resolvents; entering the quintic on its own shows that proof). The quadratic "
                              "formula then gives the two roots of each factor."})
    else:
        system = res.action["blocks"]["halves"][0]
        inner_order = _restricted_order(G, G.halves[0])
        inner = {5: "C_5", 10: "D_5", 20: "F_{20}"}[inner_order]
        acts = ("the Frobenius group $F_{20}$ of order 20" if inner_order == 20
                else f"the group ${inner}$ of order ${inner_order}$, a subgroup of the Frobenius group $F_{{20}}$")
        D = det["D"]
        steps.append({"title": "The group is solvable",
                      "body": "With the roots numbered as on this page, every element of $G$ keeps or swaps the two blocks "
                              f"{' and '.join('$' + lab(b) + '$' for b in system)}. The elements keeping them form a subgroup "
                              f"$H$ of index 2. On each block $H$ acts as {acts}, so $H$ is a subgroup of "
                              "$F_{20} \\times F_{20}$, "
                              "which is solvable; and $G/H \\cong C_2$. So $G$ is solvable. The composition factors of "
                              f"$G$ are {factors}."})
        m = det["pairs"]
        some = ("the two pairs $\\{1, 4\\}$ and $\\{2, 3\\}$" if m == 2
                else "the pairs $\\{1, 4\\}$ and $\\{2, 3\\}$; here the resolvents of one pair vanish, leaving the other")
        ext = ("a quadratic extension of that field" if det["extension"] is not None
               else f"$\\mathbb{{Q}}(\\sqrt{{{D}}})$ itself")
        steps.append({"title": "Conclusion",
                      "body": GALOIS + " The formula above follows the blocks. The fixed field of $H$ is "
                              f"$\\mathbb{{Q}}(\\sqrt{{{D}}})$, and over it $$f(x) = c\\,g(x)\\,\\bar g(x),\\qquad "
                              f"g(x) = {L(det['quintics'][0])},$$ with $\\bar g$ the conjugate quintic and $c$ the leading "
                              "coefficient; this identity was verified in exact arithmetic. Number the roots of $g$ so "
                              "that a 5-cycle of $H$ is $x_k \\mapsto x_{k+1}$. For $j = 1,\\dots,4$ the Lagrange "
                              "resolvent $r_j = \\sum_k \\zeta^{jk} x_k$ is multiplied by a fifth root of unity by that "
                              "cycle, so $r_j^5$ is fixed by it. The resolvents come in pairs: "
                              "$u = r_j^5 + r_{5-j}^5$ and $n = r_j r_{5-j}$ are fixed by the cycle too, and the rest of "
                              f"$H$ permutes {some}. So $u$ and $n$ lie in {ext}. Then $r_j^5$ is a root of "
                              "$z^2 - uz + n^5$, $r_{5-j} = n/r_j$, and adding the resolvents with the right fifth roots "
                              "of unity and dividing by 5 recovers each root of $g$; the roots of $\\bar g$ come from "
                              f"replacing $\\sqrt{{{D}}}$ by $-\\sqrt{{{D}}}$. The square and fifth roots are principal "
                              "values; the formula was checked numerically against the roots."})
    return steps


def build_decic_proof(res) -> dict:
    import decic
    real = res.real_root_count
    order = decic.GROUPS[res.galois_group]["order"] if res.galois_group else None
    facts = {"real": real, "nonreal": 10 - real, "order": order}
    heading = "Proof of solvability" if res.solvable else "Proof of insolvability"
    if not res.irreducible:
        return {"heading": heading, "steps": _octic_reducible_steps(res), "facts": facts}
    a = integer_model(res.coeffs)
    disc = int(sp.Poly(a, _x).discriminant())
    facts["discriminant_square"] = _is_square(disc)
    steps = _decic_steps(res, a, disc)
    if [sp.Rational(v) for v in a] != [sp.Rational(c) for c in res.coeffs]:
        steps[0]["body"] = (f"Rescaling does not change the roots, so in the reductions modulo primes below $f$ stands "
                            f"for the integer polynomial ${L(sp.Poly(a, _x).as_expr())}$. ") + steps[0]["body"]
    return {"heading": heading, "steps": steps, "facts": facts}

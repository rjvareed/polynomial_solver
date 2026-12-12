"""Tests for decic.py, decic_groups.py and the degree-10 parts of the app.

SymPy cannot name Galois groups of degree 10, so the classifier is validated in
three independent ways:
  * against published examples (classical ones, and number fields whose group
    label was read from the LMFDB for 10T18, 10T28, 10T30, 10T31 and 10T35);
  * against factor-degree statistics over primes the classifier does not use:
    the 43 groups below A10 all have different cycle-type distributions, and
    the group that explains the observed factor degrees best must be the one
    the solver names;
  * against the degrees of the irreducible factors of the resolvent of sums of
    two roots, which are the orbit lengths of the group on 2-sets.
"""
import itertools
import json
import math
import random
import shutil
import subprocess
from collections import Counter
from pathlib import Path

import mpmath as mp
import pytest
import sympy as sp
from sympy.abc import x

import app as webapp
import build_database as bd
import decic
import decic_groups as dg
import proof
from decic import solve_decic

X = sp.Symbol("X")
HERE = Path(__file__).resolve().parent


def coeffs(expr):
    return [int(c) for c in sp.Poly(sp.expand(sp.sympify(expr)), x).all_coeffs()]


PHI11 = "x**10 + x**9 + x**8 + x**7 + x**6 + x**5 + x**4 + x**3 + x**2 + x + 1"
# expression -> group.  The first block is classical; the second lists number fields of the LMFDB
# (label in the comment) under the Galois group the LMFDB gives for them.
KNOWN = {
    "x**10 - 2": "10T5",                                                   # degree of the splitting field is 40
    "x**10 - 3": "10T5",
    PHI11: "10T1",                                                         # the 11th cyclotomic field
    "x**10 - x**5 - 1": "10T4",                                            # fifth roots of the golden ratio: degree 20
    "x**10 - x - 1": "10T45",
    "x**10 - 2*x**9 + 2*x**8 + 4*x**7 + 14*x**6 - 16*x**5 - 8*x**4 - 4*x**3 + 16*x**2 - 12*x + 4": "10T18",   # 10.2.144649306296576.1
    "x**10 - x**9 - 8*x**8 + 7*x**7 + 18*x**6 - 17*x**5 - 4*x**4 + 26*x**3 - 12*x - 2": "10T18",               # 10.2.9040581643536.1
    "x**10 - 2*x**9 - x**8 + 4*x**6 - 8*x**5 - 4*x**4 + 12*x**2 + 8*x + 4": "10T28",                           # 10.2.841813590016.1
    "x**10 - 2*x**9 + 2*x**8 - 4*x**7 + 6*x**6 - 4*x**5 - 6*x**4 - 4*x**3 + 13*x**2 - 2*x + 4": "10T28",       # 10.2.2073600000000.1
    "x**10 - 3*x**9 + x**8 + 5*x**7 - 3*x**6 + 2*x**5 - x**4 - 5*x**3 + 2*x**2 + x + 1": "10T30",              # 10.0.245929148263683.1
    "x**10 - 2*x**9 + 9*x**8 - 7*x**2 + 14*x - 7": "10T30",                                                    # 10.2.55267035185152.1
    "x**10 - 2*x**9 + 3*x**8 + 12*x**6 - 24*x**5 - 12*x**4 + 36*x**2 - 8*x - 20": "10T31",                     # 10.2.1014454095446016.2
    "x**10 - x**9 - 6*x**8 + 12*x**7 + 72*x**4 - 72*x**3 + 36*x**2 - 36*x - 72": "10T31",                      # 10.2.5572562780160000.7
    "x**10 - 4*x**9 + 6*x**8 - 6*x**2 - 8*x - 4": "10T35",                                                     # 10.2.338151365148672.3
    "x**10 - 2*x**9 + 3*x**8 - 4*x**7 + 8*x**5 - 7*x**4 - 2*x**3 + 7*x**2 - 4*x + 1": "10T35",                 # 10.0.662747776000.1
}
M10 = "x**10 - 2*x**9 + 3*x**8 + 12*x**6 - 24*x**5 - 12*x**4 + 36*x**2 - 8*x - 20"
C5WR = [1, 0, -4, 0, 12, 6, -7, 0, 12, 4, 1]                              # C5 wr C2: Lehmer's quintic with n = sqrt(-1)
D5WR = [1, -2, 3, 0, 0, 2, 3, 0, 5, 0, 4]                                 # D5 wr C2
F20WR = [1, 0, 0, 0, 360, 4288, 0, 0, 169600, 1085440, 4775936]           # F20 wr C2
D5 = [1, 0, 6, 0, 25, 0, 48, 0, 64, 0, 47]                                # D5 acting on itself
A10 = [1, -2, 0, 0, 0, 0, 0, 0, -1, 2, -1]
S5_QUINTIC = [-1, -1, 0, 0, 0, 1]                                         # x^5 - x - 1, lowest degree first
A5_QUINTIC = [16, 20, 0, 0, 0, 1]                                         # x^5 + 20x + 16


# --------------------------------------------------------------------------
# the group table and the lattice
# --------------------------------------------------------------------------
def orbit_lengths(t, k):
    G = dg.group(t)
    left = {frozenset(s) for s in itertools.combinations(range(10), k)}
    out = []
    while left:
        start = next(iter(left))
        orbit, frontier = {start}, [start]
        while frontier:
            nxt = []
            for s in frontier:
                for g in G.generators:
                    image = frozenset(g[i] for i in s)
                    if image not in orbit:
                        orbit.add(image)
                        nxt.append(image)
            frontier = nxt
        left -= orbit
        out.append(len(orbit))
    return sorted(out)


UNSOLVABLE = [7, 11, 12, 13, 22, 26, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]


def test_the_forty_five_groups():
    assert len(dg.GROUPS) == 45
    for g in dg.GROUPS[:43]:
        elements = g.elements                                       # raises if the order is not the published one
        assert len({p[0] for p in elements}) == 10, g.key           # transitive
        assert len(set(elements)) == g.order
    assert [g.t for g in dg.GROUPS if g.primitive] == [7, 13, 26, 30, 31, 32, 35, 44, 45]
    assert sum(g.solvable for g in dg.GROUPS) == 24
    assert [g.t for g in dg.GROUPS if not g.solvable] == UNSOLVABLE
    # solvability from the derived series, independently of the table
    from sympy.combinatorics import Permutation, PermutationGroup
    for g in dg.GROUPS[:43]:
        assert PermutationGroup([Permutation(list(p)) for p in g.generators]).is_solvable == g.solvable, g.key
    # every solvable group is imprimitive: five blocks of two, two blocks of five, or both
    both = [g.t for g in dg.GROUPS if g.pairs and g.halves]
    assert both == [1, 2, 3, 4, 5, 11, 12, 22]
    assert [g.t for g in dg.GROUPS if g.solvable and g.pairs and not g.halves] == [8, 14, 15, 16, 23, 24, 25, 29]
    assert [g.t for g in dg.GROUPS if g.solvable and g.halves and not g.pairs] == [6, 9, 10, 17, 18, 19, 20, 21, 27, 28, 33]
    assert all(not g.primitive for g in dg.GROUPS if g.solvable)
    assert len(dg.group(2).blocks) == 6 and all(len(g.blocks) <= 2 for g in dg.GROUPS if g.t != 2)
    assert len({g.key for g in dg.GROUPS}) == 45 and len({g.library_name for g in dg.GROUPS}) == 45
    sizes = {"C_2": 2, "C_5": 5, "A_5": 60, "A_6": 360, "A_{10}": 1814400}
    for g in dg.GROUPS:
        assert math.prod(sizes[f] for f in g.factors) == g.order, g.key
        assert g.solvable == all(f.startswith("C_") for f in g.factors)
    # parity of the library generators against the published signs
    assert [g.t for g in dg.GROUPS if g.even] == [7, 8, 15, 18, 24, 26, 28, 31, 34, 37, 42, 44]


def test_solvable_groups_sit_in_the_two_wreath_products():
    """With five blocks of two the blocks are permuted through a subgroup of F20; with two
    blocks of five each block is permuted through one."""
    for g in dg.GROUPS:
        if not g.solvable:
            continue
        if g.pairs:
            where = {i: k for k, b in enumerate(g.pairs) for i in b}
            image = {tuple(where[p[b[0]]] for b in g.pairs) for p in g.elements}
            assert len(image) in (5, 10, 20), g.key
        if g.halves:
            assert proof._restricted_order(g, g.halves[0]) in (5, 10, 20), g.key
        if g.halves and not g.pairs:
            for cyc, block in zip(decic.block_cycles(g.t), g.halves):
                assert sorted(cyc) == sorted(block)
                # some element of the group rotates the block in this order
                assert any(all(p[cyc[k]] == cyc[(k + 1) % 5] for k in range(5)) for p in g.elements), g.key


def test_no_two_groups_have_the_same_cycle_statistics():
    """Unlike in degree 9, the cycle-type distributions separate all 43 groups below A10."""
    seen = {}
    for g in dg.GROUPS[:43]:
        key = tuple(sorted((c, sp.Rational(n, g.order)) for c, n in g.cycle_counts.items()))
        assert key not in seen, (g.key, seen.get(key))
        seen[key] = g.key
    assert len({tuple(sorted(g.cycle_types)) for g in dg.GROUPS[:43]}) == 43


def test_lattice_data():
    assert dg.LATTICE_LOADED
    assert {(e["t"], e["index"]) for e in dg.group(45).maximal} == {(44, 2), (43, 126), (39, 945), (35, 2520)}
    assert sorted((e["t"], e["index"]) for e in dg.group(44).maximal) == [(31, 2520), (37, 945), (42, 126)]
    assert sorted((e["t"], e["index"]) for e in dg.group(35).maximal) == [(5, 36), (30, 2), (31, 2), (32, 2)]
    assert sorted((e["t"], e["index"]) for e in dg.group(33).maximal) == [(27, 2), (28, 2)]
    assert all(not dg.group(t).maximal for t in (1, 2, 4, 7, 8, 18))    # no proper transitive subgroup
    for K in dg.GROUPS:
        for idx, e in enumerate(K.maximal):
            M = dg.group(e["t"])
            assert K.order == M.order * e["index"]
            gens = [dg.conjugate(e["rho"], p) for p in M.generators]
            if K.t <= 43:
                assert all(p in K.element_set for p in gens), (K.key, M.key)
            elif K.t == 44:
                assert all(dg.is_even(p) for p in gens)
            assert e["even"] == (e["index"] == 2 and not K.even and M.even)
            if not e["even"]:
                images = decic._edge_images(K.t, idx)              # raises unless there are exactly [K:M] images
                assert dg.IDENTITY in [tau for tau, _ in images]
                assert max(e["e"]) <= 4 and sum(e["e"]) <= 20      # no invariant needs the generic monomial
    reached, frontier = {45}, [45]
    while frontier:
        nxt = [e["t"] for t in frontier for e in dg.group(t).maximal if e["t"] not in reached]
        reached |= set(nxt)
        frontier = list(set(nxt))
    assert reached == set(range(1, 46))


# --------------------------------------------------------------------------
# Galois groups
# --------------------------------------------------------------------------
@pytest.mark.parametrize("expr", sorted(KNOWN))
def test_known_galois_groups(expr):
    res = solve_decic(coeffs(expr))
    assert res.irreducible and res.galois_group == KNOWN[expr]
    assert res.solvable == dg.BY_KEY[res.galois_group].solvable


def test_groups_known_from_their_construction():
    """Sums of two roots of a quintic with group S5 or A5 are permuted like the ten pairs from
    five things; a root plus a square root gives a product with C2."""
    assert decic.galois_group(bd.pair_sums10(S5_QUINTIC))[0] == "10T13"
    assert decic.galois_group(bd.pair_sums10(A5_QUINTIC))[0] == "10T7"
    assert decic.galois_group(bd.shifted10(S5_QUINTIC, 2))[0] == "10T22"
    assert decic.galois_group(bd.shifted10(A5_QUINTIC, 3))[0] == "10T11"
    assert decic.galois_group(bd.shifted10([-2, 0, 0, 0, 0, 1], 3))[0] == "10T5"       # x^5 - 2 and sqrt 3
    # the same quintic in x^2: the wreath product, or its even part when -g(0) is a square
    assert decic.galois_group(bd.quintic_in_square(S5_QUINTIC))[0] == "10T37"         # x^10 - x^2 - 1
    assert decic.galois_group(bd.quintic_in_square([1, -1, 0, 0, 0, 1]))[0] == "10T39"


def _distributions():
    out = {g.key: {c: n / g.order for c, n in g.cycle_counts.items()} for g in dg.GROUPS[:43]}
    full = {}
    for c in dg.ALL_TYPES:
        d = 1
        for k in set(c):
            d *= math.factorial(c.count(k)) * k ** c.count(k)
        full[c] = 1 / d
    out["10T45"] = full
    out["10T44"] = {c: 2 * v for c, v in full.items() if c in dg.EVEN_TYPES}
    return out


DISTRIBUTIONS = _distributions()
_PHIS = [lambda y: y, lambda y: y * y + y, lambda y: y**3 - 2 * y, lambda y: y**4 + y, lambda y: y**5 + y * y,
         lambda y: y**9 + y**4]


def resolvent_degrees(c, k=2):
    """Degrees of the irreducible factors of prod (X - sum of k roots), from a squarefree instance."""
    for phi in _PHIS:
        with mp.workdps(60):
            y = mp.polyroots([mp.mpf(v) for v in c], maxsteps=500, extraprec=600)
            t = [phi(v) for v in y]
            size = sum(float(mp.log10(abs(sum(t[i] for i in s)) + 1)) for s in itertools.combinations(range(10), k))
        with mp.workdps(int(size * 1.5) + 80):
            y = mp.polyroots([mp.mpf(v) for v in c], maxsteps=2000, extraprec=4000)
            t = [phi(v) for v in y]
            co = [mp.mpf(1)]
            for s in itertools.combinations(range(10), k):
                v = sum(t[i] for i in s)
                co = [(co[i] if i < len(co) else 0) - (v * co[i - 1] if i > 0 else 0) for i in range(len(co) + 1)]
            ints = [int(mp.nint(mp.re(v))) for v in co]
            assert all(abs(v - n) < mp.mpf(10) ** -20 for v, n in zip(co, ints))
        P = sp.Poly(ints, X)
        if P.gcd(P.diff()).degree() == 0:
            return sorted(f.degree() for f, _ in P.factor_list()[1])
    return None


def independent_checks(c, key, sets=True, primes=(400, 6000), margin=5.0):
    """Problems found with the claim that the decic c has Galois group `key` (see the module docstring)."""
    seen = Counter()
    for p in sp.primerange(*primes):                                # the classifier itself only uses p < 400
        pat = bd.pattern(c, p)
        if pat is not None:
            seen[pat] += 1
    scores = {k: sum(n * math.log(d[pat]) for pat, n in seen.items())
              for k, d in DISTRIBUTIONS.items() if all(pat in d for pat in seen)}
    problems = []
    if key not in scores:
        problems.append(("cycle type not in the group", [pat for pat in seen if pat not in DISTRIBUTIONS[key]]))
    else:
        ranked = sorted(scores, key=lambda k: -scores[k])
        if ranked[0] != key:
            problems.append(("another group fits the factor degrees better", ranked[0]))
        elif len(ranked) > 1 and scores[key] - scores[ranked[1]] < margin:
            problems.append(("not separated from", ranked[1]))
    t = int(key[3:])
    if sets and t <= 43:
        got = resolvent_degrees(c)
        if got is not None and got != orbit_lengths(t, 2):
            problems.append(("2-set resolvent", got, orbit_lengths(t, 2)))
    return problems


@pytest.mark.parametrize("c", [coeffs("x**10 - 2"), coeffs(PHI11), coeffs("x**10 - 2*x**5 - 2"), coeffs(M10), C5WR, D5WR, F20WR, D5,
                               coeffs("x**10 - 5*x**6 + 5*x**2 - 3"), coeffs("x**10 - 4*x**9 + 6*x**8 - 6*x**2 - 8*x - 4")])
def test_groups_agree_with_prime_statistics_and_resolvents(c):
    res = solve_decic(c)
    assert independent_checks(c, res.galois_group) == []


def test_wrong_group_is_detected_by_the_independent_checks():
    """The checks have teeth: a neighbouring group fails them."""
    assert independent_checks(coeffs("x**10 - 2"), "10T3", sets=False) != []
    assert independent_checks(coeffs("x**10 - 2"), "10T17", sets=False) != []
    assert independent_checks(coeffs(M10), "10T26", sets=False) != [] and independent_checks(coeffs(M10), "10T35", sets=False) != []
    assert independent_checks(F20WR, "10T27", sets=False) != [] and independent_checks(F20WR, "10T28", sets=False) != []
    assert independent_checks(coeffs("x**10 - x - 1"), "10T44", sets=False) != []
    # the two actions of S5 on ten points have different orbits on pairs of roots
    assert orbit_lengths(12, 2) != orbit_lengths(13, 2)
    s5 = bd.pair_sums10(S5_QUINTIC)
    assert independent_checks(s5, "10T13") == [] and independent_checks(s5, "10T12") != []


def test_descent_certificates():
    res = solve_decic(coeffs("x**10 - 2"))
    assert [(s["from"], s["to"]) for s in res.steps] == [(45, 43), (43, 41), (41, 27), (27, 17), (17, 5)]
    assert all(isinstance(s["value"], int) and not s["even"] for s in res.steps)
    assert {e["t"] for e in res.excluded} == {3, 4} and {e["why"] for e in res.excluded} == {"type"}
    s10 = solve_decic(coeffs("x**10 - x - 1"))
    assert s10.steps == [] and {e["t"] for e in s10.excluded} == {44, 43, 39, 35}
    assert all(e["why"] in ("type", "parity") for e in s10.excluded)        # settled without any numerics
    for e in s10.excluded:
        if e["why"] == "type":
            assert bd.pattern(coeffs("x**10 - x - 1"), e["prime"]) == e["pattern"]
            assert e["pattern"] not in dg.types_of(e["t"])
    m10 = solve_decic(coeffs(M10))
    assert [s["to"] for s in m10.steps] == [44, 31] and m10.steps[0]["even"] and m10.steps[1]["index"] == 2520
    assert [(e["t"], e["why"]) for e in m10.excluded] == [(26, "type")] or [e["t"] for e in m10.excluded] == [26]
    a10 = solve_decic(A10)
    assert a10.galois_group == "10T44" and [s["to"] for s in a10.steps] == [44]


def test_double_precision_screen_agrees_with_full_precision():
    """The quick evaluation of the invariants may only discard images that are far from integers."""
    for c in (coeffs("x**10 - 2"), coeffs(PHI11), coeffs(M10)):
        roots = decic._Roots(c)
        for t, idx in ((45, 1), (45, 3), (44, 2)):
            images = decic._edge_images(t, idx)
            with mp.workdps(64):
                y = roots.at(64)
                quick = decic._float_values(images, [complex(v) for v in y])
                exact = decic._values(images, y)
                assert quick is not None
                for (v, err), w in zip(quick, exact):
                    assert abs(mp.mpc(v) - w) <= err


# --------------------------------------------------------------------------
# radical formulas
# --------------------------------------------------------------------------
def formula_values(res, digits=40):
    with mp.workdps(60):
        return decic.evaluate_lines(res.lines, res.where, digits)


def as_mp(v):
    return mp.mpc(str(sp.re(v)), str(sp.im(v)))


@pytest.mark.parametrize("c, key, inner", [
    (coeffs("x**10 - 2"), "10T5", "F20"), (coeffs("x**10 - 3"), "10T5", "F20"), (coeffs(PHI11), "10T1", "C5"), (D5, "10T2", "D5"),
    (coeffs("x**10 - x**5 - 1"), "10T4", "F20"), (coeffs("x**10 - 5*x**6 + 5*x**2 - 3"), "10T29", "F20"),
    (bd.family10("cyclic-x2", 0, 1), "10T14", "C5"), (bd.family10("dihedral10", 0, 1, 2), "10T3", "D5"),
    ([1, 0, -1, 0, -4, 0, 3, 0, 3, 0, -1], "10T8", "C5"), ([1, 0, -5, 0, 10, 0, -10, 0, 16, 0, 32], "10T16", "D5"),
])
def test_radical_roots_in_five_blocks_of_two(c, key, inner):
    res = solve_decic(c)
    assert res.galois_group == key and res.solvable and res.structure == "pairs"
    assert len(res.lines) == 10 and res.max_error < sp.Float("1e-35") and res.roots is None
    det = res.detail
    assert det["quintic_group"] == inner and det["W"].degree() == 5 and det["W"].is_irreducible
    assert all(co.is_Integer for co in det["W"].all_coeffs())
    # the exact certificate, recomputed: Res_t(W, y^2 - a y + b) is the polynomial
    t, y = sp.Symbol("t"), sp.Symbol("y")
    back = sp.resultant(det["W"].as_expr(), y**2 - det["a"].as_expr() * y + det["b"].as_expr(), t)
    assert sp.Poly(back, y) == sp.Poly(c, y)
    # the formulas, evaluated from their definitions with principal roots, are the ten roots
    values = formula_values(res)
    with mp.workdps(60):
        listed = [as_mp(v) for v in res.numeric_roots]
        for k in range(5):                                   # the two roots of a block, in either order
            pair = sorted((values[2 * k], values[2 * k + 1]), key=lambda v: (float(mp.re(v)), float(mp.im(v))))
            want = sorted((listed[2 * k], listed[2 * k + 1]), key=lambda v: (float(mp.re(v)), float(mp.im(v))))
            assert all(abs(p - q) < mp.mpf(10) ** -25 for p, q in zip(pair, want))
        for v in values:
            assert abs(mp.polyval([mp.mpf(k) for k in c], v)) < mp.mpf(10) ** -25 * (1 + abs(v)) ** 10
    names = [str(sym) for sym, _ in res.where]
    assert names[0] == "zeta" and [n for n in names if n.startswith("w_")] == [f"w_{k}" for k in range(5)]
    assert res.action["blocks"]["pairs"][0] == [[0, 1], [2, 3], [4, 5], [6, 7], [8, 9]]    # listed block by block


def test_known_closed_forms():
    res = solve_decic(coeffs("x**10 - 2"))
    assert res.detail["W"] == sp.Poly(sp.Symbol("t")**5 - 2, sp.Symbol("t"))
    assert sp.sstr(res.lines[0]) == "sqrt(w_0)" and sp.sstr(res.lines[1]) == "-sqrt(w_0)"
    assert (sp.Symbol("rho_3"), sp.root(2, 5)) in res.where or any(e == sp.root(2, 5) for _, e in res.where)
    # x^10 - 2x^5 - 2: the roots are the fifth roots of 1 + sqrt 3 and 1 - sqrt 3
    res = solve_decic(coeffs("x**10 - 2*x**5 - 2"))
    assert res.structure == "halves" and res.detail["D"] == 3 and res.detail["pairs"] == 1
    where = dict(res.where)
    assert where[sp.Symbol("u_0")] == 1 + sp.sqrt(3) and where[sp.Symbol("u_1")] == 1 - sp.sqrt(3)
    assert where[sp.Symbol("T_0")] == sp.root(sp.Symbol("u_0"), 5)
    assert all(str(sym)[0] in "zuT" for sym, _ in res.where)                # no n, d or R: one resolvent of each pair vanishes


@pytest.mark.parametrize("c, key, pairs, extension", [
    (coeffs("x**10 - 2*x**5 - 2"), "10T17", 1, False), (C5WR, "10T6", 2, True), (D5WR, "10T21", 2, True), (F20WR, "10T33", 2, True),
    (coeffs("x**10 - 2*x**9 + 2*x**8 + 4*x**7 + 14*x**6 - 16*x**5 - 8*x**4 - 4*x**3 + 16*x**2 - 12*x + 4"), "10T18", 2, True),
    (coeffs("x**10 - 2*x**9 - x**8 + 4*x**6 - 8*x**5 - 4*x**4 + 12*x**2 + 8*x + 4"), "10T28", 2, True),
    ([1, -4, 4, 6, -19, 22, -13, 0, 7, -4, 1], "10T9", 2, None), ([1, 0, 0, 0, 0, -2, 0, 0, 0, 0, -4], "10T10", 1, False),
    ([1, 0, -10, 0, 35, -2, -50, 10, 25, -10, 2], "10T19", 1, False), ([1, 0, -10, 0, 35, -4, -50, 20, 25, -20, -92], "10T20", 1, False),
    ([1, 0, -10, 0, 35, -2, -50, 10, 25, -10, -1], "10T27", 1, False),
])
def test_radical_roots_in_two_blocks_of_five(c, key, pairs, extension):
    res = solve_decic(c)
    assert res.galois_group == key and res.solvable and res.structure == "halves"
    assert res.action["blocks"]["pairs"] == [] and len(res.action["blocks"]["halves"]) == 1
    det = res.detail
    assert det["pairs"] == pairs and (extension is None or (det["extension"] is not None) == extension)
    D = det["D"]
    assert D not in (0, 1) and all(D % (p * p) for p in (2, 3, 5, 7))
    # f = g * conj(g) over Q(sqrt D), exactly
    g, gbar = det["quintics"]
    assert sp.expand(g * gbar - sp.Poly(c, x).as_expr() / c[0]) == 0
    assert sp.expand(gbar - g.subs(sp.sqrt(D), -sp.sqrt(D))) == 0 and g != gbar
    # the formulas, evaluated from their definitions with principal roots, give the roots in the listed order
    values = formula_values(res)
    with mp.workdps(60):
        for v, root in zip(values, res.numeric_roots):
            assert abs(v - as_mp(root)) < mp.mpf(10) ** -28
            assert abs(mp.polyval([mp.mpf(k) for k in c], v)) < mp.mpf(10) ** -25 * (1 + abs(v)) ** 10
    assert res.max_error < sp.Float("1e-35")
    # each block is listed in a cyclic order that the group rotates
    elements = dg.closure([tuple(p) for p in res.action["generators"]])
    for cyc, block in zip(res.action["cycles"], res.action["blocks"]["halves"][0]):
        assert sorted(cyc) == block
        assert any(all(p[cyc[k]] == cyc[(k + 1) % 5] for k in range(5)) for p in elements)
    # every root of a block uses the fifth roots of its own block: T for each pair, R = n / T unless n = 0
    names = [str(sym) for sym, _ in res.where]
    assert names[0] == "zeta" and sum(n.startswith("T_") for n in names) == 2 * pairs
    for row in det["exponents"]:
        assert len(row) == pairs and all(0 <= a < 5 for a in row)


def test_branch_conventions_do_not_depend_on_rounding_noise():
    """Radicands on the negative real axis (here 1 - sqrt 3) are treated as exactly real, and
    the formula is settled at the starting precision."""
    res = solve_decic(coeffs("x**10 - 2*x**5 - 2"))
    assert res.precision <= 512 and res.max_error < sp.Float("1e-40")
    res = solve_decic(coeffs("x**10 + 2*x**5 - 1"))                       # x^5 = -1 +- sqrt 2
    assert res.solvable and res.max_error < sp.Float("1e-40")


# --------------------------------------------------------------------------
# the action on the listed roots
# --------------------------------------------------------------------------
@pytest.mark.parametrize("c", [coeffs("x**10 - 2"), coeffs(PHI11), D5, C5WR, coeffs("x**10 - 2*x**5 - 2"), coeffs(M10),
                               bd.pair_sums10(A5_QUINTIC)])
def test_group_action_on_the_listed_roots(c):
    """The permutations reported form a group of the right order and class, preserve the
    reported blocks, and fix a generic polynomial of the roots: the sum over the group of
    a monomial with trivial stabiliser is then an ordinary integer."""
    res = solve_decic(c)
    G = dg.BY_KEY[res.galois_group]
    elements = dg.closure([tuple(g) for g in res.action["generators"]])
    assert len(elements) == G.order
    assert Counter(dg.cycle_type(p) for p in elements) == Counter(G.cycle_counts)
    if res.action["elements"] is not None:
        assert sorted(tuple(p) for p in res.action["elements"]) == sorted(elements)
    for kind, size in (("pairs", 2), ("halves", 5)):
        for system in res.action["blocks"][kind]:
            blocks = {frozenset(b) for b in system}
            assert sorted(i for b in system for i in b) == list(range(10)) and all(len(b) == size for b in system)
            for g in res.action["generators"]:
                assert all(frozenset(g[i] for i in b) in blocks for b in system)
    with mp.workdps(160):
        y = mp.polyroots([mp.mpf(v) for v in c], maxsteps=500, extraprec=1200)
        listed = [min(y, key=lambda z: abs(z - as_mp(v))) for v in res.numeric_roots]
        assert len({id(v) for v in listed}) == 10
        for exps in ((0, 1, 2, 3, 4, 5, 6, 7, 8, 9), (3, 0, 5, 1, 8, 2, 9, 6, 4, 7)):
            t = [v * v + v for v in listed]
            total = sum(mp.fprod(t[p[i]] ** exps[i] for i in range(10)) for p in elements)
            assert abs(total - mp.nint(mp.re(total))) < mp.mpf(10) ** -50


def test_block_systems_reported():
    blocks = solve_decic(coeffs("x**10 - 2")).action["blocks"]
    assert len(blocks["pairs"]) == 1 and len(blocks["halves"]) == 1
    d5 = solve_decic(D5).action["blocks"]
    assert len(d5["pairs"]) == 5 and len(d5["halves"]) == 1          # D5 acting on itself: five ways to pair the roots
    assert solve_decic(coeffs("x**10 - x - 1")).action["blocks"] == {"pairs": [], "halves": []}
    assert solve_decic(coeffs("x**10 - x**2 - 1")).action["blocks"]["halves"] == []


# --------------------------------------------------------------------------
# other inputs
# --------------------------------------------------------------------------
def test_non_monic_and_rational_coefficients():
    for c, key in (([2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], "10T5"), (["1/2", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-7"], "10T5"),
                   (["3", "0", "0", "0", "0", "2", "0", "0", "0", "0", "-5"], None)):
        res = solve_decic(c)
        assert res.solvable and (key is None or res.galois_group == key)
        values = formula_values(res)
        with mp.workdps(60):
            poly = [mp.mpf(sp.Rational(k).p) / sp.Rational(k).q for k in res.coeffs]
            for v in values:
                assert abs(mp.polyval(poly, v)) < mp.mpf(10) ** -25 * (1 + abs(v)) ** 10
    # scaling the variable or the polynomial does not change the group or the kind of formula
    base = sp.Poly(C5WR, x).as_expr()
    for expr in (base.subs(x, 2 * x), base.subs(x, x / 3), 5 * base, base.subs(x, x + 1)):
        res = solve_decic(sp.Poly(expr, x).all_coeffs())
        assert res.galois_group == "10T6" and res.structure == "halves" and res.max_error < sp.Float("1e-35")


def test_random_decics_are_s10_or_consistent():
    rng = random.Random(10)
    for _ in range(40):
        c = [1] + [rng.randint(-9, 9) for _ in range(10)]
        res = solve_decic(c)
        if res.irreducible:
            assert independent_checks(c, res.galois_group, sets=False, primes=(400, 2500)) == []
            assert res.solvable == dg.BY_KEY[res.galois_group].solvable


def residual(res, expr):
    v = sp.N(expr, 50)
    return abs(sp.N(res.poly.as_expr().subs(x, v), 50)) / (1 + abs(v)) ** 10


M9 = "x**9 - 3*x**8 + 12*x**7 - 12*x**6 + 12*x**5 - 12*x**4 + 12*x**3 - 12*x**2 + 9*x - 3"


@pytest.mark.parametrize("expr, solvable, exact", [
    ("x**10 - 1", True, 10), ("(x**9 - 2)*x", True, 10), ("(x**5 - 2)*(x**5 - 3)", True, 10),
    ("(x**5 - x - 1)*(x**5 - 2)", False, 5), ("(x**9 - x - 1)*(x + 1)", False, 1), ("(x**2 + x + 1)**5", True, 10),
    ("(x**8 - 2)*(x**2 - 3)", True, 10), ("(x**7 - 2)*(x**3 - 2)", True, 10), ("(x**6 - 2)*(x**4 - 3)", True, 10),
    (f"({M9})*(x - 1)", True, 10),                                       # a nonic factor with primitive solvable group
])
def test_reducible_decics(expr, solvable, exact):
    res = solve_decic(coeffs(expr))
    assert not res.irreducible and res.galois_group is None
    assert res.solvable == solvable
    assert sum(m for _, m in res.roots) == exact
    if "x**9 - 3" not in expr:                                           # that one is checked through its named symbols
        for r, _ in res.roots:
            assert residual(res, r) < sp.Float("1e-18")
    assert len(res.numeric_roots) == 10 and res.max_error < sp.Float("1e-20")


def test_errors_and_cli(capsys):
    with pytest.raises(ValueError):
        solve_decic([1, 2, 3])
    with pytest.raises(ValueError):
        solve_decic([0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])
    assert decic.main(["1", "0", "0", "0", "0", "0", "0", "0", "0", "0", "-2"]) == 0
    out = capsys.readouterr().out
    assert "10T5" in out and "SOLVABLE BY RADICALS: YES" in out and "x0 = " in out and "five blocks of two" in out
    assert decic.main(["1", "0", "0", "0", "0", "0", "0", "0", "0", "-1", "-1"]) == 0
    assert "SOLVABLE BY RADICALS: NO" in capsys.readouterr().out
    assert decic.main([str(v) for v in C5WR]) == 0
    out = capsys.readouterr().out
    assert "two blocks of five" in out and "T_3 = " in out and "order 50" in out


# --------------------------------------------------------------------------
# proofs and the web API
# --------------------------------------------------------------------------
def test_decic_proofs():
    for c, words in ((coeffs("x**10 - 2"), ["Eisenstein", "Descending the lattice", "five pairs", "F_{20}", "resultant"]),
                     (C5WR, ["two blocks", "index 2", "Lagrange", "\\sqrt{-1}", "$2 \\times C_5$"]),
                     (coeffs("x**10 - 2*x**5 - 2"), ["\\sqrt{3}", "vanish", "F_{20} \\times F_{20}"]),
                     (coeffs("x**10 - x - 1"), ["A_{10}", "non-abelian simple", "Dedekind"]),
                     (coeffs(M10), ["360", "perfect square", "A_6"]),
                     (coeffs("x**10 - x**2 - 1"), ["five pairs", "quotient", "S_5"]),
                     ([1, -2, 1, 0, 1, 0, -2, -2, 1, 2, 1], ["index 2", "A_5", "first block"]),
                     (coeffs("(x**5 - x - 1)*(x**5 - 2)"), ["Factorisation", "not solvable"]),
                     (coeffs("(x**9 - x - 1)*(x + 1)"), ["degree 9", "S_9"])):
        res = solve_decic(c)
        p = proof.build_decic_proof(res)
        text = " ".join(s["title"] + " " + s["body"] for s in p["steps"])
        assert p["heading"] == ("Proof of solvability" if res.solvable else "Proof of insolvability")
        for w in words:
            assert w in text, (c, w)
        assert text.count("$") % 2 == 0
        assert p["facts"]["real"] + p["facts"]["nonreal"] == 10
    # every unsolvable group has its own reason
    for t in UNSOLVABLE:
        G = dg.group(t)
        assert t in proof._UNSOLVABLE_TEXT10 or G.pairs or G.halves


@pytest.fixture()
def client():
    webapp.app.config.update(TESTING=True)
    return webapp.app.test_client()


def solve(client, c):
    r = client.post("/api/solve", json={"coeffs": [str(v) for v in c]})
    assert r.status_code == 200
    return r.get_json()


def test_api_decic(client):
    d = solve(client, coeffs("x**10 - 2"))
    assert d["ok"] and d["degree"] == 10 and d["kind"] == "decic" and d["solvable"]
    assert d["group"]["name"] == "10T5" and d["group"]["order"] == 40 and d["structure"] == "pairs"
    assert len(d["lines"]) == 10 and d["roots_full"] is None and len(d["numeric"]) == 10 and d["check_places"] >= 40
    assert d["action"]["order"] == 40 and len(d["action"]["elements"]) == 40 and d["action"]["cycles"] is None
    assert d["action"]["blocks"]["pairs"] == [[[0, 1], [2, 3], [4, 5], [6, 7], [8, 9]]] and len(d["action"]["blocks"]["halves"]) == 1
    assert d["action"]["factors"] == ["C_2", "C_2", "C_2", "C_5"] and d["action"]["solvable"]
    assert any("10T45 to 10T43" in r["label"] for r in d["details"]["rows"])
    assert [w["name"] for w in d["where"]][:2] == ["\\zeta", "\\rho_{3}"] and d["lines"][0]["rhs"] == "\\sqrt{w_{0}}"

    d = solve(client, C5WR)
    assert d["structure"] == "halves" and d["check_places"] >= 40 and d["group"]["name"] == "10T6"
    assert len(d["action"]["cycles"]) == 2 and d["action"]["blocks"]["pairs"] == [] and d["action"]["note"] is None
    assert d["lines"][0]["rhs"].startswith("\\frac{2 i}{5} + \\frac{1}{5}\\left(T_{0} + R_{0} + ")
    names = [w["name"] for w in d["where"]]
    assert names[:6] == ["\\zeta", "u_{0}", "n_{0}", "d_{0}", "T_{0}", "R_{0}"] and len(names) == 21
    assert all(line["rhs"].count("T_{") == 2 and line["rhs"].count("R_{") == 2 for line in d["lines"])
    d = solve(client, coeffs("x**10 - 2*x**5 - 2"))
    assert d["lines"][0]["rhs"] == "\\zeta T_{0}" and d["lines"][1]["rhs"] == "T_{1}"

    d = solve(client, coeffs("x**10 - x - 1"))
    assert d["kind"] == "unsolvable" and not d["solvable"] and d["group"]["name"] == "10T45"
    assert d["action"]["elements"] is None and len(d["action"]["generators"]) >= 2 and "Every permutation" in d["action"]["note"]
    d = solve(client, coeffs(M10))
    assert d["group"]["name"] == "10T31" and "projective line" in d["action"]["note"] and "z^3" in d["action"]["note"]
    d = solve(client, bd.pair_sums10(S5_QUINTIC))
    assert d["group"]["name"] == "10T13" and "pairs" in d["action"]["note"]

    d = solve(client, coeffs("(x**5 - x - 1)*(x**5 - 2)"))
    assert d["kind"] == "reducible" and d["unsolved"]["degree"] == 5 and len(d["roots"]) == 5
    d = solve(client, coeffs("(x**9 - x - 1)*(x + 1)"))
    assert d["unsolved"]["degree"] == 9 and d["unsolved"]["group"] == "S_9"
    d = solve(client, coeffs(f"({M9})*(x - 1)"))
    assert d["kind"] == "reducible" and d["solvable"] and len(d["roots"]) == 10

    r = client.post("/api/solve", json={"coeffs": ["1"] * 62})
    assert r.status_code == 400 and "degree 1 to 60" in r.get_json()["error"]
    r = client.post("/api/formats", json={"coeffs": [str(v) for v in coeffs("x**10 - 2")], "digits": 30})
    assert r.get_json()["ok"] and len(r.get_json()["roots"]) == 10


# --------------------------------------------------------------------------
# generator families
# --------------------------------------------------------------------------
JS_CASES = (
    [("quad-x5", {"a": a, "b": b}, ("quad-x5", a, b)) for a, b in ((-2, -2), (3, 7), (0, 5), (-9, 9))]
    + [("pure10", {"a": 7}, ("pure10", 7))]
    + [(name, {"a": a, "b": b}, (name, a, b)) for name in ("demoivre-x2", "demoivre10", "pairsum10") for a, b in ((1, 3), (-2, 11), (2, -12))]
    + [("demoivre10", {"a": 3, "b": -30}, ("demoivre10", 3, -30)), ("demoivre-x2", {"a": 4, "b": -20}, ("demoivre-x2", 4, -20))]
    + [("periods10", {"n": n}, ("periods10", n)) for n in bd.PERIOD_CONDUCTORS10]
    + [("cyclic-x2", {"n": n, "c": c}, ("cyclic-x2", n, c)) for n, c in ((0, 1), (-4, 4), (3, -2), (4, 4))]
    + [("cyclic-quadratic", {"a": a, "b": b, "d": d}, ("cyclic-quadratic", a, b, d)) for a, b, d in ((0, 1, 2), (-2, 2, 7), (2, 2, -3), (1, 1, 5))]
    + [("dihedral-quadratic", {"a": a, "t": t, "d": d}, ("dihedral-quadratic", a, 1, t, d)) for a, t, d in ((0, 1, 2), (-2, 2, -1), (2, -2, 7))]
    + [("demoivre-quadratic", {"a": a, "b": b, "d": d}, ("demoivre-quadratic", a, b, 1, d)) for a, b, d in ((1, 1, 2), (-2, 3, -3), (2, -3, 7))]
    + [("dihedral10", {"s": s, "t": t, "d": d}, ("dihedral10", s, t, d)) for s, t, d in ((0, 1, 2), (-2, 2, -3), (2, -1, 7))]
)


@pytest.mark.skipif(shutil.which("node") is None, reason="Node.js is not installed")
def test_family_formulas_match_javascript():
    """The page builds each family member in the browser with BigInt arithmetic; the same
    code, run under Node, must give what build_database.family10 gives."""
    src = (HERE / "static" / "explore.js").read_text()
    period = src[src.index("  function periodPolynomial("):src.index("  // D7 has no family")]
    block = src[src.index("  // ---- degree 10 ---"):src.index("  const FAMILIES = {")]
    script = ("const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a || 1; };\n"
              + period + block +
              "const cases = JSON.parse(process.argv[1]);\n"
              "console.log(JSON.stringify(cases.map(([id, v]) => DECIC_FAMILIES.find((f) => f.id === id).coeffs(v).map(String))));\n")
    out = subprocess.run(["node", "-e", script, json.dumps([[fid, values] for fid, values, _ in JS_CASES])],
                         capture_output=True, text=True, timeout=60)
    assert out.returncode == 0, out.stderr
    got = [[int(v) for v in row] for row in json.loads(out.stdout)]
    assert got == [[int(v) for v in bd.family10(*args)] for _, _, args in JS_CASES]
    assert block.count("{ id: ") == 11 and all(f'id: "{fid}"' in block for fid, _, _ in JS_CASES)
    assert str(bd.QUADRATIC_FIELDS) in block.replace("const FIELDS10 = ", "")


def test_family_ingredients():
    n = sp.Symbol("n")
    lehmer = x**5 + n**2 * x**4 - (2 * n**3 + 6 * n**2 + 10 * n + 10) * x**3 + (n**4 + 5 * n**3 + 11 * n**2 + 15 * n + 5) * x**2 \
        + (n**3 + 4 * n**2 + 10 * n + 10) * x + 1
    for value in (-3, 0, 2):
        P, Q = bd.lehmer5(value, 0, 1)
        assert P[::-1] == sp.Poly(lehmer.subs(n, value), x).all_coeffs() and not any(Q)
        assert sp.Poly(P[::-1], x).is_irreducible and sp.sqrt(sp.Poly(P[::-1], x).discriminant()).is_Integer    # cyclic: square discriminant
    # with n in a quadratic field the two conjugate quintics multiply to the family member
    r = sp.sqrt(7)
    product = sp.expand(lehmer.subs(n, 1 + 2 * r) * lehmer.subs(n, 1 - 2 * r))
    assert sp.Poly(product, x).all_coeffs() == bd.family10("cyclic-quadratic", 1, 2, 7)
    s, t = sp.symbols("s t")
    brumer = x**5 + (t - 3) * x**4 + (s - t + 3) * x**3 + (t**2 - t - 2 * s - 1) * x**2 + s * x + t
    assert bd.brumer5(2, -1)[::-1] == sp.Poly(brumer.subs({s: 2, t: -1}), x).all_coeffs()
    product = sp.expand(brumer.subs({s: 2 + r, t: -1}) * brumer.subs({s: 2 - r, t: -1}))
    assert sp.Poly(product, x).all_coeffs() == bd.family10("dihedral-quadratic", 2, 1, -1, 7)
    # a root plus or minus a square root; the sums of two roots
    y = sp.Symbol("y")
    g = sp.Poly(bd.brumer5(0, 1)[::-1], y).as_expr()
    assert sp.Poly(sp.resultant(g, (x - y)**2 - 2, y), x).all_coeffs() == bd.family10("dihedral10", 0, 1, 2)
    g = sp.Poly(bd.demoivre5(1, 3)[::-1], y).as_expr()
    both = sp.Poly(sp.resultant(g, g.subs(y, x - y), y), x)             # prod over all i, j of (x - a_i - a_j)
    pairs = sp.Poly(bd.family10("pairsum10", 1, 3), x)
    assert both == pairs**2 * sp.Poly(32 * g.subs(y, x / 2), x)
    # De Moivre: x = u + a/u with u^10 a root of t^2 - b t + a^10
    u = sp.Symbol("u")
    a, b = 2, 5
    f = sp.Poly(bd.family10("demoivre10", a, b), x).as_expr()
    assert sp.cancel(f.subs(x, u + a / u) - (u**20 - b * u**10 + a**10) / u**10) == 0
    f = sp.Poly(bd.family10("demoivre-x2", a, b), x).as_expr()
    assert sp.expand(f - sp.Poly(bd.demoivre5(a, b)[::-1], x).as_expr().subs(x, x**2)) == 0


@pytest.mark.parametrize("name, args, group", [
    ("quad-x5", (-2, -2), "10T17"), ("quad-x5", (-1, -1), "10T4"), ("quad-x5", (-2, -4), "10T10"), ("pure10", (2,), "10T5"),
    ("demoivre-x2", (1, 3), "10T29"), ("demoivre10", (1, 4), "10T5"), ("demoivre10", (1, 3), "10T4"), ("periods10", (11,), "10T1"), ("periods10", (41,), "10T1"),
    ("cyclic-x2", (0, 1), "10T14"), ("cyclic-quadratic", (0, 1, 2), "10T6"), ("dihedral-quadratic", (0, 1, 1, 2), "10T21"),
    ("demoivre-quadratic", (1, 1, 1, 2), "10T27"), ("dihedral10", (0, 1, 2), "10T3"), ("pairsum10", (1, 3), "10T4"),
])
def test_family_groups(name, args, group):
    c = bd.family10(name, *args)
    res = solve_decic(c)
    assert res.irreducible and res.galois_group == group and res.solvable and res.max_error < sp.Float("1e-35")


def test_period_polynomials_of_degree_10():
    assert bd.family10("periods10", 11) == coeffs(PHI11)
    for n in (31, 101):
        c = bd.family10("periods10", n)
        poly = sp.Poly(c, x)
        assert poly.is_irreducible and decic.galois_group(c)[0] == "10T1"
        # the field lies in Q(zeta_n): modulo p the polynomial splits completely exactly when p is a tenth power modulo n
        for p in sp.primerange(3, 400):
            if p != n and int(poly.discriminant()) % p:
                assert (bd.pattern(c, p) == (1,) * 10) == (pow(p, (n - 1) // 10, n) == 1)


# --------------------------------------------------------------------------
# the database
# --------------------------------------------------------------------------
@pytest.fixture(scope="module")
def database():
    path = HERE / "data" / "decics.json"
    if not path.exists():
        pytest.skip("data/decics.json has not been built")
    return json.loads(path.read_text())


# class -> count among the 5^10 monic decics with |a_i| <= 2
TOTALS = {"reducible": 3474111, "10T45": 6279626, "10T43": 5556, "10T39": 4655, "10T37": 1398, "10T22": 178, "10T44": 24, "10T13": 20,
          "10T23": 18, "10T5": 6, "10T15": 6, "10T36": 6, "10T38": 5, "10T17": 4, "10T40": 4, "10T1": 2, "10T4": 2, "10T34": 2,
          "10T25": 1, "10T29": 1}
EXTRAS = 1280


def test_decic_database_totals(database):
    db = database
    assert db["degree"] == 10 and db["height"] == 2 and db["total"] == 5**10 == 9765625
    by = Counter()
    for s in db["stats"]:
        by[s["class"]] += s["count"]
    assert sum(by.values()) == db["total"]
    assert dict(by) == TOTALS
    assert sum(n for k, n in TOTALS.items() if k != "reducible" and dg.BY_KEY[k].solvable) == 40
    box = [r for r in db["polys"] if not r.get("x")]
    extras = [r for r in db["polys"] if r.get("x")]
    # every irreducible decic in the range with a group smaller than S10 is stored, exactly once
    small = [r for r in box if r["g"] != "10T45"]
    assert len(small) == db["total"] - by["reducible"] - by["10T45"]
    assert Counter(r["g"] for r in small) == Counter({k: v for k, v in by.items() if k not in ("reducible", "10T45")})
    assert len({tuple(r["c"]) for r in db["polys"]}) == len(db["polys"])
    assert all(r["h"] == max(abs(v) for v in r["c"]) <= 2 for r in box)
    assert all(max(abs(v) for v in r["c"]) > 2 and r["f"] for r in extras) and len(extras) == EXTRAS
    # with the extras, all 45 groups can be searched
    assert {r["g"] for r in db["polys"]} == {g.key for g in dg.GROUPS}
    # f(x) and f(-x) are both present, with the same group
    index = {tuple(r["c"]): r["g"] for r in small}
    for c, g in list(index.items())[::53]:
        twin = tuple(-v if i % 2 == 0 else v for i, v in enumerate(c))
        assert index.get(twin, g if twin == c else None) == g
    assert not any(s["real"] == 10 for s in db["stats"])                # no decic in the range has ten real roots


def test_decic_database_sample_agrees_with_independent_checks(database):
    """Two stored decics of every group: the classifier reproduces the stored group, and the
    factor degrees modulo primes it does not use single out the same group."""
    rng = random.Random(2026)
    by = {}
    for r in database["polys"]:
        by.setdefault(r["g"], []).append(r)
    assert len(by) == 45
    for key in sorted(by, key=lambda k: int(k[3:])):
        for r in rng.sample(by[key], min(2, len(by[key]))):
            c = [1] + r["c"]
            poly = sp.Poly(c, x)
            assert poly.is_irreducible and int(poly.count_roots()) == r["r"]
            assert decic.galois_group(c)[0] == key, c
            assert independent_checks(c, key, sets=False, primes=(400, 5000)) == [], c


def test_examples_of_the_rare_groups():
    """The examples of the groups that do not occur in the classified range."""
    assert len(bd.EXAMPLES10) == 16
    for key, polys in bd.EXAMPLES10.items():
        for c in polys:
            assert max(abs(v) for v in c[1:]) > 2
            assert decic.galois_group(c)[0] == key
            assert independent_checks(c, key, sets=False, primes=(400, 6000)) == [], c
        assert independent_checks(polys[0], key, primes=(400, 600), margin=0) == [], polys[0]      # the 2-set resolvent too


def test_fast_classification_agrees_with_the_solver():
    """The builder's shortcut (cycle types that rule out the maximal subgroups) against decic.galois_group."""
    rng = random.Random(4)
    seen = Counter()
    for _ in range(150):
        c = [1] + [rng.randint(-2, 2) for _ in range(10)]
        cls, real, _ = bd.classify10(c)
        if cls == "reducible":
            assert c[-1] == 0 or not sp.Poly(c, x).is_irreducible
        else:
            assert decic.galois_group(c)[0] == cls and int(sp.Poly(c, x).count_roots()) == real
        seen[cls] += 1
    assert seen["10T45"] > 60 and seen["reducible"] > 20
    assert bd.classify10(A10)[0] == "10T44" == decic.galois_group(A10)[0]
    for c in ([1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], [1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 1], [1, -2, 1, 0, 1, 0, -2, -2, 1, 2, 1]):
        assert bd.classify10(c)[0] == decic.galois_group(c)[0]


def test_decic_statistics_by_brute_force_for_small_coefficients(database):
    """Every even decic g(x^2) and every decic x^10 + a x^5 + ... with coefficients in
    {-1, 0, 1} and few terms, classified by decic.galois_group alone (none of the builder's
    shortcuts), must be stored with that group or be S10; and the stored counts for |a_i| <= 1
    are reproduced for the classes other than S10 by classifying their members again."""
    want = Counter()
    for s in database["stats"]:
        if s["h"] <= 1:
            want[s["class"]] += s["count"]
    assert sum(want.values()) == 3**10
    stored = {tuple(r["c"]): r["g"] for r in database["polys"] if not r.get("x")}
    small = {c: g for c, g in stored.items() if max(abs(v) for v in c) <= 1 and g != "10T45"}
    assert Counter(small.values()) == Counter({k: v for k, v in want.items() if k not in ("reducible", "10T45")})
    rng = random.Random(1)
    for c in rng.sample(sorted(small), 60):
        assert decic.galois_group([1] + list(c))[0] == small[c]
    # every even decic with coefficients in {-1, 0, 1}: exact classification against the file
    for tail in itertools.product((-1, 0, 1), repeat=5):
        c = [1, 0, tail[0], 0, tail[1], 0, tail[2], 0, tail[3], 0, tail[4]]
        if c[-1] == 0 or not sp.Poly(c, x).is_irreducible:
            assert tuple(c[1:]) not in stored
        else:
            assert stored[tuple(c[1:])] == decic.galois_group(c)[0] != "10T45"
    # a random sample of the whole box, S10 included
    for _ in range(150):
        c = [1] + [rng.choice((-1, 0, 1)) for _ in range(10)]
        if c[-1] == 0 or not sp.Poly(c, x).is_irreducible:
            assert tuple(c[1:]) not in stored
        else:
            key = decic.galois_group(c)[0]
            assert stored.get(tuple(c[1:]), "10T45") == key


def test_api_search_and_stats_for_decics(client, database):
    s = client.get("/api/stats?degree=10").get_json()
    assert s["ok"] and s["height"] == 2 and s["stored"] == len(database["polys"]) and s["extras"] == EXTRAS
    assert len(s["rows"]) == 2 and s["rows"][-1]["total"] == 5**10 and s["rows"][0]["total"] == 3**10
    last = s["rows"][-1]
    assert last["10T45"] == 6279626 and last["10T44"] == 24 and last["solvable"] == 40 and last["10T35"] == 0 == last["10T31"]
    assert s["rows"][0]["solvable"] == 4 and s["rows"][0]["10T45"] == 26072
    assert len(s["groups"]) == 45 and all(g["stored"] > 0 for g in s["groups"]) and s["top_all_real"] == 0
    assert [g["t"] for g in s["groups"] if not g["solvable"]] == UNSOLVABLE
    assert {g["text"] for g in s["groups"]} >= {"C₁₀", "C₅²⋊Q₈", "PΓL₂(9)", "S₁₀", "10T27", "M₁₀"}

    def search(**kw):
        r = client.get("/api/search", query_string=dict(degree=10, **kw))
        assert r.status_code == 200
        return r.get_json()

    assert search(group="10T44")["count"] == 24 and search(group="10T43", extras=0)["count"] == 5556
    assert search(group="10T6", extras=0)["count"] == 0 and search(group="10T6")["count"] >= 50
    assert search(group="10T31")["count"] == 2 and search(group="10T31")["items"][0]["f"] == "example"
    assert search(group="10T35")["count"] == 2 and search(group="10T42")["count"] == 1
    assert search(group="solvable", extras=0)["count"] == 40 and search(group="unsolvable", extras=0, limit=1)["count"] > 12000
    halves = search(group="solvable", structure="halves", extras=0)
    assert halves["count"] == 4 + 6 + 2 + 2 and {i["g"] for i in halves["items"]} == {"10T1", "10T4", "10T5", "10T17"}
    assert search(group="solvable", structure="pairs", extras=0)["count"] == 40 - 4            # all but 10T17
    assert search(structure="primitive", extras=0, group="10T13")["count"] == 20 and search(structure="pairs", group="10T13")["count"] == 0
    assert search(structure="primitive", group="solvable")["count"] == 0
    ten = search(real=10)
    assert ten["count"] > 100 and all(i["r"] == 10 and i.get("x") for i in ten["items"])
    assert search(real=10, extras=0)["count"] == 0
    small = search(group="solvable", maxh=1, extras=0)
    assert small["count"] == 4 and all(max(abs(v) for v in i["c"]) <= 1 for i in small["items"])
    assert client.get("/api/search?degree=10&group=C5").status_code == 400
    assert client.get("/api/search?degree=10&group=9T5").status_code == 400
    assert client.get("/api/search?degree=10&real=9").status_code == 400
    assert client.get("/api/search?degree=10&structure=triples").get_json()["count"] == 0
    one = search(group="10T27", random=1)
    assert one["count"] >= 100 and len(one["items"]) == 1 and one["items"][0]["g"] == "10T27"

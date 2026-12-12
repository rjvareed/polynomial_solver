"""Tests for octic.py, octic_groups.py and their web integration.
Run with:  .venv/bin/python -m pytest -q test_octic.py

SymPy's galois_group stops at degree 6, so group names are validated here in
three independent ways: against published examples (the classical ones, and
fields whose group label was taken from the LMFDB), against the statistics of
factor degrees modulo primes (Chebotarev: the cycle types must occur with the
frequencies they have in the group), and against the degrees of the
irreducible factors of the resolvents of sums of two, three and four roots,
which must be the orbit lengths of the group on 2-, 3- and 4-sets."""
import itertools
import json
import math
import random
import re
from collections import Counter
from pathlib import Path

import mpmath as mp
import pytest
import sympy as sp

import app as webapp
import build_database as bd
import octic
import octic_groups as og
import proof
from octic import solve_octic

x = sp.Symbol("x")
X = sp.Symbol("X")
HERE = Path(__file__).resolve().parent


def coeffs(expr):
    return [int(c) for c in sp.Poly(sp.sympify(expr), x).all_coeffs()]


# Polynomials whose Galois group is known from elsewhere.  The first block is classical;
# the second block is number fields with the group label given by the LMFDB.
KNOWN = {
    "x**8 - 2": "8T8",                                           # Q(2^(1/8), zeta_8), degree 16, semidihedral
    "x**8 - 3": "8T15",                                          # degree 32
    "x**8 + 1": "8T2",                                           # Q(zeta_16), (Z/16)^* = C4 x C2
    "x**8 - x**7 + x**5 - x**4 + x**3 - x + 1": "8T2",           # Q(zeta_15)
    "x**8 - x**6 + x**4 - x**2 + 1": "8T2",                      # Q(zeta_20)
    "x**8 - x**4 + 1": "8T3",                                    # Q(zeta_24), (Z/24)^* = C2^3
    "x**8 + x**7 - 7*x**6 - 6*x**5 + 15*x**4 + 10*x**3 - 10*x**2 - 4*x + 1": "8T1",   # real subfield of Q(zeta_17)
    "x**8 - 8*x**6 + 20*x**4 - 16*x**2 + 2": "8T1",              # real subfield of Q(zeta_32)
    "x**8 - 12*x**6 + 36*x**4 - 36*x**2 + 9": "8T5",             # Dedekind's quaternion field
    "x**8 - 4*x**7 + 7*x**6 - 7*x**5 + 7*x**4 - 7*x**3 + 7*x**2 + 5*x + 1": "8T37",   # PSL(2,7)
    "x**8 + x**7 + 29*x**2 + 29": "8T25",
    "x**8 - x - 1": "8T50",
    # LMFDB 8.8.410338673.1, 8.0.5308416.1, 8.0.40960000.1, 8.0.1750329.1, 8.0.2313441.1, 8.0.12230590464.1,
    # 8.0.1340095640625.1, 8.0.594823321.1, 8.0.2081951752609.1, 8.8.9745585291264.1, 8.0.15177592680649.1
    "x**8 - x**7 - 7*x**6 + 6*x**5 + 15*x**4 - 10*x**3 - 10*x**2 + 4*x + 1": "8T1",
    "x**8 + 7*x**4 + 1": "8T3",
    "x**8 - 3*x**7 + 4*x**6 - 3*x**5 + 3*x**4 - 3*x**3 + 4*x**2 - 3*x + 1": "8T4",
    "x**8 - x**7 + 2*x**6 + 3*x**5 - x**4 + 3*x**3 + 2*x**2 - x + 1": "8T4",
    "x**8 + 12*x**6 + 36*x**4 + 36*x**2 + 9": "8T5",
    "x**8 - 3*x**7 + 22*x**6 - 60*x**5 + 201*x**4 - 450*x**3 + 1528*x**2 - 3069*x + 4561": "8T5",
    "x**8 - 3*x**7 + 9*x**6 - 15*x**5 + 23*x**4 - 21*x**3 + 18*x**2 - 7*x + 2": "8T25",
    "x**8 - x**7 + 3*x**6 - 7*x**5 + 6*x**4 + 11*x**3 + 65*x**2 - 145*x + 108": "8T25",
    "x**8 - 20*x**6 - 8*x**5 + 100*x**4 + 88*x**3 - 96*x**2 - 112*x - 20": "8T25",
    "x**8 - 3*x**7 + 9*x**6 - 26*x**5 + 14*x**4 - 18*x**3 + 92*x**2 - 46*x + 135": "8T25",
}
PAIRS = "x**8 - 2*x**6 + 3*x**4 - x**2 + 5"                        # C2 wr S4
QUADS = "(x**4 + x + 1)**2 - 2*(x**2 + 1)**2"                      # S4 wr C2
AFFINE = "x**8 - 3*x**7 + 9*x**6 - 15*x**5 + 23*x**4 - 21*x**3 + 18*x**2 - 7*x + 2"   # C2^3 : C7
AFFINE168 = [1, 0, 28, 112, 294, 1568, 4508, 6640, 8225]           # C2^3 : (C7 : C3), from the generator


# --------------------------------------------------------------------------
# the group table and the lattice
# --------------------------------------------------------------------------
def test_the_fifty_groups():
    assert len(og.GROUPS) == 50
    for g in og.GROUPS[:48]:
        elements = g.elements                                       # raises if the order is not the published one
        assert len({p[0] for p in elements}) == 8, g.key            # transitive
        assert len(set(elements)) == g.order
    assert [g.t for g in og.GROUPS if g.primitive] == [25, 36, 37, 43, 48, 49, 50]
    assert sum(g.solvable for g in og.GROUPS) == 45
    assert [g.t for g in og.GROUPS if not g.solvable] == [37, 43, 48, 49, 50]
    # solvability from the derived series, independently of the table
    from sympy.combinatorics import Permutation, PermutationGroup
    for g in og.GROUPS[:48]:
        assert PermutationGroup([Permutation(list(p)) for p in g.generators]).is_solvable == g.solvable, g.key
    # every imprimitive group is solvable, and the names in the menus are distinct
    assert all(g.solvable for g in og.GROUPS if not g.primitive)
    assert len({g.text for g in og.GROUPS}) == 50 and len({g.latex for g in og.GROUPS}) == 50
    # composition factors multiply to the order
    sizes = {"C_2": 2, "C_3": 3, "C_7": 7, "A_8": 20160, "\\mathrm{PSL}_2(\\mathbb{F}_7)": 168, "\\mathrm{PSL}_3(\\mathbb{F}_2)": 168}
    for g in og.GROUPS:
        assert math.prod(sizes[f] for f in g.factors) == g.order, g.key


def test_no_two_groups_are_conjugate():
    """Orders, cycle-type counts and orbit lengths on 2-, 3- and 4-sets separate most
    groups; the rest are separated by brute force over S8."""
    def signature(g):
        return (g.order, tuple(sorted(g.cycle_counts.items())), tuple(tuple(orbit_lengths(g.t, k)) for k in (2, 3, 4)))

    by = {}
    for g in og.GROUPS[:48]:
        by.setdefault(signature(g), []).append(g)
    for group_list in by.values():
        for a, b in itertools.combinations(group_list, 2):
            members = b.element_set
            assert not any(all(og.conjugate(s, p) in members for p in a.generators)
                           for s in itertools.permutations(range(8))), (a.key, b.key)


def test_lattice_data():
    assert og.LATTICE_LOADED
    top = {(e["t"], e["index"]) for e in og.group(50).maximal}
    assert top == {(49, 2), (47, 35), (44, 105), (43, 120)}
    assert sorted((e["t"], e["index"]) for e in og.group(49).maximal) == [(45, 35), (48, 15), (48, 15)]
    assert sorted((e["t"], e["index"]) for e in og.group(48).maximal) == [(36, 8), (37, 8), (39, 7), (41, 7)]
    assert all(not og.group(t).maximal for t in (1, 2, 3, 4, 5))    # regular groups have no proper transitive subgroup
    for K in og.GROUPS:
        for idx, e in enumerate(K.maximal):
            M = og.group(e["t"])
            assert K.order == M.order * e["index"]
            gens = [og.conjugate(e["rho"], p) for p in M.generators]
            if K.t <= 48:
                assert all(p in K.element_set for p in gens), (K.key, M.key)
            elif K.t == 49:
                assert all(og.is_even(p) for p in gens)
            assert e["even"] == (e["index"] == 2 and not K.even and M.even)
            if not e["even"]:
                images = octic._edge_images(K.t, idx)              # raises unless there are exactly [K:M] images
                assert images[0][0] == og.IDENTITY or og.IDENTITY in [tau for tau, _ in images]
    # every transitive group other than S8 sits below some group: the lattice is connected from the top
    reached, frontier = {50}, [50]
    while frontier:
        nxt = [e["t"] for t in frontier for e in og.group(t).maximal if e["t"] not in reached]
        reached |= set(nxt)
        frontier = list(set(nxt))
    assert reached == set(range(1, 51))


# --------------------------------------------------------------------------
# Galois groups
# --------------------------------------------------------------------------
@pytest.mark.parametrize("expr", sorted(KNOWN))
def test_known_galois_groups(expr):
    res = solve_octic(coeffs(expr))
    assert res.irreducible and res.galois_group == KNOWN[expr]
    assert res.solvable == og.BY_KEY[res.galois_group].solvable


def orbit_lengths(t, k):
    G = og.group(t)
    left = {frozenset(s) for s in itertools.combinations(range(8), k)}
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


_PHIS = [lambda y: y, lambda y: y * y + y, lambda y: y**3 - 2 * y, lambda y: y**4 + y, lambda y: y**5 + y * y,
         lambda y: y**7 + y**6 - 3 * y**5 + y**4 + 2 * y**3 - y * y + y]


def resolvent_degrees(c, k):
    """Degrees of the irreducible factors of prod (X - sum of k transformed roots), from
    high-precision roots; None if no transformation tried makes it squarefree."""
    for phi in _PHIS:
        with mp.workdps(60):
            y = mp.polyroots([mp.mpf(v) for v in c], maxsteps=500, extraprec=400)
            sums = [sum(phi(y[i]) for i in s) for s in itertools.combinations(range(8), k)]
            size = sum(float(mp.log10(abs(v) + 1)) for v in sums)
        with mp.workdps(int(size * 1.5) + 80):
            y = mp.polyroots([mp.mpf(v) for v in c], maxsteps=1000, extraprec=2000)
            sums = [sum(phi(y[i]) for i in s) for s in itertools.combinations(range(8), k)]
            poly = [mp.mpf(1)]
            for v in sums:
                poly = [(poly[i] if i < len(poly) else 0) - (v * poly[i - 1] if i > 0 else 0) for i in range(len(poly) + 1)]
            ints = [int(mp.nint(mp.re(v))) for v in poly]
            assert all(abs(v - n) < mp.mpf(10) ** -20 for v, n in zip(poly, ints))
        P = sp.Poly(ints, X)
        if P.gcd(P.diff()).degree() == 0:
            return sorted(f.degree() for f, _ in P.factor_list()[1])
    return None


def independent_checks(c, key, sets=(2,), primes=(400, 6000)):
    """Problems found with the claim that the octic c has Galois group `key` (see the module docstring)."""
    t = int(key[2:])
    types = og.types_of(t)
    seen = Counter()
    for p in sp.primerange(*primes):                                # the classifier itself only uses p < 400
        pat = bd.pattern(c, p)
        if pat is not None:
            seen[pat] += 1
    problems = [("cycle type not in the group", pat) for pat in seen if pat not in types]
    if t <= 48:
        G = og.group(t)
        n = sum(seen.values())
        chi = sum((seen.get(pat, 0) - n * cnt / G.order) ** 2 / (n * cnt / G.order) for pat, cnt in G.cycle_counts.items())
        dof = len(G.cycle_counts) - 1
        if dof and chi > dof + 6 * math.sqrt(2 * dof) + 12:
            problems.append(("cycle type frequencies", round(chi, 1), dof))
        for k in sets:
            got = resolvent_degrees(c, k)
            if got is not None and got != orbit_lengths(t, k):
                problems.append((f"{k}-set resolvent", got, orbit_lengths(t, k)))
    return problems


@pytest.mark.parametrize("expr", ["x**8 - 2", "x**8 - 3", "x**8 - x**4 + 1", PAIRS, QUADS, AFFINE,
                                  "x**8 - 4*x**7 + 7*x**6 - 7*x**5 + 7*x**4 - 7*x**3 + 7*x**2 + 5*x + 1",
                                  "x**8 + x**4 + 2", "x**8 + 4*x**6 + 2"])
def test_groups_agree_with_prime_statistics_and_resolvents(expr):
    c = coeffs(expr)
    res = solve_octic(c)
    assert independent_checks(c, res.galois_group, sets=(2, 3, 4)) == []


def test_wrong_group_is_detected_by_the_independent_checks():
    """The checks have teeth: a neighbouring group fails them."""
    assert independent_checks(coeffs("x**8 - 2"), "8T6") != []
    assert independent_checks(coeffs("x**8 - 2"), "8T15") != []
    assert independent_checks(coeffs(PAIRS), "8T47") != []
    assert independent_checks(coeffs(AFFINE), "8T36") != []


def test_descent_certificates():
    res = solve_octic(coeffs("x**8 - 2"))
    assert [(s["from"], s["to"]) for s in res.steps] == [(50, 47), (47, 35), (35, 26), (26, 15), (15, 8)]
    assert all(not s["even"] and isinstance(s["value"], int) for s in res.steps)
    assert {e["t"] for e in res.excluded} == {1, 5} and {e["why"] for e in res.excluded} == {"type", "parity"}
    s8 = solve_octic(coeffs("x**8 - x - 1"))
    assert s8.steps == [] and {e["t"] for e in s8.excluded} == {49, 47, 44, 43}
    assert all(e["why"] in ("type", "parity") for e in s8.excluded)          # settled without any numerics
    for e in s8.excluded:
        if e["why"] == "type":
            assert bd.pattern(coeffs("x**8 - x - 1"), e["prime"]) == e["pattern"]
            assert e["pattern"] not in og.types_of(e["t"])
    a8 = solve_octic(coeffs(AFFINE))
    assert a8.steps[0]["even"] and a8.steps[0]["to"] == 49
    assert [s["to"] for s in a8.steps] == [49, 48, 36, 25]


# --------------------------------------------------------------------------
# radical formulas
# --------------------------------------------------------------------------
def residual(res, expr):
    v = sp.N(expr, 50)
    return abs(sp.N(res.poly.as_expr().subs(x, v), 50)) / (1 + abs(v)) ** 8


@pytest.mark.parametrize("expr, structure", [
    ("x**8 - 2", "pairs"), ("x**8 - 3", "pairs"), ("x**8 + 1", "pairs"), (PAIRS, "pairs"), (QUADS, "quads"),
    ("(x**4 + x + 1)**2 + 3*(x**2 + x - 1)**2", "quads"), ("x**8 + x**4 + 2", "pairs"),
    ("x**8 + x**7 - 7*x**6 - 6*x**5 + 15*x**4 + 10*x**3 - 10*x**2 - 4*x + 1", "pairs"),
    ("x**8 - 12*x**6 + 36*x**4 - 36*x**2 + 9", "pairs"),
    ("(x**2 + 1)**4 + x**2*(x**2 + 1)**2 + x**3*(x**2 + 1) + x**4", "pairs"),
])
def test_radical_roots(expr, structure):
    res = solve_octic(coeffs(expr))
    assert res.solvable and res.structure == structure
    assert len(res.roots) == 8 and len(res.lines) == 8 and res.max_error < sp.Float("1e-40")
    for r in res.roots:
        assert not r.has(sp.Float) and not r.has(sp.RootOf)
        assert residual(res, r) < sp.Float("1e-30")
    # the listed roots are distinct and match the radical expressions one for one
    for r, v in zip(res.roots, res.numeric_roots):
        assert abs(sp.N(r, 40) - v) < sp.Float("1e-25")
    assert len({complex(v) for v in res.numeric_roots}) == 8


def test_known_closed_forms():
    res = solve_octic(coeffs("x**8 - 2"))
    assert {sp.simplify(r**8) for r in res.roots} == {sp.Integer(2)}
    assert sp.root(2, 8) in res.roots
    res = solve_octic(coeffs("x**8 + 1"))
    assert all(sp.simplify(sp.expand(r**8)) == -1 for r in res.roots)


def test_pairs_decomposition_is_exact():
    res = solve_octic(coeffs(PAIRS))
    det = res.detail
    t, y = sp.Symbol("t"), sp.Symbol("y")
    back = sp.resultant(det["W"].as_expr(), y**2 - det["a"].as_expr() * y + det["b"].as_expr(), t)
    assert sp.Poly(back, y) == sp.Poly(coeffs(PAIRS), y)
    assert det["W"].is_irreducible and det["W"].degree() == 4


def test_quads_decomposition_is_exact():
    res = solve_octic(coeffs(QUADS))
    g1, g2 = res.detail["quartics"]
    assert res.detail["d"] == 2
    assert sp.expand(g1 * g2) == sp.expand(sp.sympify(QUADS))
    assert g1.has(sp.sqrt(2)) and sp.expand(g1.subs(sp.sqrt(2), -sp.sqrt(2)) - g2) == 0


@pytest.mark.parametrize("c, key, inner", [(coeffs(AFFINE), "8T25", "C7"), (AFFINE168, "8T36", "F21")])
def test_primitive_solvable_groups(c, key, inner):
    res = solve_octic(c)
    assert res.galois_group == key and res.solvable and res.structure == "affine"
    assert res.inner.galois_group == inner and res.inner.irreducible
    assert res.action["blocks"] == {"pairs": [], "quads": []}
    # put the radical expressions of the septic's roots into the eight lines
    values = {}
    for k, b in enumerate(res.inner.radical_roots):
        v = sp.N(b, 40)
        assert abs(sp.im(v)) < sp.Float("1e-25")
        v = sp.re(v)
        values[sp.Symbol(f"s_{k}")] = sp.sqrt(v) if v > 0 else sp.I * sp.sqrt(-v)
    assert len(res.lines) == 8
    for line, root in zip(res.lines, res.numeric_roots):
        assert abs(sp.N(line.subs(values), 30) - root) < sp.Float("1e-20")
        assert residual(res, line.subs(values)) < sp.Float("1e-18")
    # the septic really is the polynomial of the squares
    B = res.detail["septic"]
    assert B.degree() == 7 and all(c.is_Integer for c in B.all_coeffs())


# --------------------------------------------------------------------------
# the action on the listed roots
# --------------------------------------------------------------------------
@pytest.mark.parametrize("expr", ["x**8 - 2", "x**8 + 1", "x**8 - x**4 + 1", "x**8 - 12*x**6 + 36*x**4 - 36*x**2 + 9",
                                  "x**8 + x**4 + 2", "x**8 + 2*x**4 + 4", AFFINE])
def test_group_action_on_the_listed_roots(expr):
    """The permutations reported form a group of the right order and class, preserve the
    reported blocks, and fix a generic polynomial of the roots: the sum over the group of
    a monomial with trivial stabiliser is then an ordinary integer."""
    c = coeffs(expr)
    res = solve_octic(c)
    G = og.BY_KEY[res.galois_group]
    elements = og.closure([tuple(g) for g in res.action["generators"]])
    assert len(elements) == G.order
    assert Counter(og.cycle_type(p) for p in elements) == Counter(G.cycle_counts)
    if res.action["elements"] is not None:
        assert sorted(tuple(p) for p in res.action["elements"]) == sorted(elements)
    for system in res.action["blocks"]["pairs"] + res.action["blocks"]["quads"]:
        blocks = {frozenset(b) for b in system}
        assert sorted(i for b in system for i in b) == list(range(8))
        for g in res.action["generators"]:
            assert all(frozenset(g[i] for i in b) in blocks for b in system)
    with mp.workdps(120):
        y = mp.polyroots([mp.mpf(v) for v in c], maxsteps=500, extraprec=800)
        listed = [min(y, key=lambda z: abs(z - mp.mpc(str(sp.re(v)), str(sp.im(v))))) for v in res.numeric_roots]
        assert len({id(v) for v in listed}) == 8
        for exps in ((0, 1, 2, 3, 4, 5, 6, 7), (3, 0, 5, 1, 7, 2, 6, 4)):
            for phi in (lambda v: v, lambda v: v * v + v):
                t = [phi(v) for v in listed]
                total = sum(mp.fprod(t[p[i]] ** exps[i] for i in range(8)) for p in elements)
                assert abs(total - mp.nint(mp.re(total))) < mp.mpf(10) ** -60, expr


def test_block_systems_reported():
    res = solve_octic(coeffs("x**8 - 2"))
    assert len(res.action["blocks"]["pairs"]) == 1 and len(res.action["blocks"]["quads"]) == 1
    c2cubed = solve_octic(coeffs("x**8 - x**4 + 1"))
    assert len(c2cubed.action["blocks"]["pairs"]) == 7 and len(c2cubed.action["blocks"]["quads"]) == 7
    assert solve_octic(coeffs(QUADS)).action["blocks"]["pairs"] == []
    assert solve_octic(coeffs("x**8 - x - 1")).action["blocks"] == {"pairs": [], "quads": []}


# --------------------------------------------------------------------------
# other inputs
# --------------------------------------------------------------------------
def test_non_monic_and_rational_coefficients():
    for c, key in ((["3", "0", "0", "0", "2", "0", "-5", "0", "7"], "8T44"), (["1/2", "0", "0", "0", "1/3", "0", "0", "0", "-7"], "8T26"),
                   ([2, 0, 0, 0, 0, 0, 0, 0, -1], "8T8")):
        res = solve_octic(c)
        assert res.galois_group == key and res.solvable
        for r in res.roots:
            assert residual(res, r) < sp.Float("1e-30")
    # scaling the variable or the polynomial does not change the group
    base = sp.sympify(QUADS)
    for expr in (base.subs(x, 2 * x), base.subs(x, x / 3), 5 * base, base.subs(x, x + 1)):
        assert solve_octic(sp.Poly(expr, x).all_coeffs()).galois_group == "8T47"


def test_random_octics_are_s8_or_consistent():
    rng = random.Random(8)
    for _ in range(40):
        c = [1] + [rng.randint(-9, 9) for _ in range(8)]
        res = solve_octic(c)
        if res.irreducible:
            assert independent_checks(c, res.galois_group, sets=(), primes=(400, 2500)) == []
            assert res.solvable == og.BY_KEY[res.galois_group].solvable


@pytest.mark.parametrize("expr, solvable, exact", [
    ("x**8 - 1", True, 8), ("(x**7 - 2)*x", True, 8), ("(x**4 - 2)*(x**4 + x + 1)", True, 8),
    ("(x**5 - x - 1)*(x**3 - 2)", False, 3), ("(x**7 - x - 1)*(x + 1)", False, 1), ("(x**2 + 1)**4", True, 8),
    ("(x**6 - 2)*(x**2 - 3)", True, 8),
])
def test_reducible_octics(expr, solvable, exact):
    res = solve_octic(coeffs(expr))
    assert not res.irreducible and res.galois_group is None
    assert res.solvable == solvable
    assert sum(m for _, m in res.roots) == exact
    for r, _ in res.roots:
        assert residual(res, r) < sp.Float("1e-25")
    assert len(res.numeric_roots) == 8


def test_errors_and_cli(capsys):
    with pytest.raises(ValueError):
        solve_octic([1, 2, 3])
    with pytest.raises(ValueError):
        solve_octic([0, 1, 0, 0, 0, 0, 0, 0, 1])
    assert octic.main(["1", "0", "0", "0", "0", "0", "0", "0", "-2"]) == 0
    out = capsys.readouterr().out
    assert "8T8" in out and "SOLVABLE BY RADICALS: YES" in out and "x0 = " in out
    assert octic.main(["1", "0", "0", "0", "0", "0", "0", "-1", "-1"]) == 0
    assert "SOLVABLE BY RADICALS: NO" in capsys.readouterr().out


# --------------------------------------------------------------------------
# proofs and the web API
# --------------------------------------------------------------------------
def test_octic_proofs():
    for expr, words in (("x**8 - 2", ["Eisenstein", "Descending the lattice", "four pairs", "Ferrari"]),
                        (QUADS, ["two sets", "S_4 \\wr C_2", "1152"]),
                        (AFFINE, ["primitive", "translations", "C_7"]),
                        ("x**8 - x - 1", ["A_8", "non-abelian simple", "Dedekind"]),
                        ("x**8 - 4*x**7 + 7*x**6 - 7*x**5 + 7*x**4 - 7*x**3 + 7*x**2 + 5*x + 1", ["168", "perfect square"]),
                        ("(x**5 - x - 1)*(x**3 - 2)", ["Factorisation", "not solvable"])):
        res = solve_octic(coeffs(expr))
        p = proof.build_octic_proof(res)
        text = " ".join(s["title"] + " " + s["body"] for s in p["steps"])
        assert p["heading"] == ("Proof of solvability" if res.solvable else "Proof of insolvability")
        for w in words:
            assert w in text, (expr, w)
        assert text.count("$") % 2 == 0
        assert p["facts"]["real"] + p["facts"]["nonreal"] == 8


@pytest.fixture()
def client():
    webapp.app.config.update(TESTING=True)
    return webapp.app.test_client()


def solve(client, c):
    r = client.post("/api/solve", json={"coeffs": [str(v) for v in c]})
    assert r.status_code == 200
    return r.get_json()


def test_api_octic(client):
    d = solve(client, coeffs("x**8 - 2"))
    assert d["ok"] and d["degree"] == 8 and d["kind"] == "octic" and d["solvable"]
    assert d["group"]["name"] == "8T8" and d["group"]["order"] == 16 and d["structure"] == "pairs"
    assert len(d["lines"]) == 8 and len(d["roots_full"]) == 8 and len(d["numeric"]) == 8 and d["check_places"] >= 40
    assert d["action"]["order"] == 16 and len(d["action"]["elements"]) == 16
    assert d["action"]["blocks"]["pairs"] and d["action"]["blocks"]["quads"] and d["action"]["blocks"]["triples"] == []
    assert d["action"]["factors"] == ["C_2"] * 4 and d["action"]["solvable"]
    assert any("8T50 to 8T47" in r["label"] for r in d["details"]["rows"])

    d = solve(client, coeffs(QUADS))
    assert d["structure"] == "quads" and d["group"]["name"] == "8T47" and d["action"]["elements"] is None
    assert [w["name"] for w in d["where"]] == ["C_{+}", "m_{+}", "S_{+}", "C_{-}", "m_{-}", "S_{-}"]

    d = solve(client, coeffs(AFFINE))
    assert d["structure"] == "affine" and d["roots_full"] is None and d["check_places"] >= 25
    assert len(d["inner"]["formula"]) == 7 and d["inner"]["group"] == "C_7" and len(d["inner"]["roots_full"]) == 7
    assert d["action"]["note"] and "primitive" in d["action"]["note"]

    d = solve(client, coeffs("x**8 - x - 1"))
    assert d["kind"] == "unsolvable" and not d["solvable"] and d["group"]["name"] == "8T50"
    assert d["action"]["elements"] is None and len(d["action"]["generators"]) >= 2

    d = solve(client, coeffs("(x**5 - x - 1)*(x**3 - 2)"))
    assert d["kind"] == "reducible" and d["unsolved"]["degree"] == 5 and len(d["roots"]) == 3
    d = solve(client, coeffs("(x**7 - x - 1)*(x + 1)"))
    assert d["unsolved"]["degree"] == 7

    r = client.post("/api/solve", json={"coeffs": ["1"] * 62})
    assert r.status_code == 400
    r = client.post("/api/formats", json={"coeffs": [str(v) for v in coeffs("x**8 - 2")], "digits": 30})
    assert r.get_json()["ok"] and len(r.get_json()["roots"]) == 8


# --------------------------------------------------------------------------
# generator families
# --------------------------------------------------------------------------
def _js_source():
    return (HERE / "static" / "explore.js").read_text()


def test_affine_table_matches_javascript():
    """The two primitive families are tabulated in the page; the table must be what
    build_database.affine_octic computes."""
    block = re.search(r"const AFFINE = \{(.*?)\n  \};", _js_source(), re.S).group(1)
    table = {k: json.loads(v) for k, v in re.findall(r'"([a-z]+:\d+:-?\d+)": (\[[^\]]*\])', block)}
    assert table == bd.affine_table()
    assert len(table) == (len(bd.AFFINE_CONDUCTORS) + len(bd.AFFINE_DEMOIVRE)) * len(bd.AFFINE_SHIFTS)
    src = _js_source()
    assert f"values: {json.dumps(bd.AFFINE_CONDUCTORS)}" in src and f"values: {json.dumps(bd.AFFINE_DEMOIVRE)}" in src


@pytest.mark.parametrize("key, group", [("periods:29:-1", "8T25"), ("periods:43:-2", "8T25"), ("periods:71:2", "8T25"),
                                        ("demoivre:8:0", "8T36"), ("demoivre:22:2", "8T36"), ("demoivre:8:-2", "8T36")])
def test_affine_family_groups(key, group):
    kind, n, t = key.split(":")
    c = bd.affine_octic(kind, int(n), int(t))
    assert octic.galois_group(c)[0] == group
    assert independent_checks(c, group, sets=(2,), primes=(400, 3000)) == []


def test_period_polynomials_of_degree_8():
    assert f"values: {json.dumps(bd.PERIOD_CONDUCTORS8)}" in _js_source()
    assert bd.period_polynomial(17, 8) == [1, 1, -7, -6, 15, 10, -10, -4, 1]
    assert all(sp.isprime(n) and n % 8 == 1 for n in bd.PERIOD_CONDUCTORS8)
    for n in (17, 41, 97):
        c = bd.period_polynomial(n, 8)
        res = solve_octic(c)
        assert res.galois_group == "8T1" and res.real_root_count == (8 if n % 16 == 1 else 0)
        for r in res.roots:
            assert residual(res, r) < sp.Float("1e-30")


def test_imprimitive_families():
    a, b, c, d, e, p, q, r = sp.symbols("a b c d e p q r")
    # the coefficient formulas used by the page
    conj = sp.Poly((x**4 + a * x + b)**2 - d * (x**2 + c * x + e)**2, x).all_coeffs()
    assert conj == [1, 0, 0, 2 * a, 2 * b - d, -2 * d * c, sp.expand(a * a - d * (c * c + 2 * e)), sp.expand(2 * a * b - 2 * d * c * e),
                    sp.expand(b * b - d * e * e)]
    pal = sp.Poly((x**2 + 1)**4 + p * x**2 * (x**2 + 1)**2 + q * x**3 * (x**2 + 1) + r * x**4, x).all_coeffs()
    assert pal == [1, 0, 4 + p, q, 6 + 2 * p + r, q, 4 + p, 0, 1]
    rng = random.Random(5)
    seen = Counter()
    for _ in range(6):
        cs = [1, 0, rng.randint(-6, 6), 0, rng.randint(-6, 6), 0, rng.randint(-6, 6), 0, rng.randint(-6, 6)]      # quartic in x^2
        res = solve_octic(cs)
        assert res.solvable
        if res.irreducible:
            assert res.action["blocks"]["pairs"] and res.structure == "pairs"
            seen[res.galois_group] += 1
    for _ in range(6):
        vals = {a: rng.randint(-3, 3), b: rng.randint(-3, 3), c: rng.randint(-3, 3), e: rng.randint(-3, 3), d: rng.choice([-3, -2, -1, 2, 3, 5])}
        res = solve_octic([sp.sympify(v).subs(vals) for v in conj])
        assert res.solvable
        if res.irreducible:
            assert res.action["blocks"]["quads"]
            seen[res.galois_group] += 1
    for _ in range(4):
        vals = {p: rng.randint(-6, 6), q: rng.randint(-6, 6), r: rng.randint(-6, 6)}
        res = solve_octic([sp.sympify(v).subs(vals) for v in pal])
        assert res.solvable and (not res.irreducible or res.action["blocks"]["pairs"])
    for cs in ([1, 0, 0, 0, 1, 0, 0, 0, 2], [1, 0, 0, 0, -5, 0, 0, 0, 3], [1, 0, 0, 0, 0, 0, 0, 0, -7], [1, 0, 0, 0, 0, 0, 0, 0, 12]):
        res = solve_octic(cs)
        assert res.solvable and og.BY_KEY[res.galois_group].order in (16, 32, 64)
    assert seen["8T44"] >= 3 and seen["8T47"] >= 3


# --------------------------------------------------------------------------
# the database
# --------------------------------------------------------------------------
@pytest.fixture(scope="module")
def database():
    path = HERE / "data" / "octics.json"
    if not path.exists():
        pytest.skip("data/octics.json has not been built")
    return json.loads(path.read_text())


def test_octic_database_totals(database):
    db = database
    assert db["degree"] == 8 and db["height"] == 4 and db["total"] == 9**8 == 43046721
    by = Counter()
    for s in db["stats"]:
        by[s["class"]] += s["count"]
    assert sum(by.values()) == db["total"]
    assert by["reducible"] == 9385820 and by["8T50"] == 33613206 and by["8T49"] == 346
    assert (by["8T48"], by["8T47"], by["8T44"], by["8T43"], by["8T3"]) == (212, 29102, 12796, 14, 1)
    assert sorted(int(k[2:]) for k in by if k != "reducible") == [t for t in range(2, 51) if t not in (5, 7, 12, 25, 33, 34, 36, 37)]
    box = [r for r in db["polys"] if not r.get("x")]
    extras = [r for r in db["polys"] if r.get("x")]
    # every irreducible octic in the range with a group smaller than S8 is stored, exactly once
    small = [r for r in box if r["g"] != "8T50"]
    assert len(small) == db["total"] - by["reducible"] - by["8T50"] == 47695
    assert Counter(r["g"] for r in small) == Counter({k: v for k, v in by.items() if k not in ("reducible", "8T50")})
    assert len({tuple(r["c"]) for r in db["polys"]}) == len(db["polys"])
    assert all(r["h"] == max(abs(v) for v in r["c"]) <= 4 for r in box)
    assert all(max(abs(v) for v in r["c"]) > 4 and r["f"] for r in extras) and len(extras) == 174
    # with the extras, all 50 groups can be searched
    assert {r["g"] for r in db["polys"]} == {g.key for g in og.GROUPS}
    # f(x) and f(-x) are both present, with the same group
    index = {tuple(r["c"]): r["g"] for r in small}
    for c, g in list(index.items())[::97]:
        twin = tuple(-v if i % 2 == 0 else v for i, v in enumerate(c))
        assert index.get(twin, g if twin == c else None) == g
    # no S8 octic in the range was stored for having eight real roots: there is none
    assert not any(r["g"] == "8T50" and r["r"] == 8 for r in box)


def test_octic_database_sample_agrees_with_independent_checks(database):
    """Two stored octics of every group other than S8, and a few S8 ones: the classifier
    reproduces the stored group, and prime statistics and resolvents agree with it."""
    rng = random.Random(2026)
    by = {}
    for r in database["polys"]:
        by.setdefault(r["g"], []).append(r)
    assert len(by) == 50
    for key in sorted(by, key=lambda k: int(k[2:])):
        for r in rng.sample(by[key], min(2, len(by[key]))):
            c = [1] + r["c"]
            poly = sp.Poly(c, x)
            assert poly.is_irreducible and int(poly.count_roots()) == r["r"]
            assert octic.galois_group(c)[0] == key, c
            assert independent_checks(c, key, sets=(2, 3), primes=(400, 4000)) == [], c


def test_examples_of_the_rare_groups():
    """The hand-picked examples of the groups that do not occur in the classified range."""
    for key, polys in bd.EXAMPLES8.items():
        for c in polys:
            assert max(abs(v) for v in c[1:]) > 4
            assert octic.galois_group(c)[0] == key
            assert independent_checks(c, key, sets=(2, 3, 4), primes=(400, 5000)) == [], c


def test_octic_statistics_by_brute_force_for_small_coefficients(database):
    """Every octic with coefficients in {-1, 0, 1}, classified by octic.galois_group
    alone (none of the builder's shortcuts), must reproduce the stored counts."""
    want = Counter()
    for s in database["stats"]:
        if s["h"] <= 1:
            want[s["class"]] += s["count"]
    got = Counter()
    for tail in itertools.product((-1, 0, 1), repeat=8):
        odd = (tail[0], tail[2], tail[4], tail[6])
        if odd < tuple(-v for v in odd):
            continue                                         # f(-x) is counted with f(x)
        weight = 1 if odd == (0, 0, 0, 0) else 2
        c = [1] + list(tail)
        if c[-1] == 0 or not sp.Poly(c, x).is_irreducible:
            got["reducible"] += weight
        else:
            got[octic.galois_group(c)[0]] += weight
    assert sum(got.values()) == 3**8
    assert got == want


def test_api_search_and_stats_for_octics(client, database):
    s = client.get("/api/stats?degree=8").get_json()
    assert s["ok"] and s["height"] == 4 and s["stored"] == len(database["polys"]) and s["extras"] == 174
    assert len(s["rows"]) == 4 and s["rows"][-1]["total"] == 9**8 and s["rows"][0]["total"] == 3**8
    last = s["rows"][-1]
    assert last["8T50"] == 33613206 and last["solvable"] == 47695 - 346 - 212 - 14
    assert len(s["groups"]) == 50 and all(g["stored"] > 0 for g in s["groups"]) and s["top_all_real"] == 0
    assert [g["name"] for g in s["groups"] if not g["solvable"]] == ["8T37", "8T43", "8T48", "8T49", "8T50"]
    assert {g["text"] for g in s["groups"]} >= {"C₈", "Q₈", "PSL₂(7)", "S₈", "8T16"}

    def search(**kw):
        r = client.get("/api/search", query_string=dict(degree=8, **kw))
        assert r.status_code == 200
        return r.get_json()

    assert search(group="8T49")["count"] == 346 and search(group="8T47", extras=0)["count"] == 29102
    assert search(group="8T1")["count"] == 12 and search(group="8T1", extras=0)["count"] == 0
    assert search(group="8T37")["items"][0]["f"] == "example"
    prim = search(group="solvable", structure="primitive")
    assert prim["count"] == 45 and {i["g"] for i in prim["items"]} <= {"8T25", "8T36"}
    assert search(group="solvable", structure="primitive", extras=0)["count"] == 0
    quads = search(structure="quads", group="8T47", limit=5)
    assert quads["count"] == 29102 and search(structure="pairs", group="8T47")["count"] == 0
    assert search(structure="pairs", group="8T44", extras=0)["count"] == 12796
    assert all(i["r"] == 8 for i in search(real=8)["items"]) and search(real=8)["count"] == 23
    assert search(group="unsolvable", maxh=1)["count"] == len([r for r in database["polys"] if r["h"] <= 1 and not r.get("x")
                                                             and r["g"] in ("8T37", "8T43", "8T48", "8T49", "8T50")]) \
        + len([r for r in database["polys"] if r.get("x") and r["g"] == "8T37"])
    small = search(group="solvable", maxh=1, extras=0)
    assert small["count"] > 0 and all(max(abs(v) for v in i["c"]) <= 1 for i in small["items"])
    assert client.get("/api/search?degree=8&group=C5").status_code == 400
    assert client.get("/api/search?degree=8&structure=triples").status_code == 200
    assert client.get("/api/search?degree=8&real=7").status_code == 400
    one = search(group="8T5", random=1)
    assert one["count"] == 2 and len(one["items"]) == 1

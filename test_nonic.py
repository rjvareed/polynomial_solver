"""Tests for nonic.py, nonic_groups.py and the degree-9 parts of the app.

SymPy cannot name Galois groups of degree 9, so the classifier is validated in
three independent ways:
  * against published examples (classical ones, and number fields whose group
    label was read from the LMFDB for 9T9, 9T14, 9T23, 9T27 and 9T32);
  * against factor-degree statistics over primes the classifier does not use;
  * against the degrees of the irreducible factors of the resolvents of sums of
    two and three roots, which are the orbit lengths of the group on 2- and
    3-sets.
"""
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
from sympy.abc import x

import app as webapp
import build_database as bd
import nonic
import nonic_groups as ng
import proof
from nonic import solve_nonic

X = sp.Symbol("X")
HERE = Path(__file__).resolve().parent


def coeffs(expr):
    return [int(c) for c in sp.Poly(sp.expand(sp.sympify(expr)), x).all_coeffs()]


# expression -> group.  The first block is classical; the second lists number fields of the LMFDB
# (label in the comment) under the Galois group the LMFDB gives for them.
KNOWN = {
    "x**9 - 2": "9T10",                                                    # degree of the splitting field is 54
    "x**9 - 3": "9T10",
    "x**9 + x**8 - 8*x**7 - 7*x**6 + 21*x**5 + 15*x**4 - 20*x**3 - 10*x**2 + 5*x + 1": "9T1",   # real subfield of Q(zeta_19)
    "x**9 - 9*x**7 + 27*x**5 - 30*x**3 + 9*x - 1": "9T1",                  # 2 cos(2 pi / 27)
    "x**9 - x**8 - 3*x**6 + 3*x**3 + 3*x**2 + 5*x + 1": "9T3",             # Hilbert class field of Q(sqrt(-199)): D9
    "x**9 - x - 1": "9T34",
    "x**9 - 3*x**8 + 12*x**6 - 9*x**5 - 27*x**4 + 27*x**3 + 54*x**2 - 27": "9T9",        # 9.1.2565164201769.3
    "x**9 - 2*x**8 + 8*x**7 - 8*x**6 + 20*x**5 - 8*x**4 + 4*x**3 - 24*x**2 + 23*x - 6": "9T9",   # 9.1.493455671296.1
    "x**9 - 3*x**8 + 12*x**7 - 12*x**6 + 12*x**5 - 12*x**4 + 12*x**3 - 12*x**2 + 9*x - 3": "9T14",   # 9.1.990677827584.1
    "x**9 - 2*x**8 - 4*x**7 + 16*x**6 + 10*x**5 - 28*x**4 + 20*x**3 + 32*x**2 - 23*x + 6": "9T14",   # 9.1.7644119040000.1
    "x**9 - 3*x**8 + x**6 + 15*x**5 - 13*x**4 - 3*x**3 + 4*x - 1": "9T23",               # 9.1.89526025681.1
    "x**9 - 3*x**8 + 6*x**7 + 15*x**5 + 15*x**4 + 27*x**3 + 21*x**2 + 15*x + 7": "9T23",  # 9.1.817583065209.1
    "x**9 - 3*x**8 + 12*x**6 - 14*x**5 - 2*x**4 + 12*x**2 + x + 1": "9T27",              # 9.1.79082438656.1
    "x**9 - x**8 + 12*x**6 - 12*x**5 - 28*x**4 + 48*x**3 - 20*x**2 + 5*x - 1": "9T27",   # 9.1.1450463739904.1
    "x**9 - 4*x**8 + 10*x**7 - 16*x**6 + 20*x**5 - 22*x**4 + 22*x**3 - 16*x**2 + 8*x - 2": "9T32",   # 9.1.22663495936.1
    "x**9 - 3*x**8 + 3*x**7 + 2*x**6 - 3*x**5 - 3*x**4 + 8*x**3 - 3*x**2 + 1": "9T32",   # 9.1.69257922561.1
}
COMPOSED = "(x**3 - x)**3 - (x**3 - x) - 1"                              # S3 wr S3
M9 = "x**9 - 3*x**8 + 12*x**7 - 12*x**6 + 12*x**5 - 12*x**4 + 12*x**3 - 12*x**2 + 9*x - 3"
C3C4 = "x**9 - 3*x**8 + 12*x**6 - 9*x**5 - 27*x**4 + 27*x**3 + 54*x**2 - 27"
TWO_DIRECTIONS = [1, 0, 2, -3, 1, -1, 64, 0, -1, -1]                    # C3^2:C4 with two of the four resolvent pairs zero
AGL = [1, 0, -12, -96, 30, -24, 84, 48, 105, 72]                         # three-division: 3P = (0, 1) on y^2 = x^3 + x + 1
C9 = "x**9 + x**8 - 8*x**7 - 7*x**6 + 21*x**5 + 15*x**4 - 20*x**3 - 10*x**2 + 5*x + 1"


# --------------------------------------------------------------------------
# the group table and the lattice
# --------------------------------------------------------------------------
def orbit_lengths(t, k):
    G = ng.group(t)
    left = {frozenset(s) for s in itertools.combinations(range(9), k)}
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


def test_the_thirty_four_groups():
    assert len(ng.GROUPS) == 34
    for g in ng.GROUPS[:32]:
        elements = g.elements                                       # raises if the order is not the published one
        assert len({p[0] for p in elements}) == 9, g.key            # transitive
        assert len(set(elements)) == g.order
    assert [g.t for g in ng.GROUPS if g.primitive] == [9, 14, 15, 16, 19, 23, 26, 27, 32, 33, 34]
    assert sum(g.solvable for g in ng.GROUPS) == 30
    assert [g.t for g in ng.GROUPS if not g.solvable] == [27, 32, 33, 34]
    # solvability from the derived series, independently of the table
    from sympy.combinatorics import Permutation, PermutationGroup
    for g in ng.GROUPS[:32]:
        assert PermutationGroup([Permutation(list(p)) for p in g.generators]).is_solvable == g.solvable, g.key
    # every imprimitive group is solvable and preserves three blocks of three
    for g in ng.GROUPS:
        if not g.primitive:
            assert g.solvable and all(len(s) == 3 and all(len(b) == 3 for b in s) for s in g.blocks)
    assert len({g.text for g in ng.GROUPS}) == 34 and len({g.latex for g in ng.GROUPS}) == 34
    sizes = {"C_2": 2, "C_3": 3, "A_9": 181440, "\\mathrm{PSL}_2(\\mathbb{F}_8)": 504}
    for g in ng.GROUPS:
        assert math.prod(sizes[f] for f in g.factors) == g.order, g.key
    # parity of the library generators against the published signs
    assert [g.t for g in ng.GROUPS if g.even] == [1, 2, 3, 5, 6, 7, 9, 10, 11, 14, 17, 21, 23, 25, 27, 30, 32, 33]


def test_primitive_solvable_groups_are_affine():
    """Each has a normal subgroup C3^2 acting regularly, and with the roots as points of
    the plane F3^2 every generator is an affine map."""
    for t in (9, 14, 15, 16, 19, 23, 26):
        G = ng.group(t)
        v1, v2 = G.translations
        V = ng.closure([v1, v2])
        assert len(V) == 9 and all(ng.conjugate(g, v) in V for g in G.generators for v in V)
        coords = nonic.plane_coordinates(G)
        assert sorted(coords) == [(a, b) for a in range(3) for b in range(3)]
        at = {c: i for i, c in enumerate(coords)}
        for g in G.generators:
            f = lambda p: coords[g[at[p]]]                                    # noqa: E731
            zero = f((0, 0))
            for p in coords:
                for q in coords:
                    s = ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3)
                    assert all((f(s)[k] - f(p)[k] - f(q)[k] + zero[k]) % 3 == 0 for k in (0, 1)), (t, g)
    assert ng.group(1).translations is None and ng.group(27).translations is None


def test_no_two_groups_are_conjugate():
    """Orders, cycle-type counts and orbit lengths on 2- and 3-sets separate all 32 groups below A9."""
    signatures = {(g.order, tuple(sorted(g.cycle_counts.items())), tuple(tuple(orbit_lengths(g.t, k)) for k in (2, 3)))
                  for g in ng.GROUPS[:32]}
    assert len(signatures) == 32
    # the cycle-type distribution alone fails for exactly one pair, which the 3-sets separate
    by = {}
    for g in ng.GROUPS[:32]:
        by.setdefault(tuple(sorted(g.cycle_counts.items())), []).append(g.t)
    assert [v for v in by.values() if len(v) > 1] == [[12, 13]]
    assert orbit_lengths(12, 3) != orbit_lengths(13, 3)


def test_lattice_data():
    assert ng.LATTICE_LOADED
    assert {(e["t"], e["index"]) for e in ng.group(34).maximal} == {(33, 2), (31, 280), (26, 840)}
    assert sorted((e["t"], e["index"]) for e in ng.group(33).maximal) == [(23, 840), (30, 280), (32, 120), (32, 120)]
    assert sorted((e["t"], e["index"]) for e in ng.group(32).maximal) == [(10, 28), (27, 3)]
    assert [(e["t"], e["index"]) for e in ng.group(27).maximal] == [(3, 28)]
    assert all(not ng.group(t).maximal for t in (1, 2))             # regular groups have no proper transitive subgroup
    for K in ng.GROUPS:
        for idx, e in enumerate(K.maximal):
            M = ng.group(e["t"])
            assert K.order == M.order * e["index"]
            gens = [ng.conjugate(e["rho"], p) for p in M.generators]
            if K.t <= 32:
                assert all(p in K.element_set for p in gens), (K.key, M.key)
            elif K.t == 33:
                assert all(ng.is_even(p) for p in gens)
            assert e["even"] == (e["index"] == 2 and not K.even and M.even)
            if not e["even"]:
                images = nonic._edge_images(K.t, idx)              # raises unless there are exactly [K:M] images
                assert ng.IDENTITY in [tau for tau, _ in images]
    reached, frontier = {34}, [34]
    while frontier:
        nxt = [e["t"] for t in frontier for e in ng.group(t).maximal if e["t"] not in reached]
        reached |= set(nxt)
        frontier = list(set(nxt))
    assert reached == set(range(1, 35))


# --------------------------------------------------------------------------
# Galois groups
# --------------------------------------------------------------------------
@pytest.mark.parametrize("expr", sorted(KNOWN))
def test_known_galois_groups(expr):
    res = solve_nonic(coeffs(expr))
    assert res.irreducible and res.galois_group == KNOWN[expr]
    assert res.solvable == ng.BY_KEY[res.galois_group].solvable


_PHIS = [lambda y: y, lambda y: y * y + y, lambda y: y**3 - 2 * y, lambda y: y**4 + y, lambda y: y**5 + y * y,
         lambda y: y**8 + y**3]


def resolvent_degrees(c, k):
    """Degrees of the irreducible factors of prod (X - sum of k roots), from a squarefree instance."""
    for phi in _PHIS:
        with mp.workdps(60):
            y = mp.polyroots([mp.mpf(v) for v in c], maxsteps=500, extraprec=600)
            t = [phi(v) for v in y]
            size = sum(float(mp.log10(abs(sum(t[i] for i in s)) + 1)) for s in itertools.combinations(range(9), k))
        with mp.workdps(int(size * 1.5) + 80):
            y = mp.polyroots([mp.mpf(v) for v in c], maxsteps=2000, extraprec=4000)
            t = [phi(v) for v in y]
            co = [mp.mpf(1)]
            for s in itertools.combinations(range(9), k):
                v = sum(t[i] for i in s)
                co = [(co[i] if i < len(co) else 0) - (v * co[i - 1] if i > 0 else 0) for i in range(len(co) + 1)]
            ints = [int(mp.nint(mp.re(v))) for v in co]
            assert all(abs(v - n) < mp.mpf(10) ** -20 for v, n in zip(co, ints))
        P = sp.Poly(ints, X)
        if P.gcd(P.diff()).degree() == 0:
            return sorted(f.degree() for f, _ in P.factor_list()[1])
    return None


def independent_checks(c, key, sets=(2,), primes=(400, 6000)):
    """Problems found with the claim that the nonic c has Galois group `key` (see the module docstring)."""
    t = int(key[2:])
    types = ng.types_of(t)
    seen = Counter()
    for p in sp.primerange(*primes):                                # the classifier itself only uses p < 400
        pat = bd.pattern(c, p)
        if pat is not None:
            seen[pat] += 1
    problems = [("cycle type not in the group", pat) for pat in seen if pat not in types]
    if t <= 32:
        G = ng.group(t)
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


@pytest.mark.parametrize("expr", ["x**9 - 2", C9, COMPOSED, M9, C3C4, "(x**3 - 2)**3 - 2", "x**9 - 3*x**3 + 1",
                                  "x**9 - 3*x**8 + x**6 + 15*x**5 - 13*x**4 - 3*x**3 + 4*x - 1",
                                  "x**9 - 3*x**8 + 12*x**6 - 14*x**5 - 2*x**4 + 12*x**2 + x + 1"])
def test_groups_agree_with_prime_statistics_and_resolvents(expr):
    c = coeffs(expr)
    res = solve_nonic(c)
    assert independent_checks(c, res.galois_group, sets=(2, 3)) == []


def test_wrong_group_is_detected_by_the_independent_checks():
    """The checks have teeth: a neighbouring group fails them."""
    assert independent_checks(coeffs("x**9 - 2"), "9T6") != []
    assert independent_checks(coeffs("x**9 - 2"), "9T21") != []
    assert independent_checks(coeffs(COMPOSED), "9T28") != []
    assert independent_checks(coeffs(M9), "9T23") != [] and independent_checks(coeffs(M9), "9T9") != []
    assert independent_checks(coeffs(KNOWN_PSL), "9T32") != []
    # 9T12 and 9T13 have the same cycle types with the same frequencies; the 3-sets tell them apart
    twelve = bd.division_nonic(0, -2, 1)                    # three-division on y^2 = x^3 + 9
    assert nonic.galois_group(twelve)[0] == "9T12"
    assert independent_checks(twelve, "9T12", sets=(3,)) == []
    assert independent_checks(twelve, "9T13", sets=()) == [] and independent_checks(twelve, "9T13", sets=(3,)) != []


KNOWN_PSL = "x**9 - 3*x**8 + 12*x**6 - 14*x**5 - 2*x**4 + 12*x**2 + x + 1"


def test_descent_certificates():
    res = solve_nonic(coeffs("x**9 - 2"))
    assert [(s["from"], s["to"]) for s in res.steps] == [(34, 33), (33, 32), (32, 10)]
    assert res.steps[0]["even"] and all(isinstance(s["value"], int) for s in res.steps[1:])
    assert {e["t"] for e in res.excluded} == {6, 3} and {e["why"] for e in res.excluded} == {"type"}
    s9 = solve_nonic(coeffs("x**9 - x - 1"))
    assert s9.steps == [] and {e["t"] for e in s9.excluded} == {33, 31, 26}
    assert all(e["why"] in ("type", "parity") for e in s9.excluded)          # settled without any numerics
    for e in s9.excluded:
        if e["why"] == "type":
            assert bd.pattern(coeffs("x**9 - x - 1"), e["prime"]) == e["pattern"]
            assert e["pattern"] not in ng.types_of(e["t"])
    m9 = solve_nonic(coeffs(M9))
    assert [s["to"] for s in m9.steps] == [33, 23, 14]
    assert [e["why"] for e in m9.excluded] == ["resolvent"] * 3 and {e["t"] for e in m9.excluded} == {9}


def test_root_finder_retries_on_clustered_roots():
    """Found in testing: the retry after a failed root-finding attempt named an exception that
    does not exist.  This polynomial has double roots and needs the retry."""
    import quintic
    with mp.workdps(100):
        roots = quintic._polyroots([1, 18, 0, -768, 1152, 0, 3072, 18432, 0, 32768])
    assert len(roots) == 9
    res = solve_nonic(bd.division_nonic(0, -2, 0))                  # the same polynomial: (x + 2)(x - 4)^2(x^3 + 12x^2 + 32)^2
    assert not res.irreducible and res.solvable and sum(m for _, m in res.roots) == 9


def test_double_precision_screen_agrees_with_full_precision():
    """The quick evaluation of the invariants may only discard images that are far from integers."""
    for expr in ("x**9 - 2", C9, M9):
        c = coeffs(expr)
        roots = nonic._Roots(c)
        for t, idx in ((34, 1), (33, 2), (33, 0)):
            images = nonic._edge_images(t, idx)
            with mp.workdps(64):
                y = roots.at(64)
                quick = nonic._float_values(images, [complex(v) for v in y])
                exact = nonic._values(images, y)
                assert quick is not None
                for (v, err), w in zip(quick, exact):
                    assert abs(mp.mpc(v) - w) <= err


# --------------------------------------------------------------------------
# radical formulas
# --------------------------------------------------------------------------
def residual(res, expr):
    v = sp.N(expr, 50)
    return abs(sp.N(res.poly.as_expr().subs(x, v), 50)) / (1 + abs(v)) ** 9


@pytest.mark.parametrize("expr", ["x**9 - 2", "x**9 - 3", C9, "x**9 - 9*x**7 + 27*x**5 - 30*x**3 + 9*x - 1", COMPOSED,
                                  "(x**3 - 2)**3 - 2", "x**9 - 3*x**3 + 1", "x**9 - x**8 - 3*x**6 + 3*x**3 + 3*x**2 + 5*x + 1",
                                  "x**9 - 3*x**6 - 3*x**3 - 1", "x**9 + 3*x**8 - 12*x**7 - 38*x**6 + 21*x**5 + 93*x**4 - x**3 - 51*x**2 - 9*x + 1"])
def test_radical_roots_in_three_blocks(expr):
    res = solve_nonic(coeffs(expr))
    assert res.solvable and res.structure == "triples"
    assert len(res.roots) == 9 and len(res.lines) == 9 and res.max_error < sp.Float("1e-40")
    for r in res.roots:
        assert not r.has(sp.Float) and not r.has(sp.RootOf)
        assert residual(res, r) < sp.Float("1e-30")
    for r, v in zip(res.roots, res.numeric_roots):
        assert abs(sp.N(r, 40) - v) < sp.Float("1e-25")
    assert len({complex(v) for v in res.numeric_roots}) == 9
    # the formulas in named symbols say the same thing (any branch of the roots gives the same nine numbers)
    with mp.workdps(60):
        values = nonic.evaluate_lines(res.lines, res.where, 40)
        for v in values:
            assert min(abs(v - mp.mpc(str(sp.re(w)), str(sp.im(w)))) for w in res.numeric_roots) < mp.mpf(10) ** -25


def test_known_closed_forms():
    res = solve_nonic(coeffs("x**9 - 2"))
    assert {sp.simplify(r**9) for r in res.roots} == {sp.Integer(2)}
    assert sp.root(2, 9) in res.roots
    assert res.detail["W"] == sp.Poly(sp.Symbol("t")**3 - 2, sp.Symbol("t"))


def test_triples_decomposition_is_exact():
    for expr in (COMPOSED, C9):
        res = solve_nonic(coeffs(expr))
        det = res.detail
        t, y = sp.Symbol("t"), sp.Symbol("y")
        back = sp.resultant(det["W"].as_expr(), y**3 - det["a"].as_expr() * y**2 + det["b"].as_expr() * y - det["c"].as_expr(), t)
        assert sp.Poly(back, y) == sp.Poly(coeffs(expr), y)
        assert det["W"].is_irreducible and det["W"].degree() == 3


@pytest.mark.parametrize("c, key, directions, factors", [
    (coeffs(M9), "9T14", 4, [4]), (coeffs(C3C4), "9T9", 4, [2, 2]), (TWO_DIRECTIONS, "9T9", 2, [2]), (AGL, "9T26", 4, [4]),
    ([1, 1, 0, -1, -1, -1, 1, 2, 2, 1], "9T16", 4, [2, 2]),
    (coeffs("x**9 - 3*x**8 + x**6 + 15*x**5 - 13*x**4 - 3*x**3 + 4*x - 1"), "9T23", 4, [4]),
    ([1, -3, 3, -15, 33, -3, 24, 6, 0, -4], "9T9", 4, [2, 2]),            # needs a combination of u and n as generator
])
def test_primitive_solvable_nonics(c, key, directions, factors):
    res = solve_nonic(c)
    assert res.galois_group == key and res.solvable and res.structure == "affine"
    assert res.action["blocks"] == {"triples": []} and res.roots is None
    det = res.detail
    assert det["directions"] == directions and sorted(f.degree() for f, _ in det["W"].factor_list()[1]) == factors
    assert all(co.is_Integer for co in det["W"].all_coeffs())
    # the formulas, evaluated from their definitions with principal roots, give the roots in the listed order
    with mp.workdps(60):
        values = nonic.evaluate_lines(res.lines, res.where, 40)
        for v, root in zip(values, res.numeric_roots):
            assert abs(v - mp.mpc(str(sp.re(root)), str(sp.im(root)))) < mp.mpf(10) ** -28
            assert abs(mp.polyval([mp.mpf(k) for k in c], v)) < mp.mpf(10) ** -25 * (1 + abs(v)) ** 9
    assert res.max_error < sp.Float("1e-35")
    # every generator is an affine map of the plane on which the roots are listed
    plane = [tuple(p) for p in res.action["plane"]]
    assert sorted(plane) == [(a, b) for a in range(3) for b in range(3)]
    at = {p: i for i, p in enumerate(plane)}
    for g in res.action["generators"]:
        f = lambda p: plane[g[at[p]]]                                        # noqa: E731
        zero = f((0, 0))
        for p in plane:
            for q in plane:
                s = ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3)
                assert all((f(s)[k] - f(p)[k] - f(q)[k] + zero[k]) % 3 == 0 for k in (0, 1))
    # T_k^3 is a root of z^2 - u z + n^3 and R_k = n / T_k
    names = [str(sym) for sym, _ in res.where]
    assert names[0] == "omega" and sum(n.startswith("T_") for n in names) == directions


def test_branch_conventions_do_not_depend_on_rounding_noise():
    """A radicand on the negative real axis must be treated as exactly real (found in testing:
    noise in the imaginary part flipped the branch of the cube root)."""
    res = solve_nonic(coeffs(C3C4))
    assert res.structure == "affine" and res.precision <= 4096
    assert res.max_error < sp.Float("1e-40")


# --------------------------------------------------------------------------
# the action on the listed roots
# --------------------------------------------------------------------------
@pytest.mark.parametrize("expr", ["x**9 - 2", C9, "x**9 - 3*x**3 + 1", M9, C3C4,
                                  "x**9 + 3*x**8 - 12*x**7 - 38*x**6 + 21*x**5 + 93*x**4 - x**3 - 51*x**2 - 9*x + 1"])
def test_group_action_on_the_listed_roots(expr):
    """The permutations reported form a group of the right order and class, preserve the
    reported blocks, and fix a generic polynomial of the roots: the sum over the group of
    a monomial with trivial stabiliser is then an ordinary integer."""
    c = coeffs(expr)
    res = solve_nonic(c)
    G = ng.BY_KEY[res.galois_group]
    elements = ng.closure([tuple(g) for g in res.action["generators"]])
    assert len(elements) == G.order
    assert Counter(ng.cycle_type(p) for p in elements) == Counter(G.cycle_counts)
    if res.action["elements"] is not None:
        assert sorted(tuple(p) for p in res.action["elements"]) == sorted(elements)
    for system in res.action["blocks"]["triples"]:
        blocks = {frozenset(b) for b in system}
        assert sorted(i for b in system for i in b) == list(range(9))
        for g in res.action["generators"]:
            assert all(frozenset(g[i] for i in b) in blocks for b in system)
    with mp.workdps(120):
        y = mp.polyroots([mp.mpf(v) for v in c], maxsteps=500, extraprec=800)
        listed = [min(y, key=lambda z: abs(z - mp.mpc(str(sp.re(v)), str(sp.im(v))))) for v in res.numeric_roots]
        assert len({id(v) for v in listed}) == 9
        for exps in ((0, 1, 2, 3, 4, 5, 6, 7, 8), (3, 0, 5, 1, 8, 2, 6, 4, 7)):
            for phi in (lambda v: v, lambda v: v * v + v):
                t = [phi(v) for v in listed]
                total = sum(mp.fprod(t[p[i]] ** exps[i] for i in range(9)) for p in elements)
                assert abs(total - mp.nint(mp.re(total))) < mp.mpf(10) ** -50, expr


def test_block_systems_reported():
    assert len(solve_nonic(coeffs("x**9 - 2")).action["blocks"]["triples"]) == 1
    c3c3 = solve_nonic(bd.shanks_pair(-1, 0))
    assert c3c3.galois_group == "9T2" and len(c3c3.action["blocks"]["triples"]) == 4
    assert solve_nonic(coeffs("x**9 - x - 1")).action["blocks"] == {"triples": []}
    first = solve_nonic(coeffs(COMPOSED)).action["blocks"]["triples"][0]
    assert first == [[0, 1, 2], [3, 4, 5], [6, 7, 8]]                # the roots are listed block by block


# --------------------------------------------------------------------------
# other inputs
# --------------------------------------------------------------------------
def test_non_monic_and_rational_coefficients():
    for c, key in ((["3", "0", "0", "2", "0", "0", "-5", "0", "0", "7"], None), (["1/2", "0", "0", "0", "0", "0", "0", "0", "0", "-7"], "9T10"),
                   ([2, 0, 0, 0, 0, 0, 0, 0, 0, -1], "9T10")):
        res = solve_nonic(c)
        assert res.solvable and (key is None or res.galois_group == key)
        for r in res.roots:
            assert residual(res, r) < sp.Float("1e-30")
    # scaling the variable or the polynomial does not change the group
    base = sp.sympify(M9)
    for expr in (base.subs(x, 2 * x), base.subs(x, x / 3), 5 * base, base.subs(x, x + 1)):
        res = solve_nonic(sp.Poly(expr, x).all_coeffs())
        assert res.galois_group == "9T14" and res.structure == "affine" and res.max_error < sp.Float("1e-35")


def test_random_nonics_are_s9_or_consistent():
    rng = random.Random(9)
    for _ in range(40):
        c = [1] + [rng.randint(-9, 9) for _ in range(9)]
        res = solve_nonic(c)
        if res.irreducible:
            assert independent_checks(c, res.galois_group, sets=(), primes=(400, 2500)) == []
            assert res.solvable == ng.BY_KEY[res.galois_group].solvable


@pytest.mark.parametrize("expr, solvable, exact", [
    ("x**9 - 1", True, 9), ("(x**8 - 2)*x", True, 9), ("(x**4 - 2)*(x**5 - 2)", True, 9),
    ("(x**5 - x - 1)*(x**4 - 2)", False, 4), ("(x**8 - x - 1)*(x + 1)", False, 1), ("(x**3 + x + 1)**3", True, 9),
    ("(x**6 - 2)*(x**3 - 3)", True, 9), ("(x**7 - 2)*(x**2 + 1)", True, 9),
    ("(x**8 + x**7 + 29*x**2 + 29)*x", True, 9),                         # an octic factor with primitive solvable group
])
def test_reducible_nonics(expr, solvable, exact):
    res = solve_nonic(coeffs(expr))
    assert not res.irreducible and res.galois_group is None
    assert res.solvable == solvable
    assert sum(m for _, m in res.roots) == exact
    for r, _ in res.roots:
        assert residual(res, r) < sp.Float("1e-18")
    assert len(res.numeric_roots) == 9


def test_errors_and_cli(capsys):
    with pytest.raises(ValueError):
        solve_nonic([1, 2, 3])
    with pytest.raises(ValueError):
        solve_nonic([0, 1, 0, 0, 0, 0, 0, 0, 0, 1])
    assert nonic.main(["1", "0", "0", "0", "0", "0", "0", "0", "0", "-2"]) == 0
    out = capsys.readouterr().out
    assert "9T10" in out and "SOLVABLE BY RADICALS: YES" in out and "x0 = " in out
    assert nonic.main(["1", "0", "0", "0", "0", "0", "0", "0", "-1", "-1"]) == 0
    assert "SOLVABLE BY RADICALS: NO" in capsys.readouterr().out
    assert nonic.main([str(v) for v in coeffs(M9)]) == 0
    out = capsys.readouterr().out
    assert "primitive and affine" in out and "T_3 = " in out


# --------------------------------------------------------------------------
# proofs and the web API
# --------------------------------------------------------------------------
def test_nonic_proofs():
    for expr, words in (("x**9 - 2", ["Eisenstein", "Descending the lattice", "three triples", "Cardano"]),
                        (COMPOSED, ["S_3 \\wr S_3", "1296"]),
                        (M9, ["primitive", "translations", "Lagrange resolvent", "$3 \\times C_2$"]),
                        ("x**9 - x - 1", ["A_9", "non-abelian simple", "Dedekind"]),
                        (KNOWN_PSL, ["504", "perfect square"]),
                        ("(x**5 - x - 1)*(x**4 - 2)", ["Factorisation", "not solvable"]),
                        ("(x**8 - x - 1)*(x + 1)", ["degree 8", "S_8"])):
        res = solve_nonic(coeffs(expr))
        p = proof.build_nonic_proof(res)
        text = " ".join(s["title"] + " " + s["body"] for s in p["steps"])
        assert p["heading"] == ("Proof of solvability" if res.solvable else "Proof of insolvability")
        for w in words:
            assert w in text, (expr, w)
        assert text.count("$") % 2 == 0
        assert p["facts"]["real"] + p["facts"]["nonreal"] == 9
    two = proof.build_nonic_proof(solve_nonic(TWO_DIRECTIONS))
    assert "vanish" in two["steps"][-1]["body"]


@pytest.fixture()
def client():
    webapp.app.config.update(TESTING=True)
    return webapp.app.test_client()


def solve(client, c):
    r = client.post("/api/solve", json={"coeffs": [str(v) for v in c]})
    assert r.status_code == 200
    return r.get_json()


def test_api_nonic(client):
    d = solve(client, coeffs("x**9 - 2"))
    assert d["ok"] and d["degree"] == 9 and d["kind"] == "nonic" and d["solvable"]
    assert d["group"]["name"] == "9T10" and d["group"]["order"] == 54 and d["structure"] == "triples"
    assert len(d["lines"]) == 9 and len(d["roots_full"]) == 9 and len(d["numeric"]) == 9 and d["check_places"] >= 40
    assert d["action"]["order"] == 54 and len(d["action"]["elements"]) == 54 and d["action"]["plane"] is None
    assert d["action"]["blocks"] == {"triples": [[[0, 1, 2], [3, 4, 5], [6, 7, 8]]], "pairs": [], "quads": []}
    assert d["action"]["factors"] == ["C_2", "C_3", "C_3", "C_3"] and d["action"]["solvable"]
    assert any("9T34 to 9T33" in r["label"] for r in d["details"]["rows"])

    d = solve(client, coeffs(M9))
    assert d["structure"] == "affine" and d["roots_full"] is None and d["check_places"] >= 40
    assert d["group"]["name"] == "9T14" and len(d["action"]["plane"]) == 9 and "plane" in d["action"]["note"]
    assert d["lines"][0]["rhs"].startswith("\\frac{1}{3} + \\frac{1}{9}\\left(T_{0} + R_{0} + T_{1}")
    names = [w["name"] for w in d["where"]]
    assert names[:6] == ["\\omega", "w_{0}", "n_{0}", "d_{0}", "T_{0}", "R_{0}"] and len(names) == 21
    assert all(line["rhs"].count("T_{") == 4 and line["rhs"].count("R_{") == 4 for line in d["lines"])

    d = solve(client, coeffs("x**9 - x - 1"))
    assert d["kind"] == "unsolvable" and not d["solvable"] and d["group"]["name"] == "9T34"
    assert d["action"]["elements"] is None and len(d["action"]["generators"]) >= 2
    d = solve(client, coeffs(KNOWN_PSL))
    assert d["group"]["name"] == "9T27" and "projective line" in d["action"]["note"]

    d = solve(client, coeffs("(x**5 - x - 1)*(x**4 - 2)"))
    assert d["kind"] == "reducible" and d["unsolved"]["degree"] == 5 and len(d["roots"]) == 4
    d = solve(client, coeffs("(x**8 - x - 1)*(x + 1)"))
    assert d["unsolved"]["degree"] == 8 and d["unsolved"]["group"] == "S_8"
    d = solve(client, coeffs("(x**8 + x**7 + 29*x**2 + 29)*x"))
    assert d["kind"] == "reducible" and d["solvable"] and len(d["roots"]) == 9

    r = client.post("/api/solve", json={"coeffs": ["1"] * 62})
    assert r.status_code == 400 and "degree 1 to 60" in r.get_json()["error"]
    r = client.post("/api/formats", json={"coeffs": [str(v) for v in coeffs("x**9 - 2")], "digits": 30})
    assert r.get_json()["ok"] and len(r.get_json()["roots"]) == 9


# --------------------------------------------------------------------------
# generator families
# --------------------------------------------------------------------------
def _js_source():
    return (HERE / "static" / "explore.js").read_text()


def test_primitive_table_matches_javascript():
    """Two primitive families are tabulated in the page; the table must be what
    build_database.primitive_nonic computes."""
    block = re.search(r"const PRIMITIVE9 = \{(.*?)\n  \};", _js_source(), re.S).group(1)
    table = {k: [int(v) for v in json.loads(vals)] for k, vals in re.findall(r'"(\d:\d+:-?\d+)": (\[[^\]]*\])', block)}
    assert table == bd.primitive_table()
    assert len(table) == (len(bd.PRIMITIVE_QUARTIC) + len(bd.PRIMITIVE_OCTIC)) * len(bd.PRIMITIVE_SHIFTS)
    src = _js_source()
    for values in (bd.PRIMITIVE_QUARTIC, bd.PRIMITIVE_OCTIC, bd.PERIOD_CONDUCTORS9):
        assert f"values: {json.dumps(values)}" in src


@pytest.mark.parametrize("m, n, t, group", [(4, 5, 1, "9T9"), (4, 13, 0, "9T9"), (4, 17, 2, "9T9"), (8, 17, 1, "9T15"), (8, 41, 0, "9T15")])
def test_primitive_family_groups(m, n, t, group):
    c = bd.primitive_nonic(m, n, t, 1)
    res = solve_nonic(c)
    assert res.galois_group == group and res.structure == "affine" and res.max_error < sp.Float("1e-35")
    assert independent_checks(c, group, sets=(2,), primes=(400, 3000)) == []


def test_period_polynomials_of_degree_9():
    assert bd.period_polynomial(19, 9) == coeffs(C9)
    assert bd.period_polynomial(27, 9) == [1, 0, -9, 0, 27, 0, -30, 0, 9, 1]
    assert all(n == 27 or (sp.isprime(n) and n % 9 == 1) for n in bd.PERIOD_CONDUCTORS9)
    for n in (27, 37, 109):
        res = solve_nonic(bd.period_polynomial(n, 9))
        assert res.galois_group == "9T1" and res.real_root_count == 9
        for r in res.roots:
            assert residual(res, r) < sp.Float("1e-30")


def test_three_division_family():
    """The nonic really is the three-division polynomial, and its group lies in AGL(2,3)."""
    # 3P = Q numerically: take a root, find y, triple the point with the group law
    A, t, s = 1, 2, 3
    c = bd.division_nonic(A, t, s)
    B = s * s - t**3 - A * t
    with mp.workdps(60):
        for xr in mp.polyroots([mp.mpf(v) for v in c], maxsteps=500, extraprec=400):
            yr = mp.sqrt(xr**3 + A * xr + B)
            lam = (3 * xr * xr + A) / (2 * yr)
            x2 = lam * lam - 2 * xr
            y2 = lam * (xr - x2) - yr
            mu = (y2 - yr) / (x2 - xr)
            x3 = mu * mu - xr - x2
            assert abs(x3 - t) < mp.mpf(10) ** -40
    seen = Counter()
    for A, t, s in ((0, 1, 2), (1, 2, 3), (-1, 0, 1), (2, -1, 2), (1, 1, 0), (-2, 2, 1), (0, -2, 0), (3, 1, 2)):
        c = bd.division_nonic(A, t, s)
        res = solve_nonic(c)
        assert res.solvable
        if res.irreducible:
            seen[res.galois_group] += 1
            assert res.galois_group in ("9T26", "9T19", "9T18", "9T12", "9T4")
    assert seen["9T26"] >= 3
    for A, t, s in ((3, 1, 2), (-2, 2, 2)):                                     # B = 0: complex multiplication by i
        assert s * s - t**3 - A * t == 0 and solve_nonic(bd.division_nonic(A, t, s)).galois_group == "9T19"


def test_imprimitive_families():
    a, b, c, d, e = sp.symbols("a b c d e")
    h = x**3 + d * x**2 + e * x
    comp = sp.Poly(sp.expand(h**3 + a * h**2 + b * h + c), x).all_coeffs()
    assert len(comp) == 10 and comp[0] == 1
    rng = random.Random(5)
    seen = Counter()
    for _ in range(6):
        vals = {a: rng.randint(-3, 3), b: rng.randint(-3, 3), c: rng.randint(-3, 3), d: rng.randint(-3, 3), e: rng.randint(-3, 3)}
        res = solve_nonic([sp.sympify(v).subs(vals) for v in comp])
        assert res.solvable
        if res.irreducible:
            assert res.action["blocks"]["triples"] and res.structure == "triples"
            seen[res.galois_group] += 1
    for _ in range(6):
        cs = [1, 0, 0, rng.randint(-6, 6), 0, 0, rng.randint(-6, 6), 0, 0, rng.randint(-6, 6)]      # cubic in x^3
        res = solve_nonic(cs)
        assert res.solvable
        if res.irreducible:
            assert ng.BY_KEY[res.galois_group].order <= 324 and res.structure == "triples"
    for cs, key in (([1, 0, -9, 0, 27, 0, -30, 0, 9, -3], "9T10"), ([1, 0, -18, 0, 108, 0, -240, 0, 144, -3], "9T10"),
                    (bd.shanks_pair(-1, 1), "9T2"), (bd.shanks_pair(0, 2), "9T2")):
        res = solve_nonic(cs)
        assert res.galois_group == key and res.solvable
    assert not solve_nonic(bd.shanks_pair(0, 3)).irreducible                 # the same cubic field twice
    assert seen["9T31"] >= 3


# --------------------------------------------------------------------------
# the database
# --------------------------------------------------------------------------
@pytest.fixture(scope="module")
def database():
    path = HERE / "data" / "nonics.json"
    if not path.exists():
        pytest.skip("data/nonics.json has not been built")
    return json.loads(path.read_text())


# class -> count among the 7^9 monic nonics with |a_i| <= 3
TOTALS = {"reducible": 10776427, "9T34": 29574004, "9T33": 220, "9T31": 2406, "9T28": 168, "9T24": 148, "9T16": 84, "9T18": 40,
          "9T8": 36, "9T20": 16, "9T30": 16, "9T13": 8, "9T21": 8, "9T29": 8, "9T10": 6, "9T5": 4, "9T12": 4, "9T22": 2, "9T26": 2}
EXTRAS = 416


def test_nonic_database_totals(database):
    db = database
    assert db["degree"] == 9 and db["height"] == 3 and db["total"] == 7**9 == 40353607
    by = Counter()
    for s in db["stats"]:
        by[s["class"]] += s["count"]
    assert sum(by.values()) == db["total"]
    assert dict(by) == TOTALS
    box = [r for r in db["polys"] if not r.get("x")]
    extras = [r for r in db["polys"] if r.get("x")]
    # every irreducible nonic in the range with a group smaller than S9 is stored, exactly once
    small = [r for r in box if r["g"] != "9T34"]
    assert len(small) == db["total"] - by["reducible"] - by["9T34"]
    assert Counter(r["g"] for r in small) == Counter({k: v for k, v in by.items() if k not in ("reducible", "9T34")})
    assert len({tuple(r["c"]) for r in db["polys"]}) == len(db["polys"])
    assert all(r["h"] == max(abs(v) for v in r["c"]) <= 3 for r in box)
    assert all(max(abs(v) for v in r["c"]) > 3 and r["f"] for r in extras) and len(extras) == EXTRAS
    # with the extras, all 34 groups can be searched
    assert {r["g"] for r in db["polys"]} == {g.key for g in ng.GROUPS}
    # f(x) and -f(-x) are both present, with the same group
    index = {tuple(r["c"]): r["g"] for r in small}
    for c, g in list(index.items())[::37]:
        twin = tuple(-v if i % 2 == 0 else v for i, v in enumerate(c))
        assert index.get(twin, g if twin == c else None) == g


def test_nonic_database_sample_agrees_with_independent_checks(database):
    """Two stored nonics of every group other than S9, and two S9 ones: the classifier
    reproduces the stored group, and prime statistics and the 2-set resolvent agree with it."""
    rng = random.Random(2026)
    by = {}
    for r in database["polys"]:
        by.setdefault(r["g"], []).append(r)
    assert len(by) == 34
    for key in sorted(by, key=lambda k: int(k[2:])):
        for r in rng.sample(by[key], min(2, len(by[key]))):
            c = [1] + r["c"]
            poly = sp.Poly(c, x)
            assert poly.is_irreducible and int(poly.count_roots()) == r["r"]
            assert nonic.galois_group(c)[0] == key, c
            assert independent_checks(c, key, sets=(2, 3) if key in ("9T12", "9T13") else (2,), primes=(400, 4000)) == [], c


def test_examples_of_the_rare_groups():
    """The examples of the groups that do not occur in the classified range."""
    assert bd.EXAMPLES9
    for key, polys in bd.EXAMPLES9.items():
        for c in polys:
            assert max(abs(v) for v in c[1:]) > 3
            assert nonic.galois_group(c)[0] == key
            assert independent_checks(c, key, sets=(2,), primes=(400, 5000)) == [], c
    # one example of each also passes the slower 3-set check
    for key, polys in bd.EXAMPLES9.items():
        assert independent_checks(polys[0], key, sets=(3,), primes=(400, 500)) == [], polys[0]


def test_nonic_statistics_by_brute_force_for_small_coefficients(database):
    """Every nonic with coefficients in {-1, 0, 1}, classified by nonic.galois_group
    alone (none of the builder's shortcuts), must reproduce the stored counts."""
    want = Counter()
    for s in database["stats"]:
        if s["h"] <= 1:
            want[s["class"]] += s["count"]
    got = Counter()
    for tail in itertools.product((-1, 0, 1), repeat=9):
        even = tail[0::2]                                    # a8, a6, a4, a2, a0: the signs that -f(-x) flips
        if even < tuple(-v for v in even):
            continue                                         # -f(-x) is counted with f(x)
        weight = 1 if not any(even) else 2
        c = [1] + list(tail)
        if c[-1] == 0 or not sp.Poly(c, x).is_irreducible:
            got["reducible"] += weight
        else:
            got[nonic.galois_group(c)[0]] += weight
    assert sum(got.values()) == 3**9
    assert got == want


def test_fast_classification_agrees_with_the_solver():
    """The builder's shortcut (cycle types that rule out the maximal subgroups) against nonic.galois_group."""
    rng = random.Random(4)
    seen = Counter()
    for _ in range(120):
        c = [1] + [rng.randint(-3, 3) for _ in range(9)]
        cls, real, _ = bd.classify9(c)
        if cls == "reducible":
            assert c[-1] == 0 or not sp.Poly(c, x).is_irreducible
        else:
            assert nonic.galois_group(c)[0] == cls and int(sp.Poly(c, x).count_roots()) == real
        seen[cls] += 1
    assert seen["9T34"] > 50 and seen["reducible"] > 10
    a9 = [1, -1, 0, 0, -1, 1, 1, 0, 2, 1]
    assert bd.classify9(a9)[0] == "9T33" == nonic.galois_group(a9)[0]


def test_api_search_and_stats_for_nonics(client, database):
    s = client.get("/api/stats?degree=9").get_json()
    assert s["ok"] and s["height"] == 3 and s["stored"] == len(database["polys"]) and s["extras"] == EXTRAS
    assert len(s["rows"]) == 3 and s["rows"][-1]["total"] == 7**9 and s["rows"][0]["total"] == 3**9
    last = s["rows"][-1]
    assert last["9T34"] == 29574004 and last["9T33"] == 220 and last["solvable"] == 2956 and last["9T27"] == 0 == last["9T32"]
    assert s["rows"][0]["solvable"] == 16 and s["rows"][1]["solvable"] == 294
    assert len(s["groups"]) == 34 and all(g["stored"] > 0 for g in s["groups"]) and s["top_all_real"] == 0
    assert [g["name"] for g in s["groups"] if not g["solvable"]] == ["9T27", "9T32", "9T33", "9T34"]
    assert {g["text"] for g in s["groups"]} >= {"C₉", "C₃²⋊Q₈", "PSL₂(8)", "S₉", "9T21"}

    def search(**kw):
        r = client.get("/api/search", query_string=dict(degree=9, **kw))
        assert r.status_code == 200
        return r.get_json()

    assert search(group="9T33")["count"] == 220 and search(group="9T31", extras=0)["count"] == 2406
    assert search(group="9T1", extras=0)["count"] == 0 and search(group="9T1")["count"] >= 9
    assert search(group="9T27")["count"] == 2 and search(group="9T27")["items"][0]["f"] == "example"
    assert search(group="9T14")["count"] == 2 and search(group="9T3")["count"] == 1
    prim = search(group="solvable", structure="primitive", extras=0)
    assert prim["count"] == 86 and {i["g"] for i in prim["items"]} <= {"9T16", "9T26"}
    assert {i["g"] for i in search(group="solvable", structure="primitive", limit=100, offset=80)["items"]} > {"9T26"}
    assert search(structure="triples", group="9T31", limit=5)["count"] == 2406 and search(structure="primitive", group="9T31")["count"] == 0
    assert search(structure="triples", group="solvable", extras=0)["count"] == 2956 - 86
    nine = search(real=9)
    assert nine["count"] > 0 and all(i["r"] == 9 and i.get("x") for i in nine["items"])
    assert search(real=9, extras=0)["count"] == 0                     # no nonic in the range has nine real roots
    small = search(group="solvable", maxh=1, extras=0)
    assert small["count"] == 16 and all(max(abs(v) for v in i["c"]) <= 1 for i in small["items"])
    assert client.get("/api/search?degree=9&group=C5").status_code == 400
    assert client.get("/api/search?degree=9&group=8T5").status_code == 400
    assert client.get("/api/search?degree=9&real=8").status_code == 400
    one = search(group="9T25", random=1)
    assert one["count"] == 1 and len(one["items"]) == 1

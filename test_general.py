"""Tests for general.py: verdicts for degrees 11 to 60, and the general-degree parts of the app.

There is no table of groups above degree 10 to compare against, so the tools are validated where the
answer is known independently:
  * the combinatorial tests (blocks, Jordan, affine fixed points) against complete lists of cycle types
    of the wreath products and affine groups of degree 6 to 10;
  * the same code run on polynomials of degree 5 to 10 from the databases, whose Galois groups were
    found by the complete solvers: it must never claim something the known group contradicts;
  * classical families in higher degree: x^n - x - 1 (S_n, Selmer), truncated exponential series
    (A_n when 4 divides n, Schur), Gaussian periods (cyclic), De Moivre equations, class fields.
"""
import json
import math
import random
import subprocess
import sys
from pathlib import Path

import mpmath as mp
import pytest
import sympy as sp
from sympy.abc import x, y

import app as webapp
import decic
import decic_groups as dg
import general
import nonic_groups as ng
import octic_groups as og
import sextic

BASE = Path(__file__).resolve().parent
P = lambda c: sp.Poly(c, x, domain="QQ")                     # noqa: E731


def coeffs(expr):
    return sp.Poly(sp.expand(sp.sympify(expr)), x).all_coeffs()


def solve(c):
    return general.solve_general([str(v) for v in c])


def one(c):
    res = solve(c)
    assert res.irreducible and len(res.parts) == 1
    return res.parts[0]


def periods(ell, p):
    """Minimal polynomial of the Gaussian period of degree p for the prime conductor ell = 1 mod p."""
    g = sp.primitive_root(ell)
    f = (ell - 1) // p
    with mp.workdps(60 + 3 * p):
        z = mp.e ** (2j * mp.pi / ell)
        etas = [sum(z ** pow(g, j + p * k, ell) for k in range(f)) for j in range(p)]
        poly = [mp.mpc(1)]
        for v in etas:
            poly.append(mp.mpc(0))
            for k in range(len(poly) - 1, 0, -1):
                poly[k] -= v * poly[k - 1]
        return [int(mp.nint(v.real)) for v in poly]


def tschirnhaus(c, expr):
    """Minimal polynomial of expr(root) for a root of the polynomial with coefficients c: same splitting field."""
    return sp.Poly(sp.resultant(sp.Poly(c, y).as_expr(), x - expr, y), x).all_coeffs()


def sums_of_two(c):
    with mp.workdps(250):
        r = mp.polyroots([mp.mpf(v) for v in c], maxsteps=300, extraprec=500)
        poly = [mp.mpc(1)]
        for i in range(len(r)):
            for j in range(i + 1, len(r)):
                poly.append(mp.mpc(0))
                for k in range(len(poly) - 1, 0, -1):
                    poly[k] -= (r[i] + r[j]) * poly[k - 1]
        return [int(mp.nint(v.real)) for v in poly]


D11 = [1, -1, 0, 5, 0, 0, 8, 6, -1, 1, 3, 1]                  # Hilbert class field of Q(sqrt(-167))
M11 = [1, 2, -5, 50, 70, -232, 796, 1400, -5075, 10950, 2805, -90]
F55 = (general.dickson(11, sp.Integer(3)) - 243).all_coeffs()  # De Moivre with sqrt(-11): group C11:C5
F110 = tschirnhaus([1] + [0] * 10 + [-2], y**2 + y)


# --------------------------------------------------------------------------
# The combinatorial tests on cycle types
# --------------------------------------------------------------------------
def partitions(n, largest=None):
    largest = largest or n
    if n == 0:
        yield ()
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


@pytest.mark.parametrize("types, n, b", [
    (dg.group(43).cycle_types, 10, 5), (dg.group(39).cycle_types, 10, 2),
    (ng.group(31).cycle_types, 9, 3), (og.group(47).cycle_types, 8, 4), (og.group(44).cycle_types, 8, 2),
])
def test_block_test_is_exact_for_wreath_products(types, n, b):
    """S_b wr S_(n/b) contains every permutation that preserves blocks of size b, so a cycle type fits blocks of
    size b exactly when it occurs in that group."""
    for t in partitions(n):
        assert general.fits_blocks(t, b) == (t in types), t


def test_block_test_on_larger_degrees():
    assert general.fits_blocks((12,), 3) and general.fits_blocks((6, 6), 4) and general.fits_blocks((1,) * 12, 6)
    assert not general.fits_blocks((7, 5), 2) and not general.fits_blocks((7, 5), 6)
    assert not general.fits_blocks((11, 1), 3) and not general.fits_blocks((5, 4, 3), 4)
    assert general.fits_blocks((9, 3), 3) and general.fits_blocks((8, 4), 2) and not general.fits_blocks((8, 3, 1), 2)
    # 30 points: a 30-cycle preserves every block size; 29 + 1 preserves none
    for b in (2, 3, 5, 6, 10, 15):
        assert general.fits_blocks((30,), b) and not general.fits_blocks((29, 1), b)


def test_affine_groups_pass_the_fixed_point_test():
    """Every element of AGL(1,5), AGL(1,7), AGL(3,2), AGL(2,3) fixes 0 or a power of p points, and so do its powers."""
    f20 = {(1,) * 5, (5,), (4, 1), (2, 2, 1)}
    f42 = {(1,) * 7, (7,), (6, 1), (3, 3, 1), (2, 2, 2, 1)}
    for types, p in ((f20, 5), (f42, 7), (og.group(48).cycle_types, 2), (ng.group(26).cycle_types, 3)):
        for t in types:
            assert general.affine_violation(t, p) is None, (t, p)
    assert general.affine_violation((3, 1, 1), 5) == (1, 2)
    assert general.affine_violation((2, 2, 2, 1, 1, 1, 1, 1), 11) == (1, 5)
    assert general.affine_violation((6, 3, 2), 11) == (6, 11) or general.affine_violation((6, 3, 2), 11) == (2, 2)
    assert general.affine_violation((8, 2, 1), 11) == (2, 3)
    # PSL(2,8) and its extension on 9 points contain an element that fails the test ...
    for group, p in ((ng.group(27), 3), (ng.group(32), 3)):
        assert any(general.affine_violation(t, p) for t in group.cycle_types), group.key
    # ... but PSL(2,7) and PGL(2,7) on 8 points do not: the test is sufficient, not necessary
    for group in (og.group(37), og.group(43)):
        assert not any(general.affine_violation(t, 2) for t in group.cycle_types), group.key


def test_jordan_prime():
    assert general.jordan_prime((7, 3, 1), 11) == 7
    assert general.jordan_prime((7, 4), 11) == 7
    assert general.jordan_prime((5, 5, 1), 11) is None            # two cycles of length 5: no power is a 5-cycle
    assert general.jordan_prime((11,), 11) is None and general.jordan_prime((10, 1), 11) is None
    assert general.jordan_prime((2, 1, 1, 1, 1), 5) == 2
    assert general.jordan_prime((3, 1, 1), 5) is None             # 3 > 5 - 3
    assert general.jordan_prime((6, 3, 2), 11) is None            # 3 divides two cycle lengths


def test_cycle_types_are_dedekind_types():
    a = [1] + [0] * 9 + [-1, -1]
    assert general.cycle_type([1, 1, 1], 2) == (2,) and general.cycle_type([1, 0, 1], 5) == (1, 1)
    assert general.cycle_type(a, 2) == (9, 2)                     # x^11 + x + 1 = (x^2 + x + 1)(x^9 + ...) modulo 2
    assert general.cycle_type([2, 0, 1], 2) is None               # leading coefficient vanishes
    assert general.cycle_type([1, 0, -2], 2) is None              # repeated factor
    assert sum(general.cycle_type(a, 101)) == 11


def test_shapes():
    assert general.dickson(5, sp.Integer(1)).as_expr() == sp.expand(x**5 - 5 * x**3 + 5 * x)
    u = sp.Symbol("u")
    lhs = general.dickson(7, sp.Integer(3)).as_expr().subs(x, u + 3 / u)
    assert sp.simplify(lhs - (u**7 + (3 / u) ** 7)) == 0
    a, s, alpha, c = general.dickson_form(P(coeffs(3 * (general.dickson(6, sp.Rational(2)).as_expr().subs(x, x + 1) - 5))))
    assert (a, s, alpha, c) == (3, 1, 2, -5)
    assert general.dickson_form(P(coeffs("x**6 + x + 1"))) is None
    assert general.dickson_form(P(coeffs("2*(x - 3)**7 + 5")))[1:3] == (-3, 0)
    c1, g1 = general.reciprocal_form(P(coeffs(x**4 * ((x + 1 / x) ** 4 - 3 * (x + 1 / x) + 1))))
    assert c1 == 1 and g1 == P(coeffs("x**4 - 3*x + 1"))
    c2, g2 = general.reciprocal_form(P(coeffs(x**3 * ((x - 2 / x) ** 3 + 5))))
    assert c2 == -2 and g2 == P(coeffs("x**3 + 5"))
    assert general.reciprocal_form(P(coeffs("x**6 + x + 1"))) is None
    assert general.reciprocal_form(P(coeffs("x**5 + 1"))) is None


# --------------------------------------------------------------------------
# Soundness on polynomials whose group is known from the complete solvers
# --------------------------------------------------------------------------
def database(name):
    return json.loads((BASE / "data" / name).read_text())["polys"]


def sample(rows, per_group, seed):
    rng = random.Random(seed)
    by = {}
    for row in rows:
        if row["g"]:
            by.setdefault(row["g"], []).append(row)
    out = []
    for key in sorted(by):
        out += rng.sample(by[key], min(per_group, len(by[key])))
    return out


@pytest.mark.parametrize("name, table, top", [("octics.json", og, {"8T49", "8T50"}), ("nonics.json", ng, {"9T33", "9T34"}),
                                               ("decics.json", dg, {"10T44", "10T45"})])
def test_cycle_type_arguments_never_contradict_the_known_group(name, table, top):
    decided = 0
    for row in sample(database(name), 6, 1):
        a = [1] + row["c"]
        group = table.BY_KEY[row["g"]]
        scan = general.scan_primes(a, limit=60)
        assert set(scan.counts) <= set(group.cycle_types), (a, row["g"])
        if not scan.primitive:
            continue
        assert group.primitive, (a, row["g"])
        tag, steps = general._primitive_argument(scan)
        if tag == "jordan":
            assert row["g"] in top, (a, row["g"])
        if tag is not None:
            assert not group.solvable, (a, row["g"], tag)
            decided += 1
    assert decided >= 8


@pytest.mark.parametrize("name, expected", [
    ("quintics.json", {"C5": "C5", "D5": "D5", "F20": None, "A5": "no", "S5": "no"}),
    ("septics.json", {"C7": "C7", "D7": "D7", "F21": "F21", "F42": None, "PSL(3,2)": "no", "A7": "no", "S7": "no"}),
])
def test_prime_degree_tests_agree_with_the_quintic_and_septic_solvers(name, expected):
    seen = set()
    for row in sample(database(name), 5, 2):
        a = [1] + row["c"]
        want = expected.get(row["g"], expected.get({"L(3,2)": "PSL(3,2)", "7T5": "PSL(3,2)", "PSL32": "PSL(3,2)"}.get(row["g"], row["g"])))
        scan = general.scan_primes(a)
        found = general._try_primitive(P(a), a, scan)
        if found is None:
            found, status = general._try_burnside(P(a), a, scan)
        if want == "no":
            assert found is not None and found.verdict == "unsolvable", (a, row["g"])
        elif want is None:                                       # the full affine group: no proof available
            assert found is None, (a, row["g"])
        else:
            assert found is not None and found.verdict == "solvable" and found.group["name"] == want, (a, row["g"])
        seen.add(row["g"])
    assert len(seen) >= 5


def _decomposable(rows, limit, seed):
    rng = random.Random(seed)
    rows = [r for r in rows if r["g"]]
    rng.shuffle(rows)
    out = []
    for row in rows:
        a = [1] + row["c"]
        if len(general.decompose(P(a))) > 1:
            out.append(row)
            if len(out) == limit:
                break
    return out


def test_compositions_never_contradict_the_known_group():
    truth = {"sextics.json": lambda k: sextic.GROUPS[k]["solvable"], "octics.json": lambda k: og.BY_KEY[k].solvable,
             "nonics.json": lambda k: ng.BY_KEY[k].solvable, "decics.json": lambda k: dg.BY_KEY[k].solvable}
    verdicts = {"solvable": 0, "unsolvable": 0, "undecided": 0}
    for name, solvable in truth.items():
        for row in _decomposable(database(name), 25, 3):
            a = [1] + row["c"]
            found = general._try_tower(P(a), 0)
            assert found is not None
            verdicts[found.verdict] += 1
            if found.verdict != "undecided":
                assert (found.verdict == "solvable") == solvable(row["g"]), (a, row["g"], found.method)
    assert verdicts["solvable"] >= 20 and verdicts["unsolvable"] >= 5


def test_a_quintic_inside_a_quadratic_is_decided_by_its_blocks():
    """f = g(h) with g quadratic and h a quintic: the verdict must match the decic solver."""
    for inner, outer in (("x**5 - x - 1", "x**2 - 2"), ("x**5 + 20*x + 16", "x**2 + 1"), ("x**5 - 5*x + 12", "x**2 - 3"),
                         ("x**5 + 15*x + 12", "x**2 + x + 1")):
        f = sp.expand(sp.sympify(outer).subs(x, sp.sympify(inner)))
        a = sp.Poly(f, x).all_coeffs()
        truth = decic.solve_decic(a)
        found = general._try_tower(P(a), 0)
        if found.verdict != "undecided":
            assert (found.verdict == "solvable") == truth.solvable, (inner, outer)
        if not truth.solvable:
            assert found.verdict == "unsolvable" and found.method == "tower-block"


def test_reciprocal_reduction_agrees_with_the_decic_solver():
    cases = [("x**5 - x - 1", 1), ("x**5 - 2", 1), ("x**5 + 15*x + 12", -1), ("x**5 - 5*x + 12", 2), ("x**5 + 20*x + 16", 1),
             ("x**5 + x**4 - 4*x**3 - 3*x**2 + 3*x + 1", 3)]
    for g, c in cases:
        f = sp.Poly(sp.expand(x**5 * sp.sympify(g).subs(x, x + sp.Integer(c) / x)), x)
        if not f.is_irreducible:
            continue
        truth = decic.solve_decic(f.all_coeffs())
        found = general._try_reciprocal(P(f.all_coeffs()), 0)
        assert found is not None and found.verdict == ("solvable" if truth.solvable else "unsolvable"), (g, c)


# --------------------------------------------------------------------------
# Degrees 11 and up
# --------------------------------------------------------------------------
@pytest.mark.parametrize("n", [11, 12, 13, 16, 17, 21, 25, 27, 32, 40])
def test_selmer_trinomials_have_the_symmetric_group(n):
    part = one([1] + [0] * (n - 2) + [-1, -1])
    assert part.verdict == "unsolvable" and part.method == "jordan" and part.group["name"] == f"S{n}"
    titles = [s["title"] for s in part.steps]
    assert "Jordan's theorem" in titles and "The group is primitive" in titles


@pytest.mark.parametrize("n, name", [(12, "A12"), (16, "A16"), (13, "S13"), (14, "S14")])
def test_truncated_exponentials(n, name):
    """Schur: the n-th Taylor polynomial of exp has Galois group A_n when 4 divides n, and S_n otherwise."""
    part = one([math.factorial(n) // math.factorial(n - k) for k in range(n + 1)][::-1])
    assert part.verdict == "unsolvable" and part.group["name"] == name
    if name.startswith("A"):
        assert any(s["title"] == "The discriminant" and "perfect square" in s["body"] for s in part.steps)


def test_group_orders_are_readable():
    assert one([1] + [0] * 10 + [-1, -1]).group["order"] == "479,001,600"
    assert one([1] + [0] * 38 + [-1, -1]).group["order"].startswith("≈ 8.16 × 10^47")


def test_mathieu_group_m11_is_unsolvable_but_not_named():
    part = one(M11)
    assert part.verdict == "unsolvable" and part.method == "affine" and part.group is None
    assert any("Galois's criterion" == s["title"] for s in part.steps)


def test_primitive_groups_of_composite_degree():
    """S7 and A7 on the 21 pairs of roots of a septic: primitive, and 21 is not a prime power."""
    for septic in ([1, 0, 0, 0, 0, 0, -1, -1], [1, 2, 0, -2, -2, 2, 2, -2]):
        part = one(sums_of_two(septic))
        assert part.degree == 21 and part.verdict == "unsolvable" and part.method == "primitive"
    # S6 on 15 pairs is primitive too, but no single cycle type shows it: the honest answer is "undecided"
    part = one(sums_of_two([1, 0, 0, 0, 0, -1, -1]))
    assert part.degree == 15 and part.verdict == "undecided"


@pytest.mark.parametrize("c, method", [
    ([1] + [0] * 10 + [-2], "pure"), ([3] + [0] * 11 + [5], "pure"), (coeffs("(x + 1)**13 - 7"), "pure"),
    (coeffs("2*(x - 1/3)**11 + 4/5"), "pure"), ([1] + [0] * 16 + [2], "pure"),
    (F55, "demoivre"), ((general.dickson(13, sp.Integer(-1)) - 3).all_coeffs(), "demoivre"),
    (coeffs(3 * (general.dickson(13, sp.Integer(2)).as_expr().subs(x, x + 1) - 5)), "demoivre"),
    ((general.dickson(31, sp.Integer(8)) - 8**15).all_coeffs(), "demoivre"),
])
def test_pure_and_de_moivre_equations(c, method):
    part = one(c)
    assert part.verdict == "solvable" and part.method == method
    assert part.recipe and all("tex" in item for item in part.recipe)


def test_de_moivre_formula_is_checked_numerically():
    n, s, alpha, t = 11, sp.Rational(1, 2), sp.Rational(3), sp.Rational(-7, 2)
    f = general.dickson(n, alpha).as_expr().subs(x, x + s) - t
    lines, values = general._dickson_roots(n, s, alpha, t)
    with mp.workdps(40):
        co = [mp.mpf(int(v.p)) / int(v.q) for v in sp.Poly(sp.expand(f), x).all_coeffs()]
        assert len(values) == n and all(abs(mp.polyval(co, v)) < mp.mpf(10) ** -25 for v in values)
    assert r"\zeta^{j}" in lines[0] and r"\sqrt[11]" in lines[1]
    lines, values = general._dickson_roots(12, sp.Integer(0), sp.Integer(0), sp.Integer(-2))
    assert r"\omega" in lines[0] and all(abs(v**12 + 2) < 1e-25 for v in values)


@pytest.mark.parametrize("m, method, name", [(23, "cyclotomic", "U23"), (29, "cyclotomic", "U29"), (35, "cyclotomic", "U35"),
                                             (64, "cyclotomic", "U64"), (77, "cyclotomic", "U77")])
def test_cyclotomic_polynomials(m, method, name):
    part = one(sp.Poly(sp.cyclotomic_poly(m, x), x).all_coeffs())
    assert part.verdict == "solvable" and part.method == method and part.group["name"] == name
    assert part.group["order"] == f"{int(sp.totient(m)):,}"


@pytest.mark.parametrize("m", [23, 47, 51, 104])
def test_real_cyclotomic_polynomials(m):
    c = sp.Poly(sp.minimal_polynomial(2 * sp.cos(2 * sp.pi / m), x), x).all_coeffs()
    part = one(c)
    assert part.degree == sp.totient(m) // 2 and part.method == "real-cyclotomic" and part.group["name"] == f"U{m}/pm"


@pytest.mark.parametrize("p, ell", [(11, 67), (13, 53), (17, 103), (19, 191), (23, 139)])
def test_gaussian_periods_are_cyclic(p, ell):
    part = one(periods(ell, p))
    assert part.verdict == "solvable" and part.method == "burnside" and part.group["name"] == f"C{p}"
    assert any(s["title"] == "Burnside's theorem" for s in part.steps)


@pytest.mark.parametrize("c, name", [
    (D11, "D11"), (tschirnhaus(D11, y**2 - 2 * y), "D11"), (tschirnhaus(D11, y / 3 + 1), "D11"),
    (tschirnhaus(F55, y**2 + y), "F55"), (tschirnhaus(periods(67, 11), y**2 + y), "C11"),
    (tschirnhaus((general.dickson(19, sp.Integer(5)) - 5**9).all_coeffs(), y**2 + y), "F171"),
])
def test_burnside_names_the_affine_group(c, name):
    part = one(c)
    assert part.verdict == "solvable" and part.method == "burnside" and part.group["name"] == name
    assert part.recipe and part.group["description"]


def test_the_affine_factor_is_a_real_factor():
    h = general._monic_model(D11)
    c, R, bits = general.pair_resolvent(h)
    assert len(R) == 111 and R[0] == 1 and max(abs(v) for v in R).bit_length() <= bits
    d, ell, F = general.affine_orbit_factor(h, c, R, [1, 2, 5])
    assert d == 2 and len(F) == 23
    quotient, remainder = sp.Poly(R, x).div(sp.Poly(F, x))
    assert remainder.is_zero and quotient.degree() == 88
    assert general.affine_orbit_factor(h, c, R, [1]) is None and general.affine_orbit_factor(h, c, R, [5]) is None
    # exact cross-check of the resolvent itself: the resultant, without the diagonal i = j
    f = sp.Poly(D11, y).as_expr()
    full = sp.Poly(sp.resultant(f, f.subs(y, (x - y) / c) * c**11, y), x)
    diagonal = sp.Poly(sp.expand(f.subs(y, x / (1 + c)) * (1 + c) ** 11), x)
    assert sp.Poly(R, x) * diagonal == full.monic() or (sp.Poly(R, x) * diagonal).monic() == full.monic()


@pytest.mark.parametrize("c", [F110, tschirnhaus([1] + [0] * 12 + [-3], y**3 + y),
                               tschirnhaus((general.dickson(13, sp.Integer(-3)) - 729).all_coeffs(), y**2 - y)])
def test_full_affine_groups_are_left_undecided(c):
    part = one(c)
    assert part.verdict == "undecided" and part.group is None
    assert "very probably solvable" in part.summary and part.evidence["primes"] >= 100
    assert any(s["title"] == "Why this is not a proof" for s in part.steps)


def test_work_limits_leave_large_cases_undecided(monkeypatch):
    monkeypatch.setattr(general, "BURNSIDE_BUILD", 1.0)
    part = one(D11)
    assert part.verdict == "undecided" and "takes too long" in " ".join(s["body"] for s in part.steps)
    monkeypatch.undo()
    monkeypatch.setattr(general, "BURNSIDE_MAX_PRIME", 7)
    part = one(D11)
    assert part.verdict == "undecided" and "only run up to degree $7$" in " ".join(s["body"] for s in part.steps)


@pytest.mark.parametrize("expr, verdict, method", [
    ("(x**3 - 2)**4 - 3*(x**3 - 2) + 1", "solvable", "tower"),
    ("(x**4 - x - 1)**3 - 2", "solvable", "tower"),
    ("x**16 - 2*x**8 - 1", "solvable", "tower"),
    ("(x**2 + x + 3)**6 - 2", "solvable", "tower"),
    ("(x**2 + 1)**7 - (x**2 + 1) - 1", "unsolvable", "tower"),
    ("(x**3 + x)**5 - (x**3 + x) - 1", "unsolvable", "tower"),
    ("(x**5 - x - 1)**3 - 2", "unsolvable", "tower-block"),
    ("(x**6 + x + 1)**2 - 2", "unsolvable", "tower-block"),
    ("(x**7 - 7*x + 3)**2 + 1", "unsolvable", "tower-block"),
])
def test_compositions(expr, verdict, method):
    part = one(coeffs(expr))
    assert part.verdict == verdict and part.method == method
    assert part.steps[0]["title"] == "A composition" and part.links
    if verdict == "solvable":
        assert part.recipe


def test_decomposition_is_complete():
    """SymPy's decompose misses compositions such as g(D_7(x)); general.decompose must not."""
    d7 = general.dickson(7, sp.Integer(2)).as_expr()
    cases = [("y**2 - 3*y + 5", d7), ("y**3 + y + 1", sp.sympify("x**5 - 10*x**3 + 20*x")), ("2*y**4 - y + 1/3", sp.sympify("x**3 - x")),
             ("y**2 + 1", sp.sympify("(x**2 + x)**3 - 2")), ("y**5 - y - 1", sp.sympify("3*x**2 + x - 7"))]
    for g, h in cases:
        f = P(coeffs(sp.sympify(g).subs(y, h)))
        pieces = general.decompose(f)
        assert len(pieces) >= 2 and all(q.degree() >= 2 for q in pieces), (g, h)
        back = pieces[-1].as_expr()
        for q in reversed(pieces[:-1]):
            back = q.as_expr().subs(x, back)
        assert sp.expand(back - f.as_expr()) == 0
        assert math.prod(q.degree() for q in pieces) == f.degree()
    assert len(general.decompose(P(coeffs(sp.sympify("y**2 + 1").subs(y, sp.sympify("(x**2 + x)**3 - 2")))))) == 3
    for expr in ("x**12 - x - 1", "x**11 - 2", "x**6 + x**5 + 1", str(d7)):
        assert len(general.decompose(P(coeffs(expr)))) == 1, expr
    rng = random.Random(4)
    for _ in range(40):                                          # random polynomials are indecomposable; random compositions are not
        g = P([rng.randint(1, 3)] + [rng.randint(-3, 3) for _ in range(rng.choice((2, 3)))])
        h = P([rng.randint(1, 3)] + [rng.randint(-3, 3) for _ in range(rng.choice((2, 3, 4)))])
        f = P(coeffs(g.as_expr().subs(x, h.as_expr())))
        pieces = general.decompose(f)
        assert [q.degree() for q in pieces] == [g.degree(), h.degree()] or len(pieces) > 2, (g, h)


def test_composition_with_a_de_moivre_layer():
    inner = general.dickson(7, sp.Integer(2)).as_expr()
    part = one(coeffs(inner**2 - 3 * inner + 5))
    assert part.verdict == "solvable" and part.method == "tower"
    assert any("De Moivre" in s["body"] for s in part.steps)


def test_reciprocal_polynomials():
    part = one(coeffs(x**7 * ((x + 1 / x) ** 7 - 2)))
    assert part.verdict == "solvable" and part.method == "reciprocal" and part.links[0]["coeffs"] == ["1", "0", "0", "0", "0", "0", "0", "-2"]
    part = one(coeffs(x**7 * ((x + 1 / x) ** 7 - (x + 1 / x) - 1)))
    assert part.verdict == "unsolvable" and part.method == "reciprocal"
    part = one(coeffs(x**11 * ((x + 3 / x) ** 11 - 4 * (x + 3 / x) + 2)))
    assert part.degree == 22 and part.verdict == "unsolvable"
    part = one(coeffs(x**11 * ((x - 2 / x) ** 11 - 2)))
    assert part.degree == 22 and part.verdict == "solvable"


def test_imprimitive_groups_without_a_composition_are_undecided():
    c = sp.Poly(sp.minimal_polynomial(sp.root(2, 4) + sp.root(3, 3), x), x).all_coeffs()
    part = one(c)
    assert part.degree == 12 and part.verdict == "undecided" and part.method == "none"
    assert not part.evidence["primitive"] and part.evidence["types"]
    assert "blocks" in part.summary


def test_non_monic_and_rational_coefficients():
    assert one(coeffs("3*x**11 - 6*x + 2")).group["name"] == "S11"
    res = solve(["1/2"] + ["0"] * 10 + ["-1/3", "5"])
    assert res.verdict == "unsolvable" and res.parts[0].group["name"] == "S12"
    assert solve(["2.5"] + ["0"] * 10 + ["-5"]).verdict == "solvable"


def test_reducible_polynomials():
    res = solve(coeffs("(x**6 - 2)*(x**7 - x - 1)"))
    assert not res.irreducible and res.verdict == "unsolvable" and res.solvable is False
    assert [(p.degree, p.verdict, p.group["name"]) for p in res.parts] == [(6, "solvable", "D6"), (7, "unsolvable", "S7")]
    res = solve(coeffs("(x**11 - 2)*(x**2 + 1)*x**3"))
    assert res.verdict == "solvable" and [m for _, m in res.factors] == [3, 1, 1] and len(res.numeric_roots) == 16
    res = solve([int(v) for v in sp.Poly(sp.Poly(F110, x) * sp.Poly(coeffs("x**3 - 2"), x), x).all_coeffs()])
    assert res.verdict == "undecided" and res.solvable is None
    res = solve([int(v) for v in sp.Poly(sp.Poly(F110, x) * sp.Poly(coeffs("x**5 - x - 1"), x), x).all_coeffs()])
    assert res.verdict == "unsolvable"                           # one unsolvable factor settles it
    res = solve(coeffs("x**12 - 3*x**6 + 1"))
    assert res.verdict == "solvable" and res.real_root_count == 4 and len(res.parts) == 2


def test_roots_and_real_root_counts():
    res = solve([1] + [0] * 10 + [-2])
    assert res.real_root_count == 1 and len(res.numeric_roots) == 11
    assert all(abs(complex(v) ** 11 - 2) < 1e-12 for v in res.numeric_roots)
    assert solve(periods(67, 11)).real_root_count == 11
    assert solve([1] + [0] * 58 + [-1, -1]).real_root_count == 2


def test_errors_and_command_line():
    with pytest.raises(ValueError):
        general.solve_general(["1"] * 11)                        # degree 10 belongs to decic.py
    with pytest.raises(ValueError):
        general.solve_general(["1"] * 62)
    with pytest.raises(ValueError):
        general.solve_general(["0"] + ["1"] * 11)
    with pytest.raises(ValueError):
        general.solve_general(["1"] * 11 + ["x"])
    out = subprocess.run([sys.executable, str(BASE / "general.py")] + [str(v) for v in D11], capture_output=True, text=True)
    assert out.returncode == 0 and "SOLVABLE" in out.stdout and "D11" in out.stdout
    out = subprocess.run([sys.executable, str(BASE / "general.py"), "1", "2"], capture_output=True, text=True)
    assert out.returncode == 2


# --------------------------------------------------------------------------
# The web API
# --------------------------------------------------------------------------
@pytest.fixture(scope="module")
def client():
    webapp.app.config["TESTING"] = True
    return webapp.app.test_client()


def post(client, c):
    r = client.post("/api/solve", json={"coeffs": [str(v) for v in c]})
    assert r.status_code == 200, r.get_data(as_text=True)
    return r.get_json()


def test_api_general_results(client):
    d = post(client, [1] + [0] * 10 + [-1, -1])
    assert d["kind"] == "general" and d["verdict"] == "unsolvable" and d["solvable"] is False
    assert d["group"]["latex"] == "S_{12}" and d["proof"]["heading"] == "Proof of insolvability"
    assert d["proof"]["facts"] == {"real": 2, "nonreal": 10, "order": None} and len(d["numeric"]) == 12
    assert d["details"]["rows"][0] == {"label": "Argument used", "text": "cycle types and Jordan's theorem"}

    d = post(client, D11)
    assert d["verdict"] == "solvable" and d["solvable"] is True and d["group"]["name"] == "D11" and d["group"]["order"] == "22"
    assert d["proof"]["heading"] == "Proof of solvability" and [bool(i.get("tex")) for i in d["recipe"]] == [False, True, False]

    d = post(client, F110)
    assert d["verdict"] == "undecided" and d["solvable"] is None and d["group"] is None
    assert d["proof"]["heading"] == "What the tests show" and d["evidence"]["types"][0]["count"] > 20
    assert {"label": "Primes used", "text": f"{d['evidence']['primes']}, up to {d['evidence']['largest_prime']}"} in d["details"]["rows"]

    d = post(client, coeffs("(x**3 - 2)**4 - 3*(x**3 - 2) + 1"))
    assert d["verdict"] == "solvable" and d["links"][0]["coeffs"] == ["1", "-8", "24", "-35", "23"]
    assert any(r"\sqrt[3]{y_0}" in item.get("tex", "") for item in d["recipe"])


def test_api_reducible_general_results(client):
    d = post(client, coeffs("(x**6 - 2)*(x**7 - x - 1)**2"))
    assert d["kind"] == "general" and d["verdict"] == "unsolvable" and not d["irreducible"] and d["group"] is None
    assert [(q["degree"], q["multiplicity"], q["verdict"], q["group"]) for q in d["parts"]] == [
        (6, 1, "solvable", "D_6"), (7, 2, "unsolvable", "S_7")]
    assert d["parts"][1]["coeffs"] == ["1", "0", "0", "0", "0", "0", "-1", "-1"]
    assert [s["title"] for s in d["proof"]["steps"]] == [
        "Factorisation", "The factor of degree 6: solvable by radicals", "The factor of degree 7: not solvable by radicals", "Conclusion"]
    assert len(d["numeric"]) == 20 and d["details"]["rows"][0]["text"] == "6, 7 (×2)"

    d = post(client, coeffs("(x**11 - 2)*(x + 1)"))
    assert d["verdict"] == "solvable" and "every factor is solvable" in d["summary"]


def test_api_limits(client):
    r = client.post("/api/solve", json={"coeffs": ["1"] * 61})
    assert r.status_code == 200 and r.get_json()["degree"] == 60
    r = client.post("/api/solve", json={"coeffs": ["1"] * 62})
    assert r.status_code == 400 and "degree 1 to 60" in r.get_json()["error"]
    r = client.post("/api/formats", json={"coeffs": ["1"] + ["0"] * 19 + ["-1", "-1"], "digits": 30})
    assert r.status_code == 400 and "up to degree 20" in r.get_json()["error"]
    r = client.post("/api/formats", json={"coeffs": ["1"] + ["0"] * 10 + ["-2"], "digits": 30})
    assert r.status_code == 200 and len(r.get_json()["roots"]) == 11
    assert client.post("/api/prove", json={"coeffs": ["1"] + ["0"] * 10 + ["-2"]}).get_json()["status"] == "not_applicable"


def test_every_example_chip_gets_the_verdict_its_tag_promises(client):
    node = __import__("shutil").which("node")
    if node is None:
        pytest.skip("Node.js is not installed")
    script = r"""
      const fs = require("fs"); global.window = {};
      eval(fs.readFileSync(process.argv[1] + "/static/parser.js", "utf8"));
      const src = fs.readFileSync(process.argv[1] + "/static/app.js", "utf8");
      const block = src.slice(src.indexOf("    11: [{ text:"), src.indexOf("  const FULL_DEGREE"));
      const out = [];
      for (const m of block.matchAll(/\{ text: "([^"]+)", tag: "([^"]+)" \}/g)) out.push([m[2], window.PolyParser.parse(m[1]).coeffs]);
      console.log(JSON.stringify(out));
    """
    chips = json.loads(subprocess.run([node, "-e", script, str(BASE)], capture_output=True, text=True, check=True).stdout)
    assert len(chips) == 18
    expected = {"pure": "solvable", "cosines": "solvable", "D₁₁": "solvable", "De Moivre": "solvable", "cyclotomic": "solvable",
                "S₁₁": "unsolvable", "S₁₂": "unsolvable", "S₄₀": "unsolvable", "M₁₁": "unsolvable", "undecided": "undecided"}
    seen = {}
    for tag, c in chips:
        d = post(client, c)
        assert d["degree"] >= 11 and d["kind"] == "general"
        seen.setdefault(tag, []).append(d["verdict"])
        if tag in expected:
            assert d["verdict"] == expected[tag], tag
        if tag.startswith("S"):
            assert d["group"]["name"] == tag.translate(str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789"))
    assert sorted(seen["composition"]) == ["solvable", "solvable", "unsolvable"]
    assert sorted(seen["reciprocal"]) == ["solvable", "unsolvable"] and sorted(seen["reducible"]) == ["solvable", "unsolvable"]

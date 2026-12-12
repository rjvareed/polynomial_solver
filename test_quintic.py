"""Tests for quintic.py.  Run with:  .venv/bin/python -m pytest -q"""
import random

import pytest
import sympy as sp
from sympy.polys.numberfields.galoisgroups import galois_group

import quintic
from quintic import solve_quintic, report, prove

x = sp.Symbol("x")


def sympy_group(coeffs):
    name, _ = galois_group(sp.Poly(coeffs, x, domain="QQ"), by_name=True)
    return {"M20": "F20"}.get(name.name, name.name)


def check_roots(res, tol=1e-40):
    """Every radical expression must be a root of f, and together they must be all roots."""
    f = res.poly.as_expr()
    lc = res.poly.LC()
    assert len(res.roots) == 5
    for r in res.roots:
        scale = 1 + max(abs(sp.N(c)) for c in res.coeffs) * (1 + abs(sp.N(r))) ** 5
        assert abs(sp.N(f.subs(x, r), 80)) < tol * scale
    # product (x - r_i) reproduces f numerically
    probe = sp.Rational(7, 3)
    lhs = sp.N(lc * sp.Mul(*[(probe - r) for r in res.roots]), 60)
    assert abs(lhs - f.subs(x, probe)) < 1e-30 * (1 + abs(f.subs(x, probe)))


def poly_coeffs(expr):
    return sp.Poly(expr, x, domain="QQ").all_coeffs()


# ---------------------------------------------------------------- classics
@pytest.mark.parametrize("coeffs, group", [
    ([1, 0, 0, 0, 0, -2], "F20"),
    ([1, 0, 0, 0, 15, 12], "F20"),
    ([1, 0, 0, 0, -5, 12], "D5"),
    ([1, 0, 0, 0, 20, 32], "D5"),
    ([1, 0, 0, 0, 11, 44], "D5"),
    ([1, 1, -4, -3, 3, 1], "C5"),
    ([1, 0, -10, 0, 20, 1], "F20"),      # de Moivre quintics x^5 + 5a x^3 + 5a^2 x + b
    ([1, 0, 5, 0, 5, -3], "F20"),
])
def test_solvable_classics(coeffs, group):
    res = solve_quintic(coeffs)
    assert res.irreducible and res.solvable
    assert res.galois_group == sympy_group(coeffs)
    if group:
        assert res.galois_group == group
    check_roots(res)


@pytest.mark.parametrize("coeffs, group", [
    ([1, 0, 0, 0, -1, -1], "S5"),
    ([1, 0, 0, 0, -4, 2], "S5"),
    ([1, 0, 0, 0, 20, 16], "A5"),
    ([3, -2, 0, 7, 1, 5], None),
])
def test_unsolvable(coeffs, group):
    res = solve_quintic(coeffs)
    assert res.irreducible and not res.solvable and res.roots is None
    assert res.galois_group == sympy_group(coeffs)
    if group:
        assert res.galois_group == group


def test_known_closed_form():
    # x^5 + 15x + 12: the classical four-fifth-roots expression
    res = solve_quintic([1, 0, 0, 0, 15, 12])
    s10 = sp.sqrt(10)
    known = (sp.real_root((-75 + 21 * s10) / 125, 5) + sp.real_root((-75 - 21 * s10) / 125, 5)
             + sp.real_root((225 + 72 * s10) / 125, 5) + sp.real_root((225 - 72 * s10) / 125, 5))
    assert abs(sp.N(res.roots[0] - known, 50)) < 1e-45
    assert all(t.k == 0 for t in res.terms)          # real radicals only
    assert res.roots[0].is_real is not False
    assert prove(res, timeout=120) is True           # exact, not just numerical


def test_pure_radical_is_fully_simplified():
    res = solve_quintic([1, 0, 0, 0, 0, -64])        # x^5 = 64 = 2^5 * 2
    assert res.roots[0] == 2 * sp.root(2, 5)
    res = solve_quintic([32, 0, 0, 0, 0, -3])        # x = 3^(1/5) / 2
    assert res.roots[0] == sp.root(3, 5) / 2


# ---------------------------------------------------------------- resolvent
@pytest.mark.parametrize("a, b", [(1, 1), (-5, 12), (15, 12), (7, -3), (-2, 9)])
def test_resolvent_matches_dummit(a, b):
    """For x^5 + a x + b Dummit's f20 is
    X^6 + 8aX^5 + 40a^2X^4 + 160a^3X^3 + 400a^4X^2 + (512a^5 - 3125b^4)X + (256a^6 - 9375ab^4)."""
    res = solve_quintic([1, 0, 0, 0, a, b])
    if not res.irreducible:
        pytest.skip("reducible")
    expected = [1, 8 * a, 40 * a**2, 160 * a**3, 400 * a**4,
                512 * a**5 - 3125 * b**4, 256 * a**6 - 9375 * a * b**4]
    assert res.resolvent.all_coeffs() == expected


def test_tschirnhaus_fallback_gives_same_answer(monkeypatch):
    """Force the code path used when the plain resolvent has a repeated rational root."""
    base = {tuple(c): solve_quintic(c) for c in ([1, 0, 0, 0, -5, 12], [1, 1, -4, -3, 3, 1], [1, 0, 0, 0, -1, -1])}
    monkeypatch.setattr(quintic, "_PHIS", quintic._PHIS[2:])
    for c, ref in base.items():
        res = solve_quintic(list(c))
        assert res.solvable == ref.solvable and res.galois_group == ref.galois_group
        if res.solvable:
            check_roots(res)


# ---------------------------------------------------------------- families
def test_spearman_williams_family():
    """x^5 + ax + b is solvable for a = 3125 nu mu^4 / ((nu-1)^4 (nu^2 - 6 nu + 25)), b = a mu."""
    seen = 0
    for nu, mu in [(-1, 1), (2, 1), (3, 2), (sp.Rational(1, 2), 1), (-2, 3), (5, 1), (sp.Rational(-3, 2), 2), (4, -1)]:
        nu, mu = sp.Rational(nu), sp.Rational(mu)
        a = 3125 * nu * mu**4 / ((nu - 1) ** 4 * (nu**2 - 6 * nu + 25))
        coeffs = [1, 0, 0, 0, a, a * mu]
        res = solve_quintic(coeffs)
        if not res.irreducible:
            continue
        seen += 1
        assert res.solvable, coeffs
        assert res.galois_group == sympy_group(coeffs)
        check_roots(res)
    assert seen >= 5


@pytest.mark.parametrize("n", [-3, -2, -1, 0, 1, 2, 3])
def test_lehmer_cyclic_quintics(n):
    coeffs = [1, n**2, -(2 * n**3 + 6 * n**2 + 10 * n + 10), n**4 + 5 * n**3 + 11 * n**2 + 15 * n + 5,
              n**3 + 4 * n**2 + 10 * n + 10, 1]
    res = solve_quintic(coeffs)
    assert res.irreducible and res.solvable and res.galois_group == "C5"
    assert res.real_root_count == 5
    check_roots(res)


@pytest.mark.parametrize("a", [2, 3, -7, 12, sp.Rational(5, 3), sp.Rational(-9, 16), 1000003])
def test_pure_quintics(a):
    res = solve_quintic([1, 0, 0, 0, 0, -a])
    assert res.solvable and res.galois_group == "F20"
    check_roots(res)


SOLVABLE_SEEDS = [x**5 - 2, x**5 + 15 * x + 12, x**5 - 5 * x + 12, x**5 + x**4 - 4 * x**3 - 3 * x**2 + 3 * x + 1,
                  x**5 + 20 * x + 32, x**5 - 3]


@pytest.mark.parametrize("seed", range(len(SOLVABLE_SEEDS)))
@pytest.mark.parametrize("sub", [2 * x + 1, x / 3 - 2, sp.Rational(5, 7) * x + sp.Rational(1, 2)])
def test_affine_substitutions(seed, sub):
    """Non-monic and rational coefficients; group and solvability are invariant."""
    f = sp.expand(SOLVABLE_SEEDS[seed].subs(x, sub))
    coeffs = poly_coeffs(f)
    res = solve_quintic(coeffs)
    ref = solve_quintic(poly_coeffs(SOLVABLE_SEEDS[seed]))
    assert res.solvable and res.galois_group == ref.galois_group
    check_roots(res)


@pytest.mark.parametrize("seed", range(len(SOLVABLE_SEEDS)))
@pytest.mark.parametrize("tsch", [x**2 + x, 2 * x**3 - x + 1, x**4 - x**2 + 3])
def test_tschirnhaus_images_stay_solvable(seed, tsch):
    """The minimal polynomial of g(alpha) has the same splitting field: dense solvable quintics."""
    y = sp.Symbol("y")
    g = sp.Poly(sp.resultant(SOLVABLE_SEEDS[seed], y - tsch, x), y)
    coeffs = g.all_coeffs()
    if not g.is_irreducible:
        pytest.skip("degenerate transformation")
    res = solve_quintic(coeffs)
    ref = solve_quintic(poly_coeffs(SOLVABLE_SEEDS[seed]))
    assert res.solvable and res.galois_group == ref.galois_group
    check_roots(res)


def test_random_quintics_against_sympy():
    rng = random.Random(20261207)
    counts = {}
    for _ in range(120):
        coeffs = [rng.choice([1, 1, 1, 2, -3])] + [rng.randint(-6, 6) for _ in range(5)]
        res = solve_quintic(coeffs)
        if not res.irreducible:
            assert res.solvable
            check_roots(res, tol=1e-20)
            counts["reducible"] = counts.get("reducible", 0) + 1
            continue
        g = sympy_group(coeffs)
        assert res.galois_group == g, coeffs
        assert res.solvable == (g in ("C5", "D5", "F20")), coeffs
        counts[g] = counts.get(g, 0) + 1
    assert counts.get("S5", 0) > 50 and counts.get("reducible", 0) > 5


# ---------------------------------------------------------------- reducible
@pytest.mark.parametrize("expr", [
    (x - 1) ** 5, x**5 - 1, x**5 - 2 * x**3, (x**2 + 1) * (x**3 - 2), (x**2 - 2) * (x**3 - 3 * x + 1),
    (x + 3) * (x**4 - 10 * x**2 + 1), (x - 2) * (x**4 + x + 1), (2 * x - 1) * (x**2 + x + 1) ** 2,
])
def test_reducible(expr):
    res = solve_quintic(poly_coeffs(sp.expand(expr)))
    assert not res.irreducible and res.solvable and res.galois_group is None
    check_roots(res, tol=1e-25)


# ---------------------------------------------------------------- interface
def test_input_forms_and_errors():
    a = solve_quintic(["1", "0", "0", "0", "-5", "12"])
    b = solve_quintic([sp.Rational(1, 2), 0, 0, 0, sp.Rational(-5, 2), 6])
    c = solve_quintic(["0.5", "0", "0", "0", "-2.5", "6"])
    assert a.galois_group == b.galois_group == c.galois_group == "D5"
    assert sp.N(a.roots[0] - b.roots[0], 30) == 0 or abs(sp.N(a.roots[0] - b.roots[0], 30)) < 1e-25
    with pytest.raises(ValueError):
        solve_quintic([0, 1, 2, 3, 4, 5])
    with pytest.raises(ValueError):
        solve_quintic([1, 2, 3])
    with pytest.raises(ValueError):
        solve_quintic([1, 0, 0, 0, "pi", 1])


@pytest.mark.parametrize("style", ["pretty", "plain", "latex"])
def test_report_and_cli(style, capsys):
    for coeffs in ([1, 0, 0, 0, 15, 12], [1, 1, -4, -3, 3, 1], [1, 0, 0, 0, -1, -1], [1, 0, 0, 0, 0, -1]):
        text = report(solve_quintic(coeffs), style=style, verbose=True, expand_all=True)
        assert "SOLVABLE BY RADICALS" in text
    assert quintic.main(["1", "0", "0", "0", "-5", "-1/3", "--format", style]) == 0
    assert quintic.main(["2", "0", "0", "0", "0", "-1/3", "--cross-check", "--format", style]) == 0
    assert "YES" in capsys.readouterr().out


def test_large_coefficients():
    f = sp.expand((x**5 - 5 * x + 12).subs(x, 37 * x - 1234))
    res = solve_quintic(poly_coeffs(f))
    assert res.solvable and res.galois_group == "D5"
    check_roots(res)
    res = solve_quintic([1, 0, 0, 0, 0, -(10**40 + 1)])
    assert res.solvable and res.galois_group == "F20"

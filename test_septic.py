"""Tests for septic.py and its web integration.  Run with:  .venv/bin/python -m pytest -q test_septic.py

SymPy's galois_group stops at degree 6, so group names are validated here
against the statistics of factor degrees modulo primes: by Chebotarev's
theorem the cycle types must occur with the frequencies they have in the group."""
import random
from collections import Counter

import pytest
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

import app as webapp
import proof
import septic
from septic import GROUPS, solve_septic

x = sp.Symbol("x")

EXAMPLES = {
    "C7": [1, 1, -12, -7, 28, 14, -9, 1],
    "D7": [1, 1, -1, -1, -1, 1, 2, -1],
    "F21": [1, 0, -14, 0, 56, 0, -56, 22],
    "F42": [1, 0, 0, 0, 0, 0, 0, -2],
    "PSL32": [1, 0, 0, 0, 0, 0, -7, 3],
    "A7": [1, 2, 0, -2, -2, 2, 2, -2],
    "S7": [1, 0, 0, 0, 0, 0, -1, -1],
}
MORE = {"D7": [1, 2, -1, -1, 1, -1, -1, 1], "F21": [1, 0, -8, -2, 16, 6, -6, -2], "PSL32": [1, 2, 0, -2, -2, -2, 0, 2],
        "A7": [1, 2, 0, 0, 0, 0, 2, -2], "F42": [1, 0, 0, 0, 0, 0, 0, 3]}
STANDARD = {"C7": [[1, 2, 3, 4, 5, 6, 0]], "D7": [[1, 2, 3, 4, 5, 6, 0], [0, 6, 5, 4, 3, 2, 1]],
            "F21": [[1, 2, 3, 4, 5, 6, 0], [0, 2, 4, 6, 1, 3, 5]], "F42": [[1, 2, 3, 4, 5, 6, 0], [0, 3, 6, 2, 5, 1, 4]],
            "A7": [[1, 2, 3, 4, 5, 6, 0], [1, 2, 0, 3, 4, 5, 6]], "S7": [[1, 2, 3, 4, 5, 6, 0], [1, 0, 2, 3, 4, 5, 6]]}


def cycle_type(g):
    seen, out = set(), []
    for i in range(len(g)):
        if i in seen:
            continue
        n, j = 0, i
        while j not in seen:
            seen.add(j)
            j = g[j]
            n += 1
        out.append(n)
    return tuple(sorted(out, reverse=True))


def expected_distribution(name):
    gens = STANDARD.get(name) or [list(g) for g in septic._psl_generators()]
    elements = septic._closure([tuple(g) for g in gens], limit=6000)
    assert len(elements) == GROUPS[name]["order"]
    counts = Counter(cycle_type(e) for e in elements)
    return {k: v / len(elements) for k, v in counts.items()}


def observed_distribution(a, limit=9000):
    disc = int(sp.Poly(a, x).discriminant())
    counts, n = Counter(), 0
    for p in sp.primerange(2, limit):
        if disc % p == 0 or a[0] % p == 0:
            continue
        pat = septic.cycle_pattern(a, p)
        if pat:
            counts[pat] += 1
            n += 1
    return {k: v / n for k, v in counts.items()}


def test_tables():
    assert len(GROUPS) == 7 and sorted(g["t"] for g in GROUPS.values()) == list(range(1, 8))
    assert {n for n, g in GROUPS.items() if g["solvable"]} == {"C7", "D7", "F21", "F42"}
    assert len(septic._ORDERINGS) == 120 and len(septic._fano_systems()) == 30
    assert len(septic._closure([tuple(g) for g in septic._psl_generators()])) == 168
    assert set(expected_distribution("F42")) == septic.AGL_TYPES and set(expected_distribution("PSL32")) == septic.PSL_TYPES
    for line_a in septic.FANO:                                  # a projective plane: two lines meet in one point
        for line_b in septic.FANO:
            assert line_a == line_b or len(set(line_a) & set(line_b)) == 1


@pytest.mark.parametrize("name", sorted(EXAMPLES))
def test_group_names_match_prime_statistics(name):
    coeffs = EXAMPLES[name]
    res = solve_septic(coeffs)
    assert res.irreducible and res.galois_group == name and res.solvable == GROUPS[name]["solvable"]
    exp, obs = expected_distribution(name), observed_distribution(coeffs)
    assert set(obs) <= set(exp), "a cycle type occurred that the named group does not contain"
    assert max(abs(obs.get(k, 0) - v) for k, v in exp.items()) < 0.03
    if name in ("C7", "D7", "F21", "F42"):                      # and every type of the group shows up
        assert set(obs) == set(exp)


@pytest.mark.parametrize("name", sorted(MORE))
def test_more_examples(name):
    res = solve_septic(MORE[name])
    assert res.galois_group == name
    obs = observed_distribution(MORE[name], limit=3000)
    assert set(obs) <= set(expected_distribution(name))


def test_certificates():
    for name, coeffs in EXAMPLES.items():
        res = solve_septic(coeffs)
        disc = int(sp.Poly(coeffs, x).discriminant())
        if res.solvable:
            assert res.outside is None and res.resolvent_root is not None
            assert 7 * res.quotient_order == GROUPS[name]["order"]
            assert all(f.degree() == res.quotient_order for f, _ in res.quotient_poly.factor_list()[1])
            assert res.real_root_count in (1, 7)
        else:
            p, pat = res.outside
            assert disc % p != 0 and pat not in septic.AGL_TYPES
            degrees = tuple(sorted((f.degree() for f, _ in sp.Poly(coeffs, x, modulus=p).factor_list()[1]), reverse=True))
            assert degrees == pat
    assert solve_septic(EXAMPLES["PSL32"]).fano_value is not None
    a7 = solve_septic(EXAMPLES["A7"])
    assert a7.not_psl is not None and a7.not_psl[1] not in septic.PSL_TYPES


@pytest.mark.parametrize("name", sorted(EXAMPLES))
def test_group_action(name):
    res = solve_septic(EXAMPLES[name])
    action = res.action
    G = PermutationGroup([Permutation(g, size=7) for g in action["generators"]])
    assert G.order() == GROUPS[name]["order"] and G.is_transitive() and G.is_solvable == GROUPS[name]["solvable"]
    nums = [complex(sp.N(v, 30)) for v in res.numeric_roots]
    conj = [min(range(7), key=lambda j: abs(nums[j] - nums[i].conjugate())) for i in range(7)]
    assert G.contains(Permutation(conj, size=7))                # complex conjugation is always a Galois symmetry
    if res.solvable:
        assert len(action["elements"]) == G.order()
        # every element is an affine map i -> a i + b on the heptagonal numbering
        for e in action["elements"]:
            b, a_mul = e[0], (e[1] - e[0]) % 7
            assert a_mul != 0 and all(e[i] == (a_mul * i + b) % 7 for i in range(7))
        # the invariant theta really is the rational number found, in this numbering
        lead = int(sp.Poly(EXAMPLES[name], x).LC())
        y = [sp.N(v, 30) * lead for v in res.numeric_roots]
        theta = sum(y[i] ** 2 * sum(y[(i + k) % 7] * y[(i - k) % 7] for k in (1, 2, 3)) for i in range(7))
        assert abs(sp.N(theta - res.resolvent_root, 30)) < 1e-15
    if name == "PSL32":
        lines = {frozenset(line) for line in res.fano_lines}
        assert len(lines) == 7 and all(len(a & b) == 1 for a in lines for b in lines if a != b)
        for g in action["generators"]:
            assert {frozenset(g[i] for i in line) for line in lines} == lines
        home = action["home"]                                   # the layout turns the lines into {v, v+1, v+3}
        assert {frozenset(home[i] for i in line) for line in lines} == {frozenset(line) for line in septic.FANO}


def test_non_monic_and_rational_coefficients():
    assert solve_septic([3, 0, 0, 0, 0, 0, 0, -6]).galois_group == "F42"
    assert solve_septic(["1/2", 0, 0, 0, 0, 0, "-7/2", "3/2"]).galois_group == "PSL32"
    f = sp.Poly(sp.expand((x**7 - 7 * x + 3).subs(x, 2 * x - 1)), x)
    assert solve_septic(f.all_coeffs()).galois_group == "PSL32"
    g = sp.Poly(sp.expand(sp.Poly(EXAMPLES["D7"], x).as_expr().subs(x, x / 3 + 1) * 3**7), x)
    assert solve_septic(g.all_coeffs()).galois_group == "D7"


def test_random_septics():
    rng = random.Random(71)
    seen = Counter()
    for _ in range(120):
        coeffs = [rng.choice([1, 1, 2, -3])] + [rng.randint(-5, 5) for _ in range(7)]
        res = solve_septic(coeffs)
        if res.irreducible:
            seen[res.galois_group] += 1
            disc = int(sp.Poly(proof.integer_model(res.coeffs), x).discriminant())
            assert (res.galois_group in ("C7", "F21", "PSL32", "A7")) == (disc > 0 and sp.sqrt(disc).is_Integer)
        else:
            seen["reducible"] += 1
    assert seen["S7"] > 80 and seen["reducible"] > 5


@pytest.mark.parametrize("expr, solvable, exact", [
    (x**7 - 1, True, 7), ((x - 1) * (x**6 - 2), True, 7), (x * (x**6 - x - 1), False, 1), ((x**2 + 1) * (x**5 - 2), True, 7),
    ((x**2 - 2) * (x**5 - x - 1), False, 2), ((x**3 - 2) * (x**4 + x + 1), True, 7), ((x - 1) ** 7, True, 7),
])
def test_reducible_septics(expr, solvable, exact):
    res = solve_septic(sp.Poly(sp.expand(expr), x).all_coeffs())
    assert not res.irreducible and res.solvable == solvable and res.galois_group is None and len(res.numeric_roots) == 7
    roots = [r for r, m in res.roots for _ in range(m)]
    assert len(roots) == exact
    f = sp.expand(expr)
    for r in roots:
        assert abs(sp.N(f.subs(x, sp.N(r, 50)), 30)) < 1e-18


def test_errors_and_cli(capsys):
    with pytest.raises(ValueError):
        solve_septic([0, 1, 2, 3, 4, 5, 6, 7])
    with pytest.raises(ValueError):
        solve_septic([1, 2, 3])
    assert septic.main(["1", "0", "0", "0", "0", "0", "0", "-2"]) == 0
    assert septic.main(["1", "0", "0", "0", "0", "0", "-1", "-1/2"]) == 0
    out = capsys.readouterr().out
    assert "F42 (7T4)" in out and "SOLVABLE BY RADICALS: YES" in out and "SOLVABLE BY RADICALS: NO" in out
    assert "rho3 = 2**(1/7)" in out


# ------------------------------------------------------------------ proofs
def test_septic_proofs():
    def steps(c):
        return proof.build_septic_proof(solve_septic(c))
    for name, coeffs in EXAMPLES.items():
        p = steps(coeffs)
        titles = [s["title"] for s in p["steps"]]
        assert p["heading"] == ("Proof of solvability" if GROUPS[name]["solvable"] else "Proof of insolvability")
        assert titles[0].startswith("Irreducibility") and titles[-1] == "Conclusion"
        assert all(s["body"].count("$") % 2 == 0 for s in p["steps"])
        assert p["facts"]["order"] == GROUPS[name]["order"] and p["facts"]["real"] + p["facts"]["nonreal"] == 7
        if GROUPS[name]["solvable"]:
            assert "The degree-120 resolvent has a rational root" in titles
            assert f"The group has order {GROUPS[name]['order']}" in titles
        else:
            assert "No solvable group of degree 7 contains such an element" in titles
    psl = [s for s in steps(EXAMPLES["PSL32"])["steps"] if s["title"] == "Which group it is"][0]["body"]
    assert "Fano plane" in psl and "PSL" in psl
    assert "Complex conjugation fixes several roots" in [s["title"] for s in steps(EXAMPLES["A7"])["steps"]]
    five_real = steps([1, 0, -7, 0, 14, 0, -7, 1][:8])            # check a case decided by a prime instead
    assert five_real["steps"][-1]["title"] == "Conclusion"
    assert [s["title"] for s in steps([1, 0, 0, 0, 0, -1, -1, 0])["steps"]][1] == "The factor of degree 6"


# ------------------------------------------------------------------ web
@pytest.fixture()
def client():
    return webapp.app.test_client()


def test_api_septic(client):
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "0", "0", "0", "-2"]}).get_json()
    assert d["ok"] and d["degree"] == 7 and d["kind"] == "septic" and d["solvable"] and d["group"]["name"] == "F42"
    assert len(d["numeric"]) == 7 and d["action"]["order"] == 42 and len(d["action"]["elements"]) == 42
    assert len(d["action"]["edges"]) == 7 and d["action"]["factors"] == ["C_2", "C_3", "C_7"] and d["details"]["rows"]
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "0", "0", "-7", "3"]}).get_json()
    assert d["kind"] == "unsolvable" and d["group"]["name"] == "PSL32" and len(d["action"]["lines"]) == 7
    assert sorted(d["action"]["home"]) == list(range(7)) and d["action"]["elements"] is None
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "0", "-1", "-1", "0"]}).get_json()
    assert d["kind"] == "reducible" and not d["solvable"] and d["unsolved"]["group"] == "S_6" and "action" not in d
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "0", "0", "0", "-1"]}).get_json()
    assert d["kind"] == "reducible" and d["solvable"] and len(d["roots"]) == 7
    assert client.post("/api/solve", json={"coeffs": ["0"] + ["1"] * 7}).status_code == 400
    assert client.post("/api/solve", json={"coeffs": ["1"] * 62}).status_code == 400
    f = client.post("/api/formats", json={"coeffs": ["1", "0", "0", "0", "0", "0", "-7", "3"], "digits": 40}).get_json()
    assert f["ok"] and len(f["roots"]) == 7 and sum(1 for r in f["roots"] if r["real"]) == 3
    assert client.post("/api/prove", json={"coeffs": ["1", "0", "0", "0", "0", "0", "0", "-2"]}).get_json()["status"] == "not_applicable"


# ------------------------------------------------------------------ radical formulas (stage 2)
import itertools


def check_radicals(res, places=1e-22):
    """The seven written-out expressions are roots of f, and all of them."""
    f = res.poly.as_expr()
    scale = 1 + max(abs(sp.N(c)) for c in res.coeffs)
    assert len(res.radical_roots) == 7
    values = [sp.N(e, 60) for e in res.radical_roots]
    for v, numeric in zip(values, res.numeric_roots):
        assert abs(sp.N(f.subs(x, v), 40)) < places * scale * (1 + abs(v)) ** 7
        assert abs(v - numeric) < 1e-20                          # and in the same order as the listed roots
    probe = sp.Rational(5, 3)
    lhs = sp.N(res.poly.LC() * sp.Mul(*[(probe - v) for v in values]), 40)
    assert abs(lhs - f.subs(x, probe)) < 1e-25 * (1 + abs(f.subs(x, probe)))


@pytest.mark.parametrize("name", ["C7", "D7", "F21", "F42"])
def test_radical_formula_for_each_solvable_group(name):
    for coeffs in (EXAMPLES[name], MORE.get(name)):
        if coeffs is None:
            continue
        res = solve_septic(coeffs)
        assert res.solvable and res.terms and res.constant == sp.Rational(-coeffs[1], 7 * coeffs[0])
        check_radicals(res)
        if res.real_root_count == 1:                             # real seventh roots only for the real root
            assert all(t["k"] == 0 for t in res.terms)
            assert abs(sp.im(sp.N(res.radical_roots[0], 40))) < 1e-30
        for sym, expr in res.where:                              # the w_k are the roots of the stated cubic
            assert abs(sp.N(res.cubic.as_expr().subs(sp.Symbol("t"), sp.N(expr, 50)), 30)) < 1e-25
        assert (res.cubic is None) == (res.where == [])


def test_known_closed_forms():
    res = solve_septic([1, 0, 0, 0, 0, 0, 0, -2])
    assert len(res.terms) == 1 and res.radical_roots[0] == sp.root(2, 7)
    res = solve_septic([1, 0, 0, 0, 0, 0, 0, -128 * 3])          # x^7 = 2^7 * 3
    assert abs(sp.N(res.radical_roots[0] - 2 * sp.root(3, 7), 40)) < 1e-30
    # Dickson septic: x = u + v with uv = 1, u^7 + v^7 = 3
    res = solve_septic([1, 0, -7, 0, 14, 0, -7, -3])
    known = sp.root((3 + sp.sqrt(5)) / 2, 7) + sp.root((3 - sp.sqrt(5)) / 2, 7)
    assert len(res.terms) == 2 and abs(sp.N(res.radical_roots[0] - known, 40)) < 1e-30
    assert {sp.simplify(t["radicand"]) for t in res.terms} == {(3 + sp.sqrt(5)) / 2, (3 - sp.sqrt(5)) / 2}


def test_paired_resolvents_multiply_to_a_cubic_root():
    """rho_j * rho_(7-j) is one of the w_k (or rational): the relation the formula is built on."""
    res = solve_septic(EXAMPLES["D7"])
    rho = {t["j"]: sp.N(t["coeff"] * sp.root(t["full"], 7), 50) for t in res.terms}
    w = [sp.N(expr, 50) for _, expr in res.where]
    for j in (1, 2, 3):
        product = rho[j] * rho[7 - j]
        assert min(abs(product - v) for v in w) < 1e-30


def test_dickson_family():
    for a, b in itertools.product(range(-2, 3), range(-3, 4)):
        coeffs = [1, 0, -7 * a, 0, 14 * a * a, 0, -7 * a**3, -b]
        if not sp.Poly(coeffs, x).is_irreducible:
            continue
        res = solve_septic(coeffs)
        assert res.solvable and res.galois_group == "F42" and len(res.terms) <= 2
        check_radicals(res)


@pytest.mark.parametrize("name", ["C7", "D7", "F21", "F42"])
def test_radicals_survive_rescaling_and_transformations(name):
    f = sp.Poly(EXAMPLES[name], x).as_expr()
    y = sp.Symbol("y")
    variants = [sp.Poly(sp.expand(f.subs(x, sub)), x).all_coeffs()
                for sub in (2 * x + 1, x / 3 - 2, sp.Rational(5, 7) * x + sp.Rational(1, 2))]
    g = sp.Poly(sp.resultant(f, y - (x**2 + x), x), y)           # the minimal polynomial of alpha^2 + alpha
    if g.degree() == 7 and g.is_irreducible:
        variants.append(g.all_coeffs())
    for coeffs in variants:
        res = solve_septic(coeffs)
        assert res.solvable and res.galois_group == name
        check_radicals(res)


def test_integer_scale_is_minimal():
    assert septic._integer_scale([78125, 0, 0, 0, 0, 0, 0, 1]) == 5
    assert septic._integer_scale([1, 2, 3, 4, 5, 6, 7, 8]) == 1
    assert septic._integer_scale([12, 0, 0, 0, 0, 0, 0, 5]) == 6
    for a in ([78125, 0, 0, 3, 0, 0, 0, 1], [8, 4, 2, 1, 1, 1, 1, 1], [12, 0, 5, 0, 0, 7, 0, 5]):
        L = septic._integer_scale(a)
        assert all(a[k] * L**k % a[0] == 0 for k in range(1, 8))
        for smaller in range(1, L):
            assert any(a[k] * smaller**k % a[0] for k in range(1, 8))


def test_zeta7_in_radicals():
    import cmath
    Z = septic.zeta7_powers()
    assert Z[0] == 1 and len(Z) == 7
    for k in range(1, 7):
        assert abs(complex(sp.N(Z[k], 30)) - cmath.exp(2j * cmath.pi * k / 7)) < 1e-12


def test_api_septic_formula(client):
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "-7", "0", "14", "0", "-7", "-3"]}).get_json()
    assert d["kind"] == "septic" and len(d["formula"]) == 7 and len(d["terms"]) == 2 and d["where"] == [] and d["cubic"] is None
    assert "\\sqrt[7]" in d["closed_form"] and len(d["roots_full"]) == 7 and d["check_places"] >= 25 and d["zeta"]
    d = client.post("/api/solve", json={"coeffs": ["1", "1", "-1", "-1", "-1", "1", "2", "-1"]}).get_json()
    assert len(d["terms"]) == 6 and len(d["where"]) == 3 and d["cubic"] and "w_{0}" in d["terms"][0]["latex"]
    body = d["proof"]["steps"][-1]["body"]
    assert "formula above" in body and "does not" not in body


# ------------------------------------------------------------------ generator families and database
import itertools  # noqa: E402
import json  # noqa: E402
import re  # noqa: E402
from pathlib import Path  # noqa: E402

import build_database  # noqa: E402

DB7 = json.loads((Path(__file__).parent / "data" / "septics.json").read_text())
EXPLORE_JS = (Path(__file__).parent / "static" / "explore.js").read_text()


def de_moivre7(a, b):
    return [1, 0, -7 * a, 0, 14 * a * a, 0, -7 * a**3, -b]


def test_de_moivre_septics_are_solvable():
    rng = random.Random(8)
    for _ in range(10):
        a, b = rng.randint(-4, 4), rng.randint(-40, 40)
        res = solve_septic(de_moivre7(a, b))
        assert res.solvable
        if res.irreducible:
            assert res.galois_group in ("F42", "F21") and len(res.terms) <= 2


def test_order_21_family():
    seen = set()
    for s, n in [(0, 1), (1, 1), (-2, 1), (3, -2), (2, 3), (-1, 2)]:
        a = s * s + s * n + 2 * n * n
        b = a**3 * (2 * s + n)
        assert b * b - 4 * a**7 == -7 * (a**3 * n) ** 2          # the quadratic needs only sqrt(-7)
        res = solve_septic(de_moivre7(a, b))
        seen.add(res.galois_group if res.irreducible else "reducible")
        if 2 * s + n:
            assert res.irreducible and res.galois_group == "F21" and res.real_root_count == 7
    assert seen == {"F21", "reducible"}


@pytest.mark.parametrize("n", [29, 49, 127])
def test_gaussian_period_family_is_cyclic(n):
    coeffs = build_database.period_polynomial(n)
    res = solve_septic(coeffs)
    assert res.irreducible and res.galois_group == "C7" and res.real_root_count == 7
    disc = sp.factorint(int(sp.Poly(coeffs, x).discriminant()))
    assert disc[7 if n == 49 else n] % 6 == 0                  # the field discriminant is n^6 (7^12 for n = 49)


def test_period_polynomials_known_values():
    assert build_database.period_polynomial(29) == EXAMPLES["C7"]
    assert build_database.period_polynomial(49) == [1, 0, -21, -21, 91, 112, -84, -97]
    assert set(build_database.PERIOD_CONDUCTORS) == set(map(int, re.search(
        r'id: "periods".*?values: \[([\d, ]+)\]', EXPLORE_JS, re.S).group(1).split(",")))


def _dihedral_table():
    body = re.search(r"const DIHEDRAL = (\{.*?\});", EXPLORE_JS, re.S).group(1)
    return {int(d): json.loads(c) for d, c in re.findall(r'"(-?\d+)": (\[[^\]]*\])', body)}


def test_dihedral_table_matches_the_database():
    table = _dihedral_table()
    stored = {tuple(r["c"]): r for r in DB7["polys"]}
    assert len(table) >= 3
    for d, coeffs in table.items():
        rec = stored[tuple(coeffs[1:])]
        assert coeffs[0] == 1 and rec["g"] == "D7"
        disc = int(sp.Poly(coeffs, x).discriminant())
        core = sp.prod(p for p, e in sp.factorint(abs(disc)).items() if e % 2) * (1 if disc > 0 else -1)
        assert core == d                                        # Q(sqrt(d)) is the quadratic subfield
    d, coeffs = min(table.items(), key=lambda kv: abs(kv[0]))
    res = solve_septic(coeffs)
    assert res.galois_group == "D7" and res.solvable


def test_septic_database_totals():
    H = DB7["height"]
    assert DB7["degree"] == 7 and DB7["total"] == (2 * H + 1) ** 7 == sum(s["count"] for s in DB7["stats"])
    by_class, stored = {}, {}
    for s in DB7["stats"]:
        by_class[s["class"]] = by_class.get(s["class"], 0) + s["count"]
    box = [r for r in DB7["polys"] if not r.get("x")]
    extras = [r for r in DB7["polys"] if r.get("x")]
    for r in box:
        stored[r["g"]] = stored.get(r["g"], 0) + 1
    assert set(by_class) <= set(GROUPS) | {"reducible"} and {"S7", "A7", "PSL32", "F42", "D7"} <= set(by_class)
    for g in GROUPS:
        if g != "S7":
            assert stored.get(g, 0) == by_class.get(g, 0), g     # every non-S7 irreducible septic in range is stored
    assert len({tuple(r["c"]) for r in DB7["polys"]}) == len(DB7["polys"])
    assert all(max(abs(v) for v in r["c"]) == r["h"] <= H for r in box)
    assert extras and all(r["h"] > H and GROUPS[r["g"]]["solvable"] and r["f"] for r in extras)
    assert {r["g"] for r in DB7["polys"]} == set(GROUPS)         # with the families, every group can be found
    assert all(("q" in r) == GROUPS[r["g"]]["solvable"] for r in DB7["polys"])


def test_septic_database_sample_agrees_with_prime_statistics_and_the_solver():
    rng = random.Random(41)
    by_group = {}
    for r in DB7["polys"]:
        by_group.setdefault(r["g"], []).append(r)
    for g, records in by_group.items():
        exp = expected_distribution(g)
        for rec in rng.sample(records, min(len(records), 6)):
            coeffs = [1] + rec["c"]
            assert int(sp.Poly(coeffs, x).count_roots()) == rec["r"]
            obs = observed_distribution(coeffs, limit=4000)
            assert set(obs) <= set(exp), (g, coeffs)
            # the share of primes modulo which f splits completely is 1 / |G|
            assert abs(obs.get((1,) * 7, 0) - 1 / GROUPS[g]["order"]) < 0.035, (g, coeffs)
            if g in ("C7", "D7", "F21", "F42"):
                assert set(obs) == set(exp)
        for rec in rng.sample(records, min(len(records), 2)):
            res = solve_septic([1] + rec["c"])
            assert res.galois_group == g
            if res.solvable:
                assert (res.cubic is not None) == rec["q"] and len(res.terms) == rec["t"]


def test_septic_statistics_by_brute_force_for_small_coefficients():
    """Every septic with coefficients in {-1, 0, 1}, classified without the builder's shortcuts."""
    counts = {}
    for c in itertools.product(range(-1, 2), repeat=7):
        coeffs = [1] + list(c)
        poly = sp.Poly(coeffs, x)
        if not poly.is_irreducible:
            cls = "reducible"
        else:
            types = {septic.cycle_pattern(coeffs, p) for p in sp.primerange(3, 400)} - {None}
            if any((7 - len(t)) % 2 for t in types) and types - septic.AGL_TYPES:
                cls = "S7"                                      # an odd permutation, and not inside F42
            else:
                cls = solve_septic(coeffs).galois_group
        counts[cls] = counts.get(cls, 0) + 1
    mine = {}
    for s in DB7["stats"]:
        if s["h"] <= 1:
            mine[s["class"]] = mine.get(s["class"], 0) + s["count"]
    assert counts == mine


def test_api_search_and_stats_for_septics(client):
    H = DB7["height"]
    d = client.get("/api/search?degree=7&group=PSL32").get_json()
    assert d["ok"] and d["degree"] == 7 and d["count"] > 0 and all(r["g"] == "PSL32" for r in d["items"])
    d = client.get("/api/search?degree=7&group=solvable&limit=100").get_json()
    assert d["count"] > 0 and all(r["g"] in ("C7", "D7", "F21", "F42") for r in d["items"])
    with_extras = d["count"]
    d = client.get("/api/search?degree=7&group=solvable&extras=0&limit=100").get_json()
    assert 0 < d["count"] < with_extras and all(not r.get("x") and r["h"] <= H for r in d["items"])
    d = client.get("/api/search?degree=7&group=solvable&extras=0&maxh=2&limit=100").get_json()
    assert all(r["h"] <= 2 for r in d["items"])
    d = client.get("/api/search?degree=7&group=C7").get_json()
    assert d["count"] > 0 and all(r["x"] and r["f"] == "Gaussian periods" for r in d["items"])
    d = client.get("/api/search?degree=7&group=solvable&cubic=no&limit=100").get_json()
    assert d["count"] > 0 and all(r["q"] is False for r in d["items"])
    d = client.get("/api/search?degree=7&group=solvable&cubic=yes&limit=100").get_json()
    assert d["count"] > 0 and all(r["q"] is True for r in d["items"])
    d = client.get("/api/search?degree=7&group=solvable&sort=simple&limit=50").get_json()
    ks = [r["k"] for r in d["items"]]
    assert ks == sorted(ks)
    one = client.get("/api/search?degree=7&group=D7&random=1").get_json()
    assert len(one["items"][0]["c"]) == 7 and one["items"][0]["g"] == "D7"
    assert client.get("/api/search?degree=7&group=F20").status_code == 400
    assert client.get("/api/search?degree=7&real=2").status_code == 400
    assert client.get("/api/search?degree=7&cubic=maybe").status_code == 400
    assert client.get("/api/search?group=D7").status_code == 400                # septic group in quintic search
    s = client.get("/api/stats?degree=7").get_json()
    assert s["degree"] == 7 and len(s["rows"]) == s["height"] == H and len(s["groups"]) == 7
    assert s["extras"] == sum(1 for r in DB7["polys"] if r.get("x"))
    for row in s["rows"]:
        assert sum(row[k] for k in ["reducible"] + list(GROUPS)) == row["total"] == (2 * row["H"] + 1) ** 7
        assert row["solvable"] == sum(row[g] for g in GROUPS if GROUPS[g]["solvable"])
    assert client.get("/api/stats?degree=6").get_json()["extras"] == 0

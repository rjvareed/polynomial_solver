"""Tests for sextic.py and its web integration.  Run with:  .venv/bin/python -m pytest -q test_sextic.py"""
import random

import pytest
import sympy as sp
from sympy.polys.numberfields.galoisgroups import galois_group

import app as webapp
import proof
import sextic
from sextic import GROUPS, solve_sextic

x, y, t = sp.symbols("x y t")

# one polynomial (a5..a0, monic) for each of the 16 transitive groups of degree 6
EXAMPLES = {
    "C6": [0, 0, -1, 0, 0, 1], "S3": [0, 0, 0, 0, 0, 108], "D6": [0, 0, 0, 0, 0, -2], "A4": [0, 1, 0, -2, 0, -1],
    "G18": [0, 1, -1, -2, 1, 1], "A4xC2": [0, -2, 0, -1, 0, 1], "S4p": [0, -1, 0, 0, 0, -1], "S4m": [0, -1, 0, 2, 0, 2],
    "G36m": [0, 0, 1, 0, 0, 2], "G36p": [2, -4, 1, 1, 0, 4], "S4xC2": [0, 0, 0, -1, 0, 1], "PSL2F5": [-1, -1, -1, -2, 0, -2],
    "G72": [0, 0, -2, 1, 0, 1], "PGL2F5": [-4, -5, 0, -5, 4, -1], "A6": [2, -1, 0, 2, 0, -1], "S6": [0, 0, 0, 0, -1, -1],
}


def sympy_name(coeffs):
    return galois_group(sp.Poly(coeffs, x, domain="QQ"), by_name=True)[0].name


def check_roots(res, tol=1e-30):
    f = res.poly.as_expr()
    scale = 1 + max(abs(sp.N(c)) for c in res.coeffs)
    assert len(res.roots) == 6
    for r in res.roots:
        v = sp.N(r, 60)
        assert abs(sp.N(f.subs(x, v), 40)) < tol * scale * (1 + abs(v)) ** 6
    probe = sp.Rational(5, 3)                                  # the six expressions are all the roots
    lhs = sp.N(res.poly.LC() * sp.Mul(*[(probe - r) for r in res.roots]), 50)
    assert abs(lhs - f.subs(x, probe)) < 1e-25 * (1 + abs(f.subs(x, probe)))


def test_group_table_is_complete():
    assert len(GROUPS) == 16 and sorted(g["t"] for g in GROUPS.values()) == list(range(1, 17))
    assert {n for n, g in GROUPS.items() if not g["solvable"]} == {"PSL2F5", "PGL2F5", "A6", "S6"}
    assert len(sextic.TRIPLES) == 10 and len(sextic.PAIRS) == 15


@pytest.mark.parametrize("name", sorted(EXAMPLES))
def test_every_transitive_group(name):
    coeffs = [1] + EXAMPLES[name]
    assert sympy_name(coeffs) == name
    res = solve_sextic(coeffs)
    assert res.irreducible and res.galois_group == name and res.solvable == GROUPS[name]["solvable"]
    if res.solvable:
        assert res.structure in ("triples", "pairs") and res.structure in res.structures
        check_roots(res)
    else:
        assert res.roots is None and res.structures == []


def test_block_structure_matches_the_group():
    both = {"C6", "S3", "D6"}                                   # groups with a quadratic and a cubic subfield
    only_triples = {"G18", "G36m", "G36p", "G72"}
    only_pairs = {"A4", "A4xC2", "S4p", "S4m", "S4xC2"}
    for name, c in EXAMPLES.items():
        got = set(solve_sextic([1] + c).structures)
        want = {"triples", "pairs"} if name in both else {"triples"} if name in only_triples else {"pairs"} if name in only_pairs else set()
        assert got == want, name


def test_known_closed_forms():
    res = solve_sextic([1, 0, 0, 0, 0, 0, -2])
    values = sorted((complex(sp.N(r)) for r in res.roots), key=lambda z: (round(z.real, 9), round(z.imag, 9)))
    sixth = 2 ** (1 / 6)
    assert abs(values[0] + sixth) < 1e-12 and abs(values[-1] - sixth) < 1e-12
    res = solve_sextic([1, 0, 0, 0, -3, 0, 1])                  # x^6 - 3x^2 + 1 = g(x^2), pairs {r, -r}
    assert res.solvable and "pairs" in res.structures
    check_roots(res)


def test_products_of_conjugate_cubics():
    rng = random.Random(21)
    done = 0
    while done < 25:
        d = rng.choice([2, 3, 5, 6, -1, -2, -3, -7, 13])
        s = sp.sqrt(d)
        g = x**3 + sum((rng.randint(-3, 3) + rng.randint(-2, 2) * s) * x**k for k in range(3))
        P = sp.Poly(sp.expand(g * g.subs(s, -s)), x)
        if not P.is_irreducible:
            continue
        res = solve_sextic(P.all_coeffs())
        assert res.solvable and "triples" in res.structures and GROUPS[res.galois_group]["order"] in (6, 12, 18, 36, 72)
        check_roots(res)
        done += 1


def test_quadratics_over_a_cubic_field_including_non_monic_and_rational():
    rng = random.Random(22)
    done = 0
    while done < 25:
        W = sp.Poly([1] + [rng.randint(-3, 3) for _ in range(3)], t)
        a = sum(rng.randint(-2, 2) * t**k for k in range(3))
        b = sum(rng.randint(-2, 2) * t**k for k in range(3))
        P = sp.Poly(sp.resultant(W.as_expr(), y**2 - a * y + b, t), y)
        if not W.is_irreducible or P.degree() != 6 or not P.is_irreducible:
            continue
        coeffs = P.all_coeffs()
        if done % 3 == 0:
            coeffs = sp.Poly(P.as_expr().subs(y, sp.Rational(rng.randint(1, 4), rng.randint(1, 3)) * x + rng.randint(-2, 2)), x).all_coeffs()
        res = solve_sextic(coeffs)
        assert res.solvable and "pairs" in res.structures and GROUPS[res.galois_group]["order"] in (6, 12, 24, 48)
        check_roots(res)
        done += 1


def test_random_sextics_agree_with_sympy():
    rng = random.Random(23)
    seen = {}
    for _ in range(150):
        coeffs = [rng.choice([1, 1, 2, -3])] + [rng.randint(-5, 5) for _ in range(6)]
        res = solve_sextic(coeffs)
        if res.irreducible:
            name = sympy_name(coeffs)
            assert res.galois_group == name and res.solvable == GROUPS[name]["solvable"]
            seen[name] = seen.get(name, 0) + 1
        else:
            seen["reducible"] = seen.get("reducible", 0) + 1
    assert seen.get("S6", 0) > 80 and seen.get("reducible", 0) > 10


@pytest.mark.parametrize("expr, solvable", [
    ((x - 1) * (x**5 - 2), True),               # solvable quintic factor
    (x * (x**5 - x - 1), False),                # unsolvable quintic factor
    ((x**2 + 1) * (x**4 - 2), True),
    ((x**3 - 2) * (x**3 + x + 1), True),
    ((x**2 - 2) ** 3, True),
    (x**6 - 1, True),
    ((2 * x - 1) * (x + 3) * (x**4 + x + 1), True),
])
def test_reducible_sextics(expr, solvable):
    res = solve_sextic(sp.Poly(sp.expand(expr), x).all_coeffs())
    assert not res.irreducible and res.solvable == solvable and res.galois_group is None
    assert len(res.numeric_roots) == 6
    exact = [r for r, m in res.roots for _ in range(m)]
    assert len(exact) == (6 if solvable else 1)
    f = sp.expand(expr)
    for r in exact:
        assert abs(sp.N(f.subs(x, sp.N(r, 50)), 30)) < 1e-18


def test_input_errors_and_cli(capsys):
    with pytest.raises(ValueError):
        solve_sextic([0, 1, 2, 3, 4, 5, 6])
    with pytest.raises(ValueError):
        solve_sextic([1, 2, 3])
    assert sextic.main(["1", "0", "0", "0", "0", "0", "-2", "--format", "plain"]) == 0
    assert sextic.main(["1", "0", "0", "0", "0", "-1", "-1/2", "--format", "latex"]) == 0
    out = capsys.readouterr().out
    assert "SOLVABLE BY RADICALS: YES" in out and "SOLVABLE BY RADICALS: NO" in out


# ------------------------------------------------------------------ proofs
def proof_titles(coeffs):
    return [s["title"] for s in proof.build_sextic_proof(solve_sextic(coeffs))["steps"]]


def test_sextic_proofs():
    t3 = proof_titles([1, 0, 0, 0, 0, 0, -2])
    assert t3[0].startswith("Irreducibility (Eisenstein") and "two cubics over a quadratic field" in t3[1]
    assert "three quadratics over a cubic field" in proof_titles([1, 0, 1, 0, -2, 0, -1])[1]
    for name in ("S6", "A6", "PSL2F5", "PGL2F5"):
        steps = proof.build_sextic_proof(solve_sextic([1] + EXAMPLES[name]))
        titles = [s["title"] for s in steps["steps"]]
        assert steps["heading"] == "Proof of insolvability"
        assert any("gives a 5-cycle" in tt for tt in titles), name
        assert all(s["body"].count("$") % 2 == 0 for s in steps["steps"])
    s6 = proof.build_sextic_proof(solve_sextic([1] + EXAMPLES["S6"]))["steps"]
    assert "G = S_6" in [s for s in s6 if s["title"] == "Which group it is"][0]["body"]
    a6 = proof.build_sextic_proof(solve_sextic([1] + EXAMPLES["A6"]))["steps"]
    assert "G = A_6" in [s for s in a6 if s["title"] == "Which group it is"][0]["body"]
    red = proof_titles([1, 0, -2, 1, 0, 1, 0])
    assert red[1] == "The quintic factor has Galois group S5"


def test_five_cycle_primes_are_genuine():
    for name in ("S6", "A6", "PSL2F5", "PGL2F5"):
        a = [1] + EXAMPLES[name]
        disc = int(sp.Poly(a, x).discriminant())
        p, pat = proof.find_prime(a, disc, {(5, 1)})
        assert disc % p != 0 and pat == (5, 1)
        degrees = sorted(f.degree() for f, _ in sp.Poly(a, x, modulus=p).factor_list()[1])
        assert degrees == [1, 5]
    for name, c in EXAMPLES.items():                             # solvable groups never show a 5-cycle
        if GROUPS[name]["solvable"]:
            a = [1] + c
            assert proof.find_prime(a, int(sp.Poly(a, x).discriminant()), {(5, 1)}, limit=300) is None


# ------------------------------------------------------------------ web
@pytest.fixture()
def client():
    return webapp.app.test_client()


def test_api_sextic(client):
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "0", "0", "-2"]}).get_json()
    assert d["ok"] and d["degree"] == 6 and d["kind"] == "sextic" and d["group"]["name"] == "D6"
    assert len(d["lines"]) == 6 and len(d["roots_full"]) == 6 and len(d["numeric"]) == 6 and d["where"]
    assert d["proof"]["facts"] == {"real": 2, "nonreal": 4, "order": 12, "discriminant_square": False}
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "0", "-1", "-1"]}).get_json()
    assert d["kind"] == "unsolvable" and not d["solvable"] and d["group"]["name"] == "S6" and "lines" not in d
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "-2", "1", "0", "1", "0"]}).get_json()
    assert d["kind"] == "reducible" and not d["solvable"] and d["unsolved"]["group"] == "S_5" and len(d["roots"]) == 1
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "0", "0", "-1"]}).get_json()
    assert d["kind"] == "reducible" and d["solvable"] and len(d["roots"]) == 6
    assert client.post("/api/solve", json={"coeffs": ["0", "1", "0", "0", "0", "0", "1"]}).status_code == 400
    assert client.post("/api/solve", json={"coeffs": ["1"] * 62}).status_code == 400
    assert client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "15", "12"]}).get_json()["degree"] == 5


def test_api_formats_and_prove_for_sextics(client):
    d = client.post("/api/formats", json={"coeffs": ["1", "0", "0", "0", "0", "-1", "-1"], "digits": 40}).get_json()
    assert d["ok"] and sum(r["multiplicity"] for r in d["roots"]) == 6 and d["special"]["hypergeometric"] is None
    assert client.post("/api/prove", json={"coeffs": ["1", "0", "0", "0", "0", "0", "-2"]}).get_json()["status"] == "not_applicable"


# ------------------------------------------------------------------ generator families (same formulas as static/explore.js)
import itertools
import json
from pathlib import Path

FAMILIES = {
    "cubic in x^2": (lambda a, b, c: [1, 0, a, 0, b, 0, c], [range(-3, 4)] * 3, {"pairs"}),
    "quadratic in x^3": (lambda a, b: [1, 0, 0, a, 0, 0, b], [range(-9, 10)] * 2, {"triples"}),
    "pure": (lambda a: [1, 0, 0, 0, 0, 0, -a], [range(-30, 31)], {"triples", "pairs"}),
    "conjugate cubics": (lambda a, b, c, e, d: [1, 0, 2 * a, 2 * b, a * a - d * c * c, 2 * a * b - 2 * d * c * e, b * b - d * e * e],
                         [range(-1, 2), range(-1, 2), range(-1, 2), range(-1, 2), [-7, -3, -2, -1, 2, 3, 5, 6, 7]], {"triples"}),
    "palindromic type": (lambda p, q, r: [1, 0, 3 * r + p, q, 3 * r * r + p * r, 0, r**3],
                         [range(-3, 4), range(-3, 4), [-2, -1, 1, 2]], {"pairs"}),
    "gras": (lambda t_: [1, -2 * t_, -(5 * t_ + 15), -20, 5 * t_, 2 * t_ + 6, 1], [range(-12, 13)], {"triples", "pairs"}),
}


@pytest.mark.parametrize("name", sorted(FAMILIES))
def test_generator_family_members_are_solvable(name):
    gen, ranges, structures = FAMILIES[name]
    irreducible = 0
    for values in itertools.product(*ranges):
        res = solve_sextic(gen(*values))
        assert res.solvable, (name, values)
        if res.irreducible:
            irreducible += 1
            assert structures <= set(res.structures), (name, values, res.structures)
            if name == "gras":
                assert res.galois_group == "C6"
    assert irreducible >= 10


def test_conjugate_cubic_family_formula():
    a, b, c, e, d = 1, -2, 3, 1, 5
    expected = sp.Poly(sp.expand((x**3 + a * x + b) ** 2 - d * (c * x + e) ** 2), x).all_coeffs()
    assert FAMILIES["conjugate cubics"][0](a, b, c, e, d) == expected
    p, q, r = 2, -3, 2
    expected = sp.Poly(sp.expand((x**2 + r) ** 3 + p * x**2 * (x**2 + r) + q * x**3), x).all_coeffs()
    assert FAMILIES["palindromic type"][0](p, q, r) == expected


# ------------------------------------------------------------------ database
DB6 = json.loads((Path(__file__).parent / "data" / "sextics.json").read_text())


def test_sextic_database_totals():
    H = DB6["height"]
    assert DB6["degree"] == 6 and DB6["total"] == (2 * H + 1) ** 6 == sum(s["count"] for s in DB6["stats"])
    by_class, stored = {}, {}
    for s in DB6["stats"]:
        by_class[s["class"]] = by_class.get(s["class"], 0) + s["count"]
    for r in DB6["polys"]:
        stored[r["g"]] = stored.get(r["g"], 0) + 1
    assert set(by_class) == set(GROUPS) | {"reducible"}                 # all 16 groups occur
    for g in GROUPS:
        if g != "S6":
            assert stored[g] == by_class[g], g                           # every non-S6 irreducible sextic is stored
    assert len({tuple(r["c"]) for r in DB6["polys"]}) == len(DB6["polys"])
    assert {r["r"] for r in DB6["polys"] if r["g"] == "S6"} == {0, 2, 4, 6}


def test_sextic_database_sample_agrees_with_sympy_and_the_solver():
    rng = random.Random(31)
    by_group = {}
    for r in DB6["polys"]:
        by_group.setdefault(r["g"], []).append(r)
    for g, records in by_group.items():
        for rec in rng.sample(records, min(len(records), 12)):
            coeffs = [1] + rec["c"]
            assert sympy_name(coeffs) == g
            assert int(sp.Poly(coeffs, x).count_roots()) == rec["r"] and max(abs(v) for v in rec["c"]) == rec["h"]
            if GROUPS[g]["solvable"]:
                res = solve_sextic(coeffs)
                assert res.solvable and res.structure == rec["s"] and "".join(n[0] for n in res.structures) == rec["b"]


def test_sextic_statistics_by_brute_force_for_small_coefficients():
    counts = {}
    for c in itertools.product(range(-1, 2), repeat=6):
        poly = sp.Poly([1] + list(c), x)
        cls = sympy_name([1] + list(c)) if poly.is_irreducible else "reducible"
        counts[cls] = counts.get(cls, 0) + 1
    mine = {}
    for s in DB6["stats"]:
        if s["h"] <= 1:
            mine[s["class"]] = mine.get(s["class"], 0) + s["count"]
    assert counts == mine


def test_api_search_and_stats_for_sextics(client):
    d = client.get("/api/search?degree=6&group=C6").get_json()
    assert d["ok"] and d["degree"] == 6 and d["count"] == 20 and all(r["g"] == "C6" for r in d["items"])
    d = client.get("/api/search?degree=6&group=solvable&structure=pairs&limit=100").get_json()
    assert d["count"] > 0 and all("p" in r["b"] for r in d["items"])
    d = client.get("/api/search?degree=6&group=unsolvable&real=6&limit=100").get_json()
    assert d["count"] > 0 and all(r["g"] in ("S6", "A6", "PGL2F5", "PSL2F5") and r["r"] == 6 for r in d["items"])
    d = client.get("/api/search?degree=6&group=solvable&sort=complex&limit=50").get_json()
    ks = [r["k"] for r in d["items"]]
    assert ks == sorted(ks, reverse=True)
    one = client.get("/api/search?degree=6&group=PGL2F5&random=1").get_json()
    assert len(one["items"][0]["c"]) == 6 and one["items"][0]["g"] == "PGL2F5"
    assert client.get("/api/search?degree=6&group=F20").status_code == 400      # quintic group in sextic search
    assert client.get("/api/search?degree=6&real=3").status_code == 400
    assert client.get("/api/search?group=C6").status_code == 400                # sextic group in quintic search
    s = client.get("/api/stats?degree=6").get_json()
    assert s["degree"] == 6 and len(s["rows"]) == s["height"] and len(s["groups"]) == 16
    classes = ["reducible"] + list(GROUPS)
    for row in s["rows"]:
        assert sum(row[k] for k in classes) == row["total"] == (2 * row["H"] + 1) ** 6
        assert row["solvable"] == sum(row[g] for g in GROUPS if GROUPS[g]["solvable"])
    assert client.get("/api/stats").get_json()["degree"] == 5

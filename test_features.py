"""Tests for proofs, exact formats, the generator families and the database.
Run with:  .venv/bin/python -m pytest -q test_features.py"""
import itertools
import json
import random
from math import isqrt
from pathlib import Path

import mpmath as mp
import pytest
import sympy as sp
from sympy.polys.numberfields.galoisgroups import galois_group

import app as webapp
import proof
from formats import exact_formats
from quintic import solve_quintic

x = sp.Symbol("x")
DB = json.loads((Path(__file__).parent / "data" / "quintics.json").read_text())


def sympy_group(coeffs):
    name, _ = galois_group(sp.Poly(coeffs, x, domain="QQ"), by_name=True)
    return {"M20": "F20"}.get(name.name, name.name)


def parse_number(text):
    """'1.5', '-2.0 i' or '1.5 - 2.0 i' (as produced by formats.py) -> mpmath number."""
    if not text.endswith(" i"):
        return mp.mpf(text)
    body = text[:-2]
    for sign in (" + ", " - "):
        if sign in body:
            re, im = body.split(sign)
            return mp.mpc(mp.mpf(re), mp.mpf(im) * (1 if sign == " + " else -1))
    return mp.mpc(0, mp.mpf(body))


def titles(coeffs):
    return [s["title"] for s in proof.build_proof(solve_quintic(coeffs))["steps"]]


# ------------------------------------------------------------------ proofs
def test_classical_s5_proof_for_three_real_roots():
    p = proof.build_proof(solve_quintic([1, 0, 0, 0, -4, 2]))
    assert p["heading"] == "Proof of insolvability"
    assert p["facts"] == {"real": 3, "nonreal": 2, "order": 120, "discriminant_square": False}
    t = [s["title"] for s in p["steps"]]
    assert t[0] == "Irreducibility (Eisenstein, p = 2)"
    assert t[1] == "Complex conjugation gives a transposition"
    assert "generate S₅" in t[2] and t[-1] == "Conclusion"


def test_each_group_gets_the_right_kind_of_proof():
    assert any("Reduction modulo" in t and "transposition" in t for t in titles([1, 0, 0, 0, -1, -1]))   # S5, 1 real root
    a5 = titles([1, 0, 0, 0, 20, 16])
    assert "The discriminant is a perfect square" in a5 and "The group is A₅" in a5
    assert "The group is F₂₀" in titles([1, 0, 0, 0, 15, 12])
    assert "The group is D₅" in titles([1, 0, 0, 0, -5, 12])
    assert "The group is C₅" in titles([1, 1, -4, -3, 3, 1])
    assert titles([1, 0, 0, 0, 0, -1])[0] == "Factorisation over the rationals"


def test_eisenstein_claims_are_true():
    rng = random.Random(11)
    found = 0
    for _ in range(300):
        a = [rng.choice([1, 2, 3])] + [rng.randint(-12, 12) for _ in range(5)]
        hit = proof.eisenstein(a)
        if not hit:
            continue
        found += 1
        p, c, g = hit
        assert g == [int(v) for v in sp.Poly(a, x).shift(c).all_coeffs()]
        assert g[0] % p != 0 and all(v % p == 0 for v in g[1:]) and g[-1] % (p * p) != 0
        assert sp.Poly(a, x).is_irreducible
    assert found >= 5


def test_reduction_patterns_match_sympy_factorisation():
    rng = random.Random(12)
    for _ in range(60):
        a = [rng.choice([1, 2, 5])] + [rng.randint(-9, 9) for _ in range(5)]
        for p in (2, 3, 7, 11, 13):
            pat = proof.cycle_pattern(a, p)
            if pat is None:
                continue
            _, factors = sp.Poly(a, x, modulus=p).factor_list()
            assert all(m == 1 for _, m in factors)
            assert pat == tuple(sorted((f.degree() for f, _ in factors), reverse=True))


def test_primes_used_in_proofs_avoid_the_discriminant():
    for coeffs in ([1, 0, 0, 0, -1, -1], [1, 0, 0, 0, 20, 16], [3, -2, 0, 7, 1, 5]):
        a = proof.integer_model([sp.Rational(c) for c in coeffs])
        disc = int(sp.Poly(a, x).discriminant())
        for wanted in ({(5,)}, {(2, 1, 1, 1), (3, 2)}, {(3, 1, 1)}):
            hit = proof.find_prime(a, disc, wanted)
            if hit:
                assert disc % hit[0] != 0 and a[0] % hit[0] != 0 and hit[1] in wanted


def test_proofs_exist_for_random_and_rescaled_input():
    rng = random.Random(13)
    for _ in range(120):
        coeffs = [rng.choice([1, 2, -3, sp.Rational(1, 2)])] + [rng.randint(-8, 8) for _ in range(5)]
        res = solve_quintic(coeffs)
        p = proof.build_proof(res)
        assert len(p["steps"]) >= 3 and p["steps"][-1]["title"] == "Conclusion"
        assert all(s["body"].count("$") % 2 == 0 for s in p["steps"])          # balanced math delimiters
        assert p["facts"]["real"] + p["facts"]["nonreal"] == 5
        assert p["heading"] == ("Proof of solvability" if res.solvable else "Proof of insolvability")
    p = proof.build_proof(solve_quintic(["1/2", 0, 0, 0, "-5/2", 6]))
    assert "from here on $f$ denotes the integer polynomial" in p["steps"][0]["body"]


def test_c5_and_d5_with_five_real_roots_use_the_delta_invariant():
    for rec in [r for r in DB["polys"] if r["g"] in ("C5", "D5") and r["r"] == 5][:12]:
        res = solve_quintic([1] + rec["c"])
        assert res.delta_square is not None and res.delta_square != 0
        assert (isqrt(abs(res.delta_square)) ** 2 == res.delta_square) == (rec["g"] == "C5")
        body = [s for s in proof.build_proof(res)["steps"] if s["title"].startswith("The group is")][0]["body"]
        assert "\\delta^2" in body


# ------------------------------------------------------------------ exact formats
@pytest.mark.parametrize("coeffs", [[1, 0, 0, 0, -1, -1], [1, 0, 0, 0, -4, 2], [1, 1, -4, -3, 3, 1],
                                    [1, 0, -2, 0, 0, 0], [1, -5, 10, -10, 5, -1], [1, 0, 2, 0, 1, 0], [3, -2, 0, 7, 1, 5]])
def test_isolation_accounts_for_every_root(coeffs):
    d = exact_formats(coeffs, 40)
    assert sum(r["multiplicity"] for r in d["roots"]) == 5
    assert [r["index"] for r in d["roots"]] == list(range(len(d["roots"])))
    poly = sp.Poly(coeffs, x)
    assert sum(1 for r in d["roots"] if r["real"]) == len(poly.real_roots(multiple=False))
    with mp.workdps(60):                                     # the decimals really are roots
        for r in d["roots"]:
            value = parse_number(r["decimal"])
            assert abs(mp.polyval([mp.mpf(c) for c in coeffs], value)) < mp.mpf(10) ** -30


def test_many_digits():
    d = exact_formats([1, 0, 0, 0, -1, -1], 1000)
    digits = d["roots"][0]["decimal"]
    assert len(digits) >= 1000 and digits.startswith("1.16730397826141868425604589985")
    assert exact_formats([1, 0, 0, 0, -1, -1], 10**9)["digits"] == 2000         # clamped


@pytest.mark.parametrize("p, q", [(1, 1), (15, 12), (-4, 2), (-5, 12), (-1, -1), (20, 16), (sp.Rational(1, 3), 7)])
def test_special_function_values_are_roots(p, q):
    s = exact_formats([1, 0, 0, 0, p, q], 30)["special"]
    assert s["trinomial"] and s["hypergeometric"]
    with mp.workdps(40):
        pf, qf = mp.mpf(sp.Rational(p).p) / sp.Rational(p).q, mp.mpf(sp.Rational(q).p) / sp.Rational(q).q
        values = [s["hypergeometric"]["value"]] + ([s["bring"]["value"]] if s["bring"] else [])
        for text in values:
            v = parse_number(text)
            assert abs(v**5 + pf * v + qf) < mp.mpf(10) ** -25 * (1 + abs(v)) ** 5
    assert (s["bring"] is not None) == (p > 0)


def test_special_functions_not_offered_outside_bring_jerrard_form():
    assert exact_formats([1, 1, 0, 0, 1, 1], 20)["special"]["hypergeometric"] is None
    assert exact_formats([1, 0, 0, 0, 0, -2], 20)["special"]["trinomial"] is False


# ------------------------------------------------------------------ generator families (same formulas as static/explore.js)
def test_de_moivre_family_and_its_closed_form():
    for a, b in itertools.product(range(-4, 5), range(-9, 10)):
        res = solve_quintic([1, 0, -5 * a, 0, 5 * a * a, -b])
        assert res.solvable, (a, b)
        disc = b * b - 4 * a**5
        if disc >= 0:                                         # x = u + v with real fifth roots
            u = sp.real_root(sp.Rational(b, 2) + sp.sqrt(disc) / 2, 5)
            v = sp.real_root(sp.Rational(b, 2) - sp.sqrt(disc) / 2, 5)
            val = sp.N(u + v, 30)
            assert abs(val**5 - 5 * a * val**3 + 5 * a * a * val - b) < 1e-20


def test_trinomial_family_is_solvable():
    seen = set()
    for mu, nu in itertools.product([-3, -2, -1, 1, 2, 3], range(-9, 10)):
        den = nu * nu + 1
        a = sp.Rational(5 * mu**4 * (4 * nu + 3), den)
        b = sp.Rational(4 * mu**5 * (2 * nu + 1) * (4 * nu + 3), den)
        res = solve_quintic([1, 0, 0, 0, a, b])
        assert res.solvable, (mu, nu)
        if res.irreducible:
            seen.add(res.galois_group)
    assert seen == {"D5", "F20"}
    assert solve_quintic([1, 0, 0, 0, 15, 12]).galois_group == "F20"       # mu = 1, nu = 0


def test_lehmer_and_brumer_families():
    for n in range(-8, 9):
        res = solve_quintic([1, n * n, -(2 * n**3 + 6 * n * n + 10 * n + 10), n**4 + 5 * n**3 + 11 * n * n + 15 * n + 5,
                             n**3 + 4 * n * n + 10 * n + 10, 1])
        assert res.irreducible and res.galois_group == "C5"
    groups = set()
    for s, t in itertools.product(range(-9, 10), repeat=2):
        res = solve_quintic([1, t - 3, s - t + 3, t * t - t - 2 * s - 1, s, t])
        assert res.solvable, (s, t)
        groups.add(res.galois_group if res.irreducible else "reducible")
    assert groups <= {"D5", "C5", "reducible"} and "D5" in groups


# ------------------------------------------------------------------ database
def test_database_totals_are_consistent():
    H = DB["height"]
    assert DB["total"] == (2 * H + 1) ** 5 == sum(s["count"] for s in DB["stats"])
    by_class = {}
    for s in DB["stats"]:
        by_class[s["class"]] = by_class.get(s["class"], 0) + s["count"]
    stored = {}
    for r in DB["polys"]:
        stored[r["g"]] = stored.get(r["g"], 0) + 1
    for g in ("A5", "F20", "D5", "C5"):                       # every non-S5 irreducible quintic is stored
        assert stored[g] == by_class[g]
    assert len({tuple(r["c"]) for r in DB["polys"]}) == len(DB["polys"])


def test_database_sample_agrees_with_sympy_and_the_solver():
    rng = random.Random(14)
    for rec in rng.sample(DB["polys"], 150):
        coeffs = [1] + rec["c"]
        assert max(abs(v) for v in rec["c"]) == rec["h"]
        assert sympy_group(coeffs) == rec["g"]
        assert int(sp.Poly(coeffs, x).count_roots()) == rec["r"]
    for rec in rng.sample([r for r in DB["polys"] if r["g"] in ("C5", "D5", "F20")], 40):
        res = solve_quintic([1] + rec["c"])
        assert res.solvable and res.galois_group == rec["g"] and len(res.terms) == rec["t"]


def test_small_box_statistics_by_brute_force():
    counts = {}
    for c in itertools.product(range(-2, 3), repeat=5):
        poly = sp.Poly([1] + list(c), x)
        cls = sympy_group([1] + list(c)) if poly.is_irreducible else "reducible"
        counts[cls] = counts.get(cls, 0) + 1
    mine = {}
    for s in DB["stats"]:
        if s["h"] <= 2:
            mine[s["class"]] = mine.get(s["class"], 0) + s["count"]
    assert counts == mine


# ------------------------------------------------------------------ API
@pytest.fixture()
def client():
    return webapp.app.test_client()


def test_solve_payload_carries_the_proof(client):
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "-4", "2"]}).get_json()
    assert d["proof"]["heading"] == "Proof of insolvability" and len(d["proof"]["steps"]) == 5
    assert d["proof"]["facts"]["real"] == 3


def test_formats_endpoint(client):
    d = client.post("/api/formats", json={"coeffs": ["1", "0", "0", "0", "-1", "-1"], "digits": 100}).get_json()
    assert d["ok"] and d["digits"] == 100 and len(d["roots"]) == 5 and d["special"]["hypergeometric"]
    for bad in (5, 99999, "50", True, 12.5):
        assert client.post("/api/formats", json={"coeffs": ["1", "0", "0", "0", "-1", "-1"], "digits": bad}).status_code == 400
    assert client.post("/api/formats", json={"coeffs": ["0", "0", "0", "0", "1", "1"]}).status_code == 400


def test_search_endpoint(client):
    d = client.get("/api/search?group=A5&maxh=3").get_json()
    assert d["ok"] and d["count"] == 32 and all(r["g"] == "A5" and r["h"] <= 3 for r in d["items"])
    d = client.get("/api/search?group=solvable&real=5&limit=100").get_json()
    assert d["count"] > 0 and all(r["g"] in ("C5", "D5", "F20") and r["r"] == 5 for r in d["items"])
    d = client.get("/api/search?group=solvable&sort=complex&limit=50").get_json()
    ks = [r["k"] for r in d["items"]]
    assert ks == sorted(ks, reverse=True)
    d = client.get("/api/search?group=F20&nested=no&limit=100").get_json()
    assert d["count"] > 0 and all(r["n"] is False for r in d["items"])
    first = client.get("/api/search?group=D5&limit=10").get_json()["items"]
    second = client.get("/api/search?group=D5&limit=10&offset=10").get_json()["items"]
    assert len(first) == len(second) == 10 and not {tuple(r["c"]) for r in first} & {tuple(r["c"]) for r in second}
    one = client.get("/api/search?group=C5&random=1").get_json()
    assert len(one["items"]) == 1 and one["items"][0]["g"] == "C5"
    assert client.get("/api/search?group=nope").status_code == 400
    assert client.get("/api/search?real=2").status_code == 400
    assert client.get("/api/search?limit=abc&maxh=zzz").status_code == 200


def test_stats_endpoint(client):
    d = client.get("/api/stats").get_json()
    assert d["ok"] and len(d["rows"]) == d["height"]
    for row in d["rows"]:
        assert sum(row[k] for k in ("reducible", "S5", "A5", "F20", "D5", "C5")) == row["total"] == (2 * row["H"] + 1) ** 5
    assert d["rows"][0]["reducible"] == 139 and d["rows"][0]["S5"] == 104

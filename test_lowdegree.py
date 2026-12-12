"""Tests for degrees 1-4, the polynomial parser and the sextic group action.
Run with:  .venv/bin/python -m pytest -q test_lowdegree.py"""
import random
import shutil
import subprocess
from pathlib import Path

import pytest
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.polys.numberfields.galoisgroups import galois_group

import app as webapp
import proof
import sextic
from lowdegree import GROUPS, solve_low
from test_sextic import EXAMPLES as SEXTIC_EXAMPLES

x = sp.Symbol("x")
HERE = Path(__file__).parent


def check_roots(res):
    f = res.poly.as_expr()
    assert len(res.roots) == res.degree == len(res.numeric_roots)
    for r in res.roots:
        v = sp.N(r, 50)
        assert abs(sp.N(f.subs(x, v), 30)) < 1e-20 * (1 + abs(v)) ** 4 * (1 + max(abs(c) for c in res.coeffs))


@pytest.mark.parametrize("coeffs, group", [
    ([1, 0, -2], "S2"), ([1, 1, 1], "S2"),
    ([1, 0, 0, -2], "S3"), ([1, -3, 0, 1], "A3"), ([1, 0, -3, 1], "A3"), ([1, 0, 1, 1], "S3"),
    ([1, 0, 0, 0, 1], "V"), ([1, 0, -10, 0, 1], "V"), ([1, 0, -4, 0, 2], "C4"), ([1, 1, 1, 1, 1], "C4"),
    ([1, 0, 0, 0, -2], "D4"), ([1, 0, -7, -3, 1], "A4"), ([1, 0, 0, -1, -1], "S4"),
])
def test_groups_and_roots(coeffs, group):
    res = solve_low(coeffs)
    assert res.irreducible and res.solvable and res.galois_group == group
    assert galois_group(sp.Poly(coeffs, x), by_name=True)[0].name == group
    check_roots(res)


def test_closed_forms():
    assert solve_low([1, 0, -2]).roots == [sp.sqrt(2), -sp.sqrt(2)]
    assert solve_low([1, 0, 0, -2]).roots[0] == sp.cbrt(2)
    assert set(solve_low([1, 0, -10, 0, 1]).roots) == {sp.sqrt(2) + sp.sqrt(3), sp.sqrt(3) - sp.sqrt(2), sp.sqrt(2) - sp.sqrt(3), -sp.sqrt(2) - sp.sqrt(3)}
    assert solve_low([2, -3]).roots == [sp.Rational(3, 2)]
    golden = solve_low([1, -1, -1]).roots
    assert sp.Rational(1, 2) + sp.sqrt(5) / 2 in golden
    res = solve_low([1, 0, 0, 0, 1])                          # x^4 + 1: no sqrt(i) left in the output
    assert not any(r.has(sp.sqrt(sp.I)) for r in res.roots)
    check_roots(res)


def test_reducible_linear_and_repeated():
    res = solve_low([1, -6, 11, -6])
    assert not res.irreducible and res.galois_group is None and sorted(res.roots) == [1, 2, 3]
    res = solve_low([1, -2, 1])
    assert res.roots == [1, 1] and res.real_root_count == 2
    res = solve_low([1, 0, 0, 0, 0][:5])                      # x^4
    assert res.roots == [0, 0, 0, 0]
    res = solve_low(["1/2", 0, "-3/4", 1])
    assert res.galois_group == "S3"
    check_roots(res)
    for bad in ([1], [0, 1, 2], [1, 2, 3, 4, 5, 6]):
        with pytest.raises(ValueError):
            solve_low(bad)


def test_random_polynomials_agree_with_sympy():
    rng = random.Random(41)                                   # solve_low raises if its criteria and SymPy disagree
    seen = set()
    for _ in range(150):
        n = rng.choice([2, 3, 4])
        res = solve_low([rng.choice([1, 1, 2, -3])] + [rng.randint(-6, 6) for _ in range(n)])
        check_roots(res)
        seen.add(res.galois_group)
    assert {"S2", "S3", "S4", None} <= seen


def test_casus_irreducibilis_note():
    assert any("casus irreducibilis" in n for n in solve_low([1, -3, 0, 1]).notes)
    assert solve_low([1, 0, 0, -2]).notes == []


def test_low_degree_proofs():
    def titles(c):
        return [s["title"] for s in proof.build_low_proof(solve_low(c))["steps"]]
    assert titles([1, 0, -2]) == ["Irreducibility", "The group is C₂", "Conclusion"]
    assert "The group is S₃" in titles([1, 0, 0, -2]) and "The group is C₃" in titles([1, -3, 0, 1])
    for c, label in (([1, 0, 0, 0, 1], "V₄"), ([1, 0, -4, 0, 2], "C₄"), ([1, 0, 0, 0, -2], "D₄"), ([1, 0, -7, -3, 1], "A₄"), ([1, 0, 0, -1, -1], "S₄")):
        assert f"The group is {label}" in titles(c)
    assert titles([2, -3]) == ["A linear equation"]
    assert titles([1, -3, 2])[0] == "Factorisation over the rationals"
    rng = random.Random(42)
    for _ in range(80):
        n = rng.choice([1, 2, 3, 4])
        p = proof.build_low_proof(solve_low([rng.choice([1, 2, -3, "1/2"])] + [rng.randint(-5, 5) for _ in range(n)]))
        assert p["heading"] == "Proof of solvability" and all(s["body"].count("$") % 2 == 0 for s in p["steps"])
        assert p["facts"]["real"] + p["facts"]["nonreal"] == n


def test_resolvent_cubic_has_the_right_roots():
    res = solve_low([1, 0, 0, -1, -1])
    r = [complex(v) for v in res.numeric_roots]
    thetas = [r[0] * r[1] + r[2] * r[3], r[0] * r[2] + r[1] * r[3], r[0] * r[3] + r[1] * r[2]]
    for t in thetas:
        assert abs(complex(res.resolvent_cubic.as_expr().subs(sp.Symbol("t"), t))) < 1e-9


# ------------------------------------------------------------------ parser (JavaScript, run with Node)
@pytest.mark.skipif(shutil.which("node") is None, reason="Node.js is not installed")
def test_polynomial_parser():
    out = subprocess.run(["node", "test_parser.js"], cwd=HERE, capture_output=True, text=True, timeout=60)
    assert out.returncode == 0, out.stderr
    assert "behave as expected" in out.stdout


# ------------------------------------------------------------------ sextic group action
@pytest.mark.parametrize("name", sorted(SEXTIC_EXAMPLES))
def test_sextic_group_action(name):
    res = sextic.solve_sextic([1] + SEXTIC_EXAMPLES[name], with_action=True)
    action = res.action
    assert action is not None
    G = PermutationGroup([Permutation(g) for g in action["generators"]])
    assert G.order() == sextic.GROUPS[name]["order"] and G.is_transitive()
    if action["elements"] is not None:
        assert len(action["elements"]) == G.order()
        assert all(G.contains(Permutation(e)) for e in action["elements"][:30])
    nums = [complex(v) for v in res.numeric_roots]            # complex conjugation is always a Galois symmetry
    conj = [min(range(6), key=lambda j: abs(nums[j] - nums[i].conjugate())) for i in range(6)]
    assert G.contains(Permutation(conj))
    assert bool(res.blocks["triples"]) == ("triples" in res.structures) and bool(res.blocks["pairs"]) == ("pairs" in res.structures)
    for partitions in res.blocks.values():
        for part in partitions:
            assert all(sextic._preserves(g, part) for g in action["generators"])
    assert G.is_solvable == sextic.GROUPS[name]["solvable"]


def test_composition_factors():
    assert sextic.composition_factors("S6") == ["C_2", "A_6"] and sextic.composition_factors("PSL2F5") == ["A_5"]
    for name, g in sextic.GROUPS.items():
        factors = sextic.composition_factors(name)
        order = 1
        for f in factors:
            order *= {"A_5": 60, "A_6": 360}.get(f) or int(f[2:])
        assert order == g["order"], name


def test_action_is_off_by_default():
    assert sextic.solve_sextic([1, 0, 0, 0, 0, 0, -2]).action is None


# ------------------------------------------------------------------ API
@pytest.fixture()
def client():
    return webapp.app.test_client()


def test_api_low_degrees(client):
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "-4", "0", "2"]}).get_json()
    assert d["ok"] and d["degree"] == 4 and d["kind"] == "low" and d["group"]["name"] == "C4" and d["method"] == "Ferrari's method"
    assert len(d["roots"]) == 4 and len(d["numeric"]) == 4 and d["details"]["resolvent_cubic"]
    d = client.post("/api/solve", json={"coeffs": ["1", "-3", "0", "1"]}).get_json()
    assert d["degree"] == 3 and d["group"]["name"] == "A3" and d["group"]["latex"] == "C_3" and d["notes"]
    d = client.post("/api/solve", json={"coeffs": ["1", "-1", "-1"]}).get_json()
    assert d["degree"] == 2 and d["method"] == "the quadratic formula" and d["proof"]["facts"]["order"] == 2
    d = client.post("/api/solve", json={"coeffs": ["2", "-3"]}).get_json()
    assert d["degree"] == 1 and d["group"] is None and d["roots"] == ["\\frac{3}{2}"]
    d = client.post("/api/solve", json={"coeffs": ["1", "-6", "11", "-6"]}).get_json()
    assert d["kind"] == "reducible" and d["solvable"]
    assert client.post("/api/solve", json={"coeffs": ["0", "1", "2"]}).status_code == 400
    f = client.post("/api/formats", json={"coeffs": ["1", "0", "0", "-2"], "digits": 40}).get_json()
    assert f["ok"] and len(f["roots"]) == 3 and f["special"]["hypergeometric"] is None
    assert client.post("/api/prove", json={"coeffs": ["1", "0", "-2"]}).get_json()["status"] == "not_applicable"


def test_api_sextic_action(client):
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "0", "0", "-2"]}).get_json()
    a = d["action"]
    assert a["order"] == 12 and len(a["elements"]) == 12 and a["solvable"] and a["factors"] == ["C_2", "C_2", "C_3"]
    assert len(a["blocks"]["triples"]) == 1 and len(a["blocks"]["pairs"]) == 1
    d = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "0", "-1", "-1"]}).get_json()
    assert d["action"]["order"] == 720 and d["action"]["elements"] is None and not d["action"]["solvable"]
    assert d["action"]["blocks"] == {"triples": [], "pairs": []}


def test_page_has_the_polynomial_box(client):
    html = client.get("/").data.decode()
    assert 'id="poly"' in html and "parser.js" in html and 'id="a5"' not in html
    assert client.get("/static/parser.js").status_code == 200


# ------------------------------------------------------------------ group action for degrees 2-4
def check_action(res):
    n, action = res.degree, res.action
    assert action is not None
    G = PermutationGroup([Permutation(g, size=n) for g in action["generators"]])
    assert G.order() == GROUPS[res.galois_group]["order"] == len(action["elements"]) and G.is_transitive()
    assert all(G.contains(Permutation(e, size=n)) for e in action["elements"])
    nums = [complex(sp.N(v, 30)) for v in res.numeric_roots]      # complex conjugation is always a Galois symmetry
    conj = [min(range(n), key=lambda j: abs(nums[j] - nums[i].conjugate())) for i in range(n)]
    assert G.contains(Permutation(conj, size=n))
    for part in res.blocks.get("pairs", []):
        blocks = {frozenset(b) for b in part}
        assert all(frozenset(g[i] for i in b) in blocks for g in action["generators"] for b in part)
    return G


@pytest.mark.parametrize("coeffs, group, block_systems", [
    ([1, 0, -2], "S2", 0), ([1, 0, 0, -2], "S3", 0), ([1, -3, 0, 1], "A3", 0),
    ([1, 0, 0, 0, 1], "V", 3), ([1, 0, -10, 0, 1], "V", 3), ([1, 0, -4, 0, 2], "C4", 1), ([1, 1, 1, 1, 1], "C4", 1),
    ([1, 0, 0, 0, -2], "D4", 1), ([3, 0, 1, 0, 6], "D4", 1), ([1, 0, -7, -3, 1], "A4", 0), ([1, 0, 0, -1, -1], "S4", 0),
])
def test_low_degree_group_action(coeffs, group, block_systems):
    res = solve_low(coeffs)
    assert res.galois_group == group
    G = check_action(res)
    assert len(res.blocks.get("pairs", [])) == block_systems
    assert G.is_cyclic == (group in ("S2", "A3", "C4")) and G.is_abelian == (group in ("S2", "A3", "C4", "V"))


def test_dihedral_and_cyclic_quartics_fix_the_rational_pairing():
    """For D4 and C4 the preserved pairing is the one whose value is the rational root of the resolvent cubic."""
    for coeffs in ([1, 0, 0, 0, -2], [1, 0, -4, 0, 2], [1, 0, 3, 0, 1][:5], [1, 2, 0, -3, 5]):
        res = solve_low(coeffs)
        if res.galois_group not in ("D4", "C4"):
            continue
        (a, b), (c, d) = res.blocks["pairs"][0]
        v = res.numeric_roots
        theta = sp.N(v[a] * v[b] + v[c] * v[d], 30)
        assert abs(sp.im(theta)) < 1e-20 and abs(res.resolvent_cubic.as_expr().subs(sp.Symbol("t"), sp.nsimplify(sp.re(theta), rational=True, tolerance=1e-15))) == 0


def test_group_action_on_random_polynomials():
    rng = random.Random(43)
    seen = set()
    for _ in range(160):
        n = rng.choice([2, 3, 4, 4])
        coeffs = [rng.choice([1, 1, 2, -3])] + [rng.randint(-6, 6) for _ in range(n)]
        if n == 4 and rng.random() < 0.5:
            coeffs = [1, 0, rng.randint(-6, 6), 0, rng.randint(-6, 6)]        # biquadratics: D4, C4 and V4 turn up
        res = solve_low(coeffs)
        if res.irreducible:
            check_action(res)
            seen.add(res.galois_group)
        else:
            assert res.action is None
    assert {"S2", "S3", "S4", "D4", "V"} <= seen


def test_api_low_degree_action(client):
    a = client.post("/api/solve", json={"coeffs": ["1", "0", "0", "0", "-2"]}).get_json()["action"]
    assert a["order"] == 8 and len(a["elements"]) == 8 and a["factors"] == ["C_2", "C_2", "C_2"] and a["solvable"]
    assert a["blocks"]["triples"] == [] and len(a["blocks"]["pairs"]) == 1
    a = client.post("/api/solve", json={"coeffs": ["1", "0", "-2"]}).get_json()["action"]
    assert a["order"] == 2 and a["generators"] == [[1, 0]]
    assert "action" not in client.post("/api/solve", json={"coeffs": ["1", "-3", "2"]}).get_json()      # reducible
    assert "action" not in client.post("/api/solve", json={"coeffs": ["2", "-3"]}).get_json()           # linear

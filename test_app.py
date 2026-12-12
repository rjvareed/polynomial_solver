"""Tests for the web layer.  Run with:  .venv/bin/python -m pytest -q test_app.py"""
import pytest

import app as webapp


@pytest.fixture()
def client():
    return webapp.app.test_client()


def solve(client, coeffs):
    return client.post("/api/solve", json={"coeffs": coeffs})


def test_index_and_static(client):
    r = client.get("/")
    assert r.status_code == 200 and b"Can this equation be solved by radicals?" in r.data
    assert b"{{KATEX}}" not in r.data and b"katex.min.js" in r.data
    assert "frame-ancestors 'none'" in r.headers["Content-Security-Policy"]
    assert client.get("/static/app.js").status_code == 200
    assert client.get("/static/style.css").status_code == 200
    assert client.get("/healthz").get_json() == {"ok": True}


def test_solvable_radical(client):
    d = solve(client, ["1", "0", "0", "0", "15", "12"]).get_json()
    assert d["ok"] and d["kind"] == "radical" and d["solvable"] and d["group"]["name"] == "F20"
    assert len(d["formula"]) == 5 and len(d["terms"]) == 4 and len(d["roots_full"]) == 5
    assert d["closed_form"] and "\\sqrt[5]" in d["closed_form"]
    assert d["check_places"] >= 40 and len(d["numeric"]) == 5
    assert d["details"]["resolvent_root"] == 0


def test_casus_irreducibilis_has_no_real_closed_form(client):
    d = solve(client, [1, 1, -4, -3, 3, 1]).get_json()
    assert d["group"]["name"] == "C5" and d["real_root_count"] == 5 and d["closed_form"] is None
    assert all(p["im"] == 0 for p in d["numeric"])


def test_unsolvable(client):
    d = solve(client, ["1", "0", "0", "0", "-1", "-1"]).get_json()
    assert d["ok"] and d["kind"] == "unsolvable" and not d["solvable"] and d["group"]["name"] == "S5"
    assert "formula" not in d and "roots" not in d and d["details"]["resolvent_root"] is None


def test_reducible(client):
    d = solve(client, ["1", "0", "0", "0", "0", "-1"]).get_json()
    assert d["kind"] == "reducible" and d["group"] is None and len(d["roots"]) == 5 and d["definitions"] == []
    d = solve(client, ["1", "1", "-1", "0", "3", "-4"]).get_json()
    assert d["kind"] == "reducible" and d["definitions"], "long quartic output should be shared out"


def test_fractions_decimals_and_blank(client):
    a = solve(client, ["1/2", "", "0", "0", "-2.5", "6"]).get_json()
    assert a["ok"] and a["group"]["name"] == "D5"
    assert solve(client, ["−1", "0", "0", "0", "5", "−12"]).get_json()["group"]["name"] == "D5"   # unicode minus


@pytest.mark.parametrize("coeffs, fragment", [
    (["0", "1", "1", "1", "1", "1"], "non-zero"),
    (["1", "0", "0", "0", "0", "1e9"], "integer"),
    (["1", "0", "0", "0", "0", "x"], "integer"),
    (["1", "0", "0", "0", "0", "1/0"], "zero denominator"),
    (["1", "0", "0", "0", "0", "9" * 41], "too long"),
    (["1"], "degree 1 to 60"),
    (["1"] * 62, "degree 1 to 60"),
    ("nonsense", "degree 1 to 60"),
    (["1", "0", "0", "0", "0", {"a": 1}], "integer"),
])
def test_bad_input(client, coeffs, fragment):
    r = solve(client, coeffs)
    assert r.status_code == 400
    d = r.get_json()
    assert not d["ok"] and fragment in d["error"]


def test_non_json_and_oversized_body(client):
    assert client.post("/api/solve", data="hello", content_type="text/plain").status_code == 400
    assert client.post("/api/solve", data="x" * 10000, content_type="application/json").status_code == 413


def test_timeout_is_reported_cleanly(client, monkeypatch):
    monkeypatch.setattr(webapp, "SOLVE_TIMEOUT", 0.05)
    r = solve(client, ["1", "0", "0", "0", "0", "-" + "7" * 39])
    assert r.status_code == 504 and "did not finish" in r.get_json()["error"]
    # the server is still healthy afterwards
    assert solve(client, ["1", "0", "0", "0", "0", "-2"]).status_code in (200, 504)


def test_prove(client, monkeypatch):
    d = client.post("/api/prove", json={"coeffs": ["1", "0", "0", "0", "15", "12"]}).get_json()
    assert d["ok"] and d["status"] == "verified"
    d = client.post("/api/prove", json={"coeffs": ["1", "0", "0", "0", "-1", "-1"]}).get_json()
    assert d["status"] == "not_applicable"
    monkeypatch.setattr(webapp, "PROVE_TIMEOUT", 0.05)
    d = client.post("/api/prove", json={"coeffs": ["1", "0", "0", "0", "-5", "12"]}).get_json()
    assert d["status"] == "timeout"

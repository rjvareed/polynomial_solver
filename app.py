"""Web application around quintic.py.

    GET  /            the single-page interface
    POST /api/solve   {"coeffs": ["1","0","0","0","15","12"]}  ->  analysis as JSON (LaTeX strings);
                      degrees 1 to 10 in full, degrees 11 to 60 by general arguments (see general.py)
    POST /api/prove   same body  ->  {"status": "verified" | "failed" | "timeout"}
    POST /api/formats {"coeffs": [...], "digits": 50}  ->  RootOf boxes, decimals, special functions
    GET  /api/search  databases of classified quintics to decics (see api_search())
    GET  /api/stats   Galois-group counts for all monic quintics up to a coefficient bound
    GET  /healthz     liveness probe

Each computation runs in a forked child process so that a pathological input
can be cut off after a time limit without taking a server worker down with it.

Environment:
    QUINTIC_SOLVE_TIMEOUT   seconds allowed for /api/solve   (default 20)
    QUINTIC_PROVE_TIMEOUT   seconds allowed for /api/prove   (default 90)
"""
from __future__ import annotations

import json
import multiprocessing
import os
import random
import re
import time
from pathlib import Path

import sympy as sp
from flask import Flask, Response, jsonify, request

import decic
import formats
import general
import lowdegree
import nonic
import octic
import proof
import quintic
import septic
import sextic

BASE = Path(__file__).resolve().parent
STATIC = BASE / "static"
KATEX_VERSION = "0.16.11"
KATEX_CDN = f"https://cdn.jsdelivr.net/npm/katex@{KATEX_VERSION}/dist"

SOLVE_TIMEOUT = float(os.environ.get("QUINTIC_SOLVE_TIMEOUT", "20"))
PROVE_TIMEOUT = float(os.environ.get("QUINTIC_PROVE_TIMEOUT", "90"))
MAX_COEFF_LENGTH = 40
FORMATS_MAX_DEGREE = 20          # exact isolation of complex roots gets slow beyond this
# integers, fractions and plain decimals; no exponents (they allow absurdly large numbers)
_NUMBER = re.compile(r"^[+-]?(\d+(\.\d*)?|\.\d+)(/\d+)?$")

GROUPS = {
    "C5": {"latex": "C_5", "order": 5, "description": "cyclic group"},
    "D5": {"latex": "D_5", "order": 10, "description": "dihedral group"},
    "F20": {"latex": "F_{20}", "order": 20, "description": "Frobenius group AGL(1,5)"},
    "A5": {"latex": "A_5", "order": 60, "description": "alternating group (simple)"},
    "S5": {"latex": "S_5", "order": 120, "description": "symmetric group"},
}

sextic.warm_group_tables()          # built once here, inherited by the forked computation processes
septic.warm_tables()
octic.warm_tables()
nonic.warm_tables()
decic.warm_tables()

app = Flask(__name__, static_folder=str(STATIC), static_url_path="/static")
app.config["MAX_CONTENT_LENGTH"] = 8192
app.json.sort_keys = False


# --------------------------------------------------------------------------
# Result -> JSON
# --------------------------------------------------------------------------
def _latex(expr) -> str:
    return sp.latex(expr)


def _factorisation(res) -> str:
    lc = res.poly.LC() / sp.Mul(*[f.LC() ** m for f, m in res.factors])
    parts = [] if lc == 1 else [_latex(lc)]
    for f, m in res.factors:
        body = _latex(f.as_expr())
        if f.as_expr().is_Add or (lc == 1 and len(res.factors) == 1 and m == 1):
            body = rf"\left({body}\right)" if f.as_expr().is_Add else body
        parts.append(body if m == 1 else f"{body}^{{{m}}}")
    return r"\,".join(parts)


def _numeric(v) -> dict:
    v = sp.N(v, 30)
    re, im = sp.re(v), sp.im(v)
    if im != 0 and abs(re) < sp.Float("1e-25"):              # purely imaginary: no "0 +" in front
        text = ("-" if im < 0 else "") + f"{sp.N(abs(im), 12)} i"
    else:
        text = quintic._fmt_num(v, 12)
    return {"re": float(re), "im": float(im), "text": text}


def serialize(res: quintic.QuinticResult) -> dict:
    out = {
        "polynomial": _latex(res.poly.as_expr()),
        "irreducible": res.irreducible,
        "solvable": res.solvable,
        "group": dict(GROUPS[res.galois_group], name=res.galois_group) if res.galois_group else None,
        "factorisation": None if res.irreducible else _factorisation(res),
        "notes": list(res.notes),
        "real_root_count": res.real_root_count,
        "numeric": [_numeric(v) for v in res.numeric_roots],
        "check_places": None,
        "kind": "reducible" if not res.irreducible else ("radical" if res.solvable else "unsolvable"),
    }
    if res.max_error is not None:
        out["check_places"] = 45 if res.max_error < sp.Float("1e-45") else int(-sp.log(res.max_error, 10))

    if res.irreducible:
        out["details"] = {
            "discriminant": _latex(res.discriminant),
            "scale": res.scale,
            "resolvent": _latex(res.resolvent.as_expr()),
            "resolvent_root": res.resolvent_root,
            "transform": res.resolvent_transform,
            "precision": res.precision,
        }

    if res.irreducible and res.solvable:
        formula = []
        for m in range(5):
            pieces = [] if res.constant == 0 else [_latex(res.constant)]
            for t in res.terms:
                e = (t.k - t.j * m) % 5
                zeta = "" if e == 0 else (r"\zeta\," if e == 1 else rf"\zeta^{{{e}}}")
                pieces.append(rf"{zeta}\rho_{{{t.j}}}")
            formula.append({"lhs": f"x_{{{m}}}", "rhs": " + ".join(pieces).replace("+ -", "- ")})
        out["formula"] = formula
        out["terms"] = [{"name": rf"\rho_{{{t.j}}}", "latex": _latex(t.expr)} for t in res.terms]
        out["closed_form"] = (
            _latex(res.constant + sum(t.expr for t in res.terms)) if all(t.k == 0 for t in res.terms) else None
        )
        out["roots_full"] = [_latex(e) for e in res.roots]
    elif res.solvable:
        shown, defs = quintic.compact_roots(res.roots)
        out["roots"] = [_latex(e) for e in shown]
        out["definitions"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in defs]
    out["proof"] = proof.build_proof(res)
    out["degree"] = 5
    return out


def serialize_sextic(res: sextic.SexticResult) -> dict:
    group = None
    if res.galois_group:
        g = sextic.GROUPS[res.galois_group]
        group = {"name": res.galois_group, "latex": g["latex"], "order": g["order"],
                 "description": f"{g['description']} (6T{g['t']})"}
    out = {
        "degree": 6,
        "polynomial": _latex(res.poly.as_expr()),
        "irreducible": res.irreducible,
        "solvable": res.solvable,
        "group": group,
        "factorisation": None if res.irreducible else _factorisation(res),
        "notes": list(res.notes),
        "real_root_count": res.real_root_count,
        "numeric": [_numeric(v) for v in res.numeric_roots],
        "check_places": None,
        "kind": "reducible" if not res.irreducible else ("sextic" if res.solvable else "unsolvable"),
    }
    if res.max_error is not None and res.solvable:
        out["check_places"] = 45 if res.max_error < sp.Float("1e-45") else int(-sp.log(res.max_error, 10))
    if res.irreducible:
        out["details"] = {"discriminant": _latex(res.discriminant), "scale": res.scale, "precision": res.precision,
                          "structures": res.structures}
    if res.irreducible and res.solvable:
        det = res.detail
        out["structure"] = res.structure
        if res.structure == "triples":
            d = det["d"]
            out["summary"] = (f"Over $\\mathbb{{Q}}(\\sqrt{{{d}}})$ the sextic is a product of two conjugate cubics, "
                              "each solved by Cardano's formula.")
        else:
            w = sp.Symbol("w")
            W = _latex(det["W"].as_expr().subs(sp.Symbol("t"), w))
            out["summary"] = (f"The roots pair up: $f$ is a product of three quadratics whose coefficients lie in the "
                              f"cubic field generated by a root of ${W}$. Solve that cubic, then three quadratics.")
        out["lines"] = [{"lhs": f"x_{{{i}}}", "rhs": _latex(e)} for i, e in enumerate(res.lines)]
        out["where"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in res.where]
        out["roots_full"] = [_latex(e) for e in res.roots]
    elif not res.irreducible:
        exact = [r for r, mult in res.roots for _ in range(mult)]
        shown, defs = quintic.compact_roots(exact) if exact else ([], [])
        out["roots"] = [_latex(e) for e in shown]
        out["definitions"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in defs]
        missing = [p for p in res.parts if p["roots"] is None]
        if missing:
            out["unsolved"] = {"factor": _latex(missing[0]["factor"].as_expr()), "group": GROUPS[missing[0]["group"]]["latex"]}
    out["proof"] = proof.build_sextic_proof(res)
    if res.action is not None:
        g = sextic.GROUPS[res.galois_group]
        out["action"] = {
            "order": g["order"],
            "generators": res.action["generators"],
            "elements": res.action["elements"] if g["order"] <= 72 else None,
            "blocks": {kind: [[list(b) for b in part] for part in parts] for kind, parts in res.blocks.items()},
            "factors": sextic.composition_factors(res.galois_group),
            "solvable": g["solvable"],
        }
    return out


def _septic_radicals(res: septic.SepticResult, lhs: str = "x") -> dict:
    """The seventh-root formula of a solvable irreducible septic, as LaTeX pieces."""
    formula = []
    for mm in range(7):
        pieces = [] if res.constant == 0 else [_latex(res.constant)]
        for t in res.terms:
            e = (t["k"] - t["j"] * mm) % 7
            zeta = "" if e == 0 else (r"\zeta\," if e == 1 else rf"\zeta^{{{e}}}")
            pieces.append(rf"{zeta}\rho_{{{t['j']}}}")
        formula.append({"lhs": f"{lhs}_{{{mm}}}", "rhs": " + ".join(pieces).replace("+ -", "- ")})
    return {
        "formula": formula,
        "terms": [{"name": rf"\rho_{{{t['j']}}}", "latex": _latex(t["coeff"] * sp.root(t["radicand"], 7))} for t in res.terms],
        "where": [{"name": _latex(sym), "latex": _latex(e)} for sym, e in res.where],
        "cubic": _latex(res.cubic.as_expr().subs(sp.Symbol("t"), sp.Symbol("w"))) if res.cubic is not None else None,
        "zeta": _latex(septic.zeta7_powers()[1]),
    }


def serialize_septic(res: septic.SepticResult) -> dict:
    group = None
    if res.galois_group:
        g = septic.GROUPS[res.galois_group]
        group = {"name": res.galois_group, "latex": g["latex"], "order": g["order"],
                 "description": f"{g['description']} (7T{g['t']})"}
    out = {
        "degree": 7,
        "polynomial": _latex(res.poly.as_expr()),
        "irreducible": res.irreducible,
        "solvable": res.solvable,
        "group": group,
        "factorisation": None if res.irreducible else _factorisation(res),
        "notes": list(res.notes),
        "real_root_count": res.real_root_count,
        "numeric": [_numeric(v) for v in res.numeric_roots],
        "check_places": None,
        "kind": "reducible" if not res.irreducible else ("septic" if res.solvable else "unsolvable"),
    }
    if res.irreducible:
        rows = []
        if res.resolvent_root is not None:
            rows.append({"label": "Rational root of the degree-120 resolvent", "tex": str(res.resolvent_root)})
            rows.append({"label": "Quotient resolvent", "tex": _latex(sp.factor(res.quotient_poly.as_expr()))})
        if res.outside:
            rows.append({"label": f"Factor degrees modulo {res.outside[0]}", "text": ", ".join(map(str, res.outside[1]))})
        if res.fano_value is not None:
            rows.append({"label": "Fano-plane invariant", "tex": str(res.fano_value)})
        out["details"] = {"discriminant": _latex(res.discriminant), "scale": res.scale, "precision": res.precision, "rows": rows}
        g = septic.GROUPS[res.galois_group]
        act = res.action
        m = res.quotient_order
        if res.solvable:
            which = {1: "only the rotations $i \\mapsto i + b$", 2: "the rotations and reflections $i \\mapsto \\pm i + b$",
                     3: "the maps $i \\mapsto ai + b$ with $a \\in \\{1, 2, 4\\}$", 6: "all the maps $i \\mapsto ai + b$"}[m]
            note = (f"The roots are numbered around the heptagon so that the group consists of {which} modulo 7. "
                    "A rotation or reflection keeps the heptagon; the other multipliers turn it into a star.")
        elif res.galois_group == "PSL32":
            note = ("The group preserves a Fano plane on the roots: the seven triangles drawn are its lines, any two of "
                    "which share exactly one root, and every symmetry maps lines to lines.")
        elif res.galois_group == "A7":
            note = "Every even permutation of the seven roots occurs."
        else:
            note = "Every permutation of the seven roots occurs."
        if res.solvable:
            if res.max_error is not None:
                out["check_places"] = 45 if res.max_error < sp.Float("1e-45") else int(-sp.log(res.max_error, 10))
            formula = []
            for mm in range(7):
                pieces = [] if res.constant == 0 else [_latex(res.constant)]
                for t in res.terms:
                    e = (t["k"] - t["j"] * mm) % 7
                    zeta = "" if e == 0 else (r"\zeta\," if e == 1 else rf"\zeta^{{{e}}}")
                    pieces.append(rf"{zeta}\rho_{{{t['j']}}}")
                formula.append({"lhs": f"x_{{{mm}}}", "rhs": " + ".join(pieces).replace("+ -", "- ")})
            out["formula"] = formula
            out["terms"] = [{"name": rf"\rho_{{{t['j']}}}", "latex": _latex(t["coeff"] * sp.root(t["radicand"], 7))}
                            for t in res.terms]
            out["where"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in res.where]
            out["cubic"] = _latex(res.cubic.as_expr().subs(sp.Symbol("t"), sp.Symbol("w"))) if res.cubic is not None else None
            out["zeta"] = _latex(septic.zeta7_powers()[1])
            closed = None
            if res.real_root_count == 1 and all(t["k"] == 0 for t in res.terms):
                closed = _latex(res.constant + sum(t["coeff"] * sp.root(t["radicand"], 7) for t in res.terms))
                if len(closed) > 700:
                    closed = None
            out["closed_form"] = closed
            out["roots_full"] = [_latex(e) for e in res.radical_roots]
        out["action"] = {
            "order": g["order"], "generators": act["generators"],
            "elements": act["elements"] if act["elements"] is not None and g["order"] <= 42 else None,
            "blocks": {"triples": [], "pairs": []}, "edges": act["edges"], "lines": act["lines"],
            "factors": g["factors"], "solvable": g["solvable"], "note": note, "home": act.get("home"),
        }
    else:
        if res.max_error is not None and res.solvable:
            out["check_places"] = 45 if res.max_error < sp.Float("1e-45") else int(-sp.log(res.max_error, 10))
        exact = [r for r, mult in res.roots for _ in range(mult)]
        shown, defs = quintic.compact_roots(exact) if exact else ([], [])
        out["roots"] = [_latex(e) for e in shown]
        out["definitions"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in defs]
        missing = [p for p in res.parts if p["roots"] is None]
        if missing:
            part = missing[0]
            tex = GROUPS[part["group"]]["latex"] if part["factor"].degree() == 5 else sextic.GROUPS[part["group"]]["latex"]
            out["unsolved"] = {"factor": _latex(part["factor"].as_expr()), "group": tex, "degree": part["factor"].degree()}
    out["proof"] = proof.build_septic_proof(res)
    return out


def _octic_group(key: str) -> dict:
    g = octic.GROUPS[key]
    return {"name": key, "latex": g["latex"], "order": g["order"], "description": f"{g['description']} ({key})"}


def _factor_group_tex(part) -> str:
    deg = part["factor"].degree()
    if deg == 5:
        return GROUPS[part["group"]]["latex"]
    return {6: sextic.GROUPS, 7: septic.GROUPS, 8: octic.GROUPS, 9: nonic.GROUPS}[deg][part["group"]]["latex"]


def serialize_octic(res: octic.OcticResult) -> dict:
    og = octic.og
    out = {
        "degree": 8,
        "polynomial": _latex(res.poly.as_expr()),
        "irreducible": res.irreducible,
        "solvable": res.solvable,
        "group": _octic_group(res.galois_group) if res.galois_group else None,
        "factorisation": None if res.irreducible else _factorisation(res),
        "notes": list(res.notes),
        "real_root_count": res.real_root_count,
        "numeric": [_numeric(v) for v in res.numeric_roots],
        "check_places": None,
        "kind": "reducible" if not res.irreducible else ("octic" if res.solvable else "unsolvable"),
    }
    if res.max_error is not None and res.solvable:
        out["check_places"] = 45 if res.max_error < sp.Float("1e-45") else int(-sp.log(res.max_error, 10))
    if res.irreducible:
        G = og.BY_KEY[res.galois_group]
        rows = []
        for s in res.steps:
            label = f"8T{s['from']} to 8T{s['to']}"
            if s["even"]:
                rows.append({"label": label, "text": "the discriminant is a perfect square"})
            else:
                rows.append({"label": label, "text": f"an invariant with {s['index']} values takes the integer value "
                                                     f"{s['value']} exactly once"})
        for e in res.excluded:
            why = {"parity": "the discriminant is not a square",
                   "resolvent": f"none of the {e['index']} values of its invariant is an integer"}.get(e["why"])
            if e["why"] == "type":
                why = f"factor degrees {', '.join(map(str, e['pattern']))} modulo {e['prime']}"
            rows.append({"label": f"Not inside 8T{e['t']}", "text": why})
        blocks = res.action["blocks"]
        found = ([f"four blocks of two ({len(blocks['pairs'])} way{'s' if len(blocks['pairs']) != 1 else ''})"] if blocks["pairs"] else []) + \
                ([f"two blocks of four ({len(blocks['quads'])} way{'s' if len(blocks['quads']) != 1 else ''})"] if blocks["quads"] else [])
        rows.append({"label": "Block systems", "text": "; ".join(found) if found else "none: the group is primitive"})
        out["details"] = {"discriminant": _latex(res.discriminant), "scale": res.scale, "precision": res.precision, "rows": rows}
        if blocks["pairs"] or blocks["quads"]:
            note = None
        elif res.galois_group in ("8T25", "8T36", "8T48"):
            note = ("No partition of the roots into blocks is preserved, so the group is primitive. The eight roots "
                    "behave like the eight points of the space $\\mathbb{F}_2^3$ (the corners of a cube): the group "
                    "contains the eight translations, and its other elements are linear maps of that space.")
        elif res.galois_group in ("8T37", "8T43"):
            note = ("No partition of the roots into blocks is preserved, so the group is primitive. The eight roots "
                    "behave like the points $\\infty, 0, 1, \\dots, 6$ of the projective line over $\\mathbb{F}_7$, "
                    "and the group acts on them by the maps $z \\mapsto (az + b)/(cz + d)$.")
        elif res.galois_group == "8T49":
            note = "Every even permutation of the eight roots occurs."
        else:
            note = "Every permutation of the eight roots occurs."
        out["action"] = {
            "order": G.order, "generators": res.action["generators"], "elements": res.action["elements"],
            "blocks": {"triples": [], "pairs": blocks["pairs"], "quads": blocks["quads"]},
            "factors": G.factors, "solvable": G.solvable, "note": note,
        }
    if res.irreducible and res.solvable:
        det = res.detail
        out["structure"] = res.structure
        if res.structure == "pairs":
            W = _latex(det["W"].as_expr().subs(sp.Symbol("t"), sp.Symbol("w")))
            out["summary"] = ("The roots pair up: $f$ is a product of four quadratics whose coefficients lie in the "
                              f"quartic field generated by a root of ${W}$. Solve that quartic, then four quadratics.")
        elif res.structure == "quads":
            out["summary"] = (f"Over $\\mathbb{{Q}}(\\sqrt{{{det['d']}}})$ the octic is a product of two conjugate "
                              "quartics, each solved by Ferrari's method.")
        else:
            B = _latex(det["septic"].as_expr().subs(sp.Symbol("t"), sp.Symbol("b")))
            inner = septic.GROUPS[res.inner.galois_group]
            out["summary"] = ("The Galois group is primitive, so the roots do not split into blocks. Instead every root "
                              "is a rational number plus a signed sum of seven square roots.")
            out["inner"] = dict(_septic_radicals(res.inner, "b"), polynomial=B, group=inner["latex"],
                                roots_full=[_latex(e) for e in res.inner.radical_roots],
                                negative=sum(1 for v in det["negative"] if v))
        out["lines"] = [{"lhs": f"x_{{{i}}}", "rhs": _latex(e)} for i, e in enumerate(res.lines)]
        out["where"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in res.where]
        out["roots_full"] = [_latex(e) for e in res.roots] if res.roots is not None else None
    elif not res.irreducible:
        exact = [r for r, mult in res.roots for _ in range(mult)]
        shown, defs = quintic.compact_roots(exact) if exact else ([], [])
        out["roots"] = [_latex(e) for e in shown]
        out["definitions"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in defs]
        missing = [p for p in res.parts if p["roots"] is None]
        if missing:
            part = missing[0]
            out["unsolved"] = {"factor": _latex(part["factor"].as_expr()), "group": _factor_group_tex(part),
                               "degree": part["factor"].degree()}
    out["proof"] = proof.build_octic_proof(res)
    return out


def _nonic_group(key: str) -> dict:
    g = nonic.GROUPS[key]
    return {"name": key, "latex": g["latex"], "order": g["order"], "description": f"{g['description']} ({key})"}


def serialize_nonic(res: nonic.NonicResult) -> dict:
    ng = nonic.ng
    out = {
        "degree": 9,
        "polynomial": _latex(res.poly.as_expr()),
        "irreducible": res.irreducible,
        "solvable": res.solvable,
        "group": _nonic_group(res.galois_group) if res.galois_group else None,
        "factorisation": None if res.irreducible else _factorisation(res),
        "notes": list(res.notes),
        "real_root_count": res.real_root_count,
        "numeric": [_numeric(v) for v in res.numeric_roots],
        "check_places": None,
        "kind": "reducible" if not res.irreducible else ("nonic" if res.solvable else "unsolvable"),
    }
    if res.max_error is not None and res.solvable:
        out["check_places"] = 45 if res.max_error < sp.Float("1e-45") else int(-sp.log(res.max_error, 10))
    if res.irreducible:
        G = ng.BY_KEY[res.galois_group]
        rows = []
        for s in res.steps:
            label = f"9T{s['from']} to 9T{s['to']}"
            if s["even"]:
                rows.append({"label": label, "text": "the discriminant is a perfect square"})
            else:
                rows.append({"label": label, "text": f"an invariant with {s['index']} values takes the integer value "
                                                     f"{s['value']} exactly once"})
        for e in res.excluded:
            why = {"parity": "the discriminant is not a square",
                   "resolvent": f"none of the {e['index']} values of its invariant is an integer"}.get(e["why"])
            if e["why"] == "type":
                why = f"factor degrees {', '.join(map(str, e['pattern']))} modulo {e['prime']}"
            rows.append({"label": f"Not inside 9T{e['t']}", "text": why})
        triples = res.action["blocks"]["triples"]
        rows.append({"label": "Block systems",
                     "text": f"three blocks of three ({len(triples)} way{'s' if len(triples) != 1 else ''})" if triples
                     else "none: the group is primitive"})
        out["details"] = {"discriminant": _latex(res.discriminant), "scale": res.scale, "precision": res.precision, "rows": rows}
        if triples:
            note = None
        elif G.solvable:
            note = ("No partition of the roots into blocks is preserved, so the group is primitive. The nine roots "
                    "behave like the nine points of the plane $\\mathbb{F}_3^2$, drawn here as a 3 by 3 grid: the "
                    "group contains the nine translations, and its other elements are linear maps of the plane.")
        elif res.galois_group in ("9T27", "9T32"):
            note = ("No partition of the roots into blocks is preserved, so the group is primitive. The nine roots "
                    "behave like the points of the projective line over $\\mathbb{F}_8$ (the eight elements of the "
                    "field and $\\infty$), and the group acts on them by the maps $z \\mapsto (az + b)/(cz + d)$"
                    + (", together with $z \\mapsto z^2$." if res.galois_group == "9T32" else "."))
        elif res.galois_group == "9T33":
            note = "Every even permutation of the nine roots occurs."
        else:
            note = "Every permutation of the nine roots occurs."
        out["action"] = {
            "order": G.order, "generators": res.action["generators"], "elements": res.action["elements"],
            "blocks": {"triples": triples, "pairs": [], "quads": []}, "plane": res.action["plane"],
            "factors": G.factors, "solvable": G.solvable, "note": note,
        }
    if res.irreducible and res.solvable:
        det = res.detail
        out["structure"] = res.structure
        W = _latex(det["W"].as_expr().subs(sp.Symbol("t"), sp.Symbol("w")))
        if res.structure == "triples":
            out["summary"] = ("The roots fall into three blocks of three: $f$ is a product of three cubics whose "
                              f"coefficients lie in the cubic field generated by a root of ${W}$. Solve that cubic by "
                              "Cardano's formula, then three more cubics.")
        else:
            out["summary"] = ("The Galois group is primitive, so the roots do not split into blocks. Instead every root "
                              f"is a rational number plus a sum of {2 * det['directions']} cube roots: Lagrange "
                              "resolvents for the nine translations of the plane $\\mathbb{F}_3^2$, built on the roots "
                              f"$w_k$ of ${W}$.")
        if res.structure == "affine":                         # T_0, R_0, T_1, R_1, ... in a fixed order
            power = ("", "\\omega ", "\\omega^{2} ")
            head = "" if det["const"] == 0 else _latex(det["const"]) + " + "
            scale = "" if det["factor"] == 1 else _latex(det["factor"])
            out["lines"] = []
            for i, row in enumerate(det["exponents"]):
                body = " + ".join(f"{power[a]}T_{{{k}}} + {power[(-a) % 3]}R_{{{k}}}" for k, a in enumerate(row))
                out["lines"].append({"lhs": f"x_{{{i}}}", "rhs": f"{head}{scale}\\left({body}\\right)"})
        else:
            out["lines"] = [{"lhs": f"x_{{{i}}}", "rhs": _latex(e)} for i, e in enumerate(res.lines)]
        out["where"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in res.where]
        out["roots_full"] = [_latex(e) for e in res.roots] if res.roots is not None else None
    elif not res.irreducible:
        exact = [r for r, mult in res.roots for _ in range(mult)]
        shown, defs = quintic.compact_roots(exact) if exact else ([], [])
        out["roots"] = [_latex(e) for e in shown]
        out["definitions"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in defs]
        missing = [p for p in res.parts if p["roots"] is None]
        if missing:
            part = missing[0]
            out["unsolved"] = {"factor": _latex(part["factor"].as_expr()), "group": _factor_group_tex(part),
                               "degree": part["factor"].degree()}
    out["proof"] = proof.build_nonic_proof(res)
    return out


def _decic_group(key: str) -> dict:
    g = decic.GROUPS[key]
    return {"name": key, "latex": g["latex"], "order": g["order"], "description": f"{g['description']} ({key})"}


_LINE_F9 = ("No partition of the roots into blocks is preserved, so the group is primitive. The ten roots behave like "
            "the points of the projective line over $\\mathbb{F}_9$ (the nine elements of the field and $\\infty$), and "
            "the group acts on them by ")
_DECIC_NOTES = {
    "10T7": ("No partition of the roots into blocks is preserved, so the group is primitive. The ten roots behave like "
             "the ten pairs that can be chosen from five objects, and the group is $A_5$ permuting the five objects."),
    "10T13": ("No partition of the roots into blocks is preserved, so the group is primitive. The ten roots behave like "
              "the ten pairs that can be chosen from five objects, and the group is $S_5$ permuting the five objects."),
    "10T26": _LINE_F9 + "the maps $z \\mapsto (az + b)/(cz + d)$ with $ad - bc$ a non-zero square.",
    "10T30": _LINE_F9 + "the maps $z \\mapsto (az + b)/(cz + d)$.",
    "10T31": _LINE_F9 + ("the maps $z \\mapsto (az + b)/(cz + d)$ with $ad - bc$ a non-zero square and the maps "
                         "$z \\mapsto (az^3 + b)/(cz^3 + d)$ with $ad - bc$ not a square."),
    "10T32": ("No partition of the roots into blocks is preserved, so the group is primitive. The ten roots behave like "
              "the ten ways of splitting six objects into two triples, and the group is $S_6$ permuting the six objects."),
    "10T35": _LINE_F9 + "the maps $z \\mapsto (az + b)/(cz + d)$, together with $z \\mapsto z^3$.",
    "10T44": "Every even permutation of the ten roots occurs.",
    "10T45": "Every permutation of the ten roots occurs.",
}


def serialize_decic(res: decic.DecicResult) -> dict:
    dg = decic.dg
    out = {
        "degree": 10,
        "polynomial": _latex(res.poly.as_expr()),
        "irreducible": res.irreducible,
        "solvable": res.solvable,
        "group": _decic_group(res.galois_group) if res.galois_group else None,
        "factorisation": None if res.irreducible else _factorisation(res),
        "notes": list(res.notes),
        "real_root_count": res.real_root_count,
        "numeric": [_numeric(v) for v in res.numeric_roots],
        "check_places": None,
        "kind": "reducible" if not res.irreducible else ("decic" if res.solvable else "unsolvable"),
    }
    if res.max_error is not None and res.solvable:
        out["check_places"] = 45 if res.max_error < sp.Float("1e-45") else int(-sp.log(res.max_error, 10))
    if res.irreducible:
        G = dg.BY_KEY[res.galois_group]
        rows = []
        for s in res.steps:
            label = f"10T{s['from']} to 10T{s['to']}"
            if s["even"]:
                rows.append({"label": label, "text": "the discriminant is a perfect square"})
            else:
                rows.append({"label": label, "text": f"an invariant with {s['index']} values takes the integer value "
                                                     f"{s['value']} exactly once"})
        for e in res.excluded:
            why = {"parity": "the discriminant is not a square",
                   "resolvent": f"none of the {e['index']} values of its invariant is an integer"}.get(e["why"])
            if e["why"] == "type":
                why = f"factor degrees {', '.join(map(str, e['pattern']))} modulo {e['prime']}"
            rows.append({"label": f"Not inside 10T{e['t']}", "text": why})
        pairs, halves = res.action["blocks"]["pairs"], res.action["blocks"]["halves"]
        kinds = []
        if pairs:
            kinds.append(f"five blocks of two ({len(pairs)} way{'s' if len(pairs) != 1 else ''})")
        if halves:
            kinds.append("two blocks of five")
        rows.append({"label": "Block systems", "text": " and ".join(kinds) if kinds else "none: the group is primitive"})
        out["details"] = {"discriminant": _latex(res.discriminant), "scale": res.scale, "precision": res.precision, "rows": rows}
        out["action"] = {
            "order": G.order, "generators": res.action["generators"], "elements": res.action["elements"],
            "blocks": {"triples": [], "pairs": pairs, "quads": [], "halves": halves}, "cycles": res.action["cycles"],
            "factors": G.factors, "solvable": G.solvable, "note": _DECIC_NOTES.get(res.galois_group),
        }
    if res.irreducible and res.solvable:
        det = res.detail
        out["structure"] = res.structure
        if res.structure == "pairs":
            W = _latex(det["W"].as_expr().subs(sp.Symbol("t"), sp.Symbol("w")))
            inner = GROUPS[det["quintic_group"]]["latex"]
            out["summary"] = ("The roots pair up: $f$ is a product of five quadratics whose coefficients lie in the "
                              f"quintic field generated by a root of ${W}$. That quintic has Galois group ${inner}$, so "
                              "it is solved with fifth roots; the quadratic formula does the rest.")
            out["lines"] = [{"lhs": f"x_{{{i}}}", "rhs": _latex(e)} for i, e in enumerate(res.lines)]
        else:
            out["summary"] = (f"Over $\\mathbb{{Q}}(\\sqrt{{{det['D']}}})$ the decic is a product of two conjugate "
                              "quintics, and each is solved with Lagrange resolvents: every root is a number of that "
                              "field plus a sum of fifth roots.")
            power = ("", "\\zeta ", "\\zeta^{2} ", "\\zeta^{3} ", "\\zeta^{4} ")
            scale = "" if det["factor"] == 1 else _latex(det["factor"])
            out["lines"] = []
            for i, (const, row) in enumerate(det["shown"]):
                body = " + ".join(f"{power[a]}T_{{{k}}}" + (f" + {power[(-a) % 5]}R_{{{k}}}" if has_r else "")
                                  for a, k, has_r in row)
                if scale or const != 0:
                    body = f"{scale}\\left({body}\\right)" if (scale or len(row) > 1 or row[0][2]) else body
                head = "" if const == 0 else _latex(const) + " + "
                out["lines"].append({"lhs": f"x_{{{i}}}", "rhs": head + body})
        out["where"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in res.where]
        out["roots_full"] = None
    elif not res.irreducible:
        exact = [r for r, mult in res.roots for _ in range(mult)]
        shown, defs = quintic.compact_roots(exact) if exact else ([], [])
        out["roots"] = [_latex(e) for e in shown]
        out["definitions"] = [{"name": _latex(sym), "latex": _latex(e)} for sym, e in defs]
        missing = [p for p in res.parts if p["roots"] is None]
        if missing:
            part = missing[0]
            out["unsolved"] = {"factor": _latex(part["factor"].as_expr()), "group": _factor_group_tex(part),
                               "degree": part["factor"].degree()}
    out["proof"] = proof.build_decic_proof(res)
    return out


def serialize_low(res: lowdegree.LowResult) -> dict:
    group = None
    if res.galois_group:
        g = lowdegree.GROUPS[res.galois_group]
        group = {"name": res.galois_group, "latex": g["latex"], "order": g["order"], "description": g["description"]}
    shown, defs = quintic.compact_roots(res.roots)
    out = {
        "degree": res.degree,
        "polynomial": _latex(res.poly.as_expr()),
        "irreducible": res.irreducible,
        "solvable": True,
        "group": group,
        "factorisation": None if res.irreducible else _factorisation(res),
        "notes": list(res.notes),
        "real_root_count": res.real_root_count,
        "numeric": [_numeric(v) for v in res.numeric_roots],
        "check_places": 45 if res.max_error < sp.Float("1e-45") else int(-sp.log(res.max_error, 10)),
        "kind": "low" if res.irreducible else "reducible",
        "family": lowdegree.NAMES[res.degree],
        "method": lowdegree.METHODS[res.degree],
        "roots": [_latex(e) for e in shown],
        "definitions": [{"name": _latex(sym), "latex": _latex(e)} for sym, e in defs],
        "details": {"discriminant": _latex(res.discriminant) if res.discriminant is not None else None,
                    "resolvent_cubic": _latex(res.resolvent_cubic.as_expr()) if res.resolvent_cubic is not None else None},
        "proof": proof.build_low_proof(res),
    }
    if res.action is not None:
        out["action"] = {
            "order": lowdegree.GROUPS[res.galois_group]["order"],
            "generators": res.action["generators"],
            "elements": res.action["elements"],
            "blocks": {"triples": [], "pairs": res.blocks.get("pairs", [])},
            "factors": lowdegree.COMPOSITION[res.galois_group],
            "solvable": True,
        }
    return out


_GENERAL_METHODS = {
    "pure": "pure equation", "demoivre": "De Moivre's equation", "cyclotomic": "cyclotomic polynomial",
    "real-cyclotomic": "minimal polynomial of a cosine", "tower": "composition of polynomials",
    "tower-block": "composition: symmetries of one block", "reciprocal": "reciprocal polynomial",
    "jordan": "cycle types and Jordan's theorem", "primitive": "primitive group, degree not a prime power",
    "affine": "primitive group, not affine", "burnside": "Burnside's theorem for prime degree",
    "small": "complete solver for degrees up to 10", "none": "no general argument applies",
}
_VERDICT_WORDS = {"solvable": "solvable by radicals", "unsolvable": "not solvable by radicals", "undecided": "not decided"}


def serialize_general(res: general.GeneralResult) -> dict:
    n = res.degree
    first = res.parts[0]
    heading = {"solvable": "Proof of solvability", "unsolvable": "Proof of insolvability",
               "undecided": "What the tests show"}[res.verdict]
    out = {
        "degree": n,
        "polynomial": _latex(res.poly.as_expr()),
        "irreducible": res.irreducible,
        "solvable": res.solvable,
        "verdict": res.verdict,
        "group": first.group if res.irreducible else None,
        "factorisation": None if res.irreducible else _factorisation(res),
        "notes": list(res.notes),
        "real_root_count": res.real_root_count,
        "numeric": [_numeric(v) for v in res.numeric_roots],
        "check_places": None,
        "kind": "general",
        "parts": None, "recipe": [], "links": [], "evidence": None,
    }
    facts = {"real": res.real_root_count, "nonreal": n - res.real_root_count, "order": None}
    rows = []
    if res.irreducible:
        out["summary"] = first.summary
        out["recipe"], out["links"], out["evidence"] = first.recipe, first.links, first.evidence
        out["method"] = first.method
        steps = first.steps
        rows.append({"label": "Argument used", "text": _GENERAL_METHODS.get(first.method, first.method)})
        if first.evidence:
            rows.append({"label": "Primes used", "text": f"{first.evidence['primes']}, up to {first.evidence['largest_prime']}"})
    else:
        out["method"] = "reducible"
        parts = []
        steps = [{"title": "Factorisation", "body": f"Over the rationals, $$f = {out['factorisation']}$$"
                  "Each root of $f$ is a root of one factor, so $f$ is solvable by radicals exactly when every factor is."}]
        for (fac, mult), part in zip(res.factors, res.parts):
            tex = _latex(fac.as_expr())
            parts.append({"factor": tex, "multiplicity": mult, "degree": part.degree, "verdict": part.verdict,
                          "group": part.group["latex"] if part.group else None, "summary": part.summary,
                          "method": _GENERAL_METHODS.get(part.method, part.method),
                          "coeffs": [str(c) for c in fac.all_coeffs()]})
            steps.append({"title": f"The factor of degree {part.degree}: {_VERDICT_WORDS[part.verdict]}",
                          "body": f"$${tex}$$" + part.summary})
        out["parts"] = parts
        bad = [q for q in parts if q["verdict"] == "unsolvable"]
        open_ = [q for q in parts if q["verdict"] == "undecided"]
        if bad:
            out["summary"] = (f"The polynomial factors as ${out['factorisation']}$, and the factor of degree "
                              f"${bad[0]['degree']}$ is not solvable by radicals. " + bad[0]["summary"])
            steps.append({"title": "Conclusion", "body": "One factor is not solvable by radicals, so $f$ is not."})
        elif open_:
            out["summary"] = (f"The polynomial factors as ${out['factorisation']}$. "
                              + ("One factor" if len(open_) == 1 else f"{len(open_)} factors") + " could not be decided, "
                              "so the question stays open for the whole polynomial. " + open_[0]["summary"])
            steps.append({"title": "Conclusion", "body": "No factor was proved unsolvable, and at least one could not be "
                          "decided. The answer for $f$ depends on those factors."})
        else:
            out["summary"] = f"The polynomial factors as ${out['factorisation']}$, and every factor is solvable by radicals."
            steps.append({"title": "Conclusion", "body": "Every factor is solvable by radicals, so $f$ is."})
        rows.append({"label": "Factor degrees", "text": ", ".join(
            str(q["degree"]) + (f" (×{q['multiplicity']})" if q["multiplicity"] > 1 else "") for q in parts)})
    out["details"] = {"discriminant": None, "rows": rows}
    out["proof"] = {"heading": heading, "steps": steps, "facts": facts}
    return out


# --------------------------------------------------------------------------
# Running work in a child process with a time limit
# --------------------------------------------------------------------------
def _job_solve(coeffs):
    if len(coeffs) > 11:
        return serialize_general(general.solve_general(coeffs))
    if len(coeffs) == 11:
        return serialize_decic(decic.solve_decic(coeffs))
    if len(coeffs) == 10:
        return serialize_nonic(nonic.solve_nonic(coeffs))
    if len(coeffs) == 9:
        return serialize_octic(octic.solve_octic(coeffs))
    if len(coeffs) == 8:
        return serialize_septic(septic.solve_septic(coeffs))
    if len(coeffs) == 7:
        return serialize_sextic(sextic.solve_sextic(coeffs, with_action=True))
    if len(coeffs) == 6:
        return serialize(quintic.solve_quintic(coeffs))
    return serialize_low(lowdegree.solve_low(coeffs))


def _job_prove(coeffs):
    if len(coeffs) != 6:
        return {"status": "not_applicable"}
    res = quintic.solve_quintic(coeffs)
    if not (res.irreducible and res.solvable):
        return {"status": "not_applicable"}
    verdict = quintic.prove(res, timeout=10**6)      # the parent enforces the real limit
    return {"status": "verified" if verdict else "failed"}


def _job_formats(args):
    coeffs, digits = args
    return formats.exact_formats(coeffs, digits)


def _child(conn, job, coeffs):
    try:
        conn.send(("ok", job(coeffs)))
    except ValueError as exc:
        conn.send(("invalid", str(exc)))
    except Exception as exc:                          # noqa: BLE001 - reported to the client
        conn.send(("error", f"{type(exc).__name__}: {exc}"))
    finally:
        conn.close()


def run_limited(job, coeffs, timeout: float):
    """Run job(coeffs) in a forked child; returns (kind, payload) or raises TimeoutError."""
    ctx = multiprocessing.get_context("fork")
    parent, child = ctx.Pipe(duplex=False)
    proc = ctx.Process(target=_child, args=(child, job, coeffs), daemon=True)
    proc.start()
    child.close()
    try:
        if not parent.poll(timeout):
            raise TimeoutError
        try:
            return parent.recv()
        except EOFError:
            return "error", "the computation stopped unexpectedly"
    finally:
        if proc.is_alive():
            proc.terminate()
        proc.join(2)
        if proc.is_alive():
            proc.kill()
        parent.close()


# --------------------------------------------------------------------------
# HTTP layer
# --------------------------------------------------------------------------
def _read_coeffs():
    body = request.get_json(silent=True)
    coeffs = body.get("coeffs") if isinstance(body, dict) else None
    if not isinstance(coeffs, list) or not 2 <= len(coeffs) <= general.MAX_DEGREE + 1:
        return None, f"Send the coefficients of a polynomial of degree 1 to {general.MAX_DEGREE}, highest degree first."
    degree = len(coeffs) - 1
    cleaned = []
    for name, c in zip([f"a{k}" for k in range(degree, -1, -1)], coeffs):
        if isinstance(c, bool) or not isinstance(c, (str, int)):
            return None, f"Coefficient {name} must be an integer, a fraction like -3/4, or a decimal (as text)."
        text = str(c).strip().replace("−", "-") or "0"      # blank means 0; accept a typed minus sign
        if len(text) > MAX_COEFF_LENGTH:
            return None, f"Coefficient {name} is too long (at most {MAX_COEFF_LENGTH} characters)."
        if not _NUMBER.match(text):
            return None, f"Coefficient {name} must be an integer, a fraction like -3/4, or a decimal."
        if "/" in text and int(text.split("/")[1]) == 0:
            return None, f"Coefficient {name} has a zero denominator."
        cleaned.append(text)
    if sp.Rational(cleaned[0]) == 0:
        return None, f"The leading coefficient a{degree} must be non-zero, otherwise the degree is not {degree}."
    return cleaned, None


def _error(message: str, status: int):
    return jsonify({"ok": False, "error": message}), status


@app.post("/api/solve")
def api_solve():
    coeffs, problem = _read_coeffs()
    if problem:
        return _error(problem, 400)
    started = time.perf_counter()
    try:
        kind, payload = run_limited(_job_solve, coeffs, SOLVE_TIMEOUT)
    except TimeoutError:
        return _error(f"The computation did not finish within {SOLVE_TIMEOUT:g} seconds. "
                      "Coefficients this large need more time than the server allows.", 504)
    if kind == "invalid":
        return _error(payload, 400)
    if kind == "error":
        app.logger.error("solve failed for %s: %s", coeffs, payload)
        return _error("The solver hit an internal error on this input.", 500)
    payload.update(ok=True, coeffs=coeffs, elapsed_ms=round((time.perf_counter() - started) * 1000))
    return jsonify(payload)


@app.post("/api/prove")
def api_prove():
    coeffs, problem = _read_coeffs()
    if problem:
        return _error(problem, 400)
    started = time.perf_counter()
    try:
        kind, payload = run_limited(_job_prove, coeffs, PROVE_TIMEOUT)
    except TimeoutError:
        return jsonify({"ok": True, "status": "timeout", "limit": PROVE_TIMEOUT})
    if kind != "ok":
        return _error(payload if kind == "invalid" else "The proof step hit an internal error.",
                      400 if kind == "invalid" else 500)
    payload.update(ok=True, elapsed_ms=round((time.perf_counter() - started) * 1000))
    return jsonify(payload)


@app.post("/api/formats")
def api_formats():
    coeffs, problem = _read_coeffs()
    if problem:
        return _error(problem, 400)
    body = request.get_json(silent=True) or {}
    digits = body.get("digits", 50)
    if isinstance(digits, bool) or not isinstance(digits, int) or not 10 <= digits <= formats.MAX_DIGITS:
        return _error(f"digits must be a whole number between 10 and {formats.MAX_DIGITS}.", 400)
    if len(coeffs) - 1 > FORMATS_MAX_DEGREE:
        return _error(f"Exact root isolation is offered up to degree {FORMATS_MAX_DEGREE}.", 400)
    try:
        kind, payload = run_limited(_job_formats, (coeffs, digits), SOLVE_TIMEOUT)
    except TimeoutError:
        return _error(f"The computation did not finish within {SOLVE_TIMEOUT:g} seconds.", 504)
    if kind != "ok":
        app.logger.error("formats failed for %s: %s", coeffs, payload)
        return _error(payload if kind == "invalid" else "Root isolation hit an internal error on this input.",
                      400 if kind == "invalid" else 500)
    payload.update(ok=True)
    return jsonify(payload)


# --------------------------------------------------------------------------
# Database of classified quintics (built by build_database.py)
# --------------------------------------------------------------------------
def _load_database(name: str, degree: int):
    path = BASE / "data" / name
    if not path.exists():
        return {"degree": degree, "height": 0, "total": 0, "stats": [], "polys": [], "generated": None}
    return json.loads(path.read_text())


DBS = {5: _load_database("quintics.json", 5), 6: _load_database("sextics.json", 6), 7: _load_database("septics.json", 7),
       8: _load_database("octics.json", 8), 9: _load_database("nonics.json", 9), 10: _load_database("decics.json", 10)}
DB = DBS[5]
SOLVABLE = {5: ("C5", "D5", "F20"), 6: tuple(n for n, g in sextic.GROUPS.items() if g["solvable"]),
            7: tuple(n for n, g in septic.GROUPS.items() if g["solvable"]), 8: octic.og.SOLVABLE_KEYS,
            9: nonic.ng.SOLVABLE_KEYS, 10: decic.dg.SOLVABLE_KEYS}
UNSOLVABLE = {5: ("A5", "S5"), 6: tuple(n for n, g in sextic.GROUPS.items() if not g["solvable"]),
              7: tuple(n for n, g in septic.GROUPS.items() if not g["solvable"]), 8: octic.og.UNSOLVABLE_KEYS,
              9: nonic.ng.UNSOLVABLE_KEYS, 10: decic.dg.UNSOLVABLE_KEYS}
REAL_COUNTS = {5: ("1", "3", "5"), 6: ("0", "2", "4", "6"), 7: ("1", "3", "5", "7"), 8: ("0", "2", "4", "6", "8"),
               9: ("1", "3", "5", "7", "9"), 10: ("0", "2", "4", "6", "8", "10")}
# which kinds of block system each transitive group of degree 8 has
OCTIC_BLOCKS = {g.key: (({"pairs"} if any(len(s) == 4 for s in g.blocks) else set())
                        | ({"quads"} if any(len(s) == 2 for s in g.blocks) else set())) or {"primitive"}
                for g in octic.og.GROUPS}
# nonics: three blocks of three, or primitive
NONIC_BLOCKS = {g.key: ({"triples"} if g.blocks else {"primitive"}) for g in nonic.ng.GROUPS}
# decics: five blocks of two, two blocks of five, or primitive
DECIC_BLOCKS = {g.key: (({"pairs"} if g.pairs else set()) | ({"halves"} if g.halves else set())) or {"primitive"}
                for g in decic.dg.GROUPS}
BLOCK_TABLES = {8: OCTIC_BLOCKS, 9: NONIC_BLOCKS, 10: DECIC_BLOCKS}
_SORTS = {
    "height": lambda r: (r["h"], sum(abs(v) for v in r["c"]), r["c"]),
    "simple": lambda r: (r.get("k", 10**6), r["h"], r["c"]),
    "complex": lambda r: (-r.get("k", -1), r["h"], r["c"]),
}


def _int_arg(name, default, lo, hi):
    try:
        return max(lo, min(hi, int(request.args.get(name, default))))
    except (TypeError, ValueError):
        return default


def _degree_arg():
    return {"6": 6, "7": 7, "8": 8, "9": 9, "10": 10}.get(request.args.get("degree"), 5)


@app.get("/api/search")
def api_search():
    """Query parameters: degree (5|6|7|8|9|10), group (a group name, or solvable|unsolvable|any),
    real (number of real roots, or any), maxh (largest |coefficient|), sort
    (height|simple|complex), limit, offset, random (1 = one random match); for
    quintics nested (yes|no|any: nested square roots in the radical form), for
    sextics structure (triples|pairs|any: the block system used or available),
    for octics structure (pairs|quads|primitive|any: the block systems of the group),
    for nonics structure (triples|primitive|any),
    for decics structure (pairs|halves|primitive|any),
    for septics cubic (yes|no|any: whether the radical form needs a cubic) and
    extras (1|0: include the generator-family members stored beyond the fully
    classified range; these ignore maxh)."""
    degree = _degree_arg()
    db = DBS[degree]
    group = request.args.get("group", "any")
    real = request.args.get("real", "any")
    nested = request.args.get("nested", "any")
    structure = request.args.get("structure", "any")
    cubic = request.args.get("cubic", "any")
    extras = request.args.get("extras", "1") != "0"
    maxh = _int_arg("maxh", db["height"], 1, max(1, db["height"]))
    limit = _int_arg("limit", 24, 1, 100)
    offset = _int_arg("offset", 0, 0, 10**6)
    known = set(SOLVABLE[degree]) | set(UNSOLVABLE[degree])
    groups = {"solvable": SOLVABLE[degree], "unsolvable": UNSOLVABLE[degree], "any": None}.get(group, (group,))
    if groups is not None and not set(groups) <= known:
        return _error("Unknown group.", 400)
    if real != "any" and real not in REAL_COUNTS[degree]:
        return _error("Unknown filter value.", 400)
    if (nested not in ("any", "yes", "no") or structure not in ("any", "triples", "pairs", "quads", "halves", "primitive")
            or cubic not in ("any", "yes", "no")):
        return _error("Unknown filter value.", 400)

    hits = [r for r in db["polys"]
            if (extras if r.get("x") else r["h"] <= maxh)
            and (groups is None or r["g"] in groups)
            and (real == "any" or r["r"] == int(real))
            and (nested == "any" or degree != 5 or ("n" in r and r["n"] == (nested == "yes")))
            and (structure == "any" or degree not in (6, 8, 9, 10)
                 or (structure[0] in r.get("b", "") if degree == 6 else structure in BLOCK_TABLES[degree][r["g"]]))
            and (cubic == "any" or degree != 7 or ("q" in r and r["q"] == (cubic == "yes")))]
    if request.args.get("random") == "1":
        return jsonify({"ok": True, "count": len(hits), "items": [random.choice(hits)] if hits else []})
    hits.sort(key=_SORTS.get(request.args.get("sort", "height"), _SORTS["height"]))
    return jsonify({"ok": True, "degree": degree, "count": len(hits), "items": hits[offset:offset + limit],
                    "offset": offset, "limit": limit})


@app.get("/api/stats")
def api_stats():
    """Cumulative class counts for monic integer polynomials of the given degree
    with all |coefficients| <= H."""
    degree = _degree_arg()
    db = DBS[degree]
    classes = ("reducible",) + UNSOLVABLE[degree][::-1] + SOLVABLE[degree][::-1]
    top = degree                                              # all roots real
    rows = []
    for h in range(1, db["height"] + 1):
        row = dict.fromkeys(classes, 0)
        all_real = 0
        for s in db["stats"]:
            if s["h"] <= h:
                row[s["class"]] += s["count"]
                if s["real"] == top:
                    all_real += s["count"]
        solvable = sum(row[g] for g in SOLVABLE[degree])
        rows.append(dict(row, H=h, total=(2 * h + 1) ** degree, all_real=all_real, solvable=solvable))
    groups = None
    if degree in (6, 7, 8, 9, 10):
        table = {6: sextic.GROUPS, 7: septic.GROUPS, 8: octic.GROUPS, 9: nonic.GROUPS, 10: decic.GROUPS}[degree]
        stored = {}
        for r in db["polys"]:
            stored[r["g"]] = stored.get(r["g"], 0) + 1
        groups = [{"name": n, "latex": g["latex"], "text": g.get("text"), "order": g["order"], "t": g["t"],
                   "solvable": g["solvable"], "count": rows[-1][n] if rows else 0, "stored": stored.get(n, 0)}
                  for n, g in table.items()]
    top_group = {8: "8T50", 9: "9T34", 10: "10T45"}.get(degree, f"S{degree}")
    return jsonify({"ok": True, "degree": degree, "height": db["height"], "generated": db["generated"], "rows": rows,
                    "stored": len(db["polys"]), "extras": sum(1 for r in db["polys"] if r.get("x")), "groups": groups,
                    "top_all_real": sum(1 for r in db["polys"] if r["g"] == top_group and r["r"] == degree)})


@app.get("/healthz")
def healthz():
    return jsonify({"ok": True})


def _katex_base() -> str:
    """Self-hosted KaTeX when it has been vendored (the Docker image does this), else the CDN."""
    return "/static/vendor/katex" if (STATIC / "vendor" / "katex" / "katex.min.js").exists() else KATEX_CDN


@app.get("/")
def index():
    html = (STATIC / "index.html").read_text(encoding="utf-8").replace("{{KATEX}}", _katex_base())
    return Response(html, mimetype="text/html")


@app.after_request
def security_headers(resp):
    cdn = "" if _katex_base().startswith("/") else " https://cdn.jsdelivr.net"
    resp.headers.setdefault(
        "Content-Security-Policy",
        f"default-src 'self'; script-src 'self'{cdn}; style-src 'self' 'unsafe-inline'{cdn}; "
        f"font-src 'self'{cdn}; img-src 'self' data:; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'",
    )
    resp.headers.setdefault("X-Content-Type-Options", "nosniff")
    resp.headers.setdefault("Referrer-Policy", "no-referrer")
    if request.path == "/" or request.path.startswith("/api/"):
        resp.headers["Cache-Control"] = "no-store"
    return resp


if __name__ == "__main__":
    app.run(host=os.environ.get("HOST", "127.0.0.1"), port=int(os.environ.get("PORT", "8000")), debug=False)

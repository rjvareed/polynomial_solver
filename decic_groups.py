"""The 45 transitive permutation groups of degree 10.

Generators are those of the GAP transitive groups library (Conway, Hulpke and
McKay, "On transitive permutation groups", LMS J. Comput. Math. 1 (1998)), so
the key 10Tn is the standard number of the group.  Everything else here (orders,
cycle types, block systems, maximal subgroups, invariants) is computed from the
generators: by build_decic_groups.py for the subgroup lattice, which is stored
in data/decic_groups.json, and on demand for the rest.

Permutations are tuples p of length 10 on the points 0..9, with p[i] the image of i.
"""
from __future__ import annotations

import functools
import json
import re
from pathlib import Path

from octic_groups import block_systems, closure, conjugate, cycle_type, inverse, is_even, mul      # noqa: F401

N = 10
IDENTITY = tuple(range(N))
DATA = Path(__file__).resolve().parent / "data" / "decic_groups.json"

# (generators in cycle notation on 1..10, name in the library, LaTeX name or None, text name or None, description)
_TABLE = [
    ("(1,2,3,4,5,6,7,8,9,10)", "C(10)=5[x]2", "C_{10}", "C₁₀", "cyclic group"),
    ("(1,3,5,7,9)(2,4,6,8,10) (1,4)(2,3)(5,10)(6,9)(7,8)", "D(10)=5:2", "D_5", "D₅", "dihedral group of order 10 acting on itself"),
    ("(1,2,3,4,5,6,7,8,9,10) (1,8)(2,7)(3,6)(4,5)(9,10)", "D_10(10)=[D(5)]2", "D_{10}", "D₁₀", "dihedral group of order 20"),
    ("(1,3,5,7,9)(2,4,6,8,10) (1,2,9,8)(3,6,7,4)(5,10)", "1/2[F(5)]2", "F_{20}", "F₂₀", "Frobenius group of order 20 acting on ten points"),
    ("(1,2,3,4,5,6,7,8,9,10) (1,7,9,3)(2,4,8,6)", "F(5)[x]2", "F_{20} \\times C_2", "F₂₀×C₂", "F20 x C2"),
    ("(2,4,6,8,10) (1,6)(2,7)(3,8)(4,9)(5,10)", "[5^2]2", "C_5 \\wr C_2", "C₅≀C₂", "wreath product C5 wr C2"),
    ("(1,3,5,7,9)(2,4,6,8,10) (1,9)(3,4)(5,10)(6,7)", "A_5(10)", "A_5", "A₅", "A5 acting on the ten pairs from five things"),
    ("(2,7)(5,10) (1,3,5,7,9)(2,4,6,8,10)", "[2^4]5", "C_2^4 \\rtimes C_5", "C₂⁴⋊C₅", "C2^4 : C5, order 80"),
    ("(2,4,6,8,10) (1,9)(2,8)(3,7)(4,6) (1,6)(2,7)(3,8)(4,9)(5,10)", "[1/2.D(5)^2]2", "D_5 \\times D_5", "D₅×D₅", "D5 x D5 acting on two blocks of five"),
    ("(2,4,6,8,10) (1,6,9,4)(2,3,8,7)(5,10)", "1/2[D(5)^2]2", "C_5^2 \\rtimes C_4", "C₅²⋊C₄", "C5^2 : C4, order 100"),
    ("(1,3,5,7,9)(2,4,6,8,10) (2,4,10)(5,7,9) (1,6)(2,7)(3,8)(4,9)(5,10)", "A(5)[x]2", "A_5 \\times C_2", "A₅×C₂", "A5 x C2"),
    ("(1,3,5,7,9)(2,4,6,8,10) (1,4)(2,7)(3,8)(5,10)(6,9)", "1/2[S(5)]2=S_5(10a)", "S_5", "S₅", "S5 acting on the ten cosets of A4 (five blocks of two)"),
    ("(1,3,5,7,9)(2,4,6,8,10) (1,2)(3,7)(8,9)", "S_5(10d)", "S_5", "S₅", "S5 acting on the ten pairs from five things (primitive)"),
    ("(5,10) (1,3,5,7,9)(2,4,6,8,10)", "[2^5]5", "C_2 \\wr C_5", "C₂≀C₅", "wreath product C2 wr C5"),
    ("(2,7)(5,10) (1,3,5,7,9)(2,4,6,8,10) (1,9)(2,8)(3,7)(4,6)", "[2^4]D(5)", "C_2^4 \\rtimes D_5", "C₂⁴⋊D₅", "C2^4 : D5, order 160"),
    ("(2,7)(5,10) (1,3,5,7,9)(2,4,6,8,10) (1,9)(2,8)(3,7)(4,6)(5,10)", "1/2[2^5]D(5)", None, None, "group of order 160 in C2 wr D5"),
    ("(2,4,6,8,10) (1,7,9,3)(2,4,8,6) (1,6)(2,7)(3,8)(4,9)(5,10)", "[5^2:4]2", None, None, "C5^2 : (C4 x C2), order 200"),
    ("(2,4,6,8,10) (1,7,9,3)(2,4,8,6) (1,4,3,2,9,6,7,8)(5,10)", "[5^2:4]2_2", "C_5^2 \\rtimes C_8", "C₅²⋊C₈", "C5^2 : C8, order 200"),
    ("(2,4,6,8,10) (1,3,9,7)(2,4,8,6) (1,6)(2,7)(3,8)(4,9)(5,10)", "[5^2:4_2]2", None, None, "C5^2 : D4, order 200"),
    ("(2,4,6,8,10) (1,3,9,7)(2,4,8,6) (1,6,9,4)(2,3,8,7)(5,10)", "[5^2:4_2]2_2", "C_5^2 \\rtimes Q_8", "C₅²⋊Q₈", "C5^2 : Q8, order 200"),
    ("(2,4,6,8,10) (2,8)(4,6) (1,6)(2,7)(3,8)(4,9)(5,10)", "[D(5)^2]2", "D_5 \\wr C_2", "D₅≀C₂", "wreath product D5 wr C2"),
    ("(1,3,5,7,9)(2,4,6,8,10) (2,10)(5,7) (1,6)(2,7)(3,8)(4,9)(5,10)", "S(5)[x]2", "S_5 \\times C_2", "S₅×C₂", "S5 x C2"),
    ("(5,10) (1,3,5,7,9)(2,4,6,8,10) (1,9)(2,8)(3,7)(4,6)", "[2^5]D(5)", "C_2 \\wr D_5", "C₂≀D₅", "wreath product C2 wr D5"),
    ("(2,7)(5,10) (1,3,5,7,9)(2,4,6,8,10) (1,7,9,3)(2,4,8,6)", "[2^4]F(5)", "C_2^4 \\rtimes F_{20}", "C₂⁴⋊F₂₀", "C2^4 : F20, order 320"),
    ("(2,7)(5,10) (1,3,5,7,9)(2,4,6,8,10) (1,7,9,3)(2,4,8,6)(5,10)", "1/2[2^5]F(5)", None, None, "group of order 320 in C2 wr F20"),
    ("(1,2,10)(3,4,5)(6,7,8) (1,3,2,6)(4,5,8,7) (1,2)(4,7)(5,8)(9,10)", "L(10)=PSL(2,9)", "\\mathrm{PSL}_2(\\mathbb{F}_9)", "PSL₂(9)", "simple group of order 360 (isomorphic to A6) acting on the projective line over F9"),
    ("(2,4,6,8,10) (2,8)(4,6) (1,7,9,3)(2,4,8,6) (1,6)(2,7)(3,8)(4,9)(5,10)", "[1/2.F(5)^2]2", None, None, "group of order 400 in F20 wr C2"),
    ("(2,4,6,8,10) (2,8)(4,6) (1,6,7,2,9,4,3,8)(5,10)", "1/2[F(5)^2]2", None, None, "the even permutations in F20 wr C2"),
    ("(5,10) (1,3,5,7,9)(2,4,6,8,10) (1,7,9,3)(2,4,8,6)", "[2^5]F(5)", "C_2 \\wr F_{20}", "C₂≀F₂₀", "wreath product C2 wr F20"),
    ("(1,2,10)(3,4,5)(6,7,8) (1,7,3,4,2,5,6,8) (1,2)(4,7)(5,8)(9,10)", "L(10):2=PGL(2,9)", "\\mathrm{PGL}_2(\\mathbb{F}_9)", "PGL₂(9)", "PGL(2,9) acting on the projective line over F9"),
    ("(1,2,10)(3,4,5)(6,7,8) (1,3,2,6)(4,5,8,7) (1,2)(4,7)(5,8)(9,10) (1,4,2,8)(3,7,6,5)", "M(10)=L(10)'2", "M_{10}", "M₁₀", "the Mathieu group M10"),
    ("(1,2,10)(3,4,5)(6,7,8) (1,3,2,6)(4,5,8,7) (1,2)(4,7)(5,8)(9,10) (3,6)(4,7)(5,8)", "S_6(10)=L(10):2", "S_6", "S₆", "S6 acting on the ten ways to split six things into two triples"),
    ("(2,4,6,8,10) (2,4,8,6) (1,6)(2,7)(3,8)(4,9)(5,10)", "[F(5)^2]2", "F_{20} \\wr C_2", "F₂₀≀C₂", "wreath product F20 wr C2"),
    ("(2,7)(5,10) (1,3,5,7,9)(2,4,6,8,10) (2,4,10)(5,7,9)", "[2^4]A(5)", "C_2^4 \\rtimes A_5", "C₂⁴⋊A₅", "C2^4 : A5, order 960"),
    ("(1,2,10)(3,4,5)(6,7,8) (1,7,3,4,2,5,6,8) (1,2)(4,7)(5,8)(9,10) (3,6)(4,7)(5,8)", "L(10).2^2=P|L(2,9)", "\\mathrm{P\\Gamma L}_2(\\mathbb{F}_9)", "PΓL₂(9)", "PGammaL(2,9) acting on the projective line over F9"),
    ("(5,10) (1,3,5,7,9)(2,4,6,8,10) (2,4,10)(5,7,9)", "[2^5]A(5)", "C_2 \\wr A_5", "C₂≀A₅", "wreath product C2 wr A5"),
    ("(2,7)(5,10) (1,3,5,7,9)(2,4,6,8,10) (2,10)(5,7)", "[2^4]S(5)", "C_2^4 \\rtimes S_5", "C₂⁴⋊S₅", "C2^4 : S5, the even permutations in C2 wr S5"),
    ("(2,7)(5,10) (1,3,5,7,9)(2,4,6,8,10) (2,4)(5,10)(7,9)", "1/2[2^5]S(5)", None, None, "group of order 1920 in C2 wr S5"),
    ("(5,10) (1,3,5,7,9)(2,4,6,8,10) (2,10)(5,7)", "[2^5]S(5)", "C_2 \\wr S_5", "C₂≀S₅", "wreath product C2 wr S5"),
    ("(2,4,6,8,10) (2,4,10) (1,6)(2,7)(3,8)(4,9)(5,10)", "[A(5)^2]2", "A_5 \\wr C_2", "A₅≀C₂", "wreath product A5 wr C2"),
    ("(2,4,6,8,10) (2,10)(5,7) (1,6)(2,7)(3,8)(4,9)(5,10)", "[1/2.S(5)^2]2=[A(5):2]2", None, None, "group of order 14400 in S5 wr C2"),
    ("(2,4,6,8,10) (1,6)(2,5,10,7)(3,8)(4,9)", "1/2[S(5)^2]2", None, None, "the even permutations in S5 wr C2"),
    ("(2,4,6,8,10) (2,10) (1,6)(2,7)(3,8)(4,9)(5,10)", "[S(5)^2]2", "S_5 \\wr C_2", "S₅≀C₂", "wreath product S5 wr C2"),
    ("(1,9,10) (2,9,10) (3,9,10) (4,9,10) (5,9,10) (6,9,10) (7,9,10) (8,9,10)", "A(10)", "A_{10}", "A₁₀", "alternating group"),
    ("(1,10) (1,2) (2,3) (3,4) (4,5) (5,6) (6,7) (7,8) (8,9)", "S(10)", "S_{10}", "S₁₀", "symmetric group"),
]
ORDERS = [10, 10, 20, 20, 40, 50, 60, 80, 100, 100, 120, 120, 120, 160, 160, 160, 200, 200, 200, 200, 200, 240, 320, 320, 320, 360, 400, 400, 640, 720, 720, 720, 800, 960, 1440, 1920, 1920, 1920, 3840, 7200, 14400, 14400, 28800, 1814400, 3628800]
_A5, _A6 = "A_5", "A_6"
# composition factors of the unsolvable groups other than copies of C2
_SIMPLE = {7: [_A5], 11: [_A5], 12: [_A5], 13: [_A5], 22: [_A5], 26: [_A6], 30: [_A6], 31: [_A6], 32: [_A6], 34: [_A5],
           35: [_A6], 36: [_A5], 37: [_A5], 38: [_A5], 39: [_A5], 40: [_A5, _A5], 41: [_A5, _A5], 42: [_A5, _A5],
           43: [_A5, _A5], 44: ["A_{10}"], 45: ["A_{10}"]}
_SIMPLE_ORDER = {_A5: 60, _A6: 360, "A_{10}": 1814400}


def _parse(text):
    perms = []
    for word in text.split():
        p = list(range(N))
        for cyc in re.findall(r"\(([\d,]+)\)", word):
            pts = [int(v) - 1 for v in cyc.split(",")]
            for a, b in zip(pts, pts[1:] + pts[:1]):
                p[a] = b
        perms.append(tuple(p))
    return perms


class Group:
    def __init__(self, t, gens, library_name, latex, text, description):
        self.t = t
        self.key = f"10T{t}"
        self.generators = gens
        self.library_name = library_name
        self.latex = latex or f"10\\mathrm{{T}}{t}"
        self.named = latex is not None
        self.text = text or self.key
        self.description = description
        self.order = ORDERS[t - 1]
        self.solvable = t not in _SIMPLE
        self.maximal = []                  # filled from the data file: dicts {t, rho, e, index, even}

    @functools.cached_property
    def elements(self):
        out = closure(self.generators)
        if len(out) != self.order:
            raise RuntimeError(f"{self.key}: generators give order {len(out)}, expected {self.order}")
        return out

    @functools.cached_property
    def element_set(self):
        return frozenset(self.elements)

    @functools.cached_property
    def cycle_counts(self):
        out = {}
        for p in self.elements:
            c = cycle_type(p)
            out[c] = out.get(c, 0) + 1
        return out

    @functools.cached_property
    def cycle_types(self):
        return frozenset(self.cycle_counts)

    @functools.cached_property
    def even(self):
        return all(is_even(g) for g in self.generators)

    @functools.cached_property
    def blocks(self):
        return block_systems(self.generators)

    @property
    def primitive(self):
        return not self.blocks

    @functools.cached_property
    def pairs(self):
        """The system of five blocks of two, or None (there is at most one, except for 10T2)."""
        return next((s for s in self.blocks if len(s[0]) == 2), None)

    @functools.cached_property
    def halves(self):
        """The system of two blocks of five, or None (there is at most one)."""
        return next((s for s in self.blocks if len(s[0]) == 5), None)

    @functools.cached_property
    def factors(self):
        """LaTeX names of the composition factors."""
        simple = list(_SIMPLE.get(self.t, []))
        n = self.order
        for name in simple:
            n //= _SIMPLE_ORDER[name]
        out = []
        for p in (2, 5):
            while n % p == 0:
                out.append(f"C_{p}")
                n //= p
        if n != 1:
            raise RuntimeError("unexpected order")
        return out + simple


GROUPS = [Group(i + 1, _parse(row[0]), row[1], row[2], row[3], row[4]) for i, row in enumerate(_TABLE)]
BY_KEY = {g.key: g for g in GROUPS}
SOLVABLE_KEYS = tuple(g.key for g in GROUPS if g.solvable)
UNSOLVABLE_KEYS = tuple(g.key for g in GROUPS if not g.solvable)
TOP, ALT = 45, 44


def group(t: int) -> Group:
    return GROUPS[t - 1]


def load_lattice() -> bool:
    """Attach the maximal transitive subgroups computed by build_decic_groups.py."""
    if not DATA.exists():
        return False
    with open(DATA) as fh:
        data = json.load(fh)
    for key, rows in data["maximal"].items():
        BY_KEY[key].maximal = [dict(r, rho=tuple(r["rho"]), e=tuple(r["e"]) if r["e"] else None) for r in rows]
    return True


LATTICE_LOADED = load_lattice()


def warm_tables() -> None:
    for g in GROUPS[:ALT - 1]:
        g.cycle_types, g.blocks, g.element_set           # noqa: B018 - cached properties
    for g in GROUPS[ALT - 1:]:
        g.even                                               # noqa: B018


# cycle types of A10 and S10 without listing the groups
def _partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        yield ()
        return
    for k in range(min(n, largest), 0, -1):
        for rest in _partitions(n - k, k):
            yield (k,) + rest


ALL_TYPES = frozenset(_partitions(N))
EVEN_TYPES = frozenset(c for c in ALL_TYPES if (N - len(c)) % 2 == 0)


def types_of(t: int):
    """Cycle types occurring in 10Tt."""
    if t == TOP:
        return ALL_TYPES
    if t == ALT:
        return EVEN_TYPES
    return GROUPS[t - 1].cycle_types

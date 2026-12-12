"""The 34 transitive permutation groups of degree 9.

Generators are those of the GAP transitive groups library (Conway, Hulpke and
McKay, "On transitive permutation groups", LMS J. Comput. Math. 1 (1998)), so
the key 9Tn is the standard number of the group.  Everything else here (orders,
cycle types, block systems, maximal subgroups, invariants) is computed from the
generators: by build_nonic_groups.py for the subgroup lattice, which is stored
in data/nonic_groups.json, and on demand for the rest.

Permutations are tuples p of length 9 on the points 0..8, with p[i] the image of i.
"""
from __future__ import annotations

import functools
import json
import re
from pathlib import Path

from octic_groups import block_systems, closure, conjugate, cycle_type, inverse, is_even, mul      # noqa: F401

N = 9
IDENTITY = tuple(range(N))
DATA = Path(__file__).resolve().parent / "data" / "nonic_groups.json"

# (generators in cycle notation on 1..9, name in the library, LaTeX name or None, text name or None, description)
_TABLE = [
    ("(1,2,3,4,5,6,7,8,9)", "C(9)=9", "C_9", "C₉", "cyclic group"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9)", "E(9)=3[x]3", "C_3^2", "C₃²", "elementary abelian group of order 9"),
    ("(1,2,3,4,5,6,7,8,9) (1,8)(2,7)(3,6)(4,5)", "D(9)=9:2", "D_9", "D₉", "dihedral group of order 18"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,2)(4,5)(7,8) (1,4,7)(2,5,8)(3,6,9)", "S(3)[x]3", "S_3 \\times C_3", "S₃×C₃", "S3 x C3"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (1,2)(3,6)(4,8)(5,7)", "S(3)[1/2]S(3)=3^2:2", "C_3^2 \\rtimes C_2",
     "C₃²⋊C₂", "generalised dihedral group of order 18"),
    ("(1,4,7)(2,8,5) (1,2,3,4,5,6,7,8,9)", "1/3[3^3]3", "C_9 \\rtimes C_3", "C₉⋊C₃", "non-abelian group of order 27 with a 9-cycle"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (3,4,5)(6,8,7)", "E(9):3=[3^2]3", "C_3^2 \\rtimes C_3", "C₃²⋊C₃",
     "Heisenberg group of order 27"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,2)(4,5)(7,8) (1,4,7)(2,5,8)(3,6,9) (3,6)(4,7)(5,8)", "S(3)[x]S(3)=E(9):D_4", "S_3 \\times S_3",
     "S₃×S₃", "S3 x S3"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (1,8,2,4)(3,5,6,7)", "E(9):4", "C_3^2 \\rtimes C_4", "C₃²⋊C₄",
     "affine group C3^2 : C4"),
    ("(1,4,7)(2,8,5) (1,2,3,4,5,6,7,8,9) (1,8)(2,7)(3,6)(4,5)", "[3^2]S(3)_6", "C_9 \\rtimes C_6", "C₉⋊C₆", "holomorph of C9"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (3,4,5)(6,8,7) (1,2)(3,6)(4,8)(5,7)", "E(9):6=1/2[3^2:2]S(3)",
     "C_3^2 \\rtimes C_6", "C₃²⋊C₆", "C3^2 : C6, order 54"),
    ("(3,4,5)(6,8,7) (1,4,7)(2,5,8)(3,6,9) (3,6)(4,7)(5,8)", "[3^2]S(3)", None, None, "C3^2 : S3, order 54"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (3,4,5)(6,8,7) (1,2)(3,5)(6,7)", "E(9):D_6=[3^2:2]3=[1/2.S(3)^2]3", None, None,
     "C3^2 : S3, order 54"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (1,8,2,4)(3,5,6,7) (1,6,2,3)(4,7,8,5)", "M(9)=E(9):Q_8", "C_3^2 \\rtimes Q_8",
     "C₃²⋊Q₈", "the Mathieu group M9"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (1,6,4,5,2,3,8,7)", "E(9):8", "C_3^2 \\rtimes C_8", "C₃²⋊C₈",
     "affine group AGL(1,9)"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (1,2)(3,5)(6,7) (1,8)(2,4)(5,7)", "E(9):D_8", "C_3^2 \\rtimes D_4", "C₃²⋊D₄",
     "S3 wr C2 acting on nine points"),
    ("(1,2,9) (1,4,7)(2,5,8)(3,6,9)", "[3^3]3=3wr3", "C_3 \\wr C_3", "C₃≀C₃", "wreath product C3 wr C3"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (3,4,5)(6,8,7) (1,2)(3,6)(4,8)(5,7) (1,2)(3,5)(6,7)",
     "E(9):D_12=[3^2:2]S(3)=[1/2.S(3)^2]S(3)", "C_3^2 \\rtimes D_6", "C₃²⋊D₆", "C3^2 : D6, order 108"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (1,6,4,5,2,3,8,7) (1,2)(3,5)(6,7)", "E(9):2D_8", "C_3^2 \\rtimes SD_{16}",
     "C₃²⋊SD₁₆", "affine semilinear group AGammaL(1,9)"),
    ("(1,2,9) (1,4,7)(2,5,8)(3,6,9) (3,6)(4,7)(5,8)", "[3^3]S(3)=3wrS(3)", "C_3 \\wr S_3", "C₃≀S₃", "wreath product C3 wr S3"),
    ("(1,2,9) (1,4,7)(2,5,8)(3,6,9) (1,2)(3,6)(4,8)(5,7)", "1/2.[3^3:2]S(3)", None, None, "group of order 162"),
    ("(1,2,9) (1,2)(4,5)(7,8) (1,4,7)(2,5,8)(3,6,9)", "[3^3:2]3", None, None, "group of order 162"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (1,8,2,4)(3,5,6,7) (3,4,5)(6,8,7)", "E(9):2A_4", "\\mathrm{ASL}_2(\\mathbb{F}_3)",
     "ASL₂(3)", "special affine group of the plane F3^2 (the Hessian group)"),
    ("(1,2,9) (1,2)(4,5)(7,8) (1,4,7)(2,5,8)(3,6,9) (3,6)(4,7)(5,8)", "[3^3:2]S(3)", None, None, "group of order 324"),
    ("(1,2,9) (4,5)(7,8) (1,4,7)(2,5,8)(3,6,9)", "[1/2.S(3)^3]3", None, None, "group of order 324"),
    ("(1,2,9)(3,4,5)(6,7,8) (1,4,7)(2,5,8)(3,6,9) (1,6,4,5,2,3,8,7) (3,4,5)(6,8,7)", "E(9):2S_4", "\\mathrm{AGL}_2(\\mathbb{F}_3)",
     "AGL₂(3)", "affine group of the plane F3^2"),
    ("(1,9)(2,3)(4,5)(6,7) (1,2,4,3,6,7,5) (2,5)(3,6)(4,7)(8,9)", "L(9)=PSL(2,8)", "\\mathrm{PSL}_2(\\mathbb{F}_8)", "PSL₂(8)",
     "simple group of order 504 acting on the projective line over F8"),
    ("(1,2,9) (1,2) (1,4,7)(2,5,8)(3,6,9)", "[S(3)^3]3=S(3)wr3", "S_3 \\wr C_3", "S₃≀C₃", "wreath product S3 wr C3"),
    ("(1,2,9) (4,5)(7,8) (1,4,7)(2,5,8)(3,6,9) (3,6)(4,7)(5,8)", "[1/2.S(3)^3]S(3)", None, None, "group of order 648"),
    ("(1,2,9) (4,5)(7,8) (1,4,7)(2,5,8)(3,6,9) (1,2)(3,6)(4,7)(5,8)", "1/2[S(3)^3]S(3)", None, None,
     "the even permutations in S3 wr S3"),
    ("(1,2,9) (1,2) (1,4,7)(2,5,8)(3,6,9) (3,6)(4,7)(5,8)", "[S(3)^3]S(3)=S(3)wrS(3)", "S_3 \\wr S_3", "S₃≀S₃",
     "wreath product S3 wr S3"),
    ("(1,9)(2,3)(4,5)(6,7) (1,2,4,3,6,7,5) (2,5)(3,6)(4,7)(8,9) (2,4,6)(3,5,7)", "L(9):3=P|L(2,8)",
     "\\mathrm{P\\Gamma L}_2(\\mathbb{F}_8)", "PΓL₂(8)", "PGammaL(2,8) acting on the projective line over F8"),
    ("(1,8,9) (2,8,9) (3,8,9) (4,8,9) (5,8,9) (6,8,9) (7,8,9)", "A(9)", "A_9", "A₉", "alternating group"),
    ("(1,9) (1,2) (2,3) (3,4) (4,5) (5,6) (6,7) (7,8)", "S(9)", "S_9", "S₉", "symmetric group"),
]
ORDERS = [9, 9, 18, 18, 18, 27, 27, 36, 36, 54, 54, 54, 54, 72, 72, 72, 81, 108, 144, 162, 162, 162, 216, 324, 324, 432, 504,
          648, 648, 648, 1296, 1512, 181440, 362880]
_UNSOLVABLE = {27: ["\\mathrm{PSL}_2(\\mathbb{F}_8)"], 32: ["C_3", "\\mathrm{PSL}_2(\\mathbb{F}_8)"], 33: ["A_9"],
               34: ["C_2", "A_9"]}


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
        self.key = f"9T{t}"
        self.generators = gens
        self.library_name = library_name
        self.latex = latex or f"9\\mathrm{{T}}{t}"
        self.named = latex is not None
        self.text = text or self.key
        self.description = description
        self.order = ORDERS[t - 1]
        self.solvable = t not in _UNSOLVABLE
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
    def factors(self):
        """LaTeX names of the composition factors."""
        if self.t in _UNSOLVABLE:
            return list(_UNSOLVABLE[self.t])
        out, n = [], self.order
        for p in (2, 3):
            while n % p == 0:
                out.append(f"C_{p}")
                n //= p
        if n != 1:
            raise RuntimeError("unexpected order")
        return out

    @functools.cached_property
    def translations(self):
        """For a primitive solvable group: its normal subgroup C3^2, as (v1, v2) generating it."""
        if not (self.solvable and self.primitive):
            return None
        gens = self.generators
        for v in self.elements:
            if v == IDENTITY or any(v[i] == i for i in range(N)) or mul(v, mul(v, v)) != IDENTITY:
                continue
            members, frontier = {v}, [v]
            while frontier:                                    # the conjugacy class of v
                nxt = []
                for m in frontier:
                    for g in gens:
                        c = conjugate(g, m)
                        if c not in members:
                            members.add(c)
                            nxt.append(c)
                frontier = nxt
            span = closure(sorted(members))
            if len(span) == 9:
                v2 = next(w for w in span if w != IDENTITY and w not in (v, mul(v, v)))
                return v, v2
        raise RuntimeError(f"{self.key}: no normal subgroup of order 9")


GROUPS = [Group(i + 1, _parse(row[0]), row[1], row[2], row[3], row[4]) for i, row in enumerate(_TABLE)]
BY_KEY = {g.key: g for g in GROUPS}
SOLVABLE_KEYS = tuple(g.key for g in GROUPS if g.solvable)
UNSOLVABLE_KEYS = tuple(g.key for g in GROUPS if not g.solvable)
TOP, ALT = 34, 33


def group(t: int) -> Group:
    return GROUPS[t - 1]


def load_lattice() -> bool:
    """Attach the maximal transitive subgroups computed by build_nonic_groups.py."""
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


# cycle types of A9 and S9 without listing the groups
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
    """Cycle types occurring in 9Tt."""
    if t == TOP:
        return ALL_TYPES
    if t == ALT:
        return EVEN_TYPES
    return GROUPS[t - 1].cycle_types

"""The 50 transitive permutation groups of degree 8.

Generators are those of the GAP transitive groups library (Conway, Hulpke and
McKay, "On transitive permutation groups", LMS J. Comput. Math. 1 (1998)), so
the key 8Tn is the standard number of the group.  Everything else here (orders,
cycle types, block systems, maximal subgroups, invariants) is computed from the
generators: by build_octic_groups.py for the subgroup lattice, which is stored
in data/octic_groups.json, and on demand for the rest.

Permutations are tuples p of length 8 on the points 0..7, with p[i] the image of i.
"""
from __future__ import annotations

import functools
import json
import re
from pathlib import Path

N = 8
IDENTITY = tuple(range(N))
DATA = Path(__file__).resolve().parent / "data" / "octic_groups.json"

# (generators in cycle notation on 1..8, name in the library, LaTeX name or None, description)
_TABLE = [
    ("(1,2,3,4,5,6,7,8)", "C(8)=8", "C_8", "cyclic group"),
    ("(1,2,3,8)(4,5,6,7) (1,5)(2,6)(3,7)(4,8)", "4[x]2", "C_4 \\times C_2", "abelian group C4 x C2"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8)", "E(8)=2[x]2[x]2", "C_2^3",
     "elementary abelian group of order 8"),
    ("(1,2,3,8)(4,5,6,7) (1,6)(2,5)(3,4)(7,8)", "D_8(8)=[4]2", "D_4", "dihedral group of order 8"),
    ("(1,2,3,8)(4,5,6,7) (1,7,3,5)(2,6,8,4)", "Q_8(8)", "Q_8", "quaternion group"),
    ("(1,2,3,4,5,6,7,8) (1,6)(2,5)(3,4)(7,8)", "D(8)", "D_8", "dihedral group of order 16"),
    ("(1,2,3,4,5,6,7,8) (1,5)(3,7)", "1/2[2^3]4", "C_8 \\rtimes C_2", "modular group of order 16"),
    ("(1,2,3,4,5,6,7,8) (1,3)(2,6)(5,7)", "2D_8(8)=[D(4)]2", "SD_{16}", "semidihedral group of order 16"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (4,5)(6,7)", "E(8):2=D(4)[x]2", "D_4 \\times C_2",
     "D4 x C2"),
    ("(1,5)(3,7) (1,2,3,8)(4,5,6,7)", "[2^2]4", "C_2^2 \\rtimes C_4", "C2^2 : C4"),
    ("(1,5)(3,7) (1,3,5,7)(2,4,6,8) (1,4,5,8)(2,3,6,7)", "1/2[2^3]E(4)=Q_8:2", "Q_8 \\rtimes C_2",
     "central product of C4 and D4"),
    ("(1,3,5,7)(2,4,6,8) (1,3,8)(4,5,7)", "2A_4(8)=[2]A(4)=SL(2,3)", "\\mathrm{SL}_2(\\mathbb{F}_3)", "SL(2,3)"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,2,3)(4,6,5)", "E(8):3=A(4)[x]2", "A_4 \\times C_2",
     "A4 x C2"),
    ("(1,3)(2,8)(4,6)(5,7) (1,2,3)(5,6,7) (1,4)(2,6)(3,7)(5,8)", "S(4)[1/2]2=1/2(S_4[x]2)", "S_4",
     "S4 acting on eight points"),
    ("(1,2,3,4,5,6,7,8) (1,5)(3,7) (1,6)(2,5)(3,4)(7,8)", "[1/4.cD(4)^2]2", "C_8 \\rtimes C_2^2",
     "holomorph of C8"),
    ("(2,6)(3,7) (1,2,3,4,5,6,7,8)", "1/2[2^4]4", None, "group of order 32"),
    ("(1,2,3,8) (1,5)(2,6)(3,7)(4,8)", "[4^2]2", "C_4 \\wr C_2", "wreath product C4 wr C2"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (4,5)(6,7) (4,6)(5,7)", "E(8):E_4=[2^2]D(4)",
     "C_2^2 \\wr C_2", "wreath product C2^2 wr C2"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,3)(4,5,6,7)", "E(8):4=[1/4.eD(4)^2]2", None,
     "C2^3 : C4, order 32"),
    ("(2,6)(3,7) (1,2,3,8)(4,5,6,7)", "[2^3]4", None, "C2^3 : C4, order 32"),
    ("(1,5)(3,7) (1,4,5,8)(2,3)(6,7) (1,3)(2,8)(4,6)(5,7)", "1/2[2^4]E(4)=[1/4.dD(4)^2]2", None, "group of order 32"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (2,3)(4,5) (2,3)(6,7)", "E(8):D_4=[2^3]2^2", None,
     "C2^3 : C2^2, order 32"),
    ("(1,2,3,4,5,6,7,8) (1,3,8)(4,5,7)", "2S_4(8)=GL(2,3)", "\\mathrm{GL}_2(\\mathbb{F}_3)", "GL(2,3)"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,2,3)(4,6,5) (2,3)(4,5)", "E(8):D_6=S(4)[x]2",
     "S_4 \\times C_2", "S4 x C2"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,2,6,3,4,5,7)", "E(8):7=F_56(8)",
     "C_2^3 \\rtimes C_7", "affine group AGL(1,8)"),
    ("(1,2,3,4,5,6,7,8) (1,5)(4,8) (1,7)(3,5)(4,8)", "1/2[2^4]eD(4)", None, "group of order 64"),
    ("(4,8) (1,2,3,8)(4,5,6,7)", "[2^4]4", "C_2 \\wr C_4", "wreath product C2 wr C4"),
    ("(2,6)(3,7) (1,3)(5,7) (1,2,3,4,5,6,7,8)", "1/2[2^4]dD(4)", None, "group of order 64"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,3)(4,5,6,7) (1,3)(5,7)", "E(8):D_8=[2^3]D(4)", None,
     "C2^3 : D4, order 64"),
    ("(2,6)(3,7) (1,3)(4,8)(5,7) (1,2,3,8)(4,5,6,7)", "1/2[2^4]cD(4)", None, "group of order 64"),
    ("(4,8) (1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7)", "[2^4]E(4)", "C_2 \\wr C_2^2", "wreath product C2 wr C2^2"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,2,3)(4,6,5) (2,5)(3,4)", "[2^3]A(4)", None,
     "C2^3 : A4, order 96"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,2,3)(4,6,5) (4,6)(5,7)",
     "E(8):A_4=[1/3.A(4)^2]2=E(4):6", None, "C2^4 : C6, order 96"),
    ("(1,8)(2,3) (1,2,3)(5,6,7) (1,5)(2,7)(3,6)(4,8)", "1/2[E(4)^2:S_3]2=E(4)^2:D_6", None, "C2^4 : S3, order 96"),
    ("(4,8) (1,3)(5,7) (1,2,3,8)(4,5,6,7)", "[2^4]D(4)", "C_2 \\wr D_4", "wreath product C2 wr D4"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,2,6,3,4,5,7) (1,2,3)(4,6,5)", "E(8):F_21",
     "C_2^3 \\rtimes (C_7 \\rtimes C_3)", "affine semilinear group AGammaL(1,8)"),
    ("(1,2,3,4,5,6,8) (1,2,4)(3,6,5) (1,6)(2,3)(4,5)(7,8)", "L(8)=PSL(2,7)", "\\mathrm{PSL}_2(\\mathbb{F}_7)",
     "simple group of order 168 acting on the projective line over F7"),
    ("(4,8) (1,8)(2,3)(4,5)(6,7) (1,2,3)(5,6,7)", "[2^4]A(4)", "C_2 \\wr A_4", "wreath product C2 wr A4"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,2,3)(4,6,5) (1,6)(2,3,5,4)", "[2^3]S(4)", None,
     "C2^3 : S4, order 192"),
    ("(1,5)(4,8) (1,8)(2,3)(4,5)(6,7) (1,2,3)(5,6,7) (2,3)(4,8)(6,7)", "1/2[2^4]S(4)", None, "group of order 192"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,2,3)(4,6,5) (1,3)(4,5,6,7)",
     "E(8):S_4=[E(4)^2:S_3]2=E(4)^2:D_12", None, "C2^3 : S4, order 192"),
    ("(1,3)(2,8) (1,2,3) (1,5)(2,6)(3,7)(4,8)", "[A(4)^2]2", "A_4 \\wr C_2", "wreath product A4 wr C2"),
    ("(1,2,3,4,5,6,8) (1,3,2,6,4,5) (1,6)(2,3)(4,5)(7,8)", "L(8):2=PGL(2,7)", "\\mathrm{PGL}_2(\\mathbb{F}_7)",
     "PGL(2,7) acting on the projective line over F7"),
    ("(4,8) (1,8)(4,5) (1,2,3,8)(4,5,6,7)", "[2^4]S(4)", "C_2 \\wr S_4", "wreath product C2 wr S4"),
    ("(1,3)(2,8) (1,2,3) (1,8)(4,5) (1,5)(2,6)(3,7)(4,8)", "[1/2.S(4)^2]2", None, "group of order 576"),
    ("(1,3)(2,8) (1,2,3) (1,8)(4,5) (1,5)(2,7,3,6)(4,8)", "1/2[S(4)^2]2", None, "group of order 576"),
    ("(1,2,3,8) (2,3) (1,5)(2,6)(3,7)(4,8)", "[S(4)^2]2", "S_4 \\wr C_2", "wreath product S4 wr C2"),
    ("(1,8)(2,3)(4,5)(6,7) (1,3)(2,8)(4,6)(5,7) (1,5)(2,6)(3,7)(4,8) (1,2,6,3,4,5,7) (1,2,3)(4,6,5) (1,2)(5,6)",
     "E(8):L_7=AL(8)", "\\mathrm{AGL}_3(\\mathbb{F}_2)", "affine group of the cube F2^3"),
    ("(1,7,8) (2,7,8) (3,7,8) (4,7,8) (5,7,8) (6,7,8)", "A(8)", "A_8", "alternating group"),
    ("(1,8) (1,2) (2,3) (3,4) (4,5) (5,6) (6,7)", "S(8)", "S_8", "symmetric group"),
]
TEXT = ["C₈", "C₄×C₂", "C₂³", "D₄", "Q₈", "D₈", "C₈⋊C₂", "SD₁₆", "D₄×C₂", "C₂²⋊C₄", "Q₈⋊C₂", "SL₂(3)", "A₄×C₂", "S₄",
        "C₈⋊C₂²", None, "C₄≀C₂", "C₂²≀C₂", None, None, None, None, "GL₂(3)", "S₄×C₂", "C₂³⋊C₇", None, "C₂≀C₄", None, None,
        None, "C₂≀C₂²", None, None, None, "C₂≀D₄", "C₂³⋊(C₇⋊C₃)", "PSL₂(7)", "C₂≀A₄", None, None, None, "A₄≀C₂",
        "PGL₂(7)", "C₂≀S₄", None, None, "S₄≀C₂", "AGL₃(2)", "A₈", "S₈"]
ORDERS = [8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 24, 24, 24, 32, 32, 32, 32, 32, 32, 32, 32, 48, 48, 56, 64, 64, 64, 64, 64,
          64, 96, 96, 96, 128, 168, 168, 192, 192, 192, 192, 288, 336, 384, 576, 576, 1152, 1344, 20160, 40320]
_UNSOLVABLE = {37: ["\\mathrm{PSL}_2(\\mathbb{F}_7)"], 43: ["C_2", "\\mathrm{PSL}_2(\\mathbb{F}_7)"],
               48: ["\\mathrm{PSL}_3(\\mathbb{F}_2)", "C_2", "C_2", "C_2"], 49: ["A_8"], 50: ["C_2", "A_8"]}


# --------------------------------------------------------------------------
# permutations
# --------------------------------------------------------------------------
def mul(p, q):
    """p after q."""
    return tuple(p[i] for i in q)


def inverse(p):
    out = [0] * len(p)
    for i, v in enumerate(p):
        out[v] = i
    return tuple(out)


def conjugate(s, g):
    """s g s^-1."""
    out = [0] * len(g)
    for i, v in enumerate(g):
        out[s[i]] = s[v]
    return tuple(out)


def cycle_type(p):
    seen, out = [False] * len(p), []
    for i in range(len(p)):
        if not seen[i]:
            n, j = 0, i
            while not seen[j]:
                seen[j] = True
                j = p[j]
                n += 1
            out.append(n)
    return tuple(sorted(out, reverse=True))


def is_even(p) -> bool:
    return (len(p) - len(cycle_type(p))) % 2 == 0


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


def closure(generators):
    """All elements of the group generated, as a list starting with the identity."""
    n = len(generators[0]) if generators else N
    start = tuple(range(n))
    seen = {start}
    order = [start]
    frontier = [start]
    while frontier:
        nxt = []
        for p in frontier:
            for g in generators:
                q = tuple(g[i] for i in p)
                if q not in seen:
                    seen.add(q)
                    order.append(q)
                    nxt.append(q)
        frontier = nxt
    return order


def block_systems(generators):
    """Every non-trivial block system of a transitive group, as sorted tuples of sorted blocks."""
    n = len(generators[0])
    found = set()
    for other in range(1, n):
        parent = list(range(n))

        def find(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        todo = [(0, other)]
        while todo:
            a, b = todo.pop()
            ra, rb = find(a), find(b)
            if ra == rb:
                continue
            parent[ra] = rb
            for g in generators:
                todo.append((g[a], g[b]))
        blocks = {}
        for i in range(n):
            blocks.setdefault(find(i), []).append(i)
        if 1 < len(blocks) < n:
            found.add(tuple(sorted(tuple(b) for b in blocks.values())))
    # the systems above are the minimal ones; the others are their joins
    grew = True
    while grew:
        grew = False
        for s1 in list(found):
            for s2 in list(found):
                joined = _join(s1, s2, n)
                if 1 < len(joined) and joined not in found:
                    found.add(joined)
                    grew = True
    return sorted(found, key=lambda s: (len(s), s))


def _join(s1, s2, n):
    """The finest partition that both partitions refine."""
    parent = list(range(n))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for system in (s1, s2):
        for block in system:
            for i in block[1:]:
                parent[find(i)] = find(block[0])
    blocks = {}
    for i in range(n):
        blocks.setdefault(find(i), []).append(i)
    return tuple(sorted(tuple(b) for b in blocks.values()))


# --------------------------------------------------------------------------
# the table
# --------------------------------------------------------------------------
class Group:
    def __init__(self, t, gens, library_name, latex, description):
        self.t = t
        self.key = f"8T{t}"
        self.generators = gens
        self.library_name = library_name
        self.latex = latex or f"8\\mathrm{{T}}{t}"
        self.named = latex is not None
        self.text = TEXT[t - 1] or self.key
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
        for p in (2, 3, 7):
            while n % p == 0:
                out.append(f"C_{p}")
                n //= p
        if n != 1:
            raise RuntimeError("unexpected order")
        return out


GROUPS = [Group(i + 1, _parse(row[0]), row[1], row[2], row[3]) for i, row in enumerate(_TABLE)]
BY_KEY = {g.key: g for g in GROUPS}
SOLVABLE_KEYS = tuple(g.key for g in GROUPS if g.solvable)
UNSOLVABLE_KEYS = tuple(g.key for g in GROUPS if not g.solvable)


def group(t: int) -> Group:
    return GROUPS[t - 1]


def load_lattice() -> bool:
    """Attach the maximal transitive subgroups computed by build_octic_groups.py."""
    if not DATA.exists():
        return False
    with open(DATA) as fh:
        data = json.load(fh)
    for key, rows in data["maximal"].items():
        BY_KEY[key].maximal = [dict(r, rho=tuple(r["rho"]), e=tuple(r["e"]) if r["e"] else None) for r in rows]
    return True


LATTICE_LOADED = load_lattice()


def warm_tables() -> None:
    for g in GROUPS:
        if g.order <= 1344:
            g.cycle_types, g.blocks, g.element_set           # noqa: B018 - cached properties
    for g in GROUPS[48:]:
        g.even                                               # noqa: B018


# cycle types of A8 and S8 without listing the groups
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
    """Cycle types occurring in 8Tt."""
    if t == 50:
        return ALL_TYPES
    if t == 49:
        return EVEN_TYPES
    return GROUPS[t - 1].cycle_types

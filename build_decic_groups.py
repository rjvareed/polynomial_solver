#!/usr/bin/env python3
"""Compute the lattice data that decic.py descends through: for each of the 45
transitive groups K of degree 10, one representative M of every K-conjugacy
class of maximal transitive subgroups, and for each such pair an invariant.

    python build_decic_groups.py [processes]      ->  data/decic_groups.json

Per pair (K, M) the file stores

    t      M is conjugate in S10 to the library group 10Tt
    rho    a permutation with M = rho (10Tt) rho^-1
    e      exponents of a monomial x^e for which the sum F of its images under
           M has stabiliser exactly M inside K (so that F has [K:M] conjugates
           under K); null when M = K n A10, where the discriminant decides
    index  [K : M]
    even   whether M = K n A10

S10 has 3,628,800 elements, too many to list comfortably, so the conjugates of
each group are found as an orbit: a conjugate s G s^-1 is recognised by the set
of its elements of a few rare cycle types (enough of them to generate it), and
the orbit of that set under two generators of S10 is the conjugacy class.
"""
from __future__ import annotations

import json
import sys
import time
from multiprocessing import Pool

from sympy.utilities.iterables import multiset_permutations

import decic_groups as dg
from decic_groups import GROUPS, IDENTITY, closure, conjugate, cycle_type, inverse, is_even, mul

N = 10
COUNT = len(GROUPS)
S_GENS = [(1, 0) + tuple(range(2, N)), tuple(range(1, N)) + (0,)]      # a transposition and a 10-cycle
CLASSES = {}                                         # filled in the parent before the second pool forks


def contains(t, p) -> bool:
    if t == dg.TOP:
        return True
    if t == dg.ALT:
        return is_even(p)
    return p in GROUPS[t - 1].element_set


def signature_base(t):
    """Elements of the rarest cycle types of 10Tt, enough of them to generate the group.
    Conjugation maps this set to the corresponding set of the conjugate."""
    G = GROUPS[t - 1]
    by_type = {}
    for p in G.elements:
        if p != IDENTITY:
            by_type.setdefault(cycle_type(p), []).append(p)
    chosen, gens, span = [], [], {IDENTITY}
    for _, members in sorted(by_type.items(), key=lambda kv: (len(kv[1]), kv[0])):
        chosen += members
        for p in members:
            if p not in span:
                gens.append(p)
                span = set(closure(gens))
        if len(span) == G.order:
            return chosen
    raise RuntimeError("no generating set")


def class_data(t):
    """(one s for each conjugate s (10Tt) s^-1, signature -> position in that list, the
    signature base, for each conjugate the list of groups K containing it)."""
    G = GROUPS[t - 1]
    if t >= dg.ALT:
        return [IDENTITY], None, None, [[k for k in range(1, COUNT + 1) if k > t]]
    base = signature_base(t)
    sig = lambda s: frozenset(conjugate(s, x) for x in base)          # noqa: E731
    index = {sig(IDENTITY): 0}
    reps, frontier = [IDENTITY], [IDENTITY]
    while frontier:
        nxt = []
        for s in frontier:
            for g in S_GENS:
                s2 = mul(g, s)
                key = sig(s2)
                if key not in index:
                    index[key] = len(reps)
                    reps.append(s2)
                    nxt.append(s2)
        frontier = nxt
    inside = []
    bigger = [k for k in range(1, COUNT + 1) if GROUPS[k - 1].order > G.order and GROUPS[k - 1].order % G.order == 0]
    for s in reps:
        cg = [conjugate(s, g) for g in G.generators]
        inside.append([k for k in bigger if all(contains(k, c) for c in cg)])
    return reps, index, base, inside


def act(p, e):
    """The exponent vector of the monomial x^e after the substitution x_i -> x_p(i)."""
    out = [0] * N
    for i, v in enumerate(e):
        out[p[i]] = v
    return tuple(out)


def _candidates():
    """Exponent vectors to try, cheapest first: entries at most 3, total degree at most 13
    and at least one zero; then the two patterns built from 0, 1, 2, 3, 4 on a block of
    five, which the index-2 subgroups of the groups with two blocks of five need."""
    out = []
    for total in range(1, 14):
        for parts in dg._partitions(total, 3):
            if len(parts) < N:
                out += [tuple(e) for e in multiset_permutations(parts + (0,) * (N - len(parts)))]
    out.sort(key=lambda e: (sum(e), max(e), sum(1 for v in e if v), e))
    for parts in ((4, 3, 2, 1, 0, 0, 0, 0, 0, 0), (4, 4, 3, 3, 2, 2, 1, 1, 0, 0)):
        out += sorted(tuple(e) for e in multiset_permutations(parts))
    return out


CANDIDATES = None
GENERIC = tuple(range(N))
LIMIT = 400000                                       # monomials in all the images of an invariant


def find_invariant(K, m_elements, index):
    """Lowest-degree e for which the K-orbit of the set M.e has exactly [K:M] members."""
    global CANDIDATES
    if CANDIDATES is None:
        CANDIDATES = _candidates()
    seen = set()
    for e in CANDIDATES + [GENERIC]:
        if e in seen:
            continue
        orbit = frozenset(act(m, e) for m in m_elements)
        seen |= orbit
        if len(orbit) * index > LIMIT:               # too many terms to be worth it; the generic one stays as fallback
            if e != GENERIC:
                continue
        images = {orbit}
        frontier = [orbit]
        while frontier and len(images) <= index:
            nxt = []
            for o in frontier:
                for g in K.generators:
                    img = frozenset(act(g, v) for v in o)
                    if img not in images:
                        images.add(img)
                        nxt.append(img)
            frontier = nxt
        if len(images) == index:
            return e
    raise RuntimeError("no invariant found")


def maximal_of(k):
    started = time.time()
    K = GROUPS[k - 1]
    candidates = []                                  # (order, t, sigma, [all K-conjugates as sigmas])
    for t in range(1, COUNT):
        reps, index, base, inside = CLASSES[t]
        left = {i for i, ks in enumerate(inside) if k in ks}
        while left:
            start = left.pop()
            orbit, frontier = {start}, [start]
            while frontier:
                nxt = []
                for i in frontier:
                    for g in K.generators:
                        s2 = mul(g, reps[i])
                        j = 0 if index is None else index[frozenset(conjugate(s2, x) for x in base)]
                        if j not in orbit:
                            orbit.add(j)
                            nxt.append(j)
                frontier = nxt
            left -= orbit
            candidates.append((GROUPS[t - 1].order, t, reps[start], [reps[i] for i in sorted(orbit)]))
    candidates.sort(key=lambda c: (-c[0], c[1]))
    accepted = []
    for order, t, sigma, orbit in candidates:
        gens = [conjugate(sigma, g) for g in GROUPS[t - 1].generators]
        inside_other = False
        for order2, t2, _, orbit2 in accepted:
            if order2 == order or order2 % order:
                continue
            for s2 in orbit2:
                inv = inverse(s2)
                if all(contains(t2, conjugate(inv, g)) for g in gens):
                    inside_other = True
                    break
            if inside_other:
                break
        if not inside_other:
            accepted.append((order, t, sigma, orbit))
    rows = []
    for order, t, sigma, orbit in accepted:
        index = K.order // order
        even = index == 2 and not K.even and GROUPS[t - 1].even
        e = None
        if not even:
            if t == dg.ALT:
                raise RuntimeError("A10 below a group other than S10")
            m_elements = [conjugate(sigma, m) for m in GROUPS[t - 1].elements]
            e = find_invariant(K, m_elements, index)
        rows.append({"t": t, "rho": list(sigma), "e": list(e) if e else None, "index": index, "even": even,
                     "conjugates": len(orbit)})
    print(K.key, [(f"10T{r['t']}", r["index"], r["conjugates"], "even" if r["even"] else tuple(r["e"])) for r in rows],
          f"{time.time() - started:.0f}s", flush=True)
    return K.key, rows


def main():
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else None
    started = time.time()
    with Pool(procs) as pool:
        data = pool.map(class_data, range(1, COUNT + 1), chunksize=1)
    for t in range(1, COUNT + 1):
        CLASSES[t] = data[t - 1]
    print("conjugates per class:", {t: len(CLASSES[t][0]) for t in range(1, COUNT + 1)}, f"{time.time() - started:.0f}s",
          flush=True)
    with Pool(procs) as pool:                        # forked now, so the workers share CLASSES
        results = pool.map(maximal_of, range(COUNT, 0, -1), chunksize=1)
    results.sort(key=lambda r: int(r[0].split("T")[1]))
    out = {"source": "generators: GAP transitive groups library (Conway, Hulpke, McKay)", "maximal": dict(results)}
    dg.DATA.parent.mkdir(exist_ok=True)
    with open(dg.DATA, "w") as fh:
        json.dump(out, fh, separators=(",", ":"))
    print("written", dg.DATA, f"{time.time() - started:.0f}s")


if __name__ == "__main__":
    main()

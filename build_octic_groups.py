#!/usr/bin/env python3
"""Compute the lattice data that octic.py descends through: for each of the 50
transitive groups K of degree 8, one representative M of every K-conjugacy
class of maximal transitive subgroups, and for each such pair an invariant.

    python build_octic_groups.py [processes]      ->  data/octic_groups.json

Per pair (K, M) the file stores

    t      M is conjugate in S8 to the library group 8Tt
    rho    a permutation with M = rho (8Tt) rho^-1
    e      exponents of a monomial x^e for which the sum F of its images under
           M has stabiliser exactly M inside K (so that F has [K:M] conjugates
           under K); null when M = K n A8, where the discriminant decides
    index  [K : M]
    even   whether M = K n A8

Everything is brute force over S8 and takes about a minute.
"""
from __future__ import annotations

import itertools
import json
import sys
from multiprocessing import Pool

import octic_groups as og
from octic_groups import GROUPS, IDENTITY, conjugate, inverse, is_even, mul

PERMS = list(itertools.permutations(range(8)))
INDEX = {p: i for i, p in enumerate(PERMS)}


def contains(t, p) -> bool:
    if t == 50:
        return True
    if t == 49:
        return is_even(p)
    return p in GROUPS[t - 1].element_set


def class_data(t):
    """(transversal of the normaliser of 8Tt in S8, coset index of every permutation,
    for each transversal element the list of groups K containing that conjugate)."""
    G = GROUPS[t - 1]
    gens = G.generators
    if t >= 49:
        return [IDENTITY], bytes(len(PERMS)), [[k for k in range(1, 51) if k > t]]
    members = G.element_set
    normaliser = [s for s in PERMS if all(conjugate(s, g) in members for g in gens)]
    rep_of = [-1] * len(PERMS)
    reps = []
    for i, s in enumerate(PERMS):
        if rep_of[i] < 0:
            for n in normaliser:
                rep_of[INDEX[mul(s, n)]] = len(reps)
            reps.append(s)
    inside = []
    for s in reps:
        cg = [conjugate(s, g) for g in gens]
        inside.append([k for k in range(1, 51)
                       if GROUPS[k - 1].order > G.order and GROUPS[k - 1].order % G.order == 0
                       and all(contains(k, c) for c in cg)])
    return reps, rep_of, inside


def act(p, e):
    """The exponent vector of the monomial x^e after the substitution x_i -> x_p(i)."""
    out = [0] * 8
    for i, v in enumerate(e):
        out[p[i]] = v
    return tuple(out)


CANDIDATES = sorted((e for e in itertools.product(range(4), repeat=8) if 0 < sum(e) <= 9 and min(e) == 0),
                    key=lambda e: (sum(e), max(e), sum(1 for v in e if v), e))
GENERIC = tuple(range(8))


def find_invariant(K, m_elements, index):
    """Lowest-degree e for which the K-orbit of the set M.e has exactly [K:M] members."""
    seen = set()
    for e in CANDIDATES + [GENERIC]:
        if e in seen:
            continue
        orbit = frozenset(act(m, e) for m in m_elements)
        seen |= orbit
        if len(orbit) * index > 40320:               # too many terms to be worth it; the generic one stays as fallback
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


def maximal_of(args):
    k, classes = args
    K = GROUPS[k - 1]
    candidates = []                                  # (order, t, sigma, [all K-conjugates as sigmas])
    for t in range(1, 50):
        reps, rep_of, inside = classes[t]
        here = [i for i, ks in enumerate(inside) if k in ks]
        left = set(here)
        while left:
            start = left.pop()
            orbit, frontier = {start}, [start]
            while frontier:
                nxt = []
                for i in frontier:
                    for g in K.generators:
                        j = rep_of[INDEX[mul(g, reps[i])]]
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
            m_elements = [conjugate(sigma, m) for m in GROUPS[t - 1].elements]
            e = find_invariant(K, m_elements, index)
        rows.append({"t": t, "rho": list(sigma), "e": list(e) if e else None, "index": index, "even": even,
                     "conjugates": len(orbit)})
    return K.key, rows


def main():
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else None
    with Pool(procs) as pool:
        data = pool.map(class_data, range(1, 51), chunksize=1)
        classes = {t: data[t - 1] for t in range(1, 51)}
        print("conjugates per class:", {t: len(classes[t][0]) for t in range(1, 51)}, flush=True)
        results = pool.map(maximal_of, [(k, classes) for k in range(1, 51)], chunksize=1)
    out = {"source": "generators: GAP transitive groups library (Conway, Hulpke, McKay)", "maximal": dict(results)}
    for key, rows in results:
        print(key, [(f"8T{r['t']}", r["index"], "even" if r["even"] else tuple(r["e"])) for r in rows], flush=True)
    og.DATA.parent.mkdir(exist_ok=True)
    with open(og.DATA, "w") as fh:
        json.dump(out, fh, separators=(",", ":"))
    print("written", og.DATA)


if __name__ == "__main__":
    main()

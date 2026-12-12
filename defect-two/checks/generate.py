"""Enumerate the profiles of the proof, returning explicit permutations.

Run python checks/generate.py 4 for the 125 permutations of length 9.
Each JSON line contains a one-based permutation and its graph class, level
sizes, and zero-based gap cells. Axis 0 is position and axis 1 is value.
At r = 3 only the bipartite realizations are generated.
"""
import argparse
from itertools import combinations, product
import json


def diagrams(s, g):
    sites = [(i, axis, 0, 0) for i in range(3) if s[i] and s[i+1]
             for axis in range(2)]
    yield from combinations(sites, g)
    if g == 2:
        for origin in sites:
            i, axis = origin[:2]
            if s[i] >= 2:
                yield origin, (i, axis, 1, 0)
            if s[i+1] >= 2:
                yield origin, (i, axis, 0, 1)


def profiles(r):
    if r < 3:
        raise ValueError("r must be at least 3")
    for m, ell, d in [(r-1, r+2, 0), (r+2, r-1, 0), (r, r+1, 2), (r+1, r, 2)]:
        for x in range(1, m+1):
            for z in range(d//x + 1):
                s = (x, ell-z, m-x, z)
                for gaps in diagrams(s, d-x*z):
                    yield s, gaps


def realize(s, gaps):
    """Start from the ranks before crossing. Each reversed comparison changes
    the lower point's rank by +1 and the upper point's rank by -1."""
    start = [sum(s[:i]) for i in range(4)]
    points = [(i,k) for i,w in enumerate(s) for k in range(w)]
    rank = {(i,k): [start[i]+k, start[i]+s[i]-1-k] for i,k in points}
    missing = list(product([(0,k) for k in range(s[0])], [(3,k) for k in range(s[3])]))
    for i, axis, a, b in gaps:
        low = (i, a if axis else s[i]-1-a)
        high = (i+1, s[i+1]-1-b if axis else b)
        rank[low][axis] += 1
        rank[high][axis] -= 1
        missing.append((low, high))
    perm = [0]*sum(s)
    for pos, val in rank.values():
        assert 0 <= pos < len(perm) and not perm[pos]
        perm[pos] = val + 1
    assert set(perm) == set(range(1, len(perm)+1))
    if not missing:
        kind = "A"
    else:
        (u,v), (w,z) = missing
        shared = {u,v} & {w,z}
        assert len(shared) <= 1
        if not shared:
            kind = "D"
        else:
            level, _ = shared.pop()
            kind = "B" if 2*sum(s[level%2::2]) < sum(s) else "C"
    return tuple(perm), kind


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("r", type=int, help="r >= 4 for the theorem, 3 for the bipartite part only")
    args = ap.parse_args()
    for sizes, cells in profiles(args.r):
        p, kind = realize(sizes, cells)
        print(json.dumps(dict(perm=p, graph=kind, levels=sizes, gaps=cells)))

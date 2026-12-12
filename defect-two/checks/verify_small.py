"""Enumerate n = 7, 9 independently of the profile construction. Python 3.11."""

from collections import Counter
from itertools import permutations
from math import factorial


def classify(p, r):
    n = len(p)
    edges = [(i, j) for j in range(n) for i in range(j)
             if p[i] < p[j] and not any(p[i] < p[k] < p[j] for k in range(i + 1, j))]
    if len(edges) != r * (r + 1) - 2:
        return None

    nbr = [set() for _ in p]
    for i, j in edges:
        nbr[i].add(j)
        nbr[j].add(i)
    color = {0: 0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in nbr[i]:
            if j not in color:
                color[j] = 1 - color[i]
                stack.append(j)
            elif color[j] == color[i]:
                return "nonbipartite"
    assert len(color) == n
    small, large = sorted(({v for v in color if color[v] == c} for c in (0, 1)), key=len)
    missing = [(i, j) for i in small for j in large if j not in nbr[i]]
    if not missing:
        assert len(small) == r - 1
        return "A"
    assert len(small) == r and len(missing) == 2
    (x, y), (u, v) = missing
    return "B" if x == u else "C" if y == v else "D"


if __name__ == "__main__":
    from generate import profiles, realize

    for r, expected in [(3, (7, 34, 32, 22, 34)), (4, (9, 44, 42, 30, 0))]:
        n = 2*r+1
        hits = {}
        tested = 0
        for p in permutations(range(1,n+1)):
            tested += 1
            kind = classify(p,r)
            if kind is not None:
                hits[p] = kind
        counts = Counter(hits.values())
        assert tested == factorial(n)
        names = ("A", "B", "C", "D", "nonbipartite")
        print(f"n={n} tested={tested} b={r*(r+1)-2} total={counts.total()}",
              *(f"{k}={counts[k]}" for k in names))
        assert tuple(counts[k] for k in names) == expected
        model = {}
        for sizes, cells in profiles(r):
            p, kind = realize(sizes, cells)
            assert p not in model
            model[p] = kind
        assert model == {p: k for p,k in hits.items() if k != "nonbipartite"}
        print(f"  Exact permutation and graph class match for {len(model)} bipartite cases.")
    assert realize((1,3,4,1), [(1,0,0,0)]) == ((1,4,3,8,2,7,6,5,9), "D")
    print("The nine-point example matches the construction.")

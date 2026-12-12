"""Exhaustive checks for n = 5, 7, 9. Uses only the Python standard library."""

from itertools import permutations


def boxed12(p):
    """Apply the original strict inequalities, independently of the templates."""
    count = 0
    for i, left in enumerate(p):
        for j in range(i + 1, len(p)):
            right = p[j]
            if left < right and not any(left < p[k] < right for k in range(i + 1, j)):
                count += 1
    return count


def blocks(lengths, positions, values):
    """Assign consecutive one-based values in descending order within each block."""
    start = 1
    pieces = {}
    for name in values:
        stop = start + lengths[name]
        pieces[name] = range(stop - 1, start - 1, -1)
        start = stop
    return tuple(v for name in positions for v in pieces[name])


def templates(r):
    for m, ell in ((r, r + 1), (r + 1, r)):
        yield blocks(dict(x=1, V=ell - 1, U=m - 1, y=1), "xVUy", "xVUy")
        for i in range(ell):
            for j in range(m):
                if i and j:
                    continue
                lengths = dict(P=i, x=1, U=m - 1 - j, V=ell - 1 - i, y=1, S=j)
                p = blocks(lengths, "PxUVyS", "PUyxVS")
                yield p
                yield tuple(p.index(v) + 1 for v in range(1, len(p) + 1))


def check(n):
    r = (n - 1) // 2
    target = r * (r + 1) - 1
    actual = {p for p in permutations(range(1, n + 1)) if boxed12(p) == target}
    print(f"n={n}, b={target}, exhaustive count={len(actual)}")
    if n == 5:
        assert len(actual) == 22
        print("  Boundary case confirmed: 22 differs from 8r+2 = 18.")
        return
    generated = list(templates(r))
    assert len(generated) == len(set(generated)), "Repeated template output"
    assert set(generated) == actual, "Template and exhaustive sets differ"
    assert len(actual) == 8 * r + 2
    print(f"  All {len(generated)} template outputs are distinct and match the full set.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    for size in (5, 7, 9):
        check(size)
    print("All checks passed.")

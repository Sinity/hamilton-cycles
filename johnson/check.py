"""Finite bases of the vertex-deletion theorem for J(n,k), MO 158635."""
from itertools import combinations, permutations
from math import comb


def vertices(n, k):
    return list(map(frozenset, combinations(range(n), k)))


def check(V, F, k):
    """For every unordered pair actually build and independently check a path."""
    W = [v for v in V if v not in F]
    S = set(W)
    N = [{j for j, v in enumerate(W) if len(u & v) == k-1} for u in W]

    def visit(i, end, left):
        if not left:
            return [i, end] if end in N[i] else None
        if len(left & N[i]) > len(left & N[end]):
            rev = visit(end, i, left)
            return rev[::-1] if rev else None
        options = left & N[i]
        for j in left:
            degree = len(N[j] & left) + (i in N[j]) + (end in N[j])
            if degree < 2:
                return None
            if degree == 2 and i in N[j]:
                options &= {j}
        for j in sorted(options, key=lambda j: (len(left & N[j]), j)):
            trail = visit(j, end, left - {j})
            if trail:
                return [i] + trail
        return None

    for a, b in combinations(range(len(W)), 2):
        route = visit(a, b, set(range(len(W))) - {a, b})
        if route is None:
            raise ValueError((V, F, W[a], W[b]))
        path = [W[i] for i in route]
        assert path[0] == W[a] and path[-1] == W[b]
        assert len(path) == len(S) and set(path) == S
        assert all(len(u ^ v) == 2 for u, v in zip(path, path[1:]))
    return comb(len(W), 2)


def small(n, k):
    V = vertices(n, k)
    index = {v: i for i, v in enumerate(V)}
    # Permutations are only a speedup. Skip exactly those images already covered.
    images = [[index[frozenset(p[i] for i in v)] for v in V]
              for p in permutations(range(n))]
    total = reps = paths = 0
    for f in range(k*(n-k)-2):
        covered = set()
        for ids in combinations(range(len(V)), f):
            if ids not in covered:
                reps += 1
                paths += check(V, {V[i] for i in ids}, k)
                covered.update(tuple(sorted(p[i] for i in ids)) for p in images)
        assert len(covered) == comb(len(V), f)
        total += len(covered)
    print(n, k, total, reps, paths)


def exceptional(k):
    V = vertices(k+4, k)
    C = frozenset(range(k))
    F = {C}
    for i in range(4):
        for j in C:
            if j != i % k:
                F.add(C - {j} | {k+i})
    assert len(F) == 4*k-3
    print(k+4, k, "exception", 1, check(V, F, k))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use Python without -O")
    print("n k families orbits paths")
    for args in ((4, 2), (5, 2), (6, 2), (6, 3)):
        small(*args)
    for k in (3, 4):
        exceptional(k)

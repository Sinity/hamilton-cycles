#!/usr/bin/env python3
"""Finite checks for "Counting and predicting Hamilton cycles of the hypercube".
Standard library only. No proof depends on this program.

1. All Hamilton cycles of Q_2, Q_3, Q_4: the numbers 1, 6, 1344.
2. The inequality for ranks with random scores, and the normalization of the
   uniform choice, for all tours of Q_3, Q_4 and all Hamilton paths of some graphs.
3. The ranks of the reflected Gray code.
4. The expansion behind the lower bound for unmatched vertices, exactly.
5. Pairs at distance 1, 2, 3 in a set, and the inequality for entropies on the cube.
"""
import itertools
import math
import random
from fractions import Fraction as Q


def cube(d):
    return [[v ^ (1 << i) for i in range(d)] for v in range(1 << d)]


def paths(adj, o, closed=False):
    n = len(adj)
    seen = [False] * n
    seen[o] = True
    p = [o]
    out = []

    def go(v):
        if len(p) == n:
            if not closed or o in adj[v]:
                out.append(tuple(p))
            return
        for u in adj[v]:
            if not seen[u]:
                seen[u] = True
                p.append(u)
                go(u)
                p.pop()
                seen[u] = False
    go(o)
    return out


def ranks(adj, p):
    t = {v: i for i, v in enumerate(p)}
    return [sum(t[u] > t[v] for u in adj[v]) for v in range(len(adj))]


def rank_inequality(rng):
    graphs = [("Q_3", cube(3), False), ("Q_4 tours", cube(4), True)]
    n = 7
    graphs.append(("K_7", [[u for u in range(n) if u != v] for v in range(n)], False))
    graphs.append(("K_4,4", [[u for u in range(8) if u % 2 != v % 2] for v in range(8)], False))
    for k in range(6):
        while True:
            e = {frozenset(c) for c in itertools.combinations(range(8), 2) if rng.random() < .55}
            adj = [[u for u in range(8) if frozenset((u, v)) in e] for v in range(8)]
            if all(adj) and paths(adj, 0):
                break
        graphs.append((f"random {k}", adj, False))
    for name, adj, closed in graphs:
        T = paths(adj, 0, closed)
        rs = [ranks(adj, p) for p in T]
        d = [len(a) for a in adj]
        for r in rs:
            assert r[0] == d[0] and sorted(r)[0] == 0 and sorted(r)[1] > 0
            assert all(r[y] < d[y] for y in range(1, len(adj)))
        assert sum(math.prod(Q(1, max(x, 1)) for x in r) for r in rs) <= 1
        worst = 0
        for trial in range(40):
            mode = trial % 4
            a = [[1.0 if mode == 0 else rng.random() if mode == 1 else float(rng.random() < .5)
                  if mode == 2 else (max(j, 1) / d[y]) ** rng.random() for j in range(d[y])]
                 for y in range(len(adj))]
            left = sum(math.prod(a[y][r[y]] for y in range(1, len(adj))) for r in rs)
            right = math.prod((sum(a[y]) + 1 + math.log(1 + 2 * d[y])) / math.e for y in range(1, len(adj)))
            assert left <= right
            worst = max(worst, left / right)
        print(f"rank inequality, {name}: {len(T)} paths, largest quotient {worst:.4f}")


def gray():
    for d in range(1, 13):
        N = 1 << d
        x = [t ^ (t >> 1) for t in range(N)]
        time = {v: t for t, v in enumerate(x)}
        for t in range(N):
            assert sum(time[x[t] ^ (1 << i)] > t for i in range(d)) == d - bin(t).count("1")
    print("reflected Gray code: ranks are the zeros of t, d <= 12")


def matching_polynomial(adj, alive, z):
    """Sum of z^|M| over the matchings of the graph induced by the set alive."""
    memo = {}

    def go(s):
        if s == 0:
            return Q(1)
        if s in memo:
            return memo[s]
        v = s.bit_length() - 1
        r = s & ~(1 << v)
        val = go(r) + z * sum((go(r & ~(1 << u)) for u in adj[v] if r >> u & 1), Q(0))
        memo[s] = val
        return val
    return go(alive), go


def expansion():
    prism = [[(i + 1) % 3 + 3 * j for i in [v % 3] for j in [v // 3]] + [(v % 3 + 2) % 3 + 3 * (v // 3), (v + 3) % 6]
             for v in range(6)]
    for name, adj in (("Q_2", cube(2)), ("Q_3", cube(3)), ("prism", prism)):
        D, n = len(adj[0]), len(adj)
        for x in (Q(1, 3), Q(2, 5), Q(3, 4)):
            z = (1 - x) / ((D - 1) * x * x)
            y = 1 / (1 + D * z * x)
            assert 1 == x + (D - 1) * z * x * x and y < x
            full = (1 << n) - 1
            total, Z = matching_polynomial(adj, full, z)
            for v0 in range(n):
                R = Z(full & ~(1 << v0)) / total
                acc = Q(0)
                stack = [((v0,), full & ~(1 << v0))]
                odd = Q(0)
                while stack:
                    p, rest = stack.pop()
                    j = len(p) - 1
                    if j >= 1:
                        a = sum(u in p[:max(j - 1, 0)] for u in adj[p[-1]])
                        term = (-1) ** j * y * (z * x) ** (j + 1) * a * Z(rest) / total
                        acc += term
                        if j % 2:
                            odd += term
                    for u in adj[p[-1]]:
                        if rest >> u & 1:
                            stack.append((p + (u,), rest & ~(1 << u)))
                assert R - y == acc and R >= y + odd
        print(f"expansion of the probability of an unmatched vertex: {name}")


def pairs_and_entropy(rng):
    for d in range(2, 9):
        for _ in range(60):
            if rng.random() < .5:
                s = rng.sample(range(1 << d), rng.randint(1, min(1 << d, 40)))
            else:                                       # a walk without repetition
                s = [0]
                for _ in range(40):
                    c = [s[-1] ^ (1 << i) for i in range(d) if s[-1] ^ (1 << i) not in s]
                    if not c:
                        break
                    s.append(rng.choice(c))
            m = len(s)
            for r in (1, 2, 3):
                c = sum(bin(u ^ v).count("1") == r for u in s for v in s)
                assert c <= m * math.log2(m) * d ** (r - 1) + 1e-9
    for d in range(1, 8):
        for _ in range(50):
            N = 1 << d
            g = [rng.random() ** rng.choice((1, 5, 20)) for _ in range(N)]
            q = [x * x for x in g]
            mean = sum(q) / N
            ent = sum(x * math.log(x / mean) for x in q if x > 0) / N
            energy = sum((g[v] - g[v ^ (1 << i)]) ** 2 for v in range(N) for i in range(d)) / (2 * N * d)
            assert ent <= 2 * d * energy + 1e-12
    print("pairs in sets and entropies on the cube: random tests passed")


if __name__ == "__main__":
    rng = random.Random(28)
    for d, h in ((2, 1), (3, 6), (4, 1344)):
        c = len(paths(cube(d), 0, True))
        assert c == 2 * h
        print(f"H({d}) = {h}, root {h ** (1 / 2 ** d):.4f}, d/e = {d / math.e:.4f}")
    rank_inequality(rng)
    gray()
    expansion()
    pairs_and_entropy(rng)
    print("ALL OK")

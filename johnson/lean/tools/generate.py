#!/usr/bin/env python3
"""Certificates for the finite cases of the Johnson graph theorem.

Vertices of J(n,k) are bit masks m < 2^n, fault sets are bit masks over the vertices.
Representatives of the fault sets under coordinate permutations are built level by level.
For each representative R and each vertex m outside it, a permutation takes R + m to a
representative of the next level. For each representative and each pair of survivors there is
a Hamilton path. Nothing here is trusted, the kernel checks the certificates.

Usage: python3 generate.py OUTDIR   (writes OUTDIR/cert.json)
"""
import json, sys, time
from itertools import permutations
from pathlib import Path

sys.setrecursionlimit(10000)

def bits(t):
    while t:
        b = t & -t
        yield b.bit_length() - 1
        t ^= b

def vertices(n, k):
    return [m for m in range(1 << n) if m.bit_count() == k]

def paths(n, k, R):
    """Digits of the Hamilton paths a -> b for survivors a > b, in decreasing order."""
    V = vertices(n, k)
    live = [v for v in V if not R >> v & 1]
    idx = {v: i for i, v in enumerate(live)}
    N = [sum(1 << j for j, v in enumerate(live) if (u ^ v).bit_count() == 2) for u in live]
    full = (1 << len(live)) - 1
    budget = 0

    def visit(i, end, left):
        nonlocal budget
        if not left:
            return [end] if N[end] >> i & 1 else None
        budget -= 1
        if budget < 0:
            return None
        if not left & N[end]:
            return None
        order = sorted(bits(N[i] & left), key=lambda j: ((N[j] & left).bit_count(), j))
        for j in order:
            t = visit(j, end, left ^ (1 << j))
            if t is not None:
                return [j] + t
        return None

    out = []
    for a in range(len(live) - 1, -1, -1):
        for b in range(a - 1, -1, -1):
            left = full ^ (1 << a) ^ (1 << b)
            t = None
            budget = 2000
            t = visit(a, b, left)
            if t is None:                       # try from the other end
                budget = 2000
                s = visit(b, a, left)
                if s is not None:
                    t = s[:-1][::-1] + [b]
            if t is None:
                budget = 10 ** 9
                t = visit(a, b, left)
            assert t is not None, (n, k, R, live[a], live[b])
            assert len(t) == len(live) - 1 and t[-1] == b
            assert len(set(t)) == len(t) and a not in t
            p = [live[a]] + [live[i] for i in t]
            assert all((x ^ y).bit_count() == 2 for x, y in zip(p, p[1:]))
            out.append(p[1:])
    return len(live), out

def levels(n, k, budget):
    """Representatives by number of faults and the transitions between levels."""
    V = vertices(n, k)
    perms = list(permutations(range(n)))
    img = [[sum(1 << p[i] for i in range(n) if m >> i & 1) for m in range(1 << n)] for p in perms]
    cur = [0]
    lev, trans = [cur], []
    for d in range(budget):
        nxt, seen, tr = [], {}, []
        for R in cur:
            row = []
            for m in reversed([v for v in V if not R >> v & 1]):   # decreasing, as log2 finds them
                M = list(bits(R | 1 << m))
                key = R | 1 << m
                if key not in seen:
                    r = len(nxt)
                    nxt.append(key)
                    for pi, t in enumerate(img):                    # the whole orbit
                        s = 0
                        for x in M:
                            s |= 1 << t[x]
                        if s not in seen:
                            seen[s] = (r, pi)
                r, pi = seen[key]
                # pi takes the representative to key, we need the inverse
                p = perms[pi]
                q = [0] * n
                for i, x in enumerate(p):
                    q[x] = i
                row.append((r, q))
            tr.append(row)
        lev.append(nxt); trans.append(tr); cur = nxt
    return lev, trans

def special(k):
    C = (1 << k) - 1
    F = 1 << C
    for i in range(4):
        for j in range(k):
            if j != i % k:
                F |= 1 << (C ^ (1 << j) ^ (1 << (k + i)))
    assert F.bit_count() == 4 * k - 3
    return F

def main(out):
    data = {}
    for n, k in [(4, 2), (5, 2), (6, 2), (6, 3)]:
        t0 = time.time()
        lev, tr = levels(n, k, k * (n - k) - 3)
        reps = [R for l in lev for R in l]
        t1 = time.time()
        ps = [paths(n, k, R) for R in reps]
        data[f"{n}{k}"] = dict(n=n, k=k, levels=lev, trans=tr, paths=ps)
        print(n, k, [len(l) for l in lev], len(reps), sum(len(p[1]) for p in ps),
              f"{t1-t0:.1f}s {time.time()-t1:.1f}s", flush=True)
    for k in (3, 4):
        t0 = time.time()
        R = special(k)
        p = paths(k + 4, k, R)
        data[f"{k+4}{k}"] = dict(n=k + 4, k=k, levels=[[R]], trans=[], paths=[p])
        print(k + 4, k, "exception", len(p[1]), f"{time.time()-t0:.1f}s", flush=True)
    Path(out).mkdir(parents=True, exist_ok=True)
    (Path(out) / "cert.json").write_text(json.dumps(data))

if __name__ == "__main__":
    main(sys.argv[1])

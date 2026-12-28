"""Finite checks for "How many factors make a Cartesian product Hamiltonian?".

No proof depends on this program. Run with: python3 -I -B small.py
Standard library only.
"""
from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, log, prod, ceil

if not __debug__:
    raise SystemExit("assertions are needed")


# 1. Signed weights (Lemma 3.2), all connected admissible labelled graphs with at most six vertices.

def colouring(k, adj):
    col = {0: 1}
    queue = deque([0])
    par = {0: None}
    odd = None
    while queue:
        v = queue.popleft()
        for w in adj[v]:
            if w not in col:
                col[w], par[w] = -col[v], v
                queue.append(w)
            elif col[w] == col[v]:
                odd = (v, w)
    return col, par, odd


def signed(k, adj):
    """The weights of the proof, or None if the graph is not admissible or not connected."""
    col, par, odd = colouring(k, adj)
    if len(col) < k:
        return None
    if odd is None:
        if sum(col.values()):
            return None
        cycle, up, order = [], dict(par), list(col)
    else:                                     # odd cycle from two paths to the root
        def path(v):
            p = [v]
            while par[p[-1]] is not None:
                p.append(par[p[-1]])
            return p
        p, q = path(odd[0]), path(odd[1])
        while len(p) > 1 and len(q) > 1 and p[-2] == q[-2]:
            p.pop(), q.pop()
        cycle = p + q[-2::-1]
        assert len(cycle) % 2 == 1 and len(cycle) >= 3
        up, order, queue = {v: None for v in cycle}, list(cycle), deque(cycle)
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if w not in up:
                    up[w] = v
                    order.append(w)
                    queue.append(w)
    z = {}
    b = [Fraction(0)]*k
    for v in reversed(order):                 # children first
        if up[v] is not None:
            z[frozenset((v, up[v]))] = 1-b[v]
            b[up[v]] += 1-b[v]
    if cycle:                                 # y_i + y_(i+1) = 1 - b_i around the cycle
        L = len(cycle)
        y = sum((-1)**i*(1-b[cycle[i]]) for i in range(L))/2
        for i in range(L):                    # y is the weight of the edge from cycle[i-1] to cycle[i]
            y = 1-b[cycle[i]]-y
            z[frozenset((cycle[i], cycle[(i+1) % L]))] = y
    return z, bool(cycle)


def weights():
    count = 0
    for k in range(2, 7):
        pairs = list(combinations(range(k), 2))
        for mask in range(1 << len(pairs)):
            adj = [[] for _ in range(k)]
            for i, (v, w) in enumerate(pairs):
                if mask >> i & 1:
                    adj[v].append(w)
                    adj[w].append(v)
            res = signed(k, adj)
            if res is None:
                continue
            z, odd = res
            m = max(k, 5)
            for v in range(k):
                at = [x for e, x in z.items() if v in e]
                assert sum(at) == 1 and sum(map(abs, at)) <= 2*m-7
                assert sum(x for x in at if x > 0) <= m-3 and sum(-x for x in at if x < 0) <= m-4
            top = max(map(abs, z.values()))
            assert top <= (max(1, k-5, Fraction(k-2, 2)) if odd else Fraction(k, 2))
            assert all((2*x).denominator == 1 for x in z.values())
            count += 1
    print("signed weights: labelled graphs", count)


# 2. The arcs of Section 5.1, Lemma 5.1 and the expansion in Lemma 5.2.

def gray(t):
    return t ^ t >> 1


def arcs(n):
    return {(t, u): [(t, (u+1) % n), ((t+1) % n, u)] + ([(3, u)] if t == 0 else [])
            for t, u in product(range(n), repeat=2)}


def distances(g, start):
    dist, queue = {start: 0}, deque([start])
    while queue:
        v = queue.popleft()
        for w in g[v]:
            if w not in dist:
                dist[w] = dist[v]+1
                queue.append(w)
    return dist


def cube():
    for n in (4, 8, 16, 32):
        g = arcs(n)
        for v in g:
            for w in g[v]:
                assert bin(gray(v[0]) ^ gray(w[0])).count("1")+bin(gray(v[1]) ^ gray(w[1])).count("1") == 1
        best = min(d[v]+1 for u in range(2) for t in range(n)
                   for d in [distances(g, (t, u))] for v in d if (t, u) in g[v])
        assert best == n-2                    # u can be shifted, so the starts suffice
        for p in (0, 1):
            rows = [v for v in g if sum(v) % 2 == p]
            nb = {(t, u): [(x, (y-1) % n) for x, y in g[t, u]] for t, u in rows}
            assert all(v in nb[v] for v in rows)
            # strongly connected, so that |N(S)| > |S| for nonempty proper S
            back = {v: [] for v in rows}
            for v in rows:
                for w in nb[v]:
                    back[w].append(v)
            assert len(distances(nb, rows[0])) == len(distances(back, rows[0])) == n*n//2
    print("arcs: girth n-2 and expansion for n = 4, 8, 16, 32")


# 3. Integer inequalities used for n, s and m, around the values where h changes.

def parameters():
    cases = {2**(8*h*h)+e for h in range(4, 33) for e in (-1, 0, 1)} - {2**128-1}
    for m in cases:
        L = m.bit_length()                    # log2(m) <= L
        h = isqrt((L-1)//8)
        n = 2**h
        s = -(-m//(n-5))
        assert n >= 16 and m >= n**(8*h)
        assert 8*L <= s <= m and s*s >= 12*L*(s+m) and s*m*m <= m**3
        assert m <= (n-5)*s                   # 1 + m/s <= n-4
        assert 48*h < n*n and 12*h < n**4     # eta < 1/8, y < 1/3
        r = 2+(m*(L+3))//2                    # an upper bound for r
        assert (r+1)*m <= m**3
    print("parameters:", len(cases), "values of m")


# 4. Lemma 5.3 for h = 4 and a triangle with three leaves at one vertex.

def route(rows, cols, g):
    total = sum(rows.values())
    assert total == sum(cols.values()) and min(*rows.values(), *cols.values()) > 0
    cap = defaultdict(dict)

    def edge(a, b, d):
        cap[a][b], cap[b][a] = d, 0
    for a, d in rows.items():
        edge("s", a, d)
        for b in g[a]:
            edge(a, b, total)
    for b, d in cols.items():
        edge(b, "z", d)
    sent = 0
    while sent < total:
        prev, queue = {"s": None}, deque(["s"])
        while queue and "z" not in prev:
            a = queue.popleft()
            for b, v in cap[a].items():
                if v and b not in prev:
                    prev[b] = a
                    queue.append(b)
        assert "z" in prev
        path, b = [], "z"
        while b != "s":
            path.append((prev[b], b))
            b = prev[b]
        d = min(cap[a][b] for a, b in path)
        for a, b in path:
            cap[a][b] -= d
            cap[b][a] += d
        sent += d
    return {(a, b): cap[b][a] for a in rows for b in g[a] if cap[b][a]}


def box():
    D = 2**17                                 # beta_i = +-1/D, all numbers times D^8
    g = arcs(16)
    z = {(0, 1): -1, (0, 2): -1, (1, 2): 2, (0, 3): 1, (0, 4): 1, (0, 5): 1}
    for sign in (1, -1):
        w, mat = {}, {}
        for t, u in g:
            bits = gray(t)+16*gray(u)
            w[t, u] = prod(D+(-1)**(bits >> i & 1)*(sign if i == 0 else 1) for i in range(8))
            for (x, y), v in z.items():
                val = 4*(-1)**(t+u)*sign*v
                if val > 0:
                    a, b = (x, y) if t % 2 == 0 else (y, x)
                    mat[(a, (t, u)), (b, (t, u))] = val
        for x in range(6):
            for p in (0, 1):
                rows = {a: w[a]-sum(v for (s, _), v in mat.items() if s == (x, a) and _[0] != x)
                        for a in g if sum(a) % 2 == p}
                cols = {a: w[a]-sum(v for (_, s), v in mat.items() if s == (x, a) and _[0] != x)
                        for a in g if sum(a) % 2 != p}
                for (a, b), v in route(rows, cols, g).items():
                    mat[(x, a), (x, b)] = v
        out, inc = defaultdict(int), defaultdict(int)
        for ((x, a), (y, b)), v in mat.items():
            assert v > 0
            out[x, a] += v
            inc[y, b] += v
        assert out == inc == {(x, a): w[a] for x in range(6) for a in g}
    print("weighted cube: both signs of tau, h = 4")


# 5. The sharp examples for covers, Section 2, for m = 5 and 6.

def has_cover(m, j):
    star = [[0] if x else list(range(1, m)) for x in range(m)]
    F = [[1, 2]+list(range(3, m)), [0, 2], [0, 1]]+[[0]]*(m-3)
    dims = [F]+[star]*j
    V = list(product(range(m), repeat=j+1))
    adj = {v: [v[:i]+(w,)+v[i+1:] for i in range(j+1) for w in dims[i][v[i]]] for v in V}
    right, left = {}, {}
    while True:                               # Hopcroft and Karp
        dist = {v: 0 for v in V if v not in left}
        queue, found = deque(dist), False
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                u = right.get(w)
                if u is None:
                    found = True
                elif u not in dist:
                    dist[u] = dist[v]+1
                    queue.append(u)
        if not found:
            return len(left) == len(V)
        it = {v: iter(adj[v]) for v in dist}
        for s in [v for v in dist if v not in left]:
            stack = [s]
            choice = {}
            while stack:
                v = stack[-1]
                for w in it[v]:
                    u = right.get(w)
                    if u is None or dist.get(u) == dist[v]+1:
                        choice[v] = w
                        if u is None:
                            for x in stack:
                                left[x], right[choice[x]] = choice[x], x
                            stack = []
                        else:
                            stack.append(u)
                        break
                else:
                    stack.pop()


def covers():
    for m in (5, 6):
        T = 1+ceil(log(2*m-7)/-log(1-2/m))
        assert not has_cover(m, T-2) and has_cover(m, T-1)
        print("covers: T_1(%d) = %d, the example with %d factors has none" % (m, T, T-1))


weights()
cube()
parameters()
box()
covers()
print("ALL OK")

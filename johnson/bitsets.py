"""Check finite cases by bitsets, adjacent swaps and prescribed endpoints."""
from itertools import combinations
from math import comb
from hashlib import sha256
from functools import lru_cache

def bits(t):
    while t:
        b=t&-t
        yield b.bit_length()-1
        t ^= b

def run(n,k,special=False):
    vs=[v for v in range(1<<n) if v.bit_count()==k]
    index={v:i for i,v in enumerate(vs)}
    graph=[sum(1<<i for i,u in enumerate(vs) if (u^v).bit_count()==2) for v in vs]
    assert all(v.bit_count()==k*(n-k) for v in graph)
    gens=[]
    for j in range(n-1):
        m=3<<j
        gens.append([1<<index[v if (v&m) in (0,m) else v^m] for v in vs])
    def faults():
        if special:
            center=(1<<k)-1
            keep={center^(1<<(k+i))^(1<<(i%k)) for i in range(4)}
            f=((1<<index[center])|graph[index[center]]) ^ sum(1<<index[t] for t in keep)
            assert f.bit_count()==k*(n-k)-3
            yield f,1
            return
        for d in range(k*(n-k)-2):
            # Generate every d-subset and certify coverage using only adjacent coordinate swaps.
            seen=set()
            for a in combinations(range(len(vs)),d):
                f=sum(1<<i for i in a)
                if f in seen:continue
                q=[f];seen.add(f)
                for x in q:
                    for pi in gens:
                        v=sum(pi[i] for i in bits(x))
                        if v not in seen:seen.add(v);q.append(v)
                yield f,len(q)
            assert len(seen)==comb(len(vs),d)
    reps=total=pairs=images=0
    digest=sha256()
    for f,order in faults():
        reps+=1
        total+=order
        live=((1<<len(vs))-1)^f
        for a,b in combinations(bits(live),2):
            @lru_cache(maxsize=40000)
            def complete(u,x):
                if not x:return (u,b) if graph[b]&(1<<u) else None
                if not x&graph[b]:return None
                # Choose a low residual degree first, deterministic ties by decreasing index.
                for v in sorted(bits(graph[u]&x),key=lambda v:((graph[v]&x).bit_count(),-v)):
                    r=complete(v,x^(1<<v))
                    if r is not None:return (u,)+r
                return None
            t=complete(a,live^(1<<a)^(1<<b))
            assert t and t[0]==a and t[-1]==b
            assert len(t)==len(set(t))==len(vs)-f.bit_count()
            assert set(t)==set(bits(live))
            assert all((vs[u]&vs[v]).bit_count()==k-1 for u,v in zip(t,t[1:]))
            digest.update(f.to_bytes(10,'little')+bytes(t))
            pairs+=1;images+=order
            complete.cache_clear()
    if not special:
        assert images==sum(comb(len(vs),i)*comb(len(vs)-i,2) for i in range(k*(n-k)-2))
    print(n,k,total,reps,pairs,images,digest.hexdigest(),flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    for n,k in [(4,2),(5,2),(6,2),(6,3),(7,3),(8,4)]:run(n,k,n>6)

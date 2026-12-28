"""Halin extrema by branch and list messages. All comparisons are exact."""
import sys
from itertools import combinations
from functools import lru_cache


def single(branch):
    a,b,c = branch
    return (a,c,b,0)


def append(forest,branch):
    p,u,v,x = forest
    a,b,c = branch
    return (p*a,u*a,p*b,x*a+v*c)


def close(forest):
    p,u,v,x = forest
    return (x,v,u)


def dominates(v, w):
    return all(a >= b for a,b in zip(v,w))


def on_segment(v,u,w):
    """Does the segment [v,u] contain a componentwise upper bound on w?"""
    low,ld,high,hd = 0,1,1,1
    for a,b,z in zip(v,u,w):
        if a==b:
            if a<z:
                return False
        elif a>b:
            if (z-b)*ld>low*(a-b):
                low,ld=z-b,a-b
        elif (b-z)*hd<high*(b-a):
            high,hd=b-z,b-a
        if low*hd>high*ld:
            return False
    return True


def prune(pool):
    """Safe for maximizing any nonnegative linear functional."""
    keep={}
    for v in sorted(pool,key=lambda z:(sum(z),z),reverse=True):
        if any(dominates(u,v) for u in keep):
            continue
        if any(on_segment(u,w,v) for u,w in combinations(keep,2)):
            continue
        keep[v]=pool[v]
    return keep


def maxima(limit):
    # L = leaf. At an internal node, parenthesize its ordered children.
    B={1:{(1,1,1):'L'},2:{}}
    F={1:{(1,1,1,0):'L'}}
    for s in range(2,limit-1):
        multi={}
        for i in range(1,s):
            for f,word in F[i].items():
                for v,child in B[s-i].items():
                    multi.setdefault(append(f,v),word+child)
        B[s+1]=prune({close(f):'('+word+')' for f,word in multi.items()})
        F[s]=prune({**multi,**{single(v):w for v,w in B[s].items()}})
        n=s+2
        value,v=max((sum(v),v) for v in B[s+1])
        yield n,value,B[s+1][v]


# Entry (k, *v) denotes v / lambda^k, lambda = sqrt(golden ratio).
BRANCH=[(1,1,1,1),(6,4,1,1),(12,17,1,4),(12,17,4,1)]
FOREST=([(i,1,1,1,i-1) for i in range(1,6)]
        +[(i+6,4,a,b,4*i-3) for i in range(1,6) for a,b in [(4,1),(1,4)]]
        +[(15,16,4,4,40),(16,16,4,4,56),(12,17,1,4,0),(12,17,4,1,0),(6,4,1,1,0)])


def transitions():
    for k,*v in BRANCH:
        yield (k,*single(v)),FOREST
    for n,*f in FOREST:
        for k,*v in BRANCH:
            w=append(f,v)
            yield (n+k,*w),FOREST
            yield (n+k+1,*close(w)),BRANCH


def sign_lower(terms):
    """Certify nonnegativity in Z[lambda], including exact equalities."""
    coeff=[0]*4
    for k,c in terms:
        a,b,d,e=c,0,0,0
        for _ in range(k):
            a,b,d,e=e,a,b+e,d
        for j,x in enumerate((a,b,d,e)):
            coeff[j]+=x
    # lambda^4=lambda^2+1 and polynomial strictly increasing above 1.
    m=10**10
    l=12720196495
    assert l**4-l*l*m*m-m**4 < 0 < (l+1)**4-(l+1)**2*m*m-m**4
    return sum(c*(l+(c<0))**j*m**(3-j) for j,c in enumerate(coeff))>=0


@lru_cache(None)
def det(rows):
    if not rows:
        return 1
    return sum((-1)**i*x*det(tuple(r[:i]+r[i+1:] for r in rows[1:]))
               for i,x in enumerate(rows[0]) if x)


def certify(target,pool):
    """Small rational cone search, selecting tight coordinates by Cramer's rule."""
    n,*w=target
    if target in pool:
        return 1
    for k in range(1,len(w)+1):
        for basis in combinations(pool,k):
            for js in combinations(range(len(w)),k):
                rows=tuple(tuple(t[j+1] for j in js) for t in basis)
                d=det(rows)
                if not d:
                    continue
                rhs=tuple(w[j] for j in js)
                z=[det(rows[:i]+(rhs,)+rows[i+1:]) for i in range(k)]
                if d<0:
                    d,z=-d,[-x for x in z]
                if min(z)<=0:
                    continue
                if any(sum(x*t[j+1] for x,t in zip(z,basis)) < d*u for j,u in enumerate(w)):
                    continue
                if sign_lower([(n,d)]+[(t[0],-x) for x,t in zip(z,basis)]):
                    return k
    raise AssertionError(target)


def certificate():
    from collections import Counter
    assert (1,1,1,1) in BRANCH
    for n,*v in BRANCH:
        assert sign_lower([(n+1,2),(0,-sum(v))])
    return dict(sorted(Counter(certify(t,pool) for t,pool in transitions()).items()))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('use Python without optimization')
    print('closure witnesses by support size',certificate(),flush=True)
    for row in maxima(int(sys.argv[1]) if len(sys.argv)>1 else 30):
        print(*row,flush=True)

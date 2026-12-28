"""Independent check by constructing all leaf-rooted plane trees and graph DFS."""
from functools import lru_cache
import halin as h


@lru_cache(None)
def trees(n):
    if n==1:
        return [()]
    return [t for t in lists(n-1) if len(t)>=2]


def lists(n):
    if n==0:
        yield ()
    for i in range(1,n+1):
        for t in trees(i):
            for rest in lists(n-i):
                yield (t,)+rest


def message(tree):
    if not tree:
        return (1,1,1)
    f=h.single(message(tree[0]))
    for child in tree[1:]:
        f=h.append(f,message(child))
    return h.close(f)


def dfs(tree):
    A=[set()]
    leaves=[0]

    def edge(a,b):
        A[a].add(b)
        A[b].add(a)

    def visit(t,parent):
        i=len(A)
        A.append(set())
        edge(i,parent)
        if not t:
            leaves.append(i)
        for child in t:
            visit(child,i)

    visit(tree,0)
    for a,b in zip(leaves,leaves[1:]+[0]):
        edge(a,b)

    def extend(i,unused):
        if not unused:
            return int(0 in A[i])
        return sum(extend(j,unused-{j}) for j in A[i]&unused)

    both=extend(0,set(range(1,len(A))))
    assert both%2==0
    return both//2


def parse(word):
    it=iter(word)
    def take(letter):
        if letter=='L':
            return ()
        assert letter=='('
        children=[]
        while (c:=next(it))!=')':
            children.append(take(c))
        assert len(children)>=2
        return tuple(children)
    tree=take(next(it))
    assert next(it,None) is None
    return tree


def size(tree):
    return 1+sum(map(size,tree))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    total=0
    for n,opt,word in h.maxima(24):
        t=parse(word)
        assert size(t)==n-1 and sum(message(t))==opt
        if n<=12:
            best=0
            for t in trees(n-1):
                count=dfs(t)
                assert count==sum(message(t)),(t,count)
                total+=1
                best=max(best,count)
            assert best==opt
    print(total,'plane trees checked by DFS, n=4..12. Witnesses checked through 24.')

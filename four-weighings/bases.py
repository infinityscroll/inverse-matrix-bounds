"""Generate every terminal atom on the ternary 4-cube, up to signed permutations.

Terminal means that the sum of no two occurrences lies in the cube. Opposite
pairs, which merge to zero, are added as separate seeds. Requires Python 3.10+.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys


def unpack(v):
    return tuple((v // (3 ** i)) % 3 - 1 for i in range(4))


def pack(x):
    return 40 + sum((3**i) * a for i, a in enumerate(x))


V = [unpack(i) for i in range(81)]
assert all(pack(v) == i for i, v in enumerate(V))
points = set(range(81)) - {40}
neighbors = {i: {j for j in points if i != j and
                  any(a*b == 1 for a,b in zip(V[i],V[j]))} for i in points}


def cliques(R, P, X):
    """Bron-Kerbosch with a pivot, on a graph with no loops."""
    if not (P or X):
        yield frozenset(R)
        return
    u = max(P | X, key=lambda i: len(P & neighbors[i]))
    for i in sorted(P - neighbors[u]):
        yield from cliques(R | {i}, P & neighbors[i], X & neighbors[i])
        P.remove(i)
        X.add(i)


def orbit(C):
    for p in permutations(range(4)):
        for s in product((-1, 1), repeat=4):
            yield frozenset(pack([s[k]*V[i][p[k]] for k in range(4)]) for i in C)


def plus(x, y):
    return tuple(a+b for a,b in zip(x,y))


def dominates(x,y):
    return all(a >= b for a,b in zip(x,y))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def generators(C):
    """Append one homogeneous equation at a time by opposite-sign completion."""
    m = len(C)
    A = [tuple(int(i == j) for j in range(m)) for i in range(m)]
    for row in zip(*(V[i] for i in C)):
        G = {x: dot(row,x) for x in A}
        while True:
            S = {plus(x,y) for x,u in G.items() if u > 0
                 for y,v in G.items() if v < 0}
            before = len(G)
            for t in sorted(S,key=lambda x:(sum(x),x)):
                if t in G:
                    continue
                z = dot(row,t)
                if not any((0 <= w <= z or z <= w <= 0) and dominates(t,g)
                           for g,w in G.items()):
                    G[t] = z
            if before == len(G):
                break
        A = [x for x,v in G.items() if not v]
        A = [x for x in A if not any(y != x and dominates(x,y) for y in A)]
    return A


def reduce_face(C):
    for v in product(range(-4,5),repeat=4):
        dots = {i:dot(V[i],v) for i in C}
        if min(dots.values()) >= 0 and max(dots.values()) > 0:
            return tuple(i for i in C if not dots[i])
    return C


def seeds():
    # A pair for each possible number of nonzero coordinates.
    pairs = [(i,80-i) for i in [13,4,1,0]]
    assert {sum(map(abs,V[i])) for i,j in pairs} == {1,2,3,4}
    L = list(cliques(set(),points.copy(),set()))
    pending = set(L)
    assert len(L) == len(pending) == 256
    print('maximal cliques',sorted(Counter(map(len,L)).items()))
    out = pairs[:]
    while pending:
        C = min(tuple(sorted(C)) for C in pending)
        images = set(orbit(C))
        assert images <= pending
        pending -= images
        D = C
        while D:
            E = reduce_face(D)
            if D == E:
                break
            D = E
        A = generators(D) if D else []
        print('size',len(C),'orbit',len(images),'face',len(D),
              'atoms',len(A),'lengths',sorted(Counter(map(sum,A)).items()))
        for x in A:
            W = tuple(i for i,n in zip(D,x) for _ in range(n))
            assert 2 <= len(W) <= 25
            assert all(sum(a) == 0 for a in zip(*(V[i] for i in W)))
            assert all(j in neighbors[i] for i,j in combinations(set(W),2))
            out.append(W)
    return sorted(out,key=lambda w:(len(w),w))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    atoms = seeds()
    print('seeds before orbit reduction',len(atoms))
    with Path(sys.argv[1]).open('w') as f:
        for w in atoms:
            print(len(w),*w,file=f)

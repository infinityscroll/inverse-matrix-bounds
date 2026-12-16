"""Enumerate atoms in the ternary cubes of dimensions 1, 2 and 3 without quotienting by symmetry."""
from collections import Counter
from math import prod
V = [tuple((i//(3**j))%3-1 for j in range(4)) for i in range(81)]
points = set(range(81)) - {40}
def plus(x,y):return tuple(a+b for a,b in zip(x,y))

def atoms(d):
    active = {i for i in points if not any(V[i][d:])}
    assert len(active)==3**d-1
    terminal = []
    if d==3:
        for sign in (1,-1):
            word = tuple(sorted(i for i in active if prod(V[i][:3])==sign))
            assert len(word)==4 and all(sum(t)==0 for t in zip(*(V[i] for i in word)))
            terminal.append(word)
    words = {n:set() for n in range(2,32)}
    for i in active:
        words[2].add(tuple(sorted((i,80-i))))
    for W in terminal:
        words[len(W)].add(W)
    splits = {z: [(a,b) for a in active for b in active if a<b and plus(V[a],V[b])==V[z]] for z in active}
    print('dimension',d,'nonzero sites',len(active),
          'distinct terminal atoms',len(set(terminal)),'largest terminal length',max(map(len,terminal),default=0))
    for n in range(2,31):
        if not words[n] and n>max(map(len,terminal),default=0):
            print('dimension',d,'empty level',n,'maximum',n-1)
            return words
        support = Counter(len(set(W)) for W in words[n])
        print('length',n,'multisets',len(words[n]),'site counts',sorted(support.items()))
        for w in words[n]:
            for z in set(w):
                U = list(w)
                U.remove(z)
                seen = {(0,)*4}
                for i in U:
                    seen |= {plus(x,V[i]) for x in seen}
                for a,b in splits[z]:
                    if V[80-a] not in seen:
                        words[n+1].add(tuple(sorted(U+[a,b])))
    raise RuntimeError('no empty level')


def main():
    for d in (1,2,3):
        W=atoms(d)
        n=max(k for k,v in W.items() if v)
        assert n==(2,4,10)[d-1]
        hist=Counter(tuple(sorted(Counter(w).values())) for w in W[n])
        print('maximal multiplicity profiles',sorted(hist.items()))
        for w in sorted(W[n]):
            c=Counter(w)
            if min(c.values())!=1 or len(c)!=d+1:
                continue
            from itertools import permutations
            basis=[V[i][:d] for i in sorted(c)[1:]]
            det=sum((-1)**sum(p[i]>p[j] for i in range(d) for j in range(i+1,d))
                    *prod(basis[j][p[j]] for j in range(d)) for p in permutations(range(d)))
            if det:
                print('unit circuit',[(V[i][:d],m) for i,m in sorted(c.items())],'minor',det)
                break
        else:
            raise RuntimeError('unit circuit missing')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    main()

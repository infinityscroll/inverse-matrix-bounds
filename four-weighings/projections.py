"""Counterexample to the single placeholder argument for unrestricted atoms."""
from itertools import product
from collections import Counter
from bases import V,plus


def check(W):
    d=len(W)
    hits={}
    for choice in product((0,1),repeat=d):
        h=(0,)*4
        for i,c in enumerate(choice):
            if c:h=plus(h,V[W[i]])
        hits.setdefault(h,[]).append(choice)
    assert len(hits[(0,)*4])==2 and hits[(0,)*4][-1]==(1,)*d
    blocked=set()
    for j,v in enumerate(V):
        if j==40:continue
        for s in range(1,d//2+1):
            h=tuple(x*s for x in v)
            suitable=[x for x in hits.get(h,[]) if sum(x)>=2*s]
            if suitable:
                mask=max(suitable,key=sum)
                k=sum(mask)
                t=k-s
                assert 0<t<d and 0<=2*t-k<=d
                blocked.add(j)
                if j in W: print('v',j,'k',k,'t',t,'witness',tuple(i for i,b in zip(W,mask) if b))
                break
    print('atom',W,'vectors obstructed',len(blocked))
    assert len(blocked)==80

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    check([0,2,6,23,25,45,59,61,63,77,79])
    check([0,5,9,23,25,47,51,59,61,61,66,73])

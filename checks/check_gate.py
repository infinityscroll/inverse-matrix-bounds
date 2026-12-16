"""Verify a strict sign threshold representation and its dual lower bound.

This checker does not need the matrix-generation code or a numerical solver.
It proves the bound without enumerating the sign cube.
Run with python3 -B check_gate.py gate178.json
"""
from pathlib import Path
import json
import sys


def verify(path):
    d=json.loads(Path(path).read_text())
    n,j=d['arity'],d['coordinate']-1
    w,t=d['weights'],d['threshold']
    dual,den=d['dual'],d['denominator']
    words=d['vertices']
    assert all(type(z)==int for z in [n,j,t,den,*w,*dual])
    assert len(w)==n and 0<=j<n and den>0 and len(words)==len(dual)
    assert (sum(w)-t)%2==1  # no tie anywhere
    profile=[0]*(n+1)
    for word,b in zip(words,dual,strict=True):
        assert len(word)==n and set(word)<={'0','1'}
        v=[2*int(c)-1 for c in word]+[-1]
        score=sum(a*y for a,y in zip(w+[t],v,strict=True))
        assert score!=0
        assert not b or score*b>0
        for i,y in enumerate(v):profile[i]+=b*y
    assert profile==[den*int(i==j) for i in range(n+1)]
    bound=(sum(map(abs,dual))+den-1)//den
    assert d['minimum_coordinate']==bound<=w[j]
    # Any integral strict score agreeing in sign on the listed
    # vertices has magnitude >= 1 at each of them. Multiplication
    # by the signed dual and summation give den * w'_j >= sum |b|.
    print(f"{path} verified. Every strict integer representation needs weight "
          f"{j+1} >= {bound} ({len(str(bound))} digits).")
    return bound


if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    if not sys.argv[1:]:raise SystemExit("provide at least one gate JSON")
    for name in sys.argv[1:]:verify(name)

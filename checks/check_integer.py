"""Check the integer-circuit corollary using only exact integer arithmetic.

Usage: python3 -B check_integer.py examples/integer*.txt
"""
import math
from pathlib import Path
import sys
from check_denominators import mul


def solve(a,j):
    """Bareiss solve with one unit RHS and a guaranteed unimodular matrix."""
    n=len(a)
    a=[list(row)+[int(i==j)] for i,row in enumerate(a)]
    pivot=sgn=1
    for i in range(n-1):
        x=next(j for j in range(i,n) if a[j][i])
        if x!=i:
            a[i],a[x]=a[x],a[i]
            sgn=-sgn
        p=a[i]
        for row in a[i+1:]:
            b=row[i]
            for s in range(i+1,n+1):
                v,r=divmod(row[s]*p[i]-b*p[s],pivot)
                assert r==0
                row[s]=v
            row[i]=0
        pivot=p[i]
    det=sgn*a[-1][-2]
    assert abs(det)==1
    u=[0]*n
    for i in reversed(range(n)):
        z=a[i][-1]-sum(a[i][j]*u[j] for j in range(i+1,n))
        u[i],r=divmod(z,a[i][i])
        assert r==0
    return det,u


def verify(p):
    p=Path(p)
    n,det,row,col,entry,den=map(int,p.with_suffix('.meta').read_text().split())
    assert 1<=row<=n and 1<=col<=n and den==1
    A=[list(map(int,r.split())) for r in p.read_text().splitlines()]
    assert len(A)==n and all(len(r)==n for r in A)
    R=max(abs(b) for a in A for b in a)
    assert R>=1
    d,u=solve(A,col-1)
    assert det==d and u[row-1]==entry
    assert mul(A,u)==[int(i==col-1) for i in range(n)]
    assert math.gcd(*u)==1
    mass=sum(map(abs,u))
    loss=.5*math.log2(n)+(n-1)*(.5*math.log2(n-1)+math.log2(R))-math.log2(mass)
    print(f"Order {n}, radius {R}, det {d}, rank {n-1}, support {n-u.count(0)}")
    print(f"  primitive mass {mass} ({len(str(mass))} digits), mass/entry {mass/abs(entry):.6f}, loss {loss:.3f} bits")
    return mass


if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    if not sys.argv[1:]:raise SystemExit("provide at least one integer matrix file")
    for p in sys.argv[1:]:verify(p)

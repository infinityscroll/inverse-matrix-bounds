"""Exact finite tests for the binary border, determinant interval and sign bound.

No dependencies beyond Python 3.10+. Uses a fraction-free determinant computation
and independent Gaussian solves. No sampling assertion about asymptotic growth.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

from fractions import Fraction
from itertools import product
from math import gcd
from random import Random

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def determinant(A):
    a = [row[:] for row in A]
    n = len(A)
    sign = prev = 1
    for i in range(n-1):
        pivot = next((j for j in range(i,n) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            sign = -sign
            a[i],a[pivot] = a[pivot],a[i]
        p = a[i][i]
        for j in range(i+1,n):
            x = a[j][i]
            for k in range(i+1,n):
                y = p*a[j][k]-x*a[i][k]
                assert y % prev == 0
                a[j][k] = y//prev
        prev = p
    return sign*a[-1][-1]

def solve(A,b):
    n = len(A)
    a = [list(map(Fraction,row+[t])) for row,t in zip(A,b,strict=True)]
    for i in range(n):
        j = next(j for j in range(i,n) if a[j][i])
        a[i],a[j] = a[j],a[i]
        pivot = a[i][i]
        a[i] = [x/pivot for x in a[i]]
        for j,row in enumerate(a):
            if j != i and row[i]:
                a[j] = [x-row[i]*y for x,y in zip(row,a[i])]
    out = [row[-1] for row in a]
    assert all(dot(r,out)==t for r,t in zip(A,b))
    return out

def cofactors(B):
    return [(-1)**j*determinant([row[:j]+row[j+1:] for row in B])
            for j in range(len(B)+1)]

def bezout(c):
    d,v = 0,[]
    for x in c:
        a,b = d,x
        s,t,u,w = 1,0,0,1
        while b:
            q = a//b
            a,b = b,a-q*b
            s,t,u,w = u,w,s-q*u,t-q*w
        d = abs(a)
        v = [(1 if a>0 else -1)*z for z in [s*z for z in v]+[t]]
    assert d == dot(v,c) == 1
    return v

def construct(B,c,T):
    h = len(B)
    q0 = [T*z for z in bezout(c)]
    # Expand q0 in the basis of rows of B and c, then round.
    a = solve([list(row) for row in zip(*(B+[c]))],q0)
    assert a[-1] == Fraction(T,dot(c,c))
    v = list(map(round,a[:-1]))
    q = [x-dot(row,v) for x,row in zip(q0,zip(*B))]
    assert dot(q,c) == T and 2*max(map(abs,q)) <= 2+h
    k = 0
    while 4**k < 3*h+4:
        k += 1
    digits = []
    for j in range(2*k):
        digits.append([x%2 for x in q])
        q = [-(x//2) for x in q]
    assert not any(q)
    n = h+1+4*k
    U = [row+[0]*(4*k) for row in B]
    for j in reversed(range(2*k)):
        for t in range(2):
            row = digits[j]+[0]*(4*k)
            i = n-2-2*j
            row[i+t] = 1
            if j+1 < 2*k:
                row[i-2] = row[i-1] = 1
            U.append(row)
    U.append([0]*(n-2)+[1,0])
    assert set(sum(U,[])) <= {0,1}
    return U

def check_inverse(U,c):
    n = len(U)
    b = [0]*(n-1)+[1]
    col = solve(U,b)
    assert col[:len(c)] == [-x for x in c]
    S = [[1]*(n+1)] + [[1]+[1-2*z for z in row] for row in U]
    assert abs(determinant(S)) == (1<<n)*abs(determinant(U))
    y = solve(S,[0]+b)
    assert all(2*x == -z for x,z in zip(y[1:],col))
    i = max(range(len(c)),key=lambda j:abs(c[j]))+1
    e = [int(j==i) for j in range(n+1)]
    r = solve([list(row) for row in zip(*S)],e)
    p = [1 if z >= 0 else -1 for z in r]
    w = solve(S,p)
    assert w[i] == sum(map(abs,r)) >= Fraction(max(map(abs,c)),2)

def audit(B,extended):
    z = cofactors(B)
    g = gcd(*z)
    if not g:
        return None
    c = [x//g for x in z]
    assert all(dot(row,c)==0 for row in B)
    m = max(map(abs,c))
    # All small targets. For large examples include both endpoints.
    targets = range(-m,m+1) if m <= 8 else sorted({-m,-m+1,-1,0,1,m//2,m-1,m})
    for T in targets:
        U = construct(B,c,T)
        if T == 1:
            check_inverse(U,c)
        assert abs(determinant(U)) == abs(g*T)
        if extended:
            deleted = [determinant([row[:j]+row[j+1:] for row in U[:-1]])
                       for j in range(len(c))]
            assert list(map(abs,deleted)) == list(map(abs,z))
    return m,g,len(targets)

def main():
    rng = Random(20261214)
    count = nontrivial = targets = 0
    maxima = {}
    def record(B,extended=False):
        nonlocal count,nontrivial,targets
        result = audit(B,extended)
        if result is None:
            return False
        m,g,t = result
        count += 1
        nontrivial += g>1
        targets += t
        maxima[len(B)] = max(maxima.get(len(B),0),m)
        return True
    for h in (1,2):
        for v in product((0,1), repeat=h*(h+1)):
            record([list(v[i:i+h+1]) for i in range(0,len(v),h+1)],True)
    # The complement of the identity has determinant ±(h−1).
    for h in (3,4,7):
        assert record([[int(i!=j) for j in range(h)]+[0] for i in range(h)],True)
    for h in (3,5,8,12,20,32):
        for _ in range(3):
            while not record([[rng.randrange(2) for _ in range(h+1)]
                              for _ in range(h)],True):
                pass
    print(f'{count} full-rank binary inputs, {nontrivial} with nonunit gcd')
    print(f'{targets} signed target checks, including singular outputs')
    print(f'Largest kernel coordinate by row count: {maxima}')
    print('All determinant, cofactor, inverse column and row label checks passed.')

if __name__ == '__main__':
    main()

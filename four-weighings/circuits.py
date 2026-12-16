"""Independent circuit check. Choose five distinct unoriented nonzero directions."""
from collections import Counter
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
import sys


def vec(n):
    return tuple(int(c)-1 for c in ternary(n)[::-1])


def ternary(n):
    return ''.join(str((n//(3**i))%3) for i in (3,2,1,0))


V = [vec(i) for i in range(81)]
P = [(p,(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))
     for p in permutations(range(4))]


def det(A):
    return sum(s*A[0][a]*A[1][b]*A[2][c]*A[3][d] for (a,b,c,d),s in P)


def main():
    minors = {p:det([V[i] for i in p]) for p in combinations(range(40),4)}
    hist = Counter()
    best = 0
    unit = 0
    example = None
    for I in combinations(range(40),5):
        D = [(-1)**k*minors[I[:k]+I[k+1:]] for k in range(5)]
        if 0 in D:
            continue
        g = gcd(*D)
        w = tuple(sorted(abs(d)//g for d in D))
        z = sum(w)
        best = max(best,z)
        hist[w] += 1
        if w[0]==1 and z>unit:
            unit = z
            example = tuple((i if d>0 else 80-i,abs(d)//g) for i,d in zip(I,D))
    print('largest full-support circuit length',best)
    print('unoriented supports counted by coefficient profile',
          sorted((w,k) for w,k in hist.items() if sum(w)==best))
    print('longest unit circuit',unit,'example (index, count)',example)
    assert best==30 and unit<30
    rows = Path(sys.argv[1]).read_text().splitlines()
    for row in rows:
        if not row.startswith('representative 30 '):continue
        C = Counter(map(int,row.split()[2:]))
        h = list(C)
        assert len(h)==5 and sum(C.values())==30
        D = [(-1)**i*det([V[j] for j in h if j!=k]) for i,k in enumerate(h)]
        assert gcd(*D)==1 and all(abs(d)==C[i] for i,d in zip(h,D))
        assert all(sum(V[i][j]*C[i] for i in h)==0 for j in range(4))
        print('indices',h,'counts',list(C.values()),'signed minors',D)
        for col in zip(*(V[i] for i in h)):
            print(' '.join(f'{a:2d}' for a in col))


if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    main()

"""Binary D with det D = m and D^(-1)1 >= 0 of exact denominator m.
Python 3.10+. No third-party imports. Use no arguments to run the tests.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

import argparse
from functools import lru_cache
from json import dumps
from math import gcd, isqrt, lcm

from check_weights import solve, bezout, determinant, dot
from construct import seed


def mass(w):
    return sum(-v for v in w if v < 0)


class Rows:
    """Each new homogeneous row defines one coordinate as a negative sum."""

    def __init__(self, B, c):
        self.A = [row[:] for row in B]
        self.w = c[:]

    def add(self, indices):
        n = len(self.w)
        assert len(set(indices)) == len(indices)
        row = [0]*n+[1]
        for i in indices:
            assert 0 <= i < n
            row[i] = 1
        self.A.append(row)
        self.w.append(-sum(self.w[i] for i in indices))
        return n

    def finish(self, unit):
        n = len(self.w)
        for row in self.A:
            row.extend([0]*(n-len(row)))
        assert self.w[unit] == -1
        return self.A, self.w, unit


def ladder(m):
    """Small elementary construction for every m, also used to cap depth."""
    assert m >= 1
    rows = Rows([], [1])
    k = (m+1).bit_length()-1
    r = m+1-(1 << k)
    powers = []
    for i in range(k):
        neg = rows.add([0]+powers)
        if i == 0:
            unit = neg
        powers.append(rows.add([neg]))
    if r:
        rows.add([v for j, v in enumerate(powers) if (r >> j) & 1])
    return rows.finish(unit)


@lru_cache(maxsize=30)
def cached_seed(q):
    return seed(q)


def select_seed(m):
    # Search explicit dimensions. Once the elementary monotone bound H(h)
    # exceeds m, test at most one more prime as a possible optimization.
    best = None
    for q in range(3, m.bit_length()+12, 2):
        if any(q % i == 0 for i in range(3, isqrt(q)+1, 2)):
            continue
        h = 2*(q+1)
        B, c = cached_seed(q)
        if 5*mass(c)+1 <= m:
            best = q
        if 25*(h+1)**(h+3) > ((m-1) << h)**2:
            if best is not None:
                break
            if (h//2-1)**(h//2) > m:
                break
    return best


def lift(q, r, ell, extra=None):
    B, c = cached_seed(q)
    h, S = len(B), mass(c)
    assert sum(c) == 0 and 0 <= r < S and ell >= 0
    rows = Rows(B, c)
    positive = [i for i,v in enumerate(c) if v > 0]
    shifts = [rows.add(positive) for _ in range(3)]
    assert all(rows.w[i] == -S for i in shifts)
    # Solve once. Multiply the exact expansion by t, then round.
    b = bezout(c)
    u = solve([list(row) for row in zip(*(B+[c]))], b)
    def encode(t):
        coeff = [round(t*x) for x in u[:-1]]
        a = [dot(row, coeff)-t*x for x,row in zip(b,zip(*B))]
        assert dot(a, c) == -t and 2*max(map(abs,a)) <= 3*h+2
        digits = []
        while any(a) or not digits:
            digits.append([i for i,v in enumerate(a) if v%2])
            a = [-(v//2) for v in a]
        pair = []
        for digit in reversed(digits):
            terms = pair + digit + (shifts if pair else shifts[:1])
            pair = [rows.add(terms), rows.add(terms)]
            assert 0 <= rows.w[pair[0]] <= 2*S
        assert rows.w[pair[0]] == S+t
        return pair[0]

    rows.add([encode(r)])
    unit = rows.add([encode(1), shifts[0]])
    A, w, unit = rows.finish(unit)
    assert mass(w) == 5*S+r+1
    if ell:
        C, y, j = extra if extra is not None else ladder(ell)
        assert mass(y) == ell and y[j] == -1
        n = len(w)
        A = [row+[0]*len(y) for row in A] + [[0]*n+row for row in C]
        A.append([int(i in positive) for i in range(n)]
                 + [int(i == j) for i in range(len(y))])
        w = w + [v*S for v in y]
    assert mass(w) == (5+ell)*S+r+1
    return A, w, unit


def kernel(m, depth=2):
    """Return a binary one-dimensional kernel with negative mass m."""
    if not isinstance(m, int) or m < 1:
        raise ValueError("expected a positive integer")
    if not depth or m < 21:
        return ladder(m)
    q = select_seed(m)
    if q is None:
        return ladder(m)
    ell, r = divmod(m-1, mass(cached_seed(q)[1]))
    ell -= 5
    answer = lift(q, r, ell, kernel(ell, depth-1) if ell else None)
    if len(answer[1]) > 1+2*((m+1).bit_length()-1)+int((m+1)&m != 0):
        return ladder(m)
    return answer


def matrix(m, data=None):
    A, w, j = data if data is not None else kernel(m)
    assert len(A)+1 == len(w) and w[j] == -1 and gcd(*w) == 1 and mass(w) == m
    assert all(len(row) == len(w) and set(row) <= {0,1} and dot(row,w) == 0
               for row in A)
    assert abs(determinant([row[:j]+row[j+1:] for row in A])) == 1
    D = [[1-x if a<0 else x for x,a in zip(row,w)] for row in A]
    D.append([int(a<0) for a in w])
    det = determinant(D)
    if det < 0:
        D[0], D[1] = D[1], D[0]
    if abs(det) != m:
        raise ArithmeticError("determinant failed")
    v = list(map(abs, w))
    assert all(dot(row,v) == m for row in D)
    return dict(target=m, order=len(v), matrix=D, numerator=v, unit_index=j)


def check():
    if not __debug__:
        raise RuntimeError("run without -O")
    count = 0
    for q in (3,5,7,11,13):
        S = mass(cached_seed(q)[1])
        for ell in (0,1,2,4,41,127):
            for r in sorted({0,1,S//2,S-1}):
                matrix(1+(5+ell)*S+r, lift(q, r, ell))
                count += 1
    print(count, "direct prime lifts, including both endpoints of each residue interval")
    count = 0
    for q in (3,5,7):
        data = lift(q,1,6)
        ell = mass(data[1])
        for p in (3,5,7,11,13):
            matrix(2+(5+ell)*mass(cached_seed(p)[1]),lift(p,1,ell,data))
            count += 1
    print(count, "coupled prime lifts")
    for m in range(1,257):
        out = matrix(m)
        a = solve(out["matrix"], [1]*out["order"])
        assert all(z >= 0 for z in a) and lcm(*(z.denominator for z in a)) == m
        assert [z*m for z in a] == out["numerator"]
    print("Targets 1 through 256 passed independent rational inversion and denominator tests")
    for m in (1009, 10**6+3, 2**61-1, 123456789012345678901234567890, 10**60+7):
        out = matrix(m)
        assert determinant(out["matrix"]) == m
        print("Prescribed determinant and denominator",m,"order",out["order"])


if __name__ == "__main__":
    ps = argparse.ArgumentParser(description=__doc__)
    ps.add_argument("target", type=int, nargs="?")
    arg = ps.parse_args()
    if arg.target is None:
        check()
    else:
        print(dumps(matrix(arg.target), separators=(",",":")))

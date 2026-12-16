"""Independent checks for the finite-product witnesses, arities 1 to 9.

The arity-nine gate uses the weights and quota 230 from the example
following Table 6 in Kurz, https://arxiv.org/pdf/1103.1445v2#page=6.
The arity-eight tuple was obtained using a degree-42 matrix in an earlier
paper on positive denominators. Only these explicit identities are used.
Bit zero (least significant) is the first coordinate. The last coordinate
represents the threshold after normalizing it to -1 by a row switch.
"""
cases=[
([1,0],[1,3],[1,1]),
([1,1,1],[6,5,3],[0,1,1]),
([2,1,1,1],[14,9,5,3],[1,1,1,1]),
([3,1,1,1,1],[30,17,9,5,3],[2,1,1,1,1]),
([5,1,1,2,2,2],[60,58,33,17,9,7],[2,2,1,1,1,3]),
([9,2,2,3,4,5,8],[112,92,90,102,65,41,23],[1,2,2,3,1,5,4]),
([18,3,4,5,6,7,8,16],[184,212,226,158,129,45,51,75],[2,8,4,3,1,7,5,6]),
([42,38,3,8,18,27,13,22,10],[252,210,458,58,358,406,161,345,15],[9,2,3,4,12,11,17,16,10]),
([110,52,48,40,36,28,25,19,7,94],[888,714,534,446,897,217,229,333,339,43],[30,16,36,27,28,5,34,13,12,19]),
]


def verify():
    if not __debug__:raise RuntimeError("assertions required")
    from math import isqrt
    assert len(cases)==9
    for n,(z,ms,a) in enumerate(cases,1):
        assert all(type(x)==int for x in z+ms+a)
        if n==9:assert z[-1]==2*230-1-sum(z[:-1])
        assert len(z)==len(ms)==len(a)==n+1
        assert sum(z)%2==1 and min(a)>=0 and sum(a)==2*z[0]
        assert max(map(abs,z))==z[0] and min(ms)>=0 and max(ms)<1<<(n+1)
        rows=[[2*((m>>j)&1)-1 for j in range(n+1)] for m in ms]
        assert len(set(ms))==n+1
        # Odd total implies no tie anywhere, and these signed margins are one.
        for r in rows:
            assert sum(x*y for x,y in zip(r,z,strict=True))==1
        # The nonnegative dual forces the first coefficient >= z[0].
        assert [sum(x*y for x,y in zip(column,a,strict=True))
                for column in zip(*rows,strict=True)]==[2]+[0]*n
        # The lightest tight row may be used as the exceptional input.
        gain=2*z[0]-min(a)
        assert gain>=z[0]+int(n>1)
        floor_H=isqrt((n+1)**(n+1))>>n
        assert floor_H==(1,1,2,3,6,14,32,76,195)[n-1]
        assert gain==(1,2,3,5,9,17,35,82,215)[n-1]
        assert n==1 or (gain<<n)**2>(n+1)**(n+1)
        print(f"s={n}, unit-margin lower bound {z[0]}, integer product multiplier {gain}")


if __name__=="__main__":verify()

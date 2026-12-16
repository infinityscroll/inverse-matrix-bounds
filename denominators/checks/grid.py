"""Binary representation using one independent bit per carry, up to lower order.

All array indices are zero based.  G consists of grid row/column equations
and carry equations.  T denotes transposition.  This module uses no external
packages and requires Python 3.10+ with assertions enabled.
"""
from math import isqrt
from chain import dot, transpose, relation

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


class Grid:
    def __init__(self,k):
        assert k>=1
        v=max(3,1+isqrt(k-1))
        self.v,self.k=v,k
        # Consecutive positions use different rows and columns, also at wraps.
        tags=[(i%v,v+(i+i//v)%v) for i in range(k)]
        assert len(set(tags))==k
        assert all(not set(a)&set(b) for a,b in zip(tags,tags[1:]))
        self.tags=tags
        self.masks=[[i for i,tag in enumerate(tags) if t in tag] for t in range(2*v)]
        self.size=N=k+2*v
        def row(idx):
            assert len(idx)==len(set(idx)) and all(0<=i<N for i in idx)
            b=[0]*N
            for i in idx:
                b[i]=1
            return b
        G=[row([k+t]+mask) for t,mask in enumerate(self.masks)]
        for i,(r,s) in enumerate(tags[:-1]):
            idx=[k+r,k+s,i+1]+[j for j in self.masks[r]+self.masks[s] if j!=i]
            G.append(row(idx))
            assert [z-x-y for x,y,z in zip(G[r],G[s],G[-1],strict=True)]==[
                int(j==i+1)-2*int(j==i) for j in range(N)]
        self.G,self.T=G,transpose(G)
        self.z=[1<<i for i in range(k)]+[-sum(1<<j for j in mask) for mask in self.masks]
        assert all(dot(r,self.z)==0 for r in G)
        # Translations for the adjoint construction in units of S.
        self.shifts=[sum(i+1<k for i in mask) for mask in self.masks]+[1]*(k-1)
        self.loads=[dot(t,self.shifts) for t in self.T]
        assert max(self.loads)<=4*v+1

    def encode(self,q):
        """A constant offset on a balanced kernel eliminates any sign bit."""
        base=-min(q)
        assert max(q)+base<(1<<self.k)
        return [[((b+base)>>i)&1 for b in q] for i in range(self.k)]+[
            [0]*len(q) for _ in self.masks]

    def dual(self,d):
        """Given digit evaluations d, return b and y with d+G^T y=b e0."""
        k,v=self.k,self.v
        assert len(d)==self.size and not any(d[k:])
        b=dot(self.z,d)
        carry=[0]*(k-1)
        p=0
        for i in reversed(range(1,k)):
            p=carry[i-1]=2*p-d[i]
        y=[-sum(carry[i] for i in mask if i<k-1) for mask in self.masks]+carry
        assert all(dot(t,y)+a==(b if i==0 else 0)
                   for i,(t,a) in enumerate(zip(self.T,d,strict=True)))
        S=max(abs(b),*map(abs,d))
        assert all(abs(x)<=p*S for x,p in zip(y,self.shifts,strict=True))
        return b,y


def test():
    from random import Random
    rng=Random(9162)
    samples=0
    for k in list(range(1,49))+[64,65,100,121,128,230,1024]:
        g=Grid(k)
        if k<=128:
            a=relation([r[1:]+r[:1] for r in g.G])
            assert abs(a[-1])==1 and a[:-1]==[t*a[-1] for t in g.z[1:]]
        for _ in range(3):
            d=[rng.randint(-10**8,10**8) for _ in range(k)]+[0]*(2*g.v)
            b,y=g.dual(d)
            ref=sum(x<<j for j,x in enumerate(d))
            assert b==ref
            samples+=1
    print("Grid relations and adjoints checked on",samples,"samples through 1024 bits.")


if __name__=="__main__":
    test()

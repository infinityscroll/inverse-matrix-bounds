"""Exact binary denominators using a unimodular seed and shared powers.
See README.md for the command line and certificate format.
"""
from math import isqrt
from random import Random
from chain import dot, transpose, relation, golay, sign_poly, det
from grid import Grid
from path import Path, expand
from denominator import Rows, mass, ladder, matrix, kernel


def signum(x):
    return (x>0)-(x<0)


def maxq(h):
    # K > 1/2 + sqrt(h ln(4(h+1))/2).
    return 2+isqrt(h*(4*(h+1)).bit_length()//2)


def unit_ladder(b):
    # Append a binary selector with dot product one to a one-dimensional kernel.
    A,c,i=ladder(b)
    return A+[[int(j==i) for j in range(len(c))]],len(A)


def unit_open(a,e=2,ix=2):
    p=Path(sign_poly(*golay(a),e))
    P=expand(p,1)
    assert P.eliminate()==p.reduced(1)
    return P.mat,ix


class Family:
    def __init__(self,X,ix):
        # Det X=+-1, deleted row q, new all-ones row for balance.
        n=len(X)
        V=relation([r+[-int(j==ix)] for j,r in enumerate(X)])
        assert abs(V[-1])==1
        c=[i*V[-1] for i in V[:-1]]
        c.append(-sum(c))
        self.X,self.ix=X,ix
        S=mass(c)
        self.c,self.S=c,S
        self.B=B=[u+[0] for j,u in enumerate(X) if j!=ix]+[[1]*(n+1)]
        self.q=q=X[ix]+[0]
        assert dot(c,q)==1 and sum(c)==0 and all(dot(c,row)==0 for row in B)
        # 2S q = sgn(c) + B^T u. Evaluate the rational projection exactly.
        u0=-signum(c[-1])
        rhs=[2*S*q[j]-signum(c[j])-u0 for j in range(n)]
        sol=relation([row+[-z] for row,z in zip(transpose(X),rhs,strict=True)])
        assert abs(sol[-1])==1 and sol[ix]==0
        self.u=u=[t*sol[-1] for j,t in enumerate(sol[:-1]) if j!=ix]+[u0]
        self.T=transpose(B)
        assert all(dot(row,u)==2*S*y-signum(x) for row,y,x in zip(self.T,q,c,strict=True))
        self.K=maxq(n)
        self.k=(2*self.K).bit_length()
        self.g=Grid(self.k)
        self.levels=max(self.g.loads).bit_length()
        self.base=2**self.levels+self.g.loads[0]

    def rounded(self,r,force_random=False):
        assert abs(r)<=self.S
        div=2*self.S
        rng=Random(314159+r)
        for attempt in range(80):
            v=[]
            for u in self.u:
                t,f=divmod(u*r,div)
                more=f>div//2 if not attempt and not force_random else rng.randrange(div)<f
                v.append(t+more)
            q=[z*r-dot(row,v) for z,row in zip(self.q,self.T,strict=True)]
            assert dot(q,self.c)==r
            if max(map(abs,q))<=self.K:
                return q
        raise RuntimeError("rounding budget exhausted")

    def lift(self,r,ell,force_random=False):
        assert 0<=r<self.S and ell>=0
        g,c,S=self.g,self.c,self.S
        rows=Rows(self.B,c)
        pos=[i for i,t in enumerate(c) if t>0]
        negpowers=[]
        for j in range(self.levels):
            w=rows.add(pos)
            assert rows.w[w]==-(S<<j)
            negpowers.append(w)
            if j+1<self.levels:
                pos=pos+[rows.add([w])]
        unit=rows.add([i for i,v in enumerate(self.q) if v])
        assert rows.w[unit]==-1
        bits=g.encode(self.rounded(r,force_random))
        t,y=g.dual([dot(row,c) for row in bits])
        assert t==r
        n=len(rows.w)
        Y=[x+p*S for x,p in zip(y,g.shifts,strict=True)]
        assert all(t>=0 for t in Y)
        rows.w.extend(Y)
        for j in range(1,g.size):
            row=bits[j][:]+[0]*(n-len(c))+g.T[j]
            for i,b in enumerate(negpowers):
                row[b]=(g.loads[j]>>i)&1
            assert dot(row,rows.w)==0
            rows.A.append(row)
        indices=[i for i,b in enumerate(bits[0]) if b]+[n+i for i,b in enumerate(g.T[0]) if b]
        last=rows.add(indices)
        assert rows.w[last]==-r-S*g.loads[0]
        A,w,u=rows.finish(unit)
        assert mass(w)==self.base*S+r+1
        if ell:
            C,v,j=kernel(ell)
            assert mass(v)==ell and v[j]==-1
            b=len(w)
            A=[row+[0]*len(v) for row in A]+[[0]*b+row for row in C]
            A.append([int(z>0) for z in c]+[0]*(b-len(c))+[int(i==j) for i in range(len(v))])
            w.extend([S*z for z in v])
        assert mass(w)==(self.base+ell)*S+r+1
        return A,w,u

    def realize(self,target,force_random=False):
        ell,r=divmod(target-1,self.S)
        if ell<self.base:
            raise ValueError("Choose a target >= "+str(self.base*self.S+1))
        return matrix(target,self.lift(r,ell-self.base,force_random))


def run():
    count=0
    for i in (1,2,5,7,17,61,235,12123,2**120-1):
        fam=Family(*unit_ladder(i))
        for ell in (0,1,4,63,1234567):
            for r in sorted(t for t in {0,1,fam.S//2,fam.S-1} if t<fam.S):
                t=1+(fam.base+ell)*fam.S+r
                F=fam.realize(t,force_random=bool(count%2))
                assert F["target"]==t and F["numerator"][F["unit_index"]]==1
                count+=1
    print("exact checks from elementary unit seeds",count,flush=True)
    for a in (1,2,4):
        f=Family(*unit_open(a))
        print("open length",a,"size",len(f.X),"mass",f.S,"cost",f.base,flush=True)
        for ell,r in ((0,0),(0,f.S-1),(12345,f.S//7)):
            t=1+(f.base+ell)*f.S+r
            F=f.realize(t,force_random=bool(ell))
            print("order",F["order"],"bits",t.bit_length(),"passed",flush=True)


if __name__=="__main__":
    import argparse,json
    p=argparse.ArgumentParser()
    p.add_argument("length",type=int,nargs="?")
    p.add_argument("target",type=int,nargs="?")
    p.add_argument("--describe",action="store_true")
    args=p.parse_args()
    if args.length is None:
        run()
    else:
        F=Family(*unit_open(args.length))
        if args.describe:
            print("Seed order",len(F.X),"mass",F.S,"minimum",1+F.base*F.S)
        elif args.target is not None:
            print(json.dumps(F.realize(args.target)))
        else:
            p.error("Supply a target, or use --describe.")

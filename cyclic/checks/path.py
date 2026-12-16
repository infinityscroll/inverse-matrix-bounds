"""Conjugation check using only Python integer arithmetic. Zero-based indices."""
import argparse
from chain import (add, block, diag, dot, eye, golay, matmul, poly_check, scale,
                   sign_poly, skew, transpose, walsh, det)

if not __debug__:
    raise RuntimeError("Enable assertions.")


def zeros(m,n):
    return [[0]*n for _ in range(m)]


def mk(n,fn):
    return [[fn(i,j) for j in range(n)] for i in range(n)]


def kron(A,B):
    return [[a*b for a in r for b in s] for r in A for s in B]


def product(A,B):
    # Take advantage of zero entries on the left.
    C=zeros(len(A),len(B[0]))
    for row,out in zip(A,C,strict=True):
        for t,v in zip(row,B,strict=True):
            if t:
                for j,b in enumerate(v):
                    out[j]+=t*b
    return C


def mv(A,v):
    return [dot(u,v) for u in A]


def outer(x,y):
    return [[u*v for v in y] for u in x]


class Path:
    def __init__(self,F):
        poly_check(F)
        a,e=len(F),len(F[0])
        self.a,self.e=a,e
        m,d=a+1,4*e
        w=m*d
        N,L=2*m,2*w
        h=2*L
        D=d*a
        self.h,self.d,self.D,self.L=h,d,D,L
        X=[zeros(d,d)]+[kron(walsh(4),f) for f in F]
        A=mk(w,lambda i,j:X[(j//d-i//d)%m][i%d][j%d])
        assert matmul(transpose(A),A)==scale(D,eye(w))
        I=eye(w)
        Z=zeros(w,w)
        u=[(-1)**i for i in range(w)]
        Q0=skew(d)[0]
        Q=kron(eye(m),[[v*u[j] for j,v in enumerate(row)] for row in Q0])
        W=kron(eye(m),[u[:d] for _ in range(d)])
        P=mk(w,lambda i,j:int(j==(i+d)%w))
        WP=product(W,P)
        assert product(Q,Q)==I
        assert product(Q,W)==scale(-1,W) and product(W,Q)==W
        T=diag(A,A)
        V=block(Z,transpose(A),product(P,transpose(A)),Z)
        B=block(Q,W,WP,Q)
        S=block(Z,I,P,Z)
        E0=add(B,product(V,T),-1)
        left=block(Q,W,Z,I)
        right=block(I,Z,WP,Q)
        assert product(left,left)==product(right,right)==eye(L)
        assert product(product(left,E0),right)==add(eye(L),scale(D,S),-1)
        # A and C use different cycle lengths. C is indexed by even,
        # then odd times. order[] reads the cycles in open-path order.
        def idx(t,r):
            return (t%2)*w+(t//2)*d+r
        order=[idx(t,2*r+c) for c in range(2) for r in range(d//2) for t in range(N)]
        assert sorted(order)==list(range(L))
        J=zeros(L,L)
        for i,j in zip(order,order[1:]):
            J[i][j]=1
        C=zeros(L,L)
        for j,f in enumerate(F,1):
            r=kron(f,walsh(2))
            Cf=diag(r,r)
            for t in range(N):
                for i in range(d):
                    for k in range(d):
                        C[idx(t,i)][idx((t+j)%N,k)]=Cf[i][k]
        Ct=transpose(C)
        assert product(Ct,C)==scale(D//2,eye(L))
        assert product(C,S)==product(S,C)
        x,y=[1]*L,u+u
        tx,ty=mv(Ct,x),mv(Ct,y)
        assert all(tx[k]==0 for k in order[L//2:])
        assert all(ty[k]==0 for k in order[:L//2])
        E=add(add(eye(L),scale(D,S),-1),scale(2,product(product(C,add(S,J,-1)),Ct)))
        assert product(E,C)==product(C,add(eye(L),scale(D,J),-1))
        assert mv(left,x)==[-1]*w+[1]*w and mv(transpose(right),y)==y
        g=mv(left,x)
        self.g,self.q=g+[-t for t in g],y+[-t for t in y]
        H=block(add(add(eye(L),T),add(V,B)),add(add(eye(L),T,-1),add(V,B,-1)),
                add(add(eye(L),T),add(V,B),-1),add(add(eye(L),T,-1),add(V,B,-1),-1))
        assert all(abs(x)==1 for row in H for x in row)
        self.H=H
        self.terms=[]
        for cycle in range(d):
            a1=mv(left,Ct[order[(cycle+1)*N-1]])
            b1=Ct[order[cycle*N]][:]
            if cycle+1<d:
                b1=[i-j for i,j in zip(b1,Ct[order[(cycle+1)*N]],strict=True)]
            b1=mv(transpose(right),b1)
            self.terms.append((a1+[-i for i in a1],b1+[-i for i in b1]))
        EE=add(product(product(left,E),right),E0,-1)
        ref=scale(0,eye(L))
        for s,t in self.terms:
            ref=add(ref,outer(s[:L],t[:L]))
        assert scale(2,ref)==EE
        self.E,self.x,self.y=E,x,y
        self.T,self.V=T,V
        self.left,self.right,self.C,self.order=left,right,C,order

    def factors(self,sign):
        h=self.h
        g,q=self.g,self.q
        # Multiply row i by sign*g[i] and column j by q[j].
        base=mk(h,lambda i,j:(1+sign*g[i]*q[j]*self.H[i][j])//2)
        terms=[([sign*x*y for x,y in zip(a,g,strict=True)],
                [x*y for x,y in zip(b,q,strict=True)]) for a,b in self.terms]
        return base,terms

    def reduced(self,sign):
        A,terms=self.factors(sign)
        for s,t in terms:
            A=add(A,outer(s,t))
        return A

    def solve(self,sign,rhs):
        # Invert by the path, independently of the low-rank expansion.
        L,D=self.L,self.D
        C,Ct=self.C,transpose(self.C)
        def kinv(z):
            q=mv(Ct,z)
            r=[0]*L
            last=0
            for i in reversed(self.order):
                last=r[i]=q[i]+D*last
            w=mv(C,r)
            assert all(v%(D//2)==0 for v in w)
            return [v//(D//2) for v in w]
        z=[sign*t*v for t,v in zip(self.g,rhs,strict=True)]
        p=[i+j for i,j in zip(z[:L],z[L:],strict=True)]
        q=[i-j for i,j in zip(z[:L],z[L:],strict=True)]
        forcing=mv(self.left,[u-v for u,v in zip(q,mv(self.V,p),strict=True)])
        k=kinv(forcing)
        c=sign*dot(self.y,k)
        bottom=mv(self.right,[u-c*v for u,v in zip(k,kinv(self.x),strict=True)])
        top=[i-j for i,j in zip(p,mv(self.T,bottom),strict=True)]
        z=[i+j for i,j in zip(top,bottom,strict=True)]+[i-j for i,j in zip(top,bottom,strict=True)]
        assert all(v%2==0 for v in z)
        return [v*t//2 for v,t in zip(z,self.q,strict=True)]

class Expansion:
    """Acyclic binary equations. Variables are appended in evaluation order."""
    def __init__(self,A):
        self.h=len(A)
        self.mat=[row[:] for row in A]
        self.ops=[]

    def append(self,indices):
        j=len(self.mat)
        assert len(indices)==len(set(indices)) and all(0<=i<j for i in indices)
        for row in self.mat:
            row.append(0)
        r=[0]*j+[1]
        for i in indices:
            r[i]=1
        self.mat.append(r)
        self.ops.append(indices)
        return j

    def term(self,a,b):
        # Evaluate b^T x in base -2 from high digit to low digit.
        digits=[]
        v=list(b)
        while any(v):
            digits.append([j for j,t in enumerate(v) if t%2])
            v=[-(t//2) for t in v]
        prev=[]
        for inds in reversed(digits):
            prev=[self.append(prev+inds) for _ in range(2)]
        # Each of the last two variables represents -b^T x.
        for coeff,more in self.digits([-k for k in a]):
            for j in coeff:
                self.mat[j][prev[0]]=1
            if more:
                prev=[self.append(prev) for _ in range(2)]

    def digits(self,a):
        v=list(a)
        while any(v):
            inds=[j for j,t in enumerate(v) if t%2]
            v=[-(t//2) for t in v]
            yield inds,any(v)

    def lift(self,x):
        ext=x[:]
        for indices in self.ops:
            ext.append(-sum(ext[j] for j in indices))
        return ext

    def eliminate(self):
        # Full integer Schur complement reconstruction.
        A=[row[:] for row in self.mat]
        while len(A)>self.h:
            piv=A.pop()
            assert piv.pop()==1
            for row in A:
                scale_factor=row.pop()
                if scale_factor:
                    for j,t in enumerate(piv):
                        row[j]-=scale_factor*t
        return A


def expand(p,sign):
    base,terms=p.factors(sign)
    B=Expansion(base)
    for s,t in terms:
        B.term(s,t)
    return B


def check(a,e,full,write=False):
    p=Path(sign_poly(*golay(a),e))
    for s in [1,-1]:
        A=p.reduced(s)
        # Choose a unit right hand side with nonzero projection at the
        # last step of the open path. The theorem averages over the signs.
        last=transpose(p.C)[p.order[-1]]
        t=mv(transpose(p.left),last)
        z=mv(transpose(p.V),t)
        w=[j-i for i,j in zip(z,t,strict=True)]+[-i-j for i,j in zip(z,t,strict=True)]
        ix=max(range(p.h),key=lambda j:abs(w[j]))
        rhs=[int(j==ix) for j in range(p.h)]
        v=p.solve(s,rhs)
        assert mv(A,v)==rhs
        top=max(range(len(v)),key=lambda i:abs(v[i]))
        assert abs(v[top])*4*p.d*p.d*p.h>=p.D**(p.L-1)
        assert abs(det(A))==1
        B=expand(p,s)
        n=len(B.mat)
        assert all(len(row)==n and set(row)<={0,1} for row in B.mat)
        assert B.eliminate()==A
        assert mv(B.mat,B.lift(v))==rhs+[0]*(n-p.h)
        if full:
            assert abs(det(B.mat))==1
        print('open',a,e,s,p.h,n,'unit','cofactor bits',abs(v[top]).bit_length(),
              'direct' if full else 'eliminated',flush=True)
        if a==4 and e==2 and s==-1:
            from pathlib import Path as File
            loc=File(__file__).resolve().parent.parent/'examples'
            payload={'open.txt':'\n'.join(' '.join(map(str,r)) for r in B.mat)+'\n',
                     'open-entry.txt':f'{n} {top+1} {ix+1} {v[top]}\n'}
            for nm,t in payload.items():
                if write:
                    (loc/nm).write_bytes(t.encode())
                assert (loc/nm).read_bytes()==t.encode()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    print('open length width sign h final-order check cofactor-bits method')
    for a,e in [(1,2),(2,2),(4,2),(1,4),(8,2),(10,2)]:
        check(a,e,a<=2 and e==2,args.write)


if __name__=='__main__':
    main()

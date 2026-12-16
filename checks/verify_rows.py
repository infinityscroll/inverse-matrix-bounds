"""Direct checks for the dense dual in the threshold section.
Run with assertions from this directory. Only Python's standard library is used.
"""
from pathlib import Path
from random import Random
from fractions import Fraction as F
from math import log2
from itertools import product
import sys

from verify_shear import (vec,addv,mulv,eye,add,block,transpose,scale,diag,skew,
                    golay,sign_poly,dot,matmul,cyc,repeat,nz)
from chain import relation


def solve(M,v):
    """Fraction-free integer check of M x = v and det M."""
    c=relation([row+[-t] for row,t in zip(M,v,strict=True)])
    assert vec(M,c[:-1])==mulv(c[-1],v)
    return c[-1],[F(t,c[-1]) for t in c[:-1]]


def list_and_row(d,b):
    assert b%3==1 and d%6==4
    N=2*b*d
    gamma=[1]+([-1,-1,0,1,1,0]*(N//6+1))[:N-1]
    a=[1]*N
    a[1]=-1
    assert gamma[-1]==-1 and dot(gamma,a)==2
    for _ in range(1,N):
        a=a[1:]+[-a[0]]
        assert dot(gamma,a)==0
    m=(d-4)//6
    words=['YXZXYZ'*m+'YXZX','XZXZYY'*m+'YXZY','ZYXZXY'*m+'ZYXZ']
    idx=[None]*(b*d)
    for t in range(b):
        candidates={letter:[j for j in range(t,b*d,b) if 'XYZ'[j%3]==letter] for letter in 'XYZ'}
        for j,letter in enumerate(words[t%3]):
            logical=candidates[letter].pop(0)
            idx[logical]=t*d+j
    assert sorted(idx)==list(range(b*d)) and idx[0]==1
    return idx,gamma


def switches(A,s):
    return [[x*z for x,z in zip(row,s,strict=True)] for row in A]


def collision(axes,A,d,I,seed):
    w=len(A)
    first,last=d*I[0],d*(I[-1]+1)
    rng=Random(seed)
    prior={}
    best=None
    value=0
    for q in range(min(15000,1<<len(axes))):
        mask=q if len(axes)<14 else rng.getrandbits(len(axes))
        u=[A[j][last:] for p,j in enumerate(axes) if mask>>p&1]
        key=tuple(map(sum,zip(*u))) if u else (0,)*(w-last)
        if key not in prior:
            prior[key]=mask
            continue
        r=[0]*w
        for p,j in enumerate(axes):
            r[j]=((mask>>p)&1)-((prior[key]>>p)&1)
        ar=vec(transpose(A),r)
        assert not any(ar[last:])
        score=sum(map(abs,ar[first:last]))
        if score>value:
            value=score
            best=r
        if q>3000 and value:break
    return best


def find(A,d,groups,ss):
    w=len(A)
    k=len(groups)
    free=[j for j in range(w) if not any(s[w+j] for s in ss)]
    for trial in range(40):
        Random(trial+15).shuffle(free)
        rows=[]
        for i in range(k-1):
            axes=free[i*len(free)//(k-1):(i+1)*len(free)//(k-1)]
            r=collision(axes,A,d,groups[i],trial)
            if r is None:break
            rows.append(r)
        if len(rows)==k-1:return rows
    raise ValueError("no finite collision witnesses")


def choose_even(A,d,groups,ss):
    w=len(A)
    free=[j for j in range(w) if not any(s[j] for s in ss)]
    k=len(groups)
    c=[1]*w
    rng=Random(7231)
    for i in [0,k-1]:
        J=[t*d+j for t in groups[i] for j in range(d)]
        best=-1
        for _ in range(130):
            z=[rng.choice([-1,1]) for j in J]
            v=[0]*w
            for j,x in zip(J,z,strict=True):
                v[j]=x*(ss[0][j] if i==0 else (-1)**j)
            Ax=vec(A,v)
            score=sum(map(abs,Ax)) if i==0 else sum(abs(Ax[j]) for j in free)
            if score>best:
                best=score
                for j,x in zip(J,z,strict=True):c[j]=x
    return switches(A,c)


def build_row(C,sizes,save=False):
    d=len(C[0])
    k=len(sizes)
    m=len(C)+1
    assert sum(sizes)==m and k>=2
    w=m*d
    D=w-d
    h=4*w
    n=h+k
    groups=[list(range(sum(sizes[:i]),sum(sizes[:i+1]))) for i in range(k)]
    A=cyc(C)
    assert matmul(transpose(A),A)==scale(D,eye(w))
    Q,Qi,W,_=[repeat(B,m) for B in skew(d)]
    P=[[0]*w for _ in range(w)]
    ss=[]
    gcols=[]
    Zs=[]
    vs=[]
    for i,I in enumerate(groups):
        if not i:
            idx,gamma=list_and_row(d,sizes[i])
        else:
            idx=[t*d+j for j in list(range(1,d))+[0] for t in I]
            gamma=[1]+[0]*(2*len(idx)-2)+[1]
        y=[0]*w
        for a in idx:y[a]=(-1)**a
        o=y[:]
        if not i:o[idx[0]]*=-1
        for j,a in enumerate(idx):
            b=idx[(j+1)%len(idx)]
            P[a][b]=y[a]*y[b]*(-1 if j==len(idx)-1 else 1)
        theta=vec(Q,addv(y,vec(W,o),-1))
        v=theta+o
        gcols.append(v+mulv(-1,v))
        fullidx=[a for j in idx for a in (j,j+w)]
        length=len(fullidx)
        Z=1+D**length
        Zs.append(Z)
        vx=[0]*(2*w)
        read=[0]*(2*w)
        for j,a in enumerate(fullidx):
            val=(2*D**(length-j)-D**length-1)//(D-1)
            if i==0:val-=2*D**((1-j)%length)*(1 if j<=1 else -1)
            vx[a]=val*y[a%w]
            read[a]=y[a%w]*gamma[j]
        ve=vx[:w]
        xo=vx[w:]
        assert addv(ve,xo,-D)==mulv(Z,y)
        assert addv(xo,vec(P,ve),-D)==mulv(Z,o)
        vo=vec(Q,addv(xo,vec(W,vec(P,ve)),-1))
        vs.append((ve,vo))
        se=addv(read[:w],vec(transpose(P),vec(transpose(W),read[w:])))
        so=vec(transpose(Qi),read[w:])
        assert dot(se,ve)+dot(so,vo)==2
        assert set(se+so)<={0,1,-1}
        if i==0:
            assert len(idx)<=4*sum(map(abs,se))<=3*len(idx)
            assert len(idx)<=4*sum(map(abs,so))<=3*len(idx)
        ss.append(se+so)
    rs=find(A,d,groups,ss)
    Ae=choose_even(A,d,groups,ss)
    signs=[1]*w
    for i,r in enumerate(rs):
        ar=vec(transpose(A),r)
        for t in groups[i]:
            for j in range(t*d,t*d+d):
                signs[j]=nz(ar[j])*gcols[i][j]
    Ao=switches(A,signs)
    zero=[[0]*w for _ in range(w)]
    T=diag(Ae,Ao)
    V=block(zero,transpose(Ao),matmul(P,transpose(Ae)),zero)
    B=block(Q,transpose(W),matmul(W,P),Qi)
    Id=eye(2*w)
    top=add(Id,V)
    bot=add(Id,V,-1)
    s=add(T,B)
    t=add(T,B,-1)
    H=block(add(top,s),add(top,s,-1),add(bot,t),add(bot,t,-1))
    assert all(abs(x)==1 for row in H for x in row)
    scaled=[]
    for (ve,vo),g,Z in zip(vs,gcols,Zs,strict=True):
        ye=mulv(-1,vec(Ae,ve))
        yo=mulv(-1,vec(Ao,vo))
        scaled.append(addv(ye+yo,ve+vo)+addv(ye+yo,ve+vo,-1))
        assert vec(H,scaled[-1])==mulv(2*Z,g)
    G=transpose(gcols)
    gall=list(map(sum,G))
    assert all(abs(x)==1 for x in gall)
    assert all(sum(map(abs,r))==1 for r in G)
    L=[]
    for i,s in enumerate(ss):
        r=[0]*w+(rs[i-1] if i else [0]*w)
        L.append(addv(r,s)+addv(r,s,-1))
    assert all(sum(map(abs,z))<=1 for z in transpose(L))
    J=block(H,scale(2,G),L,[[0]*k for _ in range(k)])
    sch=[[dot(row,p) for p in scaled] for row in L]
    assert all(sch[i][j]==(4 if i==j else 0) for i in range(k) for j in range(i,k))
    assert all(sch[i+1][i] for i in range(k-1))
    detH,dual=solve(transpose(H),mulv(2,L[0]))
    assert abs(detH)==prod_power(Zs)*2**h
    xi=[nz(x) for x in dual]
    detJ,pre=solve(J,mulv(2,xi)+[0]*k)
    assert abs(detJ)==4**k*2**h
    p=pre[:h]
    t=pre[h:]
    assert 4*abs(t[0])==sum(map(abs,dual))*Zs[0]
    delta=list(map(sum,transpose(L)))
    fixed=nz(dot(delta,p))
    delta=[b if b else fixed*nz(v) for b,v in zip(delta,p,strict=True)]
    esp=-nz(dot(delta,p)*t[-1])
    newt=[b-esp*dot(delta,p)/2 for b in t]
    core=[[(1+esp*b*e*dd)//2 for e,dd in zip(r,delta,strict=True)] for b,r in zip(gall,H,strict=True)]
    N=block(core,[[abs(x) for x in r] for r in G],[[abs(x) for x in r] for r in L],[[0]*k for _ in range(k)])
    rhs=[esp*b*y for b,y in zip(gall,xi,strict=True)]+[0]*k
    solution=[b*y for b,y in zip(delta,p,strict=True)]+mulv(esp,newt)
    assert vec(N,solution)==rhs and set(sum(N,[]))<={0,1}
    detN,row=solve(transpose(N),[0]*(n-1)+[1])
    assert abs(detN)==4**k and dot(row,rhs)==solution[-1]
    rowsum=sum(map(abs,row))
    assert rowsum>=abs(solution[-1])>0
    phi=.5*n*log2(n)-n
    loss=phi+.5*log2(n)-log2(rowsum)
    print(f'order {n}, d {d}, groups {sizes}, det {detN}, '
          f'initial dual l1 {float(sum(map(abs,dual))):.4f}, '
          f'row sum {rowsum}, loss bits {loss:.3f}',flush=True)
    if save:
        stem=f'dense{n}'
        Path(stem+'.txt').write_text(''.join(' '.join(map(str,r))+'\n' for r in N))
        nums=[int(x*abs(detN)) for x in row]
        assert all(v/F(abs(detN))==x for x,v in zip(row,nums,strict=True))
        Path(stem+'.meta').write_text(f"{n} {detN} {n} {sum(map(abs,nums))} {abs(detN)}\n"+" ".join(map(str,nums))+"\n")
    return N,row


def prod_power(z):
    v=1
    for a in z:v*=a
    return v


if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    for d,a,sizes in [(4,4,[4,1]),(4,8,[7,2]),(4,10,[10,1]),(4,10,[7,3,1]),(16,2,[1,2])]:
        build_row(sign_poly(*golay(a),d),sizes,save=a==10 or d==16)

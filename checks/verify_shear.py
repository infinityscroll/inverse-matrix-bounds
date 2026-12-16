"""Exact checks of the unequal-group shear construction using standard Python.
Run from this folder with python3 -B verify_shear.py.
"""
from pathlib import Path
from random import Random
from math import prod, log2
from itertools import product
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"checks"))
from chain import (eye, add, block, transpose, scale, diag, skew, golay,
                   sign_poly, poly_check, dot, matmul, det)
from packets import insert, full, walsh


def vec(A, x):
    return [dot(r,x) for r in A]


def addv(x, y, q=1):
    return [a+q*b for a,b in zip(x,y,strict=True)]


def mulv(k,x):
    return [k*t for t in x]


def nz(x):
    return -1 if x<0 else 1


def cyc(C):
    m=len(C)+1
    d=len(C[0])
    poly_check(C)
    return [[0 if t==s else C[(t-s)%m-1][i][j]
             for s in range(m) for j in range(d)]
            for t in range(m) for i in range(d)]


def repeat(A,m):
    return [[x if t==s else 0 for s in range(m) for x in row]
            for t in range(m) for row in A]


def signed_selector(axes,A,d,I,seed):
    # Collision searches use small test dimensions only.
    # The asymptotic existence proof does not use this sampler.
    rng=Random(seed)
    if not axes: return None
    first,last=I[0]*d,(I[-1]+1)*d
    best=None
    val=0
    prior={}
    reps=min(1<<len(axes),50000)
    for trial in range(reps):
        mask=trial if reps==1<<len(axes) else rng.getrandbits(len(axes))
        rows=[A[j] for h,j in enumerate(axes) if mask>>h&1]
        key=tuple(map(sum,zip(*(r[last:] for r in rows)))) if rows else (0,)*(len(A)-last)
        if key not in prior:
            prior[key]=mask
            continue
        diff=[((mask>>j)&1)-((prior[key]>>j)&1) for j in range(len(axes))]
        r=[0]*len(A)
        for j,x in zip(axes,diff,strict=True):r[j]=x
        y=vec(transpose(A),r)
        assert not any(y[last:])
        score=sum(abs(sum(y[t*d:(t+1)*d])) for t in I)
        if score>val:
            best=r
            val=score
        if trial>8000 and val:break
    return best


def find_rows(A,d,groups):
    k=len(groups)
    if k==1:return []
    axes=[j for j in range(len(A)) if all(j//d!=I[-1] for I in groups)]
    for seed in range(100):
        Random(seed).shuffle(axes)
        rs=[]
        for i in range(k-1):
            left,right=len(axes)*i//(k-1),len(axes)*(i+1)//(k-1)
            r=signed_selector(axes[left:right],A,d,groups[i],seed)
            if r is None:break
            rs.append(r)
        if len(rs)==k-1:return rs
    raise ValueError("no finite collision witnesses")


def build(C,sizes,save=False):
    d=len(C[0])
    k=len(sizes)
    m=len(C)+1
    assert sum(sizes)==m
    w=m*d
    D=w-d
    h=4*w
    n=h+k
    groups=[list(range(sum(sizes[:i]),sum(sizes[:i+1]))) for i in range(k)]
    u=[(-1)**i for i in range(d)]
    A=cyc(C)
    assert matmul(transpose(A),A)==scale(D,eye(w))
    Q,Qi,W,_=[repeat(B,m) for B in skew(d)]
    P=[[0]*w for _ in range(w)]
    rs=find_rows(A,d,groups)
    zs=[]
    gcols=[]
    scaled=[]
    ss=[]
    Zs=[]
    for i,I in enumerate(groups):
        idx=[t*d+j for j in list(range(1,d))+[0] for t in I]
        full_idx=[v for j in idx for v in (j,j+w)]
        if i<k-1:
            values=vec(transpose(A),rs[i])
            sig=[nz(sum(values[t*d:t*d+d])) for t in I]
        else:
            sig=None
            best=-1
            rng=Random(901)
            for trial in range(500):
                s=[rng.choice([-1,1]) for t in I]
                v=[0]*w
                for t,b in zip(I,s,strict=True):
                    v[t*d:t*d+d]=mulv(b,u)
                value=sum(map(abs,vec(A,v)))
                if value>best:sig=s;best=value
        z=[0]*w
        for t,b in zip(I,sig,strict=True):
            z[t*d:t*d+d]=mulv(b,u)
        zs.append(z)
        for j,a in enumerate(idx):
            b=idx[(j+1)%len(idx)]
            P[a][b]=z[a]*z[b]*(-1 if j==len(idx)-1 else 1)
        v=vec(Q,z)+z
        gcols.append(v+mulv(-1,v))
        Z=1+D**len(full_idx)
        Zs.append(Z)
        # Exact response to the negacyclic recurrence, numerator over Z.
        x=[0]*(2*w)
        for j,a in enumerate(full_idx):
            x[a]=z[a%w]*(2*D**(len(full_idx)-j)-D**len(full_idx)-1)//(D-1)
        ve=x[:w]
        xo=x[w:]
        vo=vec(Q,addv(xo,vec(W,vec(P,ve)),-1))
        ye=mulv(-1,vec(A,ve))
        yo=mulv(-1,vec(A,vo))
        assert addv(ve,xo,-D)==mulv(Z,z)
        assert addv(xo,vec(P,ve),-D)==mulv(Z,z)
        scaled.append(addv(ye+yo,ve+vo)+addv(ye+yo,ve+vo,-1))
        f,l=idx[0],idx[-1]
        se=mulv(z[l],vec(transpose(P),W[l]))
        se[f]+=z[f]
        so=mulv(z[l],Qi[l])
        assert se[f]==0
        assert dot(se,ve)+dot(so,vo)==2
        ss.append(se+so)
    zero=[[0]*w for _ in range(w)]
    T=diag(A,A)
    V=block(zero,transpose(A),matmul(P,transpose(A)),zero)
    B=block(Q,transpose(W),matmul(W,P),Qi)
    Id=eye(2*w)
    top=add(Id,V)
    bot=add(Id,V,-1)
    s=add(T,B)
    t=add(T,B,-1)
    H=block(add(top,s),add(top,s,-1),add(bot,t),add(bot,t,-1))
    assert all(abs(e)==1 for a in H for e in a)
    for col,g,Z in zip(scaled,gcols,Zs,strict=True):
        assert vec(H,col)==mulv(2*Z,g)
    G=transpose(gcols)
    gall=list(map(sum,G))
    assert all(abs(e)==1 for e in gall)
    denom=4**k
    alphas=[]
    L=[]
    L0=[]
    for i,si in enumerate(ss):
        r=[0]*w+(rs[i-1] if i else [0]*w)
        row=addv(r,si)+addv(r,si,-1)
        L0.append(row)
    future=[[dot(row,p) for p in scaled] for row in L0]
    assert all(future[i][j]==(4 if i==j else 0) for i in range(k) for j in range(i,k))
    assert all(future[i+1][i] for i in range(k-1))
    even=[j for j in range(h) if j%(2*w)<w]
    free=[j for j in even if all(r[j]==0 for r in L0)]
    current=[0]*h
    for i,si in enumerate(ss):
        rhs=(denom if i==0 else 0)+dot(L0[i],current)
        assert rhs%4==0 and rhs
        opts=[]
        for b in (-1,1):
            a=-b*rhs//4
            v=addv(current,scaled[i],a)
            score=abs(dot(L0[i+1],v)) if i<k-1 else sum(abs(v[j]) for j in free)
            opts.append((score,a,b,v))
        _,a,b,current=max(opts)
        alphas.append(a)
        r=[0]*w+(rs[i-1] if i else [0]*w)
        L.append(addv(r,si,b)+addv(r,si,-b))
    p=mulv(-1,current)
    assert sum(abs(p[j]) for j in free)>=abs(alphas[-1])*sum(abs(scaled[-1][j]) for j in free)
    assert all(sum(map(abs,col))<=1 for col in transpose(L))
    delta=list(map(sum,transpose(L)))
    fixed=nz(dot(delta,p))
    delta=[b if b else fixed*nz(v) for b,v in zip(delta,p,strict=True)]
    t=[a*Z for a,Z in zip(alphas,Zs,strict=True)]
    eps=-nz(dot(delta,p)*t[-1])
    transfer=eps*dot(delta,p)
    assert transfer%2==0
    t=[b-transfer//2 for b in t]
    assert 2*abs(t[-1])>=sum(abs(p[j]) for j in free)
    core=[[(1+eps*b*e*dd)//2 for e,dd in zip(r,delta,strict=True)] for b,r in zip(gall,H,strict=True)]
    N=block(core,[[abs(x) for x in r] for r in G],
            [[abs(x) for x in r] for r in L],[[0]*k for _ in range(k)])
    numerator=[b*y for b,y in zip(delta,p,strict=True)]+mulv(eps,t)
    assert vec(N,numerator)==[0]*h+[denom]+[0]*(k-1)
    assert set(sum(N,[]))<={0,1}
    value=det(N)
    assert abs(value)==denom
    phi=0.5*n*log2(n)-n
    print(f"n={n} d={d} a={m-1} sizes={sizes} det={value} "
          f"abs inverse[{n},{h+1}]={abs(t[-1])}/{denom} loss_bits={phi-log2(abs(t[-1]))+2*k:.3f}",flush=True)
    if save:
        path=Path(f"binary{n}.txt")
        path.write_text("".join(" ".join(map(str,row))+"\n" for row in N))
        Path(f"binary{n}.meta").write_text(f"{n} {value} {n} {h+1} {numerator[-1]} {denom}\n")
    return N


if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions required")
    cases=[(2,2,[3]),(4,2,[4,1]),(8,2,[7,2]),(10,2,[9,2]),
           (16,2,[14,2,1]),(8,4,[8,1]),(16,4,[14,3])]
    for a,d,sizes in cases:
        build(sign_poly(*golay(a),d),sizes,save=a==16)
    one=[walsh(2)]
    build(full(insert(one,one)),[4])

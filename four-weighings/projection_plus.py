"""A two-class product for directions of sup norm two. No third-party imports."""
from itertools import product
from bases import V,plus

B=[V[i] for i in (80,1,3,63)]
X=V[20]
Y=V[21]
h=(5,2,4,2)
k=(6,4,3,2)
coeffs=[
    (0,0,0,0),
    (-1,0,1,1),
    (0,-1,1,0),
]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def test():
    for b,w in [(X,h),(Y,k)]:
        assert all(dot(v,w)==-u for v,u in zip(zip(*B),b))
    assert 2+sum(h)+sum(k)==30
    from itertools import permutations
    d=sum((-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4))*B[p[0]][0]*B[p[1]][1]*B[p[2]][2]*B[p[3]][3] for p in permutations(range(4)))
    assert abs(d)==1
    print('B columns',B,'X',X,'Y',Y,'h',h,'k',k,'det',d)
    for v in range(-2,3):
        matches=[]
        for r in V:
            x=v-dot(r,h)
            y=-v-dot(r,k)
            if x==0 and abs(y)<=1:matches.append((r,x))
        print(v,matches)
        r=tuple((1 if v>=0 else -1)*i for i in coeffs[abs(v)])
        assert (r,-v-dot(r,k)) in [(u,-v-dot(u,k)) for u,_ in matches]
        print(' row r',r,'products',dot(r,h),dot(r,k),'raw Y',-v-dot(r,k))
def example(W):
    S={(0,)*4}
    for x in W:S|={plus(w,V[x]) for w in S}
    holes=[v for v in product(range(-2,3),repeat=4) if not any(tuple(j*a for a in v) in S for j in range(1,len(W)+1))]
    assert holes
    print('length',len(W),'empty directions',len(holes),'example',holes[0])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    test()
    example([0,2,6,23,25,45,59,61,63,77,79])
    example([0,5,9,23,25,47,51,59,61,61,66,73])

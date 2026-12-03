"""Exact small instances of the triangular construction; no third-party modules."""
from collections import Counter
from itertools import product
from math import prod
from random import Random
from model import mixed_counts

def coeffs(p):
    squares={x*x%p for x in range(1,p)}
    w=next(a for a in range(1,p) if a not in squares
           and a not in {p-1,(-pow(3,-1,p))%p,p-3})
    return (1,w,2*w*pow(1+w,-1,p)%p)

def rank(matrix,p):
    a=[row[:] for row in matrix]
    k=0
    for col in range(len(a[0])):
        pivot=next((i for i in range(k,len(a)) if a[i][col]%p),None)
        if pivot is None:continue
        a[k],a[pivot]=a[pivot],a[k]
        inv=pow(a[k][col],-1,p)
        for i in range(k+1,len(a)):
            f=a[i][col]*inv%p
            a[i]=[(u-f*v)%p for u,v in zip(a[i],a[k])]
        k+=1
    return k

def triangular(p,d,rng):
    gamma={(x,a*x*x%p) for x in range(p) for a in coeffs(p)}
    prefixes=[()]
    for _ in range(d):
        new=[]
        for prefix in prefixes:
            b=rng.randrange(p)
            new.extend(prefix+(x,(y+b)%p) for x,y in sorted(gamma))
        prefixes=new
    return prefixes

def transformed(points,p,rng):
    n=len(points[0])
    while True:
        a=[[rng.randrange(p) for j in range(n)] for i in range(n)]
        if rank(a,p)==n:break
    tr=[rng.randrange(p) for i in range(n)]
    return {tuple((sum(w*z for w,z in zip(row,pt))+b)%p for row,b in zip(a,tr))
            for pt in points}

def correct(u,p,d):
    m=p**(2*d)
    shifts={-sum(e*p**i for i,e in enumerate(w,1)) for w in product((0,1),repeat=2*d-1)}
    encoded=[sum(x*p**i for i,x in enumerate(pt)) for pt in u]
    return sorted({(n+e)%m for n in encoded for e in shifts})

def finite(p,d,seed):
    rng=Random(seed);m=p**(2*d)
    raw=triangular(p,d,rng);u=transformed(raw,p,rng)
    assert len(u)==len(raw)
    c=correct(u,p,d)
    vec=Counter(tuple((a+b)%p for a,b in zip(x,y)) for x in u for y in u)
    assert len(vec)==m and max(vec.values())<=18**d
    ir=mixed_counts(c,c)
    rr=[ir[j]+(ir[j+m] if j+m<len(ir) else 0) for j in range(m)]
    assert min(rr)>=1 and sum(rr)==len(c)**2
    print('finite',p,d,'M',m,'U',len(u),'vector_minmax',min(vec.values()),max(vec.values()),
          'C',len(c),'cyclic_minmax',min(rr),max(rr))
    return c

def run():
    curves={}
    for p,d in ((11,1),(17,1),(11,2)):curves[(p,d)]=finite(p,d,1227+p+d)
    sets=[]; L=48
    for p in (11,17):
        m=p*p
        sets.append({m+c+m*z for c in curves[p,1] for z in range(L+1)})
    union=sorted(set.union(*sets)); rr=mixed_counts(union,union)
    lo,hi=16*121,L*289
    assert min(rr[lo:hi+1])>0 and sum(rr)==len(union)**2
    print('two_integer_stages','N',len(union),'coverage',(lo,hi),
          'holes',sum(v==0 for v in rr[lo:hi+1]),'peak',max(rr),
          'ordered_second_sum',sum(v*v for v in rr),'ordered_third_sum',sum(v**3 for v in rr))
    p,d=11,2; rng=Random(1102)
    line={(i,2*i%p,5*i%p,1) for i in range(p)}
    plane={(i,j,0,0) for i in range(p) for j in range(p) if (3*i+j)%p<4}
    scattered=set()
    while len(scattered)<len(plane):scattered.add(tuple(rng.randrange(p) for _ in range(2*d)))
    hists=[Counter(),Counter(),Counter()]
    for _ in range(80):
        u=transformed(triangular(p,d,rng),p,rng)
        for h,D in zip(hists,(line,plane,scattered)):h[len(u&D)]+=1
    assert max(hists[0])<=6
    for name,h in zip(('line','plane','scattered'), hists):
        print('80_orientations',name,'hits_to_frequency',sorted(h.items()))
if __name__=='__main__':run()

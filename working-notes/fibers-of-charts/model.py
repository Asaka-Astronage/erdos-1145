"""Small exact model of the single auxiliary basis and horizontal translations."""
from array import array
from collections import Counter
from math import isqrt
import csv
import sys

def cyclic_basis(m):
    c=[0]
    while len({(x+y)%m for x in c for y in c})<m:
        def score(x):
            z=c+[x]
            reps=Counter((a+b)%m for a in z for b in z)
            return -len(reps),max(reps.values()),sum(v*v for v in reps.values()),x
        c.append(min(set(range(m))-set(c),key=score))
    return sorted(c)

def stage(p,q,m,phase,L,shear,upper_phase=0):
    u=p*q;X=u*m;c=cyclic_basis(m)
    b=isqrt((m-1)//u)+1 if shear else 0
    aa=[];bb=[]
    for x in range(q):
        ys=[y for y in range(p) if q*y//p==x]
        for h in c:
            for z in range(L+1):
                center=X+phase+u*((h+b*x+upper_phase)%m+m*z)
                aa.extend(center+p*x+i for i in range(len(ys)))
                bb.extend(center+q*y for y in ys)
    assert len(set(aa))==len(aa)==len(bb)==len(set(bb))
    return sorted(aa),sorted(bb),X

def mixed_counts(aa,bb):
    # Carry-free polynomial multiplication over the integers in a binary radix.
    step=max(1,(min(len(aa),len(bb)).bit_length()+7)//8)
    def encode(s):
        mem=bytearray(step*max(s)+1)
        for a in s: mem[step*a]=1
        return int.from_bytes(mem,'little')
    last=max(aa)+max(bb); m=encode(aa)*encode(bb)
    raw=m.to_bytes(step*(last+1),'little')
    return [int.from_bytes(raw[i:i+step],'little') for i in range(0,len(raw),step)]

def short_count(a,w):
    i=best=0
    for j,v in enumerate(a):
        while a[i]<v-w:i+=1
        best=max(best,j+1-i)
    return best

def run():
    p,q,L=8,5,28
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['horizontal_shift','stage_count','A_size','B_size','holes','range_lo','range_hi',
                     'rank_max','same_peak','cross_peak','total_peak','sqrt_box_peak'])
    for shear in [False,True]:
        all_a=set();all_b=set();own={};localmax=0
        for i,m in enumerate((7,19,53)):
            a,b,X=stage(p,q,m,2*i,L,shear)
            assert not all_a.intersection(a) and not all_b.intersection(b)
            all_a.update(a);all_b.update(b)
            for h,r in enumerate(mixed_counts(a,b)):
                if r:own[h]=own.get(h,0)+r
            ma,mb=map(sorted,(all_a,all_b));reps=mixed_counts(ma,mb)
            localmax=max(localmax,short_count(a,isqrt(X)),short_count(b,isqrt(X)))
            lo=7*p*q*7;hi=L*X
            assert sum(reps)==len(ma)*len(mb)
            assert all(reps[n] for n in range(lo,hi+1))
            writer.writerow([int(shear),i+1,len(ma),len(mb),sum(not v for v in reps[lo:hi+1]),
                       lo,hi,max(abs(x-y) for x,y in zip(ma,mb)),max(own.values()),
                       max(v-own.get(h,0) for h,v in enumerate(reps)),max(reps),localmax])
    a,b,_=stage(8,5,7,0,1,True);v=mixed_counts(a,b)
    assert Counter({i:n for i,n in enumerate(v) if n})==Counter(x+y for x in a for y in b)
if __name__=='__main__':run()

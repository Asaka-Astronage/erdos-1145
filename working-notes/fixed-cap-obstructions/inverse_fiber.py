"""Exact raw-sum inversion by the difference of the two floor quotients."""
from collections import Counter
from itertools import product
from math import gcd,prod
import sys
sys.dont_write_bytecode=True
from pathlib import Path
OLD=Path(__file__).resolve().parent.parent/'20261129-0839_q_et_single_r3'
sys.path.insert(0,str(OLD))
from verify_fiber import roots_power

def solve_linear_square(A,T,D,fs,limit):
    g=gcd(A,D)
    if T%g:return []
    mod=D//g
    if mod==1:return list(range(1,limit))
    value=(T//g)*pow(A//g,-1,mod)%mod
    factors=Counter(fs)
    for l in factors:
        while g%l==0: g//=l; factors[l]-=1
    assert g==1
    roots=[0]; m=1
    for l,k in sorted(factors.items()):
        if not k:continue
        pk=l**k; rr=roots_power(value%pk,l,k)
        if not rr:return []
        inv=pow(m,-1,pk)
        roots=[r+m*((v-r)*inv%pk) for r in roots for v in rr];m*=pk
    assert m==mod
    return [x for r in roots for x in range(r if r else m,limit,m)]

def inverse(p,q,a,b,e,v,fs):
    D=a*p+b*q;delta=b*q-a*p
    assert prod(fs)==D
    pq=p*q;u=(p-1)**2*delta
    lo=(min(0,u)-b*pq)//pq+1
    hi=(max(0,u)+a*pq-1)//pq
    got=set(); tests=0
    for H in range(v,p+q-1,e):
        for j in range(lo,hi+1):
            t=b*H+p*j;tests+=1
            for x in solve_linear_square(2*b,t,D,fs,p):
                if x*x%p+x*x%q==H:got.add(x)
    return sorted(got),tests

def small():
    from fiber_search import trial
    for p,q in [(5,7),(11,43),(19,31),(31,127),(41,163)]:
        for a,b in [(1,1),(4,1),(3,2),(1,4),(6,2)]:
            e=p+3
            bins=[[] for _ in range(e)]
            for x in range(1,p):bins[(x*x%p+x*x%q)%e].append(x)
            for v,ys in enumerate(bins):
                assert inverse(p,q,a,b,e,v,trial(a*p+b*q))[0]==ys

if __name__=='__main__':
    import json
    small()
    r=json.loads((OLD/'standard_certificate.json').read_text())['record']
    xs,n=inverse(r['p'],r['q'],r['c'],1,3**r['t'],r['v'],r['factors'])
    assert len(xs)==137 and set(xs)>=set(r['x'])
    print('small cases exact; 125-bit control: count',len(xs),'integer congruences',n)

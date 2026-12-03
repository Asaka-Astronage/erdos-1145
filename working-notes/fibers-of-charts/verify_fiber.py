"""Deterministic primality certificates and exact inverse count of one quadratic fiber."""
from collections import Counter
from functools import lru_cache
from math import gcd,prod
from pathlib import Path
import json
import subprocess
import sys

def factor(n):
    return list(map(int,subprocess.check_output(['factor',str(n)],text=True).split(':')[1].split()))

def build_lucas(n,certs):
    if n==2 or str(n) in certs: return
    fs=factor(n-1)
    for p in set(fs): build_lucas(p,certs)
    for a in range(2,n):
        if pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in set(fs)):
            certs[str(n)]={'a':a,'f':fs}
            return
    raise ValueError(n)

def prime_ok(n,certs,known):
    if n in known: return
    record=certs[str(n)]
    a=record['a']; fs=record['f']
    assert prod(fs)==n-1 and all(2<=p<n for p in fs)
    for p in set(fs): prime_ok(p,certs,known)
    assert pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in set(fs))
    known.add(n)

def composite_witness(n,a):
    if n%2==0: return n>2
    if 1<gcd(a,n)<n: return True
    if gcd(a,n)!=1: return False
    d=n-1; j=0
    while d%2==0: d//=2; j+=1
    v=pow(a,d,n)
    if v in (1,n-1): return False
    for _ in range(j-1):
        v=v*v%n
        if v==n-1: return False
    return True

def build(rec):
    certs={}
    for n in set(rec['factors']+[rec['p'],rec['q']]): build_lucas(n,certs)
    comp={}
    for p,cap in [(rec['p'],min(2**rec['ae'],3**rec['t'])),
                  (rec['q'],min(2**rec['af'],3**(rec['t']+3)))]:
        for n in range(p+1,cap+1):
            comp[str(n)]=next(a for a in range(2,10000) if composite_witness(n,a))
    return dict(record=rec,lucas=certs,composite=comp)

def verify(obj):
    r=obj['record'];p,q=r['p'],r['q'];c=r['c'];D=c*p+q
    assert prod(r['factors'])==D
    known={2}
    for f in set(r['factors']+[p,q]): prime_ok(f,obj['lucas'],known)
    t,s=r['t'],r['s']
    assert s&(s-1)==0 and s>t+3 and (s+t)%3==0
    for dt,n,ae in [(0,p,r['ae']),(3,q,r['af'])]:
        assert ae==(3**(s+t+dt)).bit_length()-(3**s).bit_length()
        cap=min(2**ae,3**(t+dt))
        assert cap//2<n<=cap
        assert all(composite_witness(v,obj['composite'][str(v)]) for v in range(n+1,cap+1))
    xs=r['x']; assert len(set(xs))==len(xs)==r['F_lower']
    assert all(0<x<p and (x*x%p+x*x%q)%3**t==r['v'] for x in xs)

@lru_cache(maxsize=50000)
def sqrts_prime(a,p):
    a%=p
    if a==0 or p==2: return (a,)
    if pow(a,(p-1)//2,p)!=1: return ()
    if p%4==3: v=pow(a,(p+1)//4,p)
    else:
        d=p-1;s=0
        while d%2==0: d//=2;s+=1
        z=2
        while pow(z,(p-1)//2,p)==1: z+=1
        c=pow(z,d,p);t=pow(a,d,p);v=pow(a,(d+1)//2,p)
        while t!=1:
            i=1;g=t*t%p
            while g!=1: i+=1;g=g*g%p
            b=pow(c,1<<(s-i-1),p);v=v*b%p;c=b*b%p;t=t*c%p;s=i
    return (v,(-v)%p)

def roots_power(a,p,k):
    roots=sqrts_prime(a%p,p);m=p
    for _ in range(1,k):
        new=[]
        for u in roots:
            rem=(a-u*u)//m%p
            deriv=2*u%p
            if deriv: digits=(rem*pow(deriv,-1,p)%p,)
            elif rem==0: digits=range(p)
            else: digits=()
            new.extend(u+m*d for d in digits)
        roots=new;m*=p
    return roots

def inverse(p,q,c,e,v,fs):
    D=c*p+q; delta=q-c*p
    assert prod(fs)==D and 0<=v<e
    g=gcd(4*c,D); M=D//g; inverse_co=pow((4*c)//g,-1,M)
    reduced=Counter(fs)
    for l in list(reduced):
        while g%l==0: g//=l;reduced[l]-=1
    factors=sorted((l,k,l**k) for l,k in reduced.items() if k)
    gcd_co=gcd(4*c,D)
    K0=(p-1)**2//p+c*((p-1)**2//q)
    every=set(); intervals=0; residues=0
    for H in range(v,p+q-1,e):
        base=4*c*c*p*H; slack=4*c*delta*(p-1)
        lo=-(-(base+min(0,slack)-K0*delta**2)//D)
        hi=(base+max(0,slack))//D
        intervals+=1
        for j in range(lo+(-lo)%gcd_co,hi+1,gcd_co):
            residues+=1
            a=j//gcd_co*inverse_co%M
            roots=[0]; m=1
            for l,k,pk in factors:
                local=roots_power(a%pk,l,k)
                if not local: roots=[];break
                inv=pow(m,-1,pk)
                roots=[x+m*((y-x)*inv%pk) for x in roots for y in local]
                m*=pk
            for u in roots:
                for x in range(u,p,M):
                    if x and x*x%p+x*x%q==H: every.add(x)
    return sorted(every),intervals,residues

def small_checks():
    for p,q,c,e in [(7,23,3,9),(11,29,3,13),(13,79,6,16),(17,47,3,27),(31,89,3,32)]:
        n=c*p+q; fs=[]; d=2
        while d*d<=n:
            while n%d==0: fs.append(d); n//=d
            d+=1
        if n>1: fs.append(n)
        for h in range(e):
            got=inverse(p,q,c,e,h,fs)[0]
            assert got==[x for x in range(1,p) if (x*x%p+x*x%q)%e==h]

def run():
    path=Path('standard_certificate.json')
    if sys.argv[1:]==['build']:
        obj=build(json.loads(Path('refined_records.json').read_text())[-1])
        path.write_text(json.dumps(obj,indent=1)+'\n')
    obj=json.loads(path.read_text()); verify(obj);r=obj['record'];small_checks()
    xs,intervals,residues=inverse(r['p'],r['q'],r['c'],3**r['t'],r['v'],r['factors'])
    assert set(xs)>=set(r['x'])
    print('p and q certified maximal; all component factors certified')
    print('cube',len(r['x']),'exact fiber',len(xs),'raw totals',intervals,'tested congruences',residues)
    print('remaining abscissae',sorted(set(xs)-set(r['x'])))
if __name__=='__main__': run()

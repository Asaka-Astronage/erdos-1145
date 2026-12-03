"""Search standard stages, keeping probable-prime candidates separate from certificates."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product
from math import gcd,prod,isqrt
from pathlib import Path
from subprocess import check_output,TimeoutExpired
import sys,json

OLD=Path('../20261129-0839_q_et_single_r3')
def trial(n):
    fs=[]
    for i in range(2,30001):
        while n%i==0: fs.append(i);n//=i
        if i*i>n: break
    return fs+([n] if n>1 else [])

def get_cases():
    rows=[]
    for line in (OLD/'prime_candidates.txt').read_text().splitlines():
        t,s,ae,af,c,p,q,delta,_,R,blocks=line.split()
        t,s,ae,af,c,p,q,delta,R=map(int,(t,s,ae,af,c,p,q,delta,R))
        blocks=list(map(int,blocks.strip(',').split(',')))
        rows.append(dict(t=t,s=s,ae=ae,af=af,c=c,p=p,q=q,delta=delta,R=R,parts=blocks))
    return rows

def refine():
    with open('factored_cases.jsonl','w') as f:
        for r in get_cases():
            if r['t']>420: continue
            factors=[]
            for x in r['parts'][:-1]: factors+=trial(x)
            tail=r['parts'][-1]
            try: factors+=list(map(int,check_output(['factor',str(tail)],text=True,timeout=.75).split(':')[1].split()))
            except TimeoutExpired: continue
            assert prod(factors)==r['q']+r['c']*r['p']
            r['factors']=factors
            print(json.dumps(r,separators=(',',':')),file=f,flush=True)

def candidates(r):
    p,q,c,t=r['p'],r['q'],r['c'],r['t']
    D=q+c*p;e=3**t
    if 'factors' in r:
        fac=Counter(r['factors']);R=prod(l**(v//2) for l,v in fac.items())
        parts=[l**v for l,v in fac.items()]
    else:
        R=r['R'];parts=r['parts']
    def divs(a):
        return sorted({j for i in range(1,isqrt(a)+1) if a%i==0 for j in (i,a//i)})
    best=(0,0,0,[])
    for scale in divs(R):
        m=D//scale**2; bs=[gcd(m,k) for k in parts];bs=sorted(v for v in bs if v>1)
        if len(bs)>15:continue
        while bs:
            # Each class has free translates by D/scale. Units mod m preserve square coincidences.
            if (1<<len(bs))*(1+p*scale//D)<=best[0]: break
            z=[0]
            for b in bs:
                w=m//b;z=[v+s for v in z for s in (-w,w)]
            for den in (1,2,3,4,5,6,7,8,9,11,13,16):
                if gcd(den,m)!=1:continue
                inv=pow(den,-1,m)
                classes={v*inv%m for v in z}
                xs=[x for a in classes for x in range(scale*a,p,scale*m) if x]
                bins=defaultdict(list)
                for x in xs: bins[(x*x%p+x*x%q)%e].append(x)
                if bins:
                    v=max(bins,key=lambda a:(len(bins[a]),-a))
                    if len(bins[v])>best[0]:best=(len(bins[v]),v,scale,sorted(bins[v]))
            if len(bs)<=1:break
            # Drop the smallest block or merge two to keep all subsequent sign differences small.
            k=bs.pop(0)
            if bs and k*bs[0]<bs[-1]:
                bs[0]*=k;bs.sort()
    return best

def search(path=None):
    rows=get_cases() if path is None else [json.loads(s) for s in Path(path).read_text().splitlines()]
    dst='initial' if path is None else 'refined'
    with open(dst+'_fibers.jsonl','w') as f:
        for r in rows:
            if r['t']<75: continue
            n,v,b,xs=candidates(r)
            out=dict(r,lower=n,v=v,scale=b,x=xs)
            print(json.dumps(out,separators=(',',':')),file=f,flush=True)
if __name__=='__main__':
    if sys.argv[1]=='factor':refine()
    else:search(sys.argv[2] if len(sys.argv)>2 else None)

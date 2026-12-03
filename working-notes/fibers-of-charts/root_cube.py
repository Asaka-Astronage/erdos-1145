"""Look for horizontal collisions using sign choices at coprime divisors of q+cp."""
from collections import defaultdict
from itertools import product
from math import gcd, prod
from pathlib import Path
import json

def blocks_to_test(parts):
    parts=sorted(parts)
    used=set()
    for start in range(len(parts)):
        blocks=parts[start:]
        for _ in range(len(blocks)-1):
            key=tuple(sorted(blocks))
            if key not in used:
                used.add(key)
                yield key
            a,b,*rest=key
            blocks=sorted([a*b,*rest])

def evaluate(p,q,e,c,blocks):
    D=c*p+q
    weights=[D//b for b in blocks]
    # Opposite sign words give the same absolute abscissa.
    xs={abs(weights[0]+sum(v*w for v,w in zip(signs,weights[1:])))
        for signs in product((-1,1),repeat=len(weights)-1)}
    bins=defaultdict(list)
    for x in xs:
        x=min(x%D,(-x)%D)
        if 0<x<p: bins[(x*x%p+x*x%q)%e].append(x)
    if not bins: return 0,0,[]
    v=max(bins,key=lambda v:(len(bins[v]),-v))
    xx=sorted(set(bins[v]))
    return len(xx),v,xx

def search():
    best=0
    records=[]
    for line in open('prime_candidates.txt'):
        t,s,ae,af,c,p,q,delta,j,r,ps=line.split()
        t,s,c,p,q=map(int,(t,s,c,p,q))
        e=3**t
        parts=list(map(int,ps.strip(',').split(',')))
        for blocks in blocks_to_test(parts):
            if 2**(len(blocks)-1)<=best: continue
            n,v,xs=evaluate(p,q,e,c,blocks)
            if n<=best: continue
            best=n
            rec=dict(t=t,s=s,ae=int(ae),af=int(af),c=c,p=p,q=q,
                     delta=int(delta),blocks=blocks,F_lower=n,v=v,x=xs)
            records.append(rec)
            print(t,s,n,len(blocks),p.bit_length(),flush=True)
    Path('cube_records.json').write_text(json.dumps(records,indent=1)+'\n')

if __name__=='__main__': search()

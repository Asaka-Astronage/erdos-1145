"""Independent quotient fiber enumeration. Batch the low-coordinate convolutions."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):os.environ[k]='1'
import numpy as np
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
from block_batch import ROOT,cliques
from packet_cycles import kernel,TYPES
import json

def normalized_rows(q,mode):
    n=q if mode==1 else q//2
    cosets=[list(range(i,n,q//4)) for i in range(q//4)]
    def profiles():
        for a,b in combinations(cosets,2):yield Counter(a+b)
        for orbit in cosets:
            base=Counter(orbit)
            for tail in combinations_with_replacement(range(n),2 if mode==1 else 1):
                yield base+Counter(tail+tail)
    for v in profiles():
        sq=Counter()
        for i,x in v.items():
            for j,y in v.items():sq[(i+j)%n]+=x*y
        if mode==1:
            if any(k%8 for k in sq.values()):continue
            yield {i:k//8 for i,k in sq.items()},v,{0:2}
        else:
            if any(k%2 for k in sq.values()):continue
            required={2*i%q for i in v}
            if any((i%n) not in sq for i in required):continue
            positions=list(sq);totals=[sq[i]//2 for i in positions]
            bounds=[range(int(i in required),v+1-int(i+n in required)) for i,v in zip(positions,totals)]
            mixed=dict(v);mixed.update({i+n:x for i,x in v.items()})
            for first in product(*bounds):
                diag={i:x for i,x in zip(positions,first) if x};diag.update({i+n:y-x for i,y,x in zip(positions,totals,first) if y>x})
                yield diag,mixed,{0:1,n:1}

def audit(q,mode):
    pairs=sorted({(i,j) for c in cliques() for i in c for j in c if i!=j})
    cache=[];sss=[]
    for i,j in pairs:
        cache.append([kernel(i,i),kernel(i,j),kernel(j,j)])
        di=Counter()
        for h,w in ((i,2),(j,1)):
            a,b=TYPES[h]
            for x in a:
                for y in b:di[x-y]+=w
        sss.append(sum(v*v for v in di.values()))
    tables=[]
    for t in range(3):
        mat=np.zeros((len(pairs),q),dtype=np.int16)
        for i,ks in enumerate(cache):
            for a,v in ks[t].items():mat[i,a%q]+=v
        tables.append([np.roll(mat,j,axis=1) for j in range(q)])
    covered=passed=profiles=0
    for dd,cc,ll in normalized_rows(q,mode):
        profiles+=1
        out=sum(rows[i]*w for rows,col in zip(tables,(dd,cc,ll)) for i,w in col.items())
        ok=(out.min(axis=1)>=1)&(out.max(axis=1)<=4);covered+=int(ok.sum())
        if ok.any():
            sq=(out[ok]**2).sum(axis=1)
            passed+=int((36*(q*sq-144**2)>=np.asarray(sss)[ok]*q*144).sum())
    return profiles,covered,passed
if __name__=='__main__':
    rows=list(map(json.loads,(ROOT/'evidence/mass18_diagonal.jsonl').read_text().splitlines()))
    for r in rows:
        assert audit(r['q'],r['light_support'])==tuple(r[k] for k in ('profiles','bounded','passing'))
    print(json.dumps(dict(verified=len(rows),placements=sum(r['trials'] for r in rows),bounded=sum(r['bounded'] for r in rows),passing=sum(r['passing'] for r in rows))))

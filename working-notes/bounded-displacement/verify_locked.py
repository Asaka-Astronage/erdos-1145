"""Independent batched test. Compute accessible positions by translating a whole tile
on the integer line, then vectorize over all choices of origin residues."""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import json
from itertools import combinations,combinations_with_replacement,permutations
from pathlib import Path
import numpy as np
from block_batch import ROOT,cliques
def shapes():
    shapes=set()
    for e,f in permutations(range(-2,3),2):
        delta=1+max(e-f,0)
        A=(0,delta);B=(e,delta+f)
        assert len({a+b for a in A for b in B})==4
        shapes.add((A,B))
    return sorted(shapes)
def audit_case(types,q,private=True):
    m=len(types); pairs=list(combinations_with_replacement(range(m),2))
    kernels={}
    for i,j in pairs:
        a,b=types[i];c,d=types[j]
        kernels[i,j]={x+y for x in a for y in d}|{x+y for x in c for y in b}
    # fix phase of the first active type to zero by shifting every origin
    phases=[np.zeros(q**(m-1),dtype=np.int16)]
    if m>1:phases.extend(v.ravel() for v in np.indices((q,)*(m-1),dtype=np.int16))
    shift={p:(phases[p[0]]+phases[p[1]])%q for p in pairs}
    seen=np.zeros(len(phases[0]),dtype=np.uint64); good=seen.copy()
    for p in pairs:
        support=kernels[p]
        lookup=np.array([sum(1<<z for z in {(x+r)%q for x in support}) for r in range(q)],dtype=np.uint64)
        vals=lookup[shift[p]]
        good|=seen&vals
        if p[0]!=p[1]:good|=vals
        seen|=vals
    cover=seen==np.uint64((1<<q)-1)
    valid=cover.copy()
    if q>=7 and private:valid &= good==np.uint64((1<<q)-1)
    nprivate=int(valid.sum())
    for i in range(m):
        ids=np.flatnonzero(valid)
        if not len(ids):break
        sat=kernels[i,i];lo=min(sat)-12;hi=max(sat)+12
        target=sum(1<<(x-lo) for x in range(lo,hi+1) if x not in sat)
        can=np.zeros(len(ids),dtype=np.uint64)
        for p in pairs:
            kernel=kernels[p];position=[0]*q
            for off in range(lo-max(kernel),hi-min(kernel)+1):
                actual={h+off for h in kernel}
                if not actual.isdisjoint(sat):continue
                for g in actual:
                    if lo<=g<=hi:position[off%q]|=1<<(g-lo)
            relative=(shift[p][ids]-2*phases[i][ids])%q
            can|=np.array(position,dtype=np.uint64)[relative]
        valid[ids]=(can&np.uint64(target))==np.uint64(target)
    return int(cover.sum()),nprivate,int(valid.sum())
def main():
    rows=list(map(json.loads,(ROOT/'evidence/locked_subsets.jsonl').read_text().splitlines()))
    data=shapes();cs=cliques();cache={}
    for r in rows:
        ids=tuple(i for j,i in enumerate(cs[r['clique']]) if (r['mask']>>j)&1);key=(ids,r['q'])
        if key not in cache:cache[key]=audit_case([data[i] for i in ids],r['q'])
        got=cache[key]
        assert got==tuple(r[k] for k in ('covered','no_private_self','survive')),(r,got)
    print(json.dumps(dict(status='VERIFIED',rows=len(rows),distinct_cases=len(cache),
                  residue_assignments=sum(q**(len(ids)-1) for ids,q in cache))))
if __name__=='__main__':main()

"""Select mandatory edges for a certificate excluding one specified real sum.
There is no search over extensions. The oracle checks possible endpoint
projections after imposing just one further edge.
"""
from bisect import bisect_left
from collections import Counter
from pathlib import Path
import json
import random

def projections(pattern,n,k,d):
    pattern=sorted(map(tuple,pattern))
    A=[a for a,b in pattern];B=[b for a,b in pattern]
    lockedA=set(A);lockedB=set(B)
    counts=Counter(a+b for a in A for b in B)
    # A one-edge extension contributes at most two at any sum. A diagonal
    # x+y is distinct from all old-new contributions because x,y are new.
    full={s for s,v in counts.items() if v==k}
    near={s for s,v in counts.items() if v>=k-1}
    allowedA=set(A);allowedB=set(B)
    for x in range(n+d+1):
        if x in lockedA:continue
        i=bisect_left(A,x)
        lo=max(0,x-d,B[i-1]+1 if i else 0)
        hi=min(n+d,x+d,B[i]-1 if i<len(B) else n+d)
        if lo>hi:continue
        arm={x+b for b in B}
        if not arm.isdisjoint(full):continue
        for y in range(lo,hi+1):
            if min(x,y)>n or x+y in full:continue
            arm2={a+y for a in A}
            if arm2.isdisjoint(full) and not (arm&arm2&near):
                allowedA.add(x);allowedB.add(y)
    return allowedA,allowedB

def hole(pattern,n,k,d):
    a,b=projections(pattern,n,k,d)
    return not any(n-x in b for x in a)

def run(seeds):
    root=Path(__file__).parent
    windows=json.loads((root/'known_windows.json').read_text())
    for v in windows:
        k,d,n=v['K'],v['d'],v['T']+1
        original=list(map(tuple,v['pairs']))
        best=None;which=None
        for seed in seeds:
            trial=original.copy()
            order=trial.copy();random.Random(seed).shuffle(order)
            for e in order:
                shorter=[u for u in trial if u!=e]
                if hole(shorter,n,k,d):trial=shorter
            if best is None or len(trial)<len(best):best=trial;which=seed
        if not hole(best,n,k,d):raise ValueError('no certificate')
        a,b=projections(best,n,k,d)
        out={'K':k,'d':d,'n':n,'mandatory':best,'A_possible':sorted(a),'B_possible':sorted(b),'seed':which}
        (root/f'hole_{k}_{d}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
        print(k,d,n,'mandatory',len(best),'of',len(original),'projections',len(a),len(b),flush=True)

if __name__=='__main__':
    import sys
    run(list(map(int,sys.argv[1:])) or [0,1,2,3])

"""Check the fixed-prefix Farkas ray using only the integer definition of a sum."""
from collections import Counter
from pathlib import Path
import json

def check():
    v=json.loads(Path(__file__).with_name('anchor.json').read_text())
    if (v['K'],v['d'],v['s'],v['h'],v['T'])!=(4,1,0,327,367):
        raise ValueError('instance mismatch')
    cutoff,T=v['h'],v['T']
    pre=list(map(tuple,v['pairs']))
    if any(not(0<=min(e)<=max(e)<=cutoff and abs(e[0]-e[1])<=1) for e in pre):
        raise ValueError('prefix')
    if any(a>=c or b>=d for (a,b),(c,d) in zip(pre,pre[1:])):
        raise ValueError('rank')
    def counts(edges):return Counter(a+b for a,_ in edges for _,b in edges)
    initial=counts(pre)
    if max(initial.values())>4:raise ValueError('fixed cap')
    atoms=[]
    for x in range(cutoff+1,T+2):
        for y in range(cutoff+1,T+2):
            if min(x,y)>T or abs(x-y)>1:continue
            combo=counts(pre+[(x,y)])
            if max(combo.values())<=4:
                atoms.append((x,y,combo-initial))
    lhs=Counter()
    rhs=0
    for w,(tag,j) in v['dual']:
        if type(w) is not int or w<=0:raise ValueError('negative weight')
        if tag=='lo' and 0<=j<len(atoms):
            lhs[j]-=w
        elif tag=='cover' and 0<=j<=T and j<2*(cutoff+1) and initial[j]==0:
            for i,(_,_,c) in enumerate(atoms):
                if c[j]:lhs[i]-=w
            rhs-=w
        elif tag=='cap' and 0<=j<=2*(T+1):
            for i,(_,_,c) in enumerate(atoms):
                lhs[i]+=w*c[j]
            rhs+=w*(4-initial[j])
        else:raise ValueError('invalid row')
    if any(lhs.values()) or rhs>=0:raise ValueError('invalid Farkas sum')
    # Lower side of the same conditional boundary.
    last=json.loads(Path(__file__).with_name('anchor_lower.json').read_text())
    ext=list(map(tuple,last))
    if [e for e in ext if min(e)<=cutoff]!=pre or any(abs(a-b)>1 for a,b in ext):
        raise ValueError('lower prefix')
    if any(a>=c or b>=d for (a,b),(c,d) in zip(ext,ext[1:])):raise ValueError('lower rank')
    if not all(0<=min(e)<=max(e)<=T for e in ext):raise ValueError('lower box')
    r=counts(ext)
    if min(r[i] for i in range(T))<1 or max(r.values())>4:raise ValueError('lower witness')
    print('fixed prefix h=327, T=366 integral, T=367:',len(atoms),'columns,',len(v['dual']),'rows, 0 <=',rhs)

if __name__=='__main__':check()

"""Exhaust supports up to self mass six, using exact sumsets and disjoint splits."""
from itertools import combinations,product
from collections import Counter
from fractions import Fraction
from packet_cycles import TYPES,cliques
from pathlib import Path
import json
def sums(p,r,q):return {(x+y)%q for x in p for y in r}
def check(q):
    counts=Counter()
    def enumerate(s,start):
        ss=sums(s,s,q)
        if len(ss)>6:return
        h=q//4
        if all(x%h==0 for x in s):r='in H4'
        elif any(all(not u&v for u,v in combinations((sums(t,t,q),sums(t,set(s)-set(t),q),sums(set(s)-set(t),set(s)-set(t),q)),2))
                 for n in range(1,len(s)) for t in combinations(s,n) if s[0] in t):r='disjoint split'
        elif len(s)==3 and len(ss)==5 and any((2*a-b-c)%q==0 for a in s for b,c in combinations(set(s)-{a},2)):r='three-term progression'
        else:r='unresolved'
        counts[r]+=1
        if r=='unresolved':raise ValueError(s)
        for j in range(start,q):enumerate((*s,j),j+1)
    enumerate((0,),1);return dict(counts)
def gram(h):
    best=None;n=0
    for c in cliques():
        for v in product(range(h+1),repeat=4):
            if sum(v)!=h or sum(t>0 for t in v)<2:continue
            dd=Counter()
            for i,t in zip(c,v):
                for a in TYPES[i][0]:
                    for b in TYPES[i][1]:dd[a-b]+=t
            g=Fraction(sum(x*x for x in dd.values()),4*h*h)
            best=g if best is None else min(g,best);n+=1
    return {'cases':n,'min':str(best)}
if __name__=='__main__':
    r={'q64':check(64),'q68':check(68),'weight5':gram(5)}
    print(r);Path('evidence/mass24_support.json').write_text(json.dumps(r,indent=1)+'\n')

"""Period 68, weights (3,2), when the lighter origins are uniform on order four."""
from collections import Counter
from itertools import combinations_with_replacement,product
from pathlib import Path
import json
from packet_cycles import TYPES,cliques,kernel
def conv(a,b,q):
    c=Counter()
    for u,i in a.items():
        for v,j in b.items():c[(u+v)%q]+=i*j
    return c
def main():
    r=17;pairs=sorted({(i,j) for c in cliques() for i in c for j in c if i!=j})
    stats=Counter();best=None
    for i,j in pairs:
        hh=kernel(i,i);hl=kernel(i,j);ll=kernel(j,j);ss=Counter()
        for k,w in ((i,3),(j,2)):
            for a in TYPES[k][0]:
                for b in TYPES[k][1]:ss[a-b]+=w
        threshold=sum(x*x for x in ss.values())
        perms={}
        for base in range(5):
            vals=list(range(base if base else 2,5,2))
            for vs in product(vals,repeat=4):
                su=sum(vs)
                perms[base,su]=max(perms.get((base,su),-1),sum(v*v for v in vs))
        for points in combinations_with_replacement(range(r),3):
            z=Counter(points);diag=conv(z,z,r)
            base=conv(ll,{0:1},r)+conv(hl,z,r);extra=conv(hh,diag,r);sq=0
            stats['trials']+=1
            for a in range(r):
                m=perms.get((base[a],4*base[a]+extra[a]))
                if m is None:break
                sq+=m
            else:
                stats['covered_projection']+=1
                gap=100*(68*sq-200**2)-threshold*68*200
                if best is None or gap>best:best=gap
                if gap>=0:stats['variance_possible']+=1
    return dict(stats)|dict(best_numerator=best)
if __name__=='__main__':
    o=main();print(o);Path('evidence/mass25_four.json').write_text(json.dumps(o)+'\n')

"""Small integer instance of the construction in Theorem 7 and Corollary 16."""
from collections import Counter,defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path
from random import Random
import json

def sidon(p):return [2*p*i+i*i%p for i in range(p)]
def low_layer():
    rng=Random(20261129)
    for p in (31,43,61):
        m=8*p*p+1
        while not all(m%j for j in range(2,isqrt(m)+1)):m+=1
        for dilation in [1,*[rng.randrange(1,m) for j in range(80)]]:
            a=sorted(x*dilation%m for x in sidon(p))
            bad={x for i,x in enumerate(a) if min((x-a[i-1])%m,(a[(i+1)%len(a)]-x)%m)<=5}
            t=[x for x in a if x not in bad]
            sums={x+y:(x,y) for x,y in combinations(t,2)}
            assert len(sums)==len(t)*(len(t)-1)//2
            windows={n:v for n,v in sums.items() if n-1 in sums and n+1 in sums}
            adj=defaultdict(list)
            for u,v in windows.values():adj[u].append(v);adj[v].append(u)
            for u,neighbors in adj.items():
                for vs in combinations(neighbors,3):
                    central={u,*vs}
                    if all(not central.intersection(sums[u+v+h]) for h in (-1,1) for v in vs):
                        return m,p,dilation,t,windows,u,vs
    raise ValueError('no small instance')
def main():
    m,p,mul,t,win,u,vs=low_layer();hi=sidon(13);radix=5*m+10
    coords=[(j,a) for j in range(len(hi)) for a in t]
    a=[3+radix*hi[j]+v for j,v in coords]
    b=[x+j%3-1 for x,(j,v) in zip(a,coords)]
    reps=defaultdict(list)
    for i,x in enumerate(a):
        for j,y in enumerate(b):reps[x+y].append((i,j))
    assert b==sorted(set(b)) and max(map(len,reps.values()))==4
    def record(rectangles,kind):
        items=[]
        for i,j,x,y in rectangles:
            n=6+radix*(hi[i]+hi[j])+x+y+i%3-1
            idx={z for pair in reps[n] for z in pair}
            assert len(reps[n])==4 and len(idx)==4 and all(coords[z][0]%3==i%3 for z in idx)
            assert all(min(min((L[z]-L[z-1] if z else 10000),(L[z+1]-L[z] if z+1<len(L) else 10000)) for L in (a,b))>1 for z in idx)
            items.append((n,idx))
        union=set.union(*(ids for n,ids in items))
        assert all(len(reps[n+h])==4 and all(union.isdisjoint(v) for v in reps[n+h]) for n,ids in items for h in (-1,1))
        intersections=[len(v&w) for (n,v),(m,w) in combinations(items,2)]
        if kind=='triangle':assert intersections==[1]*3 and not set.intersection(*(v for n,v in items))
        if kind=='star':assert intersections==[1]*3 and len(set.intersection(*(v for n,v in items)))==1
        return dict(centers=[n for n,_ in items],rank_sets=[sorted(v) for n,v in items],pair_intersections=intersections)
    tri=record([(i,j,u,v) for (i,j),v in zip([(0,3),(3,6),(6,0)],vs)],'triangle')
    star=record([(0,j,u,v) for j,v in zip([3,6,9],vs)],'star')
    cl=record([(i,j,u,vs[0]) for i,j in combinations((0,3,6,9),2)],'clique')
    out=dict(prime=p,modulus=m,unit=mul,low=t,high=hi,radix=radix,translation=3,rank_count=len(a),
              max_all_sums=max(map(len,reps.values())),min_gap=min(min(y-x for x,y in zip(L,L[1:])) for L in (a,b)),
              good_low_windows=len(win),star=star,triangle=tri,clique=cl,rank_indices_zero_based=True)
    Path('evidence/shared_grid.json').write_text(json.dumps(out,indent=1)+'\n')
    print(len(a),len(win),max(map(len,reps.values())),out['min_gap'])
if __name__=='__main__':main()

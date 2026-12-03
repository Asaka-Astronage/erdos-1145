"""An exact certificate for a lower bound on p'Mp on each listed simplex."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from collections import Counter
import json
from pathlib import Path
from shape_graph import kernel

def matrix(ts):
    ds=[Counter(x-y for x in a for y in b) for a,b in ts]
    def entry(i,j):
        total=sum(ds[j][v]*m for v,m in ds[i].items())
        odd=sum(m%2 for m in kernel(ts[i],ts[j]).values())
        return F(2*total-3*odd,2*len(ts[i][0])*len(ts[j][0]))
    return [[entry(i,j) for j in range(len(ts))] for i in range(len(ts))]
def stationary(indices,G):
    n=len(indices)
    a=[[G[i][j] for j in indices]+[F(-1),F(0)] for i in indices]+[[F(1)]*n+[F(0),F(1)]]
    for j in range(n+1):
        pivot=next((r for r in range(j,n+1) if a[r][j]),None)
        if pivot is None:return
        a[j],a[pivot]=a[pivot],a[j];x=a[j][j];a[j]=[v/x for v in a[j]]
        for r in range(n+1):
            if r!=j:
                x=a[r][j];a[r]=[v-x*w for v,w in zip(a[r],a[j])]
    weights=[a[j][-1] for j in range(n)]
    if min(weights)>0:return a[-1][-1],weights
def minimum(c,G):
    from itertools import combinations
    best=None
    for n in range(1,len(c)+1):
        for inds in combinations(c,n):
            v=stationary(inds,G)
            if v and (best is None or v[0]<best[0]):best=(v[0],inds,v[1])
    return best
def certify(d):
    data=json.loads(Path('evidence/shapegraph'+str(d)+'.json').read_text())
    G=matrix(data['types']);cs=data['maximal_compatible']
    res=[]
    for c in cs:
        v,i,ps=minimum(c,G)
        res.append(dict(clique=c,min=str(v),support=i,weights=list(map(str,ps)),excluded=(v>6 or (6-v)**2<32)))
    return res
if __name__=='__main__':
    for d in [1,2]:
        rows=certify(d)
        Path('evidence/moments'+str(d)+'.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
        print(d,Counter((len(r['clique']),r['min'],r['excluded']) for r in rows))

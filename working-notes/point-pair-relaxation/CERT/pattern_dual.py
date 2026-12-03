"""Seek a mixed finite Farkas certificate given only mandatory matched edges."""
from collections import Counter,defaultdict
import numpy as np
import cal_lp

def necessary_rows(pre,n,iterations=12):
    cap=4
    initial=Counter(a+b for a,_ in pre for _,b in pre)
    edges=[];added=[]
    for x in range(n+2):
        for y in range(max(0,x-1),min(n+1,x+1)+1):
            if min(x,y)>n or any((x-a)*(y-b)<=0 for a,b in pre):continue
            cnt=Counter([x+y]+[x+b for _,b in pre]+[a+y for a,_ in pre])
            if all(initial[s]+v<=cap for s,v in cnt.items()):
                edges.append((x,y));added.append(cnt)
    m=len(edges)
    rows=[({i:1},1) for i in range(m)]+[({i:-1},0) for i in range(m)]
    tags=[['hi',i] for i in range(m)]+[['lo',i] for i in range(m)]
    bysum=defaultdict(dict)
    pairs=defaultdict(list)
    def row(c,b,t):rows.append((c,b));tags.append(t)
    for i,cs in enumerate(added):
        for s,v in cs.items():bysum[s][i]=v
    for s,vs in bysum.items():
        row(vs,cap-initial[s],['cap',s])
        double={i:1 for i,v in vs.items() if v==2}
        if double:row(double,(cap-initial[s])//2,['double',s])
    # Pair compatibility used for representation clauses as well as upper rows.
    for j,(c,d) in enumerate(edges):
        for i in range(j):
            a,b=edges[i]
            ok=(a-c)*(b-d)>0
            if ok:
                cross=Counter((a+d,b+c))
                relevant=cross.keys()|(added[i].keys()&added[j].keys())
                ok=all(initial[s]+added[i][s]+added[j][s]+cross[s]<=cap for s in relevant)
            if not ok:
                row({i:1,j:1},1,['clash',i,j]);continue
            for s in set((a+d,b+c)):
                if s<=n and not initial[s] and i not in bysum[s] and j not in bysum[s]:
                    pairs[s].append((i,j))
    if m<=50:
        neighbours=[set() for _ in edges]
        for tag in tags:
            if tag[0]=='clash':
                i,j=tag[1:];neighbours[i].add(j);neighbours[j].add(i)
        def maximal(clique,possible,done):
            if not possible and not done and len(clique)>=3:
                idx=sorted(clique)
                row({i:1 for i in idx},1,['clique',idx])
                return
            pivot=max(possible|done,key=lambda v:len(possible&neighbours[v]),default=None)
            candidates=possible-neighbours[pivot] if pivot is not None else set()
            for v in sorted(candidates):
                maximal(clique|{v},possible&neighbours[v],done&neighbours[v])
                possible.remove(v);done.add(v)
        maximal(set(),set(range(m)),set())
    holes=[s for s in range(n+1) if not initial[s]]
    x=np.zeros(m)
    seen=set()
    for step in range(iterations):
        for s in holes:
            cover=set(bysum[s])
            for i,j in sorted(pairs[s],key=lambda ij:-abs(x[ij[0]]-x[ij[1]])):
                if i not in cover and j not in cover:
                    cover.add(i if x[i]<=x[j] else j)
            key=(s,tuple(sorted(cover)))
            if key not in seen and sum(x[i] for i in cover)<1-1e-7:
                row({i:-1 for i in cover},-1,['cover',s,sorted(cover)])
                seen.add(key)
        if m==0:
            dual=next(([[1,t]] for t,(_,b) in zip(tags,rows) if b<0),None)
            return edges,dual
        res=cal_lp.solve(rows,m,[(None,None)]*m)
        if res.status==2:
            return edges,cal_lp.farkas(rows,tags,m)
        if not res.success:raise RuntimeError(res.message)
        if np.max(abs(x-res.x))<1e-8:break
        x=res.x
    return edges,None

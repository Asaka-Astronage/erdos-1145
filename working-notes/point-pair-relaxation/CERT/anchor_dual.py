"""A linear projection for a closed, fixed initial segment.
Coverage rows used have n < 2(h+1). Only one future edge can supply a
representation in such a row, so the entire row is affine in its marginals.
"""
from collections import Counter,defaultdict
from pathlib import Path
import argparse
import json
import cal_lp

def known():
    return [tuple(edge) for edge in json.loads(Path(__file__).with_name('anchor_lower.json').read_text())]

def model(pre,h,n):
    cap=4;d=1
    counts=Counter(a+b for a,_ in pre for _,b in pre)
    edges=[];contrib=[]
    for x in range(h+1,n+d+1):
        for y in range(max(h+1,x-d),min(n+d,x+d)+1):
            # Taking both endpoints > n cannot help coverage; if present in
            # a solution the edge may be dropped and all upper rows improve.
            if min(x,y)>n:continue
            count=Counter([x+y]+[a+y for a,b in pre]+[x+b for a,b in pre])
            if all(counts[s]+v<=cap for s,v in count.items()):
                edges.append((x,y));contrib.append(count)
    m=len(edges)
    rows=[({i:1},1) for i in range(m)]+[({i:-1},0) for i in range(m)]
    tags=[['hi',i] for i in range(m)]+[['lo',i] for i in range(m)]
    by_sum=defaultdict(dict)
    for i,count in enumerate(contrib):
        for s,v in count.items():
            by_sum[s][i]=v
    def append(row,b,tag):rows.append((row,b));tags.append(tag)
    for s in range(2*(n+d)+1):
        vals=by_sum[s]
        if s<=min(n,2*h+1) and not counts[s]:
            append({i:-1 for i in vals},-1,['cover',s])
        if vals:
            append(vals,cap-counts[s],['cap',s])
            # Distinct endpoints of a fixed edge can give two representations
            # of this sum. Projecting the integer capacity after subtracting
            # the fixed count gives a cardinality bound on those edges.
            double={i:1 for i,v in vals.items() if v==2}
            if double:
                append(double,(cap-counts[s])//2,['double',s])
    for axis in (0,1):
        bins=defaultdict(dict)
        for i,p in enumerate(edges):
            bins[p[axis]][i]=1
        for x,c in bins.items():
            if len(c)>1:append(c,1,['site',axis,x])
    for i,(x,y) in enumerate(edges):
        for j in range(max(0,i-10),i):
            u,v=edges[j]
            if x>u and y<v:append({i:1,j:1},1,['cross',j,i])
    return m,rows,tags

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--T',type=int,default=367)
    ap.add_argument('--min',type=int,default=165)
    ap.add_argument('--max',type=int,default=366)
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    pairs=known()
    for h in range(args.min,args.max+1):
        if any(min(e)<=h<max(e) for e in pairs):continue
        pre=[e for e in pairs if max(e)<=h]
        m,rows,tags=model(pre,h,args.T)
        if m:
            sol=cal_lp.solve(rows,m,[(None,None)]*m)
            if sol.status!=2:
                if not sol.success:raise ValueError(sol.message)
                continue
            dual=cal_lp.farkas(rows,tags,m)
        else:
            dual=[[1,tags[i]] for i,(row,b) in enumerate(rows) if not row and b<0][:1]
            if not dual:continue
        print('fixed h',h,'rank',len(pre),'T',args.T,'variables',m,'rows in dual',len(dual),flush=True)
        if args.save:
            out={'h':h,'T':args.T,'pairs':pre,'K':4,'d':1,'s':0,'dual':dual}
            Path(__file__).with_name('anchor.json').write_text(json.dumps(out,indent=1)+'\n')
        break

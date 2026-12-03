"""Enumerate empty covering choices near a saturated four-endpoint sum."""
import json
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
from shape_graph import kernel
from shape_moments import matrix,minimum

def prune(types,sub,k):
    waves=[];sub=list(sub)
    while sub:
        profiles=[kernel(types[i],types[j]) for i,j in combinations_with_replacement(sub,2)]
        bad={}
        for i in sub:
            fixed={x:2*v for x,v in kernel(types[i],types[i]).items()}
            for g in range(min(fixed),max(fixed)+1):
                if fixed.get(g):continue
                if all(any(fixed.get(x+g-y,0)+v>k for x,v in w.items()) for w in profiles for y in w):
                    bad[i]=g;break
        if not bad:break
        waves.append(bad);sub=[i for i in sub if i not in bad]
    return sub,waves
if __name__=='__main__':
    d=json.loads(Path('evidence/shapegraph2.json').read_text());t=d['types'];G=matrix(t)
    for k in (4,5):
        res=[]
        for c in d['maximal_compatible']:
            left,waves=prune(t,c,k)
            v,inds,ws=minimum(left,G) if left else (None,[],[])
            exc=v is None or v>=6 or (6-v)**2<32
            res.append(dict(initial=c,remaining=left,waves=waves,minimum=str(v),excluded=exc))
        Path(f'evidence/prune2_K{k}.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
        print(k,Counter((len(r['initial']),len(r['remaining']),r['excluded']) for r in res))

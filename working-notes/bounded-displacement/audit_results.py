"""Recount all reported endpoint witnesses and compare the two searches."""
import json
from collections import Counter
from pathlib import Path
from math import comb
from block_batch import ROOT,cliques
from core_search import seedpair
from packet_cycles import TYPES
def read(p):return json.loads(p.read_text())
ev=ROOT/'evidence';cs=cliques()
def pair_check(a,b,k,d,s,t):
    assert a==sorted(set(a)) and b==sorted(set(b)) and len(a)==len(b)
    assert all(abs(x-y)<=d for x,y in zip(a,b))
    vals=Counter(x+y for x in a for y in b);assert max(vals.values(),default=0)<=k
    assert all(vals[n] for n in range(s,t+1))
    return vals
rows=[]
for s in range(9):
    fd=ev/f'blocks_s{s}.jsonl';cd=ev/f'blocks_s{s}.coords.jsonl'
    cc={tuple(r['types']):r for r in map(json.loads,cd.read_text().splitlines())} if cd.exists() else {}
    for r in map(json.loads,fd.read_text().splitlines()):
        if r['status']=='SKIPPED':continue
        a,b=r['A'],r['B'];ts=r['types'];t=r['best']
        vals=pair_check(a,b,4,2,s,t)
        assert t>=400 or not vals[t+1]
        assert len(a)%2==0
        for j in range(0,len(a),2):
            shape=[[0,a[j+1]-a[j]],[b[j]-a[j],b[j+1]-a[j]]];assert any(TYPES[i]==shape for i in ts)
            if j:assert min(a[j]-a[j-1],b[j]-b[j-1])>=2
        other=cc.get(tuple(ts),{})
        if other:assert other['target']==t+1 and r['status']=='EXHAUSTED'
        rows.append(dict(s=s,clique=cs.index(ts),types=ts,positive_endpoint=t+2 if t>=s else None,
                    status='exact' if other.get('status')=='UNSAT' else r['status'],rank_nodes=r['nodes'],coordinate_nodes=other.get('nodes')))
free=read(ev/'free314_witness.json');rr=pair_check(free['A'],free['B'],3,1,4,240);assert not rr[241] and read(ev/'free314_coordinates.json')['status']=='UNSAT'
seeds=[]
for k,d in ((4,1),(4,2),(5,1)):
    p,t=seedpair(k,d);a,b=map(list,zip(*p));pair_check(a,b,k,d,0,t)
    es=[y-x for x,y in p];period=next(h for h in range(1,len(p)+1) if es[h:]==es[:-h])
    aset,bset=set(a),set(b)
    isolated=sum(all(x+h not in aset and y+h not in bset for h in [-1,1]) for x,y in p)
    for h in (4,5,*([6] if (k,d)==(4,1) else [])):
        first=read(ev/f'exact{k}{d}_{h}.json');refs=[f for f in [ev/f'verify{k}{d}_{h}.json',ev/f'satverify{k}{d}_{h}.json'] if f.exists()]
        assert any(read(f)['status']=='UNSAT' and read(f)['deletions']==comb(len(p),h) for f in refs)
        assert first['status']=='UNSAT' and first['deletions']==comb(len(p),h)
    seeds.append(dict(K=k,d=d,endpoint=t+2,ranks=len(p),period=period,isolated=isolated,min_lost=7 if (k,d)==(4,1) else 6))
out=dict(cliques=cs,block_rows=rows,free=seeds)
(ev/'endpoint_audit.json').write_text(json.dumps(out,indent=1)+'\n')
print(seeds)
print(Counter(r['status'] for r in rows))

"""Shrink independently chosen sets of compulsory ranks. Record every proved clause."""
import json,subprocess,time,random,sys
from pathlib import Path
from itertools import combinations
from block_batch import ROOT,OLD
from complete_walk import check
def seedpair(k,d):
    f={(4,1):'exchange41.json',(4,2):'walk42.best.json',(5,1):'walk51.best.json'}[k,d]
    r=json.loads((OLD/'evidence'/f).read_text());return list(zip(r['A'],r['B'])),check(r)
def main(budget):
    rnd=random.Random(30301);deadline=time.monotonic()+budget;keys=[(4,1),(4,2),(5,1)];found={}
    for k,d in keys:found[k,d]=[]
    for step in range(600):
        if time.monotonic()+3>=deadline:break
        k,d=keys[step%3];p,last=seedpair(k,d);cores=found[k,d];universe=list(range(len(p)))
        # To find diverse clauses, first delete a hitting set for all previously saved ones.
        dropped=set()
        while any(not dropped.intersection(c) for c in cores):
            uns=[c for c in cores if not dropped.intersection(c)]
            counts=[sum(i in c for c in uns)*rnd.uniform(.7,1.3) for i in universe]
            dropped.add(max(universe,key=lambda i:counts[i]))
        ids=[i for i in universe if i not in dropped];rnd.shuffle(ids);allrows=[]
        def solve(keep,sec):
            w=json.loads(subprocess.check_output([ROOT/'build/completion',str(k),str(d),str(last+1),str(sec),str(rnd.randrange(1000000))],
                     input=''.join('%d %d\n'%p[i] for i in keep),text=True))
            if w['status']=='SAT':
                best=check(w);w.update(endpoint=best,ids=keep)
                out=ROOT/'evidence'/f'core{k}{d}.best.json'
                if not out.exists() or best>json.loads(out.read_text())['endpoint']:out.write_text(json.dumps(w)+'\n')
            return w['status'],w['nodes']
        state,nodes=solve(ids,1)
        if state!='UNSAT':continue
        for group in (4,1):
            order=ids[:];rnd.shuffle(order)
            for pos in range(0,len(order),group):
                if time.monotonic()+3>=deadline:break
                drop=set(order[pos:pos+group]);new=[i for i in ids if i not in drop]
                state,nodes=solve(new,1)
                if state=='UNSAT':ids=new
        rs=dict(K=k,d=d,T=last+1,ids=sorted(ids),required=[p[i] for i in sorted(ids)])
        cores.append(set(ids))
        with (ROOT/'evidence/rank_cores.jsonl').open('a') as fp:fp.write(json.dumps(rs,separators=(',',':'))+'\n')
if __name__=='__main__':main(int(sys.argv[1]))

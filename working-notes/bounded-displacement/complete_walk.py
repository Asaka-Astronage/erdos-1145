"""Explore arbitrary missing rank pairs in the three unrestricted instances."""
import json,subprocess,random,sys,time
from pathlib import Path
from collections import Counter
from block_batch import ROOT,OLD
def check(r):
    a,b=r['A'],r['B']
    assert a==sorted(set(a)) and b==sorted(set(b)) and len(a)==len(b)
    assert all(abs(x-y)<=r['d'] for x,y in zip(a,b))
    c=Counter(x+y for x in a for y in b)
    assert max(c.values(),default=0)<=r['K']
    return next(z for z in range(max(c,default=0)+2) if not c[z])-1
def run(seconds):
    rnd=random.Random(301129);pools={};best={}
    for k,d,file in ((4,1,'exchange41.json'),(4,2,'walk42.best.json'),(5,1,'walk51.best.json')):
        r=json.loads((OLD/'evidence'/file).read_text());pools[k,d]=[r];best[k,d]=check(r)
    deadline=time.monotonic()+seconds
    for i in range(10000):
        if time.monotonic()+3>deadline:break
        k,d=list(pools)[i%3];parent=rnd.choice(pools[k,d]);pairs=list(zip(parent['A'],parent['B']));t=best[k,d]+rnd.choice([1,1,3,8,20]);seed=rnd.randrange(1000000)
        # Reopen ranks supporting near-terminal sums, or a scattered subset across the whole witness.
        weights=[1+rnd.random()*2 for _ in pairs]
        if i%5<=2:
            for j,(a,b) in enumerate(pairs):
                weights[j]+=sum(3 for u,v in pairs if min(abs(t-a-v),abs(t-u-b))<=15)
        n=rnd.randint(2,max(3,min(15,len(pairs)//3)))
        keys=sorted(range(len(pairs)),key=lambda j:rnd.random()**(1/weights[j]),reverse=True)
        dropped=set(keys[:n]);required=[p for j,p in enumerate(pairs) if j not in dropped and max(p)<=t+d]
        budget=min(9,max(1,int(deadline-time.monotonic())))
        w=json.loads(subprocess.check_output([ROOT/'build/completion',str(k),str(d),str(t),str(budget),str(seed)],
                     input=''.join(f'{a} {b}\n' for a,b in required),text=True))
        m=check(w);rec=dict(i=i,K=k,d=d,required=required,seed=seed,target=t,score=m,nodes=w['nodes'],status=w['status'])
        if m>best[k,d]:
            best[k,d]=m;w['endpoint']=m;w['required']=required;w['seed']=seed
            (ROOT/'evidence'/f'free{k}{d}.best.json').write_text(json.dumps(w)+'\n')
        if m>=best[k,d]-30 and all(w['A']!=v['A'] or w['B']!=v['B'] for v in pools[k,d]):
            pools[k,d].append(w)
            if len(pools[k,d])>14:pools[k,d].remove(min(pools[k,d],key=check))
        with (ROOT/'evidence/free_walk.jsonl').open('a') as f:f.write(json.dumps(rec,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]))

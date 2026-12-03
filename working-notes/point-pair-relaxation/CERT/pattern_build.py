"""Choose a short list of mandatory edges, then certify the resulting LP."""
from pathlib import Path
import json
import random
from chain_rows import closure,universe
from anchor_dual import known
from pattern_dual import necessary_rows

def build(seed_ids):
    n=367
    core=[e for e in known() if max(e)<=327]
    saved=None
    cache={}
    def certify(pre):
        result,steps,err=closure(pre,n)
        if err:return (steps,result,[],[],err)
        key=tuple(result)
        if key not in cache:
            m=len(universe(result,n)[1])
            if m>45:cache[key]=(None,None)
            else:cache[key]=necessary_rows(result,n,iterations=8)
        edges,dual=cache[key]
        return (steps,result,edges,dual,None) if dual else None
    for seed in seed_ids:
        pre=list(core)
        order=list(core);random.Random(seed).shuffle(order)
        for e in order:
            trial=[a for a in pre if a!=e]
            c=certify(trial)
            if c is not None:
                pre=trial
                if saved is None or (len(pre),len(c[3]),len(c[1]))<saved:
                    saved=(len(pre),len(c[3]),len(c[1]))
                    steps,result,edges,dual,err=c
                    out={'K':4,'d':1,'s':0,'T':n,'pairs':pre,'steps':steps,'core':result,
                         'edges':edges,'dual':dual,'contradiction':err,'seed':seed}
                    Path(__file__).with_name('pattern.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
        print('seed',seed,'required',len(pre),'best',saved,flush=True)

if __name__=='__main__':
    import sys
    build(map(int,sys.argv[1:]) if len(sys.argv)>1 else range(6))

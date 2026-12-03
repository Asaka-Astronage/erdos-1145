"""Independent SAT completion for sparse sets of compulsory matched pairs.
Take mutually increasing subsets of admissible pairs, enforce every coordinate sum.
"""
import argparse,hashlib,json,subprocess,sys,time
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from block_batch import ROOT
OLD=ROOT.parent/'20261129-0543_et_bounded_gap'
sys.path.insert(0,str(OLD))
from cnf import Formula
from cert import verify
def formula(row):
    k,d,T=row['K'],row['d'],row['T'];fixed=[tuple(p) for p in row['required']]
    a,b=map(set,zip(*fixed)) if fixed else (set(),set());base=Counter(x+y for x in a for y in b)
    f=Formula();end=T+d
    def can_one(x,y):
        if any((x-u)*(y-v)<=0 for u,v in fixed):return False
        delta=Counter(x+t for t in b);delta.update(u+y for u in a);delta[x+y]+=1
        return all(base[n]+m<=k for n,m in delta.items())
    aa=[i for i in range(end+1) if i not in a and all(base[i+y]<k for y in b)]
    bb={j for j in range(end+1) if j not in b and all(base[x+j]<k for x in a)}
    op=[]
    for x in aa:
        for y in range(max(0,x-d),min(end,x+d)+1):
            if y in bb and can_one(x,y):op.append((x,y,f.new()))
    ax=defaultdict(list);by=defaultdict(list)
    for i,(x,y,lit) in enumerate(op):
        ax[x].append(lit);by[y].append(lit)
        for n in range(i-1,-1,-1):
            u,v,m=op[n]
            if u<x-2*d:break
            if u==x or v>=y:f.add(-lit,-m)
    def member(ls):
        if len(ls)==1:return ls[0]
        h=f.new();f.add(-h,*ls)
        for m in ls:f.add(h,-m)
        return h
    A={x:True for x in a}|{x:member(ls) for x,ls in ax.items()}
    B={y:True for y in b}|{y:member(ls) for y,ls in by.items()}
    terms=defaultdict(list)
    for x,l in A.items():
        for y,m in B.items():terms[x+y].append(f.pair(l,m))
    for n in range(2*end+1):
        if n<=T:f.add(*terms[n])
        f.cap(terms[n],k)
    return f,len(op)
def certify(row,tag,store=False,secs=30):
    folder=ROOT/('evidence/certificates' if store else 'build/tmp')
    folder.mkdir(exist_ok=True,parents=True)
    cnf=folder/(tag+'.cnf');proof=folder/(tag+'.lrat')
    f,n=formula(row);f.write(cnf)
    def limit():
        import resource
        size=75*1024**2;resource.setrlimit(resource.RLIMIT_FSIZE,(size,size))
    try:
        ans=subprocess.run(['cadical','--plain','--lrat=true','--binary=false','--quiet',str(cnf),str(proof)],
                           capture_output=True,timeout=secs,preexec_fn=limit)
        status=ans.returncode
    except subprocess.TimeoutExpired:status=0
    res=dict(K=row['K'],d=row['d'],T=row['T'],ids=row['ids'],required=row['required'],
             status={20:'UNSAT',10:'SAT'}.get(status,'UNKNOWN'),atoms=n,vars=f.n,clauses=len(f.clauses))
    if status==20:
        num,deleted=verify(cnf,proof)
        res.update(checked_RUP=num,deleted=deleted,
                   cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest(),
                   lrat_sha256=hashlib.sha256(proof.read_bytes()).hexdigest())
    if store and status==20:
        (folder/(tag+'.json')).write_text(json.dumps(res,indent=1)+'\n')
    else:
        cnf.unlink(missing_ok=True);proof.unlink(missing_ok=True)
    return res
def run(seconds):
    until=time.monotonic()+seconds;out=ROOT/'evidence/cores_certified.jsonl';seen=set()
    if out.exists():seen={(r['K'],r['d'],*r['ids']) for r in map(json.loads,out.read_text().splitlines()) if r['status']=='UNSAT'}
    stored=set()
    for line in (ROOT/'evidence/rank_cores.jsonl').read_text().splitlines():
        r=json.loads(line);key=(r['K'],r['d'],*r['ids'])
        if key in seen or time.monotonic()+5>until:continue
        kind=key[:2];tag='core'+''.join(map(str,kind))
        keep=kind not in stored and not (ROOT/'evidence/certificates'/(tag+'.json')).exists()
        res=certify(r,tag if keep else 'core_trial',keep,min(30,int(until-time.monotonic())))
        if keep and res['status']=='UNSAT':stored.add(kind)
        with out.open('a') as fp:fp.write(json.dumps(res,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]))

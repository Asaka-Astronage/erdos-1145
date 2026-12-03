"""Independently verify candidate domains by hitting the supports of forbidden
(K+1)-tuples, then encode a global bound on deletion of incumbent rank pairs."""
import json,sys,subprocess,resource,hashlib
from itertools import combinations
from collections import defaultdict
from pathlib import Path
from checked_cores import Formula,verify
from core_search import seedpair,ROOT

def domain(k,d,t,h,p):
    old={q:i for i,q in enumerate(p)}
    base=defaultdict(list)
    for i,(a,_) in enumerate(p):
        for j,(_,b) in enumerate(p):base[a+b].append((1<<i)|(1<<j))
    def hitting(cs,budget):
        if not cs:return True
        if not budget:return False
        c=min(cs,key=int.bit_count)
        while c:
            bit=c&-c;c-=bit
            if hitting([x for x in cs if not x&bit],budget-1):return True
        return False
    for a in range(t+d+1):
        for b in range(max(0,a-d),min(t+d,a+d)+1):
            if (a,b) in old:yield a,b;continue
            remove=sum(1<<i for i,(u,v) in enumerate(p) if (a-u)*(b-v)<=0)
            budget=h-remove.bit_count()
            if budget<0:continue
            inc=defaultdict(list);inc[a+b].append(0)
            for i,(u,v) in enumerate(p):
                bit=1<<i
                if remove&bit:continue
                inc[a+v].append(bit);inc[u+b].append(bit)
            clauses=set()
            for n,m in inc.items():
                row=m+[bit for bit in base[n] if not bit&remove]
                for witness in combinations(row,k+1):
                    c=0
                    for bit in witness:c|=bit
                    clauses.add(c)
            if hitting(clauses,budget):yield a,b

def problem(k,d,t,h,p,atoms):
    f=Formula();x={a:f.new() for a in atoms};f.cap([-x[a] for a in p],h)
    ay=defaultdict(list);by=defaultdict(list)
    for j,(a,b) in enumerate(atoms):
        v=x[a,b];ay[a].append(v);by[b].append(v)
        for i in range(j-1,-1,-1):
            u,w=atoms[i]
            if u<a-2*d:break
            if a==u or w>=b:f.add(-v,-x[u,w])
    def membership(L):
        if len(L)==1:return L[0]
        v=f.new();f.add(-v,*L)
        for a in L:f.add(v,-a)
        return v
    A={a:membership(vs) for a,vs in ay.items()};B={b:membership(vs) for b,vs in by.items()}
    row=defaultdict(list)
    for a,v in A.items():
        for b,w in B.items():row[a+b].append(f.pair(v,w))
    for n in range(2*(t+d)+1):
        if n<=t:f.add(*row[n])
        f.cap(row[n],k)
    return f,x

def run(k,d,h,secs):
    seed,last=seedpair(k,d);t=last+1
    atoms=[tuple(map(int,l.split())) for l in (ROOT/'evidence'/f'domain{k}{d}_{h}.txt').read_text().splitlines()]
    assert atoms==list(domain(k,d,t,h,seed))
    f,lit=problem(k,d,t,h,seed,atoms)
    folder=ROOT/'evidence/certificates';folder.mkdir(exist_ok=True)
    tag=f'edit{k}{d}_{h}';cnf=folder/(tag+'.cnf');proof=folder/(tag+'.lrat')
    f.write(cnf);del f
    def limit():
        cap=100*1024**2;resource.setrlimit(resource.RLIMIT_FSIZE,(cap,cap))
    try: ans=subprocess.run(['cadical','--plain','--lrat=true','--binary=false','--quiet',cnf,proof],capture_output=True,text=True,timeout=secs,preexec_fn=limit)
    except subprocess.TimeoutExpired: ans=None
    r=dict(K=k,d=d,h=h,T=t,domain=len(atoms),status={10:'SAT',20:'UNSAT'}.get(ans.returncode if ans else 0,'UNKNOWN'))
    if r['status']=='UNSAT':
        r['checked_RUP'],r['deletions']=verify(cnf,proof)
        for file in (cnf,proof):r[file.suffix[1:]+'_sha256']=hashlib.sha256(file.read_bytes()).hexdigest()
    if r['status']=='SAT':
        positive={int(v) for l in ans.stdout.splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0}
        pairs=[p for p,l in lit.items() if l in positive];r['A']=[x for x,y in pairs];r['B']=[y for x,y in pairs]
        from complete_walk import check
        r['endpoint']=check(r);assert r['endpoint']>=t
    if r['status']!='UNSAT':cnf.unlink();proof.unlink(missing_ok=True)
    (folder/(tag+'.json')).write_text(json.dumps(r,indent=1)+'\n')
    print(r['status'],k,d,h,len(atoms),flush=True)
if __name__=='__main__':
    h,sec=map(int,sys.argv[1:3])
    for k,d in ((4,1),(4,2),(5,1)):run(k,d,h,sec)

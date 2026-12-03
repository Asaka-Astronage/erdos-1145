"""Build dual certificates in the prefix-conditioned pair LP for self-sums."""
import argparse
import gzip
import json
from pathlib import Path

def forced_rows(k,n,local,initial):
    # O(N^2) scans of individual diagonals. Each off-diagonal term uses
    # disjoint endpoints on a given diagonal.
    bits=dict(initial)
    steps=[]
    def emit(label,index,value):
        steps.append([label,index,value])
        if index is not None:
            bits[index]=value
    while True:
        previous=len(bits)
        for s in range((n if local else 2*n)+1):
            pairs=[(i,s-i) for i in range(max(0,s-n),(s+1)//2)]
            diag=s//2 if s%2==0 else None
            if s<=n:
                freepairs=[(i,j) for i,j in pairs if bits.get(i)!=0 and bits.get(j)!=0]
                free_diag=(diag is not None and bits.get(diag)!=0)
                eligible=len(freepairs)+free_diag
                if eligible<=1:
                    def cover(target):
                        picks=[(i if bits.get(i)==0 or j!=target and bits.get(j)!=0 else j) for i,j in pairs]
                        return ['cover',s,picks]
                    if not eligible:
                        emit(cover(None),None,None)
                        return bits,steps,True
                    candidates=(freepairs[0] if freepairs else [diag])
                    for i in candidates:
                        if i not in bits:
                            emit(cover(i),i,1)
            active=[i for i,j in pairs if bits.get(i)==bits.get(j)==1]
            has_diag=(k%2==0 and diag is not None)
            count=len(active)+(has_diag and bits.get(diag)==1)
            if count>k//2:
                emit(['cap',s,active],None,None)
                return bits,steps,True
            if count==k//2:
                if has_diag and diag not in bits:
                    emit(['cap',s,active],diag,0)
                for i,j in pairs:
                    for u,v in [(i,j),(j,i)]:
                        if bits.get(u)==1 and v not in bits:
                            emit(['cap',s,sorted(active+[i])],v,0)
        if len(bits)==previous:
            return bits,steps,False

def direct(k,n,local,fixed):
    import cal_lp
    rows,labels=[],[]
    def add(c,b,l):
        rows.append((c,b))
        labels.append(l)
    size=n+1
    prod={}
    for s in range((n if local else 2*n)+1):
        terms=list(range(max(0,s-n),(s+1)//2))
        for i in terms:
            j=s-i
            z=size
            size+=1
            prod[i,j]=z
            for c,b,t in [({z:-1},0,'z0'),({z:1,i:-1},0,'zi'),
                          ({z:1,j:-1},0,'zj'),({i:1,j:1,z:-1},1,'zm')]:
                add(c,b,[t,i,j])
        off={prod[i,s-i]:1 for i in terms}
        diag={s//2:1} if s%2==0 else {}
        if s<=n:
            add({i:-v for i,v in (off|diag).items()},-1,['covz',s])
        add(off|(diag if k%2==0 else {}),k//2,['capz',s])
    # Box inequalities as the leading rows for exact residual correction.
    rows=[({i:1},fixed.get(i,1)) for i in range(size)]+[({i:-1},-fixed.get(i,0)) for i in range(size)]+rows
    labels=[['hi',i] for i in range(size)]+[['lo',i] for i in range(size)]+labels
    res=cal_lp.solve(rows,size,[(None,None)]*size)
    if res.status==2:
        return None,lambda:cal_lp.farkas(rows,labels,size)
    if not res.success:
        raise RuntimeError(res.message)
    return res.x[:n+1],None

def build(k,n,local,*,engine='prop',cap=44):
    stats={'blocks':0,'max_index':-1,'max_depth':0,'prop':0,'lp':0}
    failed=[]
    def visit(fixed):
        bits,steps,empty=forced_rows(k,n,local,fixed)
        if empty:
            stats['prop']+=1
            return {'prop':steps}
        candidates=[i for i in range(min(n,cap)+1) if i not in bits]
        if engine=='lp' or not candidates:
            vals,cert=direct(k,n,local,bits)
            if cert is not None:
                stats['lp']+=1
                return {'prop':steps,'dual':cert()}
            if candidates:
                fractional=[i for i in candidates if 1e-6<vals[i]<1-1e-6]
                if fractional:candidates=fractional
            if not candidates:
                failed.append((fixed,vals))
                return None
        i=candidates[0]
        stats['blocks']+=1
        stats['max_index']=max(i,stats['max_index'])
        stats['max_depth']=max(len(fixed)+1,stats['max_depth'])
        left=visit(fixed|{i:0})
        if left is None:return None
        right=visit(fixed|{i:1})
        if right is None:return None
        return {'condition':i,'slices':[left,right]}
    tree=visit({})
    return tree,stats,failed

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--engine',choices=['prop','lp'],default='prop')
    p.add_argument('--cap',type=int,default=44)
    p.add_argument('--cases',type=int,nargs='+',default=range(1,6))
    p.add_argument('--save',action='store_true')
    args=p.parse_args()
    for k in args.cases:
        for local,n in enumerate([(1,5,11,46,60)[k-1],(1,6,13,56,70)[k-1]]):
            tree,stats,failed=build(k,n,bool(local),engine=args.engine,cap=args.cap)
            print(k,n,local,'cert' if tree else 'open',stats,flush=True)
            if args.save and tree:
                path=Path(__file__).parent/f'cal_{k}_{n}_{local}.json.gz'
                payload={'K':k,'N':n,'local':bool(local),'tree':tree,'stats':stats}
                path.write_bytes(gzip.compress(json.dumps(payload,separators=(',',':')).encode(),mtime=0))

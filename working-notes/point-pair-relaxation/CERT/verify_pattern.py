"""Verify a forbidden pattern with no prescribed absences or prescribed ranks."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
from pathlib import Path
import json

def check():
    v=json.loads(Path(__file__).with_name('pattern.json').read_text())
    if (v['K'],v['d'],v['s'],v['T'])!=(4,1,0,367):raise ValueError('parameters')
    T=v['T']
    def counts(es):return Counter(a+b for a,_ in es for _,b in es)
    def chain(es):
        es=sorted(es)
        return all(a<c and b<d for (a,b),(c,d) in zip(es,es[1:]))
    def possible(es):
        return chain(es) and max(counts(es).values(),default=0)<=4
    class Case:
        def __init__(self,pre):
            self.pre=pre
            self.base=counts(pre)
            self.edges=[]
            self.arms=[]
            for a in range(T+2):
                for b in range(max(0,a-1),min(T+1,a+1)+1):
                    if min(a,b)>T:continue
                    extra=pre+[(a,b)]
                    if chain(extra):
                        count=counts(extra)
                        if max(count.values())<=4:
                            self.edges.append((a,b))
                            self.arms.append(count-self.base)
        @lru_cache(None)
        def can_pair(self,i,j):
            return possible(self.pre+[self.edges[i],self.edges[j]])
        def support(self,s):
            if not 0<=s<=T:raise ValueError('covered sum')
            if self.base[s]:return [frozenset()]
            opts=[frozenset([i]) for i,c in enumerate(self.arms) if c[s]]
            for j,(c,d) in enumerate(self.edges):
                for i in range(j):
                    a,b=self.edges[i]
                    if (a+d==s or b+c==s) and self.can_pair(i,j):
                        opts.append(frozenset([i,j]))
            return opts
    seed=list(map(tuple,v['pairs']))
    if not possible(seed) or not all(0<=a<=T+1 and 0<=b<=T+1 and abs(a-b)<=1 for a,b in seed):
        raise ValueError('seed')
    pre=seed.copy()
    for batch in v['steps']:
        case=Case(pre)
        extra=[]
        for s,edge in batch:
            e=tuple(edge)
            i=case.edges.index(e)
            opts=case.support(s)
            if not opts or not all(i in term for term in opts):raise ValueError('unforced edge')
            extra.append(e)
        pre+=extra
    if sorted(pre)!=sorted(map(tuple,v['core'])):raise ValueError('core')
    if v['contradiction']:
        t,*a=v['contradiction']
        if t=='hole' and not Case(pre).support(a[0]):return
        if t in ('cap','cross') and not possible(pre):return
        raise ValueError('terminal rule')
    if not possible(pre):raise ValueError('core already invalid')
    case=Case(pre)
    if case.edges!=list(map(tuple,v['edges'])):raise ValueError('residual edge set')
    m=len(case.edges);lhs=Counter();rhs=0
    for w,tag in v['dual']:
        t,*args=tag
        if type(w) is not int or w<=0:raise ValueError('weight')
        if t in ('lo','hi'):
            i,=args
            if not 0<=i<m:raise ValueError('box')
            c,b=({i:-1},0) if t=='lo' else ({i:1},1)
        elif t in ('clique','clash'):
            ids=args[0] if t=='clique' else args
            if len(ids)!=len(set(ids)) or any(not 0<=i<m for i in ids) or any(case.can_pair(i,j) for i,j in combinations(ids,2)):
                raise ValueError('incompatibility')
            c,b={i:1 for i in ids},1
        elif t=='cover':
            s,ids=args
            C=set(ids)
            if any(not 0<=i<m for i in C) or not all(C&term for term in case.support(s)):raise ValueError('cover')
            c,b={i:-1 for i in C},-1
        elif t in ('cap','double'):
            s,=args
            if not 0<=s<=2*(T+1):raise ValueError('cap sum')
            c={i:z[s] for i,z in enumerate(case.arms) if z[s]}
            b=4-case.base[s]
            if t=='double':c,b={i:1 for i,v in c.items() if v==2},b//2
        else:raise ValueError('unknown row')
        lhs.update({i:w*z for i,z in c.items()});rhs+=w*b
    if any(lhs.values()) or rhs>=0:raise ValueError('not a Farkas ray')
    lower=list(map(tuple,json.loads(Path(__file__).with_name('anchor_lower.json').read_text())))
    if not set(seed)<=set(lower) or not possible(lower) or not all(counts(lower)[s] for s in range(T)):
        raise ValueError('T=366 witness')
    print('positive pattern:',len(seed),'mandatory,',len(pre)-len(seed),'forced,',m,'remaining,',
          len(v['dual']),'rows; 0 <=',rhs,'; T=366 attained')

if __name__=='__main__':
    check()

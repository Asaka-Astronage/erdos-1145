"""Recurrent positive-output transitions for the width-two block templates."""
from collections import Counter,deque
from itertools import combinations_with_replacement
from pathlib import Path
import json,sys
from block_batch import ROOT,OLD,cliques
TYPES=json.loads((OLD/"evidence/shapegraph2.json").read_text())["types"]
def kernel(i,j):
    a,b=TYPES[i];c,d=TYPES[j]
    w=Counter(x+y for x in a for y in d)
    w.update(x+y for x in c for y in b)
    return w
def build(c,cap=4):
    pairs=list(combinations_with_replacement(c,2))
    ws=[kernel(*p) for p in pairs]
    width=max(max(w)-min(w)+1 for w in ws)
    prof=[tuple(w[min(w)+k] for k in range(width)) for w in ws]
    # Produce every admissible simultaneous launch multiset, preserving its labels.
    zero=(0,)*width
    choices=[(zero,())]
    def add(s,p,begin):
        for j in range(begin,len(pairs)):
            v=tuple(x+y for x,y in zip(s,prof[j]))
            if max(v)<=cap:
                lab=p+(j,);choices.append((v,lab));add(v,lab,j)
    add(zero,(),0)
    idx={zero:0}; states=[zero]; es=[]
    for u,s in enumerate(states):
        for v,p in choices:
            f=tuple(x+y for x,y in zip(s,v))
            if max(f)>cap:continue
            nxt=f[1:]+(0,)
            if nxt not in idx:idx[nxt]=len(states);states.append(nxt)
            es.append((u,idx[nxt],f[0],p))
    return pairs,ws,states,es
def recurrent(n,edges):
    # iterative Kosaraju, no recursion depth dependency
    adj=[[] for _ in range(n)];radj=[[] for _ in range(n)]
    for u,v,y,p in edges:
        if y:adj[u].append(v);radj[v].append(u)
    seen=set();finish=[]
    for u in range(n):
        if u in seen:continue
        seen.add(u);stack=[(u,iter(adj[u]))]
        while stack:
            v,it=stack[-1]
            w=next(it,None)
            if w is None:finish.append(v);stack.pop()
            elif w not in seen:seen.add(w);stack.append((w,iter(adj[w])))
    comp={}
    for a in reversed(finish):
        if a in comp:continue
        comp[a]=a;stack=[a]
        while stack:
            v=stack.pop()
            for w in radj[v]:
                if w not in comp:comp[w]=a;stack.append(w)
    return [e for e in edges if e[2] and comp[e[0]]==comp[e[1]]]
def record(c):
    pairs,ws,ss,es=build(c);rec=recurrent(len(ss),es)
    doubles=[i for i in c if any(lab.count(pairs.index((i,i)))>=2 for _,_,_,lab in rec)]
    return dict(types=c,states=len(ss),positive_edges=sum(y>0 for _,_,y,_ in es),
                recurrent_edges=len(rec),can_double=doubles)
if __name__=='__main__':
    r=[]
    for c in cliques():
        r.append(record(c))
        print(r[-1],flush=True)
    (ROOT/'evidence/packet_cycles.json').write_text(json.dumps(r,indent=1)+'\n')

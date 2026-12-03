"""Component shapes for the graph joining consecutive ranks adjacent on either side."""
from itertools import permutations,combinations_with_replacement
from collections import Counter
import json
from pathlib import Path

def components(d):
    types=set()
    for size in range(2,2*d+2):
        for e in permutations(range(-d,d+1),size):
            a=[0]
            for x,y in zip(e,e[1:]):a.append(a[-1]+1+max(x-y,0))
            b=[x+v for x,v in zip(a,e)]
            if len({x+y for x in a for y in b})==len(e)**2:types.add((tuple(a),tuple(b)))
    return sorted(types,key=lambda t:(len(t[0]),t))
def kernel(t,u):
    a,b=t;c,d=u
    w=Counter(x+y for x in a for y in d);w.update(x+y for x in c for y in b);return w
def max_cliques(edges,n):
    adj=[set() for _ in range(n)]
    for i,j in edges:adj[i].add(j);adj[j].add(i)
    def go(R,P,X):
        if not (P or X):yield tuple(sorted(R));return
        pivot=max(P|X,key=lambda v:len(P&adj[v]))
        for v in tuple(P-adj[pivot]):
            yield from go(R|{v},P&adj[v],X&adj[v])
            P.discard(v);X.add(v)
    yield from go(set(),set(range(n)),set())
if __name__=='__main__':
    for d in (1,2):
        ts=components(d);n=len(ts)
        compatible=[(i,j) for i,j in combinations_with_replacement(range(n),2) if i!=j and max(kernel(ts[i],ts[j]).values())<=2]
        cliques=list(max_cliques(compatible,n))
        o=dict(width=d,types=ts,size_hist=dict(Counter(len(t[0]) for t in ts)),compatible=compatible,
               maximal_compatible=cliques,clique_hist=dict(sorted(Counter(map(len,cliques)).items())))
        Path('evidence/shapegraph'+str(d)+'.json').write_text(json.dumps(o,separators=(',',':'))+'\n')
        print(d,n,len(compatible),len(cliques),o['clique_hist'])

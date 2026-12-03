"""Valid support rows under positive matched-edge assumptions. No prefix bits."""
from collections import Counter,defaultdict
from itertools import combinations

def sums(pre):
    return Counter(a+b for a,_ in pre for _,b in pre)

def universe(pre,n):
    fixed=sums(pre)
    edges=[];weights=[]
    for x in range(n+2):
        for y in range(max(0,x-1),min(n+1,x+1)+1):
            if min(x,y)>n or any((x-a)*(y-b)<=0 for a,b in pre):continue
            base=Counter([x+y]+[x+b for _,b in pre]+[a+y for a,_ in pre])
            if all(fixed[s]+v<=4 for s,v in base.items()):
                edges.append((x,y));weights.append(base)
    return fixed,edges,weights

def simultaneous(fixed,edges,weights,i,j):
    a,b=edges[i];c,d=edges[j]
    if (a-c)*(b-d)<=0:return False
    cross=Counter([a+d,c+b])
    relevant=cross.keys()|(weights[i].keys()&weights[j].keys())
    return all(fixed[s]+weights[i][s]+weights[j][s]+cross[s]<=4 for s in relevant)

def options(pre,n):
    fixed,edges,weights=universe(pre,n)
    holes={s:[] for s in range(n+1) if fixed[s]==0}
    for i,cs in enumerate(weights):
        for s in cs.keys()&holes.keys():
            holes[s].append((i,))
    for j,(c,d) in enumerate(edges):
        for i in range(j):
            a,b=edges[i]
            needed=set((a+d,b+c))&holes.keys()
            if needed and simultaneous(fixed,edges,weights,i,j):
                for s in needed:holes[s].append((i,j))
    return edges,holes

def closure(pre,n):
    fixed=list(map(tuple,pre))
    steps=[]
    while True:
        edges,holes=options(fixed,n)
        changes={}
        for s,terms in holes.items():
            if not terms:return fixed,steps,('hole',s)
            for j in set(terms[0]).intersection(*terms[1:]):
                changes.setdefault(edges[j],s)
        if not changes:return sorted(fixed),steps,None
        # Each addition was logically forced. A conflict between additions
        # is already a terminal integer inequality in its own right.
        new=fixed+list(changes)
        steps.append([[s,list(e)] for e,s in sorted(changes.items())])
        if any((x-a)*(y-b)<=0 for (x,y),(a,b) in combinations(new,2)):
            return new,steps,('cross',)
        if max(sums(new).values())>4:return new,steps,('cap',)
        fixed=sorted(new)

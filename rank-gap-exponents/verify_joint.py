"""Independent exact enumeration, including the outer-type forced hole and all zero-output edges."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
import json
from pathlib import Path

A=(0,1);L=(-1,1);R=(0,2);O=(-1,2)
T=[(A,L),(A,R),(L,A),(R,A),(A,O),(O,A)]

def profile(i,j):
    a,b=T[i];c,d=T[j]
    vals=[x+y for x,y in product(a,d)]+[x+y for x,y in product(c,b)]
    return Counter(vals)

def verify():
    for es in product((-1,0,1),repeat=3):
        a=[0]
        for e,f in zip(es,es[1:]):a.append(a[-1]+1+max(e-f,0))
        b=[x+e for x,e in zip(a,es)]
        assert len({x+y for x in a for y in b})<9
    all_profiles=[profile(i,j) for i,j in combinations_with_replacement(range(6),2)]
    for z in (4,5):
        occupied=profile(z,z)
        assert sorted(occupied)==[-1,0,2,3]
        for weights in all_profiles:
            for h in weights:
                shift=1-h
                assert any(x+shift in occupied for x in weights)
    data=json.loads(Path(__file__).with_name('joint4.json').read_text())
    assert [(tuple(a),tuple(b)) for a,b in data['types']]==T[:4]
    cert,=data['certs'];assert cert['den']==5
    profiles=set();ids={}
    for i,j in combinations_with_replacement(range(4),2):
        counts=profile(i,j);w=tuple(counts[x] for x in range(min(counts),max(counts)+1));profiles.add(w);ids[i,j]=w
    profiles=sorted(profiles);assert profiles==list(map(tuple,data['profiles']))
    assert len(data['states'])==len(cert['H']);H=dict(zip(map(tuple,data['states']),cert['H']));assert len(H)==54 and (0,0,0,0) in H
    edges=zero=penalty=0
    for st,h in H.items():
        for m in range(5):
            for js in combinations_with_replacement(range(len(profiles)),m):
                load=list(st)+[0]
                for j in js:
                    for k,v in enumerate(profiles[j]):load[k]+=v
                if max(load)>4:continue
                dst=tuple(load[1:]);assert dst in H
                y=load[0];deficit=5*(5*y-12)**2-cert['L']*y-sum(cert['B'][j] for j in js)-h+H[dst]
                if y:
                    assert deficit<=0
                    edges+=1
                else:
                    penalty=max(penalty,deficit)
                    zero+=1
    assert (edges,zero,penalty)==(121,4,720)
    diff=[Counter(a-b for a,b in product(P,Q)) for P,Q in T[:4]]
    matrix=[[250*sum(x*diff[j][h] for h,x in diff[i].items())-8*cert['L']-cert['B'][profiles.index(ids[min(i,j),max(i,j)])] for j in range(4)] for i in range(4)]
    diag=[]
    for v in [(1,1,1,1),(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)]:
        mv=[sum(a*b for a,b in zip(row,v)) for row in matrix];assert all(x==s*mv[0] for x,s in zip(mv,v));diag.append(mv[0]);assert mv[0]>0
    assert diag==[90,694,626,30]
    return dict(three_rank_words=27,outer_tests=2*len(all_profiles),states=len(H),positive_edges=edges,zero_edges=zero,penalty=penalty,matrix=matrix,eigenvalues=diag,variance_gap=str(Fraction(90,4*40*25)))
if __name__=='__main__':print(json.dumps(verify()))

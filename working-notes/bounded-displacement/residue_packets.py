"""Exact cycle counts arising from specified distributions of actual origin residues."""
import json
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
from block_batch import cliques,ROOT
from packet_cycles import kernel,TYPES

def conv(p,r,q):
    out=Counter()
    for a,x in p.items():
        for b,y in r.items():out[(a+b)%q]+=x*y
    return out

def evaluate(i,j,q,P,Q,wi,wj):
    # P,Q are integer mass functions of total wi*D,wj*D at scale D.
    p=sum(P.values());r=sum(Q.values())
    pieces=[(i,i,conv(P,P,q),F(wi**2,p*p)),(i,j,conv(P,Q,q),F(2*wi*wj,p*r)),
            (j,j,conv(Q,Q,q),F(wj**2,r*r))]
    y=[0]*q
    for a,b,row,factor in pieces:
        for x,m in row.items():
            n=m*factor
            if n.denominator!=1:return
            for h,k in kernel(a,b).items():y[(x+h)%q]+=int(n)*k
    if min(y)<1 or max(y)>4:return
    mu=F(sum(y),q);v=F(sum(k*k for k in y),q)-mu**2
    diff=Counter()
    for label,w in ((i,wi),(j,wj)):
        a,b=TYPES[label]
        for u in a:
            for z in b:diff[u-z]+=w
    s=F(sum(x*x for x in diff.values()),4*(wi+wj)**2)
    return dict(types=[i,j],q=q,weights=[wi,wj],residues=[dict(P),dict(Q)],y=y,
                mean=str(mu),variance=str(v),required=str(s),slack=str(v/mu-s))

def scan():
    results=[]
    # First open case with one type uniform on the subgroup of order four.
    for c in cliques():
        trials=covered=passing=0;best=None
        for i,j in permutations(c,2):
            for q in range(20,73,4):
                H={v*q//4:1 for v in range(4)}
                for z in range(q//4):
                    trials+=1
                    rec=evaluate(i,j,q,H,{z:1},2,1)
                    if rec:
                        covered+=1
                        slack=F(rec['slack']);passing+=slack>=0
                        if best is None or slack>F(best['slack']):best=rec
        results.append(dict(clique=c,trials=trials,covered=covered,passing=passing,best=best))
    return results
if __name__=='__main__':
    rows=scan()
    (ROOT/'evidence/residue_21.json').write_text(json.dumps(rows,indent=1)+'\n')
    for r in rows:print(r['clique'],r['trials'],r['covered'],r['passing'],r['best'] and r['best']['slack'])

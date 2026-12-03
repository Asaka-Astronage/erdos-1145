"""Check the exact row identities used to discard the last two-type cases."""
from pathlib import Path
from collections import Counter
import json
from two_rows import rows,survive
from block_batch import ROOT,cliques
from itertools import combinations
def classify(rs):
    for r in rs:
        if sorted((i,c) for i,h,c in r)==[(0,1),(1,2),(2,1)]:
            h=[next(s for i,s,c in r if i==j) for j in range(3)]
            if h[0]+h[2]==2*h[1]:return 'square'
    signatures=[sorted((i,c) for i,h,c in r) for r in rs]
    if [(0,1),(2,1)] in signatures:
        if [(0,1),(1,2)] in signatures and [(1,2),(2,1)] in signatures:return 'two_even_products'
        if [(1,2)] in signatures:return 'self_sum_and_double_mixed'
    return None
def main():
    records=[]
    for i,j in sorted({p for c in cliques() for p in combinations(c,2)}):
        for q in range(5,17):
            for z in range(q):
                if not survive(i,j,q,z):continue
                rs=rows(i,j,q,z);reason=classify(rs);assert reason is not None
                records.append(dict(types=[i,j],q=q,residue=z,rows=rs,reason=reason))
    (ROOT/'evidence/quotient_proofs.json').write_text(json.dumps(records,indent=1)+'\n')
    print(Counter((r['q'],r['reason']) for r in records))
if __name__=='__main__':main()

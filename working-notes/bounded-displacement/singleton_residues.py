"""Quotient rows for ordinary colored ranks with displacement -1,0,1."""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import json
def row_polys(classes,q):
    R=[Counter() for _ in range(q)]
    for i,(r,e) in enumerate(classes):
        for j,(s,f) in enumerate(classes):
            carry,rem=divmod(r+s+f,q)
            R[rem][(min(i,j),max(i,j),carry)]+=1
    return R
def square(row):
    # When a singleton-rank self term is present, its Laurent coefficient is a monomial.
    diag={i:h for (i,j,h),v in row.items() if i==j and v==1}
    if not diag:return False
    if len({h%2 for h in diag.values()})>1:return False
    R=Counter((min(i,j),max(i,j),(x+y)//2) for i,x in diag.items() for j,y in diag.items())
    return R==row
def elementary(R,k=4):
    if not all(R):return 'uncovered'
    if any(square(r) for r in R):return 'self square'
    return ''
def main():
    out=[]
    for q in range(2,10):
        for size in (1,2,3):
            for es in combinations((-1,0,1),size):
                for rr in product(range(q),repeat=size-1):
                    rs=(0,*rr);classes=list(zip(rs,es));R=row_polys(classes,q);reason=elementary(R)
                    out.append(dict(q=q,rs=rs,es=es,reason=reason,rows=[[*map(list,r.items())] for r in R]))
    path=Path('evidence/singleton_residues.json');path.write_text(json.dumps(out,separators=(',',':'))+'\n')
    for q in range(2,10):
        v=[r for r in out if r['q']==q and not r['reason']]
        print(q,len(v),[(r['es'],r['rs']) for r in v[:8]])
if __name__=='__main__':main()

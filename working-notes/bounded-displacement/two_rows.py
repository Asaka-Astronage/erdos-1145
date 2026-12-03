"""Compute quotient formulas and surviving two-type origin arrangements directly."""
from itertools import combinations
from collections import Counter
from block_batch import cliques
from packet_cycles import kernel

def rows(i,j,q,z):
    cols=[(kernel(i,i),0,2),(kernel(i,j),z,1),(kernel(j,j),2*z,2)]
    return [[(c,-((s+h)//q),m//div) for c,(w,s,div) in enumerate(cols)
              for h,m in sorted(w.items()) if (s+h)%q==n] for n in range(q)]
def survive(i,j,q,z):
    rs=rows(i,j,q,z)
    if not all(rs):return False
    if q>=7 and any(len(r)==1 and r[0][0]!=1 for r in rs):return False
    for k,base in ((i,0),(j,2*z)):
        sat={h+base for h in kernel(k,k)}
        for n in range(min(sat)-12,max(sat)+13):
            if n in sat:continue
            ok=False
            for w,origin in ((kernel(i,i),0),(kernel(i,j),z),(kernel(j,j),2*z)):
                for h in w:
                    shift=n-h
                    if (shift-origin)%q==0 and all(shift+x not in sat for x in w):ok=True
            if not ok:return False
    return True
if __name__=='__main__':
    import json
    from pathlib import Path
    out=[]
    for i,j in sorted({p for c in cliques() for p in combinations(c,2)}):
        for q in range(5,17):
            for z in range(q):
                if not survive(i,j,q,z):continue
                r=rows(i,j,q,z)
                rec=dict(i=i,j=j,q=q,z=z,rows=r)
                out.append(rec)
                print(i,j,q,z, [[(v[0],v[2]) for v in row] for row in r])
    Path('evidence/two_rows.json').write_text(json.dumps(out,indent=1)+'\n')

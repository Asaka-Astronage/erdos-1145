"""Exact incidences in all affine graph directions and the large certified lower bound."""
from collections import Counter
from itertools import combinations
from math import comb,isqrt
import json

def max_graph(points,q,slopes):
    result=2
    for m in slopes:
        chart=[(y,x) if m==q else ((x+m*y)%q,y) for x,y in points]
        triples=Counter()
        for (x0,y0),(x1,y1),(x2,y2) in combinations(chart,3):
            if x0==x1 or x1==x2 or x2==x0:continue
            s01=(y1-y0)*pow(x1-x0,-1,q)%q
            s12=(y2-y1)*pow(x2-x1,-1,q)%q
            a=(s12-s01)*pow(x2-x0,-1,q)%q
            b=(s01-a*(x0+x1))%q
            triples[(a,b,(y0-a*x0*x0-b*x0)%q)]+=1
        if triples:
            top=max(triples.values());k=3
            while comb(k,3)<top:k+=1
            assert comb(k,3)==top
            result=max(result,k)
    return result

def explicit():
    from verify_fiber import verify
    o=json.load(open('standard_certificate.json'));verify(o);r=o['record']
    p,q,c=r['p'],r['q'],r['c'];delta=q-c*p
    lo,hi=0,1
    while hi**3<p:hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3>=p:hi=mid
        else:lo=mid
    H=hi; boxes=(p+H-1)//H
    pairs=4*H*(H+2)
    noninvariant=(boxes+isqrt(boxes*boxes+8*boxes*pairs))//2
    invariant=4*(isqrt(p)+1)+4*H+8
    T=max(noninvariant,invariant)
    emin=-((delta*(p-1)+c*(q-1))//q);emax=c*(p-1)//q
    cap=(emax-emin+1)*T
    print('large','H',H,'boxes',boxes,'T',T,'carry_range',(emin,emax),
          'charts_raw_at_least',(p+cap-1)//cap,'translated_at_least',(p+2*cap-1)//(2*cap))

if __name__=='__main__':
    for p,q in ((11,43),(17,67),(23,89),(41,163)):
        points=[((x+p*(x*x%p))%q,(x+p*(x*x%p))//q) for x in range(p)]
        slopes=range(q+1) if p<=23 else (0,)
        cap=max_graph(points,q,slopes)
        print(p,q,'directions',len(slopes),'max_in_one_graph',cap,'charts_at_least',(p+cap-1)//cap)
    explicit()

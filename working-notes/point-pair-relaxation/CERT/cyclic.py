"""Integrate a family of ordinary integer points into the cyclic moment model."""
from collections import Counter

def check():
    for p in [19,29,43,53,101]:
        q=p*p
        slopes=[1,3*pow(2,-1,p)%p,3*pow(4,-1,p)%p]
        if pow(2,(p-1)//2,p)!=p-1:raise ValueError('wrong quadratic character')
        d0={x+p*(a*x*x%p) for x in range(p) for a in slopes}
        points=d0|{(v-p)%q for v in d0}
        real=Counter(x+y for x in points for y in points)
        r=[real[i]+real[i+q] for i in range(q)]
        if not (min(r)>=1 and max(r)<=144):raise ValueError('cyclic failure')
        hole=next((i for i in range(q) if not real[i]),None)
        if hole is None:raise ValueError('this representative has no hole')
        print('cyclic family',q,'points',len(points),'range',min(r),max(r),'first line hole',hole)

if __name__=='__main__':
    check()

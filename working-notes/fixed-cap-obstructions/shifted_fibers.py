"""Horizontal sums with both parabola arguments centred at half their own prime."""
import json
from collections import Counter,defaultdict
from pathlib import Path
from math import prod
from inverse_fiber import solve_linear_square, inverse, OLD
from fiber_search import trial

def exact_shift(p,q,c,h,a,e,v,fs):
    D=c*p+q
    # The terms quadratic and linear in x are enclosed separately on [0,p-1].
    delta=q-c*p
    den=p*q
    quad=delta*(p-1)**2
    lin=(2*c*h-a*q)*p*(p-1)
    off=-c*p*h*h
    lo=(min(0,quad)+min(0,lin)+off-den)//den+1
    hi=(max(0,quad)+max(0,lin)+off+c*den-1)//den
    hits=set()
    tests=0
    B=2*h+p*a
    modulus=8*D
    for H in range(v,p+q-1,e):
        for j in range(lo,hi+1):
            tests+=1
            disc=B*B-8*(h*h-H-p*j)
            # Recover all roots of y^2; x follows from 4x = y+B mod 8D.
            roots=solve_linear_square(1,disc,modulus,[2,2,2]+fs,modulus+1)
            for y in roots:
                if (y+B)%4:continue
                x=(y+B)//4%(2*D)
                if 0<=x<p and x*x%p+(h-x)**2%q==H:hits.add(x)
    return sorted(hits),tests

def small():
    for p,q,c in [(5,7,1),(7,11,2),(11,43,4),(19,31,2),(31,127,4)]:
        fs=trial(c*p+q);e=p+3
        for h in range(q):
            a=(2*c*h+q//2)//q
            bins=[[] for _ in range(e)]
            for x in range(p):bins[(x*x%p+(h-x)**2%q)%e].append(x)
            for v,s in enumerate(bins):
                got,_=exact_shift(p,q,c,h,a,e,v,fs)
                assert got==s

def main():
    small()
    print('all small horizontal sums and vertical residues checked',flush=True)
    for t in (79,85,139,154,205,242,316,611):
        if t==79:
            r=json.loads((OLD/'standard_certificate.json').read_text())['record']
            xs,_=inverse(r['p'],r['q'],r['c'],1,3**t,r['v'],r['factors'])
        else:
            r=json.loads(Path(f'fiber_{t}.json').read_text());xs=r['x']
        p,q,c=r['p'],r['q'],r['c'];e=3**t
        best=-1
        for shift in sorted(range(-95,96,2),key=lambda x:(abs(x),x)):
            u=(p+shift)//2;w=(q+shift)//2;h=u+w
            bins=defaultdict(list)
            for z in set(xs)|{-x for x in xs}:
                x=u+z;y=w-z
                if 0<=x<p and 0<=y<q:bins[(x*x%p+y*y%q)%e].append(x)
            v=max(bins,key=lambda y:(len(bins[y]),-y))
            if len(bins[v])>best:best=len(bins[v]);opt=(shift,h,v,sorted(bins[v]))
        shift,h,v,zs=opt
        it=dict(t=t,s=r['s'],p=p,q=q,c=c,shift=shift,h=h,v=v,x=zs,reflected=best)
        if 'factors' in r:
            a=(2*c*h+q//2)//q
            full,tests=exact_shift(p,q,c,h,a,e,v,r['factors'])
            assert set(zs)<=set(full)
            it.update(x=full,exact=len(full),tests=tests,a=a)
        assert all(0<=x<p and 0<=h-x<q and (x*x%p+(h-x)**2%q)%e==v for x in it['x'])
        print(t,'shift',shift,'seed',best,'exact' if 'exact' in it else 'at_least',len(it['x']),it.get('tests',''),flush=True)
        Path(f'shifted_{t}.json').write_text(json.dumps(it,separators=(',',':'))+'\n')
if __name__=='__main__':main()

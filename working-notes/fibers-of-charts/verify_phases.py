"""Verify finite witnesses and the rational inequalities for their phase intervals."""
from fractions import Fraction
from pathlib import Path
import json
import sys
from verify_fiber import composite_witness, prime_ok, inverse

def check(t,h):
    name=f'complete_phase_{t}_{h}.json'
    path=Path(name)
    if not path.exists(): path=Path(f'phase_{t}_{h}.json')
    o=json.loads(path.read_text());r=o['record']
    assert (r['t'],r['high'])==(t,h)
    known={2}
    bounds=[]
    for exponent,n,stored in [(t,r['p'],r['ae']),(t+3,r['q'],r['af'])]:
        three=3**exponent
        assert stored==three.bit_length()-1+h
        cap=min(2**stored,three)
        assert cap//2<n<=cap
        prime_ok(n,o['lucas'],known)
        assert all(composite_witness(v,o['composite'][str(v)]) for v in range(n+1,cap+1))
        bounds.append(Fraction(2**three.bit_length(),three))
    xs=r['x'];assert len(set(xs))==len(xs)==r['F_lower']
    assert all(0<x<r['p'] and (x*x%r['p']+x*x%r['q'])%3**t==r['v'] for x in xs)
    if '--exact' in sys.argv and 'exact' in o:
        for f in set(r['factors']):prime_ok(f,o['lucas'],known)
        ans,H,J=inverse(r['p'],r['q'],r['c'],3**t,r['v'],r['factors'])
        assert ans==sorted(xs) and (H,J)==(o['exact']['hs'],o['exact']['js'])
    end=max(bounds) if h else min(bounds)
    print(t,h,len(xs),'threshold',float(end))
    return len(xs),end

if __name__=='__main__':
    n0,lo=check(103,0);n1,hi=check(124,1)
    assert min(n0,n1)>=28 and hi<lo
    n2,lo1=check(61,0);n3,lo2=check(89,0);n4,hi2=check(131,1)
    assert min(n1,n2,n3,n4)>=32
    assert lo1**4>2 and lo2**8>2 and hi2**8<2**5
    print('odd-exponent coverage >= 28; infinitely often >= 32')

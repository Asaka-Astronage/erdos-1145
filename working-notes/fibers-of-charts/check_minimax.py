"""Check the four reported extrema/controls using independent big-integer convolutions."""
from math import isqrt
from model import stage,mixed_counts,short_count
import csv,sys

def verify(phases):
    aa=set();bb=set();same={};density=0
    for i,(m,ph) in enumerate(zip((7,19,53),phases)):
        a,b,X=stage(8,5,m,2*i,28,True,upper_phase=ph)
        assert not aa.intersection(a) and not bb.intersection(b)
        aa.update(a);bb.update(b)
        density=max(density,short_count(a,isqrt(X)),short_count(b,isqrt(X)))
        for h,v in enumerate(mixed_counts(a,b)):
            if v:same[h]=same.get(h,0)+v
    all_c=mixed_counts(sorted(aa),sorted(bb))
    assert sum(all_c)==len(aa)*len(bb)
    return [max(all_c),max(v-same.get(i,0) for i,v in enumerate(all_c)),max(same.values()),
            sum(x==0 for x in all_c[1960:59361]),max(abs(a-b) for a,b in zip(sorted(aa),sorted(bb))),density]

if __name__=='__main__':
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['phase1','phase2','phase3','total_peak','cross_peak','same_peak','holes','rank_max','sqrt_box_peak'])
    for phases,which,bound in [((0,0,0),0,750),((6,14,32),0,706),((1,3,46),0,774),((5,11,22),1,434)]:
        row=verify(phases);assert row[which]==bound and row[3]==0
        out.writerow(list(phases)+row)

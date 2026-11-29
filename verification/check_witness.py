"""Standalone verifier for an exported witness, without search-code imports."""
import collections,json,sys
for path in sys.argv[1:]:
    w=json.load(open(path));a=w['A'];b=w['B']
    assert all(type(x) is int and x>=0 for x in a+b)
    assert a==sorted(set(a)) and b==sorted(set(b)) and len(a)==len(b) and len(a)>0
    assert all(abs(x-y)<=w['d'] for x,y in zip(a,b))
    counts=collections.Counter(x+y for x in a for y in b)
    assert max(counts.values())<=w['K']
    t=w['s']
    while counts[t]:t+=1
    assert t-1==w['best']
    print(json.dumps(dict(file=path,ranks=len(a),pairs=sum(counts.values()),all_sum_max=max(counts.values()),
                          T=t-1,L=t-w['s'],positive_N=t+1,covered_hist=sorted(collections.Counter(counts[n] for n in range(w['s'],t)).items()))))

"""Search for a feasible colored-pair LP profile with a constant tail."""
from collections import Counter
import argparse
from fractions import Fraction
import json
from pathlib import Path

def witness():
    data=json.loads(Path(__file__).with_name('known_windows.json').read_text())
    return [tuple(edge) for edge in data[0]['pairs']]

def solve_tail(pairs,start,end,k=4,den=0):
    import cal_lp
    # p at each site start,...,end-1 and one tail coordinate for i>=end.
    size=end-start+1
    def col(t):return min(t,end)-start
    singles=Counter()
    doubles=Counter()
    for i,(a,b) in enumerate(pairs):
        singles[a+b]+=1
        for c,d in pairs[:i]:
            if a+d==b+c:
                doubles[a+d]+=1
            else:
                singles[a+d]+=1
                singles[b+c]+=1
    rows=[]
    for n in range(2*end+3):
        sc,dc=Counter(),Counter()
        for a,b in pairs:
            if a==b:
                if n-a>=start:dc[col(n-a)]+=1
            else:
                for t in [n-a,n-b]:
                    if t>=start:sc[col(t)]+=1
        if n%2==0 and n//2>=start:sc[col(n//2)]+=1
        s,d=singles[n],doubles[n]
        def make(c,b):rows.append((dict(c),b))
        counts=sc+dc
        make({i:-v for i,v in counts.items()},s+d-1)
        make(sc+dc+dc,k-s-2*d)
        if k%2==0:
            if s or not sc:
                make(dc,k//2-d-bool(s))
            else:
                for i in sc:make(dc+Counter([i]),k//2-d)
        else:
            make(dc,k//2-d)
    # Slight preference for a short simple description.
    if den:
        import numpy as np
        from scipy.optimize import milp,Bounds,LinearConstraint
        import warnings
        matrix=np.zeros((len(rows),size))
        for j,(row,_) in enumerate(rows):
            for i,v in row.items():matrix[j,i]=v
        rhs=np.array([b*den for _,b in rows])
        with warnings.catch_warnings():
            warnings.simplefilter('ignore',RuntimeWarning)
            res=milp(np.zeros(size),integrality=np.ones(size),bounds=Bounds(0,den//2),
                     constraints=LinearConstraint(matrix,-np.inf,rhs),
                     options={'time_limit':4,'threads':1})
        if res.x is None:return None
        vals=[Fraction(round(x),den) for x in res.x]
        if all(sum(c*vals[i] for i,c in row.items())<=b for row,b in rows):
            return {'pairs':pairs,'start':start,'end':end,'p':[str(x) for x in vals],'K':k}
        return 'rounding'
    res=cal_lp.solve(rows,size,[(0,.5)]*size,[1]*size)
    if not res.success:return None
    for bound in (64,1000,100000,10**8):
        vals=[Fraction(float(x)).limit_denominator(bound) for x in res.x]
        if all(sum(c*vals[i] for i,c in row.items())<=b for row,b in rows):
            return {'pairs':pairs,'start':start,'end':end,'p':[str(x) for x in vals],'K':k}
    return 'rounding'

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--lower',type=int,default=45)
    ap.add_argument('--upper',type=int,default=160)
    ap.add_argument('--end',type=int,default=160)
    ap.add_argument('--den',type=int,default=0)
    args=ap.parse_args()
    matched=witness()
    for start in range(args.lower,args.upper+1):
        if any(min(a,b)<start<=max(a,b) for a,b in matched):continue
        pairs=[(a,b) for a,b in matched if max(a,b)<start]
        sol=solve_tail(pairs,start,max(args.end,2*start),den=args.den)
        if isinstance(sol,dict):
            path=Path(__file__).parent/'tail.json'
            path.write_text(json.dumps(sol,indent=1)+'\n')
            print('found',start,len(pairs),sol['end'],sol['p'][-1],flush=True)
            break
        if start%10==0 or sol:print('tried',start,sol,flush=True)

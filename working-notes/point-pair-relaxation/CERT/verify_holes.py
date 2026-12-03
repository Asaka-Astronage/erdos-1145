"""Check unit Farkas weights for the specified sums, using exact recounts."""
from collections import Counter
import json
from pathlib import Path

def check():
    root=Path(__file__).parent
    for original in json.loads((root/'known_windows.json').read_text()):
        k,d,n=original['K'],original['d'],original['T']+1
        v=json.loads((root/f'hole_{k}_{d}.json').read_text())
        if (v['K'],v['d'],v['n'])!=(k,d,n):raise ValueError('instance')
        P=list(map(tuple,v['mandatory']))
        if len(P)!=len(set(P)) or not set(P)<=set(map(tuple,original['pairs'])):
            raise ValueError('mandatory pattern')
        def count(es):return Counter(a+b for a,_ in es for _,b in es)
        if max(count(P).values())>k or any(abs(a-b)>d for a,b in P):
            raise ValueError('mandatory cap or width')
        PA=set();PB=set()
        for x in range(n+d+1):
            for y in range(max(0,x-d),min(n+d,x+d)+1):
                if min(x,y)>n:continue
                # A genuine matching containing P and (x,y) restricts to this
                # finite chain. Further chosen edges only increase its counts.
                es=sorted(set(P)|{(x,y)})
                if not all(a<c and b<e for (a,b),(c,e) in zip(es,es[1:])):continue
                if max(count(es).values())<=k:
                    PA.add(x)
                    PB.add(y)
        if sorted(PA)!=v['A_possible'] or sorted(PB)!=v['B_possible']:
            raise ValueError('projection certificate')
        # The covered-sum row is -sum Y_x <= -1. Each row below bounds
        # Y_x by the impossible endpoint on A, or, when necessary, on B.
        lhs=Counter({x:-1 for x in range(n+1)})
        by_side=Counter()
        for x in range(n+1):
            if x not in PA:by_side['A']+=1
            elif n-x not in PB:by_side['B']+=1
            else:raise ValueError('sum survives')
            lhs[x]+=1
        if any(lhs.values()):raise ValueError('dual not canceled')
        print('required sum',n,'K,d =',k,d,'mandatory',len(P),'unit upper rows',
              by_side['A'],by_side['B'],'; 0 <= -1')

if __name__=='__main__':
    check()

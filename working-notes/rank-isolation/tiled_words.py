"""Quadratic late placement for words with equal parity in each two-letter tile."""
from collections import Counter
from math import isqrt
from itertools import product
import argparse,json
from pathlib import Path


def construct(word,K,start=None,allow_carry=False):
    if K<4 or not word or any(not 1<=v<=K for v in word):raise ValueError('invalid alphabet')
    w=list(word)
    if len(w)%2:w.append(1 if w[-1]%2 else 2)
    pairs=list(zip(w[::2],w[1::2]));m=len(pairs)
    if not allow_carry and any((x-y)%2 for x,y in pairs):raise ValueError('unequal tile parities')
    p=next(n for n in range(2*m+1,4*m+5) if all(n%j for j in range(2,isqrt(n)+1)))
    half=pow(2,-1,p);xs=[2*(4*p*(i*i%p)+(half*i)%p) for i in range(1,m+1)]
    ys=[2*j-x for j,x in enumerate(xs)];R=max(4,*map(abs,xs),*map(abs,ys))+4
    stride=8*R;labels=[]
    for phase in range(2):
        for layer in range(K//2):labels.append((phase,0,[j for j,row in enumerate(pairs) if row[phase]//2>layer]))
    labels.append((0,1,[j for j,row in enumerate(pairs) if row[0]%2]))
    if allow_carry:
        carry=0;loops=[];starts=[];inside=[]
        for value in w:
            residual=value-carry
            starts.append(residual%2);loops.append(residual//2)
            inside.append(value-carry);carry=starts[-1]
        if max(inside[::2])+max(starts[1::2])>K:
            raise ValueError('even boundary capacity exceeded')
        labels=[(phase,0,[j for j in range(m) if loops[2*j+phase]>layer])
                for phase in (0,1) for layer in range(K//2)]
        labels += [(phase,1,[j for j in range(m) if starts[2*j+phase]]) for phase in (0,1)]
    # p'^2-based Sidon tags keep the dependence on K polynomial as well.
    b=len(labels);q=next(n for n in range(max(3,b),2*b+3) if all(n%j for j in range(2,isqrt(n)+1)))
    tags=[2*q*j+j*j%q for j in range(b)];bound=16*((tags[-1]+2)*stride+R)
    if start is None:start=bound
    if start<bound:raise ValueError('insufficient start for this formula')
    ranks=[]
    for tag,(phase,e,indices) in zip(tags,labels):
        pos=start//8+tag*stride
        for j in indices:
            x=pos+xs[j];y=start-pos+ys[j]+phase;ranks.extend([(x,x),(y,y+e)])
    ranks.sort();return start,[x for x,y in ranks],[y for x,y in ranks]

def check(w,k,allow_carry=False):
    s,a,b=construct(w,k,allow_carry=allow_carry);assert len(a)==len(set(a)) and b==sorted(set(b)) and min(a+b)>0
    assert all(y-x in (0,1) for x,y in zip(a,b));assert all(y-x>=2 for side in (a,b) for x,y in zip(side,side[1:]))
    r=Counter(x+y for x in a for y in b);assert [r[s+j] for j in range(len(w))]==list(w) and max(r.values())<=k
    return dict(K=k,length=len(w),start=s,ranks=len(a),maximum=max(r.values()))
if __name__=='__main__':
    result=[]
    for k in (4,5,6):
        choices=[(x,y) for x,y in product(range(1,k+1),repeat=2) if x%2==y%2];n=0
        for a,b in product(choices,repeat=2):check(a+b,k);n+=1
        result.append(dict(K=k,all_length_four=n,long=check(tuple(x for pair in choices for x in pair)*2,k)))
    print(json.dumps(result))

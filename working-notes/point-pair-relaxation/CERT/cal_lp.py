"""Single-thread sparse LP and conversion of phase-I duals to integers."""
from collections import defaultdict
from fractions import Fraction
import warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix

def solve(rows, size, bounds, objective=None):
    ii, jj, vv, rhs = [], [], [], []
    for i, (coeff, b) in enumerate(rows):
        rhs.append(b)
        for j, v in coeff.items():
            if v:
                ii.append(i)
                jj.append(j)
                vv.append(v)
    mat = coo_matrix((vv, (ii,jj)), shape=(len(rhs),size)).tocsr()
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', OptimizeWarning)
        return linprog(np.zeros(size) if objective is None else objective,
                       A_ub=mat,b_ub=rhs,bounds=bounds,method='highs',
                       options={'threads':1})

def farkas(rows,labels,size):
    # phase I: minimize a common nonnegative rhs slack. The LP dual has
    # nonnegative row weights with zero left side.
    slack=size
    expanded=[(dict(list(c.items())+[(slack,-1)]),b) for c,b in rows]
    res=solve(expanded,size+1,[(None,None)]*size+[(0,None)],[0]*size+[1])
    if not res.success or res.fun<1e-9:raise ValueError('missing dual')
    selected=[(i,x) for i,x in enumerate(-res.ineqlin.marginals) if x>1e-12]
    for den in (1000,100000,10000000,1000000000):
        weights=[(i,Fraction(float(x)).limit_denominator(den)) for i,x in selected]
        coeff=defaultdict(Fraction)
        rhs=Fraction(0)
        for i,w in weights:
            c,b=rows[i]
            rhs+=w*b
            for j,v in c.items(): coeff[j]+=w*v
        # Use explicit box bounds to cancel any rational residual.
        for j,c in list(coeff.items()):
            if c:
                i=(size+j if c>0 else j)
                w=abs(c)
                weights.append((i,w))
                rhs+=w*rows[i][1]
        if rhs<0:
            from math import lcm,gcd
            weights=[(i,w) for i,w in weights if w]
            D=lcm(*(w.denominator for _,w in weights))
            ints=[(i,int(D*w)) for i,w in weights]
            g=gcd(*(w for _,w in ints))
            return [[w//g,labels[i]] for i,w in ints]
    raise ValueError('could not rationalize')

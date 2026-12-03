"""Exact cyclic occupation example for two width-two block types."""
from collections import Counter
from fractions import Fraction as F
import json
from shape_graph import kernel
t=[((0,1),(-2,1)),((-2,2),(0,1))]
n=15;y=[0]*n
for i,j,c in [(0,0,0),(1,1,11),(0,1,4),(0,1,9)]:
    for k,m in kernel(t[i],t[j]).items():y[(k+c)%n]+=m
diff=[Counter(a-b for a in p for b in q) for p,q in t]
s=sum(F((diff[0][h]+diff[1][h])**2,16) for h in set(diff[0])|set(diff[1]))
mu=F(sum(y),n);v=sum((z-mu)**2 for z in y)/n
assert min(y)==1 and max(y)==4 and s==F(5,8) and v/mu-s==F(7,60)
print(json.dumps(dict(types=t,period=n,levels=y,mean=str(mu),variance=str(v),
                      local_difference_bound=str(s),slack=str(v/mu-s))))

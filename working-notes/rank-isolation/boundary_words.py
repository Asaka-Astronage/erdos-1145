"""Independent tests of arbitrary one-spare-level words and the seam condition."""
import json
from itertools import product
from random import Random
from tiled_words import check
rng=Random(197)
results=[]
for k in (4,5,6):
    count=0;exact=0
    for word in product(range(1,k+1),repeat=4):
        try:check(word,k,True)
        except ValueError as error:
            assert str(error)=='even boundary capacity exceeded' and k in word
        else:
            count+=1;exact+=k in word
    long=check(tuple(rng.randrange(1,k) for _ in range(35)),k,True)
    results.append(dict(K=k,checked_length_four=count,including_top=exact,long=long))
print(json.dumps(results))

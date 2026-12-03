"""Recompute the winning group convolution from the group law and explicit point sets."""
from affine_model import correct
from itertools import product

def run():
    old=set()
    for p,coeff in [(5,(1,2,3,4)),(7,(1,3,5))]:
        curve={(x,a*x*x%p) for x,a in product(range(p),coeff)}
        product_set={low+high for low,high in product(curve,repeat=2)}
        labels=correct(product_set,p,2)
        old.update((p**4*(1+z)+c)%11**4 for z,c in product(range(2),labels))
    q=11;g=q*q
    add=[[((x%q+y%q)%q)+q*((x//q+y//q)%q) for y in range(g)] for x in range(g)]
    for lam,mask,classes,direction,want in [(1,0,4,0,381),(1,11,4,0,350),(5,94,11,0,343),(5,1697,11,4,342)]:
        curve={(x,lam*a*x*x%q) for x in range(q) for a in (1,2,5)}
        u={(a+q*b,c+q*((d+((mask>>(((a+direction*b)%q)%classes))&1))%q)) for (a,b),(c,d) in product(curve,repeat=2)}
        reps=[0]*(g*g)
        for n in old:
            lt,rt=add[n%g],add[n//g]
            for a,b in u:reps[lt[a]+g*rt[b]]+=1
        assert sum(reps)==len(old)*len(u) and max(reps)==want
        print('verified',len(old),len(u),lam,mask,max(reps),'mean_mass',sum(reps))
if __name__=='__main__':run()

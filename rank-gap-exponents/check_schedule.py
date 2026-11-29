"""Rational certificates for the logarithmic bounds and age cutoffs in schedule S.
Only elementary interval arithmetic is used. Each exponentiation encloses its
result by directed fixed-point rounding at every multiplication (no floats).
"""
from fractions import Fraction as Q

UNIT=10**85
def rounded(a,b):
    return (a//b,(a+b-1)//b)

def power_interval(z,n):
    a,b=rounded(z.numerator*UNIT,z.denominator)
    l=r=UNIT
    while n:
        if n&1:
            l=l*a//UNIT
            r=(r*b+UNIT-1)//UNIT
        a=a*a//UNIT
        b=(b*b+UNIT-1)//UNIT
        n//=2
    return Q(l,UNIT),Q(r,UNIT)

def cutoff(z,x):
    if x*UNIT<100:
        raise ValueError("cutoff below the chosen fixed-point resolution")
    upper=1
    while power_interval(z,upper)[1]>x:
        upper*=2
    lower=0
    while upper-lower>1:
        k=(lower+upper)//2
        a,b=power_interval(z,k)
        if b<=x:
            upper=k
        elif a>x:
            lower=k
        else:
            raise ValueError("increase fixed-point precision")
    assert power_interval(z,upper)[1]<=x<power_interval(z,upper-1)[0]
    return upper

def enclose_fixed(x,y,places=12):
    scale=10**places
    lo=x.numerator*scale//x.denominator
    hi=-(-y.numerator*scale//y.denominator)
    def fmt(n):
        return f"{n//scale}.{n%scale:0{places}d}"
    return fmt(lo),fmt(hi)

def solve(t):
    delta=Q(1,100*t);rho=1+delta;z=1/rho;b=8
    d,u,v,m,u0=[cutoff(z,x) for x in (Q(8,t),Q(6,t),Q(1,t**3),Q(1,t**6),Q(1,3*t))]
    assert b<d<u<u0<v<m and u0+v-2<m and u0+d-2<m
    dm,dp=power_interval(z,d);mm,mp=power_interval(z,m)
    am=2+t*z*(1-mp);ap=2+t*z*(1-mm)
    vm=t*(z**b-dp);vp=t*(z**b-dm)
    lm=(am-vp)/2;lp=(ap-vm)/2
    thm=(1-vp/(rho*am))/2;thp=(1-vm/(rho*ap))/2
    assert t+1 < am <= ap < t+2 and t-9 < vm <= vp < t
    assert Q(49,10)<lm<=lp<Q(52,10)
    assert lp+ap*delta/2<Q(53,10)<6*z-Q(1,t*t)
    assert 6*rho<7<t*dm/z**b
    assert (rho*ap-vm/2)*7/t<lm
    extra=7*t*delta*z**8/2-t*mp
    cost=(2*t+1)*delta+t*mp
    margin_upper=7*t*delta*z**8/2-(2*t+1)*delta-2*t*mm
    assert extra>3*t*delta>cost
    return [t,d-b,m,u,u0,*enclose_fixed(thm,thp),
            *enclose_fixed(extra-cost,margin_upper,8)]

if __name__=="__main__":
    print("T,r,m,U,U0,theta_lo,theta_hi,long_margin_floor,long_margin_ceil")
    for t in (100,101,128,256,1000,10000,1000000):
        print(*solve(t),sep=",")

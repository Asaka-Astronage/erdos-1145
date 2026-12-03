"""Rational check of the Cauchy-kernel dual, including a single unbranched cut."""
from fractions import Fraction as F
from math import isqrt

def sqrt_up(x,scale=10**9):
    a=isqrt(x.numerator*scale**2//x.denominator)
    y=F(a,scale)
    return y if y*y==x else F(a+1,scale)

def kernel_up(t,terms=2048,scale=10**13):
    # Majorize u_i^2 t^i on a fixed rational grid; the tail is at most
    # its first term divided by 1-t, since u_i is decreasing.
    v=scale
    total=0
    for i in range(terms):
        total+=v
        num=v*(2*i+1)**2*t.numerator
        den=(2*i+2)**2*t.denominator
        v=(num+den-1)//den
    return F(total,scale)+F(v,scale)/(1-t)

def dual_coefficients(a):
    # The Young slack is a square with nonnegative rational coefficient.
    # Compare the coefficients of x^2,xy,y^2 after multiplying by b(1-b).
    b=6-2*a
    if not 0<b<1:raise ValueError('Young weight')
    lhs=[(1-b)-b*(1-b),-2*b*(1-b),b-b*(1-b)]
    if lhs!=[(1-b)**2,-2*b*(1-b),b**2]:raise ValueError('Young identity')
    for j in range(6):
        slack=b*j+a*a-8+3*(j%2)+8*(j==0)-(j-a)**2
        if slack<0:raise ValueError('integer level')
    return b

def check():
    a=F(66,25);b=dual_coefficients(a)
    m=430;T=859;t=F(m-1,m)**2
    H=kernel_up(t)
    D=sqrt_up(5*(1-t)/(1+t))
    penalty=b/(1-b)*a*a*(1-t)*H*H
    margin=8-a*a-3*D-8*t**(T+1)-penalty
    if not (0<b<1 and margin>F(1,10000)):
        raise ValueError('fixed-window dual')
    print('branch-free kernel, (K,d,s,T)=(5,0,0,859), margin >',
          F(margin.numerator*10**6//margin.denominator,10**6))
    # Two finite, nonvacuous mixed-color cuts for the requested width.
    import json
    from pathlib import Path
    pre=json.loads(Path(__file__).with_name('product.json').read_text())['pairs']
    for T,m,floor in [(3072,1536,F(27,1000)),(4096,1920,F(17,250))]:
        t=F(m-1,m)**2
        H=kernel_up(t,terms=6000)
        D=sqrt_up(4*(1-t)/(1+t))
        value=(8-a*a-3*D-8*t**(T+1)-b/(1-b)*a*a*3*(1-t)*H*H)/(3+b)
        prefix_mass=(1-t)*sum(t**(i+l) for i,j in pre for k,l in pre if i-j!=k-l)
        if not (value>floor and prefix_mass>floor):
            raise ValueError('width-one finite cut')
        print('mixed-color mass (4,1,0,',T,') >',floor,'; explicit law passes')
    # For every s, m=max(8192,32(s+1)), T=2m.
    # x=1/(1-t)>=4096, (1+(log x)/3)^2/x is decreasing on x>=1.
    # log(2)<7/10 follows by truncating exp(7/10).
    z=F(7,10)
    if 1+z+z*z/2+z**3/6+z**4/24<=2:raise ValueError('log 2')
    a=F(8,3);b=dual_coefficients(a)
    Hterm=(1+12*z/3)**2/4096
    D=sqrt_up(F(10,8192)) # drops the factor 1+t
    holes=F(1,16)+F(3,8)**4
    if not 8-a*a-3*D-8*holes-b/(1-b)*a*a*Hterm>0:
        raise ValueError('arbitrary-start dual')
    print('branch-free d=0 window T=max(16384,64(s+1))')
    # All dyadic scales satisfying FORMULATION §5
    if F(7,4)-F(5,40)-F(1,1600)-F(8,120)-F(3,300)<=4*F(3,8):
        raise ValueError('large-scale cut')
    if F(10,2**20)>=F(1,300)**2:raise ValueError('diagonal')
    print('dyadic mixed-color cut L > 3/8')

if __name__=='__main__':
    check()

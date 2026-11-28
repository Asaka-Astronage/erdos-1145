#!/usr/bin/env python3
"""Check the literal #1145 construction and its arithmetic with integers only."""
from collections import Counter
from itertools import product
from math import gcd, isqrt
import random

K = 48
S = 4**K
PERIOD = 4*S
T = 20*PERIOD
C = 1000*T
W0 = 1001
FIRST = W0*W0
RNG = random.Random(1145)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def balanced_digits(value, places):
    """Test the signed 4-adic digits 0, 1, -1 modulo 4**places."""
    value %= 4**places
    for _ in range(places):
        r = value % 4
        if r == 2:
            return False
        value = (value - (r if r < 2 else -1)) // 4
    return True


def forbidden(value, places=K):
    modulus = 4**places
    value %= modulus
    if balanced_digits(value, places):
        return True
    return value % 2 == 0 and (
        balanced_digits(value//2, places)
        or balanced_digits((value+modulus)//2, places)
    )


def permitted(h):
    if forbidden(h) or forbidden(h+1):
        return False
    for z in (1, 4):
        center = (z+1)*h//z-C
        if any(forbidden(center+offset) for offset in range(-12,13)):
            return False
    return True


def parameters(i):
    w = isqrt(i)
    if w % 2 == 0:
        w -= 1
    return w, 1 << w, 1 << (2*(i-w))


def approved_parameter(t, m):
    return (0 <= t < 2*C*m
            and permitted(C + (m-1)*t//(m*m))
            and permitted(C + (m+1)*t//(m*m)))


def belongs(value, kind):
    """Direct test of the set definition. -1 denotes A, +1 denotes B."""
    if value < C:
        return False
    i = ((value//C).bit_length()-1)//2
    if i < FIRST:
        return False
    w, m, unit = parameters(i)
    high, low = divmod(value, unit)
    t, rem = divmod(high - C*m*m, m+kind)
    mask = ((unit-1)//3) << (kind == 1)
    return rem == 0 and low & ~mask == 0 and approved_parameter(t, m)


def ceiling(n, d):
    return -((-n)//d)


def covered_pair(n, i, j):
    _, m, p0 = parameters(i)
    _, b, p1 = parameters(j)
    unit = min(p0, p1)
    for left, right in ((-1,1),(1,-1)):
        p, q = (m+left)*(p0//unit), (b+right)*(p1//unit)
        if gcd(p,q) != 1:
            continue
        high, low = divmod(n,unit)
        x = high - C*(p0*m*m + p1*b*b)//unit
        y = x*pow(q,-1,p) % p
        t0 = (x-q*y)//p
        lower = max(ceiling(-t0,q),ceiling(y-(2*C*b-1),p))
        upper = min((2*C*m-1-t0)//q,y//p)
        if upper < lower:
            continue
        for _ in range(120):
            k = RNG.randrange(lower,upper+1)
            t, s = t0+k*q,y-k*p
            if approved_parameter(t,m) and approved_parameter(s,b):
                mask = (unit-1)//3
                digit_a, digit_b = low & mask, low & (2*mask)
                first = p0*(C*m*m+(m+left)*t)+(digit_a if left == -1 else digit_b)
                second = p1*(C*b*b+(b+right)*s)+(digit_b if right == 1 else digit_a)
                require(first+second == n, "sum mismatch")
                require(belongs(first,left) and belongs(second,right),
                        "witness violates the literal set definition")
                return
    raise ValueError("no admitted witness on the deterministic sample")


def example(i, kind):
    _, m, unit = parameters(i)
    for _ in range(120):
        h = RNG.randrange(C, 3*C-1)
        t = (h-C)*m + m//2
        if not approved_parameter(t,m):
            continue
        mask = ((unit-1)//3) << (kind == 1)
        digit = RNG.getrandbits(unit.bit_length()-1) & mask
        value = unit*(C*m*m+(m+kind)*t)+digit
        return value, t, digit
    raise ValueError("example generation failed")


def verify_near(i, j, sign):
    _, m, p0 = parameters(i)
    _, big_m, p1 = parameters(j)
    if p0 > p1 or 4**(j-i) > big_m:
        return
    first,t,_ = example(i,sign)
    second,v,lower_big = example(j,-sign)
    n = first + second
    require(belongs(first,sign) and belongs(second,-sign), "literal membership")
    Z, Q = big_m//m, p1//p0
    D = m//Q
    require(Z in (1,4) and Q*D == m, "near-case scale")
    h = lower_big//p0
    tau, ell = divmod(t,Q)
    R = n % p1
    RL = R//p0
    carry, rem = divmod(sign*ell+h,Q)
    require(rem == RL and -1 <= carry <= 1, "signed carry")
    mod = big_m-sign
    rho = (n//p1-C*big_m**2) % mod
    rho_z = (Z*rho) % mod
    left = C*sign*D+(Z+1)*sign*tau+Z*D*ell+Z*carry
    k, rem = divmod(left-rho_z,mod)
    require(rem == 0 and abs(k) <= 50*C, "equation (1)")
    TL = rho_z//(Z*D)
    J = ell-TL-k*Q
    B = -sign*J
    X = RL-sign*TL
    require((X+B) % Q == h, "equation (2)")
    if D >= 100*C:
        H = (C*m*m+(m+sign)*t)//(m*m)
        require(abs(Z*B-((Z+1)*H-Z*C)) < 8*Z, "estimate (3)")
        require(abs(B) < 10*C, "bounded shift")
        require(all(not forbidden(B-b) for b in range(-2,3)), "tag exclusion")


def verify_paired_order(i):
    """Check literal terms paired at the same within-block rank."""
    _, m, unit = parameters(i)
    mask = (unit-1)//3
    samples = [example(i, -1)[1] for _ in range(4)]
    # A's allowed low digits d increase in exactly the order of B's 2*d.
    previous = None
    for t in sorted(set(samples)):
        for d in (0, 1, mask):
            a = unit*(C*m*m+(m-1)*t)+d
            b = unit*(C*m*m+(m+1)*t)+2*d
            require(belongs(a, -1) and belongs(b, 1), "paired member check")
            require(a <= b and m*(b-a) <= 5*b, "paired ratio bound")
            if previous is not None:
                require(previous[0] < a and previous[1] < b,
                        "paired order in a block")
            previous = a, b


def digits(coeffs, width):
    return [sum(a*4**i for i,a in enumerate(row))
            for row in product(coeffs,repeat=width)]


def finite_arithmetic():
    require(100*C < 4**60 and 4*C < 4**60, "constants for the uniform upper bound")
    far = (8*C+2)*125*(6*C+4)
    near = 400*(100*C+1)*(4*C+3)*3 + 10*C
    require(4*(far+near) < 10**7*C*C, "explicit uniform bound")
    require(16000*3**K < PERIOD and 160*PERIOD < (1 << W0),
            "constants for the coverage proof")
    for width in range(1,7):
        modulus = 4**width
        signed = set(d % modulus for d in digits((-1,0,1),width))
        union = signed | {(2*d) % modulus for d in signed}
        require(all(forbidden(r,width) == (r in union) for r in range(modulus)),
                "signed digit verifier")
    tests = 0
    for w in (1,3,5,7,9,11):
        m = 1 << w
        for lane in (1,2):
            positions = digits((0,lane),w)
            for mod, bound in ((m-1,2),(m+1,1)):
                require(max(Counter(h % mod for h in positions).values()) <= bound,
                        "odd-width folding")
                tests += 1
    for _ in range(500):
        first = RNG.randrange(1,10)
        gap = RNG.randrange(1,12)
        first_mod, scale = 4**first, 4**gap
        full_mod = first_mod*scale
        x = RNG.randrange(-2*first_mod,2*first_mod)
        noise = RNG.randrange(-2*scale,3*scale)
        extracted = ((scale*x+noise) % full_mod)//scale
        require(extracted == (x+noise//scale) % first_mod, "prefix after modular reduction")
    print(f"Exact signed-digit tests and {tests} folding cases passed.")


def main():
    finite_arithmetic()
    i = FIRST + 100
    jump = (W0+2)**2 - 1
    for index in (i,jump):
        for num, den in ((5,2),(3,1),(11,2)):
            covered_pair(num*C*4**index//den,index,index)
        for num, den in ((21,4),(6,1),(8,1),(21,2)):
            covered_pair(num*C*4**index//den,index,index+1)
    print("14 explicit sums in the actual construction verified by membership tests.")
    for j in (FIRST+1100,(W0+2)**2+25):
        for gap in (0,1,2,7,48,49,100,300,490):
            if j-gap < FIRST:
                continue
            for sign in (-1,1):
                verify_near(j-gap,j,sign)
    for sign in (-1,1):
        i, j = FIRST+30, FIRST+3000
        a, _, _ = example(i,sign)
        b, _, _ = example(j,-sign)
        require(belongs(a,sign) and belongs(b,-sign), "far case membership")
        _, _, unit = parameters(j)
        mask = ((unit-1)//3) << (sign == 1)
        marked = ((a+b) % unit) & mask
        bound = max(K,((4*C).bit_length()+1)//2)
        require(marked and i <= (marked.bit_length()-1)//2 <= i+bound,
                "far-case marker location")
    print("Signed carries, quotient equations, and tag estimates verified on actual terms.")
    for index in (i, jump, jump+1):
        verify_paired_order(index)
    print("Paired order and a ratio bound checked on literal integer terms.")


if __name__ == "__main__":
    main()

"""Polynomial coefficients for the exact rational certificate checker."""
from fractions import Fraction
import math

def laguerre_coeffs(n):
    coeffs = []
    for j in range(n + 1):
        k = n - j
        num = Fraction(1, 1)
        for r in range(k):
            num *= Fraction(2 * n - 1 - 2 * r, 2)
        num /= math.factorial(k)
        c = ((-1) ** k) * Fraction(math.factorial(n), math.factorial(j) * (2 ** k)) * num
        coeffs.append(c)
    return coeffs

def gamma_val(n):
    return Fraction(math.factorial(2 * n), 16 ** n)

def poly_sv_to_SU(L_i, L_l):
    res = {}
    for deg_s, cs in enumerate(L_i):
        if cs == 0:
            continue
        for deg_v, cv in enumerate(L_l):
            if cv == 0:
                continue
            c = cs * cv * Fraction(1, 2 ** (deg_s + deg_v))
            for k1 in range(deg_s + 1):
                c1 = math.comb(deg_s, k1)
                for k2 in range(deg_v + 1):
                    c2 = math.comb(deg_v, k2) * ((-1) ** (deg_v - k2))
                    a = k1 + k2
                    p = (deg_s - k1) + (deg_v - k2)
                    res[(a, p)] = res.get((a, p), Fraction(0, 1)) + c * c1 * c2
    return {k: v for k, v in res.items() if v != 0}

def inner_M_coeffs(poly1, poly2, allow_odd=True):
    out = {}
    for (a, p), c1 in poly1.items():
        for (b, q), c2 in poly2.items():
            if (p + q) % 2 != 0:
                continue
            if (not allow_odd) and (p % 2 != 0 or q % 2 != 0):
                continue
            w = Fraction(math.factorial(p + q + a + b), math.factorial(p + q) * (2 ** (a + b)))
            key = (p, q) if p <= q else (q, p)
            out[key] = out.get(key, Fraction(0, 1)) + c1 * c2 * w
    return {k: v for k, v in out.items() if v != 0}

L_ALL = [laguerre_coeffs(i) for i in range(10)]

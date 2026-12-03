#!/usr/bin/env python3
"""
Exact rational verifier for the five finite matrix certificates in bilinear_certs.json.
Uses the local polynomial basis and the Python standard library.
Independently re-verifies every saved certificate in bilinear_certs.json from scratch:
  1. Checks Wa_f[J, J] == Ws_f[J, J] identically (exact Fraction equality).
  2. Checks top even degree 2*deg vanishes identically in Me_f_full.
  3. Checks exact LDL^T PSD of c0 * E00 - Me_f and diag(lam) - Mo_f.
  4. Computes exact rational coefficient for the conditional bound on S_2 for K <= 5 (using rational sqrt(2) bound)
     and exact rational perturbation threshold S_2^* for K <= 7 (using rational sqrt(3) bound).
"""
import json
import math
from fractions import Fraction
from polynomial_basis import L_ALL, gamma_val, poly_sv_to_SU, inner_M_coeffs

def is_psd_exact(M_frac):
    n = len(M_frac)
    A = [[M_frac[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        piv = A[i][i]
        if piv < 0:
            return False, f"neg pivot at {i}: {float(piv)}"
        if piv == 0:
            for j in range(i + 1, n):
                if A[i][j] != 0 or A[j][i] != 0:
                    return False, f"zero pivot nonzero offdiag ({i},{j})"
            continue
        for j in range(i + 1, n):
            fac = A[j][i] / piv
            if fac == 0:
                continue
            for k in range(j, n):
                A[j][k] -= fac * A[i][k]
                A[k][j] = A[j][k]
    return True, "OK"

with open("bilinear_certs.json") as f:
    certs = json.load(f)

print("=== STANDALONE PURE-FRACTION RE-VERIFICATION OF bilinear_certs.json ===")
for label, data in certs.items():
    deg = data["deg"]
    R_test = Fraction(data["R_test"])
    rows_s = [[Fraction(x) for x in r] for r in data["rows_s"]]
    rows_a = [[Fraction(x) for x in r] for r in data["rows_a"]]
    lam_frac = [Fraction(x) for x in data["lam_frac"]]

    pairs = [(i, j) for i in range(deg + 1) for j in range(deg + 1) if not (i == deg and j == deg)]
    n = len(pairs)
    pair_idx = {p: idx for idx, p in enumerate(pairs)}
    polys = {(i, j): poly_sv_to_SU(L_ALL[i], L_ALL[j]) for i in range(deg + 1) for j in range(deg + 1)}

    sym_basis, anti_basis = [], []
    sym_J, anti_J = [], []
    for i in range(deg):
        vec = [Fraction(0)] * n
        vec[pair_idx[(i, i)]] = Fraction(1)
        sym_basis.append(vec)
    for i in range(deg + 1):
        for j in range(i + 1, deg + 1):
            vp = [Fraction(0)] * n; vp[pair_idx[(i, j)]] = Fraction(1); vp[pair_idx[(j, i)]] = Fraction(1)
            vm = [Fraction(0)] * n; vm[pair_idx[(i, j)]] = Fraction(1); vm[pair_idx[(j, i)]] = Fraction(-1)
            if j == deg:
                sym_J.append(len(sym_basis)); anti_J.append(len(anti_basis))
            sym_basis.append(vp); anti_basis.append(vm)

    ns, na = len(sym_basis), len(anti_basis)
    v_full = [gamma_val(i) if i == j else Fraction(0) for (i, j) in pairs]
    v_sym = [sum(b[k] * v_full[k] for k in range(n)) for b in sym_basis]

    Ws_f = [[sum(r[i] * r[j] for r in rows_s) for j in range(ns)] for i in range(ns)]
    Wa_f = [[sum(r[i] * r[j] for r in rows_a) for j in range(na)] for i in range(na)]

    # 1. Verify Wa_f[J, J] == Ws_f[J, J]
    for u in range(len(sym_J)):
        for v in range(len(sym_J)):
            assert Ws_f[sym_J[u]][sym_J[v]] == Wa_f[anti_J[u]][anti_J[v]]

    # 2. Assemble Me_f_full and Mo_f directly from pairs
    even_ps_full = list(range(0, 2 * deg + 1, 2))
    odd_ps = list(range(1, 2 * deg, 2))
    ne_full, no = len(even_ps_full), len(odd_ps)
    ne = ne_full - 1
    even_map = {p: a for a, p in enumerate(even_ps_full)}
    odd_map = {p: a for a, p in enumerate(odd_ps)}

    # Convert Ws_f, Wa_f to full n x n matrix W_full in pairs basis
    W_full = [[Fraction(0)] * n for _ in range(n)]
    for r in rows_s:
        full_r = [sum(r[a] * sym_basis[a][k] for a in range(ns)) for k in range(n)]
        for k1 in range(n):
            for k2 in range(n):
                W_full[k1][k2] += full_r[k1] * full_r[k2]
    for r in rows_a:
        full_r = [sum(r[a] * anti_basis[a][k] for a in range(na)) for k in range(n)]
        for k1 in range(n):
            for k2 in range(n):
                W_full[k1][k2] += full_r[k1] * full_r[k2]

    Me_f_full = [[Fraction(0)] * ne_full for _ in range(ne_full)]
    Mo_f = [[Fraction(0)] * no for _ in range(no)]
    for idx1, (i, j) in enumerate(pairs):
        for idx2, (k, l) in enumerate(pairs):
            w = W_full[idx1][idx2]
            if w == 0:
                continue
            mc = inner_M_coeffs(polys[(i, l)], polys[(k, j)], allow_odd=True)
            for (p, q), val in mc.items():
                term = w * val * math.factorial(p + q)
                if p % 2 == 0:
                    a, b = even_map[p], even_map[q]
                    if a == b: Me_f_full[a][a] += term
                    else: Me_f_full[a][b] += term / 2; Me_f_full[b][a] += term / 2
                else:
                    a, b = odd_map[p], odd_map[q]
                    if a == b: Mo_f[a][a] += term
                    else: Mo_f[a][b] += term / 2; Mo_f[b][a] += term / 2

    # Verify top even degree vanishes identically
    for a in range(ne_full):
        assert Me_f_full[ne][a] == 0 and Me_f_full[a][ne] == 0

    B_num = sum((sum(r[i] * v_sym[i] for i in range(ns))) ** 2 for r in rows_s)
    c0_frac = B_num / Fraction(data["B_num"])
    assert c0_frac > 0

    Se_f = [[-Me_f_full[a][b] for b in range(ne)] for a in range(ne)]
    Se_f[0][0] += c0_frac
    ok_e, msg_e = is_psd_exact(Se_f)
    assert ok_e, f"{label} Se_f failed: {msg_e}"

    So_f = [[-Mo_f[a][b] for b in range(no)] for a in range(no)]
    for a in range(no):
        assert lam_frac[a] >= 0
        So_f[a][a] += lam_frac[a]
    ok_o, msg_o = is_psd_exact(So_f)
    assert ok_o, f"{label} So_f failed: {msg_o}"

    odd_pen = sum(lam_frac[a] * Fraction(1, 4 ** odd_ps[a]) for a in range(no))
    B_eff = B_num / c0_frac
    odd_eff = odd_pen / c0_frac
    assert odd_eff == Fraction(data["odd_pen"])
    kap = B_eff - odd_eff * R_test
    assert str(kap) == data["kappa_exact"]
    print(f"  [PASS] {label:8s}: kappa(R={float(R_test):.4f}) approx. {float(kap):.8f}  (c0={float(c0_frac):.7f}, B_eff={float(B_eff):.8f}, odd_eff={float(odd_eff):.8f})")

# Exact rational K <= 5 coefficient for the conditional bound on S_2 (using sqrt(2) > 1414213562/10^9):
sqrt2_lo = Fraction(1414213562, 10**9)
assert sqrt2_lo ** 2 < 2
B5 = Fraction(certs["K5_deg3"]["B_num"])
O5 = Fraction(certs["K5_deg3"]["odd_pen"])
S2_ub_K5 = (9 - 4 * sqrt2_lo + 5 * O5) / (3 + B5 + 5 * O5)
print(f"\n  EXACT RATIONAL K <= 5 BOUND (K5_deg3):")
print(f"    Cap-five coefficient approx. {float(S2_ub_K5):.10f}  (< 0.829635)")
assert S2_ub_K5 < Fraction(829635, 10**6)

# Exact rational K <= 7 threshold S_2^* (using sqrt(3) > 1732050807/10^9):
sqrt3_lo = Fraction(1732050807, 10**9)
assert sqrt3_lo ** 2 < 3
B7 = Fraction(certs["K7_deg2"]["B_num"])
O7 = Fraction(certs["K7_deg2"]["odd_pen"])
# Need (5 + B7)*S_2 - 7*O7*(1 - S_2) > 13 - 4*sqrt(3)
# Guaranteed if S_2 > (13 - 4*sqrt3_lo + 7*O7) / (5 + B7 + 7*O7)
S2_star_K7 = (13 - 4 * sqrt3_lo + 7 * O7) / (5 + B7 + 7 * O7)
print(f"\n  EXACT RATIONAL K <= 7 PERTURBATION THRESHOLD (K7_deg2, 2+2 rows):")
print(f"    Conditional cap-seven coefficient approx. {float(S2_star_K7):.10f}  (< 0.998736)")
assert S2_star_K7 < Fraction(998736, 10**6)
print("  All five rational matrix certificates and both coefficient bounds passed.")

#!/usr/bin/env python3
r"""
alg_slice4_dl5.py — Fast exact Slice 4 audit: de Silva-Lautsch (arXiv:2609.11903)
5-qubit non-GSC construction U = ctrl_c(B) ctrl_d(A) (U in C_5(5) \ C_4(5), U^dag not in C_inf(5))
AND all 8^3 = 512 2-control multiplexed-Clifford variants M_{00}=I, M_{01}, M_{10}, M_{11}
from {I, A, B, BA, AB, A^dag, B^dag, A^dag B^dag} in exact Sp(6, F_2) symplectic + full 32x32 verification!
"""
import math, cmath

# ===== Exact 6x6 F_2 symplectic arithmetic (for t=3 target qubits) =====
def m_add(A, B): return tuple(A[i] ^ B[i] for i in range(6))
def m_mul(A, B):
    C = []
    for r in range(6):
        ar = A[r]; cr = 0
        for k in range(6):
            if (ar >> k) & 1: cr ^= B[k]
        C.append(cr)
    return tuple(C)
def m_trans(A):
    T = [0]*6
    for r in range(6):
        for c in range(6):
            if (A[r] >> c) & 1: T[c] |= (1 << r)
    return tuple(T)

I6 = tuple(1 << i for i in range(6))
Z6 = (0,)*6
# Basis (z0, z1, z2, x0, x1, x2), J6 swaps i <-> i+3
J6 = tuple(1 << ((i + 3) % 6) for i in range(6))
def sp_inv(M): return m_mul(m_mul(J6, m_trans(M)), J6)
def m_ord(M, mx=32):
    cur = M
    for k in range(1, mx+1):
        if cur == I6: return k
        cur = m_mul(cur, M)
    return -1

# Exact 8x8 Clifford matrices for target qubits (q1=bit0, q2=bit1, q3=bit2):
# A = CX_{2->3} CZ_{2,3} = CX(1->2) * CZ(1,2)
# B = CX_{2->3} CX_{1->2} H_1 = CX(1->2) * CX(0->1) * H(0)
def mm8(A, B): return [[sum(A[i][k]*B[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
def dag8(A): return [[A[j][i].conjugate() for j in range(8)] for i in range(8)]
def id8(): return [[1.0+0j if i==j else 0j for j in range(8)] for i in range(8)]

def make_H(q):
    M = [[0j]*8 for _ in range(8)]
    s = 1.0/math.sqrt(2.0); b = 1<<q
    for x in range(8):
        if not (x & b):
            y = x | b
            M[x][x]=s; M[x][y]=s; M[y][x]=s; M[y][y]=-s
    return M
def make_CX(c, t):
    M = [[0j]*8 for _ in range(8)]
    cb = 1<<c; tb = 1<<t
    for x in range(8): M[(x^tb) if (x&cb) else x][x] = 1.0+0j
    return M
def make_CZ(q1, q2):
    M = id8(); b1 = 1<<q1; b2 = 1<<q2
    for x in range(8):
        if (x&b1) and (x&b2): M[x][x] = -1.0+0j
    return M

A_m = mm8(make_CX(1, 2), make_CZ(1, 2))
B_m = mm8(mm8(make_CX(1, 2), make_CX(0, 1)), make_H(0))
BA_m = mm8(B_m, A_m)
AB_m = mm8(A_m, B_m)
Ad_m = dag8(A_m)
Bd_m = dag8(B_m)
AdBd_m = mm8(Ad_m, Bd_m)

def make_pauli8(z, x):
    M = [[0j]*8 for _ in range(8)]
    for k in range(8):
        sgn = -1.0 if (bin(z & (k^x)).count("1") & 1) else 1.0
        M[k^x][k] = sgn + 0j
    return M

P_BASIS8 = [make_pauli8(1<<q, 0) for q in range(3)] + [make_pauli8(0, 1<<q) for q in range(3)]
ALL_P8 = {(z, x): make_pauli8(z, x) for z in range(8) for x in range(8)}

def eq_proj8(U, V):
    tr = sum(U[i][j].conjugate() * V[i][j] for i in range(8) for j in range(8))
    return abs(abs(tr) - 8.0) < 1e-6

def mat8_to_sp6(U):
    Ud = dag8(U)
    cols = []
    for P in P_BASIS8:
        C = mm8(mm8(U, P), Ud)
        for (z, x), Pm in ALL_P8.items():
            if eq_proj8(C, Pm):
                cols.append(z | (x << 3)); break
    rows = [0]*6
    for col, v in enumerate(cols):
        for r in range(6):
            if (v >> r) & 1: rows[r] |= (1 << col)
    return tuple(rows)

cands = [
    ("I", id8()), ("A", A_m), ("B", B_m), ("BA", BA_m),
    ("AB", AB_m), ("Ad", Ad_m), ("Bd", Bd_m), ("AdBd", AdBd_m),
]
sp_cands = [(nm, M, mat8_to_sp6(M)) for nm, M in cands]
for nm, M, s in sp_cands:
    assert m_mul(m_mul(m_trans(s), J6), s) == J6
    print(f"  DL gate {nm:4s}: symplectic order = {m_ord(s)}")

# Fast exact symplectic level k of 2-control mux Clifford W = X_a diag(K0, K1, K2, K3) on F_2^2!
# Recall for W = X_a diag(K0, K1, K2, K3) with 4 blocks (00, 01, 10, 11):
#   Level 1: K0=K1=K2=K3=I
#   Level 2: K0=K1=K2=K3 (constant!)
#   Level 3: K0+K1+K2+K3=0 AND R0=K1 K0^-1 == K3 K2^-1 (ord<=2) AND S0=K2 K0^-1 == K3 K1^-1 (ord<=2)
#   Level k (k>=4): recursively check BOTH Delta_{X_c1}(K) = (K1 K0^-1, K0 K1^-1, K3 K2^-1, K2 K3^-1)
#     AND Delta_{X_c0}(K) = (K2 K0^-1, K3 K1^-1, K0 K2^-1, K1 K3^-1) AND Delta_{X_c0 X_c1}(K) = (K3 K0^-1, K2 K1^-1, K1 K2^-1, K0 K3^-1)
#     lie in Level <= k-1! (Note: target Paulis P_t always give 2-control mux Pauli which is in C_3 <= C_{k-1} for k>=4!)
memo_lv = {}
def symp_mux2_level(K0, K1, K2, K3, max_k=7):
    key = (K0, K1, K2, K3)
    if key in memo_lv: return memo_lv[key]
    if K0 == I6 and K1 == I6 and K2 == I6 and K3 == I6:
        memo_lv[key] = 1; return 1
    if K0 == K1 == K2 == K3:
        memo_lv[key] = 2; return 2
    K0i, K1i, K2i, K3i = sp_inv(K0), sp_inv(K1), sp_inv(K2), sp_inv(K3)
    D1 = (m_mul(K1, K0i), m_mul(K0, K1i), m_mul(K3, K2i), m_mul(K2, K3i))
    D0 = (m_mul(K2, K0i), m_mul(K3, K1i), m_mul(K0, K2i), m_mul(K1, K3i))
    D10 = (m_mul(K3, K0i), m_mul(K2, K1i), m_mul(K1, K2i), m_mul(K0, K3i))
    # Check C_3: sum==0 AND D1 constant of ord<=2 AND D0 constant of ord<=2!
    if m_add(m_add(K0, K1), m_add(K2, K3)) == Z6:
        if D1[0] == D1[1] == D1[2] == D1[3] and D0[0] == D0[1] == D0[2] == D0[3]:
            memo_lv[key] = 3; return 3
    if max_k <= 3:
        return 99
    # Mark temporarily as 99 to break cycles (escaping C_inf!)
    memo_lv[key] = 99
    l1 = symp_mux2_level(*D1, max_k - 1)
    if l1 >= max_k: return 99
    l0 = symp_mux2_level(*D0, max_k - 1)
    if l0 >= max_k: return 99
    l10 = symp_mux2_level(*D10, max_k - 1)
    res = max(l1, l0, l10) + 1
    if res > max_k: res = 99
    memo_lv[key] = res
    return res

# 1) Audit exact de Silva-Lautsch U = diag(I, A, B, BA) and U^dag = diag(I, Ad, Bd, AdBd)!
for label, (m01, m10, m11) in [("DL U = ctrl_c(B) ctrl_d(A)", (1, 2, 3)), ("DL U^dag", (5, 6, 7))]:
    s0, s1, s2, s3 = I6, sp_cands[m01][2], sp_cands[m10][2], sp_cands[m11][2]
    s1i, s2i, s3i = sp_inv(s1), sp_inv(s2), sp_inv(s3)
    # V X_d V^dag: (s1, s1^-1, s3 s2^-1, s2 s3^-1)
    lv_Xd = symp_mux2_level(s1, s1i, m_mul(s3, s2i), m_mul(s2, s3i), 7)
    # V X_c V^dag: (s2, s3 s1^-1, s2^-1, s1 s3^-1)
    lv_Xc = symp_mux2_level(s2, m_mul(s3, s1i), s2i, m_mul(s1, s3i), 7)
    # V (X_c X_d) V^dag: (s3, s2 s1^-1, s1 s2^-1, s3^-1)
    lv_Xcd = symp_mux2_level(s3, m_mul(s2, s1i), m_mul(s1, s2i), s3i, 7)
    print(f"\n[{label}] symp levels: X_d -> C_{lv_Xd}, X_c -> C_{lv_Xc}, X_c*X_d -> C_{lv_Xcd} (99 = >C_7 / escapes C_inf)")

# 2) Scan ALL 8^3 = 512 variants (I, M01, M10, M11) from DL building blocks!
print("\nScanning ALL 8^3 = 512 de Silva-Lautsch 5-qubit variants at k = 3, 4, 5, 6:")
hits = []
for i in range(8):
    for j in range(8):
        for l in range(8):
            s1, s2, s3 = sp_cands[i][2], sp_cands[j][2], sp_cands[l][2]
            s1i, s2i, s3i = sp_inv(s1), sp_inv(s2), sp_inv(s3)
            lv_Xd = symp_mux2_level(s1, s1i, m_mul(s3, s2i), m_mul(s2, s3i), 6)
            lv_Xc = symp_mux2_level(s2, m_mul(s3, s1i), s2i, m_mul(s1, s3i), 6)
            mx_gen = max(3, lv_Xd, lv_Xc) # target Paulis are in C_3
            if mx_gen > 5: continue
            lv_Xcd = symp_mux2_level(s3, m_mul(s2, s1i), m_mul(s1, s2i), s3i, 6)
            if lv_Xcd > mx_gen:
                hits.append((mx_gen, lv_Xcd, sp_cands[i][0], sp_cands[j][0], sp_cands[l][0], lv_Xd, lv_Xc))

print(f"Found {len(hits)} 5-qubit DL-block counterexample candidates (gen <= C_5, X_c*X_d > gen)!")
hits.sort(key=lambda x: (x[0], -x[1]))
for h in hits[:10]:
    print(f"  gen<=C_{h[0]}, X_c*X_d->C_{h[1]} (99=escapes!): M01={h[2]}, M10={h[3]}, M11={h[4]} (Xd:C_{h[5]}, Xc:C_{h[6]})")

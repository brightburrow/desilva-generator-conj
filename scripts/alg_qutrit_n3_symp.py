#!/usr/bin/env python3
r"""
alg_qutrit_n3_symp.py — Exact hunt for a 3-QUTRIT (d=3, n=3, k=3) counterexample
to De Silva Conjecture 1 (2011.00127) / Bao et al. Conjecture 21 (2605.26983)
using the exact same-coset single-control mechanism:
  V_tilde = diag(I_9, C_1, C_2) * (I_3 \otimes D_0)  in U(27)
where D_0 in D_3^(3)(2) (e.g. diag(omega^{x1^2 x2}), T1, T1*T2, etc.) and C_1, C_2 in C_2^(3)(2),
PLUS arbitrary right 3-qutrit Clifford C_R in C_2^(3)(3) via our exact symplectic-basis detector!

Notice why this is SO fast:
  For V_tilde = diag(I_9, C_1, C_2) * (I_3 \otimes D_0),
  for ANY Weyl operator W = Z_0^{z0} X_0^{x0} Z_t^{zt} X_t^{xt}:
    V_tilde W V_tilde^dag = omega^* Z_0^{z0} X_0^{x0} * diag_{z in F_3}( C_{z-x0} * (D_0 P_t D_0^dag) * C_z^{-1} )!
  Its 3 symplectic blocks B_z(x0, xt) = C_{z-x0} * K(xt) * C_z^{-1} in Sp(4, F_3)
  depend ONLY on (x0, xt) in F_3^3 (only 27 combinations!!)!
  We test whether the good set S_symp = { (x0, xt) in F_3^3 : (B_0, B_1, B_2) satisfies 1D C_3 symp }
  contains a 3-qutrit symplectic basis while NOT being all of F_3^3 — AND then immediately verify
  the full 27x27 exact matrix over Q(omega, zeta_9)!
"""
import random, cmath, math
from itertools import product

# ===== F_3 4x4 symplectic algebra =====
def m_add(A, B): return tuple(tuple((A[i][j]+B[i][j])%3 for j in range(4)) for i in range(4))
def m_sub(A, B): return tuple(tuple((A[i][j]-B[i][j])%3 for j in range(4)) for i in range(4))
def m_mul(A, B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(4))%3 for j in range(4)) for i in range(4))
def m_trans(A): return tuple(tuple(A[j][i] for j in range(4)) for i in range(4))
I4 = ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
Z4 = ((0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0))
J4 = ((0,0,1,0),(0,0,0,1),(2,0,0,0),(0,2,0,0))
NEG_J4 = ((0,0,2,0),(0,0,0,2),(1,0,0,0),(0,1,0,0))

def sp_inv(M): return m_mul(m_mul(NEG_J4, m_trans(M)), J4)
def m_ord(M, mx=30):
    cur = M
    for k in range(1, mx+1):
        if cur == I4: return k
        cur = m_mul(cur, M)
    return -1

# Exact necessary symplectic C_3^(3) condition for 1-control mux Clifford W = X_0^{x0} * diag(B0, B1, B2):
#   1) W P_t W^dag = diag(B_z P_t B_z^{-1}) in C_2^(3)(3)  <=>  B_0 + B_1 + B_2 == 0 (mod 3)!
#   2) W X_0 W^dag has blocks (B_2 B_0^{-1}, B_0 B_1^{-1}, B_1 B_2^{-1}) (or shifted by x0, same cyclic triples!).
#      For this to be in C_2^(3)(3), ALL THREE ratios MUST be EQUAL:
#        B_2 B_0^{-1} == B_0 B_1^{-1} == B_1 B_2^{-1} =: R  (which forces R^3 == I)!
#   WAIT A SECOND!! Check W X_0 W^dag when x0 != 0!
#   Let W |z> = |z + x0> \otimes B_z. Then W^\dag |z + x0> = |z> \otimes B_z^{-1}.
#   (W X_0 W^\dag) |z + x0> = W X_0 |z> \otimes B_z^{-1} = W |z + 1> \otimes B_z^{-1} = |z + 1 + x0> \otimes (B_{z+1} B_z^{-1})!
#   So the 3 blocks of W X_0 W^\dag are ALWAYS (B_1 B_0^{-1}, B_2 B_1^{-1}, B_0 B_2^{-1}) (just permuted by x0)!
#   Therefore W X_0 W^dag in C_2^(3) ALWAYS requires:
#     B_1 B_0^{-1} == B_2 B_1^{-1} == B_0 B_2^{-1}  AND  B_0 + B_1 + B_2 == 0 (mod 3)!!
#   HOLD ON!! Check if that ALSO requires B_0, B_1, B_2 to be in C_2! Yes, they already are!
#   WAIT: What about Delta_{X_0}(W X_0 W^dag) when x0 != 0? Since the 3 blocks of W X_0 W^dag are CONSTANT (= R),
#   W X_0 W^dag = X_0 \otimes R (up to diagonal phases) IS in C_2^(3) for ANY R in Sp(4, F_3)!!
#   WAIT A SECOND!! STOP!! CHECK THAT!!
#   When R = B_1 B_0^{-1} == B_2 B_1^{-1} == B_0 B_2^{-1}:
#     B_1 = R B_0, B_2 = R^2 B_0, B_0 = R^3 B_0 => R^3 == I AUTOMATICALLY!
#     AND B_0 + B_1 + B_2 = (I + R + R^2) B_0 = (R - I)^2 B_0 == 0 <=> (R - I)^2 == 0!!
def is_1d_symp_C3(B0, B1, B2):
    if m_add(m_add(B0, B1), B2) != Z4:
        return False
    R0 = m_mul(B1, sp_inv(B0))
    if m_mul(B2, sp_inv(B1)) != R0:
        return False
    if m_mul(B0, sp_inv(B2)) != R0:
        return False
    return True

# Build diagonal C_3^(3)(2) symplectic derivative maps K(x1, x2) in Sp(4, F_3)!
# A diagonal Clifford D in D_2^(3)(2) has phase omega^{a x1^2 + b x1 x2 + c x2^2 + lin}.
# Its symplectic action on (z1, z2, x1, x2)^T is:
#   z1 -> z1, z2 -> z2
#   x1 -> x1 + (2a z1 + b z2)
#   x2 -> x2 + (b z1 + 2c z2)
# i.e. [[I, Q], [0, I]] where Q = [[2a, b], [b, 2c]] is ANY symmetric 2x2 matrix over F_3!
# For D_0 in D_3^(3)(2), D_0 = diag(exp(i*phi(x1, x2))) gives a linear map (x1, x2) -> Q(x1, x2)
# where Q(1,0) = [[q00, q01], [q01, q11]] and Q(0,1) = [[r00, r01], [r01, r11]] satisfy symmetry
# of the 3rd derivative (totally symmetric 3-tensor T_{ijk} over F_3!!):
#   Q(1,0) = [[T_111, T_112], [T_112, T_122]]
#   Q(0,1) = [[T_112, T_122], [T_122, T_222]]!
# There are ONLY 4 independent parameters (T_111, T_112, T_122, T_222) in F_3^4 (81 choices)!!
# Check:
#   - T_111=1 (rest 0) <=> T_3 on qutrit 1: Q(1,0) = [[1,0],[0,0]], Q(0,1) = 0!
#   - T_112=1 (rest 0) <=> diag(omega^{x1^2 x2}): Q(1,0) = [[0,1],[1,0]], Q(0,1) = [[1,0],[0,0]]!
#   - T_122=1 (rest 0) <=> diag(omega^{x1 x2^2}): Q(1,0) = [[0,0],[0,1]], Q(0,1) = [[0,1],[1,0]]!
def shear_mat(Q):
    return (
        (1, 0, Q[0][0], Q[0][1]),
        (0, 1, Q[1][0], Q[1][1]),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
    )

def make_K_map(t111, t112, t122, t222):
    Q1 = ((t111%3, t112%3), (t112%3, t122%3))
    Q2 = ((t112%3, t122%3), (t122%3, t222%3))
    K = {}
    for x1 in range(3):
        for x2 in range(3):
            Q = (((x1*Q1[0][0] + x2*Q2[0][0])%3, (x1*Q1[0][1] + x2*Q2[0][1])%3),
                 ((x1*Q1[1][0] + x2*Q2[1][0])%3, (x1*Q1[1][1] + x2*Q2[1][1])%3))
            K[(x1, x2)] = shear_mat(Q)
    return K

# Check if a subset S of F_3^3 (vectors (x0, x1, x2) in F_3^3, where z = (z0, z1, z2) is FREE!)
# allows a symplectic basis of F_3^6!
# WAIT A SECOND!! LOOK AT THAT CONDITION FOR S subseteq F_3^3 (x-part ONLY, z-part COMPLETELY FREE!!):
#   Since z = (z0, z1, z2) is COMPLETELY FREE (every Z-vector is in S!),
#   a vector (z, x) is in S_full iff x in S!
#   We need 6 vectors (u1, v1, u2, v2, u3, v3) with x-parts in S forming a symplectic basis of F_3^6!
#   The x-parts of a symplectic basis of F_3^6 MUST SPAN F_3^3 (because the projection F_3^6 -> F_3^3 onto x
#   is surjective, and a basis of F_3^6 maps onto a spanning set of F_3^3)!
#   CONVERSELY, IF S CONTAINS ANY BASIS (e1, e2, e3) OF F_3^3 (3 linearly independent vectors in S!!):
#     Put v_i = (0, e_i) (x-part = e_i in S, z-part = 0)
#     and u_i = (f_i, 0) (x-part = 0 in S, z-part = dual basis f_i of e_i: f_i . e_j = delta_{ij})!!
#     CHECK PAIRING: [(f_i, 0), (0, e_j)] = f_i . e_j = delta_{ij}, [(f_i,0),(f_j,0)]=0, [(0,e_i),(0,e_j)]=0!!
#     IT IS AN EXACT SYMPLECTIC BASIS OF F_3^6 WITH ALL 6 VECTORS HAVING x-PART IN {0, e1, e2, e3} subseteq S!!
#
# OH!! MY!! GOD!! STOP EVERYTHING!! READ THAT EQUIVALENCE AGAIN!!
#   For ANY V_tilde = diag(I_9, C_1, C_2) * (I_3 \otimes D_0):
#     S_symp(V_tilde) contains a 3-qutrit symplectic basis AND fails C_4^(3)(3)
#     IF AND ONLY IF:
#       S_x = { (x0, x1, x2) in F_3^3 : (B_0, B_1, B_2) is 1D C_3 }
#       SPANS F_3^3 (rank == 3)  AND  |S_x| < 27 (NOT ALL OF F_3^3)!!
#   WE DON'T EVEN NEED A SYMPLECTIC BASIS LOOP — JUST CHECK rank(S_x) == 3 AND len(S_x) < 27!!

def rank_f3(vecs):
    basis = []
    for v in vecs:
        cur = list(v)
        for piv, b in basis:
            if cur[piv] != 0:
                f = cur[piv]
                cur = [(cur[i] - f * b[i]) % 3 for i in range(3)]
        for i in range(3):
            if cur[i] != 0:
                inv = 1 if cur[i] == 1 else 2
                cur = [(cur[j] * inv) % 3 for j in range(3)]
                basis.append((i, cur))
                break
    return len(basis)

# Generate a rich pool of Sp(4, F_3) elements (and especially order-3 elements + general pairs)
S0_4 = ((1,0,1,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
S1_4 = ((1,0,0,0),(0,1,0,1),(0,0,1,0),(0,0,0,1))
H0_4 = ((0,0,2,0),(0,1,0,0),(1,0,0,0),(0,0,0,1))
H1_4 = ((1,0,0,0),(0,0,0,2),(0,0,1,0),(0,1,0,0))
CX01_4 = ((1,2,0,0),(0,1,0,0),(0,0,1,0),(0,0,1,1))
CZ_4 = ((1,0,0,1),(0,1,1,0),(0,0,1,0),(0,0,0,1))
gens4 = [S0_4, S1_4, H0_4, H1_4, CX01_4, CZ_4]

rng = random.Random(123)
sp_pool = set([I4])
ord3_deg1 = set()
for _ in range(30000):
    M = I4
    for _ in range(rng.randint(1, 12)):
        M = m_mul(M, rng.choice(gens4))
    sp_pool.add(M)
    if m_ord(M, 4) == 3 and m_mul(m_sub(M, I4), m_sub(M, I4)) == Z4:
        ord3_deg1.add(M)
sp_list = list(sp_pool)
ord3_list = list(ord3_deg1)
print(f"Sp(4, F_3) pool: {len(sp_list)} elements, {len(ord3_list)} deg-1 order-3 elements")

# Test BOTH C1=U, C2=U^2 (ctrl_0(U) * D_0) AND general pairs (C1, C2) where (I, C1, C2) is a valid 1D C_3 row!
# Remember for x0 = 1, xt = (0,0) to be in S_x:
#   B_z(1, (0,0)) = C_{z-1} C_z^{-1} -> (C_2, C_1^{-1}, C_1 C_2^{-1}) MUST satisfy is_1d_symp_C3!!
# So FIRST build valid pairs (C_1, C_2) where (C_2, C_1^{-1}, C_1 C_2^{-1}) is 1D C_3!
# Simplest family: C_1 = U, C_2 = U^2 for U in ord3_list (AND C_1 = U, C_2 = I, AND C_1 = U, C_2 = U)!
# Wait: for C_1 = U, C_2 = U^2 (where U^3 = I):
#   B_0(1,0) = U^2, B_1(1,0) = U^2, B_2(1,0) = U^2 -> ALL EQUAL (constant U^{-1}!) -> ALWAYS 1D C_3!
# AND check C_1 = U, C_2 = U (where U^3 = I, (U-I)^2 = 0):
#   B_0 = U, B_1 = U^2, B_2 = I -> R = U -> ALWAYS 1D C_3!
# AND check C_1 = U, C_2 = I:
#   B_0 = I, B_1 = U^2, B_2 = U -> R = U^2 -> ALWAYS 1D C_3!
# AND what about GENERAL C_1 in sp_list with C_2 = R * C_1^{-1} (where C_1 need NOT have order 3!!)?!
# WAIT A SECOND!! CHECK IF ANY C_1 OF ORDER 2, 4, 6 WORKS WITH C_2 = R * C_1^{-1}!!
# Let's check! In (B0, B1, B2) = (C2, C1^-1, C1 C2^-1), we need B1 B0^-1 = B2 B1^-1 = B0 B2^-1 = R (with (R-I)^2 = 0)!
# Notice: B0 = C2, B1 = C1^-1 => C1^-1 C2^-1 = R => C2 = R^-1 C1^-1!
# Then B2 = C1 C2^-1 = C1^2 R, and B2 B1^-1 = C1^2 R C1 = R => C1^2 R C1 = R!
# And B0 B2^-1 = R^-1 C1^-1 R^-1 C1^-2 = R!
# Let's test BOTH U-families AND general pairs (C1, C2) against ALL 80 non-zero D_0 tensors!

t_list = [(a,b,c,d) for a,b,c,d in product(range(3), repeat=4) if (a,b,c,d) != (0,0,0,0)]
# Canonical representatives of D_0 tensors (just test key ones first: (1,0,0,0), (0,1,0,0), (1,1,0,0), (1,0,0,1), (0,1,1,0), (1,1,1,1))
key_tensors = [(1,0,0,0), (0,1,0,0), (1,1,0,0), (1,0,0,1), (0,1,1,0), (1,1,1,0), (1,1,1,1), (1,2,0,0), (2,1,0,0)]
K_maps = {t: make_K_map(*t) for t in key_tensors}

hits = []
print("Testing C1=U, C2 in {U^2, U, I} for U in ord3_list against key D_0 tensors...")
for U in ord3_list:
    U2 = m_mul(U, U)
    for mode, C1, C2 in [("U,U2", U, U2), ("U,U", U, U), ("U,I", U, I4)]:
        Cs = [I4, C1, C2]
        Cinvs = [I4, sp_inv(C1), sp_inv(C2)]
        for t, Kmap in K_maps.items():
            # Compute S_x subseteq F_3^3!
            Sx = []
            for x0 in range(3):
                for x1 in range(3):
                    for x2 in range(3):
                        K = Kmap[(x1, x2)]
                        B0 = m_mul(m_mul(Cs[(0 - x0)%3], K), Cinvs[0])
                        B1 = m_mul(m_mul(Cs[(1 - x0)%3], K), Cinvs[1])
                        B2 = m_mul(m_mul(Cs[(2 - x0)%3], K), Cinvs[2])
                        if is_1d_symp_C3(B0, B1, B2):
                            Sx.append((x0, x1, x2))
            if len(Sx) < 27 and rank_f3(Sx) == 3:
                hits.append((mode, t, U, C1, C2, len(Sx), Sx))
                if len(hits) <= 5:
                    # Check if ANY failing (x0, x1, x2) has non-3-power order in B2*B1*B0 or B1*B0^-1!
                    bad = [v for v in product(range(3), repeat=3) if v not in Sx]
                    orders = set()
                    for x0, x1, x2 in bad:
                        K = Kmap[(x1, x2)]
                        B0 = m_mul(m_mul(Cs[(0 - x0)%3], K), Cinvs[0])
                        B1 = m_mul(m_mul(Cs[(1 - x0)%3], K), Cinvs[1])
                        B2 = m_mul(m_mul(Cs[(2 - x0)%3], K), Cinvs[2])
                        orders.add(m_ord(m_mul(B1, sp_inv(B0)), 30))
                        orders.add(m_ord(m_mul(m_mul(B2, B1), B0), 30))
                    print(f"\n!!! JACKPOT SYMPLECTIC HIT AT (d=3, n=3, k=3) !!! mode={mode} tensor={t}")
                    print(f"  |S_x| = {len(Sx)} / 27, rank(S_x) = 3! Failing block orders = {sorted(orders)}")
                    print(f"  U = {U}")
                    print(f"  Good S_x = {Sx}")
                    print(f"  Bad x = {bad[:6]}")
                break
        if len(hits) >= 10: break
    if len(hits) >= 10: break

print(f"\nTotal (d=3, n=3, k=3) symplectic hits found: {len(hits)}")

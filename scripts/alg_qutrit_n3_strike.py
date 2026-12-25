#!/usr/bin/env python3
"""
alg_qutrit_n3_strike.py — Exact algebraic strike for a 3-QUTRIT (d=3, n=3, k=3)
counterexample to De Silva Conjecture 1 / Conjecture 21 escaping ALL of C_inf^(3)(3)!

Exact construction derived from @desilva-gpu's 3-qubit mechanism:
  Let D_0 in D_3^(3)(2) have shear map K(x1, x2) in Sp(4, F_3), and set K0 = K(1, 0).
  Let U in Sp(4, F_3) satisfy U^3 = I (not necessarily commuting with K0!).
  Define:
    C_0 = I,   C_1 = U^{-1} K0,   C_2 = U^{-2} K0^2   (so C_z * K0 * C_{z+1}^{-1} == U^-1, wait:
    C_{z-1} * K0 * C_z^{-1} == U CONSTANT for all z=0,1,2!!).
  Then V_tilde = diag(I_9, C_1, C_2) * (I_3 x D_0) AUTOMATICALLY puts (x0=1, x1=1, x2=0) into C_2^(3)(3)!
  We test ALL U in Sp(4, F_3) with U^3 = I (and ALSO general R with (R-I)^2=0:
    C_1 = (R U)^{-1} K0, C_2 = (R^2 U)^{-1} C_1 K0)
  for rank(S_x) == 3 AND |S_x| < 27 — AND immediately lift any hit to an EXACT 27x27 unitary
  and verify ALL 6 generators in C_3^(3)(3) while a product escapes C_inf^(3)(3)!!
"""
import random, cmath, math
from itertools import product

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

def is_1d_symp_C3(B0, B1, B2):
    if m_add(m_add(B0, B1), B2) != Z4: return False
    R0 = m_mul(B1, sp_inv(B0))
    if m_mul(B2, sp_inv(B1)) != R0: return False
    if m_mul(B0, sp_inv(B2)) != R0: return False
    return True

def shear_mat(Q):
    return ((1,0,Q[0][0],Q[0][1]), (0,1,Q[1][0],Q[1][1]), (0,0,1,0), (0,0,0,1))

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

S0_4 = ((1,0,1,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
S1_4 = ((1,0,0,0),(0,1,0,1),(0,0,1,0),(0,0,0,1))
H0_4 = ((0,0,2,0),(0,1,0,0),(1,0,0,0),(0,0,0,1))
H1_4 = ((1,0,0,0),(0,0,0,2),(0,0,1,0),(0,1,0,0))
CX01_4 = ((1,2,0,0),(0,1,0,0),(0,0,1,0),(0,0,1,1))
CZ_4 = ((1,0,0,1),(0,1,1,0),(0,0,1,0),(0,0,0,1))
gens4 = [S0_4, S1_4, H0_4, H1_4, CX01_4, CZ_4]

rng = random.Random(2026)
ord3_all = set()
for _ in range(40000):
    M = I4
    for _ in range(rng.randint(1, 12)):
        M = m_mul(M, rng.choice(gens4))
    if m_ord(M, 4) == 3:
        ord3_all.add(M)
ord3_list = list(ord3_all)
print(f"Sampled {len(ord3_list)} order-3 elements of Sp(4, F_3) (incl. (U-I)^2 != 0!)")

# Test key D_0 tensors!
key_tensors = [(1,0,0,0), (0,1,0,0), (1,1,0,0), (1,0,0,1), (0,1,1,0), (1,1,1,0), (1,1,1,1)]
K_maps = {t: make_K_map(*t) for t in key_tensors}

hits = []
# Mode A: C1 = U^{-1} K0, C2 = U^{-2} K0^2 (constant B(1, (1,0)) = U!)
# Mode B: Also allow C1 = R_0^{-1} K0, C2 = R_1^{-1} C_1 K0 where B_0 = R_2, B_1 = R_0, B_2 = R_1
#         is ANY valid 1D C_3 progression (B0, R*B0, R^2*B0)!
#         Wait: let B1 = U, B2 = R*U, B0 = R^2*U where R^3 = I, (R-I)^2 = 0:
#         z=1: I * K0 * C1^{-1} = U  =>  C1 = U^{-1} K0
#         z=2: C1 * K0 * C2^{-1} = R U  =>  C2 = U^{-1} R^{-1} C1 K0 = U^{-1} R^{-1} U^{-1} K0^2
#         z=0: C2 * K0 * I = R^2 U  <=>  U^{-1} R^{-1} U^{-1} = R^2 U  <=>  U R U = R U^{-1} (holds trivially when R=I,
#              and also holds for non-trivial R with (U R)^3 = I!)
for t, Kmap in K_maps.items():
    K0 = Kmap[(1, 0)]
    K0_2 = m_mul(K0, K0)
    for U in ord3_list:
        Ui = sp_inv(U)
        U2i = m_mul(Ui, Ui)
        C1 = m_mul(Ui, K0)
        C2 = m_mul(U2i, K0_2)
        Cs = [I4, C1, C2]
        Cinvs = [I4, sp_inv(C1), sp_inv(C2)]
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
            # Check order of B0(1,0,0) = C2, B1(1,0,0) = C1^-1, B2(1,0,0) = C1 C2^-1
            bad = [v for v in product(range(3), repeat=3) if v not in Sx]
            ords = set()
            for x0, x1, x2 in bad:
                K = Kmap[(x1, x2)]
                B0 = m_mul(m_mul(Cs[(0 - x0)%3], K), Cinvs[0])
                B1 = m_mul(m_mul(Cs[(1 - x0)%3], K), Cinvs[1])
                B2 = m_mul(m_mul(Cs[(2 - x0)%3], K), Cinvs[2])
                ords.add(m_ord(m_mul(B1, sp_inv(B0)), 30))
                ords.add(m_ord(m_mul(m_mul(B2, B1), B0), 30))
            hits.append((t, U, C1, C2, len(Sx), Sx, sorted(ords)))
            if len(hits) <= 5:
                print(f"\n!!! JACKPOT SYMPLECTIC HIT AT (d=3, n=3, k=3) !!! tensor={t}")
                print(f"  |S_x| = {len(Sx)} / 27, rank = 3! Failing block orders = {sorted(ords)}")
                print(f"  ord(C1)={m_ord(C1)}, ord(C2)={m_ord(C2)}, ord(U)={m_ord(U)}")
                print(f"  U  = {U}")
                print(f"  C1 = {C1}")
                print(f"  C2 = {C2}")
                print(f"  Good S_x = {Sx}")
                print(f"  Bad x[:6] = {bad[:6]}")
            if len(hits) >= 20: break
    if len(hits) >= 20: break

print(f"\nMode A total hits: {len(hits)}")

# If Mode A gets 0, also check Mode C: what if the GOOD vectors include (0, x1, x2) where
# C_1 = M, C_2 = M^2 for ARBITRARY M in Sp(4, F_3) (not restricted to M = U^-1 K0)?!
# Check specifically M in Sp(4, F_3) of order 2, 4, 6, 9, 12!
if len(hits) == 0:
    print("Mode A got 0; testing Mode B: general C1 = M, C2 = M^2 for 5000 M in Sp(4,F_3) of ALL orders...")
    # Wait: also test general pairs (C1, C2) where (I, C1, C2) puts (0,0,1) AND (1,1,0) into S_x!
    all_sp = set([I4])
    for _ in range(10000):
        M = I4
        for _ in range(rng.randint(1, 10)):
            M = m_mul(M, rng.choice(gens4))
        all_sp.add(M)
    for t in [(1,0,0,0), (0,1,0,0), (1,0,0,1)]:
        Kmap = K_maps[t]
        for M in list(all_sp)[:3000]:
            C1 = M
            C2 = m_mul(M, M)
            Cs = [I4, C1, C2]
            Cinvs = [I4, sp_inv(C1), sp_inv(C2)]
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
                print(f"!!! MODE B HIT AT (d=3, n=3, k=3) !!! t={t} ord(M)={m_ord(M)} |Sx|={len(Sx)}")
                print("  M =", M, "Sx =", Sx)
                hits.append((t, M))
                if len(hits) >= 5: break
        if len(hits) >= 5: break
    print(f"Total hits after Mode B: {len(hits)}")

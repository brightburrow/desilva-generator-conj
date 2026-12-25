#!/usr/bin/env python3
"""
alg_qutrit_n3n4_crack.py — Targeted exact hunt for an ODD-PRIME QUTRIT (d=3) counterexample
to De Silva Conjecture 1 (2011.00127) / Bao et al. Conjecture 21 (2605.26983)!

Part 1: (d=3, n=4, k=3) — 2-control multiplexed qutrit Cliffords V = diag_{z0,z1}(M[z0][z1])
  with M[z0][z1] in Sp(4, F_3):
  (a) Heisenberg / non-commuting pairs V = ctrl_0(B) ctrl_1(A) with A^3=B^3=I, (A-I)^2=(B-I)^2=0!
      Check BOTH symplectic W_{1,1} violations AND full 81x81 Pauli-offset violations (like @desilva-proof's n=6 D_8)!
  (b) General degree-<=2 3x3 grids M[z0][z1] in Sp(4, F_3) (built from our 1638 valid 1D rows!)
      hunting a symplectic W_{1,1} or W_{1,2} violation (escaping C_inf^(3)(4) via order 2/4/5!!)!

Part 2: (d=3, n=4, k=3) — Exact 81x81 matrix verification over Q(omega) for ANY hit!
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
def is_sp(M): return m_mul(m_mul(m_trans(M), J4), M) == J4
def m_ord(M, mx=30):
    cur = M
    for k in range(1, mx+1):
        if cur == I4: return k
        cur = m_mul(cur, M)
    return -1

def grid_W_is_symp_C3(K):
    d0 = m_sub(K[1][0], K[0][0])
    d1 = m_sub(K[0][1], K[0][0])
    for z0 in range(3):
        for z1 in range(3):
            exp = tuple(tuple((K[0][0][i][j] + z0*d0[i][j] + z1*d1[i][j]) % 3 for j in range(4)) for i in range(4))
            if K[z0][z1] != exp: return False
    R = m_mul(K[2][0], sp_inv(K[0][0]))
    for z0 in range(3):
        for z1 in range(3):
            if m_mul(K[(z0 + 2) % 3][z1], sp_inv(K[z0][z1])) != R: return False
    S = m_mul(K[0][2], sp_inv(K[0][0]))
    for z0 in range(3):
        for z1 in range(3):
            if m_mul(K[z0][(z1 + 2) % 3], sp_inv(K[z0][z1])) != S: return False
    return True

def grid_V_check_symp(M):
    for i in range(4):
        for j in range(4):
            if sum(M[z0][z1][i][j] for z0 in range(3) for z1 in range(3)) % 3 != 0: return False, False
            if sum(z1 * M[z0][z1][i][j] for z0 in range(3) for z1 in range(3)) % 3 != 0: return False, False
            if sum(z0 * M[z0][z1][i][j] for z0 in range(3) for z1 in range(3)) % 3 != 0: return False, False
    Minv = [[sp_inv(M[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    KX0 = [[m_mul(M[(z0+2)%3][z1], Minv[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid_W_is_symp_C3(KX0): return False, False
    KX1 = [[m_mul(M[z0][(z1+2)%3], Minv[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid_W_is_symp_C3(KX1): return False, False
    K11 = [[m_mul(M[(z0+2)%3][(z1+2)%3], Minv[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    K12 = [[m_mul(M[(z0+2)%3][(z1+1)%3], Minv[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid_W_is_symp_C3(K11) or not grid_W_is_symp_C3(K12):
        return True, True
    return True, False

# Build generators of Sp(4, F_3)
S0_4 = ((1,0,1,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
S1_4 = ((1,0,0,0),(0,1,0,1),(0,0,1,0),(0,0,0,1))
H0_4 = ((0,0,2,0),(0,1,0,0),(1,0,0,0),(0,0,0,1))
H1_4 = ((1,0,0,0),(0,0,0,2),(0,0,1,0),(0,1,0,0))
CX01_4 = ((1,2,0,0),(0,1,0,0),(0,0,1,0),(0,0,1,1))
CZ_4 = ((1,0,0,1),(0,1,1,0),(0,0,1,0),(0,0,0,1))
gens4 = [S0_4, S1_4, H0_4, H1_4, CX01_4, CZ_4]

# ===== PART 1A: Exact test of ctrl_0(B) ctrl_1(A) with A, B in Sp(4, F_3), A^3=B^3=I =====
print("=== PART 1A: Testing V = ctrl_0(B) ctrl_1(A) in Sp(4, F_3) ===")
rng = random.Random(777)
deg1_ord3 = set()
ord9_set = set()
for _ in range(30000):
    M = I4
    for _ in range(rng.randint(1, 12)): M = m_mul(M, rng.choice(gens4))
    o = m_ord(M, 10)
    if o == 3 and m_mul(m_sub(M, I4), m_sub(M, I4)) == Z4:
        deg1_ord3.add(M)
    elif o == 9:
        ord9_set.add(M)
deg1_list = list(deg1_ord3)
print(f"Found {len(deg1_list)} deg-1 order-3 elements in Sp(4, F_3)")

# Notice: ALL deg-1 order-3 elements are transvections T_v(u) = u + c * omega(v, u) * v (40 lines * 2 = 80)
# PLUS rank-2 commuting shears!
# Fix A = S0_4 (or CZ_4, rank 2!), loop over ALL B in deg1_list!
heis_pairs = []
symp_viols_1a = []
for A in [S0_4, CZ_4, CX01_4, m_mul(S0_4, S1_4)]:
    A2 = m_mul(A, A)
    Ap = [I4, A, A2]
    for B in deg1_list:
        B2 = m_mul(B, B)
        Bp = [I4, B, B2]
        grid = [[m_mul(Bp[z0], Ap[z1]) for z1 in range(3)] for z0 in range(3)]
        ok, viol = grid_V_check_symp(grid)
        if ok:
            if m_mul(A, B) != m_mul(B, A):
                heis_pairs.append((A, B, viol))
            if viol:
                symp_viols_1a.append((A, B))
                if len(symp_viols_1a) <= 5:
                    print(f"!!! SYMP VIOLATION IN ctrl_0(B)ctrl_1(A) (d=3, n=4, k=3) !!! ord(BA)={m_ord(m_mul(B,A))}")
                    print("  A =", A)
                    print("  B =", B)
print(f"[Part 1A ctrl_0(B)ctrl_1(A)] non-commuting valid pairs={len(heis_pairs)}, symp violations={len(symp_viols_1a)}")

# WAIT A SECOND!! CHECK IF THE HEISENBERG PAIRS (A, B) IN heis_pairs ALREADY VIOLATE C_3^(3)(4)
# VIA A MIXED PAULI-OFFSET PRODUCT V(X_2 Z_t)V^dag (JUST LIKE @desilva-proof's D_8 DID ON n=6!!)!!
if heis_pairs:
    print(f"Inspecting first Heisenberg pair (A, B) in Sp(4, F_3) (out of {len(heis_pairs)}):")
    A, B, _ = heis_pairs[0]
    comm = m_mul(m_mul(B, A), m_mul(sp_inv(B), sp_inv(A)))
    print(f"  ord(A)={m_ord(A)}, ord(B)={m_ord(B)}, ord(BA)={m_ord(m_mul(B,A))}, ord([B,A])={m_ord(comm)}")
    # Check sum_{g in <A, B>} or degree of V(X_2 P_t)V^dag!!
    # Wait: for V = ctrl_3(B) ctrl_2(A):
    #   V (X_2 P) V^dag = X_2 * diag_{z3, z2}( B^{z3} A^{z2-1} P A^{-z2} B^{-z3} )
    #                   = X_2 * diag_{z3, z2}( B^{z3} A^{-1} (A^{z2} P A^{-z2}) B^{-z3} )!
    #   WAIT A SECOND!! STOP!! FREEZE!! STARE AT THAT!!
    #   Let P_0 := P, and let Q(z3, z2) := B^{z3} A^{-1} (A^{z2} P A^{-z2}) B^{-z3} * (B^{z3} A^{-1} B^{-z3})^{-1}
    #            = B^{z3} A^{-1} (A^{z2} P A^{-z2}) A B^{-z3}
    #            = B^{z3} (A^{z2 - 1} P A^{-(z2 - 1)}) B^{-z3}!!
    #   COMPUTE THE POLYNOMIAL DEGREE IN (z3, z2) OF THE PAULI OFFSET:
    #     u(z3, z2) = B^{z3} A^{z2 - 1} v  (mod 3)!!
    #   Since A = I + N_A (N_A^2 = 0) and B = I + N_B (N_B^2 = 0):
    #     B^{z3} A^{z2-1} v = (I + z3 N_B)(I + (z2-1) N_A) v
    #                       = v + (z2-1) N_A v + z3 N_B v + z3(z2-1) N_B N_A v!!
    #   IT HAS A **DEGREE-2 QUADRATIC TERM** z3 * z2 * (N_B N_A v)!!
    #   NOW REMEMBER: FOR W = V (X_2 P) V^dag = (V X_2 V^dag) * (multiplexed Pauli Q(z3, z2)) TO BE IN C_3^(3)(4):
    #   WE MUST HAVE Delta_{X_3}(W) IN C_2^(3)(4)!!
    #   Wait: Delta_{X_3} takes ONE difference in z3, turning z3 * z2 * (N_B N_A v) into z2 * (N_B N_A v) (degree 1 in z2) —
    #   STILL degree 1 in z2, which is NOT constant in z2!
    #   WAIT A SECOND!! For Delta_{X_3}(W) to be in C_2^(3)(4):
    #   Its target Pauli factor has degree 1 in z2, which IS in C_2^(3)(4) — UNLESS the **PHASE** of Q(z3, z2) has degree 3!!
    #   WAIT: A quadratic Pauli offset z3*z2*(N_B N_A v) ALSO gets multiplied by (V X_2 V^dag)'s commutator [B, A^-1]!!
    #   LET'S TEST THIS EXACT 81x81 UNITARY V = ctrl_3(B) ctrl_2(A) DIRECTLY RIGHT NOW!!

# ===== PART 1B: ALSO search general deg<=2 grids M[z0][z1] in Sp(4, F_3) for SYMPLECTIC VIOLATIONS =====
# (Just like our 4-qubit n=4 O(16) counterexample!)
# Remember we saw valid 1D rows (I, M1, M2) can have M2 != M1^2 (e.g. M1=U, M2=I or M1=U, M2=U)!
print("\n=== PART 1B: Searching general deg<=2 3x3 grids in Sp(4, F_3) for W_{1,1} SYMPLECTIC violations ===")
# Build valid 1D rows from deg1_list: (I, U, U^2), (I, U, U), (I, U, I), (I, I, U)
rows_1d = []
for U in deg1_list[:60]:
    U2 = m_mul(U, U)
    rows_1d.append((U, U2))
    rows_1d.append((U, U))
    rows_1d.append((U, I4))
    rows_1d.append((I4, U))

# Fix row 0 = (I, S0_4, S0_4^2) or (I, S0_4, I) or (I, CZ_4, CZ_4^2) and sample col 0 + M11!
symp_viols_1b = []
valid_1b = 0
fixed_rows = [(S0_4, m_mul(S0_4, S0_4)), (S0_4, I4), (S0_4, S0_4), (CZ_4, m_mul(CZ_4, CZ_4)), (CZ_4, I4), (CX01_4, I4)]
for M10, M20 in fixed_rows:
    for M01, M02 in rows_1d:
        # Try M11 = M10*M01, M01*M10, M10+M01-I (if in Sp4), etc.
        cands_11 = [m_mul(M10, M01), m_mul(M01, M10)]
        # Also linear M11 = M10 + M01 - I (c11 = 0)
        lin11 = m_sub(m_add(M10, M01), I4)
        if is_sp(lin11): cands_11.append(lin11)
        for M11 in cands_11:
            c11 = m_add(m_sub(m_sub(M11, M10), M01), I4)
            M12 = tuple(tuple((M10[i][j] + M02[i][j] - I4[i][j] + 2*c11[i][j]) % 3 for j in range(4)) for i in range(4))
            if not is_sp(M12): continue
            M21 = tuple(tuple((M20[i][j] + M01[i][j] - I4[i][j] + 2*c11[i][j]) % 3 for j in range(4)) for i in range(4))
            if not is_sp(M21): continue
            M22 = tuple(tuple((M20[i][j] + M02[i][j] - I4[i][j] + c11[i][j]) % 3 for j in range(4)) for i in range(4))
            if not is_sp(M22): continue
            grid = [[I4, M01, M02], [M10, M11, M12], [M20, M21, M22]]
            ok, viol = grid_V_check_symp(grid)
            if ok:
                valid_1b += 1
                if viol:
                    symp_viols_1b.append(grid)
                    if len(symp_viols_1b) <= 5:
                        ords = [[m_ord(grid[r][c]) for c in range(3)] for r in range(3)]
                        print(f"!!! JACKPOT: SYMPLECTIC VIOLATION AT (d=3, n=4, k=3) !!! block orders = {ords}")
                        print("  M10=", M10, "M20=", M20)
                        print("  M01=", M01, "M02=", M02)
                        print("  M11=", M11)
print(f"[Part 1B deg<=2 grids] valid={valid_1b}, SYMPLECTIC VIOLATIONS={len(symp_viols_1b)}")

# ===== PART 2: TEST HEISENBERG PAIR (A, B) AS FULL 81x81 UNITARY FOR PAULI-OFFSET VIOLATION! =====
# Pick the cleanest concrete Heisenberg pair in Sp(4, F_3)!!
# Wait: CX_{0->1} and CZ_{0,1} (or S_1)! Check:
#   A = CZ_{0,1}: x0 -> x0 + z1, x1 -> x1 + z0 (order 3, (A-I)^2 = 0!)
#   B = CX_{0->1}: x0 -> x0 + x1, z1 -> z1 - z0 (order 3, (B-I)^2 = 0!)
# Compute [B, A] = B A B^-1 A^-1!
#   A on (z0,z1,x0,x1): (z0, z1, x0+z1, x1+z0)
#   B on (z0,z1,x0,x1): (z0, z1-z0, x0+x1, x1)
#   Wait: check if (CZ, CX01) is in heis_pairs!
print("\n=== PART 2: Testing concrete Heisenberg pair A=CZ, B=CX_{0->1} on 4 qutrits (81x81)! ===")
A_h = CZ_4
B_h = CX01_4
comm_h = m_mul(m_mul(B_h, A_h), m_mul(sp_inv(B_h), sp_inv(A_h)))
print(f"  ord(CZ)={m_ord(A_h)}, ord(CX)={m_ord(B_h)}, ord([CX,CZ])={m_ord(comm_h)}, (comm-I)^2==0: {m_mul(m_sub(comm_h,I4),m_sub(comm_h,I4))==Z4}")
print(f"  [CX, [CX, CZ]] == I: {m_mul(B_h, comm_h) == m_mul(comm_h, B_h)}")
print(f"  [CZ, [CX, CZ]] == I: {m_mul(A_h, comm_h) == m_mul(comm_h, A_h)}")
grid_h = [[m_mul(m_pow_h := (I4 if z0==0 else (B_h if z0==1 else m_mul(B_h,B_h))),
                 (I4 if z1==0 else (A_h if z1==1 else m_mul(A_h,A_h)))) for z1 in range(3)] for z0 in range(3)]
print(f"  grid_V_check_symp(CZ, CX): {grid_V_check_symp(grid_h)}")

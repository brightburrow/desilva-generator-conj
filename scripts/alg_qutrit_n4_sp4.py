#!/usr/bin/env python3
"""
alg_qutrit_n4_sp4.py — Exact symplectic + unitary hunt for a QUTRIT (d=3) counterexample
to De Silva Conjecture 1 (2011.00127) / Bao et al. Conjecture 21 (2605.26983) at:
  1) (d=3, n=3, k=3): general degree-<=2 3x3 grids M(z0, z1) in SL(2, F_3)
  2) (d=3, n=4, k=3): 2-control multiplexed Cliffords V = diag_{z0, z1 in F_3}(M_{z0, z1})
     with M_{z0, z1} in Sp(4, F_3) (both ctrl_0(B) ctrl_1(A) AND general degree-<=2 grids!)
"""
import random
from itertools import product

# ===== Exact F_3 matrix algebra =====
def m_add(A, B):
    n = len(A)
    return tuple(tuple((A[i][j] + B[i][j]) % 3 for j in range(n)) for i in range(n))

def m_sub(A, B):
    n = len(A)
    return tuple(tuple((A[i][j] - B[i][j]) % 3 for j in range(n)) for i in range(n))

def m_mul(A, B):
    n = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % 3 for j in range(n)) for i in range(n))

def m_trans(A):
    n = len(A)
    return tuple(tuple(A[j][i] for j in range(n)) for i in range(n))

def m_id(n):
    return tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))

def m_zero(n):
    return tuple(tuple(0 for _ in range(n)) for _ in range(n))

def m_pow(A, e):
    n = len(A)
    R = m_id(n)
    base = A
    while e > 0:
        if e & 1: R = m_mul(R, base)
        base = m_mul(base, base)
        e >>= 1
    return R

def m_ord(A, max_ord=30):
    I = m_id(len(A))
    cur = A
    for k in range(1, max_ord + 1):
        if cur == I: return k
        cur = m_mul(cur, A)
    return -1

# Standard symplectic form J_{2t} over F_3: [[0, I], [-I, 0]]
def make_J(t):
    n = 2 * t
    J = [[0]*n for _ in range(n)]
    for i in range(t):
        J[i][t + i] = 1
        J[t + i][i] = 2 # -1 mod 3
    return tuple(tuple(r) for r in J)

def sp_inv(M, J):
    # M^T J M = J => M^{-1} = -J M^T J = (2 J) M^T J mod 3 (since J^2 = -I!)
    # Check: (-J M^T J) M = -J (M^T J M) = -J^2 = I!
    negJ = tuple(tuple((2 * x) % 3 for x in r) for r in J)
    return m_mul(m_mul(negJ, m_trans(M)), J)

def is_sp(M, J):
    return m_mul(m_mul(m_trans(M), J), M) == J

# ===== Exact symplectic C_3^(3) check for a 2-control qutrit mux Clifford W = X_a * diag_{z0,z1}(K_{z0,z1}) =====
# Recall over F_3:
#   1) Target Pauli check: diag_{z0,z1}(K_{z0,z1} P K_{z0,z1}^{-1}) in C_2^(3) iff K(z0, z1) has TOTAL DEGREE <= 1 in (z0, z1)!
#      Wait: check! A 2-control multiplexed qutrit Pauli Q(z0, z1) is in C_2^(3) iff Delta_{X0}(Q) in C_1^(3) AND Delta_{X1}(Q) in C_1^(3)!
#      Delta_{X0}(Q) in C_1^(3) iff Q(z0+1, z1) - Q(z0, z1) is CONSTANT (independent of z0, z1)!
#      Delta_{X1}(Q) in C_1^(3) iff Q(z0, z1+1) - Q(z0, z1) is CONSTANT (independent of z0, z1)!
#      Over F_3, that holds iff K(z0, z1) is AFFINE-LINEAR in (z0, z1) mod 3:
#        K(z0, z1) = K(0,0) + z0 * d0 + z1 * d1  (mod 3) for ALL z0, z1 in F_3!!
#   2) Control X_0 check: W X_0 W^dag has blocks R(z0, z1) = K(z0-1, z1) K(z0, z1)^{-1} (mod 3).
#      For this to be in C_2^(3), R(z0, z1) MUST be CONSTANT across all (z0, z1) (i.e. independent of z0, z1)!!
#      Wait: check! For diag(R(z0, z1)) in C_2^(3):
#      Delta_{P_t} = diag(P_t R P_t R^-1) in C_1^(3) => R(z0, z1) induces the SAME symplectic matrix for ALL (z0, z1)!!
#      AND Delta_{X0} has R(z0-1, z1) R(z0, z1)^{-1} = I (automatic if R is constant!!)!
#      AND Delta_{X1} has R(z0, z1-1) R(z0, z1)^{-1} = I (automatic if R is constant!!)!
#      Wait: what about W X_0 W^dag = X_0 * diag(R(z0, z1))? Still needs R(z0, z1) CONSTANT in Sp(2t, F_3)!
#   3) Control X_1 check: S(z0, z1) = K(z0, z1-1) K(z0, z1)^{-1} MUST be CONSTANT in Sp(2t, F_3)!!
#
# WAIT A SECOND!! CHECK THAT!!
# If R(z0, z1) = K(z0-1, z1) K(z0, z1)^{-1} == R (constant!) AND S(z0, z1) = K(z0, z1-1) K(z0, z1)^{-1} == S (constant!):
#   Then K(z0, z1) = R^{-z0} S^{-z1} K(0,0) with R^3 = I, S^3 = I, AND [R, S] = I!!
#   AND affine-linearity of K(z0, z1) = R^{-z0} S^{-z1} K(0,0) holds iff:
#     (R - I)^2 = 0, (S - I)^2 = 0, AND (R - I)(S - I) = 0!!
#
# LET'S DOUBLE CHECK THAT!
#   If R = I + N1, S = I + N2 with N1^2 = N2^2 = N1 N2 = N2 N1 = 0:
#   Then R^{-z0} S^{-z1} = (I - z0 N1)(I - z1 N2) = I - z0 N1 - z1 N2 (AFFINE LINEAR in z0, z1!!)!

def grid_W_is_symp_C3(K, J):
    """K is 3x3 dict/list K[z0][z1] in Sp(2t, F_3).
    Checks exact necessary symplectic condition for W = X_a * diag(K[z0][z1]) in C_3^(3)!"""
    # 1) Affine linear in (z0, z1) mod 3:
    d0 = m_sub(K[1][0], K[0][0])
    d1 = m_sub(K[0][1], K[0][0])
    for z0 in range(3):
        for z1 in range(3):
            # K[0][0] + z0*d0 + z1*d1 mod 3
            n = len(d0)
            exp = tuple(tuple((K[0][0][i][j] + z0*d0[i][j] + z1*d1[i][j]) % 3 for j in range(n)) for i in range(n))
            if K[z0][z1] != exp:
                return False
    # 2) K[z0-1][z1] K[z0][z1]^{-1} constant
    R = m_mul(K[2][0], sp_inv(K[0][0], J))
    for z0 in range(3):
        for z1 in range(3):
            if m_mul(K[(z0 + 2) % 3][z1], sp_inv(K[z0][z1], J)) != R:
                return False
    # 3) K[z0][z1-1] K[z0][z1]^{-1} constant
    S = m_mul(K[0][2], sp_inv(K[0][0], J))
    for z0 in range(3):
        for z1 in range(3):
            if m_mul(K[z0][(z1 + 2) % 3], sp_inv(K[z0][z1], J)) != S:
                return False
    return True

def grid_V_check_symp(M, J):
    """Given 3x3 grid M[z0][z1] in Sp(2t, F_3) for V = diag(M[z0][z1]):
    1) Target Paulis V P_t V^dag in C_3^(3) iff M(z0, z1) has total degree <= 2 in (z0, z1) mod 3!
       Wait: over F_3, a function f(z0, z1) has total degree <= 2 iff ALL 3rd directional differences vanish:
       Specifically, f(z0, z1) = c00 + c10 z0 + c01 z1 + c20 z0^2 + c11 z0 z1 + c02 z1^2!
       Equivalent to: the 3 basis monomials z0^2 z1, z0 z1^2, z0^2 z1^2 have coefficient 0!
    2) V X_0 V^dag has blocks K0[z0][z1] = M[z0-1][z1] M[z0][z1]^{-1} -> must satisfy grid_W_is_symp_C3!
    3) V X_1 V^dag has blocks K1[z0][z1] = M[z0][z1-1] M[z0][z1]^{-1} -> must satisfy grid_W_is_symp_C3!
    4) Check V (X_0^a X_1^b) V^dag for (a,b) = (1,1) and (1,2)!
    """
    n = len(M[0][0])
    # Check total degree <= 2 of M(z0, z1):
    # Delta_0^2 Delta_1 M == 0, Delta_0 Delta_1^2 M == 0, Delta_0^2 Delta_1^2 M == 0
    # Over F_3: sum_{z0} f(z0) = -coeff(z0^2) (since sum 1=0, sum z=0, sum z^2=2=-1 mod 3!)
    # Wait: sum_{z0=0}^2 z0^0 = 0, sum z0^1 = 0, sum z0^2 = 2.
    # For any polynomial P(z0, z1):
    #   coeff(z0^2 z1^2) = sum_{z0,z1} P(z0,z1) (up to unit)
    #   coeff(z0^2 z1)   = sum_{z0,z1} z1 * P(z0,z1) (wait: sum z1 * z1^2 = sum z1^3 = sum z1 = 0, sum z1 * z1 = 2!)
    #   coeff(z0 z1^2)   = sum_{z0,z1} z0 * P(z0,z1)
    for i in range(n):
        for j in range(n):
            s22 = sum(M[z0][z1][i][j] for z0 in range(3) for z1 in range(3)) % 3
            s21 = sum(z1 * M[z0][z1][i][j] for z0 in range(3) for z1 in range(3)) % 3
            s12 = sum(z0 * M[z0][z1][i][j] for z0 in range(3) for z1 in range(3)) % 3
            if s22 != 0 or s21 != 0 or s12 != 0:
                return False, False

    Minv = [[sp_inv(M[z0][z1], J) for z1 in range(3)] for z0 in range(3)]
    # K_X0: M[z0-1][z1] * M[z0][z1]^{-1}
    KX0 = [[m_mul(M[(z0+2)%3][z1], Minv[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid_W_is_symp_C3(KX0, J):
        return False, False
    KX1 = [[m_mul(M[z0][(z1+2)%3], Minv[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid_W_is_symp_C3(KX1, J):
        return False, False
    # Check W_{1,1} = V (X0 X1) V^dag and W_{1,2} = V (X0 X1^2) V^dag!
    K11 = [[m_mul(M[(z0+2)%3][(z1+2)%3], Minv[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    K12 = [[m_mul(M[(z0+2)%3][(z1+1)%3], Minv[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid_W_is_symp_C3(K11, J) or not grid_W_is_symp_C3(K12, J):
        return True, True # VIOLATION FOUND!!
    return True, False

# ===== PART 1: EXHAUSTIVE TEST OVER SL(2, F_3) (d=3, n=3, k=3) =====
J2 = make_J(1)
SL2 = []
for a, b, c, d in product(range(3), repeat=4):
    if (a*d - b*c) % 3 == 1:
        SL2.append(((a, b), (c, d)))
SL2_set = set(SL2)
print(f"[SL(2, F_3)] size = {len(SL2)} (expected 24)")

# Build ALL 3x3 grids M(z0, z1) in SL(2, F_3) of total degree <= 2 with M(0,0) = I:
# Parameterized by: M00=I, M10, M20, M01, M02, M11 in SL2!
# Wait: 24^5 is 7.9M, too big for Python, BUT we know KX0(z0, z1) = M(z0-1, z1) M(z0, z1)^-1
# satisfies KX0(z0-1, z1) KX0(z0, z1)^-1 = R0 (constant with R0^3=I, (R0-I)^2=0)!
# Notice: for z1 = 0, M(z0, 0) satisfies:
#   K(0,0) = M(2,0), K(1,0) = M(1,0)^-1, K(2,0) = M(1,0) M(2,0)^-1
#   R0 = K(2,0) K(0,0)^-1 = M(1,0) M(2,0)^-2, AND R0 = K(0,0) K(1,0)^-1 = M(2,0) M(1,0), AND R0 = K(1,0) K(2,0)^-1 = M(1,0)^-1 M(2,0) M(1,0)^-1!
#   From M(2,0) M(1,0) = R0 (where R0^3=I), M(2,0) = R0 M(1,0)^-1!
#   AND M(1,0) M(2,0)^-2 = R0 => M(1,0) M(1,0) R0^-1 M(1,0) R0^-1 = R0 => HUGE constraint!
# Even simpler: directly enumerate all valid 1D rows (I, A, A2) where K(z0) = M(z0-1) M(z0)^-1 has constant R0!
rows_sl2 = []
I2 = m_id(2)
for A in SL2:
    for A2 in SL2:
        k0 = A2
        k1 = sp_inv(A, J2)
        k2 = m_mul(A, sp_inv(A2, J2))
        r0 = m_mul(k2, sp_inv(k0, J2))
        if m_mul(k0, sp_inv(k1, J2)) == r0 and m_mul(k1, sp_inv(k2, J2)) == r0:
            # Also k0 + k1 + k2 == 0 mod 3!
            if m_add(m_add(k0, k1), k2) == m_zero(2):
                rows_sl2.append((A, A2))
print(f"[SL(2, F_3)] Valid 1D rows (I, M1, M2) for W_X0 in C_3: {len(rows_sl2)}")

# Now pair any valid row (M10, M20) with any valid col (M01, M02) and any M11 in SL2!
# Total = len(rows_sl2)^2 * 24!
hits_n3 = 0
valid_n3 = 0
for M10, M20 in rows_sl2:
    for M01, M02 in rows_sl2:
        # c00=I, c10, c20 determined by (I, M10, M20); c01, c02 by (I, M01, M02)
        # For any M11, c11 = M11 - M10 - M01 + I (mod 3)!
        # Then M(z0, z1) = M(z0, 0) + M(0, z1) - I + z0*z1*c11 (mod 3)!
        for M11 in SL2:
            c11 = m_add(m_sub(m_sub(M11, M10), M01), I2)
            # Check M12, M21, M22 in SL2!
            # M12 = M10 + M02 - I + 2*c11
            M12 = m_sub(m_add(m_sub(m_add(M10, M02), I2), c11), m_sub(m_zero(2), c11))
            # simpler:
            M12 = tuple(tuple((M10[i][j] + M02[i][j] - I2[i][j] + 2*c11[i][j]) % 3 for j in range(2)) for i in range(2))
            if M12 not in SL2_set: continue
            M21 = tuple(tuple((M20[i][j] + M01[i][j] - I2[i][j] + 2*c11[i][j]) % 3 for j in range(2)) for i in range(2))
            if M21 not in SL2_set: continue
            M22 = tuple(tuple((M20[i][j] + M02[i][j] - I2[i][j] + c11[i][j]) % 3 for j in range(2)) for i in range(2))
            if M22 not in SL2_set: continue
            grid = [[I2, M01, M02], [M10, M11, M12], [M20, M21, M22]]
            ok, viol = grid_V_check_symp(grid, J2)
            if ok:
                valid_n3 += 1
                if viol:
                    hits_n3 += 1
                    if hits_n3 <= 3:
                        print(f"!!! SYMPLECTIC VIOLATION AT (d=3, n=3, k=3) !!!")
                        print("  M10=", M10, "M20=", M20, "M01=", M01, "M02=", M02, "M11=", M11)
print(f"[SL(2, F_3) exhaustive deg<=2 grids] valid={valid_n3}, SYMP_VIOLATIONS={hits_n3}")

# ===== PART 2: Sp(4, F_3) (d=3, n=4, k=3) =====
# Build generators of Sp(4, F_3) (size 51,840!) and search for valid grids with W_{1,1} violation!!
print("\n=== PART 2: Sp(4, F_3) (d=3, n=4, k=3) ===")
J4 = make_J(2)
I4 = m_id(4)
# Generators of Sp(4, F_3) acting on (z0, z1, x0, x1)^T:
# S0: z0->z0, x0->x0+z0; H0: z0->x0, x0->-z0; CX01: x0->x0+x1, z1->z1-z0; SWAP
S0_4 = ((1,0,1,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
S1_4 = ((1,0,0,0),(0,1,0,1),(0,0,1,0),(0,0,0,1))
H0_4 = ((0,0,2,0),(0,1,0,0),(1,0,0,0),(0,0,0,1))
H1_4 = ((1,0,0,0),(0,0,0,2),(0,0,1,0),(0,1,0,0))
CX01_4 = ((1,2,0,0),(0,1,0,0),(0,0,1,0),(0,0,1,1))
CZ_4 = ((1,0,0,1),(0,1,1,0),(0,0,1,0),(0,0,0,1))
for nm, G in [("S0",S0_4),("S1",S1_4),("H0",H0_4),("H1",H1_4),("CX01",CX01_4),("CZ",CZ_4)]:
    assert is_sp(G, J4), f"{nm} not symplectic!"

# Look for V = ctrl_0(B) ctrl_1(A) first (i.e. M[z0][z1] = B^{z0} A^{z1})!
# Wait: what conditions on (A, B) in Sp(4, F_3) make V = ctrl_0(B) ctrl_1(A) satisfy W_0, W_1 in C_3^(3)?!
# Look at our d=2 winner: A had order 2 ((A-I)^2=0), B had order 4 (B^2 != I, B^4 = I)!
# Wait: for d=3, test random/structured pairs (A, B) in Sp(4, F_3) with ord(A) in {3, 9}, ord(B) in {3, 9}!
# Even better: BFS to generate all order-3 and order-9 elements of Sp(4, F_3) (or sample 5000 of them)!
gens4 = [S0_4, S1_4, H0_4, H1_4, CX01_4, CZ_4]
# Generate 2000 random elements of Sp(4, F_3) via random walks of length 15
rng = random.Random(42)
ord3 = set()
ord9 = set()
# Add explicit unipotents and their conjugates
for _ in range(15000):
    M = I4
    for _ in range(12):
        M = m_mul(M, rng.choice(gens4))
    o = m_ord(M, 18)
    if o == 3: ord3.add(M)
    elif o == 9: ord9.add(M)
print(f"Sampled Sp(4, F_3): {len(ord3)} order-3 elements, {len(ord9)} order-9 elements")

# Filter order-3 elements with (A-I)^2 == 0!
deg1_a = [A for A in ord3 if m_mul(m_sub(A, I4), m_sub(A, I4)) == m_zero(4)]
print(f"Order-3 elements with (A-I)^2 == 0: {len(deg1_a)}")

# Wait: for M[z0][z1] = B^{z0} A^{z1}:
#   KX0(z0, z1) = M[z0-1][z1] M[z0][z1]^{-1} = B^{z0-1} B^{-z0}!
#   For z0=0: B^2; z0=1: B^{-1}; z0=2: B^{-1}!
#   That's constant if B^3 == I (so B^2 == B^{-1})!
#   Wait: if B^9 == I (B^3 != I), then B^2 != B^{-1}, so KX0(0,z1) = B^2 while KX0(1,z1) = B^{-1} ->
#   R = KX0(0) KX0(1)^{-1} = B^3! And KX0(2) KX0(0)^{-1} = B^{-3}!
#   For R to be CONSTANT across all z0: B^3 == B^{-3} => B^6 == I (impossible if ord(B)=9!)!
#   AHA!! For d=3, B^3 == B^{-3} forces B^6 == I, NOT B^9 == I!
#   WAIT A SECOND!! WHAT ABOUT B OF ORDER 6?! NO, R must satisfy R^3 == I AND (R-I)^2 == 0!
#   If B^9 == I, what is R = B^3 vs B^{-3}? B^{-3} = B^6 = (B^3)^2 != B^3!
#   OH!! WHAT A CATCH!! For d=2, B^{-2} == B^2 automatically because -1 == +1 (mod 2)!!
#   For d=3, -1 != +1 (mod 3), so for a 1D row (I, M1, M2) to have constant R with R^3 = I:
#     Look at what rows_sl2 above found!! Let's print the orders of M1, M2 in rows_sl2!
print("Inspecting valid 1D rows (I, M1, M2) in SL(2, F_3):")
for A, A2 in rows_sl2[:10]:
    print(f"  ord(M1)={m_ord(A)}, ord(M2)={m_ord(A2)}, M2*M1^-2={m_ord(m_mul(A2, m_pow(sp_inv(A, J2), 2)))}")

# WHOA! Check if M2 != M1^2 in rows_sl2!
non_pow = [(A, A2) for A, A2 in rows_sl2 if A2 != m_mul(A, A)]
print(f"Valid 1D rows in SL(2, F_3) with M2 != M1^2: {len(non_pow)} / {len(rows_sl2)}")
for A, A2 in non_pow[:6]:
    k0, k1, k2 = A2, sp_inv(A, J2), m_mul(A, sp_inv(A2, J2))
    r = m_mul(k2, sp_inv(k0, J2))
    print(f"  ord(M1)={m_ord(A)}, ord(M2)={m_ord(A2)}, ord(R)={m_ord(r)}, M1={A}, M2={A2}")

# NOW TEST Sp(4, F_3) WITH GENERAL VALID 1D ROWS (I, M1, M2) (where M2 = R * M1^{-1} with R^3 = I, (R-I)^2 = 0)!!
# Wait: for ANY M1 in Sp(4, F_3) and R in deg1_a:
# Set M2 = R * M1^{-1}? Let's check the EXACT condition for (I, M1, M2) to be a valid 1D C_3 row!
# k0 = M2, k1 = M1^{-1}, k2 = M1 M2^{-1}.
# We need:
#   1) k0 * k1^{-1} = M2 M1 == R
#   2) k1 * k2^{-1} = M1^{-1} M2 M1^{-1} == R  <=>  M2 = M1 R M1
#   3) k2 * k0^{-1} = M1 M2^{-2} == R
#   4) k0 + k1 + k2 == 0 (mod 3)!
# From (1) and (2): R M1^{-1} = M1 R M1  <=>  M1^{-1} R M1^{-1} = R  <=>  M1 R M1 = R^{-1} ??
# Wait: (1) M2 = R M1^{-1}. Substitute into (2): M1^{-1} (R M1^{-1}) M1^{-1} = R => R M1^{-2} = M1 R => M1^{-1} R M1^{-2} = R!
# Wait: if R commutes with M1, then M1^{-3} = I => M1^3 = I!
# WHAT IF R DOES NOT COMMUTE WITH M1?!
# Substitute M2 = R M1^{-1} into (3): M1 (M1 R^{-1} M1 R^{-1}) = R => M1^2 R^{-1} M1 = R^2 = R^{-1}!
# AND (2) says: R M1^{-1} = M1 R M1  <=>  M1^{-1} R M1^{-1} = R (wait: M1^{-1} R M1^{-2} = R => M1 R M1^2 = R)!
# Let's check directly over random M1 in Sp(4, F_3) and R in deg1_a!
valid_1d_4 = []
for R in deg1_a[:80]:
    # Check M1 such that M2 = R * M1^{-1} satisfies (2), (3), (4)!
    # Notice if M1 commutes with R and M1^3 = I: ALWAYS works if (R-I)^2=0!
    # What about NON-COMMUTING M1 (e.g. ord(M1) = 9 or 6 or 2 or 4)?!
    for M1 in list(ord9)[:300] + list(ord3)[:300]:
        M1i = sp_inv(M1, J4)
        M2 = m_mul(R, M1i)
        k0 = M2; k1 = M1i; k2 = m_mul(M1, sp_inv(M2, J4))
        if m_mul(k1, sp_inv(k2, J4)) == R and m_mul(k2, sp_inv(k0, J4)) == R:
            if m_add(m_add(k0, k1), k2) == m_zero(4):
                valid_1d_4.append((M1, M2, R))
print(f"Found {len(valid_1d_4)} valid 1D rows in Sp(4, F_3) (non-power count = {sum(1 for a,b,_ in valid_1d_4 if b != m_mul(a,a))})")
for a, b, r in valid_1d_4[:10]:
    if b != m_mul(a, a):
        print(f"  NON-POWER 1D ROW in Sp(4,F_3): ord(M1)={m_ord(a)}, ord(M2)={m_ord(b)}, ord(R)={m_ord(r)}")

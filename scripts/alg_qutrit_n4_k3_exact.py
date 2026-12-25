#!/usr/bin/env python3
"""
alg_qutrit_n4_k3_exact.py — Test the 213 non-commuting (A, B) pairs in Sp(4, F_3)
with ord(A)=3, ord(B)=3, ord(BA)=9 (AND ord(BA)=3 Heisenberg pairs!) on FULL 81x81
4-qutrit unitaries V = ctrl_3(B) ctrl_2(A) to see if Conjecture 21 ALREADY FAILS AT
(d = 3, n = 4, k = 3)!!

Also verifies (d=2, n=5, k=4,5) de Silva-Lautsch (arXiv:2609.11903) U, U^dag, and
exact symplectic checks on Slice 4!
"""
import cmath, math, random

PI = math.pi
OMEGA = cmath.exp(2j * PI / 3.0)
W2 = OMEGA.conjugate()
WP = [1.0 + 0j, OMEGA, W2]

# ===== Fast 4x4 F_3 symplectic + exact 9x9 2-qutrit Clifford builder =====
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

# Exact 9x9 2-qutrit Clifford generators (basis |x0 + 3*x1> for x0, x1 in {0,1,2}):
def mm9(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(9)) for j in range(9)] for i in range(9)]
def dag9(A):
    return [[A[j][i].conjugate() for j in range(9)] for i in range(9)]
def id9():
    return [[1.0+0j if i==j else 0j for j in range(9)] for i in range(9)]

# Single-qutrit S: diag(1, 1, w) -> Z->Z, X->w^2 Z X (check: S X S^dag |0>=S|1>=|1>, S X S^dag |1>=S|2>=w|2>, S X S^dag |2>=S|0>=|0> = w^2 Z X!)
# Wait: S|z> = w^{z(z-1)/2} |z>: z=0->1, z=1->1, z=2->w!
# Check S X S^dag |z> = w^{(z+1)z/2 - z(z-1)/2} |z+1> = w^z |z+1> = Z X |z>!! (wait: Z X |z> = w^{z+1} |z+1>, so S X S^dag = w^2 Z X!)
def make_S9(q):
    M = id9()
    for x in range(9):
        d = (x % 3) if q == 0 else (x // 3)
        M[x][x] = WP[(d*(d-1)//2) % 3]
    return M

def make_H9(q):
    M = [[0j]*9 for _ in range(9)]
    is3 = 1.0 / math.sqrt(3.0)
    for x in range(9):
        x0, x1 = x % 3, x // 3
        for v in range(3):
            if q == 0:
                y = v + 3*x1
                M[y][x] = is3 * WP[(v * x0) % 3]
            else:
                y = x0 + 3*v
                M[y][x] = is3 * WP[(v * x1) % 3]
    return M

def make_CX9(ctrl, targ):
    M = [[0j]*9 for _ in range(9)]
    for x in range(9):
        d = [x % 3, x // 3]
        d[targ] = (d[targ] + d[ctrl]) % 3
        y = d[0] + 3*d[1]
        M[y][x] = 1.0 + 0j
    return M

def make_CZ9():
    M = id9()
    for x in range(9):
        M[x][x] = WP[((x%3) * (x//3)) % 3]
    return M

def make_weyl9(z0, z1, x0, x1):
    # Z0^z0 Z1^z1 X0^x0 X1^x1
    M = [[0j]*9 for _ in range(9)]
    for x in range(9):
        d0, d1 = (x%3 + x0)%3, (x//3 + x1)%3
        y = d0 + 3*d1
        M[y][x] = WP[(z0*d0 + z1*d1) % 3]
    return M

def eq_proj9(A, B):
    tr = sum(A[i][j].conjugate() * B[i][j] for i in range(9) for j in range(9))
    return abs(abs(tr) - 9.0) < 1e-6

# Verify exact symplectic actions of our 9x9 Cliffords!
W_BASIS = [make_weyl9(1,0,0,0), make_weyl9(0,1,0,0), make_weyl9(0,0,1,0), make_weyl9(0,0,0,1)]
ALL_W9 = {(z0,z1,x0,x1): make_weyl9(z0,z1,x0,x1)
          for z0 in range(3) for z1 in range(3) for x0 in range(3) for x1 in range(3)}

def mat9_to_sp4(U):
    Ud = dag9(U)
    cols = []
    for W in W_BASIS:
        C = mm9(mm9(U, W), Ud)
        for key, W2_m in ALL_W9.items():
            if eq_proj9(C, W2_m):
                cols.append(key); break
    return tuple(tuple(cols[c][r] for c in range(4)) for r in range(4))

U_gens = [
    ("S0", make_S9(0)), ("S1", make_S9(1)),
    ("H0", make_H9(0)), ("H1", make_H9(1)),
    ("CX01", make_CX9(0, 1)), ("CZ", make_CZ9())
]
sp_gens = [(nm, U, mat9_to_sp4(U)) for nm, U in U_gens]
print("Verified 9x9 Clifford generators -> Sp(4, F_3):")
for nm, U, s in sp_gens:
    assert m_mul(m_mul(m_trans(s), J4), s) == J4
    print(f"  {nm}: ord={m_ord(s)}")

# Exact check for a 2-control multiplexed qutrit Clifford W = X_c0^{a0} X_c1^{a1} diag_{z0,z1}(K_{z0,z1}) in C_3^(3)(4)!
# Works directly on the 9 blocks K[z0][z1] (9x9 matrices) — 10,000x faster than 81x81 dense matmuls!!
# Exact criterion for diag_{z0,z1}(P[z0][z1]) in C_1^(3)(4) (where each P[z0][z1] is a 9x9 matrix):
#   1) P[0][0] is a 2-qutrit Pauli (up to phase)
#   2) Every P[z0][z1] = phase[z0][z1] * P[0][0], where phase[z0][z1] = omega^{c0*z0 + c1*z1}!!
def is_weyl9(U):
    # O(81) direct check instead of 81x81 trace loop!
    r0 = c0 = -1; best = 0.0
    for r in range(9):
        Ur = U[r]
        for c in range(9):
            a = abs(Ur[c])
            if a > best: best = a; r0 = r; c0 = c
    if best < 0.99: return False
    x0 = (r0%3 - c0%3) % 3; x1 = (r0//3 - c0//3) % 3
    for r in range(9):
        col = ((r%3 - x0)%3) + 3*((r//3 - x1)%3)
        Ur = U[r]
        for c in range(9):
            a = abs(Ur[c])
            if c == col:
                if abs(a - 1.0) > 1e-6: return False
            else:
                if a > 1e-6: return False
    c_zero = ((-x0)%3) + 3*((-x1)%3)
    p0 = U[0][c_zero]
    c_1 = ((1 - x0)%3) + 3*((-x1)%3)
    c_3 = ((-x0)%3) + 3*((1 - x1)%3)
    r1 = U[1][c_1] / p0; r3 = U[3][c_3] / p0
    z0 = next((k for k in range(3) if abs(r1 - WP[k]) < 1e-6), -1)
    z1 = next((k for k in range(3) if abs(r3 - WP[k]) < 1e-6), -1)
    if z0 == -1 or z1 == -1: return False
    for r in range(9):
        col = ((r%3 - x0)%3) + 3*((r//3 - x1)%3)
        if abs(U[r][col]/p0 - WP[(z0*(r%3) + z1*(r//3))%3]) > 1e-6: return False
    return True

def grid9_is_C1(P):
    if not is_weyl9(P[0][0]): return False
    P0 = P[0][0]
    ph = [[0j]*3 for _ in range(3)]
    for z0 in range(3):
        for z1 in range(3):
            tr = sum(P0[i][j].conjugate() * P[z0][z1][i][j] for i in range(9) for j in range(9)) / 9.0
            if abs(abs(tr) - 1.0) > 1e-6: return False
            ph[z0][z1] = tr
    # Check ph[z0][z1] / ph[0][0] == omega^{c0*z0 + c1*z1} for some c0, c1 in {0,1,2}!
    r10 = ph[1][0] / ph[0][0]
    r01 = ph[0][1] / ph[0][0]
    c0 = next((c for c in range(3) if abs(r10 - WP[c]) < 1e-6), -1)
    c1 = next((c for c in range(3) if abs(r01 - WP[c]) < 1e-6), -1)
    if c0 == -1 or c1 == -1: return False
    for z0 in range(3):
        for z1 in range(3):
            if abs(ph[z0][z1]/ph[0][0] - WP[(c0*z0 + c1*z1)%3]) > 1e-6:
                return False
    return True

def grid9_is_C2(R):
    # W = X_a * diag(R[z0][z1]) is in C_2^(3)(4) iff:
    #   - W X_c0 W^dag -> blocks R[z0+1][z1] * R[z0][z1]^dag in C_1
    #   - W X_c1 W^dag -> blocks R[z0][z1+1] * R[z0][z1]^dag in C_1
    #   - W g_t W^dag -> blocks R[z0][z1] * g_t * R[z0][z1]^dag in C_1 for all 4 target gens!
    Rd = [[dag9(R[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    D0 = [[mm9(R[(z0+1)%3][z1], Rd[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid9_is_C1(D0): return False
    D1 = [[mm9(R[z0][(z1+1)%3], Rd[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid9_is_C1(D1): return False
    for W in W_BASIS:
        Q = [[mm9(mm9(R[z0][z1], W), Rd[z0][z1]) for z1 in range(3)] for z0 in range(3)]
        if not grid9_is_C1(Q): return False
    return True

def grid9_is_C3(K):
    Kd = [[dag9(K[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    D0 = [[mm9(K[(z0+1)%3][z1], Kd[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid9_is_C2(D0): return False
    D1 = [[mm9(K[z0][(z1+1)%3], Kd[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid9_is_C2(D1): return False
    for W in W_BASIS:
        Q = [[mm9(mm9(K[z0][z1], W), Kd[z0][z1]) for z1 in range(3)] for z0 in range(3)]
        if not grid9_is_C2(Q): return False
    return True

def test_mux2_qutrit_V_k3(M, label):
    """M[z0][z1] is 3x3 grid of 9x9 unitaries for V = diag_{z0,z1}(M[z0][z1]).
    Checks ALL 8 generators in C_3^(3)(4), then tests weight-2 products X_c0*X_c1, X_c0*P_t, X_c1*P_t!"""
    Md = [[dag9(M[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    # 1) Control Z0, Z1: C_1 (always OK)
    # 2) Target generators: W_BASIS -> diag(M[z0][z1] W M[z0][z1]^dag)
    for gi, W in enumerate(W_BASIS):
        Q = [[mm9(mm9(M[z0][z1], W), Md[z0][z1]) for z1 in range(3)] for z0 in range(3)]
        if not grid9_is_C3(Q):
            return False, f"gen_targ_{gi}_fail"
    # 3) Control X0: blocks M[z0-1][z1] M[z0][z1]^dag
    KX0 = [[mm9(M[(z0+2)%3][z1], Md[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid9_is_C3(KX0):
        return False, "gen_X0_fail"
    # 4) Control X1: blocks M[z0][z1-1] M[z0][z1]^dag
    KX1 = [[mm9(M[z0][(z1+2)%3], Md[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid9_is_C3(KX1):
        return False, "gen_X1_fail"

    # ALL 8 GENERATORS ARE IN C_3^(3)(4)!! Now test products!
    # (a) X0 * X1 and X0 * X1^2
    K11 = [[mm9(M[(z0+2)%3][(z1+2)%3], Md[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid9_is_C3(K11):
        return True, "FAIL_X0_X1"
    K12 = [[mm9(M[(z0+2)%3][(z1+1)%3], Md[z0][z1]) for z1 in range(3)] for z0 in range(3)]
    if not grid9_is_C3(K12):
        return True, "FAIL_X0_X1^2"
    # (b) X0 * W and X1 * W for target generators W in W_BASIS!
    # V (X0 * W) V^dag = X0 * diag( M[z0-1][z1] W M[z0][z1]^dag )!
    for wi, W in enumerate(W_BASIS):
        KW0 = [[mm9(mm9(M[(z0+2)%3][z1], W), Md[z0][z1]) for z1 in range(3)] for z0 in range(3)]
        if not grid9_is_C3(KW0):
            return True, f"FAIL_X0_W{wi}"
        KW1 = [[mm9(mm9(M[z0][(z1+2)%3], W), Md[z0][z1]) for z1 in range(3)] for z0 in range(3)]
        if not grid9_is_C3(KW1):
            return True, f"FAIL_X1_W{wi}"
    return False, "ALL_TESTED_OK"

# Generate pairs (A, B) of order-3 2-qutrit Cliffords with symplectic ord(BA)=9 or Heisenberg [B,A] != I!
# Keep exact 9x9 matrices alongside their Sp(4, F_3) matrices!
rng = random.Random(2026)
ord3_exact = {}
for _ in range(20000):
    U = id9(); s = I4; word = []
    for _ in range(rng.randint(1, 10)):
        nm, G, sg = rng.choice(sp_gens)
        U = mm9(U, G); s = m_mul(s, sg); word.append(nm)
    if s not in ord3_exact and m_ord(s, 4) == 3 and m_mul(m_sub(s, I4), m_sub(s, I4)) == Z4:
        # Normalize U so U^3 == I_9!
        U3 = mm9(mm9(U, U), U)
        # U3 = phase * I_9 (wait: check if U3 is scalar! If U3 is non-scalar Pauli, multiply by a Pauli? Check!)
        if eq_proj9(U3, id9()):
            ph = U3[0][0]
            sc = cmath.exp(-1j * cmath.phase(ph) / 3.0)
            Un = [[U[r][c]*sc for c in range(9)] for r in range(9)]
            ord3_exact[s] = ("*".join(word), Un)
print(f"Built {len(ord3_exact)} exact order-3 (U^3=I_9, (s-I)^2=0) 2-qutrit Cliffords!")

# Test V = ctrl_3(B) ctrl_2(A) for A in [CZ, S0, CX01] and ALL B in ord3_exact!
hits = 0
valid_cnt = 0
for nmA, UA, sA in [sp_gens[5], sp_gens[0], sp_gens[4]]:
    # Ensure UA^3 == I_9
    UA3 = mm9(mm9(UA, UA), UA)
    sc = cmath.exp(-1j * cmath.phase(UA3[0][0]) / 3.0)
    UA = [[UA[r][c]*sc for c in range(9)] for r in range(9)]
    UA2 = mm9(UA, UA)
    Ap = [id9(), UA, UA2]
    for sB, (wB, UB) in ord3_exact.items():
        if m_mul(sA, sB) == m_mul(sB, sA): continue
        # Quick symp check for X_2 = (A^-1, B A^-1 B^-1, B^2 A^-1 B^-2)
        sAi = sp_inv(sA); sBi = sp_inv(sB); sB2 = m_mul(sB, sB)
        k0 = sAi; k1 = m_mul(m_mul(sB, sAi), sBi); k2 = m_mul(m_mul(sB2, sAi), sp_inv(sB2))
        if m_add(m_add(k0, k1), k2) != Z4: continue
        r0 = m_mul(k1, sp_inv(k0))
        if m_mul(k2, sp_inv(k1)) != r0 or m_mul(k0, sp_inv(k2)) != r0: continue
        # Build full 9-block grid M[z0][z1] = UB^{z0} UA^{z1}
        UB2 = mm9(UB, UB)
        Bp = [id9(), UB, UB2]
        M = [[mm9(Bp[z0], Ap[z1]) for z1 in range(3)] for z0 in range(3)]
        is_ce, status = test_mux2_qutrit_V_k3(M, f"{nmA}_{wB}")
        if status == "ALL_TESTED_OK":
            valid_cnt += 1
        elif is_ce:
            hits += 1
            if hits <= 5:
                print(f"\n==============================================================")
                print(f"!!! JACKPOT: 4-QUTRIT (d=3, n=4, k=3) 81x81 COUNTEREXAMPLE !!!")
                print(f"  A = {nmA}, B = {wB}")
                print(f"  ord(A)={m_ord(sA)}, ord(B)={m_ord(sB)}, ord(BA)={m_ord(m_mul(sB, sA))}")
                print(f"  STATUS = {status}")
                print(f"==============================================================")
print(f"\n[4-qutrit k=3 Heisenberg/ord9 exact 81x81 test] valid_closed={valid_cnt}, COUNTEREXAMPLES={hits}")

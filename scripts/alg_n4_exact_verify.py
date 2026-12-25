#!/usr/bin/env python3
"""
alg_n4_exact_verify.py — 100% EXACT algebraic verification (zero floats!) of the
4-qubit (16x16) counterexamples to De Silva Conjecture 1 (2011.00127) /
Bao et al. Conjecture 21 (2605.26983) at (d=2, n=4, k=3)!

Uses exact ring arithmetic in Q(sqrt(2), i): every number is a + b*sqrt(2) + c*i + d*i*sqrt(2)
with exact Python Fractions (a, b, c, d)!
Also searches all 144 Sp(4,2) symplectic violations to find the SIMPLEST real / rational
4-qubit counterexample V = diag(I_4, A, B, C) and checks the EXACT level of V (X_2 X_3) V^dag!
"""
from fractions import Fraction
from collections import deque

# ===== Exact arithmetic in Q(sqrt(2), i) =====
# Element = (a, b, c, d) representing a + b*s2 + c*i + d*i*s2, all Fractions.
ZERO = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
ONE  = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
MONE = (Fraction(-1), Fraction(0), Fraction(0), Fraction(0))
IMG  = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
INV_S2 = (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(0))
MINV_S2 = (Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(0))

def qadd(x, y):
    return (x[0]+y[0], x[1]+y[1], x[2]+y[2], x[3]+y[3])

def qsub(x, y):
    return (x[0]-y[0], x[1]-y[1], x[2]-y[2], x[3]-y[3])

def qneg(x):
    return (-x[0], -x[1], -x[2], -x[3])

def qconj(x):
    return (x[0], x[1], -x[2], -x[3])

def qmul(x, y):
    a1, b1, c1, d1 = x
    a2, b2, c2, d2 = y
    # (a1 + b1 s2 + i(c1 + d1 s2)) * (a2 + b2 s2 + i(c2 + d2 s2))
    # Re = (a1 a2 + 2 b1 b2 - c1 c2 - 2 d1 d2) + (a1 b2 + b1 a2 - c1 d2 - d1 c2) s2
    # Im = (a1 c2 + 2 b1 d2 + c1 a2 + 2 d1 b2) + (a1 d2 + b1 c2 + c1 b2 + d1 a2) s2
    return (
        a1*a2 + 2*b1*b2 - c1*c2 - 2*d1*d2,
        a1*b2 + b1*a2 - c1*d2 - d1*c2,
        a1*c2 + 2*b1*d2 + c1*a2 + 2*d1*b2,
        a1*d2 + b1*c2 + c1*b2 + d1*a2,
    )

def qis_zero(x):
    return x == ZERO

def qis_real(x):
    return x[2] == 0 and x[3] == 0

def qis_rat(x):
    return x[1] == 0 and x[2] == 0 and x[3] == 0

def qnorm2(x):
    # x * conj(x) = (r0, r1, 0, 0)
    return qmul(x, qconj(x))

def qdiv_unit(x, y):
    """Exact x / y assuming |y|^2 == 1 (so y^{-1} = conj(y))!"""
    assert qnorm2(y) == ONE
    return qmul(x, qconj(y))

def mat_mul(A, B):
    n = len(A)
    C = [[ZERO]*n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        for k in range(n):
            aik = Ai[k]
            if aik == ZERO: continue
            Bk = B[k]
            Ci = C[i]
            for j in range(n):
                if Bk[j] != ZERO:
                    Ci[j] = qadd(Ci[j], qmul(aik, Bk[j]))
    return C

def mat_dag(A):
    n = len(A)
    return [[qconj(A[j][i]) for j in range(n)] for i in range(n)]

def is_unitary(A):
    n = len(A)
    P = mat_mul(mat_dag(A), A)
    for i in range(n):
        for j in range(n):
            if P[i][j] != (ONE if i == j else ZERO):
                return False
    return True

def conj_pauli_exact(U, zmask, xmask):
    n = len(U)
    sgn = [MONE if (bin(zmask & k).count("1") & 1) else ONE for k in range(n)]
    Out = [[ZERO]*n for _ in range(n)]
    for i in range(n):
        Ui = U[i]
        for j in range(n):
            Uj = U[j]
            s = ZERO
            for k in range(n):
                uik = Ui[k]
                if uik == ZERO: continue
                ujk = Uj[k ^ xmask]
                if ujk == ZERO: continue
                term = qmul(uik, qconj(ujk))
                if sgn[k] == MONE: term = qneg(term)
                s = qadd(s, term)
            Out[i][j] = s
    return Out

def is_C1_exact(U):
    N = len(U)
    nq = N.bit_length() - 1
    # Find unique nonzero in row 0
    xmask = -1
    for c in range(N):
        if U[0][c] != ZERO:
            if xmask != -1: return False
            xmask = c
    if xmask == -1: return False
    p0 = U[0][xmask]
    if qnorm2(p0) != ONE: return False
    # Check support strictly r ^ c == xmask
    for r in range(N):
        for c in range(N):
            if (r ^ c) == xmask:
                if qnorm2(U[r][c]) != ONE: return False
            else:
                if U[r][c] != ZERO: return False
    zmask = 0
    for q in range(nq):
        r = 1 << q
        ratio = qdiv_unit(U[r][r ^ xmask], p0)
        if ratio == ONE:
            pass
        elif ratio == MONE:
            zmask |= (1 << q)
        else:
            return False
    for r in range(N):
        exp = MONE if (bin(zmask & r).count("1") & 1) else ONE
        if qdiv_unit(U[r][r ^ xmask], p0) != exp:
            return False
    return True

def is_C2_exact(U):
    nq = len(U).bit_length() - 1
    for q in range(nq):
        if not is_C1_exact(conj_pauli_exact(U, 1<<q, 0)): return False
        if not is_C1_exact(conj_pauli_exact(U, 0, 1<<q)): return False
    return True

def is_C3_exact(U):
    nq = len(U).bit_length() - 1
    for q in range(nq):
        if not is_C2_exact(conj_pauli_exact(U, 1<<q, 0)): return False
        if not is_C2_exact(conj_pauli_exact(U, 0, 1<<q)): return False
    return True

def is_C4_exact(U):
    N = len(U)
    for z in range(N):
        for x in range(N):
            if z == 0 and x == 0: continue
            if not is_C3_exact(conj_pauli_exact(U, z, x)): return False
    return True

# ===== Build Sp(4, 2) and shortest gate-word Clifford representatives =====
ID4_S = 0x8421
J4_S  = 0x2184
def mul_m4(A, B):
    br = [(B >> (4*k)) & 15 for k in range(4)]
    C = 0
    for r in range(4):
        ar = (A >> (4*r)) & 15
        cr = 0
        for k in range(4):
            if (ar >> k) & 1: cr ^= br[k]
        C |= cr << (4*r)
    return C
def trans_m4(A):
    T = 0
    for r in range(4):
        for c in range(4):
            if (A >> (4*r + c)) & 1: T |= 1 << (4*c + r)
    return T
def inv_sp4(M): return mul_m4(mul_m4(J4_S, trans_m4(M)), J4_S)

def symp_W_C3_ok(K0, K1, K2, K3):
    if (K0 ^ K1 ^ K2 ^ K3) != 0: return False
    K0i = inv_sp4(K0)
    R0 = mul_m4(K1, K0i)
    if mul_m4(R0, R0) != ID4_S: return False
    if R0 != mul_m4(K3, inv_sp4(K2)): return False
    S0 = mul_m4(K2, K0i)
    if mul_m4(S0, S0) != ID4_S: return False
    if S0 != mul_m4(K3, inv_sp4(K1)): return False
    return True

# Exact 4x4 generators over Q(sqrt(2), i):
# Note: H0, H1, CX01, CX10, CZ, SWAP are ALL REAL! S0, S1 are complex.
# Let's include REAL generators FIRST in BFS so shortest words prefer REAL orthogonal matrices!
ID4 = [[ONE if i==j else ZERO for j in range(4)] for i in range(4)]
H0 = [
    [INV_S2, INV_S2, ZERO, ZERO],
    [INV_S2, MINV_S2, ZERO, ZERO],
    [ZERO, ZERO, INV_S2, INV_S2],
    [ZERO, ZERO, INV_S2, MINV_S2],
]
H1 = [
    [INV_S2, ZERO, INV_S2, ZERO],
    [ZERO, INV_S2, ZERO, INV_S2],
    [INV_S2, ZERO, MINV_S2, ZERO],
    [ZERO, INV_S2, ZERO, MINV_S2],
]
CX01 = [ # ctrl=bit0, targ=bit1: 1<->3
    [ONE, ZERO, ZERO, ZERO],
    [ZERO, ZERO, ZERO, ONE],
    [ZERO, ZERO, ONE, ZERO],
    [ZERO, ONE, ZERO, ZERO],
]
CX10 = [ # ctrl=bit1, targ=bit0: 2<->3
    [ONE, ZERO, ZERO, ZERO],
    [ZERO, ONE, ZERO, ZERO],
    [ZERO, ZERO, ZERO, ONE],
    [ZERO, ZERO, ONE, ZERO],
]
CZ = [
    [ONE, ZERO, ZERO, ZERO],
    [ZERO, ONE, ZERO, ZERO],
    [ZERO, ZERO, ONE, ZERO],
    [ZERO, ZERO, ZERO, MONE],
]
SWAP = [
    [ONE, ZERO, ZERO, ZERO],
    [ZERO, ZERO, ONE, ZERO],
    [ZERO, ONE, ZERO, ZERO],
    [ZERO, ZERO, ZERO, ONE],
]
S0 = [
    [ONE, ZERO, ZERO, ZERO],
    [ZERO, IMG, ZERO, ZERO],
    [ZERO, ZERO, ONE, ZERO],
    [ZERO, ZERO, ZERO, IMG],
]
S1 = [
    [ONE, ZERO, ZERO, ZERO],
    [ZERO, ONE, ZERO, ZERO],
    [ZERO, ZERO, IMG, ZERO],
    [ZERO, ZERO, ZERO, IMG],
]

# Compute exact symplectic 4x4 matrix of a 2-qubit Clifford U on basis (Z0, Z1, X0, X1):
def cliff_to_sp4(U):
    basis = [(1,0), (2,0), (0,1), (0,2)]
    M = 0
    for col, (z, x) in enumerate(basis):
        C = conj_pauli_exact(U, z, x)
        # Extract xmask and zmask of Pauli C
        xm = [c for c in range(4) if C[0][c] != ZERO][0]
        p0 = C[0][xm]
        zm = 0
        for q in range(2):
            if qdiv_unit(C[1<<q][(1<<q)^xm], p0) == MONE:
                zm |= (1 << q)
        vec = zm | (xm << 2)
        for row in range(4):
            if (vec >> row) & 1:
                M |= (1 << (4*row + col))
    return M

gen_list = [
    ("H0", H0), ("H1", H1), ("CX01", CX01), ("CX10", CX10), ("CZ", CZ), ("SWAP", SWAP),
    ("S0", S0), ("S1", S1),
]
s_gens = [(name, U, cliff_to_sp4(U)) for name, U in gen_list]

# First BFS using ONLY REAL generators to see which Sp(4,2) elements have REAL representatives!
real_reps = {ID4_S: ("I", ID4)}
q = deque([ID4_S])
while q:
    u = q.popleft()
    w, M = real_reps[u]
    for name, U, sU in s_gens[:6]: # ONLY REAL!
        v = mul_m4(u, sU)
        if v not in real_reps:
            nw = name if w == "I" else f"{w}*{name}"
            real_reps[v] = (nw, mat_mul(M, U))
            q.append(v)
print(f"Real subgroup of Sp(4,2) generated by <H, CX, CZ, SWAP>: size = {len(real_reps)} / 720")

# Full BFS over all 720 of Sp(4,2)
all_reps = dict(real_reps)
q = deque(list(real_reps.keys()))
while q:
    u = q.popleft()
    w, M = all_reps[u]
    for name, U, sU in s_gens:
        v = mul_m4(u, sU)
        if v not in all_reps:
            nw = name if w == "I" else f"{w}*{name}"
            all_reps[v] = (nw, mat_mul(M, U))
            q.append(v)
assert len(all_reps) == 720

# Find ALL symplectic violations (A, B, C) with A in conjugacy reps, preferring REAL A, B, C!
sp4_list = list(all_reps.keys())
sp4_inv = {m: inv_sp4(m) for m in sp4_list}

# Check conjugacy classes
vis = set()
creps = []
for m in sp4_list:
    if m in vis: continue
    creps.append(m)
    for g in sp4_list:
        vis.add(mul_m4(mul_m4(g, m), sp4_inv[g]))

real_hits = []
rat_hits = []
any_hits = []

for A in creps:
    A2 = mul_m4(A, A)
    if mul_m4(A2, A2) != ID4_S: continue
    Ai = sp4_inv[A]
    for B in sp4_list:
        B2 = mul_m4(B, B)
        if mul_m4(B2, B2) != ID4_S: continue
        Bi = sp4_inv[B]
        for C in sp4_list:
            Ci = sp4_inv[C]
            if not symp_W_C3_ok(A, Ai, mul_m4(C, Bi), mul_m4(B, Ci)): continue
            if not symp_W_C3_ok(B, mul_m4(C, Ai), Bi, mul_m4(A, Ci)): continue
            if not symp_W_C3_ok(C, mul_m4(B, Ai), mul_m4(A, Bi), Ci):
                any_hits.append((A, B, C))
                if A in real_reps and B in real_reps and C in real_reps:
                    real_hits.append((A, B, C))

print(f"Total symplectic violations: {len(any_hits)}; ALL-REAL triples: {len(real_hits)}")

def build_mux2_exact(A, B, C):
    V = [[ZERO]*16 for _ in range(16)]
    blks = [ID4, A, B, C]
    for b in range(4):
        for r in range(4):
            for c in range(4):
                V[4*b + r][4*b + c] = blks[b][r][c]
    return V

# Sort real_hits (or any_hits) by total gate word length and verify EXACTLY!
cands = real_hits if real_hits else any_hits
cands.sort(key=lambda t: sum(len(all_reps[x][0]) for x in t))

verified_real = []
verified_rat = []
for A_s, B_s, C_s in cands[:40]:
    wA, A = all_reps[A_s]
    wB, B = all_reps[B_s]
    wC, C = all_reps[C_s]
    V = build_mux2_exact(A, B, C)
    if not is_unitary(V): continue
    # Check ALL 8 generators in C_3(4) EXACTLY!
    ok = True
    for q in range(4):
        if not is_C3_exact(conj_pauli_exact(V, 1<<q, 0)): ok = False; break
        if not is_C3_exact(conj_pauli_exact(V, 0, 1<<q)): ok = False; break
    if not ok: continue
    # Verify V (X_2 X_3) V^dag fails C_3(4) EXACTLY!
    W01 = conj_pauli_exact(V, 0, 12)
    if is_C3_exact(W01): continue
    is_r = all(qis_real(V[i][j]) for i in range(16) for j in range(16))
    is_q = all(qis_rat(V[i][j]) for i in range(16) for j in range(16))
    verified_real.append((is_q, is_r, wA, wB, wC, A, B, C, V, W01))
    if is_q: verified_rat.append((wA, wB, wC, A, B, C, V, W01))

print(f"\nEXACTLY VERIFIED 4-qubit counterexamples (among top 40 shortest): {len(verified_real)} (PURE RATIONAL: {len(verified_rat)})")

# Also check if ANY of ALL 144 violations is PURE RATIONAL (no sqrt(2), no i)!
# Wait: rational 2-qubit Cliffords are generated by <H0*H1, CX01, CX10, CZ, SWAP, X, Z>!
rat_reps = {ID4_S: ("I", ID4)}
H01 = mat_mul(H0, H1)
rat_gens = [("H0*H1", H01, cliff_to_sp4(H01)), ("CX01", CX01, cliff_to_sp4(CX01)),
            ("CX10", CX10, cliff_to_sp4(CX10)), ("CZ", CZ, cliff_to_sp4(CZ)), ("SWAP", SWAP, cliff_to_sp4(SWAP))]
q = deque([ID4_S])
while q:
    u = q.popleft()
    w, M = rat_reps[u]
    for name, U, sU in rat_gens:
        v = mul_m4(u, sU)
        if v not in rat_reps:
            nw = name if w == "I" else f"{w}*{name}"
            rat_reps[v] = (nw, mat_mul(M, U))
            q.append(v)
print(f"Pure rational 2-qubit Clifford subgroup size in Sp(4,2): {len(rat_reps)} / 720")

pure_rat_all = [t for t in any_hits if t[0] in rat_reps and t[1] in rat_reps and t[2] in rat_reps]
print(f"Symplectic violations with ALL THREE A,B,C PURE RATIONAL (in M_4(Z[1/2])): {len(pure_rat_all)}")
# Check ALL 144 conjugated by Sp(4,2) to see if ANY conjugate triple is all pure rational!
found_rat_ce = None
for A_s, B_s, C_s in any_hits:
    for g in sp4_list:
        gi = sp4_inv[g]
        Ag = mul_m4(mul_m4(g, A_s), gi)
        if Ag not in rat_reps: continue
        Bg = mul_m4(mul_m4(g, B_s), gi)
        if Bg not in rat_reps: continue
        Cg = mul_m4(mul_m4(g, C_s), gi)
        if Cg not in rat_reps: continue
        wA, A = rat_reps[Ag]; wB, B = rat_reps[Bg]; wC, C = rat_reps[Cg]
        V = build_mux2_exact(A, B, C)
        ok = True
        for qb in range(4):
            if not is_C3_exact(conj_pauli_exact(V, 1<<qb, 0)): ok = False; break
            if not is_C3_exact(conj_pauli_exact(V, 0, 1<<qb)): ok = False; break
        if ok and not is_C3_exact(conj_pauli_exact(V, 0, 12)):
            found_rat_ce = (wA, wB, wC, A, B, C, V)
            break
    if found_rat_ce: break

if found_rat_ce:
    wA, wB, wC, A, B, C, V = found_rat_ce
    print("\n*** PURE RATIONAL O(16) cap M_16(Z[1/2]) 4-QUBIT COUNTEREXAMPLE FOUND!! ***")
    print(f"  A = {wA}\n  B = {wB}\n  C = {wC}")
else:
    print("No pure rational triple among the 144 Sp(4,2) violations (uses 1/sqrt(2)).")

# Print the SIMPLEST verified counterexample in full detail!
best = found_rat_ce if found_rat_ce else verified_real[0]
if found_rat_ce:
    wA, wB, wC, A, B, C, V = found_rat_ce
    W01 = conj_pauli_exact(V, 0, 12)
    is_q, is_r = True, True
else:
    is_q, is_r, wA, wB, wC, A, B, C, V, W01 = verified_real[0]

print(f"\n================ CHAMP 4-QUBIT COUNTEREXAMPLE (d=2, n=4, k=3) ================")
print(f"Pure rational: {is_q}, Pure real: {is_r}")
print(f"  A = {wA}")
print(f"  B = {wB}")
print(f"  C = {wC}")
print(f"  Unitary check V^dag V == I_16: {is_unitary(V)}")
print("Exact generator conjugate levels:")
for q in range(4):
    TZ = conj_pauli_exact(V, 1<<q, 0)
    TX = conj_pauli_exact(V, 0, 1<<q)
    lz = 1 if is_C1_exact(TZ) else (2 if is_C2_exact(TZ) else (3 if is_C3_exact(TZ) else 99))
    lx = 1 if is_C1_exact(TX) else (2 if is_C2_exact(TX) else (3 if is_C3_exact(TX) else 99))
    print(f"  qubit {q}: V Z_{q} V^dag in C_{lz},  V X_{q} V^dag in C_{lx}")

# Count ALL failing Paulis among the 255 non-identity Paulis!
fail_list = []
for z in range(16):
    for x in range(16):
        if z == 0 and x == 0: continue
        if not is_C3_exact(conj_pauli_exact(V, z, x)):
            fail_list.append((z, x))
print(f"Total failing Paulis out of 255: {len(fail_list)}")
print(f"First 10 failing (z, x): {fail_list[:10]}")

# Check if W01 = V (X_2 X_3) V^dag is in C_4(4) or NOT EVEN in C_4(4)!
in_c4 = is_C4_exact(W01)
print(f"Is W01 = V (X_2 X_3) V^dag in C_4(4)? {in_c4}")

# Check orders of C, B*A^-1, etc.
A_s, B_s, C_s = cliff_to_sp4(A), cliff_to_sp4(B), cliff_to_sp4(C)
def sp_ord(M):
    cur = M
    for k in range(1, 20):
        if cur == ID4_S: return k
        cur = mul_m4(cur, M)
    return -1
print(f"Symplectic orders: ord(A)={sp_ord(A_s)}, ord(B)={sp_ord(B_s)}, ord(C)={sp_ord(C_s)}, "
      f"ord(C*B^-1)={sp_ord(mul_m4(C_s, sp4_inv[B_s]))}, ord(C*A^-1)={sp_ord(mul_m4(C_s, sp4_inv[A_s]))}, "
      f"ord(B*A^-1)={sp_ord(mul_m4(B_s, sp4_inv[A_s]))}")
# Check C * (B A^-1)^-1 order (which drives Delta_{X_c0}(W01)!)
K_w01 = mul_m4(mul_m4(B_s, sp4_inv[A_s]), sp4_inv[C_s])
print(f"Symplectic order of (B A^-1) C^-1 = {sp_ord(K_w01)} (if divisible by 3 -> W01 NOT IN C_inf!!)")
# Also check exact matrix order of (B A^dag) C^dag:
BA_d = mat_mul(B, mat_dag(A))
R_w01 = mat_mul(BA_d, mat_dag(C))
print(f"Exact symplectic order of R_w01 = B A^dag C^dag: {sp_ord(cliff_to_sp4(R_w01))}")

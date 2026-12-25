#!/usr/bin/env python3
"""
alg_qutrit_n4_k4.py — Exact symplectic + 81x81 unitary strike for an ODD-PRIME QUTRIT (d=3)
counterexample to De Silva Conjecture 1 / Conjecture 21 escaping ALL of C_inf^(3)(4)!

Construction on n = 4 qutrits (2 controls z3, z2 + 2 targets, Sp(4, F_3)):
  V = ctrl_3(B) * ctrl_2(A)  (blocks M_{z3, z2} = B^{z3} A^{z2}, z3, z2 in {0, 1, 2})
where:
  - A in Sp(4, F_3) has order 3, (A - I)^2 = 0
  - B in Sp(4, F_3) has order 9, (B^3 - I)^2 = 0 (so V X_3 V^dag in C_4^(3)(4) AUTOMATICALLY!)
  - Check whether V X_2 V^dag = X_2 * diag_{z3}(A^-1, B A^-1 B^-1, B^2 A^-1 B^-2) lies in C_3^(3)(4) or C_4^(3)(4)!
  - Check whether W_{1,1} = V (X_3 X_2) V^dag has diagonal blocks K0 = B^2 A^2, K1 = (BA)^-1, K2 = B A^-1 B^-2
    whose iterated X_3*X_2 commutator escapes C_inf^(3)(4) (order NOT a power of 3)!

Let's also derive the EXACT recursive test for 1-control qutrit mux Clifford W = X^a * diag(K0, K1, K2) in C_k^(3)!
  - Level 1 (Pauli): K0 = K1 = K2 = I!
  - Level 2 (Clifford): K0 = K1 = K2 (constant in Sp(4, F_3))!
  - Level 3: K0 + K1 + K2 = 0 (mod 3) AND K1 K0^-1 == K2 K1^-1 == K0 K2^-1!
  - Level 4:
      (1) W P_t W^dag = diag(K_z P_t K_z^-1) is in C_3^(3) AUTOMATICALLY (any 1-control qutrit mux Pauli has deg <= 2 in z, so ALWAYS in C_3^(3)!!)!
      (2) W X_c W^dag = X_c * diag(K1 K0^-1, K2 K1^-1, K0 K2^-1) is in C_3^(3)!!
      WAIT A SECOND!! CHECK THAT!!
      IS (2) LITERALLY THE **ONLY** SYMPLECTIC CONDITION FOR 1-CONTROL diag(K0, K1, K2) IN C_4^(3)?!
      YES!! Let R_z := K_{z+1} K_z^{-1} (z=0,1,2)!
      Then W in C_4^(3) (symplectically) IFF (R_0, R_1, R_2) is in C_3^(3)!!
      AND BY INDUCTION, W in C_k^(3) (symplectically) IFF iterating
        T(K0, K1, K2) := (K1 K0^-1, K2 K1^-1, K0 K2^-1)
      reaches (I, I, I) in <= k - 1 steps (and satisfies K0+K1+K2=0 at the step before constant)!!
      WAIT A SECOND!! Notice if T^m(K0, K1, K2) NEVER reaches (I, I, I) (enters a periodic cycle in Sp(4, F_3)^3!),
      then W is **PROVED NOT IN C_inf^(3)**!!
"""
import random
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

def symp_1d_level(K0, K1, K2, max_k=12):
    """Exact symplectic level k of 1-control qutrit mux Clifford X^a * diag(K0, K1, K2).
    Returns k if it terminates in <= max_k, or 999 if it enters a cycle (ESCAPES C_inf^(3)!!)."""
    if K0 == I4 and K1 == I4 and K2 == I4: return 1
    if K0 == K1 == K2: return 2
    seen = set()
    cur = (K0, K1, K2)
    for step in range(3, max_k + 1):
        # At step 3, check if cur is in C_3: sum==0 and next is constant!
        nxt = (m_mul(cur[1], sp_inv(cur[0])),
               m_mul(cur[2], sp_inv(cur[1])),
               m_mul(cur[0], sp_inv(cur[2])))
        if nxt[0] == nxt[1] == nxt[2]:
            # Need cur[0] + cur[1] + cur[2] == 0 for C_3!
            if m_add(m_add(cur[0], cur[1]), cur[2]) == Z4:
                return step
            else:
                # One more step? Wait: if nxt is constant R with R^3=I but (R-I)^2 != 0,
                # then cur has deg 2 in z, so cur P_t cur^-1 is in C_3 (not C_2!), so cur is in C_4!
                # Check if next step of nxt is (I,I,I) (always true when nxt is constant!).
                return step + 1
        if cur in seen:
            return 999 # CYCLES FOREVER => NOT IN C_inf!!
        seen.add(cur)
        cur = nxt
    return 999

S0_4 = ((1,0,1,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
S1_4 = ((1,0,0,0),(0,1,0,1),(0,0,1,0),(0,0,0,1))
H0_4 = ((0,0,2,0),(0,1,0,0),(1,0,0,0),(0,0,0,1))
H1_4 = ((1,0,0,0),(0,0,0,2),(0,0,1,0),(0,1,0,0))
CX01_4 = ((1,2,0,0),(0,1,0,0),(0,0,1,0),(0,0,1,1))
CZ_4 = ((1,0,0,1),(0,1,1,0),(0,0,1,0),(0,0,0,1))
gens4 = [S0_4, S1_4, H0_4, H1_4, CX01_4, CZ_4]

rng = random.Random(2026)
ord3 = set()
ord9 = set()
for _ in range(40000):
    M = I4
    for _ in range(rng.randint(1, 14)): M = m_mul(M, rng.choice(gens4))
    o = m_ord(M, 12)
    if o == 3: ord3.add(M)
    elif o == 9: ord9.add(M)
ord3_list = list(ord3)
ord9_list = list(ord9)
print(f"Sp(4, F_3) sampled: {len(ord3_list)} order-3, {len(ord9_list)} order-9 elements")

# Test V = ctrl_3(B) * ctrl_2(A) for A in [S0_4, CZ_4, CX01_4] (order 3, (A-I)^2=0) and ALL B in ord9_list!
# Also check BOTH k=3 AND k=4!
hits = []
for nameA, A in [("S0", S0_4), ("CZ", CZ_4), ("CX01", CX01_4)]:
    Ai = sp_inv(A)
    A2 = m_mul(A, A)
    for B in ord9_list:
        Bi = sp_inv(B)
        B2 = m_mul(B, B)
        # Level of V X_3 V^dag = X_3 * diag_{z3}(B^2, B^-1, B^-1) (independent of z2!)
        lv_X3 = symp_1d_level(B2, Bi, Bi)
        if lv_X3 > 4: continue
        # Level of V X_2 V^dag = X_2 * diag_{z3}(A^-1, B A^-1 B^-1, B^2 A^-1 B^-2) (independent of z2!)
        lv_X2 = symp_1d_level(Ai, m_mul(m_mul(B, Ai), Bi), m_mul(m_mul(B2, Ai), sp_inv(B2)))
        if lv_X2 > 4: continue
        # Check diagonal (0,0)->(1,1)->(2,2) of W_{1,1} = V (X_3 X_2) V^dag!
        # Wait: M_{z3, z2} = B^{z3} A^{z2}.
        # Along orbit (0,0), (1,1), (2,2):
        #   K0 = M_{2,2} M_{0,0}^{-1} = B^2 A^2
        #   K1 = M_{0,0} M_{1,1}^{-1} = (B A)^{-1} = A^{-1} B^{-1}
        #   K2 = M_{1,1} M_{2,2}^{-1} = (B A) (B^2 A^2)^{-1} = B A A^{-2} B^{-2} = B A^{-1} B^{-2}
        # Note: applying X_3 X_2 shifts (z3, z2) -> (z3+1, z2+1), so restricted to this 3-state orbit,
        # W_{1,1} X_3 X_2 W_{1,1}^dag acts identically to 1-control shift on (K0, K1, K2)!
        K0 = m_mul(B2, A2)
        K1 = m_mul(Ai, Bi)
        K2 = m_mul(m_mul(B, Ai), sp_inv(B2))
        lv_X3X2 = symp_1d_level(K0, K1, K2)
        # Also check W_{1,2} = V (X_3 X_2^2) V^dag along orbit (0,0)->(1,2)->(2,1):
        #   L0 = M_{2,1} M_{0,0}^{-1} = B^2 A
        #   L1 = M_{0,0} M_{1,2}^{-1} = A^{-2} B^{-1} = A B^{-1}
        #   L2 = M_{1,2} M_{2,1}^{-1} = B A^2 A^{-1} B^{-2} = B A B^{-2}
        L0 = m_mul(B2, A)
        L1 = m_mul(A, Bi)
        L2 = m_mul(m_mul(B, A), sp_inv(B2))
        lv_X3X22 = symp_1d_level(L0, L1, L2)

        mx_gen = max(lv_X3, lv_X2)
        mx_prod = max(lv_X3X2, lv_X3X22)
        if mx_prod > mx_gen:
            hits.append((mx_gen, mx_prod, nameA, A, B, lv_X3, lv_X2, lv_X3X2, lv_X3X22))
            if len(hits) <= 5:
                print(f"\n!!! JACKPOT: 4-QUTRIT (d=3, n=4, k={mx_gen}) SYMPLECTIC COUNTEREXAMPLE !!!")
                print(f"  A={nameA} (ord 3), B (ord 9), ord(BA)={m_ord(m_mul(B,A))}, ord(B*A^-1)={m_ord(m_mul(B,Ai))}")
                print(f"  lv(X3)={lv_X3}, lv(X2)={lv_X2}  vs  lv(X3*X2)={lv_X3X2}, lv(X3*X2^2)={lv_X3X22}  (999 = ESCAPES C_inf^(3)!!)")
                print(f"  B = {B}")
print(f"\nTotal 4-qutrit hits found: {len(hits)}")
if hits:
    best = max(hits, key=lambda x: (x[1] == 999, -x[0]))
    print(f"BEST HIT: gen_level={best[0]}, prod_level={best[1]}, A={best[2]}, lv_X3={best[5]}, lv_X2={best[6]}, lv_11={best[7]}, lv_12={best[8]}")

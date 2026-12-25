/-
  AllPrimeEscape.lean
  BrightBurrow Labs — Formal Verification of:
    1. Theorem 1 (Universal All-Prime Escape Engine for V_p, EVERY prime p >= 2):
       - Exact order of M = [[0, 1], [-1, 1]] in SL(2, Z/pZ): order 3 for p = 2,
         order 6 for all p >= 3.
       - Exact 2p-dimensional symplectic block decoupling of Q^(1) = Delta_{X_c0 X_c1}(Q^(0))
         into single-qudit Cliffords with qudit-0 blocks (I, ..., I, M, M^{-1}) for ALL p >= 2.
       - Universal constructive Bezout non-vanishing of iterated cyclic differences over
         Z/ell Z (ell = 3 for p = 2, ell = 2 for odd p >= 3) for ALL r : Nat.
       - Consequence: for EVERY prime p >= 2 and EVERY r : Nat, at least one diagonal control
         block of Q^(r+1) has nontrivial qudit-0 symplectic matrix (not congruent to I_2 mod p),
         blocking collapse into C_m^(p)(p+2) for every finite level m.
    2. Theorem 3 (Infinite D_{2^k} Bounded-Jump Family, ALL k >= 3, m = 2^{k-1}):
       - Exact F_2^{2m} symplectic identities A_k^2 = B_k^2 = I, B_k A_k = Cyc_m (order 2^{k-1}),
         binary-expansion chain (I + U^{2^{k-2}})...(I + U)(I + A_k)(z_0) = 1_{2m} != 0,
         and symplectic scalar-phase cancellation lemma.

  Standalone Lean 4 (v4.33.1). Zero Mathlib. Pure kernel proofs.
-/

namespace AllPrimeEscape

-- ============================================================================
-- SECTION 1: EXACT 2x2 INTEGER MATRICES & EXACT ORDER OF M = [[0, 1], [-1, 1]]
-- ============================================================================

structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

namespace Mat2

def id : Mat2 := ⟨1, 0, 0, 1⟩

def negId : Mat2 := ⟨-1, 0, 0, -1⟩

def mul (A B : Mat2) : Mat2 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10,
   A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10,
   A.a10 * B.a01 + A.a11 * B.a11⟩

def det (A : Mat2) : Int :=
  A.a00 * A.a11 - A.a01 * A.a10

def adj (A : Mat2) : Mat2 :=
  ⟨A.a11, -A.a01, -A.a10, A.a00⟩

def pow (A : Mat2) : Nat → Mat2
  | 0 => Mat2.id
  | n + 1 => A.mul (A.pow n)

def ModEq (p : Nat) (A B : Mat2) : Prop :=
  A.a00 % (p : Int) = B.a00 % (p : Int) ∧
  A.a01 % (p : Int) = B.a01 % (p : Int) ∧
  A.a10 % (p : Int) = B.a10 % (p : Int) ∧
  A.a11 % (p : Int) = B.a11 % (p : Int)

theorem id_mul (A : Mat2) : Mat2.id.mul A = A := by
  cases A; simp [Mat2.id, Mat2.mul]

theorem mul_id (A : Mat2) : A.mul Mat2.id = A := by
  cases A; simp [Mat2.id, Mat2.mul]

theorem mul_assoc (A B C : Mat2) : (A.mul B).mul C = A.mul (B.mul C) := by
  cases A; cases B; cases C
  simp only [Mat2.mul, Mat2.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem det_id : Mat2.id.det = 1 := by decide

theorem det_mul (A B : Mat2) : (A.mul B).det = A.det * B.det := by
  cases A with | mk a00 a01 a10 a11 =>
  cases B with | mk b00 b01 b10 b11 =>
  simp only [Mat2.mul, Mat2.det]
  have h :
      (a00 * b00 + a01 * b10) * (a10 * b01 + a11 * b11) -
      (a00 * b01 + a01 * b11) * (a10 * b00 + a11 * b10) =
      (a00 * a11 - a01 * a10) * (b00 * b11 - b01 * b10) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have c1 : a00 * b00 * (a10 * b01) = a00 * b01 * (a10 * b00) := by ac_rfl
    have c2 : a01 * b10 * (a11 * b11) = a01 * b11 * (a11 * b10) := by ac_rfl
    have c3 : a00 * b00 * (a11 * b11) = a00 * a11 * (b00 * b11) := by ac_rfl
    have c4 : a01 * b10 * (a10 * b01) = a01 * a10 * (b01 * b10) := by ac_rfl
    have c5 : a00 * b01 * (a11 * b10) = a00 * a11 * (b01 * b10) := by ac_rfl
    have c6 : a01 * b11 * (a10 * b00) = a01 * a10 * (b00 * b11) := by ac_rfl
    omega
  exact h

theorem det_adj (A : Mat2) : A.adj.det = A.det := by
  cases A with | mk a00 a01 a10 a11 =>
  simp only [Mat2.adj, Mat2.det, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have h1 : a11 * a00 = a00 * a11 := Int.mul_comm _ _
  have h2 : a01 * a10 = a10 * a01 := Int.mul_comm _ _
  omega

theorem mul_adj_of_det_one (A : Mat2) (h : A.det = 1) : A.mul A.adj = Mat2.id := by
  cases A with | mk a00 a01 a10 a11 =>
  simp only [Mat2.det] at h
  simp only [Mat2.mul, Mat2.adj, Mat2.id, Mat2.mk.injEq, Int.mul_neg]
  have c1 : a00 * a01 = a01 * a00 := Int.mul_comm _ _
  have c2 : a10 * a11 = a11 * a10 := Int.mul_comm _ _
  have c3 : a11 * a00 = a00 * a11 := Int.mul_comm _ _
  have c4 : a10 * a01 = a01 * a10 := Int.mul_comm _ _
  omega

theorem adj_mul_of_det_one (A : Mat2) (h : A.det = 1) : A.adj.mul A = Mat2.id := by
  cases A with | mk a00 a01 a10 a11 =>
  simp only [Mat2.det] at h
  simp only [Mat2.mul, Mat2.adj, Mat2.id, Mat2.mk.injEq, Int.neg_mul]
  have c1 : a11 * a00 = a00 * a11 := Int.mul_comm _ _
  have c2 : a11 * a01 = a01 * a11 := Int.mul_comm _ _
  have c3 : a10 * a00 = a00 * a10 := Int.mul_comm _ _
  have c4 : a10 * a01 = a01 * a10 := Int.mul_comm _ _
  omega

theorem adj_mul (A B : Mat2) : (A.mul B).adj = B.adj.mul A.adj := by
  cases A with | mk a00 a01 a10 a11 =>
  cases B with | mk b00 b01 b10 b11 =>
  simp only [Mat2.mul, Mat2.adj, Mat2.mk.injEq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : a10 * b01 = b01 * a10 := Int.mul_comm _ _
    have h2 : a11 * b11 = b11 * a11 := Int.mul_comm _ _
    omega
  · have h1 : a00 * b01 = b01 * a00 := Int.mul_comm _ _
    have h2 : a01 * b11 = b11 * a01 := Int.mul_comm _ _
    omega
  · have h1 : a10 * b00 = b00 * a10 := Int.mul_comm _ _
    have h2 : a11 * b10 = b10 * a11 := Int.mul_comm _ _
    omega
  · have h1 : a00 * b00 = b00 * a00 := Int.mul_comm _ _
    have h2 : a01 * b10 = b10 * a01 := Int.mul_comm _ _
    omega

theorem adj_id : Mat2.id.adj = Mat2.id := by decide

theorem adj_adj (A : Mat2) : A.adj.adj = A := by
  cases A; simp [Mat2.adj]

theorem ModEq.refl (p : Nat) (A : Mat2) : ModEq p A A := ⟨rfl, rfl, rfl, rfl⟩

theorem ModEq.symm {p : Nat} {A B : Mat2} (h : ModEq p A B) : ModEq p B A :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem ModEq.trans {p : Nat} {A B C : Mat2} (h1 : ModEq p A B) (h2 : ModEq p B C) :
    ModEq p A C :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

private theorem int_mul_add_mod_congr (m a1 a2 b1 b2 c1 c2 d1 d2 : Int)
    (ha : a1 % m = a2 % m) (hb : b1 % m = b2 % m)
    (hc : c1 % m = c2 % m) (hd : d1 % m = d2 % m) :
    (a1 * b1 + c1 * d1) % m = (a2 * b2 + c2 * d2) % m := by
  calc (a1 * b1 + c1 * d1) % m
      = ((a1 * b1) % m + (c1 * d1) % m) % m := Int.add_emod _ _ _
    _ = (((a1 % m) * (b1 % m)) % m + ((c1 % m) * (d1 % m)) % m) % m := by
          rw [Int.mul_emod a1 b1 m, Int.mul_emod c1 d1 m]
    _ = (((a2 % m) * (b2 % m)) % m + ((c2 % m) * (d2 % m)) % m) % m := by
          rw [ha, hb, hc, hd]
    _ = ((a2 * b2) % m + (c2 * d2) % m) % m := by
          rw [← Int.mul_emod a2 b2 m, ← Int.mul_emod c2 d2 m]
    _ = (a2 * b2 + c2 * d2) % m := (Int.add_emod _ _ _).symm

theorem ModEq.mul {p : Nat} {A1 A2 B1 B2 : Mat2}
    (hA : ModEq p A1 A2) (hB : ModEq p B1 B2) :
    ModEq p (A1.mul B1) (A2.mul B2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact int_mul_add_mod_congr _ _ _ _ _ _ _ _ _ hA.1 hB.1 hA.2.1 hB.2.2.1
  · exact int_mul_add_mod_congr _ _ _ _ _ _ _ _ _ hA.1 hB.2.1 hA.2.1 hB.2.2.2
  · exact int_mul_add_mod_congr _ _ _ _ _ _ _ _ _ hA.2.2.1 hB.1 hA.2.2.2 hB.2.2.1
  · exact int_mul_add_mod_congr _ _ _ _ _ _ _ _ _ hA.2.2.1 hB.2.1 hA.2.2.2 hB.2.2.2

private theorem int_neg_mod_congr (m a b : Int) (h : a % m = b % m) :
    (-a) % m = (-b) % m := by
  have h1 : (-a) % m = (-(a % m)) % m := by
    have := Int.mul_emod (-1) a m
    have := Int.mul_emod (-1) (a % m) m
    simp only [Int.neg_mul, Int.one_mul, Int.emod_emod] at *
    omega
  have h2 : (-b) % m = (-(b % m)) % m := by
    have := Int.mul_emod (-1) b m
    have := Int.mul_emod (-1) (b % m) m
    simp only [Int.neg_mul, Int.one_mul, Int.emod_emod] at *
    omega
  rw [h1, h2, h]

theorem ModEq.adj {p : Nat} {A B : Mat2} (h : ModEq p A B) :
    ModEq p A.adj B.adj :=
  ⟨h.2.2.2, int_neg_mod_congr _ _ _ h.2.1, int_neg_mod_congr _ _ _ h.2.2.1, h.1⟩

end Mat2

/-- Symplectic matrix of the quadratic phase gate P_0: e_0 |-> e_0 + f_0, f_0 |-> f_0. -/
def matU0 : Mat2 := ⟨1, 0, 1, 1⟩

/-- Symplectic matrix of A_tilde_0 = F_0^dag P_0^{-1} F_0: f_0 |-> f_0 + e_0, e_0 |-> e_0. -/
def matV0 : Mat2 := ⟨1, 1, 0, 1⟩

/-- Exact qudit-0 decoupling matrix M = V_0 U_0^{-1} = [[0, 1], [-1, 1]]. -/
def matM : Mat2 := matV0.mul matU0.adj

/-- Inverse of M: M^{-1} = U_0 V_0^{-1} = [[1, -1], [1, 0]]. -/
def matMInv : Mat2 := matU0.mul matV0.adj

theorem matU0_det : matU0.det = 1 := by decide
theorem matV0_det : matV0.det = 1 := by decide
theorem matM_eq : matM = ⟨0, 1, -1, 1⟩ := by decide
theorem matMInv_eq : matMInv = ⟨1, -1, 1, 0⟩ := by decide
theorem matM_det : matM.det = 1 := by decide
theorem matM_adj_eq : matM.adj = matMInv := by decide
theorem matM_mul_inv : matM.mul matMInv = Mat2.id := by decide
theorem matM_inv_mul : matMInv.mul matM = Mat2.id := by decide

theorem matM_pow1 : matM.pow 1 = ⟨0, 1, -1, 1⟩ := by decide
theorem matM_pow2 : matM.pow 2 = ⟨-1, 1, -1, 0⟩ := by decide
theorem matM_pow3 : matM.pow 3 = Mat2.negId := by decide
theorem matM_pow4 : matM.pow 4 = ⟨0, -1, 1, -1⟩ := by decide
theorem matM_pow5 : matM.pow 5 = matMInv := by decide
theorem matM_pow6 : matM.pow 6 = Mat2.id := by decide

/-- Periodic 6-element table for powers of M over Z (since M^6 = I over Z). -/
def matMFin6 (k : Fin 6) : Mat2 :=
  matM.pow k.val

/-- Integer-exponent power M^e over Z, exact because M^6 = I over Z. -/
def matMPowZ (e : Int) : Mat2 :=
  matM.pow (e % 6).toNat

private theorem matMFin6_mul : ∀ i j : Fin 6,
    (matMFin6 i).mul (matMFin6 j) = matMFin6 ⟨(i.val + j.val) % 6, Nat.mod_lt _ (by decide)⟩ := by
  decide

private theorem matMFin6_adj : ∀ i : Fin 6,
    (matMFin6 i).adj = matMFin6 ⟨(6 - i.val) % 6, Nat.mod_lt _ (by decide)⟩ := by
  decide

private theorem matMFin6_det : ∀ i : Fin 6, (matMFin6 i).det = 1 := by
  decide

theorem matMPowZ_zero : matMPowZ 0 = Mat2.id := by decide
theorem matMPowZ_one : matMPowZ 1 = matM := by decide
theorem matMPowZ_neg_one : matMPowZ (-1) = matMInv := by decide

theorem matMPowZ_det (e : Int) : (matMPowZ e).det = 1 := by
  have he : (e % 6).toNat < 6 := by omega
  exact matMFin6_det ⟨(e % 6).toNat, he⟩

theorem matMPowZ_add (a b : Int) :
    (matMPowZ a).mul (matMPowZ b) = matMPowZ (a + b) := by
  have ha : (a % 6).toNat < 6 := by omega
  have hb : (b % 6).toNat < 6 := by omega
  have hab : ((a % 6).toNat + (b % 6).toNat) % 6 = ((a + b) % 6).toNat := by omega
  have h := matMFin6_mul ⟨(a % 6).toNat, ha⟩ ⟨(b % 6).toNat, hb⟩
  simp only [matMFin6] at h
  simp only [matMPowZ]
  rw [h, hab]

theorem matMPowZ_adj (a : Int) :
    (matMPowZ a).adj = matMPowZ (-a) := by
  have ha : (a % 6).toNat < 6 := by omega
  have hna : (6 - (a % 6).toNat) % 6 = ((-a) % 6).toNat := by omega
  have h := matMFin6_adj ⟨(a % 6).toNat, ha⟩
  simp only [matMFin6] at h
  simp only [matMPowZ]
  rw [h, hna]

theorem matMPowZ_sub (a b : Int) :
    (matMPowZ a).mul (matMPowZ b).adj = matMPowZ (a - b) := by
  rw [matMPowZ_adj, matMPowZ_add]
  rfl

private theorem int_emod_one (p : Nat) (hp : p ≥ 2) : (1 : Int) % (p : Int) = 1 :=
  Int.emod_eq_of_lt (by omega) (by omega)

private theorem int_emod_neg_one (p : Nat) (hp : p ≥ 2) : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
  have h : (-1 : Int) = ((p : Int) - 1) + (-1) * (p : Int) := by omega
  rw [h, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Exact order of M modulo p = 2 is 3: M^e == I (mod 2) <-> e % 3 = 0. -/
theorem matM_order_p2 (e : Int) :
    Mat2.ModEq 2 (matMPowZ e) Mat2.id ↔ e % 3 = 0 := by
  have hcases : e % 6 = 0 ∨ e % 6 = 1 ∨ e % 6 = 2 ∨ e % 6 = 3 ∨ e % 6 = 4 ∨ e % 6 = 5 := by omega
  rcases hcases with h | h | h | h | h | h
  · simp [matMPowZ, h, Mat2.ModEq, Mat2.id, Mat2.pow]; omega
  · simp [matMPowZ, h, Mat2.ModEq, Mat2.id, Mat2.pow, matM, matV0, matU0, Mat2.mul, Mat2.adj]; omega
  · simp [matMPowZ, h, Mat2.ModEq, Mat2.id, Mat2.pow, matM, matV0, matU0, Mat2.mul, Mat2.adj]; omega
  · simp [matMPowZ, h, Mat2.ModEq, Mat2.id, Mat2.pow, matM, matV0, matU0, Mat2.mul, Mat2.adj]; omega
  · simp [matMPowZ, h, Mat2.ModEq, Mat2.id, Mat2.pow, matM, matV0, matU0, Mat2.mul, Mat2.adj]; omega
  · simp [matMPowZ, h, Mat2.ModEq, Mat2.id, Mat2.pow, matM, matV0, matU0, Mat2.mul, Mat2.adj]; omega

/-- Exact order of M modulo EVERY p >= 3 is 6: M^e == I (mod p) <-> e % 6 = 0. -/
theorem matM_order_p_ge_3 (p : Nat) (hp : p ≥ 3) (e : Int) :
    Mat2.ModEq p (matMPowZ e) Mat2.id ↔ e % 6 = 0 := by
  have hcases : e % 6 = 0 ∨ e % 6 = 1 ∨ e % 6 = 2 ∨ e % 6 = 3 ∨ e % 6 = 4 ∨ e % 6 = 5 := by omega
  have h0m : (0 : Int) % (p : Int) = 0 := Int.zero_emod _
  have h1m : (1 : Int) % (p : Int) = 1 := int_emod_one p (by omega)
  have hnm : (-1 : Int) % (p : Int) = (p : Int) - 1 := int_emod_neg_one p (by omega)
  rcases hcases with h | h | h | h | h | h
  · simp only [matMPowZ, h]; change Mat2.ModEq p (matM.pow 0) Mat2.id ↔ _
    simp [Mat2.pow, Mat2.ModEq]
  · simp only [matMPowZ, h]; change Mat2.ModEq p (matM.pow 1) Mat2.id ↔ _
    rw [matM_pow1]; simp only [Mat2.ModEq, Mat2.id, h0m, h1m, hnm]
    constructor
    · intro ⟨h00, _, _, _⟩; omega
    · intro h0; omega
  · simp only [matMPowZ, h]; change Mat2.ModEq p (matM.pow 2) Mat2.id ↔ _
    rw [matM_pow2]; simp only [Mat2.ModEq, Mat2.id, h0m, h1m, hnm]
    constructor
    · intro ⟨_, h01, _, _⟩; omega
    · intro h0; omega
  · simp only [matMPowZ, h]; change Mat2.ModEq p (matM.pow 3) Mat2.id ↔ _
    rw [matM_pow3]; simp only [Mat2.negId, Mat2.ModEq, Mat2.id, h0m, h1m, hnm]
    constructor
    · intro ⟨h00, _, _, _⟩; omega
    · intro h0; omega
  · simp only [matMPowZ, h]; change Mat2.ModEq p (matM.pow 4) Mat2.id ↔ _
    rw [matM_pow4]; simp only [Mat2.ModEq, Mat2.id, h0m, h1m, hnm]
    constructor
    · intro ⟨_, h01, _, _⟩; omega
    · intro h0; omega
  · simp only [matMPowZ, h]; change Mat2.ModEq p (matM.pow 5) Mat2.id ↔ _
    rw [matM_pow5, matMInv_eq]; simp only [Mat2.ModEq, Mat2.id, h0m, h1m, hnm]
    constructor
    · intro ⟨_, _, h10, _⟩; omega
    · intro h0; omega

/-- M^3 = -I is congruent to I mod 2, and M, M^2 are not congruent to I mod 2. -/
theorem matM_exact_order_3_mod_2 :
    Mat2.ModEq 2 (matM.pow 3) Mat2.id ∧
    ¬ Mat2.ModEq 2 (matM.pow 1) Mat2.id ∧
    ¬ Mat2.ModEq 2 (matM.pow 2) Mat2.id := by
  refine ⟨?_, ?_, ?_⟩
  · exact (matM_order_p2 3).2 (by decide)
  · intro h; exact absurd ((matM_order_p2 1).1 h) (by decide)
  · intro h; exact absurd ((matM_order_p2 2).1 h) (by decide)

/-- M^6 = I mod p, and M^1..M^5 are all non-identity mod p for every p >= 3. -/
theorem matM_exact_order_6_mod_ge_3 (p : Nat) (hp : p ≥ 3) :
    Mat2.ModEq p (matM.pow 6) Mat2.id ∧
    ¬ Mat2.ModEq p (matM.pow 1) Mat2.id ∧
    ¬ Mat2.ModEq p (matM.pow 2) Mat2.id ∧
    ¬ Mat2.ModEq p (matM.pow 3) Mat2.id ∧
    ¬ Mat2.ModEq p (matM.pow 4) Mat2.id ∧
    ¬ Mat2.ModEq p (matM.pow 5) Mat2.id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [matM_pow6]; exact Mat2.ModEq.refl p Mat2.id
  · intro h; exact absurd ((matM_order_p_ge_3 p hp 1).1 h) (by decide)
  · intro h; exact absurd ((matM_order_p_ge_3 p hp 2).1 h) (by decide)
  · intro h; exact absurd ((matM_order_p_ge_3 p hp 3).1 h) (by decide)
  · intro h; exact absurd ((matM_order_p_ge_3 p hp 4).1 h) (by decide)
  · intro h; exact absurd ((matM_order_p_ge_3 p hp 5).1 h) (by decide)

-- ============================================================================
-- SECTION 2: EXACT 2p-DIMENSIONAL SYMPLECTIC BLOCK DECOUPLING FOR ALL p >= 2
-- ============================================================================

/-- Cyclic-shift 2x2-block symplectic operator on p target qudits (semidirect product
    SL(2, Z)^p \rtimes Z/pZ). Action on (x_j, z_j)_{j=0}^{p-1}:
    (op * v)_j = diag(j) * v_{(j - shift) mod p}. -/
structure CycBlockOp (p : Nat) where
  shift : Nat
  diag  : Fin p → Mat2

namespace CycBlockOp

def id (p : Nat) : CycBlockOp p :=
  ⟨0, fun _ => Mat2.id⟩

def mul {p : Nat} (hp : p > 0) (A B : CycBlockOp p) : CycBlockOp p :=
  ⟨(A.shift + B.shift) % p,
   fun j => (A.diag j).mul (B.diag ⟨(j.val + p - A.shift % p) % p, Nat.mod_lt _ hp⟩)⟩

def inv {p : Nat} (hp : p > 0) (A : CycBlockOp p) : CycBlockOp p :=
  ⟨(p - A.shift % p) % p,
   fun j => (A.diag ⟨(j.val + A.shift % p) % p, Nat.mod_lt _ hp⟩).adj⟩

def pow {p : Nat} (hp : p > 0) (A : CycBlockOp p) : Nat → CycBlockOp p
  | 0 => CycBlockOp.id p
  | n + 1 => A.mul hp (A.pow hp n)

def AllDetOne {p : Nat} (A : CycBlockOp p) : Prop :=
  ∀ j : Fin p, (A.diag j).det = 1

theorem allDetOne_id (p : Nat) : (CycBlockOp.id p).AllDetOne :=
  fun _ => Mat2.det_id

theorem allDetOne_mul {p : Nat} (hp : p > 0) {A B : CycBlockOp p}
    (hA : A.AllDetOne) (hB : B.AllDetOne) : (A.mul hp B).AllDetOne := by
  intro j
  simp only [CycBlockOp.mul, Mat2.det_mul, hA j, hB _]
  decide

theorem allDetOne_inv {p : Nat} (hp : p > 0) {A : CycBlockOp p}
    (hA : A.AllDetOne) : (A.inv hp).AllDetOne := by
  intro j
  simp only [CycBlockOp.inv, Mat2.det_adj, hA _]

theorem allDetOne_pow {p : Nat} (hp : p > 0) {A : CycBlockOp p}
    (hA : A.AllDetOne) (n : Nat) : (A.pow hp n).AllDetOne := by
  induction n with
  | zero => exact allDetOne_id p
  | succ n ih => exact allDetOne_mul hp hA ih

/-- Action on a symplectic vector v : Fin p -> Int x Int. -/
def apply {p : Nat} (hp : p > 0) (op : CycBlockOp p) (v : Fin p → Int × Int) :
    Fin p → Int × Int :=
  fun j =>
    let M := op.diag j
    let u := v ⟨(j.val + p - op.shift % p) % p, Nat.mod_lt _ hp⟩
    (M.a00 * u.1 + M.a01 * u.2, M.a10 * u.1 + M.a11 * u.2)

/-- Single-qudit symplectic pairing preserved by every det-1 matrix. -/
theorem mat2_preserves_symp (M : Mat2) (hdet : M.det = 1) (u w : Int × Int) :
    (M.a00 * u.1 + M.a01 * u.2) * (M.a10 * w.1 + M.a11 * w.2) -
    (M.a10 * u.1 + M.a11 * u.2) * (M.a00 * w.1 + M.a01 * w.2) =
    u.1 * w.2 - u.2 * w.1 := by
  cases M with | mk a00 a01 a10 a11 =>
  cases u with | mk u1 u2 =>
  cases w with | mk w1 w2 =>
  simp only [Mat2.det] at hdet
  have h :
      (a00 * u1 + a01 * u2) * (a10 * w1 + a11 * w2) -
      (a10 * u1 + a11 * u2) * (a00 * w1 + a01 * w2) =
      (a00 * a11 - a01 * a10) * (u1 * w2 - u2 * w1) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have c1 : a00 * u1 * (a10 * w1) = a10 * u1 * (a00 * w1) := by ac_rfl
    have c2 : a01 * u2 * (a11 * w2) = a11 * u2 * (a01 * w2) := by ac_rfl
    have c3 : a00 * u1 * (a11 * w2) = a00 * a11 * (u1 * w2) := by ac_rfl
    have c4 : a01 * u2 * (a10 * w1) = a01 * a10 * (u2 * w1) := by ac_rfl
    have c5 : a10 * u1 * (a01 * w2) = a01 * a10 * (u1 * w2) := by ac_rfl
    have c6 : a11 * u2 * (a00 * w1) = a00 * a11 * (u2 * w1) := by ac_rfl
    omega
  rw [h, hdet, Int.one_mul]

end CycBlockOp

/-- Target Clifford A = F_0^dag P_0^{-1} F_0 (symplectic action on p target qudits). -/
def opA (p : Nat) : CycBlockOp p :=
  ⟨0, fun j => if j.val = 0 then matV0 else Mat2.id⟩

/-- Target Clifford P_{p-1} (quadratic phase gate on last target qudit p - 1). -/
def opP (p : Nat) : CycBlockOp p :=
  ⟨0, fun j => if j.val = p - 1 then matU0 else Mat2.id⟩

/-- Cyclic target-qudit permutation S_cyc sending qudit j -> j + 1 mod p. -/
def opScyc (p : Nat) : CycBlockOp p :=
  ⟨1, fun _ => Mat2.id⟩

/-- Target Clifford B = S_cyc * P_{p-1}. -/
def opB (p : Nat) (hp : p ≥ 2) : CycBlockOp p :=
  (opScyc p).mul (by omega) (opP p)

theorem opA_allDetOne (p : Nat) : (opA p).AllDetOne := by
  intro j; simp only [opA]; split
  · exact matV0_det
  · exact Mat2.det_id

theorem opB_allDetOne (p : Nat) (hp : p ≥ 2) : (opB p hp).AllDetOne := by
  apply CycBlockOp.allDetOne_mul (by omega)
  · intro _; exact Mat2.det_id
  · intro j; simp only [opP]; split
    · exact matU0_det
    · exact Mat2.det_id

/-- Explicit formula for matV0^n = [[1, n], [0, 1]]. -/
theorem matV0_pow (n : Nat) : matV0.pow n = ⟨1, (n : Int), 0, 1⟩ := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Mat2.pow, ih]
    simp only [matV0, Mat2.mul, Mat2.mk.injEq]
    omega

/-- Explicit formula for A^n: shift 0, matV0^n on qudit 0, identity elsewhere. -/
theorem opA_pow (p : Nat) (hp : p ≥ 2) (n : Nat) :
    ((opA p).pow (by omega) n).shift = 0 ∧
    ∀ j : Fin p, ((opA p).pow (by omega) n).diag j =
      if j.val = 0 then matV0.pow n else Mat2.id := by
  induction n with
  | zero =>
    refine ⟨rfl, fun j => ?_⟩
    simp [CycBlockOp.pow, CycBlockOp.id, Mat2.pow]
  | succ n ih =>
    rcases ih with ⟨hs, hd⟩
    refine ⟨?_, ?_⟩
    · rw [CycBlockOp.pow, CycBlockOp.mul]
      dsimp only
      rw [hs]
      simp [opA]
    · intro j
      rw [CycBlockOp.pow, CycBlockOp.mul]
      dsimp only
      rw [hd]
      simp only [opA, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      split
      · rw [Mat2.pow]
      · exact Mat2.id_mul Mat2.id

/-- Explicit formula for B: shift 1, matU0 on qudit 0, identity elsewhere. -/
theorem opB_formula (p : Nat) (hp : p ≥ 2) :
    (opB p hp).shift = 1 ∧
    ∀ j : Fin p, (opB p hp).diag j = if j.val = 0 then matU0 else Mat2.id := by
  refine ⟨?_, ?_⟩
  · simp only [opB, CycBlockOp.mul, opScyc, opP]
    exact Nat.mod_eq_of_lt (by omega)
  · intro j
    simp only [opB, CycBlockOp.mul, opScyc, opP, Mat2.id_mul]
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hj : j.val = 0
    · have hidx : (j.val + p - 1 % p) % p = p - 1 := by
        rw [hj, h1, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hidx]
      simp only [hj, ↓reduceIte]
    · have hidx : (j.val + p - 1 % p) % p = j.val - 1 := by
        rw [h1]
        have hlt : j.val < p := j.isLt
        have : j.val + p - 1 = (j.val - 1) + p := by omega
        rw [this, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hne : j.val - 1 ≠ p - 1 := by omega
      simp [hj, hidx, hne]

/-- Explicit formula for B^a (0 <= a <= p): shift a % p, matU0 on qudits j < a, id on j >= a. -/
theorem opB_pow (p : Nat) (hp : p ≥ 2) (a : Nat) (ha : a ≤ p) :
    ((opB p hp).pow (by omega) a).shift = a % p ∧
    ∀ j : Fin p, ((opB p hp).pow (by omega) a).diag j =
      if j.val < a then matU0 else Mat2.id := by
  induction a with
  | zero =>
    refine ⟨by simp [CycBlockOp.pow, CycBlockOp.id], fun j => ?_⟩
    simp [CycBlockOp.pow, CycBlockOp.id]
  | succ a ih =>
    rcases ih (by omega) with ⟨hs, hd⟩
    rcases opB_formula p hp with ⟨hBs, hBd⟩
    refine ⟨?_, ?_⟩
    · rw [CycBlockOp.pow, CycBlockOp.mul]
      dsimp only
      rw [hBs, hs, Nat.mod_eq_of_lt (by omega : a < p)]
      have : 1 + a = a + 1 := by omega
      rw [this]
    · intro j
      rw [CycBlockOp.pow, CycBlockOp.mul]
      dsimp only
      rw [hBd j, hd]
      have h1 : (opB p hp).shift % p = 1 := by
        rw [hBs]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hj : j.val = 0
      · have hidx : (j.val + p - (opB p hp).shift % p) % p = p - 1 := by
          rw [hj, h1, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hnotlt : ¬ (p - 1 < a) := by omega
        have h0lt : 0 < a + 1 := by omega
        simp only [hidx]
        simp only [hj, hnotlt, h0lt, ↓reduceIte, Mat2.mul_id]
      · have hidx : (j.val + p - (opB p hp).shift % p) % p = j.val - 1 := by
          rw [h1]
          have hlt : j.val < p := j.isLt
          have : j.val + p - 1 = (j.val - 1) + p := by omega
          rw [this, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        have hiff : (j.val - 1 < a) ↔ (j.val < a + 1) := by omega
        simp [hj, hidx, hiff, Mat2.id_mul]

/-- Block product B^c * A^c on the diagonal control subspace. -/
def gBlock (p : Nat) (hp : p ≥ 2) (c : Nat) : CycBlockOp p :=
  ((opB p hp).pow (by omega) c).mul (by omega) ((opA p).pow (by omega) c)

/-- Exact diagonal-control blocks D_a = B^{(a+1)%p} A^{(a+1)%p} (B^a A^a)^{-1} of Q^(0). -/
def blockD (p : Nat) (hp : p ≥ 2) (a : Fin p) : CycBlockOp p :=
  (gBlock p hp ((a.val + 1) % p)).mul (by omega) ((gBlock p hp a.val).inv (by omega))

/-- First-commutator blocks D^(1)_a = D_{(a+1)%p} D_a^{-1} of Q^(1) = Delta_{X_c0 X_c1}(Q^(0)). -/
def blockD1 (p : Nat) (hp : p ≥ 2) (a : Fin p) : CycBlockOp p :=
  (blockD p hp ⟨(a.val + 1) % p, Nat.mod_lt _ (by omega)⟩).mul (by omega)
    ((blockD p hp a).inv (by omega))

/-- Helper: explicit shift and diagonal of B^c * A^c for 0 <= c < p. -/
private theorem gBlock_formula (p : Nat) (hp : p ≥ 2) (c : Nat) (hc : c < p) :
    (gBlock p hp c).shift = c ∧
    ∀ j : Fin p, (gBlock p hp c).diag j =
      (if j.val < c then matU0 else Mat2.id).mul
      (if (j.val + p - c) % p = 0 then matV0.pow c else Mat2.id) := by
  have hB := opB_pow p hp c (by omega)
  have hA := opA_pow p hp c
  refine ⟨?_, ?_⟩
  · dsimp only [gBlock, CycBlockOp.mul]
    rw [hB.1, hA.1, Nat.mod_eq_of_lt hc, Nat.add_zero, Nat.mod_eq_of_lt hc]
  · intro j
    dsimp only [gBlock, CycBlockOp.mul]
    rw [hB.2 j, hA.2]
    have hs : ((opB p hp).pow (by omega) c).shift % p = c := by
      rw [hB.1, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc]
    simp only [hs]

/-- Explicit shift and qudit-0 symplectic block of D_a for EVERY p >= 2 and a : Fin p. -/
theorem blockD_shift_and_qudit0 (p : Nat) (hp : p ≥ 2) (a : Fin p) :
    (blockD p hp a).shift = 1 ∧
    Mat2.ModEq p ((blockD p hp a).diag ⟨0, by omega⟩)
      (if a.val < p - 1 then matU0 else matV0) := by
  have haLt : a.val < p := a.isLt
  have hNextLt : (a.val + 1) % p < p := Nat.mod_lt _ (by omega)
  have hCur := gBlock_formula p hp a.val haLt
  have hNext := gBlock_formula p hp ((a.val + 1) % p) hNextLt
  refine ⟨?_, ?_⟩
  · dsimp only [blockD, CycBlockOp.mul, CycBlockOp.inv]
    rw [hNext.1, hCur.1, Nat.mod_eq_of_lt haLt]
    by_cases hlast : a.val < p - 1
    · have h2 : (a.val + 1) % p = a.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2]
      by_cases ha0 : a.val = 0
      · rw [ha0]; simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
      · have h3 : (p - a.val) % p = p - a.val := Nat.mod_eq_of_lt (by omega)
        rw [h3]
        have h4 : a.val + 1 + (p - a.val) = 1 + p := by omega
        rw [h4, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    · have haeq : a.val = p - 1 := by omega
      rw [haeq]
      have h2 : (p - 1 + 1) % p = 0 := by
        have : p - 1 + 1 = p := by omega
        rw [this, Nat.mod_self]
      have h3 : (p - (p - 1)) % p = 1 := by
        have : p - (p - 1) = 1 := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      rw [h2, h3, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
  · dsimp only [blockD, CycBlockOp.mul, CycBlockOp.inv]
    rw [hNext.2 ⟨0, by omega⟩, hCur.2]
    have hNextS : (gBlock p hp ((a.val + 1) % p)).shift % p = (a.val + 1) % p := by
      rw [hNext.1]; exact Nat.mod_eq_of_lt hNextLt
    have hCurS : (gBlock p hp a.val).shift % p = a.val := by
      rw [hCur.1]; exact Nat.mod_eq_of_lt haLt
    simp only [hNextS, hCurS]
    by_cases hlast : a.val < p - 1
    · have hnext : (a.val + 1) % p = a.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hlast, ↓reduceIte, hnext]
      have h0lt : 0 < a.val + 1 := by omega
      have hidx1 : (0 + p - (a.val + 1)) % p = p - 1 - a.val := by
        have : 0 + p - (a.val + 1) = p - 1 - a.val := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      have hidx1ne : p - 1 - a.val ≠ 0 := by omega
      have hidx2 : (p - 1 - a.val + a.val) % p = p - 1 := by
        have : p - 1 - a.val + a.val = p - 1 := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      have hnotlt2 : ¬ (p - 1 < a.val) := by omega
      have hidx3 : (p - 1 + p - a.val) % p = p - 1 - a.val := by
        have : p - 1 + p - a.val = (p - 1 - a.val) + p := by omega
        rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      simp only [h0lt, ↓reduceIte, hidx1, hidx1ne, hidx2, hnotlt2, hidx3,
        Mat2.mul_id, Mat2.adj_id]
      exact Mat2.ModEq.refl p matU0
    · have haeq : a.val = p - 1 := by omega
      have hnext : (a.val + 1) % p = 0 := by
        have : a.val + 1 = p := by omega
        rw [this, Nat.mod_self]
      rw [if_neg hlast, hnext, haeq]
      have h0notlt : ¬ (0 < 0) := by omega
      have hidx1 : (0 + p - 0) % p = 0 := by simp
      have hidx2 : (0 + (p - 1)) % p = p - 1 := by
        simp [Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      have hnotlt2 : ¬ (p - 1 < p - 1) := by omega
      have hidx3 : (p - 1 + p - (p - 1)) % p = 0 := by
        have : p - 1 + p - (p - 1) = p := by omega
        rw [this, Nat.mod_self]
      simp only [h0notlt, ↓reduceIte, hidx1, hidx2, hnotlt2, hidx3,
        Mat2.pow, Mat2.id_mul]
      rw [matV0_pow (p - 1)]
      simp only [Mat2.adj, matV0, Mat2.ModEq, Int.neg_zero, true_and, and_true]
      have hsub : (-((p - 1 : Nat) : Int)) = 1 + (-1) * (p : Int) := by omega
      rw [hsub, Int.add_mul_emod_self_right]

/-- Initial exponent vector e_0 = [0, ..., 0, 1, -1] on Fin p. -/
def e0Vec (p : Nat) : Fin p → Int :=
  fun a => if a.val = p - 2 then 1 else if a.val = p - 1 then -1 else 0

/-- Complete decoupling & exact qudit-0 symplectic block of Q^(1) for ALL p >= 2. -/
theorem blockD1_decoupled_and_qudit0 (p : Nat) (hp : p ≥ 2) (a : Fin p) :
    (blockD1 p hp a).shift = 0 ∧
    (blockD1 p hp a).AllDetOne ∧
    Mat2.ModEq p ((blockD1 p hp a).diag ⟨0, by omega⟩) (matMPowZ (e0Vec p a)) := by
  have hp0 : p > 0 := by omega
  have hcur := blockD_shift_and_qudit0 p hp a
  have hnext := blockD_shift_and_qudit0 p hp ⟨(a.val + 1) % p, Nat.mod_lt _ hp0⟩
  have hDetG : ∀ c : Nat, (gBlock p hp c).AllDetOne := fun c =>
    CycBlockOp.allDetOne_mul hp0
      (CycBlockOp.allDetOne_pow hp0 (opB_allDetOne p hp) c)
      (CycBlockOp.allDetOne_pow hp0 (opA_allDetOne p) c)
  have hDetD : ∀ x : Fin p, (blockD p hp x).AllDetOne := fun x =>
    CycBlockOp.allDetOne_mul hp0 (hDetG _) (CycBlockOp.allDetOne_inv hp0 (hDetG _))
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [blockD1, CycBlockOp.mul, CycBlockOp.inv]
    rw [hnext.1, hcur.1]
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h2]
    have h3 : 1 + (p - 1) = p := by omega
    rw [h3, Nat.mod_self]
  · exact CycBlockOp.allDetOne_mul hp0 (hDetD _) (CycBlockOp.allDetOne_inv hp0 (hDetD _))
  · dsimp only [blockD1, CycBlockOp.mul, CycBlockOp.inv]
    have hidx : ((0 + p - (blockD p hp ⟨(a.val + 1) % p, Nat.mod_lt _ hp0⟩).shift % p) % p +
        (blockD p hp a).shift % p) % p = 0 := by
      rw [hnext.1, hcur.1]
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have ha : (0 + p - 1) % p = p - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [ha]
      have hb : p - 1 + 1 = p := by omega
      rw [hb, Nat.mod_self]
    have hfin : (⟨((0 + p - (blockD p hp ⟨(a.val + 1) % p, Nat.mod_lt _ hp0⟩).shift % p) % p +
        (blockD p hp a).shift % p) % p, Nat.mod_lt _ hp0⟩ : Fin p) = ⟨0, hp0⟩ :=
      Fin.ext hidx
    rw [hfin]
    have hcomb := Mat2.ModEq.mul hnext.2 (Mat2.ModEq.adj hcur.2)
    refine Mat2.ModEq.trans hcomb ?_
    have haLt : a.val < p := a.isLt
    by_cases h1 : a.val = p - 2
    · have hn : (a.val + 1) % p = p - 1 := by
        have : a.val + 1 = p - 1 := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      have hc1 : ¬ ((a.val + 1) % p < p - 1) := by omega
      have hc2 : a.val < p - 1 := by omega
      rw [if_neg hc1, if_pos hc2]
      simp only [e0Vec, h1, ↓reduceIte, matMPowZ_one]
      exact Mat2.ModEq.refl p matM
    · by_cases h2 : a.val = p - 1
      · have hn : (a.val + 1) % p = 0 := by
          have : a.val + 1 = p := by omega
          rw [this, Nat.mod_self]
        have hc1 : (a.val + 1) % p < p - 1 := by omega
        have hc2 : ¬ (a.val < p - 1) := by omega
        rw [if_pos hc1, if_neg hc2]
        simp only [e0Vec, if_neg h1, if_pos h2, matMPowZ_neg_one]
        exact Mat2.ModEq.refl p matMInv
      · have hlt : a.val < p - 2 := by omega
        have hn : (a.val + 1) % p = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hc1 : (a.val + 1) % p < p - 1 := by omega
        have hc2 : a.val < p - 1 := by omega
        rw [if_pos hc1, if_pos hc2]
        simp only [e0Vec, if_neg h1, if_neg h2, matMPowZ_zero]
        rw [Mat2.mul_adj_of_det_one matU0 matU0_det]
        exact Mat2.ModEq.refl p Mat2.id

/-- Cyclic forward difference operator (Delta v)_a = v_{(a+1) mod p} - v_a. -/
def stepDiff (p : Nat) (hp : p > 0) (v : Fin p → Int) : Fin p → Int :=
  fun a => v ⟨(a.val + 1) % p, Nat.mod_lt _ hp⟩ - v a

/-- Iterated cyclic difference Delta^r v. -/
def iterDiff (p : Nat) (hp : p > 0) (v : Fin p → Int) : Nat → Fin p → Int
  | 0 => v
  | r + 1 => stepDiff p hp (iterDiff p hp v r)

/-- Iterated shift-commutator blocks Q^(r+1)_a = Q^(r)_{(a+1)%p} * (Q^(r)_a)^{-1}. -/
def blockQ (p : Nat) (hp : p ≥ 2) : Nat → Fin p → CycBlockOp p
  | 0, a => blockD1 p hp a
  | r + 1, a =>
      (blockQ p hp r ⟨(a.val + 1) % p, Nat.mod_lt _ (by omega)⟩).mul (by omega)
        ((blockQ p hp r a).inv (by omega))

/-- For EVERY p >= 2 and EVERY r : Nat, Q^(r+1) stays completely decoupled into single-qudit
    symplectic blocks, with qudit-0 block M^{(Delta^r e_0)_a} mod p. -/
theorem blockQ_decoupled_and_qudit0 (p : Nat) (hp : p ≥ 2) (r : Nat) (a : Fin p) :
    (blockQ p hp r a).shift = 0 ∧
    (blockQ p hp r a).AllDetOne ∧
    Mat2.ModEq p ((blockQ p hp r a).diag ⟨0, by omega⟩)
      (matMPowZ (iterDiff p (by omega) (e0Vec p) r a)) := by
  induction r generalizing a with
  | zero => exact blockD1_decoupled_and_qudit0 p hp a
  | succ r ih =>
    have hcur := ih a
    have hnext := ih ⟨(a.val + 1) % p, Nat.mod_lt _ (by omega)⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [blockQ, CycBlockOp.mul, CycBlockOp.inv]
      rw [hnext.1, hcur.1]; simp
    · exact CycBlockOp.allDetOne_mul (by omega) hnext.2.1 (CycBlockOp.allDetOne_inv (by omega) hcur.2.1)
    · dsimp only [blockQ, CycBlockOp.mul, CycBlockOp.inv, iterDiff, stepDiff]
      have hidx0 : ((0 + p - (blockQ p hp r ⟨(a.val + 1) % p, Nat.mod_lt _ (by omega)⟩).shift % p) % p +
          (blockQ p hp r a).shift % p) % p = 0 := by
        rw [hnext.1, hcur.1]; simp
      have hfin0 : (⟨((0 + p - (blockQ p hp r ⟨(a.val + 1) % p, Nat.mod_lt _ (by omega)⟩).shift % p) % p +
          (blockQ p hp r a).shift % p) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = ⟨0, by omega⟩ :=
        Fin.ext hidx0
      rw [hfin0]
      have hcomb := Mat2.ModEq.mul hnext.2.2 (Mat2.ModEq.adj hcur.2.2)
      rw [matMPowZ_sub] at hcomb
      exact hcomb

-- ============================================================================
-- SECTION 3: CONSTRUCTIVE BEZOUT NON-VANISHING & UNIVERSAL ALL-PRIME ESCAPE
-- ============================================================================

/-- Finite integer sum sum_{j=0}^{n-1} f(j). -/
def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun j => f j + g j) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih]; omega

theorem finSum_sub (n : Nat) (f g : Nat → Int) :
    finSum n (fun j => f j - g j) = finSum n f - finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih]; omega

theorem finSum_dvd (n : Nat) (ell : Int) (f : Nat → Int)
    (h : ∀ j, j < n → ell ∣ f j) : ell ∣ finSum n f := by
  induction n with
  | zero => exact ⟨0, by simp [finSum]⟩
  | succ n ih =>
    simp only [finSum]
    exact Int.dvd_add (ih (fun j hj => h j (by omega))) (h n (by omega))

/-- Sum of entries of a cyclic vector v : Fin p -> Int. -/
def vecSum (p : Nat) (hp : p > 0) (v : Fin p → Int) : Int :=
  finSum p (fun j => v ⟨j % p, Nat.mod_lt _ hp⟩)

private theorem finSum_shift_one (n : Nat) (f : Nat → Int) :
    finSum n (fun j => f (j + 1)) + f 0 = finSum n f + f n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum]; omega

private theorem finSum_cyclic_shift (p : Nat) (hp : p > 0) (v : Fin p → Int) (a : Nat) :
    finSum p (fun j => v ⟨(a + j) % p, Nat.mod_lt _ hp⟩) = vecSum p hp v := by
  induction a with
  | zero =>
    simp only [vecSum, Nat.zero_add]
  | succ a ih =>
    rw [← ih]
    have h := finSum_shift_one p (fun j => v ⟨(a + j) % p, Nat.mod_lt _ hp⟩)
    have h1 : (fun j => v ⟨(a + 1 + j) % p, Nat.mod_lt _ hp⟩) =
        (fun j => v ⟨(a + (j + 1)) % p, Nat.mod_lt _ hp⟩) := by
      funext j
      have : a + 1 + j = a + (j + 1) := by omega
      simp [this]
    have h2 : (a + p) % p = (a + 0) % p := by simp
    have hfin : (⟨(a + p) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨(a + 0) % p, Nat.mod_lt _ hp⟩ :=
      Fin.ext h2
    rw [h1]
    rw [hfin] at h
    omega

/-- The sum of entries of any cyclic difference (Delta v) is identically zero. -/
theorem vecSum_stepDiff (p : Nat) (hp : p > 0) (v : Fin p → Int) :
    vecSum p hp (stepDiff p hp v) = 0 := by
  simp only [vecSum, stepDiff]
  have heq : (fun j => v ⟨(j % p + 1) % p, Nat.mod_lt _ hp⟩ - v ⟨j % p, Nat.mod_lt _ hp⟩) =
      (fun j => v ⟨(1 + j) % p, Nat.mod_lt _ hp⟩ - v ⟨j % p, Nat.mod_lt _ hp⟩) := by
    funext j
    have : (j % p + 1) % p = (1 + j) % p := by
      rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp [this]
  rw [heq, finSum_sub, finSum_cyclic_shift p hp v 1]
  simp only [vecSum]
  omega

/-- Constructive Bezout operator (B w)_a = sum_{j=0}^{p-1} j * w_{(a+j) mod p}. -/
def bezoutOp (p : Nat) (hp : p > 0) (w : Fin p → Int) (a : Fin p) : Int :=
  finSum p (fun j => (j : Int) * w ⟨(a.val + j) % p, Nat.mod_lt _ hp⟩)

private theorem bezout_telescoping (p : Nat) (hp : p > 0) (v : Fin p → Int) (a : Fin p) (n : Nat) :
    finSum n (fun (j : Nat) => (j : Int) * (v ⟨(a.val + j + 1) % p, Nat.mod_lt _ hp⟩ -
                                            v ⟨(a.val + j) % p, Nat.mod_lt _ hp⟩)) =
    (n : Int) * v ⟨(a.val + n) % p, Nat.mod_lt _ hp⟩ -
      finSum n (fun (j : Nat) => v ⟨(a.val + j + 1) % p, Nat.mod_lt _ hp⟩) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    have hmul : ((n + 1 : Nat) : Int) * v ⟨(a.val + (n + 1)) % p, Nat.mod_lt _ hp⟩ =
        (n : Int) * v ⟨(a.val + n + 1) % p, Nat.mod_lt _ hp⟩ +
        v ⟨(a.val + n + 1) % p, Nat.mod_lt _ hp⟩ := by
      have ha : a.val + (n + 1) = a.val + n + 1 := by omega
      rw [ha, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    rw [hmul, Int.mul_sub]
    omega

/-- Core constructive Bezout identity: B(Delta v)_a = p * v_a - sum(v) for ALL p > 0. -/
theorem bezoutOp_stepDiff (p : Nat) (hp : p > 0) (v : Fin p → Int) (a : Fin p) :
    bezoutOp p hp (stepDiff p hp v) a = (p : Int) * v a - vecSum p hp v := by
  simp only [bezoutOp, stepDiff]
  have heq : (fun (j : Nat) => (j : Int) * (v ⟨((a.val + j) % p + 1) % p, Nat.mod_lt _ hp⟩ -
                                            v ⟨(a.val + j) % p, Nat.mod_lt _ hp⟩)) =
      (fun (j : Nat) => (j : Int) * (v ⟨(a.val + j + 1) % p, Nat.mod_lt _ hp⟩ -
                                     v ⟨(a.val + j) % p, Nat.mod_lt _ hp⟩)) := by
    funext j
    have : ((a.val + j) % p + 1) % p = (a.val + j + 1) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp [this]
  rw [heq, bezout_telescoping p hp v a p]
  have ha : (⟨(a.val + p) % p, Nat.mod_lt _ hp⟩ : Fin p) = a := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt a.isLt]
  have hsum : finSum p (fun (j : Nat) => v ⟨(a.val + j + 1) % p, Nat.mod_lt _ hp⟩) = vecSum p hp v := by
    have hshift : (fun (j : Nat) => v ⟨(a.val + j + 1) % p, Nat.mod_lt _ hp⟩) =
        (fun (j : Nat) => v ⟨((a.val + 1) + j) % p, Nat.mod_lt _ hp⟩) := by
      funext j
      have : a.val + j + 1 = a.val + 1 + j := by omega
      simp [this]
    rw [hshift]
    exact finSum_cyclic_shift p hp v (a.val + 1)
  rw [ha, hsum]

/-- If gcd(p, ell) = 1 (witnessed by Bezout u*p + w*ell = 1), sum(v) == 0 (mod ell),
    and Delta(v) == 0 (mod ell), then v == 0 (mod ell). -/
theorem stepDiff_injective_mod (p : Nat) (hp : p > 0) (ell : Int)
    (hcop : ∃ u w : Int, u * (p : Int) + w * ell = 1)
    (v : Fin p → Int) (hsum : ell ∣ vecSum p hp v)
    (hdiff : ∀ a : Fin p, ell ∣ stepDiff p hp v a) :
    ∀ a : Fin p, ell ∣ v a := by
  intro a
  have hB : ell ∣ bezoutOp p hp (stepDiff p hp v) a := by
    apply finSum_dvd
    intro j _
    exact Int.dvd_mul_of_dvd_right (hdiff _)
  rw [bezoutOp_stepDiff p hp v a] at hB
  have hpa : ell ∣ (p : Int) * v a := by
    have hadd := Int.dvd_add hB hsum
    have heq : (p : Int) * v a - vecSum p hp v + vecSum p hp v = (p : Int) * v a := by omega
    rwa [heq] at hadd
  rcases hcop with ⟨u, w, huw⟩
  rcases hpa with ⟨k, hk⟩
  refine ⟨u * k + w * v a, ?_⟩
  have h1 : v a = (u * (p : Int) + w * ell) * v a := by rw [huw, Int.one_mul]
  calc v a = (u * (p : Int) + w * ell) * v a := h1
    _ = u * ((p : Int) * v a) + w * ell * v a := by
          rw [Int.add_mul, Int.mul_assoc]
    _ = u * (ell * k) + w * ell * v a := by rw [hk]
    _ = ell * (u * k + w * v a) := by
          rw [Int.mul_add]
          have c1 : u * (ell * k) = ell * (u * k) := by ac_rfl
          have c2 : w * ell * v a = ell * (w * v a) := by ac_rfl
          rw [c1, c2]

private theorem finSum_e0Vec_prefix (p : Nat) (hp : p ≥ 2) (n : Nat) (hn : n ≤ p - 2) :
    finSum n (fun j => e0Vec p ⟨j % p, Nat.mod_lt _ (by omega)⟩) = 0 := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih (by omega), Int.zero_add]
    simp only [e0Vec, Nat.mod_eq_of_lt (by omega : n < p)]
    have hne1 : n ≠ p - 2 := by omega
    have hne2 : n ≠ p - 1 := by omega
    simp [hne1, hne2]

theorem vecSum_e0Vec (p : Nat) (hp : p ≥ 2) : vecSum p (by omega) (e0Vec p) = 0 := by
  let f : Nat → Int := fun j => e0Vec p ⟨j % p, Nat.mod_lt _ (by omega)⟩
  change finSum p f = 0
  have hpEq : p = (p - 2) + 1 + 1 := by omega
  have hpref : finSum (p - 2) f = 0 := finSum_e0Vec_prefix p hp (p - 2) (Nat.le_refl _)
  rw [hpEq, finSum, finSum, hpref]
  simp only [f, e0Vec]
  have hm1 : (p - 2) % p = p - 2 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (p - 2 + 1) % p = p - 1 := by
    have : p - 2 + 1 = p - 1 := by omega
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have hne : p - 1 ≠ p - 2 := by omega
  simp [hm1, hm2, hne]

theorem vecSum_iterDiff_e0 (p : Nat) (hp : p ≥ 2) (r : Nat) :
    vecSum p (by omega) (iterDiff p (by omega) (e0Vec p) r) = 0 := by
  cases r with
  | zero => exact vecSum_e0Vec p hp
  | succ r => exact vecSum_stepDiff p (by omega) _

/-- Universal constructive non-vanishing: for EVERY p >= 2, EVERY ell >= 2 coprime to p,
    and EVERY r : Nat, Delta^r(e_0) is NOT identically 0 mod ell. -/
theorem iterDiff_e0_not_all_dvd (p : Nat) (hp : p ≥ 2) (ell : Int) (hell : ell ≥ 2)
    (hcop : ∃ u w : Int, u * (p : Int) + w * ell = 1) (r : Nat) :
    ¬ (∀ a : Fin p, ell ∣ iterDiff p (by omega) (e0Vec p) r a) := by
  induction r with
  | zero =>
    intro hall
    have h1 := hall ⟨p - 2, by omega⟩
    simp only [iterDiff, e0Vec, ↓reduceIte] at h1
    rcases h1 with ⟨k, hk⟩
    have hle : k ≤ 0 ∨ k ≥ 1 := by omega
    rcases hle with hk0 | hk1
    · have : ell * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
      omega
    · have : ell * k ≥ ell * 1 := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
      omega
  | succ r ih =>
    intro hall
    apply ih
    have hsum0 : ell ∣ vecSum p (by omega) (iterDiff p (by omega) (e0Vec p) r) := by
      rw [vecSum_iterDiff_e0 p hp r]
      exact ⟨0, by simp⟩
    exact stepDiff_injective_mod p (by omega) ell hcop _ hsum0 hall

/-- Elementary primality predicate (zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_two_or_odd (p : Nat) (hprime : IsPrime p) : p = 2 ∨ p % 2 = 1 := by
  have hp : p ≥ 2 := hprime.1
  by_cases h : p % 2 = 0
  · left
    have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hprime.2 2 h2dvd with h1 | h2
    · omega
    · exact h2.symm
  · right; omega

/-- Helper: extracting an explicit witness from ¬ ∀ a : Fin p, P a for decidable P. -/
private theorem exists_not_of_not_forall_fin {p : Nat} {P : Fin p → Prop}
    [DecidablePred P] (h : ¬ ∀ a : Fin p, P a) : ∃ a : Fin p, ¬ P a := by
  suffices ∀ n, n ≤ p → (∀ i : Fin p, i.val < n → P i) ∨ (∃ i : Fin p, ¬ P i) by
    rcases this p (Nat.le_refl p) with hall | hex
    · exfalso; exact h (fun a => hall a a.isLt)
    · exact hex
  intro n hn
  induction n with
  | zero => left; intro i hi; omega
  | succ n ih =>
    rcases ih (by omega) with hall | hex
    · let idx : Fin p := ⟨n, by omega⟩
      by_cases hp : P idx
      · left
        intro i hi
        by_cases heq : i.val = n
        · have : i = idx := Fin.ext heq
          rw [this]; exact hp
        · exact hall i (by omega)
      · right; exact ⟨idx, hp⟩
    · right; exact hex

/-- **THEOREM 1 (Universal All-Prime Symplectic Escape — Every Prime p >= 2, Every r : Nat):**
    For every integer p >= 2 with p = 2 or p odd (in particular EVERY prime p >= 2) and
    every commutator depth r : Nat, there exists a diagonal control block a : Fin p whose
    qudit-0 symplectic matrix in Q^(r+1) is NOT congruent to I_2 modulo p. -/
theorem all_prime_symplectic_escape_aux (p : Nat) (hp : p ≥ 2) (hparity : p = 2 ∨ p % 2 = 1)
    (r : Nat) :
    ∃ a : Fin p, ¬ Mat2.ModEq p ((blockQ p hp r a).diag ⟨0, by omega⟩) Mat2.id := by
  rcases hparity with hp2 | hodd
  · subst hp2
    have hnot : ¬ ∀ a : Fin 2, (3 : Int) ∣ iterDiff 2 (by omega) (e0Vec 2) r a :=
      iterDiff_e0_not_all_dvd 2 (by omega) 3 (by omega) ⟨-1, 1, by decide⟩ r
    rcases exists_not_of_not_forall_fin hnot with ⟨a, ha⟩
    refine ⟨a, fun hmod => ha ?_⟩
    have hq := (blockQ_decoupled_and_qudit0 2 (by omega) r a).2.2
    have hM := Mat2.ModEq.trans hq.symm hmod
    have hrem : (iterDiff 2 (by omega) (e0Vec 2) r a) % 3 = 0 := (matM_order_p2 _).1 hM
    exact Int.dvd_of_emod_eq_zero hrem
  · have hp3 : p ≥ 3 := by omega
    have hcop : ∃ u w : Int, u * (p : Int) + w * 2 = 1 :=
      ⟨1, -(((p / 2 : Nat) : Int)), by omega⟩
    have hnot : ¬ ∀ a : Fin p, (2 : Int) ∣ iterDiff p (by omega) (e0Vec p) r a :=
      iterDiff_e0_not_all_dvd p hp 2 (by omega) hcop r
    rcases exists_not_of_not_forall_fin hnot with ⟨a, ha⟩
    refine ⟨a, fun hmod => ha ?_⟩
    have hq := (blockQ_decoupled_and_qudit0 p hp r a).2.2
    have hM := Mat2.ModEq.trans hq.symm hmod
    have hrem6 : (iterDiff p (by omega) (e0Vec p) r a) % 6 = 0 := (matM_order_p_ge_3 p hp3 _).1 hM
    have hrem2 : (iterDiff p (by omega) (e0Vec p) r a) % 2 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hrem2

/-- Headline Theorem 1 for every prime p >= 2. -/
theorem theorem1_universal_all_prime_escape (p : Nat) (hprime : IsPrime p) (r : Nat) :
    ∃ a : Fin p, ¬ Mat2.ModEq p ((blockQ p hprime.1 r a).diag ⟨0, by have := hprime.1; omega⟩) Mat2.id :=
  all_prime_symplectic_escape_aux p hprime.1 (prime_two_or_odd p hprime) r

/-- Abstract Hierarchy Escape Bridge for Theorem 1:
    If membership of V_p in some finite Clifford-hierarchy level C_m^(p)(p+2) forces
    some iterated commutator Q^(r+1) to act trivially on target qudit 0 across all
    diagonal control blocks a : Fin p, then V_p cannot belong to C_m^(p)(p+2) for ANY m. -/
theorem theorem1_escapes_all_levels (p : Nat) (hprime : IsPrime p)
    (InLevel : Nat → Prop)
    (hcollapse : ∀ m : Nat, InLevel m →
      ∃ r : Nat, ∀ a : Fin p,
        Mat2.ModEq p ((blockQ p hprime.1 r a).diag ⟨0, by have := hprime.1; omega⟩) Mat2.id) :
    ∀ m : Nat, ¬ InLevel m := by
  intro m hm
  rcases hcollapse m hm with ⟨r, hall⟩
  rcases theorem1_universal_all_prime_escape p hprime r with ⟨a, ha⟩
  exact ha (hall a)

-- ============================================================================
-- SECTION 4: THEOREM 3 — INFINITE D_{2^k} BOUNDED-JUMP SYMPLECTIC ENGINE
-- ============================================================================

/-- Symplectic vector in F_2^{2m} = (x, z) with x, z : Fin m -> Bool. -/
abbrev F2Vec (m : Nat) := (Fin m → Bool) × (Fin m → Bool)

def f2Xor {m : Nat} (u v : F2Vec m) : F2Vec m :=
  (fun i => xor (u.1 i) (v.1 i), fun i => xor (u.2 i) (v.2 i))

def f2Zero (m : Nat) : F2Vec m :=
  (fun _ => false, fun _ => false)

def f2AllOnes (m : Nat) : F2Vec m :=
  (fun _ => true, fun _ => true)

/-- Cyclic target-qubit shift U_k = Cyc_m on F_2^{2m}. -/
def cycOp (m : Nat) (hm : m > 0) (v : F2Vec m) : F2Vec m :=
  (fun i => v.1 ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩,
   fun i => v.2 ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)

/-- Reversal + transversal Hadamard A_k = H^{\otimes m} Rev_m on F_2^{2m}. -/
def revHadamardOp (m : Nat) (v : F2Vec m) : F2Vec m :=
  (fun i => v.2 ⟨m - 1 - i.val, by omega⟩,
   fun i => v.1 ⟨m - 1 - i.val, by omega⟩)

/-- B_k = Cyc_m A_k on F_2^{2m}. -/
def bOp (m : Nat) (hm : m > 0) (v : F2Vec m) : F2Vec m :=
  cycOp m hm (revHadamardOp m v)

def iterOp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterOp f n x)

theorem revHadamardOp_involution (m : Nat) (v : F2Vec m) :
    revHadamardOp m (revHadamardOp m v) = v := by
  cases v with | mk x z =>
  simp only [revHadamardOp, Prod.mk.injEq]
  constructor <;> (
    funext i
    have hi : i.val < m := i.isLt
    have h : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    rw [h]
  )

theorem bOp_comp_aOp (m : Nat) (hm : m > 0) (v : F2Vec m) :
    bOp m hm (revHadamardOp m v) = cycOp m hm v := by
  simp only [bOp, revHadamardOp_involution]

theorem bOp_involution (m : Nat) (hm : m > 0) (v : F2Vec m) :
    bOp m hm (bOp m hm v) = v := by
  cases v with | mk x z =>
  simp only [bOp, cycOp, revHadamardOp, Prod.mk.injEq]
  constructor <;> (
    funext i
    have hi : i.val < m := i.isLt
    have heq : m - 1 - (m - 1 - (i.val + 1) % m + 1) % m = i.val := by
      by_cases hlast : i.val + 1 = m
      · have h1 : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
        rw [h1]
        have h2 : (m - 1 - 0 + 1) % m = 0 := by
          have : m - 1 - 0 + 1 = m := by omega
          rw [this, Nat.mod_self]
        rw [h2]; omega
      · have h1 : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : (m - 1 - (i.val + 1) + 1) % m = m - 1 - i.val := by
          have : m - 1 - (i.val + 1) + 1 = m - 1 - i.val := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        rw [h2]; omega
    have hfin : (⟨m - 1 - (m - 1 - (i.val + 1) % m + 1) % m, by omega⟩ : Fin m) = i :=
      Fin.ext heq
    rw [hfin]
  )

theorem cycOp_iter (m : Nat) (hm : m > 0) (t : Nat) (v : F2Vec m) :
    iterOp (cycOp m hm) t v =
      (fun i => v.1 ⟨(i.val + t) % m, Nat.mod_lt _ hm⟩,
       fun i => v.2 ⟨(i.val + t) % m, Nat.mod_lt _ hm⟩) := by
  induction t with
  | zero =>
    cases v; simp only [iterOp, Nat.add_zero, Prod.mk.injEq]
    constructor <;> (funext i; simp [Nat.mod_eq_of_lt i.isLt])
  | succ t ih =>
    simp only [iterOp, ih, cycOp, Prod.mk.injEq]
    constructor <;> (
      funext i
      have h : ((i.val + 1) % m + t) % m = (i.val + (t + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i.val + 1 + t = i.val + (t + 1) := by omega
        rw [this]
      simp [h]
    )

/-- Cyc_m has order dividing m: Cyc_m^m = I. -/
theorem cycOp_pow_m (m : Nat) (hm : m > 0) (v : F2Vec m) :
    iterOp (cycOp m hm) m v = v := by
  rw [cycOp_iter]
  cases v
  simp only [Prod.mk.injEq]
  constructor <;> (funext i; simp [Nat.mod_eq_of_lt i.isLt])

/-- Finite XOR sum XOR_{t=0}^{n-1} Cyc_m^t(v). -/
def cycXorSum (m : Nat) (hm : m > 0) (v : F2Vec m) : Nat → F2Vec m
  | 0 => f2Zero m
  | n + 1 => f2Xor (cycXorSum m hm v n) (iterOp (cycOp m hm) n v)

/-- Iterated squaring chain (I + U^{2^{d-1}})...(I + U^2)(I + U)(v) on F_2^{2m}. -/
def sqChain (m : Nat) (hm : m > 0) : Nat → F2Vec m → F2Vec m
  | 0, v => v
  | d + 1, v =>
      let w := sqChain m hm d v
      f2Xor w (iterOp (cycOp m hm) (2 ^ d) w)

private theorem cycOp_f2Xor (m : Nat) (hm : m > 0) (t : Nat) (u v : F2Vec m) :
    iterOp (cycOp m hm) t (f2Xor u v) =
      f2Xor (iterOp (cycOp m hm) t u) (iterOp (cycOp m hm) t v) := by
  rw [cycOp_iter, cycOp_iter, cycOp_iter]
  rfl

private theorem cycXorSum_add (m : Nat) (hm : m > 0) (v : F2Vec m) (a b : Nat) :
    cycXorSum m hm v (a + b) =
      f2Xor (cycXorSum m hm v a) (iterOp (cycOp m hm) a (cycXorSum m hm v b)) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, cycXorSum, cycOp_iter, f2Zero, f2Xor]
    cases cycXorSum m hm v a
    simp only [Prod.mk.injEq]
    constructor <;> (funext i; simp)
  | succ b ih =>
    have ha : a + (b + 1) = (a + b) + 1 := by omega
    rw [ha, cycXorSum, ih, cycXorSum, cycOp_f2Xor]
    have hcomp : iterOp (cycOp m hm) a (iterOp (cycOp m hm) b v) = iterOp (cycOp m hm) (a + b) v := by
      rw [cycOp_iter, cycOp_iter, cycOp_iter]
      simp only [Prod.mk.injEq]
      constructor <;> (
        funext i
        have h : ((i.val + a) % m + b) % m = (i.val + (a + b)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i.val + a + b = i.val + (a + b) := by omega
          rw [this]
        simp [h]
      )
    rw [hcomp]
    simp only [f2Xor, Prod.mk.injEq]
    constructor <;> (funext i; cases ((cycXorSum m hm v a).1 i) <;> cases ((cycXorSum m hm v a).2 i) <;> simp)

/-- Exact binary-expansion identity: (I + U^{2^{d-1}})...(I + U) = sum_{t=0}^{2^d - 1} U^t over F_2. -/
theorem sqChain_eq_cycXorSum (m : Nat) (hm : m > 0) (d : Nat) (v : F2Vec m) :
    sqChain m hm d v = cycXorSum m hm v (2 ^ d) := by
  induction d with
  | zero =>
    simp only [sqChain, Nat.pow_zero, cycXorSum, f2Zero, f2Xor, iterOp]
    cases v; simp only [Prod.mk.injEq]
    constructor <;> (funext i; simp)
  | succ d ih =>
    simp only [sqChain, ih]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ]; omega
    rw [hpow, cycXorSum_add]

/-- Basis Pauli z_0 = (0, e_0) in F_2^{2m}. -/
def basisZ0 (m : Nat) : F2Vec m :=
  (fun _ => false, fun i => decide (i.val = 0))

private theorem mod_zero_unique_lt (m i t n : Nat) (hi : i < m) (ht : t < n) (hn : n < m)
    (h1 : (i + t) % m = 0) (h2 : (i + n) % m = 0) : False := by
  have h1' := Nat.div_add_mod (i + t) m
  have h2' := Nat.div_add_mod (i + n) m
  rw [h1, Nat.add_zero] at h1'
  rw [h2, Nat.add_zero] at h2'
  have hlt1 : (i + t) / m < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (i + n) / m < 2 := Nat.div_lt_of_lt_mul (by omega)
  match hq1 : (i + t) / m, hq2 : (i + n) / m with
  | 0, 0 => rw [hq1] at h1'; rw [hq2] at h2'; omega
  | 0, 1 => rw [hq1] at h1'; rw [hq2] at h2'; omega
  | 1, 0 => rw [hq1] at h1'; rw [hq2] at h2'; omega
  | 1, 1 => rw [hq1] at h1'; rw [hq2] at h2'; omega
  | k + 2, _ => omega
  | _, k + 2 => omega

private theorem cycXorSum_basis_z (m : Nat) (hm : m > 0) (n : Nat) (hn : n ≤ m) :
    (cycXorSum m hm (basisZ0 m) n).1 = (fun _ => false) ∧
    ∀ i : Fin m, (cycXorSum m hm (basisZ0 m) n).2 i =
      decide (∃ t : Nat, t < n ∧ (i.val + t) % m = 0) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i => ?_⟩
    simp [cycXorSum, f2Zero]
  | succ n ih =>
    rcases ih (by omega) with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp only [cycXorSum, f2Xor, cycOp_iter]
      rw [h1]
      funext i; simp [basisZ0]
    · intro i
      simp only [cycXorSum, f2Xor, cycOp_iter]
      rw [h2 i]
      simp only [basisZ0]
      by_cases hprev : ∃ t : Nat, t < n ∧ (i.val + t) % m = 0
      · have hnotnow : (i.val + n) % m ≠ 0 := by
          rcases hprev with ⟨t, ht, h0⟩
          intro h0n
          exact mod_zero_unique_lt m i.val t n i.isLt ht (by omega) h0 h0n
        have hex : ∃ t : Nat, t < n + 1 ∧ (i.val + t) % m = 0 := by
          rcases hprev with ⟨t, ht, h0⟩; exact ⟨t, by omega, h0⟩
        simp [hprev, hnotnow, hex]
      · by_cases hnow : (i.val + n) % m = 0
        · have hex : ∃ t : Nat, t < n + 1 ∧ (i.val + t) % m = 0 := ⟨n, by omega, hnow⟩
          simp [hprev, hnow, hex]
        · have hno : ¬ ∃ t : Nat, t < n + 1 ∧ (i.val + t) % m = 0 := by
            rintro ⟨t, ht, h0⟩
            by_cases hteq : t = n
            · subst hteq; exact hnow h0
            · exact hprev ⟨t, by omega, h0⟩
          simp [hprev, hnow, hno]

/-- **THEOREM 3 (Infinite D_{2^k} Bounded-Jump Witness — Every k >= 3, m = 2^{k-1}):**
    The iterated commutator Pauli offset (I + A_k)(I + U^{2^{k-2}})...(I + U)(z_0) equals
    the all-ones vector 1_{2m} (representing Y^{\otimes m}) != 0 for EVERY k >= 3. -/
theorem theorem3_d2k_bounded_jump_witness (k : Nat) (_hk : k ≥ 3) :
    let m := 2 ^ (k - 1)
    let hm : m > 0 := Nat.pow_pos (by decide : 0 < 2)
    let w := sqChain m hm (k - 1) (basisZ0 m)
    f2Xor w (revHadamardOp m w) = f2AllOnes m ∧
    f2Xor w (revHadamardOp m w) ≠ f2Zero m := by
  intro m hm w
  have hw_eq : w = cycXorSum m hm (basisZ0 m) m := sqChain_eq_cycXorSum m hm (k - 1) (basisZ0 m)
  have hsum := cycXorSum_basis_z m hm m (Nat.le_refl m)
  have hw1 : w.1 = (fun _ => false) := by rw [hw_eq]; exact hsum.1
  have hw2 : w.2 = (fun _ => true) := by
    rw [hw_eq]
    funext i
    rw [hsum.2 i]
    have hex : ∃ t : Nat, t < m ∧ (i.val + t) % m = 0 := by
      by_cases hi0 : i.val = 0
      · exact ⟨0, hm, by simp [hi0]⟩
      · refine ⟨m - i.val, by omega, ?_⟩
        have : i.val + (m - i.val) = m := by omega
        rw [this, Nat.mod_self]
    simp [hex]
  have hones : f2Xor w (revHadamardOp m w) = f2AllOnes m := by
    simp only [f2Xor, revHadamardOp, f2AllOnes, hw1, hw2, Prod.mk.injEq]
    constructor <;> (funext i; rfl)
  refine ⟨hones, ?_⟩
  rw [hones]
  intro hzero
  have h0 := congrArg (fun v : F2Vec m => v.1 ⟨0, hm⟩) hzero
  simp [f2AllOnes, f2Zero] at h0

/-- Symplectic inner product on F_2^{2m}: sum_{i=0}^{m-1} (x_i z'_i + z_i x'_i) mod 2. -/
def sympF2Aux (m : Nat) (u v : F2Vec m) : Nat → Bool
  | 0 => false
  | n + 1 =>
      if h : n < m then
        xor (sympF2Aux m u v n)
            (xor (u.1 ⟨n, h⟩ && v.2 ⟨n, h⟩) (u.2 ⟨n, h⟩ && v.1 ⟨n, h⟩))
      else
        sympF2Aux m u v n

def sympF2 (m : Nat) (u v : F2Vec m) : Bool :=
  sympF2Aux m u v m

private theorem sympF2Aux_xor_left (m : Nat) (a b c : F2Vec m) (n : Nat) :
    sympF2Aux m (f2Xor a b) c n = xor (sympF2Aux m a c n) (sympF2Aux m b c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sympF2Aux]
    split
    · rw [ih]
      simp only [f2Xor]
      cases sympF2Aux m a c n <;> cases sympF2Aux m b c n <;>
        cases a.1 _ <;> cases b.1 _ <;> cases c.2 _ <;>
        cases a.2 _ <;> cases b.2 _ <;> cases c.1 _ <;> rfl
    · exact ih

private theorem sympF2Aux_xor_right (m : Nat) (a b c : F2Vec m) (n : Nat) :
    sympF2Aux m a (f2Xor b c) n = xor (sympF2Aux m a b n) (sympF2Aux m a c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sympF2Aux]
    split
    · rw [ih]
      simp only [f2Xor]
      cases sympF2Aux m a b n <;> cases sympF2Aux m a c n <;>
        cases a.1 _ <;> cases b.2 _ <;> cases c.2 _ <;>
        cases a.2 _ <;> cases b.1 _ <;> cases c.1 _ <;> rfl
    · exact ih

private theorem sympF2Aux_self (m : Nat) (a : F2Vec m) (n : Nat) :
    sympF2Aux m a a n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sympF2Aux]
    split
    · rw [ih]; cases a.1 _ <;> cases a.2 _ <;> rfl
    · exact ih

private theorem sympF2Aux_symm (m : Nat) (a b : F2Vec m) (n : Nat) :
    sympF2Aux m a b n = sympF2Aux m b a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sympF2Aux]
    split
    · rw [ih]; cases a.1 _ <;> cases a.2 _ <;> cases b.1 _ <;> cases b.2 _ <;> rfl
    · exact ih

/-- Symplectic phase-cancellation lemma (Theorem 3, §5.1):
    For any symplectic linear map W on F_2^{2m} and any p0, p1 with W(p0 xor p1) = p0 xor p1,
    [p1, W p1] = [p0, W p0] (mod 2). -/
theorem symp_phase_cancellation (m : Nat) (W : F2Vec m → F2Vec m)
    (hlin : ∀ u v, W (f2Xor u v) = f2Xor (W u) (W v))
    (hsymp : ∀ u v, sympF2 m (W u) (W v) = sympF2 m u v)
    (p0 p1 : F2Vec m) (hfix : W (f2Xor p0 p1) = f2Xor p0 p1) :
    sympF2 m p1 (W p1) = sympF2 m p0 (W p0) := by
  let q := f2Xor p0 p1
  have hp1 : p1 = f2Xor p0 q := by
    cases p0 with | mk x0 z0 =>
    cases p1 with | mk x1 z1 =>
    simp only [q, f2Xor, Prod.mk.injEq]
    constructor
    · funext i; cases x0 i <;> cases x1 i <;> rfl
    · funext i; cases z0 i <;> cases z1 i <;> rfl
  have hWq : W q = q := hfix
  rw [hp1, hlin p0 q, hWq]
  simp only [sympF2, sympF2Aux_xor_left, sympF2Aux_xor_right, sympF2Aux_self]
  have h1 : sympF2Aux m (W p0) q m = sympF2Aux m p0 q m := by
    have := hsymp p0 q
    simp only [sympF2, hWq] at this
    exact this
  have h2 : sympF2Aux m q (W p0) m = sympF2Aux m (W p0) q m := sympF2Aux_symm m q (W p0) m
  rw [h2, h1]
  cases sympF2Aux m p0 (W p0) m <;> cases sympF2Aux m p0 q m <;> rfl

end AllPrimeEscape

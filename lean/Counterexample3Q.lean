/-
  Counterexample3Q.lean
  Standalone Lean 4 (v4.33.1) formal proof of the sharp minimal 3-qubit counterexample V_{3q}
  to De Silva's Generator-Conjugation Conjecture (arXiv:2011.00127 Conj. 1 / arXiv:2605.26983 Conj. 21).
  Author: BrightBurrow Labs
  Zero Mathlib. Zero sorry. Zero axiom. Zero native_decide. Zero compiler warnings.

  Certifies for the exact 8×8 unitary V3q ∈ U(8) ∩ M_8((1/4) Z[zeta_8]):
  1. `v3q_int_unitary` : `(4·V3q)† (4·V3q) = 16 · I_8` over `Z8 = Z[zeta_8]`.
  2. `v3q_unitary` : `V3q† V3q = I_8 ∧ V3q V3q† = I_8` over `DZ8 = Z[zeta_8][1/2]`.
  3. `v3q_generators_in_C3` : ALL 6 single-qubit Pauli generator conjugates
     `V3q X_q V3q†, V3q Z_q V3q†` (q ∈ Fin 3) belong to `C_3(3)` (`InCH 2`).
  4. `v3q_Y0_not_in_C_inf` : `R0 = V3q Y_0 V3q† = blkAntidiag A A†` (where A ∈ C_2(2) has
     exact order 6) generates the exact 2-cycle `R1 = blkAntidiag A^2 A^4 ↔ R2 = blkAntidiag A^4 A^2`
     under conjugation by `X_0`, with `R1, R2 ∉ C_1(3)`, proving `R0 ∉ C_k(3)` for ALL `k ≥ 1`.
  5. `v3q_not_in_C_inf` : `V3q ∉ C_k(3)` for ALL `k ≥ 1` (escapes `C_∞(3)`).
  6. `v3q_refutes_over_any_extension` : For ANY `StarCommRing S` and ANY injective
     `f : StarRingHom DZ8 S` (in particular `DZ8 ↪ ℂ` with full continuous U(1) phases),
     all 6 generator conjugates of `mapMat f V3q` lie in `C_3(3)` over `S`, while
     `mapMat f V3q ∉ C_∞(3)` over `S`.
-/

import CoreClifford

namespace DeSilvaCounterexample3Q

open DeSilvaClifford

-- ============================================================================
-- SECTION 1: CLEARED-DENOMINATOR Z8 LIFTING HELPERS & BLOCK IDENTITIES
-- ============================================================================

private def z8OfInt (n : Int) : Z8 := ⟨n, 0, 0, 0⟩
private def z8ImagI : Z8 := ⟨0, 0, 1, 0⟩
private def z8NegImagI : Z8 := ⟨0, 0, -1, 0⟩
private def dz8Quarter : DZ8 := rmul DZ8.half DZ8.half

/-- Lift a `Mat Z8 N` scaled by `1/2` into `Mat DZ8 N`. -/
def scaleHalf {N : Nat} (M : Mat Z8 N) : Mat DZ8 N :=
  matSmul DZ8.half (mapMat z8ToDZ8 M)

/-- Lift a `Mat Z8 N` scaled by `1/4` into `Mat DZ8 N`. -/
def scaleQuarter {N : Nat} (M : Mat Z8 N) : Mat DZ8 N :=
  matSmul dz8Quarter (mapMat z8ToDZ8 M)

private theorem half_star : rstar DZ8.half = DZ8.half := by decide
private theorem half_sq_four : rmul (rmul DZ8.half DZ8.half) (z8ToDZ8.toFun (z8OfInt 4)) = rone := by
  decide
private theorem half_sq_two : rmul (rmul DZ8.half DZ8.half) (z8ToDZ8.toFun (z8OfInt 2)) = DZ8.half := by
  decide
private theorem quarter_sq_sixteen :
    rmul (rmul dz8Quarter dz8Quarter) (z8ToDZ8.toFun (z8OfInt 16)) = rone := by
  decide
private theorem z8_unit_one : IsUnitScalar (z8ToDZ8.toFun (rone : Z8)) := by
  unfold IsUnitScalar; decide
private theorem z8_unit_neg_one : IsUnitScalar (z8ToDZ8.toFun (rneg (rone : Z8))) := by
  unfold IsUnitScalar; decide
private theorem z8_unit_i : IsUnitScalar (z8ToDZ8.toFun z8ImagI) := by
  unfold IsUnitScalar; decide
private theorem z8_unit_neg_i : IsUnitScalar (z8ToDZ8.toFun z8NegImagI) := by
  unfold IsUnitScalar; decide

private theorem matEq_of_forall {N : Nat} {A B : Mat Z8 N}
    (h : ∀ i j : Fin N, A i j = B i j) : A = B := matExt h

private theorem scaleHalf_dag {N : Nat} (M : Mat Z8 N) :
    matDag (scaleHalf M) = scaleHalf (matDag M) := by
  simp only [scaleHalf, matDag_smul, half_star, mapMat_dag]

private theorem scaleHalf_unitary {N : Nat} {M : Mat Z8 N}
    (hL : matMul (matDag M) M = matSmul (z8OfInt 4) (matId N))
    (hR : matMul M (matDag M) = matSmul (z8OfInt 4) (matId N)) :
    IsUnitary (scaleHalf M) := by
  constructor
  · rw [scaleHalf_dag]
    simp only [scaleHalf]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hL,
        mapMat_smul, mapMat_id, matSmul_smul, half_sq_four, matSmul_one]
  · rw [scaleHalf_dag]
    simp only [scaleHalf]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hR,
        mapMat_smul, mapMat_id, matSmul_smul, half_sq_four, matSmul_one]

private theorem scaleHalf_mul_eq {N : Nat} {A B C : Mat Z8 N}
    (h : matMul A B = matSmul (z8OfInt 2) C) :
    matMul (scaleHalf A) (scaleHalf B) = scaleHalf C := by
  simp only [scaleHalf]
  rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, h, mapMat_smul,
      matSmul_smul, half_sq_two]

private theorem scaleHalf_conj_eq_smul_pauli {n : Nat} {M : Mat Z8 (2 ^ n)}
    (hU : IsUnitary (scaleHalf M)) {z1 x1 z2 x2 : Fin (2 ^ n)} {α : Z8}
    (h : matMul M (pauliMat n z1 x1) = matMul (matSmul α (pauliMat n z2 x2)) M) :
    matConj (scaleHalf M) (pauliMat n z1 x1) =
      matSmul (z8ToDZ8.toFun α) (pauliMat n z2 x2) := by
  rw [matConj_eq_iff_mul_eq hU]
  simp only [scaleHalf]
  rw [← mapMat_pauliMat z8ToDZ8 z1 x1, ← mapMat_pauliMat z8ToDZ8 z2 x2]
  rw [matSmul_mul, matMul_smul, matSmul_mul, ← mapMat_mul, h, mapMat_mul, mapMat_smul,
      matSmul_mul]

/-- Fast 2-qubit Clifford certificate for a `Mat Z8 (2 ^ 2)` scaled by `1/2`. -/
private theorem scaleHalf_inC2_4 {M : Mat Z8 (2 ^ 2)}
    (hU : IsUnitary (scaleHalf M))
    (zx0 xx0 zx1 xx1 zz0 xz0 zz1 xz1 : Fin (2 ^ 2))
    (αx0 αx1 αz0 αz1 : Z8)
    (hαx0 : IsUnitScalar (z8ToDZ8.toFun αx0))
    (hαx1 : IsUnitScalar (z8ToDZ8.toFun αx1))
    (hαz0 : IsUnitScalar (z8ToDZ8.toFun αz0))
    (hαz1 : IsUnitScalar (z8ToDZ8.toFun αz1))
    (hx0 : matMul M (pauliX 2 ⟨0, by decide⟩) = matMul (matSmul αx0 (pauliMat 2 zx0 xx0)) M)
    (hx1 : matMul M (pauliX 2 ⟨1, by decide⟩) = matMul (matSmul αx1 (pauliMat 2 zx1 xx1)) M)
    (hz0 : matMul M (pauliZ 2 ⟨0, by decide⟩) = matMul (matSmul αz0 (pauliMat 2 zz0 xz0)) M)
    (hz1 : matMul M (pauliZ 2 ⟨1, by decide⟩) = matMul (matSmul αz1 (pauliMat 2 zz1 xz1)) M) :
    InCH 1 (scaleHalf M) := by
  apply inC2_of_generators hU
  · intro ⟨q, hq⟩
    match q with
    | 0 => exact ⟨zx0, xx0, z8ToDZ8.toFun αx0, hαx0, scaleHalf_conj_eq_smul_pauli hU hx0⟩
    | 1 => exact ⟨zx1, xx1, z8ToDZ8.toFun αx1, hαx1, scaleHalf_conj_eq_smul_pauli hU hx1⟩
    | _ + 2 => omega
  · intro ⟨q, hq⟩
    match q with
    | 0 => exact ⟨zz0, xz0, z8ToDZ8.toFun αz0, hαz0, scaleHalf_conj_eq_smul_pauli hU hz0⟩
    | 1 => exact ⟨zz1, xz1, z8ToDZ8.toFun αz1, hαz1, scaleHalf_conj_eq_smul_pauli hU hz1⟩
    | _ + 2 => omega

private theorem blkDiag_mul_blkAntidiag {R : Type u} [StarCommRing R] {n : Nat}
    (A B P Q : Mat R (2 ^ n)) :
    matMul (blkDiag A B) (blkAntidiag P Q) = blkAntidiag (matMul A P) (matMul B Q) := by
  rw [← blkDiag_mul_hiX P Q, ← matMul_assoc, blkDiag_mul, blkDiag_mul_hiX]

private theorem blkAntidiag_mul_blkDiag {R : Type u} [StarCommRing R] {n : Nat}
    (P Q A B : Mat R (2 ^ n)) :
    matMul (blkAntidiag P Q) (blkDiag A B) = blkAntidiag (matMul P B) (matMul Q A) := by
  rw [blkAntidiag_eq_hiX_mul_blkDiag P Q, matMul_assoc, blkDiag_mul,
      ← blkAntidiag_eq_hiX_mul_blkDiag]

/-- Exact block formula for conjugating `pauliHiX n` by `blkAntidiag U U†`:
    `matConj (blkAntidiag U U†) (pauliHiX n) = blkAntidiag (U * U) (U * U)†`. -/
theorem blkAntidiag_herm_conj_hiX {R : Type u} [StarCommRing R] {n : Nat}
    (U : Mat R (2 ^ n)) :
    matConj (blkAntidiag U (matDag U)) (pauliHiX n) =
      blkAntidiag (matMul U U) (matDag (matMul U U)) := by
  have hdag : matDag (blkAntidiag U (matDag U)) = blkAntidiag U (matDag U) := by
    conv => lhs; arg 1; rw [blkAntidiag_eq_hiX_mul_blkDiag]
    rw [matDag_mul, blkDiag_dag, matDag_dag, pauliHiX, pauliX_dag, ← pauliHiX, blkDiag_mul_hiX]
  rw [matConj, hdag]
  conv => lhs; arg 1; arg 1; rw [← blkDiag_mul_hiX U (matDag U)]
  rw [matMul_assoc (blkDiag U (matDag U)) (pauliHiX n) (pauliHiX n),
      pauliHiX, pauliX_sq, matMul_id, blkDiag_mul_blkAntidiag, matDag_mul]

private theorem z_split_hi4 {z : Fin (2 ^ 3)} (hz : 4 ≤ z.val) :
    finXor (⟨2 ^ 2, by decide⟩ : Fin (2 ^ 3)) ⟨z.val % 4, by omega⟩ = z := by
  apply Fin.ext
  have hzlt : z.val < 8 := z.isLt
  show (4 : Nat) ^^^ (z.val % 4) = z.val
  have hcases : z.val = 4 ∨ z.val = 5 ∨ z.val = 6 ∨ z.val = 7 := by omega
  rcases hcases with h | h | h | h <;> simp [h]

private theorem x_split_hi4 {x : Fin (2 ^ 3)} (hx : 4 ≤ x.val) :
    finXor (⟨x.val - 4, by omega⟩ : Fin (2 ^ 3)) ⟨2 ^ 2, by decide⟩ = x := by
  apply Fin.ext
  have hxlt : x.val < 8 := x.isLt
  show (x.val - 4) ^^^ (4 : Nat) = x.val
  have hcases : x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by omega
  rcases hcases with h | h | h | h <;> simp [h]

/-- Exact 3-qubit Pauli split by MSB (bit 2): if `x < 4`, `pauliMat 3 z x` is `blkDiag`. -/
private theorem pauliMat3_blkDiag {z x : Fin (2 ^ 3)} (hx : x.val < 4) :
    (pauliMat 3 z x : Mat DZ8 (2 ^ 3)) =
      blkDiag (pauliMat 2 ⟨z.val % 4, by omega⟩ ⟨x.val, hx⟩)
              (matSmul (signVal (4 ≤ z.val)) (pauliMat 2 ⟨z.val % 4, by omega⟩ ⟨x.val, hx⟩)) := by
  by_cases hz : 4 ≤ z.val
  · simp only [hz, decide_true, signVal_true, ← matNeg_eq_smul]
    have h1 : blkDiag (pauliMat 2 ⟨z.val % 4, by omega⟩ ⟨x.val, hx⟩ : Mat DZ8 (2 ^ 2))
                      (matNeg (pauliMat 2 ⟨z.val % 4, by omega⟩ ⟨x.val, hx⟩)) =
        matMul (pauliHiZ 2) (kronId (pauliMat 2 ⟨z.val % 4, by omega⟩ ⟨x.val, hx⟩)) := by
      rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul]
    rw [h1, pauliMat_kronId, pauliHiZ, pauliZ, pauliMat_mul, bitDot_zero_right, signVal_false,
        matSmul_one]
    congr 1
    · exact (z_split_hi4 hz).symm
    · exact (finXor_zero_left x).symm
  · simp only [hz, decide_false, signVal_false, matSmul_one]
    have hmod : z.val % 4 = z.val := Nat.mod_eq_of_lt (by omega)
    change _ = kronId (pauliMat 2 ⟨z.val % 4, by omega⟩ ⟨x.val, hx⟩)
    rw [pauliMat_kronId]
    congr 1
    exact Fin.ext hmod.symm

/-- Exact 3-qubit Pauli split by MSB (bit 2): if `4 ≤ x`, `pauliMat 3 z x` is `blkAntidiag`. -/
private theorem pauliMat3_blkAntidiag {z x : Fin (2 ^ 3)} (hx : 4 ≤ x.val) :
    (pauliMat 3 z x : Mat DZ8 (2 ^ 3)) =
      blkAntidiag (pauliMat 2 ⟨z.val % 4, by omega⟩ ⟨x.val - 4, by omega⟩)
                  (matSmul (signVal (4 ≤ z.val)) (pauliMat 2 ⟨z.val % 4, by omega⟩ ⟨x.val - 4, by omega⟩)) := by
  have hxlt : x.val < 8 := x.isLt
  have hsub : x.val - 4 < 4 := by omega
  rw [← blkDiag_mul_hiX, ← pauliMat3_blkDiag (z := z) (x := ⟨x.val - 4, by omega⟩) hsub,
      pauliHiX, pauliX, pauliMat_mul, bitDot_zero_left, signVal_false, matSmul_one]
  congr 1
  · exact (finXor_zero_right z).symm
  · exact (x_split_hi4 hx).symm

-- ============================================================================
-- SECTION 2: EXACT 3-QUBIT COUNTEREXAMPLE V3q IN Z[zeta_8] / 4
-- ============================================================================

/-- `2 · D0` over `Z8 = Z[zeta_8]`, where `D0 = diag(1, zeta_8, i, -zeta_8)`. -/
def D0_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨2, 0, 0, 0⟩
  | 1, 1 => ⟨0, 2, 0, 0⟩
  | 2, 2 => ⟨0, 0, 2, 0⟩
  | 3, 3 => ⟨0, -2, 0, 0⟩
  | _, _ => rzero

/-- `2 · W1` over `Z8 = Z[zeta_8]`, where `W1 = C_rel · D1`. -/
def W1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, -1, 0, 1⟩
  | 0, 1 => ⟨1, 0, -1, 0⟩
  | 1, 2 => ⟨0, 1, 0, 1⟩
  | 1, 3 => ⟨-1, 0, 1, 0⟩
  | 2, 2 => ⟨0, 1, 0, 1⟩
  | 2, 3 => ⟨1, 0, -1, 0⟩
  | 3, 0 => ⟨0, 1, 0, -1⟩
  | 3, 1 => ⟨1, 0, -1, 0⟩
  | _, _ => rzero

/-- `2 · C_R†` over `Z8 = Z[zeta_8]` (purely in `Z[i]`, exact 3-qubit Clifford). -/
def CRdag_int : Mat Z8 (2 ^ 3) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0, 0, 0⟩ | 0, 3 => ⟨0, 0, -1, 0⟩ | 0, 4 => ⟨1, 0, 0, 0⟩ | 0, 7 => ⟨0, 0, 1, 0⟩
  | 1, 0 => ⟨1, 0, 0, 0⟩ | 1, 3 => ⟨0, 0, -1, 0⟩ | 1, 4 => ⟨-1, 0, 0, 0⟩ | 1, 7 => ⟨0, 0, -1, 0⟩
  | 2, 1 => ⟨1, 0, 0, 0⟩ | 2, 2 => ⟨0, 0, 1, 0⟩ | 2, 5 => ⟨1, 0, 0, 0⟩ | 2, 6 => ⟨0, 0, -1, 0⟩
  | 3, 1 => ⟨1, 0, 0, 0⟩ | 3, 2 => ⟨0, 0, 1, 0⟩ | 3, 5 => ⟨-1, 0, 0, 0⟩ | 3, 6 => ⟨0, 0, 1, 0⟩
  | 4, 0 => ⟨1, 0, 0, 0⟩ | 4, 3 => ⟨0, 0, 1, 0⟩ | 4, 4 => ⟨1, 0, 0, 0⟩ | 4, 7 => ⟨0, 0, -1, 0⟩
  | 5, 0 => ⟨1, 0, 0, 0⟩ | 5, 3 => ⟨0, 0, 1, 0⟩ | 5, 4 => ⟨-1, 0, 0, 0⟩ | 5, 7 => ⟨0, 0, 1, 0⟩
  | 6, 1 => ⟨1, 0, 0, 0⟩ | 6, 2 => ⟨0, 0, -1, 0⟩ | 6, 5 => ⟨1, 0, 0, 0⟩ | 6, 6 => ⟨0, 0, 1, 0⟩
  | 7, 1 => ⟨1, 0, 0, 0⟩ | 7, 2 => ⟨0, 0, -1, 0⟩ | 7, 5 => ⟨-1, 0, 0, 0⟩ | 7, 6 => ⟨0, 0, -1, 0⟩
  | _, _ => rzero

/-- Exact cleared-denominator 8×8 matrix `4 · V3q` over `Z8 = Z[zeta_8]`. -/
def V3q_int : Mat Z8 (2 ^ 3) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨2, 0, 0, 0⟩ | 0, 3 => ⟨0, 0, -2, 0⟩ | 0, 4 => ⟨2, 0, 0, 0⟩ | 0, 7 => ⟨0, 0, 2, 0⟩
  | 1, 0 => ⟨0, 2, 0, 0⟩ | 1, 3 => ⟨0, 0, 0, -2⟩ | 1, 4 => ⟨0, -2, 0, 0⟩ | 1, 7 => ⟨0, 0, 0, -2⟩
  | 2, 1 => ⟨0, 0, 2, 0⟩ | 2, 2 => ⟨-2, 0, 0, 0⟩ | 2, 5 => ⟨0, 0, 2, 0⟩ | 2, 6 => ⟨2, 0, 0, 0⟩
  | 3, 1 => ⟨0, -2, 0, 0⟩ | 3, 2 => ⟨0, 0, 0, -2⟩ | 3, 5 => ⟨0, 2, 0, 0⟩ | 3, 6 => ⟨0, 0, 0, -2⟩
  | 4, 0 => ⟨1, -1, -1, 1⟩ | 4, 3 => ⟨1, -1, 1, -1⟩ | 4, 4 => ⟨-1, -1, 1, 1⟩ | 4, 7 => ⟨1, 1, 1, 1⟩
  | 5, 1 => ⟨-1, 1, 1, 1⟩ | 5, 2 => ⟨1, 1, 1, -1⟩ | 5, 5 => ⟨1, 1, -1, 1⟩ | 5, 6 => ⟨1, -1, 1, 1⟩
  | 6, 1 => ⟨1, 1, -1, 1⟩ | 6, 2 => ⟨-1, 1, -1, -1⟩ | 6, 5 => ⟨-1, 1, 1, 1⟩ | 6, 6 => ⟨-1, -1, -1, 1⟩
  | 7, 0 => ⟨1, 1, -1, -1⟩ | 7, 3 => ⟨1, 1, 1, 1⟩ | 7, 4 => ⟨-1, 1, 1, -1⟩ | 7, 7 => ⟨1, -1, 1, -1⟩
  | _, _ => rzero

def D0 : Mat DZ8 (2 ^ 2) := scaleHalf D0_int
def W1 : Mat DZ8 (2 ^ 2) := scaleHalf W1_int
def Wblk : Mat DZ8 (2 ^ 3) := blkDiag D0 W1
def CRdag : Mat DZ8 (2 ^ 3) := scaleHalf CRdag_int

/-- Exact 8×8 unitary 3-qubit counterexample `V3q ∈ U(8) ∩ M_8((1/4) Z[zeta_8])`. -/
def V3q : Mat DZ8 (2 ^ 3) := scaleQuarter V3q_int

private theorem d0_int_uL : matMul (matDag D0_int) D0_int = matSmul (z8OfInt 4) (matId (2 ^ 2)) :=
  matEq_of_forall (by decide)
private theorem d0_int_uR : matMul D0_int (matDag D0_int) = matSmul (z8OfInt 4) (matId (2 ^ 2)) :=
  matEq_of_forall (by decide)
private theorem w1_int_uL : matMul (matDag W1_int) W1_int = matSmul (z8OfInt 4) (matId (2 ^ 2)) :=
  matEq_of_forall (by decide)
private theorem w1_int_uR : matMul W1_int (matDag W1_int) = matSmul (z8OfInt 4) (matId (2 ^ 2)) :=
  matEq_of_forall (by decide)
private theorem crdag_int_uL :
    matMul (matDag CRdag_int) CRdag_int = matSmul (z8OfInt 4) (matId (2 ^ 3)) :=
  matEq_of_forall (by decide)
private theorem crdag_int_uR :
    matMul CRdag_int (matDag CRdag_int) = matSmul (z8OfInt 4) (matId (2 ^ 3)) :=
  matEq_of_forall (by decide)

private theorem v3q_int_factor : V3q_int = matMul (blkDiag D0_int W1_int) CRdag_int :=
  matEq_of_forall (by decide)

theorem d0_unitary : IsUnitary D0 := scaleHalf_unitary d0_int_uL d0_int_uR
theorem w1_unitary : IsUnitary W1 := scaleHalf_unitary w1_int_uL w1_int_uR
theorem wblk_unitary : IsUnitary Wblk := blkDiag_unitary d0_unitary w1_unitary
theorem crdag_unitary : IsUnitary CRdag := scaleHalf_unitary crdag_int_uL crdag_int_uR

/-- Cleared-denominator exact unitarity over `Z8 = Z[zeta_8]`: `V3q_int† · V3q_int = 16 · I_8`. -/
theorem v3q_int_unitary :
    matMul (matDag V3q_int) V3q_int = matSmul (z8OfInt 16) (matId (2 ^ 3)) ∧
    matMul V3q_int (matDag V3q_int) = matSmul (z8OfInt 16) (matId (2 ^ 3)) := by
  rw [v3q_int_factor]
  have hwL : matMul (matDag (blkDiag D0_int W1_int)) (blkDiag D0_int W1_int) =
      matSmul (z8OfInt 4) (matId (2 ^ 3)) := by
    rw [blkDiag_dag, blkDiag_mul, d0_int_uL, w1_int_uL, ← blkDiag_smul, blkDiag_id]
  have hwR : matMul (blkDiag D0_int W1_int) (matDag (blkDiag D0_int W1_int)) =
      matSmul (z8OfInt 4) (matId (2 ^ 3)) := by
    rw [blkDiag_dag, blkDiag_mul, d0_int_uR, w1_int_uR, ← blkDiag_smul, blkDiag_id]
  have h44 : rmul (z8OfInt 4) (z8OfInt 4) = z8OfInt 16 := by decide
  constructor
  · rw [matDag_mul, matMul_assoc, ← matMul_assoc (matDag (blkDiag D0_int W1_int)),
        hwL, matSmul_mul, matId_mul, matMul_smul, crdag_int_uL, matSmul_smul, h44]
  · rw [matDag_mul, matMul_assoc, ← matMul_assoc CRdag_int,
        crdag_int_uR, matSmul_mul, matId_mul, matMul_smul, hwR, matSmul_smul, h44]

theorem v3q_eq_wblk_mul_crdag : V3q = matMul Wblk CRdag := by
  have hmap_blk : mapMat z8ToDZ8 (blkDiag D0_int W1_int) =
      blkDiag (mapMat z8ToDZ8 D0_int) (mapMat z8ToDZ8 W1_int) := by
    apply matExt; intro i j
    simp only [mapMat, blkDiag]
    split
    · split <;> rfl
    · exact z8ToDZ8.map_zero
  simp only [V3q, scaleQuarter, v3q_int_factor, mapMat_mul, hmap_blk,
             Wblk, D0, W1, CRdag, scaleHalf, dz8Quarter]
  rw [← blkDiag_smul, matSmul_mul, matMul_smul, matSmul_smul]

/-- Exact unitarity of `V3q` over `DZ8 = Z[zeta_8][1/2]`. -/
theorem v3q_unitary : IsUnitary V3q := by
  rw [v3q_eq_wblk_mul_crdag]
  exact isUnitary_mul wblk_unitary crdag_unitary

-- ============================================================================
-- SECTION 3: ALL 6 SINGLE-QUBIT GENERATOR CONJUGATES LIE IN C_3(3)
-- ============================================================================

private def B01_X0_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 1 => ⟨0, -1, 0, -1⟩ | 0, 2 => ⟨0, -1, 0, -1⟩
  | 1, 1 => ⟨0, -1, 0, -1⟩ | 1, 2 => ⟨0, 1, 0, 1⟩
  | 2, 0 => ⟨0, -1, 0, -1⟩ | 2, 3 => ⟨0, 1, 0, 1⟩
  | 3, 0 => ⟨0, -1, 0, -1⟩ | 3, 3 => ⟨0, -1, 0, -1⟩
  | _, _ => rzero

private def B00_X1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 3 => ⟨0, 2, 0, 0⟩ | 1, 2 => ⟨0, -2, 0, 0⟩
  | 2, 1 => ⟨0, 0, 0, 2⟩ | 3, 0 => ⟨0, 0, 0, -2⟩
  | _, _ => rzero

private def B11_X1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 2 => ⟨0, 0, 0, -2⟩ | 1, 3 => ⟨0, 2, 0, 0⟩
  | 2, 0 => ⟨0, 2, 0, 0⟩ | 3, 1 => ⟨0, 0, 0, -2⟩
  | _, _ => rzero

private def B01_X2_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, -1, 0, 1⟩ | 0, 3 => ⟨0, 1, 0, -1⟩
  | 1, 0 => ⟨0, -1, 0, -1⟩ | 1, 3 => ⟨0, -1, 0, -1⟩
  | 2, 1 => ⟨0, 1, 0, -1⟩ | 2, 2 => ⟨0, 1, 0, -1⟩
  | 3, 1 => ⟨0, -1, 0, -1⟩ | 3, 2 => ⟨0, 1, 0, 1⟩
  | _, _ => rzero

private def B01_Z0_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, -1, 0, 1⟩ | 0, 3 => ⟨0, 1, 0, -1⟩
  | 1, 0 => ⟨0, 1, 0, 1⟩ | 1, 3 => ⟨0, 1, 0, 1⟩
  | 2, 1 => ⟨0, -1, 0, 1⟩ | 2, 2 => ⟨0, -1, 0, 1⟩
  | 3, 1 => ⟨0, -1, 0, -1⟩ | 3, 2 => ⟨0, 1, 0, 1⟩
  | _, _ => rzero

private def B01_Z1_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, -1, 0, 1⟩ | 0, 3 => ⟨0, 1, 0, -1⟩
  | 1, 0 => ⟨0, 1, 0, 1⟩ | 1, 3 => ⟨0, 1, 0, 1⟩
  | 2, 1 => ⟨0, 1, 0, -1⟩ | 2, 2 => ⟨0, 1, 0, -1⟩
  | 3, 1 => ⟨0, 1, 0, 1⟩ | 3, 2 => ⟨0, -1, 0, -1⟩
  | _, _ => rzero

private def B00_Z2_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 1 => ⟨0, 0, 0, -2⟩ | 1, 0 => ⟨0, 2, 0, 0⟩
  | 2, 3 => ⟨0, -2, 0, 0⟩ | 3, 2 => ⟨0, 0, 0, 2⟩
  | _, _ => rzero

private def B11_Z2_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, -1, 0, 1⟩ | 0, 3 => ⟨0, -1, 0, -1⟩
  | 1, 1 => ⟨0, 1, 0, -1⟩ | 1, 2 => ⟨0, 1, 0, 1⟩
  | 2, 1 => ⟨0, -1, 0, -1⟩ | 2, 2 => ⟨0, -1, 0, 1⟩
  | 3, 0 => ⟨0, 1, 0, 1⟩ | 3, 3 => ⟨0, 1, 0, -1⟩
  | _, _ => rzero

private theorem blkAntidiag_smul {R : Type u} [StarCommRing R] {n : Nat}
    (c : R) (P Q : Mat R (2 ^ n)) :
    matSmul c (blkAntidiag P Q) = blkAntidiag (matSmul c P) (matSmul c Q) := by
  apply matExt; intro i j
  simp only [matSmul, blkAntidiag]
  split
  · split <;> rfl
  · exact rmul_zero c

/-- Lift a scaled-by-2 block identity `2 · (L * P) = R * M` into `DZ8`. -/
private theorem scaleHalf_mul_pauli_eq {L R M P : Mat Z8 (2 ^ 2)}
    (h : matSmul (z8OfInt 2) (matMul L P) = matMul R M) :
    matMul (scaleHalf L) (mapMat z8ToDZ8 P) = matMul (scaleHalf R) (scaleHalf M) := by
  simp only [scaleHalf]
  rw [matSmul_mul, matMul_smul, matSmul_mul, matSmul_smul,
      ← mapMat_mul, ← mapMat_mul, ← h, mapMat_smul, matSmul_smul, half_sq_two]

private theorem blkDiag_congr {R : Type u} [StarCommRing R] {n : Nat}
    {A A' B B' : Mat R (2 ^ n)} (hA : A = A') (hB : B = B') :
    blkDiag A B = blkDiag A' B' := by rw [hA, hB]

private theorem blkAntidiag_congr {R : Type u} [StarCommRing R] {n : Nat}
    {A A' B B' : Mat R (2 ^ n)} (hA : A = A') (hB : B = B') :
    blkAntidiag A B = blkAntidiag A' B' := by rw [hA, hB]

private theorem conj_v3q_antidiag {zg xg zc xc : Fin (2 ^ 3)} {αc : Z8} {B : Mat Z8 (2 ^ 2)}
    (hxc : 4 ≤ xc.val)
    (hCR : matMul CRdag_int (pauliMat 3 zg xg) = matMul (matSmul αc (pauliMat 3 zc xc)) CRdag_int)
    (hblk1 : matSmul (z8OfInt 2)
               (matMul D0_int (matSmul αc (pauliMat 2 ⟨zc.val % 4, by omega⟩ ⟨xc.val - 4, by omega⟩))) =
             matMul B W1_int)
    (hblk2 : matSmul (z8OfInt 2)
               (matMul W1_int (matSmul (rmul αc (signVal (4 ≤ zc.val)))
                                       (pauliMat 2 ⟨zc.val % 4, by omega⟩ ⟨xc.val - 4, by omega⟩))) =
             matMul (matDag B) D0_int) :
    matConj V3q (pauliMat 3 zg xg) = blkAntidiag (scaleHalf B) (matDag (scaleHalf B)) := by
  rw [v3q_eq_wblk_mul_crdag, matConj_comp, CRdag, scaleHalf_conj_eq_smul_pauli crdag_unitary hCR]
  rw [matConj_eq_iff_mul_eq wblk_unitary, pauliMat3_blkAntidiag hxc, blkAntidiag_smul,
      Wblk, D0, W1, blkDiag_mul_blkAntidiag, blkAntidiag_mul_blkDiag, scaleHalf_dag]
  apply blkAntidiag_congr
  · have h1 := scaleHalf_mul_pauli_eq hblk1
    rw [mapMat_smul, mapMat_pauliMat] at h1
    exact h1
  · have h2 := scaleHalf_mul_pauli_eq hblk2
    rw [mapMat_smul, mapMat_pauliMat] at h2
    rw [matSmul_smul, ← z8ToDZ8.map_signVal, ← z8ToDZ8.map_mul]
    exact h2

private theorem conj_v3q_diag {zg xg zc xc : Fin (2 ^ 3)} {αc : Z8} {B0 B1 : Mat Z8 (2 ^ 2)}
    (hxc : xc.val < 4)
    (hCR : matMul CRdag_int (pauliMat 3 zg xg) = matMul (matSmul αc (pauliMat 3 zc xc)) CRdag_int)
    (hblk1 : matSmul (z8OfInt 2)
               (matMul D0_int (matSmul αc (pauliMat 2 ⟨zc.val % 4, by omega⟩ ⟨xc.val, hxc⟩))) =
             matMul B0 D0_int)
    (hblk2 : matSmul (z8OfInt 2)
               (matMul W1_int (matSmul (rmul αc (signVal (4 ≤ zc.val)))
                                       (pauliMat 2 ⟨zc.val % 4, by omega⟩ ⟨xc.val, hxc⟩))) =
             matMul B1 W1_int) :
    matConj V3q (pauliMat 3 zg xg) = blkDiag (scaleHalf B0) (scaleHalf B1) := by
  rw [v3q_eq_wblk_mul_crdag, matConj_comp, CRdag, scaleHalf_conj_eq_smul_pauli crdag_unitary hCR]
  rw [matConj_eq_iff_mul_eq wblk_unitary, pauliMat3_blkDiag hxc, blkDiag_smul,
      Wblk, D0, W1, blkDiag_mul, blkDiag_mul]
  apply blkDiag_congr
  · have h1 := scaleHalf_mul_pauli_eq hblk1
    rw [mapMat_smul, mapMat_pauliMat] at h1
    exact h1
  · have h2 := scaleHalf_mul_pauli_eq hblk2
    rw [mapMat_smul, mapMat_pauliMat] at h2
    rw [matSmul_smul, ← z8ToDZ8.map_signVal, ← z8ToDZ8.map_mul]
    exact h2

private theorem scaleHalf_pow4_pauli_sym {B : Mat Z8 (2 ^ 2)} {zp xp : Fin (2 ^ 2)} {α : Z8}
    (hα : IsUnitScalar (z8ToDZ8.toFun α))
    (hpow : matMul (matMul B B) (matMul B B) = matSmul (rmul (z8OfInt 16) α) (pauliMat 2 zp xp))
    (hsym : matSmul α (pauliMat 2 zp xp) = matDag (matSmul α (pauliMat 2 zp xp)) ∨
            matSmul α (pauliMat 2 zp xp) = matNeg (matDag (matSmul α (pauliMat 2 zp xp)))) :
    IsPauliProj (matMul (matMul (scaleHalf B) (scaleHalf B)) (matMul (scaleHalf B) (scaleHalf B))) ∧
    (matMul (matMul (scaleHalf B) (scaleHalf B)) (matMul (scaleHalf B) (scaleHalf B)) =
      matDag (matMul (matMul (scaleHalf B) (scaleHalf B)) (matMul (scaleHalf B) (scaleHalf B))) ∨
     matMul (matMul (scaleHalf B) (scaleHalf B)) (matMul (scaleHalf B) (scaleHalf B)) =
      matNeg (matDag (matMul (matMul (scaleHalf B) (scaleHalf B)) (matMul (scaleHalf B) (scaleHalf B))))) := by
  have heq : matMul (matMul (scaleHalf B) (scaleHalf B)) (matMul (scaleHalf B) (scaleHalf B)) =
      matSmul (z8ToDZ8.toFun α) (pauliMat 2 zp xp) := by
    simp only [scaleHalf, matSmul_mul, matMul_smul, matSmul_smul]
    rw [← mapMat_mul, ← mapMat_mul, hpow, mapMat_smul, mapMat_pauliMat,
        matSmul_smul, z8ToDZ8.map_mul, ← StarCommRing.mul_assoc]
    change matSmul (rmul (rmul (rmul dz8Quarter dz8Quarter) (z8ToDZ8.toFun (z8OfInt 16)))
                         (z8ToDZ8.toFun α)) (pauliMat 2 zp xp) = _
    rw [quarter_sq_sixteen, StarCommRing.one_mul]
  rw [heq]
  refine ⟨⟨zp, xp, z8ToDZ8.toFun α, hα, rfl⟩, ?_⟩
  rcases hsym with hs | hs
  · left
    have h1 := congrArg (mapMat z8ToDZ8) hs
    simpa only [mapMat_smul, mapMat_pauliMat, mapMat_dag] using h1
  · right
    have h1 := congrArg (mapMat z8ToDZ8) hs
    simpa only [mapMat_smul, mapMat_pauliMat, mapMat_dag, mapMat_neg] using h1

private theorem scaleHalf_rel_sq_pauli_sym {A B : Mat Z8 (2 ^ 2)} {zp xp : Fin (2 ^ 2)} {α : Z8}
    (hα : IsUnitScalar (z8ToDZ8.toFun α))
    (hpow : matMul (matMul (matDag A) B) (matMul (matDag A) B) =
            matSmul (rmul (z8OfInt 16) α) (pauliMat 2 zp xp))
    (hsym : matSmul α (pauliMat 2 zp xp) = matDag (matSmul α (pauliMat 2 zp xp)) ∨
            matSmul α (pauliMat 2 zp xp) = matNeg (matDag (matSmul α (pauliMat 2 zp xp)))) :
    IsPauliProj (matMul (matMul (matDag (scaleHalf A)) (scaleHalf B))
                        (matMul (matDag (scaleHalf A)) (scaleHalf B))) ∧
    (matMul (matMul (matDag (scaleHalf A)) (scaleHalf B))
            (matMul (matDag (scaleHalf A)) (scaleHalf B)) =
      matDag (matMul (matMul (matDag (scaleHalf A)) (scaleHalf B))
                     (matMul (matDag (scaleHalf A)) (scaleHalf B))) ∨
     matMul (matMul (matDag (scaleHalf A)) (scaleHalf B))
            (matMul (matDag (scaleHalf A)) (scaleHalf B)) =
      matNeg (matDag (matMul (matMul (matDag (scaleHalf A)) (scaleHalf B))
                             (matMul (matDag (scaleHalf A)) (scaleHalf B))))) := by
  have heq : matMul (matMul (matDag (scaleHalf A)) (scaleHalf B))
                    (matMul (matDag (scaleHalf A)) (scaleHalf B)) =
      matSmul (z8ToDZ8.toFun α) (pauliMat 2 zp xp) := by
    rw [scaleHalf_dag]
    simp only [scaleHalf, matSmul_mul, matMul_smul, matSmul_smul]
    rw [← mapMat_mul, ← mapMat_mul, hpow, mapMat_smul, mapMat_pauliMat,
        matSmul_smul, z8ToDZ8.map_mul, ← StarCommRing.mul_assoc]
    change matSmul (rmul (rmul (rmul dz8Quarter dz8Quarter) (z8ToDZ8.toFun (z8OfInt 16)))
                         (z8ToDZ8.toFun α)) (pauliMat 2 zp xp) = _
    rw [quarter_sq_sixteen, StarCommRing.one_mul]
  rw [heq]
  refine ⟨⟨zp, xp, z8ToDZ8.toFun α, hα, rfl⟩, ?_⟩
  rcases hsym with hs | hs
  · left
    have h1 := congrArg (mapMat z8ToDZ8) hs
    simpa only [mapMat_smul, mapMat_pauliMat, mapMat_dag] using h1
  · right
    have h1 := congrArg (mapMat z8ToDZ8) hs
    simpa only [mapMat_smul, mapMat_pauliMat, mapMat_dag, mapMat_neg] using h1

private theorem v3q_gen_X0 : InCH 2 (matConj V3q (pauliX 3 ⟨0, by decide⟩)) := by
  have hconj : matConj V3q (pauliX 3 ⟨0, by decide⟩) =
      blkAntidiag (scaleHalf B01_X0_int) (matDag (scaleHalf B01_X0_int)) :=
    conj_v3q_antidiag (zc := ⟨0, by decide⟩) (xc := ⟨6, by decide⟩) (αc := rone) (by decide)
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  rw [hconj]
  have hU : IsUnitary (scaleHalf B01_X0_int) :=
    scaleHalf_unitary (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have hC2 : InCH 1 (scaleHalf B01_X0_int) :=
    scaleHalf_inC2_4 hU ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩
      ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
      rone rone (rneg rone) rone
      z8_unit_one z8_unit_one z8_unit_neg_one z8_unit_one
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have ⟨h4, h4s⟩ := scaleHalf_pow4_pauli_sym (B := B01_X0_int)
    (zp := ⟨1, by decide⟩) (xp := ⟨2, by decide⟩) (α := rneg rone) z8_unit_neg_one
    (matEq_of_forall (by decide)) (Or.inl (matEq_of_forall (by decide)))
  exact blkAntidiag_in_C3 hC2 h4 h4s

private theorem v3q_gen_X1 : InCH 2 (matConj V3q (pauliX 3 ⟨1, by decide⟩)) := by
  have hconj : matConj V3q (pauliX 3 ⟨1, by decide⟩) =
      blkDiag (scaleHalf B00_X1_int) (scaleHalf B11_X1_int) :=
    conj_v3q_diag (zc := ⟨6, by decide⟩) (xc := ⟨3, by decide⟩) (αc := z8NegImagI) (by decide)
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  rw [hconj]
  have hU0 : IsUnitary (scaleHalf B00_X1_int) :=
    scaleHalf_unitary (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have hU1 : IsUnitary (scaleHalf B11_X1_int) :=
    scaleHalf_unitary (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have hC2_0 : InCH 1 (scaleHalf B00_X1_int) :=
    scaleHalf_inC2_4 hU0 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩
      ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
      (rneg rone) z8NegImagI (rneg rone) (rneg rone)
      z8_unit_neg_one z8_unit_neg_i z8_unit_neg_one z8_unit_neg_one
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have hC2_1 : InCH 1 (scaleHalf B11_X1_int) :=
    scaleHalf_inC2_4 hU1 ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩
      ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
      z8NegImagI z8NegImagI rone (rneg rone)
      z8_unit_neg_i z8_unit_neg_i z8_unit_one z8_unit_neg_one
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have ⟨h2, h2s⟩ := scaleHalf_rel_sq_pauli_sym (A := B00_X1_int) (B := B11_X1_int)
    (zp := ⟨2, by decide⟩) (xp := ⟨0, by decide⟩) (α := z8NegImagI) z8_unit_neg_i
    (matEq_of_forall (by decide)) (Or.inr (matEq_of_forall (by decide)))
  exact blkDiag_in_C3 hC2_0 hC2_1 h2 h2s

private theorem v3q_gen_X2 : InCH 2 (matConj V3q (pauliX 3 ⟨2, by decide⟩)) := by
  have hconj : matConj V3q (pauliX 3 ⟨2, by decide⟩) =
      blkAntidiag (scaleHalf B01_X2_int) (matDag (scaleHalf B01_X2_int)) :=
    conj_v3q_antidiag (zc := ⟨1, by decide⟩) (xc := ⟨4, by decide⟩) (αc := rone) (by decide)
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  rw [hconj]
  have hU : IsUnitary (scaleHalf B01_X2_int) :=
    scaleHalf_unitary (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have hC2 : InCH 1 (scaleHalf B01_X2_int) :=
    scaleHalf_inC2_4 hU ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
      ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩
      z8NegImagI z8ImagI z8NegImagI z8NegImagI
      z8_unit_neg_i z8_unit_i z8_unit_neg_i z8_unit_neg_i
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have ⟨h4, h4s⟩ := scaleHalf_pow4_pauli_sym (B := B01_X2_int)
    (zp := ⟨0, by decide⟩) (xp := ⟨0, by decide⟩) (α := rone) z8_unit_one
    (matEq_of_forall (by decide)) (Or.inl (matEq_of_forall (by decide)))
  exact blkAntidiag_in_C3 hC2 h4 h4s

private theorem v3q_gen_Z0 : InCH 2 (matConj V3q (pauliZ 3 ⟨0, by decide⟩)) := by
  have hconj : matConj V3q (pauliZ 3 ⟨0, by decide⟩) =
      blkAntidiag (scaleHalf B01_Z0_int) (matDag (scaleHalf B01_Z0_int)) :=
    conj_v3q_antidiag (zc := ⟨2, by decide⟩) (xc := ⟨4, by decide⟩) (αc := rone) (by decide)
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  rw [hconj]
  have hU : IsUnitary (scaleHalf B01_Z0_int) :=
    scaleHalf_unitary (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have hC2 : InCH 1 (scaleHalf B01_Z0_int) :=
    scaleHalf_inC2_4 hU ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
      ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩
      z8NegImagI z8ImagI z8ImagI z8ImagI
      z8_unit_neg_i z8_unit_i z8_unit_i z8_unit_i
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have ⟨h4, h4s⟩ := scaleHalf_pow4_pauli_sym (B := B01_Z0_int)
    (zp := ⟨2, by decide⟩) (xp := ⟨2, by decide⟩) (α := z8ImagI) z8_unit_i
    (matEq_of_forall (by decide)) (Or.inl (matEq_of_forall (by decide)))
  exact blkAntidiag_in_C3 hC2 h4 h4s

private theorem v3q_gen_Z1 : InCH 2 (matConj V3q (pauliZ 3 ⟨1, by decide⟩)) := by
  have hconj : matConj V3q (pauliZ 3 ⟨1, by decide⟩) =
      blkAntidiag (scaleHalf B01_Z1_int) (matDag (scaleHalf B01_Z1_int)) :=
    conj_v3q_antidiag (zc := ⟨0, by decide⟩) (xc := ⟨4, by decide⟩) (αc := rone) (by decide)
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  rw [hconj]
  have hU : IsUnitary (scaleHalf B01_Z1_int) :=
    scaleHalf_unitary (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have hC2 : InCH 1 (scaleHalf B01_Z1_int) :=
    scaleHalf_inC2_4 hU ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
      ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩
      z8ImagI z8NegImagI z8ImagI z8ImagI
      z8_unit_i z8_unit_neg_i z8_unit_i z8_unit_i
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have ⟨h4, h4s⟩ := scaleHalf_pow4_pauli_sym (B := B01_Z1_int)
    (zp := ⟨0, by decide⟩) (xp := ⟨0, by decide⟩) (α := rone) z8_unit_one
    (matEq_of_forall (by decide)) (Or.inl (matEq_of_forall (by decide)))
  exact blkAntidiag_in_C3 hC2 h4 h4s

private theorem v3q_gen_Z2 : InCH 2 (matConj V3q (pauliZ 3 ⟨2, by decide⟩)) := by
  have hconj : matConj V3q (pauliZ 3 ⟨2, by decide⟩) =
      blkDiag (scaleHalf B00_Z2_int) (scaleHalf B11_Z2_int) :=
    conj_v3q_diag (zc := ⟨0, by decide⟩) (xc := ⟨1, by decide⟩) (αc := rone) (by decide)
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  rw [hconj]
  have hU0 : IsUnitary (scaleHalf B00_Z2_int) :=
    scaleHalf_unitary (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have hU1 : IsUnitary (scaleHalf B11_Z2_int) :=
    scaleHalf_unitary (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have hC2_0 : InCH 1 (scaleHalf B00_Z2_int) :=
    scaleHalf_inC2_4 hU0 ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩
      ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
      z8NegImagI z8ImagI (rneg rone) rone
      z8_unit_neg_i z8_unit_i z8_unit_neg_one z8_unit_one
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have hC2_1 : InCH 1 (scaleHalf B11_Z2_int) :=
    scaleHalf_inC2_4 hU1 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
      ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      (rneg rone) rone z8ImagI z8ImagI
      z8_unit_neg_one z8_unit_one z8_unit_i z8_unit_i
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
      (matEq_of_forall (by decide)) (matEq_of_forall (by decide))
  have ⟨h2, h2s⟩ := scaleHalf_rel_sq_pauli_sym (A := B00_Z2_int) (B := B11_Z2_int)
    (zp := ⟨0, by decide⟩) (xp := ⟨3, by decide⟩) (α := z8NegImagI) z8_unit_neg_i
    (matEq_of_forall (by decide)) (Or.inr (matEq_of_forall (by decide)))
  exact blkDiag_in_C3 hC2_0 hC2_1 h2 h2s

/-- Master Positive Theorem for `V3q`: ALL 6 single-qubit Pauli generator conjugates
    `V3q X_q V3q†` and `V3q Z_q V3q†` belong to `C_3(3)` (`InCH 2`). -/
theorem v3q_generators_in_C3 :
    ∀ q : Fin 3, InCH 2 (matConj V3q (pauliX 3 q)) ∧ InCH 2 (matConj V3q (pauliZ 3 q)) := by
  intro ⟨q, hq⟩
  match q with
  | 0 => exact ⟨v3q_gen_X0, v3q_gen_Z0⟩
  | 1 => exact ⟨v3q_gen_X1, v3q_gen_Z1⟩
  | 2 => exact ⟨v3q_gen_X2, v3q_gen_Z2⟩
  | _ + 3 => omega

-- ============================================================================
-- SECTION 4: EXACT INFINITE-HIERARCHY ESCAPE VIA Y_0 (ORDER-6 BLOCK A)
-- ============================================================================

/-- Pauli `Y` on the MSB qubit (`q = 2` in bit indexing, i.e., qubit 0 in MSB-first notation):
    `Y0 = (-i) · Z_2 X_2`. -/
def Y0 : Mat DZ8 (2 ^ 3) := matSmul DZ8.negImagI (pauliMat 3 ⟨4, by decide⟩ ⟨4, by decide⟩)

theorem y0_isPauliProj : IsPauliProj Y0 :=
  ⟨⟨4, by decide⟩, ⟨4, by decide⟩, DZ8.negImagI, by unfold IsUnitScalar; decide, rfl⟩

/-- `2 · A`, `2 · A^2`, `2 · A^4` over `Z8` (purely in `Z[i]`), where `A ∈ C_2(2)` has order 6. -/
def A_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨-1, 0, 1, 0⟩ | 0, 3 => ⟨-1, 0, 1, 0⟩
  | 1, 0 => ⟨-1, 0, 1, 0⟩ | 1, 3 => ⟨1, 0, -1, 0⟩
  | 2, 1 => ⟨1, 0, 1, 0⟩ | 2, 2 => ⟨-1, 0, -1, 0⟩
  | 3, 1 => ⟨1, 0, 1, 0⟩ | 3, 2 => ⟨1, 0, 1, 0⟩
  | _, _ => rzero

def A2_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 0, -1, 0⟩ | 0, 1 => ⟨-1, 0, 0, 0⟩ | 0, 2 => ⟨-1, 0, 0, 0⟩ | 0, 3 => ⟨0, 0, -1, 0⟩
  | 1, 0 => ⟨0, 0, -1, 0⟩ | 1, 1 => ⟨1, 0, 0, 0⟩ | 1, 2 => ⟨1, 0, 0, 0⟩ | 1, 3 => ⟨0, 0, -1, 0⟩
  | 2, 0 => ⟨-1, 0, 0, 0⟩ | 2, 1 => ⟨0, 0, -1, 0⟩ | 2, 2 => ⟨0, 0, 1, 0⟩ | 2, 3 => ⟨1, 0, 0, 0⟩
  | 3, 0 => ⟨-1, 0, 0, 0⟩ | 3, 1 => ⟨0, 0, 1, 0⟩ | 3, 2 => ⟨0, 0, -1, 0⟩ | 3, 3 => ⟨1, 0, 0, 0⟩
  | _, _ => rzero

def A4_int : Mat Z8 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 0, 1, 0⟩ | 0, 1 => ⟨0, 0, 1, 0⟩ | 0, 2 => ⟨-1, 0, 0, 0⟩ | 0, 3 => ⟨-1, 0, 0, 0⟩
  | 1, 0 => ⟨-1, 0, 0, 0⟩ | 1, 1 => ⟨1, 0, 0, 0⟩ | 1, 2 => ⟨0, 0, 1, 0⟩ | 1, 3 => ⟨0, 0, -1, 0⟩
  | 2, 0 => ⟨-1, 0, 0, 0⟩ | 2, 1 => ⟨1, 0, 0, 0⟩ | 2, 2 => ⟨0, 0, -1, 0⟩ | 2, 3 => ⟨0, 0, 1, 0⟩
  | 3, 0 => ⟨0, 0, 1, 0⟩ | 3, 1 => ⟨0, 0, 1, 0⟩ | 3, 2 => ⟨1, 0, 0, 0⟩ | 3, 3 => ⟨1, 0, 0, 0⟩
  | _, _ => rzero

def blkA : Mat DZ8 (2 ^ 2) := scaleHalf A_int
def blkA2 : Mat DZ8 (2 ^ 2) := scaleHalf A2_int
def blkA4 : Mat DZ8 (2 ^ 2) := scaleHalf A4_int

def R0_3q : Mat DZ8 (2 ^ 3) := blkAntidiag blkA (matDag blkA)
def R1_3q : Mat DZ8 (2 ^ 3) := blkAntidiag blkA2 (matDag blkA2)
def R2_3q : Mat DZ8 (2 ^ 3) := blkAntidiag blkA4 (matDag blkA4)

theorem blkA_sq : matMul blkA blkA = blkA2 :=
  scaleHalf_mul_eq (matEq_of_forall (by decide))

theorem blkA2_sq : matMul blkA2 blkA2 = blkA4 :=
  scaleHalf_mul_eq (matEq_of_forall (by decide))

theorem blkA4_sq : matMul blkA4 blkA4 = blkA2 :=
  scaleHalf_mul_eq (matEq_of_forall (by decide))

/-- Exact order-6 identity: `A^6 = A^2 · A^4 = I_4`. -/
theorem blkA_pow6 : matMul blkA2 blkA4 = matId (2 ^ 2) := by
  have h : matMul A2_int A4_int = matSmul (z8OfInt 4) (matId (2 ^ 2)) :=
    matEq_of_forall (by decide)
  simp only [blkA2, blkA4, scaleHalf]
  rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, h, mapMat_smul, mapMat_id,
      matSmul_smul, half_sq_four, matSmul_one]

/-- Exact block-antidiagonal formula `V3q Y_0 V3q† = blkAntidiag A A†`. -/
theorem v3q_conj_Y0_eq_R0 : matConj V3q Y0 = R0_3q := by
  have hCR : matMul CRdag_int (pauliMat 3 ⟨4, by decide⟩ ⟨4, by decide⟩) =
      matMul (matSmul (rneg (rone : Z8)) (pauliMat 3 ⟨1, by decide⟩ ⟨5, by decide⟩)) CRdag_int :=
    matEq_of_forall (by decide)
  have hblk1 : matSmul (z8OfInt 2)
        (matMul D0_int (matSmul z8ImagI (pauliMat 2 ⟨1, by decide⟩ ⟨1, by decide⟩))) =
      matMul A_int W1_int := matEq_of_forall (by decide)
  have hblk2 : matSmul (z8OfInt 2)
        (matMul W1_int (matSmul z8ImagI (pauliMat 2 ⟨1, by decide⟩ ⟨1, by decide⟩))) =
      matMul (matDag A_int) D0_int := matEq_of_forall (by decide)
  rw [Y0, matConj_smul_right, v3q_eq_wblk_mul_crdag, matConj_comp, CRdag,
      scaleHalf_conj_eq_smul_pauli crdag_unitary hCR, matConj_smul_right, matSmul_smul]
  have hph : rmul DZ8.negImagI (z8ToDZ8.toFun (rneg (rone : Z8))) = z8ToDZ8.toFun z8ImagI := by
    decide
  rw [hph, ← matConj_smul_right, matConj_eq_iff_mul_eq wblk_unitary,
      pauliMat3_blkAntidiag (z := ⟨1, by decide⟩) (x := ⟨5, by decide⟩) (by decide)]
  have hsign1 : (signVal (4 ≤ (1 : Nat)) : DZ8) = rone := rfl
  rw [hsign1, matSmul_one, blkAntidiag_smul, Wblk, D0, W1, R0_3q, blkDiag_mul_blkAntidiag,
      blkAntidiag_mul_blkDiag, blkA, scaleHalf_dag]
  apply blkAntidiag_congr
  · have h1 := scaleHalf_mul_pauli_eq hblk1
    rw [mapMat_smul, mapMat_pauliMat] at h1
    exact h1
  · have h2 := scaleHalf_mul_pauli_eq hblk2
    rw [mapMat_smul, mapMat_pauliMat] at h2
    exact h2

theorem r0_conj_X2_eq_r1 : matConj R0_3q (pauliHiX 2) = R1_3q := by
  rw [R0_3q, R1_3q, blkAntidiag_herm_conj_hiX, blkA_sq]

theorem r1_conj_X2_eq_r2 : matConj R1_3q (pauliHiX 2) = R2_3q := by
  rw [R1_3q, R2_3q, blkAntidiag_herm_conj_hiX, blkA2_sq]

theorem r2_conj_X2_eq_r1 : matConj R2_3q (pauliHiX 2) = R1_3q := by
  rw [R2_3q, R1_3q, blkAntidiag_herm_conj_hiX, blkA4_sq]

theorem r1_not_pauli : ¬ IsPauliProj R1_3q :=
  not_isPauliProj_of_two_nonzero_row0 ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
    (by decide) (by decide)

theorem r2_not_pauli : ¬ IsPauliProj R2_3q :=
  not_isPauliProj_of_two_nonzero_row0 ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
    (by decide) (by decide)

/-- Master Escape Theorem for `R0 = V3q Y_0 V3q†`:
    `V3q Y_0 V3q† ∉ C_k(3)` for ALL `k ≥ 1` (escapes the entire infinite hierarchy `C_∞(3)`). -/
theorem v3q_Y0_not_in_C_inf :
    (∀ k : Nat, ¬ InCH k (matConj V3q Y0)) ∧ ¬ InCInf (matConj V3q Y0) := by
  have h := (not_in_C_inf_of_two_cycle y0_isPauliProj (isPauliProj_pauliX ⟨2, by decide⟩)
    v3q_conj_Y0_eq_R0.symm r0_conj_X2_eq_r1.symm r1_conj_X2_eq_r2.symm r2_conj_X2_eq_r1.symm
    r1_not_pauli r2_not_pauli).1
  rw [← v3q_conj_Y0_eq_R0] at h
  exact ⟨h, fun ⟨k, hk⟩ => h k hk⟩

/-- Master Refutation Theorem for `V3q` (sharp minimal 3-qubit counterexample):
    `V3q ∉ C_k(3)` for ALL `k ≥ 1` (`V3q ∉ C_∞(3)`). -/
theorem v3q_not_in_C_inf :
    (∀ k : Nat, ¬ InCH k V3q) ∧ ¬ InCInf V3q := by
  have h := (not_in_C_inf_of_two_cycle y0_isPauliProj (isPauliProj_pauliX ⟨2, by decide⟩)
    v3q_conj_Y0_eq_R0.symm r0_conj_X2_eq_r1.symm r1_conj_X2_eq_r2.symm r2_conj_X2_eq_r1.symm
    r1_not_pauli r2_not_pauli).2
  exact ⟨h, fun ⟨k, hk⟩ => h k hk⟩

/-- Combined Sharp 3-Qubit Refutation over ANY *-ring extension `S` of `DZ8 = Z[zeta_8][1/2]`
    (in particular over `ℂ` with arbitrary continuous `U(1)` Pauli phases!):
    - `mapMat f V3q` is unitary,
    - ALL 6 single-qubit Pauli generator conjugates lie in `C_3(3)` (hence `C_k(3)` for all `k ≥ 3`),
    - yet `mapMat f V3q ∉ C_∞(3)`! -/
theorem v3q_refutes_over_any_extension {S : Type v} [StarCommRing S]
    (f : StarRingHom DZ8 S) (hf : ∀ a b, f.toFun a = f.toFun b → a = b) :
    IsUnitary (mapMat f V3q) ∧
    (∀ q : Fin 3,
      InCH 2 (matConj (mapMat f V3q) (pauliX 3 q)) ∧
      InCH 2 (matConj (mapMat f V3q) (pauliZ 3 q))) ∧
    ¬ InCInf (mapMat f V3q) := by
  refine ⟨(isUnitary_mapMat_iff f hf V3q).mpr v3q_unitary, ?_, ?_⟩
  · intro q
    have ⟨hX, hZ⟩ := v3q_generators_in_C3 q
    constructor
    · rw [← mapMat_pauliX f q, ← mapMat_conj]
      exact (inCH_iff_of_starRingHom_injective f hf 2 _).mpr hX
    · rw [← mapMat_pauliZ f q, ← mapMat_conj]
      exact (inCH_iff_of_starRingHom_injective f hf 2 _).mpr hZ
  · intro hinf
    exact v3q_not_in_C_inf.2 ((inCInf_iff_of_starRingHom_injective f hf V3q).mp hinf)

end DeSilvaCounterexample3Q

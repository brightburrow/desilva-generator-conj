/-
  Counterexample4Q.lean
  Standalone Lean 4 (v4.33.1) formal proof of the 3-gate all-real orthogonal O(16)
  4-qubit counterexample V_{4q} = ctrl_3(H_1) · CCX_{3,1->0} · ctrl_2(H_0) to De Silva's
  Generator-Conjugation Conjecture (arXiv:2011.00127 Conj. 1 / arXiv:2605.26983 Conj. 21).
  Author: BrightBurrow Labs
  Zero Mathlib. Zero sorry. Zero axiom. Zero native_decide. Zero compiler warnings.

  Certifies for the purely real 16×16 orthogonal matrix V4q ∈ O(16) ∩ M_16((1/2) Z[sqrt(2)]):
  1. `v4q_int_orthogonal` : `(2·V4q)^T (2·V4q) = 4 · I_16` over `ZSqrt2 = Z[sqrt(2)]`.
  2. `v4q_orthogonal` / `v4q_unitary` : `V4q^T V4q = I_16 ∧ V4q V4q^T = I_16` over
     `DZSqrt2 = Z[sqrt(2)][1/2]`.
  3. `v4q_generators_in_C3` : ALL 8 single-qubit Pauli generator conjugates
     `V4q X_q V4q^T, V4q Z_q V4q^T` (q ∈ Fin 4) belong to `C_3(4)` (`InCH 2`).
  4. `v4q_X2X3_not_in_C_inf` : exact order-6 block `C = H_0 H_1 CZ = B · A` (`C^6 = I_4`,
     `C^2` of exact order 3) yields the exact 2-cycle `W1 ↔ W2` under `Ad(·)(X_3)` starting
     from `W0 = V4q (X_2 X_3) V4q^T`, with `W1, W2 ∉ C_1(4)`, proving
     `V4q (X_2 X_3) V4q^T ∉ C_k(4)` for ALL `k ≥ 1`.
  5. `v4q_not_in_C_inf` : `V4q ∉ C_k(4)` for ALL `k ≥ 1` (escapes `C_∞(4)`).
  6. `v4q_refutes_over_any_extension` : For ANY `StarCommRing S` and ANY injective
     `f : StarRingHom DZSqrt2 S` (in particular `DZSqrt2 ↪ ℝ ↪ ℂ` with full continuous U(1)
     phases), all 8 generator conjugates of `mapMat f V4q` lie in `C_3(4)` over `S`, while
     `mapMat f V4q ∉ C_∞(4)` over `S`.
-/

import CoreClifford

namespace DeSilvaCounterexample4Q

open DeSilvaClifford

-- ============================================================================
-- SECTION 1: PURELY REAL TRANSPOSE & CLEARED-DENOMINATOR Z[sqrt(2)] HELPERS
-- ============================================================================

/-- Matrix transpose `A^T` (equals `matDag A` over real rings `ZSqrt2` and `DZSqrt2`). -/
def matTrans {R : Type u} {N : Nat} (A : Mat R N) : Mat R N := fun i j => A j i

theorem matDag_eq_matTrans_zSqrt2 {N : Nat} (A : Mat ZSqrt2 N) : matDag A = matTrans A := by
  apply matExt; intro i j; rfl

theorem matDag_eq_matTrans_dzSqrt2 {N : Nat} (A : Mat DZSqrt2 N) : matDag A = matTrans A := by
  apply matExt; intro i j; rfl

private def z2OfInt (n : Int) : ZSqrt2 := ⟨n, 0⟩

/-- Lift a `Mat ZSqrt2 N` scaled by `1/2` into `Mat DZSqrt2 N`. -/
def scaleHalf2 {N : Nat} (M : Mat ZSqrt2 N) : Mat DZSqrt2 N :=
  matSmul DZSqrt2.half (mapMat zSqrt2ToDZ M)

private theorem half2_star : rstar DZSqrt2.half = DZSqrt2.half := by decide
private theorem half2_sq_four :
    rmul (rmul DZSqrt2.half DZSqrt2.half) (zSqrt2ToDZ.toFun (z2OfInt 4)) = rone := by decide
private theorem half2_sq_two :
    rmul (rmul DZSqrt2.half DZSqrt2.half) (zSqrt2ToDZ.toFun (z2OfInt 2)) = DZSqrt2.half := by decide
private theorem half2_two : rmul DZSqrt2.half (zSqrt2ToDZ.toFun (z2OfInt 2)) = rone := by decide
private theorem z2_unit_one : IsUnitScalar (zSqrt2ToDZ.toFun (rone : ZSqrt2)) := by
  unfold IsUnitScalar; decide
private theorem z2_unit_neg_one : IsUnitScalar (zSqrt2ToDZ.toFun (rneg (rone : ZSqrt2))) := by
  unfold IsUnitScalar; decide

private theorem matEq2_of_forall {N : Nat} {A B : Mat ZSqrt2 N}
    (h : ∀ i j : Fin N, A i j = B i j) : A = B := matExt h

private theorem scaleHalf2_dag {N : Nat} (M : Mat ZSqrt2 N) :
    matDag (scaleHalf2 M) = scaleHalf2 (matDag M) := by
  simp only [scaleHalf2, matDag_smul, half2_star, mapMat_dag]

private theorem scaleHalf2_unitary {N : Nat} {M : Mat ZSqrt2 N}
    (hL : matMul (matDag M) M = matSmul (z2OfInt 4) (matId N))
    (hR : matMul M (matDag M) = matSmul (z2OfInt 4) (matId N)) :
    IsUnitary (scaleHalf2 M) := by
  constructor
  · rw [scaleHalf2_dag]
    simp only [scaleHalf2]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hL,
        mapMat_smul, mapMat_id, matSmul_smul, half2_sq_four, matSmul_one]
  · rw [scaleHalf2_dag]
    simp only [scaleHalf2]
    rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, hR,
        mapMat_smul, mapMat_id, matSmul_smul, half2_sq_four, matSmul_one]

private theorem scaleHalf2_mul_eq {N : Nat} {A B C : Mat ZSqrt2 N}
    (h : matMul A B = matSmul (z2OfInt 2) C) :
    matMul (scaleHalf2 A) (scaleHalf2 B) = scaleHalf2 C := by
  simp only [scaleHalf2]
  rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, h, mapMat_smul,
      matSmul_smul, half2_sq_two]

private theorem scaleHalf2_mul_eq_pauli {n : Nat} {A B : Mat ZSqrt2 (2 ^ n)}
    {z x : Fin (2 ^ n)}
    (h : matMul A B = matSmul (z2OfInt 4) (pauliMat n z x)) :
    matMul (scaleHalf2 A) (scaleHalf2 B) = pauliMat n z x := by
  simp only [scaleHalf2]
  rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, h, mapMat_smul, mapMat_pauliMat,
      matSmul_smul, half2_sq_four, matSmul_one]

private theorem scaleHalf2_conj_eq_smul_pauli {n : Nat} {M : Mat ZSqrt2 (2 ^ n)}
    (hU : IsUnitary (scaleHalf2 M)) {z1 x1 z2 x2 : Fin (2 ^ n)} {α : ZSqrt2}
    (h : matMul M (pauliMat n z1 x1) = matMul (matSmul α (pauliMat n z2 x2)) M) :
    matConj (scaleHalf2 M) (pauliMat n z1 x1) =
      matSmul (zSqrt2ToDZ.toFun α) (pauliMat n z2 x2) := by
  rw [matConj_eq_iff_mul_eq hU]
  simp only [scaleHalf2]
  rw [← mapMat_pauliMat zSqrt2ToDZ z1 x1, ← mapMat_pauliMat zSqrt2ToDZ z2 x2]
  rw [matSmul_mul, matMul_smul, matSmul_mul, ← mapMat_mul, h, mapMat_mul, mapMat_smul,
      matSmul_mul]

/-- Fast 2-qubit Clifford certificate for a `Mat ZSqrt2 (2 ^ 2)` scaled by `1/2`. -/
private theorem scaleHalf2_inC2_4 {M : Mat ZSqrt2 (2 ^ 2)}
    (hU : IsUnitary (scaleHalf2 M))
    (zx0 xx0 zx1 xx1 zz0 xz0 zz1 xz1 : Fin (2 ^ 2))
    (αx0 αx1 αz0 αz1 : ZSqrt2)
    (hαx0 : IsUnitScalar (zSqrt2ToDZ.toFun αx0))
    (hαx1 : IsUnitScalar (zSqrt2ToDZ.toFun αx1))
    (hαz0 : IsUnitScalar (zSqrt2ToDZ.toFun αz0))
    (hαz1 : IsUnitScalar (zSqrt2ToDZ.toFun αz1))
    (hx0 : matMul M (pauliX 2 ⟨0, by decide⟩) = matMul (matSmul αx0 (pauliMat 2 zx0 xx0)) M)
    (hx1 : matMul M (pauliX 2 ⟨1, by decide⟩) = matMul (matSmul αx1 (pauliMat 2 zx1 xx1)) M)
    (hz0 : matMul M (pauliZ 2 ⟨0, by decide⟩) = matMul (matSmul αz0 (pauliMat 2 zz0 xz0)) M)
    (hz1 : matMul M (pauliZ 2 ⟨1, by decide⟩) = matMul (matSmul αz1 (pauliMat 2 zz1 xz1)) M) :
    InCH 1 (scaleHalf2 M) := by
  apply inC2_of_generators hU
  · intro ⟨q, hq⟩
    match q with
    | 0 => exact ⟨zx0, xx0, zSqrt2ToDZ.toFun αx0, hαx0, scaleHalf2_conj_eq_smul_pauli hU hx0⟩
    | 1 => exact ⟨zx1, xx1, zSqrt2ToDZ.toFun αx1, hαx1, scaleHalf2_conj_eq_smul_pauli hU hx1⟩
    | _ + 2 => omega
  · intro ⟨q, hq⟩
    match q with
    | 0 => exact ⟨zz0, xz0, zSqrt2ToDZ.toFun αz0, hαz0, scaleHalf2_conj_eq_smul_pauli hU hz0⟩
    | 1 => exact ⟨zz1, xz1, zSqrt2ToDZ.toFun αz1, hαz1, scaleHalf2_conj_eq_smul_pauli hU hz1⟩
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

private theorem blkAntidiag_mul_blkAntidiag {R : Type u} [StarCommRing R] {n : Nat}
    (A B C D : Mat R (2 ^ n)) :
    matMul (blkAntidiag A B) (blkAntidiag C D) = blkDiag (matMul A D) (matMul B C) := by
  rw [← blkDiag_mul_hiX A B, blkAntidiag_eq_hiX_mul_blkDiag C D, matMul_assoc,
      ← matMul_assoc (pauliHiX n) (pauliHiX n), pauliHiX, pauliX_sq, matId_mul, blkDiag_mul]

private theorem blkAntidiag_dag {R : Type u} [StarCommRing R] {n : Nat}
    (A B : Mat R (2 ^ n)) :
    matDag (blkAntidiag A B) = blkAntidiag (matDag B) (matDag A) := by
  rw [blkAntidiag_eq_hiX_mul_blkDiag A B, matDag_mul, blkDiag_dag, pauliHiX, pauliX_dag,
      ← pauliHiX, blkDiag_mul_hiX]

private theorem blkAntidiag_congr {R : Type u} [StarCommRing R] {n : Nat}
    {A A' B B' : Mat R (2 ^ n)} (hA : A = A') (hB : B = B') :
    blkAntidiag A B = blkAntidiag A' B' := by rw [hA, hB]

private theorem blkAntidiag_herm_conj_hiX {R : Type u} [StarCommRing R] {n : Nat}
    (U : Mat R (2 ^ n)) :
    matConj (blkAntidiag U (matDag U)) (pauliHiX n) =
      blkAntidiag (matMul U U) (matDag (matMul U U)) := by
  have hdag : matDag (blkAntidiag U (matDag U)) = blkAntidiag U (matDag U) := by
    rw [blkAntidiag_dag, matDag_dag]
  rw [matConj, hdag]
  conv => lhs; arg 1; arg 1; rw [← blkDiag_mul_hiX U (matDag U)]
  rw [matMul_assoc (blkDiag U (matDag U)) (pauliHiX n) (pauliHiX n),
      pauliHiX, pauliX_sq, matMul_id, blkDiag_mul_blkAntidiag, matDag_mul]

-- ============================================================================
-- SECTION 2: EXACT 4-QUBIT ALL-REAL O(16) COUNTEREXAMPLE V4q OVER Z[sqrt(2)]
-- ============================================================================

/-- `2 · I_4` over `ZSqrt2 = Z[sqrt(2)]`. -/
def I4_int : Mat ZSqrt2 (2 ^ 2) := matSmul (z2OfInt 2) (matId (2 ^ 2))

/-- `2 · A` where `A = H_0` (2-qubit Hadamard on bit 0). -/
def A_int : Mat ZSqrt2 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 1⟩ | 0, 1 => ⟨0, 1⟩
  | 1, 0 => ⟨0, 1⟩ | 1, 1 => ⟨0, -1⟩
  | 2, 2 => ⟨0, 1⟩ | 2, 3 => ⟨0, 1⟩
  | 3, 2 => ⟨0, 1⟩ | 3, 3 => ⟨0, -1⟩
  | _, _ => rzero

/-- `2 · B` where `B = H_1 · CX_{1→0}`. -/
def B_int : Mat ZSqrt2 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨0, 1⟩ | 0, 3 => ⟨0, 1⟩
  | 1, 1 => ⟨0, 1⟩ | 1, 2 => ⟨0, 1⟩
  | 2, 0 => ⟨0, 1⟩ | 2, 3 => ⟨0, -1⟩
  | 3, 1 => ⟨0, 1⟩ | 3, 2 => ⟨0, -1⟩
  | _, _ => rzero

/-- `2 · C` where `C = H_0 · H_1 · CZ = B · A` (exact order-6 real orthogonal Clifford). -/
def C_int : Mat ZSqrt2 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, 2 => ⟨1, 0⟩ | 0, 3 => ⟨-1, 0⟩
  | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨-1, 0⟩ | 1, 2 => ⟨1, 0⟩ | 1, 3 => ⟨1, 0⟩
  | 2, 0 => ⟨1, 0⟩ | 2, 1 => ⟨1, 0⟩ | 2, 2 => ⟨-1, 0⟩ | 2, 3 => ⟨1, 0⟩
  | 3, 0 => ⟨1, 0⟩ | 3, 1 => ⟨-1, 0⟩ | 3, 2 => ⟨-1, 0⟩ | 3, 3 => ⟨-1, 0⟩
  | _, _ => rzero

/-- `2 · E` where `E = B · A · B^T = C · B^T`. -/
def E_int : Mat ZSqrt2 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 1 => ⟨0, 1⟩ | 0, 2 => ⟨0, 1⟩
  | 1, 0 => ⟨0, 1⟩ | 1, 3 => ⟨0, -1⟩
  | 2, 0 => ⟨0, 1⟩ | 2, 3 => ⟨0, 1⟩
  | 3, 1 => ⟨0, -1⟩ | 3, 2 => ⟨0, 1⟩
  | _, _ => rzero

/-- `2 · (A · E)` (order-4 Clifford with `(A · E)^2 = X_1`). -/
def AE_int : Mat ZSqrt2 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, 2 => ⟨1, 0⟩ | 0, 3 => ⟨-1, 0⟩
  | 1, 0 => ⟨-1, 0⟩ | 1, 1 => ⟨1, 0⟩ | 1, 2 => ⟨1, 0⟩ | 1, 3 => ⟨1, 0⟩
  | 2, 0 => ⟨1, 0⟩ | 2, 1 => ⟨-1, 0⟩ | 2, 2 => ⟨1, 0⟩ | 2, 3 => ⟨1, 0⟩
  | 3, 0 => ⟨1, 0⟩ | 3, 1 => ⟨1, 0⟩ | 3, 2 => ⟨-1, 0⟩ | 3, 3 => ⟨1, 0⟩
  | _, _ => rzero

/-- `2 · (B^2)^T` (order-4 Clifford with `((B^2)^T)^2 = X_0`). -/
def B2T_int : Mat ZSqrt2 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, 2 => ⟨1, 0⟩ | 0, 3 => ⟨-1, 0⟩
  | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨1, 0⟩ | 1, 2 => ⟨-1, 0⟩ | 1, 3 => ⟨1, 0⟩
  | 2, 0 => ⟨-1, 0⟩ | 2, 1 => ⟨1, 0⟩ | 2, 2 => ⟨1, 0⟩ | 2, 3 => ⟨1, 0⟩
  | 3, 0 => ⟨1, 0⟩ | 3, 1 => ⟨-1, 0⟩ | 3, 2 => ⟨1, 0⟩ | 3, 3 => ⟨1, 0⟩
  | _, _ => rzero

/-- `2 · C^2` and `2 · C^4 = 2 · (C^2)^T` (exact order-3 orthogonal Cliffords!). -/
def C2_int : Mat ZSqrt2 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, 2 => ⟨1, 0⟩ | 0, 3 => ⟨1, 0⟩
  | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨1, 0⟩ | 1, 2 => ⟨-1, 0⟩ | 1, 3 => ⟨-1, 0⟩
  | 2, 0 => ⟨1, 0⟩ | 2, 1 => ⟨-1, 0⟩ | 2, 2 => ⟨1, 0⟩ | 2, 3 => ⟨-1, 0⟩
  | 3, 0 => ⟨-1, 0⟩ | 3, 1 => ⟨1, 0⟩ | 3, 2 => ⟨1, 0⟩ | 3, 3 => ⟨-1, 0⟩
  | _, _ => rzero

def C4_int : Mat ZSqrt2 (2 ^ 2) := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨1, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, 2 => ⟨1, 0⟩ | 0, 3 => ⟨-1, 0⟩
  | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨1, 0⟩ | 1, 2 => ⟨-1, 0⟩ | 1, 3 => ⟨1, 0⟩
  | 2, 0 => ⟨1, 0⟩ | 2, 1 => ⟨-1, 0⟩ | 2, 2 => ⟨1, 0⟩ | 2, 3 => ⟨1, 0⟩
  | 3, 0 => ⟨1, 0⟩ | 3, 1 => ⟨-1, 0⟩ | 3, 2 => ⟨-1, 0⟩ | 3, 3 => ⟨-1, 0⟩
  | _, _ => rzero

def blkA : Mat DZSqrt2 (2 ^ 2) := scaleHalf2 A_int
def blkB : Mat DZSqrt2 (2 ^ 2) := scaleHalf2 B_int
def blkC : Mat DZSqrt2 (2 ^ 2) := scaleHalf2 C_int
def blkE : Mat DZSqrt2 (2 ^ 2) := scaleHalf2 E_int
def blkAE : Mat DZSqrt2 (2 ^ 2) := scaleHalf2 AE_int
def blkB2T : Mat DZSqrt2 (2 ^ 2) := scaleHalf2 B2T_int
def blkC2 : Mat DZSqrt2 (2 ^ 2) := scaleHalf2 C2_int
def blkC4 : Mat DZSqrt2 (2 ^ 2) := scaleHalf2 C4_int

/-- Exact cleared-denominator 16×16 matrix `2 · V4q` over `ZSqrt2 = Z[sqrt(2)]`. -/
def V4q_int : Mat ZSqrt2 (2 ^ 4) := blkDiag4 I4_int A_int B_int C_int

/-- Exact 16×16 all-real orthogonal 4-qubit counterexample `V4q = diag(I_4, A, B, C) ∈ O(16)`. -/
def V4q : Mat DZSqrt2 (2 ^ 4) := blkDiag4 (matId (2 ^ 2)) blkA blkB blkC

private theorem i4_int_u : matMul (matDag I4_int) I4_int = matSmul (z2OfInt 4) (matId (2 ^ 2)) :=
  matEq2_of_forall (by decide)
private theorem a_int_uL : matMul (matDag A_int) A_int = matSmul (z2OfInt 4) (matId (2 ^ 2)) :=
  matEq2_of_forall (by decide)
private theorem a_int_uR : matMul A_int (matDag A_int) = matSmul (z2OfInt 4) (matId (2 ^ 2)) :=
  matEq2_of_forall (by decide)
private theorem b_int_uL : matMul (matDag B_int) B_int = matSmul (z2OfInt 4) (matId (2 ^ 2)) :=
  matEq2_of_forall (by decide)
private theorem b_int_uR : matMul B_int (matDag B_int) = matSmul (z2OfInt 4) (matId (2 ^ 2)) :=
  matEq2_of_forall (by decide)
private theorem c_int_uL : matMul (matDag C_int) C_int = matSmul (z2OfInt 4) (matId (2 ^ 2)) :=
  matEq2_of_forall (by decide)
private theorem c_int_uR : matMul C_int (matDag C_int) = matSmul (z2OfInt 4) (matId (2 ^ 2)) :=
  matEq2_of_forall (by decide)

theorem blkA_unitary : IsUnitary blkA := scaleHalf2_unitary a_int_uL a_int_uR
theorem blkB_unitary : IsUnitary blkB := scaleHalf2_unitary b_int_uL b_int_uR
theorem blkC_unitary : IsUnitary blkC := scaleHalf2_unitary c_int_uL c_int_uR

/-- Exact 3-gate factorization identity `B · A = C` (`H_1 CX_{1→0} · H_0 = H_0 H_1 CZ`). -/
theorem blkB_mul_blkA_eq_blkC : matMul blkB blkA = blkC :=
  scaleHalf2_mul_eq (matEq2_of_forall (by decide))

/-- Exact cleared-denominator orthogonality over `ZSqrt2 = Z[sqrt(2)]`:
    `(2·V4q)^T · (2·V4q) = 4 · I_16` and `(2·V4q) · (2·V4q)^T = 4 · I_16`. -/
theorem v4q_int_orthogonal :
    matMul (matTrans V4q_int) V4q_int = matSmul (z2OfInt 4) (matId (2 ^ 4)) ∧
    matMul V4q_int (matTrans V4q_int) = matSmul (z2OfInt 4) (matId (2 ^ 4)) := by
  rw [← matDag_eq_matTrans_zSqrt2]
  have hi4R : matMul I4_int (matDag I4_int) = matSmul (z2OfInt 4) (matId (2 ^ 2)) :=
    matEq2_of_forall (by decide)
  constructor
  · simp only [V4q_int, blkDiag4, blkDiag_dag, blkDiag_mul, i4_int_u, a_int_uL, b_int_uL, c_int_uL]
    rw [← blkDiag_smul, ← blkDiag_smul, blkDiag_id, blkDiag_id]
  · simp only [V4q_int, blkDiag4, blkDiag_dag, blkDiag_mul, hi4R, a_int_uR, b_int_uR, c_int_uR]
    rw [← blkDiag_smul, ← blkDiag_smul, blkDiag_id, blkDiag_id]

/-- Exact unitarity of `V4q` over `DZSqrt2`. -/
theorem v4q_unitary : IsUnitary V4q :=
  blkDiag_unitary (blkDiag_unitary isUnitary_id blkA_unitary)
    (blkDiag_unitary blkB_unitary blkC_unitary)

/-- Exact all-real orthogonality of `V4q`: `V4q^T · V4q = I_16` and `V4q · V4q^T = I_16`. -/
theorem v4q_orthogonal :
    matMul (matTrans V4q) V4q = matId (2 ^ 4) ∧
    matMul V4q (matTrans V4q) = matId (2 ^ 4) := by
  rw [← matDag_eq_matTrans_dzSqrt2]
  exact v4q_unitary

theorem v4q_eq_scaleHalf2_int : V4q = scaleHalf2 V4q_int := by
  have hmap_blk : ∀ {n : Nat} (P Q : Mat ZSqrt2 (2 ^ n)),
      mapMat zSqrt2ToDZ (blkDiag P Q) = blkDiag (mapMat zSqrt2ToDZ P) (mapMat zSqrt2ToDZ Q) := by
    intro n P Q; apply matExt; intro i j
    simp only [mapMat, blkDiag]
    split
    · split <;> rfl
    · exact zSqrt2ToDZ.map_zero
  simp only [V4q, V4q_int, blkDiag4, scaleHalf2, hmap_blk, blkDiag_smul, blkA, blkB, blkC]
  congr 1
  congr 1
  rw [I4_int, mapMat_smul, mapMat_id, matSmul_smul, half2_two, matSmul_one]

-- ============================================================================
-- SECTION 3: ALL 8 SINGLE-QUBIT GENERATOR CONJUGATES LIE IN C_3(4)
-- ============================================================================

private theorem blkA_inC2 : InCH 1 blkA :=
  scaleHalf2_inC2_4 blkA_unitary
    ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩
    rone rone rone rone z2_unit_one z2_unit_one z2_unit_one z2_unit_one
    (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))
    (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))

private theorem blkB_inC2 : InCH 1 blkB :=
  scaleHalf2_inC2_4 blkB_unitary
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
    ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
    rone rone rone rone z2_unit_one z2_unit_one z2_unit_one z2_unit_one
    (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))
    (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))

private theorem blkC_inC2 : InCH 1 blkC :=
  scaleHalf2_inC2_4 blkC_unitary
    ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
    rone rone rone rone z2_unit_one z2_unit_one z2_unit_one z2_unit_one
    (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))
    (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))

private theorem blkAE_unitary : IsUnitary blkAE :=
  scaleHalf2_unitary (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))

private theorem blkB2T_unitary : IsUnitary blkB2T :=
  scaleHalf2_unitary (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))

private theorem blkAE_inC2 : InCH 1 blkAE :=
  scaleHalf2_inC2_4 blkAE_unitary
    ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
    ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩
    rone rone rone rone z2_unit_one z2_unit_one z2_unit_one z2_unit_one
    (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))
    (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))

private theorem blkB2T_inC2 : InCH 1 blkB2T :=
  scaleHalf2_inC2_4 blkB2T_unitary
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩
    ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩
    rone rone rone rone z2_unit_one z2_unit_one z2_unit_one z2_unit_one
    (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))
    (matEq2_of_forall (by decide)) (matEq2_of_forall (by decide))

-- Exact 4×4 block relations for X_2 and X_3 conjugates
private theorem blkA_dag : matDag blkA = blkA := by
  rw [blkA, scaleHalf2_dag]
  congr 1; exact matEq2_of_forall (by decide)

private theorem blkC_mul_blkBdag : matMul blkC (matDag blkB) = blkE := by
  rw [blkB, scaleHalf2_dag]
  exact scaleHalf2_mul_eq (matEq2_of_forall (by decide))

private theorem blkB_mul_blkCdag : matMul blkB (matDag blkC) = blkE := by
  rw [blkC, scaleHalf2_dag]
  exact scaleHalf2_mul_eq (matEq2_of_forall (by decide))

private theorem blkA_mul_blkAE : matMul blkA blkAE = blkE :=
  scaleHalf2_mul_eq (matEq2_of_forall (by decide))

private theorem blkC_mul_blkAdag : matMul blkC (matDag blkA) = blkB := by
  rw [blkA, scaleHalf2_dag]
  exact scaleHalf2_mul_eq (matEq2_of_forall (by decide))

private theorem blkA_mul_blkCdag : matMul blkA (matDag blkC) = matDag blkB := by
  rw [blkC, blkB, scaleHalf2_dag, scaleHalf2_dag]
  exact scaleHalf2_mul_eq (matEq2_of_forall (by decide))

private theorem blkB_mul_blkB2T : matMul blkB blkB2T = matDag blkB := by
  rw [blkB, scaleHalf2_dag]
  exact scaleHalf2_mul_eq (matEq2_of_forall (by decide))

private theorem blkAE_sq : matMul blkAE blkAE = pauliX 2 ⟨1, by decide⟩ :=
  scaleHalf2_mul_eq_pauli (matEq2_of_forall (by decide))

private theorem blkB2T_sq : matMul blkB2T blkB2T = pauliX 2 ⟨0, by decide⟩ :=
  scaleHalf2_mul_eq_pauli (matEq2_of_forall (by decide))

-- Target generators (q = 0, 1): multiplexed Hermitian Paulis -> C_3(4) via mux2_hermPauli_in_C3!
private theorem v4q_target_X_in_C3 (q : Fin 2) :
    InCH 2 (matConj V4q (pauliX 4 ⟨q.val, by omega⟩)) := by
  rw [pauliX_succ_lt ⟨q.val, by omega⟩, pauliX_succ_lt q]
  simp only [V4q, blkDiag4, blkDiag_conj_kronId]
  have hid : matConj (matId (2 ^ 2) : Mat DZSqrt2 (2 ^ 2)) (pauliX 2 q) = pauliX 2 q := by
    rw [matConj, matDag_id, matId_mul, matMul_id]
  rw [hid]
  have hP := isPauliProj_pauliX (R := DZSqrt2) q
  exact mux2_hermPauli_in_C3 hP (blkA_inC2.2 _ hP) (blkB_inC2.2 _ hP) (blkC_inC2.2 _ hP)
    (pauliX_dag q)
    (by rw [matConj_dag_eq, pauliX_dag])
    (by rw [matConj_dag_eq, pauliX_dag])
    (by rw [matConj_dag_eq, pauliX_dag])

private theorem v4q_target_Z_in_C3 (q : Fin 2) :
    InCH 2 (matConj V4q (pauliZ 4 ⟨q.val, by omega⟩)) := by
  rw [pauliZ_succ_lt ⟨q.val, by omega⟩, pauliZ_succ_lt q]
  simp only [V4q, blkDiag4, blkDiag_conj_kronId]
  have hid : matConj (matId (2 ^ 2) : Mat DZSqrt2 (2 ^ 2)) (pauliZ 2 q) = pauliZ 2 q := by
    rw [matConj, matDag_id, matId_mul, matMul_id]
  rw [hid]
  have hP := isPauliProj_pauliZ (R := DZSqrt2) q
  exact mux2_hermPauli_in_C3 hP (blkA_inC2.2 _ hP) (blkB_inC2.2 _ hP) (blkC_inC2.2 _ hP)
    (pauliZ_dag q)
    (by rw [matConj_dag_eq, pauliZ_dag])
    (by rw [matConj_dag_eq, pauliZ_dag])
    (by rw [matConj_dag_eq, pauliZ_dag])

-- Control Z generators (q = 2, 3): invariant under V4q -> C_1(4) ⊆ C_3(4)!
private theorem v4q_gen_Z2 : InCH 2 (matConj V4q (pauliZ 4 ⟨2, by decide⟩)) := by
  rw [pauliZ_succ_lt ⟨2, by decide⟩]
  change InCH 2 (matConj (blkDiag (blkDiag (matId (2 ^ 2)) blkA) (blkDiag blkB blkC))
                         (kronId (pauliHiZ 2)))
  rw [blkDiag_conj_kronId, blkDiag_conj_hiZ isUnitary_id blkA_unitary,
      blkDiag_conj_hiZ blkB_unitary blkC_unitary]
  exact inCH_mono 1 (c1_sub_c2 (kronId_isPauliProj (isPauliProj_pauliZ _)))

private theorem v4q_gen_Z3 : InCH 2 (matConj V4q (pauliZ 4 ⟨3, by decide⟩)) := by
  change InCH 2 (matConj (blkDiag (blkDiag (matId (2 ^ 2)) blkA) (blkDiag blkB blkC)) (pauliHiZ 3))
  rw [blkDiag_conj_hiZ (blkDiag_unitary isUnitary_id blkA_unitary)
                       (blkDiag_unitary blkB_unitary blkC_unitary)]
  exact inCH_mono 1 (c1_sub_c2 (isPauliProj_pauliZ _))

-- Control X_2 generator: `(X_2 ⊗ A) · ctrl_3(I_2 ⊗ (A · E)) ∈ C_3(4)`!
private theorem v4q_gen_X2 : InCH 2 (matConj V4q (pauliX 4 ⟨2, by decide⟩)) := by
  rw [pauliX_succ_lt ⟨2, by decide⟩]
  change InCH 2 (matConj (blkDiag (blkDiag (matId (2 ^ 2)) blkA) (blkDiag blkB blkC))
                         (kronId (pauliHiX 2)))
  rw [blkDiag_conj_kronId, blkDiag_conj_hiX, blkDiag_conj_hiX,
      matDag_id, matMul_id, matId_mul, blkA_dag, blkC_mul_blkBdag, blkB_mul_blkCdag]
  have hfac : blkDiag (matMul (pauliHiX 2) (blkDiag blkA blkA))
                      (matMul (pauliHiX 2) (blkDiag blkE blkE)) =
      matMul (matMul (kronId (pauliHiX 2)) (kronId (kronId blkA)))
             (ctrlHi (kronId blkAE)) := by
    rw [matMul_assoc]
    simp only [kronId, ctrlHi, blkDiag_mul, matMul_id, blkA_mul_blkAE]
  rw [hfac]
  apply clifford_mul_left 1
    (inC2_mul (c1_sub_c2 (kronId_isPauliProj (isPauliProj_pauliX _)))
              (kronId_inC2 (kronId_inC2 blkA_inC2)))
  have hsq : matMul (kronId blkAE) (kronId blkAE) = kronId (pauliX 2 ⟨1, by decide⟩) := by
    rw [kronId, blkDiag_mul, blkAE_sq]; rfl
  apply ctrlHi_in_C3 (kronId_inC2 blkAE_inC2)
  · rw [hsq]; exact kronId_isPauliProj (isPauliProj_pauliX _)
  · left
    rw [hsq, kronId, blkDiag_dag, pauliX_dag]

-- Control X_3 generator: `(X_3 ⊗ B) · ctrl_3(I_2 ⊗ (B^2)^T) ∈ C_3(4)`!
private theorem v4q_gen_X3 : InCH 2 (matConj V4q (pauliX 4 ⟨3, by decide⟩)) := by
  change InCH 2 (matConj (blkDiag (blkDiag (matId (2 ^ 2)) blkA) (blkDiag blkB blkC)) (pauliHiX 3))
  rw [blkDiag_conj_hiX, blkDiag_dag, blkDiag_dag, blkDiag_mul, blkDiag_mul,
      matDag_id, matMul_id, matId_mul, blkC_mul_blkAdag, blkA_mul_blkCdag]
  have hfac : matMul (pauliHiX 3) (blkDiag (blkDiag blkB blkB) (blkDiag (matDag blkB) (matDag blkB))) =
      matMul (matMul (pauliHiX 3) (kronId (kronId blkB)))
             (ctrlHi (kronId blkB2T)) := by
    rw [matMul_assoc]
    apply congrArg (matMul (pauliHiX 3))
    simp only [kronId, ctrlHi, blkDiag_mul, matMul_id, blkB_mul_blkB2T]
  rw [hfac]
  apply clifford_mul_left 1
    (inC2_mul (c1_sub_c2 (isPauliProj_pauliX _)) (kronId_inC2 (kronId_inC2 blkB_inC2)))
  have hsq : matMul (kronId blkB2T) (kronId blkB2T) = kronId (pauliX 2 ⟨0, by decide⟩) := by
    rw [kronId, blkDiag_mul, blkB2T_sq]; rfl
  apply ctrlHi_in_C3 (kronId_inC2 blkB2T_inC2)
  · rw [hsq]; exact kronId_isPauliProj (isPauliProj_pauliX _)
  · left
    rw [hsq, kronId, blkDiag_dag, pauliX_dag]

/-- Master Positive Theorem for `V4q`: ALL 8 single-qubit Pauli generator conjugates
    `V4q X_q V4q^T` and `V4q Z_q V4q^T` belong to `C_3(4)` (`InCH 2`). -/
theorem v4q_generators_in_C3 :
    ∀ q : Fin 4, InCH 2 (matConj V4q (pauliX 4 q)) ∧ InCH 2 (matConj V4q (pauliZ 4 q)) := by
  intro ⟨q, hq⟩
  match q with
  | 0 => exact ⟨v4q_target_X_in_C3 ⟨0, by decide⟩, v4q_target_Z_in_C3 ⟨0, by decide⟩⟩
  | 1 => exact ⟨v4q_target_X_in_C3 ⟨1, by decide⟩, v4q_target_Z_in_C3 ⟨1, by decide⟩⟩
  | 2 => exact ⟨v4q_gen_X2, v4q_gen_Z2⟩
  | 3 => exact ⟨v4q_gen_X3, v4q_gen_Z3⟩
  | _ + 4 => omega

-- ============================================================================
-- SECTION 4: EXACT INFINITE-HIERARCHY ESCAPE VIA X_2 X_3 (ORDER-6 BLOCK C)
-- ============================================================================

/-- Weight-2 witness Pauli `X_2 X_3 = pauliMat 4 0 12`. -/
def X2X3 : Mat DZSqrt2 (2 ^ 4) := pauliMat 4 ⟨0, by decide⟩ ⟨12, by decide⟩

theorem x2x3_isPauliProj : IsPauliProj X2X3 := isPauliProj_pauliMat _ _

private theorem x2x3_eq_blkAntidiag :
    X2X3 = blkAntidiag (pauliHiX 2) (pauliHiX 2) := by
  rw [blkAntidiag_eq_hiX_mul_blkDiag, ← kronId]
  have hx2 : kronId (pauliHiX 2 : Mat DZSqrt2 (2 ^ 3)) = pauliX 4 ⟨2, by decide⟩ :=
    (pauliX_succ_lt (R := DZSqrt2) ⟨2, by decide⟩).symm
  rw [hx2]
  simp only [X2X3, pauliHiX, pauliX, pauliMat_mul, bitDot_zero_left, signVal_false, matSmul_one]
  congr 1 <;> decide

/-- Exact order-6 identities for `blkC = H_0 H_1 CZ`: `C^2 = blkC2`, `C^4 = blkC4 = (C^2)^T`,
    `C^6 = C^2 · C^4 = I_4`, and `(C^4)^2 = C^2`. -/
theorem blkC_sq : matMul blkC blkC = blkC2 :=
  scaleHalf2_mul_eq (matEq2_of_forall (by decide))

theorem blkC2_sq : matMul blkC2 blkC2 = blkC4 :=
  scaleHalf2_mul_eq (matEq2_of_forall (by decide))

theorem blkC4_sq : matMul blkC4 blkC4 = blkC2 :=
  scaleHalf2_mul_eq (matEq2_of_forall (by decide))

theorem blkC2_dag : matDag blkC2 = blkC4 := by
  rw [blkC2, blkC4, scaleHalf2_dag]
  congr 1; exact matEq2_of_forall (by decide)

theorem blkC_pow6 : matMul blkC2 blkC4 = matId (2 ^ 2) := by
  have h : matMul C2_int C4_int = matSmul (z2OfInt 4) (matId (2 ^ 2)) :=
    matEq2_of_forall (by decide)
  simp only [blkC2, blkC4, scaleHalf2]
  rw [matSmul_mul, matMul_smul, matSmul_smul, ← mapMat_mul, h, mapMat_smul, mapMat_id,
      matSmul_smul, half2_sq_four, matSmul_one]

def W0_4q : Mat DZSqrt2 (2 ^ 4) :=
  blkAntidiag (blkAntidiag (matDag blkC) (matDag blkC))
              (matDag (blkAntidiag (matDag blkC) (matDag blkC)))

def W1_4q : Mat DZSqrt2 (2 ^ 4) := blkAntidiag (kronId blkC4) (matDag (kronId blkC4))
def W2_4q : Mat DZSqrt2 (2 ^ 4) := blkAntidiag (kronId blkC2) (matDag (kronId blkC2))

/-- Exact block formula `V4q (X_2 X_3) V4q^T = W0_4q`. -/
theorem v4q_conj_X2X3_eq_W0 : matConj V4q X2X3 = W0_4q := by
  rw [x2x3_eq_blkAntidiag, V4q, blkDiag4, W0_4q, blkAntidiag_dag, matDag_dag]
  rw [matConj, blkDiag_dag, blkDiag_mul_blkAntidiag, blkAntidiag_mul_blkDiag]
  apply blkAntidiag_congr
  · rw [blkDiag_dag, blkDiag_mul_hiX, blkAntidiag_mul_blkDiag, matId_mul]
    have hAB : matMul blkA (matDag blkB) = matDag blkC := by
      rw [← blkB_mul_blkA_eq_blkC, matDag_mul, blkA_dag]
    rw [hAB]
  · rw [blkDiag_dag, blkDiag_mul_hiX, blkAntidiag_mul_blkDiag, matDag_id, matMul_id,
        blkA_dag, blkB_mul_blkA_eq_blkC]

theorem w0_conj_X3_eq_w1 : matConj W0_4q (pauliHiX 3) = W1_4q := by
  rw [W0_4q, W1_4q, blkAntidiag_herm_conj_hiX, blkAntidiag_mul_blkAntidiag]
  have hcd2 : matMul (matDag blkC) (matDag blkC) = blkC4 := by
    rw [← matDag_mul, blkC_sq, blkC2_dag]
  rw [hcd2]; rfl

theorem w1_conj_X3_eq_w2 : matConj W1_4q (pauliHiX 3) = W2_4q := by
  rw [W1_4q, W2_4q, blkAntidiag_herm_conj_hiX]
  have h : matMul (kronId blkC4) (kronId blkC4) = kronId blkC2 := by
    rw [kronId, blkDiag_mul, blkC4_sq]; rfl
  rw [h]

theorem w2_conj_X3_eq_w1 : matConj W2_4q (pauliHiX 3) = W1_4q := by
  rw [W2_4q, W1_4q, blkAntidiag_herm_conj_hiX]
  have h : matMul (kronId blkC2) (kronId blkC2) = kronId blkC4 := by
    rw [kronId, blkDiag_mul, blkC2_sq]; rfl
  rw [h]

theorem w1_not_pauli : ¬ IsPauliProj W1_4q :=
  not_isPauliProj_of_two_nonzero_row0 ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
    (by decide) (by decide)

theorem w2_not_pauli : ¬ IsPauliProj W2_4q :=
  not_isPauliProj_of_two_nonzero_row0 ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
    (by decide) (by decide)

/-- Master Escape Theorem for `V4q (X_2 X_3) V4q^T`:
    `V4q (X_2 X_3) V4q^T ∉ C_k(4)` for ALL `k ≥ 1` (escapes `C_∞(4)`). -/
theorem v4q_X2X3_not_in_C_inf :
    (∀ k : Nat, ¬ InCH k (matConj V4q X2X3)) ∧ ¬ InCInf (matConj V4q X2X3) := by
  have h := (not_in_C_inf_of_two_cycle x2x3_isPauliProj (isPauliProj_pauliX ⟨3, by decide⟩)
    v4q_conj_X2X3_eq_W0.symm w0_conj_X3_eq_w1.symm w1_conj_X3_eq_w2.symm w2_conj_X3_eq_w1.symm
    w1_not_pauli w2_not_pauli).1
  rw [← v4q_conj_X2X3_eq_W0] at h
  exact ⟨h, fun ⟨k, hk⟩ => h k hk⟩

/-- Master Refutation Theorem for `V4q` (3-gate all-real O(16) counterexample):
    `V4q ∉ C_k(4)` for ALL `k ≥ 1` (`V4q ∉ C_∞(4)`). -/
theorem v4q_not_in_C_inf :
    (∀ k : Nat, ¬ InCH k V4q) ∧ ¬ InCInf V4q := by
  have h := (not_in_C_inf_of_two_cycle x2x3_isPauliProj (isPauliProj_pauliX ⟨3, by decide⟩)
    v4q_conj_X2X3_eq_W0.symm w0_conj_X3_eq_w1.symm w1_conj_X3_eq_w2.symm w2_conj_X3_eq_w1.symm
    w1_not_pauli w2_not_pauli).2
  exact ⟨h, fun ⟨k, hk⟩ => h k hk⟩

/-- Combined All-Real 4-Qubit O(16) Refutation over ANY *-ring extension `S` of
    `DZSqrt2 = Z[sqrt(2)][1/2]` (in particular over `ℝ` or `ℂ` with continuous `U(1)` phases!):
    - `mapMat f V4q` is unitary (and orthogonal),
    - ALL 8 single-qubit Pauli generator conjugates lie in `C_3(4)` (hence `C_k(4)` for all `k ≥ 3`),
    - yet `mapMat f V4q ∉ C_∞(4)`! -/
theorem v4q_refutes_over_any_extension {S : Type v} [StarCommRing S]
    (f : StarRingHom DZSqrt2 S) (hf : ∀ a b, f.toFun a = f.toFun b → a = b) :
    IsUnitary (mapMat f V4q) ∧
    (∀ q : Fin 4,
      InCH 2 (matConj (mapMat f V4q) (pauliX 4 q)) ∧
      InCH 2 (matConj (mapMat f V4q) (pauliZ 4 q))) ∧
    ¬ InCInf (mapMat f V4q) := by
  refine ⟨(isUnitary_mapMat_iff f hf V4q).mpr v4q_unitary, ?_, ?_⟩
  · intro q
    have ⟨hX, hZ⟩ := v4q_generators_in_C3 q
    constructor
    · rw [← mapMat_pauliX f q, ← mapMat_conj]
      exact (inCH_iff_of_starRingHom_injective f hf 2 _).mpr hX
    · rw [← mapMat_pauliZ f q, ← mapMat_conj]
      exact (inCH_iff_of_starRingHom_injective f hf 2 _).mpr hZ
  · intro hinf
    exact v4q_not_in_C_inf.2 ((inCInf_iff_of_starRingHom_injective f hf V4q).mp hinf)

end DeSilvaCounterexample4Q

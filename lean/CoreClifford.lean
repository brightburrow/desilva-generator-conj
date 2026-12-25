/-
  CoreClifford.lean
  Standalone Lean 4 (v4.33.1) core library for exact Clifford hierarchy formalization.
  Author: BrightBurrow Labs
  Zero Mathlib. Zero sorry. Zero axiom. Zero native_decide. Zero compiler warnings.

  Formalizes:
  1. `StarCommRing` and `StarRingHom` (abstract commutative *-rings with 2-cancellation).
  2. Exact dyadic rationals `Dyadic` = Z[1/2], quadratic rings `ZSqrt2` = Z[sqrt(2)] and
     `DZSqrt2` = Z[sqrt(2)][1/2], and 8th cyclotomic rings `Z8` = Z[zeta_8] and
     `DZ8` = Z[zeta_8][1/2], all with DecidableEq and exact StarCommRing instances.
  3. Exact matrix algebra `Mat R N := Fin N → Fin N → R` with unitarity, adjoint, and
     conjugation.
  4. Exact n-qubit Pauli group `pauliMat`, projective Pauli group `IsPauliProj`,
     recursive Clifford hierarchy `InCH` / `InLevel` / `InCInf` matching
     de Silva (arXiv:2011.00127) and Bao et al. (arXiv:2605.26983).
  5. Group closure of C_1 and C_2 (`inC2_dag` via finite pigeonhole), Clifford invariance,
     generator-sufficiency theorems (`inC2_of_generators`, `inC3_of_generators`),
     commutation characterization (`isPauliProj_iff_comm_gens`), and exact invariance
     under ANY injective *-ring embedding (`inCH_iff_of_starRingHom_injective`, extending
     all counterexamples unconditionally to full U(2^n) over C with continuous U(1) phases).
  6. General infinite-hierarchy escape theorems (`not_in_C_inf_of_orbit`,
     `not_in_C_inf_of_conj`, `not_in_C_inf_of_two_cycle`).
  7. Block-matrix structural theorems (`ctrlHi_in_C3`, `blkDiag_in_C3`,
     `blkAntidiag_in_C3`, `mux2_hermPauli_in_C3`).
-/

namespace DeSilvaClifford

-- ============================================================================
-- SECTION 1: ABSTRACT *-COMMUTATIVE RINGS AND HOMOMORPHISMS
-- ============================================================================

/-- Commutative ring with involution (`rstar`), `1 ≠ 0`, and 2-cancellation (`a + a = 0 → a = 0`). -/
class StarCommRing (R : Type u) where
  rzero : R
  rone : R
  radd : R → R → R
  rneg : R → R
  rmul : R → R → R
  rstar : R → R
  add_assoc : ∀ a b c : R, radd (radd a b) c = radd a (radd b c)
  add_comm : ∀ a b : R, radd a b = radd b a
  zero_add : ∀ a : R, radd rzero a = a
  add_left_neg : ∀ a : R, radd (rneg a) a = rzero
  mul_assoc : ∀ a b c : R, rmul (rmul a b) c = rmul a (rmul b c)
  mul_comm : ∀ a b : R, rmul a b = rmul b a
  one_mul : ∀ a : R, rmul rone a = a
  left_distrib : ∀ a b c : R, rmul a (radd b c) = radd (rmul a b) (rmul a c)
  star_zero : rstar rzero = rzero
  star_one : rstar rone = rone
  star_add : ∀ a b : R, rstar (radd a b) = radd (rstar a) (rstar b)
  star_neg : ∀ a : R, rstar (rneg a) = rneg (rstar a)
  star_mul : ∀ a b : R, rstar (rmul a b) = rmul (rstar a) (rstar b)
  star_star : ∀ a : R, rstar (rstar a) = a
  two_cancel : ∀ a : R, radd a a = rzero → a = rzero
  one_ne_zero : rone ≠ rzero

export StarCommRing (rzero rone radd rneg rmul rstar)

section RingLemmas
variable {R : Type u} [StarCommRing R]

def rsub (a b : R) : R := radd a (rneg b)

theorem radd_zero (a : R) : radd a rzero = a := by
  rw [StarCommRing.add_comm, StarCommRing.zero_add]

theorem radd_right_neg (a : R) : radd a (rneg a) = rzero := by
  rw [StarCommRing.add_comm, StarCommRing.add_left_neg]

theorem rmul_one (a : R) : rmul a rone = a := by
  rw [StarCommRing.mul_comm, StarCommRing.one_mul]

theorem right_distrib (a b c : R) : rmul (radd a b) c = radd (rmul a c) (rmul b c) := by
  rw [StarCommRing.mul_comm, StarCommRing.left_distrib,
      StarCommRing.mul_comm c a, StarCommRing.mul_comm c b]

theorem radd_left_cancel {a b c : R} (h : radd a b = radd a c) : b = c := by
  have h1 : radd (rneg a) (radd a b) = radd (rneg a) (radd a c) := congrArg (radd (rneg a)) h
  rw [← StarCommRing.add_assoc, ← StarCommRing.add_assoc, StarCommRing.add_left_neg,
      StarCommRing.zero_add, StarCommRing.zero_add] at h1
  exact h1

theorem radd_right_cancel {a b c : R} (h : radd b a = radd c a) : b = c := by
  rw [StarCommRing.add_comm b a, StarCommRing.add_comm c a] at h
  exact radd_left_cancel h

theorem rneg_eq_of_add_eq_zero {a b : R} (h : radd a b = rzero) : b = rneg a := by
  apply radd_left_cancel (a := a)
  rw [h, radd_right_neg]

theorem rneg_zero : rneg (rzero : R) = rzero :=
  (rneg_eq_of_add_eq_zero (StarCommRing.zero_add rzero)).symm

theorem rneg_neg (a : R) : rneg (rneg a) = a :=
  (rneg_eq_of_add_eq_zero (StarCommRing.add_left_neg a)).symm

theorem rneg_add (a b : R) : rneg (radd a b) = radd (rneg a) (rneg b) := by
  symm
  apply rneg_eq_of_add_eq_zero
  rw [StarCommRing.add_assoc, ← StarCommRing.add_assoc b (rneg a), StarCommRing.add_comm b (rneg a),
      StarCommRing.add_assoc (rneg a), radd_right_neg, radd_zero, radd_right_neg]

theorem rmul_zero (a : R) : rmul a rzero = rzero := by
  apply radd_left_cancel (a := rmul a rzero)
  rw [← StarCommRing.left_distrib, StarCommRing.zero_add, radd_zero]

theorem rzero_mul (a : R) : rmul rzero a = rzero := by
  rw [StarCommRing.mul_comm, rmul_zero]

theorem rmul_neg (a b : R) : rmul a (rneg b) = rneg (rmul a b) := by
  apply rneg_eq_of_add_eq_zero
  rw [← StarCommRing.left_distrib, radd_right_neg, rmul_zero]

theorem rneg_mul (a b : R) : rmul (rneg a) b = rneg (rmul a b) := by
  rw [StarCommRing.mul_comm, rmul_neg, StarCommRing.mul_comm]

theorem rneg_mul_neg (a b : R) : rmul (rneg a) (rneg b) = rmul a b := by
  rw [rneg_mul, rmul_neg, rneg_neg]

theorem rneg_one_mul (a : R) : rmul (rneg rone) a = rneg a := by
  rw [rneg_mul, StarCommRing.one_mul]

theorem rmul_neg_one (a : R) : rmul a (rneg rone) = rneg a := by
  rw [rmul_neg, rmul_one]

theorem eq_zero_of_eq_neg {a : R} (h : a = rneg a) : a = rzero := by
  apply StarCommRing.two_cancel
  conv => lhs; rhs; rw [h]
  exact radd_right_neg a

theorem one_ne_neg_one : (rone : R) ≠ rneg rone := by
  intro h
  exact StarCommRing.one_ne_zero (eq_zero_of_eq_neg h)

/-- Sign scalar in `R`: `false ↦ 1`, `true ↦ -1`. -/
def signVal (b : Bool) : R := if b then rneg rone else rone

theorem signVal_false : (signVal false : R) = rone := rfl
theorem signVal_true : (signVal true : R) = rneg rone := rfl

theorem signVal_mul (a b : Bool) :
    rmul (signVal a : R) (signVal b) = signVal (xor a b) := by
  cases a <;> cases b <;>
    simp only [signVal, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
  · exact StarCommRing.one_mul rone
  · exact StarCommRing.one_mul (rneg rone)
  · exact rmul_one (rneg rone)
  · rw [rneg_mul_neg, StarCommRing.one_mul]

theorem signVal_sq (a : Bool) : rmul (signVal a : R) (signVal a) = rone := by
  rw [signVal_mul, Bool.xor_self]
  rfl

theorem signVal_star (a : Bool) : rstar (signVal a : R) = signVal a := by
  cases a <;> simp only [signVal, Bool.false_eq_true, ↓reduceIte]
  · exact StarCommRing.star_one
  · rw [StarCommRing.star_neg, StarCommRing.star_one]

theorem signVal_injective {a b : Bool} (h : (signVal a : R) = signVal b) : a = b := by
  cases a <;> cases b
  · rfl
  · exfalso; exact one_ne_neg_one h
  · exfalso; exact one_ne_neg_one h.symm
  · rfl

theorem signVal_mul_cancel {a : Bool} {x : R} :
    rmul (signVal a) (rmul (signVal a) x) = x := by
  rw [← StarCommRing.mul_assoc, signVal_sq, StarCommRing.one_mul]

end RingLemmas

/-- Unital *-ring homomorphism between two `StarCommRing`s. -/
structure StarRingHom (R : Type u) (S : Type v) [StarCommRing R] [StarCommRing S] where
  toFun : R → S
  map_zero : toFun rzero = rzero
  map_one : toFun rone = rone
  map_add : ∀ a b, toFun (radd a b) = radd (toFun a) (toFun b)
  map_neg : ∀ a, toFun (rneg a) = rneg (toFun a)
  map_mul : ∀ a b, toFun (rmul a b) = rmul (toFun a) (toFun b)
  map_star : ∀ a, toFun (rstar a) = rstar (toFun a)

theorem StarRingHom.map_signVal {R : Type u} {S : Type v} [StarCommRing R] [StarCommRing S]
    (f : StarRingHom R S) (b : Bool) : f.toFun (signVal b) = signVal b := by
  cases b <;> simp only [signVal, Bool.false_eq_true, ↓reduceIte]
  · exact f.map_one
  · rw [f.map_neg, f.map_one]

-- ============================================================================
-- SECTION 2: EXACT RINGS (Int, Dyadic = Z[1/2], QuadSqrt2, Cyc8)
-- ============================================================================

instance : StarCommRing Int where
  rzero := 0
  rone := 1
  radd := (· + ·)
  rneg := (- ·)
  rmul := (· * ·)
  rstar := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  star_zero := rfl
  star_one := rfl
  star_add _ _ := rfl
  star_neg _ := rfl
  star_mul _ _ := rfl
  star_star _ := rfl
  two_cancel _ h := by omega
  one_ne_zero := by decide

/-- Exact normalized dyadic rational `num / 2^exp` in Z[1/2].
    Invariant `reduced : exp = 0 ∨ num % 2 ≠ 0` ensures canonical uniqueness and DecidableEq. -/
structure Dyadic where
  num : Int
  exp : Nat
  reduced : exp = 0 ∨ num % 2 ≠ 0
  deriving DecidableEq, Repr

namespace Dyadic

theorem pow2_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

theorem pow2_ne_zero (k : Nat) : (2 : Int) ^ k ≠ 0 := by
  have h := pow2_pos k
  omega

/-- Canonical constructor normalizing `n / 2^k` by dividing out factors of 2. -/
def mkNorm (n : Int) : Nat → Dyadic
  | 0 => ⟨n, 0, Or.inl rfl⟩
  | k + 1 =>
    if h : n % 2 = 0 then
      mkNorm (n / 2) k
    else
      ⟨n, k + 1, Or.inr h⟩

theorem mkNorm_spec (n : Int) (k : Nat) :
    (mkNorm n k).num * (2 : Int) ^ k = n * (2 : Int) ^ (mkNorm n k).exp := by
  induction k generalizing n with
  | zero =>
    simp [mkNorm]
  | succ k ih =>
    simp only [mkNorm]
    split
    · rename_i h
      have hspec := ih (n / 2)
      have hdiv : (n / 2) * 2 = n := by omega
      rw [Int.pow_succ, ← Int.mul_assoc, hspec, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ _) 2,
          ← Int.mul_assoc, hdiv]
    · rfl

theorem eq_of_cross (x y : Dyadic)
    (h : x.num * (2 : Int) ^ y.exp = y.num * (2 : Int) ^ x.exp) : x = y := by
  have hexp : x.exp = y.exp := by
    rcases Nat.lt_trichotomy x.exp y.exp with hlt | heq | hgt
    · exfalso
      rcases y.reduced with hy0 | hyodd
      · omega
      · obtain ⟨d, hd⟩ : ∃ d, y.exp = x.exp + (d + 1) := ⟨y.exp - x.exp - 1, by omega⟩
        rw [hd, Int.pow_add, Int.pow_succ] at h
        have hmul : x.num * (2 : Int) ^ d * 2 * (2 : Int) ^ x.exp = y.num * (2 : Int) ^ x.exp := by
          grind
        have hcancel := Int.eq_of_mul_eq_mul_right (pow2_ne_zero x.exp) hmul
        omega
    · exact heq
    · exfalso
      rcases x.reduced with hx0 | hxodd
      · omega
      · obtain ⟨d, hd⟩ : ∃ d, x.exp = y.exp + (d + 1) := ⟨x.exp - y.exp - 1, by omega⟩
        rw [hd, Int.pow_add, Int.pow_succ] at h
        have hmul : x.num * (2 : Int) ^ y.exp = y.num * (2 : Int) ^ d * 2 * (2 : Int) ^ y.exp := by
          grind
        have hcancel := Int.eq_of_mul_eq_mul_right (pow2_ne_zero y.exp) hmul
        omega
  cases x with
  | mk nx ex rx =>
    cases y with
    | mk ny ey ry =>
      simp only at hexp h
      subst hexp
      have hnum : nx = ny := Int.eq_of_mul_eq_mul_right (pow2_ne_zero ex) h
      subst hnum
      rfl

def ofInt (n : Int) : Dyadic := ⟨n, 0, Or.inl rfl⟩
def zero : Dyadic := ofInt 0
def one : Dyadic := ofInt 1
def half : Dyadic := mkNorm 1 1

def neg (x : Dyadic) : Dyadic :=
  ⟨-x.num, x.exp, match x.reduced with
    | Or.inl h => Or.inl h
    | Or.inr h => Or.inr (by omega)⟩

def add (x y : Dyadic) : Dyadic :=
  if x.exp ≤ y.exp then
    mkNorm (x.num * (2 : Int) ^ (y.exp - x.exp) + y.num) y.exp
  else
    mkNorm (x.num + y.num * (2 : Int) ^ (x.exp - y.exp)) x.exp

def mul (x y : Dyadic) : Dyadic :=
  mkNorm (x.num * y.num) (x.exp + y.exp)

theorem add_cross (x y : Dyadic) :
    (add x y).num * (2 : Int) ^ (x.exp + y.exp) =
      (x.num * (2 : Int) ^ y.exp + y.num * (2 : Int) ^ x.exp) * (2 : Int) ^ (add x y).exp := by
  unfold add
  split
  · rename_i hle
    have hsp := mkNorm_spec (x.num * (2 : Int) ^ (y.exp - x.exp) + y.num) y.exp
    have hpow : (2 : Int) ^ (x.exp + y.exp) = (2 : Int) ^ y.exp * (2 : Int) ^ x.exp := by
      rw [Int.pow_add, Int.mul_comm]
    have hpow2 : (2 : Int) ^ (y.exp - x.exp) * (2 : Int) ^ x.exp = (2 : Int) ^ y.exp := by
      rw [← Int.pow_add, Nat.sub_add_cancel hle]
    grind
  · rename_i hgt
    have hle : y.exp ≤ x.exp := by omega
    have hsp := mkNorm_spec (x.num + y.num * (2 : Int) ^ (x.exp - y.exp)) x.exp
    have hpow : (2 : Int) ^ (x.exp + y.exp) = (2 : Int) ^ x.exp * (2 : Int) ^ y.exp :=
      Int.pow_add 2 x.exp y.exp
    have hpow2 : (2 : Int) ^ (x.exp - y.exp) * (2 : Int) ^ y.exp = (2 : Int) ^ x.exp := by
      rw [← Int.pow_add, Nat.sub_add_cancel hle]
    grind

theorem mul_cross (x y : Dyadic) :
    (mul x y).num * (2 : Int) ^ (x.exp + y.exp) =
      (x.num * y.num) * (2 : Int) ^ (mul x y).exp :=
  mkNorm_spec (x.num * y.num) (x.exp + y.exp)

theorem add_comm (x y : Dyadic) : add x y = add y x := by
  apply eq_of_cross
  have h1 := add_cross x y
  have h2 := add_cross y x
  have hpow : (2 : Int) ^ (x.exp + y.exp) = (2 : Int) ^ (y.exp + x.exp) := by
    rw [Nat.add_comm]
  apply Int.eq_of_mul_eq_mul_right (pow2_ne_zero (x.exp + y.exp))
  grind

theorem zero_add (x : Dyadic) : add zero x = x := by
  apply eq_of_cross
  have h1 := add_cross zero x
  simp only [zero, ofInt, Nat.zero_add, Int.zero_mul, Int.zero_add, Int.pow_zero, Int.mul_one] at h1
  exact h1

theorem add_left_neg (x : Dyadic) : add (neg x) x = zero := by
  apply eq_of_cross
  have h1 := add_cross (neg x) x
  have hnum : (-x.num) * (2 : Int) ^ x.exp + x.num * (2 : Int) ^ x.exp = 0 := by
    rw [Int.neg_mul, Int.add_left_neg]
  simp only [neg] at h1
  rw [hnum, Int.zero_mul] at h1
  have h0 : (add (neg x) x).num = 0 := by
    have h2 : (add (neg x) x).num * (2 : Int) ^ (x.exp + x.exp) = 0 * (2 : Int) ^ (x.exp + x.exp) := by
      rw [Int.zero_mul]; exact h1
    exact Int.eq_of_mul_eq_mul_right (pow2_ne_zero _) h2
  simp [zero, ofInt, h0]

theorem add_assoc (x y z : Dyadic) : add (add x y) z = add x (add y z) := by
  apply eq_of_cross
  let xy := add x y
  let yz := add y z
  let lhs := add xy z
  let rhs := add x yz
  have hxy := add_cross x y
  have hyz := add_cross y z
  have hl := add_cross xy z
  have hr := add_cross x yz
  have hL : lhs.num * (2 : Int) ^ (x.exp + y.exp + z.exp) =
      (x.num * (2 : Int) ^ (y.exp + z.exp) + y.num * (2 : Int) ^ (x.exp + z.exp) +
       z.num * (2 : Int) ^ (x.exp + y.exp)) * (2 : Int) ^ lhs.exp := by
    apply Int.eq_of_mul_eq_mul_right (pow2_ne_zero xy.exp)
    calc lhs.num * (2 : Int) ^ (x.exp + y.exp + z.exp) * (2 : Int) ^ xy.exp
        = (lhs.num * (2 : Int) ^ (xy.exp + z.exp)) * (2 : Int) ^ (x.exp + y.exp) := by
            simp only [Int.pow_add]; ac_rfl
      _ = (xy.num * (2 : Int) ^ z.exp + z.num * (2 : Int) ^ xy.exp) *
            (2 : Int) ^ lhs.exp * (2 : Int) ^ (x.exp + y.exp) := by rw [hl]
      _ = ((xy.num * (2 : Int) ^ (x.exp + y.exp)) * (2 : Int) ^ z.exp +
            z.num * (2 : Int) ^ (x.exp + y.exp) * (2 : Int) ^ xy.exp) * (2 : Int) ^ lhs.exp := by
            rw [Int.mul_assoc _ ((2 : Int) ^ lhs.exp), Int.mul_comm ((2 : Int) ^ lhs.exp),
                ← Int.mul_assoc, Int.add_mul]
            congr 1; congr 1 <;> ac_rfl
      _ = ((x.num * (2 : Int) ^ y.exp + y.num * (2 : Int) ^ x.exp) * (2 : Int) ^ xy.exp *
            (2 : Int) ^ z.exp + z.num * (2 : Int) ^ (x.exp + y.exp) * (2 : Int) ^ xy.exp) *
            (2 : Int) ^ lhs.exp := by rw [hxy]
      _ = (x.num * (2 : Int) ^ (y.exp + z.exp) + y.num * (2 : Int) ^ (x.exp + z.exp) +
            z.num * (2 : Int) ^ (x.exp + y.exp)) * (2 : Int) ^ lhs.exp * (2 : Int) ^ xy.exp := by
            simp only [Int.pow_add, Int.add_mul]; ac_rfl
  have hR : rhs.num * (2 : Int) ^ (x.exp + y.exp + z.exp) =
      (x.num * (2 : Int) ^ (y.exp + z.exp) + y.num * (2 : Int) ^ (x.exp + z.exp) +
       z.num * (2 : Int) ^ (x.exp + y.exp)) * (2 : Int) ^ rhs.exp := by
    apply Int.eq_of_mul_eq_mul_right (pow2_ne_zero yz.exp)
    calc rhs.num * (2 : Int) ^ (x.exp + y.exp + z.exp) * (2 : Int) ^ yz.exp
        = (rhs.num * (2 : Int) ^ (x.exp + yz.exp)) * (2 : Int) ^ (y.exp + z.exp) := by
            simp only [Int.pow_add]; ac_rfl
      _ = (x.num * (2 : Int) ^ yz.exp + yz.num * (2 : Int) ^ x.exp) *
            (2 : Int) ^ rhs.exp * (2 : Int) ^ (y.exp + z.exp) := by rw [hr]
      _ = (x.num * (2 : Int) ^ (y.exp + z.exp) * (2 : Int) ^ yz.exp +
            (yz.num * (2 : Int) ^ (y.exp + z.exp)) * (2 : Int) ^ x.exp) * (2 : Int) ^ rhs.exp := by
            rw [Int.mul_assoc _ ((2 : Int) ^ rhs.exp), Int.mul_comm ((2 : Int) ^ rhs.exp),
                ← Int.mul_assoc, Int.add_mul]
            congr 1; congr 1 <;> ac_rfl
      _ = (x.num * (2 : Int) ^ (y.exp + z.exp) * (2 : Int) ^ yz.exp +
            (y.num * (2 : Int) ^ z.exp + z.num * (2 : Int) ^ y.exp) * (2 : Int) ^ yz.exp *
            (2 : Int) ^ x.exp) * (2 : Int) ^ rhs.exp := by rw [hyz]
      _ = (x.num * (2 : Int) ^ (y.exp + z.exp) + y.num * (2 : Int) ^ (x.exp + z.exp) +
            z.num * (2 : Int) ^ (x.exp + y.exp)) * (2 : Int) ^ rhs.exp * (2 : Int) ^ yz.exp := by
            simp only [Int.pow_add, Int.add_mul]; ac_rfl
  apply Int.eq_of_mul_eq_mul_right (pow2_ne_zero (x.exp + y.exp + z.exp))
  calc lhs.num * (2 : Int) ^ rhs.exp * (2 : Int) ^ (x.exp + y.exp + z.exp)
      = (lhs.num * (2 : Int) ^ (x.exp + y.exp + z.exp)) * (2 : Int) ^ rhs.exp := by ac_rfl
    _ = (x.num * (2 : Int) ^ (y.exp + z.exp) + y.num * (2 : Int) ^ (x.exp + z.exp) +
          z.num * (2 : Int) ^ (x.exp + y.exp)) * (2 : Int) ^ lhs.exp * (2 : Int) ^ rhs.exp := by rw [hL]
    _ = (x.num * (2 : Int) ^ (y.exp + z.exp) + y.num * (2 : Int) ^ (x.exp + z.exp) +
          z.num * (2 : Int) ^ (x.exp + y.exp)) * (2 : Int) ^ rhs.exp * (2 : Int) ^ lhs.exp := by ac_rfl
    _ = (rhs.num * (2 : Int) ^ (x.exp + y.exp + z.exp)) * (2 : Int) ^ lhs.exp := by rw [← hR]
    _ = rhs.num * (2 : Int) ^ lhs.exp * (2 : Int) ^ (x.exp + y.exp + z.exp) := by ac_rfl

theorem mul_comm (x y : Dyadic) : mul x y = mul y x := by
  apply eq_of_cross
  have h1 := mul_cross x y
  have h2 := mul_cross y x
  have hpow : (2 : Int) ^ (x.exp + y.exp) = (2 : Int) ^ (y.exp + x.exp) := by
    rw [Nat.add_comm]
  apply Int.eq_of_mul_eq_mul_right (pow2_ne_zero (x.exp + y.exp))
  grind

theorem one_mul (x : Dyadic) : mul one x = x := by
  apply eq_of_cross
  have h1 := mul_cross one x
  simp only [one, ofInt, Nat.zero_add, Int.one_mul] at h1
  exact h1

theorem mul_assoc (x y z : Dyadic) : mul (mul x y) z = mul x (mul y z) := by
  apply eq_of_cross
  let xy := mul x y
  let yz := mul y z
  let lhs := mul xy z
  let rhs := mul x yz
  have hxy := mul_cross x y
  have hyz := mul_cross y z
  have hl := mul_cross xy z
  have hr := mul_cross x yz
  apply Int.eq_of_mul_eq_mul_right (pow2_ne_zero (x.exp + y.exp + z.exp + xy.exp + yz.exp))
  simp only [Int.pow_add] at hxy hyz hl hr ⊢
  grind

theorem left_distrib (x y z : Dyadic) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply eq_of_cross
  let yz := add y z
  let xy := mul x y
  let xz := mul x z
  let lhs := mul x yz
  let rhs := add xy xz
  have hyz := add_cross y z
  have hxy := mul_cross x y
  have hxz := mul_cross x z
  have hl := mul_cross x yz
  have hr := add_cross xy xz
  apply Int.eq_of_mul_eq_mul_right
    (pow2_ne_zero (x.exp + x.exp + y.exp + z.exp + yz.exp + xy.exp + xz.exp))
  simp only [Int.pow_add] at hyz hxy hxz hl hr ⊢
  grind

theorem two_cancel (x : Dyadic) (h : add x x = zero) : x = zero := by
  have hc := add_cross x x
  rw [h] at hc
  simp only [zero, ofInt, Int.zero_mul, Int.pow_zero, Int.mul_one] at hc
  have h2 : (x.num + x.num) * (2 : Int) ^ x.exp = 0 := by
    rw [Int.add_mul]; exact hc.symm
  have h3 : x.num + x.num = 0 := by
    have h4 : (x.num + x.num) * (2 : Int) ^ x.exp = 0 * (2 : Int) ^ x.exp := by
      rw [Int.zero_mul]; exact h2
    exact Int.eq_of_mul_eq_mul_right (pow2_ne_zero _) h4
  have hx0 : x.num = 0 := by omega
  apply eq_of_cross
  simp [zero, ofInt, hx0]

end Dyadic

instance : StarCommRing Dyadic where
  rzero := Dyadic.zero
  rone := Dyadic.one
  radd := Dyadic.add
  rneg := Dyadic.neg
  rmul := Dyadic.mul
  rstar := id
  add_assoc := Dyadic.add_assoc
  add_comm := Dyadic.add_comm
  zero_add := Dyadic.zero_add
  add_left_neg := Dyadic.add_left_neg
  mul_assoc := Dyadic.mul_assoc
  mul_comm := Dyadic.mul_comm
  one_mul := Dyadic.one_mul
  left_distrib := Dyadic.left_distrib
  star_zero := rfl
  star_one := rfl
  star_add _ _ := rfl
  star_neg _ := rfl
  star_mul _ _ := rfl
  star_star _ := rfl
  two_cancel := Dyadic.two_cancel
  one_ne_zero := by decide

def intToDyadic : StarRingHom Int Dyadic where
  toFun := Dyadic.ofInt
  map_zero := rfl
  map_one := rfl
  map_add a b := by
    apply Dyadic.eq_of_cross
    have h := Dyadic.add_cross (Dyadic.ofInt a) (Dyadic.ofInt b)
    simp only [Dyadic.ofInt, Nat.add_zero, Int.pow_zero, Int.mul_one] at h ⊢
    exact h.symm
  map_neg _ := rfl
  map_mul a b := by
    apply Dyadic.eq_of_cross
    have h := Dyadic.mul_cross (Dyadic.ofInt a) (Dyadic.ofInt b)
    simp only [Dyadic.ofInt, Nat.add_zero, Int.pow_zero, Int.mul_one] at h ⊢
    exact h.symm
  map_star _ := rfl

theorem intToDyadic_injective : ∀ a b, intToDyadic.toFun a = intToDyadic.toFun b → a = b := by
  intro a b h
  exact congrArg Dyadic.num h

-- ============================================================================
-- QUADRATIC RING R[sqrt(2)]: ZSqrt2 = Z[sqrt(2)] and DZSqrt2 = Z[sqrt(2)][1/2]
-- ============================================================================

/-- Element `a + b * sqrt(2)` over any `StarCommRing R`. -/
structure QuadSqrt2 (R : Type u) where
  a : R
  b : R
  deriving DecidableEq, Repr

namespace QuadSqrt2
variable {R : Type u} [StarCommRing R]

def zero : QuadSqrt2 R := ⟨rzero, rzero⟩
def one : QuadSqrt2 R := ⟨rone, rzero⟩
def add (x y : QuadSqrt2 R) : QuadSqrt2 R := ⟨radd x.a y.a, radd x.b y.b⟩
def neg (x : QuadSqrt2 R) : QuadSqrt2 R := ⟨rneg x.a, rneg x.b⟩
def mul (x y : QuadSqrt2 R) : QuadSqrt2 R :=
  ⟨radd (rmul x.a y.a) (radd (rmul x.b y.b) (rmul x.b y.b)),
   radd (rmul x.a y.b) (rmul x.b y.a)⟩
def star (x : QuadSqrt2 R) : QuadSqrt2 R := ⟨rstar x.a, rstar x.b⟩

private theorem add_assoc_q (x y z : QuadSqrt2 R) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z
  simp only [add, StarCommRing.add_assoc]

private theorem add_comm_q (x y : QuadSqrt2 R) : add x y = add y x := by
  cases x; cases y
  simp only [add, StarCommRing.add_comm]

private theorem zero_add_q (x : QuadSqrt2 R) : add zero x = x := by
  cases x
  simp only [add, zero, StarCommRing.zero_add]

private theorem add_left_neg_q (x : QuadSqrt2 R) : add (neg x) x = zero := by
  cases x
  simp only [add, neg, zero, StarCommRing.add_left_neg]

private theorem mul_comm_q (x y : QuadSqrt2 R) : mul x y = mul y x := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  simp only [mul]
  congr 1
  · rw [StarCommRing.mul_comm xa ya, StarCommRing.mul_comm xb yb]
  · rw [StarCommRing.mul_comm xa yb, StarCommRing.mul_comm xb ya, StarCommRing.add_comm]

private theorem one_mul_q (x : QuadSqrt2 R) : mul one x = x := by
  cases x with | mk xa xb =>
  simp only [mul, one, StarCommRing.one_mul, rzero_mul, radd_zero]

private theorem add4_rearr (a b c d : R) :
    radd (radd a b) (radd c d) = radd (radd a c) (radd b d) := by
  rw [StarCommRing.add_assoc a b, ← StarCommRing.add_assoc b c, StarCommRing.add_comm b c,
      StarCommRing.add_assoc c b, ← StarCommRing.add_assoc a c]

private theorem add2_dup (a b : R) :
    radd (radd a b) (radd a b) = radd (radd a a) (radd b b) :=
  add4_rearr a b a b

private theorem mul_assoc_q (x y z : QuadSqrt2 R) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  cases z with | mk e f =>
  simp only [mul]
  congr 1
  · simp only [right_distrib, StarCommRing.left_distrib, StarCommRing.mul_assoc]
    rw [StarCommRing.add_assoc (rmul a (rmul c e)),
        StarCommRing.add_assoc (rmul a (rmul c e))]
    congr 1
    -- Both sides equal double(b*d*e) + double(a*d*f) + double(b*c*f)
    have hL : radd (radd (rmul b (rmul d e)) (rmul b (rmul d e)))
                   (radd (radd (rmul a (rmul d f)) (rmul b (rmul c f)))
                         (radd (rmul a (rmul d f)) (rmul b (rmul c f)))) =
              radd (radd (rmul b (rmul d e)) (radd (rmul a (rmul d f)) (rmul b (rmul c f))))
                   (radd (rmul b (rmul d e)) (radd (rmul a (rmul d f)) (rmul b (rmul c f)))) :=
      (add2_dup _ _).symm
    have hR : radd (radd (rmul a (rmul d f)) (rmul a (rmul d f)))
                   (radd (radd (rmul b (rmul c f)) (rmul b (rmul d e)))
                         (radd (rmul b (rmul c f)) (rmul b (rmul d e)))) =
              radd (radd (rmul a (rmul d f)) (radd (rmul b (rmul c f)) (rmul b (rmul d e))))
                   (radd (rmul a (rmul d f)) (radd (rmul b (rmul c f)) (rmul b (rmul d e)))) :=
      (add2_dup _ _).symm
    rw [hL, hR]
    have h3 : radd (rmul b (rmul d e)) (radd (rmul a (rmul d f)) (rmul b (rmul c f))) =
              radd (rmul a (rmul d f)) (radd (rmul b (rmul c f)) (rmul b (rmul d e))) := by
      rw [← StarCommRing.add_assoc, StarCommRing.add_comm (rmul b (rmul d e)),
          StarCommRing.add_assoc, StarCommRing.add_comm (rmul b (rmul d e))]
    rw [h3]
  · simp only [right_distrib, StarCommRing.left_distrib, StarCommRing.mul_assoc]
    rw [StarCommRing.add_assoc (rmul a (rmul c f)),
        StarCommRing.add_assoc (rmul a (rmul c f))]
    congr 1
    -- Left: 2*(b*d*f) + (a*d*e + b*c*e); Right: a*d*e + (b*c*e + 2*(b*d*f))
    rw [StarCommRing.add_comm (radd (rmul b (rmul d f)) (rmul b (rmul d f))),
        StarCommRing.add_assoc]

private theorem left_distrib_q (x y z : QuadSqrt2 R) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  cases z with | mk e f =>
  simp only [mul, add, StarCommRing.left_distrib]
  congr 1
  · rw [add2_dup, add4_rearr]
  · rw [add4_rearr]

instance : StarCommRing (QuadSqrt2 R) where
  rzero := zero
  rone := one
  radd := add
  rneg := neg
  rmul := mul
  rstar := star
  add_assoc := add_assoc_q
  add_comm := add_comm_q
  zero_add := zero_add_q
  add_left_neg := add_left_neg_q
  mul_assoc := mul_assoc_q
  mul_comm := mul_comm_q
  one_mul := one_mul_q
  left_distrib := left_distrib_q
  star_zero := by simp [star, zero, StarCommRing.star_zero]
  star_one := by simp [star, one, StarCommRing.star_one, StarCommRing.star_zero]
  star_add x y := by cases x; cases y; simp [star, add, StarCommRing.star_add]
  star_neg x := by cases x; simp [star, neg, StarCommRing.star_neg]
  star_mul x y := by
    cases x; cases y
    simp [star, mul, StarCommRing.star_add, StarCommRing.star_mul]
  star_star x := by cases x; simp [star, StarCommRing.star_star]
  two_cancel x h := by
    cases x with | mk xa xb =>
    simp only [add, zero, QuadSqrt2.mk.injEq] at h
    have ha := StarCommRing.two_cancel xa h.1
    have hb := StarCommRing.two_cancel xb h.2
    simp [zero, ha, hb]
  one_ne_zero := by
    intro h
    simp only [one, zero, QuadSqrt2.mk.injEq] at h
    exact StarCommRing.one_ne_zero h.1

def mapHom {S : Type v} [StarCommRing S] (f : StarRingHom R S) :
    StarRingHom (QuadSqrt2 R) (QuadSqrt2 S) where
  toFun x := ⟨f.toFun x.a, f.toFun x.b⟩
  map_zero := by simp [rzero, zero, f.map_zero]
  map_one := by simp [rone, one, f.map_one, f.map_zero]
  map_add x y := by cases x; cases y; simp [radd, add, f.map_add]
  map_neg x := by cases x; simp [rneg, neg, f.map_neg]
  map_mul x y := by cases x; cases y; simp [rmul, mul, f.map_add, f.map_mul]
  map_star x := by cases x; simp [rstar, star, f.map_star]

end QuadSqrt2

abbrev ZSqrt2 := QuadSqrt2 Int
abbrev DZSqrt2 := QuadSqrt2 Dyadic

def zSqrt2ToDZ : StarRingHom ZSqrt2 DZSqrt2 := QuadSqrt2.mapHom intToDyadic

theorem zSqrt2ToDZ_injective : ∀ x y, zSqrt2ToDZ.toFun x = zSqrt2ToDZ.toFun y → x = y := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
  simp only [zSqrt2ToDZ, QuadSqrt2.mapHom, QuadSqrt2.mk.injEq] at h
  rw [intToDyadic_injective _ _ h.1, intToDyadic_injective _ _ h.2]

namespace DZSqrt2
def ofInt (n : Int) : DZSqrt2 := ⟨Dyadic.ofInt n, Dyadic.zero⟩
def invSqrt2 : DZSqrt2 := ⟨Dyadic.zero, Dyadic.half⟩
def negInvSqrt2 : DZSqrt2 := ⟨Dyadic.zero, Dyadic.neg Dyadic.half⟩
def half : DZSqrt2 := ⟨Dyadic.half, Dyadic.zero⟩
def negHalf : DZSqrt2 := ⟨Dyadic.neg Dyadic.half, Dyadic.zero⟩

theorem invSqrt2_sq : rmul invSqrt2 invSqrt2 = half := by decide
end DZSqrt2

-- ============================================================================
-- 8TH CYCLOTOMIC RING R[zeta_8]: Z8 = Z[zeta_8] and DZ8 = Z[zeta_8][1/2]
-- ============================================================================

/-- Element `c0 + c1*z + c2*z^2 + c3*z^3` with `z^4 = -1` and `star z = -z^3`. -/
structure Cyc8 (R : Type u) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  deriving DecidableEq, Repr

namespace Cyc8
variable {R : Type u} [StarCommRing R]

def zero : Cyc8 R := ⟨rzero, rzero, rzero, rzero⟩
def one : Cyc8 R := ⟨rone, rzero, rzero, rzero⟩
def add (x y : Cyc8 R) : Cyc8 R :=
  ⟨radd x.c0 y.c0, radd x.c1 y.c1, radd x.c2 y.c2, radd x.c3 y.c3⟩
def neg (x : Cyc8 R) : Cyc8 R :=
  ⟨rneg x.c0, rneg x.c1, rneg x.c2, rneg x.c3⟩

/-- Exact multiplication in `R[z]/(z^4 + 1)`. -/
def mul (x y : Cyc8 R) : Cyc8 R :=
  ⟨radd (radd (rmul x.c0 y.c0) (rneg (rmul x.c1 y.c3)))
        (radd (rneg (rmul x.c2 y.c2)) (rneg (rmul x.c3 y.c1))),
   radd (radd (rmul x.c0 y.c1) (rmul x.c1 y.c0))
        (radd (rneg (rmul x.c2 y.c3)) (rneg (rmul x.c3 y.c2))),
   radd (radd (rmul x.c0 y.c2) (rmul x.c1 y.c1))
        (radd (rmul x.c2 y.c0) (rneg (rmul x.c3 y.c3))),
   radd (radd (rmul x.c0 y.c3) (rmul x.c1 y.c2))
        (radd (rmul x.c2 y.c1) (rmul x.c3 y.c0))⟩

/-- Complex conjugation: `star(z) = z^{-1} = -z^3`, `star(z^2) = -z^2`, `star(z^3) = -z`. -/
def star (x : Cyc8 R) : Cyc8 R :=
  ⟨rstar x.c0, rneg (rstar x.c3), rneg (rstar x.c2), rneg (rstar x.c1)⟩

private theorem add_assoc_c (x y z : Cyc8 R) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z
  simp only [add, StarCommRing.add_assoc]

private theorem add_comm_c (x y : Cyc8 R) : add x y = add y x := by
  cases x; cases y
  simp only [add, StarCommRing.add_comm]

private theorem zero_add_c (x : Cyc8 R) : add zero x = x := by
  cases x
  simp only [add, zero, StarCommRing.zero_add]

private theorem add_left_neg_c (x : Cyc8 R) : add (neg x) x = zero := by
  cases x
  simp only [add, neg, zero, StarCommRing.add_left_neg]

private theorem swap4 (p q r s : R) :
    radd (radd p q) (radd r s) = radd (radd p r) (radd q s) := by
  rw [StarCommRing.add_assoc p q, ← StarCommRing.add_assoc q r, StarCommRing.add_comm q r,
      StarCommRing.add_assoc r q, ← StarCommRing.add_assoc p r]

private theorem rot4_1 (a b c d : R) :
    radd (radd a b) (radd c d) = radd (radd a d) (radd c b) := by
  rw [swap4 a b c d, StarCommRing.add_comm b d, swap4 a c d b]

private theorem rot4_2 (a b c d : R) :
    radd (radd a b) (radd c d) = radd (radd c b) (radd a d) := by
  rw [StarCommRing.add_comm (radd a b), swap4 c d a b, StarCommRing.add_comm d b,
      swap4 c a b d]

private theorem rot4_rev (a b c d : R) :
    radd (radd a b) (radd c d) = radd (radd d c) (radd b a) := by
  rw [StarCommRing.add_comm (radd a b), StarCommRing.add_comm c d, StarCommRing.add_comm a b]

private theorem rot4_cyc (a b c d : R) :
    radd (radd a b) (radd c d) = radd (radd d a) (radd b c) := by
  rw [StarCommRing.add_comm c d, swap4 a b d c, StarCommRing.add_comm a d,
      StarCommRing.add_comm b c]

private theorem mul_comm_c (x y : Cyc8 R) : mul x y = mul y x := by
  cases x with | mk a0 a1 a2 a3 =>
  cases y with | mk b0 b1 b2 b3 =>
  simp only [mul]
  rw [StarCommRing.mul_comm a0 b0, StarCommRing.mul_comm a1 b3, StarCommRing.mul_comm a2 b2,
      StarCommRing.mul_comm a3 b1, StarCommRing.mul_comm a0 b1, StarCommRing.mul_comm a1 b0,
      StarCommRing.mul_comm a2 b3, StarCommRing.mul_comm a3 b2, StarCommRing.mul_comm a0 b2,
      StarCommRing.mul_comm a1 b1, StarCommRing.mul_comm a2 b0, StarCommRing.mul_comm a3 b3,
      StarCommRing.mul_comm a0 b3, StarCommRing.mul_comm a1 b2, StarCommRing.mul_comm a2 b1,
      StarCommRing.mul_comm a3 b0]
  congr 1
  · exact rot4_1 _ _ _ _
  · rw [StarCommRing.add_comm (rmul b1 a0), StarCommRing.add_comm (rneg (rmul b3 a2))]
  · exact rot4_2 _ _ _ _
  · exact rot4_rev _ _ _ _

private theorem one_mul_c (x : Cyc8 R) : mul one x = x := by
  cases x with | mk a0 a1 a2 a3 =>
  simp only [mul, one, StarCommRing.one_mul, rzero_mul, rneg_zero, radd_zero]

private theorem left_distrib_c (x y z : Cyc8 R) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk a0 a1 a2 a3 =>
  cases y with | mk b0 b1 b2 b3 =>
  cases z with | mk c0 c1 c2 c3 =>
  simp only [mul, add, StarCommRing.left_distrib, rneg_add]
  have h8 : ∀ p1 p2 q1 q2 r1 r2 s1 s2 : R,
      radd (radd (radd p1 p2) (radd q1 q2)) (radd (radd r1 r2) (radd s1 s2)) =
      radd (radd (radd p1 q1) (radd r1 s1)) (radd (radd p2 q2) (radd r2 s2)) := by
    intro p1 p2 q1 q2 r1 r2 s1 s2
    rw [swap4 p1 p2 q1 q2, swap4 r1 r2 s1 s2, swap4]
  congr 1 <;> exact h8 _ _ _ _ _ _ _ _

private theorem right_distrib_c (x y z : Cyc8 R) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm_c, left_distrib_c, mul_comm_c z x, mul_comm_c z y]

private def scale (s : R) (x : Cyc8 R) : Cyc8 R :=
  ⟨rmul s x.c0, rmul s x.c1, rmul s x.c2, rmul s x.c3⟩

private def e0 : Cyc8 R := ⟨rone, rzero, rzero, rzero⟩
private def e1 : Cyc8 R := ⟨rzero, rone, rzero, rzero⟩
private def e2 : Cyc8 R := ⟨rzero, rzero, rone, rzero⟩
private def e3 : Cyc8 R := ⟨rzero, rzero, rzero, rone⟩

private theorem scale_mul_left (s : R) (x y : Cyc8 R) :
    mul (scale s x) y = scale s (mul x y) := by
  cases x; cases y
  simp only [mul, scale, StarCommRing.left_distrib, rmul_neg, StarCommRing.mul_assoc]

private theorem decomp (x : Cyc8 R) :
    x = add (add (scale x.c0 e0) (scale x.c1 e1)) (add (scale x.c2 e2) (scale x.c3 e3)) := by
  cases x with | mk a0 a1 a2 a3 =>
  simp only [add, scale, e0, e1, e2, e3, rmul_one, rmul_zero, radd_zero, StarCommRing.zero_add]

private theorem mul_e1 (x : Cyc8 R) : mul x e1 = ⟨rneg x.c3, x.c0, x.c1, x.c2⟩ := by
  cases x
  simp only [mul, e1, rmul_one, rmul_zero, rneg_zero, radd_zero, StarCommRing.zero_add]

private theorem e1_mul (x : Cyc8 R) : mul e1 x = ⟨rneg x.c3, x.c0, x.c1, x.c2⟩ := by
  rw [mul_comm_c, mul_e1]

private theorem e2_eq : (e2 : Cyc8 R) = mul e1 e1 := by
  rw [mul_e1]; simp [e1, e2, rneg_zero]

private theorem e3_eq : (e3 : Cyc8 R) = mul e1 e2 := by
  rw [e1_mul]; simp [e2, e3, rneg_zero]

private theorem e1_mul_assoc (y z : Cyc8 R) : mul (mul e1 y) z = mul e1 (mul y z) := by
  cases y with | mk b0 b1 b2 b3 =>
  cases z with | mk c0 c1 c2 c3 =>
  rw [e1_mul, e1_mul]
  simp only [mul, rneg_mul, rneg_add]
  congr 1
  · exact (rot4_cyc (R := R) _ _ _ _).symm
  · exact (rot4_cyc (R := R) _ _ _ _).symm
  · exact (rot4_cyc (R := R) _ _ _ _).symm
  · exact (rot4_cyc (R := R) _ _ _ _).symm

private theorem mul_assoc_c (x y z : Cyc8 R) : mul (mul x y) z = mul x (mul y z) := by
  have he0 : ∀ u v : Cyc8 R, mul (mul e0 u) v = mul e0 (mul u v) := by
    intro u v
    change mul (mul one u) v = mul one (mul u v)
    rw [one_mul_c, one_mul_c]
  have he1 : ∀ u v : Cyc8 R, mul (mul e1 u) v = mul e1 (mul u v) := e1_mul_assoc
  have he2 : ∀ u v : Cyc8 R, mul (mul e2 u) v = mul e2 (mul u v) := by
    intro u v
    rw [e2_eq, he1, he1, he1, ← he1]
  have he3 : ∀ u v : Cyc8 R, mul (mul e3 u) v = mul e3 (mul u v) := by
    intro u v
    rw [e3_eq, he1, he1, he2, ← he1]
  conv => lhs; arg 1; arg 1; rw [decomp x]
  conv => rhs; arg 1; rw [decomp x]
  simp only [right_distrib_c, scale_mul_left, he0, he1, he2, he3]

private theorem star_mul_c (x y : Cyc8 R) : star (mul x y) = mul (star x) (star y) := by
  cases x with | mk a0 a1 a2 a3 =>
  cases y with | mk b0 b1 b2 b3 =>
  simp only [star, mul, StarCommRing.star_add, StarCommRing.star_neg, StarCommRing.star_mul,
             rneg_mul, rmul_neg, rneg_neg, rneg_add]
  congr 1
  · exact rot4_1 (R := R) _ _ _ _
  · exact rot4_1 (R := R) _ _ _ _
  · exact rot4_1 (R := R) _ _ _ _
  · exact rot4_1 (R := R) _ _ _ _

instance : StarCommRing (Cyc8 R) where
  rzero := zero
  rone := one
  radd := add
  rneg := neg
  rmul := mul
  rstar := star
  add_assoc := add_assoc_c
  add_comm := add_comm_c
  zero_add := zero_add_c
  add_left_neg := add_left_neg_c
  mul_assoc := mul_assoc_c
  mul_comm := mul_comm_c
  one_mul := one_mul_c
  left_distrib := left_distrib_c
  star_zero := by simp [star, zero, StarCommRing.star_zero, rneg_zero]
  star_one := by simp [star, one, StarCommRing.star_one, StarCommRing.star_zero, rneg_zero]
  star_add x y := by cases x; cases y; simp [star, add, StarCommRing.star_add, rneg_add]
  star_neg x := by cases x; simp [star, neg, StarCommRing.star_neg]
  star_mul := star_mul_c
  star_star x := by
    cases x
    simp [star, StarCommRing.star_neg, StarCommRing.star_star, rneg_neg]
  two_cancel x h := by
    cases x with | mk c0 c1 c2 c3 =>
    simp only [add, zero, Cyc8.mk.injEq] at h
    have h0 := StarCommRing.two_cancel c0 h.1
    have h1 := StarCommRing.two_cancel c1 h.2.1
    have h2 := StarCommRing.two_cancel c2 h.2.2.1
    have h3 := StarCommRing.two_cancel c3 h.2.2.2
    simp [zero, h0, h1, h2, h3]
  one_ne_zero := by
    intro h
    simp only [one, zero, Cyc8.mk.injEq] at h
    exact StarCommRing.one_ne_zero h.1

def mapHom {S : Type v} [StarCommRing S] (f : StarRingHom R S) :
    StarRingHom (Cyc8 R) (Cyc8 S) where
  toFun x := ⟨f.toFun x.c0, f.toFun x.c1, f.toFun x.c2, f.toFun x.c3⟩
  map_zero := by simp [rzero, zero, f.map_zero]
  map_one := by simp [rone, one, f.map_one, f.map_zero]
  map_add x y := by cases x; cases y; simp [radd, add, f.map_add]
  map_neg x := by cases x; simp [rneg, neg, f.map_neg]
  map_mul x y := by
    cases x; cases y
    simp [rmul, mul, f.map_add, f.map_neg, f.map_mul]
  map_star x := by cases x; simp [rstar, star, f.map_neg, f.map_star]

end Cyc8

abbrev Z8 := Cyc8 Int
abbrev DZ8 := Cyc8 Dyadic

def z8ToDZ8 : StarRingHom Z8 DZ8 := Cyc8.mapHom intToDyadic

theorem z8ToDZ8_injective : ∀ x y, z8ToDZ8.toFun x = z8ToDZ8.toFun y → x = y := by
  intro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ h
  simp only [z8ToDZ8, Cyc8.mapHom, Cyc8.mk.injEq] at h
  rw [intToDyadic_injective _ _ h.1, intToDyadic_injective _ _ h.2.1,
      intToDyadic_injective _ _ h.2.2.1, intToDyadic_injective _ _ h.2.2.2]

namespace DZ8
def ofInt (n : Int) : DZ8 := ⟨Dyadic.ofInt n, Dyadic.zero, Dyadic.zero, Dyadic.zero⟩
def zeta8 : DZ8 := ⟨Dyadic.zero, Dyadic.one, Dyadic.zero, Dyadic.zero⟩
def zeta8Inv : DZ8 := ⟨Dyadic.zero, Dyadic.zero, Dyadic.zero, Dyadic.neg Dyadic.one⟩
def imagI : DZ8 := ⟨Dyadic.zero, Dyadic.zero, Dyadic.one, Dyadic.zero⟩
def negImagI : DZ8 := ⟨Dyadic.zero, Dyadic.zero, Dyadic.neg Dyadic.one, Dyadic.zero⟩
def invSqrt2 : DZ8 := ⟨Dyadic.zero, Dyadic.half, Dyadic.zero, Dyadic.neg Dyadic.half⟩
def negInvSqrt2 : DZ8 := ⟨Dyadic.zero, Dyadic.neg Dyadic.half, Dyadic.zero, Dyadic.half⟩
def half : DZ8 := ⟨Dyadic.half, Dyadic.zero, Dyadic.zero, Dyadic.zero⟩

theorem zeta8_pow4 : rmul (rmul zeta8 zeta8) (rmul zeta8 zeta8) = rneg rone := by decide
theorem imagI_sq : rmul imagI imagI = rneg rone := by decide
theorem invSqrt2_sq : rmul invSqrt2 invSqrt2 = half := by decide
theorem zeta8_unit : rmul (rstar zeta8) zeta8 = rone := by decide
end DZ8

-- ============================================================================
-- SECTION 3: FINITE SUMS AND EXACT MATRICES `Mat R N`
-- ============================================================================

/-- Square `N × N` matrices over `R`. -/
abbrev Mat (R : Type u) (N : Nat) := Fin N → Fin N → R

theorem matExt {R : Type u} {N : Nat} {A B : Mat R N} (h : ∀ i j, A i j = B i j) : A = B :=
  funext (fun i => funext (fun j => h i j))

section SumsAndMatrices
variable {R : Type u} [StarCommRing R]

/-- Finite sum `∑_{i : Fin m} f i` by structural recursion on `m`. -/
def sumFin : {m : Nat} → (Fin m → R) → R
  | 0, _ => rzero
  | _ + 1, f => radd (sumFin (fun i => f i.castSucc)) (f (Fin.last _))

theorem sumFin_zero {m : Nat} : sumFin (fun _ : Fin m => (rzero : R)) = rzero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin, ih, StarCommRing.zero_add]

theorem sumFin_congr {m : Nat} {f g : Fin m → R} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin, h (Fin.last m)]
    congr 1
    exact ih (fun i => h i.castSucc)

theorem sumFin_add {m : Nat} (f g : Fin m → R) :
    sumFin (fun i => radd (f i) (g i)) = radd (sumFin f) (sumFin g) := by
  induction m with
  | zero => simp [sumFin, StarCommRing.zero_add]
  | succ m ih =>
    simp only [sumFin, ih]
    rw [StarCommRing.add_assoc, ← StarCommRing.add_assoc (sumFin (fun i => g i.castSucc)),
        StarCommRing.add_comm (sumFin (fun i => g i.castSucc)), StarCommRing.add_assoc,
        ← StarCommRing.add_assoc]

theorem sumFin_neg {m : Nat} (f : Fin m → R) :
    sumFin (fun i => rneg (f i)) = rneg (sumFin f) := by
  induction m with
  | zero => simp [sumFin, rneg_zero]
  | succ m ih =>
    simp only [sumFin, ih, rneg_add]

theorem sumFin_mul_left {m : Nat} (c : R) (f : Fin m → R) :
    rmul c (sumFin f) = sumFin (fun i => rmul c (f i)) := by
  induction m with
  | zero => simp [sumFin, rmul_zero]
  | succ m ih =>
    simp only [sumFin, StarCommRing.left_distrib, ih]

theorem sumFin_mul_right {m : Nat} (f : Fin m → R) (c : R) :
    rmul (sumFin f) c = sumFin (fun i => rmul (f i) c) := by
  induction m with
  | zero => simp [sumFin, rzero_mul]
  | succ m ih =>
    simp only [sumFin, right_distrib, ih]

theorem sumFin_star {m : Nat} (f : Fin m → R) :
    rstar (sumFin f) = sumFin (fun i => rstar (f i)) := by
  induction m with
  | zero => exact StarCommRing.star_zero
  | succ m ih =>
    simp only [sumFin, StarCommRing.star_add, ih]

theorem sumFin_comm {m k : Nat} (f : Fin m → Fin k → R) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact sumFin_zero.symm
  | succ m ih =>
    simp only [sumFin, ih, ← sumFin_add]

theorem sumFin_single {m : Nat} (k : Fin m) (f : Fin m → R)
    (h : ∀ i : Fin m, i ≠ k → f i = rzero) : sumFin f = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    by_cases hlast : k = Fin.last m
    · subst hlast
      have h0 : sumFin (fun i : Fin m => f i.castSucc) = rzero := by
        rw [← sumFin_zero (m := m)]
        apply sumFin_congr
        intro i
        apply h
        intro heq
        have hlt := i.isLt
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      rw [h0, StarCommRing.zero_add]
    · have hklt : k.val < m := by
        have h1 := k.isLt
        have h2 : k.val ≠ m := fun hv => hlast (Fin.ext hv)
        omega
      have hfLast : f (Fin.last m) = rzero := h (Fin.last m) (Ne.symm hlast)
      rw [hfLast, radd_zero]
      let k' : Fin m := ⟨k.val, hklt⟩
      have hkEq : k'.castSucc = k := Fin.ext rfl
      rw [← hkEq]
      apply ih k' (fun i => f i.castSucc)
      intro i hi
      apply h
      intro heq
      apply hi
      apply Fin.ext
      have := congrArg Fin.val heq
      simpa [k'] using this

theorem sumFin_congr_dim {m n : Nat} (h : m = n) (f : Fin m → R) (g : Fin n → R)
    (hfg : ∀ (i : Fin m) (j : Fin n), i.val = j.val → f i = g j) :
    sumFin f = sumFin g := by
  subst h
  exact sumFin_congr (fun i => hfg i i rfl)

theorem sumFin_add_split (a b : Nat) (f : Fin (a + b) → R) :
    sumFin f =
      radd (sumFin (fun i : Fin a => f ⟨i.val, by omega⟩))
           (sumFin (fun j : Fin b => f ⟨a + j.val, by omega⟩)) := by
  induction b with
  | zero =>
    simp only [sumFin, radd_zero]
    exact sumFin_congr_dim (Nat.add_zero a) f _ (fun i j hij => congrArg f (Fin.ext hij))
  | succ b ih =>
    have hsucc : a + (b + 1) = (a + b) + 1 := (Nat.add_assoc a b 1).symm
    have h1 := sumFin_congr_dim hsucc f (fun i : Fin ((a + b) + 1) => f ⟨i.val, by omega⟩)
      (fun i j hij => congrArg f (Fin.ext hij))
    rw [h1]
    simp only [sumFin, Fin.val_castSucc, Fin.val_last]
    have hih := ih (fun i : Fin (a + b) => f ⟨i.val, by omega⟩)
    rw [hih, StarCommRing.add_assoc]

theorem sumFin_split_hi {n : Nat} (f : Fin (2 ^ (n + 1)) → R) :
    sumFin f =
      radd (sumFin (fun i : Fin (2 ^ n) => f ⟨i.val, by rw [Nat.pow_succ]; omega⟩))
           (sumFin (fun i : Fin (2 ^ n) => f ⟨2 ^ n + i.val, by rw [Nat.pow_succ]; omega⟩)) := by
  have hdim : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [sumFin_congr_dim hdim f (fun i : Fin (2 ^ n + 2 ^ n) => f ⟨i.val, by omega⟩)
      (fun i j hij => congrArg f (Fin.ext hij))]
  exact sumFin_add_split (2 ^ n) (2 ^ n) _

theorem sumFin_mapHom {S : Type v} [StarCommRing S] (h : StarRingHom R S) {m : Nat}
    (f : Fin m → R) : h.toFun (sumFin f) = sumFin (fun i => h.toFun (f i)) := by
  induction m with
  | zero => exact h.map_zero
  | succ m ih =>
    simp only [sumFin, h.map_add, ih]

def matZero (N : Nat) : Mat R N := fun _ _ => rzero
def matId (N : Nat) : Mat R N := fun i j => if i = j then rone else rzero
def matAdd {N : Nat} (A B : Mat R N) : Mat R N := fun i j => radd (A i j) (B i j)
def matNeg {N : Nat} (A : Mat R N) : Mat R N := fun i j => rneg (A i j)
def matSmul {N : Nat} (c : R) (A : Mat R N) : Mat R N := fun i j => rmul c (A i j)
def matDag {N : Nat} (A : Mat R N) : Mat R N := fun i j => rstar (A j i)
def matMul {N : Nat} (A B : Mat R N) : Mat R N :=
  fun i j => sumFin (fun k => rmul (A i k) (B k j))
def matConj {N : Nat} (U A : Mat R N) : Mat R N := matMul (matMul U A) (matDag U)

def mapMat {S : Type v} [StarCommRing S] (f : StarRingHom R S) {N : Nat}
    (A : Mat R N) : Mat S N :=
  fun i j => f.toFun (A i j)

theorem matMul_assoc {N : Nat} (A B C : Mat R N) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  apply matExt; intro i j
  simp only [matMul]
  calc sumFin (fun k => rmul (sumFin (fun l => rmul (A i l) (B l k))) (C k j))
      = sumFin (fun k => sumFin (fun l => rmul (rmul (A i l) (B l k)) (C k j))) :=
          sumFin_congr (fun k => sumFin_mul_right _ _)
    _ = sumFin (fun l => sumFin (fun k => rmul (rmul (A i l) (B l k)) (C k j))) :=
          sumFin_comm _
    _ = sumFin (fun l => sumFin (fun k => rmul (A i l) (rmul (B l k) (C k j)))) :=
          sumFin_congr (fun l => sumFin_congr (fun k => StarCommRing.mul_assoc _ _ _))
    _ = sumFin (fun l => rmul (A i l) (sumFin (fun k => rmul (B l k) (C k j)))) :=
          sumFin_congr (fun l => (sumFin_mul_left _ _).symm)

theorem matId_mul {N : Nat} (A : Mat R N) : matMul (matId N) A = A := by
  apply matExt; intro i j
  simp only [matMul, matId]
  rw [sumFin_single i]
  · simp [StarCommRing.one_mul]
  · intro k hk
    have hne : i ≠ k := Ne.symm hk
    simp [hne, rzero_mul]

theorem matMul_id {N : Nat} (A : Mat R N) : matMul A (matId N) = A := by
  apply matExt; intro i j
  simp only [matMul, matId]
  rw [sumFin_single j]
  · simp [rmul_one]
  · intro k hk
    simp [hk, rmul_zero]

theorem matDag_dag {N : Nat} (A : Mat R N) : matDag (matDag A) = A := by
  apply matExt; intro i j
  exact StarCommRing.star_star (A i j)

theorem matDag_id {N : Nat} : matDag (matId N : Mat R N) = matId N := by
  apply matExt; intro i j
  simp only [matDag, matId]
  by_cases h : i = j
  · subst h; simp [StarCommRing.star_one]
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', StarCommRing.star_zero]

theorem matDag_mul {N : Nat} (A B : Mat R N) :
    matDag (matMul A B) = matMul (matDag B) (matDag A) := by
  apply matExt; intro i j
  simp only [matDag, matMul, sumFin_star]
  apply sumFin_congr; intro k
  rw [StarCommRing.star_mul, StarCommRing.mul_comm]

theorem matDag_neg {N : Nat} (A : Mat R N) : matDag (matNeg A) = matNeg (matDag A) := by
  apply matExt; intro i j
  exact StarCommRing.star_neg (A j i)

theorem matDag_smul {N : Nat} (c : R) (A : Mat R N) :
    matDag (matSmul c A) = matSmul (rstar c) (matDag A) := by
  apply matExt; intro i j
  exact StarCommRing.star_mul c (A j i)

theorem matSmul_mul {N : Nat} (c : R) (A B : Mat R N) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  apply matExt; intro i j
  simp only [matMul, matSmul, sumFin_mul_left]
  exact sumFin_congr (fun k => StarCommRing.mul_assoc c (A i k) (B k j))

theorem matMul_smul {N : Nat} (c : R) (A B : Mat R N) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  apply matExt; intro i j
  simp only [matMul, matSmul, sumFin_mul_left]
  apply sumFin_congr; intro k
  rw [← StarCommRing.mul_assoc, StarCommRing.mul_comm (A i k) c, StarCommRing.mul_assoc]

theorem matSmul_smul {N : Nat} (c d : R) (A : Mat R N) :
    matSmul c (matSmul d A) = matSmul (rmul c d) A := by
  apply matExt; intro i j
  exact (StarCommRing.mul_assoc c d (A i j)).symm

theorem matSmul_one {N : Nat} (A : Mat R N) : matSmul rone A = A := by
  apply matExt; intro i j
  exact StarCommRing.one_mul (A i j)

theorem matNeg_eq_smul {N : Nat} (A : Mat R N) : matNeg A = matSmul (rneg rone) A := by
  apply matExt; intro i j
  exact (rneg_one_mul (A i j)).symm

theorem matNeg_neg {N : Nat} (A : Mat R N) : matNeg (matNeg A) = A := by
  apply matExt; intro i j
  exact rneg_neg (A i j)

theorem matNeg_mul {N : Nat} (A B : Mat R N) : matMul (matNeg A) B = matNeg (matMul A B) := by
  rw [matNeg_eq_smul, matSmul_mul, ← matNeg_eq_smul]

theorem matMul_neg {N : Nat} (A B : Mat R N) : matMul A (matNeg B) = matNeg (matMul A B) := by
  rw [matNeg_eq_smul, matMul_smul, ← matNeg_eq_smul]

theorem matSmul_neg {N : Nat} (c : R) (A : Mat R N) :
    matSmul c (matNeg A) = matNeg (matSmul c A) := by
  apply matExt; intro i j
  exact rmul_neg c (A i j)

theorem matConj_comp {N : Nat} (U V A : Mat R N) :
    matConj (matMul U V) A = matConj U (matConj V A) := by
  simp only [matConj, matDag_mul, matMul_assoc]

theorem matConj_smul_right {N : Nat} (U : Mat R N) (c : R) (A : Mat R N) :
    matConj U (matSmul c A) = matSmul c (matConj U A) := by
  simp only [matConj, matMul_smul, matSmul_mul]

theorem matConj_neg_right {N : Nat} (U A : Mat R N) :
    matConj U (matNeg A) = matNeg (matConj U A) := by
  rw [matNeg_eq_smul, matConj_smul_right, ← matNeg_eq_smul]

/-- Unitarity in `Mat R N`: both `U† U = I` and `U U† = I`. -/
def IsUnitary {N : Nat} (U : Mat R N) : Prop :=
  matMul (matDag U) U = matId N ∧ matMul U (matDag U) = matId N

def IsUnitScalar (α : R) : Prop := rmul (rstar α) α = rone

theorem isUnitScalar_comm {α : R} (h : IsUnitScalar α) : rmul α (rstar α) = rone := by
  rw [StarCommRing.mul_comm]; exact h

theorem isUnitScalar_one : IsUnitScalar (rone : R) := by
  simp [IsUnitScalar, StarCommRing.star_one, StarCommRing.one_mul]

theorem isUnitScalar_neg {α : R} (h : IsUnitScalar α) : IsUnitScalar (rneg α) := by
  simp only [IsUnitScalar, StarCommRing.star_neg, rneg_mul_neg]
  exact h

theorem isUnitScalar_star {α : R} (h : IsUnitScalar α) : IsUnitScalar (rstar α) := by
  simp only [IsUnitScalar, StarCommRing.star_star]
  exact isUnitScalar_comm h

theorem isUnitScalar_mul {α β : R} (hα : IsUnitScalar α) (hβ : IsUnitScalar β) :
    IsUnitScalar (rmul α β) := by
  simp only [IsUnitScalar, StarCommRing.star_mul]
  rw [StarCommRing.mul_assoc, ← StarCommRing.mul_assoc (rstar β) α,
      StarCommRing.mul_comm (rstar β) α, StarCommRing.mul_assoc α, hβ, rmul_one, hα]

theorem isUnitScalar_signVal (b : Bool) : IsUnitScalar (signVal b : R) := by
  simp [IsUnitScalar, signVal_star, signVal_sq]

theorem isUnitary_id {N : Nat} : IsUnitary (matId N : Mat R N) := by
  exact ⟨by rw [matDag_id, matId_mul], by rw [matDag_id, matId_mul]⟩

theorem isUnitary_dag {N : Nat} {U : Mat R N} (h : IsUnitary U) : IsUnitary (matDag U) := by
  exact ⟨by rw [matDag_dag]; exact h.2, by rw [matDag_dag]; exact h.1⟩

theorem isUnitary_mul {N : Nat} {U V : Mat R N} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (matMul U V) := by
  constructor
  · rw [matDag_mul, matMul_assoc, ← matMul_assoc (matDag U) U, hU.1, matId_mul, hV.1]
  · rw [matDag_mul, matMul_assoc, ← matMul_assoc V (matDag V), hV.2, matId_mul, hU.2]

theorem isUnitary_smul {N : Nat} {α : R} {U : Mat R N}
    (hα : IsUnitScalar α) (hU : IsUnitary U) : IsUnitary (matSmul α U) := by
  constructor
  · rw [matDag_smul, matSmul_mul, matMul_smul, matSmul_smul, hα, matSmul_one, hU.1]
  · rw [matDag_smul, matSmul_mul, matMul_smul, matSmul_smul, isUnitScalar_comm hα,
        matSmul_one, hU.2]

theorem isUnitary_neg {N : Nat} {U : Mat R N} (hU : IsUnitary U) : IsUnitary (matNeg U) := by
  rw [matNeg_eq_smul]
  exact isUnitary_smul (isUnitScalar_neg isUnitScalar_one) hU

theorem isUnitary_conj {N : Nat} {U A : Mat R N} (hU : IsUnitary U) (hA : IsUnitary A) :
    IsUnitary (matConj U A) :=
  isUnitary_mul (isUnitary_mul hU hA) (isUnitary_dag hU)

theorem matConj_id {N : Nat} {U : Mat R N} (hU : IsUnitary U) :
    matConj U (matId N) = matId N := by
  simp only [matConj, matMul_id, hU.2]

theorem matConj_mul {N : Nat} {U : Mat R N} (hU : IsUnitary U) (A B : Mat R N) :
    matConj U (matMul A B) = matMul (matConj U A) (matConj U B) := by
  simp only [matConj, matMul_assoc]
  rw [← matMul_assoc (matDag U) U, hU.1, matId_mul]

theorem matConj_smul_left {N : Nat} {α : R} (hα : IsUnitScalar α) (U A : Mat R N) :
    matConj (matSmul α U) A = matConj U A := by
  simp only [matConj, matDag_smul, matSmul_mul, matMul_smul, matSmul_smul]
  rw [hα, matSmul_one]

theorem matConj_dag_cancel {N : Nat} {U : Mat R N} (hU : IsUnitary U) (A : Mat R N) :
    matConj (matDag U) (matConj U A) = A := by
  rw [← matConj_comp, hU.1, matConj, matDag_id, matId_mul, matMul_id]

theorem matConj_eq_iff_mul_eq {N : Nat} {U : Mat R N} (hU : IsUnitary U) (A B : Mat R N) :
    matConj U A = B ↔ matMul U A = matMul B U := by
  constructor
  · intro h
    rw [← h, matConj, matMul_assoc, hU.1, matMul_id]
  · intro h
    rw [matConj, h, matMul_assoc, hU.2, matMul_id]

theorem matConj_dag_eq {N : Nat} (U A : Mat R N) :
    matDag (matConj U A) = matConj U (matDag A) := by
  simp only [matConj, matDag_mul, matDag_dag, matMul_assoc]

section MapMat
variable {S : Type v} [StarCommRing S] (f : StarRingHom R S)

theorem mapMat_id {N : Nat} : mapMat f (matId N) = matId N := by
  apply matExt; intro i j
  simp only [mapMat, matId]
  split
  · exact f.map_one
  · exact f.map_zero

theorem mapMat_neg {N : Nat} (A : Mat R N) : mapMat f (matNeg A) = matNeg (mapMat f A) := by
  apply matExt; intro i j
  exact f.map_neg (A i j)

theorem mapMat_smul {N : Nat} (c : R) (A : Mat R N) :
    mapMat f (matSmul c A) = matSmul (f.toFun c) (mapMat f A) := by
  apply matExt; intro i j
  exact f.map_mul c (A i j)

theorem mapMat_dag {N : Nat} (A : Mat R N) : mapMat f (matDag A) = matDag (mapMat f A) := by
  apply matExt; intro i j
  exact f.map_star (A j i)

theorem mapMat_mul {N : Nat} (A B : Mat R N) :
    mapMat f (matMul A B) = matMul (mapMat f A) (mapMat f B) := by
  apply matExt; intro i j
  simp only [mapMat, matMul, sumFin_mapHom]
  exact sumFin_congr (fun k => f.map_mul (A i k) (B k j))

theorem mapMat_conj {N : Nat} (U A : Mat R N) :
    mapMat f (matConj U A) = matConj (mapMat f U) (mapMat f A) := by
  simp only [matConj, mapMat_mul, mapMat_dag]

theorem mapMat_injective (hf : ∀ a b, f.toFun a = f.toFun b → a = b) {N : Nat}
    {A B : Mat R N} (h : mapMat f A = mapMat f B) : A = B := by
  apply matExt; intro i j
  exact hf _ _ (congrFun (congrFun h i) j)

theorem isUnitary_mapMat_iff (hf : ∀ a b, f.toFun a = f.toFun b → a = b) {N : Nat}
    (U : Mat R N) : IsUnitary (mapMat f U) ↔ IsUnitary U := by
  constructor
  · intro ⟨h1, h2⟩
    rw [← mapMat_dag, ← mapMat_mul, ← mapMat_id f] at h1 h2
    exact ⟨mapMat_injective f hf h1, mapMat_injective f hf h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨by rw [← mapMat_dag, ← mapMat_mul, h1, mapMat_id],
           by rw [← mapMat_dag, ← mapMat_mul, h2, mapMat_id]⟩

end MapMat

end SumsAndMatrices

-- ============================================================================
-- SECTION 4: N-QUBIT PAULI GROUP AND CLIFFORD HIERARCHY C_k(n)
-- ============================================================================

section PauliAndHierarchy

/-- Bitwise dot product mod 2 of the low `k` bits of `a` and `b`.
    Peels off the MSB `k` so splitting `n + 1` into low `n` bits + high bit `n` is definitional. -/
def bitDot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, a, b => xor (bitDot k a b) (((a >>> k) &&& 1 == 1) && ((b >>> k) &&& 1 == 1))

theorem bitDot_zero_left (k b : Nat) : bitDot k 0 b = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [bitDot, ih]

theorem bitDot_zero_right (k a : Nat) : bitDot k a 0 = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [bitDot, ih]

theorem bitDot_comm (k a b : Nat) : bitDot k a b = bitDot k b a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bitDot, ih, Bool.and_comm]

private theorem xor_and_one (x y : Nat) : (x ^^^ y) &&& 1 = (x &&& 1) ^^^ (y &&& 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> cases (1 : Nat).testBit i <;> rfl

private theorem bit_and_xor_one (x y : Nat) :
    (((x ^^^ y) &&& 1) == 1) = xor ((x &&& 1) == 1) ((y &&& 1) == 1) := by
  have hx : x &&& 1 = x % 2 := Nat.and_one_is_mod x
  have hy : y &&& 1 = y % 2 := Nat.and_one_is_mod y
  have hxy : (x ^^^ y) &&& 1 = (x &&& 1) ^^^ (y &&& 1) := xor_and_one x y
  rw [hxy, hx, hy]
  have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> simp [hx2, hy2]

private theorem add_pow2_eq_xor (k a : Nat) (ha : a < 2 ^ k) : a + 2 ^ k = a ^^^ 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < k
  · have hneq : decide (k = i) = false := by simp [show k ≠ i by omega]
    rw [hneq, Bool.xor_false]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    obtain ⟨d, hd⟩ : ∃ d, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
    rw [hd, Nat.pow_add, Nat.pow_succ]
    have h1 : (a + 2 ^ i * (2 ^ d * 2)) / 2 ^ i = a / 2 ^ i + 2 ^ d * 2 := by
      rw [Nat.mul_comm (2 ^ i), Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    rw [h1]
    rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have h2 : (a / 2 ^ i + 2 ^ d * 2) % 2 = (a / 2 ^ i) % 2 := by omega
    rw [h2]
  · by_cases heq : i = k
    · subst heq
      have h1 : a.testBit i = false := Nat.testBit_lt_two_pow ha
      rw [h1, show decide (i = i) = true by simp, Bool.false_xor]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt ha]
      rw [hdiv]; rfl
    · have hgt : k < i := by omega
      have hneq : decide (k = i) = false := by simp [show k ≠ i by omega]
      have hlt1 : a < 2 ^ i := Nat.lt_trans ha (Nat.pow_lt_pow_right (by decide) hgt)
      have hlt2 : a + 2 ^ k < 2 ^ i := by
        have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hneq, Bool.xor_false, Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem bitDot_xor_right (k a b c : Nat) :
    bitDot k a (b ^^^ c) = xor (bitDot k a b) (bitDot k a c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bitDot, ih, Nat.shiftRight_xor_distrib, bit_and_xor_one]
    cases bitDot k a b <;> cases bitDot k a c <;>
      cases ((a >>> k) &&& 1 == 1) <;> cases ((b >>> k) &&& 1 == 1) <;>
      cases ((c >>> k) &&& 1 == 1) <;> rfl

theorem bitDot_xor_left (k a b c : Nat) :
    bitDot k (a ^^^ b) c = xor (bitDot k a c) (bitDot k b c) := by
  rw [bitDot_comm, bitDot_xor_right, bitDot_comm k c a, bitDot_comm k c b]

private theorem mod_mul_div_eq (x a b : Nat) : (x % (a * b)) / a = (x / a) % b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have ha' : 0 < a := Nat.pos_of_ne_zero ha
      have hb' : 0 < b := Nat.pos_of_ne_zero hb
      have h1 : x = (x / a / b) * (a * b) + ((x / a) % b) * a + x % a := by
        have hd1 := Nat.div_add_mod x a
        have hd2 := Nat.div_add_mod (x / a) b
        grind
      have hlt : ((x / a) % b) * a + x % a < a * b := by
        have hm1 : (x / a) % b < b := Nat.mod_lt _ hb'
        have hm2 : x % a < a := Nat.mod_lt _ ha'
        have hle : ((x / a) % b + 1) * a ≤ b * a := Nat.mul_le_mul_right a hm1
        grind
      have hmod : x % (a * b) = ((x / a) % b) * a + x % a := by
        conv => lhs; rw [h1, Nat.add_assoc, Nat.mul_comm _ (a * b), Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt hlt
      rw [hmod, Nat.mul_comm ((x / a) % b) a, Nat.mul_add_div ha',
          Nat.div_eq_of_lt (Nat.mod_lt x ha'), Nat.add_zero]

theorem bitDot_congr_low (k a1 a2 b1 b2 : Nat)
    (ha : a1 % 2 ^ k = a2 % 2 ^ k) (hb : b1 % 2 ^ k = b2 % 2 ^ k) :
    bitDot k a1 b1 = bitDot k a2 b2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmod_step : ∀ x y, x % 2 ^ (k + 1) = y % 2 ^ (k + 1) →
        x % 2 ^ k = y % 2 ^ k ∧ (x >>> k) &&& 1 = (y >>> k) &&& 1 := by
      intro x y h
      constructor
      · have h1 : (x % 2 ^ (k + 1)) % 2 ^ k = x % 2 ^ k := by
          rw [Nat.pow_succ]
          exact Nat.mod_mul_right_mod x (2 ^ k) 2
        have h2 : (y % 2 ^ (k + 1)) % 2 ^ k = y % 2 ^ k := by
          rw [Nat.pow_succ]
          exact Nat.mod_mul_right_mod y (2 ^ k) 2
        rw [← h1, h, h2]
      · rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.and_one_is_mod, Nat.and_one_is_mod]
        have h1 : (x % 2 ^ (k + 1)) / 2 ^ k = (x / 2 ^ k) % 2 := by
          rw [Nat.pow_succ]; exact mod_mul_div_eq x (2 ^ k) 2
        have h2 : (y % 2 ^ (k + 1)) / 2 ^ k = (y / 2 ^ k) % 2 := by
          rw [Nat.pow_succ]; exact mod_mul_div_eq y (2 ^ k) 2
        rw [← h1, h, h2]
    have ha' := hmod_step a1 a2 ha
    have hb' := hmod_step b1 b2 hb
    simp only [bitDot, ih ha'.1 hb'.1, ha'.2, hb'.2]

theorem bit_pow2_shift (q k : Nat) :
    ((2 ^ q >>> k) &&& 1 == 1) = (q == k) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  by_cases h : q = k
  · subst h
    have hpos : 0 < 2 ^ q := Nat.two_pow_pos q
    rw [Nat.div_self hpos]
    simp
  · have hne : (q == k) = false := beq_false_of_ne h
    rw [hne]
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · have hlt2 : 2 ^ q < 2 ^ k := Nat.pow_lt_pow_right (by decide) hlt
      rw [Nat.div_eq_of_lt hlt2]
      simp
    · obtain ⟨d, hd⟩ : ∃ d, q = k + (d + 1) := ⟨q - k - 1, by omega⟩
      rw [hd, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), Nat.pow_succ]
      have hmod : (2 ^ d * 2) % 2 = 0 := by omega
      rw [hmod]
      simp

theorem bitDot_pow2 (n q r : Nat) (hq : q < n) :
    bitDot n (2 ^ q) r = (((r >>> q) &&& 1) == 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bitDot, bit_pow2_shift]
    by_cases hqn : q = n
    · subst hqn
      have h0 : bitDot q (2 ^ q) r = false := by
        rw [bitDot_congr_low q (2 ^ q) 0 r r (by simp) rfl, bitDot_zero_left]
      simp [h0]
    · have hqlt : q < n := by omega
      have hbeq : (q == n) = false := beq_false_of_ne hqn
      simp [hbeq, ih hqlt]

/-- Bitwise XOR inside `Fin (2 ^ n)`. -/
def finXor {n : Nat} (a b : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

theorem finXor_self {n : Nat} (a : Fin (2 ^ n)) : finXor a a = ⟨0, Nat.two_pow_pos n⟩ := by
  apply Fin.ext
  exact Nat.xor_self a.val

theorem finXor_zero_right {n : Nat} (a : Fin (2 ^ n)) :
    finXor a ⟨0, Nat.two_pow_pos n⟩ = a := by
  apply Fin.ext
  exact Nat.xor_zero a.val

theorem finXor_zero_left {n : Nat} (a : Fin (2 ^ n)) :
    finXor ⟨0, Nat.two_pow_pos n⟩ a = a := by
  apply Fin.ext
  exact Nat.zero_xor a.val

theorem finXor_comm {n : Nat} (a b : Fin (2 ^ n)) : finXor a b = finXor b a := by
  apply Fin.ext
  exact Nat.xor_comm a.val b.val

theorem finXor_assoc {n : Nat} (a b c : Fin (2 ^ n)) :
    finXor (finXor a b) c = finXor a (finXor b c) := by
  apply Fin.ext
  exact Nat.xor_assoc a.val b.val c.val

theorem finXor_cancel_right {n : Nat} (a b : Fin (2 ^ n)) :
    finXor (finXor a b) b = a := by
  rw [finXor_assoc, finXor_self, finXor_zero_right]

theorem finXor_eq_iff {n : Nat} (a b c : Fin (2 ^ n)) :
    finXor a b = c ↔ a = finXor c b := by
  constructor
  · intro h; rw [← h, finXor_cancel_right]
  · intro h; rw [h, finXor_cancel_right]

variable {R : Type u} [StarCommRing R]

/-- Standard n-qubit unsigned Pauli matrix `Z^z X^x` in `Mat R (2 ^ n)`:
    entry `(r, c)` is `(-1)^{bitDot n z r}` if `c = r ^^^ x`, else `0`. -/
def pauliMat (n : Nat) (z x : Fin (2 ^ n)) : Mat R (2 ^ n) :=
  fun r c => if c = finXor r x then signVal (bitDot n z.val r.val) else rzero

/-- Single-qubit X generator on bit `q : Fin n`. -/
def pauliX (n : Nat) (q : Fin n) : Mat R (2 ^ n) :=
  pauliMat n ⟨0, Nat.two_pow_pos n⟩ ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩

/-- Single-qubit Z generator on bit `q : Fin n`. -/
def pauliZ (n : Nat) (q : Fin n) : Mat R (2 ^ n) :=
  pauliMat n ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩ ⟨0, Nat.two_pow_pos n⟩

theorem pauliMat_zero {n : Nat} :
    (pauliMat n ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ : Mat R (2 ^ n)) = matId (2 ^ n) := by
  apply matExt; intro r c
  simp only [pauliMat, matId, finXor_zero_right, bitDot_zero_left, signVal_false]
  by_cases h : r = c
  · subst h; simp
  · have h' : c ≠ r := Ne.symm h; simp [h, h']

theorem pauliMat_mul {n : Nat} (z1 x1 z2 x2 : Fin (2 ^ n)) :
    matMul (pauliMat n z1 x1 : Mat R (2 ^ n)) (pauliMat n z2 x2) =
      matSmul (signVal (bitDot n z2.val x1.val)) (pauliMat n (finXor z1 z2) (finXor x1 x2)) := by
  apply matExt; intro r c
  simp only [matMul, matSmul, pauliMat]
  rw [sumFin_single (finXor r x1)]
  · simp only [↓reduceIte]
    have heq : (c = finXor (finXor r x1) x2) ↔ (c = finXor r (finXor x1 x2)) := by
      rw [finXor_assoc]
    by_cases hc : c = finXor r (finXor x1 x2)
    · have hc' : c = finXor (finXor r x1) x2 := heq.mpr hc
      rw [if_pos hc', if_pos hc]
      simp only [finXor]
      rw [signVal_mul, signVal_mul, bitDot_xor_right, bitDot_xor_left]
      congr 1
      cases bitDot n z1.val r.val <;> cases bitDot n z2.val r.val <;>
        cases bitDot n z2.val x1.val <;> rfl
    · have hc' : c ≠ finXor (finXor r x1) x2 := fun h => hc (heq.mp h)
      rw [if_neg hc', if_neg hc, rmul_zero, rmul_zero]
  · intro k hk
    simp [hk, rzero_mul]

theorem pauliMat_dag {n : Nat} (z x : Fin (2 ^ n)) :
    matDag (pauliMat n z x : Mat R (2 ^ n)) =
      matSmul (signVal (bitDot n z.val x.val)) (pauliMat n z x) := by
  apply matExt; intro r c
  simp only [matDag, matSmul, pauliMat]
  have heq : (r = finXor c x) ↔ (c = finXor r x) := by
    constructor
    · intro h; rw [h, finXor_cancel_right]
    · intro h; rw [h, finXor_cancel_right]
  by_cases hc : c = finXor r x
  · have hr : r = finXor c x := heq.mpr hc
    rw [if_pos hr, if_pos hc, signVal_star, signVal_mul]
    have hval : c.val = r.val ^^^ x.val := congrArg Fin.val hc
    rw [hval, bitDot_xor_right]
    congr 1
    cases bitDot n z.val r.val <;> cases bitDot n z.val x.val <;> rfl
  · have hr : r ≠ finXor c x := fun h => hc (heq.mp h)
    rw [if_neg hr, if_neg hc, StarCommRing.star_zero, rmul_zero]

theorem pauliMat_unitary {n : Nat} (z x : Fin (2 ^ n)) :
    IsUnitary (pauliMat n z x : Mat R (2 ^ n)) := by
  constructor
  · rw [pauliMat_dag, matSmul_mul, pauliMat_mul, finXor_self, finXor_self, pauliMat_zero,
        matSmul_smul, signVal_sq, matSmul_one]
  · rw [pauliMat_dag, matMul_smul, pauliMat_mul, finXor_self, finXor_self, pauliMat_zero,
        matSmul_smul, signVal_sq, matSmul_one]

theorem pauliMat_comm {n : Nat} (z1 x1 z2 x2 : Fin (2 ^ n)) :
    matMul (pauliMat n z1 x1 : Mat R (2 ^ n)) (pauliMat n z2 x2) =
      matSmul (signVal (xor (bitDot n z2.val x1.val) (bitDot n z1.val x2.val)))
              (matMul (pauliMat n z2 x2) (pauliMat n z1 x1)) := by
  rw [pauliMat_mul, pauliMat_mul, finXor_comm z2 z1, finXor_comm x2 x1, matSmul_smul, signVal_mul]
  congr 2
  cases bitDot n z2.val x1.val <;> cases bitDot n z1.val x2.val <;> rfl

theorem pauliMat_conj_pauliMat {n : Nat} (z1 x1 z2 x2 : Fin (2 ^ n)) :
    matConj (pauliMat n z1 x1 : Mat R (2 ^ n)) (pauliMat n z2 x2) =
      matSmul (signVal (xor (bitDot n z2.val x1.val) (bitDot n z1.val x2.val)))
              (pauliMat n z2 x2) := by
  rw [matConj, pauliMat_comm z1 x1 z2 x2, matSmul_mul, matMul_assoc,
      (pauliMat_unitary z1 x1).2, matMul_id]

theorem pauliX_dag {n : Nat} (q : Fin n) : matDag (pauliX n q : Mat R (2 ^ n)) = pauliX n q := by
  simp only [pauliX, pauliMat_dag, bitDot_zero_left, signVal_false, matSmul_one]

theorem pauliZ_dag {n : Nat} (q : Fin n) : matDag (pauliZ n q : Mat R (2 ^ n)) = pauliZ n q := by
  simp only [pauliZ, pauliMat_dag, bitDot_zero_right, signVal_false, matSmul_one]

theorem pauliX_sq {n : Nat} (q : Fin n) :
    matMul (pauliX n q : Mat R (2 ^ n)) (pauliX n q) = matId (2 ^ n) := by
  have h := (pauliMat_unitary (R := R) (n := n) ⟨0, Nat.two_pow_pos n⟩
    ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩).2
  change matMul (pauliX n q) (matDag (pauliX n q)) = matId (2 ^ n) at h
  rwa [pauliX_dag] at h

theorem pauliZ_sq {n : Nat} (q : Fin n) :
    matMul (pauliZ n q : Mat R (2 ^ n)) (pauliZ n q) = matId (2 ^ n) := by
  have h := (pauliMat_unitary (R := R) (n := n)
    ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩ ⟨0, Nat.two_pow_pos n⟩).2
  change matMul (pauliZ n q) (matDag (pauliZ n q)) = matId (2 ^ n) at h
  rwa [pauliZ_dag] at h

theorem mapMat_pauliMat {S : Type v} [StarCommRing S] (f : StarRingHom R S)
    {n : Nat} (z x : Fin (2 ^ n)) :
    mapMat f (pauliMat n z x) = pauliMat n z x := by
  apply matExt; intro r c
  simp only [mapMat, pauliMat]
  split
  · exact f.map_signVal _
  · exact f.map_zero

theorem mapMat_pauliX {S : Type v} [StarCommRing S] (f : StarRingHom R S)
    {n : Nat} (q : Fin n) : mapMat f (pauliX n q) = pauliX n q :=
  mapMat_pauliMat f _ _

theorem mapMat_pauliZ {S : Type v} [StarCommRing S] (f : StarRingHom R S)
    {n : Nat} (q : Fin n) : mapMat f (pauliZ n q) = pauliZ n q :=
  mapMat_pauliMat f _ _

/-- Projective n-qubit Pauli group `C_1(n)`: `U = α • (Z^z X^x)` with `star α * α = 1`. -/
def IsPauliProj {n : Nat} (U : Mat R (2 ^ n)) : Prop :=
  ∃ (z x : Fin (2 ^ n)) (α : R), IsUnitScalar α ∧ U = matSmul α (pauliMat n z x)

/-- Exact 0-indexed Clifford hierarchy over `R`:
    `InCH 0 U` is `U ∈ C_1(n)` (projective Paulis),
    `InCH 1 U` is `U ∈ C_2(n)` (Clifford group),
    `InCH 2 U` is `U ∈ C_3(n)` (third level),
    `InCH k U` is `U ∈ C_{k+1}(n)`. -/
def InCH {n : Nat} : Nat → Mat R (2 ^ n) → Prop
  | 0, U => IsPauliProj U
  | k + 1, U => IsUnitary U ∧ ∀ P : Mat R (2 ^ n), IsPauliProj P → InCH k (matConj U P)

/-- 1-indexed Clifford hierarchy `C_k(n)` (`k ≥ 1`). -/
def InLevel {n : Nat} : Nat → Mat R (2 ^ n) → Prop
  | 0, _ => False
  | k + 1, U => InCH k U

/-- Infinite Clifford hierarchy `C_∞(n) = ⋃_{k ≥ 1} C_k(n)`. -/
def InCInf {n : Nat} (U : Mat R (2 ^ n)) : Prop :=
  ∃ k : Nat, InCH k U

theorem isPauliProj_pauliMat {n : Nat} (z x : Fin (2 ^ n)) :
    IsPauliProj (pauliMat n z x : Mat R (2 ^ n)) :=
  ⟨z, x, rone, isUnitScalar_one, (matSmul_one _).symm⟩

theorem isPauliProj_pauliX {n : Nat} (q : Fin n) :
    IsPauliProj (pauliX n q : Mat R (2 ^ n)) :=
  isPauliProj_pauliMat _ _

theorem isPauliProj_pauliZ {n : Nat} (q : Fin n) :
    IsPauliProj (pauliZ n q : Mat R (2 ^ n)) :=
  isPauliProj_pauliMat _ _

theorem isPauliProj_id {n : Nat} : IsPauliProj (matId (2 ^ n) : Mat R (2 ^ n)) := by
  rw [← pauliMat_zero]
  exact isPauliProj_pauliMat _ _

theorem isPauliProj_unitary {n : Nat} {U : Mat R (2 ^ n)} (h : IsPauliProj U) : IsUnitary U := by
  rcases h with ⟨z, x, α, hα, rfl⟩
  exact isUnitary_smul hα (pauliMat_unitary z x)

theorem isPauliProj_smul {n : Nat} {α : R} {U : Mat R (2 ^ n)}
    (hα : IsUnitScalar α) (hU : IsPauliProj U) : IsPauliProj (matSmul α U) := by
  rcases hU with ⟨z, x, β, hβ, rfl⟩
  exact ⟨z, x, rmul α β, isUnitScalar_mul hα hβ, matSmul_smul α β _⟩

theorem isPauliProj_neg {n : Nat} {U : Mat R (2 ^ n)} (hU : IsPauliProj U) :
    IsPauliProj (matNeg U) := by
  rw [matNeg_eq_smul]
  exact isPauliProj_smul (isUnitScalar_neg isUnitScalar_one) hU

theorem isPauliProj_mul {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : IsPauliProj A) (hB : IsPauliProj B) : IsPauliProj (matMul A B) := by
  rcases hA with ⟨z1, x1, α, hα, rfl⟩
  rcases hB with ⟨z2, x2, β, hβ, rfl⟩
  rw [matSmul_mul, matMul_smul, pauliMat_mul, matSmul_smul, matSmul_smul]
  exact ⟨finXor z1 z2, finXor x1 x2,
         rmul (rmul α β) (signVal (bitDot n z2.val x1.val)),
         isUnitScalar_mul (isUnitScalar_mul hα hβ) (isUnitScalar_signVal _),
         by rw [StarCommRing.mul_assoc]⟩

theorem isPauliProj_dag {n : Nat} {A : Mat R (2 ^ n)} (hA : IsPauliProj A) :
    IsPauliProj (matDag A) := by
  rcases hA with ⟨z, x, α, hα, rfl⟩
  rw [matDag_smul, pauliMat_dag, matSmul_smul]
  exact ⟨z, x, rmul (rstar α) (signVal (bitDot n z.val x.val)),
         isUnitScalar_mul (isUnitScalar_star hα) (isUnitScalar_signVal _), rfl⟩

theorem isPauliProj_comm {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : IsPauliProj A) (hB : IsPauliProj B) :
    matMul A B = matMul B A ∨ matMul A B = matNeg (matMul B A) := by
  rcases hA with ⟨z1, x1, α, _, rfl⟩
  rcases hB with ⟨z2, x2, β, _, rfl⟩
  rw [matSmul_mul, matMul_smul, matSmul_smul,
      matSmul_mul, matMul_smul, matSmul_smul,
      StarCommRing.mul_comm β α, pauliMat_comm z1 x1 z2 x2,
      matSmul_smul, StarCommRing.mul_comm (rmul α β), ← matSmul_smul]
  cases xor (bitDot n z2.val x1.val) (bitDot n z1.val x2.val)
  · left; rw [signVal_false, matSmul_one]
  · right; rw [signVal_true, ← matNeg_eq_smul]

theorem not_isPauliProj_of_two_nonzero_row0 {n : Nat} {U : Mat R (2 ^ n)}
    (c1 c2 : Fin (2 ^ n)) (hne : c1 ≠ c2)
    (h1 : U ⟨0, Nat.two_pow_pos n⟩ c1 ≠ rzero)
    (h2 : U ⟨0, Nat.two_pow_pos n⟩ c2 ≠ rzero) : ¬ IsPauliProj U := by
  intro ⟨z, x, α, _, hU⟩
  have h1' : (matSmul α (pauliMat n z x)) ⟨0, Nat.two_pow_pos n⟩ c1 ≠ rzero := by
    rw [← hU]; exact h1
  have h2' : (matSmul α (pauliMat n z x)) ⟨0, Nat.two_pow_pos n⟩ c2 ≠ rzero := by
    rw [← hU]; exact h2
  simp only [matSmul, pauliMat, finXor_zero_left] at h1' h2'
  have hc1 : c1 = x := by
    apply Classical.byContradiction
    intro h
    simp [h, rmul_zero] at h1'
  have hc2 : c2 = x := by
    apply Classical.byContradiction
    intro h
    simp [h, rmul_zero] at h2'
  exact hne (hc1.trans hc2.symm)

theorem pauliMat_eq_smul_id_iff {n : Nat} {z x : Fin (2 ^ n)} {α : R}
    (h : matSmul α (pauliMat n z x) = matId (2 ^ n)) :
    z = ⟨0, Nat.two_pow_pos n⟩ ∧ x = ⟨0, Nat.two_pow_pos n⟩ := by
  have hx : x = ⟨0, Nat.two_pow_pos n⟩ := by
    have h00 := congrFun (congrFun h ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
    simp only [matSmul, pauliMat, matId, finXor_zero_left, ↓reduceIte] at h00
    apply Classical.byContradiction
    intro hxne
    have hne : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ≠ x := fun heq => hxne heq.symm
    simp only [hne, ↓reduceIte, rmul_zero] at h00
    exact StarCommRing.one_ne_zero h00.symm
  subst hx
  have h00 := congrFun (congrFun h ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
  simp only [matSmul, pauliMat, matId, finXor_zero_right, bitDot_zero_right,
             signVal_false, ↓reduceIte, rmul_one] at h00
  subst h00
  refine ⟨?_, rfl⟩
  apply Fin.ext
  have hbit : ∀ q : Nat, q < n → ((z.val >>> q) &&& 1) = 0 := by
    intro q hq
    let rq : Fin (2 ^ n) := ⟨2 ^ q, Nat.pow_lt_pow_right (by decide) hq⟩
    have hrr := congrFun (congrFun h rq) rq
    simp only [matSmul, pauliMat, matId, finXor_zero_right, ↓reduceIte,
               StarCommRing.one_mul] at hrr
    have hb : bitDot n z.val rq.val = false := signVal_injective hrr
    rw [bitDot_comm, bitDot_pow2 n q z.val hq] at hb
    have hmod : (z.val >>> q) &&& 1 = (z.val >>> q) % 2 := Nat.and_one_is_mod _
    have hcases : (z.val >>> q) &&& 1 = 0 ∨ (z.val >>> q) &&& 1 = 1 := by omega
    rcases hcases with h0 | h1
    · exact h0
    · simp [h1] at hb
  have hzero : ∀ k (m : Nat), m < 2 ^ k → (∀ q, q < k → ((m >>> q) &&& 1) = 0) → m = 0 := by
    intro k
    induction k with
    | zero => intro m hm _; omega
    | succ k ih =>
      intro m hm hq
      have hm0 : m % 2 = 0 := by
        have := hq 0 (Nat.zero_lt_succ k)
        rwa [Nat.shiftRight_zero, Nat.and_one_is_mod] at this
      have hdiv : m / 2 = 0 := by
        apply ih (m / 2)
        · rw [Nat.pow_succ] at hm; omega
        · intro q hqk
          have := hq (q + 1) (Nat.succ_lt_succ hqk)
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul] at this
          rw [Nat.shiftRight_eq_div_pow]
          exact this
      omega
  exact hzero n z.val z.isLt hbit

theorem inCH_unitary {n : Nat} : ∀ k {U : Mat R (2 ^ n)}, InCH k U → IsUnitary U
  | 0, _, h => isPauliProj_unitary h
  | _ + 1, _, h => h.1

theorem inCH_smul {n : Nat} : ∀ k {α : R} {U : Mat R (2 ^ n)},
    IsUnitScalar α → InCH k U → InCH k (matSmul α U)
  | 0, _, _, hα, hU => isPauliProj_smul hα hU
  | _ + 1, α, U, hα, hU =>
    ⟨isUnitary_smul hα hU.1, fun P hP => by
      rw [matConj_smul_left hα]
      exact hU.2 P hP⟩

theorem inCH_neg {n : Nat} (k : Nat) {U : Mat R (2 ^ n)} (hU : InCH k U) :
    InCH k (matNeg U) := by
  rw [matNeg_eq_smul]
  exact inCH_smul k (isUnitScalar_neg isUnitScalar_one) hU

theorem inCH_succ_iff_pauliMat {n : Nat} (k : Nat) (U : Mat R (2 ^ n)) :
    InCH (k + 1) U ↔ IsUnitary U ∧ ∀ z x : Fin (2 ^ n), InCH k (matConj U (pauliMat n z x)) := by
  constructor
  · intro ⟨hU, h⟩
    exact ⟨hU, fun z x => h _ (isPauliProj_pauliMat z x)⟩
  · intro ⟨hU, h⟩
    refine ⟨hU, fun P hP => ?_⟩
    rcases hP with ⟨z, x, α, hα, rfl⟩
    rw [matConj_smul_right]
    exact inCH_smul k hα (h z x)

theorem inC2_id {n : Nat} : InCH 1 (matId (2 ^ n) : Mat R (2 ^ n)) := by
  refine ⟨isUnitary_id, fun P hP => ?_⟩
  rw [matConj, matDag_id, matId_mul, matMul_id]
  exact hP

theorem inC2_mul {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : InCH 1 A) (hB : InCH 1 B) : InCH 1 (matMul A B) := by
  refine ⟨isUnitary_mul hA.1 hB.1, fun P hP => ?_⟩
  rw [matConj_comp]
  exact hA.2 _ (hB.2 P hP)

/-- Finite pigeonhole principle: an injective map `f : Fin m → Fin m` is surjective. -/
private theorem fin_surj_of_inj {m : Nat} (f : Fin m → Fin m)
    (hinj : ∀ a b, f a = f b → a = b) : ∀ y : Fin m, ∃ x : Fin m, f x = y := by
  induction m with
  | zero => intro y; exact Fin.elim0 y
  | succ m ih =>
    intro y
    by_cases hy : y = f (Fin.last m)
    · exact ⟨Fin.last m, hy.symm⟩
    · let swap (z : Fin (m + 1)) : Fin (m + 1) :=
        if z = Fin.last m then f (Fin.last m)
        else if z = f (Fin.last m) then Fin.last m
        else z
      have hswap_inv : ∀ z, swap (swap z) = z := by
        intro z
        simp only [swap]
        by_cases h1 : z = Fin.last m
        · subst h1
          by_cases h2 : f (Fin.last m) = Fin.last m
          · simp [h2]
          · simp [h2]
        · by_cases h2 : z = f (Fin.last m)
          · subst h2; simp [h1]
          · simp [h1, h2]
      have hswap_inj : ∀ a b, swap a = swap b → a = b := by
        intro a b h
        have := congrArg swap h
        rwa [hswap_inv, hswap_inv] at this
      have hg_lt : ∀ i : Fin m, (swap (f i.castSucc)).val < m := by
        intro i
        have hne : f i.castSucc ≠ f (Fin.last m) := by
          intro heq
          have hi := hinj _ _ heq
          have hv := congrArg Fin.val hi
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          have := i.isLt; omega
        have hne_last : swap (f i.castSucc) ≠ Fin.last m := by
          intro heq
          have h1 : swap (swap (f i.castSucc)) = swap (Fin.last m) := congrArg swap heq
          rw [hswap_inv] at h1
          simp only [swap, ↓reduceIte] at h1
          exact hne h1
        have hlt := (swap (f i.castSucc)).isLt
        have hval : (swap (f i.castSucc)).val ≠ m := fun hv => hne_last (Fin.ext hv)
        omega
      let g (i : Fin m) : Fin m := ⟨(swap (f i.castSucc)).val, hg_lt i⟩
      have hginj : ∀ a b, g a = g b → a = b := by
        intro a b hab
        have hval : (g a).val = (g b).val := congrArg Fin.val hab
        simp only [g] at hval
        have h1 : swap (f a.castSucc) = swap (f b.castSucc) := Fin.ext hval
        have h2 := hinj _ _ (hswap_inj _ _ h1)
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      have hsy_lt : (swap y).val < m := by
        have hne_last : swap y ≠ Fin.last m := by
          intro heq
          have h1 : swap (swap y) = swap (Fin.last m) := congrArg swap heq
          rw [hswap_inv] at h1
          simp only [swap, ↓reduceIte] at h1
          exact hy h1
        have hlt := (swap y).isLt
        have hval : (swap y).val ≠ m := fun hv => hne_last (Fin.ext hv)
        omega
      obtain ⟨x, hx⟩ := ih g hginj ⟨(swap y).val, hsy_lt⟩
      refine ⟨x.castSucc, ?_⟩
      have h1 : swap (f x.castSucc) = swap y := Fin.ext (by simpa [g] using congrArg Fin.val hx)
      exact hswap_inj _ _ h1

/-- C_2(n) is closed under Hermitian adjoint (inversion) over EVERY `StarCommRing R`. -/
theorem inC2_dag {n : Nat} {U : Mat R (2 ^ n)} (hU : InCH 1 U) : InCH 1 (matDag U) := by
  rw [inCH_succ_iff_pauliMat]
  refine ⟨isUnitary_dag hU.1, fun z' x' => ?_⟩
  let N := 2 ^ n
  have hNpos : 0 < N := Nat.two_pow_pos n
  let dec (k : Fin (N * N)) : Fin N × Fin N :=
    (⟨k.val / N, Nat.div_lt_of_lt_mul k.isLt⟩, ⟨k.val % N, Nat.mod_lt k.val hNpos⟩)
  let enc (p : Fin N × Fin N) : Fin (N * N) :=
    ⟨p.1.val * N + p.2.val, by
      have h1 : (p.1.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N p.1.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 := p.2.isLt
      omega⟩
  have hdec_enc : ∀ p, dec (enc p) = p := by
    intro ⟨a, b⟩
    apply Prod.ext
    · apply Fin.ext
      simp only [dec, enc]
      rw [Nat.mul_comm, Nat.mul_add_div hNpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    · apply Fin.ext
      simp only [dec, enc]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have henc_dec : ∀ k, enc (dec k) = k := by
    intro k
    apply Fin.ext
    simp only [dec, enc]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k.val N
  have hex : ∀ k : Fin (N * N), ∃ m : Fin (N * N), ∃ α : R, IsUnitScalar α ∧
      matConj U (pauliMat n (dec k).1 (dec k).2) = matSmul α (pauliMat n (dec m).1 (dec m).2) := by
    intro k
    rcases hU.2 _ (isPauliProj_pauliMat (dec k).1 (dec k).2) with ⟨zm, xm, α, hα, heq⟩
    refine ⟨enc (zm, xm), α, hα, ?_⟩
    rw [hdec_enc]
    exact heq
  let f (k : Fin (N * N)) : Fin (N * N) := Classical.choose (hex k)
  have hf_spec : ∀ k, ∃ α : R, IsUnitScalar α ∧
      matConj U (pauliMat n (dec k).1 (dec k).2) = matSmul α (pauliMat n (dec (f k)).1 (dec (f k)).2) :=
    fun k => Classical.choose_spec (hex k)
  have hf_inj : ∀ k1 k2, f k1 = f k2 → k1 = k2 := by
    intro k1 k2 hfk
    rcases hf_spec k1 with ⟨α1, hα1, heq1⟩
    rcases hf_spec k2 with ⟨α2, hα2, heq2⟩
    rw [hfk] at heq1
    let P1 : Mat R (2 ^ n) := pauliMat n (dec k1).1 (dec k1).2
    let P2 : Mat R (2 ^ n) := pauliMat n (dec k2).1 (dec k2).2
    have hprod : matConj U (matMul P1 (matDag P2)) = matSmul (rmul α1 (rstar α2)) (matId (2 ^ n)) := by
      rw [matConj_mul hU.1, ← matConj_dag_eq, heq1, heq2, matDag_smul,
          matSmul_mul, matMul_smul, matSmul_smul, (pauliMat_unitary _ _).2]
    have hcancel := congrArg (matConj (matDag U)) hprod
    rw [matConj_dag_cancel hU.1, matConj_smul_right, matConj_id (isUnitary_dag hU.1)] at hcancel
    have hP12 : matMul P1 (matDag P2) =
        matSmul (rmul (signVal (bitDot n (dec k2).1.val (dec k2).2.val))
                      (signVal (bitDot n (dec k2).1.val (dec k1).2.val)))
                (pauliMat n (finXor (dec k1).1 (dec k2).1) (finXor (dec k1).2 (dec k2).2)) := by
      simp only [P1, P2, pauliMat_dag, matMul_smul, pauliMat_mul, matSmul_smul]
    rw [hP12] at hcancel
    let γ := rmul (rstar (rmul α1 (rstar α2)))
                  (rmul (signVal (bitDot n (dec k2).1.val (dec k2).2.val))
                        (signVal (bitDot n (dec k2).1.val (dec k1).2.val)))
    have hid : matSmul γ (pauliMat n (finXor (dec k1).1 (dec k2).1) (finXor (dec k1).2 (dec k2).2)) =
        matId (2 ^ n) := by
      have hsc := congrArg (matSmul (rstar (rmul α1 (rstar α2)))) hcancel
      rw [matSmul_smul, matSmul_smul] at hsc
      have hu : IsUnitScalar (rmul α1 (rstar α2)) := isUnitScalar_mul hα1 (isUnitScalar_star hα2)
      rw [hu, matSmul_one] at hsc
      exact hsc
    have ⟨hz, hx⟩ := pauliMat_eq_smul_id_iff hid
    have hz' : (dec k1).1 = (dec k2).1 := by
      have := (finXor_eq_iff (dec k1).1 (dec k2).1 ⟨0, Nat.two_pow_pos n⟩).mp hz
      rwa [finXor_zero_left] at this
    have hx' : (dec k1).2 = (dec k2).2 := by
      have := (finXor_eq_iff (dec k1).2 (dec k2).2 ⟨0, Nat.two_pow_pos n⟩).mp hx
      rwa [finXor_zero_left] at this
    have hdec_eq : dec k1 = dec k2 := Prod.ext hz' hx'
    rw [← henc_dec k1, ← henc_dec k2, hdec_eq]
  obtain ⟨k, hk⟩ := fin_surj_of_inj f hf_inj (enc (z', x'))
  rcases hf_spec k with ⟨α, hα, heq⟩
  rw [hk, hdec_enc] at heq
  have hinv := congrArg (matConj (matDag U)) heq
  rw [matConj_dag_cancel hU.1, matConj_smul_right] at hinv
  have hres := congrArg (matSmul (rstar α)) hinv
  rw [matSmul_smul, hα, matSmul_one] at hres
  exact ⟨(dec k).1, (dec k).2, rstar α, isUnitScalar_star hα, hres.symm⟩

theorem c1_sub_c2 {n : Nat} {P : Mat R (2 ^ n)} (hP : IsPauliProj P) : InCH 1 P :=
  ⟨isPauliProj_unitary hP, fun _ hQ =>
    isPauliProj_mul (isPauliProj_mul hP hQ) (isPauliProj_dag hP)⟩

theorem inCH_mono {n : Nat} : ∀ k {U : Mat R (2 ^ n)}, InCH k U → InCH (k + 1) U
  | 0, _, h => c1_sub_c2 h
  | k + 1, _, h => ⟨h.1, fun P hP => inCH_mono k (h.2 P hP)⟩

theorem inCH_mono_le {n : Nat} {k m : Nat} (hle : k ≤ m) {U : Mat R (2 ^ n)} (h : InCH k U) :
    InCH m U := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact h
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; exact h
    · exact inCH_mono m (ih (by omega))

/-- Clifford invariance of `C_{k+2}(n)` for all `k ≥ 0`. -/
theorem clifford_invariance {n : Nat} :
    ∀ k {C1 U C2 : Mat R (2 ^ n)},
      InCH 1 C1 → InCH (k + 1) U → InCH 1 C2 →
      InCH (k + 1) (matMul (matMul C1 U) C2)
  | 0, _, _, _, hC1, hU, hC2 => inC2_mul (inC2_mul hC1 hU) hC2
  | k + 1, C1, U, C2, hC1, hU, hC2 => by
    refine ⟨isUnitary_mul (isUnitary_mul hC1.1 hU.1) hC2.1, fun P hP => ?_⟩
    rw [matConj_comp, matConj_comp]
    have hP' : IsPauliProj (matConj C2 P) := hC2.2 P hP
    have hU' : InCH (k + 1) (matConj U (matConj C2 P)) := hU.2 _ hP'
    exact clifford_invariance k hC1 hU' (inC2_dag hC1)

theorem clifford_mul_left {n : Nat} (k : Nat) {C U : Mat R (2 ^ n)}
    (hC : InCH 1 C) (hU : InCH (k + 1) U) : InCH (k + 1) (matMul C U) := by
  have h := clifford_invariance k hC hU inC2_id
  rwa [matMul_id] at h

theorem clifford_mul_right {n : Nat} (k : Nat) {U C : Mat R (2 ^ n)}
    (hU : InCH (k + 1) U) (hC : InCH 1 C) : InCH (k + 1) (matMul U C) := by
  have h := clifford_invariance k inC2_id hU hC
  rwa [matId_mul] at h

/-- Helper: if `2^k ≤ m < 2^(k+1)`, then `m = (m % 2^k) ^^^ 2^k`. -/
private theorem split_top_bit {k m : Nat} (hge : 2 ^ k ≤ m) (hlt : m < 2 ^ (k + 1)) :
    m = (m % 2 ^ k) ^^^ 2 ^ k := by
  have hlt2 : m < 2 ^ k + 2 ^ k := by rw [Nat.pow_succ] at hlt; omega
  have hlo : m % 2 ^ k < 2 ^ k := Nat.mod_lt m (Nat.two_pow_pos k)
  have hmod : m % 2 ^ k = m - 2 ^ k := by
    have h1 : m = 2 ^ k + (m - 2 ^ k) := by omega
    conv => lhs; rw [h1]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hadd : m = m % 2 ^ k + 2 ^ k := by omega
  conv => lhs; rw [hadd]
  exact add_pow2_eq_xor k (m % 2 ^ k) hlo

/-- Any predicate closed under `matId` and `matMul` that holds on all `pauliZ` and `pauliX`
    conjugates holds on ALL `pauliMat n z x` conjugates. -/
theorem pauliMat_gen_induction {n : Nat} {U : Mat R (2 ^ n)} (hU : IsUnitary U)
    (S : Mat R (2 ^ n) → Prop)
    (hId : S (matId (2 ^ n)))
    (hMul : ∀ A B, S A → S B → S (matMul A B))
    (hX : ∀ q : Fin n, S (matConj U (pauliX n q)))
    (hZ : ∀ q : Fin n, S (matConj U (pauliZ n q))) :
    ∀ z x : Fin (2 ^ n), S (matConj U (pauliMat n z x)) := by
  have hZpart : ∀ k (hk : k ≤ n) (z : Nat) (hz : z < 2 ^ k),
      S (matConj U (pauliMat n ⟨z, Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hk)⟩
                             ⟨0, Nat.two_pow_pos n⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      have hz0 : z = 0 := by omega
      subst hz0
      rw [pauliMat_zero, matConj_id hU]
      exact hId
    | succ k ih =>
      intro hk z hz
      let zlo := z % 2 ^ k
      have hzlo : zlo < 2 ^ k := Nat.mod_lt z (Nat.two_pow_pos k)
      by_cases hhi : z < 2 ^ k
      · exact ih (by omega) z hhi
      · have hsub : z = zlo ^^^ 2 ^ k := split_top_bit (by omega) hz
        have hmul_z :
            (pauliMat n ⟨z, Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hk)⟩
                        ⟨0, Nat.two_pow_pos n⟩ : Mat R (2 ^ n)) =
            matMul (pauliMat n ⟨zlo, Nat.lt_of_lt_of_le hzlo (Nat.pow_le_pow_right (by decide) (by omega))⟩
                               ⟨0, Nat.two_pow_pos n⟩)
                   (pauliZ n ⟨k, by omega⟩) := by
          simp only [pauliZ, pauliMat_mul, bitDot_zero_right, signVal_false, matSmul_one]
          congr 1
          · apply Fin.ext; exact hsub
          · apply Fin.ext; exact (Nat.xor_self 0).symm
        rw [hmul_z, matConj_mul hU]
        exact hMul _ _ (ih (by omega) zlo hzlo) (hZ ⟨k, by omega⟩)
  have hXpart : ∀ k (hk : k ≤ n) (x : Nat) (hx : x < 2 ^ k),
      S (matConj U (pauliMat n ⟨0, Nat.two_pow_pos n⟩
                             ⟨x, Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk)⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      have hx0 : x = 0 := by omega
      subst hx0
      rw [pauliMat_zero, matConj_id hU]
      exact hId
    | succ k ih =>
      intro hk x hx
      let xlo := x % 2 ^ k
      have hxlo : xlo < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
      by_cases hhi : x < 2 ^ k
      · exact ih (by omega) x hhi
      · have hsub : x = xlo ^^^ 2 ^ k := split_top_bit (by omega) hx
        have hmul_x :
            (pauliMat n ⟨0, Nat.two_pow_pos n⟩
                        ⟨x, Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk)⟩ : Mat R (2 ^ n)) =
            matMul (pauliMat n ⟨0, Nat.two_pow_pos n⟩
                               ⟨xlo, Nat.lt_of_lt_of_le hxlo (Nat.pow_le_pow_right (by decide) (by omega))⟩)
                   (pauliX n ⟨k, by omega⟩) := by
          simp only [pauliX, pauliMat_mul, bitDot_zero_left, signVal_false, matSmul_one]
          congr 1
          · apply Fin.ext; exact (Nat.xor_self 0).symm
          · apply Fin.ext; exact hsub
        rw [hmul_x, matConj_mul hU]
        exact hMul _ _ (ih (by omega) xlo hxlo) (hX ⟨k, by omega⟩)
  intro z x
  have hzx : (pauliMat n z x : Mat R (2 ^ n)) =
      matMul (pauliMat n z ⟨0, Nat.two_pow_pos n⟩) (pauliMat n ⟨0, Nat.two_pow_pos n⟩ x) := by
    rw [pauliMat_mul, bitDot_zero_left, signVal_false, matSmul_one]
    congr 1
    · exact (finXor_zero_right z).symm
    · exact (finXor_zero_left x).symm
  rw [hzx, matConj_mul hU]
  exact hMul _ _ (hZpart n (Nat.le_refl n) z.val z.isLt) (hXpart n (Nat.le_refl n) x.val x.isLt)

/-- Generator sufficiency for C_2(n) (because C_1(n) is a group). -/
theorem inC2_of_generators {n : Nat} {U : Mat R (2 ^ n)} (hU : IsUnitary U)
    (hX : ∀ q : Fin n, IsPauliProj (matConj U (pauliX n q)))
    (hZ : ∀ q : Fin n, IsPauliProj (matConj U (pauliZ n q))) : InCH 1 U := by
  rw [inCH_succ_iff_pauliMat]
  exact ⟨hU, pauliMat_gen_induction hU IsPauliProj isPauliProj_id
    (fun _ _ => isPauliProj_mul) hX hZ⟩

/-- Generator sufficiency for C_3(n) (because C_2(n) is a group). -/
theorem inC3_of_generators {n : Nat} {U : Mat R (2 ^ n)} (hU : IsUnitary U)
    (hX : ∀ q : Fin n, InCH 1 (matConj U (pauliX n q)))
    (hZ : ∀ q : Fin n, InCH 1 (matConj U (pauliZ n q))) : InCH 2 U := by
  rw [inCH_succ_iff_pauliMat]
  exact ⟨hU, pauliMat_gen_induction hU (InCH 1) inC2_id
    (fun _ _ => inC2_mul) hX hZ⟩

-- ============================================================================
-- COMMUTATION CHARACTERIZATION OF C_1(n) & *-RING EMBEDDING INVARIANCE
-- ============================================================================

private def packBits {n : Nat} : (k : Nat) → (k ≤ n) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | k + 1, hk, f =>
      packBits k (by omega) f + if f ⟨k, hk⟩ then 2 ^ k else 0

/-- Exact phase-free characterization of `IsPauliProj U`:
    a unitary matrix `U ∈ U(2^n)` is a projective Pauli `α • Z^z X^x` if and only if
    `U g U† = ± g` for all 2n single-qubit Pauli generators `g ∈ {X_q, Z_q}`. -/
theorem isPauliProj_iff_comm_gens {n : Nat} {U : Mat R (2 ^ n)} (hU : IsUnitary U) :
    IsPauliProj U ↔
      (∀ q : Fin n,
        (matConj U (pauliX n q) = pauliX n q ∨ matConj U (pauliX n q) = matNeg (pauliX n q)) ∧
        (matConj U (pauliZ n q) = pauliZ n q ∨ matConj U (pauliZ n q) = matNeg (pauliZ n q))) := by
  constructor
  · intro ⟨z, x, α, hα, hUeq⟩ q
    subst hUeq
    rw [matConj_smul_left hα, matConj_smul_left hα]
    constructor
    · simp only [pauliX, pauliMat_conj_pauliMat]
      cases xor (bitDot n 0 x.val) (bitDot n z.val (2 ^ q.val))
      · left; rw [signVal_false, matSmul_one]
      · right; rw [signVal_true, ← matNeg_eq_smul]
    · simp only [pauliZ, pauliMat_conj_pauliMat]
      cases xor (bitDot n (2 ^ q.val) x.val) (bitDot n z.val 0)
      · left; rw [signVal_false, matSmul_one]
      · right; rw [signVal_true, ← matNeg_eq_smul]
  · intro hgens
    have hz_ex : ∀ q : Fin n, ∃ b : Bool,
        matConj U (pauliX n q) = matSmul (signVal b) (pauliX n q) := by
      intro q
      rcases (hgens q).1 with h | h
      · exact ⟨false, by rw [signVal_false, matSmul_one]; exact h⟩
      · exact ⟨true, by rw [signVal_true, ← matNeg_eq_smul]; exact h⟩
    have hx_ex : ∀ q : Fin n, ∃ b : Bool,
        matConj U (pauliZ n q) = matSmul (signVal b) (pauliZ n q) := by
      intro q
      rcases (hgens q).2 with h | h
      · exact ⟨false, by rw [signVal_false, matSmul_one]; exact h⟩
      · exact ⟨true, by rw [signVal_true, ← matNeg_eq_smul]; exact h⟩
    let zb (q : Fin n) : Bool := Classical.choose (hz_ex q)
    let xb (q : Fin n) : Bool := Classical.choose (hx_ex q)
    have hzb : ∀ q : Fin n, matConj U (pauliX n q) = matSmul (signVal (zb q)) (pauliX n q) :=
      fun q => Classical.choose_spec (hz_ex q)
    have hxb : ∀ q : Fin n, matConj U (pauliZ n q) = matSmul (signVal (xb q)) (pauliZ n q) :=
      fun q => Classical.choose_spec (hx_ex q)
    have hpack_lt : ∀ k (hk : k ≤ n) (f : Fin n → Bool), packBits k hk f < 2 ^ k := by
      intro k
      induction k with
      | zero => intro _ _; simp [packBits]
      | succ k ih =>
        intro hk f
        simp only [packBits, Nat.pow_succ]
        have h1 := ih (by omega) f
        split <;> omega
    have hpack_bit : ∀ k (hk : k ≤ n) (f : Fin n → Bool) (q : Fin n), q.val < k →
        (((packBits k hk f >>> q.val) &&& 1) == 1) = f q := by
      intro k
      induction k with
      | zero => intro _ _ _ hq; omega
      | succ k ih =>
        intro hk f q hq
        simp only [packBits]
        have hlo_lt := hpack_lt k (by omega) f
        by_cases hqk : q.val = k
        · have hqeq : q = ⟨k, hk⟩ := Fin.ext hqk
          subst hqeq
          rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
          split
          · rename_i htrue
            have hdiv : (packBits k (by omega) f + 2 ^ k) / 2 ^ k = 1 := by
              rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlo_lt]
            rw [hdiv, htrue]; rfl
          · rename_i hfalse
            rw [Nat.add_zero, Nat.div_eq_of_lt hlo_lt]
            cases hf : f ⟨k, hk⟩
            · rfl
            · exact absurd hf hfalse
        · have hqlt : q.val < k := by omega
          have hadd_bit : ∀ m : Nat, (((m + 2 ^ k) >>> q.val) &&& 1) = ((m >>> q.val) &&& 1) := by
            intro m
            obtain ⟨d, hd⟩ : ∃ d, k = q.val + (d + 1) := ⟨k - q.val - 1, by omega⟩
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
                Nat.and_one_is_mod, Nat.and_one_is_mod, hd, Nat.pow_add, Nat.pow_succ]
            have h1 : (m + 2 ^ q.val * (2 ^ d * 2)) / 2 ^ q.val = m / 2 ^ q.val + 2 ^ d * 2 := by
              rw [Nat.mul_comm (2 ^ q.val), Nat.add_mul_div_right _ _ (Nat.two_pow_pos q.val)]
            rw [h1]
            omega
          split
          · rw [hadd_bit, ih (by omega) f q hqlt]
          · rw [Nat.add_zero, ih (by omega) f q hqlt]
    let z : Fin (2 ^ n) := ⟨packBits n (Nat.le_refl n) zb, hpack_lt n (Nat.le_refl n) zb⟩
    let x : Fin (2 ^ n) := ⟨packBits n (Nat.le_refl n) xb, hpack_lt n (Nat.le_refl n) xb⟩
    let P : Mat R (2 ^ n) := pauliMat n z x
    let W : Mat R (2 ^ n) := matMul (matDag P) U
    have hW_unit : IsUnitary W := isUnitary_mul (isUnitary_dag (pauliMat_unitary z x)) hU
    have hWZ : ∀ q : Fin n, matMul W (pauliZ n q) = matMul (pauliZ n q) W := by
      intro q
      rw [← matConj_eq_iff_mul_eq hW_unit]
      simp only [W]
      rw [matConj_comp, hxb q, matConj_smul_right]
      simp only [P, pauliMat_dag, matConj_smul_left (isUnitScalar_signVal _),
                 pauliZ, pauliMat_conj_pauliMat, matSmul_smul,
                 bitDot_zero_right, Bool.xor_false, bitDot_pow2 n q.val x.val q.isLt]
      have hxbit : (((x.val >>> q.val) &&& 1) == 1) = xb q :=
        hpack_bit n (Nat.le_refl n) xb q q.isLt
      rw [hxbit, signVal_sq, matSmul_one]
    have hWX : ∀ q : Fin n, matMul W (pauliX n q) = matMul (pauliX n q) W := by
      intro q
      rw [← matConj_eq_iff_mul_eq hW_unit]
      simp only [W]
      rw [matConj_comp, hzb q, matConj_smul_right]
      simp only [P, pauliMat_dag, matConj_smul_left (isUnitScalar_signVal _),
                 pauliX, pauliMat_conj_pauliMat, matSmul_smul,
                 bitDot_zero_left, Bool.false_xor, bitDot_comm n z.val (2 ^ q.val),
                 bitDot_pow2 n q.val z.val q.isLt]
      have hzbit : (((z.val >>> q.val) &&& 1) == 1) = zb q :=
        hpack_bit n (Nat.le_refl n) zb q q.isLt
      rw [hzbit, signVal_sq, matSmul_one]
    have hW_diag : ∀ r c : Fin (2 ^ n), r ≠ c → W r c = rzero := by
      intro r c hne
      have hdiff : ∀ k (a b : Nat), a < 2 ^ k → b < 2 ^ k → a ≠ b →
          ∃ q, q < k ∧ ((a >>> q) &&& 1) ≠ ((b >>> q) &&& 1) := by
        intro k
        induction k with
        | zero => intro a b ha hb hne; omega
        | succ k ih =>
          intro a b ha hb hne
          by_cases h0 : a % 2 ≠ b % 2
          · exact ⟨0, Nat.zero_lt_succ k, by
              rw [Nat.shiftRight_zero, Nat.shiftRight_zero,
                  Nat.and_one_is_mod, Nat.and_one_is_mod]; exact h0⟩
          · have hdivne : a / 2 ≠ b / 2 := by omega
            have ha' : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
            have hb' : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
            obtain ⟨q, hqk, hqdiff⟩ := ih (a / 2) (b / 2) ha' hb' hdivne
            refine ⟨q + 1, Nat.succ_lt_succ hqk, ?_⟩
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ,
                Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hqdiff
            exact hqdiff
      obtain ⟨q, hqn, hqdiff⟩ := hdiff n r.val c.val r.isLt c.isLt (fun h => hne (Fin.ext h))
      have hrc := congrFun (congrFun (hWZ ⟨q, hqn⟩) r) c
      simp only [matMul, pauliZ, pauliMat, finXor_zero_right] at hrc
      rw [sumFin_single c, sumFin_single r] at hrc
      · simp only [↓reduceIte, bitDot_pow2 n q r.val hqn, bitDot_pow2 n q c.val hqn] at hrc
        have hr2 : (r.val >>> q) &&& 1 = 0 ∨ (r.val >>> q) &&& 1 = 1 := by
          rw [Nat.and_one_is_mod]; omega
        have hc2 : (c.val >>> q) &&& 1 = 0 ∨ (c.val >>> q) &&& 1 = 1 := by
          rw [Nat.and_one_is_mod]; omega
        rcases hr2 with hr2 | hr2 <;> rcases hc2 with hc2 | hc2
        · exact absurd (hr2.trans hc2.symm) hqdiff
        · rw [hr2, hc2] at hrc
          simp only [show (0 == 1) = false by decide, show (1 == 1) = true by decide,
                     signVal_false, signVal_true, rmul_neg_one, StarCommRing.one_mul] at hrc
          exact eq_zero_of_eq_neg hrc.symm
        · rw [hr2, hc2] at hrc
          simp only [show (0 == 1) = false by decide, show (1 == 1) = true by decide,
                     signVal_false, signVal_true, rmul_one, rneg_one_mul] at hrc
          exact eq_zero_of_eq_neg hrc
        · exact absurd (hr2.trans hc2.symm) hqdiff
      · intro k hk
        rw [if_neg hk, rzero_mul]
      · intro k hk
        rw [if_neg (Ne.symm hk), rmul_zero]
    have hW_flip : ∀ (q : Fin n) (r : Fin (2 ^ n)),
        W r r = W (finXor r ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩)
                  (finXor r ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩) := by
      intro q r
      let xq : Fin (2 ^ n) := ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩
      have hrx := congrFun (congrFun (hWX q) r) (finXor r xq)
      simp only [matMul, pauliX, pauliMat, bitDot_zero_left, signVal_false] at hrx
      rw [sumFin_single r, sumFin_single (finXor r xq)] at hrx
      · rw [if_pos rfl] at hrx
        rw [rmul_one, StarCommRing.one_mul] at hrx
        exact hrx
      · intro k hk
        rw [if_neg hk, rzero_mul]
      · intro k hk
        have hne : finXor r xq ≠ finXor k xq := by
          intro heq
          apply hk
          have := congrArg (fun a => finXor a xq) heq
          rw [finXor_cancel_right, finXor_cancel_right] at this
          exact this.symm
        rw [if_neg hne, rmul_zero]
    have hW_const : ∀ r : Fin (2 ^ n), W r r = W ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ := by
      have hstep : ∀ k (hk : k ≤ n) (r : Nat) (hr : r < 2 ^ k),
          W ⟨r, Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hk)⟩
            ⟨r, Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hk)⟩ =
          W ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ := by
        intro k
        induction k with
        | zero =>
          intro _ r hr
          have hr0 : r = 0 := by omega
          subst hr0; rfl
        | succ k ih =>
          intro hk r hr
          by_cases hlt : r < 2 ^ k
          · exact ih (by omega) r hlt
          · let rlo := r % 2 ^ k
            have hrlo : rlo < 2 ^ k := Nat.mod_lt r (Nat.two_pow_pos k)
            have hxor : r ^^^ 2 ^ k = rlo := by
              have hsplit := split_top_bit (by omega) hr
              rw [hsplit, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            have hf := hW_flip ⟨k, by omega⟩
              ⟨r, Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hk)⟩
            have hfeq : finXor ⟨r, Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hk)⟩
                               ⟨2 ^ k, Nat.pow_lt_pow_right (by decide) (by omega)⟩ =
                        ⟨rlo, Nat.lt_of_lt_of_le hrlo (Nat.pow_le_pow_right (by decide) (by omega))⟩ :=
              Fin.ext hxor
            rw [hfeq] at hf
            exact hf.trans (ih (by omega) rlo hrlo)
      intro r
      exact hstep n (Nat.le_refl n) r.val r.isLt
    let α : R := W ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩
    have hW_eq : W = matSmul α (matId (2 ^ n)) := by
      apply matExt; intro r c
      simp only [matSmul, matId]
      by_cases hrc : r = c
      · subst hrc; simp [rmul_one, hW_const r, α]
      · simp [hrc, rmul_zero, hW_diag r c hrc]
    have hα : IsUnitScalar α := by
      have h00 := congrFun (congrFun hW_unit.1 ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
      rw [hW_eq, matDag_smul, matDag_id, matSmul_mul, matMul_smul, matId_mul, matSmul_smul] at h00
      simp only [matSmul, matId, ↓reduceIte, rmul_one] at h00
      exact h00
    have hU_eq : U = matSmul α P := by
      have h1 : matMul P W = U := by
        change matMul P (matMul (matDag P) U) = U
        rw [← matMul_assoc, (pauliMat_unitary z x).2, matId_mul]
      rw [← h1, hW_eq, matMul_smul, matMul_id]
    exact ⟨z, x, α, hα, hU_eq⟩

/-- Exact invariance of the entire Clifford hierarchy under ANY injective *-ring embedding
    `f : StarRingHom R S` (e.g., `DZ8 ↪ ℂ` or `DZSqrt2 ↪ ℂ` with continuous U(1) phases). -/
theorem inCH_iff_of_starRingHom_injective {S : Type v} [StarCommRing S]
    (f : StarRingHom R S) (hf : ∀ a b, f.toFun a = f.toFun b → a = b) {n : Nat} :
    ∀ k (U : Mat R (2 ^ n)), InCH k (mapMat f U) ↔ InCH k U
  | 0, U => by
    change IsPauliProj (mapMat f U) ↔ IsPauliProj U
    constructor
    · intro h
      have hU_S : IsUnitary (mapMat f U) := isPauliProj_unitary h
      have hU_R : IsUnitary U := (isUnitary_mapMat_iff f hf U).mp hU_S
      rw [isPauliProj_iff_comm_gens hU_R]
      have hgens := (isPauliProj_iff_comm_gens hU_S).mp h
      intro q
      constructor
      · rcases (hgens q).1 with h1 | h1
        · left
          rw [← mapMat_pauliX f q, ← mapMat_conj] at h1
          exact mapMat_injective f hf h1
        · right
          rw [← mapMat_pauliX f q, ← mapMat_conj, ← mapMat_neg] at h1
          exact mapMat_injective f hf h1
      · rcases (hgens q).2 with h1 | h1
        · left
          rw [← mapMat_pauliZ f q, ← mapMat_conj] at h1
          exact mapMat_injective f hf h1
        · right
          rw [← mapMat_pauliZ f q, ← mapMat_conj, ← mapMat_neg] at h1
          exact mapMat_injective f hf h1
    · intro ⟨z, x, α, hα, hU⟩
      refine ⟨z, x, f.toFun α, ?_, ?_⟩
      · simp only [IsUnitScalar]
        rw [← f.map_star, ← f.map_mul, hα, f.map_one]
      · rw [hU, mapMat_smul, mapMat_pauliMat]
  | k + 1, U => by
    rw [inCH_succ_iff_pauliMat, inCH_succ_iff_pauliMat, isUnitary_mapMat_iff f hf U]
    constructor
    · intro ⟨hU, h⟩
      refine ⟨hU, fun z x => ?_⟩
      have hzx := h z x
      rw [← mapMat_pauliMat f z x, ← mapMat_conj] at hzx
      exact (inCH_iff_of_starRingHom_injective f hf k _).mp hzx
    · intro ⟨hU, h⟩
      refine ⟨hU, fun z x => ?_⟩
      rw [← mapMat_pauliMat f z x, ← mapMat_conj]
      exact (inCH_iff_of_starRingHom_injective f hf k _).mpr (h z x)

theorem inCInf_iff_of_starRingHom_injective {S : Type v} [StarCommRing S]
    (f : StarRingHom R S) (hf : ∀ a b, f.toFun a = f.toFun b → a = b) {n : Nat}
    (U : Mat R (2 ^ n)) : InCInf (mapMat f U) ↔ InCInf U := by
  constructor
  · intro ⟨k, hk⟩; exact ⟨k, (inCH_iff_of_starRingHom_injective f hf k U).mp hk⟩
  · intro ⟨k, hk⟩; exact ⟨k, (inCH_iff_of_starRingHom_injective f hf k U).mpr hk⟩

-- ============================================================================
-- SECTION 5: INFINITE CLIFFORD HIERARCHY ESCAPE THEOREMS
-- ============================================================================

/-- General Iterated Pauli-Conjugation Escape Theorem:
    If `R_seq (m + 1) = matConj (R_seq m) P` for a projective Pauli `P`, and `R_seq m ∉ C_1(n)`
    for every `m ≥ 1`, then `R_seq 0 ∉ C_k(n)` for EVERY `k ≥ 1` (so `R_seq 0 ∉ C_∞(n)`). -/
theorem not_in_C_inf_of_orbit {n : Nat} {P : Mat R (2 ^ n)} (hP : IsPauliProj P)
    (R_seq : Nat → Mat R (2 ^ n))
    (hstep : ∀ m : Nat, R_seq (m + 1) = matConj (R_seq m) P)
    (hnotP : ∀ m : Nat, 1 ≤ m → ¬ IsPauliProj (R_seq m)) :
    ∀ k : Nat, ¬ InCH k (R_seq 0) := by
  have hshift : ∀ k : Nat, ∀ m : Nat, ¬ InCH k (R_seq (m + 1)) := by
    intro k
    induction k with
    | zero =>
      intro m
      exact hnotP (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    | succ k ih =>
      intro m hmem
      have hnext : InCH k (matConj (R_seq (m + 1)) P) := hmem.2 P hP
      rw [← hstep (m + 1)] at hnext
      exact ih (m + 1) hnext
  intro k hmem
  have hmem1 : InCH (k + 1) (R_seq 0) := inCH_mono k hmem
  have h1 : InCH k (matConj (R_seq 0) P) := hmem1.2 P hP
  rw [← hstep 0] at h1
  exact hshift k 0 h1

/-- If `V P0 V† ∉ C_k(n)` for all `k`, then `V ∉ C_k(n)` for all `k` (hence `V ∉ C_∞(n)`). -/
theorem not_in_C_inf_of_conj {n : Nat} {V P0 : Mat R (2 ^ n)} (hP0 : IsPauliProj P0)
    (hnot : ∀ k : Nat, ¬ InCH k (matConj V P0)) : ∀ k : Nat, ¬ InCH k V := by
  intro k hV
  have hV1 : InCH (k + 1) V := inCH_mono k hV
  exact hnot k (hV1.2 P0 hP0)

/-- Exact 2-Cycle Escape Corollary:
    If `R0 = V P0 V†`, `R1 = R0 P1 R0†`, `R2 = R1 P1 R1†`, `R1 = R2 P1 R2†`, and neither
    `R1` nor `R2` is a projective Pauli, then `R0 ∉ C_∞(n)` and `V ∉ C_∞(n)`. -/
theorem not_in_C_inf_of_two_cycle {n : Nat} {V P0 P1 R0 R1 R2 : Mat R (2 ^ n)}
    (hP0 : IsPauliProj P0) (hP1 : IsPauliProj P1)
    (hR0 : R0 = matConj V P0)
    (h01 : R1 = matConj R0 P1)
    (h12 : R2 = matConj R1 P1)
    (h21 : R1 = matConj R2 P1)
    (hnot1 : ¬ IsPauliProj R1)
    (hnot2 : ¬ IsPauliProj R2) :
    (∀ k : Nat, ¬ InCH k R0) ∧ (∀ k : Nat, ¬ InCH k V) := by
  let R_seq : Nat → Mat R (2 ^ n)
    | 0 => R0
    | m + 1 => if m % 2 = 0 then R1 else R2
  have hstep : ∀ m : Nat, R_seq (m + 1) = matConj (R_seq m) P1 := by
    intro m
    cases m with
    | zero =>
      simp only [R_seq, Nat.zero_mod, ↓reduceIte]
      exact h01
    | succ m =>
      simp only [R_seq]
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hm, hm1, ↓reduceIte]
        exact h12
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, hm1, ↓reduceIte]
        exact h21
  have hnotP : ∀ m : Nat, 1 ≤ m → ¬ IsPauliProj (R_seq m) := by
    intro m hm
    cases m with
    | zero => omega
    | succ m =>
      simp only [R_seq]
      split
      · exact hnot1
      · exact hnot2
  have hR0_not : ∀ k : Nat, ¬ InCH k R0 := not_in_C_inf_of_orbit hP1 R_seq hstep hnotP
  refine ⟨hR0_not, not_in_C_inf_of_conj hP0 ?_⟩
  rw [← hR0]
  exact hR0_not

-- ============================================================================
-- SECTION 6: BLOCK-MATRIX CONSTRUCTIONS & LEVEL-3 STRUCTURAL LEMMAS
-- ============================================================================

private def loIdx {n : Nat} (i : Fin (2 ^ (n + 1))) : Fin (2 ^ n) :=
  ⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩

private def hiBit {n : Nat} (i : Fin (2 ^ (n + 1))) : Bool :=
  2 ^ n ≤ i.val

/-- Block-diagonal matrix `|0⟩⟨0| ⊗ A + |1⟩⟨1| ⊗ B` (control on MSB qubit `n`). -/
def blkDiag {n : Nat} (A B : Mat R (2 ^ n)) : Mat R (2 ^ (n + 1)) :=
  fun i j =>
    if hiBit i = hiBit j then
      if hiBit i then B (loIdx i) (loIdx j) else A (loIdx i) (loIdx j)
    else rzero

/-- Block-antidiagonal matrix `|0⟩⟨1| ⊗ A + |1⟩⟨0| ⊗ B` (control on MSB qubit `n`). -/
def blkAntidiag {n : Nat} (A B : Mat R (2 ^ n)) : Mat R (2 ^ (n + 1)) :=
  fun i j =>
    if hiBit i ≠ hiBit j then
      if hiBit i then B (loIdx i) (loIdx j) else A (loIdx i) (loIdx j)
    else rzero

/-- Tensor with identity on the MSB qubit: `I_2 ⊗ U = blkDiag U U`. -/
def kronId {n : Nat} (U : Mat R (2 ^ n)) : Mat R (2 ^ (n + 1)) := blkDiag U U

/-- Controlled gate on the MSB qubit: `ctrl_hi(W) = blkDiag I W`. -/
def ctrlHi {n : Nat} (W : Mat R (2 ^ n)) : Mat R (2 ^ (n + 1)) := blkDiag (matId (2 ^ n)) W

/-- 2-control block-diagonal matrix `diag(A, B, C, D)` on MSB qubits `(n+1, n)`. -/
def blkDiag4 {n : Nat} (A B C D : Mat R (2 ^ n)) : Mat R (2 ^ (n + 2)) :=
  blkDiag (blkDiag A B) (blkDiag C D)

/-- MSB Pauli `X_n` and `Z_n` on `n + 1` qubits. -/
def pauliHiX (n : Nat) : Mat R (2 ^ (n + 1)) := pauliX (n + 1) ⟨n, Nat.lt_succ_self n⟩
def pauliHiZ (n : Nat) : Mat R (2 ^ (n + 1)) := pauliZ (n + 1) ⟨n, Nat.lt_succ_self n⟩

private theorem hiBit_lo {n : Nat} (k : Fin (2 ^ n)) :
    hiBit (⟨k.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (n + 1))) = false := by
  simp only [hiBit, decide_eq_false_iff_not]
  have := k.isLt; omega

private theorem hiBit_hi {n : Nat} (k : Fin (2 ^ n)) :
    hiBit (⟨2 ^ n + k.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (n + 1))) = true := by
  simp only [hiBit, decide_eq_true_eq]
  omega

private theorem loIdx_lo {n : Nat} (k : Fin (2 ^ n)) :
    loIdx (⟨k.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (n + 1))) = k := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt k.isLt

private theorem loIdx_hi {n : Nat} (k : Fin (2 ^ n)) :
    loIdx (⟨2 ^ n + k.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (n + 1))) = k := by
  apply Fin.ext
  simp only [loIdx]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]

private theorem val_split_hi {n : Nat} (i : Fin (2 ^ (n + 1))) :
    i.val = (if 2 ^ n ≤ i.val then 2 ^ n else 0) + (loIdx i).val := by
  have hi : i.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.isLt
  simp only [loIdx]
  by_cases h : 2 ^ n ≤ i.val
  · simp only [h, ↓reduceIte]
    have hsub : i.val = 2 ^ n + (i.val - 2 ^ n) := by omega
    conv => rhs; rw [hsub]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [h, ↓reduceIte, Nat.zero_add]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem eq_of_hi_lo {n : Nat} {i j : Fin (2 ^ (n + 1))}
    (hhi : hiBit i = hiBit j) (hlo : loIdx i = loIdx j) : i = j := by
  apply Fin.ext
  rw [val_split_hi i, val_split_hi j, congrArg Fin.val hlo]
  simp only [hiBit, decide_eq_decide] at hhi
  by_cases h1 : 2 ^ n ≤ i.val
  · simp [h1, hhi.mp h1]
  · simp [h1, show ¬ 2 ^ n ≤ j.val from fun h2 => h1 (hhi.mpr h2)]

theorem blkDiag_id {n : Nat} :
    blkDiag (matId (2 ^ n) : Mat R (2 ^ n)) (matId (2 ^ n)) = matId (2 ^ (n + 1)) := by
  apply matExt; intro i j
  simp only [blkDiag, matId]
  by_cases hhi : hiBit i = hiBit j
  · simp only [hhi, ↓reduceIte]
    have hiff : loIdx i = loIdx j ↔ i = j :=
      ⟨fun hlo => eq_of_hi_lo hhi hlo, fun hij => by subst hij; rfl⟩
    cases hiBit i <;> simp [hiff]
  · simp only [hhi, ↓reduceIte]
    have hne : i ≠ j := fun h => hhi (by rw [h])
    simp [hne]

theorem blkDiag_mul {n : Nat} (A B C D : Mat R (2 ^ n)) :
    matMul (blkDiag A B) (blkDiag C D) = blkDiag (matMul A C) (matMul B D) := by
  apply matExt; intro i j
  simp only [matMul]
  rw [sumFin_split_hi]
  simp only [blkDiag, hiBit_lo, hiBit_hi, loIdx_lo, loIdx_hi]
  cases hi : hiBit i <;> cases hj : hiBit j <;>
    simp [matMul, rmul_zero, rzero_mul, sumFin_zero, radd_zero, StarCommRing.zero_add]

theorem blkDiag_dag {n : Nat} (A B : Mat R (2 ^ n)) :
    matDag (blkDiag A B) = blkDiag (matDag A) (matDag B) := by
  apply matExt; intro i j
  simp only [matDag, blkDiag]
  by_cases h : hiBit i = hiBit j
  · rw [if_pos h.symm, if_pos h, h]
    cases hiBit j <;> rfl
  · rw [if_neg (Ne.symm h), if_neg h, StarCommRing.star_zero]

theorem blkDiag_smul {n : Nat} (c : R) (A B : Mat R (2 ^ n)) :
    matSmul c (blkDiag A B) = blkDiag (matSmul c A) (matSmul c B) := by
  apply matExt; intro i j
  simp only [matSmul, blkDiag]
  by_cases h : hiBit i = hiBit j
  · rw [if_pos h, if_pos h]
    cases hiBit i <;> rfl
  · rw [if_neg h, if_neg h, rmul_zero]

theorem blkDiag_neg {n : Nat} (A B : Mat R (2 ^ n)) :
    matNeg (blkDiag A B) = blkDiag (matNeg A) (matNeg B) := by
  rw [matNeg_eq_smul, blkDiag_smul, ← matNeg_eq_smul, ← matNeg_eq_smul]

theorem blkDiag_unitary {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : IsUnitary A) (hB : IsUnitary B) : IsUnitary (blkDiag A B) :=
  ⟨by rw [blkDiag_dag, blkDiag_mul, hA.1, hB.1, blkDiag_id],
   by rw [blkDiag_dag, blkDiag_mul, hA.2, hB.2, blkDiag_id]⟩

theorem pauliHiX_eq_blkAntidiag {n : Nat} :
    (pauliHiX n : Mat R (2 ^ (n + 1))) = blkAntidiag (matId (2 ^ n)) (matId (2 ^ n)) := by
  apply matExt; intro i j
  simp only [pauliHiX, pauliX, pauliMat, blkAntidiag, matId, bitDot_zero_left, signVal_false]
  have hflip : ∀ a : Fin (2 ^ (n + 1)),
      (finXor a ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩).val =
      if 2 ^ n ≤ a.val then a.val - 2 ^ n else a.val + 2 ^ n := by
    intro a
    simp only [finXor]
    have ha : a.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using a.isLt
    by_cases h : 2 ^ n ≤ a.val
    · rw [if_pos h]
      have hsplit := split_top_bit h a.isLt
      have hmod : a.val % 2 ^ n = a.val - 2 ^ n := by
        have h1 : a.val = 2 ^ n + (a.val - 2 ^ n) := by omega
        conv => lhs; rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      conv => lhs; rw [hsplit]
      rw [hmod, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · rw [if_neg h]
      exact (add_pow2_eq_xor n a.val (by omega)).symm
  have hiff : (j = finXor i ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩) ↔
      (hiBit i ≠ hiBit j ∧ loIdx i = loIdx j) := by
    have hi : i.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.isLt
    have hj : j.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using j.isLt
    constructor
    · intro heq
      have hv := congrArg Fin.val heq
      rw [hflip i] at hv
      by_cases h : 2 ^ n ≤ i.val
      · simp only [h, ↓reduceIte] at hv
        have hjlt : j.val < 2 ^ n := by omega
        constructor
        · simp [hiBit, h, show ¬ 2 ^ n ≤ j.val by omega]
        · apply Fin.ext; simp only [loIdx]
          rw [Nat.mod_eq_of_lt hjlt]
          have : i.val = 2 ^ n + (i.val - 2 ^ n) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [h, ↓reduceIte] at hv
        have hjge : 2 ^ n ≤ j.val := by omega
        constructor
        · simp [hiBit, h, hjge]
        · apply Fin.ext; simp only [loIdx]
          rw [hv, Nat.add_comm i.val (2 ^ n), Nat.add_mod_left]
    · intro ⟨hneq, hlo⟩
      apply Fin.ext
      rw [hflip i]
      have hloV := congrArg Fin.val hlo
      simp only [loIdx] at hloV
      by_cases h : 2 ^ n ≤ i.val
      · simp only [h, ↓reduceIte]
        have hjnot : ¬ 2 ^ n ≤ j.val := by
          intro hjge; apply hneq; simp [hiBit, h, hjge]
        have h1 : i.val = 2 ^ n + (i.val - 2 ^ n) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (show j.val < 2 ^ n by omega)] at hloV
        omega
      · simp only [h, ↓reduceIte]
        have hjge : 2 ^ n ≤ j.val := by
          apply Classical.byContradiction
          intro hjnot; apply hneq; simp [hiBit, h, hjnot]
        have h2 : j.val = 2 ^ n + (j.val - 2 ^ n) := by omega
        have hmodj : j.val % 2 ^ n = j.val - 2 ^ n := by
          conv => lhs; rw [h2]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hmodi : i.val % 2 ^ n = i.val := Nat.mod_eq_of_lt (by omega)
        omega
  by_cases h1 : hiBit i ≠ hiBit j
  · rw [if_pos h1]
    by_cases h2 : loIdx i = loIdx j
    · have h3 := hiff.mpr ⟨h1, h2⟩
      rw [if_pos h3]
      cases hiBit i <;> simp [h2]
    · have h3 : j ≠ finXor i ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩ :=
        fun h => h2 (hiff.mp h).2
      rw [if_neg h3]
      cases hiBit i <;> simp [h2]
  · rw [if_neg h1]
    have h3 : j ≠ finXor i ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩ :=
      fun h => h1 (hiff.mp h).1
    rw [if_neg h3]

theorem pauliHiZ_eq_blkDiag {n : Nat} :
    (pauliHiZ n : Mat R (2 ^ (n + 1))) = blkDiag (matId (2 ^ n)) (matNeg (matId (2 ^ n))) := by
  apply matExt; intro i j
  simp only [pauliHiZ, pauliZ, pauliMat, blkDiag, matId, matNeg, finXor_zero_right]
  have hbit : bitDot (n + 1) (2 ^ n) i.val = hiBit i := by
    rw [bitDot_pow2 (n + 1) n i.val (Nat.lt_succ_self n)]
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hi : i.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.isLt
    by_cases h : 2 ^ n ≤ i.val
    · have hdiv : i.val / 2 ^ n = 1 := by
        have h1 : i.val = 1 * 2 ^ n + (i.val - 2 ^ n) := by omega
        rw [h1, Nat.mul_comm 1, Nat.mul_add_div (Nat.two_pow_pos n),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
      simp [hiBit, h, hdiv]
    · have hdiv : i.val / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
      simp [hiBit, h, hdiv]
  rw [hbit]
  by_cases hhi : hiBit i = hiBit j
  · simp only [hhi, ↓reduceIte]
    have hiff : loIdx i = loIdx j ↔ j = i :=
      ⟨fun hlo => (eq_of_hi_lo hhi hlo).symm, fun hji => by subst hji; rfl⟩
    cases hi : hiBit j
    · simp only [signVal, Bool.false_eq_true, ↓reduceIte]
      by_cases hlo : loIdx i = loIdx j
      · rw [if_pos (hiff.mp hlo), if_pos hlo]
      · rw [if_neg (fun h => hlo (hiff.mpr h)), if_neg hlo]
    · simp only [signVal, ↓reduceIte]
      by_cases hlo : loIdx i = loIdx j
      · rw [if_pos (hiff.mp hlo), if_pos hlo]
      · rw [if_neg (fun h => hlo (hiff.mpr h)), if_neg hlo, rneg_zero]
  · simp only [hhi, ↓reduceIte]
    have hne : j ≠ i := fun h => hhi (by rw [h])
    simp only [hne, ↓reduceIte]

theorem pauliMat_kronId {n : Nat} (z x : Fin (2 ^ n)) :
    kronId (pauliMat n z x : Mat R (2 ^ n)) =
      pauliMat (n + 1) ⟨z.val, by rw [Nat.pow_succ]; have := z.isLt; omega⟩
                       ⟨x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩ := by
  apply matExt; intro i j
  simp only [kronId, blkDiag, pauliMat]
  have hbit : bitDot (n + 1) z.val i.val = bitDot n z.val (loIdx i).val := by
    simp only [bitDot]
    have hz0 : (z.val >>> n) &&& 1 = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt z.isLt]; rfl
    rw [hz0]
    simp only [show (0 == 1) = false by decide, Bool.false_and, Bool.xor_false]
    apply bitDot_congr_low n z.val z.val i.val (i.val % 2 ^ n) rfl
    exact (Nat.mod_mod i.val (2 ^ n)).symm
  rw [hbit]
  have hxor_split :
      (j = finXor i ⟨x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩) ↔
      (hiBit i = hiBit j ∧ loIdx j = finXor (loIdx i) x) := by
    have hi : i.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using i.isLt
    have hj : j.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using j.isLt
    have hx := x.isLt
    have hlo_lt : (i.val % 2 ^ n) ^^^ x.val < 2 ^ n :=
      Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos n)) hx
    have hval : i.val ^^^ x.val = (if 2 ^ n ≤ i.val then 2 ^ n else 0) + ((i.val % 2 ^ n) ^^^ x.val) := by
      by_cases h : 2 ^ n ≤ i.val
      · simp only [h, ↓reduceIte]
        have hi_split : i.val = (i.val % 2 ^ n) ^^^ 2 ^ n := split_top_bit h i.isLt
        have hxor_rearr : i.val ^^^ x.val = ((i.val % 2 ^ n) ^^^ x.val) ^^^ 2 ^ n := by
          conv => lhs; rw [hi_split]
          rw [Nat.xor_assoc, Nat.xor_comm (2 ^ n) x.val, ← Nat.xor_assoc]
        rw [hxor_rearr, ← add_pow2_eq_xor n ((i.val % 2 ^ n) ^^^ x.val) hlo_lt, Nat.add_comm]
      · simp only [h, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (show i.val < 2 ^ n by omega)]
    constructor
    · intro heq
      have hv := congrArg Fin.val heq
      simp only [finXor] at hv
      rw [hval] at hv
      constructor
      · simp only [hiBit, decide_eq_decide]
        by_cases h : 2 ^ n ≤ i.val
        · simp only [h, ↓reduceIte] at hv; omega
        · simp only [h, ↓reduceIte, Nat.zero_add] at hv; omega
      · apply Fin.ext
        simp only [loIdx, finXor]
        rw [hv]
        by_cases h : 2 ^ n ≤ i.val
        · simp only [h, ↓reduceIte, Nat.add_mod_left, Nat.mod_eq_of_lt hlo_lt]
        · simp only [h, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hlo_lt]
    · intro ⟨hhi, hlo⟩
      apply Fin.ext
      simp only [finXor]
      rw [hval, val_split_hi j]
      have hloV : (loIdx j).val = (i.val % 2 ^ n) ^^^ x.val := congrArg Fin.val hlo
      rw [hloV]
      simp only [hiBit, decide_eq_decide] at hhi
      by_cases h : 2 ^ n ≤ i.val
      · simp [h, hhi.mp h]
      · simp [h, show ¬ 2 ^ n ≤ j.val from fun h2 => h (hhi.mpr h2)]
  by_cases hhi : hiBit i = hiBit j
  · rw [if_pos hhi]
    by_cases hlo : loIdx j = finXor (loIdx i) x
    · have hfull := hxor_split.mpr ⟨hhi, hlo⟩
      rw [if_pos hfull]
      cases hiBit i <;> simp [hlo]
    · have hfull : j ≠ finXor i ⟨x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩ :=
        fun h => hlo (hxor_split.mp h).2
      rw [if_neg hfull]
      cases hiBit i <;> simp [hlo]
  · rw [if_neg hhi]
    have hfull : j ≠ finXor i ⟨x.val, by rw [Nat.pow_succ]; have := x.isLt; omega⟩ :=
      fun h => hhi (hxor_split.mp h).1
    rw [if_neg hfull]

theorem pauliX_succ_lt {n : Nat} (q : Fin n) :
    (pauliX (n + 1) ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ : Mat R (2 ^ (n + 1))) =
      kronId (pauliX n q) := by
  simp only [pauliX]
  exact (pauliMat_kronId (R := R) ⟨0, Nat.two_pow_pos n⟩
    ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩).symm

theorem pauliZ_succ_lt {n : Nat} (q : Fin n) :
    (pauliZ (n + 1) ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ : Mat R (2 ^ (n + 1))) =
      kronId (pauliZ n q) := by
  simp only [pauliZ]
  exact (pauliMat_kronId (R := R) ⟨2 ^ q.val, Nat.pow_lt_pow_right (by decide) q.isLt⟩
    ⟨0, Nat.two_pow_pos n⟩).symm

theorem blkAntidiag_eq_hiX_mul_blkDiag {n : Nat} (A B : Mat R (2 ^ n)) :
    blkAntidiag A B = matMul (pauliHiX n) (blkDiag B A) := by
  apply matExt; intro i j
  rw [pauliHiX_eq_blkAntidiag]
  simp only [matMul]
  rw [sumFin_split_hi]
  simp only [blkAntidiag, blkDiag, matId, hiBit_lo, hiBit_hi, loIdx_lo, loIdx_hi]
  cases hi : hiBit i <;> cases hj : hiBit j <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_false_eq_true, not_true_eq_false,
               ↓reduceIte, rmul_zero, rzero_mul, sumFin_zero, radd_zero, StarCommRing.zero_add]
  · rw [sumFin_single (loIdx i)]
    · simp [StarCommRing.one_mul]
    · intro k hk; simp [Ne.symm hk, rzero_mul]
  · rw [sumFin_single (loIdx i)]
    · simp [StarCommRing.one_mul]
    · intro k hk; simp [Ne.symm hk, rzero_mul]

theorem blkDiag_mul_hiX {n : Nat} (A B : Mat R (2 ^ n)) :
    matMul (blkDiag A B) (pauliHiX n) = blkAntidiag A B := by
  apply matExt; intro i j
  rw [pauliHiX_eq_blkAntidiag]
  simp only [matMul]
  rw [sumFin_split_hi]
  simp only [blkAntidiag, blkDiag, matId, hiBit_lo, hiBit_hi, loIdx_lo, loIdx_hi]
  cases hi : hiBit i <;> cases hj : hiBit j <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_false_eq_true, not_true_eq_false,
               ↓reduceIte, rmul_zero, rzero_mul, sumFin_zero, radd_zero, StarCommRing.zero_add]
  · rw [sumFin_single (loIdx j)]
    · simp [rmul_one]
    · intro k hk; simp [hk, rmul_zero]
  · rw [sumFin_single (loIdx j)]
    · simp [rmul_one]
    · intro k hk; simp [hk, rmul_zero]

theorem blkDiag_conj_hiX {n : Nat} (A B : Mat R (2 ^ n)) :
    matConj (blkDiag A B) (pauliHiX n) =
      matMul (pauliHiX n) (blkDiag (matMul B (matDag A)) (matMul A (matDag B))) := by
  rw [matConj, blkDiag_dag, blkDiag_mul_hiX, blkAntidiag_eq_hiX_mul_blkDiag,
      matMul_assoc, blkDiag_mul]

theorem blkDiag_conj_hiZ {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : IsUnitary A) (hB : IsUnitary B) :
    matConj (blkDiag A B) (pauliHiZ n) = pauliHiZ n := by
  rw [matConj, pauliHiZ_eq_blkDiag, blkDiag_dag, blkDiag_mul, blkDiag_mul,
      matMul_id, matMul_neg, matMul_id, matNeg_mul, hA.2, hB.2]

theorem blkDiag_conj_kronId {n : Nat} (A B G : Mat R (2 ^ n)) :
    matConj (blkDiag A B) (kronId G) = blkDiag (matConj A G) (matConj B G) := by
  simp only [matConj, kronId, blkDiag_dag, blkDiag_mul]

theorem kronId_isPauliProj {n : Nat} {P : Mat R (2 ^ n)} (hP : IsPauliProj P) :
    IsPauliProj (kronId P) := by
  rcases hP with ⟨z, x, α, hα, rfl⟩
  rw [kronId, ← blkDiag_smul, ← kronId, pauliMat_kronId]
  exact isPauliProj_smul hα (isPauliProj_pauliMat _ _)

/-- Helper to split `∀ q : Fin (n + 1)` into `q < n` and `q = n`. -/
private theorem fin_succ_cases {n : Nat} {P : Fin (n + 1) → Prop}
    (hlt : ∀ q : Fin n, P ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)
    (hlast : P ⟨n, Nat.lt_succ_self n⟩) : ∀ q : Fin (n + 1), P q := by
  intro q
  by_cases h : q.val = n
  · have : q = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
    rw [this]; exact hlast
  · have hq : q.val < n := by have := q.isLt; omega
    exact hlt ⟨q.val, hq⟩

theorem kronId_inC2 {n : Nat} {U : Mat R (2 ^ n)} (hU : InCH 1 U) :
    InCH 1 (kronId U) := by
  apply inC2_of_generators (blkDiag_unitary hU.1 hU.1)
  · apply fin_succ_cases
    · intro q
      rw [pauliX_succ_lt]
      change IsPauliProj (matConj (blkDiag U U) (kronId (pauliX n q)))
      rw [blkDiag_conj_kronId]
      exact kronId_isPauliProj (hU.2 _ (isPauliProj_pauliX q))
    · change IsPauliProj (matConj (blkDiag U U) (pauliHiX n))
      rw [blkDiag_conj_hiX, hU.1.2, blkDiag_id, matMul_id]
      exact isPauliProj_pauliX _
  · apply fin_succ_cases
    · intro q
      rw [pauliZ_succ_lt]
      change IsPauliProj (matConj (blkDiag U U) (kronId (pauliZ n q)))
      rw [blkDiag_conj_kronId]
      exact kronId_isPauliProj (hU.2 _ (isPauliProj_pauliZ q))
    · change IsPauliProj (matConj (blkDiag U U) (pauliHiZ n))
      rw [blkDiag_conj_hiZ hU.1 hU.1]
      exact isPauliProj_pauliZ _

/-- `blkDiag P Q ∈ C_2(n + 1)` for any two projective Paulis `P, Q ∈ C_1(n)` satisfying
    the phase condition `Q P† = ± P Q†`. -/
theorem blkDiag_pauli_inC2 {n : Nat} {P Q : Mat R (2 ^ n)}
    (hP : IsPauliProj P) (hQ : IsPauliProj Q)
    (hphase : matMul Q (matDag P) = matMul P (matDag Q) ∨
              matMul Q (matDag P) = matNeg (matMul P (matDag Q))) :
    InCH 1 (blkDiag P Q) := by
  have hPu := isPauliProj_unitary hP
  have hQu := isPauliProj_unitary hQ
  have hPc := (isPauliProj_iff_comm_gens hPu).mp hP
  have hQc := (isPauliProj_iff_comm_gens hQu).mp hQ
  apply inC2_of_generators (blkDiag_unitary hPu hQu)
  · apply fin_succ_cases
    · intro q
      rw [pauliX_succ_lt, blkDiag_conj_kronId]
      rcases (hPc q).1 with h1 | h1 <;> rcases (hQc q).1 with h2 | h2
      · rw [h1, h2]; exact kronId_isPauliProj (isPauliProj_pauliX q)
      · rw [h1, h2]
        have heq : blkDiag (pauliX n q : Mat R (2 ^ n)) (matNeg (pauliX n q)) =
            matMul (pauliHiZ n) (kronId (pauliX n q)) := by
          rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul]
        rw [heq]; exact isPauliProj_mul (isPauliProj_pauliZ _) (kronId_isPauliProj (isPauliProj_pauliX q))
      · rw [h1, h2]
        have heq : blkDiag (matNeg (pauliX n q) : Mat R (2 ^ n)) (pauliX n q) =
            matNeg (matMul (pauliHiZ n) (kronId (pauliX n q))) := by
          rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul,
              blkDiag_neg, matNeg_neg]
        rw [heq]
        exact isPauliProj_neg (isPauliProj_mul (isPauliProj_pauliZ _) (kronId_isPauliProj (isPauliProj_pauliX q)))
      · rw [h1, h2, ← blkDiag_neg]
        exact isPauliProj_neg (kronId_isPauliProj (isPauliProj_pauliX q))
    · change IsPauliProj (matConj (blkDiag P Q) (pauliHiX n))
      rw [blkDiag_conj_hiX]
      have hQP : IsPauliProj (matMul Q (matDag P)) := isPauliProj_mul hQ (isPauliProj_dag hP)
      rcases hphase with hph | hph
      · rw [← hph]
        exact isPauliProj_mul (isPauliProj_pauliX _) (kronId_isPauliProj hQP)
      · have hph' : matMul P (matDag Q) = matNeg (matMul Q (matDag P)) := by
          rw [hph, matNeg_neg]
        rw [hph']
        have heq : blkDiag (matMul Q (matDag P)) (matNeg (matMul Q (matDag P))) =
            matMul (pauliHiZ n) (kronId (matMul Q (matDag P))) := by
          rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul]
        rw [heq]
        exact isPauliProj_mul (isPauliProj_pauliX _)
          (isPauliProj_mul (isPauliProj_pauliZ _) (kronId_isPauliProj hQP))
  · apply fin_succ_cases
    · intro q
      rw [pauliZ_succ_lt, blkDiag_conj_kronId]
      rcases (hPc q).2 with h1 | h1 <;> rcases (hQc q).2 with h2 | h2
      · rw [h1, h2]; exact kronId_isPauliProj (isPauliProj_pauliZ q)
      · rw [h1, h2]
        have heq : blkDiag (pauliZ n q : Mat R (2 ^ n)) (matNeg (pauliZ n q)) =
            matMul (pauliHiZ n) (kronId (pauliZ n q)) := by
          rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul]
        rw [heq]; exact isPauliProj_mul (isPauliProj_pauliZ _) (kronId_isPauliProj (isPauliProj_pauliZ q))
      · rw [h1, h2]
        have heq : blkDiag (matNeg (pauliZ n q) : Mat R (2 ^ n)) (pauliZ n q) =
            matNeg (matMul (pauliHiZ n) (kronId (pauliZ n q))) := by
          rw [pauliHiZ_eq_blkDiag, kronId, blkDiag_mul, matId_mul, matNeg_mul, matId_mul,
              blkDiag_neg, matNeg_neg]
        rw [heq]
        exact isPauliProj_neg (isPauliProj_mul (isPauliProj_pauliZ _) (kronId_isPauliProj (isPauliProj_pauliZ q)))
      · rw [h1, h2, ← blkDiag_neg]
        exact isPauliProj_neg (kronId_isPauliProj (isPauliProj_pauliZ q))
    · change IsPauliProj (matConj (blkDiag P Q) (pauliHiZ n))
      rw [blkDiag_conj_hiZ hPu hQu]
      exact isPauliProj_pauliZ _

/-- 1-Control Clifford Lemma:
    If `W ∈ C_2(n)`, `W^2 ∈ C_1(n)`, and `W^2 = ± (W^2)†` (equivalently `W^4 = ±I`),
    then `ctrlHi W = diag(I, W) ∈ C_3(n + 1)`. -/
theorem ctrlHi_in_C3 {n : Nat} {W : Mat R (2 ^ n)}
    (hW : InCH 1 W)
    (hW2 : IsPauliProj (matMul W W))
    (hW2_sym : matMul W W = matDag (matMul W W) ∨ matMul W W = matNeg (matDag (matMul W W))) :
    InCH 2 (ctrlHi W) := by
  apply inC3_of_generators (blkDiag_unitary isUnitary_id hW.1)
  · apply fin_succ_cases
    · intro q
      rw [pauliX_succ_lt]
      change InCH 1 (matConj (blkDiag (matId (2 ^ n)) W) (kronId (pauliX n q)))
      rw [blkDiag_conj_kronId]
      have hid : matConj (matId (2 ^ n) : Mat R (2 ^ n)) (pauliX n q) = pauliX n q := by
        rw [matConj, matDag_id, matId_mul, matMul_id]
      rw [hid]
      have hP : IsPauliProj (pauliX n q : Mat R (2 ^ n)) := isPauliProj_pauliX q
      have hQ : IsPauliProj (matConj W (pauliX n q)) := hW.2 _ hP
      have hQherm : matDag (matConj W (pauliX n q)) = matConj W (pauliX n q) := by
        rw [matConj_dag_eq, pauliX_dag]
      apply blkDiag_pauli_inC2 hP hQ
      rw [pauliX_dag, hQherm]
      exact isPauliProj_comm hQ hP
    · change InCH 1 (matConj (blkDiag (matId (2 ^ n)) W) (pauliHiX n))
      rw [blkDiag_conj_hiX, matDag_id, matMul_id, matId_mul]
      have hfac : matMul (pauliHiX n) (blkDiag W (matDag W)) =
          matMul (matMul (pauliHiX n) (kronId (matDag W))) (blkDiag (matMul W W) (matId (2 ^ n))) := by
        rw [matMul_assoc, kronId, blkDiag_mul, ← matMul_assoc (matDag W) W, hW.1.1,
            matId_mul, matMul_id]
      rw [hfac]
      apply inC2_mul (inC2_mul (c1_sub_c2 (isPauliProj_pauliX _)) (kronId_inC2 (inC2_dag hW)))
      apply blkDiag_pauli_inC2 hW2 isPauliProj_id
      rw [matId_mul, matDag_id, matMul_id]
      rcases hW2_sym with hs | hs
      · left; exact hs.symm
      · right
        have := congrArg matNeg hs
        rw [matNeg_neg] at this
        exact this.symm
  · apply fin_succ_cases
    · intro q
      rw [pauliZ_succ_lt]
      change InCH 1 (matConj (blkDiag (matId (2 ^ n)) W) (kronId (pauliZ n q)))
      rw [blkDiag_conj_kronId]
      have hid : matConj (matId (2 ^ n) : Mat R (2 ^ n)) (pauliZ n q) = pauliZ n q := by
        rw [matConj, matDag_id, matId_mul, matMul_id]
      rw [hid]
      have hP : IsPauliProj (pauliZ n q : Mat R (2 ^ n)) := isPauliProj_pauliZ q
      have hQ : IsPauliProj (matConj W (pauliZ n q)) := hW.2 _ hP
      have hQherm : matDag (matConj W (pauliZ n q)) = matConj W (pauliZ n q) := by
        rw [matConj_dag_eq, pauliZ_dag]
      apply blkDiag_pauli_inC2 hP hQ
      rw [pauliZ_dag, hQherm]
      exact isPauliProj_comm hQ hP
    · change InCH 1 (matConj (blkDiag (matId (2 ^ n)) W) (pauliHiZ n))
      rw [blkDiag_conj_hiZ isUnitary_id hW.1]
      exact c1_sub_c2 (isPauliProj_pauliZ _)

/-- Corollary: `blkDiag A B ∈ C_3(n + 1)` whenever `A, B ∈ C_2(n)` and `(A† B)^2` is a `±1/±i` Pauli. -/
theorem blkDiag_in_C3 {n : Nat} {A B : Mat R (2 ^ n)}
    (hA : InCH 1 A) (hB : InCH 1 B)
    (hW2 : IsPauliProj (matMul (matMul (matDag A) B) (matMul (matDag A) B)))
    (hW2_sym : matMul (matMul (matDag A) B) (matMul (matDag A) B) =
               matDag (matMul (matMul (matDag A) B) (matMul (matDag A) B)) ∨
               matMul (matMul (matDag A) B) (matMul (matDag A) B) =
               matNeg (matDag (matMul (matMul (matDag A) B) (matMul (matDag A) B)))) :
    InCH 2 (blkDiag A B) := by
  have hfac : blkDiag A B = matMul (kronId A) (ctrlHi (matMul (matDag A) B)) := by
    rw [kronId, ctrlHi, blkDiag_mul, matMul_id, ← matMul_assoc, hA.1.2, matId_mul]
  rw [hfac]
  exact clifford_mul_left 1 (kronId_inC2 hA)
    (ctrlHi_in_C3 (inC2_mul (inC2_dag hA) hB) hW2 hW2_sym)

/-- Corollary: `blkAntidiag B B† ∈ C_3(n + 1)` whenever `B ∈ C_2(n)` and `B^4` is a `±1/±i` Pauli. -/
theorem blkAntidiag_in_C3 {n : Nat} {B : Mat R (2 ^ n)}
    (hB : InCH 1 B)
    (hB4 : IsPauliProj (matMul (matMul B B) (matMul B B)))
    (hB4_sym : matMul (matMul B B) (matMul B B) = matDag (matMul (matMul B B) (matMul B B)) ∨
               matMul (matMul B B) (matMul B B) = matNeg (matDag (matMul (matMul B B) (matMul B B)))) :
    InCH 2 (blkAntidiag B (matDag B)) := by
  have hfac : blkAntidiag B (matDag B) =
      matMul (matMul (pauliHiX n) (kronId (matDag B))) (ctrlHi (matMul B B)) := by
    rw [matMul_assoc, kronId, ctrlHi, blkDiag_mul, matMul_id, ← matMul_assoc (matDag B) B,
        hB.1.1, matId_mul, ← blkAntidiag_eq_hiX_mul_blkDiag]
  rw [hfac]
  exact clifford_mul_left 1
    (inC2_mul (c1_sub_c2 (isPauliProj_pauliX _)) (kronId_inC2 (inC2_dag hB)))
    (ctrlHi_in_C3 (inC2_mul hB hB) hB4 hB4_sym)

/-- Any 2-control diagonal ±1 sign matrix `diag(s0·I, s1·I, s2·I, s3·I)` lies in `C_2(n + 2)`. -/
theorem diag4Signs_inC2 {n : Nat} (s0 s1 s2 s3 : Bool) :
    InCH 1 (blkDiag4 (matSmul (signVal s0) (matId (2 ^ n) : Mat R (2 ^ n)))
                     (matSmul (signVal s1) (matId (2 ^ n)))
                     (matSmul (signVal s2) (matId (2 ^ n)))
                     (matSmul (signVal s3) (matId (2 ^ n)))) := by
  have hD_pauli : ∀ a b : Bool,
      IsPauliProj (blkDiag (matSmul (signVal a) (matId (2 ^ n) : Mat R (2 ^ n)))
                           (matSmul (signVal b) (matId (2 ^ n)))) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [← blkDiag_smul, blkDiag_id]
      exact isPauliProj_smul (isUnitScalar_signVal a) isPauliProj_id
    · have hnb : b = !a := by cases a <;> cases b <;> simp_all
      subst hnb
      have heq : blkDiag (matSmul (signVal a) (matId (2 ^ n) : Mat R (2 ^ n)))
                         (matSmul (signVal (!a)) (matId (2 ^ n))) =
          matSmul (signVal a) (pauliHiZ n) := by
        rw [pauliHiZ_eq_blkDiag, blkDiag_smul]
        congr 1
        cases a <;> simp [signVal, matNeg_eq_smul, matSmul_smul, matSmul_one,
                          StarCommRing.one_mul, rneg_mul_neg]
      rw [heq]
      exact isPauliProj_smul (isUnitScalar_signVal a) (isPauliProj_pauliZ _)
  have hD_herm : ∀ a b : Bool,
      matDag (blkDiag (matSmul (signVal a) (matId (2 ^ n) : Mat R (2 ^ n)))
                      (matSmul (signVal b) (matId (2 ^ n)))) =
      blkDiag (matSmul (signVal a) (matId (2 ^ n)))
              (matSmul (signVal b) (matId (2 ^ n))) := by
    intro a b
    rw [blkDiag_dag, matDag_smul, matDag_smul, matDag_id, signVal_star, signVal_star]
  apply blkDiag_pauli_inC2 (hD_pauli s0 s1) (hD_pauli s2 s3)
  rw [hD_herm s0 s1, hD_herm s2 s3]
  exact isPauliProj_comm (hD_pauli s2 s3) (hD_pauli s0 s1)

/-- 2-Control Multiplexed Hermitian Pauli Lemma:
    For ANY four n-qubit Hermitian projective Paulis `P0, P1, P2, P3 ∈ C_1(n)`,
    `blkDiag4 P0 P1 P2 P3 ∈ C_3(n + 2)`. -/
theorem mux2_hermPauli_in_C3 {n : Nat} {P0 P1 P2 P3 : Mat R (2 ^ n)}
    (h0 : IsPauliProj P0) (h1 : IsPauliProj P1) (h2 : IsPauliProj P2) (h3 : IsPauliProj P3)
    (hh0 : matDag P0 = P0) (hh1 : matDag P1 = P1) (hh2 : matDag P2 = P2) (hh3 : matDag P3 = P3) :
    InCH 2 (blkDiag4 P0 P1 P2 P3) := by
  have hu0 := isPauliProj_unitary h0
  have hu1 := isPauliProj_unitary h1
  have hu2 := isPauliProj_unitary h2
  have hu3 := isPauliProj_unitary h3
  have h01_u := blkDiag_unitary hu0 hu1
  have h23_u := blkDiag_unitary hu2 hu3
  have hU := blkDiag_unitary h01_u h23_u
  have hsign_comm : ∀ {A B : Mat R (2 ^ n)}, IsPauliProj A → IsPauliProj B →
      ∃ s : Bool, matMul B A = matSmul (signVal s) (matMul A B) := by
    intro A B hA hB
    rcases isPauliProj_comm hB hA with hc | hc
    · exact ⟨false, by rw [signVal_false, matSmul_one]; exact hc⟩
    · exact ⟨true, by rw [signVal_true, ← matNeg_eq_smul]; exact hc⟩
  have hconj_sign : ∀ {P G : Mat R (2 ^ n)},
      (matConj P G = G ∨ matConj P G = matNeg G) →
      ∃ s : Bool, matConj P G = matSmul (signVal s) G := by
    intro P G hc
    rcases hc with h | h
    · exact ⟨false, by rw [signVal_false, matSmul_one]; exact h⟩
    · exact ⟨true, by rw [signVal_true, ← matNeg_eq_smul]; exact h⟩
  have hprod_sym : ∀ {A B : Mat R (2 ^ n)},
      IsPauliProj A → IsPauliProj B → matDag A = A → matDag B = B →
      ∃ s : Bool, matDag (matMul A B) = matSmul (signVal s) (matMul A B) := by
    intro A B hA hB hAd hBd
    rw [matDag_mul, hAd, hBd]
    exact hsign_comm hA hB
  have hprod_phase : ∀ {A B C D : Mat R (2 ^ n)},
      IsPauliProj A → IsPauliProj B → IsPauliProj C → IsPauliProj D →
      matDag A = A → matDag B = B → matDag C = C → matDag D = D →
      matMul (matMul C D) (matDag (matMul A B)) = matMul (matMul A B) (matDag (matMul C D)) ∨
      matMul (matMul C D) (matDag (matMul A B)) = matNeg (matMul (matMul A B) (matDag (matMul C D))) := by
    intro A B C D hA hB hC hD hAd hBd hCd hDd
    obtain ⟨s1, hs1⟩ := hprod_sym hA hB hAd hBd
    obtain ⟨s2, hs2⟩ := hprod_sym hC hD hCd hDd
    obtain ⟨s3, hs3⟩ := hsign_comm (isPauliProj_mul hA hB) (isPauliProj_mul hC hD)
    rw [hs1, hs2, matMul_smul, matMul_smul, hs3, matSmul_smul]
    have hmul : matSmul (rmul (signVal s1) (signVal s3)) (matMul (matMul A B) (matMul C D)) =
        matSmul (signVal (xor (xor s1 s3) s2))
                (matSmul (signVal s2) (matMul (matMul A B) (matMul C D))) := by
      rw [matSmul_smul, signVal_mul, signVal_mul]
      congr 2
      cases s1 <;> cases s2 <;> cases s3 <;> rfl
    rw [hmul]
    cases xor (xor s1 s3) s2
    · left; rw [signVal_false, matSmul_one]
    · right; rw [signVal_true, ← matNeg_eq_smul]
  apply inC3_of_generators hU
  · apply fin_succ_cases
    · apply fin_succ_cases
      · intro q
        rw [pauliX_succ_lt ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩, pauliX_succ_lt q]
        simp only [blkDiag_conj_kronId]
        obtain ⟨s0, hs0⟩ := hconj_sign (((isPauliProj_iff_comm_gens hu0).mp h0) q).1
        obtain ⟨s1, hs1⟩ := hconj_sign (((isPauliProj_iff_comm_gens hu1).mp h1) q).1
        obtain ⟨s2, hs2⟩ := hconj_sign (((isPauliProj_iff_comm_gens hu2).mp h2) q).1
        obtain ⟨s3, hs3⟩ := hconj_sign (((isPauliProj_iff_comm_gens hu3).mp h3) q).1
        rw [hs0, hs1, hs2, hs3]
        have hfac : blkDiag (blkDiag (matSmul (signVal s0) (pauliX n q : Mat R (2 ^ n)))
                                     (matSmul (signVal s1) (pauliX n q)))
                            (blkDiag (matSmul (signVal s2) (pauliX n q))
                                     (matSmul (signVal s3) (pauliX n q))) =
            matMul (blkDiag4 (matSmul (signVal s0) (matId (2 ^ n)))
                             (matSmul (signVal s1) (matId (2 ^ n)))
                             (matSmul (signVal s2) (matId (2 ^ n)))
                             (matSmul (signVal s3) (matId (2 ^ n))))
                   (kronId (kronId (pauliX n q))) := by
          simp only [blkDiag4, kronId, blkDiag_mul, matSmul_mul, matId_mul]
        rw [hfac]
        exact inC2_mul (diag4Signs_inC2 s0 s1 s2 s3)
          (c1_sub_c2 (kronId_isPauliProj (kronId_isPauliProj (isPauliProj_pauliX q))))
      · rw [pauliX_succ_lt ⟨n, Nat.lt_succ_self n⟩]
        change InCH 1 (matConj (blkDiag (blkDiag P0 P1) (blkDiag P2 P3)) (kronId (pauliHiX n)))
        rw [blkDiag_conj_kronId, blkDiag_conj_hiX, blkDiag_conj_hiX, hh0, hh1, hh2, hh3]
        obtain ⟨s01, hs01⟩ := hsign_comm h1 h0
        obtain ⟨s23, hs23⟩ := hsign_comm h3 h2
        rw [hs01, hs23]
        have hfac : blkDiag (matMul (pauliHiX n) (blkDiag (matMul P1 P0) (matSmul (signVal s01) (matMul P1 P0))))
                            (matMul (pauliHiX n) (blkDiag (matMul P3 P2) (matSmul (signVal s23) (matMul P3 P2)))) =
            matMul (matMul (kronId (pauliHiX n))
                           (blkDiag4 (matSmul (signVal false) (matId (2 ^ n)))
                                     (matSmul (signVal s01) (matId (2 ^ n)))
                                     (matSmul (signVal false) (matId (2 ^ n)))
                                     (matSmul (signVal s23) (matId (2 ^ n)))))
                   (blkDiag (kronId (matMul P1 P0)) (kronId (matMul P3 P2))) := by
          rw [matMul_assoc]
          simp only [blkDiag4, kronId, blkDiag_mul, matSmul_mul, matId_mul, signVal_false, matSmul_one]
        rw [hfac]
        apply inC2_mul (inC2_mul (c1_sub_c2 (kronId_isPauliProj (isPauliProj_pauliX _)))
          (diag4Signs_inC2 false s01 false s23))
        apply blkDiag_pauli_inC2 (kronId_isPauliProj (isPauliProj_mul h1 h0))
          (kronId_isPauliProj (isPauliProj_mul h3 h2))
        simp only [kronId, blkDiag_dag, blkDiag_mul]
        rcases hprod_phase h1 h0 h3 h2 hh1 hh0 hh3 hh2 with hp | hp
        · left; rw [hp]
        · right; rw [hp, blkDiag_neg]
    · change InCH 1 (matConj (blkDiag (blkDiag P0 P1) (blkDiag P2 P3)) (pauliHiX (n + 1)))
      rw [blkDiag_conj_hiX, blkDiag_dag, blkDiag_dag, blkDiag_mul, blkDiag_mul, hh0, hh1, hh2, hh3]
      obtain ⟨s02, hs02⟩ := hsign_comm h2 h0
      obtain ⟨s13, hs13⟩ := hsign_comm h3 h1
      rw [hs02, hs13]
      have hfac : matMul (pauliHiX (n + 1))
          (blkDiag (blkDiag (matMul P2 P0) (matMul P3 P1))
                   (blkDiag (matSmul (signVal s02) (matMul P2 P0)) (matSmul (signVal s13) (matMul P3 P1)))) =
          matMul (matMul (pauliHiX (n + 1))
                         (blkDiag4 (matSmul (signVal false) (matId (2 ^ n)))
                                   (matSmul (signVal false) (matId (2 ^ n)))
                                   (matSmul (signVal s02) (matId (2 ^ n)))
                                   (matSmul (signVal s13) (matId (2 ^ n)))))
                 (kronId (blkDiag (matMul P2 P0) (matMul P3 P1))) := by
        rw [matMul_assoc]
        congr 1
        simp only [blkDiag4, kronId, blkDiag_mul, matSmul_mul, matId_mul, signVal_false, matSmul_one]
      rw [hfac]
      apply inC2_mul (inC2_mul (c1_sub_c2 (isPauliProj_pauliX _))
        (diag4Signs_inC2 false false s02 s13))
      apply kronId_inC2
      exact blkDiag_pauli_inC2 (isPauliProj_mul h2 h0) (isPauliProj_mul h3 h1)
        (hprod_phase h2 h0 h3 h1 hh2 hh0 hh3 hh1)
  · apply fin_succ_cases
    · apply fin_succ_cases
      · intro q
        rw [pauliZ_succ_lt ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩, pauliZ_succ_lt q]
        simp only [blkDiag_conj_kronId]
        obtain ⟨s0, hs0⟩ := hconj_sign (((isPauliProj_iff_comm_gens hu0).mp h0) q).2
        obtain ⟨s1, hs1⟩ := hconj_sign (((isPauliProj_iff_comm_gens hu1).mp h1) q).2
        obtain ⟨s2, hs2⟩ := hconj_sign (((isPauliProj_iff_comm_gens hu2).mp h2) q).2
        obtain ⟨s3, hs3⟩ := hconj_sign (((isPauliProj_iff_comm_gens hu3).mp h3) q).2
        rw [hs0, hs1, hs2, hs3]
        have hfac : blkDiag (blkDiag (matSmul (signVal s0) (pauliZ n q : Mat R (2 ^ n)))
                                     (matSmul (signVal s1) (pauliZ n q)))
                            (blkDiag (matSmul (signVal s2) (pauliZ n q))
                                     (matSmul (signVal s3) (pauliZ n q))) =
            matMul (blkDiag4 (matSmul (signVal s0) (matId (2 ^ n)))
                             (matSmul (signVal s1) (matId (2 ^ n)))
                             (matSmul (signVal s2) (matId (2 ^ n)))
                             (matSmul (signVal s3) (matId (2 ^ n))))
                   (kronId (kronId (pauliZ n q))) := by
          simp only [blkDiag4, kronId, blkDiag_mul, matSmul_mul, matId_mul]
        rw [hfac]
        exact inC2_mul (diag4Signs_inC2 s0 s1 s2 s3)
          (c1_sub_c2 (kronId_isPauliProj (kronId_isPauliProj (isPauliProj_pauliZ q))))
      · rw [pauliZ_succ_lt ⟨n, Nat.lt_succ_self n⟩]
        change InCH 1 (matConj (blkDiag (blkDiag P0 P1) (blkDiag P2 P3)) (kronId (pauliHiZ n)))
        rw [blkDiag_conj_kronId, blkDiag_conj_hiZ hu0 hu1, blkDiag_conj_hiZ hu2 hu3]
        exact c1_sub_c2 (kronId_isPauliProj (isPauliProj_pauliZ _))
    · change InCH 1 (matConj (blkDiag (blkDiag P0 P1) (blkDiag P2 P3)) (pauliHiZ (n + 1)))
      rw [blkDiag_conj_hiZ h01_u h23_u]
      exact c1_sub_c2 (isPauliProj_pauliZ _)

end PauliAndHierarchy

end DeSilvaClifford

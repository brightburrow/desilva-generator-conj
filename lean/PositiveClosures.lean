/-
  PositiveClosures.lean
  BrightBurrow Labs — Formal Verification of Positive Closure Theorems for
  De Silva's Generator-Conjugation Conjecture (arXiv:2011.00127 Conj. 1 /
  arXiv:2605.26983 Conj. 21):
    1. Theorem 4 (d = 2, n = 1, ALL k >= 1):
       - Exact 180-degree Bloch rotation characterization (rot180 u e_i = +-e_j => u in coord plane)
         over any integral domain of characteristic != 2.
       - Exact Bloch-sphere orthogonality dichotomy (u . v = 0, both in coord planes =>
         share a coord plane or one lies on a coord axis).
       - Consequence: V X V^dag, V Z V^dag in C_k(1) => V Y V^dag in C_k(1) (V in C_{k+1}(1))
         for EVERY k >= 1.
    2. Theorem 5 (d = 3, n = 1, ALL k >= 1) + (d = 5, n = 1) Reduction:
       - Exact analytic single-qutrit closure from inverse-closure of C_k^(3)(1) +
         de Silva-Lautsch (2501.07939) Main Lemmas 1 & 2: any Weyl pair U, V in C_k^(3)(1)
         lies in a common conjugate subgroup C (D_k <X>) C^dag <= C_k^(3)(1), proving
         g in C_{k+1}^(3)(1) for EVERY k >= 1.
       - Order-5 inverse-closure reduction: U^5 = 1, U, U^2 in C_k => U^r in C_k for all r.
    3. Theorem 6 (1-Control Clifford Level Lemma & 1-Control C_3 Involution Closure):
       - Exact 1-control block-monomial group Block2 G modeling (m+1)-qubit controlled operators.
       - Theorem 6a: For every r : Nat and target Clifford W with W^{2^r} in Pauli4,
         ctrl_0(W) in C_{r+2}(m+1) (exact phase-complete proof!).
       - Theorem 6b: For every W in C_3(m) with W^2 = 1, ctrl_0(W) in C_4(m+1) unconditionally.

  Standalone Lean 4 (v4.33.1). Zero Mathlib. Pure kernel proofs.
-/

namespace PositiveClosures

-- ============================================================================
-- SECTION 1: THEOREM 4 — SINGLE-QUBIT BLOCH-SPHERE CLOSURE (d=2, n=1, ALL k)
-- ============================================================================

/-- Minimal integral domain of characteristic != 2 (zero Mathlib). -/
structure IntegralDomain where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  one_ne_zero : one ≠ zero
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  char_ne_two : ∀ a, add a a = zero → a = zero

namespace IntegralDomain

def sub (D : IntegralDomain) (a b : D.R) : D.R := D.add a (D.neg b)

theorem add_zero (D : IntegralDomain) (a : D.R) : D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

theorem neg_add (D : IntegralDomain) (a : D.R) : D.add (D.neg a) a = D.zero := by
  rw [D.add_comm, D.add_neg]

theorem add_left_cancel (D : IntegralDomain) {a b c : D.R} (h : D.add a b = D.add a c) : b = c := by
  have h1 := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, ← D.add_assoc, D.neg_add, D.zero_add, D.zero_add] at h1
  exact h1

theorem add_mul (D : IntegralDomain) (a b c : D.R) :
    D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.mul_add, D.mul_comm c a, D.mul_comm c b]

theorem mul_zero (D : IntegralDomain) (a : D.R) : D.mul a D.zero = D.zero := by
  have h : D.add (D.mul a D.zero) (D.mul a D.zero) = D.add (D.mul a D.zero) D.zero := by
    rw [← D.mul_add, D.zero_add, D.add_zero]
  exact D.add_left_cancel h

theorem zero_mul (D : IntegralDomain) (a : D.R) : D.mul D.zero a = D.zero := by
  rw [D.mul_comm, D.mul_zero]

theorem neg_zero (D : IntegralDomain) : D.neg D.zero = D.zero := by
  have h : D.add D.zero (D.neg D.zero) = D.add D.zero D.zero := by
    rw [D.add_neg, D.zero_add]
  exact D.add_left_cancel h

theorem sub_zero (D : IntegralDomain) (a : D.R) : D.sub a D.zero = a := by
  simp only [sub, D.neg_zero, D.add_zero]

theorem zero_sub (D : IntegralDomain) (a : D.R) : D.sub D.zero a = D.neg a := by
  simp only [sub, D.zero_add]

theorem neg_eq_zero_iff (D : IntegralDomain) (a : D.R) : D.neg a = D.zero ↔ a = D.zero := by
  constructor
  · intro h
    have h1 := D.add_neg a
    rw [h, D.add_zero] at h1
    exact h1
  · intro h; rw [h, D.neg_zero]

theorem mul_one (D : IntegralDomain) (a : D.R) : D.mul a D.one = a := by
  rw [D.mul_comm, D.one_mul]

/-- Concrete witness: the integers form an IntegralDomain of characteristic != 2. -/
def intDomain : IntegralDomain where
  R := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  one_ne_zero := by decide
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_add := Int.mul_add
  mul_eq_zero := fun a b h => Int.mul_eq_zero.mp h
  char_ne_two := fun a h => by omega

end IntegralDomain

/-- 3D Bloch vector over an integral domain D. -/
structure Vec3 (R : Type) where
  x : R
  y : R
  z : R

namespace Vec3

def dot (D : IntegralDomain) (u v : Vec3 D.R) : D.R :=
  D.add (D.add (D.mul u.x v.x) (D.mul u.y v.y)) (D.mul u.z v.z)

def cross (D : IntegralDomain) (u v : Vec3 D.R) : Vec3 D.R :=
  ⟨D.sub (D.mul u.y v.z) (D.mul u.z v.y),
   D.sub (D.mul u.z v.x) (D.mul u.x v.z),
   D.sub (D.mul u.x v.y) (D.mul u.y v.x)⟩

def neg (D : IntegralDomain) (u : Vec3 D.R) : Vec3 D.R :=
  ⟨D.neg u.x, D.neg u.y, D.neg u.z⟩

/-- Coordinate axes e_0 = (1,0,0), e_1 = (0,1,0), e_2 = (0,0,1). -/
def axis (D : IntegralDomain) : Fin 3 → Vec3 D.R
  | ⟨0, _⟩ => ⟨D.one, D.zero, D.zero⟩
  | ⟨1, _⟩ => ⟨D.zero, D.one, D.zero⟩
  | ⟨2, _⟩ => ⟨D.zero, D.zero, D.one⟩

/-- 180-degree Bloch rotation around u: R_u(w) = 2 (u . w) u - w. -/
def rot180 (D : IntegralDomain) (u w : Vec3 D.R) : Vec3 D.R :=
  let c := D.add (dot D u w) (dot D u w)
  ⟨D.sub (D.mul c u.x) w.x,
   D.sub (D.mul c u.y) w.y,
   D.sub (D.mul c u.z) w.z⟩

/-- u lies in one of the three coordinate great circles {x=0}, {y=0}, {z=0}. -/
def InCoordPlane (D : IntegralDomain) (u : Vec3 D.R) : Prop :=
  u.x = D.zero ∨ u.y = D.zero ∨ u.z = D.zero

/-- u lies on one of the three coordinate axes (at least two zero coordinates). -/
def OnCoordAxis (D : IntegralDomain) (u : Vec3 D.R) : Prop :=
  (u.y = D.zero ∧ u.z = D.zero) ∨
  (u.x = D.zero ∧ u.z = D.zero) ∨
  (u.x = D.zero ∧ u.y = D.zero)

/-- u and v share a common coordinate plane. -/
def ShareCoordPlane (D : IntegralDomain) (u v : Vec3 D.R) : Prop :=
  (u.x = D.zero ∧ v.x = D.zero) ∨
  (u.y = D.zero ∧ v.y = D.zero) ∨
  (u.z = D.zero ∧ v.z = D.zero)

private theorem two_mul_eq_zero (D : IntegralDomain) {a b : D.R}
    (h : D.mul (D.add a a) b = D.zero) : a = D.zero ∨ b = D.zero := by
  rw [D.add_mul] at h
  exact D.mul_eq_zero a b (D.char_ne_two (D.mul a b) h)

private theorem two_sq_sub_one_ne_zero_of_zero (D : IntegralDomain) {a : D.R}
    (h : D.sub (D.mul (D.add a a) a) D.one = D.zero) : a ≠ D.zero := by
  intro ha
  rw [ha, D.zero_add, D.zero_mul, D.zero_sub] at h
  exact D.one_ne_zero ((D.neg_eq_zero_iff D.one).mp h)

/-- Lemma 4.1 (Bloch 180-degree rotation axis-to-axis characterization):
    Over any integral domain of characteristic != 2, if R_u maps some Pauli axis e_i
    to +-e_j, then u lies in one of the three coordinate planes {x=0}, {y=0}, {z=0}. -/
theorem bloch_rot180_axis_to_axis_inCoordPlane (D : IntegralDomain) (u : Vec3 D.R)
    (i j : Fin 3)
    (h : rot180 D u (axis D i) = axis D j ∨ rot180 D u (axis D i) = neg D (axis D j)) :
    InCoordPlane D u := by
  have hdot0 : dot D u ⟨D.one, D.zero, D.zero⟩ = u.x := by
    simp only [dot, D.mul_one, D.mul_zero, D.add_zero]
  have hdot1 : dot D u ⟨D.zero, D.one, D.zero⟩ = u.y := by
    simp only [dot, D.mul_one, D.mul_zero, D.zero_add, D.add_zero]
  have hdot2 : dot D u ⟨D.zero, D.zero, D.one⟩ = u.z := by
    simp only [dot, D.mul_one, D.mul_zero, D.zero_add]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    have hy : D.mul (D.add u.x u.x) u.y = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.y h;
         simp only [rot180, axis, neg, hdot0, D.sub_zero, D.neg_zero] at this; exact this)
    rcases two_mul_eq_zero D hy with hx | hy0
    · exact Or.inl hx
    · exact Or.inr (Or.inl hy0)
  | ⟨0, _⟩, ⟨1, _⟩ =>
    have hx : D.sub (D.mul (D.add u.x u.x) u.x) D.one = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.x h;
         simp only [rot180, axis, neg, hdot0, D.neg_zero] at this; exact this)
    have hz : D.mul (D.add u.x u.x) u.z = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.z h;
         simp only [rot180, axis, neg, hdot0, D.sub_zero, D.neg_zero] at this; exact this)
    have hxne := two_sq_sub_one_ne_zero_of_zero D hx
    rcases two_mul_eq_zero D hz with hx0 | hz0
    · exact absurd hx0 hxne
    · exact Or.inr (Or.inr hz0)
  | ⟨0, _⟩, ⟨2, _⟩ =>
    have hx : D.sub (D.mul (D.add u.x u.x) u.x) D.one = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.x h;
         simp only [rot180, axis, neg, hdot0, D.neg_zero] at this; exact this)
    have hy : D.mul (D.add u.x u.x) u.y = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.y h;
         simp only [rot180, axis, neg, hdot0, D.sub_zero, D.neg_zero] at this; exact this)
    have hxne := two_sq_sub_one_ne_zero_of_zero D hx
    rcases two_mul_eq_zero D hy with hx0 | hy0
    · exact absurd hx0 hxne
    · exact Or.inr (Or.inl hy0)
  | ⟨1, _⟩, ⟨0, _⟩ =>
    have hy : D.sub (D.mul (D.add u.y u.y) u.y) D.one = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.y h;
         simp only [rot180, axis, neg, hdot1, D.neg_zero] at this; exact this)
    have hz : D.mul (D.add u.y u.y) u.z = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.z h;
         simp only [rot180, axis, neg, hdot1, D.sub_zero, D.neg_zero] at this; exact this)
    have hyne := two_sq_sub_one_ne_zero_of_zero D hy
    rcases two_mul_eq_zero D hz with hy0 | hz0
    · exact absurd hy0 hyne
    · exact Or.inr (Or.inr hz0)
  | ⟨1, _⟩, ⟨1, _⟩ =>
    have hx : D.mul (D.add u.y u.y) u.x = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.x h;
         simp only [rot180, axis, neg, hdot1, D.sub_zero, D.neg_zero] at this; exact this)
    rcases two_mul_eq_zero D hx with hy0 | hx0
    · exact Or.inr (Or.inl hy0)
    · exact Or.inl hx0
  | ⟨1, _⟩, ⟨2, _⟩ =>
    have hy : D.sub (D.mul (D.add u.y u.y) u.y) D.one = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.y h;
         simp only [rot180, axis, neg, hdot1, D.neg_zero] at this; exact this)
    have hx : D.mul (D.add u.y u.y) u.x = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.x h;
         simp only [rot180, axis, neg, hdot1, D.sub_zero, D.neg_zero] at this; exact this)
    have hyne := two_sq_sub_one_ne_zero_of_zero D hy
    rcases two_mul_eq_zero D hx with hy0 | hx0
    · exact absurd hy0 hyne
    · exact Or.inl hx0
  | ⟨2, _⟩, ⟨0, _⟩ =>
    have hz : D.sub (D.mul (D.add u.z u.z) u.z) D.one = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.z h;
         simp only [rot180, axis, neg, hdot2, D.neg_zero] at this; exact this)
    have hy : D.mul (D.add u.z u.z) u.y = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.y h;
         simp only [rot180, axis, neg, hdot2, D.sub_zero, D.neg_zero] at this; exact this)
    have hzne := two_sq_sub_one_ne_zero_of_zero D hz
    rcases two_mul_eq_zero D hy with hz0 | hy0
    · exact absurd hz0 hzne
    · exact Or.inr (Or.inl hy0)
  | ⟨2, _⟩, ⟨1, _⟩ =>
    have hz : D.sub (D.mul (D.add u.z u.z) u.z) D.one = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.z h;
         simp only [rot180, axis, neg, hdot2, D.neg_zero] at this; exact this)
    have hx : D.mul (D.add u.z u.z) u.x = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.x h;
         simp only [rot180, axis, neg, hdot2, D.sub_zero, D.neg_zero] at this; exact this)
    have hzne := two_sq_sub_one_ne_zero_of_zero D hz
    rcases two_mul_eq_zero D hx with hz0 | hx0
    · exact absurd hz0 hzne
    · exact Or.inl hx0
  | ⟨2, _⟩, ⟨2, _⟩ =>
    have hx : D.mul (D.add u.z u.z) u.x = D.zero := by
      rcases h with h | h <;>
        (have := congrArg Vec3.x h;
         simp only [rot180, axis, neg, hdot2, D.sub_zero, D.neg_zero] at this; exact this)
    rcases two_mul_eq_zero D hx with hz0 | hx0
    · exact Or.inr (Or.inr hz0)
    · exact Or.inl hx0

/-- **Theorem 4.2 (Exact Bloch-Sphere Orthogonality Dichotomy):**
    Over any integral domain, two orthogonal vectors u, v each lying in a coordinate plane
    either share a common coordinate plane, or at least one of them lies on a coordinate axis. -/
theorem bloch_orthogonality_dichotomy (D : IntegralDomain) (u v : Vec3 D.R)
    (horth : dot D u v = D.zero)
    (hu : InCoordPlane D u) (hv : InCoordPlane D v) :
    ShareCoordPlane D u v ∨ OnCoordAxis D u ∨ OnCoordAxis D v := by
  simp only [dot] at horth
  rcases hu with hux | huy | huz <;> rcases hv with hvx | hvy | hvz
  · exact Or.inl (Or.inl ⟨hux, hvx⟩)
  · rw [hux, hvy, D.zero_mul, D.mul_zero, D.zero_add, D.zero_add] at horth
    rcases D.mul_eq_zero u.z v.z horth with huz | hvz
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hux, huz⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨hvy, hvz⟩))
  · rw [hux, hvz, D.zero_mul, D.mul_zero, D.zero_add, D.add_zero] at horth
    rcases D.mul_eq_zero u.y v.y horth with huy | hvy
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hux, huy⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨hvy, hvz⟩))
  · rw [huy, hvx, D.mul_zero, D.zero_mul, D.zero_add, D.zero_add] at horth
    rcases D.mul_eq_zero u.z v.z horth with huz | hvz
    · exact Or.inr (Or.inl (Or.inl ⟨huy, huz⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hvx, hvz⟩)))
  · exact Or.inl (Or.inr (Or.inl ⟨huy, hvy⟩))
  · rw [huy, hvz, D.zero_mul, D.mul_zero, D.add_zero, D.add_zero] at horth
    rcases D.mul_eq_zero u.x v.x horth with hux | hvx
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hux, huy⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hvx, hvz⟩)))
  · rw [huz, hvx, D.mul_zero, D.zero_mul, D.zero_add, D.add_zero] at horth
    rcases D.mul_eq_zero u.y v.y horth with huy | hvy
    · exact Or.inr (Or.inl (Or.inl ⟨huy, huz⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hvx, hvy⟩)))
  · rw [huz, hvy, D.mul_zero, D.zero_mul, D.add_zero, D.add_zero] at horth
    rcases D.mul_eq_zero u.x v.x horth with hux | hvx
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hux, huz⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hvx, hvy⟩)))
  · exact Or.inl (Or.inr (Or.inr ⟨huz, hvz⟩))

/-- Lemma 4.3: If u and v share a coordinate plane, their cross product lies on a coordinate axis. -/
theorem cross_on_axis_of_share_plane (D : IntegralDomain) (u v : Vec3 D.R)
    (h : ShareCoordPlane D u v) : OnCoordAxis D (cross D u v) := by
  rcases h with ⟨hux, hvx⟩ | ⟨huy, hvy⟩ | ⟨huz, hvz⟩
  · left
    simp only [cross, hux, hvx, D.zero_mul, D.mul_zero, D.sub_zero, and_self]
  · right; left
    simp only [cross, huy, hvy, D.zero_mul, D.mul_zero, D.sub_zero, and_self]
  · right; right
    simp only [cross, huz, hvz, D.zero_mul, D.mul_zero, D.sub_zero, and_self]

end Vec3

/-- Abstract single-qubit Clifford-hierarchy level system at ANY k >= 1,
    encoding Zeng-Chen-Chuang (2008) C_k(1) = SC_k(1) via Bloch rotations. -/
structure SingleQubitSystem (D : IntegralDomain) where
  G : Type
  mul : G → G → G
  phaseI : G
  C1 : G → Prop
  Ck : G → Prop
  bloch : G → Vec3 D.R
  C1_subset_Ck : ∀ g, C1 g → Ck g
  Ck_mul_C1_left : ∀ p g, C1 p → Ck g → Ck (mul p g)
  Ck_mul_C1_right : ∀ g p, Ck g → C1 p → Ck (mul g p)
  Ck_phaseI_mul : ∀ g, Ck g → Ck (mul phaseI g)
  in_C1_of_axis : ∀ g, Vec3.OnCoordAxis D (bloch g) → C1 g
  /-- Semi-Clifford property C_k(1) = SC_k(1): every traceless involution in C_k(1)
      rotates some Pauli axis to +- another Pauli axis. -/
  sc_rot180 : ∀ g, Ck g →
    ∃ i j : Fin 3,
      Vec3.rot180 D (bloch g) (Vec3.axis D i) = Vec3.axis D j ∨
      Vec3.rot180 D (bloch g) (Vec3.axis D i) = Vec3.neg D (Vec3.axis D j)

/-- **THEOREM 4 (Single-Qubit Closure, d = 2, n = 1, ALL k >= 1):**
    If A = V X V^dag and B = V Z V^dag both lie in C_k(1) with orthogonal Bloch vectors,
    and C = V Y V^dag = i A B has Bloch vector u x v, then C in C_k(1) automatically. -/
theorem theorem4_single_qubit_all_k_closure (D : IntegralDomain) (S : SingleQubitSystem D)
    (A B : S.G)
    (hA : S.Ck A) (hB : S.Ck B)
    (horth : Vec3.dot D (S.bloch A) (S.bloch B) = D.zero)
    (hcross : S.bloch (S.mul S.phaseI (S.mul A B)) = Vec3.cross D (S.bloch A) (S.bloch B)) :
    S.Ck (S.mul S.phaseI (S.mul A B)) := by
  rcases S.sc_rot180 A hA with ⟨iA, jA, hrotA⟩
  rcases S.sc_rot180 B hB with ⟨iB, jB, hrotB⟩
  have hplA := Vec3.bloch_rot180_axis_to_axis_inCoordPlane D (S.bloch A) iA jA hrotA
  have hplB := Vec3.bloch_rot180_axis_to_axis_inCoordPlane D (S.bloch B) iB jB hrotB
  rcases Vec3.bloch_orthogonality_dichotomy D (S.bloch A) (S.bloch B) horth hplA hplB with
    hshare | haxA | haxB
  · have haxC : Vec3.OnCoordAxis D (S.bloch (S.mul S.phaseI (S.mul A B))) := by
      rw [hcross]
      exact Vec3.cross_on_axis_of_share_plane D (S.bloch A) (S.bloch B) hshare
    exact S.C1_subset_Ck _ (S.in_C1_of_axis _ haxC)
  · have hAC1 : S.C1 A := S.in_C1_of_axis A haxA
    exact S.Ck_phaseI_mul _ (S.Ck_mul_C1_left A B hAC1 hB)
  · have hBC1 : S.C1 B := S.in_C1_of_axis B haxB
    exact S.Ck_phaseI_mul _ (S.Ck_mul_C1_right A B hA hBC1)

-- ============================================================================
-- SECTION 2: THEOREM 5 — SINGLE-QUTRIT CLOSURE (d=3, n=1, ALL k >= 1)
-- ============================================================================

/-- Abstract single-qutrit Clifford-hierarchy level system at ANY k >= 1,
    bundling the exact de Silva-Lautsch (arXiv:2501.07939) structural theorems:
    inverse-closure of C_k^(3)(1), Main Lemma 1, and Main Lemma 2. -/
structure QutritLevelSystem where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  omega : G
  Z : G
  X : G
  C2 : G → Prop
  DX : G → Prop
  Ck : G → Prop
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_inv : ∀ a, mul a (inv a) = one
  inv_mul : ∀ a, mul (inv a) a = one
  omega_central : ∀ a, mul omega a = mul a omega
  Z_pow3 : mul Z (mul Z Z) = one
  X_pow3 : mul X (mul X X) = one
  ZX_weyl : mul Z X = mul omega (mul X Z)
  /-- Inverse closure of C_k^(3)(1) (de Silva-Lautsch 2501.07939 Main Thm & Cor. 1). -/
  Ck_inv_closed : ∀ m, Ck m → Ck (inv m)
  /-- Phase invariance of C_k^(3)(1). -/
  Ck_omega_mul : ∀ m, Ck m → Ck (mul omega m)
  /-- Semidirect product DX = D_k^(3) <X> is a subgroup. -/
  DX_one : DX one
  DX_mul : ∀ a b, DX a → DX b → DX (mul a b)
  /-- C (D_k^(3) <X>) C^dag <= C_k^(3)(1) for all Cliffords C in C_2^(3)(1). -/
  DX_conj_subset_Ck : ∀ C m, C2 C → DX m → Ck (mul (mul C m) (inv C))
  /-- Main Lemma 1 (2501.07939): order-3 gate U in C_k with U^2 in C_k is Clifford-conjugate to DX. -/
  main_lemma_1 : ∀ U, Ck U → mul U (mul U U) = one → Ck (mul U U) →
    ∃ C, C2 C ∧ DX (mul (mul (inv C) U) C)
  /-- Main Lemma 2 (2501.07939): Weyl pair individually conjugate to DX is jointly conjugate to DX. -/
  main_lemma_2 : ∀ U V,
    mul U (mul U U) = one → mul V (mul V V) = one → mul U V = mul omega (mul V U) →
    (∃ C1, C2 C1 ∧ DX (mul (mul (inv C1) U) C1)) →
    (∃ C2', C2 C2' ∧ DX (mul (mul (inv C2') V) C2')) →
    ∃ C, C2 C ∧ DX (mul (mul (inv C) U) C) ∧ DX (mul (mul (inv C) V) C)

namespace QutritLevelSystem

def pow (Q : QutritLevelSystem) (a : Q.G) : Nat → Q.G
  | 0 => Q.one
  | n + 1 => Q.mul a (pow Q a n)

def conj (Q : QutritLevelSystem) (g a : Q.G) : Q.G :=
  Q.mul (Q.mul g a) (Q.inv g)

theorem conj_one (Q : QutritLevelSystem) (g : Q.G) : Q.conj g Q.one = Q.one := by
  simp only [conj, Q.mul_one, Q.mul_inv]

theorem inv_unique (Q : QutritLevelSystem) {a b : Q.G} (h : Q.mul a b = Q.one) : b = Q.inv a := by
  calc b = Q.mul Q.one b := (Q.one_mul b).symm
    _ = Q.mul (Q.mul (Q.inv a) a) b := by rw [Q.inv_mul]
    _ = Q.mul (Q.inv a) (Q.mul a b) := Q.mul_assoc _ _ _
    _ = Q.inv a := by rw [h, Q.mul_one]

theorem inv_inv (Q : QutritLevelSystem) (a : Q.G) : Q.inv (Q.inv a) = a :=
  (Q.inv_unique (Q.inv_mul a)).symm

theorem conj_mul (Q : QutritLevelSystem) (g a b : Q.G) :
    Q.conj g (Q.mul a b) = Q.mul (Q.conj g a) (Q.conj g b) := by
  simp only [conj]
  calc Q.mul (Q.mul g (Q.mul a b)) (Q.inv g)
      = Q.mul (Q.mul (Q.mul g a) (Q.mul Q.one b)) (Q.inv g) := by
          simp only [Q.one_mul, Q.mul_assoc]
    _ = Q.mul (Q.mul (Q.mul g a) (Q.mul (Q.mul (Q.inv g) g) b)) (Q.inv g) := by
          rw [Q.inv_mul]
    _ = Q.mul (Q.mul (Q.mul g a) (Q.inv g)) (Q.mul (Q.mul g b) (Q.inv g)) := by
          simp only [Q.mul_assoc]

theorem conj_pow (Q : QutritLevelSystem) (g a : Q.G) (n : Nat) :
    Q.conj g (Q.pow a n) = Q.pow (Q.conj g a) n := by
  induction n with
  | zero => exact Q.conj_one g
  | succ n ih => simp only [pow, Q.conj_mul, ih]

theorem conj_omega (Q : QutritLevelSystem) (g : Q.G) : Q.conj g Q.omega = Q.omega := by
  simp only [conj]
  rw [← Q.omega_central g, Q.mul_assoc, Q.mul_inv, Q.mul_one]

theorem conj_inv_cancel (Q : QutritLevelSystem) (C a : Q.G) :
    Q.conj C (Q.conj (Q.inv C) a) = a := by
  simp only [conj, Q.inv_inv]
  calc Q.mul (Q.mul C (Q.mul (Q.mul (Q.inv C) a) C)) (Q.inv C)
      = Q.mul (Q.mul (Q.mul C (Q.inv C)) a) (Q.mul C (Q.inv C)) := by
          simp only [Q.mul_assoc]
    _ = a := by rw [Q.mul_inv, Q.one_mul, Q.mul_one]

/-- Key d = 3 identity: if u^3 = 1 then u^2 = u^{-1}. -/
theorem sq_eq_inv_of_pow3 (Q : QutritLevelSystem) (u : Q.G)
    (h : Q.mul u (Q.mul u u) = Q.one) : Q.mul u u = Q.inv u := by
  calc Q.mul u u
      = Q.mul (Q.mul u u) Q.one := (Q.mul_one _).symm
    _ = Q.mul (Q.mul u u) (Q.mul u (Q.inv u)) := by rw [Q.mul_inv]
    _ = Q.mul (Q.mul u (Q.mul u u)) (Q.inv u) := by simp only [Q.mul_assoc]
    _ = Q.inv u := by rw [h, Q.one_mul]

theorem DX_pow (Q : QutritLevelSystem) (m : Q.G) (hm : Q.DX m) (n : Nat) :
    Q.DX (Q.pow m n) := by
  induction n with
  | zero => exact Q.DX_one
  | succ n ih => exact Q.DX_mul m (Q.pow m n) hm ih

theorem Ck_omega_pow_mul (Q : QutritLevelSystem) (c : Nat) (m : Q.G) (hm : Q.Ck m) :
    Q.Ck (Q.mul (Q.pow Q.omega c) m) := by
  induction c with
  | zero => simp only [pow, Q.one_mul]; exact hm
  | succ c ih =>
    simp only [pow, Q.mul_assoc]
    exact Q.Ck_omega_mul _ ih

end QutritLevelSystem

/-- **THEOREM 5 (Single-Qutrit Closure, d = 3, n = 1, ALL k >= 1):**
    For any g in U(3), if g Z g^dag in C_k^(3)(1) and g X g^dag in C_k^(3)(1),
    then there exists a single Clifford C in C_2^(3)(1) jointly conjugating both
    into the subgroup D_k^(3) <X>, and g (omega^c Z^a X^b) g^dag in C_k^(3)(1)
    for ALL a, b, c : Nat (so g in C_{k+1}^(3)(1)). -/
theorem theorem5_single_qutrit_all_k_closure (Q : QutritLevelSystem) (g : Q.G)
    (hZ : Q.Ck (Q.conj g Q.Z)) (hX : Q.Ck (Q.conj g Q.X)) :
    (∃ C, Q.C2 C ∧ Q.DX (Q.conj (Q.inv C) (Q.conj g Q.Z)) ∧
                   Q.DX (Q.conj (Q.inv C) (Q.conj g Q.X))) ∧
    ∀ a b c : Nat, Q.Ck (Q.conj g (Q.mul (Q.pow Q.omega c) (Q.mul (Q.pow Q.Z a) (Q.pow Q.X b)))) := by
  let U := Q.conj g Q.Z
  let V := Q.conj g Q.X
  have hU3 : Q.mul U (Q.mul U U) = Q.one := by
    change Q.mul (Q.conj g Q.Z) (Q.mul (Q.conj g Q.Z) (Q.conj g Q.Z)) = Q.one
    rw [← Q.conj_mul, ← Q.conj_mul, Q.Z_pow3, Q.conj_one]
  have hV3 : Q.mul V (Q.mul V V) = Q.one := by
    change Q.mul (Q.conj g Q.X) (Q.mul (Q.conj g Q.X) (Q.conj g Q.X)) = Q.one
    rw [← Q.conj_mul, ← Q.conj_mul, Q.X_pow3, Q.conj_one]
  have hUV : Q.mul U V = Q.mul Q.omega (Q.mul V U) := by
    change Q.mul (Q.conj g Q.Z) (Q.conj g Q.X) = Q.mul Q.omega (Q.mul (Q.conj g Q.X) (Q.conj g Q.Z))
    rw [← Q.conj_mul, Q.ZX_weyl, Q.conj_mul, Q.conj_omega, Q.conj_mul]
  have hU2 : Q.Ck (Q.mul U U) := by
    rw [Q.sq_eq_inv_of_pow3 U hU3]
    exact Q.Ck_inv_closed U hZ
  have hV2 : Q.Ck (Q.mul V V) := by
    rw [Q.sq_eq_inv_of_pow3 V hV3]
    exact Q.Ck_inv_closed V hX
  have hConjU := Q.main_lemma_1 U hZ hU3 hU2
  have hConjV := Q.main_lemma_1 V hX hV3 hV2
  rcases Q.main_lemma_2 U V hU3 hV3 hUV hConjU hConjV with ⟨C, hC2, hU', hV'⟩
  have hU'c : Q.DX (Q.conj (Q.inv C) U) := by
    simp only [QutritLevelSystem.conj, Q.inv_inv]; exact hU'
  have hV'c : Q.DX (Q.conj (Q.inv C) V) := by
    simp only [QutritLevelSystem.conj, Q.inv_inv]; exact hV'
  refine ⟨⟨C, hC2, hU'c, hV'c⟩, ?_⟩
  intro a b c
  rw [Q.conj_mul, Q.conj_pow, Q.conj_omega, Q.conj_mul, Q.conj_pow, Q.conj_pow]
  have hprod : Q.mul (Q.pow U a) (Q.pow V b) =
      Q.conj C (Q.mul (Q.pow (Q.conj (Q.inv C) U) a) (Q.pow (Q.conj (Q.inv C) V) b)) := by
    rw [Q.conj_mul, Q.conj_pow, Q.conj_pow, Q.conj_inv_cancel, Q.conj_inv_cancel]
  change Q.Ck (Q.mul (Q.pow Q.omega c) (Q.mul (Q.pow U a) (Q.pow V b)))
  rw [hprod]
  apply Q.Ck_omega_pow_mul
  exact Q.DX_conj_subset_Ck C _ hC2 (Q.DX_mul _ _ (Q.DX_pow _ hU'c a) (Q.DX_pow _ hV'c b))

/-- Helper power for order-5 reduction. -/
def grpPow {G : Type} (one : G) (mul : G → G → G) (u : G) : Nat → G
  | 0 => one
  | n + 1 => mul u (grpPow one mul u n)

/-- Corollary 5b (Order-5 Inverse-Closure Reduction for d = 5, n = 1, k = 3):
    If u^5 = 1 in an inverse-closed set Ck containing 1, u, and u^2, then u^r in Ck for ALL r. -/
theorem ququint_all_powers_of_square_in_Ck
    {G : Type} (one : G) (mul : G → G → G) (inv : G → G)
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (one_mul : ∀ a, mul one a = a) (mul_one : ∀ a, mul a one = a)
    (mul_inv : ∀ a, mul a (inv a) = one)
    (Ck : G → Prop) (h1 : Ck one) (hinv : ∀ x, Ck x → Ck (inv x))
    (u : G) (hu : Ck u) (hu2 : Ck (mul u u))
    (hu5 : mul u (mul u (mul u (mul u u))) = one) :
    ∀ r : Nat, Ck (grpPow one mul u r) := by
  have hcomm : ∀ n, mul u (grpPow one mul u n) = mul (grpPow one mul u n) u := by
    intro n
    induction n with
    | zero => simp only [grpPow, one_mul, mul_one]
    | succ n ihn =>
      rw [grpPow, mul_assoc, ← ihn]
  have hp_add : ∀ a b, grpPow one mul u (a + b) = mul (grpPow one mul u a) (grpPow one mul u b) := by
    intro a b
    induction b with
    | zero => simp only [Nat.add_zero, grpPow, mul_one]
    | succ b ih =>
      have hsucc : a + (b + 1) = (a + b) + 1 := by omega
      rw [hsucc, grpPow, ih, grpPow, ← mul_assoc, hcomm a, mul_assoc]
  have hp5 : grpPow one mul u 5 = one := by
    simp only [grpPow, mul_one]; exact hu5
  have hmul5 : ∀ q, grpPow one mul u (5 * q) = one := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      have : 5 * (q + 1) = 5 * q + 5 := by omega
      rw [this, hp_add, ih, hp5, one_mul]
  have hp_mod5 : ∀ r, grpPow one mul u r = grpPow one mul u (r % 5) := by
    intro r
    have hdiv : r = 5 * (r / 5) + r % 5 := (Nat.div_add_mod r 5).symm
    conv => lhs; rw [hdiv]
    rw [hp_add, hmul5, one_mul]
  have hp0 : Ck (grpPow one mul u 0) := h1
  have hp1 : Ck (grpPow one mul u 1) := by simp only [grpPow, mul_one]; exact hu
  have hp2 : Ck (grpPow one mul u 2) := by simp only [grpPow, mul_one]; exact hu2
  have hp3 : Ck (grpPow one mul u 3) := by
    have heq : grpPow one mul u 3 = inv (mul u u) := by
      have hmul : mul (grpPow one mul u 3) (mul u u) = one := by
        simp only [grpPow, mul_one, mul_assoc]; exact hu5
      calc grpPow one mul u 3 = mul (grpPow one mul u 3) one := (mul_one _).symm
        _ = mul (grpPow one mul u 3) (mul (mul u u) (inv (mul u u))) := by rw [mul_inv]
        _ = mul (mul (grpPow one mul u 3) (mul u u)) (inv (mul u u)) := (mul_assoc _ _ _).symm
        _ = inv (mul u u) := by rw [hmul, one_mul]
    rw [heq]; exact hinv _ hu2
  have hp4 : Ck (grpPow one mul u 4) := by
    have heq : grpPow one mul u 4 = inv u := by
      have hmul : mul (grpPow one mul u 4) u = one := by
        simp only [grpPow, mul_one, mul_assoc]; exact hu5
      calc grpPow one mul u 4 = mul (grpPow one mul u 4) one := (mul_one _).symm
        _ = mul (grpPow one mul u 4) (mul u (inv u)) := by rw [mul_inv]
        _ = mul (mul (grpPow one mul u 4) u) (inv u) := (mul_assoc _ _ _).symm
        _ = inv u := by rw [hmul, one_mul]
    rw [heq]; exact hinv _ hu
  intro r
  rw [hp_mod5 r]
  have hlt : r % 5 < 5 := Nat.mod_lt r (by decide)
  match h : r % 5 with
  | 0 => exact hp0
  | 1 => exact hp1
  | 2 => exact hp2
  | 3 => exact hp3
  | 4 => exact hp4
  | k + 5 => omega

-- ============================================================================
-- SECTION 3: THEOREM 6 — 1-CONTROL CLIFFORD LEVEL & C_3 INVOLUTION CLOSURE
-- ============================================================================

/-- Abstract m-qubit target unitary group with finite-phase Pauli subgroup Pauli4
    ({+-1, +-i} * P_0), capturing exact Clifford hierarchy levels C_k(m). -/
structure TargetGroup where
  G : Type
  one : G
  negOne : G
  mul : G → G → G
  inv : G → G
  Pauli4 : G → Prop
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_inv : ∀ a, mul a (inv a) = one
  inv_mul : ∀ a, mul (inv a) a = one
  negOne_comm : ∀ a, mul negOne a = mul a negOne
  negOne_sq : mul negOne negOne = one
  pauli4_one : Pauli4 one
  pauli4_negOne : Pauli4 negOne
  pauli4_mul : ∀ a b, Pauli4 a → Pauli4 b → Pauli4 (mul a b)
  pauli4_sq_sign : ∀ a, Pauli4 a → mul a a = one ∨ mul a a = negOne
  pauli4_comm_sign : ∀ a b, Pauli4 a → Pauli4 b →
    mul a b = mul b a ∨ mul a b = mul negOne (mul b a)

namespace TargetGroup

def IsSign (T : TargetGroup) (s : T.G) : Prop :=
  s = T.one ∨ s = T.negOne

def pow (T : TargetGroup) (a : T.G) : Nat → T.G
  | 0 => T.one
  | n + 1 => T.mul a (pow T a n)

def conj (T : TargetGroup) (g a : T.G) : T.G :=
  T.mul (T.mul g a) (T.inv g)

/-- Target Clifford hierarchy: level 1 = Pauli4, level k+2 = conjugates Pauli4 into level k+1. -/
def InTargetCH (T : TargetGroup) : Nat → T.G → Prop
  | 0, _ => False
  | 1, g => T.Pauli4 g
  | k + 2, g => ∀ p, T.Pauli4 p → InTargetCH T (k + 1) (T.conj g p)

/-- Target Clifford group C_2(m) (both g and g^{-1} normalize Pauli4). -/
def IsClifford (T : TargetGroup) (g : T.G) : Prop :=
  T.InTargetCH 2 g ∧ T.InTargetCH 2 (T.inv g)

theorem isSign_one (T : TargetGroup) : T.IsSign T.one := Or.inl rfl
theorem isSign_negOne (T : TargetGroup) : T.IsSign T.negOne := Or.inr rfl

theorem isSign_comm (T : TargetGroup) {s : T.G} (hs : T.IsSign s) (x : T.G) :
    T.mul s x = T.mul x s := by
  rcases hs with rfl | rfl
  · rw [T.one_mul, T.mul_one]
  · exact T.negOne_comm x

theorem isSign_sq (T : TargetGroup) {s : T.G} (hs : T.IsSign s) : T.mul s s = T.one := by
  rcases hs with rfl | rfl
  · exact T.one_mul T.one
  · exact T.negOne_sq

theorem isSign_mul (T : TargetGroup) {s t : T.G} (hs : T.IsSign s) (ht : T.IsSign t) :
    T.IsSign (T.mul s t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · rw [T.one_mul]; exact Or.inl rfl
  · rw [T.one_mul]; exact Or.inr rfl
  · rw [T.mul_one]; exact Or.inr rfl
  · rw [T.negOne_sq]; exact Or.inl rfl

theorem isSign_pauli4 (T : TargetGroup) {s : T.G} (hs : T.IsSign s) : T.Pauli4 s := by
  rcases hs with rfl | rfl
  · exact T.pauli4_one
  · exact T.pauli4_negOne

theorem inv_unique (T : TargetGroup) {a b : T.G} (h : T.mul a b = T.one) : b = T.inv a := by
  calc b = T.mul T.one b := (T.one_mul b).symm
    _ = T.mul (T.mul (T.inv a) a) b := by rw [T.inv_mul]
    _ = T.mul (T.inv a) (T.mul a b) := T.mul_assoc _ _ _
    _ = T.inv a := by rw [h, T.mul_one]

theorem inv_inv (T : TargetGroup) (a : T.G) : T.inv (T.inv a) = a :=
  (T.inv_unique (T.inv_mul a)).symm

theorem inv_one (T : TargetGroup) : T.inv T.one = T.one :=
  (T.inv_unique (T.one_mul T.one)).symm

theorem inv_mul_eq (T : TargetGroup) (a b : T.G) :
    T.inv (T.mul a b) = T.mul (T.inv b) (T.inv a) := by
  symm
  apply T.inv_unique
  calc T.mul (T.mul a b) (T.mul (T.inv b) (T.inv a))
      = T.mul a (T.mul (T.mul b (T.inv b)) (T.inv a)) := by simp only [T.mul_assoc]
    _ = T.one := by rw [T.mul_inv, T.one_mul, T.mul_inv]

theorem isSign_inv (T : TargetGroup) {s : T.G} (hs : T.IsSign s) : T.inv s = s :=
  (T.inv_unique (T.isSign_sq hs)).symm

theorem pauli4_inv_eq_sign_mul (T : TargetGroup) {p : T.G} (hp : T.Pauli4 p) :
    ∃ s, T.IsSign s ∧ T.inv p = T.mul s p := by
  rcases T.pauli4_sq_sign p hp with h1 | hn1
  · refine ⟨T.one, Or.inl rfl, ?_⟩
    rw [T.one_mul]
    exact (T.inv_unique h1).symm
  · refine ⟨T.negOne, Or.inr rfl, ?_⟩
    symm
    apply T.inv_unique
    calc T.mul p (T.mul T.negOne p)
        = T.mul T.negOne (T.mul p p) := by rw [← T.mul_assoc, ← T.negOne_comm p, T.mul_assoc]
      _ = T.one := by rw [hn1, T.negOne_sq]

theorem pauli4_inv (T : TargetGroup) {p : T.G} (hp : T.Pauli4 p) : T.Pauli4 (T.inv p) := by
  rcases T.pauli4_inv_eq_sign_mul hp with ⟨s, hs, hinv⟩
  rw [hinv]
  exact T.pauli4_mul s p (T.isSign_pauli4 hs) hp

theorem pauli4_comm_ex (T : TargetGroup) {a b : T.G} (ha : T.Pauli4 a) (hb : T.Pauli4 b) :
    ∃ s, T.IsSign s ∧ T.mul a b = T.mul s (T.mul b a) := by
  rcases T.pauli4_comm_sign a b ha hb with h1 | h2
  · exact ⟨T.one, Or.inl rfl, by rw [T.one_mul]; exact h1⟩
  · exact ⟨T.negOne, Or.inr rfl, h2⟩

theorem pauli4_conj_sign (T : TargetGroup) {a b : T.G} (ha : T.Pauli4 a) (hb : T.Pauli4 b) :
    ∃ s, T.IsSign s ∧ T.conj a b = T.mul s b := by
  rcases T.pauli4_comm_ex ha hb with ⟨s, hs, hcomm⟩
  refine ⟨s, hs, ?_⟩
  simp only [conj, hcomm]
  rw [T.mul_assoc, T.mul_assoc, T.mul_inv, T.mul_one]

theorem conj_one (T : TargetGroup) (g : T.G) : T.conj g T.one = T.one := by
  simp only [conj, T.mul_one, T.mul_inv]

theorem conj_mul (T : TargetGroup) (g a b : T.G) :
    T.conj g (T.mul a b) = T.mul (T.conj g a) (T.conj g b) := by
  simp only [conj]
  calc T.mul (T.mul g (T.mul a b)) (T.inv g)
      = T.mul (T.mul (T.mul g a) (T.mul T.one b)) (T.inv g) := by
          simp only [T.one_mul, T.mul_assoc]
    _ = T.mul (T.mul (T.mul g a) (T.mul (T.mul (T.inv g) g) b)) (T.inv g) := by
          rw [T.inv_mul]
    _ = T.mul (T.mul (T.mul g a) (T.inv g)) (T.mul (T.mul g b) (T.inv g)) := by
          simp only [T.mul_assoc]

theorem conj_sign (T : TargetGroup) (g : T.G) {s : T.G} (hs : T.IsSign s) :
    T.conj g s = s := by
  simp only [conj]
  rw [← T.isSign_comm hs g, T.mul_assoc, T.mul_inv, T.mul_one]

theorem conj_sign_left (T : TargetGroup) {s : T.G} (hs : T.IsSign s) (g a : T.G) :
    T.conj (T.mul s g) a = T.conj g a := by
  simp only [conj, T.inv_mul_eq, T.isSign_inv hs]
  calc T.mul (T.mul (T.mul s g) a) (T.mul (T.inv g) s)
      = T.mul (T.mul s (T.mul (T.mul g a) (T.inv g))) s := by simp only [T.mul_assoc]
    _ = T.mul (T.mul s s) (T.mul (T.mul g a) (T.inv g)) := by
          rw [T.mul_assoc, ← T.isSign_comm hs (T.mul (T.mul g a) (T.inv g)), ← T.mul_assoc]
    _ = T.mul (T.mul g a) (T.inv g) := by rw [T.isSign_sq hs, T.one_mul]

theorem isClifford_one (T : TargetGroup) : T.IsClifford T.one := by
  constructor
  · intro p hp; simp only [conj, T.one_mul, T.inv_one, T.mul_one]; exact hp
  · intro p hp; simp only [conj, T.inv_one, T.one_mul, T.mul_one]; exact hp

theorem isClifford_of_pauli4 (T : TargetGroup) {p : T.G} (hp : T.Pauli4 p) : T.IsClifford p := by
  constructor
  · intro q hq
    rcases T.pauli4_conj_sign hp hq with ⟨s, hs, h⟩
    rw [h]; exact T.pauli4_mul s q (T.isSign_pauli4 hs) hq
  · intro q hq
    rcases T.pauli4_conj_sign (T.pauli4_inv hp) hq with ⟨s, hs, h⟩
    rw [h]; exact T.pauli4_mul s q (T.isSign_pauli4 hs) hq

theorem isClifford_inv (T : TargetGroup) {g : T.G} (hg : T.IsClifford g) :
    T.IsClifford (T.inv g) := by
  refine ⟨hg.2, ?_⟩
  rw [T.inv_inv]
  exact hg.1

theorem isClifford_mul (T : TargetGroup) {a b : T.G}
    (ha : T.IsClifford a) (hb : T.IsClifford b) : T.IsClifford (T.mul a b) := by
  constructor
  · intro p hp
    have heq : T.conj (T.mul a b) p = T.conj a (T.conj b p) := by
      simp only [conj, T.inv_mul_eq, T.mul_assoc]
    rw [heq]
    exact ha.1 _ (hb.1 p hp)
  · intro p hp
    have heq : T.conj (T.inv (T.mul a b)) p = T.conj (T.inv b) (T.conj (T.inv a) p) := by
      simp only [conj, T.inv_mul_eq, T.inv_inv, T.mul_assoc]
    rw [heq]
    exact hb.2 _ (ha.2 p hp)

theorem isClifford_pow (T : TargetGroup) {g : T.G} (hg : T.IsClifford g) (n : Nat) :
    T.IsClifford (T.pow g n) := by
  induction n with
  | zero => exact T.isClifford_one
  | succ n ih => exact T.isClifford_mul hg ih

theorem pow_add (T : TargetGroup) (a : T.G) (m n : Nat) :
    T.pow a (m + n) = T.mul (T.pow a m) (T.pow a n) := by
  induction m with
  | zero => simp only [Nat.zero_add, pow, T.one_mul]
  | succ m ih =>
    have : m + 1 + n = (m + n) + 1 := by omega
    rw [this, pow, ih, pow, T.mul_assoc]

theorem pow_mul (T : TargetGroup) (a : T.G) (m n : Nat) :
    T.pow a (m * n) = T.pow (T.pow a m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    have : m * (n + 1) = m + m * n := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [this, T.pow_add, ih, pow]

theorem inv_pow (T : TargetGroup) (a : T.G) (n : Nat) :
    T.inv (T.pow a n) = T.pow (T.inv a) n := by
  induction n with
  | zero => exact T.inv_one
  | succ n ih =>
    have hcomm : ∀ k, T.mul (T.pow (T.inv a) k) (T.inv a) = T.mul (T.inv a) (T.pow (T.inv a) k) := by
      intro k
      induction k with
      | zero => simp only [pow, T.one_mul, T.mul_one]
      | succ k ihk => simp only [pow, T.mul_assoc, ihk]
    rw [pow, T.inv_mul_eq, ih, hcomm, pow]

/-- Exact power-of-2 Pauli absorption lemma:
    If P in Pauli4 and X is Clifford, then for every j : Nat,
    (P * X)^(2^j) = Q * X^(2^j) for some Q in Pauli4. -/
theorem pauli4_mul_clifford_pow2 (T : TargetGroup) (j : Nat) :
    ∀ (P X : T.G), T.Pauli4 P → T.IsClifford X →
      ∃ Q, T.Pauli4 Q ∧ T.pow (T.mul P X) (2 ^ j) = T.mul Q (T.pow X (2 ^ j)) := by
  induction j with
  | zero =>
    intro P X hP _
    refine ⟨P, hP, ?_⟩
    simp only [Nat.pow_zero, pow, T.mul_one]
  | succ j ih =>
    intro P X hP hX
    rcases ih P X hP hX with ⟨Q, hQ, hpow⟩
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    rw [h2, T.pow_add, T.pow_add, hpow]
    let Xj := T.pow X (2 ^ j)
    have hXj : T.IsClifford Xj := T.isClifford_pow hX (2 ^ j)
    refine ⟨T.mul Q (T.conj Xj Q), T.pauli4_mul Q _ hQ (hXj.1 Q hQ), ?_⟩
    simp only [conj]
    calc T.mul (T.mul Q Xj) (T.mul Q Xj)
        = T.mul Q (T.mul (T.mul Xj Q) (T.mul T.one Xj)) := by
            rw [T.one_mul]; simp only [T.mul_assoc]
      _ = T.mul Q (T.mul (T.mul Xj Q) (T.mul (T.mul (T.inv Xj) Xj) Xj)) := by
            rw [T.inv_mul]
      _ = T.mul (T.mul Q (T.mul (T.mul Xj Q) (T.inv Xj))) (T.mul Xj Xj) := by
            simp only [T.mul_assoc]

/-- Any W in C_3 conjugates every P in Pauli4 to a Clifford C_P with C_P^2 = +-1
    (hence automatically C_P^{-1} in C_2 as well, i.e. IsClifford C_P). -/
theorem isClifford_conj_of_C3 (T : TargetGroup) (W : T.G)
    (hW3 : T.InTargetCH 3 W) {P : T.G} (hP : T.Pauli4 P) :
    T.IsClifford (T.conj W P) ∧ T.IsSign (T.mul (T.conj W P) (T.conj W P)) := by
  have hC2 : T.InTargetCH 2 (T.conj W P) := hW3 P hP
  have hsqSign : T.IsSign (T.mul (T.conj W P) (T.conj W P)) := by
    have hsq : T.mul (T.conj W P) (T.conj W P) = T.conj W (T.mul P P) := (T.conj_mul W P P).symm
    rw [hsq]
    rcases T.pauli4_sq_sign P hP with h1 | hn1
    · rw [h1, T.conj_one]; exact Or.inl rfl
    · rw [hn1, T.conj_sign W (Or.inr rfl)]; exact Or.inr rfl
  refine ⟨⟨hC2, ?_⟩, hsqSign⟩
  rcases hsqSign with h1 | hn1
  · have hinv : T.inv (T.conj W P) = T.conj W P := (T.inv_unique h1).symm
    rw [hinv]; exact hC2
  · have hinv : T.inv (T.conj W P) = T.mul T.negOne (T.conj W P) := by
      symm
      apply T.inv_unique
      calc T.mul (T.conj W P) (T.mul T.negOne (T.conj W P))
          = T.mul T.negOne (T.mul (T.conj W P) (T.conj W P)) := by
              rw [← T.mul_assoc, ← T.negOne_comm, T.mul_assoc]
        _ = T.one := by rw [hn1, T.negOne_sq]
    intro q hq
    rw [hinv, T.conj_sign_left (Or.inr rfl)]
    exact hC2 q hq

end TargetGroup

/-- 1-control 2x2 block-monomial group over a target group T:
    - flip = false: diag(b0, b1)
    - flip = true:  X_0 * diag(b0, b1) = [[0, b1], [b0, 0]]. -/
structure Block2 (G : Type) where
  flip : Bool
  b0   : G
  b1   : G

namespace Block2

def one (T : TargetGroup) : Block2 T.G :=
  ⟨false, T.one, T.one⟩

def ctrl0 (T : TargetGroup) (W : T.G) : Block2 T.G :=
  ⟨false, T.one, W⟩

def mul (T : TargetGroup) (x y : Block2 T.G) : Block2 T.G :=
  ⟨xor x.flip y.flip,
   T.mul (if y.flip then x.b1 else x.b0) y.b0,
   T.mul (if y.flip then x.b0 else x.b1) y.b1⟩

def inv (T : TargetGroup) (x : Block2 T.G) : Block2 T.G :=
  ⟨x.flip,
   if x.flip then T.inv x.b1 else T.inv x.b0,
   if x.flip then T.inv x.b0 else T.inv x.b1⟩

def conj (T : TargetGroup) (x p : Block2 T.G) : Block2 T.G :=
  mul T (mul T x p) (inv T x)

/-- Exact (m+1)-qubit Pauli predicate on Block2 T.G:
    X_0^a Z_0^b \otimes P (up to {+-1, +-i} phase). -/
def IsBlockPauli (T : TargetGroup) (p : Block2 T.G) : Prop :=
  ∃ P s, T.Pauli4 P ∧ T.IsSign s ∧ p.b0 = P ∧ p.b1 = T.mul s P

/-- Recursive Clifford hierarchy on (m+1)-qubit block operators:
    level 1 = IsBlockPauli, level k+2 = conjugates IsBlockPauli into level k+1. -/
def InBlockCH (T : TargetGroup) : Nat → Block2 T.G → Prop
  | 0, _ => False
  | 1, x => IsBlockPauli T x
  | k + 2, x => ∀ p, IsBlockPauli T p → InBlockCH T (k + 1) (conj T x p)

private theorem eq_of_fields {G : Type} {p : Block2 G} {a b : G}
    (h0 : p.b0 = a) (h1 : p.b1 = b) : p = ⟨p.flip, a, b⟩ := by
  cases p; dsimp only at h0 h1; rw [h0, h1]

private theorem conj_false_false (T : TargetGroup) (b0 b1 P s : T.G) (hs : T.IsSign s) :
    conj T ⟨false, b0, b1⟩ ⟨false, P, T.mul s P⟩ =
    ⟨false, T.conj b0 P, T.mul s (T.conj b1 P)⟩ := by
  simp only [conj, mul, inv, TargetGroup.conj, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  calc T.mul (T.mul b1 (T.mul s P)) (T.inv b1)
      = T.mul (T.mul (T.mul b1 s) P) (T.inv b1) := by simp only [T.mul_assoc]
    _ = T.mul (T.mul (T.mul s b1) P) (T.inv b1) := by rw [← T.isSign_comm hs b1]
    _ = T.mul s (T.mul (T.mul b1 P) (T.inv b1)) := by simp only [T.mul_assoc]

private theorem conj_false_true (T : TargetGroup) (b0 b1 P s : T.G) (hs : T.IsSign s) :
    conj T ⟨false, b0, b1⟩ ⟨true, P, T.mul s P⟩ =
    ⟨true, T.mul (T.mul b1 P) (T.inv b0), T.mul s (T.mul (T.mul b0 P) (T.inv b1))⟩ := by
  simp only [conj, mul, inv, Bool.xor_true, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  calc T.mul (T.mul b0 (T.mul s P)) (T.inv b1)
      = T.mul (T.mul (T.mul b0 s) P) (T.inv b1) := by simp only [T.mul_assoc]
    _ = T.mul (T.mul (T.mul s b0) P) (T.inv b1) := by rw [← T.isSign_comm hs b0]
    _ = T.mul s (T.mul (T.mul b0 P) (T.inv b1)) := by simp only [T.mul_assoc]

private theorem conj_true_false (T : TargetGroup) (b0 b1 P s : T.G) (hs : T.IsSign s) :
    conj T ⟨true, b0, b1⟩ ⟨false, P, T.mul s P⟩ =
    ⟨false, T.mul s (T.conj b1 P), T.conj b0 P⟩ := by
  simp only [conj, mul, inv, TargetGroup.conj, Bool.xor_false, Bool.xor_self,
    Bool.false_eq_true, ↓reduceIte]
  congr 1
  calc T.mul (T.mul b1 (T.mul s P)) (T.inv b1)
      = T.mul (T.mul (T.mul b1 s) P) (T.inv b1) := by simp only [T.mul_assoc]
    _ = T.mul (T.mul (T.mul s b1) P) (T.inv b1) := by rw [← T.isSign_comm hs b1]
    _ = T.mul s (T.mul (T.mul b1 P) (T.inv b1)) := by simp only [T.mul_assoc]

private theorem conj_true_true (T : TargetGroup) (b0 b1 P s : T.G) (hs : T.IsSign s) :
    conj T ⟨true, b0, b1⟩ ⟨true, P, T.mul s P⟩ =
    ⟨true, T.mul s (T.mul (T.mul b0 P) (T.inv b1)), T.mul (T.mul b1 P) (T.inv b0)⟩ := by
  simp only [conj, mul, inv, Bool.xor_self, Bool.xor_true, ↓reduceIte]
  congr 1
  calc T.mul (T.mul b0 (T.mul s P)) (T.inv b1)
      = T.mul (T.mul (T.mul b0 s) P) (T.inv b1) := by simp only [T.mul_assoc]
    _ = T.mul (T.mul (T.mul s b0) P) (T.inv b1) := by rw [← T.isSign_comm hs b0]
    _ = T.mul s (T.mul (T.mul b0 P) (T.inv b1)) := by simp only [T.mul_assoc]

/-- Master C_2 Lemma: For ANY flip f and target Clifford b0 with b1 * b0^{-1} in Pauli4,
    ⟨f, b0, b1⟩ lies in C_2(m+1) = InBlockCH T 2. -/
theorem block2_in_C2_of_rel_pauli4 (T : TargetGroup) (f : Bool) (b0 b1 : T.G)
    (hb0 : T.IsClifford b0) (hrel : T.Pauli4 (T.mul b1 (T.inv b0))) :
    InBlockCH T 2 ⟨f, b0, b1⟩ := by
  let K := T.mul b1 (T.inv b0)
  have hb1 : b1 = T.mul K b0 := by
    simp only [K, T.mul_assoc, T.inv_mul, T.mul_one]
  intro p hp
  rcases hp with ⟨P, s, hP, hs, hpb0, hpb1⟩
  rw [eq_of_fields hpb0 hpb1]
  have hQ : T.Pauli4 (T.conj b0 P) := hb0.1 P hP
  have hconj_b1 : T.conj b1 P = T.conj K (T.conj b0 P) := by
    rw [hb1]; simp only [TargetGroup.conj, T.inv_mul_eq, T.mul_assoc]
  rcases T.pauli4_conj_sign hrel hQ with ⟨c, hc, hKc⟩
  rcases T.pauli4_inv_eq_sign_mul hrel with ⟨d, hd, hKinv⟩
  rcases T.pauli4_comm_ex hQ hrel with ⟨e, he, hQcomm⟩
  have h_b1Pb0 : T.mul (T.mul b1 P) (T.inv b0) = T.mul K (T.conj b0 P) := by
    rw [hb1]; simp only [TargetGroup.conj, T.mul_assoc]
  have h_b0Pb1 : T.mul (T.mul b0 P) (T.inv b1) = T.mul (T.mul d e) (T.mul K (T.conj b0 P)) := by
    rw [hb1, T.inv_mul_eq]
    calc T.mul (T.mul b0 P) (T.mul (T.inv b0) (T.inv K))
        = T.mul (T.conj b0 P) (T.inv K) := by simp only [TargetGroup.conj, T.mul_assoc]
      _ = T.mul (T.conj b0 P) (T.mul d K) := by rw [hKinv]
      _ = T.mul d (T.mul (T.conj b0 P) K) := by
            rw [← T.mul_assoc, ← T.isSign_comm hd, T.mul_assoc]
      _ = T.mul (T.mul d e) (T.mul K (T.conj b0 P)) := by rw [hQcomm, ← T.mul_assoc]
  cases f <;> cases p.flip
  · rw [conj_false_false T b0 b1 P s hs]
    refine ⟨T.conj b0 P, T.mul s c, hQ, T.isSign_mul hs hc, rfl, ?_⟩
    dsimp only; rw [hconj_b1, hKc, ← T.mul_assoc]
  · rw [conj_false_true T b0 b1 P s hs]
    refine ⟨T.mul K (T.conj b0 P), T.mul s (T.mul d e),
      T.pauli4_mul K _ hrel hQ, T.isSign_mul hs (T.isSign_mul hd he), h_b1Pb0, ?_⟩
    dsimp only; rw [h_b0Pb1, ← T.mul_assoc]
  · rw [conj_true_false T b0 b1 P s hs]
    refine ⟨T.mul (T.mul s c) (T.conj b0 P), T.mul s c,
      T.pauli4_mul _ _ (T.isSign_pauli4 (T.isSign_mul hs hc)) hQ, T.isSign_mul hs hc, ?_, ?_⟩
    · dsimp only; rw [hconj_b1, hKc, ← T.mul_assoc]
    · dsimp only; rw [← T.mul_assoc, T.isSign_sq (T.isSign_mul hs hc), T.one_mul]
  · rw [conj_true_true T b0 b1 P s hs]
    let sign3 := T.mul s (T.mul d e)
    have hsign3 : T.IsSign sign3 := T.isSign_mul hs (T.isSign_mul hd he)
    refine ⟨T.mul sign3 (T.mul K (T.conj b0 P)), sign3,
      T.pauli4_mul _ _ (T.isSign_pauli4 hsign3) (T.pauli4_mul K _ hrel hQ), hsign3, ?_, ?_⟩
    · dsimp only; rw [h_b0Pb1, ← T.mul_assoc]
    · dsimp only; rw [← T.mul_assoc, T.isSign_sq hsign3, T.one_mul, h_b1Pb0]

/-- Monotonicity of the block Clifford hierarchy: C_k <= C_{k+1} for all k >= 1. -/
theorem inBlockCH_mono (T : TargetGroup) (k : Nat) (hk : k ≥ 1) :
    ∀ x : Block2 T.G, InBlockCH T k x → InBlockCH T (k + 1) x := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro x hx
      rcases hx with ⟨P, s, hP, hs, hxb0, hxb1⟩
      rw [eq_of_fields hxb0 hxb1]
      apply block2_in_C2_of_rel_pauli4 T x.flip P (T.mul s P) (T.isClifford_of_pauli4 hP)
      rw [T.mul_assoc, T.mul_inv, T.mul_one]
      exact T.isSign_pauli4 hs
    | succ k =>
      intro x hx p hp
      exact ih (by omega) (conj T x p) (hx p hp)

theorem inBlockCH_le (T : TargetGroup) {k m : Nat} (hk : k ≥ 1) (hkm : k ≤ m)
    {x : Block2 T.G} (hx : InBlockCH T k x) : InBlockCH T m x := by
  induction hkm with
  | refl => exact hx
  | step hle ih => exact inBlockCH_mono T _ (Nat.le_trans hk hle) _ ih

/-- Unified 1-Control Clifford Level Induction (covers BOTH f = false and f = true):
    For EVERY r : Nat, EVERY f : Bool, and EVERY pair of target Cliffords b0, b1 with
    (b1 * b0^{-1})^(2^r) in Pauli4, ⟨f, b0, b1⟩ lies in InBlockCH T (r + 2). -/
theorem block2_clifford_level (T : TargetGroup) (r : Nat) :
    ∀ (f : Bool) (b0 b1 : T.G),
      T.IsClifford b0 → T.IsClifford b1 →
      T.Pauli4 (T.pow (T.mul b1 (T.inv b0)) (2 ^ r)) →
      InBlockCH T (r + 2) ⟨f, b0, b1⟩ := by
  induction r with
  | zero =>
    intro f b0 b1 hb0 _ hrel
    simp only [Nat.pow_zero, TargetGroup.pow, T.mul_one] at hrel
    exact block2_in_C2_of_rel_pauli4 T f b0 b1 hb0 hrel
  | succ r ih =>
    intro f b0 b1 hb0 hb1 hrel
    intro p hp
    rcases hp with ⟨P, s, hP, hs, hpb0, hpb1⟩
    rw [eq_of_fields hpb0 hpb1]
    let R := T.mul b1 (T.inv b0)
    have hR : T.IsClifford R := T.isClifford_mul hb1 (T.isClifford_inv hb0)
    have hb1Eq : b1 = T.mul R b0 := by
      simp only [R, T.mul_assoc, T.inv_mul, T.mul_one]
    have hQ : T.Pauli4 (T.conj b0 P) := hb0.1 P hP
    have hQ1 : T.Pauli4 (T.conj b1 P) := hb1.1 P hP
    cases p.flip
    · -- a = false: both output blocks are target Paulis => InBlockCH 2 <= InBlockCH (r + 2)
      apply inBlockCH_le T (k := 2) (by omega) (by omega)
      cases f
      · rw [conj_false_false T b0 b1 P s hs]
        apply block2_in_C2_of_rel_pauli4 T false _ _ (T.isClifford_of_pauli4 hQ)
        exact T.pauli4_mul _ _ (T.pauli4_mul s _ (T.isSign_pauli4 hs) hQ1) (T.pauli4_inv hQ)
      · rw [conj_true_false T b0 b1 P s hs]
        have h1 : T.Pauli4 (T.mul s (T.conj b1 P)) := T.pauli4_mul s _ (T.isSign_pauli4 hs) hQ1
        apply block2_in_C2_of_rel_pauli4 T false _ _ (T.isClifford_of_pauli4 h1)
        exact T.pauli4_mul _ _ hQ (T.pauli4_inv h1)
    · -- a = true: relative Clifford squares (up to Pauli4 factor) => IH at r
      have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      have hR2_pow : T.Pauli4 (T.pow (T.pow R 2) (2 ^ r)) := by
        rw [← T.pow_mul, ← h2r]; exact hrel
      have hRinv2_pow : T.Pauli4 (T.pow (T.pow (T.inv R) 2) (2 ^ r)) := by
        rw [← T.pow_mul, ← T.inv_pow, ← h2r]
        exact T.pauli4_inv hrel
      let Q := T.conj b0 P
      cases f
      · rw [conj_false_true T b0 b1 P s hs]
        let b0' := T.mul (T.mul b1 P) (T.inv b0)
        let b1' := T.mul s (T.mul (T.mul b0 P) (T.inv b1))
        have hb0' : T.IsClifford b0' :=
          T.isClifford_mul (T.isClifford_mul hb1 (T.isClifford_of_pauli4 hP)) (T.isClifford_inv hb0)
        have hb1' : T.IsClifford b1' :=
          T.isClifford_mul (T.isClifford_of_pauli4 (T.isSign_pauli4 hs))
            (T.isClifford_mul (T.isClifford_mul hb0 (T.isClifford_of_pauli4 hP)) (T.isClifford_inv hb1))
        apply ih true b0' b1' hb0' hb1'
        have hb0'_eq : b0' = T.mul R Q := by
          simp only [b0', Q, hb1Eq, TargetGroup.conj, T.mul_assoc]
        have hb1'_eq : b1' = T.mul s (T.mul Q (T.inv R)) := by
          simp only [b1', Q, hb1Eq, T.inv_mul_eq, TargetGroup.conj, T.mul_assoc]
        let Rinv2 := T.pow (T.inv R) 2
        let P' := T.mul s (T.mul Q (T.conj (T.inv R) (T.inv Q)))
        have hP' : T.Pauli4 P' :=
          T.pauli4_mul s _ (T.isSign_pauli4 hs)
            (T.pauli4_mul Q _ hQ ((T.isClifford_inv hR).1 _ (T.pauli4_inv hQ)))
        have hrelEq : T.mul b1' (T.inv b0') = T.mul P' Rinv2 := by
          rw [hb1'_eq, hb0'_eq, T.inv_mul_eq R Q]
          simp only [P', Rinv2, TargetGroup.pow, T.mul_one, TargetGroup.conj, T.inv_inv]
          calc T.mul (T.mul s (T.mul Q (T.inv R))) (T.mul (T.inv Q) (T.inv R))
              = T.mul s (T.mul Q (T.mul (T.inv R) (T.mul (T.inv Q) (T.mul T.one (T.inv R))))) := by
                  rw [T.one_mul]; simp only [T.mul_assoc]
            _ = T.mul s (T.mul Q (T.mul (T.inv R) (T.mul (T.inv Q) (T.mul (T.mul R (T.inv R)) (T.inv R))))) := by
                  rw [T.mul_inv]
            _ = T.mul (T.mul s (T.mul Q (T.mul (T.mul (T.inv R) (T.inv Q)) R))) (T.mul (T.inv R) (T.inv R)) := by
                  simp only [T.mul_assoc]
        rw [hrelEq]
        rcases T.pauli4_mul_clifford_pow2 r P' Rinv2 hP' (T.isClifford_pow (T.isClifford_inv hR) 2) with
          ⟨K, hK, hpow⟩
        rw [hpow]
        exact T.pauli4_mul K _ hK hRinv2_pow
      · rw [conj_true_true T b0 b1 P s hs]
        let b0' := T.mul s (T.mul (T.mul b0 P) (T.inv b1))
        let b1' := T.mul (T.mul b1 P) (T.inv b0)
        have hb0' : T.IsClifford b0' :=
          T.isClifford_mul (T.isClifford_of_pauli4 (T.isSign_pauli4 hs))
            (T.isClifford_mul (T.isClifford_mul hb0 (T.isClifford_of_pauli4 hP)) (T.isClifford_inv hb1))
        have hb1' : T.IsClifford b1' :=
          T.isClifford_mul (T.isClifford_mul hb1 (T.isClifford_of_pauli4 hP)) (T.isClifford_inv hb0)
        apply ih true b0' b1' hb0' hb1'
        have hb0'_eq : b0' = T.mul s (T.mul Q (T.inv R)) := by
          simp only [b0', Q, hb1Eq, T.inv_mul_eq, TargetGroup.conj, T.mul_assoc]
        have hb1'_eq : b1' = T.mul R Q := by
          simp only [b1', Q, hb1Eq, TargetGroup.conj, T.mul_assoc]
        let R2 := T.pow R 2
        let P'' := T.mul s (T.mul (T.conj R Q) (T.conj R2 (T.inv Q)))
        have hP'' : T.Pauli4 P'' :=
          T.pauli4_mul s _ (T.isSign_pauli4 hs)
            (T.pauli4_mul _ _ (hR.1 Q hQ) ((T.isClifford_pow hR 2).1 _ (T.pauli4_inv hQ)))
        have hrelEq : T.mul b1' (T.inv b0') = T.mul P'' R2 := by
          rw [hb1'_eq, hb0'_eq, T.inv_mul_eq s _, T.inv_mul_eq Q _, T.isSign_inv hs, T.inv_inv]
          have hR2def : R2 = T.mul R R := by simp only [R2, TargetGroup.pow, T.mul_one]
          simp only [P'', TargetGroup.conj, hR2def, T.inv_mul_eq]
          calc T.mul (T.mul R Q) (T.mul (T.mul R (T.inv Q)) s)
              = T.mul s (T.mul (T.mul R Q) (T.mul R (T.inv Q))) := by
                  rw [← T.mul_assoc, ← T.isSign_comm hs, T.mul_assoc]
            _ = T.mul s (T.mul (T.mul R Q) (T.mul (T.mul T.one R) (T.mul (T.inv Q) T.one))) := by
                  rw [T.one_mul, T.mul_one]
            _ = T.mul s (T.mul (T.mul R Q) (T.mul (T.mul (T.mul (T.inv R) R) R)
                  (T.mul (T.inv Q) (T.mul (T.mul (T.inv R) (T.inv R)) (T.mul R R))))) := by
                  have hcancel : T.mul (T.mul (T.inv R) (T.inv R)) (T.mul R R) = T.one := by
                    calc T.mul (T.mul (T.inv R) (T.inv R)) (T.mul R R)
                        = T.mul (T.inv R) (T.mul (T.mul (T.inv R) R) R) := by simp only [T.mul_assoc]
                      _ = T.one := by rw [T.inv_mul, T.one_mul, T.inv_mul]
                  rw [T.inv_mul, hcancel]
            _ = T.mul (T.mul s (T.mul (T.mul (T.mul R Q) (T.inv R))
                  (T.mul (T.mul (T.mul R R) (T.inv Q)) (T.mul (T.inv R) (T.inv R))))) (T.mul R R) := by
                  simp only [T.mul_assoc]
        rw [hrelEq]
        rcases T.pauli4_mul_clifford_pow2 r P'' R2 hP'' (T.isClifford_pow hR 2) with
          ⟨K, hK, hpow⟩
        rw [hpow]
        exact T.pauli4_mul K _ hK hR2_pow

/-- **THEOREM 6a (1-Control Clifford Level Lemma):**
    For EVERY r : Nat and EVERY target Clifford W in C_2(m) whose (2^r)-th power lies in Pauli4,
    ctrl_0(W) belongs to C_{r+2}(m+1). -/
theorem theorem6_ctrl_clifford_level (T : TargetGroup) (r : Nat) (W : T.G)
    (hW : T.IsClifford W) (hpow : T.Pauli4 (T.pow W (2 ^ r))) :
    InBlockCH T (r + 2) (ctrl0 T W) := by
  apply block2_clifford_level T r false T.one W T.isClifford_one hW
  simp only [T.inv_one, T.mul_one]
  exact hpow

/-- **THEOREM 6b (1-Control C_3 Involution Closure Theorem):**
    For EVERY W in C_3(m) with W^2 = 1, V = ctrl_0(W) AUTOMATICALLY belongs to C_4(m+1)
    (i.e. every (m+1)-qubit Pauli conjugate V P V^dag lies in C_3(m+1), so no 1-control
    C_3 involution can violate Conjecture 21 at k = 3). -/
theorem theorem6_ctrl_C3_involution_closure (T : TargetGroup) (W : T.G)
    (hW3 : T.InTargetCH 3 W) (hWsq : T.mul W W = T.one) :
    InBlockCH T 4 (ctrl0 T W) := by
  have hWinv : T.inv W = W := (T.inv_unique hWsq).symm
  intro p hp
  rcases hp with ⟨P, s, hP, hs, hpb0, hpb1⟩
  rw [eq_of_fields hpb0 hpb1]
  have hCP := T.isClifford_conj_of_C3 W hW3 hP
  cases p.flip
  · -- Case a = false: V (Z_0^b \otimes P) V^dag = ⟨false, P, s * (W P W)⟩ in C_3(m+1)
    simp only [ctrl0]
    rw [conj_false_false T T.one W P s hs]
    have hconj1 : T.conj T.one P = P := by simp only [TargetGroup.conj, T.one_mul, T.inv_one, T.mul_one]
    rw [hconj1]
    let C := T.conj W P
    have hb0 : T.IsClifford P := T.isClifford_of_pauli4 hP
    have hb1 : T.IsClifford (T.mul s C) :=
      T.isClifford_mul (T.isClifford_of_pauli4 (T.isSign_pauli4 hs)) hCP.1
    apply block2_clifford_level T 1 false P (T.mul s C) hb0 hb1
    -- Show ((s * C) * P^{-1})^2 in Pauli4!
    have hpow2 : T.pow (T.mul (T.mul s C) (T.inv P)) (2 ^ 1) =
        T.mul (T.mul (T.conj C (T.inv P)) (T.mul C C)) (T.inv P) := by
      simp only [Nat.pow_one, TargetGroup.pow, T.mul_one, TargetGroup.conj]
      calc T.mul (T.mul (T.mul s C) (T.inv P)) (T.mul (T.mul s C) (T.inv P))
          = T.mul (T.mul s s) (T.mul (T.mul C (T.inv P)) (T.mul C (T.inv P))) := by
              have h1 : T.mul (T.mul C (T.inv P)) s = T.mul s (T.mul C (T.inv P)) :=
                (T.isSign_comm hs _).symm
              calc T.mul (T.mul (T.mul s C) (T.inv P)) (T.mul (T.mul s C) (T.inv P))
                  = T.mul s (T.mul (T.mul (T.mul C (T.inv P)) s) (T.mul C (T.inv P))) := by
                      simp only [T.mul_assoc]
                _ = T.mul (T.mul s s) (T.mul (T.mul C (T.inv P)) (T.mul C (T.inv P))) := by
                      rw [h1]; simp only [T.mul_assoc]
        _ = T.mul (T.mul C (T.inv P)) (T.mul (T.mul T.one C) (T.inv P)) := by
              rw [T.isSign_sq hs, T.one_mul, T.one_mul]
        _ = T.mul (T.mul C (T.inv P)) (T.mul (T.mul (T.mul (T.inv C) C) C) (T.inv P)) := by
              rw [T.inv_mul]
        _ = T.mul (T.mul (T.mul (T.mul C (T.inv P)) (T.inv C)) (T.mul C C)) (T.inv P) := by
              simp only [T.mul_assoc]
    rw [hpow2]
    exact T.pauli4_mul _ _
      (T.pauli4_mul _ _ (hCP.1.1 _ (T.pauli4_inv hP)) (T.isSign_pauli4 hCP.2))
      (T.pauli4_inv hP)
  · -- Case a = true: Q = V (X_0 Z_0^b \otimes P) V^dag = ⟨true, W P, s P W⟩ in C_3(m+1)
    simp only [ctrl0]
    rw [conj_false_true T T.one W P s hs]
    simp only [T.inv_one, T.mul_one, T.one_mul, hWinv]
    -- Show conj Q r in C_2(m+1) for EVERY Block2 Pauli r = ⟨r.flip, R, t * R⟩
    intro r hr
    rcases hr with ⟨R, t, hR, ht, hrb0, hrb1⟩
    rw [eq_of_fields hrb0 hrb1]
    cases r.flip
    · -- Subcase r.flip = false: conj Q ⟨false, R, t R⟩ in C_2(m+1)
      rw [conj_true_false T (T.mul W P) (T.mul s (T.mul P W)) R t ht]
      have hCR := T.isClifford_conj_of_C3 W hW3 hR
      have hb0_eq : T.mul t (T.conj (T.mul s (T.mul P W)) R) = T.mul t (T.conj P (T.conj W R)) := by
        rw [T.conj_sign_left hs]
        simp only [TargetGroup.conj, T.inv_mul_eq, T.mul_assoc]
      rcases T.pauli4_conj_sign hP hR with ⟨c, hc, hPR⟩
      have hb1_eq : T.conj (T.mul W P) R = T.mul c (T.conj W R) := by
        have h1 : T.conj (T.mul W P) R = T.conj W (T.conj P R) := by
          simp only [TargetGroup.conj, T.inv_mul_eq, T.mul_assoc]
        rw [h1, hPR, T.conj_mul, T.conj_sign W hc]
      rw [hb0_eq, hb1_eq]
      let CR := T.conj W R
      have hb0_clif : T.IsClifford (T.mul t (T.conj P CR)) :=
        T.isClifford_mul (T.isClifford_of_pauli4 (T.isSign_pauli4 ht))
          (T.isClifford_mul (T.isClifford_mul (T.isClifford_of_pauli4 hP) hCR.1)
            (T.isClifford_inv (T.isClifford_of_pauli4 hP)))
      apply block2_in_C2_of_rel_pauli4 T false _ _ hb0_clif
      -- Relative element = (c * t) * (conj CR P) * P^{-1} in Pauli4!
      have hrelEq : T.mul (T.mul c CR) (T.inv (T.mul t (T.conj P CR))) =
          T.mul (T.mul c t) (T.mul (T.conj CR P) (T.inv P)) := by
        simp only [TargetGroup.conj, T.inv_mul_eq, T.isSign_inv ht, T.inv_inv]
        calc T.mul (T.mul c CR) (T.mul (T.mul P (T.mul (T.inv CR) (T.inv P))) t)
            = T.mul c (T.mul (T.mul CR (T.mul P (T.mul (T.inv CR) (T.inv P)))) t) := by
                simp only [T.mul_assoc]
          _ = T.mul c (T.mul t (T.mul CR (T.mul P (T.mul (T.inv CR) (T.inv P))))) := by
                rw [← T.isSign_comm ht]
          _ = T.mul (T.mul c t) (T.mul (T.mul (T.mul CR P) (T.inv CR)) (T.inv P)) := by
                simp only [T.mul_assoc]
      rw [hrelEq]
      exact T.pauli4_mul _ _ (T.isSign_pauli4 (T.isSign_mul hc ht))
        (T.pauli4_mul _ _ (hCR.1.1 P hP) (T.pauli4_inv hP))
    · -- Subcase r.flip = true: conj Q ⟨true, R, t R⟩ in C_2(m+1)
      rw [conj_true_true T (T.mul W P) (T.mul s (T.mul P W)) R t ht]
      have hPR : T.Pauli4 (T.mul P R) := T.pauli4_mul P R hP hR
      have hCPR := T.isClifford_conj_of_C3 W hW3 hPR
      let CPR := T.conj W (T.mul P R)
      rcases T.pauli4_inv_eq_sign_mul hP with ⟨d, hd, hPinv⟩
      rcases T.pauli4_comm_ex hR hP with ⟨e, he, hRP⟩
      have hb0_eq : T.mul t (T.mul (T.mul (T.mul W P) R) (T.inv (T.mul s (T.mul P W)))) =
          T.mul (T.mul t s) (T.mul CPR (T.inv P)) := by
        simp only [CPR, TargetGroup.conj, T.inv_mul_eq, T.isSign_inv hs, hWinv]
        calc T.mul t (T.mul (T.mul (T.mul W P) R) (T.mul (T.mul W (T.inv P)) s))
            = T.mul t (T.mul (T.mul (T.mul (T.mul W P) R) (T.mul W (T.inv P))) s) := by
                simp only [T.mul_assoc]
          _ = T.mul t (T.mul s (T.mul (T.mul (T.mul W P) R) (T.mul W (T.inv P)))) := by
                rw [← T.isSign_comm hs]
          _ = T.mul (T.mul t s) (T.mul (T.mul (T.mul W (T.mul P R)) W) (T.inv P)) := by
                simp only [T.mul_assoc]
      have hb1_eq : T.mul (T.mul (T.mul s (T.mul P W)) R) (T.inv (T.mul W P)) =
          T.mul (T.mul s (T.mul d e)) (T.mul P CPR) := by
        have hRPinv : T.mul R (T.inv P) = T.mul (T.mul d e) (T.mul P R) := by
          rw [hPinv, ← T.mul_assoc, ← T.isSign_comm hd R, T.mul_assoc, hRP, T.mul_assoc]
        simp only [CPR, TargetGroup.conj, T.inv_mul_eq, hWinv]
        calc T.mul (T.mul (T.mul s (T.mul P W)) R) (T.mul (T.inv P) W)
            = T.mul s (T.mul P (T.mul (T.mul W (T.mul R (T.inv P))) W)) := by
                simp only [T.mul_assoc]
          _ = T.mul s (T.mul P (T.mul (T.mul W (T.mul (T.mul d e) (T.mul P R))) W)) := by
                rw [hRPinv]
          _ = T.mul (T.mul s (T.mul d e)) (T.mul P (T.mul (T.mul W (T.mul P R)) W)) := by
                have hde : T.IsSign (T.mul d e) := T.isSign_mul hd he
                have h1 : T.mul W (T.mul (T.mul d e) (T.mul P R)) =
                    T.mul (T.mul d e) (T.mul W (T.mul P R)) := by
                  rw [← T.mul_assoc, ← T.isSign_comm hde W, T.mul_assoc]
                rw [h1]
                have h2 : T.mul P (T.mul (T.mul (T.mul d e) (T.mul W (T.mul P R))) W) =
                    T.mul (T.mul d e) (T.mul P (T.mul (T.mul W (T.mul P R)) W)) := by
                  calc T.mul P (T.mul (T.mul (T.mul d e) (T.mul W (T.mul P R))) W)
                      = T.mul (T.mul P (T.mul d e)) (T.mul (T.mul W (T.mul P R)) W) := by
                          simp only [T.mul_assoc]
                    _ = T.mul (T.mul (T.mul d e) P) (T.mul (T.mul W (T.mul P R)) W) := by
                          rw [← T.isSign_comm hde P]
                    _ = T.mul (T.mul d e) (T.mul P (T.mul (T.mul W (T.mul P R)) W)) := by
                          simp only [T.mul_assoc]
                rw [h2, ← T.mul_assoc]
      rw [hb0_eq, hb1_eq]
      have hts : T.IsSign (T.mul t s) := T.isSign_mul ht hs
      have hsde : T.IsSign (T.mul s (T.mul d e)) := T.isSign_mul hs (T.isSign_mul hd he)
      have hb0_clif : T.IsClifford (T.mul (T.mul t s) (T.mul CPR (T.inv P))) :=
        T.isClifford_mul (T.isClifford_of_pauli4 (T.isSign_pauli4 hts))
          (T.isClifford_mul hCPR.1 (T.isClifford_of_pauli4 (T.pauli4_inv hP)))
      apply block2_in_C2_of_rel_pauli4 T true _ _ hb0_clif
      -- Relative element = (s*d*e)*(t*s) * P * (conj CPR P) in Pauli4!
      have hrelEq : T.mul (T.mul (T.mul s (T.mul d e)) (T.mul P CPR))
          (T.inv (T.mul (T.mul t s) (T.mul CPR (T.inv P)))) =
          T.mul (T.mul (T.mul s (T.mul d e)) (T.mul t s)) (T.mul P (T.conj CPR P)) := by
        rw [T.inv_mul_eq (T.mul t s) _, T.isSign_inv hts]
        simp only [TargetGroup.conj, T.inv_mul_eq, T.inv_inv]
        calc T.mul (T.mul (T.mul s (T.mul d e)) (T.mul P CPR))
              (T.mul (T.mul P (T.inv CPR)) (T.mul t s))
            = T.mul (T.mul s (T.mul d e))
                (T.mul (T.mul (T.mul P CPR) (T.mul P (T.inv CPR))) (T.mul t s)) := by
                simp only [T.mul_assoc]
          _ = T.mul (T.mul s (T.mul d e))
                (T.mul (T.mul t s) (T.mul (T.mul P CPR) (T.mul P (T.inv CPR)))) := by
                rw [← T.isSign_comm hts]
          _ = T.mul (T.mul (T.mul s (T.mul d e)) (T.mul t s))
                (T.mul P (T.mul (T.mul CPR P) (T.inv CPR))) := by
                simp only [T.mul_assoc]
      rw [hrelEq]
      exact T.pauli4_mul _ _ (T.isSign_pauli4 (T.isSign_mul hsde hts))
        (T.pauli4_mul P _ hP (hCPR.1.1 P hP))

end Block2

end PositiveClosures

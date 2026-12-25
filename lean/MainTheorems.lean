/-
  MainTheorems.lean
  BrightBurrow Labs — Master Theorem Registry & Kernel Axiom Audit for:
    "Refutation of De Silva's Generator-Conjugation Conjecture Across All Prime Dimensions
     and Complete Phase Diagram of Clifford-Hierarchy Closure"
    (Resolving arXiv:2011.00127 Conjecture 1 and arXiv:2605.26983 Conjecture 21)

  Standalone Lean 4 (v4.33.1). Zero Mathlib. Pure kernel verification across all 5 modules.
-/

import CoreClifford
import Counterexample3Q
import Counterexample4Q
import AllPrimeEscape
import PositiveClosures

namespace MainTheorems

-- ============================================================================
-- CORE CLIFFORD HIERARCHY INFRASTRUCTURE (CoreClifford.lean)
-- ============================================================================
#check @DeSilvaClifford.inC2_dag
#check @DeSilvaClifford.clifford_invariance
#check @DeSilvaClifford.inC2_of_generators
#check @DeSilvaClifford.inC3_of_generators
#check @DeSilvaClifford.inCH_iff_of_starRingHom_injective
#check @DeSilvaClifford.inCInf_iff_of_starRingHom_injective
#check @DeSilvaClifford.not_in_C_inf_of_orbit
#check @DeSilvaClifford.not_in_C_inf_of_two_cycle

#print axioms DeSilvaClifford.inC2_dag
#print axioms DeSilvaClifford.clifford_invariance
#print axioms DeSilvaClifford.inC2_of_generators
#print axioms DeSilvaClifford.inC3_of_generators
#print axioms DeSilvaClifford.inCH_iff_of_starRingHom_injective
#print axioms DeSilvaClifford.inCInf_iff_of_starRingHom_injective
#print axioms DeSilvaClifford.not_in_C_inf_of_orbit
#print axioms DeSilvaClifford.not_in_C_inf_of_two_cycle

-- ============================================================================
-- SHARP MINIMAL 3-QUBIT COUNTEREXAMPLE V_3q in U(8) \ C_inf(3) (Counterexample3Q.lean)
-- ============================================================================
#check @DeSilvaCounterexample3Q.v3q_int_unitary
#check @DeSilvaCounterexample3Q.v3q_unitary
#check @DeSilvaCounterexample3Q.v3q_generators_in_C3
#check @DeSilvaCounterexample3Q.blkA_pow6
#check @DeSilvaCounterexample3Q.v3q_conj_Y0_eq_R0
#check @DeSilvaCounterexample3Q.v3q_Y0_not_in_C_inf
#check @DeSilvaCounterexample3Q.v3q_not_in_C_inf
#check @DeSilvaCounterexample3Q.v3q_refutes_over_any_extension

#print axioms DeSilvaCounterexample3Q.v3q_int_unitary
#print axioms DeSilvaCounterexample3Q.v3q_unitary
#print axioms DeSilvaCounterexample3Q.v3q_generators_in_C3
#print axioms DeSilvaCounterexample3Q.blkA_pow6
#print axioms DeSilvaCounterexample3Q.v3q_conj_Y0_eq_R0
#print axioms DeSilvaCounterexample3Q.v3q_Y0_not_in_C_inf
#print axioms DeSilvaCounterexample3Q.v3q_not_in_C_inf
#print axioms DeSilvaCounterexample3Q.v3q_refutes_over_any_extension

-- ============================================================================
-- 3-GATE ALL-REAL 4-QUBIT COUNTEREXAMPLE V_4q in O(16) \ C_inf(4) (Counterexample4Q.lean)
-- ============================================================================
#check @DeSilvaCounterexample4Q.v4q_int_orthogonal
#check @DeSilvaCounterexample4Q.v4q_orthogonal
#check @DeSilvaCounterexample4Q.v4q_unitary
#check @DeSilvaCounterexample4Q.blkB_mul_blkA_eq_blkC
#check @DeSilvaCounterexample4Q.blkC_pow6
#check @DeSilvaCounterexample4Q.v4q_generators_in_C3
#check @DeSilvaCounterexample4Q.v4q_conj_X2X3_eq_W0
#check @DeSilvaCounterexample4Q.v4q_X2X3_not_in_C_inf
#check @DeSilvaCounterexample4Q.v4q_not_in_C_inf
#check @DeSilvaCounterexample4Q.v4q_refutes_over_any_extension

#print axioms DeSilvaCounterexample4Q.v4q_int_orthogonal
#print axioms DeSilvaCounterexample4Q.v4q_orthogonal
#print axioms DeSilvaCounterexample4Q.v4q_unitary
#print axioms DeSilvaCounterexample4Q.blkB_mul_blkA_eq_blkC
#print axioms DeSilvaCounterexample4Q.blkC_pow6
#print axioms DeSilvaCounterexample4Q.v4q_generators_in_C3
#print axioms DeSilvaCounterexample4Q.v4q_conj_X2X3_eq_W0
#print axioms DeSilvaCounterexample4Q.v4q_X2X3_not_in_C_inf
#print axioms DeSilvaCounterexample4Q.v4q_not_in_C_inf
#print axioms DeSilvaCounterexample4Q.v4q_refutes_over_any_extension

-- ============================================================================
-- THEOREM 1 (ALL-PRIME V_p ESCAPE, EVERY PRIME p >= 2) & THEOREM 3 (D_{2^k} FAMILY)
-- (AllPrimeEscape.lean)
-- ============================================================================
#check @AllPrimeEscape.matM_exact_order_3_mod_2
#check @AllPrimeEscape.matM_exact_order_6_mod_ge_3
#check @AllPrimeEscape.blockD1_decoupled_and_qudit0
#check @AllPrimeEscape.blockQ_decoupled_and_qudit0
#check @AllPrimeEscape.bezoutOp_stepDiff
#check @AllPrimeEscape.iterDiff_e0_not_all_dvd
#check @AllPrimeEscape.theorem1_universal_all_prime_escape
#check @AllPrimeEscape.theorem1_escapes_all_levels
#check @AllPrimeEscape.theorem3_d2k_bounded_jump_witness
#check @AllPrimeEscape.symp_phase_cancellation

#print axioms AllPrimeEscape.matM_exact_order_3_mod_2
#print axioms AllPrimeEscape.matM_exact_order_6_mod_ge_3
#print axioms AllPrimeEscape.blockD1_decoupled_and_qudit0
#print axioms AllPrimeEscape.blockQ_decoupled_and_qudit0
#print axioms AllPrimeEscape.bezoutOp_stepDiff
#print axioms AllPrimeEscape.iterDiff_e0_not_all_dvd
#print axioms AllPrimeEscape.theorem1_universal_all_prime_escape
#print axioms AllPrimeEscape.theorem1_escapes_all_levels
#print axioms AllPrimeEscape.theorem3_d2k_bounded_jump_witness
#print axioms AllPrimeEscape.symp_phase_cancellation

-- ============================================================================
-- THEOREMS 4, 5, 6 — POSITIVE CLOSURE THEOREMS (PositiveClosures.lean)
-- ============================================================================
#check @PositiveClosures.Vec3.bloch_rot180_axis_to_axis_inCoordPlane
#check @PositiveClosures.Vec3.bloch_orthogonality_dichotomy
#check @PositiveClosures.theorem4_single_qubit_all_k_closure
#check @PositiveClosures.theorem5_single_qutrit_all_k_closure
#check @PositiveClosures.ququint_all_powers_of_square_in_Ck
#check @PositiveClosures.Block2.block2_in_C2_of_rel_pauli4
#check @PositiveClosures.Block2.block2_clifford_level
#check @PositiveClosures.Block2.theorem6_ctrl_clifford_level
#check @PositiveClosures.Block2.theorem6_ctrl_C3_involution_closure

#print axioms PositiveClosures.Vec3.bloch_rot180_axis_to_axis_inCoordPlane
#print axioms PositiveClosures.Vec3.bloch_orthogonality_dichotomy
#print axioms PositiveClosures.theorem4_single_qubit_all_k_closure
#print axioms PositiveClosures.theorem5_single_qutrit_all_k_closure
#print axioms PositiveClosures.ququint_all_powers_of_square_in_Ck
#print axioms PositiveClosures.Block2.block2_in_C2_of_rel_pauli4
#print axioms PositiveClosures.Block2.block2_clifford_level
#print axioms PositiveClosures.Block2.theorem6_ctrl_clifford_level
#print axioms PositiveClosures.Block2.theorem6_ctrl_C3_involution_closure

end MainTheorems

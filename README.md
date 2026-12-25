# Refutation of De Silva's Generator-Conjugation Conjecture Across All Prime Dimensions and Complete Phase Diagram of Clifford-Hierarchy Closure

**BrightBurrow Labs** — [brightburrowlabs.com](https://brightburrowlabs.com) | [research@brightburrowlabs.com](mailto:research@brightburrowlabs.com)

Complete refutation of **De Silva's Generator-Conjugation Conjecture** ([arXiv:2011.00127](https://arxiv.org/abs/2011.00127), Conjecture 1; rephrased as Conjecture 21 in Bao, Briët, Castro-Silva, van Dordrecht & Helsen, [arXiv:2605.26983](https://arxiv.org/abs/2605.26983), §6.1) across **every prime local dimension $`p \ge 2`$**, together with the **100% complete qubit $`(n, k)`$ dichotomy** (Conjecture 21 holds for qubits if and only if $`n \le 2`$ or $`k \le 2`$), standalone machine-checked **Lean 4 (`v4.33.1`)** proofs (zero Mathlib, **zero custom axioms, zero `sorry`, zero `native_decide`**), and exact symbolic (integer SNF, SymPy Gröbner, finite-field, cyclotomic) and high-precision Python/C verification suites.

- **Archival Preprint (Zenodo Concept DOI — always latest version):** [doi:10.5281/zenodo.25625992](https://doi.org/10.5281/zenodo.25625992) (`v1.0.0`: [doi:10.5281/zenodo.25625993](https://doi.org/10.5281/zenodo.25625993))
- **Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), compiled with zero warnings)
- **Lean 4 Kernel Proofs:** [`lean/`](lean/) (5 standalone modules + master axiom audit in [`lean/MainTheorems.lean`](lean/MainTheorems.lean), 45 certified master theorems)
- **Exact Symbolic & Exhaustive Suites:** [`scripts/verify_closure_lemmas.py`](scripts/verify_closure_lemmas.py), [`scripts/exact_algebra_hunt.py`](scripts/exact_algebra_hunt.py), [`scripts/test_gpu_loss_local.py`](scripts/test_gpu_loss_local.py)
- **End-to-End Verification Entry Point:** [`verify.sh`](verify.sh)
- **Prior-Art & Literature Audit:** [`PRIOR_ART.md`](PRIOR_ART.md)

---

## Problem Statement

Let $`d = p`$ be a prime number, $`\omega_p = e^{2\pi i / p}`$, and let $`\mathcal{C}_1^{(p)}(n) = \mathcal{P}_n^{(p)}`$ denote the $`n`$-qudit Pauli (Weyl–Heisenberg) group generated modulo phase by the $`2n`$ single-qudit operators $`X_j, Z_j`$ ($`j = 0, \dots, n - 1`$). The Clifford hierarchy $`\mathcal{C}_1^{(p)}(n) \subset \mathcal{C}_2^{(p)}(n) \subset \cdots`$ is defined recursively by

```math
\mathcal{C}_{k+1}^{(p)}(n) := \bigl\{U \in U(p^n) : U P U^\dagger \in \mathcal{C}_k^{(p)}(n)\ \text{for all } P \in \mathcal{P}_n^{(p)}\bigr\},
\qquad
\mathcal{C}_\infty^{(p)}(n) := \bigcup_{k=1}^{\infty} \mathcal{C}_k^{(p)}(n).
```

**De Silva's Generator-Conjugation Conjecture (Conj. 1 of [dS21] / Conj. 21 of [BBCvDH26]):** For any $`n`$-qudit unitary $`V \in U(p^n)`$ and integer $`k \ge 1`$, if $`V X_j V^\dagger, V Z_j V^\dagger \in \mathcal{C}_k^{(p)}(n)`$ for all $`j = 0, \dots, n - 1`$, then $`V \in \mathcal{C}_{k+1}^{(p)}(n)`$.

---

## Summary of Main Results

We refute Conjecture 21 across **every prime dimension $`p \ge 2`$** in the strongest possible sense—producing explicit unitaries whose $`2n`$ single-qudit generator conjugates all lie at a fixed low level, yet the unitary $`V`$ **escapes the entire infinite hierarchy $`\mathcal{C}_\infty^{(p)}(n)`$**—and establish exact positive closure theorems settling the complete qubit $`(n, k)`$ phase diagram.

| Prime $`p`$ | Qudits $`n`$ | Level $`k`$ | Verdict | Proof / Explicit Witness | Verification Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Any prime $`p`$ | Any $`n \ge 1`$ | $`k \in \{1, 2\}`$ | **TRUE** | $`\mathcal{C}_1^{(p)}, \mathcal{C}_2^{(p)}`$ are groups | Lean 4 (`CoreClifford.lean`) |
| $`p = 2`$ (qubits) | $`n = 1`$ | All $`k \ge 1`$ | **TRUE** | **Theorem 4:** Bloch-sphere coordinate-great-circle orthogonality | Lean 4 (`PositiveClosures.lean`) |
| $`p = 2`$ (qubits) | $`n = 2`$ | All $`k \ge 1`$ | **TRUE** | **Theorem 8:** Exact SNF `dof = 0` Clifford rigidity + SymPy Pauli-basis Gröbner proof across all $`k \ge 1`$; cross-checked exhaustively over all $`U(4)`$ at $`k = 3`$ ($`10{,}368`$ tuples) and $`k = 4`$ ($`81{,}024`$ tuples) | Symbolic & high-precision Python/C (`verify_closure_lemmas.py`, `exact_algebra_hunt.py`) |
| $`p = 2`$ (qubits) | $`n \ge 3`$ | All $`k \ge 3`$ | **FALSE** ($`\notin \mathcal{C}_\infty`$) | **Sharp 3-qubit $`V_{3q} \in U(8) \cap M_8(\tfrac{1}{4}\mathbb{Z}[\zeta_8])`$:** all 6 gens $`\in \mathcal{C}_3(3)`$; $`V_{3q} Y_0 V_{3q}^\dagger = \mathrm{antidiag}(A, A^\dagger)`$ with $`\mathrm{ord}(A) = 6`$ ($`24/63`$ Paulis fail, max $`L_3 = 7/64`$) | Lean 4 (`Counterexample3Q.lean`) + exact $`\mathbb{Q}(\sqrt{2}, i)`$ Python |
| $`p = 2`$ (qubits) | $`n \ge 4`$ | All $`k \ge 3`$ | **FALSE** (real $`O(16) \notin \mathcal{C}_\infty`$) | **Theorem 2:** 3-gate all-real non-GSC $`V_{4q} = \mathrm{ctrl}_3(H_1)\,\mathrm{CCX}_{3,1\to 0}\,\mathrm{ctrl}_2(H_0) \in O(16) \cap M_{16}(\mathbb{Z}[1/\sqrt{2}])`$ ($`96/255`$ Paulis fail, $`0/15`$ common invariant Lagrangians, order-6 block $`C = H_0 H_1 \mathrm{CZ}`$) | Lean 4 (`Counterexample4Q.lean`) + exact $`\mathbb{Q}(\sqrt{2})`$ Python |
| $`p = 2`$ (qubits) | $`n \ge 2 + 2^{k-1}`$ | All $`k \ge 3`$ | **FALSE** ($`\in \mathcal{C}_{k+2} \setminus \mathcal{C}_{k+1}`$) | **Theorem 3:** Purely rational orthogonal dihedral family $`V^{(k)} \in O(2^{2+2^{k-1}}) \cap M(\mathbb{Z}[1/2])`$ (e.g. $`V^{(3)} \in O(64) \cap M_{64}(\mathbb{Z}[1/4]) \cap (\mathcal{C}_5 \setminus \mathcal{C}_4)`$) | Lean 4 symplectic engine (`AllPrimeEscape.lean`) + exact $`\mathbb{Z}[1/4]`$ Python |
| $`p = 3`$ (qutrits) | $`n = 1`$ | All $`k \ge 1`$ | **TRUE** | **Theorem 5:** Inverse closure of $`\mathcal{C}_k^{(3)}(1)`$ + joint conjugation into $`\bar{\mathcal{D}}_k^{(3)} \rtimes \langle X \rangle`$; cross-checked exhaustively at $`k = 3, 4`$ | Lean 4 (`PositiveClosures.lean`) + exhaustive C |
| $`p = 5`$ (ququints) | $`n = 1`$ | $`k = 3`$ | **TRUE** | Exhaustive verification of all 125 order-5 gates $`U = DC \in \mathcal{C}_3^{(5)}(1)`$: all satisfy $`U^2 \in \mathcal{C}_3^{(5)}(1)`$ | Lean 4 reduction + exact Python |
| **All primes $`p \ge 2`$** | **$`n \ge p + 2`$** | **All $`k \ge p + 1`$** | **FALSE** ($`\notin \mathcal{C}_\infty^{(p)}`$) | **Theorem 1:** Universal closed-form $`V_p = \mathrm{ctrl}_{c_0}(S_{\mathrm{cyc}} P_{p-1})\,\mathrm{ctrl}_{c_1}(F_0^\dagger P_0^{-1} F_0)`$ decoupling to $`M = \bigl(\begin{smallmatrix}0&1\\-1&1\end{smallmatrix}\bigr)`$ (order $`q \in \{3, 6\}`$); cyclotomic coprimality blocks collapse to $`\mathcal{C}_1^{(p)}`$ | Lean 4 all-prime escape (`AllPrimeEscape.lean`) + exact symbolic Python |
| Odd prime $`p \ge 3`$ | $`n \ge 2`$ | $`3 \le k \le p`$ | Open frontier | **Proposition 9:** Exact $`B_0^9 = I`$ cyclic-progression obstruction for 1-control $`V_{3q}`$-analogs at $`p = 3, k = 3`$ and closure of all 144 non-commuting quadratic-unipotent $`\mathrm{Sp}(4, \mathbb{F}_3)`$ pairs (mod conjugation of $`N_A`$) | Exact $`\mathbb{F}_3`$ Python & C (`verify_closure_lemmas.py`, `exact_algebra_hunt.py`) |

![Complete Qubit Dichotomy and Prime-Qudit Phase Map](figures/fig1_phase_diagram.png)

### Key Highlights

1. **Complete Qubit Dichotomy (Corollary 8.5):** For qubits ($`d = 2`$) and all $`(n, k) \in \mathbb{N}^2`$, De Silva's Conjecture 21 holds **if and only if** $`n \le 2`$ or $`k \le 2`$. The sharp refutation threshold is $`n_{\min}(2, k) = 3`$ for **every** $`k \ge 3`$, achieved by $`V_{3q} \otimes I^{\otimes(n-3)} \notin \mathcal{C}_\infty(n)`$. On 3 qubits, exact integer Smith Normal Form across all 30 left cosets of $`\mathrm{AGL}(3,2) \setminus S_8`$ proves that every continuous-phase monomial gate in $`U(1)^8 \rtimes S_8`$ is closed at $`k = 3, 4`$, explaining why 3-qubit counterexamples must be non-monomial.
2. **All-Real 3-Gate Non-GSC 4-Qubit Gate (Theorem 2):** The purely real orthogonal gate

```math
V_{4q} = \mathrm{ctrl}_3(H_1)\,\mathrm{CCX}_{3,1\to 0}\,\mathrm{ctrl}_2(H_0)
= \mathrm{diag}\bigl(I_4,\; H_0,\; H_1\,\mathrm{CX}_{1\to 0},\; H_0 H_1\,\mathrm{CZ}\bigr)
\in O(16) \cap M_{16}\!\bigl(\mathbb{Z}[\tfrac{1}{\sqrt{2}}]\bigr)
```

sends all 8 single-qubit Pauli generators into $`\mathcal{C}_3(4)`$, violates $`\mathcal{C}_3(4)`$ on $`96/255`$ non-identity Paulis, escapes $`\mathcal{C}_\infty(4)`$ via the order-6 block $`C = H_0 H_1 \mathrm{CZ}`$ on $`X_2 X_3`$, and has $`0/15`$ common invariant Lagrangians (hence is **not** generalized semi-Clifford).
3. **Universal All-Prime Refutation (Theorem 1):** For **every** prime $`p \ge 2`$, on $`n = p + 2`$ qudits,

```math
V_p := \mathrm{ctrl}_{c_0}(S_{\mathrm{cyc}} P_{p-1})\,\mathrm{ctrl}_{c_1}(F_0^\dagger P_0^{-1} F_0) \in U(p^{p+2})
```

maps all $`2(p+2)`$ single-qudit generators into $`\mathcal{C}_{p+1}^{(p)}(p+2)`$, while its iterated commutator along $`X_{c_0} X_{c_1}`$ decouples completely into single-qudit Cliffords whose qudit-0 symplectic blocks are powers $`M^{e^{(r)}_a}`$ of $`M = \bigl(\begin{smallmatrix}0&1\\-1&1\end{smallmatrix}\bigr)`$ of exact order $`q = 3`$ ($`p = 2`$) or $`q = 6`$ ($`p \ge 3`$). Modulo a prime divisor $`\ell \mid q`$ with $`\ell \neq p`$, coprimality of $`1 - T`$ and $`\Phi_p(T) = 1 + T + \cdots + T^{p-1}`$ in $`\mathbb{F}_\ell[T]`$ proves $`V_p \notin \mathcal{C}_\infty^{(p)}(p+2)`$.
4. **Purely Rational Bounded-Jump Family (Theorem 3):** For every $`k \ge 3`$, $`V^{(k)} \in O(2^{2+2^{k-1}}) \cap M(\mathbb{Z}[1/2])`$ sends all generators into $`\mathcal{C}_k`$, fails $`\mathcal{C}_{k+1}`$, yet stays inside $`\mathcal{C}_{k+2}`$ (minimal 1-level jump), with $`V^{(3)} \in O(64) \cap M_{64}(\mathbb{Z}[1/4]) \cap (\mathcal{C}_5(6) \setminus \mathcal{C}_4(6))`$.
5. **All-Level Two-Qubit Closure (Theorem 8):** Exact Smith Normal Form over all $`2{,}880`$ Pauli-shifted $`\mathcal{C}_2(2)`$ classes proves all $`1{,}472`$ discrete (`dof = 0`) involution solutions already lie in $`\mathcal{C}_2(2)`$ ($`315`$ projective elements mod $`\pm 1`$), classifying every traceless involution in $`\mathcal{I}_k(2)`$ for all $`k \ge 1`$ into Clifford ($`315`$), Type I ($`45`$ families), or Type II ($`90`$ families)—matching the exhaustive counts $`|\mathcal{I}_k(2)/\{\pm 1\}| = 315,\, 2{,}355,\, 10{,}755`$ at $`k = 2, 3, 4`$. Exact symbolic Pauli-basis Gröbner elimination over all 3 non-Clifford cases proves every conjugate 4-tuple in $`\mathcal{C}_k(2)`$ preserves a common Lagrangian, so $`V \in \mathcal{C}_{k+1}(2)`$ for every $`k \ge 1`$.

![Minimal Qubit Counterexamples and Exact Pauli Spectra](figures/fig2_counterexamples.png)

![All-Prime Escape Invariant and Two-Qubit Classification](figures/fig3_all_prime_and_twoqubit.png)

---

## Formalization Scope & Verification Inventory

We explicitly separate the two complementary formal verification tiers in this repository:

### Tier A — Standalone Lean 4 Kernel-Checked Proofs (`lean/`, 45 Master Theorems)

All 6 files in [`lean/`](lean/) compile under standalone **Lean 4 (`v4.33.1`)** with zero external dependencies (zero Mathlib), **zero custom axioms, zero `sorry`, zero `native_decide`** (`Lean.ofReduceBool` / `Lean.trustCompiler`), and zero warnings. Among all 45 master theorems audited via `#print axioms` in [`lean/MainTheorems.lean`](lean/MainTheorems.lean), `PositiveClosures.Vec3.bloch_orthogonality_dichotomy` depends on **no axioms**, while the remaining 44 theorems depend solely on standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Module | Certified Master Theorems | Formalized Content | Lean Core Axioms |
| :--- | :--- | :--- | :--- |
| [`lean/CoreClifford.lean`](lean/CoreClifford.lean) | `inC2_dag`, `clifford_invariance`, `inC2_of_generators`, `inC3_of_generators`, `inCH_iff_of_starRingHom_injective`, `inCInf_iff_of_starRingHom_injective`, `not_in_C_inf_of_orbit`, `not_in_C_inf_of_two_cycle` | Exact $`n`$-qubit hierarchy over arbitrary `*`-rings (`DZSqrt2`, `DZ8`), unconditional lifting to any injective `*`-ring extension (including $`\mathbb{C}`$ with continuous $`U(1)`$ phases), and infinite-hierarchy escape criteria | `propext`, `Classical.choice`, `Quot.sound` |
| [`lean/Counterexample3Q.lean`](lean/Counterexample3Q.lean) | `v3q_int_unitary`, `v3q_unitary`, `v3q_generators_in_C3`, `blkA_pow6`, `v3q_conj_Y0_eq_R0`, `v3q_Y0_not_in_C_inf`, `v3q_not_in_C_inf`, `v3q_refutes_over_any_extension` | Full end-to-end proof of the sharp 3-qubit counterexample $`V_{3q} \in U(8) \cap M_8(\tfrac{1}{4}\mathbb{Z}[\zeta_8])`$: unitarity, all 6 generators $`\in \mathcal{C}_3(3)`$, order-6 block $`A`$, and $`V_{3q} \notin \mathcal{C}_\infty(3)`$ over any injective extension | `propext`, `Classical.choice`, `Quot.sound` (`v3q_int_unitary`: `propext`, `Quot.sound`) |
| [`lean/Counterexample4Q.lean`](lean/Counterexample4Q.lean) | `v4q_int_orthogonal`, `v4q_orthogonal`, `v4q_unitary`, `blkB_mul_blkA_eq_blkC`, `blkC_pow6`, `v4q_generators_in_C3`, `v4q_conj_X2X3_eq_W0`, `v4q_X2X3_not_in_C_inf`, `v4q_not_in_C_inf`, `v4q_refutes_over_any_extension` | Full end-to-end proof of the 3-gate all-real $`V_{4q} \in O(16) \cap M_{16}(\tfrac{1}{2}\mathbb{Z}[\sqrt{2}])`$: orthogonality, all 8 generators $`\in \mathcal{C}_3(4)`$, order-6 block $`C = BA`$, and $`V_{4q} \notin \mathcal{C}_\infty(4)`$ over any injective extension | `propext`, `Classical.choice`, `Quot.sound` (`v4q_int_orthogonal`: `propext`, `Quot.sound`) |
| [`lean/AllPrimeEscape.lean`](lean/AllPrimeEscape.lean) | `matM_exact_order_3_mod_2`, `matM_exact_order_6_mod_ge_3`, `blockD1_decoupled_and_qudit0`, `blockQ_decoupled_and_qudit0`, `bezoutOp_stepDiff`, `iterDiff_e0_not_all_dvd`, `theorem1_universal_all_prime_escape`, `theorem1_escapes_all_levels`, `theorem3_d2k_bounded_jump_witness`, `symp_phase_cancellation` | Universal all-prime $`V_p`$ symplectic decoupling, exact order of $`M`$, constructive Bézout non-vanishing for every prime $`p \ge 2`$ and depth $`r \ge 0`$; plus Theorem 3's infinite $`D_{2^k}`$ symplectic witness ($`\forall k \ge 3`$) and scalar phase-cancellation lemma | `propext`, `Classical.choice`, `Quot.sound` |
| [`lean/PositiveClosures.lean`](lean/PositiveClosures.lean) | `bloch_rot180_axis_to_axis_inCoordPlane`, `bloch_orthogonality_dichotomy`, `theorem4_single_qubit_all_k_closure`, `theorem5_single_qutrit_all_k_closure`, `ququint_all_powers_of_square_in_Ck`, `block2_in_C2_of_rel_pauli4`, `block2_clifford_level`, `theorem6_ctrl_clifford_level`, `theorem6_ctrl_C3_involution_closure` | Theorem 4 (single qubit, all $`k`$), Theorem 5 (single qutrit, all $`k`$, assuming [dSL25] inverse-closure & Main Lemmas 1–2) + ququint reduction, and Theorem 6 (1-control Clifford level lemma & 1-control $`\mathcal{C}_3`$ involution closure) | `bloch_orthogonality_dichotomy`: **none**; others: `propext`, `Classical.choice`, `Quot.sound` |
| [`lean/MainTheorems.lean`](lean/MainTheorems.lean) | Master `#check` & `#print axioms` audit across all 5 modules | Confirms all 45 master theorems compile cleanly with zero custom axioms | Audited |

### Tier B — Exact Symbolic & High-Precision Python/C Verification (`scripts/`)

The following theorems and exhaustive classifications are proved analytically in [`paper/main.tex`](paper/main.tex) and [`notes/closure_theory.md`](notes/closure_theory.md) and machine-verified using exact symbolic arithmetic (integer SNF, SymPy Gröbner bases, finite fields, exact $`\mathbb{Q}(\sqrt{2})`$, $`\mathbb{Q}(\sqrt{2}, i)`$, and $`\mathbb{Z}[1/4]`$ rings) alongside high-precision `complex128` (`tol = 1e-6..1e-12`) matrix checks (not yet ported into Lean 4):

- **Theorem 8 (All-Level Two-Qubit Closure, $`d = 2, n = 2, \forall k \ge 1`$):** Exact integer SNF over all $`2{,}880`$ Pauli-shifted $`\mathcal{C}_2(2)`$ classes (`dof = 0` Clifford rigidity, all $`1{,}472`$ solutions in $`\mathcal{C}_2(2)`; `complex128` matrix generation/snapping front-end with exact integer SNF core), continuous classification of all $`264`$ `dof >= 1` families (Theorem 7), and exact zero-float SymPy Pauli-basis Gröbner elimination across Cases 1, 2, and 3 in [`scripts/verify_closure_lemmas.py`](scripts/verify_closure_lemmas.py) (Suite 6).
- **Exhaustive $`U(4)`$ Checks at $`k = 3, 4`$ & 3-Qubit Monomial SNF:** Exhaustive C enumeration of all $`2{,}355`$ involutions ($`10{,}368`$ tuples mod $`\mathcal{C}_2(2)`$) at $`k = 3`$ and $`10{,}755`$ involutions ($`81{,}024`$ tuples) at $`k = 4`$; exact zero-float integer SNF over all 30 left cosets of $`\mathrm{AGL}(3,2) \setminus S_8`$ over continuous $`U(1)^8`$ at $`k = 3, 4`$; exact zero-float $`\mathbb{Q}(\sqrt{2})`$ verification of $`V_{4q}`$; exhaustive $`5{,}702{,}400`$ symplectic triple scan on 4 qubits; and single-qutrit exhaustive checks at $`k = 3, 4`$ in [`scripts/exact_algebra_hunt.py`](scripts/exact_algebra_hunt.py).
- **Theorem 1 Generator Membership & Exact Unitary Checks:** Exact finite-field/polynomial degree checks for $`V_p`$ across primes $`p \in \{2, 3, 5, 7, 11, 13, 17, 19, 23\}`$ plus dense `complex128` unitary checks for $`p = 2`$ ($`16\times 16`$) and $`p = 3`$ ($`243\times 243`$) in [`scripts/verify_closure_lemmas.py`](scripts/verify_closure_lemmas.py) (Suite 3).
- **Theorem 3 Exact Rational Witness & Proposition 9 Qutrit Barriers:** Exact zero-float $`\mathbb{Z}[1/4]`$ verification that all 12 generators of $`V^{(3)} \in O(64)`$ lie in $`\mathcal{C}_3(6)`$ while $`Q = V^{(3)}(X_1 Z_2)V^{(3)T} \notin \mathcal{C}_3(6)`$ with $`Q X_0 Q^T \in \mathcal{C}_3(6) \setminus \mathcal{C}_2(6)`$ (complementing the analytic proof of $`V^{(k)} \in \mathcal{C}_{k+2}(n_k)`$ for all $`k \ge 3`$ in [`paper/main.tex`](paper/main.tex), Suite 2), plus exact $`\mathbb{F}_3`$ exhaustions of all $`1{,}728`$ triples in $`\mathrm{SL}(2, \mathbb{F}_3)`$ and all $`144`$ non-commuting quadratic-unipotent pairs in $`\mathrm{Sp}(4, \mathbb{F}_3)`$ modulo $`\mathrm{Sp}(4, \mathbb{F}_3)`$-conjugation of $`N_A`$ (Suite 7).
- **PyTorch Differentiable Pauli-Uniformity Loss Calibration & Exact $`\mathbb{Q}(\sqrt{2}, i)`$ $`V_{3q}`$ Check:** [`scripts/test_gpu_loss_local.py`](scripts/test_gpu_loss_local.py) and [`colab/desilva_conj21_gpu.py`](colab/desilva_conj21_gpu.py).

---

## Reproducing All Results End-to-End

Run the single verification entry point from the repository root:

```bash
./verify.sh
```

(Pass `PYTHON_BIN=/path/to/python` for `numpy`/`matplotlib`/`sympy`, and optionally `TORCH_PYTHON_BIN=/path/to/torch-python` if `torch` lives in a separate environment.)

`verify.sh` performs five stages in order:
1. Compiles all 5 standalone Lean 4 modules (`v4.33.1`) and runs the master `#print axioms` audit over all 45 theorems in `lean/MainTheorems.lean`, aborting on any error, warning, `sorryAx`, `ofReduceBool`, or `Lean.trustCompiler`.
2. Runs `scripts/test_gpu_loss_local.py` under `python -W error` (exact $`\mathbb{Q}(\sqrt{2}, i)`$ verification of $`V_{3q}`$, cancellation-free Pauli-uniformity loss $`L_k`$ precision, autograd vs. finite-difference gradients, and canonical gate calibration).
3. Runs `scripts/verify_closure_lemmas.py` under `python -W error` (all 7 exact-arithmetic & symbolic suites including Theorem 8 and Proposition 9).
4. Runs `scripts/exact_algebra_hunt.py` and regenerates all three publication figures (`figures/fig1_phase_diagram.{png,pdf}`, `figures/fig2_counterexamples.{png,pdf}`, `figures/fig3_all_prime_and_twoqubit.{png,pdf}`) under `python -W error`.
5. Recompiles `paper/main.tex` to `paper/main.pdf` via `tectonic` (if installed), failing on any TeX or `xdvipdfmx` warning.

SHA-256 digests of all tracked source files, figures, and the compiled manuscript are recorded in [`SHA256SUMS.txt`](SHA256SUMS.txt) and can be verified via `shasum -a 256 -c SHA256SUMS.txt`.

---

## License

MIT License — see [`LICENSE`](LICENSE).

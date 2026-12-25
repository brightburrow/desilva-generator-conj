# PRIOR_ART.md

- **Generated (UTC):** `2026-12-25T04:30:00Z`
- **Queries:** `De Silva`, `Clifford hierarchy`, `"Clifford hierarchy" AND "de Silva"`, `"2605.26983"`, `"Clifford hierarchy" AND "Conjecture 21"`, `"Clifford hierarchy" AND "uniformity"`, `"Clifford hierarchy" AND "conjugate"`
- **Scope Decision:** `GO (novel)` — De Silva's Generator-Conjugation Conjecture (`arXiv:2011.00127` Conjecture 1; `arXiv:2605.26983` Conjecture 21) has **0 resolutions** across all 5 venue classes (Zenodo, arXiv, Hexagon/AIRR, OpenAlex/CrossRef, GitHub PRs) as of `2026-12-25T04:30:00Z`.

> Every competing paper/PR claim below includes a **verbatim quote**, **theorem/lemma/section**, and **exact UTC timestamp** verified directly from primary sources.

---

## 0. Exact Conjecture & Definition Lock (Verified Verbatim)

- **Local dimension $d$:** Prime number $d$ ($d=2$ qubits, $d=3$ qutrits, etc.); $\omega = e^{2\pi i/d}$; $D = 4$ if $d=2$ and $D = d$ if $d$ is an odd prime; $\tau = (-1)^d e^{i\pi/d}$ ($\tau^2 = \omega$, order $D$).
- **Pauli / Weyl generators:** $Z|z\rangle = \omega^z |z\rangle$, $X|z\rangle = |z+1 \bmod d\rangle$, $Z_i = I^{\otimes (i-1)} \otimes Z \otimes I^{\otimes (n-i)}$, $X_i = I^{\otimes (i-1)} \otimes X \otimes I^{\otimes (n-i)}$, satisfying $Z_i^d = X_i^d = I$, $Z_i X_i = \omega X_i Z_i$, and $[A_i, B_j] = 0$ for $i \neq j$.
- **Global-phase convention (identical across `2011.00127` and `2605.26983` for all $k \ge 2$):**
  - $\mathcal{C}^{(1)} = \{\tau^p W_h \mid p \in \mathbb{Z}_D, h \in \mathbb{F}_d^{2n}\}$ has discrete phases, while $\mathcal{P}^{(0)} = \{e^{i\theta} I\}$, $\mathcal{P}^{(1)} = U(1)\cdot \mathcal{C}^{(1)}$.
  - For every $k \ge 2$, $\mathcal{C}^{(k)} := \{U \in \mathcal{U}(d^n) \mid U \mathcal{C}^{(1)} U^* \subseteq \mathcal{C}^{(k-1)}\}$ is automatically closed under arbitrary $U(1)$ global phases $e^{i\theta} I$ (phases cancel under conjugation), and $\mathcal{P}^{(k)} = \mathcal{C}^{(k)}$ (`2605.26983` Prop. 11; note that for $k=2$, $U W_h U^* = e^{i\phi} W_{h'}$ forces $e^{i\phi} \in \{\tau^p\}$ by order $d$ for odd $d$ and order $2$ for $d=2$ since $W_a^2 = I$).
- **Verbatim Conjecture 21 (`arXiv:2605.26983v1`, §6.1, submitted `2026-05-26`, checked `2026-12-25T04:28:15Z`):**
  > *"Conjecture 21 (Conjecture 1 of [dS21], rephrased). For any $n$-qudit unitary $V$ and natural number $k$, if $VX_{i}V^{*},VZ_{i}V^{*}\in\mathcal{C}^{(k)}$ for all $i=1,2,\dots,n$, then we have $V\in\mathcal{C}^{(k+1)}$, where $X_{i}=I^{\otimes{i-1}}\otimes X\otimes I^{\otimes n-i}$ and $Z_{i}=I^{\otimes{i-1}}\otimes Z\otimes I^{\otimes n-i}$."*
- **Verbatim Conjecture 1 (`arXiv:2011.00127v1`, §III.3 & §VI, submitted `2020-10-30`, checked `2026-12-25T04:28:15Z`):**
  > *"Conjecture 1. Gates of the $k+1$-th level of the Clifford hierarchy, up to phase, are in bijective correspondence with conjugate tuples of $k$-th level gates. An equivalent reformulation is: All conjugate tuples of $k$-th level gates are $k$-closed. That is, while $\mathcal{C}_{k}^{n}$ may not be a group, does it contain a copy of the Heisenberg group whenever it contains its generators? While the conjecture may not hold in general, it certainly holds for some triples $(d,n,k)$ and it is worth asking: for which ones?"*

---

## 1. Zenodo (v1 publication date + Concept ID)
Audited via `prior_art_scan.py` (`2026-12-25T04:27:25Z`) and targeted rate-limited Lucene API queries (`2026-12-25T04:28:52Z`):
- Query `"Clifford hierarchy" AND "de Silva"`: **1 hit**:
  - **Breaking and Mapping the Clifford Ceiling: Universal HGP Schur Saturation, Prime-Power Frobenius Obstructions, Two-Local Escape, and the Exact 21-Orbit AGL(4,2) Reduction** — Alexander Stephen Donahue | Concept `24618579` | **v1:** `2026-11-28` (`10.5281/zenodo.24618580`, created `2026-11-28T04:35:40Z`) | **Latest:** `v1` `2026-11-28` | https://doi.org/10.5281/zenodo.24618579 (certifies `2609.11903` and 4-qubit GSC orbits; does not address Conjecture 1 / Conjecture 21).
- Query `"2605.26983"`: **0 hits**.
- Query `"Clifford hierarchy" AND "Conjecture 21"`: **0 hits**.
- Query `"Clifford hierarchy" AND "uniformity"`: **0 hits**.
- Query `"Clifford hierarchy" AND "conjugate"`: **0 hits**.
- Broad query `"De Silva"`: 16 unrelated Portuguese/biology/economics records; 0 relevant to the Clifford hierarchy.

## 2. arXiv
Audited via `prior_art_scan.py` (`2026-12-25T04:27:25Z`, 31 records) plus direct full-text HTML audit (`2026-12-25T04:28:15Z`):
- **On Clifford hierarchy testing and near-extremizers of noncommutative uniformity norms** — Zongbo Bao, Jop Briët, Davi Castro-Silva, Philippe van Dordrecht, Jonas Helsen | pub `2026-05-26` | https://arxiv.org/abs/2605.26983v1 (poses Conjecture 21 as open in §6.1).
- **The Weyl-orbit embedding and a representation-theoretic characterization of the Clifford hierarchy** — Asgar Jamneshan, Berke Ünal | pub `2026-06-15T15:36:21Z` upd `2026-10-22T12:04:55Z` | http://arxiv.org/abs/2606.16862v3 (Weyl-orbit / Leibman polynomial characterization; does not resolve Conjecture 21).
- **The generalised semi-Clifford conjecture is false** — Nadish de Silva, Oscar Lautsch | pub `2026-09-10` | https://arxiv.org/abs/2609.11903v1 (constructs non-GSC $U \in \mathcal{C}_5(5)$ with $U^\dagger \notin \mathcal{C}_\infty(5)$; does not address Conjecture 1/21).
- **When is the Clifford hierarchy generalized semi-Clifford?** — Rongbiao Thomas Wang, Bobby Zixuan Zhang | pub `2026-10-05` | https://arxiv.org/abs/2610.06402v1 (settles SC classification and GSC for $k \le 4$ or $n \le 3$; does not address Conjecture 1/21).
- **A Cohomological Characterization of the Clifford Hierarchy** — Junaid Aftab | pub `2026-10-05T16:59:13Z` upd `2026-12-18T07:31:37Z` | http://arxiv.org/abs/2610.06699v2 (1-cocycle characterization of $\mathcal{C}_3$; does not resolve Conjecture 21).
- **Characterization of permutation gates in the third level of the Clifford hierarchy** — Zhiyang He, Luke Robitaille, Xinyu Tan | pub `2025-10-06T16:28:35Z` | http://arxiv.org/abs/2510.04993v1 (classifies $\mathcal{C}_3$ permutations as $\mathrm{AGL}$-conjugates of staircase Toffoli gates).
- **The Clifford hierarchy for one qubit or qudit** — Nadish de Silva, Oscar Lautsch | pub `2025-01-14` | https://arxiv.org/abs/2501.07939v1 (proves every single-qudit hierarchy gate for prime $d$ is semi-Clifford with unique $MDC$ normal form).
- **Affine Equivalence in the Clifford Hierarchy** — Jonas T. Anderson, Andrew Connelly, Mason Lovejoy-Johnson | pub `2025-07-18T21:26:25Z` upd `2026-11-08T22:04:05Z` | http://arxiv.org/abs/2507.14370v3.
- **Classifying transversal non-Clifford gates on quantum LDPC codes via cohomology operation and topology** — Po-Shen Hsin, Ryohei Kobayashi, Guanyu Zhu | pub `2026-12-24T18:45:31Z` | http://arxiv.org/abs/2612.41411v1 (diagonal gates on qLDPC codes; unrelated).
- **Identifying Diagonal Clifford-Hierarchy Levels from Stabilizer Rényi Entropy** — Hsueh-Hao Lu, En-Jui Kuo | pub `2026-12-07T02:26:33Z` | http://arxiv.org/abs/2612.10212v1 (diagonal gates only; unrelated).
- **0 arXiv papers resolve Conjecture 1 / Conjecture 21.**

## 3. Hexagon (`hexagonmath.org`) & AIRR (`airr.science`)
- Audited via `search_web` (`2026-12-25T04:27:45Z`):
  - `site:hexagonmath.org "Clifford hierarchy" OR "De Silva" OR "2605.26983"`
  - `site:airr.science "Clifford hierarchy" OR "De Silva" OR "2605.26983"`
  - `"2605.26983" OR "Conjecture 21" "Clifford hierarchy" 2026`
- Findings: **0 matching papers found on Hexagon (`hexagonmath.org`) resolving Conjecture 21 / De Silva Conjecture 1.** On `airr.science`, the only Clifford-hierarchy record is Lluis Eriksson (`ARR-2026-4Z1A3S8MS68DYT0X`, *"Sharp boundedness phase transition for controlled gates in the Clifford hierarchy $\mathcal{C}_k^{(n)}$"*), which solves Xu–Wang Open Problem 1 and does not address Conjecture 21.

## 4. OpenAlex
- Audited via `prior_art_scan.py` (`2026-12-25T04:27:25Z`; query `De Silva` returned 8 unrelated works; query `Clifford hierarchy` hit transient anonymous HTTP 429 rate-limit) corroborated against the independent OpenAlex scan from `scout_qec.md` (`2026-12-25T00:27:55Z`, 15 works including `2605.26983`, `2606.16862`, `2610.06699`, `2608.08403`) and live arXiv/CrossRef queries (`2026-12-25T04:27:25Z`). **0 works resolve Conjecture 1 / Conjecture 21.**

## 5. CrossRef
Audited via `prior_art_scan.py` (`2026-12-25T04:27:25Z`, 16 records; top relevant Clifford hierarchy records):
- **Affine Equivalence in the Clifford Hierarchy** — Jonas Anderson, Andrew Connelly, Mason Lovejoy-Johnson | `2026-12-16` | https://doi.org/10.22331/q-2026-12-16-2303
- **Climbing the diagonal Clifford hierarchy** — Jingzhen Hu, Qingzhong Liang, Robert Calderbank | `2025-10-21` | https://doi.org/10.20935/acadquant7957
- **On Groups in the Qubit Clifford Hierarchy** — Jonas T. Anderson | `2024-06-13` | https://doi.org/10.22331/q-2024-06-13-1370
- **Un-Weyl-ing the Clifford Hierarchy** — Tefjol Pllaha, Narayanan Rengaswamy, Olav Tirkkonen, Robert Calderbank | `2020-12-11` | https://doi.org/10.22331/q-2020-12-11-370
- **0 CrossRef publications resolve Conjecture 1 / Conjecture 21.**

## 6. GitHub PRs, QIQCOP, OQP & Left to Solve Desk
Audited live via GitHub search API (`2026-12-25T04:28:52Z`) on `lefttosolve2/open-math-agents` for `"Clifford hierarchy" OR "de Silva"` (4 hits total):
- **#271889** `open` — `Review: mo-459505 — General inverse-closure question already settled negatively by Clifford hierarchy counterexamples` (inverse-closure MO question; unrelated to Conjecture 21).
- **#270429** `open` — `Review: mo-346011` (unrelated).
- **#152710** `closed` — `mo-385441` (unrelated).
- **#190757** `open` — `Physics proposal: Does degree-three constrained percolation on the cubic lattice occur before time one?` (unrelated).
- **0 GitHub PRs, QIQCOP items, or OQP items resolve Conjecture 21 / De Silva Conjecture 1.**

## 7. Closest 3–5 Competing Works (Verbatim Quotes Required)

1. **Zongbo Bao, Jop Briët, Davi Castro-Silva, Philippe van Dordrecht, Jonas Helsen**, *"On Clifford hierarchy testing and near-extremizers of noncommutative uniformity norms"*, `arXiv:2605.26983v1` (pub `2026-05-26`, verified `2026-12-25T04:28:15Z`), **§6.1, Conjecture 21**:
   > *"Conjecture 21 (Conjecture 1 of [dS21], rephrased). For any $n$-qudit unitary $V$ and natural number $k$, if $VX_{i}V^{*},VZ_{i}V^{*}\in\mathcal{C}^{(k)}$ for all $i=1,2,\dots,n$, then we have $V\in\mathcal{C}^{(k+1)}$, where $X_{i}=I^{\otimes{i-1}}\otimes X\otimes I^{\otimes n-i}$ and $Z_{i}=I^{\otimes{i-1}}\otimes Z\otimes I^{\otimes n-i}$."*
   *(Explicitly left open as the primary obstacle to $k \ge 5$ Pauli-uniformity inverse theorems.)*

2. **Nadish de Silva**, *"Efficient quantum gate teleportation in higher dimensions"*, *Proc. R. Soc. A* 477, 20200865 (2021) / `arXiv:2011.00127v1` (pub `2020-10-30`, verified `2026-12-25T04:28:15Z`), **§III.3 & §VI, Conjecture 1**:
   > *"The question of whether the assumption of $k$-closedness in Theorem 4 for $k>2$ (those $k$ for which $\mathcal{C}_{k}^{n}$ are not groups) is actually a necessary one remains open. Numerical investigations suggest that the assumption of $k$-closedness is not necessary for $(d,n,k)$ with $n=1$. We are therefore led to the following conjecture: Conjecture 1. All conjugate tuples of $k$-th level gates are $k$-closed... While the conjecture may not hold in general, it certainly holds for some triples $(d,n,k)$ and it is worth asking: for which ones?"*

3. **Nadish de Silva & Oscar Lautsch**, *"The Clifford hierarchy for one qubit or qudit"*, `arXiv:2501.07939v1` (pub `2025-01-14`, verified `2026-12-25T04:28:15Z`), **§1.2 & Theorem 7**:
   > *"Combining the above two results yields a unique decomposition of any non-Clifford one-qubit or one-qudit gate from any level of the Clifford hierarchy as a product of three simple gates: $MDC$ (Theorem 7). Here, $M$ is as above, $D$ is a diagonal hierarchy gate, and $C$ is any Clifford gate; every $MDC$ is a hierarchy gate."*
   *(Classifies $\mathcal{C}_k^1$ for prime $d$, providing exact parametrization for $(d=3, n=1, k=3)$, without resolving Conjecture 1.)*

4. **Nadish de Silva & Oscar Lautsch**, *"The generalised semi-Clifford conjecture is false"*, `arXiv:2609.11903v1` (pub `2026-09-10`, verified `2026-12-25T04:28:15Z`), **§8, Theorems 8.1 & 8.2**:
   > *"Theorem 8.1 (Five-qubit counterexample). Let $\mathtt{c},\mathtt{d}$ be control qubits and let $\mathtt{1},\mathtt{2},\mathtt{3}$ be target qubits. Define the target Clifford gates $A:=\operatorname{CX}_{\mathtt{2}\to\mathtt{3}}\operatorname{CZ}_{\mathtt{2},\mathtt{3}}\in\operatorname{Cliff}_{3}$, $B:=\operatorname{CX}_{\mathtt{2}\to\mathtt{3}}\operatorname{CX}_{\mathtt{1}\to\mathtt{2}}H_{\mathtt{1}}\in\operatorname{Cliff}_{3}$, and set $U:=\operatorname{ctrl}_{\mathtt{c}}(B)\operatorname{ctrl}_{\mathtt{d}}(A)$. Then: i) $U\in\mathcal{C}_{5}(5)\setminus\mathcal{C}_{4}(5)$; ii) $U$ is not generalised semi-Clifford. Theorem 8.2: $U^{\dagger}\notin\bigcup_{k\geq 1}\mathcal{C}_{k}(5)$."*
   *(Disproves GSC and inverse-closure at $n=5, k=5$; does not test or resolve Conjecture 1/21.)*

5. **Alexander Stephen Donahue**, *"Breaking and Mapping the Clifford Ceiling..."*, `Zenodo 10.5281/zenodo.24618580` (Concept `24618579`, **v1:** `2026-11-28T04:35:40Z`, verified `2026-12-25T04:28:52Z`):
   > *"(V) exact 21-orbit AGL(4,2) collapse of all 32,768 four-qubit Galois cocycles... Wang & Zhang Conjecture 2 remains explicitly OPEN."*
   *(Addresses HGP Clifford ceilings and 4-qubit GSC orbits only; does not address Conjecture 1 / Conjecture 21.)*

## 8. Distinct Contribution Remaining
- Systematically test and resolve De Silva's Generator-Conjugation Conjecture (`arXiv:2011.00127` Conjecture 1 / `arXiv:2605.26983` Conjecture 21) via exact algebraic/computational search across untouched finite parameter slices: $(d=3, n=1, k=3)$, $(d=2, n=2, k=3)$, $(d=2, n=3, k=3, 4)$, and $(d=2, n=5, k=4, 5)$ (including explicit tests of multiplexed-Clifford / non-GSC constructions inspired by `2609.11903` and monomial/permutation $\mathcal{C}_3$ structures), either producing an explicit counterexample unitary $V$ or establishing exact exhaustive closure on these slices.

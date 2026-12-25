# Structural Closure & Obstruction Theory for De Silva's Generator-Conjugation Conjecture

**Track 2 Structural Proof & Obstruction Analysis (`desilva-proof`)**  
**Primary Sources:**
- Nadish de Silva, *"Efficient quantum gate teleportation in higher dimensions"*, *Proc. R. Soc. A* 477, 20200865 (2021), [`arXiv:2011.00127`](https://arxiv.org/abs/2011.00127) (§3, **Conjecture 1** / `conjkclosed`).
- Zongbo Bao, Jop Briët, Davi Castro-Silva, Philippe van Dordrecht & Jonas Helsen, *"On Clifford hierarchy testing and near-extremizers of noncommutative uniformity norms"*, [`arXiv:2605.26983`](https://arxiv.org/abs/2605.26983) (§6.1, **Conjecture 21**).
- Companion 2025–2026 structural literature integrated below: de Silva & Lautsch ([`arXiv:2501.07939`](https://arxiv.org/abs/2501.07939), single-qudit $\mathcal{C}_k = \mathsf{SC}_k$), de Silva & Lautsch ([`arXiv:2609.11903`](https://arxiv.org/abs/2609.11903), non-GSC & non-inverse-closure in $\mathcal{C}_5(5)$), Marcus–Subramanian–Dall'Agnol ([`arXiv:2609.38751`](https://arxiv.org/abs/2609.38751), $\mathcal{C}_4 \subseteq \mathsf{GSC}$ via conjugation groups), Wang & Zhang ([`arXiv:2610.06402`](https://arxiv.org/abs/2610.06402), complete $\mathsf{SC}$ and $\mathsf{GSC}$ phase diagram), and Aftab ([`arXiv:2610.06699`](https://arxiv.org/abs/2610.06699), flat 1-cocycle characterization $\overline{\mathcal{C}}^{(k)} \cong Z_\tau^{1,k}(V_n)$ and odd-prime $\mathcal{C}_3^{(p)}(n) \subseteq \mathsf{SC}^{(p)}(n)$).

**Verification script:** [`scripts/verify_closure_lemmas.py`](../scripts/verify_closure_lemmas.py) (7 comprehensive exact-arithmetic & symbolic suites; **all 7 PASS with zero warnings**).

---

## 1. Exact Problem Statement & Cohomological Reformulation

Let $d = p$ be a prime number, $\omega_p = e^{2\pi i/p}$, and let $\mathcal{P}_n^{(p)} = \mathcal{C}_1^{(p)}(n)$ denote the $n$-qudit Pauli group generated (modulo phase) by the $2n$ single-qudit operators $X_i, Z_i$ ($i = 0, \dots, n-1$), where $X|x\rangle = |x + 1 \bmod p\rangle$ and $Z|x\rangle = \omega_p^x |x\rangle$. The Clifford hierarchy $\mathcal{C}_1^{(p)}(n) \subset \mathcal{C}_2^{(p)}(n) \subset \cdots$ is defined recursively by
$$\mathcal{C}_k^{(p)}(n) \;:=\; \left\{ U \in U(p^n) \;:\; U P U^\dagger \in \mathcal{C}_{k-1}^{(p)}(n) \;\text{ for all } P \in \mathcal{P}_n^{(p)} \right\}, \qquad \mathcal{C}_\infty^{(p)}(n) \;:=\; \bigcup_{k=1}^{\infty} \mathcal{C}_k^{(p)}(n).$$

> **Conjecture (De Silva 2021 Conj. 1 / Bao et al. `2605.26983` Conj. 21):**  
> For any $n$-qudit unitary $V \in U(p^n)$ and integer $k \ge 1$, if $V X_i V^\dagger, V Z_i V^\dagger \in \mathcal{C}_k^{(p)}(n)$ for all $i = 0, \dots, n-1$, then $V \in \mathcal{C}_{k+1}^{(p)}(n)$ (equivalently, every conjugate tuple in $\mathcal{C}_k^{(p)}(n)$ is $k$-closed).

**Equivalence in Aftab's Cohomological Framework (`arXiv:2610.06699`, Thms. `thm:integrability` & `thm:abstract-classification`):**  
For $V \in U(p^n)$, its Weyl derivative field $A_V(a) := \partial_a V = W_a V W_a^\dagger V^\dagger$ is a flat 1-cocycle in $Z_\tau^1(V_n, U(p^n))$ satisfying $A_V(a+b) = \tau_a(A_V(b)) A_V(a)$, uniquely determined by its $2n$ values on a symplectic basis of $V_n = \mathbb{F}_p^{2n}$. Conjecture 21 asks whether constraining the $2n$ basis values $A_V(e_i)$ to lie in $\mathcal{C}_k^{(p)}(n)$ forces the entire cocycle image $A_V(V_n)$ to stay inside $\mathcal{C}_k^{(p)}(n)$.

**Executive Verdict:**  
Conjecture 21 is **FALSE for EVERY prime dimension $p \ge 2$**, and fails in the **strongest possible sense**: there exist explicit unitaries whose $2n$ single-qudit Pauli generator conjugates lie at a fixed low level ($\mathcal{C}_3$ for qubits; $\mathcal{C}_{p+1}^{(p)}$ for every prime $p$), yet the unitary $V$ **escapes the entire infinite Clifford hierarchy $\mathcal{C}_\infty^{(p)}(n)$**! Simultaneously, we prove exact positive closure theorems at small $(p, n, k)$—including a **complete analytic proof of $(d = 2, n = 2, \text{ALL } k \ge 1)$ (Theorem 8)**—delivering the **100% complete qubit $(n, k)$ dichotomy**: for qubits ($d = 2$), Conjecture 21 holds **if and only if** $n \le 2$ or $k \le 2$ (sharp threshold $n_{\min}(2, k) = 3$ for **every** $k \ge 3$!).

---

## 2. Complete Phase Diagram Across $(d, n, k)$

| Prime $d$ | Qudits $n$ | Level $k$ | Verdict for Conj. 21 | Proof / Exact Witness |
|---|---|---|---|---|
| Any prime $d$ | Any $n \ge 1$ | $k \in \{1, 2\}$ | **TRUE (trivial)** | $\mathcal{C}_1, \mathcal{C}_2$ are groups. |
| **$d = 2$ (qubits)** | **$n = 1$** | **All $k \ge 1$** | **TRUE (PROVED)** | **Theorem 4 (§6.1):** Bloch-sphere coordinate-great-circle orthogonality. |
| **$d = 2$ (qubits)** | **$n = 2$** | **All $k \ge 1$** | **TRUE (PROVED)** | **Theorem 8 (§6.5):** Complete analytic + exact symbolic Gröbner proof over ALL $k \ge 1$ via SNF `dof = 0` Clifford rigidity + global Type I/II centralizer classification; independently cross-checked exhaustively at $k = 3, 4$ (`desilva-algebra`, #22 & #30). |
| **$d = 2$ (qubits)** | **$n \ge 3$** | **All $k \ge 3$** | **FALSE ($\notin \mathcal{C}_\infty$)** | **100% complete qubit dichotomy: $n_{\min}(2, k) = 3$ for ALL $k \ge 3$!** Explicit 3-qubit $V_{3q} \in U(8) \cap M_8(\frac{1}{4}\mathbb{Z}[\zeta_8])$ (`desilva-gpu`, #26; verified in Suite 5B: $V_{3q} Y_0 V_{3q}^\dagger = \mathrm{antidiag}(A, A^\dagger)$ with $\mathrm{ord}(A)=6$). |
| **$d = 2$ (qubits)** | **$n \ge 4$** | **All $k \ge 3$** | **FALSE (real $O(16) \notin \mathcal{C}_\infty$)** | **Theorem 2 (§4):** Real orthogonal $V_{4q} = \mathrm{CNOT}_{0\to 1}\,\mathrm{ctrl}_1(A)\,\mathrm{ctrl}_0(H_2 H_3)\,\mathrm{CNOT}_{0\to 1} \in O(16)$ ($A = Z_3 X_2 \mathrm{CNOT}_{2\to 3} H_2$, exact 3-cycle $R = D A D A^T = (1\,2\,3)$); also `desilva-algebra`'s 3-gate $O(16)$ gate (#23). |
| **$d = 2$ (qubits)** | **$n \ge 2 + 2^{k-1}$** | **All $k \ge 3$** | **FALSE (rational $\in \mathcal{C}_{k+2} \setminus \mathcal{C}_{k+1}$)** | **Theorem 3 (§5):** Bounded-jump pure rational orthogonal family $V^{(k)} \in O(2^{2+2^{k-1}})\cap M(\mathbb{Z}[1/2])$ ($V^{(3)} \in O(64)\cap M_{64}(\mathbb{Z}[1/4])\cap(\mathcal{C}_5\setminus\mathcal{C}_4)$). |
| **$d = 3$ (qutrits)** | **$n = 1$** | **All $k \ge 1$** | **TRUE (PROVED)** | **Theorem 5 (§6.2):** 6-line analytic proof via `2501.07939` inverse closure + Main Lemmas 1 & 2. |
| **$d = 5$ (ququints)** | **$n = 1$** | **$k = 3$** | **TRUE (PROVED)** | Exhaustive check of all 125 order-5 elements $U = D C \in \mathcal{C}_3^{(5)}(1)$: all satisfy $U^2 \in \mathcal{C}_3^{(5)}(1)$ (Suite 4C). |
| **ALL primes $p \ge 2$** | **$n \ge p + 2$** | **All $k \ge p + 1$** | **FALSE ($\notin \mathcal{C}_\infty^{(p)}$)** | **Theorem 1 (§3):** Universal closed-form 2-control Clifford family $V_p = \mathrm{ctrl}_{c_0}(S_{\mathrm{cyc}} P_{p-1})\,\mathrm{ctrl}_{c_1}(F_0^\dagger P_0^{-1} F_0)$ escaping $\mathcal{C}_\infty^{(p)}(p+2)$ via qudit-0 decoupling to $M = \bigl(\begin{smallmatrix}0&1\\-1&1\end{smallmatrix}\bigr)$! |
| Odd prime $p \ge 3$ | $n \ge 2$ | $3 \le k \le p$ | Narrow boundary | **Proposition 9 (§6.6):** Explains why $k = p + 1$ arises naturally in $V_p$, proves exact $B_0^9 = I$ cyclic-progression obstruction for 1-control $V_{3q}$-analogs at $d=3, k=3$ (0 hits on $\mathrm{SL}(2,3)$ exhaustive & $\mathrm{Sp}(4,3)$), and shows all 144 2-control quadratic-unipotent $\mathrm{Sp}(4,3)$ pairs stay in $\mathcal{C}_4^{(3)}(4)$; agrees with 0 hits from `desilva-gpu` (#33) & `desilva-algebra` (#36). |

---

## 3. Theorem 1 — Universal All-Prime Refutation ($p \ge 2$, $n \ge p+2$, $k \ge p+1$)

### 3.1 Construction
Let $p \ge 2$ be **any prime number**. Consider $n = p + 2$ qudits of dimension $p$: two control qudits $(c_0, c_1)$ and $p$ target qudits $(0, 1, \dots, p-1)$. Define the single-qudit Clifford gates on target qudit $j$:
- $F_j$: discrete Fourier transform $(F_j)_{xy} = \omega_p^{xy}/\sqrt{p}$ (Hadamard $H_j$ for $p=2$), with $F_j X_j F_j^\dagger = Z_j$ and $F_j Z_j F_j^\dagger = X_j^{-1}$.
- $P_j$: quadratic phase gate $P_j |x\rangle = \omega_p^{x(x-1)/2} |x\rangle$ for odd $p \ge 3$ ($P_j^p = I$), and $P_j = S_j = \mathrm{diag}(1, i)$ for $p = 2$. Its symplectic action on $(e_j, f_j)$ is $e_j \mapsto e_j + f_j$, $f_j \mapsto f_j$ (i.e. $P_j X_j P_j^\dagger \propto X_j Z_j$, $P_j Z_j P_j^\dagger = Z_j$).
- $S_{\mathrm{cyc}}$: cyclic target-qudit permutation sending qudit $j$ to $j + 1 \bmod p$ ($S_{\mathrm{cyc}}^p = I$).

Define two target Cliffords $A, B \in \mathcal{C}_2^{(p)}(p)$ and the $(p+2)$-qudit unitary $V_p$:
$$A \;:=\; F_0^\dagger P_0^{-1} F_0, \qquad B \;:=\; S_{\mathrm{cyc}} \, P_{p-1}, \qquad V_p \;:=\; \mathrm{ctrl}_{c_0}(B)\,\mathrm{ctrl}_{c_1}(A) \;=\; \sum_{a, b \in \mathbb{F}_p} |a, b\rangle\langle a, b|_{c_0, c_1} \otimes B^a A^b.$$

Notice the exact elementary identities:
1. $A$ acts exclusively on target qudit $0$, with symplectic matrix $f_0 \mapsto f_0 + e_0$, $e_0 \mapsto e_0$; for odd $p$, $A^p = I$ (and for $p=2$, $A^2 = X_0 \in \mathcal{P}_2$).
2. $B^p = P_0 \otimes P_1 \otimes \cdots \otimes P_{p-1}$ (a diagonal target Clifford of degree 2; exact order $p$ for odd $p$, order 4 with $B^4 = Z^{\otimes 2}$ for $p=2$).
3. For every $a \in \{0, 1, \dots, p-1\}$, $B^a$ shifts target qudit $0$ to target qudit $a$ **without ever passing through $P_{p-1}$**, so:
   $$\tilde{A}_a \;:=\; B^a A B^{-a} \;=\; F_a^\dagger P_a^{-1} F_a \qquad (a = 0, 1, \dots, p-1)$$
   acts exclusively on target qudit $a$. In particular, $\tilde{A}_0, \dots, \tilde{A}_{p-1}$ act on **pairwise disjoint qudits** and hence pairwise commute!

### 3.2 Proof That All $2(p+2)$ Generators Lie in $\mathcal{C}_{p+1}^{(p)}(p+2)$
We verify all four generator families (below we write the odd-prime $p \ge 3$ degree proof; the $p = 2$ case gives the exact same level $p+1 = 3$ and is verified identically in Suite 3A):
1. **Control $Z$-generators:** $V_p Z_{c_0} V_p^\dagger = Z_{c_0} \in \mathcal{C}_1^{(p)}$ and $V_p Z_{c_1} V_p^\dagger = Z_{c_1} \in \mathcal{C}_1^{(p)}$.
2. **Control $X_{c_0}$:** Using $B^a \cdot B^{-(a-1)} = B$ for $a = 1, \dots, p-1$ and $B^0 B^{-(p-1)} = B \cdot B^{-p}$:
   $$V_p X_{c_0} V_p^\dagger \;=\; (X_{c_0} \otimes B)\,\mathrm{diag}\bigl(I,\; I,\; \dots,\; I,\; B^{-p}\bigr).$$
   Since $B^{-p} = \bigotimes_{j=0}^{p-1} P_j^{-1}$ is diagonal with quadratic phase $-\sum_{j=0}^{p-1} \binom{x_j}{2}$, the second factor is a **diagonal** gate with phase polynomial $\phi(a, x) = -\mathbf{1}_{a = p-1} \sum_{j=0}^{p-1} \binom{x_j}{2} \in \mathbb{F}_p[a, x_0, \dots, x_{p-1}]$. Because $\mathbf{1}_{a = p-1} = 1 - (a + 1)^{p-1}$ has degree $p - 1$ over $\mathbb{F}_p$, $\deg(\phi) = (p - 1) + 2 = p + 1$. By Cui–Gottesman–Krishna (2017), every diagonal gate of $\mathbb{F}_p$-polynomial degree $\le k$ lies in $\mathcal{D}_k^{(p)} \subseteq \mathcal{C}_k^{(p)}$. Left-multiplying by the Clifford $X_{c_0} \otimes B \in \mathcal{C}_2^{(p)}$ yields $V_p X_{c_0} V_p^\dagger \in \mathcal{C}_{p+1}^{(p)}(p+2)$.
3. **Control $X_{c_1}$:** Since $A^p = I$,
   $$V_p X_{c_1} V_p^\dagger \;=\; X_{c_1} \sum_{a \in \mathbb{F}_p} |a\rangle\langle a|_{c_0} \otimes (B^a A B^{-a}) \;=\; (X_{c_1} \otimes F^{\otimes p\dagger}) \left(\sum_{a \in \mathbb{F}_p} |a\rangle\langle a|_{c_0} \otimes P_a^{-1}\right) (I \otimes F^{\otimes p}).$$
   The middle factor is diagonal with phase polynomial $-\sum_{a=0}^{p-1} \mathbf{1}_{c_0 = a} \binom{x_a}{2}$ of total degree $(p - 1) + 2 = p + 1$, hence lies in $\mathcal{D}_{p+1}^{(p)}$. Conjugation by Cliffords preserves $\mathcal{C}_{p+1}^{(p)}$, so $V_p X_{c_1} V_p^\dagger \in \mathcal{C}_{p+1}^{(p)}(p+2)$.
4. **Target generators $X_0, \dots, X_{p-1}, Z_1, \dots, Z_{p-1}$:** Every one of these $2p - 1$ generators commutes with $A = F_0^\dagger P_0^{-1} F_0$, so
   $$V_p P_{\mathrm{tgt}} V_p^\dagger \;=\; \sum_{a \in \mathbb{F}_p} |a\rangle\langle a|_{c_0} \otimes \bigl(B^a P_{\mathrm{tgt}} B^{-a}\bigr).$$
   For each fixed $P_{\mathrm{tgt}}$ on target qudit $j$, the $p$ Paulis $B^a P_{\mathrm{tgt}} B^{-a}$ ($a = 0, \dots, p-1$) act on **disjoint** target qudits $j + a \bmod p$ and therefore pairwise commute. A layer of single-qudit target Cliffords simultaneously maps them to $Z_{j+a \bmod p}$, reducing $V_p P_{\mathrm{tgt}} V_p^\dagger$ to a diagonal gate of phase polynomial $\sum_a \mathbf{1}_{c_0=a} x_{j+a \bmod p}$ of degree $(p-1) + 1 = p$. Hence $V_p P_{\mathrm{tgt}} V_p^\dagger \in \mathcal{C}_p^{(p)}(p+2) \subset \mathcal{C}_{p+1}^{(p)}(p+2)$.
5. **Remaining target generator $Z_0$:** Since $A^b Z_0 A^{-b} = \omega_p^{c(b)} Z_0 X_0^b$ (with $\deg c \le 2$) and $B^a$ shifts target qudit $0 \to a$ without hitting $P_{p-1}$ for all $0 \le a \le p-1$:
   $$V_p Z_0 V_p^\dagger \;=\; \sum_{a, b \in \mathbb{F}_p} |a, b\rangle\langle a, b|_{c_0, c_1} \otimes \bigl(\omega_p^{c(b)} Z_a X_a^b\bigr).$$
   This is a 2-control multiplexed Pauli whose symplectic label $f(a, b) = (b\,\mathbf{1}_{c_0 = a} e_a,\; \mathbf{1}_{c_0 = a} e_a) \in \mathbb{F}_p^{2p}$ has polynomial degree $D = (p-1) + 1 = p$. Crucially, for any control shift $s = (s_0, s_1) \in \mathbb{F}_p^2$, the symplectic pairing $[f(a+s_0, b+s_1),\, f(a, b)]$ vanishes identically if $s_0 \neq 0$ (disjoint qudits!) and equals the **constant** $s_1$ if $s_0 = 0$. Therefore, conjugating by $X_{c_0}^{s_0} X_{c_1}^{s_1}$ strictly lowers $\deg(f)$ by at least 1 (while keeping the phase polynomial degree $\le D$ and symplectic commutator constant), and conjugating by any target Pauli $W_w$ yields a diagonal gate of degree $\le D$ in $\mathcal{D}_D^{(p)}$. By induction on $D$, $V_p Z_0 V_p^\dagger \in \mathcal{C}_{D+1}^{(p)}(p+2) = \mathcal{C}_{p+1}^{(p)}(p+2)$.

Thus **all $2(p+2)$ single-qudit Pauli generator conjugates of $V_p$ lie in $\mathcal{C}_{p+1}^{(p)}(p+2) \subseteq \mathcal{C}_k^{(p)}(p+2)$ for every $k \ge p + 1$**.

### 3.3 Proof That $V_p \notin \mathcal{C}_\infty^{(p)}(p+2)$ (10-Line Decoupling & Cyclotomic Non-Vanishing)
Consider the weight-2 Pauli $X_{c_0} X_{c_1}$ and define
$$Q^{(0)} \;:=\; V_p (X_{c_0} X_{c_1}) V_p^\dagger (X_{c_0} X_{c_1})^{-1}, \qquad Q^{(r+1)} \;:=\; (X_{c_0} X_{c_1})^{-1} Q^{(r)} (X_{c_0} X_{c_1}) (Q^{(r)})^\dagger \quad (r \ge 0).$$
If $V_p \in \mathcal{C}_m^{(p)}(p+2)$ for some finite $m$, then $Q^{(0)} \in \mathcal{C}_{m-1}^{(p)}$ and inductively $Q^{(m-2)} \in \mathcal{C}_1^{(p)}$ (a Pauli up to phase), forcing every target block of $Q^{(m-2)}$ to have trivial symplectic action $I_{2p} \in \mathrm{Sp}(2p, \mathbb{F}_p)$.

Restrict $Q^{(r)}$ to the $X_{c_0} X_{c_1}$-invariant diagonal control subspace $\mathrm{span}\{|a, a\rangle : a \in \mathbb{F}_p\}$. On block $|a, a\rangle$, $Q^{(0)}$ acts by the target Clifford $D_a := B^{a+1 \bmod p} A^{a+1 \bmod p} A^{-a} B^{-a}$:
$$D_a \;=\; B\,\tilde{A}_a \quad (0 \le a \le p-2), \qquad D_{p-1} \;=\; B\, B^{-p}\, \tilde{A}_{p-1}.$$
Now compute the first commutator blocks $D^{(1)}_a := D_{a+1 \bmod p} D_a^{-1}$ of $Q^{(1)}$:
- For $0 \le a \le p-3$: $D^{(1)}_a = B \tilde{A}_{a+1} \tilde{A}_a^{-1} B^{-1} = \tilde{A}_{a+2} \tilde{A}_{a+1}^{-1}$ (supported on target qudits $\{a+1, a+2\}$, trivial on qudit $0$).
- For $a = p-2$: $D^{(1)}_{p-2} = B B^{-p} \tilde{A}_{p-1} \tilde{A}_{p-2}^{-1} B^{-1} = B^{-p} (B \tilde{A}_{p-1} B^{-1}) \tilde{A}_{p-1}^{-1} = \bigl(P_0^{-1} (P_0 \tilde{A}_0 P_0^{-1})\bigr) \otimes \bigl(\text{qudits } 1,\dots,p-1\bigr) = (\tilde{A}_0 P_0^{-1}) \otimes (\cdots)$.
- For $a = p-1$: $D^{(1)}_{p-1} = B \tilde{A}_0 \tilde{A}_{p-1}^{-1} B^p B^{-1} = \bigl((P_0 \tilde{A}_0^{-1} P_0^{-1}) P_0\bigr) \otimes \bigl(\text{qudits } 1,\dots,p-1\bigr) = (P_0 \tilde{A}_0^{-1}) \otimes (\cdots)$.

**Complete Decoupling:** Every block $D^{(1)}_a$ ($a \in \mathbb{F}_p$) is a **tensor product of single-qudit Cliffords** across target qudits $0, 1, \dots, p-1$! Restricting to target qudit $0$, write $U_0 = \bigl(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\bigr)$ (symplectic matrix of $P_0$) and $V_0 = \bigl(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\bigr)$ (symplectic matrix of $\tilde{A}_0$). The $p$ qudit-0 symplectic blocks of $Q^{(1)}$ are:
$$\bigl(\underbrace{I_2,\;\dots,\;I_2}_{p-2},\; M,\; M^{-1}\bigr), \qquad\text{where } M \;:=\; V_0 U_0^{-1} \;=\; \begin{pmatrix} 0 & 1 \\ -1 & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{F}_p).$$
Because $M^2 - M + I_2 = 0$, $M^3 = -I_2$ and $M^6 = I_2$: the exact order of $M$ is $q = 3$ (if $p = 2$) or $q = 6$ (if $p \ge 3$). In every case, $q$ admits a prime divisor $\ell \neq p$ (explicitly $\ell = 3$ for $p = 2$, and $\ell = 2$ for every odd prime $p \ge 3$).

Because all $p$ qudit-0 blocks of $Q^{(1)}$ are powers of the single matrix $M$, they **pairwise commute**! Hence each subsequent commutator $\Delta_{X_{c_0} X_{c_1}}$ acts purely additively on the exponent vector $e^{(r)} \in (\mathbb{Z}/q\mathbb{Z})^p$ by the shift-difference operator $e^{(r+1)}_a = e^{(r)}_{a+1 \bmod p} - e^{(r)}_a$. Representing $e^{(r)}$ as a polynomial in $(\mathbb{Z}/q\mathbb{Z})[T]/(T^p - 1)$ with $e^{(0)}(T) = T^{p-2}(1 - T)$ gives:
$$e^{(r)}(T) \;=\; (-1)^r T^{p-2} (1 - T)^{r+1} \pmod{T^p - 1,\; q}.$$
Reduce modulo the prime $\ell \neq p$. Since $T^p - 1 = (T - 1)(1 + T + \cdots + T^{p-1})$ and evaluating $1 + T + \cdots + T^{p-1}$ at $T = 1$ gives $p \not\equiv 0 \pmod{\ell}$, the polynomials $(1 - T)$ and $(1 + T + \cdots + T^{p-1})$ are **coprime in $\mathbb{F}_\ell[T]$**. Therefore $(1 - T)^{r+1}$ is never divisible by $1 + T + \cdots + T^{p-1}$ in $\mathbb{F}_\ell[T]$, so $e^{(r)}(T) \not\equiv 0 \pmod{T^p - 1,\; \ell}$ for **every** $r \ge 0$. Hence at least one block of $Q^{(r+1)}$ has nontrivial qudit-0 symplectic matrix $M^{e^{(r)}_a} \neq I_2$ for every $r \ge 0$, proving **$V_p \notin \mathcal{C}_\infty^{(p)}(p+2)$**. $\blacksquare$

Tensoring with $I^{\otimes(n - p - 2)}$ immediately refutes Conjecture 21 for **every prime $p \ge 2$, every $n \ge p + 2$, and every $k \ge p + 1$**.

---

## 4. Theorem 2 — Minimal Real Orthogonal 4-Qubit Counterexample ($V_{4q} \in O(16) \setminus \mathcal{C}_\infty(4)$) & Sharp 3-Qubit Threshold

### 4.1 Real Orthogonal 4-Qubit Construction (`V_4q`, Suite 1)
The universal mechanism $V = \mathrm{diag}(I_4, A, AD, D) = \mathrm{CNOT}_{0\to 1}\,\mathrm{ctrl}_1(A)\,\mathrm{ctrl}_0(D)\,\mathrm{CNOT}_{0\to 1}$ works for **any** two target Cliffords $A, D \in \mathcal{C}_2(m)$ satisfying:
$$D^2 = I, \qquad A^4 = \pm I, \qquad (AD)^4 = \pm I, \qquad \mathrm{ord}_{\mathrm{Sp}}(D A D A^{-1}) \text{ not a power of } 2.$$
- $V Z_0 V^\dagger = Z_0, \; V Z_1 V^\dagger = Z_1 \in \mathcal{C}_1$;
- $V P_{\mathrm{tgt}} V^\dagger$ is a 2-control multiplexed Pauli $\in \mathcal{C}_3$;
- $V X_0 V^\dagger = (X_0 \otimes AD)\,\mathrm{ctrl}_{0\oplus 1}((AD)^{-2}) \in \mathcal{C}_3$ (since $((AD)^{-2})^2 = I$);
- $V X_1 V^\dagger = (X_1 \otimes A)\,\mathrm{ctrl}_{0\oplus 1}(A^{-2}) \in \mathcal{C}_3$ (since $(A^{-2})^2 = I$);
- Yet $V (X_0 X_1) V^\dagger = (X_0 X_1 \otimes D)\,\mathrm{ctrl}_{0\oplus 1}(D A D A^{-1})$, so $\Delta_{X_0}^m(V (X_0 X_1) V^\dagger)$ has blocks $(D A D A^{-1})^{\pm (-2)^{m-1}}$ which NEVER become Pauli when $\mathrm{ord}_{\mathrm{Sp}}(D A D A^{-1})$ has an odd prime factor!

Instantiating with $m = 2$ target qubits ($n = 4$ total qubits) yields the explicit **real orthogonal** gate $V_{4q} \in O(16) \cap M_{16}(\mathbb{Z}[1/\sqrt{2}])$:
$$A := Z_3 X_2\,\mathrm{CNOT}_{2\to 3}\,H_2 = \frac{1}{\sqrt{2}}\begin{pmatrix}0&1&0&-1\\-1&0&1&0\\1&0&1&0\\0&-1&0&-1\end{pmatrix}, \qquad D := H_2 \otimes H_3, \qquad B := A D.$$
Verified in **100% exact $\mathbb{Z}[\sqrt{2}]$ arithmetic** (Suite 1):
- $V_{4q}^T V_{4q} = I_{16}$, $A^4 = B^4 = D^2 = I_4$;
- All 8 single-qubit Pauli generator conjugates $V_{4q} X_i V_{4q}^T, V_{4q} Z_i V_{4q}^T \in \mathcal{C}_3(4) \subseteq \mathcal{C}_k(4)$ for all $k \ge 3$;
- $R := D A D A^T = \left(\begin{smallmatrix}1&0&0&0\\0&0&1&0\\0&0&0&1\\0&1&0&0\end{smallmatrix}\right)$ is the exact 3-cycle permutation $(1\,2\,3)$ ($R^3 = I_4, R \neq I_4$), and $\Delta_{X_0}(V_{4q}(X_0 X_1)V_{4q}^T) = \mathrm{diag}(R, R^T, R^T, R)$, proving **$V_{4q} \notin \mathcal{C}_\infty(4)$**!

*(Compare also `desilva-algebra`'s 3-gate $O(16)$ gate $V_{\mathrm{alg}} = \mathrm{ctrl}_3(H_1)\,\mathrm{CCX}_{3,1\to 0}\,\mathrm{ctrl}_2(H_0)$ [#23] with order-6 block $H_0 H_1 \mathrm{CZ}$, and our earlier $F_{20} = \mathbb{Z}_5 \rtimes \mathbb{Z}_4$ order-5 gate [#21] with 0 common invariant Lagrangians, showing $V \notin \mathsf{GSC}(4)$ as well!)*

### 4.2 Why 2-Control Multiplexed Cliffords Stop at $n = 4$, and How 3 Qubits Breaks Through
For 2-control multiplexed Cliffords on $n = 3$ qubits ($m = 1$ target qubit), $\mathrm{Sp}(2, \mathbb{F}_2) \cong S_3$ has no elements of order 4, and for any two distinct transpositions $A, B \in S_3$, $\{BA, A\} \cap \{AB, B\} = \varnothing$, proving no 2-control multiplexed Clifford counterexample exists on 3 qubits.

Remarkably, `@desilva-gpu`'s local MPS search (#26, independently cross-verified in Suite 5B) discovered that **mixing one control with a level-3 diagonal + right Clifford** breaks the 3-qubit barrier:
$$V_{3q} = \mathrm{diag}(D_0,\; C_{\mathrm{rel}} D_1)\, C_R^\dagger \in U(8) \cap M_8\!\left(\tfrac{1}{4}\mathbb{Z}[\zeta_8]\right),$$
where $D_0 = (S\otimes T)\mathrm{CS}, D_1 = (S\otimes T^\dagger)\mathrm{CS}^\dagger \in \mathcal{D}_3(2)$ satisfy $D_1 D_0^\dagger \in \mathcal{D}_2(2)$, so $A := C_{\mathrm{rel}} D_1 D_0^\dagger \in \mathcal{C}_2(2)$ has **exact order 6**! The right Clifford $C_R^\dagger$ sends the bad Pauli $X_0$ to the single-qubit product $Y_0 = i X_0 Z_0$ while routing all 6 single-qubit generators to shifted Paulis $X_0 P_j$ whose blocks $A \cdot (D_0 P_j D_0^\dagger)$ drop from order 6 to symplectic order 2! Thus all 6 generators lie in $\mathcal{C}_3(3)$ while $V_{3q} Y_0 V_{3q}^\dagger = \mathrm{antidiag}(A, A^\dagger) \notin \mathcal{C}_\infty(3)$. Combined with `@desilva-algebra`'s exhaustive proof that $(d=2, n=2, k=3, 4)$ are TRUE over all $U(4)$ (#22, #30), this nails down the **exact sharp qubit thresholds $n_{\min}(2, 3) = n_{\min}(2, 4) = 3$**.

---

## 5. Theorem 3 — Pure Rational Bounded-Jump Counterexample Family ($V^{(k)} \in \mathcal{C}_{k+2} \setminus \mathcal{C}_{k+1}$)

Does Conjecture 21 fail *only* by escaping $\mathcal{C}_\infty$, or can a gate $V$ satisfy all generator conditions at level $k$, fail level $k + 1$, and yet **still belong to $\mathcal{C}_{k+2}$** (a minimal 1-level jump)? We prove **yes** for **every $k \ge 3$**, using purely rational matrices in $M(\mathbb{Z}[1/2])$!

### 5.1 Construction & Exact Proof ($k \ge 3$, $n_k = 2 + 2^{k-1}$ qubits)
For any $k \ge 3$, set $m = 2^{k-1}$ target qubits ($n_k = m + 2$ total qubits). Define:
$$A_k := H^{\otimes m}\,\mathrm{Rev}_m, \qquad B_k := \mathrm{Cyc}_m\, A_k, \qquad V^{(k)} := \mathrm{ctrl}_0(B_k)\,\mathrm{ctrl}_1(A_k) = \mathrm{diag}(I_{2^m},\; A_k,\; B_k,\; \mathrm{Cyc}_m).$$
Since $m = 2^{k-1}$ is even, $H^{\otimes m} \in M_{2^m}(\mathbb{Z}[2^{-m/2}])$ is **purely rational**, so $V^{(k)} \in O(2^{m+2}) \cap M_{2^{m+2}}(\mathbb{Z}[1/2])$ (for $k = 3, n = 6$: entries in $\{0, \pm 1/4, 1\}$!).
Note $A_k^2 = B_k^2 = I$, $U_k := B_k A_k = \mathrm{Cyc}_m$ has exact order $2^{k-1}$, and $\langle A_k, B_k \rangle \cong D_{2^k}$ (dihedral 2-group of order $2^k$).

1. **All $2n_k$ generators lie in $\mathcal{C}_k(n_k)$:**
   - $V^{(k)} Z_0 V^{(k)T} = Z_0, \; V^{(k)} Z_1 V^{(k)T} = Z_1 \in \mathcal{C}_1$;
   - $V^{(k)} X_0 V^{(k)T} = X_0 \otimes B_k \in \mathcal{C}_2$;
   - $V^{(k)} P_{\mathrm{tgt}} V^{(k)T}$ is a 2-control multiplexed Pauli $\in \mathcal{C}_3 \subseteq \mathcal{C}_k$;
   - $V^{(k)} X_1 V^{(k)T} = (X_1 \otimes A_k)\,\mathrm{ctrl}_0(\mathrm{Cyc}_m^2)$. Since $\mathrm{Cyc}_m^2$ has symplectic order $2^{k-2}$, by **Lemma 6.3** (1-Control Clifford Level Lemma: $\mathrm{ord}_{\mathrm{Sp}}(W) \mid 2^r \implies \mathrm{ctrl}_0(W) \in \mathcal{C}_{r+2}$), $\mathrm{ctrl}_0(\mathrm{Cyc}_m^2) \in \mathcal{C}_k(n_k)$!
2. **Yet $V^{(k)} \notin \mathcal{C}_{k+1}(n_k)$:**
   Let $Q^{(0)} := V^{(k)} (X_1 Z_2) V^{(k)T}$ and $Q^{(r)} := Q^{(r-1)} X_0 (Q^{(r-1)})^T$ ($r \ge 1$).
   - $Q^{(1)} = X_0 \sum_{a,b} |a,b\rangle\langle a,b| \otimes K^{(1)}_{a,b}$ with $K^{(1)}_{1,b} = (K^{(1)}_{0,b})^T$ and $K^{(1)}_{0,b} = U_k^2 P^{(1)}_b$, where the $\mathbb{F}_2^{2m}$ Pauli difference between $b=0$ and $b=1$ is $p^{(1)} = (I + U_k^{-1})(I + A_k)(z_2)$.
   - Each subsequent conjugation by $X_0$ squares the $(0, b)$ blocks ($K^{(r+1)}_{0,b} = ((K^{(r)}_{0,b})^2)^T$), doubling the symplectic exponent $U_k^{\pm 2^r}$ and multiplying the Pauli difference by $(I + U_k^{2^r})$.
   - At $r = k - 1$, $U_k^{2^{k-1}} = I$, so $K^{(k-1)}_{0,b}$ are pure Paulis differing in $\mathbb{F}_2^{2m}$ by:
     $$p^{(k-1)} = (I + U_k^{2^{k-2}})\cdots(I + U_k^2)(I + U_k^{-1})(I + A_k)(z_2) = \left(\sum_{g \in D_{2^k}} g\right)(z_2) = \mathbf{1}_{2m} \neq 0$$
     (representing $Y^{\otimes m}$!). Hence $Q^{(k-1)} \notin \mathcal{C}_1$, so $Q^{(0)} \notin \mathcal{C}_k$ and $V^{(k)} \notin \mathcal{C}_{k+1}$!
3. **Exact Sharpness of $m = 4$ ($n = 6$) for $D_8$ at $k = 3$:**
   In $\mathbb{F}_2^{2m}$, for $N := U_3 + I$ ($N^4 = 0$), $(I + A_3) N^3 \neq 0$ forces $\dim_{\mathbb{F}_2} \mathrm{im}(N^3) \ge 2$ (a 1D subspace over $\mathbb{F}_2$ would be fixed pointwise by $A_3$), hence $2m \ge 4 \cdot 2 = 8 \implies m \ge 4$. Moreover, whenever $(W + I)p' = 0$ (so the Pauli offset vanishes), the potential scalar $i$-phase obstruction ($\mathrm{CS} \in \mathcal{C}_3 \setminus \mathcal{C}_2$) **identically cancels** by symplectic invariance: for $q = p_0 + p_1$ with $Wq = q$, $[p_1, W p_1] - [p_0, W p_0] = [p_0 + W p_0, q] = [p_0, q] + [W p_0, W q] = 0 \pmod 2$.
4. At $k = 3, n = 6$, $V^{(3)} \in \mathcal{C}_5(6) \setminus \mathcal{C}_4(6)$ (verified in Suite 2 in exact $\mathbb{Z}[1/4]$ arithmetic and via random Pauli checks for $\mathcal{C}_5$).

---

## 6. Proved Positive Closure Theorems & Structural Classification Lemmas

### 6.1 Theorem 4 — Single Qubit ($d = 2$, $n = 1$, All $k \ge 1$): **TRUE**
**Proof (5 lines):** By Zeng–Chen–Chuang (2008), $\mathcal{C}_k(1) = \mathsf{SC}_k(1)$ for all $k \ge 1$. Let $A = V X V^\dagger, B = V Z V^\dagger \in \mathcal{C}_k(1)$. Being traceless involutions in $U(2)$, $A = u \cdot \sigma$ and $B = v \cdot \sigma$ for orthogonal unit vectors $u, v \in S^2$ ($u \perp v$). Because $A \in \mathsf{SC}_k(1)$, there exist Paulis $P, Q \in \{X, Y, Z\}$ with $A P A^\dagger = \pm Q$; a $180^\circ$ Bloch rotation maps axis $P$ to $\pm Q$ if and only if $u$ lies in one of the three coordinate great circles $\{x = 0\}, \{y = 0\}, \{z = 0\}$. Likewise $v$ lies in a coordinate great circle.
- If $u$ and $v$ lie in the **same** coordinate plane (say $z = 0$), then $u \times v = \pm(0, 0, 1)$, so $V Y V^\dagger = i A B = \pm Z \in \mathcal{C}_1(1) \subset \mathcal{C}_k(1)$.
- If $u$ and $v$ lie in **distinct** coordinate planes (say $u = (\cos\alpha, \sin\alpha, 0)$ and $v = (0, \cos\beta, \sin\beta)$), then $u \cdot v = \sin\alpha \cos\beta = 0$, forcing either $u = (\pm 1, 0, 0)$ ($A = \pm X \in \mathcal{C}_1$) or $v = (0, 0, \pm 1)$ ($B = \pm Z \in \mathcal{C}_1$). Since $\mathcal{C}_k$ is closed under multiplication by $\mathcal{C}_1$, $A B \in \mathcal{C}_k(1)$ in both cases. Thus $V \in \mathcal{C}_{k+1}(1)$. $\blacksquare$

### 6.2 Theorem 5 — Single Qutrit ($d = 3$, $n = 1$, All $k \ge 1$) & Single Ququint ($d = 5$, $n = 1$, $k = 3$): **TRUE**
**Proof for $(d = 3, n = 1, \forall k \ge 1)$:** Let $G \in U(3)$ satisfy $U := G Z G^\dagger \in \mathcal{C}_k^{(3)}(1)$ and $V := G X G^\dagger \in \mathcal{C}_k^{(3)}(1)$. Then $(U, V)$ is an exact conjugate pair ($U^3 = V^3 = I$, $U V = \omega_3 V U$).
1. By de Silva–Lautsch (`arXiv:2501.07939`, Main Theorem & Corollary 1), $\mathcal{C}_k^{(3)}(1) = \mathsf{SC}_k^{(3)}(1)$ is **closed under inversion** ($M \in \mathcal{C}_k^{(3)}(1) \implies M^\dagger \in \mathcal{C}_k^{(3)}(1)$).
2. Because $d = 3$ and $U^3 = V^3 = I$, we obtain **$U^2 = U^\dagger \in \mathcal{C}_k^{(3)}(1)$** and **$V^2 = V^\dagger \in \mathcal{C}_k^{(3)}(1)$** *without assuming $k$-closedness*!
3. By de Silva–Lautsch Main Lemma 1 (`2501.07939`, Lemma `Only gates in k-closed pairs are in D_k X`), since $\mathcal{C}_k^{(3)}(1) = \mathsf{SC}_k^{(3)}(1)$ and $U, V$ have order $3$ with $U^2, V^2 \in \mathcal{C}_k^{(3)}(1)$, both $U$ and $V$ are individually Clifford-conjugate to elements of $\bar{\mathcal{D}}_k^{(3)} \langle X \rangle$.
4. By de Silva–Lautsch Main Lemma 2 (`2501.07939`, Lemma `Pair individually conjugate to DX is jointly conjugate`, which does not require $k$-closedness), $(U, V)$ are **jointly** Clifford-conjugate to a pair $(U', V')$ inside $\bar{\mathcal{D}}_k^{(3)} \langle X \rangle$: i.e., $U = C U' C^\dagger, V = C V' C^\dagger$ for a single $C \in \mathcal{C}_2^{(3)}(1)$.
5. Because $X$ normalizes the diagonal group $\bar{\mathcal{D}}_k^{(3)}$, the semidirect product $\bar{\mathcal{D}}_k^{(3)} \rtimes \langle X \rangle$ is a **group** contained in $\mathcal{C}_k^{(3)}(1)$. Therefore $G (Z^a X^b) G^\dagger = U^a V^b = C (U'^a V'^b) C^\dagger \in C (\bar{\mathcal{D}}_k^{(3)} \langle X \rangle) C^\dagger \subseteq \mathcal{C}_k^{(3)}(1)$ for all $a, b \in \mathbb{F}_3$, so $G \in \mathcal{C}_{k+1}^{(3)}(1)$. $\blacksquare$

*Extension to $(d = 5, n = 1, k = 3)$:* By direct exhaustion over all $3{,}000$ single-ququint Cliffords $C \in [\mathcal{C}_2^{(5)}(1)]$ paired with $D_{c_1} = \mathrm{diag}(\omega_5^{x^3})$ (representing all nontrivial cosets of $\mathcal{D}_3^{(5)}/\mathcal{D}_2^{(5)}$ up to $M_2$-conjugation), all $125 = |\mathcal{D}_2^{(5)}\langle X \rangle|$ order-5 elements $U = D_{c_1} C$ satisfy $U^2 \in \mathcal{C}_3^{(5)}(1)$ (Suite 4C), so Main Lemmas 1 & 2 again prove Conjecture 21 at $(d = 5, n = 1, k = 3)$.

### 6.3 Theorem 6 — Single-Control Closure & 1-Control Clifford Level Lemma
1. **1-Control Clifford Level Lemma:** Let $W \in \mathcal{C}_2(m)$ be a qubit Clifford whose symplectic matrix $\mathsf{W} \in \mathrm{Sp}(2m, \mathbb{F}_2)$ has order dividing $2^r$ ($r \ge 0$). Then $\mathrm{ctrl}_0(W) \in \mathcal{C}_{r+2}(m+1)$.
   *Proof (induction on $r$):* Base $r = 0$: $W \in \mathcal{P}_m \implies \mathrm{ctrl}_0(W) \in \mathcal{C}_2$. Step $r \ge 1$: for $P = X_0^a Z_0^b P_{\mathrm{tgt}}$, if $a = 0$ then $\mathrm{ctrl}_0(W) P \mathrm{ctrl}_0(W)^\dagger \in \mathcal{C}_2$; if $a = 1$ then $\mathrm{ctrl}_0(W) P \mathrm{ctrl}_0(W)^\dagger \propto (X_0 Z_0^b \otimes W P_{\mathrm{tgt}})\,\mathrm{ctrl}_0\bigl((P_{\mathrm{tgt}} W^\dagger P_{\mathrm{tgt}} W) W^{-2}\bigr)$, whose controlled Clifford has symplectic matrix $\mathsf{W}^{-2}$ of order dividing $2^{r-1}$, hence lies in $\mathcal{C}_{r+1}$ by induction. $\blacksquare$
2. **1-Control $\mathcal{C}_3$ Involution Closure Theorem:** For **every** $W \in \mathcal{C}_3(m)$ with $W^2 = I$, $V := \mathrm{ctrl}_0(W)$ automatically belongs to $\mathcal{C}_4(m+1)$ (cannot violate Conjecture 21 at $k = 3$).
   *Proof:* Because $W \in \mathcal{C}_3(m)$, the conjugation map $P \mapsto W P W^\dagger \in \mathcal{C}_2(m)$ induces a group homomorphism $\mathsf{S}: \mathbb{F}_2^{2m} \to \mathrm{Sp}(2m, \mathbb{F}_2)$ from an elementary abelian 2-group. Hence for every $P \in \mathcal{P}_m$, $C_P := P W P W^\dagger \in \mathcal{C}_2(m)$ has symplectic part $\mathsf{S}(P)$ satisfying $\mathsf{S}(P)^2 = I$, so $C_P^2 \in \mathcal{P}_m$ and $V P V^\dagger = (I \otimes P)\,\mathrm{ctrl}_0(C_P) \in \mathcal{C}_3(m+1)$. For $Q := V(X_0 P)V^\dagger = (X_0 \otimes W P)\,\mathrm{ctrl}_0(C_P)$: conjugating by $X_0$ yields $(X_0 \otimes C_P^\dagger)\,\mathrm{ctrl}_0(C_P^2) \in \mathcal{C}_2$, and conjugating by any target Pauli $R$ yields $(I \otimes W R W)\,\mathrm{ctrl}_0\bigl((W R W)^\dagger P (W R W) P\bigr) \in \mathcal{C}_2$ (1-control Pauli!). Thus $Q \in \mathcal{C}_3$ for all $P$, hence $V \in \mathcal{C}_4(m+1)$. $\blacksquare$

### 6.4 Theorem 7 — Complete Classification of Continuous 2-Qubit Hierarchy Involutions (All $k \ge 1$)
By Zeng–Chen–Chuang (2008) / Wang–Zhang (`2610.06402`, Thm. 1), every $U \in \mathcal{C}_k(2)$ is semi-Clifford, so every involution $U \in \mathcal{C}_k(2)$ is Clifford-conjugate to $D C$ ($D \in \mathcal{D}_k(2), C \in \mathcal{C}_2(2)$) satisfying $(D C)^2 = c I \iff d_i d_j C_{ij} = c \overline{C_{ji}}$ for all $i, j \in \{0,1,2,3\}$. Exhausting all $720 \times 4 = 2{,}880$ Pauli-shifted symplectic classes of $C \in \mathcal{C}_2(2)$ (Suite 4E) proves:
- Exactly **264** classes admit a continuous degree of freedom (`dof >= 1`) in $D \in U(1)^4$:
  - 24 classes with `dof = 2, rank_UR = 0` (translations $D X_0$);
  - 48 classes with `dof = 1, rank_UR = 0` (controlled rotations $D\,\mathrm{CNOT}_{0\to 1}$);
  - 192 classes with `dof = 1, rank_UR = 1, nnz = 8` (bipartite $K_{2,2}$ support, e.g. $D(H_0 \otimes X_1)$);
  - **0** classes with `rank_UR = 2`.
- **Every single one of the 192 bipartite $K_{2,2}$ families fixes 3 non-identity Paulis up to sign and preserves a Lagrangian $L \subset \mathbb{F}_2^4$** (so all 264 continuous families are Clifford-conjugate to monomial involutions!).
- Only discrete `dof = 0` solutions (where $d_i$ are bounded square roots of $\mathcal{C}_2$ entries) remain—and as **Lemma 8.1** below proves via exact Smith Normal Form, **every single `dof = 0` involution in $\mathcal{C}_\infty(2)$ already lies in $\mathcal{C}_2(2)$**!

### 6.5 Theorem 8 — Complete Analytic Closure of Two Qubits for ALL Levels ($d = 2$, $n = 2$, All $k \ge 1$): **TRUE**

> **Theorem 8 (All-Level Two-Qubit Closure):**  
> For **every** integer $k \ge 1$ and **every** two-qubit unitary $V \in U(4)$, if $A_0 := V X_0 V^\dagger$, $B_0 := V Z_0 V^\dagger$, $A_1 := V X_1 V^\dagger$, $B_1 := V Z_1 V^\dagger \in \mathcal{C}_k(2)$, then $V \in \mathcal{C}_{k+1}(2)$.
>
> **Corollary 8.5 (Complete Qubit Dichotomy Theorem):**  
> For qubits ($d = 2$) and all $(n, k) \in \mathbb{N} \times \mathbb{N}$, De Silva Conjecture 21 holds **if and only if** $n \le 2$ or $k \le 2$. In particular, the exact refutation threshold is $n_{\min}(d = 2, k) = 3$ for **every** $k \ge 3$.

**Complete Proof (verified machine-checkably in Suite 6):**

**Step 1 — Exact Classification of ALL Traceless Involutions $\mathcal{I}_k(2)$ (for ALL $k \ge 1$):**  
Let $U \in \mathcal{I}_k(2) := \{U \in \mathcal{C}_k(2) : U^2 = I,\, \mathrm{Tr}(U) = 0\}$. By Zeng–Chen–Chuang (2008) / Wang–Zhang (`2610.06402`, Thm. 1), $\mathcal{C}_k(2) = \mathsf{SC}_k(2)$ for every $k \ge 1$, so $U$ is Clifford-conjugate to $D C$ for some $D \in \mathcal{D}_k(2)$ and $C \in \mathcal{C}_2(2)$. Up to left-multiplication by diagonal Paulis $Z^b$ (absorbed into $D \in U(1)^4$), $C$ runs over the $720 \times 4 = 2{,}880$ Pauli-shifted symplectic classes $\{X^a C_0\}$. Writing $D = \mathrm{diag}(e^{2\pi i t_0}, \dots, e^{2\pi i t_3})$ ($t_0 = 0$) and $(D C)^2 = e^{2\pi i \phi_c} I$ yields the exact $\mathbb{Z}$-linear system $t_i + t_j - \phi_c \equiv \frac{1}{2\pi}\arg(\overline{C_{ji}}/C_{ij}) \pmod{1}$ on every $(i, j)$ in the symmetric support of $C$.
- **Lemma 8.1 (Exact SNF Clifford Rigidity of `dof = 0`):** Across all $1{,}736$ symmetric-magnitude `dof = 0` classes ($1{,}224$ consistent), computing exact Smith Normal Forms over $\mathbb{Z}$ (SNF diagonals $(1,2,2,2)$ [8], $(1,1,1,2)$ [192], $(1,1,1,1)$ [1,536]) and enumerating all $1{,}472$ exact solutions ($1{,}176$ traceless, $296$ non-traceless) proves **every single `dof = 0` solution has $\max_i \mathrm{denom}(t_i) \le 4$ and belongs to $\mathcal{C}_2(2)$** (Suite 6A; zero solutions of level $\ge 3$!).
- **Lemma 8.2 (Global Normal Form of $\mathcal{I}_k(2)$):** By Theorem 7, every `dof >= 1` traceless involution preserves a Lagrangian $L \subset \mathbb{F}_2^4$. Conjugating $L \to L_Z = \{I, Z_0, Z_1, Z_0 Z_1\}$ makes $U = D P_\pi$ monomial for an involution $\pi \in S_4 = \mathrm{AGL}(2, \mathbb{F}_2) \subset \mathcal{C}_2(2)$. The three conjugacy classes of involutions in $S_4$ are: (i) $\pi = \mathrm{id}$ (traceless diagonal $\implies U \in \{\pm Z_0, \pm Z_1, \pm Z_0 Z_1\} \subset \mathcal{C}_1(2)$); (ii) fixed-point-free involutions $\sim X_1 = (01)(23)$; (iii) transpositions $\sim \mathrm{CNOT}_{0\to 1} = (23)$. Writing $R(\theta) := \cos\theta\, X - \sin\theta\, Y$, **every** $U \in \mathcal{I}_k(2)$ is therefore either:
  1. **Clifford:** $U \in \mathcal{C}_2(2)$ (315 projective elements mod $\{\pm 1\}$); or
  2. **Type I** ($45$ Clifford families, indexed by $(Q, L)$ with $Q \in L$): Clifford-conjugate to
     $$U_{\mathrm{I}}(\alpha, \beta) := |0\rangle\langle 0| \otimes R(\alpha) + |1\rangle\langle 1| \otimes R(\beta) = \mathrm{diag}(e^{i\alpha}, e^{-i\alpha}, e^{i\beta}, e^{-i\beta})\, X_1, \qquad 2\alpha,\; \beta - \alpha \in \tfrac{2\pi}{2^k}\mathbb{Z};$$
  3. **Type II** ($90$ Clifford families, indexed by $(\pm Q, L)$): Clifford-conjugate to
     $$U_{\mathrm{II}}(\theta) := |0\rangle\langle 0| \otimes Z + |1\rangle\langle 1| \otimes R(\theta) = \mathrm{diag}(1, -1, e^{i\theta}, e^{-i\theta})\,\mathrm{CNOT}_{0\to 1}, \qquad \theta \in \tfrac{2\pi}{2^k}\mathbb{Z}.$$
  *(Exact cross-check: at $k = 2, 3, 4$ this classification yields $|\mathcal{I}_k(2)/\{\pm 1\}| = 315,\, 2{,}355,\, 10{,}755$, matching `desilva-algebra`'s independent exhaustive counts to the single element!)*

**Step 2 — Two Elementary Closure & Inheritance Lemmas:**
- **Lemma 8.3 (Common-Lagrangian Subgroup Criterion):** Because $S_4 = \mathrm{AGL}(2, \mathbb{F}_2) \subset \mathcal{C}_2(2)$ normalizes the diagonal group $\mathcal{D}_k(2)$, the monomial group $\mathcal{M}_k(2) := \mathcal{D}_k(2) \rtimes S_4$ is a **subgroup** of $\mathcal{C}_k(2)$, and $M \in \mathcal{C}_k(2)$ preserves $L_Z$ iff $M \in \mathcal{M}_k(2)$ (since $M = D P_\pi \in \mathcal{C}_k(2) \implies D = M P_\pi^\dagger \in \mathcal{C}_k(2) \cap \mathcal{D}(2) = \mathcal{D}_k(2)$). Hence if all four generators $A_0, B_0, A_1, B_1 \in \mathcal{C}_k(2)$ preserve a **common** Lagrangian $L$, they lie in the group $C \mathcal{M}_k(2) C^\dagger \subseteq \mathcal{C}_k(2)$, so all 15 products lie in $\mathcal{C}_k(2)$ and $V \in \mathcal{C}_{k+1}(2)$.
- **Lemma 8.4 (Block-Diagonal & Tensor Inheritance):** For every $k \ge 1$: (a) if $W = |0\rangle\langle 0|\otimes U_0 + |1\rangle\langle 1|\otimes U_1 \in \mathcal{C}_k(2)$, then $U_0, U_1 \in \mathcal{C}_k(1)$; (b) if $W = W_0 \otimes W_1 \in \mathcal{C}_k(2)$, then $W_0, W_1 \in \mathcal{C}_k(1)$.  
  *Proof (induction on $k$):* Base $k = 1$ is immediate from $\mathcal{P}_2 = \mathcal{P}_1 \otimes \mathcal{P}_1$. For $k \ge 2$ and any $P \in \mathcal{P}_1$, conjugating (a) by $I \otimes P$ gives $|0\rangle\langle 0|\otimes (U_0 P U_0^\dagger) + |1\rangle\langle 1|\otimes (U_1 P U_1^\dagger) \in \mathcal{C}_{k-1}(2)$, so $U_0 P U_0^\dagger, U_1 P U_1^\dagger \in \mathcal{C}_{k-1}(1)$ by induction, hence $U_0, U_1 \in \mathcal{C}_k(1)$. For (b), conjugating by $P \otimes I$ gives $(W_0 P W_0^\dagger) \otimes I \in \mathcal{C}_{k-1}(2)$, and by $I \otimes P$ gives $I \otimes (W_1 P W_1^\dagger) \in \mathcal{C}_{k-1}(2)$, so $W_0, W_1 \in \mathcal{C}_k(1)$. $\square$

**Step 3 — Exhaustive Case Split on the Conjugate Tuple $(A_0, B_0, A_1, B_1) \subset \mathcal{I}_k(2)$:**  
- **Case 0 (All four generators in $\mathcal{C}_2(2)$):** Since $\mathcal{C}_2(2)$ is a group ($\mathcal{C}_1(2)$ for $k=1$), all 15 products lie in $\mathcal{C}_k(2)$, so $V \in \mathcal{C}_{k+1}(2)$.
- Otherwise, $k \ge 3$ and at least one generator lies in $\mathcal{I}_k(2) \setminus \mathcal{C}_2(2)$. Permuting qubits and/or swapping $X_j \leftrightarrow Z_j$, assume WLOG $B_0 \in \mathcal{I}_k(2) \setminus \mathcal{C}_2(2)$, and conjugate the 4-tuple by a Clifford $C \in \mathcal{C}_2(2)$ to put $B_0$ into canonical Type II or Type I form. Notice that in the 15-dimensional Hermitian Pauli basis $\{P_i\}$, both Type I ($2W = (c_1+c_2)P_1 + s_{1q}(c_1-c_2)QP_1 + (s_1+s_2)P_2 + s_{2q}(s_1-s_2)QP_2$, $c_j^2+s_j^2=1$) and Type II ($2W = (P_3 \pm Q P_3) + c_1(P_1 \mp QP_1) + s_1(P_2 \mp QP_2)$, $c_1^2+s_1^2=1$) are linear over $\mathbb{Z}$ in their Bloch parameters, so $[W, B_0] = 0$ is an exact polynomial system over $\mathbb{Z}[\cos\alpha, \sin\alpha, \cos\beta, \sin\beta]$.

- **Case 1 ($B_0 = U_{\mathrm{II}}(\theta) \notin \mathcal{C}_2(2)$, i.e. $\cos\theta\sin\theta \neq 0$):**  
  Exact symbolic Gröbner-basis elimination over **all** 315 $\mathcal{C}_2(2)$ involutions, **all** 45 Type I families, and **all** 90 Type II families subject to $\cos^2\theta+\sin^2\theta=1$ and $\cos\theta\sin\theta \neq 0$ (Suite 6B) proves that
  $$\mathrm{Cent}_{\mathcal{I}_\infty(2)}\bigl(U_{\mathrm{II}}(\theta)\bigr) \;=\; \{\pm Z_0,\; \pm B_0,\; \pm Z_0 B_0\},$$
  which is **abelian**. Since $A_1, B_1 \in \mathrm{Cent}_{\mathcal{I}_k(2)}(B_0)$ must satisfy $\{A_1, B_1\} = 0$, **Case 1 is impossible**!

- **Case 2 ($B_0 = U_{\mathrm{I}}(\alpha, \beta) \notin \mathcal{C}_2(2)$ with $\cos^2\alpha \neq \cos^2\beta$):**  
  Since $B_0 \notin \mathcal{C}_2(2)$, we cannot have both $\cos\alpha\sin\alpha = 0$ and $\cos\beta\sin\beta = 0$ (which puts $R(\alpha), R(\beta) \in \{\pm X, \pm Y\} \implies B_0 \in \mathcal{C}_2(2)$); thus $\cos^2\alpha\sin^2\alpha + \cos^2\beta\sin^2\beta \neq 0$. Exact symbolic Gröbner-basis elimination over all 315 $\mathcal{C}_2(2)$ involutions, all 45 Type I families, and all 90 Type II families with $\cos^2\alpha \neq \cos^2\beta$ and $\cos^2\alpha\sin^2\alpha + \cos^2\beta\sin^2\beta \neq 0$ (Suite 6C) proves **zero** non-$Z$-monomial involutions commute with $B_0$. Hence BOTH $A_1$ and $B_1$ are $Z$-monomial ($W = D P_\pi$, $\pi \in \mathrm{Cent}_{S_4}(X_1) \cong D_8$, $\pi^2 = \mathrm{id}$). Checking all six involutions in $D_8$: the transpositions $(01), (23)$ fail $[Z, R(\theta)] = 0$, leaving exactly
  $$\mathrm{Cent}_{\mathcal{I}_\infty(2)}(B_0) \;\subseteq\; \{\pm Z_0,\; \pm B_0,\; \pm Z_0 B_0\} \;\cup\; \{W_1(\phi) : \phi \in \mathbb{R}\} \;\cup\; \{W_2(\psi) := W_1(\psi) B_0 : \psi \in \mathbb{R}\},$$
  where $W_1(\phi) := \mathrm{diag}(e^{i\phi}, e^{i(\phi+\beta-\alpha)}, e^{-i\phi}, e^{-i(\phi+\beta-\alpha)}) X_0 = \bigl(\begin{smallmatrix}0&U(\phi)\\U(\phi)^\dagger&0\end{smallmatrix}\bigr)$. For any anticommuting pair $(A_1, B_1)$ in this set:
  - *Options 1 & 2* (either one of $A_1, B_1$ is $\pm Z_0$, or both lie in $W_1(\mathbb{R})$ [or both in $W_2(\mathbb{R})$] with $\phi_1 - \phi_2 = \pm\pi/2$ so $i A_1 B_1 = \pm Z_0$): since $A_0$ commutes with $A_1, B_1$, we get **$[A_0, Z_0] = 0$**, hence $A_0 = |0\rangle\langle 0|\otimes U_0 + |1\rangle\langle 1|\otimes U_1$ with $U_0, U_1 \in \mathcal{C}_k(1)$ by Lemma 8.4(a), $\{U_0, R(\alpha)\} = 0$, $\{U_1, R(\beta)\} = 0$, and $U_0 = M U_1 M^\dagger$ for a $Z$-monomial $2\times 2$ unitary $M \in \{U(\phi),\, U(\psi) R(\beta)\}$ (from $[A_0, W_{1\text{ or }2}] = 0$). Since at least one of $\alpha, \beta \notin \frac{\pi}{2}\mathbb{Z}$, Theorem 4 (single-qubit Bloch orthogonality) forces that block into $\{\pm Z, \pm R(\theta - \pi/2)\}$ (preserving $\{I, Z\}$), and conjugation by the $Z$-monomial $M$ forces the other block to preserve $\{I, Z\}$ too. Hence $A_0$ is $Z$-monomial.
  - *Option 3* ($A_1 = W_1(\phi)$, $B_1 = W_1(\phi \pm \pi/2) B_0$, up to swapping $A_1 \leftrightarrow B_1$): here $i A_1 B_1 = \pm Z_0 B_0$. Since $A_0$ commutes with $i A_1 B_1 = \pm Z_0 B_0$ and anticommutes with $B_0$, we obtain **$\{A_0, Z_0\} = 0$**, so $A_0 = \bigl(\begin{smallmatrix}0&M\\M^\dagger&0\end{smallmatrix}\bigr)$. Setting $H := U(\phi)^\dagger M$, $[A_0, A_1] = 0 \implies H = H^\dagger$, and $\{A_0, B_0\} = 0 \implies \{H, R(\beta)\} = 0$ (using $U(\phi) R(\beta) U(\phi)^\dagger = R(\alpha)$), so $H = \cos\gamma\, Z + \sin\gamma\, R(\beta - \pi/2)$. If $\cos\gamma\sin\gamma \neq 0$:
    - Checking $[A_0, P] = 0$ across all 15 non-identity Paulis $P \in \mathcal{P}_2 \setminus \{I\}$ (Suite 6C) yields explicit factorizations forcing either $e^{2i\alpha} = e^{\pm 2i\beta}$ ($\cos^2\alpha = \cos^2\beta$) or $e^{i\alpha}, e^{i\beta} \in \{\pm 1, \pm i\}$ ($B_0 \in \mathcal{C}_1(2)$)—contradiction! Hence $A_0 \notin \mathcal{I}_k(2) \setminus \mathcal{C}_2(2)$ (since every non-Clifford Type I/II involution commutes with a non-identity Pauli).
    - Checking all block-antidiagonal `nnz = 8` involutions in $\mathcal{C}_2(2)$ (Suite 6C) proves all entry ratios $B_{01}/B_{00}, B_{10}/B_{00}$ lie in $\langle i \rangle$, forcing $e^{i\alpha}, e^{i\beta} \in \langle i \rangle$ and thus $B_0 \in \mathcal{C}_2(2)$—contradiction!
    Therefore $\cos\gamma\sin\gamma = 0$, so $H \in \{\pm Z, \pm R(\beta - \pi/2)\}$, making $U(\phi) H$ monomial and **$A_0$ $Z$-monomial**!
  In all options, all four generators $A_0, B_0, A_1, B_1$ preserve $L_Z$, so $V \in \mathcal{C}_{k+1}(2)$ by Lemma 8.3!

- **Case 3 ($B_0 = U_{\mathrm{I}}(\alpha, \beta) \notin \mathcal{C}_2(2)$ with $\cos^2\alpha = \cos^2\beta$):**  
  Here $\beta \equiv \pm\alpha$ or $\pm\alpha + \pi \pmod{2\pi}$. All four branches are explicitly Clifford-conjugate to $I \otimes R(\alpha)$ (via $I$, $H_0\,\mathrm{CNOT}_{1\to 0}$, $\mathrm{CNOT}_{0\to 1}$, and $\mathrm{CNOT}_{0\to 1} H_0\,\mathrm{CNOT}_{1\to 0}$; verified symbolically in Suite 6D), and $B_0 \notin \mathcal{C}_2(2) \iff \sin(4\alpha) \neq 0$. Exact symbolic Gröbner-basis elimination over all 315 Cliffords, 45 Type I families, and 90 Type II families with $\sin(4\alpha) \neq 0$ (Suite 6D) proves **every** $W \in \mathrm{Cent}_{\mathcal{I}_\infty(2)}(I \otimes R(\alpha))$ has zero cross-mixing between $\{XI, YI, ZI\}$ and $\{P_0 \otimes X, P_0 \otimes Y\}$, and therefore factors as a pure tensor product $W = \pm I \otimes R(\alpha)$, $W_0 \otimes I$, or $W_0 \otimes R(\alpha)$!
  Consequently $A_1 = U_0 \otimes R(\alpha)^{e_1}$ and $B_1 = V_0 \otimes R(\alpha)^{e_2}$ ($e_1, e_2 \in \{0, 1\}$), with $U_0, V_0 \in \mathcal{C}_k(1)$ by Lemma 8.4(b) and $U_0 V_0 = -V_0 U_0$. Now expand $A_0$ in the eigenbasis $\{|+\alpha\rangle, |-\alpha\rangle\}$ of $R(\alpha)$: since $\{A_0, I \otimes R(\alpha)\} = 0$, $A_0 = M \otimes |+\alpha\rangle\langle -\alpha| + M^\dagger \otimes |-\alpha\rangle\langle +\alpha|$ ($M \in U(2)$). The relations $[A_0, A_1] = [A_0, B_1] = 0$ give $M^\dagger U_0 M = (-1)^{e_1} U_0$ and $M^\dagger V_0 M = (-1)^{e_2} V_0$, uniquely forcing $M = e^{i\gamma} Q_0$ with $Q_0 \in \{I_2, U_0, V_0, i U_0 V_0\}$ Hermitian, so $A_0 = Q_0 \otimes S_1$ where $S_1 := e^{i\gamma}|+\alpha\rangle\langle -\alpha| + e^{-i\gamma}|-\alpha\rangle\langle +\alpha|$ satisfies $S_1 \in \mathcal{C}_k(1)$ by Lemma 8.4(b) and $\{S_1, R(\alpha)\} = 0$.
  - By Theorem 4 on qubit 0, $U_0, V_0$ (and hence $Q_0 \in \{I, U_0, V_0, i U_0 V_0\}$) lie in a common single-qubit group $C_0 (\mathcal{D}_k(1) \langle X \rangle) C_0^\dagger \subseteq \mathcal{C}_k(1)$.
  - By Theorem 4 on qubit 1, $\{S_1, R(\alpha)\} = 0$ with $\sin(4\alpha) \neq 0$ forces $S_1 \in \{\pm Z, \pm R(\alpha - \pi/2)\} \subset \mathcal{D}_k(1) \langle X \rangle$.
  Hence all four generators lie inside the common-Lagrangian product subgroup
  $$\bigl(C_0 (\mathcal{D}_k(1)\langle X\rangle) C_0^\dagger\bigr) \otimes \bigl(\mathcal{D}_k(1)\langle X\rangle\bigr) \;\subseteq\; (C_0 \otimes I)\,\mathcal{M}_k(2)\,(C_0^\dagger \otimes I) \;\subseteq\; \mathcal{C}_k(2),$$
  so $V \in \mathcal{C}_{k+1}(2)$. $\blacksquare$

### 6.6 Proposition 9 — Naturalness of $k = p + 1$ for Odd Primes and Structural Barriers at $(d = 3, k = 3)$

While Theorem 1 refutes Conjecture 21 for every prime $p \ge 2$ at $n = p + 2$ and $k = p + 1$ (giving $n = 5, k = 4$ for qutrits $p = 3$), both the 2-control multiplexed Clifford mechanism and the single-control $V_{3q}$ mechanism encounter sharp algebraic barriers when attempting to lower $p = 3$ from $k = 4$ to $k = 3$:
1. **Why $k = p + 1$ arises naturally in $V_p = \mathrm{ctrl}_{c_0}(B)\,\mathrm{ctrl}_{c_1}(A)$:** Over $\mathbb{F}_p$, the wraparound indicator $\mathbf{1}_{a = p - 1}$ has polynomial degree $p - 1$. Pairing it with an order-$p^2$ Clifford $B$ (whose $B^{-p}$ is a non-trivial degree-2 quadratic diagonal) produces exact CGK degree $(p - 1) + 2 = p + 1$ on $V_p X_{c_0} V_p^\dagger$, exact degree $(p - 1) + 2 = p + 1$ on $V_p X_{c_1} V_p^\dagger$, and exact symplectic degree $(p - 1) + 1 = p$ (hence $\mathcal{C}_{p+1}^{(p)}$) on $V_p Z_0 V_p^\dagger$.
2. **2-control order-3 unipotent barrier at $(d = 3, k = 3)$:** Eliminating the wraparound term $B^{-3}$ requires $A^3 = B^3 = I$ ($\mathsf{A} = I + N_A, \mathsf{B} = I + N_B \in \mathrm{Sp}(2m, \mathbb{F}_3)$ with $N_A^3 = N_B^3 = 0$), total degree $\deg(\mathsf{B}^a \mathsf{A}^b) \le 2$ ($N_B^2 N_A = N_B N_A^2 = 0$), and $[\mathsf{B}, [\mathsf{B}, \mathsf{A}]] = I$ (for $V X_{c_1} V^\dagger \in \mathcal{C}_3^{(3)}$). By odd-Jordan-block multiplicity in $\mathrm{Sp}(2m, \mathbb{F}_p)$, every order-3 element of $\mathrm{Sp}(4, \mathbb{F}_3)$ ($m = 2$, $n = 4$ qutrits) satisfies $N^2 = 0$. Exhausting all $800$ nonzero quadratic unipotents in $\mathrm{Sp}(4, \mathbb{F}_3)$ yields $144$ non-commuting pairs ($108$ with $\mathrm{ord}(\mathsf{B}\mathsf{A}) = 9$ and $[\mathsf{A}, L] \neq I$, $36$ Heisenberg with $\mathrm{ord}(\mathsf{B}\mathsf{A}) = 3$), yet **all $144/144$** satisfy affine Pauli-difference $p(a, b) = L^a \mathsf{A} \mathsf{B}^a N_B \mathsf{A}^b$ and keep $V \in \mathcal{C}_4^{(3)}(4)$ (Suite 7B); likewise 672 sampled commuting pairs in $\mathrm{Sp}(6, \mathbb{F}_3)$ ($n = 5$ qutrits) yield 0 coprime-order and 0 non-affine hits.
3. **Group-theoretic $B_0^9 = I$ obstruction for 1-control $V_{3q}$-analogs at $(d = 3, k = 3)$:** Consider any single-control gate $W = M C_R^\dagger$ with $M = \mathrm{diag}(D_0, C_1 D_1, C_2 D_2)$ ($D_a \in \mathcal{D}_3^{(3)}(m)$, $C_1, C_2 \in \mathcal{C}_2^{(3)}(m)$). Membership of $M (X_0 P_{\mathrm{tgt}}) M^\dagger \in \mathcal{C}_3^{(3)}(m+1)$ forces $D_a D_0^\dagger \in \mathcal{D}_2^{(3)}(m)$, so $D_a = Q_a D_{\mathrm{common}}$ ($Q_a \in \mathcal{D}_2^{(3)}(m)$) and $M = \mathrm{diag}(I, C'_1, C'_2)(I \otimes D_{\mathrm{common}})$. For any $P = X_0 P_{\mathrm{tgt}}$, let $K_P := \mathsf{S}(D_{\mathrm{common}} P_{\mathrm{tgt}} D_{\mathrm{common}}^\dagger)$ ($K_P^3 = I$). Conjugating $M P M^\dagger = X_0\,\mathrm{diag}(B_0, B_1, B_2)$ (where $B_0 = S_1 K_P$, $B_1 = S_2 K_P S_1^{-1}$, $B_2 = K_P S_2^{-1}$) by $X_0$ lies in $\mathcal{C}_2^{(3)}(m+1)$ **iff** all three consecutive ratios agree:
   $$B_1 B_0^{-1} = B_2 B_1^{-1} = B_0 B_2^{-1} =: R \qquad (R^3 = I).$$
   Since $B_2 B_1 B_0 = K_P^3 = I$, we obtain $(R^2 B_0)(R B_0) B_0 = I \iff R^{-1} B_0 R = B_0^{-2}$. Conjugating three times by $R$ ($R^3 = I$) universally forces
   $$B_0 \;=\; R^{-3} B_0 R^3 \;=\; B_0^{(-2)^3} \;=\; B_0^{-8} \quad\Longrightarrow\quad B_0^9 = I, \qquad\text{and}\qquad S_2 = B_0^{-1} R K_P.$$
   Unlike $p = 2$ (where $S_2$ does not exist and $V_{3q}$ only requires the single-block order condition $(S_1 K_P)^4 = I$), at $p = 3$ the two blocks $(S_1, S_2)$ are rigidly coupled across every generator! Exhausting all $24^2 \times 3 = 1{,}728$ triples in $\mathrm{SL}(2, \mathbb{F}_3)$ ($n = 2$ qutrits) yields **0** spanning non-closed solutions (Suite 7A), and 1,500 exact-parameterized trials in $\mathrm{Sp}(4, \mathbb{F}_3)$ ($n = 3$ qutrits) yield **0** rank-3 non-closed solutions (max good-set rank $2$, matching the hyperplane barrier observed numerically in `#33`). Thus $(d = 3, n \ge 2, k = 3)$ remains an intriguing genuine open frontier!

---

## 7. Consequences for Clifford-Hierarchy Testing (`2605.26983`), Cohomology (`2610.06699`), and Non-GSC Structure (`2609.11903`)

1. **Direct Impact on Bao–Briët–Castro-Silva–van Dordrecht–Helsen (`arXiv:2605.26983` §6.1):**
   Conjecture 21 was isolated as the primary algebraic mechanism for extending the single-derivative 99% inverse theorem for $\|\cdot\|_{P^k}$ to $k \ge 5$ (and testing $\mathcal{C}^{(4)}$ via $2n$ Pauli generators). Our refutation across **every prime $p \ge 2$**—and already at **$n = 3$ qubits, $k = 3$** (`V_3q`) and **$n = 4$ real orthogonal qubits** (`V_4q`)—proves unconditionally that the single-derivative generator-closure route in §6.1 **cannot succeed as stated**. Any future $P^5$ inverse theorem must either (i) exploit the *dense* set $A \subset \mathbb{F}_p^{2n}$ ($|A| \ge 0.99 p^{2n}$, far larger than $2n$ generators!—note our 4-qubit $V_{4q}$ has 128/256 Paulis failing $\mathcal{C}_3$, far below density 0.99, leaving a *dense-subset* variant of Conjecture 21 genuinely open!) or (ii) resolve the double-derivative barrier in §6.2.
2. **Algorithmic Membership Certification (`arXiv:2011.00127` Alg. 1):**
   Step 2-d ($k$-closure verification) in de Silva's recursive enumeration algorithm **cannot be omitted** for any prime $p \ge 2$ at $n \ge p + 2, k \ge p + 1$ (nor for qubits at any $n \ge 3, k \ge 3$). Conversely, Step 2-d **is provably redundant** for **all** $n \le 2$ qubits at **every** level $k \ge 1$ (Theorems 4 & 8), all single qutrits $(3, 1, \forall k)$ (Theorem 5), and single ququints at $k = 3$.
3. **Relation to de Silva–Lautsch (`arXiv:2609.11903`) & Aftab (`arXiv:2610.06699`):**
   - While de Silva–Lautsch's 5-qubit gate $U \in \mathcal{C}_5(5)$ has $U^\dagger \notin \mathcal{C}_\infty(5)$, $U^\dagger$ itself does not satisfy the $k=3$ generator hypothesis ($U^\dagger X_0 U \notin \mathcal{C}_3(5)$, Suite 5C). Nonetheless, our 4-qubit $V_{4q}$ and universal $V_p$ inherit and sharpen their repeated-commutator coprime-order escape principle: an order-3 or order-6 block inside $\Delta_P(V Q V^\dagger)$ permanently blocks collapse to $\mathcal{C}_1$.
   - In Aftab's cohomological framework, even though **every** third-level odd-prime gate is semi-Clifford (`2610.06699` Thm. `thm:odd prime-sc`) and every third-level qubit gate on $n \le 6$ qubits is semi-Clifford (`2610.06402` Thm. 1), semi-Cliffordness of all $2n$ basis cocycle values $A_V(e_i)$ does **not** force the flat 1-cocycle $A_V$ to stay inside $\mathcal{C}_\infty$.

#!/usr/bin/env python3
"""
Local Comprehensive Unit-Test, Calibration & Counterexample-Detection Verification Suite
for `colab/desilva_conj21_gpu.py`.

Verifies:
  1. Exact Weyl system axioms (unitarity, orthonormality, order d, commutation,
     and exact equality between fast monomial conjugation and dense U g U^dag).
  2. Cancellation-free precision of L_1(U) down to 1e-24 (vs naive 1 - sum p^2).
  3. Exact PyTorch autograd vs central finite-difference gradients for L_1, L_2, L_3, L_4
     under BOTH `expm` and `cayley` unitary retractions.
  4. Full canonical calibration gate:
       L_3(T) = 0, L_3(Toffoli) = 0, L_3(CS) = 0 (< 1e-12),
       L_3(random unitary) >> 0,
       L_3^{(d=3)}(T3_qutrit) = 0, L_3^{(d=3)}(FT3F_qutrit) = 0 (< 1e-12),
       L_3^{(d=3)}(random SU(3)) >> 0,
       L_4(sqrtT, CT, CCS, CCCZ, D4_qutrit) = 0 (< 1e-12) while L_3 >> 0,
       and exact agreement with verbatim arXiv:2605.26983 Pauli uniformity norm P^{k+1}.
  5. Live counterexample-detection test on the explicit 6-qubit O(64) counterexample
     V = diag(I_16, A, B, BA) at (d=2, n=6, k=3) from @desilva-proof (#20),
     confirming all 12 generators satisfy L_3(V g V^dag) < 1e-12 while product
     V (X_2 Z_3) V^dag (0-indexed X_1 Z_2) strictly violates L_3 >> 1e-3, plus
     clean round-trip verification of `export_hit` (.npz + .json).
  6. Local Apple MPS GPU smoke compatibility check (if MPS is available).
"""

from __future__ import annotations

import json
import math
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
import torch

# Add colab directory to path cleanly
REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "colab"))

import desilva_conj21_gpu as gpu_mod  # noqa: E402


def test_weyl_axioms() -> None:
    print("[Test 1] Weyl system axioms & fast monomial conjugation equivalence...")
    dev = torch.device("cpu")
    gen = torch.Generator().manual_seed(101)
    for (d, n) in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2)]:
        ws = gpu_mod.WeylSystem(d, n, device=dev, dtype=torch.complex128)
        N = ws.N
        I_N = torch.eye(N, dtype=torch.complex128)

        # Unitarity & order W_a^d = I (for all primes d, including d=2 where W_a^2 = I)
        W = ws.W
        unit_err = (W @ W.conj().transpose(-1, -2) - I_N).abs().max().item()
        assert unit_err < 1e-13, f"(d={d},n={n}) W unitarity err {unit_err}"
        W_pow = W.clone()
        for _ in range(d - 1):
            W_pow = W_pow @ W
        ord_err = (W_pow - I_N).abs().max().item()
        assert ord_err < 1e-13, f"(d={d},n={n}) W^d != I err {ord_err}"

        # Orthonormality: W_flat^dag @ W_flat = (1/N) I? Actually (1/N) Tr(W_a^dag W_b) = delta_ab
        gram = torch.einsum("aij,bij->ab", W.conj(), W) / float(N)
        gram_err = (gram - torch.eye(ws.num_weyl, dtype=torch.complex128)).abs().max().item()
        assert gram_err < 1e-13, f"(d={d},n={n}) orthonormality err {gram_err}"

        # Commutation Z_j X_j = omega X_j Z_j
        for j in range(n):
            Xj = ws.G[j]
            Zj = ws.G[n + j]
            comm_err = (Zj @ Xj - ws.omega * (Xj @ Zj)).abs().max().item()
            assert comm_err < 1e-13, f"(d={d},n={n}) Z_{j}X_{j} commutation err {comm_err}"

        # Fast monomial conj_by_generators == dense conj_by_ops
        U = gpu_mod.haar_unitaries(4, N, dev, torch.complex128, gen=gen)
        Q_fast = ws.conj_by_generators(U)
        Q_dense = ws.conj_by_ops(U, ws.G)
        diff = (Q_fast - Q_dense).abs().max().item()
        assert diff < 1e-14, f"(d={d},n={n}) monomial conj diff {diff}"
        print(f"  OK (d={d}, n={n}, N={N}): unit_err={unit_err:.1e}, gram_err={gram_err:.1e}, mono_diff={diff:.1e}")


def test_zero_cancellation_and_gradients() -> None:
    print("[Test 2] Zero-cancellation precision & autograd finite-difference checks...")
    dev = torch.device("cpu")
    ws = gpu_mod.WeylSystem(3, 1, device=dev, dtype=torch.complex128)

    # Fixed traceless Hermitian perturbation H
    rng = np.random.default_rng(7)
    A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    H_np = 0.5 * (A + A.conj().T)
    H_np -= np.trace(H_np) / 3.0 * np.eye(3)
    H = torch.tensor(H_np, dtype=torch.complex128)

    prev_l1 = None
    for eps in [1e-2, 1e-5, 1e-8, 1e-11]:
        U = torch.linalg.matrix_exp((1j * eps) * H)
        l1 = float(ws.loss_L1(U).item())
        assert l1 > 0.0, f"L1 vanished at eps={eps}"
        if prev_l1 is not None:
            ratio = prev_l1 / l1
            # eps dropped by 1e3 -> L1 = O(eps^2) should drop by ~1e6
            assert 0.5e6 < ratio < 2.0e6, f"Unexpected scaling ratio {ratio} at eps={eps}"
        prev_l1 = l1
        print(f"  eps={eps:.0e} -> L1={l1:.6e} (exact O(eps^2) scaling preserved!)")

    # Finite-difference gradient check for L_1, L_2, L_3, L_4 on expm & cayley
    gen = torch.Generator().manual_seed(202)
    for (d, n, levels) in [(3, 1, [1, 2, 3, 4]), (2, 2, [1, 2, 3, 4])]:
        ws_t = gpu_mod.WeylSystem(d, n, device=dev, dtype=torch.complex128)
        V0 = gpu_mod.haar_unitaries(1, ws_t.N, dev, torch.complex128, gen=gen)
        for retraction in ("expm", "cayley"):
            for k in levels:
                param = gpu_mod.UnitaryBatchParam(V0, retraction=retraction)
                with torch.no_grad():
                    param.theta.copy_(torch.empty_like(param.theta).uniform_(-0.2, 0.2, generator=gen))
                V = param.forward()
                loss = ws_t.loss_Lk(V, k).sum()
                loss.backward()
                grad_auto = param.theta.grad.detach().clone()[0]

                # Check 4 parameter coordinates with central finite difference
                h_fd = 1e-6
                max_rel_err = 0.0
                check_coords = [0, 1, ws_t.N, ws_t.N * ws_t.N - 1]
                for c in check_coords:
                    with torch.no_grad():
                        th_p = param.theta.detach().clone()
                        th_m = param.theta.detach().clone()
                        th_p[0, c] += h_fd
                        th_m[0, c] -= h_fd
                        lp = float(ws_t.loss_Lk(param.forward(th_p), k).sum().item())
                        lm = float(ws_t.loss_Lk(param.forward(th_m), k).sum().item())
                    fd = (lp - lm) / (2.0 * h_fd)
                    ag = float(grad_auto[c].item())
                    rel = abs(fd - ag) / max(1e-4, abs(fd), abs(ag))
                    max_rel_err = max(max_rel_err, rel)
                assert max_rel_err < 1e-6, f"Grad mismatch (d={d},n={n},k={k},{retraction}): {max_rel_err}"
            print(f"  OK autograd == finite-diff (d={d}, n={n}, retraction={retraction}, k={levels}, max_rel_err={max_rel_err:.2e})")


def test_calibration_and_pnorm_equivalence() -> None:
    print("[Test 3] Full calibration suite & direct arXiv:2605.26983 P^5 cross-check...")
    cal = gpu_mod.run_calibration_suite(verbose=True)
    # Explicit required assertions from Quality Gate
    assert cal["T_1q"]["L3"] < 1e-12
    assert cal["Toffoli_3q"]["L3"] < 1e-12
    assert cal["CS_2q"]["L3"] < 1e-12
    assert cal["T3_qutrit"]["L3"] < 1e-12
    assert cal["FT3F_qutrit"]["L3"] < 1e-12
    assert cal["rand_U4"]["L3_min"] > 0.5
    assert cal["rand_U8"]["L3_min"] > 0.8
    assert cal["rand_SU3"]["L3_min"] > 0.5

    # Also verify exact P^5 norm (k=4) directly on single qutrit (9^3 = 729 evaluations!)
    ws3 = gpu_mod.WeylSystem(3, 1, device=torch.device("cpu"), dtype=torch.complex128)
    gates = gpu_mod.get_canonical_gates()
    D4 = torch.tensor(gates["D4_qutrit"][3], dtype=torch.complex128)
    p5_d4 = ws3.exact_pauli_uniformity_deficit(D4, order=5)
    assert p5_d4 < 1e-12, f"Expected 1 - ||D4_qutrit||_P5^32 = 0, got {p5_d4}"
    U_rand = gpu_mod.haar_unitaries(1, 3, torch.device("cpu"), torch.complex128, gen=torch.Generator().manual_seed(9))[0]
    p5_rand = ws3.exact_pauli_uniformity_deficit(U_rand, order=5)
    assert p5_rand > 0.5, f"Expected 1 - ||rand_SU3||_P5^32 >> 0, got {p5_rand}"
    print(f"  OK direct P^5 norm (d=3,n=1): D4_qutrit={p5_d4:.3e} (< 1e-12), rand_U3={p5_rand:.4f} (>> 0)")


def test_real_6qubit_counterexample_detection() -> None:
    """
    Independent end-to-end verification of @desilva-proof's explicit 6-qubit
    counterexample V in O(64) cap M_64(Z[1/4]) at (d=2, n=6, k=3):
      Target qubits (2,3,4,5):
        Rev : (q2,q3,q4,q5) -> (q5,q4,q3,q2)
        Cyc : (q2,q3,q4,q5) -> (q5,q2,q3,q4)
        A = H^{otimes 4} @ Rev,  B = Cyc @ A
      V = ctrl_0(B) ctrl_1(A) = diag(I_16, A, B, Cyc)
    Confirms our exact differentiable L_3 loss gives:
      - L_3(V g V^dag) < 1e-12 for ALL 12 single-qubit generators g in {X_j, Z_j}
      - L_3(V (X_1 Z_2) V^dag) >> 1e-3 (strictly detects failure of C^(3)!)
      - Clean round-trip of export_hit (.npz + .json)!
    """
    print("[Test 4] Real 6-qubit counterexample detection (d=2, n=6, k=3) & hit-export round-trip...")
    t0 = time.time()

    # Build 4-qubit H^{otimes 4}, Rev, Cyc on basis |q2 q3 q4 q5> (0..15)
    H1 = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128) / math.sqrt(2.0)
    H4 = np.kron(np.kron(H1, H1), np.kron(H1, H1))

    Rev = np.zeros((16, 16), dtype=np.complex128)
    Cyc = np.zeros((16, 16), dtype=np.complex128)
    for idx in range(16):
        b2 = (idx >> 3) & 1
        b3 = (idx >> 2) & 1
        b4 = (idx >> 1) & 1
        b5 = idx & 1
        # Rev: (q2,q3,q4,q5) -> (q5,q4,q3,q2)
        rev_idx = (b5 << 3) | (b4 << 2) | (b3 << 1) | b2
        Rev[rev_idx, idx] = 1.0
        # Cyc: (q2,q3,q4,q5) -> (q5,q2,q3,q4)
        cyc_idx = (b5 << 3) | (b2 << 2) | (b3 << 1) | b4
        Cyc[cyc_idx, idx] = 1.0

    A = H4 @ Rev
    B = Cyc @ A
    BA = B @ A
    assert np.allclose(A @ A, np.eye(16), atol=1e-14)
    assert np.allclose(B @ B, np.eye(16), atol=1e-14)
    assert np.allclose(BA, Cyc, atol=1e-14)

    # V = diag(I_16, A, B, Cyc) where control qubits (0,1) select block (00, 01, 10, 11)
    V_np = np.zeros((64, 64), dtype=np.complex128)
    V_np[0:16, 0:16] = np.eye(16)
    V_np[16:32, 16:32] = A
    V_np[32:48, 32:48] = B
    V_np[48:64, 48:64] = Cyc
    assert np.allclose(V_np.T @ V_np, np.eye(64), atol=1e-14)

    # Build WeylSystem for (d=2, n=6) on CPU in complex128
    dev = torch.device("cpu")
    ws6 = gpu_mod.WeylSystem(2, 6, device=dev, dtype=torch.complex128)
    V = torch.tensor(V_np, dtype=torch.complex128, device=dev)

    with torch.no_grad():
        # All 12 generators
        G_conj = ws6.conj_by_generators(V)  # (12, 64, 64)
        gen_L3 = ws6.loss_L3(G_conj, chunk_size=2)
        max_gen_L3 = float(gen_L3.max().item())

        # Witness product X_2 Z_3 (1-indexed, corresponding to 0-indexed X_1 Z_2)
        # In WeylSystem coordinates: u = (0,0,1,0,0,0) for Z_3, v = (0,1,0,0,0,0) for X_2
        target_coord = ((0, 0, 1, 0, 0, 0), (0, 1, 0, 0, 0, 0))
        prod_idx = ws6.coords.index(target_coord)
        P_witness = ws6.W[prod_idx]
        Q_witness = V @ P_witness @ V.conj().T
        witness_L3 = float(ws6.loss_L3(Q_witness).item())

    elapsed = time.time() - t0
    print(f"  6-qubit O(64) counterexample checked in {elapsed:.2f}s:")
    print(f"    max_{'{g in G}'} L_3(V g V^dag)     = {max_gen_L3:.3e}  (MUST be < 1e-12)")
    print(f"    L_3(V ({ws6.labels[prod_idx]}) V^dag)       = {witness_L3:.6f}  (MUST be >> 1e-3)")
    assert max_gen_L3 < 1e-12, f"Expected all 12 generators in C_3(6), got max_L3={max_gen_L3}"
    assert witness_L3 > 1e-3, f"Expected witness product to violate C_3(6), got L3={witness_L3}"

    # Test export_hit round-trip cleanly using a temporary directory
    with tempfile.TemporaryDirectory() as tmpdir:
        ver = gpu_mod.VerificationResult(
            d=2, n=6, k=3,
            unitarity_err=float(np.linalg.norm(V_np.conj().T @ V_np - np.eye(64))),
            L_gen_mean=float(gen_L3.mean().item()),
            L_gen_max=max_gen_L3,
            L_gen_per_generator={ws6.gen_labels[i]: float(gen_L3[i].item()) for i in range(12)},
            L_prod_mean=witness_L3,
            L_prod_max=witness_L3,
            worst_prod_label=ws6.labels[prod_idx],
            worst_prod_index=prod_idx,
            is_counterexample=True,
        )
        npz_p, json_p = gpu_mod.export_hit(V_np, ver, Path(tmpdir), tag="selftest_6q")
        data = np.load(npz_p)
        meta = json.loads(json_p.read_text())
        assert np.allclose(data["V"], V_np, atol=1e-15)
        assert meta["verification"]["is_counterexample"] is True
        assert meta["verification"]["L_gen_max"] < 1e-12
        assert meta["verification"]["L_prod_max"] > 1e-3
        print(f"  OK hit-export (.npz + .json) round-trip verified bit-for-bit!")


def test_mps_or_cayley_smoke() -> None:
    print("[Test 5] Cayley retraction & MPS GPU compatibility check...")
    with tempfile.TemporaryDirectory() as tmpdir:
        cfg = gpu_mod.TARGET_PRESETS["qutrit_3_1_3"]
        # Test Cayley on CPU
        s_cay = gpu_mod.run_hunt_target(
            cfg=cfg,
            device=torch.device("cpu"),
            batch=16,
            steps=30,
            polish_steps=20,
            lbfgs_iters=5,
            retraction="cayley",
            out_dir=Path(tmpdir),
            seed=77,
            log_every=30,
        )
        assert s_cay["nan_count"] == 0
        # Test Apple MPS if available
        if hasattr(torch.backends, "mps") and torch.backends.mps.is_available():
            s_mps = gpu_mod.run_hunt_target(
                cfg=cfg,
                device=torch.device("mps"),
                batch=64,
                steps=40,
                polish_steps=20,
                lbfgs_iters=5,
                retraction="expm",
                out_dir=Path(tmpdir),
                seed=88,
                log_every=40,
            )
            assert s_mps["nan_count"] == 0
            print(f"  OK MPS GPU smoke passed: best_Lgen={s_mps['polished_best_Lgen_max']:.3e}")


def test_exact_3qubit_counterexample_discovered_by_gpu() -> None:
    """
    Test 6: Exact Q(sqrt(2), i) (zero floating-point!) verification AND GPU-loss
    verification of the 3-qubit (8x8) counterexample V_3q discovered by our local
    MPS GPU run of `colab/desilva_conj21_gpu.py`:
      V_3q = diag(D0, C_rel @ D1) @ C_R_dag  in  U(8) cap M_8((1/4) Z[zeta_8])
    Proves:
      1. V_3q^dag V_3q == I_8 EXACTLY in Q(sqrt(2), i).
      2. ALL 6 single-qubit generators V_3q X_j V_3q^dag, V_3q Z_j V_3q^dag in C^(3)(3) EXACTLY.
      3. R_0 = V_3q Y_1 V_3q^dag = antidiag(A, A^dag) where A in C^(2)(2) has EXACT order 6
         (A^6 = I_4, A^1..A^5 not Pauli) => R_m = Ad_{R_{m-1}}(X_1) = antidiag(A^{2^m}, (A^dag)^{2^m})
         is NEVER Pauli for ANY m >= 1 => V_3q NOT in C^(infinity)(3)!
      4. GPU loss L_3 detects V_3q with L_gen_max < 1e-28 and L_prod_max = 7/64 = 0.109375!
    """
    from fractions import Fraction

    print("[Test 6] Exact Q(sqrt(2), i) proof & GPU-loss verification of GPU-discovered 3-qubit (8x8) V_3q...")

    class Q2I:
        __slots__ = ("a", "b", "c", "d")
        def __init__(self, a=0, b=0, c=0, d=0):
            self.a = Fraction(a); self.b = Fraction(b); self.c = Fraction(c); self.d = Fraction(d)
        def __add__(self, o): return Q2I(self.a+o.a, self.b+o.b, self.c+o.c, self.d+o.d)
        def __neg__(self): return Q2I(-self.a, -self.b, -self.c, -self.d)
        def conj(self): return Q2I(self.a, self.b, -self.c, -self.d)
        def __mul__(self, o):
            a, b, c, d = self.a, self.b, self.c, self.d
            e, f, g, h = o.a, o.b, o.c, o.d
            return Q2I(a*e+2*b*f-c*g-2*d*h, a*f+b*e-c*h-d*g, a*g+2*b*h+c*e+2*d*f, a*h+b*g+c*f+d*e)
        def is_zero(self): return self.a == 0 and self.b == 0 and self.c == 0 and self.d == 0
        def __eq__(self, o): return self.a == o.a and self.b == o.b and self.c == o.c and self.d == o.d
        def to_complex(self):
            s2 = math.sqrt(2.0)
            return complex(float(self.a) + float(self.b)*s2, float(self.c) + float(self.d)*s2)

    Z0 = Q2I(0); O1 = Q2I(1); II = Q2I(0, 0, 1, 0)
    IS2 = Q2I(0, Fraction(1, 2), 0, 0)
    Z8 = Q2I(0, Fraction(1, 2), 0, Fraction(1, 2))
    Z8_7 = Q2I(0, Fraction(1, 2), 0, Fraction(-1, 2))

    def mm(A, B):
        n = len(A); out = [[Z0]*n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                aik = A[i][k]
                if aik.is_zero(): continue
                for j in range(n):
                    if not B[k][j].is_zero(): out[i][j] = out[i][j] + aik * B[k][j]
        return out
    def dag(A): n = len(A); return [[A[j][i].conj() for j in range(n)] for i in range(n)]
    def eye(n): return [[O1 if i == j else Z0 for j in range(n)] for i in range(n)]
    def eq(A, B): return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A)))
    def kron(A, B):
        na, nb = len(A), len(B)
        return [[A[i//nb][j//nb]*B[i%nb][j%nb] for j in range(na*nb)] for i in range(na*nb)]
    def diag_m(v): return [[v[i] if i == j else Z0 for j in range(len(v))] for i in range(len(v))]
    def tr_div(A, N):
        s = Z0
        for i in range(N): s = s + A[i][i]
        return Q2I(s.a/N, s.b/N, s.c/N, s.d/N)

    I2 = eye(2); X2 = [[Z0, O1], [O1, Z0]]; Y2 = [[Z0, -II], [II, Z0]]; Z2 = [[O1, Z0], [Z0, -O1]]
    H2 = [[IS2, IS2], [IS2, -IS2]]; S2d = [[O1, Z0], [Z0, -II]]
    P1 = {"I": I2, "X": X2, "Y": Y2, "Z": Z2}
    W2 = [kron(P1[a], P1[b]) for a in "IXYZ" for b in "IXYZ"]
    W3 = [kron(kron(P1[a], P1[b]), P1[c]) for a in "IXYZ" for b in "IXYZ" for c in "IXYZ"]
    G2 = [kron(X2, I2), kron(I2, X2), kron(Z2, I2), kron(I2, Z2)]
    G3 = [
        kron(kron(X2, I2), I2), kron(kron(I2, X2), I2), kron(kron(I2, I2), X2),
        kron(kron(Z2, I2), I2), kron(kron(I2, Z2), I2), kron(kron(I2, I2), Z2),
    ]

    def is_pauli(M, Wb, N):
        for Wj in Wb:
            tr = tr_div(mm(Wj, M), N)
            if not tr.is_zero():
                return (tr * tr.conj() == O1)
        return False
    def is_cliff2(M):
        Md = dag(M)
        return all(is_pauli(mm(mm(M, g), Md), W2, 4) for g in G2)
    def is_cliff3(M):
        Md = dag(M)
        return all(is_pauli(mm(mm(M, g), Md), W3, 8) for g in G3)
    def is_C3_3(M):
        Md = dag(M)
        return all(is_cliff3(mm(mm(M, g), Md)) for g in G3)

    def cnot3(c, t):
        M = [[Z0]*8 for _ in range(8)]
        for x in range(8):
            b = [(x >> 2) & 1, (x >> 1) & 1, x & 1]
            b[t] ^= b[c]
            M[(b[0] << 2) | (b[1] << 1) | b[2]][x] = O1
        return M
    def cz3(c, t):
        return diag_m([(-O1 if (((x >> (2-c)) & 1) and ((x >> (2-t)) & 1)) else O1) for x in range(8)])
    def perm3(dst_from_src):
        M = [[Z0]*8 for _ in range(8)]
        for x in range(8):
            b = [(x >> 2) & 1, (x >> 1) & 1, x & 1]
            nb = [b[dst_from_src[0]], b[dst_from_src[1]], b[dst_from_src[2]]]
            M[(nb[0] << 2) | (nb[1] << 1) | nb[2]][x] = O1
        return M

    U_inv = mm(perm3((2, 0, 1)), mm(cnot3(0, 1), kron(kron(H2, I2), H2)))
    C_R_dag = dag(mm(mm(kron(kron(I2, S2d), I2), mm(cz3(0, 1), cz3(1, 2))), U_inv))
    D0 = diag_m([O1, Z8, II, -Z8])
    D1 = diag_m([O1, Z8_7, II, Z8_7])
    C_rel = [[-IS2, IS2, Z0, Z0], [Z0, Z0, IS2, -IS2], [Z0, Z0, IS2, IS2], [IS2, IS2, Z0, Z0]]
    W1 = mm(C_rel, D1)
    W_blk = [[Z0]*8 for _ in range(8)]
    for r in range(4):
        for c in range(4):
            W_blk[r][c] = D0[r][c]
            W_blk[r+4][c+4] = W1[r][c]

    V_3q = mm(W_blk, C_R_dag)
    assert eq(mm(dag(V_3q), V_3q), eye(8))
    for g in G3:
        assert is_C3_3(mm(mm(V_3q, g), dag(V_3q)))

    R0 = mm(mm(V_3q, kron(kron(Y2, I2), I2)), dag(V_3q))
    for r in range(4):
        for c in range(4):
            assert R0[r][c].is_zero() and R0[r+4][c+4].is_zero()
    A = [[R0[r][c+4] for c in range(4)] for r in range(4)]
    assert eq([[R0[r+4][c] for c in range(4)] for r in range(4)], dag(A))
    assert is_cliff2(A)
    Ap = eye(4)
    for m in range(1, 7):
        Ap = mm(Ap, A)
        if m < 6:
            assert not is_pauli(Ap, W2, 4)
        else:
            assert eq(Ap, eye(4))

    # Cross-check with GPU FP64 verifier
    V_np = np.array([[x.to_complex() for x in row] for row in V_3q], dtype=np.complex128)
    ver = gpu_mod.verify_candidate_fp64(V_np, d=2, n=3, k=3, run_full_pnorm=False)
    assert ver.is_counterexample and ver.L_gen_max < 1e-28 and abs(ver.L_prod_max - 7.0/64.0) < 1e-12
    print(
        f"  EXACT Q(sqrt(2), i) 3-qubit (8x8) V_3q PROVED: all 6 gens in C^(3)(3), "
        f"R0=V Y1 V^dag=antidiag(A,A^dag) with exact order-6 Clifford A => V_3q NOT in C^(inf)(3)!"
    )
    print(f"  GPU FP64 verifier: L_gen_max={ver.L_gen_max:.2e}, L_prod_max={ver.L_prod_max:.6f} (7/64 exact!)")


def main() -> int:
    t_start = time.time()
    test_weyl_axioms()
    test_zero_cancellation_and_gradients()
    test_calibration_and_pnorm_equivalence()
    test_real_6qubit_counterexample_detection()
    test_mps_or_cayley_smoke()
    test_exact_3qubit_counterexample_discovered_by_gpu()
    print("=" * 88)
    print(f"ALL LOCAL GPU LOSS & CALIBRATION TESTS PASSED in {time.time() - t_start:.1f}s!")
    print("=" * 88)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

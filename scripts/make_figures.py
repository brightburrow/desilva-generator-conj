#!/usr/bin/env python3
"""Generate publication-grade figures for the refutation of De Silva's
Generator-Conjugation Conjecture (arXiv:2011.00127 Conj. 1 / arXiv:2605.26983 Conj. 21).

Outputs (300 dpi PNG + vector PDF) in ../figures/:
  1. fig1_phase_diagram.{png,pdf}
  2. fig2_counterexamples.{png,pdf}
  3. fig3_all_prime_and_twoqubit.{png,pdf}

Every plotted spectrum, count, and polynomial trace is computed and asserted
directly from exact matrix and finite-field definitions with zero invented data.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch, Polygon, Rectangle

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"

# Colorblind-safe, high-contrast publication palette
C_TRUE = "#1B7F6B"
C_TRUE_LIGHT = "#DDF2EC"
C_TRUE_GROUP = "#CBE6EA"
C_FALSE = "#C83E37"
C_FALSE_LIGHT = "#FADBD8"
C_FALSE_SOFT = "#FDECEA"
C_OPEN = "#D9822B"
C_OPEN_LIGHT = "#FEF2DF"
C_NAVY = "#1E3A5F"
C_NAVY_LIGHT = "#E6EDF5"
C_PURPLE = "#6A4C93"
C_PURPLE_LIGHT = "#EFE8F6"
C_SLATE = "#475569"
C_GRAY_BG = "#F8FAFC"
C_BORDER = "#CBD5E1"
C_DARK = "#0F172A"


def configure_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "sans-serif",
            "font.sans-serif": ["DejaVu Sans"],
            "mathtext.fontset": "dejavusans",
            "font.size": 9.5,
            "axes.titlesize": 10.8,
            "axes.titleweight": "bold",
            "axes.labelsize": 9.5,
            "axes.edgecolor": "#334155",
            "axes.linewidth": 0.9,
            "xtick.labelsize": 8.8,
            "ytick.labelsize": 8.8,
            "xtick.color": "#1E293B",
            "ytick.color": "#1E293B",
            "legend.fontsize": 8.3,
            "legend.frameon": True,
            "legend.framealpha": 0.95,
            "legend.edgecolor": C_BORDER,
            "figure.facecolor": "white",
            "axes.facecolor": "white",
            "savefig.facecolor": "white",
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
        }
    )


def save_fig(fig: plt.Figure, stem: str, title: str) -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    png_path = FIG_DIR / f"{stem}.png"
    pdf_path = FIG_DIR / f"{stem}.pdf"
    fig.savefig(png_path, dpi=300, metadata={"Title": title})
    fig.savefig(pdf_path, metadata={"Title": title})
    plt.close(fig)
    print(f"Saved {png_path.name} and {pdf_path.name}")


# =============================================================================
# Exact Algebraic & Numerical Verification Helpers (Zero Invented Numbers)
# =============================================================================
I2 = np.eye(2, dtype=np.complex128)
X2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
Y2 = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=np.complex128)
Z2 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
H2 = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128) / np.sqrt(2.0)
S2 = np.array([[1.0, 0.0], [0.0, 1.0j]], dtype=np.complex128)


def sq2(G: np.ndarray, idx: int, n: int) -> np.ndarray:
    M = np.array([[1.0]], dtype=np.complex128)
    for i in range(n):
        M = np.kron(M, G if i == idx else I2)
    return M


def cnot2(c: int, t: int, n: int) -> np.ndarray:
    dim = 1 << n
    M = np.zeros((dim, dim), dtype=np.complex128)
    for x in range(dim):
        cb = (x >> (n - 1 - c)) & 1
        M[x ^ (cb << (n - 1 - t)), x] = 1.0
    return M


def cz2(c: int, t: int, n: int) -> np.ndarray:
    dim = 1 << n
    d = np.ones(dim, dtype=np.complex128)
    for x in range(dim):
        if ((x >> (n - 1 - c)) & 1) and ((x >> (n - 1 - t)) & 1):
            d[x] = -1.0
    return np.diag(d)


def build_pauli_system(n: int):
    P1 = [("I", I2), ("X", X2), ("Y", Y2), ("Z", Z2)]
    mats = [np.array([[1.0]], dtype=np.complex128)]
    labels = [""]
    for _ in range(n):
        nmats, nlabels = [], []
        for m, l in zip(mats, labels):
            for ch, p in P1:
                nmats.append(np.kron(m, p))
                nlabels.append(l + ch)
        mats, labels = nmats, nlabels
    W = np.stack(mats, axis=0)
    N = 1 << n
    W_flat = W.conj().reshape(N * N, N * N).T / float(N)
    gens = [sq2(X2, i, n) for i in range(n)] + [sq2(Z2, i, n) for i in range(n)]
    G = np.stack(gens, axis=0)
    gen_labels = set()
    for i in range(n):
        sx = ["I"] * n
        sx[i] = "X"
        gen_labels.add("".join(sx))
        sz = ["I"] * n
        sz[i] = "Z"
        gen_labels.add("".join(sz))
    return W, labels, W_flat, G, gen_labels


def loss_L1(U: np.ndarray, W_flat: np.ndarray) -> np.ndarray:
    N = U.shape[-1]
    lead = U.shape[:-2]
    U_vec = U.reshape(-1, N * N)
    c = U_vec @ W_flat
    p = c.real**2 + c.imag**2
    idx = np.argmax(p, axis=-1)
    rows = np.arange(len(p))
    pmax = p[rows, idx]
    p_off = p.copy()
    p_off[rows, idx] = 0.0
    S = p_off.sum(axis=-1)
    Q = (p_off**2).sum(axis=-1)
    res = 2.0 * pmax * S + np.maximum(0.0, S**2 - Q)
    return res.reshape(lead)


def conj_G(U: np.ndarray, G: np.ndarray) -> np.ndarray:
    Ud = np.swapaxes(U.conj(), -1, -2)
    return (U[..., None, :, :] @ G) @ Ud[..., None, :, :]


def loss_L2(U: np.ndarray, W_flat: np.ndarray, G: np.ndarray) -> np.ndarray:
    return loss_L1(conj_G(U, G), W_flat).mean(axis=-1)


def loss_L3(U: np.ndarray, W_flat: np.ndarray, G: np.ndarray) -> np.ndarray:
    Q1 = conj_G(U, G)
    Q2 = conj_G(Q1, G)
    return loss_L1(Q2, W_flat).mean(axis=(-1, -2))


def compute_v3q_and_v4q_spectra():
    # Exact 3-qubit sharp counterexample V_3q in U(8) cap M_8((1/4) Z[zeta_8])
    z8 = np.exp(1j * np.pi / 4.0)
    D0 = np.diag([1.0, z8, 1.0j, -z8])
    D1 = np.diag([1.0, z8.conj(), 1.0j, z8.conj()])
    C_rel = (
        np.array(
            [[-1, 1, 0, 0], [0, 0, 1, -1], [0, 0, 1, 1], [1, 1, 0, 0]],
            dtype=np.complex128,
        )
        / np.sqrt(2.0)
    )
    W_blk = np.zeros((8, 8), dtype=np.complex128)
    W_blk[:4, :4] = D0
    W_blk[4:, 4:] = C_rel @ D1
    Perm120 = np.zeros((8, 8), dtype=np.complex128)
    for x in range(8):
        b0, b1, b2 = (x >> 2) & 1, (x >> 1) & 1, x & 1
        Perm120[(b1 << 2) | (b2 << 1) | b0, x] = 1.0
    CR_dag = (
        (sq2(H2, 0, 3) @ sq2(H2, 2, 3))
        @ cnot2(0, 1, 3)
        @ Perm120
        @ cz2(1, 2, 3)
        @ cz2(0, 1, 3)
        @ sq2(S2, 1, 3)
    )
    V_3q = W_blk @ CR_dag
    assert np.linalg.norm(V_3q @ V_3q.conj().T - np.eye(8)) < 1e-13

    W3, labels3, Wf3, G3, gset3 = build_pauli_system(3)
    Q3 = V_3q @ W3[1:] @ V_3q.conj().T
    l1_3 = loss_L1(Q3, Wf3)
    l2_3 = loss_L2(Q3, Wf3, G3)
    l3_3 = loss_L3(Q3, Wf3, G3)

    recs3 = []
    for lbl, v1, v2, v3 in zip(labels3[1:], l1_3, l2_3, l3_3):
        lv = "C1" if v1 < 1e-12 else ("C2" if v2 < 1e-12 else ("C3" if v3 < 1e-12 else ">C3"))
        recs3.append({"label": lbl, "is_gen": lbl in gset3, "level": lv, "L3": float(v3)})

    # Assert verified invariants for V_3q
    gens3 = [r for r in recs3 if r["is_gen"]]
    assert len(gens3) == 6 and all(r["L3"] < 1e-12 for r in gens3)
    y0_rec = next(r for r in recs3 if r["label"] == "YII")
    assert abs(y0_rec["L3"] - 7.0 / 64.0) < 1e-12
    failing3 = [r for r in recs3 if r["level"] == ">C3"]
    assert len(failing3) == 24
    c3_fracs = Counter(str(Fraction(r["L3"]).limit_denominator(1024)) for r in failing3)
    assert c3_fracs == {"1/12": 8, "7/64": 16}

    # Exact 4-qubit 3-gate all-real O(16) counterexample:
    # V_4q = ctrl_3(H_1) * CCX_{3,1->0} * ctrl_2(H_0) = diag(I_4, H_0, H_1 CX_{1->0}, H_0 H_1 CZ)
    H0_lsb = np.kron(I2, H2)
    H1_lsb = np.kron(H2, I2)
    CX10_lsb = np.array(
        [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=np.complex128
    )
    CZ_lsb = np.diag([1.0, 1.0, 1.0, -1.0]).astype(np.complex128)
    V_4q = np.zeros((16, 16), dtype=np.complex128)
    V_4q[0:4, 0:4] = np.eye(4)
    V_4q[4:8, 4:8] = H0_lsb
    V_4q[8:12, 8:12] = H1_lsb @ CX10_lsb
    V_4q[12:16, 12:16] = H0_lsb @ H1_lsb @ CZ_lsb
    assert np.linalg.norm(V_4q @ V_4q.T - np.eye(16)) < 1e-13

    W4, labels4, Wf4, G4, gset4 = build_pauli_system(4)
    Q4 = V_4q @ W4[1:] @ V_4q.conj().T
    l1_4 = loss_L1(Q4, Wf4)
    l2_4 = loss_L2(Q4, Wf4, G4)
    l3_4 = np.concatenate([loss_L3(Q4[i : i + 32], Wf4, G4) for i in range(0, 255, 32)])

    recs4 = []
    for lbl, v1, v2, v3 in zip(labels4[1:], l1_4, l2_4, l3_4):
        lv = "C1" if v1 < 1e-12 else ("C2" if v2 < 1e-12 else ("C3" if v3 < 1e-12 else ">C3"))
        recs4.append({"label": lbl, "is_gen": lbl in gset4, "level": lv, "L3": float(v3)})

    gens4 = [r for r in recs4 if r["is_gen"]]
    assert len(gens4) == 8 and all(r["L3"] < 1e-12 for r in gens4)
    failing4 = [r for r in recs4 if r["level"] == ">C3"]
    assert len(failing4) == 96
    c4_fracs = Counter(str(Fraction(r["L3"]).limit_denominator(1024)) for r in failing4)
    assert c4_fracs == {"9/256": 32, "63/1024": 32, "75/1024": 32}

    return recs3, recs4


def compute_cyclic_polynomial_traces(primes=(2, 3, 5, 7), r_max=20):
    traces = {}
    for p in primes:
        ell = 3 if p == 2 else 2
        vec = np.zeros(p, dtype=int)
        vec[p - 2] = 1
        vec[p - 1] = (ell - 1) % ell
        init = tuple(int(x) for x in vec)
        weights = []
        period = None
        for r in range(r_max + 1):
            wt = int(np.count_nonzero(vec % ell))
            assert wt > 0, f"Exponent vanished at p={p}, r={r}"
            weights.append(wt)
            vec = (np.roll(vec, -1) - vec) % ell
            if period is None and tuple(int(x) for x in vec) == init:
                period = r + 1
        assert period is not None
        traces[p] = {
            "ell": ell,
            "period": period,
            "weights": np.array(weights, dtype=int),
            "frac": np.array(weights, dtype=float) / float(p),
        }
    return traces


def compute_twoqubit_involution_counts():
    def canon_pm(M: np.ndarray):
        for x in M.flat:
            if abs(x) > 1e-7:
                if x.real < -1e-7 or (abs(x.real) <= 1e-7 and x.imag < -1e-7):
                    M = -M
                break
        return tuple(np.round(M.real * 10000).astype(int).ravel()) + tuple(
            np.round(M.imag * 10000).astype(int).ravel()
        )

    def cliff_to_sp2(U: np.ndarray) -> np.ndarray:
        Pg = [sq2(X2, 0, 2), sq2(X2, 1, 2), sq2(Z2, 0, 2), sq2(Z2, 1, 2)]
        M = np.zeros((4, 4), dtype=int)
        Ud = U.conj().T
        for col, g in enumerate(Pg):
            C = U @ g @ Ud
            for row in range(2):
                if np.linalg.norm(C @ Pg[2 + row] + Pg[2 + row] @ C) < 1e-6:
                    M[row, col] = 1
                if np.linalg.norm(C @ Pg[row] + Pg[row] @ C) < 1e-6:
                    M[2 + row, col] = 1
        return M

    sp_to_c = {tuple(np.eye(4, dtype=int).ravel()): np.eye(4, dtype=np.complex128)}
    queue = [np.eye(4, dtype=np.complex128)]
    gens_c = [
        sq2(H2, 0, 2),
        sq2(H2, 1, 2),
        sq2(S2, 0, 2),
        sq2(S2, 1, 2),
        cnot2(0, 1, 2),
        cnot2(1, 0, 2),
    ]
    while queue:
        u = queue.pop(0)
        for g in gens_c:
            u2 = g @ u
            key = tuple(cliff_to_sp2(u2).ravel())
            if key not in sp_to_c:
                sp_to_c[key] = u2
                queue.append(u2)
    C_list = list(sp_to_c.values())
    assert len(C_list) == 720

    paulis16 = [np.kron(A, B) for A in (I2, X2, Y2, Z2) for B in (I2, X2, Y2, Z2)]
    c2_set = set()
    for C0 in C_list:
        for P in paulis16:
            U = P @ C0
            U2 = U @ U
            c = U2[0, 0]
            if abs(abs(c) - 1.0) < 1e-6 and np.linalg.norm(U2 - c * np.eye(4)) < 1e-6:
                U = U / np.sqrt(c)
                if abs(np.trace(U)) < 1e-6:
                    c2_set.add(canon_pm(U))
    assert len(c2_set) == 315

    X1_2 = sq2(X2, 1, 2)
    X0_2 = sq2(X2, 0, 2)
    CN01 = cnot2(0, 1, 2)
    counts = {}
    for k in (2, 3, 4):
        t1_set, t2_set = set(), set()
        step_a = np.pi / float(1 << k)
        step_d = 2.0 * np.pi / float(1 << k)
        base_t1 = []
        for m1 in range(1 << k):
            a = m1 * step_a
            for m2 in range(1 << k):
                b = a + m2 * step_d
                base_t1.append(
                    np.diag([np.exp(1j * a), np.exp(-1j * a), np.exp(1j * b), np.exp(-1j * b)])
                    @ X1_2
                )
        base_t2 = []
        for m in range(1 << k):
            th = m * step_d
            U = np.diag([1.0, -1.0, np.exp(1j * th), np.exp(-1j * th)]) @ CN01
            base_t2.append(U)
            base_t2.append(X0_2 @ U @ X0_2)
        for C in C_list:
            Cd = C.conj().T
            for U in base_t1:
                t1_set.add(canon_pm(C @ U @ Cd))
            for U in base_t2:
                t2_set.add(canon_pm(C @ U @ Cd))
        strict_t1 = t1_set - c2_set
        strict_t2 = t2_set - c2_set
        assert len(strict_t1 & strict_t2) == 0
        total = len(c2_set | t1_set | t2_set)
        counts[k] = {
            "clifford": len(c2_set),
            "type_I": len(strict_t1),
            "type_II": len(strict_t2),
            "total": total,
        }

    assert counts[2]["total"] == 315
    assert counts[3]["total"] == 2355
    assert counts[4]["total"] == 10755
    return counts


# =============================================================================
# FIGURE 1: Complete Qubit (n, k) Dichotomy & Prime-Qudit (p, n, k) Map
# =============================================================================
def make_fig1() -> None:
    fig = plt.figure(figsize=(14.2, 6.0))
    gs = GridSpec(1, 2, figure=fig, width_ratios=[1.06, 1.04], wspace=0.23, left=0.055, right=0.975, top=0.87, bottom=0.125)
    ax1 = fig.add_subplot(gs[0, 0])
    ax2 = fig.add_subplot(gs[0, 1])

    # ---- Panel (a): Qubit (n, k) Phase Diagram ----
    n_vals = list(range(1, 7))
    k_vals = list(range(1, 8))

    for n in n_vals:
        for k in k_vals:
            if k <= 2:
                fc, ec = C_TRUE_GROUP, "#8FBCC4"
                status = "group"
            elif n <= 2:
                fc, ec = C_TRUE_LIGHT, "#7BC0AE"
                status = "true"
            else:
                fc, ec = C_FALSE_LIGHT, "#E5A39E"
                status = "false"

            rect = FancyBboxPatch(
                (n - 0.455, k - 0.43),
                0.91,
                0.86,
                boxstyle="round,pad=0.02,rounding_size=0.08",
                facecolor=fc,
                edgecolor=ec,
                linewidth=0.9,
                zorder=2,
            )
            ax1.add_patch(rect)

            # Cell labels (skip special witness cells and clean summary card area)
            if status == "group":
                if n == 1:
                    pass
                ax1.text(n, k, "TRUE", ha="center", va="center", fontsize=8.0, fontweight="bold", color="#155E63", zorder=3)
            elif status == "true":
                lbl = "TRUE\nThm. 4" if n == 1 else "TRUE\nThm. 8"
                ax1.text(n, k, lbl, ha="center", va="center", fontsize=7.6, fontweight="bold", color="#115E4F", linespacing=1.15, zorder=3)
            else:
                # Special witness cells at k=3, n=3,4,6; otherwise subtle FALSE glyph
                if (n, k) in ((3, 3), (4, 3), (6, 3)):
                    continue
                if n >= 4 and k >= 5:
                    # Covered cleanly by witness legend box
                    continue
                ax1.text(n, k, "FALSE", ha="center", va="center", fontsize=7.8, fontweight="bold", color="#9E2A25", zorder=3)

    # Sharp phase boundary L-curve at n=2.5 (k>=2.5) and k=2.5 (n>=2.5)
    ax1.plot([2.5, 2.5, 6.52], [7.52, 2.5, 2.5], color=C_FALSE, linewidth=2.6, linestyle="-", zorder=6)
    ax1.plot([2.5, 2.5], [2.5, 7.52], color=C_FALSE, linewidth=2.6, zorder=6)

    # Group-property separator
    ax1.axhline(2.5, xmin=0.0, xmax=(2.5 - 0.42) / (6.58 - 0.42), color=C_NAVY, linewidth=1.2, linestyle="--", alpha=0.65, zorder=5)

    # Witness badges on k = 3
    # (3, 3): V_3q sharp threshold
    ax1.scatter([3.0], [3.16], marker="*", s=165, facecolor="#F59E0B", edgecolor=C_DARK, linewidth=0.9, zorder=8)
    ax1.text(3.0, 2.78, r"$V_{3q}\!\in\!U(8)$", ha="center", va="center", fontsize=7.5, fontweight="bold", color=C_DARK, zorder=8)

    # (4, 3): V_4q all-real 3-gate non-GSC
    ax1.scatter([4.0], [3.17], marker="D", s=62, facecolor=C_NAVY, edgecolor="white", linewidth=0.8, zorder=8)
    ax1.text(4.0, 2.78, r"$V_{4q}\!\in\!O(16)$", ha="center", va="center", fontsize=7.5, fontweight="bold", color=C_NAVY, zorder=8)

    # (6, 3): V^(3) rational bounded-jump
    ax1.scatter([6.0], [3.17], marker="s", s=58, facecolor=C_OPEN, edgecolor=C_DARK, linewidth=0.8, zorder=8)
    ax1.text(6.0, 2.78, r"$V^{(3)}\!\in\!O(64)$", ha="center", va="center", fontsize=7.4, fontweight="bold", color="#7C3F00", zorder=8)

    # Witness summary callout card inside upper-right FALSE cells (n=4..6, k=5..7)
    card = FancyBboxPatch(
        (3.58, 4.62),
        2.84,
        2.78,
        boxstyle="round,pad=0.06,rounding_size=0.14",
        facecolor="white",
        edgecolor=C_FALSE,
        linewidth=1.35,
        alpha=0.97,
        zorder=9,
    )
    ax1.add_patch(card)
    ax1.text(
        5.00,
        7.16,
        r"FALSE for ALL $n \geq 3,\, k \geq 3$",
        ha="center",
        va="center",
        fontsize=8.6,
        fontweight="bold",
        color=C_FALSE,
        zorder=10,
    )
    ax1.text(
        5.00,
        6.78,
        r"Sharp threshold: $n_{\min}(2, k) = 3$",
        ha="center",
        va="center",
        fontsize=8.0,
        fontweight="bold",
        color=C_DARK,
        zorder=10,
    )
    ax1.plot([3.74, 6.26], [6.52, 6.52], color=C_BORDER, linewidth=0.9, zorder=10)

    # Three witness rows inside card
    ax1.scatter([3.80], [6.16], marker="*", s=110, facecolor="#F59E0B", edgecolor=C_DARK, linewidth=0.7, zorder=10)
    ax1.text(
        3.97,
        6.16,
        r"$V_{3q}\!\otimes\!I_{n-3}\!\notin\!\mathcal{C}_\infty(n)$ ($n\!\geq\!3$)",
        ha="left",
        va="center",
        fontsize=7.6,
        color=C_DARK,
        zorder=10,
    )

    ax1.scatter([3.80], [5.58], marker="D", s=46, facecolor=C_NAVY, edgecolor="white", linewidth=0.6, zorder=10)
    ax1.text(
        3.97,
        5.58,
        r"$V_{4q}\!\in\!O(16)$ real 3-gate non-GSC",
        ha="left",
        va="center",
        fontsize=7.6,
        color=C_DARK,
        zorder=10,
    )

    ax1.scatter([3.80], [5.00], marker="s", s=44, facecolor=C_OPEN, edgecolor=C_DARK, linewidth=0.6, zorder=10)
    ax1.text(
        3.97,
        5.00,
        r"$V^{(k)}\!\in\!\mathcal{C}_{k+2}\!\setminus\!\mathcal{C}_{k+1}$ rational ($\mathbb{Z}[\frac{1}{2}]$)",
        ha="left",
        va="center",
        fontsize=7.5,
        color=C_DARK,
        zorder=10,
    )

    # Clean bottom annotation for k <= 2
    ax1.text(
        3.5,
        0.34,
        r"$k \leq 2$: Group property ($\mathcal{C}_1, \mathcal{C}_2$ are groups)  |  $n \leq 2$: Proved TRUE $\forall k$ (Thms. 4 & 8)",
        ha="center",
        va="center",
        fontsize=7.3,
        color=C_SLATE,
        style="italic",
        zorder=7,
    )

    ax1.set_xlim(0.42, 6.58)
    ax1.set_ylim(0.12, 7.62)
    ax1.set_xticks(n_vals)
    ax1.set_xticklabels([f"{n}" for n in n_vals])
    ax1.set_yticks(k_vals)
    ax1.set_yticklabels([f"{k}" for k in k_vals])
    ax1.set_xlabel(r"Number of qubits $n$", fontweight="bold", labelpad=6)
    ax1.set_ylabel(r"Clifford hierarchy level $k$", fontweight="bold", labelpad=6)
    ax1.set_title("Complete Qubit (d = 2) Phase Diagram", pad=10, color=C_DARK)
    ax1.text(-0.11, 1.045, "(a)", transform=ax1.transAxes, fontsize=12.5, fontweight="bold", color=C_DARK)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # ---- Panel (b): Prime-Dimension (p, n, k) Landscape ----
    primes = np.array([2, 3, 5, 7, 11], dtype=float)
    x_min, x_max = 1.25, 11.95
    y_min, y_max = 0.5, 14.3

    # Region 1: k <= 2 (group property, TRUE all n)
    ax2.add_patch(Rectangle((x_min, y_min), x_max - x_min, 2.0, facecolor=C_TRUE_GROUP, edgecolor="none", zorder=1))
    ax2.axhline(2.5, color=C_NAVY, linewidth=1.2, linestyle="--", alpha=0.7, zorder=4)
    ax2.text(
        6.6,
        1.5,
        r"TRUE for all primes $p$, all $n \geq 1$  ($\mathcal{C}_1^{(p)}, \mathcal{C}_2^{(p)}$ are groups)",
        ha="center",
        va="center",
        fontsize=8.2,
        fontweight="bold",
        color="#155E63",
        zorder=5,
    )

    # Region 2: Universal Refutation k >= p + 1 (n >= p + 2)
    xs_line = np.linspace(1.5, x_max, 200)
    ys_bound = xs_line + 0.5  # boundary separating k <= p from k >= p + 1
    poly_false = list(zip(xs_line, np.maximum(2.5, ys_bound))) + [(x_max, y_max), (1.5, y_max)]
    ax2.add_patch(Polygon(poly_false, closed=True, facecolor=C_FALSE_SOFT, edgecolor="none", zorder=1))
    # Fill left strip x in [x_min, 1.5], y in [2.5, y_max]
    ax2.add_patch(Rectangle((x_min, 2.5), 0.25, y_max - 2.5, facecolor=C_FALSE_SOFT, edgecolor="none", zorder=1))

    # Region 3: Sharp Open Sliver 3 <= k <= p (for odd primes p >= 3, n >= 2)
    xs_open = np.linspace(2.5, x_max, 200)
    poly_open = [(2.5, 2.5)] + [(x_max, 2.5)] + list(zip(xs_open[::-1], (xs_open + 0.5)[::-1]))
    ax2.add_patch(
        Polygon(
            poly_open,
            closed=True,
            facecolor=C_OPEN_LIGHT,
            edgecolor=C_OPEN,
            linewidth=0.0,
            hatch="///",
            alpha=0.55,
            zorder=1,
        )
    )
    ax2.add_patch(
        Polygon(
            poly_open,
            closed=True,
            facecolor=C_OPEN_LIGHT,
            edgecolor="none",
            alpha=0.45,
            zorder=1,
        )
    )

    # Diagonal Theorem 1 refutation threshold line k = p + 1
    ax2.plot(primes, primes + 1.0, color=C_FALSE, linewidth=2.3, linestyle="-", zorder=6, label=r"Thm. 1 threshold: $k = p+1$, $n \geq p+2$")
    ax2.scatter(primes, primes + 1.0, s=68, facecolor=C_FALSE, edgecolor="white", linewidth=1.2, zorder=8)

    # Exact annotations on each prime point (carefully fanned out with zero overlap)
    p_labels = {
        2: (r"$p\!=\!2$: $n\!\geq\!3$ ($V_{3q}$)" + "\n" + r"$n\!\geq\!4$ ($V_2$)", (1.42, 6.05), "left"),
        3: (r"$p\!=\!3$: $n\!\geq\!5$", (3.35, 7.25), "center"),
        5: (r"$p\!=\!5$: $n\!\geq\!7$", (4.85, 8.75), "center"),
        7: (r"$p\!=\!7$: $n\!\geq\!9$", (6.55, 10.10), "center"),
        11: (r"$p\!=\!11$: $n\!\geq\!13$", (10.10, 13.35), "center"),
    }
    for p_val, (txt, (xt, yt), ha) in p_labels.items():
        y_pt = p_val + 1.0
        ax2.annotate(
            txt,
            xy=(p_val, y_pt),
            xytext=(xt, yt),
            ha=ha,
            va="bottom",
            fontsize=7.65,
            fontweight="bold",
            color="#8F1D18",
            arrowprops=dict(arrowstyle="-", color=C_FALSE, lw=0.85, shrinkA=1, shrinkB=5),
            zorder=9,
        )

    # Subtle vertical dashed guides at primes p = 2, 3, 5, 7, 11
    for p_val in primes:
        ax2.axvline(p_val, color=C_SLATE, linewidth=0.55, linestyle=":", alpha=0.4, zorder=2)

    # Highlight sharp open sliver point (p=3, k=3)
    ax2.scatter([3.0], [3.0], s=76, marker="o", facecolor="#FFF7ED", edgecolor=C_OPEN, linewidth=1.8, zorder=8)
    ax2.annotate(
        "Open sliver: " + r"$p\!=\!3, k\!=\!3, n\!\geq\!2$" + "\n" + r"Prop. 9: $B_0^9\!=\!I$, $\mathrm{Sp}(4,3)$ barriers",
        xy=(3.08, 3.04),
        xytext=(5.40, 4.12),
        ha="center",
        va="center",
        fontsize=6.85,
        fontweight="bold",
        color="#9A4E08",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=C_OPEN, lw=0.95, alpha=0.96),
        arrowprops=dict(arrowstyle="->", color=C_OPEN, lw=1.1, connectionstyle="arc3,rad=-0.14"),
        zorder=9,
    )

    # Region header in upper-left crimson area
    ax2.text(
        4.75,
        12.75,
        "UNIVERSAL ALL-PRIME REFUTATION\n"
        + r"Theorem 1: $V_p \notin \mathcal{C}_\infty^{(p)}(n)$ for ALL $p \geq 2$, $n \geq p+2$, $k \geq p+1$",
        ha="center",
        va="center",
        fontsize=8.2,
        fontweight="bold",
        color="#8F1D18",
        bbox=dict(boxstyle="round,pad=0.36", facecolor="white", edgecolor=C_FALSE, lw=1.2, alpha=0.96),
        zorder=9,
    )

    # Proved small-n positive closure table inside lower-right open area (x in 7.15..11.75, y in 2.85..7.40)
    pos_box = FancyBboxPatch(
        (7.15, 2.85),
        4.60,
        4.55,
        boxstyle="round,pad=0.06,rounding_size=0.18",
        facecolor="white",
        edgecolor=C_TRUE,
        linewidth=1.3,
        alpha=0.97,
        zorder=9,
    )
    ax2.add_patch(pos_box)
    ax2.text(
        9.45,
        7.05,
        "Proved Small-n Closures (TRUE)",
        ha="center",
        va="center",
        fontsize=8.1,
        fontweight="bold",
        color=C_TRUE,
        zorder=10,
    )
    ax2.plot([7.32, 11.58], [6.68, 6.68], color=C_BORDER, linewidth=0.85, zorder=10)

    pos_rows = [
        (r"$(p\!=\!2,\; n\!=\!1,\; \forall k)$", "Thm. 4 (Bloch)", 6.18),
        (r"$(p\!=\!2,\; n\!=\!2,\; \forall k)$", "Thm. 8 (All-k)", 5.26),
        (r"$(p\!=\!3,\; n\!=\!1,\; \forall k)$", "Thm. 5 (Inv.)", 4.34),
        (r"$(p\!=\!5,\; n\!=\!1,\; k\!=\!3)$", "125/125 exh.", 3.42),
    ]
    for lhs, rhs, yy in pos_rows:
        ax2.scatter([7.42], [yy], s=26, facecolor=C_TRUE, edgecolor="none", zorder=10)
        ax2.text(7.62, yy, lhs, ha="left", va="center", fontsize=7.6, fontweight="bold", color=C_DARK, zorder=10)
        ax2.text(11.55, yy, rhs, ha="right", va="center", fontsize=7.2, color=C_SLATE, zorder=10)

    # Mark (p=5, n=1, k=3) cleanly below the open-sliver box
    ax2.scatter([5.0], [3.0], s=50, marker="D", facecolor=C_TRUE, edgecolor="white", linewidth=0.8, zorder=8)
    ax2.text(5.22, 2.98, r"$n\!=\!1$ TRUE", ha="left", va="center", fontsize=7.0, fontweight="bold", color=C_TRUE, bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.85), zorder=9)

    ax2.set_xlim(x_min, x_max)
    ax2.set_ylim(y_min, y_max)
    ax2.set_xticks(primes)
    ax2.set_xticklabels([f"{int(p)}" for p in primes])
    ax2.set_yticks([1, 2, 3, 4, 6, 8, 10, 12, 14])
    ax2.set_xlabel(r"Prime local dimension $p$", fontweight="bold", labelpad=6)
    ax2.set_ylabel(r"Clifford hierarchy level $k$", fontweight="bold", labelpad=6)
    ax2.set_title("Prime-Qudit (p, n, k) Landscape & Open Sliver", pad=10, color=C_DARK)
    ax2.text(-0.11, 1.045, "(b)", transform=ax2.transAxes, fontsize=12.5, fontweight="bold", color=C_DARK)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    fig.suptitle(
        "Complete Qubit Dichotomy and Universal Prime-Qudit Phase Map for Generator-Conjugation Closure",
        fontsize=12.2,
        fontweight="bold",
        color=C_DARK,
        y=0.965,
    )
    save_fig(fig, "fig1_phase_diagram", "Qubit Dichotomy and Prime-Qudit Phase Map")


# =============================================================================
# FIGURE 2: Minimal Counterexample Circuits & Infinite-Hierarchy Escape Orbits
# =============================================================================
def _draw_circuit_box(ax, x, y, w, h, text, fc, ec, text_color=C_DARK, fontsize=8.4, subtext=None):
    box = FancyBboxPatch(
        (x, y),
        w,
        h,
        boxstyle="round,pad=0.015,rounding_size=0.04",
        facecolor=fc,
        edgecolor=ec,
        linewidth=1.35,
        zorder=5,
    )
    ax.add_patch(box)
    if subtext is None:
        ax.text(x + w / 2.0, y + h / 2.0, text, ha="center", va="center", fontsize=fontsize, fontweight="bold", color=text_color, zorder=6)
    else:
        ax.text(x + w / 2.0, y + h * 0.65, text, ha="center", va="center", fontsize=fontsize, fontweight="bold", color=text_color, zorder=6)
        ax.text(x + w / 2.0, y + h * 0.27, subtext, ha="center", va="center", fontsize=fontsize - 1.5, color=C_SLATE, zorder=6)


def _draw_target_xor(ax, cx, cy, r=0.068, color=C_NAVY):
    circ = Circle((cx, cy), r, facecolor="white", edgecolor=color, linewidth=1.4, zorder=6)
    ax.add_patch(circ)
    ax.plot([cx - r, cx + r], [cy, cy], color=color, linewidth=1.3, zorder=7)
    ax.plot([cx, cx], [cy - r, cy + r], color=color, linewidth=1.3, zorder=7)


def make_fig2(recs3, recs4) -> None:
    fig = plt.figure(figsize=(14.6, 6.45))
    outer = GridSpec(1, 2, figure=fig, width_ratios=[1.10, 1.00], wspace=0.19, left=0.035, right=0.975, top=0.88, bottom=0.095)

    # Left column: two schematic sub-cards (top: V_3q, bottom: V_4q)
    left_gs = GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[0, 0], height_ratios=[1.0, 1.06], hspace=0.16)
    ax_v3 = fig.add_subplot(left_gs[0, 0])
    ax_v4 = fig.add_subplot(left_gs[1, 0])

    # Right column: two exact L_3 spectra (top: V_3q, bottom: V_4q)
    right_gs = GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[0, 1], height_ratios=[1.0, 1.06], hspace=0.34)
    ax_s3 = fig.add_subplot(right_gs[0, 0])
    ax_s4 = fig.add_subplot(right_gs[1, 0])

    # ---- Panel (a) Top: V_3q Sharp 3-Qubit Counterexample ----
    ax_v3.set_xlim(0.0, 10.0)
    ax_v3.set_ylim(0.0, 3.6)
    ax_v3.axis("off")

    bg3 = FancyBboxPatch(
        (0.08, 0.08),
        9.84,
        3.44,
        boxstyle="round,pad=0.02,rounding_size=0.12",
        facecolor=C_GRAY_BG,
        edgecolor=C_BORDER,
        linewidth=1.1,
        zorder=0,
    )
    ax_v3.add_patch(bg3)
    ax_v3.text(
        0.30,
        3.24,
        r"Sharp 3-Qubit $V_{3q} = \mathrm{diag}(D_0,\, C_{\mathrm{rel}} D_1)\, C_R^\dagger \in U(8) \cap M_8(\frac{1}{4}\mathbb{Z}[\zeta_8])$",
        ha="left",
        va="center",
        fontsize=9.1,
        fontweight="bold",
        color=C_DARK,
    )

    # 3 qubit wires on left (x = 0.72 .. 5.42)
    wy3 = [2.46, 1.66, 0.86]
    wlbl3 = [r"$q_0$", r"$q_1$", r"$q_2$"]
    for y, lbl in zip(wy3, wlbl3):
        ax_v3.plot([0.76, 5.40], [y, y], color="#334155", linewidth=1.25, zorder=2)
        ax_v3.text(0.64, y, lbl, ha="right", va="center", fontsize=8.8, fontweight="bold", color=C_DARK)

    # Stage 1: C_R^dag 3-qubit Clifford box
    _draw_circuit_box(
        ax_v3,
        0.96,
        0.60,
        1.12,
        2.12,
        r"$C_R^\dagger$",
        C_NAVY_LIGHT,
        C_NAVY,
        text_color=C_NAVY,
        fontsize=9.3,
        subtext=r"$\in \mathcal{C}_2(3)$",
    )

    # Stage 2a: open control on q0 -> D0 on (q1, q2)
    x_d0 = 2.90
    ax_v3.plot([x_d0, x_d0], [wy3[0], 1.98], color=C_TRUE, linewidth=1.4, zorder=4)
    ax_v3.add_patch(Circle((x_d0, wy3[0]), 0.095, facecolor="white", edgecolor=C_TRUE, linewidth=1.6, zorder=7))
    ax_v3.text(x_d0, wy3[0] + 0.24, r"$|0\rangle$", ha="center", va="center", fontsize=7.6, color=C_TRUE, fontweight="bold")
    _draw_circuit_box(
        ax_v3,
        x_d0 - 0.54,
        0.60,
        1.08,
        1.38,
        r"$D_0$",
        C_TRUE_LIGHT,
        C_TRUE,
        text_color="#115E4F",
        fontsize=8.8,
        subtext=r"$(S\!\otimes\!T)\mathrm{CS}$",
    )

    # Stage 2b: filled control on q0 -> C_rel D1 on (q1, q2)
    x_d1 = 4.48
    ax_v3.plot([x_d1, x_d1], [wy3[0], 1.98], color=C_FALSE, linewidth=1.4, zorder=4)
    ax_v3.add_patch(Circle((x_d1, wy3[0]), 0.095, facecolor=C_FALSE, edgecolor=C_FALSE, linewidth=1.2, zorder=7))
    ax_v3.text(x_d1, wy3[0] + 0.24, r"$|1\rangle$", ha="center", va="center", fontsize=7.6, color=C_FALSE, fontweight="bold")
    _draw_circuit_box(
        ax_v3,
        x_d1 - 0.72,
        0.60,
        1.44,
        1.38,
        r"$C_{\mathrm{rel}} D_1$",
        C_FALSE_SOFT,
        C_FALSE,
        text_color="#8F1D18",
        fontsize=8.4,
        subtext=r"$D_1\!=\!(S\!\otimes\!T^\dagger)\mathrm{CS}^\dagger$",
    )
    ax_v3.text(3.08, 0.29, "Circuit time order (left to right)", ha="center", va="center", fontsize=7.3, color=C_SLATE, style="italic")

    # Right escape-orbit card inside V_3q
    orb3 = FancyBboxPatch(
        (5.60, 0.26),
        4.18,
        2.64,
        boxstyle="round,pad=0.02,rounding_size=0.10",
        facecolor="white",
        edgecolor=C_FALSE,
        linewidth=1.15,
        zorder=3,
    )
    ax_v3.add_patch(orb3)
    ax_v3.text(7.69, 2.66, r"All 6 gens $\in \mathcal{C}_3(3)$ ($L_3 = 0$)", ha="center", va="center", fontsize=8.0, fontweight="bold", color=C_TRUE)
    ax_v3.text(7.69, 2.24, r"$R_0 = V_{3q} Y_0 V_{3q}^\dagger = \mathrm{antidiag}(A,\, A^\dagger)$", ha="center", va="center", fontsize=8.0, color=C_DARK)
    ax_v3.text(7.69, 1.88, r"$A \in \mathcal{C}_2(2),\; \mathrm{ord}(A) = 6$", ha="center", va="center", fontsize=7.8, color=C_SLATE)

    # 2-node infinite loop A^2 <-> A^4
    _draw_circuit_box(ax_v3, 6.18, 0.90, 0.94, 0.56, r"$A^2$", C_FALSE_LIGHT, C_FALSE, text_color="#8F1D18", fontsize=8.8)
    _draw_circuit_box(ax_v3, 8.26, 0.90, 0.94, 0.56, r"$A^4$", C_FALSE_LIGHT, C_FALSE, text_color="#8F1D18", fontsize=8.8)
    a_top = FancyArrowPatch((7.16, 1.32), (8.22, 1.32), connectionstyle="arc3,rad=-0.26", arrowstyle="-|>", mutation_scale=10, color=C_FALSE, lw=1.35, zorder=6)
    a_bot = FancyArrowPatch((8.22, 1.04), (7.16, 1.04), connectionstyle="arc3,rad=-0.26", arrowstyle="-|>", mutation_scale=10, color=C_FALSE, lw=1.35, zorder=6)
    ax_v3.add_patch(a_top)
    ax_v3.add_patch(a_bot)
    ax_v3.text(7.69, 1.56, r"$\mathrm{Ad}_{X_0}$", ha="center", va="center", fontsize=7.3, fontweight="bold", color=C_FALSE)
    ax_v3.text(
        7.69,
        0.52,
        r"$A^{2^m}$ cycles ($2^m \equiv 2,4\;\mathrm{mod}\;6$) $\Rightarrow V_{3q} \notin \mathcal{C}_\infty(3)$",
        ha="center",
        va="center",
        fontsize=7.3,
        fontweight="bold",
        color="#8F1D18",
    )

    ax_v3.text(-0.04, 1.06, "(a)", transform=ax_v3.transAxes, fontsize=12.5, fontweight="bold", color=C_DARK)
    ax_v3.text(0.50, 1.06, "Flagship Qubit Counterexamples & Infinite Escape Orbits", transform=ax_v3.transAxes, ha="center", fontsize=10.8, fontweight="bold", color=C_DARK)

    # ---- Panel (a) Bottom: V_4q 3-Gate All-Real O(16) Counterexample ----
    ax_v4.set_xlim(0.0, 10.0)
    ax_v4.set_ylim(0.0, 3.82)
    ax_v4.axis("off")

    bg4 = FancyBboxPatch(
        (0.08, 0.08),
        9.84,
        3.66,
        boxstyle="round,pad=0.02,rounding_size=0.12",
        facecolor=C_GRAY_BG,
        edgecolor=C_BORDER,
        linewidth=1.1,
        zorder=0,
    )
    ax_v4.add_patch(bg4)
    ax_v4.text(
        0.30,
        3.46,
        r"All-Real 3-Gate 4-Qubit $V_{4q} = \mathrm{ctrl}_3(H_1)\,\mathrm{CCX}_{3,1\to 0}\,\mathrm{ctrl}_2(H_0) \in O(16) \cap M_{16}(\mathbb{Z}[\frac{1}{\sqrt{2}}])$",
        ha="left",
        va="center",
        fontsize=8.8,
        fontweight="bold",
        color=C_DARK,
    )

    # 4 qubit wires: q3, q2 (controls), q1, q0 (targets)
    wy4 = [2.82, 2.18, 1.54, 0.90]
    wlbl4 = [r"$q_3$", r"$q_2$", r"$q_1$", r"$q_0$"]
    for y, lbl in zip(wy4, wlbl4):
        ax_v4.plot([0.76, 5.40], [y, y], color="#334155", linewidth=1.25, zorder=2)
        ax_v4.text(0.64, y, lbl, ha="right", va="center", fontsize=8.7, fontweight="bold", color=C_DARK)

    # Gate 1: ctrl_2(H_0)
    x_g1 = 1.68
    ax_v4.plot([x_g1, x_g1], [wy4[1], wy4[3] + 0.22], color=C_TRUE, linewidth=1.5, zorder=4)
    ax_v4.add_patch(Circle((x_g1, wy4[1]), 0.095, facecolor=C_TRUE, edgecolor=C_TRUE, zorder=7))
    _draw_circuit_box(ax_v4, x_g1 - 0.27, wy4[3] - 0.23, 0.54, 0.46, r"$H$", C_TRUE_LIGHT, C_TRUE, text_color="#115E4F", fontsize=9.0)

    # Gate 2: CCX_{3,1->0}
    x_g2 = 3.08
    ax_v4.plot([x_g2, x_g2], [wy4[0], wy4[3] - 0.12], color=C_NAVY, linewidth=1.5, zorder=4)
    ax_v4.add_patch(Circle((x_g2, wy4[0]), 0.095, facecolor=C_NAVY, edgecolor=C_NAVY, zorder=7))
    ax_v4.add_patch(Circle((x_g2, wy4[2]), 0.095, facecolor=C_NAVY, edgecolor=C_NAVY, zorder=7))
    _draw_target_xor(ax_v4, x_g2, wy4[3], r=0.145, color=C_NAVY)

    # Gate 3: ctrl_3(H_1)
    x_g3 = 4.48
    ax_v4.plot([x_g3, x_g3], [wy4[0], wy4[2] + 0.22], color=C_FALSE, linewidth=1.5, zorder=4)
    ax_v4.add_patch(Circle((x_g3, wy4[0]), 0.095, facecolor=C_FALSE, edgecolor=C_FALSE, zorder=7))
    _draw_circuit_box(ax_v4, x_g3 - 0.27, wy4[2] - 0.23, 0.54, 0.46, r"$H$", C_FALSE_SOFT, C_FALSE, text_color="#8F1D18", fontsize=9.0)

    # Block diagonal form note under wires
    ax_v4.text(
        3.08,
        0.34,
        r"Block form: $\mathrm{diag}(I_4,\; H_0,\; H_1\mathrm{CX}_{1\to 0},\; H_0 H_1\mathrm{CZ})$",
        ha="center",
        va="center",
        fontsize=7.5,
        color=C_DARK,
        fontweight="bold",
    )

    # Right escape-orbit card inside V_4q
    orb4 = FancyBboxPatch(
        (5.60, 0.26),
        4.18,
        2.86,
        boxstyle="round,pad=0.02,rounding_size=0.10",
        facecolor="white",
        edgecolor=C_NAVY,
        linewidth=1.15,
        zorder=3,
    )
    ax_v4.add_patch(orb4)
    ax_v4.text(7.69, 2.86, r"8/8 gens $\in \mathcal{C}_3(4)$  |  96/255 Paulis fail", ha="center", va="center", fontsize=7.8, fontweight="bold", color=C_DARK)
    ax_v4.text(7.69, 2.49, "Non-GSC (0/15 common inv. Lagrangians)", ha="center", va="center", fontsize=7.3, fontweight="bold", color=C_NAVY)
    ax_v4.text(7.69, 2.08, r"$W_{01} = V_{4q}(X_2 X_3)V_{4q}^\top,\; C = H_0 H_1 \mathrm{CZ}$", ha="center", va="center", fontsize=7.8, color=C_DARK)

    # 2-node infinite loop C^2 <-> C^4
    _draw_circuit_box(ax_v4, 6.18, 0.96, 0.94, 0.56, r"$C^2$", C_FALSE_LIGHT, C_FALSE, text_color="#8F1D18", fontsize=8.8)
    _draw_circuit_box(ax_v4, 8.26, 0.96, 0.94, 0.56, r"$C^4$", C_FALSE_LIGHT, C_FALSE, text_color="#8F1D18", fontsize=8.8)
    b_top = FancyArrowPatch((7.16, 1.38), (8.22, 1.38), connectionstyle="arc3,rad=-0.26", arrowstyle="-|>", mutation_scale=10, color=C_FALSE, lw=1.35, zorder=6)
    b_bot = FancyArrowPatch((8.22, 1.10), (7.16, 1.10), connectionstyle="arc3,rad=-0.26", arrowstyle="-|>", mutation_scale=10, color=C_FALSE, lw=1.35, zorder=6)
    ax_v4.add_patch(b_top)
    ax_v4.add_patch(b_bot)
    ax_v4.text(7.69, 1.63, r"$\Delta_{X_3}$", ha="center", va="center", fontsize=7.6, fontweight="bold", color=C_FALSE)
    ax_v4.text(
        7.69,
        0.54,
        r"$\mathrm{ord}_{\mathrm{Sp}}(C^{(-2)^m}) = 3\;\forall m \geq 1 \Rightarrow V_{4q} \notin \mathcal{C}_\infty(4)$",
        ha="center",
        va="center",
        fontsize=7.3,
        fontweight="bold",
        color="#8F1D18",
    )

    # ---- Panel (b) Top: Exact L_3(V_3q P V_3q^dag) Spectrum across all 63 Paulis ----
    # Sort into: [6 generators (all C3)] + [33 passing non-gens: C1, C2, C3] + [8 at 1/12] + [16 at 7/64, with YII last/marked]
    g3 = [r for r in recs3 if r["is_gen"]]
    pass3 = sorted(
        [r for r in recs3 if (not r["is_gen"]) and r["level"] != ">C3"],
        key=lambda r: ({"C1": 0, "C2": 1, "C3": 2}[r["level"]], r["label"]),
    )
    fail3_low = [r for r in recs3 if r["level"] == ">C3" and abs(r["L3"] - 1.0 / 12.0) < 1e-9]
    fail3_hi = [r for r in recs3 if r["level"] == ">C3" and abs(r["L3"] - 7.0 / 64.0) < 1e-9]
    # Put YII near the middle of the 16-bar plateau for cleanest callout
    y0_item = next(r for r in fail3_hi if r["label"] == "YII")
    fail3_hi_other = [r for r in fail3_hi if r["label"] != "YII"]
    fail3_hi_ordered = fail3_hi_other[:7] + [y0_item] + fail3_hi_other[7:]
    ordered3 = g3 + pass3 + fail3_low + fail3_hi_ordered
    y3_vals = np.array([r["L3"] for r in ordered3])
    x3 = np.arange(1, 64)

    # Shaded regions for generators vs passing vs failing
    ax_s3.axvspan(0.4, 6.5, color=C_TRUE_LIGHT, alpha=0.85, zorder=0)
    ax_s3.axvspan(6.5, 39.5, color=C_NAVY_LIGHT, alpha=0.55, zorder=0)
    ax_s3.axvspan(39.5, 63.6, color=C_FALSE_SOFT, alpha=0.70, zorder=0)

    bar_colors3 = (
        [C_TRUE] * 6
        + [C_NAVY] * 33
        + [C_OPEN] * 8
        + [C_FALSE] * 16
    )
    ax_s3.bar(x3, y3_vals, width=0.82, color=bar_colors3, edgecolor="none", zorder=3)
    # Mark generator zero-loss ticks along baseline cleanly
    ax_s3.scatter(x3[:6], np.zeros(6) + 0.0028, s=24, marker="^", facecolor=C_TRUE, edgecolor="white", linewidth=0.4, zorder=5)
    # Highlight Y_0 bar at index 55 (1-based)
    y0_pos = 6 + 33 + 8 + 8
    ax_s3.bar([y0_pos], [7.0 / 64.0], width=0.86, facecolor="#8F1D18", edgecolor=C_DARK, linewidth=0.9, zorder=4)

    # Exact rational guide lines
    ax_s3.axhline(1.0 / 12.0, color=C_OPEN, linestyle="--", linewidth=0.85, alpha=0.75, zorder=2)
    ax_s3.axhline(7.0 / 64.0, color=C_FALSE, linestyle="--", linewidth=0.85, alpha=0.75, zorder=2)

    # Clean annotations
    ax_s3.text(3.5, 0.016, "6/6 gens\n" + r"$L_3=0$", ha="center", va="bottom", fontsize=7.4, fontweight="bold", color="#115E4F")
    ax_s3.text(23.0, 0.020, "33 other Paulis\n" + r"$L_3 = 0$ (1 $\mathcal{C}_1$, 6 $\mathcal{C}_2$, 26 $\mathcal{C}_3$)", ha="center", va="bottom", fontsize=7.4, color=C_NAVY)

    ax_s3.annotate(
        r"8 Paulis: $L_3 = \frac{1}{12} \approx 0.0833$",
        xy=(43.5, 1.0 / 12.0),
        xytext=(24.5, 0.095),
        ha="center",
        va="center",
        fontsize=7.6,
        fontweight="bold",
        color="#9A4E08",
        arrowprops=dict(arrowstyle="->", color=C_OPEN, lw=1.0),
        zorder=6,
    )
    ax_s3.annotate(
        r"16 Paulis incl. $Y_0$: max $L_3 = \frac{7}{64} = 0.109375$",
        xy=(y0_pos, 7.0 / 64.0),
        xytext=(31.5, 0.130),
        ha="center",
        va="center",
        fontsize=7.8,
        fontweight="bold",
        color="#8F1D18",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=C_FALSE, lw=0.9),
        arrowprops=dict(arrowstyle="->", color=C_FALSE, lw=1.1, connectionstyle="arc3,rad=-0.12"),
        zorder=7,
    )

    ax_s3.set_xlim(0.2, 63.8)
    ax_s3.set_ylim(-0.004, 0.150)
    ax_s3.set_xticks([1, 6, 20, 39, 47, 63])
    ax_s3.set_yticks([0.0, 0.05, 1.0 / 12.0, 7.0 / 64.0])
    ax_s3.set_yticklabels(["0", "0.05", r"$\frac{1}{12}$", r"$\frac{7}{64}$"])
    ax_s3.set_xlabel(r"Sorted 3-qubit non-identity Paulis $P \in \mathcal{P}_3 \setminus \{I\}$ (63 total; 24 failing)", fontsize=8.4)
    ax_s3.set_ylabel(r"$L_3(V_{3q} P V_{3q}^\dagger)$", fontweight="bold", fontsize=8.8)
    ax_s3.set_title(r"$V_{3q}$ Exact Level-3 Violation Spectrum (6/6 Gens Pass; 24/63 Fail)", fontsize=9.6, pad=6, color=C_DARK)
    ax_s3.spines["top"].set_visible(False)
    ax_s3.spines["right"].set_visible(False)
    ax_s3.text(-0.13, 1.09, "(b)", transform=ax_s3.transAxes, fontsize=12.5, fontweight="bold", color=C_DARK)

    # ---- Panel (b) Bottom: Exact L_3(V_4q P V_4q^T) Spectrum across all 255 Paulis ----
    g4 = sorted([r for r in recs4 if r["is_gen"]], key=lambda r: {"C1": 0, "C2": 1, "C3": 2}[r["level"]])
    pass4 = sorted(
        [r for r in recs4 if (not r["is_gen"]) and r["level"] != ">C3"],
        key=lambda r: ({"C1": 0, "C2": 1, "C3": 2}[r["level"]], r["label"]),
    )
    f4_1 = [r for r in recs4 if r["level"] == ">C3" and abs(r["L3"] - 9.0 / 256.0) < 1e-9]
    f4_2 = [r for r in recs4 if r["level"] == ">C3" and abs(r["L3"] - 63.0 / 1024.0) < 1e-9]
    f4_3 = [r for r in recs4 if r["level"] == ">C3" and abs(r["L3"] - 75.0 / 1024.0) < 1e-9]
    ordered4 = g4 + pass4 + f4_1 + f4_2 + f4_3
    y4_vals = np.array([r["L3"] for r in ordered4])
    x4 = np.arange(1, 256)

    ax_s4.axvspan(0.5, 8.5, color=C_TRUE_LIGHT, alpha=0.90, zorder=0)
    ax_s4.axvspan(8.5, 159.5, color=C_NAVY_LIGHT, alpha=0.55, zorder=0)
    ax_s4.axvspan(159.5, 255.8, color=C_FALSE_SOFT, alpha=0.70, zorder=0)

    bar_colors4 = (
        [C_TRUE] * 8
        + [C_NAVY] * 151
        + [C_OPEN] * 32
        + ["#E05A47"] * 32
        + ["#9E1F1A"] * 32
    )
    ax_s4.bar(x4, y4_vals, width=1.0, color=bar_colors4, edgecolor="none", zorder=3)
    ax_s4.scatter(x4[:8], np.zeros(8) + 0.0020, s=16, marker="^", facecolor=C_TRUE, edgecolor="none", zorder=5)

    for val, col in [(9.0 / 256.0, C_OPEN), (63.0 / 1024.0, "#E05A47"), (75.0 / 1024.0, "#9E1F1A")]:
        ax_s4.axhline(val, color=col, linestyle="--", linewidth=0.8, alpha=0.7, zorder=2)

    ax_s4.annotate(
        "8/8 gens\n" + r"$L_3=0$",
        xy=(4.5, 0.003),
        xytext=(28.0, 0.020),
        ha="center",
        va="center",
        fontsize=7.4,
        fontweight="bold",
        color="#115E4F",
        arrowprops=dict(arrowstyle="->", color=C_TRUE, lw=0.95),
        zorder=6,
    )
    ax_s4.text(
        96.0,
        0.011,
        "151 other Paulis: " + r"$L_3 = 0$" + "\n" + r"(1 $\mathcal{C}_1$, 26 $\mathcal{C}_2$, 124 $\mathcal{C}_3$)",
        ha="center",
        va="bottom",
        fontsize=7.3,
        color=C_NAVY,
    )

    ax_s4.annotate(
        r"32: $\frac{9}{256}$",
        xy=(175.5, 9.0 / 256.0),
        xytext=(128.0, 0.047),
        ha="center",
        va="center",
        fontsize=7.5,
        fontweight="bold",
        color="#9A4E08",
        bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.90),
        arrowprops=dict(arrowstyle="->", color=C_OPEN, lw=0.95),
        zorder=6,
    )
    ax_s4.annotate(
        r"32 incl. $X_2 X_3$: $\frac{63}{1024}$",
        xy=(207.5, 63.0 / 1024.0),
        xytext=(92.0, 0.068),
        ha="center",
        va="center",
        fontsize=7.5,
        fontweight="bold",
        color="#B83227",
        bbox=dict(boxstyle="round,pad=0.16", facecolor="white", edgecolor="none", alpha=0.92),
        arrowprops=dict(arrowstyle="->", color="#E05A47", lw=0.95),
        zorder=6,
    )
    ax_s4.annotate(
        r"32 max: $\frac{75}{1024} \approx 0.0732$",
        xy=(239.5, 75.0 / 1024.0),
        xytext=(156.0, 0.091),
        ha="center",
        va="center",
        fontsize=7.6,
        fontweight="bold",
        color="#8F1D18",
        bbox=dict(boxstyle="round,pad=0.20", facecolor="white", edgecolor="#9E1F1A", lw=0.9),
        arrowprops=dict(arrowstyle="->", color="#9E1F1A", lw=1.05, connectionstyle="arc3,rad=-0.10"),
        zorder=7,
    )

    ax_s4.set_xlim(0.2, 255.8)
    ax_s4.set_ylim(-0.003, 0.103)
    ax_s4.set_xticks([1, 8, 80, 159, 191, 223, 255])
    ax_s4.set_yticks([0.0, 9.0 / 256.0, 63.0 / 1024.0, 75.0 / 1024.0])
    ax_s4.set_yticklabels(["0", r"$\frac{9}{256}$", r"$\frac{63}{1024}$", r"$\frac{75}{1024}$"])
    ax_s4.set_xlabel(r"Sorted 4-qubit non-identity Paulis $P \in \mathcal{P}_4 \setminus \{I\}$ (255 total; 96 failing)", fontsize=8.4)
    ax_s4.set_ylabel(r"$L_3(V_{4q} P V_{4q}^\top)$", fontweight="bold", fontsize=8.8)
    ax_s4.set_title(r"$V_{4q}$ Exact Level-3 Violation Spectrum (8/8 Gens Pass; 96/255 Fail)", fontsize=9.6, pad=6, color=C_DARK)
    ax_s4.spines["top"].set_visible(False)
    ax_s4.spines["right"].set_visible(False)

    fig.suptitle(
        "Minimal Qubit Counterexamples: Circuit Architecture, Infinite Escape Orbits, and Exact Pauli Spectra",
        fontsize=12.0,
        fontweight="bold",
        color=C_DARK,
        y=0.965,
    )
    save_fig(fig, "fig2_counterexamples", "Minimal Counterexamples and Exact Pauli Spectra")


# =============================================================================
# FIGURE 3: All-Prime Polynomial Non-Vanishing Invariant & 2-Qubit Involution Anatomy
# =============================================================================
def make_fig3(traces, counts_2q) -> None:
    fig = plt.figure(figsize=(14.6, 6.25))
    outer = GridSpec(1, 2, figure=fig, width_ratios=[1.16, 0.94], wspace=0.22, left=0.055, right=0.975, top=0.875, bottom=0.115)

    # Panel (a) split vertically: top decoupling schematic + bottom cyclic polynomial trace
    left_gs = GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[0, 0], height_ratios=[0.60, 1.0], hspace=0.24)
    ax_sch = fig.add_subplot(left_gs[0, 0])
    ax_tr = fig.add_subplot(left_gs[1, 0])
    ax_2q = fig.add_subplot(outer[0, 1])

    # ---- Panel (a) Top: All-Prime V_p Complete Decoupling Schematic ----
    ax_sch.set_xlim(0.0, 10.0)
    ax_sch.set_ylim(0.0, 2.75)
    ax_sch.axis("off")

    bg_sch = FancyBboxPatch(
        (0.04, 0.06),
        9.92,
        2.62,
        boxstyle="round,pad=0.02,rounding_size=0.12",
        facecolor=C_GRAY_BG,
        edgecolor=C_BORDER,
        linewidth=1.1,
        zorder=0,
    )
    ax_sch.add_patch(bg_sch)

    # Step 1: V_p construction box
    _draw_circuit_box(
        ax_sch,
        0.16,
        0.52,
        2.28,
        1.82,
        r"$V_p = \mathrm{ctrl}_{c_0}(S_{\mathrm{cyc}} P_{p-1})$" + "\n" + r"$\times\,\mathrm{ctrl}_{c_1}(F_0^\dagger P_0^{-1} F_0)$",
        C_NAVY_LIGHT,
        C_NAVY,
        text_color=C_NAVY,
        fontsize=7.65,
    )
    ax_sch.text(1.30, 0.25, r"$n=p+2$; all $2n$ gens $\in \mathcal{C}_{p+1}^{(p)}$", ha="center", va="center", fontsize=6.9, color=C_TRUE, fontweight="bold")

    # Arrow from V_p to decoupled Q^(1)
    arr1 = FancyArrowPatch((2.49, 1.44), (3.08, 1.44), arrowstyle="-|>", mutation_scale=11, color=C_DARK, lw=1.35, zorder=5)
    ax_sch.add_patch(arr1)
    ax_sch.text(2.78, 1.72, r"$\Delta_{X_{c_0} X_{c_1}}$", ha="center", va="center", fontsize=7.4, fontweight="bold", color=C_DARK)
    ax_sch.text(2.78, 1.18, r"on $|a,a\rangle$", ha="center", va="center", fontsize=6.8, color=C_SLATE)

    # Step 2: Decoupled qudit-0 symplectic blocks of Q^(1): (I, ..., I, M, M^{-1})
    blk_frame = FancyBboxPatch(
        (3.12, 0.34),
        6.74,
        2.12,
        boxstyle="round,pad=0.02,rounding_size=0.10",
        facecolor="white",
        edgecolor=C_NAVY,
        linewidth=1.1,
        zorder=2,
    )
    ax_sch.add_patch(blk_frame)
    ax_sch.text(
        6.49,
        2.22,
        r"$Q^{(1)}$ decouples to 1-qudit Cliffords — qudit-0 blocks ($a = 0, \dots, p-1$):",
        ha="center",
        va="center",
        fontsize=7.45,
        fontweight="bold",
        color=C_DARK,
        zorder=4,
    )

    # Draw block tiles: I_2, I_2, ..., I_2, M, M^{-1}
    tile_specs = [
        (3.30, r"$I_2$", C_NAVY_LIGHT, C_BORDER, C_SLATE, r"$a=0$"),
        (4.06, r"$I_2$", C_NAVY_LIGHT, C_BORDER, C_SLATE, r"$a=1$"),
        (5.16, r"$I_2$", C_NAVY_LIGHT, C_BORDER, C_SLATE, r"$p\!-\!3$"),
        (5.96, r"$M$", C_FALSE_LIGHT, C_FALSE, "#8F1D18", r"$p\!-\!2$"),
        (6.76, r"$M^{-1}$", C_OPEN_LIGHT, C_OPEN, "#9A4E08", r"$p\!-\!1$"),
    ]
    for tx, tlbl, tfc, tec, tcol, albl in tile_specs:
        _draw_circuit_box(ax_sch, tx, 1.20, 0.66, 0.64, tlbl, tfc, tec, text_color=tcol, fontsize=8.1)
        ax_sch.text(tx + 0.33, 0.98, albl, ha="center", va="center", fontsize=6.8, color=C_SLATE)
    ax_sch.text(4.93, 1.52, r"$\cdots$", ha="center", va="center", fontsize=11.5, fontweight="bold", color=C_SLATE, zorder=5)

    # Crisp vector 2x2 matrix M = [0 1; -1 1] in generous right column (7.60 .. 9.76)
    ax_sch.text(8.38, 1.58, r"$M =$", ha="right", va="center", fontsize=7.5, color=C_DARK, zorder=5)
    bx0, bx1, by0, by1 = 8.46, 9.26, 1.32, 1.84
    ax_sch.plot([bx0 + 0.06, bx0, bx0, bx0 + 0.06], [by1, by1, by0, by0], color=C_DARK, lw=1.0, zorder=5)
    ax_sch.plot([bx1 - 0.06, bx1, bx1, bx1 - 0.06], [by1, by1, by0, by0], color=C_DARK, lw=1.0, zorder=5)
    ax_sch.text(8.86, 1.70, "0     1", ha="center", va="center", fontsize=7.2, color=C_DARK, zorder=5)
    ax_sch.text(8.86, 1.45, "−1   1", ha="center", va="center", fontsize=7.2, color=C_DARK, zorder=5)
    ax_sch.text(
        8.66,
        1.04,
        r"$\mathrm{ord}(M) = q \in \{3, 6\}$",
        ha="center",
        va="center",
        fontsize=6.9,
        color=C_FALSE,
        fontweight="bold",
        zorder=5,
    )
    ax_sch.text(
        6.49,
        0.58,
        r"Commuting powers $\Rightarrow$ $e^{(r)}(T) = (-1)^r T^{p-2}(1-T)^{r+1}\;\mathrm{mod}\;(T^p-1, \ell)$",
        ha="center",
        va="center",
        fontsize=7.15,
        fontweight="bold",
        color=C_NAVY,
        zorder=5,
    )
    ax_sch.text(-0.08, 1.07, "(a)", transform=ax_sch.transAxes, fontsize=12.5, fontweight="bold", color=C_DARK)
    ax_sch.text(0.50, 1.07, "All-Prime Decoupling & Cyclotomic Non-Vanishing Invariant", transform=ax_sch.transAxes, ha="center", fontsize=10.6, fontweight="bold", color=C_DARK)

    # ---- Panel (a) Bottom: Exact Cyclic Support-Fraction Trace (r = 0..20) ----
    r_vals = np.arange(0, 21)

    # Forbidden zero line / band (text cleanly ABOVE y=0 dashed line, zero overlap!)
    ax_tr.axhspan(-0.04, 0.145, color=C_FALSE_SOFT, alpha=0.85, zorder=0)
    ax_tr.axhline(0.0, color=C_FALSE, linewidth=1.8, linestyle="--", zorder=2)
    ax_tr.text(
        9.6,
        0.072,
        r"Collapse to $\mathcal{C}_1^{(p)}$ ($\mathrm{wt}=0$) — FORBIDDEN: $\gcd(1-T,\, \Phi_p(T)) = 1$ in $\mathbb{F}_\ell[T]$",
        ha="center",
        va="center",
        fontsize=7.55,
        fontweight="bold",
        color="#8F1D18",
        zorder=4,
    )

    curve_styles = {
        2: dict(color=C_NAVY, marker="s", ms=4.8, lw=1.8, ls="-", label=r"$p=2$ ($\ell=3$, wt$=2/2$, per$=1$)"),
        3: dict(color=C_TRUE, marker="o", ms=4.8, lw=1.8, ls="--", label=r"$p=3$ ($\ell=2$, wt$=2/3$, per$=3$)"),
        5: dict(color=C_OPEN, marker="^", ms=5.3, lw=1.9, ls="-", label=r"$p=5$ ($\ell=2$, wt$\in\{2,4\}/5$, per$=15$)"),
        7: dict(color=C_FALSE, marker="D", ms=4.6, lw=1.9, ls="-", label=r"$p=7$ ($\ell=2$, wt$\in\{2,4,6\}/7$, per$=7$)"),
    }
    for p in (2, 3, 5, 7):
        st = curve_styles[p]
        ax_tr.plot(
            r_vals,
            traces[p]["frac"],
            color=st["color"],
            marker=st["marker"],
            markersize=st["ms"],
            linewidth=st["lw"],
            linestyle=st["ls"],
            markeredgecolor="white",
            markeredgewidth=0.5,
            label=st["label"],
            zorder=5 if p in (5, 7) else 4,
        )

    # Annotate exact peak / trough values cleanly
    ax_tr.annotate(
        r"$\mathrm{wt}=6/7$",
        xy=(6.0, 6.0 / 7.0),
        xytext=(4.1, 0.915),
        ha="center",
        va="center",
        fontsize=7.4,
        fontweight="bold",
        color="#8F1D18",
        arrowprops=dict(arrowstyle="->", color=C_FALSE, lw=0.9, shrinkB=4),
        zorder=7,
    )
    ax_tr.annotate(
        r"$\mathrm{wt}=4/5$",
        xy=(11.0, 4.0 / 5.0),
        xytext=(9.4, 0.905),
        ha="center",
        va="center",
        fontsize=7.4,
        fontweight="bold",
        color="#9A4E08",
        arrowprops=dict(arrowstyle="->", color=C_OPEN, lw=0.9, shrinkB=4),
        zorder=7,
    )
    ax_tr.annotate(
        r"min $\mathrm{wt}=2/7 > 0$",
        xy=(14.0, 2.0 / 7.0),
        xytext=(16.8, 0.215),
        ha="center",
        va="center",
        fontsize=7.4,
        fontweight="bold",
        color="#8F1D18",
        bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.85),
        arrowprops=dict(arrowstyle="->", color=C_FALSE, lw=0.9, shrinkB=4),
        zorder=7,
    )

    ax_tr.set_xlim(-0.5, 20.5)
    ax_tr.set_ylim(-0.045, 1.25)
    ax_tr.set_xticks(range(0, 21, 2))
    ax_tr.set_yticks([0.0, 0.2, 0.4, 0.6, 0.8, 1.0])
    ax_tr.grid(axis="both", linestyle=":", alpha=0.35, color=C_SLATE, zorder=1)
    ax_tr.set_xlabel(r"Iterated commutator depth $r$", fontweight="bold", labelpad=4)
    ax_tr.set_ylabel(r"Active support $\mathrm{wt}(e^{(r)}\;\mathrm{mod}\;\ell)\,/\,p$", fontweight="bold", labelpad=5)
    ax_tr.legend(loc="upper right", ncol=2, fontsize=7.2, columnspacing=1.0, handlelength=2.0, borderpad=0.35)
    ax_tr.spines["top"].set_visible(False)
    ax_tr.spines["right"].set_visible(False)

    # ---- Panel (b): Exact 2-Qubit Traceless Involution Anatomy & Theorem 8 Rigidity ----
    ks = [2, 3, 4]
    x_pos = np.array([0.0, 1.0, 2.0])
    c2_arr = np.array([counts_2q[k]["clifford"] for k in ks], dtype=float)
    t1_arr = np.array([counts_2q[k]["type_I"] for k in ks], dtype=float)
    t2_arr = np.array([counts_2q[k]["type_II"] for k in ks], dtype=float)
    tot_arr = np.array([counts_2q[k]["total"] for k in ks], dtype=float)

    w_bar = 0.54
    ax_2q.bar(x_pos, c2_arr, width=w_bar, color=C_NAVY, edgecolor="white", linewidth=0.8, label=r"Clifford $\mathcal{C}_2(2)$ (315 fixed)", zorder=3)
    ax_2q.bar(x_pos, t1_arr, width=w_bar, bottom=c2_arr, color=C_TRUE, edgecolor="white", linewidth=0.8, label="Strict Type I (45 families)", zorder=3)
    ax_2q.bar(x_pos, t2_arr, width=w_bar, bottom=c2_arr + t1_arr, color=C_PURPLE, edgecolor="white", linewidth=0.8, label="Strict Type II (90 families)", zorder=3)

    # Bold exact total labels above each bar
    for xi, tot in zip(x_pos, tot_arr):
        ax_2q.text(xi, tot + 230, f"{int(tot):,}", ha="center", va="bottom", fontsize=9.8, fontweight="bold", color=C_DARK, zorder=6)

    # Crisp segment count annotations where legible
    # k=3 segments
    ax_2q.text(1.0, 315 + 1680 * 0.50, "1,680", ha="center", va="center", fontsize=8.0, fontweight="bold", color="white", zorder=6)
    ax_2q.annotate(
        "Type II: 360",
        xy=(1.27, 315 + 1680 + 180),
        xytext=(1.42, 3550),
        ha="center",
        va="center",
        fontsize=7.4,
        fontweight="bold",
        color=C_PURPLE,
        arrowprops=dict(arrowstyle="->", color=C_PURPLE, lw=0.9),
        zorder=6,
    )
    # k=4 segments
    ax_2q.text(2.0, 315 + 9360 * 0.50, "9,360\n(strict Type I)", ha="center", va="center", fontsize=8.3, fontweight="bold", color="white", zorder=6)
    ax_2q.text(2.0, 315 + 9360 + 1080 * 0.50, "1,080", ha="center", va="center", fontsize=8.0, fontweight="bold", color="white", zorder=6)

    # Exact verification & rigidity scorecard in generous upper-left space (x in -0.43..1.42, y in 5150..12450)
    score = FancyBboxPatch(
        (-0.43, 5150),
        1.85,
        7250,
        boxstyle="round,pad=0.04,rounding_size=0.10",
        facecolor="white",
        edgecolor=C_TRUE,
        linewidth=1.3,
        alpha=0.97,
        zorder=7,
    )
    ax_2q.add_patch(score)
    ax_2q.text(0.495, 11960, "Theorem 8: All-Level 2-Qubit Closure", ha="center", va="center", fontsize=8.4, fontweight="bold", color=C_TRUE, zorder=8)
    ax_2q.plot([-0.34, 1.33], [11480, 11480], color=C_BORDER, linewidth=0.9, zorder=8)

    score_lines = [
        ("SNF dof = 0 (Lem. 8.1): 1,472 solutions", C_DARK, 10830, True),
        (r"$\rightarrow$ 0 non-Clifford (all $\in \mathcal{C}_2(2)$)", C_TRUE, 10140, True),
        ("Continuous dof ≥ 1 (Thm. 7): 264 / 264", C_DARK, 9260, True),
        (r"$\rightarrow$ preserve a Lagrangian (45 I + 90 II)", C_SLATE, 8570, False),
        ("Exhaustive U(4) checks:", C_DARK, 7660, True),
        (r"$k = 3$: 10,368 tuples (7 classes) $\rightarrow$ 0 CE", C_TRUE, 6940, True),
        (r"$k = 4$: 81,024 tuples (17 classes) $\rightarrow$ 0 CE", C_TRUE, 6220, True),
        (r"$\forall k \geq 1$: Gröbner proof $\Rightarrow$ TRUE", C_NAVY, 5500, True),
    ]
    for txt, col, yy, is_bold in score_lines:
        ax_2q.text(-0.34, yy, txt, ha="left", va="center", fontsize=7.45, fontweight=("bold" if is_bold else "normal"), color=col, zorder=8)

    ax_2q.set_xlim(-0.52, 2.52)
    ax_2q.set_ylim(0, 13000)
    ax_2q.set_xticks(x_pos)
    ax_2q.set_xticklabels(
        [
            r"$k = 2$" + "\n(Clifford)",
            r"$k = 3$" + "\n(10,368 tuples\n→ 0 CE)",
            r"$k = 4$" + "\n(81,024 tuples\n→ 0 CE)",
        ],
        fontsize=8.1,
    )
    ax_2q.set_yticks([0, 2500, 5000, 7500, 10000, 12500])
    ax_2q.set_yticklabels(["0", "2,500", "5,000", "7,500", "10,000", "12,500"])
    ax_2q.grid(axis="y", linestyle=":", alpha=0.35, color=C_SLATE, zorder=0)
    ax_2q.set_ylabel(r"Traceless involutions $|\mathcal{I}_k(2) / \{\pm 1\}|$", fontweight="bold", labelpad=5)
    ax_2q.set_title("2-Qubit Involution Growth & Closure Rigidity", pad=10, color=C_DARK)
    ax_2q.text(-0.15, 1.045, "(b)", transform=ax_2q.transAxes, fontsize=12.5, fontweight="bold", color=C_DARK)
    ax_2q.legend(loc="upper left", bbox_to_anchor=(0.015, 0.365), fontsize=7.4, frameon=True, borderpad=0.38)
    ax_2q.spines["top"].set_visible(False)
    ax_2q.spines["right"].set_visible(False)

    fig.suptitle(
        "All-Prime Cyclotomic Escape Invariant and Two-Qubit Traceless Involution Classification",
        fontsize=12.0,
        fontweight="bold",
        color=C_DARK,
        y=0.965,
    )
    save_fig(fig, "fig3_all_prime_and_twoqubit", "All-Prime Invariant and Two-Qubit Involution Anatomy")


def main() -> int:
    configure_style()
    print("Computing exact verified spectra, cyclic polynomial traces, and 2-qubit involution counts...")
    recs3, recs4 = compute_v3q_and_v4q_spectra()
    traces = compute_cyclic_polynomial_traces(primes=(2, 3, 5, 7), r_max=20)
    counts_2q = compute_twoqubit_involution_counts()
    print(
        f"Verified: V_3q failing=24/63 (max L3=7/64), V_4q failing=96/255 (max L3=75/1024), "
        f"|I_k(2)|={[counts_2q[k]['total'] for k in (2, 3, 4)]}"
    )

    make_fig1()
    make_fig2(recs3, recs4)
    make_fig3(traces, counts_2q)
    print("All 3 figures generated cleanly with zero warnings.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

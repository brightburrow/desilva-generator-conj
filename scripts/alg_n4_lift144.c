/*
 * alg_n4_lift144.c — Inspect the 144 n=4 Sp(4,2)^3 symplectic W_{01}-violations
 * and exhaustively test ALL Pauli offsets (P_A, P_B, P_C in P_2) AND scalar phases
 * (alpha, beta, gamma in <zeta_8>) to lift them to a FULL 16x16 unitary counterexample
 * at (d=2, n=4, k=3)!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

#define PI 3.14159265358979323846264338327950288

typedef uint16_t M4;
static const M4 ID4 = 0x8421;
static const M4 J4  = 0x2184;

static inline M4 mul_m4(M4 A, M4 B) {
    uint8_t br[4] = { B & 15, (B >> 4) & 15, (B >> 8) & 15, (B >> 12) & 15 };
    M4 C = 0;
    for (int r = 0; r < 4; r++) {
        uint8_t ar = (A >> (4*r)) & 15, cr = 0;
        if (ar & 1) cr ^= br[0];
        if (ar & 2) cr ^= br[1];
        if (ar & 4) cr ^= br[2];
        if (ar & 8) cr ^= br[3];
        C |= ((M4)cr << (4*r));
    }
    return C;
}
static inline M4 trans_m4(M4 A) {
    M4 T = 0;
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 4; c++)
            if ((A >> (4*r + c)) & 1) T |= (1 << (4*c + r));
    return T;
}
static inline M4 inv_sp4(M4 M) { return mul_m4(mul_m4(J4, trans_m4(M)), J4); }

static M4 SP4[720], SP4_INV[720];
static int SP4_cnt = 0;
static uint16_t sp4_idx[65536];

static inline int symp_W_C3_ok(M4 K0, M4 K1, M4 K2, M4 K3) {
    if ((K0 ^ K1 ^ K2 ^ K3) != 0) return 0;
    M4 K0i = inv_sp4(K0), R0 = mul_m4(K1, K0i);
    if (mul_m4(R0, R0) != ID4) return 0;
    M4 K2i = inv_sp4(K2), R2 = mul_m4(K3, K2i);
    if (R0 != R2) return 0;
    M4 S0 = mul_m4(K2, K0i);
    if (mul_m4(S0, S0) != ID4) return 0;
    M4 K1i = inv_sp4(K1), S1 = mul_m4(K3, K1i);
    if (S0 != S1) return 0;
    return 1;
}

typedef struct { double complex m[4][4]; } Mat4;
static inline Mat4 mul4(const Mat4 *A, const Mat4 *B) {
    Mat4 C;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            C.m[i][j] = A->m[i][0]*B->m[0][j] + A->m[i][1]*B->m[1][j]
                      + A->m[i][2]*B->m[2][j] + A->m[i][3]*B->m[3][j];
    return C;
}
static inline Mat4 dag4(const Mat4 *A) {
    Mat4 C;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) C.m[i][j] = conj(A->m[j][i]);
    return C;
}
static inline int popparity(int x) { return __builtin_parity(x); }
static Mat4 mul_pauli_left(const Mat4 *U, int z, int x) {
    Mat4 Out;
    for (int r = 0; r < 4; r++) {
        double sgn = popparity(z & r) ? -1.0 : 1.0;
        for (int c = 0; c < 4; c++) Out.m[r][c] = sgn * U->m[r ^ x][c];
    }
    return Out;
}
static Mat4 scale4(const Mat4 *U, double complex sc) {
    Mat4 Out;
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 4; c++) Out.m[r][c] = U->m[r][c] * sc;
    return Out;
}

static void conj_pauli_gen(int n, const double complex *U, int zmask, int xmask, double complex *Out) {
    int N = 1 << n;
    double sgn[16];
    for (int k = 0; k < N; k++) sgn[k] = popparity(zmask & k) ? -1.0 : 1.0;
    for (int i = 0; i < N; i++) {
        const double complex *Ui = U + i * N;
        for (int j = 0; j < N; j++) {
            const double complex *Uj = U + j * N;
            double complex s = 0.0;
            for (int k = 0; k < N; k++) s += Ui[k] * sgn[k] * conj(Uj[k ^ xmask]);
            Out[i * N + j] = s;
        }
    }
}
static int is_C1_gen(int n, const double complex *U) {
    int N = 1 << n;
    int r0 = -1, c0 = -1; double best = 0.0;
    for (int r = 0; r < N; r++)
        for (int c = 0; c < N; c++) {
            double a = cabs(U[r * N + c]);
            if (a > best) { best = a; r0 = r; c0 = c; }
        }
    if (best < 0.99) return 0;
    int xmask = r0 ^ c0;
    for (int r = 0; r < N; r++)
        for (int c = 0; c < N; c++) {
            double a = cabs(U[r * N + c]);
            if ((r ^ c) == xmask) { if (fabs(a - 1.0) > 1e-6) return 0; }
            else { if (a > 1e-6) return 0; }
        }
    double complex p0 = U[0 * N + xmask];
    int zmask = 0;
    for (int q = 0; q < n; q++) {
        int r = 1 << q;
        double complex ratio = U[r * N + (r ^ xmask)] / p0;
        if (cabs(ratio - 1.0) < 1e-6) {}
        else if (cabs(ratio + 1.0) < 1e-6) zmask |= (1 << q);
        else return 0;
    }
    for (int r = 0; r < N; r++) {
        double expected = popparity(zmask & r) ? -1.0 : 1.0;
        if (cabs(U[r * N + (r ^ xmask)] / p0 - expected) > 1e-6) return 0;
    }
    return 1;
}
static int is_C2_gen(int n, const double complex *U) {
    double complex T[256];
    for (int q = 0; q < n; q++) {
        conj_pauli_gen(n, U, 1 << q, 0, T); if (!is_C1_gen(n, T)) return 0;
        conj_pauli_gen(n, U, 0, 1 << q, T); if (!is_C1_gen(n, T)) return 0;
    }
    return 1;
}
static int is_C3_gen(int n, const double complex *U) {
    double complex T[256];
    for (int q = 0; q < n; q++) {
        conj_pauli_gen(n, U, 1 << q, 0, T); if (!is_C2_gen(n, T)) return 0;
        conj_pauli_gen(n, U, 0, 1 << q, T); if (!is_C2_gen(n, T)) return 0;
    }
    return 1;
}

/* FAST exact test for W = X_ctrl * diag(K0, K1, K2, K3) in C_3(4) directly on 4x4 blocks!
 * Recall W in C_3(4) <=> W g W^dag in C_2(4) for g in {X_c0, X_c1, Z_c0, Z_c1, X_0, Z_0, X_1, Z_1}.
 * 1) g = Z_c0, Z_c1: automatic (+/- Z_c0, +/- Z_c1 in C_1)!
 * 2) g = X_c1 (flips 0<->1, 2<->3): W X_c1 W^dag = X_c1 * diag(K1 K0^dag, K0 K1^dag, K3 K2^dag, K2 K3^dag) (modulo swap by a).
 *    Let R0 = K1 K0^dag, R2 = K3 K2^dag. Then diag(R0, R0^dag, R2, R2^dag) in C_2(4) <=>
 *      - Delta_{X_c1} = diag(R0^2, R0^-2, R2^2, R2^-2) in C_1(4)!
 *        Wait: diag(P0, P1, P2, P3) in C_1(4) <=> all 4 are the SAME Pauli up to signs s0,s1,s2,s3 with s0*s1*s2*s3 == +1!
 *      - Delta_{X_c0} = diag(R2 R0^dag, R2^dag R0, R0 R2^dag, R0^dag R2) in C_1(4)!
 *      - Delta_{P_t} = diag(P_t R0 P_t R0^dag, P_t R0^dag P_t R0, P_t R2 P_t R2^dag, P_t R2^dag P_t R2) in C_1(4) for all target Paulis P_t!
 */
static int diag4_is_C1(const Mat4 *P0, const Mat4 *P1, const Mat4 *P2, const Mat4 *P3) {
    /* Each P_b must be a Pauli (proportional to the SAME 2-qubit Pauli W), and the 4 complex ratios
       c_b = Tr(P0^dag P_b) / 4 must satisfy c_b / c_0 in {+1, -1} AND (c0*c3) == (c1*c2)! */
    if (!is_C1_gen(2, &P0->m[0][0])) return 0;
    const Mat4 *Ps[4] = {P0, P1, P2, P3};
    double complex ratio[4];
    ratio[0] = 1.0;
    for (int b = 1; b < 4; b++) {
        double complex tr = 0.0;
        for (int r = 0; r < 4; r++)
            for (int c = 0; c < 4; c++) tr += conj(P0->m[r][c]) * Ps[b]->m[r][c];
        tr /= 4.0;
        if (fabs(cabs(tr) - 1.0) > 1e-6) return 0;
        if (cabs(tr - 1.0) > 1e-6 && cabs(tr + 1.0) > 1e-6) return 0;
        ratio[b] = tr;
    }
    if (cabs(ratio[0]*ratio[3] - ratio[1]*ratio[2]) > 1e-6) return 0;
    return 1;
}

static int diag4_is_C2(const Mat4 *R0, const Mat4 *R1, const Mat4 *R2, const Mat4 *R3) {
    /* Check Delta_{X_c1}, Delta_{X_c0}, and Delta_{g_target} (4 target generators) all in C_1! */
    Mat4 R0d = dag4(R0), R1d = dag4(R1), R2d = dag4(R2), R3d = dag4(R3);
    /* X_c1: (R1 R0^dag, R0 R1^dag, R3 R2^dag, R2 R3^dag) */
    Mat4 A0 = mul4(R1, &R0d), A1 = mul4(R0, &R1d), A2 = mul4(R3, &R2d), A3 = mul4(R2, &R3d);
    if (!diag4_is_C1(&A0, &A1, &A2, &A3)) return 0;
    /* X_c0: (R2 R0^dag, R3 R1^dag, R0 R2^dag, R1 R3^dag) */
    Mat4 B0 = mul4(R2, &R0d), B1 = mul4(R3, &R1d), B2 = mul4(R0, &R2d), B3 = mul4(R1, &R3d);
    if (!diag4_is_C1(&B0, &B1, &B2, &B3)) return 0;
    /* Target generators: Z0, X0, Z1, X1 */
    int gz[4] = {1, 0, 2, 0}, gx[4] = {0, 1, 0, 2};
    const Mat4 *Rs[4] = {R0, R1, R2, R3};
    const Mat4 *Rds[4] = {&R0d, &R1d, &R2d, &R3d};
    for (int g = 0; g < 4; g++) {
        Mat4 Q[4];
        for (int b = 0; b < 4; b++) {
            /* R_b * P_g * R_b^dag */
            Mat4 tmp;
            conj_pauli_gen(2, &Rs[b]->m[0][0], gz[g], gx[g], &tmp.m[0][0]);
            Q[b] = tmp;
        }
        if (!diag4_is_C1(&Q[0], &Q[1], &Q[2], &Q[3])) return 0;
    }
    return 1;
}

static int mux2_W_is_C3(const Mat4 *K0, const Mat4 *K1, const Mat4 *K2, const Mat4 *K3) {
    /* W = X_a * diag(K0, K1, K2, K3) is in C_3(4) <=>
       - W X_c1 W^dag -> diag(K1 K0^dag, K0 K1^dag, K3 K2^dag, K2 K3^dag) in C_2
       - W X_c0 W^dag -> diag(K2 K0^dag, K3 K1^dag, K0 K2^dag, K1 K3^dag) in C_2
       - W g_t W^dag -> diag(K_b g_t K_b^dag) in C_2 for 4 target generators g_t! */
    Mat4 K0d = dag4(K0), K1d = dag4(K1), K2d = dag4(K2), K3d = dag4(K3);
    Mat4 R0 = mul4(K1, &K0d), R1 = mul4(K0, &K1d), R2 = mul4(K3, &K2d), R3 = mul4(K2, &K3d);
    if (!diag4_is_C2(&R0, &R1, &R2, &R3)) return 0;
    Mat4 S0 = mul4(K2, &K0d), S1 = mul4(K3, &K1d), S2 = mul4(K0, &K2d), S3 = mul4(K1, &K3d);
    if (!diag4_is_C2(&S0, &S1, &S2, &S3)) return 0;
    int gz[4] = {1, 0, 2, 0}, gx[4] = {0, 1, 0, 2};
    const Mat4 *Ks[4] = {K0, K1, K2, K3};
    for (int g = 0; g < 4; g++) {
        Mat4 Q[4];
        for (int b = 0; b < 4; b++)
            conj_pauli_gen(2, &Ks[b]->m[0][0], gz[g], gx[g], &Q[b].m[0][0]);
        if (!diag4_is_C2(&Q[0], &Q[1], &Q[2], &Q[3])) return 0;
    }
    return 1;
}

static Mat4 REP[720];

static void build_sp4_and_reps(void) {
    M4 sgens[5] = {0x8124, 0x2481, 0x8425, 0x84A1, 0xC423};
    double s = 1.0 / sqrt(2.0);
    Mat4 ID = {{{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}}};
    Mat4 H0 = {{{s,s,0,0},{s,-s,0,0},{0,0,s,s},{0,0,s,-s}}};
    Mat4 H1 = {{{s,0,s,0},{0,s,0,s},{s,0,-s,0},{0,s,0,-s}}};
    Mat4 S0 = {{{1,0,0,0},{0,I,0,0},{0,0,1,0},{0,0,0,I}}};
    Mat4 S1 = {{{1,0,0,0},{0,1,0,0},{0,0,I,0},{0,0,0,I}}};
    Mat4 CX = {{{1,0,0,0},{0,0,0,1},{0,0,1,0},{0,1,0,0}}};
    Mat4 ugens[5] = {H0, H1, S0, S1, CX};

    memset(sp4_idx, 0xFF, sizeof(sp4_idx));
    SP4[0] = ID4; sp4_idx[ID4] = 0; REP[0] = ID; SP4_cnt = 1;
    for (int q = 0; q < SP4_cnt; q++) {
        for (int g = 0; g < 5; g++) {
            M4 M = mul_m4(SP4[q], sgens[g]);
            if (sp4_idx[M] == 0xFFFF) {
                sp4_idx[M] = SP4_cnt;
                SP4[SP4_cnt] = M;
                REP[SP4_cnt] = mul4(&REP[q], &ugens[g]);
                SP4_cnt++;
            }
        }
    }
    for (int i = 0; i < SP4_cnt; i++) SP4_INV[i] = inv_sp4(SP4[i]);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    build_sp4_and_reps();

    /* Find the first few of the 144 symplectic W_{01} violations! */
    int vis[720] = {0}, creps[20], nc = 0;
    for (int i = 0; i < 720; i++) {
        if (vis[i]) continue;
        creps[nc++] = i;
        for (int g = 0; g < 720; g++) vis[sp4_idx[mul_m4(mul_m4(SP4[g], SP4[i]), SP4_INV[g])]] = 1;
    }

    int viol_a[200], viol_b[200], viol_c[200], nviol = 0;
    for (int ia = 0; ia < nc; ia++) {
        int a = creps[ia]; M4 A = SP4[a], Ai = SP4_INV[a];
        M4 A2 = mul_m4(A, A); if (mul_m4(A2, A2) != ID4) continue;
        for (int b = 0; b < 720; b++) {
            M4 B = SP4[b], Bi = SP4_INV[b];
            M4 B2 = mul_m4(B, B); if (mul_m4(B2, B2) != ID4) continue;
            for (int c = 0; c < 720; c++) {
                M4 C = SP4[c], Ci = SP4_INV[c];
                if (!symp_W_C3_ok(A, Ai, mul_m4(C, Bi), mul_m4(B, Ci))) continue;
                if (!symp_W_C3_ok(B, mul_m4(C, Ai), Bi, mul_m4(A, Ci))) continue;
                if (!symp_W_C3_ok(C, mul_m4(B, Ai), mul_m4(A, Bi), Ci)) {
                    viol_a[nviol] = a; viol_b[nviol] = b; viol_c[nviol] = c; nviol++;
                }
            }
        }
    }
    printf("Found %d symplectic W_{01} violations on n=4! Inspecting first one:\n", nviol);
    for (int k = 0; k < 3 && k < nviol; k++) {
        int a = viol_a[k], b = viol_b[k], c = viol_c[k];
        M4 A = SP4[a], B = SP4[b], C = SP4[c];
        M4 Ai = SP4_INV[a], Bi = SP4_INV[b], Ci = SP4_INV[c];
        printf("  #%d: A=%04x(ord=%d) B=%04x(ord=%d) C=%04x(ord=%d)\n", k,
               A, (mul_m4(A,A)==ID4)?2:4, B, (mul_m4(B,B)==ID4)?2:4, C, (mul_m4(C,C)==ID4)?2:4);
        printf("      C*B^-1=%04x  C*A^-1=%04x  B*A^-1=%04x  C+C^-1+BA^-1+AB^-1=%04x\n",
               mul_m4(C,Bi), mul_m4(C,Ai), mul_m4(B,Ai), C ^ Ci ^ mul_m4(B,Ai) ^ mul_m4(A,Bi));
    }

    /* NOW: For the first 10 violations (or ALL 144!), search ALL 16^3 Pauli offsets (P_A, P_B, P_C)
       AND scalar phases (alpha, beta, gamma in {1, zeta_8, i, ...}) for mux2_W_is_C3(W1) && mux2_W_is_C3(W0)!!
       Wait: look how fast!
       First note: W_1 = X_1 * diag(alpha A, alpha^-1 A^dag, (gamma/beta) C B^dag, (beta/gamma) B C^dag)!
       Multiplying A -> alpha A, B -> beta B, C -> gamma C:
       Let u = alpha^2, v = beta^2, w = gamma^2?
       WAIT: in diag4_is_C2 for W_1:
       R0 = (alpha^-1 A^dag)(alpha A)^dag = alpha^-2 A^{-2}
       R2 = ((beta/gamma) B C^dag)((gamma/beta) C B^dag)^dag = (beta/gamma)^2 (B C^dag)^2!
       We need R0 and R2 to differ ONLY by +-1, AND their product ratio across X_c1 and X_c0 to be +-1!
       So we only need alpha, beta, gamma in <zeta_8> (actually alpha in {1, zeta_8, i, zeta_8^3},
       beta in {1, zeta_8, i, zeta_8^3}, gamma in {1, zeta_8, i, zeta_8^3})!
       Let's test ALL 16*16*16 Pauli offsets for violation #0 first (with alpha, beta, gamma in {1, zeta_8, i, zeta_8^3})!
       Wait: 4096 * 64 = 262,144 checks — with our fast 4x4 block checker, let's check first ALL 16^3 Pauli offsets
       at alpha=beta=gamma=1, then check phase tuning if needed! */
    double complex phs[4] = {1.0, cexp(I*PI/4.0), I, cexp(3*I*PI/4.0)};
    int hits = 0;

    /* Even smarter: notice W_1's target-Pauli condition (for all g_t in P_2) ONLY depends on P_A, P_B, P_C
       and is 100% INDEPENDENT of scalar phases alpha, beta, gamma!!
       Let's filter (P_A, P_B, P_C) by the target-Pauli condition first — it's 100x faster! */
    for (int vi = 0; vi < nviol && hits < 3; vi++) {
        Mat4 A0 = REP[viol_a[vi]], B0 = REP[viol_b[vi]], C0 = REP[viol_c[vi]];
        int pass_targ = 0;
        for (int pa = 0; pa < 16 && hits < 3; pa++) {
            Mat4 A = mul_pauli_left(&A0, pa & 3, pa >> 2);
            Mat4 Ad = dag4(&A);
            for (int pb = 0; pb < 16 && hits < 3; pb++) {
                Mat4 B = mul_pauli_left(&B0, pb & 3, pb >> 2);
                Mat4 Bd = dag4(&B);
                for (int pc = 0; pc < 16 && hits < 3; pc++) {
                    Mat4 C = mul_pauli_left(&C0, pc & 3, pc >> 2);
                    Mat4 Cd = dag4(&C);
                    /* Check target-Pauli condition of W_1: (A, Ad, C*Bd, B*Cd) */
                    Mat4 CBd = mul4(&C, &Bd), BCd = mul4(&B, &Cd);
                    Mat4 CAd = mul4(&C, &Ad), ACd = mul4(&A, &Cd);
                    int ok_t = 1;
                    int gz[4] = {1, 0, 2, 0}, gx[4] = {0, 1, 0, 2};
                    const Mat4 *K1[4] = {&A, &Ad, &CBd, &BCd};
                    const Mat4 *K0[4] = {&B, &CAd, &Bd, &ACd};
                    for (int g = 0; g < 4 && ok_t; g++) {
                        Mat4 Q1[4], Q0[4];
                        for (int b = 0; b < 4; b++) {
                            conj_pauli_gen(2, &K1[b]->m[0][0], gz[g], gx[g], &Q1[b].m[0][0]);
                            conj_pauli_gen(2, &K0[b]->m[0][0], gz[g], gx[g], &Q0[b].m[0][0]);
                        }
                        if (!diag4_is_C2(&Q1[0], &Q1[1], &Q1[2], &Q1[3])) ok_t = 0;
                        if (ok_t && !diag4_is_C2(&Q0[0], &Q0[1], &Q0[2], &Q0[3])) ok_t = 0;
                    }
                    if (!ok_t) continue;
                    pass_targ++;
                    /* Now try all 64 scalar phase triples (alpha, beta, gamma) in {1, z8, i, z8^3}^3! */
                    for (int sa = 0; sa < 4 && hits < 3; sa++) {
                        Mat4 As = scale4(&A, phs[sa]); Mat4 Asd = dag4(&As);
                        for (int sb = 0; sb < 4 && hits < 3; sb++) {
                            Mat4 Bs = scale4(&B, phs[sb]); Mat4 Bsd = dag4(&Bs);
                            for (int sc = 0; sc < 4 && hits < 3; sc++) {
                                Mat4 Cs = scale4(&C, phs[sc]); Mat4 Csd = dag4(&Cs);
                                Mat4 sCBd = mul4(&Cs, &Bsd), sBCd = mul4(&Bs, &Csd);
                                if (!mux2_W_is_C3(&As, &Asd, &sCBd, &sBCd)) continue;
                                Mat4 sCAd = mul4(&Cs, &Asd), sACd = mul4(&As, &Csd);
                                if (!mux2_W_is_C3(&Bs, &sCAd, &Bsd, &sACd)) continue;

                                /* DOUBLE-CHECK ON FULL 16x16 MATRIX WITH ZERO SHORTCUTS!! */
                                Mat4 ID = {{{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}}};
                                double complex V[256];
                                memset(V, 0, sizeof(V));
                                const Mat4 *blk[4] = {&ID, &As, &Bs, &Cs};
                                for (int b = 0; b < 4; b++)
                                    for (int r = 0; r < 4; r++)
                                        for (int c = 0; c < 4; c++)
                                            V[(4*b + r)*16 + (4*b + c)] = blk[b]->m[r][c];
                                double complex T[256];
                                int full_ok = 1;
                                for (int q = 0; q < 4 && full_ok; q++) {
                                    conj_pauli_gen(4, V, 1<<q, 0, T); if (!is_C3_gen(4, T)) full_ok = 0;
                                    conj_pauli_gen(4, V, 0, 1<<q, T); if (!is_C3_gen(4, T)) full_ok = 0;
                                }
                                conj_pauli_gen(4, V, 0, 12, T);
                                int w01_fail = !is_C3_gen(4, T);
                                if (full_ok && w01_fail) {
                                    hits++;
                                    printf("\n=========================================================\n");
                                    printf("!!! JACKPOT: EXACT 4-QUBIT (16x16) COUNTEREXAMPLE AT k=3 !!!\n");
                                    printf("vi=%d (a=%d b=%d c=%d) pa=%d pb=%d pc=%d sa=%d sb=%d sc=%d\n",
                                           vi, viol_a[vi], viol_b[vi], viol_c[vi], pa, pb, pc, sa, sb, sc);
                                    printf("ALL 8 GENERATORS VERIFIED IN C_3(4), AND V (X_2 X_3) V^dag NOT IN C_3(4)!\n");
                                    const char *bn[3] = {"A (M01)", "B (M10)", "C (M11)"};
                                    const Mat4 *bm[3] = {&As, &Bs, &Cs};
                                    for (int bi = 0; bi < 3; bi++) {
                                        printf("  %s:\n", bn[bi]);
                                        for (int r = 0; r < 4; r++) {
                                            printf("    ");
                                            for (int c = 0; c < 4; c++)
                                                printf("(%+.5f%+.5fi) ", creal(bm[bi]->m[r][c]), cimag(bm[bi]->m[r][c]));
                                            printf("\n");
                                        }
                                    }
                                    printf("=========================================================\n");
                                }
                            }
                        }
                    }
                }
            }
        }
        if (vi < 5) printf("  vi=%d: pass_targ=%d/4096, hits=%d\n", vi, pass_targ, hits);
    }
    printf("Done scanning %d symplectic violations. Total FULL 16x16 COUNTEREXAMPLES: %d\n", nviol, hits);
    return 0;
}

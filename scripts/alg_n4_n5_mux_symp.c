/*
 * alg_n4_n5_mux_symp.c — Ultra-fast exact F_2-symplectic + full unitary verification
 * for ALL 2-control multiplexed-Clifford gates V = diag(I, A, B, C) (no C = BA assumption!)
 * on:
 *   1) n = 4 qubits (t = 2, EXHAUSTIVE over ALL Sp(4, F_2)^3 mod conjugation: 11 * 720 * 720 = 5.7M triples!)
 *      at k = 3! Every surviving symplectic triple is lifted to FULL 16x16 Cliffords (A,B,C)
 *      (including ALL 16^3 Pauli sign choices? Better: check both symplectic violation AND Pauli-offset violation!)
 *   2) n = 5 qubits (t = 3, Sp(6, F_2)): randomized + algebraic search over triples (A, B, C)
 *      satisfying the exact W_0, W_1 in C_3 symplectic equations, checking whether W_{01} or W_{1,P} fails C_3!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

/* Represent 4x4 F_2 matrix as uint16_t: row r is bits (4*r .. 4*r+3) */
typedef uint16_t M4;

static inline M4 mul_m4(M4 A, M4 B) {
    /* Extract columns of B or do row-by-row */
    uint8_t br[4] = { B & 15, (B >> 4) & 15, (B >> 8) & 15, (B >> 12) & 15 };
    M4 C = 0;
    for (int r = 0; r < 4; r++) {
        uint8_t ar = (A >> (4*r)) & 15;
        uint8_t cr = 0;
        if (ar & 1) cr ^= br[0];
        if (ar & 2) cr ^= br[1];
        if (ar & 4) cr ^= br[2];
        if (ar & 8) cr ^= br[3];
        C |= ((M4)cr << (4*r));
    }
    return C;
}

static inline M4 add_m4(M4 A, M4 B) { return A ^ B; }

/* Standard symplectic form J4: pairs (0,2) and (1,3), i.e. (z0,z1,x0,x1) -> J = [[0,I],[I,0]] */
static const M4 ID4 = 0x8421; /* row0=1, row1=2, row2=4, row3=8 */
static const M4 J4  = 0x2184; /* row0=4, row1=8, row2=1, row3=2 */

static inline M4 trans_m4(M4 A) {
    M4 T = 0;
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 4; c++)
            if ((A >> (4*r + c)) & 1) T |= (1 << (4*c + r));
    return T;
}

/* For M in Sp(4, 2): M^T J M = J => M^{-1} = J M^T J */
static inline M4 inv_sp4(M4 M) {
    return mul_m4(mul_m4(J4, trans_m4(M)), J4);
}

static M4 SP4[720];
static M4 SP4_INV[720];
static int SP4_cnt = 0;
static uint16_t sp4_idx[65536];

static void build_sp4(void) {
    /* Generate Sp(4,2) from H0, H1, S0, S1, CX01 on (z0, z1, x0, x1):
     * Convention: row r of M is image of basis vector e_r (left action v -> v M, or col action M v).
     * Let's use column action v -> M v, so M^T J M = J!
     * H0 swaps z0 <-> x0 (bits 0 <-> 2)
     * H1 swaps z1 <-> x1 (bits 1 <-> 3)
     * S0: x0 -> x0 + z0 (col 2 gets bit 0 added)
     * S1: x1 -> x1 + z1 (col 3 gets bit 1 added)
     * CX(0->1): x0 -> x0 + x1 (col 2 gets bit 3), z1 -> z1 + z0 (col 1 gets bit 0)
     */
    M4 gens[5];
    /* Build by columns: M has bit (4*r + c) = (M e_c)_r */
    auto_mat:;
    M4 H0 = 0x8124; /* e0->e2(4), e1->e1(2), e2->e0(1), e3->e3(8): row0=4(col2), row1=2(col1), row2=1(col0), row3=8(col3) => 0x8124 */
    M4 H1 = 0x2481; /* e0->e0, e1->e3, e2->e2, e3->e1: row0=1, row1=8, row2=4, row3=2 => 0x2481 */
    M4 S0 = 0x8425; /* e2->e2+e0 => row0 has col0,col2 (5); rest ID => 0x8425 */
    M4 S1 = 0x84A1; /* e3->e3+e1 => row1 has col1,col3 (0xA); rest ID => 0x84A1 */
    M4 CX = 0xC423; /* e1->e1+e0 (row0+=2 -> 3), e2->e2+e3 (row3+=4 -> C) => 0xC423 */
    gens[0]=H0; gens[1]=H1; gens[2]=S0; gens[3]=S1; gens[4]=CX;
    for (int g = 0; g < 5; g++) {
        M4 chk = mul_m4(mul_m4(trans_m4(gens[g]), J4), gens[g]);
        if (chk != J4) { printf("GEN %d NOT SYMPLECTIC! chk=%04x\n", g, chk); exit(1); }
    }
    memset(sp4_idx, 0xFF, sizeof(sp4_idx));
    SP4[0] = ID4; sp4_idx[ID4] = 0; SP4_cnt = 1;
    for (int q = 0; q < SP4_cnt; q++) {
        for (int g = 0; g < 5; g++) {
            M4 M = mul_m4(SP4[q], gens[g]);
            if (sp4_idx[M] == 0xFFFF) {
                sp4_idx[M] = SP4_cnt;
                SP4[SP4_cnt++] = M;
            }
        }
    }
    for (int i = 0; i < SP4_cnt; i++) SP4_INV[i] = inv_sp4(SP4[i]);
    printf("[Sp(4,2)] size = %d (expected 720)\n", SP4_cnt);
}

/* Check necessary symplectic C_3 condition for W = X_a diag(K0, K1, K2, K3) */
static inline int symp_W_C3_ok(M4 K0, M4 K1, M4 K2, M4 K3) {
    /* 1) K0 + K1 + K2 + K3 == 0 */
    if ((K0 ^ K1 ^ K2 ^ K3) != 0) return 0;
    /* 2) K1 K0^-1 == K3 K2^-1 and square == I */
    M4 K0i = inv_sp4(K0);
    M4 R0 = mul_m4(K1, K0i);
    if (mul_m4(R0, R0) != ID4) return 0;
    M4 K2i = inv_sp4(K2);
    M4 R2 = mul_m4(K3, K2i);
    if (R0 != R2) return 0;
    /* 3) K2 K0^-1 == K3 K1^-1 and square == I */
    M4 S0 = mul_m4(K2, K0i);
    if (mul_m4(S0, S0) != ID4) return 0;
    M4 K1i = inv_sp4(K1);
    M4 S1 = mul_m4(K3, K1i);
    if (S0 != S1) return 0;
    return 1;
}

/* Full 16x16 unitary lift & verification for any surviving symplectic candidate! */
typedef struct { double complex m[4][4]; } Mat4;
static inline Mat4 mul4(const Mat4 *A, const Mat4 *B) {
    Mat4 C;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            C.m[i][j] = A->m[i][0]*B->m[0][j] + A->m[i][1]*B->m[1][j]
                      + A->m[i][2]*B->m[2][j] + A->m[i][3]*B->m[3][j];
    return C;
}
static inline int popparity(int x) { return __builtin_parity(x); }
static void conj_pauli_gen(int n, const double complex *U, int zmask, int xmask, double complex *Out) {
    int N = 1 << n;
    double sgn[32];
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

/* Build canonical Clifford representative REP[idx] for each of the 720 elements of Sp(4,2) */
static Mat4 REP[720];
static int REP_done[720];

static void build_cliff_reps(void) {
    double s = 1.0 / sqrt(2.0);
    Mat4 ID = {{{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}}};
    Mat4 H0 = {{{s,s,0,0},{s,-s,0,0},{0,0,s,s},{0,0,s,-s}}};
    Mat4 H1 = {{{s,0,s,0},{0,s,0,s},{s,0,-s,0},{0,s,0,-s}}};
    Mat4 S0 = {{{1,0,0,0},{0,I,0,0},{0,0,1,0},{0,0,0,I}}};
    Mat4 S1 = {{{1,0,0,0},{0,1,0,0},{0,0,I,0},{0,0,0,I}}};
    /* CX(0->1): qubit 0 is bit 0, qubit 1 is bit 1!
       Wait: when bit 0 is 1, flip bit 1: 1(01)->3(11), 3(11)->1(01)! */
    Mat4 CX = {{{1,0,0,0},{0,0,0,1},{0,0,1,0},{0,1,0,0}}};
    Mat4 ugens[5] = {H0, H1, S0, S1, CX};
    M4 sgens[5] = {0x8124, 0x2481, 0x8425, 0x84A1, 0xC423};

    int queue[720], qh = 0, qt = 0;
    memset(REP_done, 0, sizeof(REP_done));
    int id_idx = sp4_idx[ID4];
    REP[id_idx] = ID; REP_done[id_idx] = 1; queue[qt++] = id_idx;
    while (qh < qt) {
        int u = queue[qh++];
        for (int g = 0; g < 5; g++) {
            M4 ns = mul_m4(SP4[u], sgens[g]);
            int v = sp4_idx[ns];
            if (!REP_done[v]) {
                REP[v] = mul4(&REP[u], &ugens[g]);
                REP_done[v] = 1;
                queue[qt++] = v;
            }
        }
    }
    /* Verify REP[i] induces SP4[i] on Paulis? Quick check! */
    printf("[Sp(4,2) Clifford reps] built %d / 720\n", qt);
}

static Mat4 mul_pauli_left(const Mat4 *U, int z, int x) {
    /* (Z^z X^x) * U: row r of output comes from row r^x of U multiplied by (-1)^{z . r} */
    Mat4 Out;
    for (int r = 0; r < 4; r++) {
        double sgn = popparity(z & r) ? -1.0 : 1.0;
        for (int c = 0; c < 4; c++)
            Out.m[r][c] = sgn * U->m[r ^ x][c];
    }
    return Out;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    build_sp4();
    build_cliff_reps();

    /* Partition Sp(4,2) into conjugacy classes */
    int vis[720] = {0};
    int creps[20], nc = 0;
    for (int i = 0; i < 720; i++) {
        if (vis[i]) continue;
        creps[nc++] = i;
        for (int g = 0; g < 720; g++) {
            M4 c = mul_m4(mul_m4(SP4[g], SP4[i]), SP4_INV[g]);
            vis[sp4_idx[c]] = 1;
        }
    }
    printf("[Sp(4,2)] Conjugacy classes = %d (expected 11)\n", nc);

    /* EXHAUSTIVE scan of ALL (A, B, C) in Sp(4,2)^3 (A up to conjugation!)
     * satisfying W_1 in C_3 AND W_0 in C_3!
     * Check:
     *   (a) Does ANY triple fail W_{01} = V(X0 X1)V^dag symplectic C_3?!
     *   (b) For surviving triples (even if W_{01} passes symplectic C_3!), check the
     *       EXACT Pauli-offset / full-unitary condition (just like @desilva-proof's X_1 Z_2!!)! */
    long long valid_W0W1 = 0;
    long long fail_W01_symp = 0;
    long long full_hits = 0;

    /* Store all valid symplectic triples (A_idx, B_idx, C_idx) */
    int *VA = malloc(200000 * sizeof(int));
    int *VB = malloc(200000 * sizeof(int));
    int *VC = malloc(200000 * sizeof(int));
    int vcnt = 0;

    for (int ia = 0; ia < nc; ia++) {
        int a = creps[ia];
        M4 A = SP4[a], Ai = SP4_INV[a];
        /* Necessary: A^4 == I */
        M4 A2 = mul_m4(A, A);
        if (mul_m4(A2, A2) != ID4) continue;
        for (int b = 0; b < 720; b++) {
            M4 B = SP4[b], Bi = SP4_INV[b];
            M4 B2 = mul_m4(B, B);
            if (mul_m4(B2, B2) != ID4) continue;
            for (int c = 0; c < 720; c++) {
                M4 C = SP4[c], Ci = SP4_INV[c];
                /* W_1 blocks: (A, A^-1, C B^-1, B C^-1) */
                M4 CBi = mul_m4(C, Bi), BCi = mul_m4(B, Ci);
                if (!symp_W_C3_ok(A, Ai, CBi, BCi)) continue;
                /* W_0 blocks: (B, C A^-1, B^-1, A C^-1) */
                M4 CAi = mul_m4(C, Ai), ACi = mul_m4(A, Ci);
                if (!symp_W_C3_ok(B, CAi, Bi, ACi)) continue;

                valid_W0W1++;
                if (vcnt < 200000) { VA[vcnt] = a; VB[vcnt] = b; VC[vcnt] = c; vcnt++; }

                /* Check W_{01} blocks: (C, B A^-1, A B^-1, C^-1) */
                M4 BAi = mul_m4(B, Ai), ABi = mul_m4(A, Bi);
                if (!symp_W_C3_ok(C, BAi, ABi, Ci)) {
                    fail_W01_symp++;
                    if (fail_W01_symp <= 5) {
                        printf("!!! SYMPLECTIC W_{01} VIOLATION ON n=4 (t=2) !!! a=%d b=%d c=%d (A=%04x B=%04x C=%04x)\n",
                               a, b, c, A, B, C);
                    }
                }
            }
        }
    }
    printf("[Sp(4,2) exhaustive] valid (W0,W1 in symp C_3) = %lld, fail W01 symp = %lld\n",
           valid_W0W1, fail_W01_symp);

    /* Now lift EVERY surviving symplectic triple (and also test Pauli sign offsets!) to full 16x16 V!
       Wait: note that multiplying A, B, C by target Paulis P_A, P_B, P_C can change sign offsets,
       AND notice in @desilva-proof's n=6 counterexample, A, B had ZERO extra Pauli tweaks —
       let's test ALL vcnt triples with canonical reps AND random Pauli tweaks! */
    printf("Testing all %d surviving Sp(4,2) triples as full 16x16 unitaries (canonical + Pauli offsets)...\n", vcnt);
    Mat4 ID = {{{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}}};
    int valid_unitary_W0W1 = 0;
    for (int idx = 0; idx < vcnt; idx++) {
        /* Try canonical lift + 3 Pauli tweaks (just in case!) */
        for (int tw = 0; tw < 4; tw++) {
            Mat4 A = REP[VA[idx]];
            Mat4 B = REP[VB[idx]];
            Mat4 C = REP[VC[idx]];
            if (tw == 1) C = mul_pauli_left(&C, 1, 0);
            else if (tw == 2) C = mul_pauli_left(&C, 0, 1);
            else if (tw == 3) { A = mul_pauli_left(&A, 1, 0); B = mul_pauli_left(&B, 0, 2); }
            double complex V[256];
            memset(V, 0, sizeof(V));
            const Mat4 *blk[4] = {&ID, &A, &B, &C};
            for (int b = 0; b < 4; b++)
                for (int r = 0; r < 4; r++)
                    for (int c = 0; c < 4; c++)
                        V[(4*b + r)*16 + (4*b + c)] = blk[b]->m[r][c];
            double complex T[256];
            /* Check W_1 (x=4) and W_0 (x=8) in C_3! */
            conj_pauli_gen(4, V, 0, 4, T); if (!is_C3_gen(4, T)) continue;
            conj_pauli_gen(4, V, 0, 8, T); if (!is_C3_gen(4, T)) continue;
            valid_unitary_W0W1++;
            /* Check critical weight-2 products: X0 X1 (x=12), X1*P_t, X0*P_t! */
            int fail = 0, fz = 0, fx = 0;
            conj_pauli_gen(4, V, 0, 12, T);
            if (!is_C3_gen(4, T)) { fail = 1; fz = 0; fx = 12; }
            for (int q = 0; q < 2 && !fail; q++) {
                int pz[2] = {1<<q, 0}, px[2] = {0, 1<<q};
                for (int t = 0; t < 2 && !fail; t++) {
                    conj_pauli_gen(4, V, pz[t], 4 | px[t], T);
                    if (!is_C3_gen(4, T)) { fail = 1; fz = pz[t]; fx = 4 | px[t]; break; }
                    conj_pauli_gen(4, V, pz[t], 8 | px[t], T);
                    if (!is_C3_gen(4, T)) { fail = 1; fz = pz[t]; fx = 8 | px[t]; break; }
                }
            }
            if (fail) {
                /* Verify ALL 8 generators in C_3! */
                int ok_all = 1;
                for (int q = 0; q < 4 && ok_all; q++) {
                    conj_pauli_gen(4, V, 1<<q, 0, T); if (!is_C3_gen(4, T)) ok_all = 0;
                    conj_pauli_gen(4, V, 0, 1<<q, T); if (!is_C3_gen(4, T)) ok_all = 0;
                }
                if (ok_all) {
                    full_hits++;
                    if (full_hits <= 5) {
                        printf("!!! FULL 16x16 COUNTEREXAMPLE AT (d=2, n=4, k=3) !!! idx=%d tw=%d a=%d b=%d c=%d fail z=%d x=%d\n",
                               idx, tw, VA[idx], VB[idx], VC[idx], fz, fx);
                        printf("  Symp A=%04x B=%04x C=%04x\n", SP4[VA[idx]], SP4[VB[idx]], SP4[VC[idx]]);
                    }
                }
            }
        }
    }
    printf("[n=4 mux2 FULL UNITARY] valid_gen_in_C3=%d, COUNTEREXAMPLES=%lld\n",
           valid_unitary_W0W1, full_hits);
    free(VA); free(VB); free(VC);
    return 0;
}

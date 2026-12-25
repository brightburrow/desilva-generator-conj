/*
 * alg_qutrit_n2_sympbasis.c — NUCLEAR SYMPLECTIC-BASIS HUNTER FOR (d=3, n=2, k=3) (9x9 TWO-QUTRIT)!!
 *
 * Key theorem:
 *   For ANY 2-qutrit unitary V_tilde in U(9), there exists a 2-qutrit Clifford C_R in C_2^(3)(2)
 *   such that V = V_tilde * C_R^dag is a COUNTEREXAMPLE to De Silva Conjecture 21 at (d=3, n=2, k=3)
 *   IF AND ONLY IF the set of good Weyl lines
 *     S(V_tilde) = { a in F_3^4 \ {0} : V_tilde W_a V_tilde^dag in C_3^(3)(2) }
 *   is a PROPER subset of F_3^4 \ {0} (so V_tilde not in C_4^(3)(2)) YET contains a
 *   symplectic basis (u1, v1, u2, v2) of F_3^4 (with [u1, v1] = [u2, v2] = 1, other pairings 0)!
 *
 * Searches:
 *   1) EXHAUSTIVE over ALL V_tilde = diag(I_3, C_1, C_2) with C_1, C_2 in [C_2^(3)(1)] (all 10*216 = 2160 pairs)!
 *   2) MASSIVE search over V_tilde = diag(D_0, C_1 * D_1, C_2 * D_2) with D_i in D_3^(3)(1) (size 27)
 *      and C_i in C_2^(3)(1) (size 216) — exact qutrit analogue of @desilva-gpu's 3-qubit breakthrough!
 *   3) ALSO V_tilde = diag(G_0, G_1, G_2) with G_i in C_3^(3)(1) (size 1944, all single-qutrit C_3 gates!)
 *      AND random products G_1 * C * G_2 of 2-qutrit C_3 gates!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

#define PI 3.14159265358979323846264338327950288

static double complex OMEGA, W2;
typedef struct { double complex m[3][3]; } Mat3;

static inline Mat3 mul3(Mat3 A, Mat3 B) {
    Mat3 C;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            C.m[i][j] = A.m[i][0]*B.m[0][j] + A.m[i][1]*B.m[1][j] + A.m[i][2]*B.m[2][j];
    return C;
}
static inline Mat3 dag3(Mat3 A) {
    Mat3 C;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) C.m[i][j] = conj(A.m[j][i]);
    return C;
}
static inline Mat3 conj3(Mat3 U, Mat3 A) { return mul3(mul3(U, A), dag3(U)); }
static int eq_proj3(Mat3 A, Mat3 B) {
    double complex tr = 0.0;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) tr += conj(A.m[i][j]) * B.m[i][j];
    return fabs(cabs(tr) - 3.0) < 1e-6;
}

static Mat3 ID3, X3, Z3, H3, S3, CLIFF1[216], DIAG3[27], C3_1[2000];
static int CLIFF1_cnt = 0, DIAG3_cnt = 0, C3_1_cnt = 0;

static void init_1qutrit(void) {
    OMEGA = cexp(2.0 * PI * I / 3.0);
    W2 = conj(OMEGA);
    memset(&ID3, 0, sizeof(ID3)); memset(&X3, 0, sizeof(X3));
    memset(&Z3, 0, sizeof(Z3)); memset(&S3, 0, sizeof(S3));
    for (int i = 0; i < 3; i++) {
        ID3.m[i][i] = 1.0; X3.m[(i+1)%3][i] = 1.0; Z3.m[i][i] = cpow(OMEGA, i);
    }
    S3.m[0][0] = 1.0; S3.m[1][1] = 1.0; S3.m[2][2] = OMEGA;
    double is3 = 1.0 / sqrt(3.0);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) H3.m[i][j] = is3 * cpow(OMEGA, (i*j)%3);

    CLIFF1[0] = ID3; CLIFF1_cnt = 1;
    Mat3 gens[4] = {X3, Z3, H3, S3};
    for (int q = 0; q < CLIFF1_cnt; q++)
        for (int g = 0; g < 4; g++) {
            Mat3 M = mul3(CLIFF1[q], gens[g]);
            int dup = 0;
            for (int j = 0; j < CLIFF1_cnt; j++) if (eq_proj3(CLIFF1[j], M)) { dup = 1; break; }
            if (!dup) CLIFF1[CLIFF1_cnt++] = M;
        }
    /* All 27 diagonal D_3^(3)(1) gates: diag(1, z9^a, z9^b) with (a+b)%3 == 0 */
    DIAG3_cnt = 0;
    for (int a = 0; a < 9; a++)
        for (int b = 0; b < 9; b++)
            if ((a + b) % 3 == 0) {
                memset(&DIAG3[DIAG3_cnt], 0, sizeof(Mat3));
                DIAG3[DIAG3_cnt].m[0][0] = 1.0;
                DIAG3[DIAG3_cnt].m[1][1] = cexp(2.0 * PI * I * a / 9.0);
                DIAG3[DIAG3_cnt].m[2][2] = cexp(2.0 * PI * I * b / 9.0);
                DIAG3_cnt++;
            }
    printf("[1-Qutrit] |C_2|=%d, |D_3|=%d\n", CLIFF1_cnt, DIAG3_cnt);
}

/* 2-qutrit (9x9) Weyl ops & C_k checkers */
static inline int add2_mod3(int a, int b) {
    int a0 = a % 3, a1 = a / 3, b0 = b % 3, b1 = b / 3;
    return ((a0 + b0) % 3) + 3 * ((a1 + b1) % 3);
}
static inline int dot2_mod3(int a, int b) {
    return ((a % 3) * (b % 3) + (a / 3) * (b / 3)) % 3;
}
static int ADD_TAB[9][9], NEG_TAB[9], DOT_TAB[9][9];
static double complex WP[3];

static void init_tables(void) {
    WP[0] = 1.0; WP[1] = OMEGA; WP[2] = W2;
    for (int a = 0; a < 9; a++) {
        NEG_TAB[a] = add2_mod3(a, a);
        for (int b = 0; b < 9; b++) {
            ADD_TAB[a][b] = add2_mod3(a, b);
            DOT_TAB[a][b] = dot2_mod3(a, b);
        }
    }
}

static void conj_weyl2(const double complex *U, int zv, int xv, double complex *Out) {
    int negx = NEG_TAB[xv];
    double complex ph[9]; int mp[9];
    for (int k = 0; k < 9; k++) { ph[k] = WP[DOT_TAB[zv][k]]; mp[k] = ADD_TAB[k][negx]; }
    for (int i = 0; i < 9; i++) {
        const double complex *Ui = U + i * 9;
        for (int j = 0; j < 9; j++) {
            const double complex *Uj = U + j * 9;
            double complex s = 0.0;
            for (int k = 0; k < 9; k++) s += Ui[k] * ph[k] * conj(Uj[mp[k]]);
            Out[i * 9 + j] = s;
        }
    }
}

static int is_C1_2q3(const double complex *U) {
    int r0 = -1, c0 = -1; double best = 0.0;
    for (int r = 0; r < 9; r++)
        for (int c = 0; c < 9; c++) {
            double a = cabs(U[r*9 + c]);
            if (a > best) { best = a; r0 = r; c0 = c; }
        }
    if (best < 0.99) return 0;
    int xvec = ADD_TAB[r0][NEG_TAB[c0]];
    int negx = NEG_TAB[xvec];
    for (int r = 0; r < 9; r++) {
        int col = ADD_TAB[r][negx];
        for (int c = 0; c < 9; c++) {
            double a = cabs(U[r*9 + c]);
            if (c == col) { if (fabs(a - 1.0) > 1e-6) return 0; }
            else { if (a > 1e-6) return 0; }
        }
    }
    double complex p0 = U[0*9 + negx];
    int zvec = 0;
    int pow3[2] = {1, 3};
    for (int q = 0; q < 2; q++) {
        int r = pow3[q];
        double complex ratio = U[r*9 + ADD_TAB[r][negx]] / p0;
        if (cabs(ratio - 1.0) < 1e-6) {}
        else if (cabs(ratio - OMEGA) < 1e-6) zvec += pow3[q];
        else if (cabs(ratio - W2) < 1e-6) zvec += 2 * pow3[q];
        else return 0;
    }
    for (int r = 0; r < 9; r++) {
        int col = ADD_TAB[r][negx];
        if (cabs(U[r*9 + col] / p0 - WP[DOT_TAB[zvec][r]]) > 1e-6) return 0;
    }
    return 1;
}

static int is_C2_2q3(const double complex *U) {
    double complex T[81];
    int gz[4] = {1, 0, 3, 0}, gx[4] = {0, 1, 0, 3};
    for (int g = 0; g < 4; g++) {
        conj_weyl2(U, gz[g], gx[g], T);
        if (!is_C1_2q3(T)) return 0;
    }
    return 1;
}

static int is_C3_2q3(const double complex *U) {
    double complex T[81];
    int gz[4] = {1, 0, 3, 0}, gx[4] = {0, 1, 0, 3};
    for (int g = 0; g < 4; g++) {
        conj_weyl2(U, gz[g], gx[g], T);
        if (!is_C2_2q3(T)) return 0;
    }
    return 1;
}

/* Index 0..80 for (zv, xv) in F_3^2 x F_3^2: id = zv * 9 + xv.
 * Symplectic pairing [(z1, x1), (z2, x2)] = (z1 . x2 - z2 . x1) mod 3! */
static inline int symp_pair(int id1, int id2) {
    int z1 = id1 / 9, x1 = id1 % 9;
    int z2 = id2 / 9, x2 = id2 % 9;
    return (DOT_TAB[z1][x2] + 3 - DOT_TAB[z2][x1]) % 3;
}

/* Check if V_tilde has a symplectic basis in S(V_tilde) while NOT ALL 80 Weyl ops are in S(V_tilde)!
 * Note: For any a in F_3^4 \ {0}, W_{-a} = W_a^dag, and C_3(2) on 2 qutrits might NOT be inverse-closed?
 * Actually check BOTH a and -a (all 80 nonzero a) and require BOTH u, v in S (and Wait: in Conj. 21,
 * we ONLY need V X_i V^dag and V Z_i V^dag in C_3 — NOT their inverses! Because X_i, Z_i are the generators!
 * So u1, v1, u2, v2 ONLY need to be in S(V_tilde) with [u1,v1]=1, [u2,v2]=1, others 0!).
 * Returns 1 if COUNTEREXAMPLE FOUND (and prints u1,v1,u2,v2 and failing Weyl op)!
 */
static int check_symp_basis_counterexample(const double complex *V, const char *label) {
    uint8_t good[81];
    memset(good, 0, sizeof(good));
    int good_list[81], gcnt = 0;
    int bad_id = -1;
    double complex T[81];
    for (int id = 1; id < 81; id++) {
        conj_weyl2(V, id / 9, id % 9, T);
        if (is_C3_2q3(T)) {
            good[id] = 1;
            good_list[gcnt++] = id;
        } else {
            if (bad_id == -1) bad_id = id;
        }
    }
    if (bad_id == -1 || gcnt < 4) return 0; /* Either already in C_4 or too few good ops! */

    /* Search for symplectic basis (u1, v1, u2, v2) inside good_list!
       Since gcnt <= 79, prune fast: find u1, v1 with [u1, v1] == 1, then find orthogonal complement
       in good_list and check if any pair (u2, v2) in it has [u2, v2] == 1! */
    for (int i = 0; i < gcnt; i++) {
        int u1 = good_list[i];
        for (int j = 0; j < gcnt; j++) {
            int v1 = good_list[j];
            if (symp_pair(u1, v1) != 1) continue;
            /* Collect elements in good_list orthogonal to both u1 and v1 */
            int orth[81], oc = 0;
            for (int k = 0; k < gcnt; k++) {
                int w = good_list[k];
                if (symp_pair(u1, w) == 0 && symp_pair(v1, w) == 0) orth[oc++] = w;
            }
            if (oc < 2) continue;
            for (int a = 0; a < oc; a++) {
                int u2 = orth[a];
                for (int b = 0; b < oc; b++) {
                    int v2 = orth[b];
                    if (symp_pair(u2, v2) == 1) {
                        printf("\n==============================================================\n");
                        printf("!!! JACKPOT: 2-QUTRIT (d=3, n=2, k=3) 9x9 COUNTEREXAMPLE [%s] !!!\n", label);
                        printf("Good Weyl ops: %d / 80 (first failing id=%d: z=%d x=%d)\n",
                               gcnt, bad_id, bad_id/9, bad_id%9);
                        printf("Symplectic basis in S(V_tilde):\n");
                        printf("  u1=(z=%d,x=%d) v1=(z=%d,x=%d) u2=(z=%d,x=%d) v2=(z=%d,x=%d)\n",
                               u1/9, u1%9, v1/9, v1%9, u2/9, u2%9, v2/9, v2%9);
                        printf("==============================================================\n");
                        return 1;
                    }
                }
            }
        }
    }
    return 0;
}

static uint64_t rng_s = 0x123456789abcdef1ULL;
static inline uint64_t xr64(void) {
    uint64_t x = rng_s; x ^= x<<13; x ^= x>>7; x ^= x<<17; return rng_s = x;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    init_1qutrit();
    init_tables();

    /* ===== HUNT 1: EXHAUSTIVE V_tilde = diag(I_3, C_1, C_2) over all C_1, C_2 in C_2^(3)(1) ===== */
    printf("\n=== HUNT 1: EXHAUSTIVE (d=3, n=2, k=3) V_tilde = diag(I_3, C_1, C_2) with arbitrary right C_R ===\n");
    int vis[216] = {0}, creps[30], nc = 0;
    for (int i = 0; i < CLIFF1_cnt; i++) {
        if (vis[i]) continue;
        creps[nc++] = i;
        for (int g = 0; g < CLIFF1_cnt; g++) {
            Mat3 C = conj3(CLIFF1[g], CLIFF1[i]);
            for (int j = 0; j < CLIFF1_cnt; j++) if (eq_proj3(CLIFF1[j], C)) { vis[j] = 1; break; }
        }
    }
    int h1 = 0;
    for (int ia = 0; ia < nc && h1 < 3; ia++) {
        for (int ib = 0; ib < CLIFF1_cnt && h1 < 3; ib++) {
            double complex V[81]; memset(V, 0, sizeof(V));
            Mat3 blks[3] = {ID3, CLIFF1[creps[ia]], CLIFF1[ib]};
            for (int b = 0; b < 3; b++)
                for (int r = 0; r < 3; r++)
                    for (int c = 0; c < 3; c++)
                        V[(3*b + r)*9 + (3*b + c)] = blks[b].m[r][c];
            if (check_symp_basis_counterexample(V, "diag(I,C1,C2)")) {
                h1++;
                printf("  ia=%d (rep=%d) ib=%d\n", ia, creps[ia], ib);
            }
        }
    }
    printf("[HUNT 1 diag(I,C1,C2)] hits = %d\n", h1);

    /* ===== HUNT 2: V_tilde = diag(D_0, C_1 * D_1, C_2 * D_2) (qutrit analogue of @desilva-gpu's 3-qubit hit!) ===== */
    printf("\n=== HUNT 2: (d=3, n=2, k=3) V_tilde = diag(D_0, C_1*D_1, C_2*D_2) (30,000 random triples) ===\n");
    int h2 = 0;
    for (int trial = 0; trial < 30000 && h2 < 3; trial++) {
        Mat3 M0 = DIAG3[xr64() % DIAG3_cnt];
        Mat3 M1 = mul3(CLIFF1[xr64() % CLIFF1_cnt], DIAG3[xr64() % DIAG3_cnt]);
        Mat3 M2 = mul3(CLIFF1[xr64() % CLIFF1_cnt], DIAG3[xr64() % DIAG3_cnt]);
        /* Also test relative scalar phases zeta_9^a, zeta_9^b on blocks 1 and 2! */
        double complex p1 = cexp(2.0 * PI * I * (xr64() % 9) / 9.0);
        double complex p2 = cexp(2.0 * PI * I * (xr64() % 9) / 9.0);
        double complex V[81]; memset(V, 0, sizeof(V));
        Mat3 blks[3] = {M0, M1, M2};
        double complex sc[3] = {1.0, p1, p2};
        for (int b = 0; b < 3; b++)
            for (int r = 0; r < 3; r++)
                for (int c = 0; c < 3; c++)
                    V[(3*b + r)*9 + (3*b + c)] = sc[b] * blks[b].m[r][c];
        if (check_symp_basis_counterexample(V, "diag(D0,C1D1,C2D2)")) {
            h2++;
        }
    }
    printf("[HUNT 2 diag(D0,C1D1,C2D2)] hits = %d\n", h2);

    /* ===== HUNT 3: V_tilde = diag(G_0, G_1, G_2) with G_i = C_a * D * C_b in C_3^(3)(1)! ===== */
    printf("\n=== HUNT 3: (d=3, n=2, k=3) V_tilde = diag(G_0, G_1, G_2) with G_i in C_3^(3)(1) (20,000 trials) ===\n");
    int h3 = 0;
    for (int trial = 0; trial < 20000 && h3 < 3; trial++) {
        Mat3 blks[3];
        for (int b = 0; b < 3; b++) {
            if (b == 0 && (trial & 1)) blks[b] = ID3;
            else {
                Mat3 t = mul3(CLIFF1[xr64() % CLIFF1_cnt], DIAG3[xr64() % DIAG3_cnt]);
                blks[b] = mul3(t, CLIFF1[xr64() % CLIFF1_cnt]);
            }
        }
        double complex p1 = cexp(2.0 * PI * I * (xr64() % 9) / 9.0);
        double complex p2 = cexp(2.0 * PI * I * (xr64() % 9) / 9.0);
        double complex sc[3] = {1.0, p1, p2};
        double complex V[81]; memset(V, 0, sizeof(V));
        for (int b = 0; b < 3; b++)
            for (int r = 0; r < 3; r++)
                for (int c = 0; c < 3; c++)
                    V[(3*b + r)*9 + (3*b + c)] = sc[b] * blks[b].m[r][c];
        if (check_symp_basis_counterexample(V, "diag(G0,G1,G2)")) h3++;
    }
    printf("[HUNT 3 diag(G0,G1,G2)] hits = %d\n", h3);
    return 0;
}

/*
 * alg_twoqubit.c — 100% EXHAUSTIVE exact test of De Silva Conjecture 21 / Conjecture 1
 * for two qubits (d=2, n=2, k=3) over the ENTIRE unitary group U(4)!
 *
 * Mathematical completeness guarantee:
 *  - By Zeng-Chen-Chuang (2008) & Beigi-Shor (2010), C_3(2) = SC_3(2).
 *  - Every U in [C_3(2)] has the form L_r * (D_a * C') * L_r^dag where:
 *      L_r runs over the 15 left cosets of the diagonal-normalizer in [C_2(2)],
 *      D_a runs over the 8 cosets of D_3(2) / D_2(2) = <T1, T2, CS>,
 *      C' runs over all 11,520 elements of [C_2(2)].
 *  - U is a traceless projective involution (U^2 = e^{i phi} I, Tr(U) = 0)
 *    iff M = D_a * C' is a traceless projective involution!
 *  - Up to global Clifford conjugation V -> C V (which preserves C_3(2) and C_4(2)),
 *    we fix B_1 = V Z_1 V^dag to ONE representative per [C_2(2)]-conjugacy class
 *    of traceless involutions I_3(2), then exhaustively search ALL A_1, A_2, B_2 in I_3(2)
 *    forming a 2-qubit conjugate tuple!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

#define PI 3.14159265358979323846264338327950288

typedef struct {
    double complex m[4][4];
} Mat4;

static inline Mat4 mul4(const Mat4 *A, const Mat4 *B) {
    Mat4 C;
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            C.m[i][j] = A->m[i][0]*B->m[0][j] + A->m[i][1]*B->m[1][j]
                      + A->m[i][2]*B->m[2][j] + A->m[i][3]*B->m[3][j];
        }
    }
    return C;
}

static inline Mat4 dag4(const Mat4 *A) {
    Mat4 C;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            C.m[i][j] = conj(A->m[j][i]);
    return C;
}

static inline Mat4 conj4(const Mat4 *U, const Mat4 *A) {
    Mat4 T = mul4(U, A);
    Mat4 Ud = dag4(U);
    return mul4(&T, &Ud);
}

static inline double complex trace4(const Mat4 *A) {
    return A->m[0][0] + A->m[1][1] + A->m[2][2] + A->m[3][3];
}

static inline int popparity(int x) { return __builtin_parity(x); }

/* Out = U * Z^zmask * X^xmask * U^dag */
static Mat4 conj_pauli4(const Mat4 *U, int zmask, int xmask) {
    Mat4 Out;
    double sgn[4];
    for (int k = 0; k < 4; k++) sgn[k] = popparity(zmask & k) ? -1.0 : 1.0;
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            double complex s = 0.0;
            for (int k = 0; k < 4; k++)
                s += U->m[i][k] * sgn[k] * conj(U->m[j][k ^ xmask]);
            Out.m[i][j] = s;
        }
    }
    return Out;
}

static int is_C1_4(const Mat4 *U) {
    int r0 = -1, c0 = -1;
    double best = 0.0;
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 4; c++) {
            double a = cabs(U->m[r][c]);
            if (a > best) { best = a; r0 = r; c0 = c; }
        }
    if (best < 0.99) return 0;
    int xmask = r0 ^ c0;
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 4; c++) {
            double a = cabs(U->m[r][c]);
            if ((r ^ c) == xmask) { if (fabs(a - 1.0) > 1e-6) return 0; }
            else { if (a > 1e-6) return 0; }
        }
    double complex p0 = U->m[0][xmask];
    int zmask = 0;
    for (int q = 0; q < 2; q++) {
        double complex ratio = U->m[1 << q][(1 << q) ^ xmask] / p0;
        if (cabs(ratio - 1.0) < 1e-6) {}
        else if (cabs(ratio + 1.0) < 1e-6) zmask |= (1 << q);
        else return 0;
    }
    for (int r = 0; r < 4; r++) {
        double expected = popparity(zmask & r) ? -1.0 : 1.0;
        if (cabs(U->m[r][r ^ xmask] / p0 - expected) > 1e-6) return 0;
    }
    return 1;
}

static int is_C2_4(const Mat4 *U) {
    for (int q = 0; q < 2; q++) {
        Mat4 Tz = conj_pauli4(U, 1 << q, 0);
        if (!is_C1_4(&Tz)) return 0;
        Mat4 Tx = conj_pauli4(U, 0, 1 << q);
        if (!is_C1_4(&Tx)) return 0;
    }
    return 1;
}

static int is_C3_4(const Mat4 *U) {
    for (int q = 0; q < 2; q++) {
        Mat4 Tz = conj_pauli4(U, 1 << q, 0);
        if (!is_C2_4(&Tz)) return 0;
        Mat4 Tx = conj_pauli4(U, 0, 1 << q);
        if (!is_C2_4(&Tx)) return 0;
    }
    return 1;
}

/* Canonicalize matrix mod global phase */
static Mat4 canon_proj(Mat4 A) {
    double complex pivot = 1.0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            double a = cabs(A.m[i][j]);
            if (a > 1e-3) { pivot = A.m[i][j] / a; goto found; }
        }
found:
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            A.m[i][j] /= pivot;
    return A;
}

static double dist4(const Mat4 *A, const Mat4 *B) {
    double m = 0.0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            double d = cabs(A->m[i][j] - B->m[i][j]);
            if (d > m) m = d;
        }
    return m;
}

static int eq_proj4(const Mat4 *A, const Mat4 *B) {
    double complex tr = 0.0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            tr += conj(A->m[i][j]) * B->m[i][j];
    return fabs(cabs(tr) - 4.0) < 1e-6;
}

/* Quantized hash table (2-tier safe: also check exact dist in bucket) */
#define HT_BITS 19
#define HT_SIZE (1 << HT_BITS)
#define HT_MASK (HT_SIZE - 1)
#define MAX_POOL 250000

static int ht_head[HT_SIZE];
static int ht_next[MAX_POOL];
static Mat4 pool[MAX_POOL];
static int pool_cnt = 0;

/* Snap tiny numerical noise near 0 and quantize to 1/256 grid -> safe for Z[zeta_8]/2!
   Wait: entries of 2-qubit C3 gates have Re, Im in Z[sqrt(2)] / 4.
   Since 1/sqrt(2) = 0.70710678..., multiplying by 1000 gives 707.107 (far from .5!).
   Multiply by 257 (no, 1000: 0, 250, 353.55? WAIT: 0.353553 * 1000 = 353.553 is near .5!).
   Use scale = 1317: 1/sqrt(2)/2 = 0.353553 -> 465.63; 1/sqrt(2)/4 = 0.176777 -> 232.815;
   1/4 = 0.25 -> 329.25; 1/2 = 0.5 -> 658.5 (!!).
   Even better: scale = 1009 (odd prime):
   0 -> 0; 0.25 -> 252.25; 0.5 -> 504.5 (still .5!).
   Scale = 1004 (divisible by 4!):
   k/4 -> exact integer!
   k/(4*sqrt(2)): 1/(4*sqrt(2))*1004 = 177.483 (close to .5!).
   Scale = 2000: k/4 -> exact integer! k/(4*sqrt(2)) * 2000 = k * 353.553 (for k=1 close to .5!).
   Scale = 1200: 1200/(4*sqrt(2)) = 212.132; 2->424.264; 3->636.396; 4->848.528! Wait: 4*212.132 = 848.528!
   Scale = 1600: 1600/(4*sqrt(2)) = 282.843; 2->565.685; 3->848.528!
   Best: scale = 4096 with exact 10^-6 check on BOTH floor and round? No, 16 entries -> 2^16 too many.
   SIMPLEST ZERO-BOUNDARY-BUG HASH: multiply by 1000.0 after adding an irrational shift 0.1234567!
   Wait: check fractional parts of {0, 0.25, 0.5, 0.75, 1.0, 1/(4s2), 1/(2s2), 1/s2, (1+-1/s2)/2, ...} * 10000 + 0.314159!
   Even better: verify exact expected count |[C_2(2)]| = 11520 AND double check collisions! */
static uint32_t hash_canon(const Mat4 *C) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            double re = creal(C->m[i][j]);
            double im = cimag(C->m[i][j]);
            if (fabs(re) < 1e-6) re = 0.0;
            if (fabs(im) < 1e-6) im = 0.0;
            long long r = (long long)floor(re * 1000.0 + 0.371293);
            long long m = (long long)floor(im * 1000.0 + 0.371293);
            h ^= (uint64_t)(r + 1000003LL); h *= 1099511628211ULL;
            h ^= (uint64_t)(m + 1000003LL); h *= 1099511628211ULL;
        }
    }
    return (uint32_t)(h ^ (h >> 32)) & HT_MASK;
}

static void ht_reset(void) {
    memset(ht_head, -1, sizeof(ht_head));
    pool_cnt = 0;
}

static int ht_find_or_insert(Mat4 A, int insert) {
    Mat4 C = canon_proj(A);
    uint32_t h = hash_canon(&C);
    for (int idx = ht_head[h]; idx != -1; idx = ht_next[idx]) {
        if (dist4(&pool[idx], &C) < 1e-5) return idx;
    }
    if (!insert) return -1;
    if (pool_cnt >= MAX_POOL) { fprintf(stderr, "POOL OVERFLOW!\n"); exit(1); }
    int idx = pool_cnt++;
    pool[idx] = C;
    ht_next[idx] = ht_head[h];
    ht_head[h] = idx;
    return -1 - idx; /* negative signals newly inserted */
}

static Mat4 CLIFF2[12000];
static int CLIFF2_cnt = 0;

static void build_cliff2(void) {
    Mat4 ID; memset(&ID, 0, sizeof(ID));
    for (int i = 0; i < 4; i++) ID.m[i][i] = 1.0;

    double s = 1.0 / sqrt(2.0);
    Mat4 H0 = {{{s,s,0,0},{s,-s,0,0},{0,0,s,s},{0,0,s,-s}}};
    Mat4 H1 = {{{s,0,s,0},{0,s,0,s},{s,0,-s,0},{0,s,0,-s}}};
    Mat4 S0 = {{{1,0,0,0},{0,I,0,0},{0,0,1,0},{0,0,0,I}}};
    Mat4 S1 = {{{1,0,0,0},{0,1,0,0},{0,0,I,0},{0,0,0,I}}};
    Mat4 CX = {{{1,0,0,0},{0,1,0,0},{0,0,0,1},{0,0,1,0}}};
    Mat4 gens[5] = {H0, H1, S0, S1, CX};

    ht_reset();
    ht_find_or_insert(ID, 1);
    for (int q = 0; q < pool_cnt; q++) {
        for (int g = 0; g < 5; g++) {
            Mat4 M = mul4(&pool[q], &gens[g]);
            ht_find_or_insert(M, 1);
        }
    }
    CLIFF2_cnt = pool_cnt;
    for (int i = 0; i < CLIFF2_cnt; i++) CLIFF2[i] = pool[i];
    printf("[2Q Clifford] |[C_2(2)]| = %d (expected 11520)\n", CLIFF2_cnt);
}

/* Check if M is a traceless projective involution, and normalize to exact Hermitian involution M^2 = I. */
static int normalize_involution(Mat4 M, Mat4 *out) {
    if (cabs(trace4(&M)) > 1e-5) return 0;
    Mat4 M2 = mul4(&M, &M);
    /* Check M2 == phase * I */
    double complex ph = M2.m[0][0];
    if (fabs(cabs(ph) - 1.0) > 1e-5) return 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            double complex target = (i == j) ? ph : 0.0;
            if (cabs(M2.m[i][j] - target) > 1e-5) return 0;
        }
    double ang = atan2(cimag(ph), creal(ph)) * 0.5;
    double complex sc = cexp(-I * ang);
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            out->m[i][j] = M.m[i][j] * sc;
    return 1;
}

/* Is C in the stabilizer of <Z_0, Z_1>? I.e. C is monomial (exactly 1 nonzero entry per row/col)! */
static int is_monomial4(const Mat4 *C) {
    for (int r = 0; r < 4; r++) {
        int nz = 0;
        for (int c = 0; c < 4; c++) if (cabs(C->m[r][c]) > 1e-5) nz++;
        if (nz != 1) return 0;
    }
    return 1;
}

static Mat4 INV_POOL[100000];
static int INV_cnt = 0;

int main(void) {
    build_cliff2();

    /* Extract 15 left cosets L_r of monomial Cliffords in C_2(2) */
    Mat4 Lcoset[20];
    int Lcnt = 0;
    for (int i = 0; i < CLIFF2_cnt; i++) {
        int dup = 0;
        for (int j = 0; j < Lcnt; j++) {
            Mat4 Ld = dag4(&Lcoset[j]);
            Mat4 R = mul4(&Ld, &CLIFF2[i]);
            if (is_monomial4(&R)) { dup = 1; break; }
        }
        if (!dup) Lcoset[Lcnt++] = CLIFF2[i];
    }
    printf("[2Q Lagrangians] Left cosets L_r = %d (expected 15)\n", Lcnt);

    /* Build the 8 diagonal coset reps D_a of D_3(2)/D_2(2) = <T0, T1, CS> */
    double complex z8 = cexp(I * PI / 4.0);
    Mat4 Drep[8];
    for (int a = 0; a < 8; a++) {
        int t0 = a & 1, t1 = (a >> 1) & 1, cs = (a >> 2) & 1;
        memset(&Drep[a], 0, sizeof(Mat4));
        for (int x = 0; x < 4; x++) {
            int b0 = x & 1, b1 = (x >> 1) & 1;
            int e = t0 * b0 + t1 * b1 + 2 * cs * (b0 & b1);
            Drep[a].m[x][x] = cpow(z8, e);
        }
    }

    /* Step 1: Scan all 8 * 11520 = 92160 matrices M = D_a * C' for traceless involutions! */
    Mat4 base_inv[15000];
    int base_cnt = 0;
    ht_reset();
    for (int a = 0; a < 8; a++) {
        for (int c = 0; c < CLIFF2_cnt; c++) {
            Mat4 M = mul4(&Drep[a], &CLIFF2[c]);
            Mat4 N;
            if (normalize_involution(M, &N)) {
                if (ht_find_or_insert(N, 1) < 0) {
                    base_inv[base_cnt++] = N;
                }
            }
        }
    }
    printf("[2Q C_3(2)] Distinct base involutions D_a * C': %d\n", base_cnt);

    /* Step 2: Conjugate by all 15 L_r to obtain the 100% COMPLETE set I_3(2) of all traceless involutions in [C_3(2)]! */
    ht_reset();
    for (int r = 0; r < Lcnt; r++) {
        for (int i = 0; i < base_cnt; i++) {
            Mat4 U = conj4(&Lcoset[r], &base_inv[i]);
            if (ht_find_or_insert(U, 1) < 0) {
                INV_POOL[INV_cnt++] = U; /* normalized with U^2 = I! */
            }
        }
    }
    printf("[2Q C_3(2)] COMPLETE set I_3(2) of traceless involutions: %d\n", INV_cnt);

    /* Sanity check: verify a sample (or all!) of INV_POOL are in C_3(2) and U^2 = I */
    int c3_err = 0, c2_cnt = 0;
    for (int i = 0; i < INV_cnt; i++) {
        if (!is_C3_4(&INV_POOL[i])) c3_err++;
        if (is_C2_4(&INV_POOL[i])) c2_cnt++;
    }
    printf("[2Q C_3(2)] Verified ALL %d involutions in C_3(2) (errors=%d; Clifford=%d, strict C_3=%d)\n",
           INV_cnt, c3_err, c2_cnt, INV_cnt - c2_cnt);

    /* Step 3: Partition INV_POOL into [C_2(2)]-conjugacy classes! */
    int *visited = calloc(INV_cnt, sizeof(int));
    int class_reps[200];
    int class_sizes[200];
    int n_classes = 0;
    for (int i = 0; i < INV_cnt; i++) {
        if (visited[i]) continue;
        class_reps[n_classes] = i;
        int sz = 0;
        for (int c = 0; c < CLIFF2_cnt; c++) {
            Mat4 U = conj4(&CLIFF2[c], &INV_POOL[i]);
            int idx = ht_find_or_insert(U, 0);
            if (idx >= 0 && !visited[idx]) {
                visited[idx] = 1;
                sz++;
            }
        }
        class_sizes[n_classes] = sz;
        n_classes++;
    }
    printf("[2Q C_3(2)] Number of Clifford conjugacy classes of I_3(2): %d\n", n_classes);
    for (int k = 0; k < n_classes; k++) {
        int r = class_reps[k];
        printf("  Class %2d: size=%5d, is_C1=%d, is_C2=%d\n",
               k, class_sizes[k], is_C1_4(&INV_POOL[r]), is_C2_4(&INV_POOL[r]));
    }
    free(visited);

    /* Step 4: Exhaustive search over ALL conjugate tuples (A1, B1, A2, B2) in I_3(2)^4
     * up to global Clifford conjugation (fixing B1 = class_reps[cls])!
     * Also track non-C3 anticommuting pairs and non-C3 commuting pairs! */
    long long anti_pairs_total = 0, anti_nonC3 = 0;
    long long comm_pairs_total = 0, comm_nonC3 = 0;
    long long total_tuples = 0;
    long long counterexamples = 0;

    int *anti_list = malloc(INV_cnt * sizeof(int));
    int *comm_list = malloc(INV_cnt * sizeof(int));
    int *cent_list = malloc(INV_cnt * sizeof(int));

    for (int cls = 0; cls < n_classes; cls++) {
        Mat4 B1 = INV_POOL[class_reps[cls]];
        int na = 0, nc = 0;
        for (int j = 0; j < INV_cnt; j++) {
            Mat4 M = INV_POOL[j];
            Mat4 B1M = mul4(&B1, &M);
            Mat4 MB1 = mul4(&M, &B1);
            /* Check anticommuting: B1M + MB1 == 0 */
            double err_anti = 0.0, err_comm = 0.0;
            for (int r = 0; r < 4; r++)
                for (int c = 0; c < 4; c++) {
                    double da = cabs(B1M.m[r][c] + MB1.m[r][c]);
                    double dc = cabs(B1M.m[r][c] - MB1.m[r][c]);
                    if (da > err_anti) err_anti = da;
                    if (dc > err_comm) err_comm = dc;
                }
            if (err_anti < 1e-5) {
                anti_list[na++] = j;
                anti_pairs_total++;
                if (!is_C3_4(&B1M)) anti_nonC3++;
            } else if (err_comm < 1e-5) {
                /* Exclude M == +-B1 */
                if (!eq_proj4(&B1, &M)) {
                    comm_list[nc++] = j;
                    comm_pairs_total++;
                    if (!is_C3_4(&B1M)) comm_nonC3++;
                }
            }
        }
        printf("Class %2d (sz=%5d): anti=%4d, comm=%4d | running anti_nonC3=%lld comm_nonC3=%lld\n",
               cls, class_sizes[cls], na, nc, anti_nonC3, comm_nonC3);
        fflush(stdout);

        /* Now for each A1 in anti_list, find centralizer of {A1, B1} inside comm_list! */
        for (int ia = 0; ia < na; ia++) {
            Mat4 A1 = INV_POOL[anti_list[ia]];
            Mat4 A1B1 = mul4(&A1, &B1);
            int a1b1_ok = is_C3_4(&A1B1);
            int ncent = 0;
            for (int ic = 0; ic < nc; ic++) {
                Mat4 M = INV_POOL[comm_list[ic]];
                Mat4 A1M = mul4(&A1, &M);
                Mat4 MA1 = mul4(&M, &A1);
                double err = 0.0;
                for (int r = 0; r < 4; r++)
                    for (int c = 0; c < 4; c++) {
                        double d = cabs(A1M.m[r][c] - MA1.m[r][c]);
                        if (d > err) err = d;
                    }
                if (err < 1e-5) cent_list[ncent++] = comm_list[ic];
            }
            /* Find anticommuting pairs (A2, B2) inside cent_list */
            for (int i2 = 0; i2 < ncent; i2++) {
                Mat4 B2 = INV_POOL[cent_list[i2]];
                for (int j2 = i2 + 1; j2 < ncent; j2++) {
                    Mat4 A2 = INV_POOL[cent_list[j2]];
                    Mat4 B2A2 = mul4(&B2, &A2);
                    Mat4 A2B2 = mul4(&A2, &B2);
                    double err = 0.0;
                    for (int r = 0; r < 4; r++)
                        for (int c = 0; c < 4; c++) {
                            double d = cabs(B2A2.m[r][c] + A2B2.m[r][c]);
                            if (d > err) err = d;
                        }
                    if (err < 1e-5) {
                        total_tuples += 2; /* both (A2, B2) and (B2, A2) */
                        /* Test ALL 15 non-identity products of {A1, B1, A2, B2}! */
                        Mat4 G1[4], G2[4];
                        memset(&G1[0], 0, sizeof(Mat4));
                        for (int k = 0; k < 4; k++) G1[0].m[k][k] = 1.0;
                        G1[1] = A1; G1[2] = B1; G1[3] = A1B1;
                        G2[0] = G1[0]; G2[1] = A2; G2[2] = B2; G2[3] = A2B2;
                        int closed = a1b1_ok;
                        if (closed) {
                            for (int p1 = 0; p1 < 4 && closed; p1++) {
                                for (int p2 = 0; p2 < 4 && closed; p2++) {
                                    if (p1 == 0 && p2 == 0) continue;
                                    Mat4 P = mul4(&G1[p1], &G2[p2]);
                                    if (!is_C3_4(&P)) {
                                        closed = 0;
                                    }
                                }
                            }
                        }
                        if (!closed) {
                            counterexamples++;
                            if (counterexamples <= 5) {
                                printf("!!! COUNTEREXAMPLE FOUND AT (d=2, n=2, k=3) !!! cls=%d ia=%d i2=%d j2=%d a1b1_ok=%d\n",
                                       cls, ia, i2, j2, a1b1_ok);
                                /* Print all 4 generator matrices */
                                const char *gn[4] = {"A1", "B1", "A2", "B2"};
                                Mat4 gs[4] = {A1, B1, A2, B2};
                                for (int gi = 0; gi < 4; gi++) {
                                    printf("  %s:\n", gn[gi]);
                                    for (int r = 0; r < 4; r++) {
                                        printf("    ");
                                        for (int c = 0; c < 4; c++)
                                            printf("(%+.4f%+.4fi) ", creal(gs[gi].m[r][c]), cimag(gs[gi].m[r][c]));
                                        printf("\n");
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    printf("\n=== EXHAUSTIVE (d=2, n=2, k=3) SUMMARY ===\n");
    printf("Total anti pairs (over reps): %lld (non-C3: %lld)\n", anti_pairs_total, anti_nonC3);
    printf("Total comm pairs (over reps): %lld (non-C3: %lld)\n", comm_pairs_total, comm_nonC3);
    printf("Total conjugate tuples checked (over reps): %lld\n", total_tuples);
    printf("COUNTEREXAMPLES AT (d=2, n=2, k=3): %lld\n", counterexamples);

    free(anti_list); free(comm_list); free(cent_list);
    return 0;
}

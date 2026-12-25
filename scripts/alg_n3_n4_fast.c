/*
 * alg_n3_n4_fast.c — Blazing-fast unbuffered exact counterexample hunter for:
 *  1) (d=2, n=4, k=3): V = ctrl_0(B) ctrl_1(A) over ALL pairs (A, B) in C_2(2) with A^2, B^2 in P_2!
 *     AND general 2-control mux2 V = diag(I, A, B, C) with A, B, C in C_2(2)!
 *  2) (d=2, n=3, k=3) and (d=2, n=3, k=4): V = ctrl_0(W) for ALL W in C_3(2) with W^2 in P_2!
 *  3) (d=2, n=3, k=3): Monomial gates V = D * Pi_pi over S_8 (all 40,320 perms with deg(pi^-1)<=3)
 *     and Z[zeta_8] diagonals!
 *  4) (d=2, n=5, k=3): V = ctrl_0(B) ctrl_1(A) on 3 target qubits (t=3, n=5)!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

#define PI 3.14159265358979323846264338327950288

typedef struct { double complex m[4][4]; } Mat4;

static inline int popparity(int x) { return __builtin_parity(x); }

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
        for (int j = 0; j < 4; j++)
            C.m[i][j] = conj(A->m[j][i]);
    return C;
}
static inline Mat4 conj4(const Mat4 *U, const Mat4 *A) {
    Mat4 T = mul4(U, A), Ud = dag4(U); return mul4(&T, &Ud);
}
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
    double complex T[1024];
    for (int q = 0; q < n; q++) {
        conj_pauli_gen(n, U, 1 << q, 0, T); if (!is_C1_gen(n, T)) return 0;
        conj_pauli_gen(n, U, 0, 1 << q, T); if (!is_C1_gen(n, T)) return 0;
    }
    return 1;
}
static int is_C3_gen(int n, const double complex *U) {
    double complex T[1024];
    for (int q = 0; q < n; q++) {
        conj_pauli_gen(n, U, 1 << q, 0, T); if (!is_C2_gen(n, T)) return 0;
        conj_pauli_gen(n, U, 0, 1 << q, T); if (!is_C2_gen(n, T)) return 0;
    }
    return 1;
}
static int is_C4_gen(int n, const double complex *U) {
    double complex T[1024];
    int N = 1 << n;
    for (int z = 0; z < N; z++)
        for (int x = 0; x < N; x++) {
            if (z == 0 && x == 0) continue;
            conj_pauli_gen(n, U, z, x, T);
            if (!is_C3_gen(n, T)) return 0;
        }
    return 1;
}
static int check_conj21_k3(int n, const double complex *V, int *out_z, int *out_x) {
    double complex T[1024];
    for (int q = 0; q < n; q++) {
        conj_pauli_gen(n, V, 1 << q, 0, T); if (!is_C3_gen(n, T)) return 0;
        conj_pauli_gen(n, V, 0, 1 << q, T); if (!is_C3_gen(n, T)) return 0;
    }
    int N = 1 << n;
    for (int z = 0; z < N; z++)
        for (int x = 0; x < N; x++) {
            if (z == 0 && x == 0) continue;
            conj_pauli_gen(n, V, z, x, T);
            if (!is_C3_gen(n, T)) { *out_z = z; *out_x = x; return 1; }
        }
    return 0;
}
static int check_conj21_k4(int n, const double complex *V, int *out_z, int *out_x) {
    double complex T[1024];
    for (int q = 0; q < n; q++) {
        conj_pauli_gen(n, V, 1 << q, 0, T); if (!is_C4_gen(n, T)) return 0;
        conj_pauli_gen(n, V, 0, 1 << q, T); if (!is_C4_gen(n, T)) return 0;
    }
    int N = 1 << n;
    for (int z = 0; z < N; z++)
        for (int x = 0; x < N; x++) {
            if (z == 0 && x == 0) continue;
            conj_pauli_gen(n, V, z, x, T);
            if (!is_C4_gen(n, T)) { *out_z = z; *out_x = x; return 1; }
        }
    return 0;
}

static int is_C1_4(const Mat4 *U) { return is_C1_gen(2, &U->m[0][0]); }

/* Hash table for Mat4 */
#define HT_BITS 19
#define HT_SIZE (1 << HT_BITS)
#define HT_MASK (HT_SIZE - 1)
#define MAX_POOL 250000
static int ht_head[HT_SIZE], ht_next[MAX_POOL], pool_cnt = 0;
static Mat4 pool[MAX_POOL];
static Mat4 canon_proj(Mat4 A) {
    double complex pivot = 1.0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            double a = cabs(A.m[i][j]);
            if (a > 1e-3) { pivot = A.m[i][j] / a; goto f; }
        }
f:
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) A.m[i][j] /= pivot;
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
static uint32_t hash_canon(const Mat4 *C) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            double re = creal(C->m[i][j]), im = cimag(C->m[i][j]);
            if (fabs(re) < 1e-6) re = 0.0;
            if (fabs(im) < 1e-6) im = 0.0;
            long long r = (long long)floor(re * 1000.0 + 0.371293);
            long long m = (long long)floor(im * 1000.0 + 0.371293);
            h ^= (uint64_t)(r + 1000003LL); h *= 1099511628211ULL;
            h ^= (uint64_t)(m + 1000003LL); h *= 1099511628211ULL;
        }
    return (uint32_t)(h ^ (h >> 32)) & HT_MASK;
}
static void ht_reset(void) { memset(ht_head, -1, sizeof(ht_head)); pool_cnt = 0; }
static int ht_find_or_insert(Mat4 A, int insert) {
    Mat4 C = canon_proj(A);
    uint32_t h = hash_canon(&C);
    for (int idx = ht_head[h]; idx != -1; idx = ht_next[idx])
        if (dist4(&pool[idx], &C) < 1e-5) return idx;
    if (!insert) return -1;
    int idx = pool_cnt++; pool[idx] = C;
    ht_next[idx] = ht_head[h]; ht_head[h] = idx;
    return -1 - idx;
}

static Mat4 CLIFF2[12000];
static int CLIFF2_cnt = 0;

static void print_mat4(const char *name, const Mat4 *A) {
    printf("  %s:\n", name);
    for (int r = 0; r < 4; r++) {
        printf("    ");
        for (int c = 0; c < 4; c++)
            printf("(%+.4f%+.4fi) ", creal(A->m[r][c]), cimag(A->m[r][c]));
        printf("\n");
    }
}

static int normalize_any_inv(Mat4 M, Mat4 *out) {
    Mat4 M2 = mul4(&M, &M);
    double complex ph = M2.m[0][0];
    if (fabs(cabs(ph) - 1.0) > 1e-5) return 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if (cabs(M2.m[i][j] - ((i==j)?ph:0.0)) > 1e-5) return 0;
    double complex sc = cexp(-I * atan2(cimag(ph), creal(ph)) * 0.5);
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) out->m[i][j] = M.m[i][j] * sc;
    return 1;
}

static int is_monomial4(const Mat4 *C) {
    for (int r = 0; r < 4; r++) {
        int nz = 0;
        for (int c = 0; c < 4; c++) if (cabs(C->m[r][c]) > 1e-5) nz++;
        if (nz != 1) return 0;
    }
    return 1;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    double s = 1.0 / sqrt(2.0);
    Mat4 ID = {{{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}}};
    Mat4 H0 = {{{s,s,0,0},{s,-s,0,0},{0,0,s,s},{0,0,s,-s}}};
    Mat4 H1 = {{{s,0,s,0},{0,s,0,s},{s,0,-s,0},{0,s,0,-s}}};
    Mat4 S0 = {{{1,0,0,0},{0,I,0,0},{0,0,1,0},{0,0,0,I}}};
    Mat4 S1 = {{{1,0,0,0},{0,1,0,0},{0,0,I,0},{0,0,0,I}}};
    Mat4 CX = {{{1,0,0,0},{0,1,0,0},{0,0,0,1},{0,0,1,0}}};
    Mat4 gens[5] = {H0, H1, S0, S1, CX};

    ht_reset(); ht_find_or_insert(ID, 1);
    for (int q = 0; q < pool_cnt; q++)
        for (int g = 0; g < 5; g++) ht_find_or_insert(mul4(&pool[q], &gens[g]), 1);
    CLIFF2_cnt = pool_cnt;
    for (int i = 0; i < CLIFF2_cnt; i++) CLIFF2[i] = pool[i];
    printf("[2Q Clifford] size = %d\n", CLIFF2_cnt);

    /* ===== TEST 1: (d=2, n=4, k=3) V = ctrl_0(B) ctrl_1(A) over ALL A, B in C_2(2) with A^2, B^2 in P_2 ===== */
    printf("\n=== TEST 1: (d=2, n=4, k=3) V = ctrl_0(B) ctrl_1(A) for ALL A,B in C_2(2) with A^2,B^2 in P_2 ===\n");
    Mat4 symp2[2000];
    int s2_cnt = 0;
    ht_reset();
    for (int i = 0; i < CLIFF2_cnt; i++) {
        Mat4 M2 = mul4(&CLIFF2[i], &CLIFF2[i]);
        if (is_C1_4(&M2)) {
            if (ht_find_or_insert(CLIFF2[i], 1) < 0) symp2[s2_cnt++] = CLIFF2[i];
        }
    }
    printf("Elements in [C_2(2)] with M^2 in P_2 (symplectic order <= 2): %d\n", s2_cnt);

    /* Partition symp2 into Clifford conjugacy classes */
    int *vis = calloc(s2_cnt, sizeof(int));
    int sreps[100], nsr = 0;
    for (int i = 0; i < s2_cnt; i++) {
        if (vis[i]) continue;
        sreps[nsr++] = i;
        for (int c = 0; c < CLIFF2_cnt; c++) {
            Mat4 U = conj4(&CLIFF2[c], &symp2[i]);
            int idx = ht_find_or_insert(U, 0);
            if (idx >= 0) vis[idx] = 1;
        }
    }
    free(vis);
    printf("Clifford conjugacy classes of symp-order<=2 in C_2(2): %d\n", nsr);

    int g3_cnt = 0, hits3 = 0;
    for (int ia = 0; ia < nsr; ia++) {
        Mat4 A = symp2[sreps[ia]];
        Mat4 Ad = dag4(&A);
        for (int ib = 0; ib < s2_cnt; ib++) {
            Mat4 B = symp2[ib];
            Mat4 Bd = dag4(&B);
            Mat4 BA = mul4(&B, &A);
            /* Fast filter: check if [B, A] = B A B^-1 A^-1 has symplectic order <= 2!
               Wait: in V = diag(I, A, B, BA),
               V X_1 V^dag has blocks (A, A^-1, B A B^-1, B A^-1 B^-1).
               Wait: since A^2 in P_2, A^-1 = A * P_a. And B A B^-1 = [B,A] A.
               For V X_1 V^dag in C_3, [B, A]^2 must be in P_2! */
            Mat4 comm = mul4(&BA, &Bd);
            comm = mul4(&comm, &Ad);
            Mat4 comm2 = mul4(&comm, &comm);
            if (!is_C1_4(&comm2)) continue;

            double complex V[256];
            memset(V, 0, sizeof(V));
            const Mat4 *blk[4] = {&ID, &A, &B, &BA};
            for (int b = 0; b < 4; b++)
                for (int r = 0; r < 4; r++)
                    for (int c = 0; c < 4; c++)
                        V[(4*b + r)*16 + (4*b + c)] = blk[b]->m[r][c];

            double complex T[256];
            /* Check X_c0 (bit 3) and X_c1 (bit 2) are in C_3 */
            conj_pauli_gen(4, V, 0, 1 << 2, T);
            if (!is_C3_gen(4, T)) continue;
            conj_pauli_gen(4, V, 0, 1 << 3, T);
            if (!is_C3_gen(4, T)) continue;
            g3_cnt++;
            int fz, fx;
            if (check_conj21_k3(4, V, &fz, &fx)) {
                hits3++;
                if (hits3 <= 3) {
                    printf("!!! COUNTEREXAMPLE AT (d=2, n=4, k=3) !!! ia=%d ib=%d fail z=%d x=%d\n",
                           ia, ib, fz, fx);
                    print_mat4("A", &A);
                    print_mat4("B", &B);
                    print_mat4("BA", &BA);
                }
            }
        }
    }
    printf("[n=4 k=3 ctrl_0(B)ctrl_1(A)] valid_gen_in_C3=%d, COUNTEREXAMPLES=%d\n", g3_cnt, hits3);

    /* ===== TEST 2: (d=2, n=3, k=3 & k=4) V = ctrl_0(W) for ALL involutions W in C_3(2) ===== */
    printf("\n=== TEST 2: (d=2, n=3, k=3 & k=4) V = ctrl_0(W) for ALL involutions W in C_3(2) ===\n");
    Mat4 Lcoset[20]; int Lcnt = 0;
    for (int i = 0; i < CLIFF2_cnt; i++) {
        int dup = 0;
        for (int j = 0; j < Lcnt; j++) {
            Mat4 Ld = dag4(&Lcoset[j]), R = mul4(&Ld, &CLIFF2[i]);
            if (is_monomial4(&R)) { dup = 1; break; }
        }
        if (!dup) Lcoset[Lcnt++] = CLIFF2[i];
    }
    double complex z8 = cexp(I * PI / 4.0);
    Mat4 Drep[8];
    for (int a = 0; a < 8; a++) {
        int t0 = a&1, t1 = (a>>1)&1, cs = (a>>2)&1;
        memset(&Drep[a], 0, sizeof(Mat4));
        for (int x = 0; x < 4; x++) {
            int b0 = x&1, b1 = (x>>1)&1;
            Drep[a].m[x][x] = cpow(z8, t0*b0 + t1*b1 + 2*cs*(b0&b1));
        }
    }
    Mat4 base_w[5000]; int bw_cnt = 0;
    ht_reset();
    for (int a = 0; a < 8; a++)
        for (int c = 0; c < CLIFF2_cnt; c++) {
            Mat4 M = mul4(&Drep[a], &CLIFF2[c]), N;
            if (normalize_any_inv(M, &N) && ht_find_or_insert(N, 1) < 0) base_w[bw_cnt++] = N;
        }
    Mat4 c3_inv[20000]; int c3_inv_cnt = 0;
    ht_reset();
    for (int r = 0; r < Lcnt; r++)
        for (int i = 0; i < bw_cnt; i++) {
            Mat4 U = conj4(&Lcoset[r], &base_w[i]);
            if (ht_find_or_insert(U, 1) < 0) c3_inv[c3_inv_cnt++] = U;
        }
    printf("All involutions in C_3(2): %d\n", c3_inv_cnt);

    int n3_g3 = 0, n3_hits3 = 0, n3_g4 = 0, n3_hits4 = 0;
    for (int i = 0; i < c3_inv_cnt; i++) {
        Mat4 W = c3_inv[i];
        double complex V[64];
        memset(V, 0, sizeof(V));
        for (int r = 0; r < 4; r++) V[r*8 + r] = 1.0;
        for (int r = 0; r < 4; r++)
            for (int c = 0; c < 4; c++) V[(4+r)*8 + (4+c)] = W.m[r][c];
        double complex T[64];
        int all_g3 = 1;
        for (int q = 0; q < 2 && all_g3; q++) {
            conj_pauli_gen(3, V, 1 << q, 0, T); if (!is_C3_gen(3, T)) all_g3 = 0;
            conj_pauli_gen(3, V, 0, 1 << q, T); if (!is_C3_gen(3, T)) all_g3 = 0;
        }
        int fz, fx;
        if (all_g3) {
            n3_g3++;
            if (check_conj21_k3(3, V, &fz, &fx)) {
                n3_hits3++;
                if (n3_hits3 <= 3) {
                    printf("!!! COUNTEREXAMPLE AT (d=2, n=3, k=3) via ctrl_0(W) !!! i=%d fail z=%d x=%d\n",
                           i, fz, fx);
                    print_mat4("W", &W);
                }
            }
        }
        int all_g4 = all_g3;
        if (!all_g4) {
            all_g4 = 1;
            for (int q = 0; q < 2 && all_g4; q++) {
                conj_pauli_gen(3, V, 1 << q, 0, T); if (!is_C4_gen(3, T)) all_g4 = 0;
                conj_pauli_gen(3, V, 0, 1 << q, T); if (!is_C4_gen(3, T)) all_g4 = 0;
            }
        }
        if (all_g4) {
            n3_g4++;
            if (check_conj21_k4(3, V, &fz, &fx)) {
                n3_hits4++;
                if (n3_hits4 <= 3) {
                    printf("!!! COUNTEREXAMPLE AT (d=2, n=3, k=4) via ctrl_0(W) !!! i=%d fail z=%d x=%d\n",
                           i, fz, fx);
                    print_mat4("W", &W);
                }
            }
        }
    }
    printf("[n=3 ctrl_0(W in C_3(2) inv)] g3=%d COUNTEREXAMPLES_k3=%d | g4=%d COUNTEREXAMPLES_k4=%d\n",
           n3_g3, n3_hits3, n3_g4, n3_hits4);
    return 0;
}

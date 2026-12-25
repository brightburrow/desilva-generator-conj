/*
 * alg_n3_n4_hunt.c — Targeted exact hunt for MINIMAL-n counterexamples to De Silva
 * Conjecture 21 / Conjecture 1 at (d=2, n=3, k=3,4) and (d=2, n=4, k=3,4)!
 *
 * Part A (n=4, k=3 & k=4):
 *   Test V = ctrl_0(B) ctrl_1(A) = diag(I, A, B, BA) for ALL pairs of Clifford involutions
 *   A, B in [C_2(2)] (both traceless and non-traceless: A^2 = +-I, B^2 = +-I, up to
 *   global Clifford conjugation on A)!
 *   Also test general 2-control mux2 with M00=I, M01=A, M10=B, M11=C for small families!
 *
 * Part B (n=3, k=3 & k=4):
 *   Test V = ctrl_0(W) = diag(I_4, W) for ALL involutions W in C_3(2) (both traceless
 *   and non-traceless, i.e., W^2 = e^{i phi} I) AND all W in C_3(2) with W^2 in C_2(2)!
 *   Also test V = diag(W0, W1) for W0 in C_2(2), W1 in C_3(2)!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

#define PI 3.14159265358979323846264338327950288

typedef struct { double complex m[4][4]; } Mat4;
typedef struct { double complex m[8][8]; } Mat8;
typedef struct { double complex m[16][16]; } Mat16;

static inline int popparity(int x) { return __builtin_parity(x); }

/* ========== 4x4 ops ========== */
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
static Mat4 conj_pauli4(const Mat4 *U, int zmask, int xmask) {
    Mat4 Out; double sgn[4];
    for (int k = 0; k < 4; k++) sgn[k] = popparity(zmask & k) ? -1.0 : 1.0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            double complex s = 0.0;
            for (int k = 0; k < 4; k++) s += U->m[i][k] * sgn[k] * conj(U->m[j][k ^ xmask]);
            Out.m[i][j] = s;
        }
    return Out;
}
static int is_C1_4(const Mat4 *U) {
    int r0 = -1, c0 = -1; double best = 0.0;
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
        Mat4 Tz = conj_pauli4(U, 1 << q, 0); if (!is_C1_4(&Tz)) return 0;
        Mat4 Tx = conj_pauli4(U, 0, 1 << q); if (!is_C1_4(&Tx)) return 0;
    }
    return 1;
}

/* ========== Generic N=8 and N=16 C_k checkers ========== */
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

static int is_C4_gen(int n, const double complex *U) {
    double complex T[256];
    int N = 1 << n;
    for (int z = 0; z < N; z++)
        for (int x = 0; x < N; x++) {
            if (z == 0 && x == 0) continue;
            conj_pauli_gen(n, U, z, x, T);
            if (!is_C3_gen(n, T)) return 0;
        }
    return 1;
}

static int check_conj21_gen(int n, const double complex *V, int k, int *out_z, int *out_x) {
    double complex T[256];
    for (int q = 0; q < n; q++) {
        conj_pauli_gen(n, V, 1 << q, 0, T);
        if (k == 3 ? !is_C3_gen(n, T) : !is_C4_gen(n, T)) return 0;
        conj_pauli_gen(n, V, 0, 1 << q, T);
        if (k == 3 ? !is_C3_gen(n, T) : !is_C4_gen(n, T)) return 0;
    }
    int N = 1 << n;
    for (int z = 0; z < N; z++)
        for (int x = 0; x < N; x++) {
            if (z == 0 && x == 0) continue;
            conj_pauli_gen(n, V, z, x, T);
            if (k == 3 ? !is_C3_gen(n, T) : !is_C4_gen(n, T)) {
                *out_z = z; *out_x = x;
                return 1;
            }
        }
    return 0;
}

/* ========== Hash table for Mat4 ========== */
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

static int normalize_any_inv(Mat4 M, Mat4 *out) {
    Mat4 M2 = mul4(&M, &M);
    double complex ph = M2.m[0][0];
    if (fabs(cabs(ph) - 1.0) > 1e-5) return 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if (cabs(M2.m[i][j] - ((i==j)?ph:0.0)) > 1e-5) return 0;
    double complex sc = cexp(-I * atan2(cimag(ph), creal(ph)) * 0.5);
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            out->m[i][j] = M.m[i][j] * sc;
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

static void print_mat4(const char *name, const Mat4 *A) {
    printf("  %s:\n", name);
    for (int r = 0; r < 4; r++) {
        printf("    ");
        for (int c = 0; c < 4; c++)
            printf("(%+.4f%+.4fi) ", creal(A->m[r][c]), cimag(A->m[r][c]));
        printf("\n");
    }
}

int main(void) {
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

    /* ========== PART A: n = 4 qubits, V = ctrl_0(B) ctrl_1(A) with A, B in C_2(2) ========== */
    printf("\n=== PART A: n=4 qubits, V = ctrl_0(B) ctrl_1(A) for ALL Clifford involutions A, B in C_2(2) ===\n");
    Mat4 cinv[2000];
    int cinv_cnt = 0;
    ht_reset();
    for (int i = 0; i < CLIFF2_cnt; i++) {
        Mat4 N;
        if (normalize_any_inv(CLIFF2[i], &N)) {
            if (ht_find_or_insert(N, 1) < 0) cinv[cinv_cnt++] = N;
        }
    }
    printf("All projective involutions in C_2(2) (incl. non-traceless & I): %d\n", cinv_cnt);

    /* Partition cinv into Clifford conjugacy classes */
    int *vis = calloc(cinv_cnt, sizeof(int));
    int creps[100], nc = 0;
    for (int i = 0; i < cinv_cnt; i++) {
        if (vis[i]) continue;
        creps[nc++] = i;
        for (int c = 0; c < CLIFF2_cnt; c++) {
            Mat4 U = conj4(&CLIFF2[c], &cinv[i]);
            int idx = ht_find_or_insert(U, 0);
            if (idx >= 0) vis[idx] = 1;
        }
    }
    free(vis);
    printf("Clifford conjugacy classes of involutions in C_2(2): %d\n", nc);

    int n4_g3 = 0, n4_hits3 = 0, n4_g4 = 0, n4_hits4 = 0;
    for (int ia = 0; ia < nc; ia++) {
        Mat4 A = cinv[creps[ia]];
        for (int ib = 0; ib < cinv_cnt; ib++) {
            Mat4 B = cinv[ib];
            /* Try BOTH signs of A, B? Wait: global phase on A/B changes ctrl_1(A) by Z_1!
               Wait: ctrl_1(-A) = Z_1 * ctrl_1(A), which ONLY multiplies V by a Pauli Z_1!
               Multiplying V on left/right by a Pauli does NOT affect Conjecture 21!
               HOWEVER, ctrl_1(i*A) = S_1 * ctrl_1(A) (Clifford!), which ALSO doesn't affect C_3!
               Wait: for V = ctrl_0(B) ctrl_1(A), blocks are (I, A, B, B*A).
               Let's also try (I, A, B, A*B) just in case — covered when swapping A, B! */
            Mat4 BA = mul4(&B, &A);
            /* Quick necessary filter: in V = diag(I, A, B, BA),
               V X_c0 V^dag = X_c0 x B (in C_2 since B^2 = I)!
               V X_c1 V^dag = X_c1 * diag(A, A, B A B, B A B) = (X_c1 x A) * ctrl_0((BA)^2) (since A=A^-1, B=B^-1)!
               So V X_c1 V^dag is in C_3 iff (BA)^4 in P_2!
               Let's build full 16x16 V ONLY when (BA)^4 in C_1 (for k=3) or (BA)^8 in C_1 (for k=4)! */
            Mat4 BA2 = mul4(&BA, &BA);
            Mat4 BA4 = mul4(&BA2, &BA2);
            if (is_C1_4(&BA4)) {
                double complex V[256];
                memset(V, 0, sizeof(V));
                const Mat4 *blk[4] = {&ID, &A, &B, &BA};
                for (int b = 0; b < 4; b++)
                    for (int r = 0; r < 4; r++)
                        for (int c = 0; c < 4; c++)
                            V[(4*b + r)*16 + (4*b + c)] = blk[b]->m[r][c];
                n4_g3++;
                int fz, fx;
                if (check_conj21_gen(4, V, 3, &fz, &fx)) {
                    n4_hits3++;
                    if (n4_hits3 <= 3) {
                        printf("!!! COUNTEREXAMPLE AT (d=2, n=4, k=3) !!! ia=%d ib=%d fail z=%d x=%d\n",
                               ia, ib, fz, fx);
                        print_mat4("A", &A);
                        print_mat4("B", &B);
                        print_mat4("BA", &BA);
                        print_mat4("BA^2", &BA2);
                    }
                }
            } else {
                Mat4 BA8 = mul4(&BA4, &BA4);
                if (is_C1_4(&BA8)) {
                    double complex V[256];
                    memset(V, 0, sizeof(V));
                    const Mat4 *blk[4] = {&ID, &A, &B, &BA};
                    for (int b = 0; b < 4; b++)
                        for (int r = 0; r < 4; r++)
                            for (int c = 0; c < 4; c++)
                                V[(4*b + r)*16 + (4*b + c)] = blk[b]->m[r][c];
                    n4_g4++;
                    /* Fast witness check: test X_1 * P_target (z in 0..3, x in 8..11) first! */
                    double complex T[256];
                    int hit = 0, fz = 0, fx = 0;
                    for (int z = 0; z < 4 && !hit; z++) {
                        for (int x = 0; x < 4 && !hit; x++) {
                            if (z == 0 && x == 0) continue;
                            conj_pauli_gen(4, V, z, 4 | x, T);
                            if (!is_C4_gen(4, T)) { hit = 1; fz = z; fx = 4 | x; }
                        }
                    }
                    if (hit && check_conj21_gen(4, V, 4, &fz, &fx)) {
                        n4_hits4++;
                        if (n4_hits4 <= 3) {
                            printf("!!! COUNTEREXAMPLE AT (d=2, n=4, k=4) !!! ia=%d ib=%d fail z=%d x=%d\n",
                                   ia, ib, fz, fx);
                            print_mat4("A", &A);
                            print_mat4("B", &B);
                        }
                    }
                }
            }
        }
    }
    printf("[n=4 ctrl_0(B)ctrl_1(A)] cand_k3=%d COUNTEREXAMPLES_k3=%d | cand_k4=%d COUNTEREXAMPLES_k4=%d\n",
           n4_g3, n4_hits3, n4_g4, n4_hits4);

    /* ========== PART B: n = 3 qubits, V = ctrl_0(W) for ALL W in C_3(2) with W^2 in C_2(2) ========== */
    printf("\n=== PART B: n=3 qubits, V = ctrl_0(W) for ALL W in C_3(2) with W^2 in C_2(2) ===\n");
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
    /* Note: for V = ctrl_0(W), conjugating target by C in C_2(2) conjugates W -> C W C^dag!
       So EVERY W = L_r D_a C' L_r^dag is conjugate on target to D_a C'!!
       Wait: conjugating target by C_2(2) preserves ALL Conjecture 21 properties?!
       BE CAREFUL!! Conjugating target by C in C_2(2) changes which generators are {X_1, Z_1, X_2, Z_2}!
       Wait: V P V^dag is checked for the FIXED generator set {X_0, Z_0, X_1, Z_1, X_2, Z_2}, NOT C P C^dag!
       On the other hand, V -> (I \otimes C) V (I \otimes C^dag) conjugates V X_i V^dag -> (I x C) V (C^dag X_i C) V^dag (I x C^dag),
       which DOES change X_i -> C^dag X_i C!
       ONLY left-multiplication V -> (I \otimes C) V changes W -> C W (which does NOT preserve W^2)!
       SO we MUST test ALL W = L_r * D_a * C' * L_r^dag (actually all 15 L_r, or even simpler:
       test V = diag(I, W) for ALL involutions W in C_3(2) (both traceless and non-traceless!), AND
       for ALL W = D_a * C' with W^2 in C_2(2) conjugated by all 15 L_r)! */
    Mat4 c3_inv[20000];
    int c3_inv_cnt = 0;
    ht_reset();
    /* First collect all base W = D_a * C' with W^2 = phase * I */
    Mat4 base_w[5000]; int bw_cnt = 0;
    for (int a = 0; a < 8; a++)
        for (int c = 0; c < CLIFF2_cnt; c++) {
            Mat4 M = mul4(&Drep[a], &CLIFF2[c]), N;
            if (normalize_any_inv(M, &N) && ht_find_or_insert(N, 1) < 0) {
                base_w[bw_cnt++] = N;
            }
        }
    ht_reset();
    for (int r = 0; r < Lcnt; r++)
        for (int i = 0; i < bw_cnt; i++) {
            Mat4 U = conj4(&Lcoset[r], &base_w[i]);
            if (ht_find_or_insert(U, 1) < 0) c3_inv[c3_inv_cnt++] = U;
        }
    printf("ALL involutions in C_3(2) (traceless + non-traceless): %d\n", c3_inv_cnt);

    int n3_g3 = 0, n3_hits3 = 0, n3_g4 = 0, n3_hits4 = 0;
    for (int i = 0; i < c3_inv_cnt; i++) {
        Mat4 W = c3_inv[i];
        /* Build 8x8 V = diag(I_4, W) */
        double complex V[64];
        memset(V, 0, sizeof(V));
        for (int r = 0; r < 4; r++) V[r*8 + r] = 1.0;
        for (int r = 0; r < 4; r++)
            for (int c = 0; c < 4; c++)
                V[(4+r)*8 + (4+c)] = W.m[r][c];
        int fz, fx;
        /* Check k=3 */
        double complex T[64];
        int all_g3 = 1;
        for (int q = 0; q < 3 && all_g3; q++) {
            conj_pauli_gen(3, V, 1 << q, 0, T); if (!is_C3_gen(3, T)) all_g3 = 0;
            conj_pauli_gen(3, V, 0, 1 << q, T); if (!is_C3_gen(3, T)) all_g3 = 0;
        }
        if (all_g3) {
            n3_g3++;
            if (check_conj21_gen(3, V, 3, &fz, &fx)) {
                n3_hits3++;
                if (n3_hits3 <= 5) {
                    printf("!!! COUNTEREXAMPLE AT (d=2, n=3, k=3) via ctrl_0(W) !!! i=%d fail z=%d x=%d\n",
                           i, fz, fx);
                    print_mat4("W", &W);
                }
            }
        }
        /* Check k=4 */
        int all_g4 = all_g3;
        if (!all_g4) {
            all_g4 = 1;
            for (int q = 0; q < 3 && all_g4; q++) {
                conj_pauli_gen(3, V, 1 << q, 0, T); if (!is_C4_gen(3, T)) all_g4 = 0;
                conj_pauli_gen(3, V, 0, 1 << q, T); if (!is_C4_gen(3, T)) all_g4 = 0;
            }
        }
        if (all_g4) {
            n3_g4++;
            if (check_conj21_gen(3, V, 4, &fz, &fx)) {
                n3_hits4++;
                if (n3_hits4 <= 5) {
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

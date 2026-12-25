/*
 * alg_inspect_class5.c — Inspect the 4 miraculous anticommuting pairs (A1, B1) in I_3(2)
 * with A1*B1 NOT in C_3(2)!
 * Check:
 *  1) Exact matrices of A1, B1, A1*B1, and their levels (is A1*B1 in C_4? C_5? C_inf?)
 *  2) Exact unitary V0 in U(4) with V0 X1 V0^dag = A1, V0 Z1 V0^dag = B1!
 *  3) Check ALL U(2) rotations W2 on virtual qubit 2: can V0*(I \otimes W2) put
 *     V X2 V^dag and V Z2 V^dag into C_4(2) while A1*B1 NOT in C_4(2)?!
 *  4) Check ALL 2-qubit C_4(2) involutions in the centralizer of {A1, B1}!!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

#define PI 3.14159265358979323846264338327950288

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
        for (int j = 0; j < 4; j++)
            C.m[i][j] = conj(A->m[j][i]);
    return C;
}
static inline Mat4 conj4(const Mat4 *U, const Mat4 *A) {
    Mat4 T = mul4(U, A), Ud = dag4(U); return mul4(&T, &Ud);
}
static inline int popparity(int x) { return __builtin_parity(x); }

static Mat4 conj_pauli4(const Mat4 *U, int zmask, int xmask) {
    Mat4 Out;
    double sgn[4];
    for (int k = 0; k < 4; k++) sgn[k] = popparity(zmask & k) ? -1.0 : 1.0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            double complex s = 0.0;
            for (int k = 0; k < 4; k++)
                s += U->m[i][k] * sgn[k] * conj(U->m[j][k ^ xmask]);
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
static int is_C3_4(const Mat4 *U) {
    for (int q = 0; q < 2; q++) {
        Mat4 Tz = conj_pauli4(U, 1 << q, 0); if (!is_C2_4(&Tz)) return 0;
        Mat4 Tx = conj_pauli4(U, 0, 1 << q); if (!is_C2_4(&Tx)) return 0;
    }
    return 1;
}
static int is_C4_4(const Mat4 *U) {
    for (int z = 0; z < 4; z++)
        for (int x = 0; x < 4; x++) {
            if (z == 0 && x == 0) continue;
            Mat4 T = conj_pauli4(U, z, x);
            if (!is_C3_4(&T)) return 0;
        }
    return 1;
}
static int is_C5_4(const Mat4 *U) {
    for (int z = 0; z < 4; z++)
        for (int x = 0; x < 4; x++) {
            if (z == 0 && x == 0) continue;
            Mat4 T = conj_pauli4(U, z, x);
            if (!is_C4_4(&T)) return 0;
        }
    return 1;
}
static int is_C6_4(const Mat4 *U) {
    for (int z = 0; z < 4; z++)
        for (int x = 0; x < 4; x++) {
            if (z == 0 && x == 0) continue;
            Mat4 T = conj_pauli4(U, z, x);
            if (!is_C5_4(&T)) return 0;
        }
    return 1;
}

static int level4(const Mat4 *U) {
    if (is_C1_4(U)) return 1;
    if (is_C2_4(U)) return 2;
    if (is_C3_4(U)) return 3;
    if (is_C4_4(U)) return 4;
    if (is_C5_4(U)) return 5;
    if (is_C6_4(U)) return 6;
    return 99;
}

static void print_mat4(const char *name, const Mat4 *A) {
    printf("%s (level C_%d):\n", name, level4(A));
    for (int r = 0; r < 4; r++) {
        printf("  ");
        for (int c = 0; c < 4; c++)
            printf("(%+.5f%+.5fi) ", creal(A->m[r][c]), cimag(A->m[r][c]));
        printf("\n");
    }
}

/* Re-use hash table from alg_twoqubit */
#define HT_BITS 19
#define HT_SIZE (1 << HT_BITS)
#define HT_MASK (HT_SIZE - 1)
#define MAX_POOL 200000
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
static int ht_insert(Mat4 A) {
    Mat4 C = canon_proj(A);
    uint32_t h = hash_canon(&C);
    for (int idx = ht_head[h]; idx != -1; idx = ht_next[idx])
        if (dist4(&pool[idx], &C) < 1e-5) return idx;
    int idx = pool_cnt++; pool[idx] = C;
    ht_next[idx] = ht_head[h]; ht_head[h] = idx;
    return -1 - idx;
}

static int normalize_inv(Mat4 M, Mat4 *out) {
    double complex tr = M.m[0][0]+M.m[1][1]+M.m[2][2]+M.m[3][3];
    if (cabs(tr) > 1e-5) return 0;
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

/* Compute an explicit unitary V0 in U(4) such that V0 Z0 V0^dag = B1 and V0 X0 V0^dag = A1!
 * Here Z0 = diag(1, -1, 1, -1) (qubit 0 = LSB), X0 swaps (0<->1) and (2<->3).
 * So the +1 eigenspace of B1 has dimension 2: pick orthonormal basis {|u0>, |u2>} for +1 eigenspace of B1.
 * Then |u1> = A1|u0> and |u3> = A1|u2> form an orthonormal basis for the -1 eigenspace of B1!
 * Putting columns [|u0>, |u1>, |u2>, |u3>] gives V0 with V0 Z0 V0^dag = B1 and V0 X0 V0^dag = A1!
 */
static Mat4 build_V0_from_pair(const Mat4 *A1, const Mat4 *B1) {
    /* Projector P+ = (I + B1)/2 */
    Mat4 Pp;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            Pp.m[i][j] = 0.5 * ((i==j ? 1.0 : 0.0) + B1->m[i][j]);
    /* Gram-Schmidt columns of Pp to get 2 orthonormal vectors u0, u2 */
    double complex vecs[2][4];
    int found = 0;
    for (int c = 0; c < 4 && found < 2; c++) {
        double complex v[4];
        for (int r = 0; r < 4; r++) v[r] = Pp.m[r][c];
        for (int k = 0; k < found; k++) {
            double complex dot = 0.0;
            for (int r = 0; r < 4; r++) dot += conj(vecs[k][r]) * v[r];
            for (int r = 0; r < 4; r++) v[r] -= dot * vecs[k][r];
        }
        double nrm = 0.0;
        for (int r = 0; r < 4; r++) nrm += creal(conj(v[r])*v[r]);
        nrm = sqrt(nrm);
        if (nrm > 1e-4) {
            for (int r = 0; r < 4; r++) vecs[found][r] = v[r] / nrm;
            found++;
        }
    }
    /* Compute u1 = A1 * u0, u3 = A1 * u2 */
    Mat4 V0;
    for (int r = 0; r < 4; r++) {
        V0.m[r][0] = vecs[0][r];
        V0.m[r][2] = vecs[1][r];
        double complex s1 = 0.0, s3 = 0.0;
        for (int k = 0; k < 4; k++) {
            s1 += A1->m[r][k] * vecs[0][k];
            s3 += A1->m[r][k] * vecs[1][k];
        }
        V0.m[r][1] = s1;
        V0.m[r][3] = s3;
    }
    return V0;
}

static Mat4 CLIFF2[12000], INV_POOL[5000];
static int CLIFF2_cnt = 0, INV_cnt = 0;

int main(void) {
    double s = 1.0 / sqrt(2.0);
    Mat4 ID = {{{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}}};
    Mat4 H0 = {{{s,s,0,0},{s,-s,0,0},{0,0,s,s},{0,0,s,-s}}};
    Mat4 H1 = {{{s,0,s,0},{0,s,0,s},{s,0,-s,0},{0,s,0,-s}}};
    Mat4 S0 = {{{1,0,0,0},{0,I,0,0},{0,0,1,0},{0,0,0,I}}};
    Mat4 S1 = {{{1,0,0,0},{0,1,0,0},{0,0,I,0},{0,0,0,I}}};
    Mat4 CX = {{{1,0,0,0},{0,1,0,0},{0,0,0,1},{0,0,1,0}}};
    Mat4 gens[5] = {H0, H1, S0, S1, CX};
    ht_reset(); ht_insert(ID);
    for (int q = 0; q < pool_cnt; q++)
        for (int g = 0; g < 5; g++) ht_insert(mul4(&pool[q], &gens[g]));
    CLIFF2_cnt = pool_cnt;
    for (int i = 0; i < CLIFF2_cnt; i++) CLIFF2[i] = pool[i];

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
    Mat4 base_inv[1000]; int base_cnt = 0;
    ht_reset();
    for (int a = 0; a < 8; a++)
        for (int c = 0; c < CLIFF2_cnt; c++) {
            Mat4 M = mul4(&Drep[a], &CLIFF2[c]), N;
            if (normalize_inv(M, &N) && ht_insert(N) < 0) base_inv[base_cnt++] = N;
        }
    ht_reset();
    for (int r = 0; r < Lcnt; r++)
        for (int i = 0; i < base_cnt; i++) {
            Mat4 U = conj4(&Lcoset[r], &base_inv[i]);
            if (ht_insert(U) < 0) INV_POOL[INV_cnt++] = U;
        }

    /* Find first anticommuting pair (A1, B1) with A1*B1 NOT in C_3(2)! */
    int found_pairs = 0;
    for (int i = 0; i < INV_cnt && found_pairs < 1; i++) {
        Mat4 B1 = INV_POOL[i];
        for (int j = 0; j < INV_cnt && found_pairs < 1; j++) {
            Mat4 A1 = INV_POOL[j];
            Mat4 AB = mul4(&A1, &B1), BA = mul4(&B1, &A1);
            double err = 0.0;
            for (int r = 0; r < 4; r++)
                for (int c = 0; c < 4; c++) {
                    double d = cabs(AB.m[r][c] + BA.m[r][c]);
                    if (d > err) err = d;
                }
            if (err < 1e-5 && !is_C3_4(&AB)) {
                found_pairs++;
                printf("FOUND NON-C3 ANTICOMMUTING PAIR (A1, B1) IN C_3(2)!\n");
                print_mat4("A1", &A1);
                print_mat4("B1", &B1);
                print_mat4("A1*B1", &AB);
                Mat4 V0 = build_V0_from_pair(&A1, &B1);
                print_mat4("V0", &V0);
                /* Verify V0 Z0 V0^dag == B1 and V0 X0 V0^dag == A1 */
                Mat4 cZ0 = conj_pauli4(&V0, 1, 0);
                Mat4 cX0 = conj_pauli4(&V0, 0, 1);
                Mat4 cZ1 = conj_pauli4(&V0, 2, 0);
                Mat4 cX1 = conj_pauli4(&V0, 0, 2);
                Mat4 cY1 = conj_pauli4(&V0, 2, 2);
                printf("Verify ||V0 Z0 V0^dag - B1|| = %.2e\n", dist4(&cZ0, &B1));
                printf("Verify ||V0 X0 V0^dag - A1|| = %.2e\n", dist4(&cX0, &A1));
                printf("Centralizer Pauli levels under V0:\n");
                printf("  V0 Z1 V0^dag: level C_%d\n", level4(&cZ1));
                printf("  V0 X1 V0^dag: level C_%d\n", level4(&cX1));
                printf("  V0 Y1 V0^dag: level C_%d\n", level4(&cY1));
                print_mat4("V0 Z1 V0^dag", &cZ1);
                print_mat4("V0 X1 V0^dag", &cX1);
                print_mat4("V0 Y1 V0^dag", &cY1);

                /* Check ALL centralizer elements V0 (I \otimes (n . sigma)) V0^dag over dense Bloch sphere!
                   Wait: even better, check exact axis directions and 1-qubit Clifford rotations!
                   Also check ALL 2-qubit C_4(2) gates in centralizer? First sweep n = (sin t cos p, sin t sin p, cos t)
                   at nice angles (multiples of pi/8)! */
                printf("\nScanning Bloch vectors n = (nx, ny, nz) for M(n) = V0 (I x n.sigma) V0^dag in C_3 or C_4:\n");
                int c3_dirs = 0, c4_dirs = 0, c5_dirs = 0;
                for (int it = 0; it <= 16; it++) {
                    double th = PI * it / 16.0;
                    for (int ip = 0; ip < 32; ip++) {
                        double ph = 2.0 * PI * ip / 32.0;
                        double nx = sin(th)*cos(ph), ny = sin(th)*sin(ph), nz = cos(th);
                        Mat4 M;
                        for (int r = 0; r < 4; r++)
                            for (int c = 0; c < 4; c++)
                                M.m[r][c] = nx*cX1.m[r][c] + ny*cY1.m[r][c] + nz*cZ1.m[r][c];
                        int lv = level4(&M);
                        if (lv <= 5) {
                            if (lv <= 3) c3_dirs++;
                            if (lv <= 4) c4_dirs++;
                            if (lv <= 5) c5_dirs++;
                            if (lv <= 4) {
                                printf("  HIT C_%d at th=%.3f*pi ph=%.3f*pi (n=%.4f,%.4f,%.4f)\n",
                                       lv, it/16.0, 2.0*ip/32.0, nx, ny, nz);
                            }
                        }
                    }
                }
                printf("Grid scan summary: C_3=%d, C_4=%d, C_5=%d\n", c3_dirs, c4_dirs, c5_dirs);
            }
        }
    }
    return 0;
}

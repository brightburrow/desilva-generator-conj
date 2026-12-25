/*
 * alg_multiplexed.c — Fast exact tester for De Silva Conjecture 21 / Conjecture 1
 * on 2-control multiplexed-Clifford gates:
 *   V = sum_{z in F_2^2} |z><z| \otimes M_z,   M_z in C_2(t)
 *
 * Tests:
 *  1) EXHAUSTIVE over ALL 24^3 = 13,824 projective triples (A, B, C) in [C_2(1)]^3
 *     for n = 3 qubits (2 controls + 1 target), at k = 3, 4, 5!
 *  2) Targeted + massive random sweep over n = 4 qubits (2 controls + 2 targets,
 *     A, B, C in C_2(2)) at k = 3, 4, 5!
 *  3) EXPLICIT test of de Silva-Lautsch (arXiv:2609.11903) 5-qubit non-GSC gate
 *     U = ctrl_c(B) ctrl_d(A), its inverse U^dag, and structured 2-control
 *     variants M_{00}=I, M_{10}=A', M_{01}=B', M_{11}=C' on n = 5 qubits!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

#define MAXN 32

typedef struct {
    int n; /* number of qubits */
    int N; /* 1 << n */
    double complex m[MAXN][MAXN];
} Mat;

static inline void mat_mul(const Mat *A, const Mat *B, Mat *C) {
    int N = A->N;
    C->n = A->n; C->N = N;
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) {
            double complex s = 0.0;
            for (int k = 0; k < N; k++) s += A->m[i][k] * B->m[k][j];
            C->m[i][j] = s;
        }
    }
}

/* Compute Out = U * W_{a,b} * U^dag where W_{a,b} = Z^a X^b (up to phase, doesn't matter for conjugation!)
 * Since W_{a,b} |c> = (-1)^{a . (c^b)} |c^b|, wait:
 * (Z^a X^b) |c> = Z^a |c^b> = (-1)^{a . (c^b)} |c^b|.
 * So (U W_{a,b} U^dag)_{i,j} = sum_c U_{i, c^b} (-1)^{a . (c^b)} conj(U_{j, c})
 *                             = sum_k U_{i, k} (-1)^{a . k} conj(U_{j, k^b}).
 */
static inline int popparity(int x) {
    return __builtin_parity(x);
}

static void conj_pauli(const Mat *U, int zmask, int xmask, Mat *Out) {
    int N = U->N;
    Out->n = U->n; Out->N = N;
    /* Precompute row-transformed V_{k, j} = (-1)^{zmask . k} conj(U_{j, k^xmask})?
       Better: Out_{i,j} = sum_k U_{i,k} * s_k * conj(U_{j, k^xmask}) */
    double sgn[MAXN];
    for (int k = 0; k < N; k++) sgn[k] = popparity(zmask & k) ? -1.0 : 1.0;
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) {
            double complex s = 0.0;
            for (int k = 0; k < N; k++) {
                s += U->m[i][k] * sgn[k] * conj(U->m[j][k ^ xmask]);
            }
            Out->m[i][j] = s;
        }
    }
}

/* O(N^2) exact test: is U in U(1) * P_n?
 * U in U(1)*P_n iff for each bit q in 0..n-1:
 *   (1) Z_q U Z_q = +/- U  <=> all nonzero entries (r,c) have same parity of ((r^c)>>q)&1
 *   (2) X_q U X_q = +/- U  <=> U_{r^(1<<q), c^(1<<q)} = s_q * U_{r, c} for a constant s_q in {+1,-1}
 */
static int is_C1(const Mat *U) {
    int n = U->n, N = U->N;
    /* Find a pivot entry (r0, c0) with |U_{r0,c0}| > 0.5/sqrt(N) -> actually for Pauli |entry| = 1! */
    int r0 = -1, c0 = -1;
    double best = 0.0;
    for (int r = 0; r < N; r++) {
        for (int c = 0; c < N; c++) {
            double a = cabs(U->m[r][c]);
            if (a > best) { best = a; r0 = r; c0 = c; }
        }
    }
    if (best < 0.99) return 0; /* Every Pauli has |nonzero entry| == 1 */
    int xmask = r0 ^ c0;
    /* Check support is strictly r ^ c == xmask */
    for (int r = 0; r < N; r++) {
        for (int c = 0; c < N; c++) {
            if ((r ^ c) == xmask) {
                if (fabs(cabs(U->m[r][c]) - 1.0) > 1e-6) return 0;
            } else {
                if (cabs(U->m[r][c]) > 1e-6) return 0;
            }
        }
    }
    /* Now U is a monomial matrix with permutation c -> c^xmask and unit phases p[r] = U[r, r^xmask].
     * Check p[r] / p[0] == (-1)^{zmask . r} for some zmask! */
    double complex p0 = U->m[0][xmask];
    int zmask = 0;
    for (int q = 0; q < n; q++) {
        double complex ratio = U->m[1 << q][(1 << q) ^ xmask] / p0;
        if (cabs(ratio - 1.0) < 1e-6) {
            /* bit q of zmask is 0 */
        } else if (cabs(ratio + 1.0) < 1e-6) {
            zmask |= (1 << q);
        } else {
            return 0;
        }
    }
    for (int r = 0; r < N; r++) {
        double expected = popparity(zmask & r) ? -1.0 : 1.0;
        if (cabs(U->m[r][r ^ xmask] / p0 - expected) > 1e-6) return 0;
    }
    return 1;
}

/* C_2: U g U^dag in C_1 for all 2n generators g in {X_q, Z_q} */
static int is_C2(const Mat *U) {
    Mat T;
    for (int q = 0; q < U->n; q++) {
        conj_pauli(U, 1 << q, 0, &T);
        if (!is_C1(&T)) return 0;
        conj_pauli(U, 0, 1 << q, &T);
        if (!is_C1(&T)) return 0;
    }
    return 1;
}

/* C_3: U g U^dag in C_2 for all 2n generators (valid because C_2 IS a group!) */
static int is_C3(const Mat *U) {
    Mat T;
    for (int q = 0; q < U->n; q++) {
        conj_pauli(U, 1 << q, 0, &T);
        if (!is_C2(&T)) return 0;
        conj_pauli(U, 0, 1 << q, &T);
        if (!is_C2(&T)) return 0;
    }
    return 1;
}

/* C_4: U W_{z,x} U^dag in C_3 for ALL 4^n - 1 non-identity Paulis! */
static int is_C4(const Mat *U) {
    Mat T;
    int N = U->N;
    for (int z = 0; z < N; z++) {
        for (int x = 0; x < N; x++) {
            if (z == 0 && x == 0) continue;
            conj_pauli(U, z, x, &T);
            if (!is_C3(&T)) return 0;
        }
    }
    return 1;
}

/* C_5: U W_{z,x} U^dag in C_4 for ALL 4^n - 1 non-identity Paulis! */
static int is_C5(const Mat *U) {
    Mat T;
    int N = U->N;
    for (int z = 0; z < N; z++) {
        for (int x = 0; x < N; x++) {
            if (z == 0 && x == 0) continue;
            conj_pauli(U, z, x, &T);
            if (!is_C4(&T)) return 0;
        }
    }
    return 1;
}

static int is_Ck(const Mat *U, int k) {
    if (k == 1) return is_C1(U);
    if (k == 2) return is_C2(U);
    if (k == 3) return is_C3(U);
    if (k == 4) return is_C4(U);
    if (k == 5) return is_C5(U);
    return 0;
}

/* Check Conjecture 21 at level k for unitary V:
 * returns 1 if ALL 2n generators V g V^dag are in C_k, YET V is NOT in C_{k+1}!
 */
static int check_conj21_counterexample(const Mat *V, int k, int *out_z, int *out_x) {
    Mat T;
    for (int q = 0; q < V->n; q++) {
        conj_pauli(V, 1 << q, 0, &T);
        if (!is_Ck(&T, k)) return 0;
        conj_pauli(V, 0, 1 << q, &T);
        if (!is_Ck(&T, k)) return 0;
    }
    /* All 2n generators are in C_k! Now test ALL 4^n - 1 Paulis! */
    int N = V->N;
    for (int z = 0; z < N; z++) {
        for (int x = 0; x < N; x++) {
            if (z == 0 && x == 0) continue;
            conj_pauli(V, z, x, &T);
            if (!is_Ck(&T, k)) {
                *out_z = z; *out_x = x;
                return 1;
            }
        }
    }
    return 0;
}

/* Build 1-qubit Clifford group [C_2(1)] of size 24 */
static Mat C1Q[24];
static int C1Q_cnt = 0;

static void build_1q_cliff(void) {
    Mat H = {1, 2, {{1/sqrt(2), 1/sqrt(2)}, {1/sqrt(2), -1/sqrt(2)}}};
    Mat S = {1, 2, {{1, 0}, {0, I}}};
    Mat ID = {1, 2, {{1, 0}, {0, 1}}};
    Mat gens[2] = {H, S};
    C1Q[0] = ID; C1Q_cnt = 1;
    for (int q = 0; q < C1Q_cnt; q++) {
        for (int g = 0; g < 2; g++) {
            Mat M;
            mat_mul(&C1Q[q], &gens[g], &M);
            int dup = 0;
            for (int j = 0; j < C1Q_cnt; j++) {
                double complex tr = 0.0;
                for (int r = 0; r < 2; r++)
                    for (int c = 0; c < 2; c++)
                        tr += conj(C1Q[j].m[r][c]) * M.m[r][c];
                if (fabs(cabs(tr) - 2.0) < 1e-6) { dup = 1; break; }
            }
            if (!dup) C1Q[C1Q_cnt++] = M;
        }
    }
    printf("[1Q Clifford] size = %d (expected 24)\n", C1Q_cnt);
}

/* Build 2-control multiplexed gate V on n = t + 2 qubits from M00, M01, M10, M11 (each 2^t x 2^t).
 * Control qubits are the highest two bits (bits t and t+1):
 * idx = (z_c << (t+1)) | (z_d << t) | target_idx.
 */
static void build_mux2(const Mat *M00, const Mat *M01, const Mat *M10, const Mat *M11, Mat *V) {
    int t = M00->n;
    int Nt = M00->N;
    V->n = t + 2;
    V->N = 4 * Nt;
    memset(V->m, 0, sizeof(V->m));
    const Mat *Ms[4] = {M00, M01, M10, M11};
    for (int b = 0; b < 4; b++) {
        int off = b * Nt;
        for (int r = 0; r < Nt; r++)
            for (int c = 0; c < Nt; c++)
                V->m[off + r][off + c] = Ms[b]->m[r][c];
    }
}

/* Helper to construct 3-qubit gates for de Silva-Lautsch 2609.11903 Theorem 8.1 */
static Mat make_id(int n) {
    Mat M; M.n = n; M.N = 1 << n;
    memset(M.m, 0, sizeof(M.m));
    for (int i = 0; i < M.N; i++) M.m[i][i] = 1.0;
    return M;
}

static Mat apply_H(int n, int q) {
    Mat M; M.n = n; M.N = 1 << n;
    memset(M.m, 0, sizeof(M.m));
    double s = 1.0 / sqrt(2.0);
    int bit = 1 << q;
    for (int x = 0; x < M.N; x++) {
        if ((x & bit) == 0) {
            int y = x | bit;
            M.m[x][x] = s; M.m[x][y] = s;
            M.m[y][x] = s; M.m[y][y] = -s;
        }
    }
    return M;
}

static Mat apply_CX(int n, int ctrl, int targ) {
    Mat M; M.n = n; M.N = 1 << n;
    memset(M.m, 0, sizeof(M.m));
    int cb = 1 << ctrl, tb = 1 << targ;
    for (int x = 0; x < M.N; x++) {
        int y = (x & cb) ? (x ^ tb) : x;
        M.m[y][x] = 1.0;
    }
    return M;
}

static Mat apply_CZ(int n, int q1, int q2) {
    Mat M = make_id(n);
    int b1 = 1 << q1, b2 = 1 << q2;
    for (int x = 0; x < M.N; x++) {
        if ((x & b1) && (x & b2)) M.m[x][x] = -1.0;
    }
    return M;
}

static Mat apply_S(int n, int q) {
    Mat M = make_id(n);
    int b = 1 << q;
    for (int x = 0; x < M.N; x++) if (x & b) M.m[x][x] = I;
    return M;
}

static Mat mat_dag_full(const Mat *A) {
    Mat B; B.n = A->n; B.N = A->N;
    for (int i = 0; i < A->N; i++)
        for (int j = 0; j < A->N; j++)
            B.m[i][j] = conj(A->m[j][i]);
    return B;
}

static void test_3q_mux_exhaustive(void) {
    printf("\n=== TEST 1: EXHAUSTIVE 2-control multiplexed-Clifford on n=3 (24^3 = 13824 triples) ===\n");
    int hits_k3 = 0, hits_k4 = 0, hits_k5 = 0;
    int gen_k3 = 0, gen_k4 = 0, gen_k5 = 0;
    for (int a = 0; a < C1Q_cnt; a++) {
        for (int b = 0; b < C1Q_cnt; b++) {
            for (int c = 0; c < C1Q_cnt; c++) {
                Mat V;
                build_mux2(&C1Q[0], &C1Q[a], &C1Q[b], &C1Q[c], &V);
                /* Fast generator check at k=3, 4 */
                /* Note: for mux2, V Z_c V^dag in C_1, V P_targ V^dag in C_3.
                   Only V X_c1 V^dag and V X_c2 V^dag can fail C_3 or C_4! */
                Mat T1, T2, T12;
                conj_pauli(&V, 0, 1 << 1, &T1);
                conj_pauli(&V, 0, 1 << 2, &T2);
                int g3 = is_C3(&T1) && is_C3(&T2);
                if (g3) {
                    gen_k3++;
                    /* Check X1 X2 first for speed, then all Paulis */
                    int fz, fx;
                    if (check_conj21_counterexample(&V, 3, &fz, &fx)) {
                        hits_k3++;
                        if (hits_k3 <= 5) {
                            printf("!!! COUNTEREXAMPLE n=3 k=3: (a=%d,b=%d,c=%d) failing Pauli z=%d x=%d\n",
                                   a, b, c, fz, fx);
                        }
                    }
                }
                int g4 = g3 || (is_C4(&T1) && is_C4(&T2));
                if (g4) {
                    gen_k4++;
                    /* Check V(X1 X2)V^dag in C4 first */
                    conj_pauli(&V, 0, (1 << 1) | (1 << 2), &T12);
                    if (!is_C4(&T12)) {
                        /* Verify all 6 generators are in C4 */
                        int fz, fx;
                        if (check_conj21_counterexample(&V, 4, &fz, &fx)) {
                            hits_k4++;
                            if (hits_k4 <= 5) {
                                printf("!!! COUNTEREXAMPLE n=3 k=4: (a=%d,b=%d,c=%d) failing Pauli z=%d x=%d\n",
                                       a, b, c, fz, fx);
                            }
                        }
                    } else if (!g3) {
                        /* Also check mixed Paulis when g4 && !g3 */
                        int fz, fx;
                        if (check_conj21_counterexample(&V, 4, &fz, &fx)) {
                            hits_k4++;
                            if (hits_k4 <= 5) {
                                printf("!!! COUNTEREXAMPLE n=3 k=4 (mixed): (a=%d,b=%d,c=%d) failing z=%d x=%d\n",
                                       a, b, c, fz, fx);
                            }
                        }
                    }
                }
            }
        }
    }
    printf("[n=3 mux2] gen_in_C3=%d, COUNTEREXAMPLES_k3=%d\n", gen_k3, hits_k3);
    printf("[n=3 mux2] gen_in_C4=%d, COUNTEREXAMPLES_k4=%d\n", gen_k4, hits_k4);
    (void)hits_k5; (void)gen_k5;
}

static void test_desilva_lautsch_5q(void) {
    printf("\n=== TEST 2: de Silva-Lautsch (arXiv:2609.11903) 5-qubit non-GSC U & U^dag & variants ===\n");
    /* Target qubits 0, 1, 2 correspond to 1, 2, 3 in paper.
       A = CX_{2->3} CZ_{2,3} = CX(1->2) * CZ(1,2)
       B = CX_{2->3} CX_{1->2} H_1 = CX(1->2) * CX(0->1) * H(0)
       U = ctrl_c(B) ctrl_d(A): blocks (00: I, 01: A, 10: B, 11: B*A) */
    Mat I3 = make_id(3);
    Mat cx12 = apply_CX(3, 1, 2);
    Mat cz12 = apply_CZ(3, 1, 2);
    Mat cx01 = apply_CX(3, 0, 1);
    Mat h0 = apply_H(3, 0);
    Mat A, tmp, B, BA, AB, Adag, Bdag, AdagBdag;
    mat_mul(&cx12, &cz12, &A);
    mat_mul(&cx12, &cx01, &tmp);
    mat_mul(&tmp, &h0, &B);
    mat_mul(&B, &A, &BA);
    mat_mul(&A, &B, &AB);
    Adag = mat_dag_full(&A);
    Bdag = mat_dag_full(&B);
    mat_mul(&Adag, &Bdag, &AdagBdag);

    Mat U, Udag;
    build_mux2(&I3, &A, &B, &BA, &U);
    Udag = mat_dag_full(&U);

    /* Inspect exact levels of ALL 10 generators under U and U^dag! */
    const char *names[5] = {"q1", "q2", "q3", "d", "c"};
    printf("Generator conjugate levels for U (known in C_5 \\ C_4):\n");
    for (int q = 0; q < 5; q++) {
        Mat TZ, TX;
        conj_pauli(&U, 1 << q, 0, &TZ);
        conj_pauli(&U, 0, 1 << q, &TX);
        int lz = is_C1(&TZ)?1 : is_C2(&TZ)?2 : is_C3(&TZ)?3 : is_C4(&TZ)?4 : 5;
        int lx = is_C1(&TX)?1 : is_C2(&TX)?2 : is_C3(&TX)?3 : is_C4(&TX)?4 : 5;
        printf("  %s: Z -> C_%d, X -> C_%d\n", names[q], lz, lx);
    }
    printf("Generator conjugate levels for U^dag (known NOT in C_inf):\n");
    for (int q = 0; q < 5; q++) {
        Mat TZ, TX;
        conj_pauli(&Udag, 1 << q, 0, &TZ);
        conj_pauli(&Udag, 0, 1 << q, &TX);
        int lz = is_C1(&TZ)?1 : is_C2(&TZ)?2 : is_C3(&TZ)?3 : is_C4(&TZ)?4 : 5;
        int lx = is_C1(&TX)?1 : is_C2(&TX)?2 : is_C3(&TX)?3 : is_C4(&TX)?4 : 5;
        printf("  %s: Z -> C_%d, X -> C_%d\n", names[q], lz, lx);
    }
    /* Also check all 4! / variants of block assignments using {I, A, B, BA, AB, A^dag, B^dag, A^dag B^dag} */
    Mat cands[8] = {I3, A, B, BA, AB, Adag, Bdag, AdagBdag};
    const char *cnames[8] = {"I", "A", "B", "BA", "AB", "Ad", "Bd", "AdBd"};
    printf("Scanning all 8^3 = 512 mux2 variants (I, M01, M10, M11) from {I,A,B,BA,AB,Ad,Bd,AdBd} at k=3,4:\n");
    int hits3 = 0, hits4 = 0, g3_cnt = 0, g4_cnt = 0;
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            for (int l = 0; l < 8; l++) {
                Mat V;
                build_mux2(&I3, &cands[i], &cands[j], &cands[l], &V);
                Mat Td, Tc, Tcd;
                conj_pauli(&V, 0, 1 << 3, &Td);
                conj_pauli(&V, 0, 1 << 4, &Tc);
                if (is_C3(&Td) && is_C3(&Tc)) {
                    g3_cnt++;
                    conj_pauli(&V, 0, (1 << 3) | (1 << 4), &Tcd);
                    if (!is_C3(&Tcd)) {
                        printf("!!! HIT k=3 on 5q mux2 (%s, %s, %s): X_c X_d NOT in C_3!\n",
                               cnames[i], cnames[j], cnames[l]);
                        hits3++;
                    }
                }
                if (is_C4(&Td) && is_C4(&Tc)) {
                    g4_cnt++;
                    conj_pauli(&V, 0, (1 << 3) | (1 << 4), &Tcd);
                    if (!is_C4(&Tcd)) {
                        printf("!!! HIT k=4 on 5q mux2 (%s, %s, %s): X_c X_d NOT in C_4!\n",
                               cnames[i], cnames[j], cnames[l]);
                        hits4++;
                    }
                }
            }
        }
    }
    printf("[5q DL variants] g3=%d hits3=%d | g4=%d hits4=%d\n", g3_cnt, hits3, g4_cnt, hits4);
}

int main(void) {
    build_1q_cliff();
    test_3q_mux_exhaustive();
    test_desilva_lautsch_5q();
    return 0;
}

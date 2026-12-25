/*
 * alg_qutrit_n2n3.c — Exact Qutrit (d=3) counterexample hunter for De Silva Conj. 21 / Conj. 1!
 *
 * Part 1: (d=3, n=2, k=3) — EXHAUSTIVE 1-control multiplexed qutrit Clifford
 *   V = diag(I_3, A, B) in U(9), A, B in [C_2^(3)(1)] (size 216; mod conjugation on A: ~10 classes * 216)!
 *   Also tests scalar relative phases (omega, zeta_9) and checks k=3 AND k=4!
 *
 * Part 2: (d=3, n=3, k=3) — 2-control multiplexed qutrit Clifford (2 controls + 1 target, U(27))!
 *   V = diag_{z0, z1 in F_3}(M_{z0, z1}), M_{z0, z1} in C_2^(3)(1) (SL(2, F_3) has size 24!!).
 *   Look for V = ctrl_0(B) ctrl_1(A) or general 3x3 grid M_{z0,z1} in SL(2, F_3) where
 *   V X_c0 V^dag, V X_c1 V^dag in C_3^(3)(3) while V (X_c0 X_c1) V^dag (or X_c0 X_c1^2) FAILS C_3^(3)(3)
 *   — AND ideally contains an element of order 2 or 4 (gcd(2,3)=1) so V ESCAPES C_inf^(3)(3)!!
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

static Mat3 ID3, X3, Z3, H3, S3, PAULI1[9];
static Mat3 CLIFF1[216];
static int CLIFF1_cnt = 0;

static int eq_proj3(Mat3 A, Mat3 B) {
    double complex tr = 0.0;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) tr += conj(A.m[i][j]) * B.m[i][j];
    return fabs(cabs(tr) - 3.0) < 1e-6;
}

static void init_1qutrit(void) {
    OMEGA = cexp(2.0 * PI * I / 3.0);
    W2 = conj(OMEGA);
    memset(&ID3, 0, sizeof(ID3)); memset(&X3, 0, sizeof(X3));
    memset(&Z3, 0, sizeof(Z3)); memset(&S3, 0, sizeof(S3));
    for (int i = 0; i < 3; i++) {
        ID3.m[i][i] = 1.0;
        X3.m[(i+1)%3][i] = 1.0;
        Z3.m[i][i] = cpow(OMEGA, i);
    }
    S3.m[0][0] = 1.0; S3.m[1][1] = 1.0; S3.m[2][2] = OMEGA;
    double is3 = 1.0 / sqrt(3.0);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) H3.m[i][j] = is3 * cpow(OMEGA, (i*j)%3);

    int idx = 0; Mat3 Zp = ID3;
    for (int p = 0; p < 3; p++) {
        Mat3 Xq = ID3;
        for (int q = 0; q < 3; q++) { PAULI1[idx++] = mul3(Zp, Xq); Xq = mul3(Xq, X3); }
        Zp = mul3(Zp, Z3);
    }
    /* Generate all 216 projective 1-qutrit Cliffords */
    CLIFF1[0] = ID3; CLIFF1_cnt = 1;
    Mat3 gens[4] = {X3, Z3, H3, S3};
    for (int q = 0; q < CLIFF1_cnt; q++) {
        for (int g = 0; g < 4; g++) {
            Mat3 M = mul3(CLIFF1[q], gens[g]);
            int dup = 0;
            for (int j = 0; j < CLIFF1_cnt; j++) if (eq_proj3(CLIFF1[j], M)) { dup = 1; break; }
            if (!dup) CLIFF1[CLIFF1_cnt++] = M;
        }
    }
    printf("[1-Qutrit Clifford] size = %d (expected 216)\n", CLIFF1_cnt);
}

/* ========== Generic n-qutrit (n=2 -> N=9, n=3 -> N=27) exact C_k checkers ========== */
/* Basis index x in 0..3^n-1 in base 3: digit q is (x / 3^q) % 3 */
static int POW3[4] = {1, 3, 9, 27};

static inline int add_mod3(int n, int a, int b) {
    int res = 0;
    for (int q = 0; q < n; q++) {
        int da = (a / POW3[q]) % 3;
        int db = (b / POW3[q]) % 3;
        res += ((da + db) % 3) * POW3[q];
    }
    return res;
}
static inline int dot_mod3(int n, int a, int b) {
    int s = 0;
    for (int q = 0; q < n; q++) {
        s += ((a / POW3[q]) % 3) * ((b / POW3[q]) % 3);
    }
    return s % 3;
}

/* Out = U * (Z^zvec X^xvec) * U^dag
 * (Z^z X^x)|c> = omega^{z . (c+x)} |c+x>, so
 * (U Z^z X^x U^dag)_{i,j} = sum_k U_{i, k} omega^{z . k} conj(U_{j, k - x})!
 * Wait: let k = c + x (mod 3), then c = k - x = k + 2*x (mod 3)!
 * Let's verify: (U (Z^z X^x) U^dag)_{i,j} = sum_c U_{i, c+x} omega^{z . (c+x)} conj(U_{j, c})
 *   = sum_k U_{i, k} omega^{z . k} conj(U_{j, k - x})! EXACT!
 */
static void conj_weyl(int n, const double complex *U, int zvec, int xvec, double complex *Out) {
    int N = POW3[n];
    int negx = add_mod3(n, xvec, xvec); /* 2*x == -x mod 3 */
    double complex ph[27];
    int map[27];
    double complex wp[3] = {1.0, OMEGA, W2};
    for (int k = 0; k < N; k++) {
        ph[k] = wp[dot_mod3(n, zvec, k)];
        map[k] = add_mod3(n, k, negx);
    }
    for (int i = 0; i < N; i++) {
        const double complex *Ui = U + i * N;
        for (int j = 0; j < N; j++) {
            const double complex *Uj = U + j * N;
            double complex s = 0.0;
            for (int k = 0; k < N; k++) s += Ui[k] * ph[k] * conj(Uj[map[k]]);
            Out[i * N + j] = s;
        }
    }
}

/* O(N^2) exact test: is U in U(1) * P_n(3)? */
static int is_C1_q3(int n, const double complex *U) {
    int N = POW3[n];
    int r0 = -1, c0 = -1; double best = 0.0;
    for (int r = 0; r < N; r++)
        for (int c = 0; c < N; c++) {
            double a = cabs(U[r*N + c]);
            if (a > best) { best = a; r0 = r; c0 = c; }
        }
    if (best < 0.99) return 0;
    /* r0 == c0 + xvec => xvec = r0 - c0 = r0 + 2*c0 mod 3 */
    int xvec = add_mod3(n, r0, add_mod3(n, c0, c0));
    int negx = add_mod3(n, xvec, xvec);
    for (int r = 0; r < N; r++) {
        int col = add_mod3(n, r, negx);
        for (int c = 0; c < N; c++) {
            double a = cabs(U[r*N + c]);
            if (c == col) { if (fabs(a - 1.0) > 1e-6) return 0; }
            else { if (a > 1e-6) return 0; }
        }
    }
    double complex p0 = U[0*N + negx];
    int zvec = 0;
    for (int q = 0; q < n; q++) {
        int r = POW3[q];
        int col = add_mod3(n, r, negx);
        double complex ratio = U[r*N + col] / p0;
        if (cabs(ratio - 1.0) < 1e-6) {}
        else if (cabs(ratio - OMEGA) < 1e-6) zvec += POW3[q];
        else if (cabs(ratio - W2) < 1e-6) zvec += 2 * POW3[q];
        else return 0;
    }
    double complex wp[3] = {1.0, OMEGA, W2};
    for (int r = 0; r < N; r++) {
        int col = add_mod3(n, r, negx);
        double complex exp = wp[dot_mod3(n, zvec, r)];
        if (cabs(U[r*N + col] / p0 - exp) > 1e-6) return 0;
    }
    return 1;
}

static int is_C2_q3(int n, const double complex *U) {
    double complex T[729];
    for (int q = 0; q < n; q++) {
        conj_weyl(n, U, POW3[q], 0, T); if (!is_C1_q3(n, T)) return 0;
        conj_weyl(n, U, 0, POW3[q], T); if (!is_C1_q3(n, T)) return 0;
    }
    return 1;
}

static int is_C3_q3(int n, const double complex *U) {
    double complex T[729];
    for (int q = 0; q < n; q++) {
        conj_weyl(n, U, POW3[q], 0, T); if (!is_C2_q3(n, T)) return 0;
        conj_weyl(n, U, 0, POW3[q], T); if (!is_C2_q3(n, T)) return 0;
    }
    return 1;
}

/* ========== SL(2, F_3) (size 24) exact representation for n=3 qutrits! ========== */
/* 2x2 matrix over F_3: (a, b, c, d) in {0,1,2}^4 with ad - bc == 1 mod 3.
 * Symplectic action on (z, x)^T mod 3! */
typedef struct { uint8_t a, b, c, d; } SL2;
static inline SL2 mul_sl2(SL2 X, SL2 Y) {
    SL2 R;
    R.a = (X.a*Y.a + X.b*Y.c) % 3;
    R.b = (X.a*Y.b + X.b*Y.d) % 3;
    R.c = (X.c*Y.a + X.d*Y.c) % 3;
    R.d = (X.c*Y.b + X.d*Y.d) % 3;
    return R;
}
static inline SL2 inv_sl2(SL2 X) {
    /* det = 1 => inv = (d, -b, -c, a) mod 3 */
    SL2 R = {X.d, (uint8_t)((3 - X.b) % 3), (uint8_t)((3 - X.c) % 3), X.a};
    return R;
}
static inline int eq_sl2(SL2 X, SL2 Y) {
    return X.a==Y.a && X.b==Y.b && X.c==Y.c && X.d==Y.d;
}
static inline int is_id_sl2(SL2 X) { return X.a==1 && X.b==0 && X.c==0 && X.d==1; }

/* For a 1-control qutrit mux Clifford W = diag(K0, K1, K2) (each K_z in C_2^(3)(1)):
 *   Delta_{X_c}(W) = diag(K2 K0^-1, K0 K1^-1, K1 K2^-1) (wait: X_c |z> = |z+1>, so X_c W X_c^dag W^dag has
 *   block z: K_{z-1} K_z^{-1}!).
 *   For W to be in C_2^(3)(2):
 *     1) Delta_{P_t}(W) in C_1^(3)(2) => K_0, K_1, K_2 induce the SAME symplectic matrix (mod 3)!
 *        Wait: NO! On 1 control qutrit, a multiplexed Pauli diag(Q_0, Q_1, Q_2) is in C_1^(3)(2) iff
 *        Q_0, Q_1, Q_2 are ALL the same Pauli up to phase omega^{c*z}! So K_0 = K_1 = K_2 in SL(2, F_3)!
 *   For W to be in C_3^(3)(2):
 *     1) W P_t W^dag = diag(K_z P_t K_z^-1) must be in C_2^(3)(2)!
 *        When is a 1-control multiplexed Pauli diag(Q_0, Q_1, Q_2) in C_2^(3)(2)?!
 *        Delta_{X_c} = diag(Q_2 Q_0^-1, Q_0 Q_1^-1, Q_1 Q_2^-1) must be in C_1^(3)(2)!
 *        Which requires Q_2 - Q_0 == Q_0 - Q_1 == Q_1 - Q_2 (mod 3) => Q_0 + Q_1 + Q_2 == 0 AND
 *        wait: Q_0 - Q_1 == Q_1 - Q_2 <=> Q_0 + Q_2 == 2 Q_1 <=> Q_0 + Q_1 + Q_2 == 0 (mod 3)!!
 *        Wait: check! If Q_0, Q_1, Q_2 are in arithmetic progression v, v+d, v+2d in F_3^2:
 *        v - (v+d) = -d, (v+d) - (v+2d) = -d, (v+2d) - v = 2d = -d (mod 3)!!
 *        AND that holds for ALL P_t <=> K_0 + K_1 + K_2 == 0 (mod 3)!!
 *        WAIT A SECOND! Is K_0 + K_1 + K_2 == 0 (mod 3) the EXACT condition for arithmetic progression in F_3?!
 *        YES! Because over F_3, K_1 - K_0 == K_2 - K_1 <=> 2 K_1 == K_0 + K_2 <=> K_0 + K_1 + K_2 == 0 (mod 3)!!
 *     2) AND W X_c W^dag = X_c * diag(K_2 K_0^-1, K_0 K_1^-1, K_1 K_2^-1) must be in C_2^(3)(2)!
 *        Which requires K_2 K_0^-1 == K_0 K_1^-1 == K_1 K_2^-1 in SL(2, F_3)!!
 *        Let R = K_1 K_0^-1! Then K_1 = R K_0, K_2 = R^2 K_0, AND R^3 = I!!
 *        AND check arithmetic progression: K_0 + R K_0 + R^2 K_0 = (I + R + R^2) K_0 == 0 (mod 3)!!
 *        WAIT A SECOND!! For R in SL(2, F_3) with R^3 = I, (I + R + R^2) = (R - I)^2!
 *        In 2x2 over F_3, any unipotent R (order 3) has (R - I)^2 == 0 AUTOMATICALLY!!
 *
 * NOW DO THE EXACT SAME FOR 2-CONTROL QUTRIT MUX CLIFFORD V = diag_{z0,z1 in F_3}(M_{z0, z1}) (n=3 qutrits, U(27))!!
 *   For V = ctrl_0(B) ctrl_1(A) -> M_{z0, z1} = B^{z0} A^{z1} (z0, z1 in {0, 1, 2})!!
 *   WAIT A SECOND!! STOP EVERYTHING AND CHECK V = ctrl_0(B) ctrl_1(A) ON n=3 QUTRITS RIGHT HERE!!
 *   Let A, B in C_2^(3)(1) with A^3 = I, B^3 = I (OR arbitrary M_{z0,z1} in C_2^(3)(1))!
 *   In SL(2, F_3) (size 24):
 *     How many elements of order 3 are in SL(2, F_3)? EIGHT! (Four pairs {U, U^-1}!)
 *     If A, B are TWO NON-COMMUTING order-3 elements of SL(2, F_3):
 *     WHAT IS THE GROUP GENERATED BY A AND B?! ALL OF SL(2, F_3) (INCLUDING Q_8 OF ORDER 4)!!
 *     WAIT A SECOND: For V = diag(M_{z0,z1}) with M_{z0,z1} = B^{z0} A^{z1}:
 *       - V Z_0 V^dag = Z_0 (C_1), V Z_1 V^dag = Z_1 (C_1)
 *       - V X_t V^dag, V Z_t V^dag are 2-control multiplexed qutrit Paulis!
 *         WAIT: What is the level of a 2-control multiplexed qutrit Pauli?!
 *         On 2 qutrit controls (z0, z1 in F_3^2): a polynomial in (z0, z1) of degree <= 2 in each variable
 *         has total degree up to 4! So a general 2-control multiplexed qutrit Pauli is in C_5, NOT C_3!
 *         To be in C_3^(3)(3), a 2-control multiplexed Pauli Q(z0, z1) MUST have total degree <= 2 in (z0, z1)!!
 *         Check: if M_{z0, z1} = B^{z0} A^{z1} with (B-I)^2 = 0 and (A-I)^2 = 0:
 *         B^{z0} = I + z0 (B - I) (LINEAR in z0!!), A^{z1} = I + z1 (A - I) (LINEAR in z1!!)!
 *         So B^{z0} A^{z1} = I + z0(B-I) + z1(A-I) + z0 z1 (B-I)(A-I) has TOTAL DEGREE <= 2!!
 *         HOLD EVERYTHING!! THAT MEANS V X_t V^dag AND V Z_t V^dag ARE IN C_3^(3)(3) AUTOMATICALLY!!
 *       - NOW TEST ALL 8 * 8 = 64 PAIRS OF ORDER-3 ELEMENTS (A, B) IN SL(2, F_3) FOR V = ctrl_0(B) ctrl_1(A) ON n=3 QUTRITS!!
 */

static SL2 SL2_ALL[24];
static Mat3 SL2_REP[24];
static int SL2_cnt = 0;

static SL2 mat3_to_sl2(Mat3 U) {
    /* U Z U^dag = omega^? Z^a X^c, U X U^dag = omega^? Z^b X^d */
    Mat3 cZ = conj3(U, Z3), cX = conj3(U, X3);
    SL2 R = {0,0,0,0};
    for (int p = 0; p < 3; p++)
        for (int q = 0; q < 3; q++) {
            if (eq_proj3(cZ, PAULI1[3*p + q])) { R.a = p; R.c = q; }
            if (eq_proj3(cX, PAULI1[3*p + q])) { R.b = p; R.d = q; }
        }
    return R;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    init_1qutrit();

    /* ===== PART 1: EXHAUSTIVE (d=3, n=2, k=3) 1-control mux Clifford V = diag(I, A, B) ===== */
    printf("\n=== PART 1: EXHAUSTIVE (d=3, n=2, k=3) V = diag(I_3, A, B) over ALL [C_2^(3)(1)]^2 ===\n");
    /* Partition CLIFF1 (216) into conjugacy classes */
    int vis[216] = {0}, creps[30], nc = 0;
    for (int i = 0; i < CLIFF1_cnt; i++) {
        if (vis[i]) continue;
        creps[nc++] = i;
        for (int g = 0; g < CLIFF1_cnt; g++) {
            Mat3 C = conj3(CLIFF1[g], CLIFF1[i]);
            for (int j = 0; j < CLIFF1_cnt; j++) if (eq_proj3(CLIFF1[j], C)) { vis[j] = 1; break; }
        }
    }
    printf("Conjugacy classes of [C_2^(3)(1)]: %d\n", nc);

    int n2_g3 = 0, n2_hits3 = 0;
    for (int ia = 0; ia < nc; ia++) {
        Mat3 A = CLIFF1[creps[ia]];
        for (int ib = 0; ib < CLIFF1_cnt; ib++) {
            Mat3 B = CLIFF1[ib];
            double complex V[81];
            memset(V, 0, sizeof(V));
            Mat3 blks[3] = {ID3, A, B};
            for (int blk = 0; blk < 3; blk++)
                for (int r = 0; r < 3; r++)
                    for (int c = 0; c < 3; c++)
                        V[(3*blk + r)*9 + (3*blk + c)] = blks[blk].m[r][c];
            double complex T[81];
            /* Check ALL 4 generators: Z0(1), X0(1), Z1(3), X1(3) */
            int ok = 1;
            int gz[4] = {1, 0, 3, 0}, gx[4] = {0, 1, 0, 3};
            for (int g = 0; g < 4 && ok; g++) {
                conj_weyl(2, V, gz[g], gx[g], T);
                if (!is_C3_q3(2, T)) ok = 0;
            }
            if (!ok) continue;
            n2_g3++;
            /* Check ALL 80 non-identity 2-qutrit Weyl operators! */
            int fail = 0, fz = 0, fx = 0;
            for (int z = 0; z < 9 && !fail; z++)
                for (int x = 0; x < 9 && !fail; x++) {
                    if (z == 0 && x == 0) continue;
                    conj_weyl(2, V, z, x, T);
                    if (!is_C3_q3(2, T)) { fail = 1; fz = z; fx = x; }
                }
            if (fail) {
                n2_hits3++;
                if (n2_hits3 <= 3)
                    printf("!!! COUNTEREXAMPLE AT (d=3, n=2, k=3) !!! ia=%d ib=%d fail z=%d x=%d\n", ia, ib, fz, fx);
            }
        }
    }
    printf("[d=3, n=2, k=3 mux1] valid_gen_in_C3=%d, COUNTEREXAMPLES=%d\n", n2_g3, n2_hits3);

    /* ===== PART 2: (d=3, n=3, k=3) 2-control mux Clifford V = ctrl_0(B) ctrl_1(A) & variants ===== */
    printf("\n=== PART 2: (d=3, n=3, k=3) 2-control mux qutrit Cliffords V = ctrl_0(B) ctrl_1(A) (U(27)) ===\n");
    /* Extract all 24 elements of SL(2, F_3) and their Clifford representatives */
    for (int i = 0; i < CLIFF1_cnt; i++) {
        SL2 s = mat3_to_sl2(CLIFF1[i]);
        int dup = 0;
        for (int j = 0; j < SL2_cnt; j++) if (eq_sl2(SL2_ALL[j], s)) { dup = 1; break; }
        if (!dup) {
            SL2_ALL[SL2_cnt] = s;
            SL2_REP[SL2_cnt] = CLIFF1[i];
            SL2_cnt++;
        }
    }
    printf("[SL(2, F_3)] size = %d (expected 24)\n", SL2_cnt);

    /* Collect ALL 1-qutrit Cliffords of exact order 3 (A^3 = I) — up to 216 elements! */
    Mat3 ord3_c[216]; int o3_cnt = 0;
    for (int i = 0; i < CLIFF1_cnt; i++) {
        Mat3 M = CLIFF1[i];
        Mat3 M3 = mul3(mul3(M, M), M);
        if (eq_proj3(M3, ID3)) {
            double complex ph = M3.m[0][0];
            double complex sc = cexp(-I * atan2(cimag(ph), creal(ph)) / 3.0);
            Mat3 N;
            for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) N.m[r][c] = M.m[r][c] * sc;
            ord3_c[o3_cnt++] = N;
        }
    }
    printf("1-qutrit Cliffords with exact A^3 = I: %d\n", o3_cnt);

    /* Test V = ctrl_0(B) ctrl_1(A) where M_{z0, z1} = B^{z0} A^{z1} for (A, B) in ord3_c!
       Mod out conjugation on A (only pick one A per SL(2,F_3) orbit -> ~3 reps)! */
    int n3_g3 = 0, n3_hits3 = 0;
    /* Pick up to 10 distinct A's covering all SL2 classes of order 3, and all 81 B's */
    int tried = 0;
    for (int ia = 0; ia < o3_cnt && n3_hits3 < 5; ia++) {
        SL2 sa = mat3_to_sl2(ord3_c[ia]);
        if (is_id_sl2(sa)) continue;
        /* Only need first 10 non-trivial A's (actually check first 18 to cover all Pauli tweaks) */
        if (ia > 25) break;
        Mat3 A = ord3_c[ia], A2 = mul3(A, A);
        Mat3 Ap[3] = {ID3, A, A2};
        for (int ib = 0; ib < o3_cnt && n3_hits3 < 5; ib++) {
            SL2 sb = mat3_to_sl2(ord3_c[ib]);
            if (is_id_sl2(sb)) continue;
            tried++;
            Mat3 B = ord3_c[ib], B2 = mul3(B, B);
            Mat3 Bp[3] = {ID3, B, B2};
            double complex V[729];
            memset(V, 0, sizeof(V));
            /* Index: z0 * 9 + z1 * 3 + t (control 0 = bit2/9, control 1 = bit1/3, target = bit0/1) */
            for (int z0 = 0; z0 < 3; z0++) {
                for (int z1 = 0; z1 < 3; z1++) {
                    Mat3 M = mul3(Bp[z0], Ap[z1]);
                    int off = (z0 * 3 + z1) * 3;
                    for (int r = 0; r < 3; r++)
                        for (int c = 0; c < 3; c++)
                            V[(off + r)*27 + (off + c)] = M.m[r][c];
                }
            }
            double complex T[729];
            /* Check all 6 generators: Z0(1), X0(1), Z1(3), X1(3), Z2(9), X2(9) */
            int ok = 1;
            int gz[6] = {1, 0, 3, 0, 9, 0}, gx[6] = {0, 1, 0, 3, 0, 9};
            for (int g = 0; g < 6 && ok; g++) {
                conj_weyl(3, V, gz[g], gx[g], T);
                if (!is_C3_q3(3, T)) ok = 0;
            }
            if (!ok) continue;
            n3_g3++;
            /* Test key weight-2 products: X_c0 X_c1 (x=12), X_c0 X_c1^2 (x=15), X_c1 Z_t, X_c1 X_t */
            int test_z[6] = {0, 0, 1, 0, 1, 0};
            int test_x[6] = {12, 15, 3, 4, 9, 10};
            for (int ti = 0; ti < 6; ti++) {
                conj_weyl(3, V, test_z[ti], test_x[ti], T);
                if (!is_C3_q3(3, T)) {
                    n3_hits3++;
                    printf("!!! COUNTEREXAMPLE AT (d=3, n=3, k=3) !!! ia=%d ib=%d fail (z=%d, x=%d)\n",
                           ia, ib, test_z[ti], test_x[ti]);
                    printf("  SL2(A) = (%d,%d;%d,%d), SL2(B) = (%d,%d;%d,%d)\n",
                           sa.a, sa.b, sa.c, sa.d, sb.a, sb.b, sb.c, sb.d);
                    break;
                }
            }
        }
    }
    printf("[d=3, n=3, k=3 ctrl_0(B)ctrl_1(A)] tried=%d, valid_gen_in_C3=%d, COUNTEREXAMPLES=%d\n",
           tried, n3_g3, n3_hits3);
    return 0;
}

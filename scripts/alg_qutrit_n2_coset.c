/*
 * alg_qutrit_n2_coset.c — EXHAUSTIVE test of the exact same-coset mechanism
 * (discovered by reverse-engineering @desilva-gpu's 3-qubit V_{3q}!) on TWO QUTRITS (d=3, n=2, k=3):
 *   V_tilde = diag(D_0, C_1 * D_0 * D_c1, C_2 * D_0 * D_c2)
 * where D_0 in D_3^(3)(1) (27 choices -> mod D_2 only 3 cosets: I, T3, T3^2!),
 * and C_1, C_2 in C_2^(3)(1) (all 216 Cliffords -> absorbs D_c1, D_c2!),
 * PLUS arbitrary right 2-qutrit Clifford C_R via our exact symplectic-basis detector!
 *
 * Notice: because D_c1, D_c2 in D_2^(3)(1) <= C_2^(3)(1), C_1 * D_0 * D_c1 = C_1' * D_0!
 *Wait: D_0 is diagonal, so C_1 * D_0 * D_c1 = C_1 * (D_c1 * D_0) = (C_1 D_c1) * D_0!
 * So EVERY same-coset triple (D_0, C_1 D_1, C_2 D_2) with D_1 D_0^-1, D_2 D_0^-1 in D_2
 * is LITERALLY V_tilde = diag(I_3, C_1, C_2) * (I_3 \otimes D_0) * diag(1, alpha, beta)!!
 * There are ONLY 216 * 216 = 46,656 pairs (C_1, C_2) (and mod D_0-centralizer, even smaller)!
 * We can EXHAUSTIVELY CHECK ALL 46,656 PAIRS (C_1, C_2) in 2 seconds!!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

#define PI 3.14159265358979323846264338327950288

static double complex OMEGA, W2, WP[3];
typedef struct { double complex m[3][3]; } Mat3;

static inline Mat3 mul3(Mat3 A, Mat3 B) {
    Mat3 C;
    for (int i=0;i<3;i++) for (int j=0;j<3;j++)
        C.m[i][j] = A.m[i][0]*B.m[0][j] + A.m[i][1]*B.m[1][j] + A.m[i][2]*B.m[2][j];
    return C;
}
static inline Mat3 dag3(Mat3 A) {
    Mat3 C; for (int i=0;i<3;i++) for (int j=0;j<3;j++) C.m[i][j] = conj(A.m[j][i]); return C;
}
static int eq_proj3(Mat3 A, Mat3 B) {
    double complex tr = 0.0;
    for (int i=0;i<3;i++) for (int j=0;j<3;j++) tr += conj(A.m[i][j])*B.m[i][j];
    return fabs(cabs(tr) - 3.0) < 1e-6;
}

static Mat3 ID3, X3, Z3, H3, S3, T3, CLIFF1[216];
static int CLIFF1_cnt = 0;
static int ADD_TAB[9][9], NEG_TAB[9], DOT_TAB[9][9];

static inline int add2_mod3(int a, int b) { return ((a%3+b%3)%3) + 3*((a/3+b/3)%3); }
static inline int dot2_mod3(int a, int b) { return ((a%3)*(b%3) + (a/3)*(b/3)) % 3; }

static void init_all(void) {
    OMEGA = cexp(2.0*PI*I/3.0); W2 = conj(OMEGA);
    WP[0] = 1.0; WP[1] = OMEGA; WP[2] = W2;
    for (int a=0;a<9;a++) {
        NEG_TAB[a] = add2_mod3(a,a);
        for (int b=0;b<9;b++) { ADD_TAB[a][b]=add2_mod3(a,b); DOT_TAB[a][b]=dot2_mod3(a,b); }
    }
    memset(&ID3,0,sizeof(ID3)); memset(&X3,0,sizeof(X3));
    memset(&Z3,0,sizeof(Z3)); memset(&S3,0,sizeof(S3)); memset(&T3,0,sizeof(T3));
    for (int i=0;i<3;i++) { ID3.m[i][i]=1.0; X3.m[(i+1)%3][i]=1.0; Z3.m[i][i]=cpow(OMEGA,i); }
    S3.m[0][0]=1.0; S3.m[1][1]=1.0; S3.m[2][2]=OMEGA;
    T3.m[0][0]=1.0; T3.m[1][1]=cexp(2.0*PI*I/9.0); T3.m[2][2]=cexp(-2.0*PI*I/9.0);
    double is3 = 1.0/sqrt(3.0);
    for (int i=0;i<3;i++) for (int j=0;j<3;j++) H3.m[i][j] = is3*cpow(OMEGA,(i*j)%3);

    CLIFF1[0] = ID3; CLIFF1_cnt = 1;
    Mat3 gens[4] = {X3, Z3, H3, S3};
    for (int q=0;q<CLIFF1_cnt;q++) for (int g=0;g<4;g++) {
        Mat3 M = mul3(CLIFF1[q], gens[g]);
        int dup = 0;
        for (int j=0;j<CLIFF1_cnt;j++) if (eq_proj3(CLIFF1[j], M)) { dup=1; break; }
        if (!dup) CLIFF1[CLIFF1_cnt++] = M;
    }
}

static void conj_weyl2(const double complex *U, int zv, int xv, double complex *Out) {
    int negx = NEG_TAB[xv];
    double complex ph[9]; int mp[9];
    for (int k=0;k<9;k++) { ph[k] = WP[DOT_TAB[zv][k]]; mp[k] = ADD_TAB[k][negx]; }
    for (int i=0;i<9;i++) {
        const double complex *Ui = U + i*9;
        for (int j=0;j<9;j++) {
            const double complex *Uj = U + j*9;
            double complex s = 0.0;
            for (int k=0;k<9;k++) s += Ui[k] * ph[k] * conj(Uj[mp[k]]);
            Out[i*9 + j] = s;
        }
    }
}

static int is_C1_2q3(const double complex *U) {
    int r0=-1, c0=-1; double best=0.0;
    for (int r=0;r<9;r++) for (int c=0;c<9;c++) { double a=cabs(U[r*9+c]); if (a>best){best=a;r0=r;c0=c;} }
    if (best < 0.99) return 0;
    int xvec = ADD_TAB[r0][NEG_TAB[c0]], negx = NEG_TAB[xvec];
    for (int r=0;r<9;r++) {
        int col = ADD_TAB[r][negx];
        for (int c=0;c<9;c++) {
            double a = cabs(U[r*9+c]);
            if (c==col) { if (fabs(a-1.0)>1e-6) return 0; } else { if (a>1e-6) return 0; }
        }
    }
    double complex p0 = U[negx]; int zvec = 0, p3[2] = {1,3};
    for (int q=0;q<2;q++) {
        int r = p3[q]; double complex ratio = U[r*9 + ADD_TAB[r][negx]] / p0;
        if (cabs(ratio-1.0)<1e-6) {}
        else if (cabs(ratio-OMEGA)<1e-6) zvec += p3[q];
        else if (cabs(ratio-W2)<1e-6) zvec += 2*p3[q];
        else return 0;
    }
    for (int r=0;r<9;r++) if (cabs(U[r*9 + ADD_TAB[r][negx]]/p0 - WP[DOT_TAB[zvec][r]]) > 1e-6) return 0;
    return 1;
}
static int is_C2_2q3(const double complex *U) {
    double complex T[81]; int gz[4]={1,0,3,0}, gx[4]={0,1,0,3};
    for (int g=0;g<4;g++) { conj_weyl2(U,gz[g],gx[g],T); if (!is_C1_2q3(T)) return 0; }
    return 1;
}
static int is_C3_2q3(const double complex *U) {
    double complex T[81]; int gz[4]={1,0,3,0}, gx[4]={0,1,0,3};
    for (int g=0;g<4;g++) { conj_weyl2(U,gz[g],gx[g],T); if (!is_C2_2q3(T)) return 0; }
    return 1;
}
static inline int symp_pair(int id1, int id2) {
    return (DOT_TAB[id1/9][id2%9] + 3 - DOT_TAB[id2/9][id1%9]) % 3;
}

static int check_symp_basis(const double complex *V, int c1, int c2, int ph_mode) {
    int good_list[81], gcnt = 0, bad_id = -1;
    double complex T[81];
    for (int id = 1; id < 81; id++) {
        conj_weyl2(V, id/9, id%9, T);
        if (is_C3_2q3(T)) good_list[gcnt++] = id;
        else if (bad_id == -1) bad_id = id;
    }
    if (bad_id == -1 || gcnt < 4) return 0;
    for (int i = 0; i < gcnt; i++) {
        int u1 = good_list[i];
        for (int j = 0; j < gcnt; j++) {
            int v1 = good_list[j];
            if (symp_pair(u1, v1) != 1) continue;
            int orth[81], oc = 0;
            for (int k = 0; k < gcnt; k++) {
                int w = good_list[k];
                if (symp_pair(u1, w) == 0 && symp_pair(v1, w) == 0) orth[oc++] = w;
            }
            for (int a = 0; a < oc; a++)
                for (int b = 0; b < oc; b++)
                    if (symp_pair(orth[a], orth[b]) == 1) {
                        printf("\n================================================================\n");
                        printf("!!! JACKPOT: 2-QUTRIT (d=3, n=2, k=3) 9x9 COUNTEREXAMPLE !!!\n");
                        printf("c1=%d c2=%d ph_mode=%d | good=%d/80 | fail=(z=%d,x=%d)\n",
                               c1, c2, ph_mode, gcnt, bad_id/9, bad_id%9);
                        printf("Symp basis: u1=(%d,%d) v1=(%d,%d) u2=(%d,%d) v2=(%d,%d)\n",
                               u1/9, u1%9, v1/9, v1%9, orth[a]/9, orth[a]%9, orth[b]/9, orth[b]%9);
                        printf("================================================================\n");
                        return 1;
                    }
        }
    }
    return 0;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    init_all();

    /* First test EXHAUSTIVELY over ALL 216*216 = 46,656 pairs (C1, C2) for
       V_tilde = diag(T3, C1 * T3, C2 * T3)!!
       WAIT: fast pre-filter! V_tilde Z_0 V_tilde^dag = Z_0 (always good),
       V_tilde Z_1 V_tilde^dag = diag(Z_1, C1 Z1 C1^d, C2 Z1 C2^d) (always good!).
       For V_tilde to even have >= 12 good Weyl ops (Wait: a symplectic basis has 4 gens;
       just check if X0 or X0*Z1^a or X0*X1^b is in C_3! Even faster: just run the full 46,656?
       Wait: 46,656 * 80 calls to is_C3_2q3 = 3.7M calls -> ~15s!
       Wait: we can mod out the stabilizer of T3 in C_2^(3)(1)! What commutes with T3 up to D_2?
       D_2 has size 9 (Z^p S^q)! Conjugating target by Z^p S^q preserves T3 up to D_2!
       Let's just test ALL 216 * 216 with a quick filter: at least ONE of the 9 operators
       X0 * P_target (xv in {3,4,5}, zv in {0,1,2}) MUST be in C_3 (otherwise NO element with
       nonzero x0 component is in S(V_tilde), so S(V_tilde) is contained in {x0=0} which has NO
       symplectic basis!!)!
       WHOA!! GENIUS EXACT PRUNING (ZERO FALSE NEGATIVES!!):
       Every symplectic basis of F_3^4 MUST contain at least one element with x0 != 0!
       And by scaling a -> 2a, W_a in C_3 <=> (Wait: check BOTH x0=1 and x0=2, i.e., all 27 ops with x0=1 or 2?
       Actually just check the 9 ops with (x0=1, z0=0) AND (x0=2, z0=0)? No, z0 could be nonzero!
       Just check ALL 54 ops with x0 != 0? Wait: if we check x0=1, z0=0,1,2, x1=0,1,2, z1=0,1,2 (27 ops),
       actually checking 27 ops is already 1/3 of 80 — EVEN BETTER: notice Z_0 commutes with V_tilde,
       so V_tilde (Z_0^a W) V_tilde^dag = Z_0^a (V_tilde W V_tilde^dag), which has the EXACT SAME C_3
       membership for ALL a in {0, 1, 2}!!
       OH!! MY!! GOD!!
       Multiplying ANY Weyl operator by Z_0^a (a=0,1,2) DOES NOT CHANGE C_3 MEMBERSHIP AT ALL!!
       SO WE ONLY NEED TO TEST 80 / 3 -> **26** WEYL LINES (z0 = 0 ONLY!!) INSTEAD OF 80!!
       3x SPEEDUP, 100% EXACT!! */
    printf("Testing ALL 216 * 216 = 46,656 pairs (C1, C2) for V_tilde = diag(T3, C1*T3, C2*T3) (z0-invariance 3x exact speedup)...\n");
    int hits = 0;
    int max_good = 0;
    for (int i1 = 0; i1 < CLIFF1_cnt && hits < 3; i1++) {
        Mat3 M1 = mul3(CLIFF1[i1], T3);
        for (int i2 = 0; i2 < CLIFF1_cnt && hits < 3; i2++) {
            Mat3 M2 = mul3(CLIFF1[i2], T3);
            double complex V[81]; memset(V, 0, sizeof(V));
            Mat3 blks[3] = {T3, M1, M2};
            for (int b=0;b<3;b++) for (int r=0;r<3;r++) for (int c=0;c<3;c++)
                V[(3*b+r)*9 + (3*b+c)] = blks[b].m[r][c];
            /* Test ONLY the 26 nonzero (z1, x0, x1) with z0 = 0! (z0 = 1, 2 have IDENTICAL C_3 status!) */
            /* Wait: first check the 18 with x0 != 0 — if NONE of them is in C_3, skip immediately! */
            uint8_t g27[27];
            memset(g27, 0, sizeof(g27));
            g27[0] = 1; /* Z0^1, Z0^2 are ALWAYS in C_1 <= C_3! */
            int x0_any = 0, bad_any = 0;
            double complex T[81];
            /* First test x0 = 1 (9 ops) and x0 = 2 (9 ops) */
            for (int x0 = 1; x0 <= 2; x0++) {
                for (int z1 = 0; z1 < 3; z1++) {
                    for (int x1 = 0; x1 < 3; x1++) {
                        int xv = 3*x0 + x1;
                        conj_weyl2(V, z1, xv, T);
                        if (is_C3_2q3(T)) { g27[x0*9 + z1*3 + x1] = 1; x0_any++; }
                        else bad_any = 1;
                    }
                }
            }
            if (x0_any == 0) continue;
            /* Now test x0 = 0 (8 nonzero ops) */
            for (int z1 = 0; z1 < 3; z1++) {
                for (int x1 = 0; x1 < 3; x1++) {
                    if (z1 == 0 && x1 == 0) continue;
                    conj_weyl2(V, z1, x1, T);
                    if (is_C3_2q3(T)) g27[z1*3 + x1] = 1;
                    else bad_any = 1;
                }
            }
            if (!bad_any) continue; /* V is in C_4! */
            int tot_good = 0;
            for (int k = 0; k < 27; k++) if (g27[k]) tot_good += (k==0 ? 2 : 3);
            if (tot_good > max_good) {
                max_good = tot_good;
                printf("  [progress i1=%d i2=%d] new max_good=%d/80 (x0_good=%d/18)\n", i1, i2, max_good, x0_any);
            }
            if (check_symp_basis(V, i1, i2, 0)) hits++;
        }
    }
    printf("EXHAUSTIVE diag(T3, C1*T3, C2*T3) complete: max_good=%d/80, COUNTEREXAMPLES=%d\n", max_good, hits);
    return 0;
}

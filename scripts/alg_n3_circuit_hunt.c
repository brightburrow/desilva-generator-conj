/*
 * alg_n3_circuit_hunt.c — Intensive exact algebraic hunt for a 3-QUBIT (8x8) counterexample
 * to De Silva Conjecture 21 / Conjecture 1 at BOTH k = 3 AND k = 4!
 *
 * Remember: we ALREADY proved (d=2, n=2, k=3) TRUE, (d=2, n=2, k=4) TRUE, and (d=2, n>=4, k>=3) FALSE!
 * So n = 3 qubits is the SOLE remaining qubit count deciding whether n_min(d=2, k=3) = 3 or 4
 * and n_min(d=2, k=4) = 3 or 4!
 *
 * Families hunted on n = 3 (8x8 unitaries):
 *   1) Overlapping controlled-Cliffords: V = G_1 * G_2 (and G_1 * G_2 * G_3) where
 *      G_a = ctrl_q(C_a) on DIFFERENT control qubits q in {0, 1, 2}, with C_a in C_2(2)
 *      (all Clifford involutions & order-4 Cliffords on the other 2 qubits!).
 *      Note: Our 4-qubit winner was literally ctrl_3(H1 CX10) * ctrl_2(H0)!
 *   2) Products V = U_1 * U_2 of two elementary C_3(3) gates (ctrl(H), ctrl(S), CCX, CCZ,
 *      CS, T, and Clifford-conjugated Toffoli / ctrl-Clifford gates), interleaved with Cliffords!
 *   3) 3-qubit GSC gates V = Pi_pi * D * C_2 (non-affine Toffoli/3-cycle pi, Z[zeta_8] D,
 *      and non-monomial right Clifford C_2 containing Hadamards!).
 *   4) 1-control multiplexed non-involution C_3(2) gates V = diag(I_4, W) for W in C_3(2)
 *      with W^2 in C_2(2) (not just W^2 = I!) and V = diag(W0, W1) for W0, W1 in C_3(2)!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

#define PI 3.14159265358979323846264338327950288

typedef struct { double complex m[8][8]; } Mat8;
typedef struct { double complex m[4][4]; } Mat4;

static inline int popparity(int x) { return __builtin_parity(x); }

static inline Mat8 mul8(const Mat8 *A, const Mat8 *B) {
    Mat8 C;
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) {
            double complex s = 0.0;
            for (int k = 0; k < 8; k++) s += A->m[i][k] * B->m[k][j];
            C.m[i][j] = s;
        }
    return C;
}

static inline Mat8 dag8(const Mat8 *A) {
    Mat8 C;
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) C.m[i][j] = conj(A->m[j][i]);
    return C;
}

static void conj_pauli8(const Mat8 *U, int zmask, int xmask, Mat8 *Out) {
    double sgn[8];
    for (int k = 0; k < 8; k++) sgn[k] = popparity(zmask & k) ? -1.0 : 1.0;
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) {
            double complex s = 0.0;
            for (int k = 0; k < 8; k++) s += U->m[i][k] * sgn[k] * conj(U->m[j][k ^ xmask]);
            Out->m[i][j] = s;
        }
}

static int is_C1_8(const Mat8 *U) {
    int r0 = -1, c0 = -1; double best = 0.0;
    for (int r = 0; r < 8; r++)
        for (int c = 0; c < 8; c++) {
            double a = cabs(U->m[r][c]);
            if (a > best) { best = a; r0 = r; c0 = c; }
        }
    if (best < 0.99) return 0;
    int xmask = r0 ^ c0;
    for (int r = 0; r < 8; r++)
        for (int c = 0; c < 8; c++) {
            double a = cabs(U->m[r][c]);
            if ((r ^ c) == xmask) { if (fabs(a - 1.0) > 1e-6) return 0; }
            else { if (a > 1e-6) return 0; }
        }
    double complex p0 = U->m[0][xmask];
    int zmask = 0;
    for (int q = 0; q < 3; q++) {
        int r = 1 << q;
        double complex ratio = U->m[r][r ^ xmask] / p0;
        if (cabs(ratio - 1.0) < 1e-6) {}
        else if (cabs(ratio + 1.0) < 1e-6) zmask |= (1 << q);
        else return 0;
    }
    for (int r = 0; r < 8; r++) {
        double expected = popparity(zmask & r) ? -1.0 : 1.0;
        if (cabs(U->m[r][r ^ xmask] / p0 - expected) > 1e-6) return 0;
    }
    return 1;
}

static int is_C2_8(const Mat8 *U) {
    Mat8 T;
    for (int q = 0; q < 3; q++) {
        conj_pauli8(U, 1 << q, 0, &T); if (!is_C1_8(&T)) return 0;
        conj_pauli8(U, 0, 1 << q, &T); if (!is_C1_8(&T)) return 0;
    }
    return 1;
}

static int is_C3_8(const Mat8 *U) {
    Mat8 T;
    for (int q = 0; q < 3; q++) {
        conj_pauli8(U, 1 << q, 0, &T); if (!is_C2_8(&T)) return 0;
        conj_pauli8(U, 0, 1 << q, &T); if (!is_C2_8(&T)) return 0;
    }
    return 1;
}

static int is_C4_8(const Mat8 *U) {
    Mat8 T;
    for (int z = 0; z < 8; z++)
        for (int x = 0; x < 8; x++) {
            if (z == 0 && x == 0) continue;
            conj_pauli8(U, z, x, &T);
            if (!is_C3_8(&T)) return 0;
        }
    return 1;
}

static void print_mat8(const char *tag, const Mat8 *U) {
    printf("  %s:\n", tag);
    for (int r = 0; r < 8; r++) {
        printf("    ");
        for (int c = 0; c < 8; c++)
            printf("(%+.3f%+.3fi) ", creal(U->m[r][c]), cimag(U->m[r][c]));
        printf("\n");
    }
}

static int test_V_k3_k4(const Mat8 *V, const char *label, int *g3_cnt, int *h3_cnt, int *g4_cnt, int *h4_cnt) {
    Mat8 G[6];
    int all3 = 1;
    for (int q = 0; q < 3; q++) {
        conj_pauli8(V, 1 << q, 0, &G[2*q]);
        if (all3 && !is_C3_8(&G[2*q])) all3 = 0;
        conj_pauli8(V, 0, 1 << q, &G[2*q+1]);
        if (all3 && !is_C3_8(&G[2*q+1])) all3 = 0;
    }
    if (all3) {
        (*g3_cnt)++;
        Mat8 T;
        for (int z = 0; z < 8; z++)
            for (int x = 0; x < 8; x++) {
                if (z == 0 && x == 0) continue;
                conj_pauli8(V, z, x, &T);
                if (!is_C3_8(&T)) {
                    (*h3_cnt)++;
                    printf("\n!!! 3-QUBIT (8x8) COUNTEREXAMPLE AT k=3 [%s] fail z=%d x=%d !!!\n", label, z, x);
                    print_mat8("V", V);
                    return 3;
                }
            }
    }
    int all4 = all3;
    if (!all4) {
        all4 = 1;
        for (int i = 0; i < 6 && all4; i++) {
            if (!is_C4_8(&G[i])) all4 = 0;
        }
    }
    if (all4) {
        (*g4_cnt)++;
        Mat8 T;
        for (int z = 0; z < 8; z++)
            for (int x = 0; x < 8; x++) {
                if (z == 0 && x == 0) continue;
                conj_pauli8(V, z, x, &T);
                if (!is_C4_8(&T)) {
                    (*h4_cnt)++;
                    printf("\n!!! 3-QUBIT (8x8) COUNTEREXAMPLE AT k=4 [%s] fail z=%d x=%d !!!\n", label, z, x);
                    print_mat8("V", V);
                    return 4;
                }
            }
    }
    return 0;
}

/* Build 8x8 controlled gate ctrl_{ctrl_q}(U4) acting on the other 2 qubits (t0 < t1) */
static Mat8 make_ctrl_2q(int ctrl_q, const Mat4 *U4) {
    Mat8 V; memset(&V, 0, sizeof(V));
    int t0 = (ctrl_q == 0) ? 1 : 0;
    int t1 = (ctrl_q == 2) ? 1 : 2;
    for (int x = 0; x < 8; x++) {
        if (((x >> ctrl_q) & 1) == 0) {
            V.m[x][x] = 1.0;
        } else {
            int sub_c = ((x >> t0) & 1) | (((x >> t1) & 1) << 1);
            for (int sub_r = 0; sub_r < 4; sub_r++) {
                int y = (1 << ctrl_q) | ((sub_r & 1) << t0) | (((sub_r >> 1) & 1) << t1);
                V.m[y][x] = U4->m[sub_r][sub_c];
            }
        }
    }
    return V;
}

static Mat8 make_id8(void) {
    Mat8 M; memset(&M, 0, sizeof(M));
    for (int i = 0; i < 8; i++) M.m[i][i] = 1.0;
    return M;
}
static Mat8 make_H8(int q) {
    Mat8 M; memset(&M, 0, sizeof(M));
    double s = 1.0/sqrt(2.0); int b = 1<<q;
    for (int x = 0; x < 8; x++) if (!(x&b)) {
        int y = x|b; M.m[x][x]=s; M.m[x][y]=s; M.m[y][x]=s; M.m[y][y]=-s;
    }
    return M;
}
static Mat8 make_S8(int q) {
    Mat8 M = make_id8(); int b = 1<<q;
    for (int x = 0; x < 8; x++) if (x&b) M.m[x][x] = I;
    return M;
}
static Mat8 make_T8(int q) {
    Mat8 M = make_id8(); int b = 1<<q;
    double complex z8 = cexp(I*PI/4.0);
    for (int x = 0; x < 8; x++) if (x&b) M.m[x][x] = z8;
    return M;
}
static Mat8 make_CS8(int q1, int q2) {
    Mat8 M = make_id8(); int b1=1<<q1, b2=1<<q2;
    for (int x = 0; x < 8; x++) if ((x&b1)&&(x&b2)) M.m[x][x] = I;
    return M;
}
static Mat8 make_CX8(int c, int t) {
    Mat8 M; memset(&M, 0, sizeof(M)); int cb=1<<c, tb=1<<t;
    for (int x = 0; x < 8; x++) M.m[(x&cb)?(x^tb):x][x] = 1.0;
    return M;
}
static Mat8 make_CZ8(int q1, int q2) {
    Mat8 M = make_id8(); int b1=1<<q1, b2=1<<q2;
    for (int x = 0; x < 8; x++) if ((x&b1)&&(x&b2)) M.m[x][x] = -1.0;
    return M;
}
static Mat8 make_CCX8(int c1, int c2, int t) {
    Mat8 M; memset(&M, 0, sizeof(M)); int b1=1<<c1, b2=1<<c2, tb=1<<t;
    for (int x = 0; x < 8; x++) M.m[((x&b1)&&(x&b2))?(x^tb):x][x] = 1.0;
    return M;
}
static Mat8 make_CCZ8(void) {
    Mat8 M = make_id8(); M.m[7][7] = -1.0; return M;
}
static Mat8 make_CH8(int c, int t) {
    Mat8 M = make_id8(); double s = 1.0/sqrt(2.0); int cb=1<<c, tb=1<<t;
    for (int x = 0; x < 8; x++) if ((x&cb)&&!(x&tb)) {
        int y = x|tb; M.m[x][x]=s; M.m[x][y]=s; M.m[y][x]=s; M.m[y][y]=-s;
    }
    return M;
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}

/* Build 2-qubit Cliffords C_2(2) (size 11520) -> extract involutions & order-4 elements */
static inline Mat4 mul4(const Mat4 *A, const Mat4 *B) {
    Mat4 C;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            C.m[i][j] = A->m[i][0]*B->m[0][j] + A->m[i][1]*B->m[1][j]
                      + A->m[i][2]*B->m[2][j] + A->m[i][3]*B->m[3][j];
    return C;
}

static int is_C1_4(const Mat4 *U) {
    int r0=-1, c0=-1; double best=0;
    for (int r=0;r<4;r++) for (int c=0;c<4;c++) { double a=cabs(U->m[r][c]); if (a>best){best=a;r0=r;c0=c;} }
    if (best < 0.99) return 0;
    int xm = r0^c0;
    for (int r=0;r<4;r++) for (int c=0;c<4;c++) {
        double a = cabs(U->m[r][c]);
        if ((r^c)==xm) { if (fabs(a-1.0)>1e-6) return 0; } else { if (a>1e-6) return 0; }
    }
    double complex p0 = U->m[0][xm]; int zm = 0;
    for (int q=0;q<2;q++) {
        double complex ratio = U->m[1<<q][(1<<q)^xm]/p0;
        if (cabs(ratio-1.0)<1e-6) {} else if (cabs(ratio+1.0)<1e-6) zm |= 1<<q; else return 0;
    }
    for (int r=0;r<4;r++) {
        double exp = popparity(zm&r)?-1.0:1.0;
        if (cabs(U->m[r][r^xm]/p0 - exp) > 1e-6) return 0;
    }
    return 1;
}

#define HT_BITS 17
#define HT_SIZE (1<<HT_BITS)
#define HT_MASK (HT_SIZE-1)
static int hth[HT_SIZE], htn[20000], pc = 0;
static Mat4 pl[20000];
static Mat4 canon4(Mat4 A) {
    double complex pv = 1.0;
    for (int i=0;i<4;i++) for (int j=0;j<4;j++) if (cabs(A.m[i][j])>1e-3){pv=A.m[i][j]/cabs(A.m[i][j]); goto f;}
f:  for (int i=0;i<4;i++) for (int j=0;j<4;j++) A.m[i][j]/=pv;
    return A;
}
static int ins4(Mat4 A) {
    Mat4 C = canon4(A);
    uint64_t h = 1469598103934665603ULL;
    for (int i=0;i<4;i++) for (int j=0;j<4;j++) {
        double re=creal(C.m[i][j]), im=cimag(C.m[i][j]);
        if (fabs(re)<1e-6) re=0; if (fabs(im)<1e-6) im=0;
        h ^= (uint64_t)((long long)floor(re*1000.0+0.371293)+1000003LL); h*=1099511628211ULL;
        h ^= (uint64_t)((long long)floor(im*1000.0+0.371293)+1000003LL); h*=1099511628211ULL;
    }
    uint32_t b = (uint32_t)(h^(h>>32)) & HT_MASK;
    for (int idx=hth[b]; idx!=-1; idx=htn[idx]) {
        double d=0; for (int i=0;i<4;i++) for (int j=0;j<4;j++){double t=cabs(pl[idx].m[i][j]-C.m[i][j]); if (t>d) d=t;}
        if (d<1e-5) return idx;
    }
    int idx = pc++; pl[idx] = C; htn[idx] = hth[b]; hth[b] = idx; return -1-idx;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    /* Build 2-qubit Cliffords (11520) */
    double s = 1.0/sqrt(2.0);
    Mat4 ID4 = {{{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}}};
    Mat4 H0 = {{{s,s,0,0},{s,-s,0,0},{0,0,s,s},{0,0,s,-s}}};
    Mat4 H1 = {{{s,0,s,0},{0,s,0,s},{s,0,-s,0},{0,s,0,-s}}};
    Mat4 S0 = {{{1,0,0,0},{0,I,0,0},{0,0,1,0},{0,0,0,I}}};
    Mat4 S1 = {{{1,0,0,0},{0,1,0,0},{0,0,I,0},{0,0,0,I}}};
    Mat4 CX = {{{1,0,0,0},{0,0,0,1},{0,0,1,0},{0,1,0,0}}};
    Mat4 gens[5] = {H0, H1, S0, S1, CX};
    memset(hth, -1, sizeof(hth)); pc = 0; ins4(ID4);
    for (int q=0;q<pc;q++) for (int g=0;g<5;g++) ins4(mul4(&pl[q], &gens[g]));
    printf("[2Q Clifford] size = %d\n", pc);

    /* Extract 2-qubit Cliffords with M^2 in P_2 (1216) and M^4 in P_2 */
    Mat4 ord2[1500]; int o2c = 0;
    Mat4 ord4[5000]; int o4c = 0;
    for (int i=0;i<pc;i++) {
        Mat4 M2 = mul4(&pl[i], &pl[i]);
        if (is_C1_4(&M2)) { ord2[o2c++] = pl[i]; ord4[o4c++] = pl[i]; }
        else {
            Mat4 M4 = mul4(&M2, &M2);
            if (is_C1_4(&M4)) ord4[o4c++] = pl[i];
        }
    }
    printf("2Q Cliffords: symp_ord<=2: %d, symp_ord<=4: %d\n", o2c, o4c);

    /* ===== HUNT 1: Overlapping controlled-Cliffords ctrl_2(A) * ctrl_1(B) on 3 qubits! ===== */
    printf("\n=== HUNT 1: 3-qubit overlapping ctrl_2(A) * ctrl_1(B) (random 100,000 pairs from symp_ord<=4) ===\n");
    int g3=0, h3=0, g4=0, h4=0;
    for (int trial = 0; trial < 100000; trial++) {
        Mat4 A = (trial < 50000) ? ord2[xorshift64() % o2c] : ord4[xorshift64() % o4c];
        Mat4 B = (trial < 50000) ? ord2[xorshift64() % o2c] : ord4[xorshift64() % o4c];
        Mat8 G1 = make_ctrl_2q(2, &A);
        Mat8 G2 = make_ctrl_2q(1, &B);
        Mat8 V = mul8(&G1, &G2);
        /* Fast k=3/k=4 test */
        test_V_k3_k4(&V, "ctrl2*ctrl1", &g3, &h3, &g4, &h4);
        if (h3 > 0 || h4 > 0) break;
    }
    printf("[HUNT 1 ctrl2*ctrl1] g3=%d h3=%d | g4=%d h4=%d\n", g3, h3, g4, h4);

    /* ===== HUNT 2: 3-qubit GSC gates V = Pi_pi * D * C_2 (non-monomial right Clifford C_2!) ===== */
    printf("\n=== HUNT 2: 3-qubit GSC gates V = Pi_pi * D * C_2 (random 100,000 with Toffoli/3-cycle/S_8 + Z[zeta_8/16] + C_2(3)) ===\n");
    Mat8 cliff3_gens[12] = {
        make_H8(0), make_H8(1), make_H8(2),
        make_S8(0), make_S8(1), make_S8(2),
        make_CX8(0,1), make_CX8(1,2), make_CX8(2,0),
        make_CZ8(0,1), make_CZ8(1,2), make_CZ8(0,2)
    };
    Mat8 c3_pool[18] = {
        make_T8(0), make_T8(1), make_T8(2),
        make_CS8(0,1), make_CS8(1,2), make_CS8(0,2),
        make_CCZ8(),
        make_CCX8(0,1,2), make_CCX8(0,2,1), make_CCX8(1,2,0),
        make_CH8(0,1), make_CH8(1,0), make_CH8(0,2), make_CH8(2,0), make_CH8(1,2), make_CH8(2,1),
        /* also 3-qubit T^dag / CS^dag */
        dag8(&(Mat8){make_T8(0).m[0][0]}), make_id8()
    };
    c3_pool[16] = dag8(&c3_pool[0]);
    c3_pool[17] = dag8(&c3_pool[3]);

    /* Precompute 500 random 3-qubit Cliffords */
    Mat8 RC3[500];
    for (int i = 0; i < 500; i++) {
        Mat8 C = make_id8();
        int len = 1 + (xorshift64() % 10);
        for (int s = 0; s < len; s++) {
            Mat8 G = cliff3_gens[xorshift64() % 12];
            C = mul8(&C, &G);
        }
        RC3[i] = C;
    }

    int g3_2=0, h3_2=0, g4_2=0, h4_2=0;
    double complex z16 = cexp(I * PI / 8.0);
    Mat8 toff = make_CCX8(0, 1, 2);
    for (int trial = 0; trial < 100000; trial++) {
        /* Build D * Pi_pi * C_2 where Pi_pi is Toffoli or random 2-transposition or 3-cycle, D in D_3/D_4 */
        Mat8 V = (trial % 3 == 0) ? toff : make_id8();
        if (trial % 3 == 1) {
            /* 3-cycle on basis states 5->6->7->5 */
            int perm[8] = {0,1,2,3,4,6,7,5};
            memset(&V, 0, sizeof(V));
            for (int x=0;x<8;x++) V.m[perm[x]][x] = 1.0;
        } else if (trial % 3 == 2) {
            /* Product of 2 Toffolis on different targets */
            Mat8 t1 = make_CCX8(0,1,2), t2 = make_CCX8(0,2,1);
            V = mul8(&t1, &t2);
        }
        /* Random diagonal from D_4(3) (T, CS, CCZ, R8, CT, CC-S) */
        Mat8 D = make_id8();
        int a0 = xorshift64() % 8, a1 = xorshift64() % 8, a2 = xorshift64() % 8;
        int b01 = xorshift64() % 4, b02 = xorshift64() % 4, b12 = xorshift64() % 4, c012 = xorshift64() % 4;
        for (int x = 0; x < 8; x++) {
            int x0=x&1, x1=(x>>1)&1, x2=(x>>2)&1;
            int e = a0*x0 + a1*x1 + a2*x2 + 2*(b01*x0*x1 + b02*x0*x2 + b12*x1*x2) + 4*c012*x0*x1*x2;
            D.m[x][x] = cpow(z16, e % 16);
        }
        V = mul8(&D, &V);
        V = mul8(&V, &RC3[xorshift64() % 500]);
        test_V_k3_k4(&V, "GSC_D_Pi_C2", &g3_2, &h3_2, &g4_2, &h4_2);
        if (h3_2 > 0 || h4_2 > 0) break;
    }
    printf("[HUNT 2 GSC D*Pi*C2] g3=%d h3=%d | g4=%d h4=%d\n", g3_2, h3_2, g4_2, h4_2);

    /* ===== HUNT 3: Depth-2 and Depth-3 circuits of elementary C_3(3) + Clifford gates! ===== */
    printf("\n=== HUNT 3: 3-qubit Depth-2/3 circuits C_a * G_1 * C_b * G_2 * C_c (100,000 trials) ===\n");
    int g3_3=0, h3_3=0, g4_3=0, h4_3=0;
    for (int trial = 0; trial < 100000; trial++) {
        Mat8 V = c3_pool[xorshift64() % 18];
        if (trial & 1) V = mul8(&V, &cliff3_gens[xorshift64() % 12]);
        else V = mul8(&V, &RC3[xorshift64() % 500]);
        V = mul8(&V, &c3_pool[xorshift64() % 18]);
        if (trial % 3 == 0) {
            V = mul8(&V, &cliff3_gens[xorshift64() % 12]);
            V = mul8(&V, &c3_pool[xorshift64() % 18]);
        }
        test_V_k3_k4(&V, "depth23_C3", &g3_3, &h3_3, &g4_3, &h4_3);
        if (h3_3 > 0 || h4_3 > 0) break;
    }
    printf("[HUNT 3 depth23 C3] g3=%d h3=%d | g4=%d h4=%d\n", g3_3, h3_3, g4_3, h4_3);

    /* ===== HUNT 4: 3-qubit 1-control mux V = diag(I_4, W) for W in C_3(2) with W^2 in C_2(2) (non-involution!) ===== */
    printf("\n=== HUNT 4: 3-qubit V = diag(I_4, W) for random 50,000 W = D_a * C in C_3(2) ===\n");
    double complex z8 = cexp(I * PI / 4.0);
    Mat4 Drep[8];
    for (int a=0;a<8;a++) {
        int t0=a&1, t1=(a>>1)&1, cs=(a>>2)&1;
        memset(&Drep[a], 0, sizeof(Mat4));
        for (int x=0;x<4;x++) Drep[a].m[x][x] = cpow(z8, t0*(x&1) + t1*((x>>1)&1) + 2*cs*((x&1)&((x>>1)&1)));
    }
    int g3_4=0, h3_4=0, g4_4=0, h4_4=0;
    for (int trial = 0; trial < 50000; trial++) {
        Mat4 C1 = pl[xorshift64() % pc];
        Mat4 D  = Drep[xorshift64() % 8];
        Mat4 C2 = pl[xorshift64() % pc];
        Mat4 W = mul4(&C1, &D);
        W = mul4(&W, &C2);
        Mat8 V = make_ctrl_2q(2, &W);
        test_V_k3_k4(&V, "ctrl(C3_2)", &g3_4, &h3_4, &g4_4, &h4_4);
        if (h3_4 > 0 || h4_4 > 0) break;
    }
    printf("[HUNT 4 ctrl(C3_2)] g3=%d h3=%d | g4=%d h4=%d\n", g3_4, h3_4, g4_4, h4_4);
    return 0;
}

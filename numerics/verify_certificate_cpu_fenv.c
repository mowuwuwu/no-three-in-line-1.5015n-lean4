/*
 * 100% PORTABLE ISO C99 ZERO-GPU CPU VERIFIER using standard IEEE-754 <fenv.h>
 * directed rounding (FE_UPWARD / FE_DOWNWARD, #pragma STDC FENV_ACCESS ON).
 *
 * Completely independent of NVIDIA CUDA, GPU drivers, Python, and NumPy/BLAS.
 * Reads the immutable static 96x96 integer matrix `rho_int` (extracted to plain text)
 * and the static leaf CSV (`depth,ix,iy,Ks,hw_iv_ub`, unzipped from
 * `certificate_leaves_M96_621753.csv.gz`), and exhaustively verifies ALL 621,753 leaves
 * on CPU with strict IEEE-754 double-precision directed rounding!
 *
 * Compile (Linux / macOS / MinGW):
 *   gcc -O2 -frounding-math -fsignaling-nans -Wall verify_certificate_cpu_fenv.c -lm -o verify_cpu
 * Usage:
 *   python -c "import json; r=json.load(open('certificate_continuous_M96_hw_iv_rigorous.json'))['rho_int']; open('rho96.txt','w').write('\n'.join(' '.join(map(str,row)) for row in r))"
 *   gzip -dk certificate_leaves_M96_621753.csv.gz
 *   ./verify_cpu rho96.txt certificate_leaves_M96_621753.csv
 */
#pragma STDC FENV_ACCESS ON
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define M 96
#define SUB 16
#define MF (M * SUB)
#define Q_SCALE 1000.0
#define H_BOUND 128.0
#define TARGET_ALPHA 0.996
#define FINE_SIDE 4096
#define FINE_WORDS (FINE_SIDE / 64)

static const int EXPECTED_KS[9] = {128, 256, 256, 512, 512, 1024, 2048, 2048, 4096};

typedef struct { double lo; double hi; } Iv;

static inline void set_round_checked(int mode) {
    if (fesetround(mode) != 0 || fegetround() != mode) {
        fprintf(stderr, "FATAL: failed to set IEEE-754 rounding mode %d\n", mode);
        exit(1);
    }
}

static inline double add_rd(double a, double b) { set_round_checked(FE_DOWNWARD); volatile double r = a + b; return r; }
static inline double add_ru(double a, double b) { set_round_checked(FE_UPWARD);   volatile double r = a + b; return r; }
static inline double sub_rd(double a, double b) { set_round_checked(FE_DOWNWARD); volatile double r = a - b; return r; }
static inline double sub_ru(double a, double b) { set_round_checked(FE_UPWARD);   volatile double r = a - b; return r; }
static inline double mul_rd(double a, double b) { set_round_checked(FE_DOWNWARD); volatile double r = a * b; return r; }
static inline double mul_ru(double a, double b) { set_round_checked(FE_UPWARD);   volatile double r = a * b; return r; }
static inline double div_rd(double a, double b) { set_round_checked(FE_DOWNWARD); volatile double r = a / b; return r; }
static inline double div_ru(double a, double b) { set_round_checked(FE_UPWARD);   volatile double r = a / b; return r; }

static inline Iv iv_make(double lo, double hi) { Iv r = {lo, hi}; return r; }
static inline Iv iv_add(Iv a, Iv b) { return iv_make(add_rd(a.lo, b.lo), add_ru(a.hi, b.hi)); }
static inline Iv iv_sub(Iv a, Iv b) { return iv_make(sub_rd(a.lo, b.hi), sub_ru(a.hi, b.lo)); }
static inline Iv iv_mul(Iv a, Iv b) {
    double p1l = mul_rd(a.lo, b.lo), p1h = mul_ru(a.lo, b.lo);
    double p2l = mul_rd(a.lo, b.hi), p2h = mul_ru(a.lo, b.hi);
    double p3l = mul_rd(a.hi, b.lo), p3h = mul_ru(a.hi, b.lo);
    double p4l = mul_rd(a.hi, b.hi), p4h = mul_ru(a.hi, b.hi);
    return iv_make(fmin(fmin(p1l, p2l), fmin(p3l, p4l)), fmax(fmax(p1h, p2h), fmax(p3h, p4h)));
}
static inline Iv iv_rat(double num, double den, Iv a) {
    return iv_mul(iv_make(div_rd(num, den), div_ru(num, den)), a);
}
static inline double iv_abs_hi(Iv a) { return fmax(fabs(a.lo), fabs(a.hi)); }

static void eval_T_box_iv(Iv x0, Iv y0, double dx_hi, double dy_hi, double *out_lo, double *out_hi) {
    Iv one = iv_make(1.0, 1.0);
    Iv S  = iv_sub(iv_add(x0, y0), one);
    Iv D  = iv_sub(x0, y0);
    Iv S2 = iv_mul(S, S), S3 = iv_mul(S2, S), S4 = iv_mul(S2, S2), S5 = iv_mul(S4, S);
    Iv D2 = iv_mul(D, D), D3 = iv_mul(D2, D), D4 = iv_mul(D2, D2), D5 = iv_mul(D4, D), D6 = iv_mul(D4, D2);

    Iv val = iv_make(div_rd(9131.0, 10000.0), div_ru(9131.0, 10000.0));
    val = iv_add(val, iv_rat( 17053.0, 10000.0, S));
    val = iv_add(val, iv_rat( -6290.0, 10000.0, D2));
    val = iv_add(val, iv_rat(  -757.0, 10000.0, S2));
    val = iv_add(val, iv_rat(-11333.0, 10000.0, iv_mul(S, D2)));
    val = iv_add(val, iv_rat(  3226.0, 10000.0, D4));
    val = iv_add(val, iv_rat(   646.0, 10000.0, S3));
    val = iv_add(val, iv_rat( -4592.0, 10000.0, iv_mul(S2, D2)));
    val = iv_add(val, iv_rat( -6003.0, 10000.0, iv_mul(S, D4)));
    val = iv_add(val, iv_rat(  4163.0, 10000.0, S4));
    val = iv_add(val, iv_rat(  -321.0, 10000.0, D6));
    val = iv_add(val, iv_rat(  8028.0, 10000.0, iv_mul(S2, D4)));
    val = iv_add(val, iv_rat( -7833.0, 10000.0, iv_mul(S3, D2)));
    val = iv_add(val, iv_rat(  2929.0, 10000.0, S5));

    Iv dS = iv_make(div_rd(17053.0, 10000.0), div_ru(17053.0, 10000.0));
    dS = iv_add(dS, iv_rat( -1514.0, 10000.0, S));
    dS = iv_add(dS, iv_rat(-11333.0, 10000.0, D2));
    dS = iv_add(dS, iv_rat(  1938.0, 10000.0, S2));
    dS = iv_add(dS, iv_rat( -9184.0, 10000.0, iv_mul(S, D2)));
    dS = iv_add(dS, iv_rat( -6003.0, 10000.0, D4));
    dS = iv_add(dS, iv_rat( 16652.0, 10000.0, S3));
    dS = iv_add(dS, iv_rat( 16056.0, 10000.0, iv_mul(S, D4)));
    dS = iv_add(dS, iv_rat(-23499.0, 10000.0, iv_mul(S2, D2)));
    dS = iv_add(dS, iv_rat( 14645.0, 10000.0, S4));

    Iv dD = iv_rat(-12580.0, 10000.0, D);
    dD = iv_add(dD, iv_rat(-22666.0, 10000.0, iv_mul(S, D)));
    dD = iv_add(dD, iv_rat( 12904.0, 10000.0, D3));
    dD = iv_add(dD, iv_rat( -9184.0, 10000.0, iv_mul(S2, D)));
    dD = iv_add(dD, iv_rat(-24012.0, 10000.0, iv_mul(S, D3)));
    dD = iv_add(dD, iv_rat( -1926.0, 10000.0, D5));
    dD = iv_add(dD, iv_rat( 32112.0, 10000.0, iv_mul(S2, D3)));
    dD = iv_add(dD, iv_rat(-15666.0, 10000.0, iv_mul(S3, D)));

    Iv Tx = iv_add(dS, dD), Ty = iv_sub(dS, dD);
    double dmax = fmax(dx_hi, dy_hi);
    double rad_hi = add_ru(add_ru(mul_ru(iv_abs_hi(Tx), dx_hi), mul_ru(iv_abs_hi(Ty), dy_hi)),
                           mul_ru(H_BOUND, mul_ru(dmax, dmax)));
    *out_lo = sub_rd(val.lo, rad_hi);
    *out_hi = add_ru(val.hi, rad_hi);
}

static double rho96_up[M][M], tmin96_lo[M][M], tmax96_hi[M][M];
static double *tmin1536_lo;

static double verify_leaf(int depth, int ix, int iy, int Ks) {
    int N = 16 << depth;
    double inv_N = 1.0 / (double)N; /* EXACT power of 2 */
    double x0 = ((double)ix + 0.5) * inv_N;
    double y0 = ((double)iy + 0.5) * inv_N;
    double dx = 0.5 * inv_N;
    double tlo_q, tmax;
    eval_T_box_iv(iv_make(x0, x0), iv_make(y0, y0), dx, dx, &tlo_q, &tmax);

    double cx0 = x0 * (double)M, cy0 = y0 * (double)M, hx0 = dx * (double)M;
    double ds = 1.0 / (double)Ks;   /* EXACT power of 2 */
    double h_up = div_ru(1.0, (double)M);
    double inv_sub = 1.0 / (double)SUB;
    double coeff_up = div_ru(303963551.0, 1e9);

    double total_sum = 0.0;
    for (int k = 0; k < Ks; ++k) {
        double s0 = -1.0 + ((double)k + 0.5) * (2.0 * ds);
        double abs_s = fabs(s0);
        for (int dir = 0; dir < 2; ++dir) {
            double cx = (dir == 0) ? cx0 : cy0;
            double cy = (dir == 0) ? cy0 : cx0;
            double g_acc = 0.0;
            for (int a = 0; a < M; ++a) {
                double fa = (double)a, fa1 = (double)(a + 1);
                double u_dist = fmax(fmax(fabs(sub_rd(fa, cx)), fabs(sub_ru(fa, cx))),
                                     fmax(fabs(sub_rd(fa1, cx)), fabs(sub_ru(fa1, cx))));
                double eps_hi = add_ru(add_ru(hx0, mul_ru(abs_s, hx0)), mul_ru(ds, add_ru(u_dist, hx0)));
                Iv dxA = iv_make(sub_rd(fa, cx), sub_ru(fa, cx));
                Iv dxB = iv_make(sub_rd(fa1, cx), sub_ru(fa1, cx));
                Iv yA = iv_add(iv_make(cy, cy), iv_mul(iv_make(s0, s0), dxA));
                Iv yB = iv_add(iv_make(cy, cy), iv_mul(iv_make(s0, s0), dxB));
                double yL_lo = fmin(yA.lo, yB.lo), yL_hi = fmin(yA.hi, yB.hi), yH_hi = fmax(yA.hi, yB.hi);

                int c0 = (int)floor(sub_rd(yL_lo, eps_hi)); if (c0 < 0) c0 = 0;
                int c1 = (int)floor(add_ru(yH_hi, eps_hi)); if (c1 >= M) c1 = M - 1;
                if (c0 > c1) continue;

                int any_in = 0, any_straddle = 0;
                for (int b = c0; b <= c1; ++b) {
                    if (tmin96_lo[a][b] <= tmax) {
                        any_in = 1;
                        if (tmax96_hi[a][b] > tmax) any_straddle = 1;
                    }
                }
                if (!any_in) continue;

                if (!any_straddle) {
                    double lo0_rd = sub_rd(yL_lo, eps_hi), hi0_ru = add_ru(yL_hi, eps_hi);
                    int b_lo = (int)floor(lo0_rd), b_hi = (int)floor(hi0_ru);
                    double t_lo_rd = fmin(1.0, fmax(0.0, div_rd(sub_rd((double)(b_lo + 1), lo0_rd), abs_s)));
                    double t_lo_ru = fmin(1.0, fmax(0.0, div_ru(sub_ru((double)(b_lo + 1), lo0_rd), abs_s)));
                    double t_hi_rd = fmin(1.0, fmax(0.0, div_rd(sub_rd((double)(b_hi + 1), hi0_ru), abs_s)));
                    double t_hi_ru = fmin(1.0, fmax(0.0, div_ru(sub_ru((double)(b_hi + 1), hi0_ru), abs_s)));
                    double tau1_lo = fmin(t_lo_rd, t_hi_rd), tau1_hi = fmin(t_lo_ru, t_hi_ru);
                    double tau2_lo = fmax(t_lo_rd, t_hi_rd), tau2_hi = fmax(t_lo_ru, t_hi_ru);
                    int m_lo = (t_lo_ru <= t_hi_rd) ? (b_lo + 1) : b_lo;
                    int m_hi = (t_lo_ru <= t_hi_rd) ? b_hi : (b_hi + 1);

                    double v1 = 0.0, v2 = 0.0, v3 = 0.0;
                    if (tau1_hi > 0.0) {
                        int s0c = (b_lo < 0) ? 0 : b_lo, s1c = (b_hi >= M) ? M - 1 : b_hi;
                        for (int b = s0c; b <= s1c; ++b)
                            if (tmin96_lo[a][b] <= tmax && rho96_up[a][b] > v1) v1 = rho96_up[a][b];
                    }
                    double mid_hi = fmax(0.0, sub_ru(tau2_hi, tau1_lo));
                    if (mid_hi > 0.0) {
                        int s0c = (m_lo < 0) ? 0 : m_lo, s1c = (m_hi >= M) ? M - 1 : m_hi;
                        for (int b = s0c; b <= s1c; ++b)
                            if (tmin96_lo[a][b] <= tmax && rho96_up[a][b] > v2) v2 = rho96_up[a][b];
                    }
                    double tail_hi = fmax(0.0, sub_ru(1.0, tau2_lo));
                    if (tail_hi > 0.0) {
                        int s0c = (b_lo + 1 < 0) ? 0 : b_lo + 1, s1c = (b_hi + 1 >= M) ? M - 1 : b_hi + 1;
                        for (int b = s0c; b <= s1c; ++b)
                            if (tmin96_lo[a][b] <= tmax && rho96_up[a][b] > v3) v3 = rho96_up[a][b];
                    }
                    g_acc = add_ru(g_acc, add_ru(add_ru(mul_ru(tau1_hi, v1), mul_ru(mid_hi, v2)), mul_ru(tail_hi, v3)));
                } else {
                    double sub_acc = 0.0;
                    for (int j = 0; j < SUB; ++j) {
                        double uL = fa + (double)j * inv_sub, uR = uL + inv_sub;
                        double ud = fmax(fmax(fabs(sub_rd(uL, cx)), fabs(sub_ru(uL, cx))),
                                         fmax(fabs(sub_rd(uR, cx)), fabs(sub_ru(uR, cx))));
                        double eps_s = add_ru(add_ru(hx0, mul_ru(abs_s, hx0)), mul_ru(ds, add_ru(ud, hx0)));
                        Iv ysA = iv_add(iv_make(cy, cy), iv_mul(iv_make(s0, s0), iv_make(sub_rd(uL, cx), sub_ru(uL, cx))));
                        Iv ysB = iv_add(iv_make(cy, cy), iv_mul(iv_make(s0, s0), iv_make(sub_rd(uR, cx), sub_ru(uR, cx))));
                        int bf_lo = (int)floor(mul_rd(sub_rd(fmin(ysA.lo, ysB.lo), eps_s), (double)SUB));
                        int bf_hi = (int)floor(mul_ru(add_ru(fmax(ysA.hi, ysB.hi), eps_s), (double)SUB));
                        if (bf_lo < 0) bf_lo = 0;
                        if (bf_hi >= MF) bf_hi = MF - 1;
                        if (bf_lo > bf_hi) continue;
                        int af = a * SUB + j;
                        double vmax_sub = 0.0;
                        for (int bf = bf_lo; bf <= bf_hi; ++bf) {
                            int bc = bf / SUB;
                            double vv = rho96_up[a][bc];
                            if (vv <= vmax_sub) continue;
                            if (tmax96_hi[a][bc] <= tmax) vmax_sub = vv;
                            else if (tmin96_lo[a][bc] <= tmax && tmin1536_lo[(size_t)af * MF + bf] <= tmax) vmax_sub = vv;
                        }
                        sub_acc = add_ru(sub_acc, vmax_sub);
                    }
                    g_acc = add_ru(g_acc, mul_ru(sub_acc, inv_sub));
                }
            }
            double g_hi = mul_ru(g_acc, h_up);
            total_sum = add_ru(total_sum, mul_ru(g_hi, g_hi));
        }
    }
    return mul_ru(mul_ru(coeff_up, mul_ru(2.0, ds)), total_sum);
}

static int cover_box(uint64_t *occ, int x, int y, int width) {
    int x0 = x * width, x1 = x0 + width;
    int y0 = y * width, y1 = y0 + width;
    for (int row = y0; row < y1; ++row) {
        uint64_t *r = occ + (size_t)row * FINE_WORDS;
        for (int col = x0; col < x1; ) {
            int w = col >> 6;
            int bit = col & 63;
            int take = 64 - bit;
            if (col + take > x1) take = x1 - col;
            uint64_t mask = (take == 64) ? ~0ULL : (((1ULL << take) - 1ULL) << bit);
            if ((r[w] & mask) != 0ULL) return 0;
            r[w] |= mask;
            col += take;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "Usage: %s rho96.txt leaves.csv\n", argv[0]); return 1; }
    if (!(div_rd(1.0, 3.0) < div_ru(1.0, 3.0))) {
        fprintf(stderr, "FATAL: directed rounding self-test failed (compile with -frounding-math)\n");
        return 1;
    }
    FILE *fr = fopen(argv[1], "r");
    if (!fr) { perror("rho96.txt"); return 1; }
    int rho_int[M][M];
    long long sum_rho = 0;
    int max_rho = 0;
    for (int a = 0; a < M; ++a) {
        for (int b = 0; b < M; ++b) {
            int v;
            if (fscanf(fr, "%d", &v) != 1 || v < 0) { fprintf(stderr, "Bad rho file\n"); return 1; }
            rho_int[a][b] = v;
            sum_rho += v;
            if (v > max_rho) max_rho = v;
            rho96_up[a][b] = div_ru((double)v, Q_SCALE);
        }
    }
    fclose(fr);
    /* Exact integer symmetry, mass, max density, and Tier-1 line load assertions */
    for (int a = 0; a < M; ++a)
        for (int b = 0; b < M; ++b)
            if (rho_int[a][b] != rho_int[b][a]) { fprintf(stderr, "Asymmetry at (%d,%d)\n", a, b); return 1; }
    long long row_max = 0, dp_max = 0, dm_max = 0;
    for (int a = 0; a < M; ++a) {
        long long s = 0;
        for (int b = 0; b < M; ++b) s += rho_int[a][b];
        if (s > row_max) row_max = s;
    }
    for (int k = -(M - 1); k < M; ++k) {
        long long s = 0;
        for (int a = 0; a < M; ++a) if (a + k >= 0 && a + k < M) s += rho_int[a][a + k];
        if (s > dp_max) dp_max = s;
    }
    for (int k = 0; k < 2 * M - 1; ++k) {
        long long s = 0;
        for (int a = 0; a < M; ++a) if (k - a >= 0 && k - a < M) s += rho_int[a][k - a];
        if (s > dm_max) dm_max = s;
    }
    if (sum_rho != 13842528LL || max_rho != 2918 || row_max != 190037LL || dp_max != 109612LL || dm_max != 166770LL) {
        fprintf(stderr, "Exact rational density check failed! sum=%lld max=%d row=%lld dp=%lld dm=%lld\n",
                sum_rho, max_rho, row_max, dp_max, dm_max);
        return 1;
    }
    printf("Loaded static rho96: EXACT symmetric mass=%lld/%d (144193/96000), B=%d/1000, row=%lld/96000, +45=%lld/96000, -45=%lld/96000\n",
           sum_rho, M * M * 1000, max_rho, row_max, dp_max, dm_max);

    double h96_hi = div_ru(0.5, (double)M);
    for (int a = 0; a < M; ++a)
        for (int b = 0; b < M; ++b)
            eval_T_box_iv(iv_make(div_rd(a + 0.5, M), div_ru(a + 0.5, M)),
                          iv_make(div_rd(b + 0.5, M), div_ru(b + 0.5, M)),
                          h96_hi, h96_hi, &tmin96_lo[a][b], &tmax96_hi[a][b]);

    tmin1536_lo = (double *)malloc((size_t)MF * MF * sizeof(double));
    double h1536_hi = div_ru(0.5, (double)MF);
    for (int af = 0; af < MF; ++af) {
        Iv x0 = iv_make(div_rd(af + 0.5, MF), div_ru(af + 0.5, MF));
        for (int bf = 0; bf < MF; ++bf) {
            double thi;
            eval_T_box_iv(x0, iv_make(div_rd(bf + 0.5, MF), div_ru(bf + 0.5, MF)),
                          h1536_hi, h1536_hi, &tmin1536_lo[(size_t)af * MF + bf], &thi);
        }
    }

    FILE *fl = fopen(argv[2], "r");
    if (!fl) { perror("leaves.csv"); free(tmin1536_lo); return 1; }
    uint64_t *occ = (uint64_t *)calloc((size_t)FINE_SIDE * FINE_WORDS, sizeof(uint64_t));
    if (!occ) { fprintf(stderr, "Out of memory for coverage bitmap\n"); fclose(fl); free(tmin1536_lo); return 1; }
    char line[256];
    if (!fgets(line, sizeof(line), fl)) {
        fprintf(stderr, "FAIL: empty leaves CSV\n");
        free(occ); fclose(fl); free(tmin1536_lo); return 1;
    }
    size_t hlen = strlen(line);
    while (hlen > 0 && (line[hlen - 1] == '\n' || line[hlen - 1] == '\r')) line[--hlen] = '\0';
    if (strcmp(line, "depth,ix,iy,Ks,hw_iv_ub") != 0) {
        fprintf(stderr, "FAIL: unexpected CSV header '%s'\n", line);
        free(occ); fclose(fl); free(tmin1536_lo); return 1;
    }
    int depth, ix, iy, Ks;
    double gpu_ub, max_ub = 0.0;
    long n_ok = 0, n_fail = 0, line_no = 1;
    while (fgets(line, sizeof(line), fl)) {
        line_no++;
        size_t len = strlen(line);
        if (len == sizeof(line) - 1 && line[len - 1] != '\n') {
            fprintf(stderr, "FAIL: overlong CSV line %ld\n", line_no);
            free(occ); fclose(fl); free(tmin1536_lo); return 1;
        }
        int consumed = 0;
        if (sscanf(line, "%d,%d,%d,%d,%lf%n", &depth, &ix, &iy, &Ks, &gpu_ub, &consumed) != 5) {
            fprintf(stderr, "FAIL: malformed CSV row at line %ld\n", line_no);
            free(occ); fclose(fl); free(tmin1536_lo); return 1;
        }
        for (size_t pos = (size_t)consumed; line[pos] != '\0'; ++pos) {
            if (line[pos] != '\r' && line[pos] != '\n') {
                fprintf(stderr, "FAIL: trailing garbage on CSV line %ld\n", line_no);
                free(occ); fclose(fl); free(tmin1536_lo); return 1;
            }
        }
        if (depth < 0 || depth > 8) {
            fprintf(stderr, "FAIL: invalid depth=%d at line %ld\n", depth, line_no);
            free(occ); fclose(fl); free(tmin1536_lo); return 1;
        }
        int N = 16 << depth;
        if (ix < 0 || ix > iy || iy >= N) {
            fprintf(stderr, "FAIL: out-of-range cell (%d,%d) for depth=%d at line %ld\n", ix, iy, depth, line_no);
            free(occ); fclose(fl); free(tmin1536_lo); return 1;
        }
        if (Ks != EXPECTED_KS[depth]) {
            fprintf(stderr, "FAIL: Ks=%d does not match prescribed %d for depth=%d at line %ld\n",
                    Ks, EXPECTED_KS[depth], depth, line_no);
            free(occ); fclose(fl); free(tmin1536_lo); return 1;
        }
        if (!isfinite(gpu_ub) || gpu_ub <= 0.0 || gpu_ub > TARGET_ALPHA) {
            fprintf(stderr, "FAIL: invalid gpu_ub=%.12f at line %ld\n", gpu_ub, line_no);
            free(occ); fclose(fl); free(tmin1536_lo); return 1;
        }
        int width = 256 >> depth;
        if (!cover_box(occ, ix, iy, width) || (ix != iy && !cover_box(occ, iy, ix, width))) {
            fprintf(stderr, "FAIL: duplicate or overlapping leaf (%d,%d,%d) at line %ld\n", depth, ix, iy, line_no);
            free(occ); fclose(fl); free(tmin1536_lo); return 1;
        }
        double ub = verify_leaf(depth, ix, iy, Ks);
        if (ub > max_ub) max_ub = ub;
        if (isfinite(ub) && ub >= 0.0 && ub <= TARGET_ALPHA) n_ok++;
        else { n_fail++; fprintf(stderr, "FAIL leaf (%d,%d,%d) ub=%.12f\n", depth, ix, iy, ub); }
        if ((n_ok + n_fail) % 10000 == 0)
            printf("Verified %ld leaves (max_ub=%.9f, fail=%ld)\n", n_ok + n_fail, max_ub, n_fail);
    }
    if (ferror(fl)) {
        fprintf(stderr, "FAIL: I/O error reading leaves CSV\n");
        free(occ); fclose(fl); free(tmin1536_lo); return 1;
    }
    fclose(fl);
    for (size_t i = 0; i < (size_t)FINE_SIDE * FINE_WORDS; ++i) {
        if (occ[i] != ~0ULL) {
            fprintf(stderr, "FAIL: incomplete reflected grid coverage (missing cells on 4096x4096 grid)\n");
            free(occ); free(tmin1536_lo); return 1;
        }
    }
    free(occ);
    free(tmin1536_lo);
    printf("DONE: verified=%ld, failed=%ld, max_ub=%.12f, coverage=16777216/16777216\n", n_ok, n_fail, max_ub);
    return (n_ok > 0 && n_fail == 0) ? 0 : 2;
}

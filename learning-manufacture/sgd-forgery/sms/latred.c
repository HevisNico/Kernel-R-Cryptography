/* latred.c — LLL and BKZ lattice reduction (floating-point Gram–Schmidt, 64-bit integer basis).
 * Written for the deniability experiments; no external library.
 * Usage: latred BETA [DELTA] < basis   (basis: "n m" then n rows of m integers; BETA = 0: LLL only)
 * Output: the reduced basis in the same format (zero vectors from dependent rows are removed).
 * LLL: Schnorr–Euchner style with recomputed GSO rows; BKZ: Schnorr–Euchner enumeration in each
 * block without pruning, insertion of the found vector, and LLL to remove the dependency.
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

static int n, m;
static long long **B;
static double **Bf, **mu, **r, *rr;

static double dot(const double *a, const double *b) { double s = 0; for (int i = 0; i < m; i++) s += a[i]*b[i]; return s; }
static void refresh_f(int k) { for (int i = 0; i < m; i++) Bf[k][i] = (double)B[k][i]; }
static int is_zero(int k) { for (int i = 0; i < m; i++) if (B[k][i]) return 0; return 1; }

static void gso_row(int k) {
    for (int j = 0; j <= k; j++) {
        double s = dot(Bf[k], Bf[j]);
        for (int i = 0; i < j; i++) s -= mu[j][i]*r[k][i];
        r[k][j] = s;
        if (j < k) mu[k][j] = (r[j][j] > 1e-300) ? s / r[j][j] : 0.0;
    }
    rr[k] = r[k][k]; mu[k][k] = 1.0;
}

static void swap_rows(int a, int b) {
    long long *t = B[a]; B[a] = B[b]; B[b] = t;
    double *tf = Bf[a]; Bf[a] = Bf[b]; Bf[b] = tf;
}

static void remove_row(int k) {
    long long *t = B[k]; double *tf = Bf[k];
    for (int i = k; i < n - 1; i++) { B[i] = B[i+1]; Bf[i] = Bf[i+1]; }
    B[n-1] = t; Bf[n-1] = tf; n--;
}

static void check_overflow(int k) {
    for (int i = 0; i < m; i++) if (llabs(B[k][i]) > (1LL << 52)) { fprintf(stderr, "overflow\n"); exit(3); }
}

/* size-reduce row k against rows 0..k-1; returns after GSO of row k is valid */
static void size_reduce(int k) {
    for (int iter = 0; iter < 100; iter++) {
        gso_row(k);
        int changed = 0;
        for (int j = k - 1; j >= 0; j--) {
            if (fabs(mu[k][j]) > 0.51) {
                long long q = llround(mu[k][j]);
                for (int i = 0; i < m; i++) B[k][i] -= q * B[j][i];
                for (int i = 0; i <= j; i++) mu[k][i] -= (double)q * mu[j][i];
                changed = 1;
            }
        }
        if (!changed) return;
        check_overflow(k); refresh_f(k);
    }
}

/* LLL on rows [start, end) given rows before 'start' are reduced; zero rows are removed (global n
 * decreases). Returns the new end. */
static int lll(int start, int end, double delta) {
    if (start < 0) start = 0;
    for (int i = 0; i < start; i++) gso_row(i);
    int k = start;
    while (k < end) {
        size_reduce(k);
        if (is_zero(k)) { remove_row(k); end--; continue; }
        if (k > 0 && rr[k] < (delta - mu[k][k-1]*mu[k][k-1]) * rr[k-1]) {
            swap_rows(k, k-1);
            k = (k - 1 > 0) ? k - 1 : 0;
            if (k > 0) gso_row(k - 1);
            continue;
        }
        k++;
    }
    return end;
}

/* Schnorr–Euchner enumeration on the projected block [k, k+h) */
static int H, K; static double bestR; static int *xb, *xc; static long inserts = 0;
static void enum_rec(int i, double partial) {
    double c = 0;
    for (int j = i + 1; j < H; j++) c -= xc[j] * mu[K+j][K+i];
    double ri = rr[K+i];
    long long x0 = llround(c);
    for (int dir = 0; dir < 2; dir++) {
        for (long long x = (dir == 0 ? x0 : x0 - 1); ; x += (dir == 0 ? 1 : -1)) {
            double d = (double)x - c, p = partial + d*d*ri;
            if (p >= bestR) break;
            xc[i] = (int)x;
            if (i == 0) {
                int nz = 0; for (int j = 0; j < H; j++) if (xc[j]) { nz = 1; break; }
                if (nz && p > 1e-9) { bestR = p; memcpy(xb, xc, sizeof(int) * H); }
            } else enum_rec(i - 1, p);
        }
    }
    xc[i] = 0;
}

static int bkz(int beta, double delta, int max_tours) {
    lll(0, n, delta);
    xb = malloc(sizeof(int) * (beta + 1)); xc = calloc(beta + 1, sizeof(int));
    for (int tour = 0; tour < max_tours; tour++) {
        int changed = 0;
        for (int k = 0; k < n - 1; k++) {
            int kend = k + beta < n ? k + beta : n;
            for (int i = 0; i < kend; i++) gso_row(i);
            H = kend - k; K = k; bestR = 0.99 * rr[k];
            for (int j = 0; j < H; j++) { xb[j] = 0; xc[j] = 0; }
            enum_rec(H - 1, 0.0);
            int found = 0; for (int j = 0; j < H; j++) if (xb[j]) found = 1;
            if (found) { inserts++;
                /* insert v = sum xb_j b_{k+j} at position k; the extra row (index n) is the old last row slot */
                long long *v = B[n]; double *vf = Bf[n];
                for (int i = 0; i < m; i++) { long long s = 0; for (int j = 0; j < H; j++) s += (long long)xb[j] * B[k+j][i]; v[i] = s; }
                for (int i = n; i > k; i--) { B[i] = B[i-1]; Bf[i] = Bf[i-1]; }
                B[k] = v; Bf[k] = vf; refresh_f(k); n++;
                /* the dependency gives one zero vector, which lll removes (global n decreases) */
                lll(0, n, delta);
                changed = 1;
            } else {
                lll(k > 0 ? k - 1 : 0, (kend + 1 < n ? kend + 1 : n), delta);
            }
        }
        if (getenv("LATRED_VERBOSE")) fprintf(stderr, "tour %d inserts %ld b1^2 %.1f\n", tour, inserts, rr[0]);
        if (!changed) break;
    }
    return n;
}

int main(int argc, char **argv) {
    int beta = argc > 1 ? atoi(argv[1]) : 0; double delta = argc > 2 ? atof(argv[2]) : 0.99;
    if (scanf("%d %d", &n, &m) != 2) return 1;
    int cap = n + 2;
    B = malloc(sizeof(long long*) * cap); Bf = malloc(sizeof(double*) * cap);
    mu = malloc(sizeof(double*) * cap); r = malloc(sizeof(double*) * cap); rr = malloc(sizeof(double) * cap);
    for (int i = 0; i < cap; i++) {
        B[i] = calloc(m, sizeof(long long)); Bf[i] = calloc(m, sizeof(double));
        mu[i] = calloc(cap, sizeof(double)); r[i] = calloc(cap, sizeof(double));
    }
    for (int i = 0; i < n; i++) { for (int j = 0; j < m; j++) if (scanf("%lld", &B[i][j]) != 1) return 1; refresh_f(i); }
    if (beta <= 1) lll(0, n, delta); else bkz(beta, delta, 8);
    printf("%d %d\n", n, m);
    for (int i = 0; i < n; i++) { for (int j = 0; j < m; j++) printf("%lld ", B[i][j]); printf("\n"); }
    return 0;
}

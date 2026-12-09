"""First-moment prediction of the undeniability edge, synthetic model.

Model: n examples, each with exactly s active features out of k, labels balanced. A forgery of a
writer e needs a signed combination z of examples (z_e = -1; writers can only be removed, others
only added) with sum_i z_i y_i x_i = 0. Splitting by the sign of z_i y_i, both sides must hold the same
multiset of features, so both have m/2 vectors and T = m*s/2 feature occurrences. Treating occurrences
as independent uniform draws,
  P(match) = (T!)^2 / k^(2T) * [x^T] f(x)^k,   f(x) = sum_j x^j / (j!)^2,
and the expected number of forgeries of size m is
  E_m = C(n/2, m/2 - 1) * C(n/2, m/2) * P(match).
Prediction: e is undeniable when max_m E_m < 1. The coefficient is taken by a saddle point.
Usage: first_moment.py n,s [n,s ...]   -> predicted edge k* (features)
"""
import math, sys

def log_coef_power(T, k):
    """log [x^T] f(x)^k by the saddle point, f(x) = sum_j x^j/(j!)^2."""
    def f_and_derivs(r):
        terms = []; j = 0; lt = 0.0
        while True:
            lt_j = j * math.log(r) - 2 * math.lgamma(j + 1) if r > 0 else (0.0 if j == 0 else -1e300)
            terms.append((j, lt_j))
            if j > 10 and lt_j < max(t for _, t in terms) - 40: break
            j += 1
        mx = max(t for _, t in terms)
        F = sum(math.exp(t - mx) for _, t in terms)
        F1 = sum(j * math.exp(t - mx) for j, t in terms)
        F2 = sum(j * j * math.exp(t - mx) for j, t in terms)
        logf = mx + math.log(F)
        mean = F1 / F; var = F2 / F - mean**2
        return logf, mean, var
    lo, hi = 1e-12, 1e8
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        _, mean, _ = f_and_derivs(mid)
        if k * mean < T: lo = mid
        else: hi = mid
    r = math.sqrt(lo * hi)
    logf, mean, var = f_and_derivs(r)
    return k * logf - T * math.log(r) - 0.5 * math.log(2 * math.pi * max(k * var, 1e-12))

def log_E(n, k, s, m):
    T = m * s // 2; h = n // 2
    if m // 2 - 1 > h or m // 2 > h: return -1e300
    lc = (math.lgamma(h + 1) - math.lgamma(m // 2) - math.lgamma(h - m // 2 + 2)
          + math.lgamma(h + 1) - math.lgamma(m // 2 + 1) - math.lgamma(h - m // 2 + 1))
    lp = 2 * math.lgamma(T + 1) - 2 * T * math.log(k) + log_coef_power(T, k)
    return lc + lp

def log_max_E(n, k, s, mmax=600):
    return max((log_E(n, k, s, m), m) for m in range(2, min(n, mmax) + 1, 2))

def edge(n, s, lo=5.0, hi=200000.0):
    if log_max_E(n, int(hi), s)[0] > 0: return None
    while hi / lo > 1.02:
        mid = math.sqrt(lo * hi)
        if log_max_E(n, int(mid), s)[0] > 0: lo = mid
        else: hi = mid
    return int(round(math.sqrt(lo * hi)))

if __name__ == "__main__":
    args = sys.argv[1:] or ["1500,5"]
    for a in args:
        n, s = (int(v) for v in a.split(","))
        print(f"n={n} s={s} predicted edge k*={edge(n, s)}")

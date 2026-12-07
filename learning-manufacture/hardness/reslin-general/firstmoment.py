"""Asymptotic first-moment bound for expansion of random k-scopes (m = Delta n).
log[C(m,t) C(n,r) (r/n)^{kt}] / t  ->  K + eps*log(t/n),  K = 1 + log Delta + (k-1-eps) + (1+eps) log(k-1-eps),
r = (k-1-eps) t. So for n -> infinity, w.h.p. every T with |T| <= gamma n, gamma < exp(-K/eps)/e, has
|N(T)| >= (k-1-eps)|T| (terms with t < 2/eps are O(n^{1-eps t}) by the same formula).
Resulting PC degree constant from Theorem G: (1-2eps)/3 * gamma / (2 d0 C(k-1,2)), d0 = ceil(k Delta)."""
from math import log, exp, ceil, comb
print("k Delta eps   gamma        c (degree > c n)   Pang exponent c^2/2048 (ln S > . n)")
for k in (5,6):
  for Delta in (1.2,1.5,2,3):
    best=(0,0,0)
    for i in range(1,50):
        eps=i/100
        K=1+log(Delta)+(k-1-eps)+(1+eps)*log(k-1-eps); g=exp(-K/eps-1)
        c=(1-2*eps)/3*g/(2*ceil(k*Delta)*comb(k-1,2))
        if c>best[0]: best=(c,eps,g)
    c,eps,g=best
    print(f"{k} {Delta:4} {eps:.2f}  {g:.2e}   {c:.2e}          {c*c/2048:.1e}")

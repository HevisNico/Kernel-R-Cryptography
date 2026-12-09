# Linear-programming attacks on the natural key

## Question

Breaking the natural key (§9 of the paper: k = c·n random 3-sets of n ports, a random lived order, a greedy learner of threshold 1) is finding an exact cover of W by the curriculum triples inside W. Does the linear relaxation of that exact-cover problem, or a strengthening of it, return the lived cover, and does it reach the window c ≈ 3.2–3.35 where the lived secret is unique and the other attacks fail?

## Method

- **Instances.** `lib.py` imports the generator of `../unique-hard-window/common.py` and uses the seeds of that study, so the key (n, c, i) is exactly the key measured there. The attacker sees W and the triples inside W in sorted order, never the lived order. Every cover returned is checked as an exact cover of W and compared with the lived cover P.
- **Plain LP** (`lp`). A x = 1, 0 ≤ x ≤ 1, one random objective, HiGHS interior point with crossover, so the answer is a vertex. Success means the vertex is integral and equals P.
- **LP with iterated fixing** (`fix`). Solve, fix every coordinate at 1 (mode `ones`) or the largest coordinate (mode `max`), unit-propagate, solve the residual LP, repeat; no backtracking. `centre` does the same from an approximate analytic centre of the residual polytope (mean of 8 random vertices, then Newton on the log barrier).
- **LP probing** (`probe`). For every live triple s, set x_s = 1, unit-propagate and test whether the residual LP is feasible. If it is not, s lies in no exact cover and is removed. Repeat to a fixed point, then solve the plain LP on the surviving triples. Every removal is sound, so the lived cover always survives. The cost is one small LP per triple per round.
- **Sherali–Adams level 1** (`sa1`). Pair variables y_st for disjoint triples, the rows "port v times x_s": Σ_{t∋v, t∩s=∅} y_st = x_s for every s and every port v ∉ s, and y_st ≥ x_s + x_t − 1. Full SA-1 (`radius` omitted) has about M²/2 variables and M·N rows (M triples, N = |W|). The local version (`radius` r) keeps only the pairs and rows within distance r of s in the triple-intersection graph; it is a valid relaxation between the LP and full SA-1.
- `run.py` writes one JSON line per key; `summ.py` prints the tables below. "Fractional" is the fraction of coordinates (over all triples inside W) of the returned point that are not 0 or 1. "Integral" counts keys where the returned point is an exact cover, the lived one or another.

```
python3 run.py lp     2.0,2.25,2.5,2.75,3.0,3.2,3.35,4.0 300,1200,4800 10 lp_res.jsonl
python3 run.py lp     2.5,3.0,3.2,3.35,4.0 60,90,150 10 lp_res.jsonl
python3 run.py lp     2.25,2.5,2.6,2.75 10000,20000 10 lp_large_res.jsonl
python3 run.py fix    2.5,2.75,3.0,3.2,3.35,4.0 300,1200 10 fix_res.jsonl
python3 run.py fix    2.5,3.0,3.2,3.35,4.0 60,90,150 10 fix_res.jsonl
python3 run.py centre 2.5,3.0,3.2,3.35,4.0 300 10 centre_res.jsonl
python3 run.py probe  2.5,3.0,3.2,3.35,4.0 60,90,150,300 10 probe_res.jsonl
python3 run.py probe  2.5,2.75,3.0,3.2 600 10 probe_res.jsonl
python3 run.py sa1    2.5,3.0,3.2,3.35,4.0 300 10 sa1_r2_res.jsonl 2 2      # radius 2
SA_TLIM=900 python3 run.py sa1 2.5,3.0,3.2,3.35,4.0 60,90 10 sa1_full_res.jsonl 1   # also n = 150 at c = 2.5
SA_TLIM=900 python3 run.py sa1 3.35,4.0 60 10 sa1_full_c_res.jsonl 1
SA_TLIM=1800 python3 run.py sa1 2.5 300 10 sa1_full_b_res.jsonl 1        # stopped after one key
python3 summ.py *.jsonl
```

Requirements: numpy, scipy ≥ 1.11 (HiGHS). Raw outputs: `*_res.jsonl`.

## Results

**Plain LP: a sharp threshold at c_LP ≈ 2.5–2.6, which does not drift up with n.** Lived cover returned / keys, and the mean fractional fraction:

| c | n = 300 | 1200 | 4800 | 10⁴ | 2·10⁴ |
|---|---|---|---|---|---|
| 2.0 | 10/10 (0) | 10/10 (0) | 10/10 (0) | — | — |
| 2.25 | 9/10 (0.05) | 10/10 (0) | 10/10 (0) | 10/10 (0) | 10/10 (0) |
| 2.5 | 4/10 (0.31) | 5/10 (0.27) | 9/10 (0.05) | 9/10 (0.05) | 8/10 (0.11) |
| 2.6 | — | — | — | 1/10 (0.47) | 0/10 (0.52) |
| 2.75 | 0/10 (0.50) | 0/10 (0.51) | 0/10 (0.51) | 0/10 (0.50) | 0/10 (0.50) |
| 3.0 | 0/10 (0.47) | 0/10 (0.47) | 0/10 (0.47) | — | — |
| 3.2 | 0/10 (0.44) | 0/10 (0.44) | 0/10 (0.43) | — | — |
| 3.35 | 0/10 (0.42) | 0/10 (0.41) | 0/10 (0.42) | — | — |
| 4.0 | 0/10 (0.35) | 0/10 (0.34) | 0/10 (0.35) | — | — |

Above the threshold the LP point keeps a weak bias toward P (mean x on P ≈ 0.27–0.37 at c = 3–3.35, against about 0.15 for a uniform spread), but a fraction 0.34–0.51 of the coordinates stays fractional at every n. At small n the LP succeeds above the threshold on a few keys (c = 3.0: 5/10 at n = 60, 3/10 at n = 90, 1/10 at n = 150, 0/10 from n = 300).

**LP with iterated fixing** adds little. At n = 300: 7/10 (`ones`) and 8/10 (`max`) at c = 2.5; 0/10 and 1/10 at c = 2.75; 2/10 and 0/10 at c = 3.0; 0/10 at c = 3.2, 3.35 and 4.0. At n = 1200: 8/10 at c = 2.5 and 0/10 at every c ≥ 2.75. Analytic-centre decimation at n = 300: 7/10 at c = 2.5, 0/10 at c = 3.0, 3.2, 3.35 and 4.0.

**LP probing** is the strongest procedure that runs at n ≥ 300. Lived cover returned / keys (integral points in brackets when another cover was returned):

| c | n = 60 | 90 | 150 | 300 | 600 |
|---|---|---|---|---|---|
| 2.5 | 9/10 (10/10) | 10/10 | 10/10 | 9/10 | 10/10 |
| 2.75 | — | — | — | — | 2/10 |
| 3.0 | 9/10 (10/10) | 7/10 | 6/10 | 2/10 | 0/10 |
| 3.2 | 4/10 (6/10) | 4/10 (5/10) | 4/10 | 0/10 | 0/10 |
| 3.35 | 6/10 (7/10) | 3/10 | 1/10 | 0/10 | — |
| 4.0 | 0/10 (1/10) | 0/10 | 0/10 | 0/10 | — |

Probing moves the threshold from c_LP ≈ 2.5–2.6 to about 2.75 (10/10 at c = 2.5, 2/10 at c = 2.75, 0/10 at c = 3.0 and 3.2, n = 600). Inside the window it succeeds only at small n, and its success decays with n at every c ≥ 3.0, as belief propagation's does (`../unique-hard-window/`). At n = 300 the fractional fraction after probing is 0.37 / 0.44 / 0.41 / 0.35 at c = 3.0 / 3.2 / 3.35 / 4.0, and 0.46 / 0.44 at c = 3.0 / 3.2 for n = 600.

**Sherali–Adams level 1.**
- Full SA-1 solves only at small sizes with HiGHS. At n = 300 it finishes in about a second when the relaxation is integral (c = 2.5, one key, returning P), but at c = 3.0, in exploratory runs not kept in the raw outputs, neither the interior-point method (numerical failure, or 15 GB of memory exhausted) nor dual simplex (no answer after 25 minutes) returned a solution for one key with about 10⁵ pair variables and 2·10⁵ rows.
- Where it runs, full SA-1 is stronger than the LP and than probing. Lived cover returned / keys: c = 2.5: 9/10, 10/10, 10/10 at n = 60, 90, 150 (LP: 7/10, 6/10, 6/10). c = 3.0: 9/10 and 9/10 at n = 60, 90 (LP: 5/10, 3/10). c = 3.2: 5/10 at n = 60 (LP 0/10) and 2/2 at n = 90 (the third key at n = 90 did not finish in over an hour; the run was stopped there). c = 3.35: 7/10 at n = 60. c = 4.0: 1/10 at n = 60.
- Radius-2 SA-1 runs at n = 300: 5/10 at c = 2.5, 0/10 at c = 3.0, 3.2, 3.35 and 4.0, with fractional fraction 0.27 / 0.48 / 0.46 / 0.43 / 0.37. Radius 3 at c = 3.0, n = 300 already failed numerically in an exploratory run.

## Conclusion

- **The plain LP threshold is c_LP ≈ 2.5–2.6.** The LP returns the lived cover in 10/10 keys at c = 2.25 up to n = 2·10⁴ and in 0/10 keys at c = 2.6 (n = 2·10⁴) and at every c ≥ 2.75 measured, with about half the coordinates fractional. At c = 2.5 it holds at 8–9/10 from n = 4800 to 2·10⁴: no upward drift.
- **The strengthened relaxations reach into c ≥ 3.2 at small n only.** LP probing returns the lived cover in 4/10 keys at c = 3.2 for n = 60, 90 and 150, and full SA-1 in 5/10 at c = 3.2 and 7/10 at c = 3.35 for n = 60. At n = 300 (c = 3.2 is unique from n ≈ 240), probing and radius-2 SA-1 return it in 0/10 keys at c = 3.2, 3.35 and 4.0; probing also gives 0/10 at c = 3.2 for n = 600. Full SA-1 could not be solved at n = 300 for c ≥ 3.0.
- **Status of the window.** The window c ≈ 3.2–3.35 stands at n ≥ 300 against every LP-based attack that runs at that size. Below n ≈ 150 it is exposed to LP probing and to SA-1, a finite-size effect of the same kind as the c = 3 exposure to BP. Whether full SA-1, or a higher level, keeps a non-zero success at c ≥ 3.2 for n ≥ 300 is open: it was not solvable with the LP solver used here.

# Plurality of lived secrets: one public key (curriculum, W), how many secrets P?

Folder: `learning-manufacture/natural/plurality/`.
Scripts: `plural.py` (main run), `dlx.c` (exact-cover enumerator; build with `gcc -O2 -o dlx dlx.c`), `relive.py` (small-n re-living), `count.py` (larger exact counts), `analyze.py` (tables), `run_all.sh`.
Raw data: `res_{60,120,240,300}.jsonl`, `relive.jsonl`, `count.jsonl`. All tables: `tables.txt`.

## Verdict

1. **Covers of W are not unique at c = 4–5.** The kill criterion is not triggered. Wherever counting is feasible (n ≤ 180), W has more than one exact cover in almost every instance:
   - n = 60: 16/20 at c = 4 and 20/20 at c = 4.5–5;
   - n = 90: 20/20;
   - n = 120: 60/60;
   - n = 150: 19/20;
   - n = 180: 19/20.
   Cover counts grow with n at c ≥ 4.5. For example, n = 90 at c = 4.5 has a median of about 7,000 covers, all counted exactly. At n = 120, c ≥ 4.5 hits the cap of 1,000 in 36 of 40 instances.
2. **Every exact cover of W can be reached by greedy. This is a theorem, not a statistic.** P is maximal, so every curriculum triple meets W. It therefore meets some triple of any exact cover P′ of W, which makes P′ a maximal packing: live P′'s triples first and greedy outputs P′. Empirically, 66,063 of 66,063 covers in the main run are maximal packings.
3. **The operational version dies: re-living does not reproduce W.**
   - P(W′ = W) under a fresh random order drops about ×10 for every +6 ports, roughly e^(−0.38·n). It is about 10⁻² at n = 12 and about 10⁻⁶ at n = 45.
   - At n ≥ 60 there were 0 hits in 2.04 M re-lives.
   - When W′ = W does happen (small n), P′ ≠ P 70–98 % of the time. Plurality is real, but a learner cannot *sample* a second secret for the same key by living. Other secrets exist only as solutions to a hard search.
4. **Knowing P does not help find a second cover.**
   - n = 120: median time to a second cover given P is 0.5–0.7 s, with or without phase hints, against 0.5–0.7 s to find any cover from scratch.
   - n = 240–300, c ≥ 3.5: both time out at a budget of about 20 s. The P-phase-hinted second-cover search succeeded once in 140 runs.
   - The reason is that the other covers are **far** from P. The nearest other cover differs in about 0.5–0.7·|P| triples (median 7–8 at n = 60, 16–20 at n = 120, 30–36 at n = 180, 56–68 at n = 240–300 where one was found). Local swaps of ≤ 3 triples exist in ≤ 2/20 instances at n = 60 and in 0 instances at n ≥ 120.
5. **Caveat.** At n = 240–300, nothing (DLX or SAT) finds even one cover of W within 20–30 s. The table entry "1" there means only "P, nothing else found". It is **not** evidence that the cover is unique. At c = 5, DLX still found a second, distant cover in 6/20 instances at n = 240 and 1/10 at n = 300. At these sizes plurality is inferred from the n ≤ 180 trend and the first-moment estimate (RESULTS S2, c* ≈ 3.55). It is not measured.

**Bottom line.** "One public key, many valid secrets, all greedy-reachable": yes for c ≥ 4, measured up to n = 180. "Many *lived* secrets", meaning re-living yields the same key with a different secret: no. That probability is exponentially small in n. What survives is witness ambiguity: the key does not determine the secret, and an extra secret is as hard to find as breaking the key. Neither the owner nor an attacker gets a cheap second secret.

## Protocol (for comparison with other runs)

- **Instance generator** (`plural.make`):
  - `rng = random.Random(seed)`, `k = round(c·n)`.
  - `L = sorted(set(tuple(sorted(rng.sample(range(n),3))) for _ in range(k)))`. Duplicates collapse, so the real k/n is slightly lower; see the table.
  - The life is `order = list(range(len(L))); rng.shuffle(order)`, followed by greedy disjoint packing → P, W.
  - Re-lives keep shuffling with the same rng.
  - This differs from `natural/greedy.py`, which uses `int(c·n)` and the hash order of `list(set)`. The distribution is the same; the individual instances are not.
- **Seeds.**
  - `plural.py`: `1000003·n + 7919·int(10c) + i`, with i = 0…19 (0…9 at n = 300).
  - `relive.py`: `7n + 1009·int(10c) + 100003·i`.
  - `count.py`: `31n + 1013·int(10c) + 99991·i`.
- **Decoys per port**, k/n − |P|/n (means; |P|/n ≈ 0.25–0.275):

| c | decoys/port k/n − \|P\|/n | curriculum triples inside W per port of W | non-P triples inside W per port of W |
|---|---|---|---|
| 3.0 | 2.74 | 1.93–2.06 | 1.60–1.73 |
| 3.5 | 3.24 | 2.31–2.40 | 1.98–2.07 |
| 4.0 | 3.73 | 2.68–2.86 | 2.35–2.53 |
| 4.5 | 4.22 | 3.06–3.23 | 2.73–2.90 |
| 5.0 | 4.72 | 3.56–3.63 | 3.23–3.30 |

  About 6 decoys per port corresponds to c ≈ 6.27, which is outside this grid.
- **SAT solver.**
  - CaDiCaL 1.5.3 via pysat (`Cadical153`), one variable per curriculum triple inside W.
  - Per port of W: at-least-one, plus pairwise at-most-one.
  - Wall-clock limits are emulated with conflict-budget chunks (5,000, doubling up to 40,000) because this pysat build has no interrupt. Limits overshoot by up to about 30 %.
  - Budgets: 10 s at n ≤ 120 and 20 s at n ≥ 240, for each of three runs: any cover from scratch; second cover with blocking clause ¬P; second cover with ¬P plus phases set to P.
- **Enumeration.**
  - Knuth DLX in C, choosing the column with the fewest remaining candidates.
  - `plural.py`: cap 1,000 covers, 30 s. `count.py`: cap 10⁶, 120 s.
  - "Complete" means the search tree was exhausted.
- **Re-living.** 20,000 orders per instance at n = 60, 10,000 at n = 120, 4,000 at n = 240–300, and 50,000 at n ≤ 45.
- **Hardware.** 4 cores, shared with other jobs, so the timings are only indicative.

## Tables

### (a,b,d-structure) covers of W, main run (cap 1000, 30 s DLX)
| n | c | inst | |W| med | covers med [min,max] (lower bound if capped/timeout) | #inst covers>1 | #inst capped@1000 | #DLX complete | maximal/covers | min dist to P med | local swap<=3 | mean overlap other/P |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 60 | 3.0 | 20 | 45.0 | 1.0 [1,4] | 5 | 0 | 20 | 29/29 | 12 | 1 | 0.36 |
| 60 | 3.5 | 20 | 48.0 | 2.5 [1,101] | 13 | 0 | 20 | 173/173 | 10 | 2 | 0.30 |
| 60 | 4.0 | 20 | 48.0 | 29.5 [1,344] | 16 | 0 | 20 | 950/950 | 8.0 | 2 | 0.20 |
| 60 | 4.5 | 20 | 48.0 | 65.5 [10,1001] | 20 | 2 | 18 | 4202/4202 | 7.0 | 1 | 0.19 |
| 60 | 5.0 | 20 | 48.0 | 1000.0 [376,1001] | 20 | 12 | 8 | 17178/17178 | 7.0 | 1 | 0.14 |
| 120 | 3.0 | 20 | 90.0 | 1.0 [1,1] | 0 | 0 | 20 | 20/20 | - | 0 | - |
| 120 | 3.5 | 20 | 93.0 | 1.5 [1,13] | 10 | 0 | 20 | 62/62 | 23.0 | 0 | 0.21 |
| 120 | 4.0 | 20 | 96.0 | 153.5 [5,879] | 20 | 0 | 16 | 6095/6095 | 16.5 | 0 | 0.20 |
| 120 | 4.5 | 20 | 99.0 | 1001.0 [59,1001] | 20 | 16 | 3 | 17177/17177 | 16.0 | 0 | 0.17 |
| 120 | 5.0 | 20 | 99.0 | 1001.0 [1001,1001] | 20 | 20 | 0 | 20020/20020 | 20.0 | 0 | 0.12 |
| 240 | 3.0 | 20 | 186.0 | 1.0 [1,1] | 0 | 0 | 19 | 20/20 | - | 0 | - |
| 240 | 3.5 | 20 | 187.5 | 1.0 [1,1] | 0 | 0 | 6 | 20/20 | - | 0 | - |
| 240 | 4.0 | 20 | 192.0 | 1.0 [1,1] | 0 | 0 | 0 | 20/20 | - | 0 | - |
| 240 | 4.5 | 20 | 192.0 | 1.0 [1,1] | 0 | 0 | 0 | 20/20 | - | 0 | - |
| 240 | 5.0 | 20 | 198.0 | 1.0 [1,2] | 6 | 0 | 0 | 26/26 | 56.5 | 0 | 0.14 |
| 300 | 3.0 | 10 | 231.0 | 1.0 [1,1] | 0 | 0 | 9 | 10/10 | - | 0 | - |
| 300 | 3.5 | 10 | 234.0 | 1.0 [1,1] | 0 | 0 | 0 | 10/10 | - | 0 | - |
| 300 | 4.0 | 10 | 238.5 | 1.0 [1,1] | 0 | 0 | 0 | 10/10 | - | 0 | - |
| 300 | 4.5 | 10 | 243.0 | 1.0 [1,1] | 0 | 0 | 0 | 10/10 | - | 0 | - |
| 300 | 5.0 | 10 | 246.0 | 1.0 [1,2] | 1 | 0 | 0 | 11/11 | 68 | 0 | 0.15 |

### (d) attacker timing: any cover vs second cover given P
| n | c | any cover from scratch: solved, median s | 2nd cover given P (no hint): solved / UNSAT / timeout, median s | 2nd cover given P (phase=P): solved / UNSAT / timeout, median s |
|---|---|---|---|---|
| 60 | 3.0 | 20/20 (timeout 0), 0.00 | 5/15/0, 0.00 | 5/15/0, 0.00 |
| 60 | 3.5 | 20/20 (timeout 0), 0.00 | 13/7/0, 0.00 | 13/7/0, 0.00 |
| 60 | 4.0 | 20/20 (timeout 0), 0.00 | 16/4/0, 0.00 | 16/4/0, 0.02 |
| 60 | 4.5 | 20/20 (timeout 0), 0.00 | 20/0/0, 0.00 | 20/0/0, 0.00 |
| 60 | 5.0 | 20/20 (timeout 0), 0.00 | 20/0/0, 0.00 | 20/0/0, 0.00 |
| 120 | 3.0 | 20/20 (timeout 0), 0.02 | 0/20/0, 0.04 | 0/20/0, 0.04 |
| 120 | 3.5 | 20/20 (timeout 0), 0.55 | 9/10/1, 0.88 | 10/10/0, 1.40 |
| 120 | 4.0 | 20/20 (timeout 0), 0.60 | 20/0/0, 0.66 | 20/0/0, 1.52 |
| 120 | 4.5 | 20/20 (timeout 0), 0.70 | 20/0/0, 0.70 | 20/0/0, 0.31 |
| 120 | 5.0 | 20/20 (timeout 0), 0.52 | 20/0/0, 0.49 | 20/0/0, 0.23 |
| 240 | 3.0 | 18/20 (timeout 2), 1.08 | 0/16/4, 2.50 | 0/16/4, 1.92 |
| 240 | 3.5 | 5/20 (timeout 15), 21.31 | 0/1/19, 22.71 | 0/1/19, 24.88 |
| 240 | 4.0 | 0/20 (timeout 20), 23.87 | 0/0/20, 23.95 | 0/0/20, 21.61 |
| 240 | 4.5 | 0/20 (timeout 20), 24.69 | 0/0/20, 24.87 | 0/0/20, 21.31 |
| 240 | 5.0 | 0/20 (timeout 20), 25.79 | 0/0/20, 25.37 | 1/0/19, 24.43 |
| 300 | 3.0 | 9/10 (timeout 1), 4.33 | 0/8/2, 5.94 | 0/8/2, 5.27 |
| 300 | 3.5 | 0/10 (timeout 10), 21.78 | 0/0/10, 22.09 | 0/0/10, 23.19 |
| 300 | 4.0 | 0/10 (timeout 10), 23.45 | 0/0/10, 24.12 | 0/0/10, 26.19 |
| 300 | 4.5 | 0/10 (timeout 10), 23.18 | 0/0/10, 22.96 | 0/0/10, 25.49 |
| 300 | 5.0 | 0/10 (timeout 10), 25.86 | 0/0/10, 24.93 | 0/0/10, 29.47 |

### (c) re-living, main run (no hit at n >= 60)
| n | c | orders per inst | total re-lives | same W | same W & P'!=P | P(same |W|) mean | sd(|W|) |
|---|---|---|---|---|---|---|---|
| 60 | 3.0 | 20000 | 400000 | 0 | 0 | 0.315 | 2.81 |
| 60 | 3.5 | 20000 | 400000 | 0 | 0 | 0.325 | 2.72 |
| 60 | 4.0 | 20000 | 400000 | 0 | 0 | 0.330 | 2.64 |
| 60 | 4.5 | 20000 | 400000 | 0 | 0 | 0.352 | 2.59 |
| 60 | 5.0 | 20000 | 400000 | 0 | 0 | 0.380 | 2.52 |
| 120 | 3.0 | 10000 | 200000 | 0 | 0 | 0.237 | 3.94 |
| 120 | 3.5 | 10000 | 200000 | 0 | 0 | 0.220 | 3.82 |
| 120 | 4.0 | 10000 | 200000 | 0 | 0 | 0.252 | 3.73 |
| 120 | 4.5 | 10000 | 200000 | 0 | 0 | 0.224 | 3.65 |
| 120 | 5.0 | 10000 | 200000 | 0 | 0 | 0.250 | 3.55 |
| 240 | 3.0 | 4000 | 80000 | 0 | 0 | 0.168 | 5.57 |
| 240 | 3.5 | 4000 | 80000 | 0 | 0 | 0.154 | 5.43 |
| 240 | 4.0 | 4000 | 80000 | 0 | 0 | 0.150 | 5.27 |
| 240 | 4.5 | 4000 | 80000 | 0 | 0 | 0.158 | 5.16 |
| 240 | 5.0 | 4000 | 80000 | 0 | 0 | 0.166 | 5.04 |
| 300 | 3.0 | 4000 | 40000 | 0 | 0 | 0.158 | 6.20 |
| 300 | 3.5 | 4000 | 40000 | 0 | 0 | 0.174 | 6.03 |
| 300 | 4.0 | 4000 | 40000 | 0 | 0 | 0.158 | 5.87 |
| 300 | 4.5 | 4000 | 40000 | 0 | 0 | 0.169 | 5.74 |
| 300 | 5.0 | 4000 | 40000 | 0 | 0 | 0.176 | 5.60 |

### (c) re-living at small n, where W'=W is observable

| n | c | orders/inst | mean P(W'=W) | inst with any W'=W | P(P'!=P \| W'=W) pooled | median #covers (exact) |
|---|---|---|---|---|---|---|
| 12 | 3.0 | 50000 | 3.9e-02 | 20/20 | 0.78 (30234/38531) | 3.0 |
| 12 | 4.0 | 50000 | 1.6e-02 | 20/20 | 0.82 (13335/16333) | 3.0 |
| 12 | 5.0 | 50000 | 3.5e-02 | 20/20 | 0.94 (32808/34808) | 6.0 |
| 18 | 3.0 | 50000 | 1.8e-03 | 20/20 | 0.71 (1304/1831) | 2.0 |
| 18 | 4.0 | 50000 | 2.5e-03 | 20/20 | 0.94 (2330/2490) | 4.0 |
| 18 | 5.0 | 50000 | 1.5e-03 | 20/20 | 0.94 (1373/1458) | 16.0 |
| 24 | 3.0 | 50000 | 1.4e-04 | 16/20 | 0.69 (94/137) | 1.5 |
| 24 | 4.0 | 50000 | 1.7e-04 | 19/20 | 0.92 (160/173) | 7.0 |
| 24 | 5.0 | 50000 | 3.3e-04 | 19/20 | 0.98 (326/331) | 52.0 |
| 30 | 3.0 | 50000 | 3.5e-05 | 11/20 | 0.91 (32/35) | 2.5 |
| 30 | 4.0 | 50000 | 7.0e-06 | 4/20 | 0.86 (6/7) | 8.5 |
| 30 | 5.0 | 50000 | 3.4e-05 | 10/20 | 0.97 (33/34) | 43.0 |
| 45 | 3.0 | 50000 | 0.0e+00 | 0/20 | - (0/0) | 1.0 |
| 45 | 4.0 | 50000 | 0.0e+00 | 0/20 | - (0/0) | 15.5 |
| 45 | 5.0 | 50000 | 1.0e-06 | 1/20 | 1.00 (1/1) | 369.5 |

### (a) larger exact counts, count.py (cap 1e6, 120 s; covers far from P)


| n | c | complete counts | covers (sorted; lower bounds where incomplete) | inst with >1 cover | min distance P->other cover (median, triples) |
|---|---|---|---|---|---|
| 90 | 3.5 | 10/10 | [1, 1, 1, 1, 2, 3, 3, 5, 11, 16] | 6/10 | 10.5 |
| 90 | 4.0 | 10/10 | [5, 5, 7, 9, 42, 84, 86, 113, 140, 3178] | 10/10 | 11.5 |
| 90 | 4.5 | 10/10 | [107, 195, 560, 5369, 6359, 7510, 7539, 13794, 14089, 18029] | 10/10 | 10.0 |
| 150 | 3.5 | 10/10 | [1, 1, 1, 1, 1, 1, 1, 4, 5, 9] | 3/10 | 23 |
| 150 | 4.0 | 5/10 | [1, 5, 44, 91, 104, 109, 114, 130, 182, 396] | 9/10 | 25 |
| 150 | 4.5 | 0/10 | [172, 335, 341, 343, 350, 353, 410, 412, 464, 701] | 10/10 | 25.5 |
| 180 | 3.5 | 8/10 | [1, 1, 1, 1, 1, 1, 2, 2, 2, 3] | 4/10 | 30.0 |
| 180 | 4.0 | 2/10 | [1, 4, 8, 9, 9, 9, 11, 13, 14, 21] | 9/10 | 34 |
| 180 | 4.5 | 0/10 | [15, 19, 24, 27, 32, 40, 42, 54, 73, 85] | 10/10 | 35.0 |

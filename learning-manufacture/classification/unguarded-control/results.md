# M1b: is the silence guard necessary? Monotone controls

Exploration, not preregistered. Same family as M1 (`learning-manufacture/classification/results.md`). Every found history was turned into an explicit order and re-simulated from zero. All of them reproduced the public final state exactly: all 191 B runs and all 624 solved C runs (12 C runs hit the budget) and 54/54 in A. Hardware: 4-core box with 3 worker processes (one per experiment; 1 core left free). Total wall time was about 80 min.

## Protocol

| Item | A: BSF, depression off | B: write-unless-saturated (no guard) | C: guard + per-port saturation |
|---|---|---|---|
| Law | `bsf.py` unchanged except that σ=0 patterns never act (q− = 0). A σ=1 pattern potentiates all its active synapses (q+ = 1) iff h = Σ J_i ξ_i ≤ K1 = 5 (h < θ+δ, θ = 5, δ = 1, M = 10). Margin-gated stop-learning. | A lesson (3-set) adds +1 to each of its ports with g_p < C. Nothing else. C = 1, 2, 3. | A lesson writes iff Σ_{p∈T} g_p < t, and then adds +1 only to its ports with g_p < C. Grid: (t,C) = (1,1), (2,1), (2,2), (3,2), (4,2), (5,2). B is the endpoint t = 3C of this family, because there the guard never bites. |
| Generator | `bsf.py` Instance: N = 10P/λ, λ = 4, P patterns of M = 10 active inputs, J0 ~ Bernoulli(0.5), σ ~ Bernoulli(0.5), one epoch. Seed `1e6 + 1000N + 20·int(10λ) + k` (exp3.py formula). Planted order from rng(seed+3). | k = round(c·n) distinct uniform 3-subsets of [n], one pass in uniform random order. c ∈ {3,4,5}. | same as B |
| Publication | Patterns **re-indexed in lexicographic order of their active sets** before planting. | Curriculum **published sorted** (lexicographic). The lived order is never visible to the encoder. | same |
| Seeds | k = 0..5 | `random.Random(1000003·t + 10007·int(100c) + 101·n + rep + 500009·(C−t))`, 4 reps | same formula; 5 reps. For C = t these are the same instances as M1 exp1 reps 0..4. |
| Inverse | Given J0, patterns, σ and Jf, find a permutation reproducing Jf. | Given the sorted curriculum and final g, find an order reproducing g. | same |
| Encoding | `satenc_nodep.py` = `bsf-comparison/satenc.py` with dn_t := false. Time-indexed, otherwise unchanged. | `capped.py` (below). It returns 0 conflicts. | `capped.py`: monotone state means non-writers can be moved to the end WLOG, and g_p(time) = min(C, #earlier writers on p). Variables: writer w_T, plus a precedence literal for each candidate pair sharing a port. Constraints: (i) per-port count (= g_p if g_p < C, ≥ C if g_p = C); (ii) lessons that are not a final no-op are forced writers; (iii) guard: per writer, unary lower-bound counters of earlier writers per port, then Σ_p min(C, ·) ≤ t−1 and some port < C. Same-port triangles are eager; other precedence cycles are cut lazily (CEGAR, conflicts summed). |
| Solver | pysat 1.9.dev25, `cadical195` (as exp3) | `Cadical153` (as M1 exp1) | `Cadical153` |
| Budget | 1,000,000 conflicts. The 300 s wall interrupt was **inoperative**, because cadical195 in pysat does not support interrupts; the timer thread raised. Every A instance finished within budget anyway (max 440k conflicts, 392 s). | 100k conflicts, 60 s | 1,000,000 conflicts, 150 s wall (interrupt works) |
| Verification | `inst.run(seq) == Jf` | topological order of writers, then the rest, simulated from zero, g compared | same |
| Order-dependence probe | 100 uniform random permutations of the same patterns: the fraction reproducing the planted Jf, and the number of distinct final states. The same probe was run with depression on (original law). | 100 random orders of the curriculum: fraction reproducing g, distinct final states | same |
| Stopping | Ran P = 16..160. Stopped by me before P = 200 for time. | n up to 960 (C=1) / 480 (C=2,3) | A series stops after the first n where at least half the runs are unsolved. Stopped by me for time at n = 180 (C ≤ t series) and n = 300/360 (t > C series). |

Fits: least squares on log(median conflicts), using only uncensored medians with ≥ 4 reps. Exponential fits log c = a + b·size; power fits log c = a + b·log size. C fits use n ≥ 60 (reported per +30 ports); A fits use P ≥ 16 (reported per +16 patterns). Medians count unsolved runs at the budget, so "≥" marks a censored median (at least half unsolved), and [n=k] marks a cell with only k reps (not fitted).

## B: unguarded monotone ("write-unless-saturated")

**There is no secret.** Each lesson adds +1 to each unsaturated port, so g_p = min(C, #lessons containing p) after any order. The final state is a function of the curriculum alone. This was confirmed empirically: in every instance, 100/100 random orders reproduce the planted state (1 distinct final state), and the inverse solver needs 0 conflicts.

| series | n=30 | n=60 | n=120 | n=240 | n=480 | n=960 | exp fit (R²) | power fit (R²) | distinct finals /100 (largest size) |
|---|---|---|---|---|---|---|---|---|---|
| C=1, t=3, c=3 | 0 | 0 | 0 | 0 | 0 | 0 | n/a | n/a | 1 |
| C=1, t=3, c=4 | 0 | 0 | 0 | 0 | 0 | 0 | n/a | n/a | 1 |
| C=1, t=3, c=5 | 0 | 0 | 0 | 0 | 0 | 0 [n=3] | n/a | n/a | 1 |
| C=2, t=6, c=3 | 0 | 0 | 0 | 0 | 0 | — | n/a | n/a | 1 |
| C=2, t=6, c=4 | 0 | 0 | 0 | 0 | 0 | — | n/a | n/a | 1 |
| C=2, t=6, c=5 | 0 | 0 | 0 | 0 | 0 | — | n/a | n/a | 1 |
| C=3, t=9, c=3 | 0 | 0 | 0 | 0 | 0 | — | n/a | n/a | 1 |
| C=3, t=9, c=4 | 0 | 0 | 0 | 0 | 0 | — | n/a | n/a | 1 |
| C=3, t=9, c=5 | 0 | 0 | 0 | 0 | 0 | — | n/a | n/a | 1 |

The same holds for any t ≥ 3C in family C (the guard can only silence a lesson whose ports are all saturated, which is a no-op anyway). It also holds for any learner that writes each port independently with saturation. Removing the whole-lesson silence guard from the monotone cell destroys order dependence completely, not just hardness.

## C: guard + per-port saturation (which ingredient matters)

Median CaDiCaL conflicts (same encoding for every row):

| series | n=30 | n=60 | n=90 | n=120 | n=150 | n=180 | n=240 | n=300 | n=360 | exp fit (R²) | power fit (R²) | distinct finals /100 (largest size) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| t=1, C=1, c=3 | 48 | 560 | 825 | 2,297 | 3,940 | 4,156 | — | — | — | ×1.75/+30, 0.929 | n^2.05, 0.945 | 100 |
| t=1, C=1, c=4 | 68 | 854 | 1,918 | 19,358 | 45,509 | 647,599 (2/5 uns) | — | — | — | ×5.17/+30, 0.967 | n^5.80, 0.908 | 100 |
| t=1, C=1, c=5 | 304 | 1,252 | 2,877 | 4,124 | 49,895 | 139,365 | — | — | — | ×3.41/+30, 0.932 | n^4.29, 0.856 | 100 |
| t=2, C=1, c=3 | 9 | 42 | 19 | 34 | 45 | 28 | — | — | — | ×1.01/+30, 0.001 | n^-0.02, 0.001 | 100 |
| t=2, C=1, c=4 | 18 | 38 | 73 | 102 | 103 | 131 | — | — | — | ×1.33/+30, 0.860 | n^1.08, 0.942 | 100 |
| t=2, C=1, c=5 | 36 | 29 | 26 | 82 | 154 | 145 | — | — | — | ×1.65/+30, 0.853 | n^1.80, 0.831 | 100 |
| t=2, C=2, c=3 | 151 | 2,133 | 32,017 | 284,676 | 800,585 (2/5 uns) | ≥1,000,000 (4/5 uns) | — | — | — | ×7.37/+30, 0.965 | n^6.62, 0.995 | 100 |
| t=2, C=2, c=4 | 198 | 875 | 12,445 | 132,895 | 543,955 (1/5 uns) | ≥1,000,000 (3/5 uns) | — | — | — | ×8.73/+30, 0.983 | n^7.12, 0.998 | 100 |
| t=2, C=2, c=5 | 186 | 2,796 | 2,775 | 114,386 | 162,876 | — | — | — | — | ×4.91/+30, 0.833 | n^5.07, 0.794 | 100 |
| t=3, C=2, c=3 | 148 | 313 | 615 | 4,762 | 3,835 | 2,061 | 11,259 | 13,191 | 27,765 | ×1.49/+30, 0.820 | n^2.37, 0.884 | 100 |
| t=3, C=2, c=4 | 132 | 1,466 | 2,959 | 3,681 | 3,858 | 18,551 | 14,342 | 31,670 | 59,004 | ×1.43/+30, 0.919 | n^2.04, 0.913 | 100 |
| t=3, C=2, c=5 | 541 | 701 | 5,058 | 3,667 | 15,559 | 18,490 | 31,418 | 46,861 | 471,204 [n=1] | ×1.60/+30, 0.822 | n^2.51, 0.926 | 100 |
| t=4, C=2, c=3 | 69 | 176 | 242 | 114 | 159 | 367 | 1,088 | 1,621 | — | ×1.37/+30, 0.786 | n^1.42, 0.619 | 100 |
| t=4, C=2, c=4 | 226 | 733 | 573 | 1,463 | 1,462 | 1,798 | 2,479 | 4,723 | — | ×1.27/+30, 0.908 | n^1.19, 0.868 | 100 |
| t=4, C=2, c=5 | 133 | 141 | 995 | 1,938 | 2,418 | 3,315 | 3,541 | 11,766 | — | ×1.54/+30, 0.790 | n^2.33, 0.905 | 100 |
| t=5, C=2, c=3 | 2 | 0 | 4 | 9 | 5 | 12 | 11 | 9 | — | ×1.24/+30, 0.499 | n^1.30, 0.695 | 100 |
| t=5, C=2, c=4 | 3 | 2 | 6 | 5 | 7 | 23 | 12 | 29 | — | ×1.33/+30, 0.765 | n^1.51, 0.824 | 100 |
| t=5, C=2, c=5 | 1 | 3 | 11 | 14 | 20 | 25 | 26 | 37 | — | ×1.29/+30, 0.738 | n^1.41, 0.897 | 100 |

Order dependence (last column) is total in every C series: 100 random orders give 100 distinct final states. Yet cost differs by 4–5 orders of magnitude.

**Reading.** The series split cleanly by whether the guard **prevents clipping**. Note that t ≤ C ⇔ (Σ g < t ⇒ every port < C), i.e. every write is a whole +1 dose on all three ports.

| regime | series | behaviour |
|---|---|---|
| t ≤ C (guard, never clips) | (1,1), (2,2) | Hard. ×3.4–8.7 per +30 ports. Power fits need exponent 4.3–7.1. (2,2) is censored at n = 180 (3–4 of 5 runs at 1M). This reproduces M1 exp1 with a different encoding: n=150, c=3 is 801k here vs 403k in M1. |
| t = C+1 | (2,1), (3,2) | (2,1) is **flat**: 28–145 conflicts at n = 180. (3,2) grows mildly: ~n^2.0–2.5, ×1.4–1.6 per +30, 3·10⁴–6·10⁴ at n = 360. |
| t ≥ C+2 | (4,2), (5,2) | (4,2): ~n^1.2–2.3, ≤ 1.2·10⁴ at n = 300. (5,2): ≤ 40 conflicts up to n = 300. |
| t ≥ 3C (B) | (3,1), (6,2), (9,3) | Order-independent. 0 conflicts. |

Mechanism: once a lesson can write while some of its ports are saturated, final g_p = C only says "≥ C writers". The count constraints turn from equalities into inequalities, and many writer sets and orders reproduce g. The secret survives as order dependence, but the formula becomes loose. With t ≤ C every writer adds exactly one unit to each port, g counts writers exactly, and the inverse is an exact-cover/forest-type problem.

## A: BSF with depression off (q− = 0)

| series | P=16 | P=32 | P=48 | P=64 | P=80 | P=96 | P=112 | P=128 | P=160 | exp fit (R²) | power fit (R²) | distinct finals /100 (largest size) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| BSF q−=0 | 102 | 908 | 1,734 | 5,962 | 7,914 | 11,966 | 31,036 | 63,832 | 58,669 | ×1.98/+16, 0.894 | P^2.85, 0.982 | 100 |

| P | 16 | 32 | 48 | 64 | 80 | 96 | 112 | 128 | 160 |
|---|---|---|---|---|---|---|---|---|---|
| mean fraction of random orders reproducing Jf | 0.25 | 0.06 | 0.01 | 0.02 | 0 | 0 | 0 | 0 | 0 |
| mean distinct Jf / 100 random orders (q− = 0) | 9 | 44 | 77 | 85 | 94 | 98 | 99 | 99 | 100 |
| same, with depression on (original law) | 100 | 100 | 100 | 100 | 100 | 100 | 100 | 100 | 100 |

Raw P = 128 / 160 conflicts: 9k–132k / 18k–440k. All 54 instances were solved and verified. No recovered order equalled the planted one, so many orders reproduce Jf.

**Reading.**
- **Still order-dependent.** It is weaker at small P (only about 23% of σ=1 patterns write; σ=0 patterns are inert). By P ≥ 96 essentially every random order gives a different Jf.
- **Cheaper than with depression, not harder.** At P = 64: 6.0k vs 222k (M1 Exp 3). At P = 80: 7.9k vs ≥ 500k. Without depression P = 160 costs about what P = 48–64 cost with it. Caveat: the encoding is the same, but the pattern indexing (sorted) and the solver budget differ from Exp 3.
- **Power law preferred**: P^2.85 (R² 0.982) vs ×2.0 per +16 (R² 0.894). Local exponents are noisy (0.9–8.6), with no clean rising trend.
- Why: the BSF gate is "h ≤ 5 of 10 binary synapses" (C = 1, t = 6 on 10 ports). That is deep in the clipping regime t > C, where most potentiations hit synapses that are already 1. This matches the C ladder (t ≥ C+2 → polynomial / cheap).

## Verdict

1. **Is the silence guard necessary? Yes, in the strongest sense.** The unguarded monotone cell (B, C ∈ {2,3}, and C = 1) has an order-independent final state, g_p = min(C, count_p). No history secret exists, and recovery costs 0 conflicts at every n up to 960.
2. **Is the guard sufficient? No.** A guard (with full order dependence) that lets writes clip at saturation (t > C) gives cheap, polynomial-looking recovery: (2,1) flat, (3,2) ~n^2.0–2.5, (4,2) ~n^1–2, (5,2) trivial. BSF with q− = 0 is also guarded and monotone, and it is polynomial-preferred (P^2.85) and *cheaper* than BSF with depression.
3. **The ingredient that matters is a guard tight enough that every write is an unclipped whole dose (t ≤ C)**: silence strikes before any port saturates. Only (1,1) and (2,2) show the exponential-looking signature (×3–9 per +30 ports, power exponents 4–7, censored by n = 180). Combined with M1 Exp 2: hardness needs monotone + guard + no clipping. Depression, or clipping at a cap, each loosen the counting constraints and collapse cost.
4. **Revised reading of the BSF control.** BSF's polynomial cost is not explained by depression alone. With depression off it remains polynomial, because its margin gate lives in the clipping regime. The earlier hypothesis "BSF is easy because of depression, not missing guards" is not supported: it is easy because its guard is loose (t > C).

Caveats: sizes are small (n ≤ 180 for the hard series), and exponential vs high-degree polynomial is not separable by R² there; power R² is ≥ exp R² for (2,2) c=3,4. The claim is the *contrast*: equal order dependence, 3–5 decades of cost difference at n = 150–180, decided by t ≤ C. Encodings differ between A (time-indexed) and B/C (event/precedence), so A vs C costs are not directly comparable. The cadical195 wall-clock interrupt did not work in A (budget-only), with no effect on the results.

## Files (all in this directory)

| File | Contents |
|---|---|
| `capped.py` | B/C law, generator (published sorted), order probe, writer/precedence encoding with CEGAR, verification |
| `exp_bc.py` | B/C runner (seed formula in docstring) |
| `bsfA.py`, `satenc_nodep.py` | A law (q− = 0 subclass of `bsf.Instance`), sorted re-indexing, probe, encoding (satenc with dn := false) |
| `t1.py` | sanity sweep used to validate the encoder (all (t,C), n = 30/60) |
| `summ.py`, `mdtab.py` | summaries, fits, tables |
| `expA.jsonl`, `expB.jsonl`, `expC.jsonl` | raw results (one JSON per instance: conflicts, verified, probe fields) |
| `*.log` | runner logs |

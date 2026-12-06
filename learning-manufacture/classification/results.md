# M1 classification tests: results

Exploration, not preregistered. All found histories were re-simulated from zero and reproduced the public final state exactly (verified = True in every solved run, all three experiments). Run on a shared 4-core box (load 12–16 from other jobs), with 1–3 worker processes.

## Protocol

| Item | Exp 1 (t=2) and t=1 baseline | Exp 2 (guards + depression) | Exp 3 (BSF) |
|---|---|---|---|
| Generator | `guarded.py:instance`: k = round(c·n) distinct uniform random 3-subsets of [n], one pass in uniform random order through the single guarded cell. The curriculum is **published sorted** (see the leak note below). | `depress.py:instance`: k1 = 4n target lessons and k0 = n non-target lessons, distinct uniform 3-subsets. σ is assigned by random shuffle. Mask R[lesson, port] ~ Bernoulli(q) iid for non-targets. One pass in uniform random order. | `bsf-comparison/bsf.py`, unchanged: N inputs, P = λN/M patterns of M = 10 active inputs, θ = 5, δ = 1, q = 1, 1 epoch, λ = 4. |
| Law | Fires iff Σ_T g ≥ t (closure.py with θ = t − ½). A silent cell gives +1 to each pulsed port below cap C. t=1: C=1. t=2: C=2 (the cap never clips: a write happens only when Σ ≤ 1). | t=1, C=1. A target writes 0→1 on all ports iff all are 0. A non-target that fires (error) sets its dosed ports with R = 1 to 0. | BSF discrete stop-learning with depression. |
| Inverse | Given the curriculum and final g, find any order or selection reproducing g. | Given curriculum, σ, R and final g, find any order reproducing g. | Given J0 and Jf, find a permutation reproducing Jf. |
| Encoding | t=1: exact cover of W (pairwise exactly-one). t=2: per port Σ x_T = g_p (seqcounter). Pairs sharing ≥ 2 ports are forbidden. Overlap cycles are cut lazily in the same incremental solver (CEGAR; conflicts summed). Forest ⇔ order exists. | `depress2.py`: event formulation (active writers and clearers, precedence literals on pairs that share a port with a clearer, eager triangle transitivity, lazy cycle cuts). At q=0 it reduces exactly to the t=1 exact-cover formula plus redundant maximality clauses. | `bsf-comparison/satenc.py`, unchanged (time-indexed). |
| Solver | pysat 1.9.dev25, `Cadical153` (CaDiCaL 1.5.3), default options | same | `cadical195` (CaDiCaL 1.9.5), as in the original exp3 |
| Budget / timeout | 2,000,000 conflicts; 400 s wall (solver interrupt) | 2,000,000 conflicts; 300 s wall | Original rows: 500k. New rows: 500k (P=80 k=0–2), then 2M with a 2,700 s wall (P=72 k=0–2, P=80 k=0) |
| Seeds | `random.Random(1000003·t + 10007·int(100c) + 101·n + rep)`, rep = 0..5 | `random.Random(900001·rep + 7919·n + int(100c))`. The same curriculum, σ and order are used for every q. | exp3.py formula `1e6 + 1000N + 20·int(10λ) + k`, planted order rng seed + 3 |
| Reps | 6 per cell | 6 per cell (4 at n = 720, 960) | 7–8 (original), 3 (new) |
| Verification | t=1: cover S, then the rest, simulated. t=2: BFS order of the overlap forest, then the rest, simulated; checks g and that the written set equals S. | Topological order of active lessons. Each inactive target is placed right after an overlapping writer, inactive non-targets first. Simulated. | `inst.run(seq) == Jf` |
| Size stopping rule | A series stops after the first n where at least half the runs are unsolved. | same | time |

**Decoy load** (mean over all instances; incidences of non-written candidate lessons per port of W):

| | t=1 | t=2 |
|---|---|---|
| c=3 | 5.1 | 7.0 |
| c=4 | 7.2 | 9.7 |
| c=5 | 9.6 | 12.7 |

Mean |W|/n: about 0.80 at t=1 and about 0.94 at t=2. Candidate lessons per W-port: 2.0 / 2.7 / 3.5 at t=1, and 2.8 / 3.7 / 4.7 at t=2.

**Leak found and fixed.** In the first run the curriculum was indexed in *lived order*. CaDiCaL's default decisions then replay the true greedy order, giving 0 conflicts at every size up to n = 180. Those data are kept in `exp1_leaky_order.jsonl` and were not used. Any SAT cost measurement must publish lessons in an order independent of the lived order.

## Exp 1: natural guarded learner, t = 2, C = 2, with the t = 1 baseline

Table entries are median CaDiCaL conflicts. "≥" marks a censored median (at least half unsolved). Fits use n ≥ 60 and uncensored medians only.

| series | n=30 | n=45 | n=60 | n=90 | n=120 | n=150 | n=180 | n=210 | exp fit (×/+30, R²) | power fit (exp., R²) |
|---|---|---|---|---|---|---|---|---|---|---|
| t=1, c=3 | 1 | 2 | 18 | 153 | 695 | 4,936 | 3,480 | 747 | ×2.4, 0.591 | n^3.9, 0.734 |
| t=1, c=4 | 11 | 20 | 94 | 968 | 11,737 | 60,910 | 444,670 | ≥2,000,000 (4/6 uns) | ×8.2, 0.995 | n^7.7, 0.988 |
| t=1, c=5 | 5 | 50 | 125 | 428 | 2,677 | 42,024 | 224,304 | 592,386 | ×6.2, 0.983 | n^7.2, 0.952 |
| **t=2, c=3** | 33 | 78 | 830 | 2,862 | 43,566 | 402,616 | ≥2,000,000 (4/6 uns) | — | ×8.4, **0.981** | n^6.8, 0.934 |
| **t=2, c=4** | 9 | 274 | 388 | 1,618 | 8,188 | 97,852 | 240,294 | 754,762 (2/6 uns) | ×4.9, **0.983** | n^6.3, 0.969 |
| **t=2, c=5** | 36 | 86 | 87 | 1,736 | 25,524 | 48,622 | 379,282 | 534,462 | ×5.6, 0.935 | n^7.1, **0.986** |

Local log-log exponents (d log cost / d log n between successive sizes):

| series | local exponents |
|---|---|
| t=1, c=4 | 5.7 → 8.7 → 7.4 → 10.9 (rising) |
| t=2, c=3 | 3.1 → 9.5 → 10.0 (rising) |
| t=2, c=4 | 3.5, 5.6, 11.1, 4.9, 7.4 |
| t=2, c=5 | 7.4, 9.3, 2.9, 11.3, 2.2 (noisy, no trend) |

The lazy forest cuts were needed in at most 5 CEGAR rounds per instance; nearly all of the cost is in the counting core.

**Reading.**
- t=2 is at least as costly as t=1 at equal n and c. At c=3 it is much costlier: t=1 c=3 sits near the identifiability edge and stays cheap, while t=2 c=3 is the hardest series.
- t=2 grows about ×5–8 per +30 ports, the same rate as the t=1 series already called "exponential".
- There is no low-degree polynomial: any power-law fit needs exponent 6–7.
- The exponential fit is better for c = 3 and 4. The power fit is better for c = 5.
- Over n = 60–210 (factor 3.5, cost spanning 3–4 decades) the two forms cannot be cleanly separated by R² alone. "Exponential" here means a rising local exponent and a constant ratio per +30, not a proof.
- **Kill criterion "t=2 polynomial": not triggered.**

## Exp 2: guards + weak depression (t=1, k1 = 4n targets, k0 = n non-targets)

| series | n=30 | n=45 | n=60 | n=90 | n=120 | n=150 | n=180 | n=240 | n=300 | n=360 | n=480 | n=720 | n=960 | exp fit (×/+30, R²) | power fit (exp., R²) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| q=0 (control, same instances) | 18 | 34 | 138 | 716 | 8,724 | 42,433 | 785,782 | ≥2,000,000 (5/6 uns) | — | — | — | — | — | ×8.5, **0.990** | n^7.6, 0.946 |
| q=0.05 (extra) | — | — | 145 | 254 | 803 | 3,684 | 2,704 | 12,448 | 39,085 | 130,728 | — | — | — | ×2.0, 0.970 | n^3.8, 0.961 |
| **q=0.2** | 74 | 76 | 114 | 137 | 164 | 560 | 916 | 1,434 | 1,533 | 1,978 | 2,312 | 7,456 | 7,706 | ×1.15, 0.783 | **n^1.7, 0.950** |

**Reading.**
- At q = 0.2 recovery collapses. Going from n = 180 to 960 costs about 10³–10⁴ conflicts, against 7.9·10⁵ at n = 180 and > 2M at n = 240 for the same instances without depression.
- The power law (n^1.7) clearly beats the exponential.
- At q = 0.05 it is intermediate: it still grows about ×2 per +30 up to n = 360, and the two fits are indistinguishable.
- Mechanism: clears make re-writes possible. The final state then admits many more histories (writers need not be disjoint), and the formula becomes loose.
- **Kill criterion "guards + depression still exponential": not triggered.** Depression destroys hardness.
- Caveat on interpretation: this says non-monotone writes (depression) are sufficient to kill hardness *even with the guards in place*. It does not show that the guards are necessary. That would need an *unguarded monotone* control, e.g. writes regardless of firing, or BSF with q− = 0, which was not run.
- So the BSF's polynomial cost may be explained by its depression rather than by its missing guards.

## Exp 3: BSF control scaled (λ = 4, M = 10)

| P | N | inst. | median conflicts | unsolved | sorted values (censored at budget) | verified |
|---|---|---|---|---|---|---|
| 16 | 40 | 8 | 2,831 | 0 | 549 … 7,225 | yes |
| 32 | 80 | 8 | 33,268 | 0 | 2,403 … 44,324 | yes |
| 48 | 120 | 8 | 137,791 | 0 | 42,091 … 184,840 | yes |
| 64 | 160 | 7 | 221,807 | 2 (at 500k) | 156,800 … 237,422, 500k, 500k | yes |
| 72 | 180 | 3 | 213,483 | 0 (2M budget) | 143,682, 213,483, 545,098 | yes |
| 80 | 200 | 3 | ≥500,000 | 2 (at 500k) | 551,646 (solved with 2M), 500k, 500k | yes |

Rows P ≤ 64 come from the original `exp3_main.log`; P = 72 and 80 are new.

| Fit range | power | exponential |
|---|---|---|
| P = 16–64 | P^3.24, R² = 0.989 | ×4.3 per +16, R² = 0.914 |
| P = 16–80 | P^3.04, R² = 0.978 | ×3.2 per +16, R² = 0.896 |
| P = 32–80 | P^2.61, R² = 0.936 | ×2.2 per +16, R² = 0.911 |

**Reading.**
- The power law still fits better up to P = 80.
- The one P = 80 instance solved to completion (552k) matches the P^3.2 extrapolation from P = 64 (about 460k).
- The hard tail is growing: 2/3 of instances are over 500k at P = 80.
- P = 96 and 128 were not reached. Under the box's load, each P ≥ 80 instance took 6–8 min per 500k conflicts, and censored runs at P = 80 already only give lower bounds.
- The control stays polynomial-looking but is unresolved beyond P = 80.

## Verdict

| Kill criterion | Status |
|---|---|
| t=2 polynomial | Not triggered. t=2, C=2 grows like t=1, about ×5–8 per +30 ports, and is costlier than t=1 at equal n. Exponential vs high-degree polynomial is not separable at n ≤ 210. |
| Guards + depression exponential | Not triggered. q = 0.2 collapses to about n^1.7. |
| BSF | Remains polynomial-preferred to P = 80, P^≈3.0. The tail is fattening; inconclusive at larger P. |

The classification conjecture survives M1. However:
- Exp 2 shows monotonicity (no depression) is necessary, alongside whatever the guards contribute.
- The guard-necessity half ("unguarded laws stay polynomial") is still untested by a monotone unguarded control.

Suggested next control: the BSF rule with depression off (q− = 0), or the kernel cell with "write regardless of firing". Both would separate "guards" from "monotone".

## Files

All in `learning-manufacture/classification/`:

| File | Contents |
|---|---|
| `guarded.py` | Law, generator, t=1 and t=2 encodings, verification |
| `exp1.py` | Exp 1 runner |
| `depress.py` | Exp 2 law and generator (also a first time/chain encoding, abandoned as too weak: 1M conflicts at n=20) |
| `depress2.py` | Exp 2 event encoding |
| `exp2.py` | Exp 2 runner |
| `exp3_bsf.py` | Exp 3 runner |
| `fit.py`, `mdtables.py`, `bsf_table.py` | Fits and tables |
| `exp1.jsonl`, `exp2.jsonl`, `exp3_bsf.jsonl` | Raw results |
| `exp1_leaky_order.jsonl` | Leaky first run, discarded |

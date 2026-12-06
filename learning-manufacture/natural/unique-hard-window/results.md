# Is there a density window c ∈ [3.2, 3.65] where the natural greedy key is both unique and hard?

Folder: `learning-manufacture/natural/unique-hard-window/`. Repositories were read only. Generator, BP/SP and
DLX code are copies of `natural/lsa-stress/{common,sp}.py`, `natural/moments/{fin,fm}.py` and
`natural/plurality/dlx.c`. The only change is that one import in `fin.py` is commented out.

## Verdict

**Yes, a window exists at the sizes tested: c ≈ 3.2–3.35, best c = 3.35.** Its upper edge is set by finite-size
uniqueness, not by attacks. Its hardness is "exponential with a tiny constant" (≈ 0.06–0.11 bits per port for CDCL),
not cryptographic strength. The kill clause is **not triggered** for c = 3.2 and c = 3.35. It **is triggered on
uniqueness** for c = 3.5 (at n ≤ 480), 3.6 and 3.65.

| c | (i) unique w.h.p. at tested n? | (ii) every attack's success → 0? | status |
|---|---|---|---|
| 3.0 (ref) | yes (second covers: 1/12 at n = 90, then 0; E[Z_i] < 0.1 for all keys at n ≥ 120) | **slowly**: random-init BP lands on P for 12/36, 7/36, 5/36, 5/108, 0/108, 0/36 keys at n = 120 … 3000. Decimation: 8/12, 5/12, 8/36, 1/24, 0/12. CDCL cheapest (0.059 bits per port) | exposed up to n ≈ 1000, then apparently closes |
| **3.2** | yes from n ≈ 150: second covers 3/12 at n = 120, 0/12 at n = 150 and 180, 1/12 at n = 210; 11/12 certified unique at n = 240; E[Z_i] < 0.1 for every key at n ≥ 240 | yes from n = 480: random-init BP 4/36 → 2/36 → 0/36 → 0/108 → 0/108 → 0/36 (n = 120 … 3000); decimation 0/36, 0/36, 0/12 at n = 480 / 960 / 1500 | **window** |
| **3.35** | yes from n ≈ 480: second covers 4/12 (n = 120), 1/12 (n = 150), 3/12 (n = 180), 0/12 (n = 210); E[Z_i] > 0.1 for 4/12 keys at n = 240, for 0/12 at n ≥ 480; median E[Z_i] 6e-4 (n = 480), 1.3e-4 (n = 960) | yes from n = 240: random-init BP 3/36 at n = 120, then 0/36 at every n from 240 to 3000; decimation 0/12 at n ≥ 480 | **window, best c** |
| 3.5 | **no at n ≤ 480**: second covers 6/12, 5/12, 4/12 at n = 120 / 150 / 180; 4/12 keys still have E[Z_i] > 1 at n = 480 (calibration: 80 % of such keys are plural); expected to become unique only at n ≳ 1000 | yes (0 at n ≥ 240, every attack); CDCL 0.107 bits per port | pre-asymptotic; fails (i) at feasible n |
| 3.6 | **no**: 6–7/12 plural at n = 120–180; 9/12 keys have E[Z_i] > 1 at n = 480 | yes (0 at n ≥ 240) | fails (i) |
| 3.65 | **no**: at the threshold (φ*_ann = +0.0005), E[Z] ≈ 6–9 at every n up to 1500 | yes | fails (i) |
| 4.0 (ref) | no: plural on 12/12 keys | yes | plural |

**Best c = 3.35.** It is the largest density that is already unique w.h.p. at n ≈ 480. It has the highest CDCL cost among
the unique densities: median conflicts 177k at n = 240, against 30k at c = 3.2 and 1.6k at c = 3.0. Its BP signal is the
weakest of the three (best AUC 0.78 against 0.81 and 0.84), and no attack succeeded at n ≥ 240.
c = 3.5 would be stronger on hardness (0.107 bits per port), but only from n ≳ 1000, where its uniqueness is a
prediction, not a measurement.

### New finding: the c = 3 exposure is a finite-size effect, and its scale shrinks quickly with c

With the same protocol, BP's chance of landing exactly on P falls with n at every density:
- c = 3.0: from 33 % (n = 120) to 0/108 (n = 1500) and 0/36 (n = 3000);
- c = 3.2: to 0 by n = 480;
- c = 3.35: to 0 by n = 240.

The repo's "c = 3: 8–17 % up to n = 1500" used a different seed family and did not test n = 1500 with 108 keys. With
our seeds the rate at n = 960 is 5/108 ≈ 5 %, and it is 0/108 at n = 1500. So the lower edge of the window is not a
sharp phase boundary. It is the size n*(c) beyond which BP stops landing on P: about 1000–1500 at c = 3.0, about 300–480
at c = 3.2, and at most 240 at c = 3.35.

### Caveats (these limit what "hard" means here)

1. **CDCL growth law.**
   - Over n = 90–240, the exponential and power-law fits have similar R²: 0.95 vs 0.92 at c = 3.2, and 0.965 vs 0.978
     at c = 3.35.
   - The extra points at larger n favour the exponential:
     - c = 3.2: the median goes from 30k (n = 240) to at least 0.98M (n = 300, 1M budget, 6/12 solved). That is ×32 for
       46 extra W-ports, about 0.11 bits per port locally, while n^5.25 would predict only ×3.2.
     - c = 3.0: 1.6k at n = 240 and 373k at n = 360. With this point the exponential is preferred (R² 0.96 against
       0.87).
   - Even so, the constant is small: about 0.06–0.11 bits per port of W. Then 80 bits needs |W| ≈ 700–1300 ports,
     i.e. n ≈ 1000–1700. This is the same weak-constant regime as B1.
2. **Zero-success upper bounds.** "0 successes" only bounds the per-key success rate from above (95 %):
   - 2.7 % for 0/108 (c = 3.2, n = 960 and 1500, random-init BP);
   - 8 % for 0/36;
   - 22 % for 0/12.
3. **SP restarts.** SP got 8 restarts at n ≤ 480, 3 at n = 960 and 1 at n = 1500. BP decimation always got 8 restarts,
   and random-init BP 30 inits. This follows the repo finding that SP collapses to BP here (AUC_SP = AUC_BP, W0 = 0).
4. **Uniqueness above n ≈ 240 is inferred, not certified.**
   - Exact certification fails there for every c. The methods tried were DLX within 10–15 s and a blocked CaDiCaL run
     returning UNSAT within 400k conflicts.
   - The inference rests on two things:
     - the per-key planted first moment E[Z_i], which is well calibrated on these keys (§1);
     - the fact that no solver run and no decimation or BP run ever produced a second cover at n ≥ 240. Hundreds of
       verified covers were found there, and all were P.
5. **The planted E[Z] is not a strict upper bound for natural keys.** At n = 120, keys with E[Z_i] between 0.1 and 1
   were plural 7 times out of 17 (Markov alone would allow about 40 %), so E[Z_i] is a good ranking but only an
   approximate bound.

## Protocol

* **Generator** (identical to `natural/lsa-stress/common.py`):
  - k = round(c·n) uniform 3-subsets of n ports, sampled with `random.Random(seed)`, duplicates merged.
  - A random lived order (shuffle of a copy), then greedy maximal packing P and W = ∪P.
  - Public data: the curriculum triples inside W, plus W.
  - Seed for instance i of cell (n, c): `1000003·n + 7919·round(100c) + i`. Stage A/B/C use i = 0–11; the bulk stage D and
    random-init BP use i = 12–107 (or 0–35 / 0–107).
* **Uniqueness.**
  - `dlx` (Knuth Algorithm X, from `plurality/dlx.c`, gcc 13.3 -O2), capped at 2 covers, with 15 s (stage A, n ≤ 240) or
    10 s (stage A n = 480, stage B) per key.
  - If DLX did not finish, CaDiCaL ran with the blocking clause ¬∧P (a second-cover search), budget 400k conflicts.
  - Any cover ≠ P found by any method also counts as a second cover.
  - First moment: the exact planted formula E[Z_i] = Σ_r C(m,r)·D_r·(M)_r/(T′)_r (`fin.E_ann_terms`), evaluated with each
    key's own N = |W| and M = number of decoys inside W. The degree-conditioned version is `fin.E_cfg_terms`.
* **UP core:** the fraction of W's ports left uncovered after unit propagation on the exactly-one constraints (Solver.up).
  It is 0.97–1.00 everywhere, so UP does nothing.
* **BP / SP** (`sp.py` from lsa-stress, unchanged):
  - BP marginal AUC for "triple ∈ P", from all-ones initial messages.
  - BP decimation: fix the argmax, then unit-propagate. One deterministic run plus 7 noisy restarts (softmax over the
    top 5, T = 0.05). Time limit 60 s at n ≤ 480 and 150 s above.
  - SP decimation: nostar initialisation, W+ bias, warm start, stopping at the first success.
  - Random-init BP: 30 random initial message sets per key, log-normal(0, 3), as in `lsa-stress/bpinit.py`. A hit
    means the top |W|/3 marginals form an exact cover of W.
* **CDCL:** CaDiCaL 1.5.3 via python-sat 1.9.dev25 (Python 3.13).
  - Encoding: an exactly-one encoding per port (one at-least-one clause plus pairwise at-most-one clauses).
  - **The curriculum is published SORTED:** variables are numbered by lexicographic order of the triples, never by
    lived order.
  - Budgets: 400k conflicts for n ≤ 240 and 1M conflicts for n = 300 / 360. Censored runs count as +∞ in medians.
  - BP-phase variant: the top |W|/3 BP marginals get positive phase.
  - Growth fits: least squares of log2(median) against N = |W| (exponential, slope = bits per port of W) and against
    log2 n (power law), using uncensored medians only.
* **Verification:** every cover returned by DLX, decimation, random-init BP or CaDiCaL was checked as an exact cover of W
  by curriculum triples inside W (`common.check`, assert) and compared with P. There were no assertion failures. All
  recovered covers at n ≥ 240 equal P. The covers ≠ P found at n ≤ 210 are listed as second covers.
* **Compute:** about 1 h 50 min wall time on at most 3 cores.

### Files

| Stage | Script | Output | Contents |
|---|---|---|---|
| A | `cell.py` | `A_small.jsonl`, `A_480.jsonl`, `A_960.jsonl`, `A_1500.jsonl`, `A_1500ref.jsonl` | stats, E[Z], UP, AUC, DLX, decimation |
| D | `cell.py` | `D_bulk.jsonl` | extra keys, BP decimation only |
| B | `sat.py` | `B_sat.jsonl` | CaDiCaL from scratch plus uniqueness |
| C | `hybrid.py` | `C_hyb.jsonl`, `C2_sat.jsonl` | plain and BP-phase CaDiCaL |
| E | `bpinit2.py` | `E_bpinit.jsonl` | random-init BP |

The tables were produced by `analyze.py` and `moment_table.py`.

## 1. Uniqueness: first-moment prediction and its calibration

Asymptotic and finite-n planted E[Z] using δ_nat(c) measured at n = 6000 (6 keys per c; moment_table.py). φ* is the far-exponent per port of W:

| c | #W/n | delta_nat | phi*_ann | phi*_deg | E[Z] n=120 | 240 | 480 | 960 | 1500 | 3000 |
|---|---|---|---|---|---|---|---|---|---|---|
| 3.0 | 0.7742 | 1.715 | -0.0636 | -0.0677 | 0.0264 | 0.00196 | 0.000423 | 0.0001 | 4.05e-05 | 9.96e-06 |
| 3.2 | 0.7729 | 1.836 | -0.0469 | -0.0510 | 0.0901 | 0.00311 | 0.000489 | 0.000116 | 4.67e-05 | 1.15e-05 |
| 3.35 | 0.7818 | 1.966 | -0.0293 | -0.0332 | 0.39 | 0.0254 | 0.000644 | 0.000131 | 5.23e-05 | 1.29e-05 |
| 3.5 | 0.7874 | 2.098 | -0.0119 | -0.0157 | 1.78 | 0.599 | 0.0587 | 0.00078 | 6.29e-05 | 1.45e-05 |
| 3.6 | 0.7873 | 2.148 | -0.0055 | -0.0091 | 3.33 | 1.88 | 0.663 | 0.0828 | 0.00789 | 2.77e-05 |
| 3.65 | 0.7893 | 2.195 | +0.0005 | -0.0031 | 5.78 | 5.85 | 6.44 | 7.32 | 8.74 | 15.6 |
| 3.7 | 0.7908 | 2.225 | +0.0042 | +0.0007 | 8.38 | 12.4 | 26.9 | 130 | 794 | 1.12e+05 |
| 4.0 | 0.8027 | 2.485 | +0.0354 | +0.0324 | 165 | 4.62e+03 | 4.12e+06 | 3.91e+12 | 1.66e+19 | 5.69e+37 |

Calibration on the 84 keys with n = 120 (all c), using DLX ground truth: the AUC of ln E[Z_i] for 'has a second cover' is 0.946. Plural fraction by bin of E[Z_i]: < 0.1 → 0/27; 0.1–1 → 7/17; 1–10 → 12/20; > 10 → 20/20.

Per-cell table (stage A). Uniqueness columns: DLX cap 2 → second cover / certified unique / undecided. Sum and median of the per-key planted E[Z_i]:


| c | n | inst | mean #W | delta | UP core | DLX: 2nd cover / unique certified / undecided | sum_i E[Z_i] (planted, cfg) | median E[Z_i] | BP AUC | top-#P recall | BP-dec: inst solved (runs ok/total) | SP-dec: inst solved (runs ok/total) | any dec solved | found cover != P |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 3.0 | 120 | 12 | 92 | 1.702 | 0.984 | 0 / 12 / 0 | 0.456, 0.259 | 0.0375 | 0.872 | 0.625 | 5 (40/96) | 8 (8/56) | 8/12 | 0 |
| 3.0 | 240 | 12 | 182 | 1.622 | 0.965 | 0 / 12 / 0 | 0.0224, 0.0223 | 0.00175 | 0.888 | 0.702 | 5 (35/96) | 5 (5/61) | 5/12 | 0 |
| 3.0 | 480 | 12 | 372 | 1.715 | 0.984 | 0 / 1 / 11 | 0.00508, 0.00482 | 0.000422 | 0.836 | 0.539 | 2 (9/96) | 2 (2/83) | 3/12 | 0 |
| 3.0 | 1500 | 12 | 1149 | 1.702 | 0.983 | 0 / 0 / 12 | 0.000489, 0.000487 | 4.07e-05 | 0.829 | 0.522 | 0 (0/96) | 0 (0/12) | 0/12 | 0 |
| 3.2 | 120 | 12 | 92 | 1.842 | 0.975 | 3 / 9 / 0 | 12.7, 9.05 | 0.0728 | 0.828 | 0.510 | 1 (8/96) | 3 (3/87) | 3/12 | 0 |
| 3.2 | 240 | 12 | 186 | 1.820 | 0.983 | 0 / 11 / 1 | 0.0919, 0.0739 | 0.0029 | 0.821 | 0.500 | 0 (0/96) | 1 (1/95) | 1/12 | 0 |
| 3.2 | 480 | 12 | 370 | 1.809 | 0.989 | 0 / 0 / 12 | 0.00899, 0.00594 | 0.000477 | 0.807 | 0.476 | 0 (0/96) | 0 (0/96) | 0/12 | 0 |
| 3.2 | 960 | 12 | 743 | 1.836 | 0.989 | 0 / 0 / 12 | 0.00139, 0.00136 | 0.000118 | 0.801 | 0.466 | 0 (0/96) | 0 (0/36) | 0/12 | 0 |
| 3.2 | 1500 | 12 | 1167 | 1.858 | 0.989 | 0 / 0 / 12 | 0.000566, 0.000562 | 4.75e-05 | 0.809 | 0.477 | 0 (0/96) | 0 (0/12) | 0/12 | 0 |
| 3.35 | 120 | 12 | 94 | 1.946 | 0.987 | 4 / 8 / 0 | 20.6, 5.93 | 0.233 | 0.819 | 0.510 | 1 (8/96) | 3 (3/79) | 3/12 | 0 |
| 3.35 | 240 | 12 | 188 | 1.975 | 0.992 | 0 / 8 / 4 | 2.96, 0.497 | 0.0194 | 0.795 | 0.428 | 1 (6/96) | 1 (1/89) | 1/12 | 0 |
| 3.35 | 480 | 12 | 377 | 1.980 | 0.991 | 0 / 0 / 12 | 0.0894, 0.0947 | 0.000607 | 0.792 | 0.437 | 0 (0/96) | 0 (0/96) | 0/12 | 0 |
| 3.35 | 960 | 12 | 748 | 1.956 | 0.992 | 0 / 0 / 12 | 0.0017, 0.00157 | 0.00013 | 0.782 | 0.437 | 0 (0/96) | 0 (0/36) | 0/12 | 0 |
| 3.35 | 1500 | 12 | 1174 | 1.988 | 0.993 | 0 / 0 / 12 | 0.000642, 0.000651 | 5.45e-05 | 0.785 | 0.438 | 0 (0/96) | 0 (0/12) | 0/12 | 0 |
| 3.5 | 120 | 12 | 94 | 1.999 | 1.000 | 6 / 6 / 0 | 31.7, 14.6 | 0.892 | 0.762 | 0.414 | 1 (6/96) | 3 (3/83) | 3/12 | 0 |
| 3.5 | 240 | 12 | 190 | 2.068 | 0.992 | 0 / 4 / 8 | 92.5, 39 | 0.183 | 0.762 | 0.409 | 0 (0/96) | 0 (0/96) | 0/12 | 0 |
| 3.5 | 480 | 12 | 380 | 2.104 | 0.992 | 0 / 0 / 12 | 2.14e+03, 299 | 0.0121 | 0.762 | 0.406 | 0 (0/96) | 0 (0/96) | 0/12 | 0 |
| 3.6 | 120 | 12 | 93 | 2.074 | 0.997 | 6 / 6 / 0 | 39.5, 26.8 | 1.79 | 0.769 | 0.424 | 0 (0/96) | 1 (1/92) | 1/12 | 0 |
| 3.6 | 240 | 12 | 190 | 2.182 | 0.993 | 0 / 2 / 10 | 527, 267 | 9.24 | 0.762 | 0.381 | 0 (0/96) | 0 (0/96) | 0/12 | 0 |
| 3.6 | 480 | 12 | 383 | 2.203 | 0.996 | 0 / 0 / 12 | 9.71e+03, 5.09e+03 | 2.8 | 0.747 | 0.378 | 0 (0/96) | 0 (0/96) | 0/12 | 0 |
| 3.65 | 120 | 12 | 94 | 2.206 | 1.000 | 8 / 4 / 0 | 449, 212 | 8.01 | 0.745 | 0.349 | 1 (8/96) | 1 (1/89) | 1/12 | 1 |
| 3.65 | 240 | 12 | 193 | 2.278 | 0.992 | 0 / 2 / 10 | 1.08e+05, 9.75e+03 | 38.4 | 0.755 | 0.378 | 0 (0/96) | 0 (0/96) | 0/12 | 0 |
| 3.65 | 480 | 12 | 379 | 2.177 | 0.997 | 0 / 0 / 12 | 3.05e+03, 753 | 4.58 | 0.756 | 0.380 | 0 (0/96) | 0 (0/96) | 0/12 | 0 |
| 4.0 | 120 | 12 | 96 | 2.501 | 1.000 | 12 / 0 / 0 | 8.83e+03, 6.94e+03 | 200 | 0.713 | 0.286 | 1 (1/96) | 1 (1/92) | 1/12 | 1 |
| 4.0 | 240 | 12 | 190 | 2.425 | 1.000 | 1 / 0 / 11 | 8.25e+04, 1.4e+04 | 1.54e+03 | 0.732 | 0.331 | 0 (0/96) | 0 (0/96) | 0/12 | 0 |

## 2. Uniqueness by SAT + CDCL cost (stage B; same seeds as A for n = 120)


| c | n | inst | mean N | solved | median conflicts | found = P | 2nd cover exists | unique certified | undecided | blocked-search: SAT/UNSAT/unknown |
|---|---|---|---|---|---|---|---|---|---|---|
| 3.0 | 90 | 12 | 68 | 12/12 | 40 | 11 | 1 | 11 | 0 | 0/0/0 |
| 3.0 | 120 | 12 | 92 | 12/12 | 238 | 12 | 0 | 12 | 0 | 0/0/0 |
| 3.0 | 150 | 12 | 115 | 12/12 | 356 | 12 | 0 | 12 | 0 | 0/0/0 |
| 3.0 | 180 | 12 | 136 | 12/12 | 485 | 12 | 0 | 12 | 0 | 0/0/0 |
| 3.0 | 210 | 12 | 162 | 12/12 | 2194 | 12 | 0 | 12 | 0 | 0/0/0 |
| 3.2 | 90 | 12 | 70 | 12/12 | 278 | 11 | 2 | 10 | 0 | 0/0/0 |
| 3.2 | 120 | 12 | 92 | 12/12 | 244 | 10 | 3 | 9 | 0 | 0/0/0 |
| 3.2 | 150 | 12 | 118 | 12/12 | 1491 | 12 | 0 | 12 | 0 | 0/0/0 |
| 3.2 | 180 | 12 | 142 | 10/12 | 7502 | 10 | 0 | 12 | 0 | 0/0/0 |
| 3.2 | 210 | 12 | 164 | 10/12 | 10663 | 9 | 1 | 9 | 2 | 0/0/2 |
| 3.35 | 90 | 12 | 72 | 12/12 | 526 | 7 | 7 | 5 | 0 | 0/0/0 |
| 3.35 | 120 | 12 | 94 | 12/12 | 1598 | 9 | 4 | 8 | 0 | 0/0/0 |
| 3.35 | 150 | 12 | 117 | 12/12 | 9874 | 11 | 1 | 11 | 0 | 0/0/0 |
| 3.35 | 180 | 12 | 142 | 10/12 | 45990 | 9 | 3 | 8 | 1 | 0/0/1 |
| 3.35 | 210 | 12 | 163 | 10/12 | 52956 | 10 | 0 | 11 | 1 | 0/0/1 |
| 3.5 | 90 | 12 | 69 | 12/12 | 562 | 7 | 7 | 5 | 0 | 0/0/0 |
| 3.5 | 120 | 12 | 94 | 12/12 | 2209 | 9 | 6 | 6 | 0 | 0/0/0 |
| 3.5 | 150 | 12 | 118 | 12/12 | 13100 | 8 | 5 | 7 | 0 | 0/0/0 |
| 3.5 | 180 | 12 | 143 | 8/12 | 134640 | 6 | 4 | 8 | 0 | 0/0/0 |
| 3.5 | 210 | 12 | 166 | 5/12 | >400k | 5 | 0 | 7 | 5 | 0/0/5 |
| 3.6 | 90 | 12 | 72 | 12/12 | 713 | 5 | 9 | 3 | 0 | 0/0/0 |
| 3.6 | 120 | 12 | 93 | 12/12 | 2732 | 8 | 6 | 6 | 0 | 0/0/0 |
| 3.6 | 150 | 12 | 118 | 12/12 | 37532 | 8 | 7 | 5 | 0 | 0/0/0 |
| 3.6 | 180 | 12 | 142 | 9/12 | 168207 | 7 | 6 | 6 | 0 | 0/0/0 |
| 3.6 | 210 | 12 | 166 | 4/12 | >400k | 4 | 1 | 4 | 7 | 0/0/7 |
| 3.65 | 90 | 12 | 70 | 12/12 | 646 | 5 | 9 | 3 | 0 | 0/0/0 |
| 3.65 | 120 | 12 | 94 | 12/12 | 6884 | 4 | 8 | 4 | 0 | 0/0/0 |
| 3.65 | 150 | 12 | 119 | 11/12 | 32887 | 6 | 7 | 5 | 0 | 0/0/0 |
| 3.65 | 180 | 12 | 140 | 6/12 | >400k | 4 | 7 | 5 | 0 | 0/0/0 |
| 3.65 | 210 | 1 | 165 | 0/1 | >400k | 0 | 1 | 0 | 0 | 1/0/0 |
| 4.0 | 90 | 12 | 73 | 12/12 | 1620 | 1 | 12 | 0 | 0 | 0/0/0 |
| 4.0 | 120 | 12 | 96 | 12/12 | 8794 | 1 | 12 | 0 | 0 | 0/0/0 |
| 4.0 | 150 | 12 | 121 | 11/12 | 38139 | 1 | 11 | 1 | 0 | 0/0/0 |
| 4.0 | 180 | 12 | 144 | 5/12 | >400k | 0 | 12 | 0 | 0 | 0/0/0 |

Extra plain-SAT cells (stage C / C2, same generator; budget 400k at n = 240 and 1M at n = 300 / 360):

* (extra plain SAT) c=3.2 n=240: solved 11/12, median 30318, all found = P: True
* (extra plain SAT) c=3.35 n=240: solved 8/12, median 177203, all found = P: True
* (extra plain SAT) c=3.0 n=240: solved 12/12, median 1586, all found = P: True
* (extra plain SAT) c=3.2 n=300: solved 6/12, median 500481956, all found = P: True
* (extra plain SAT) c=3.0 n=360: solved 8/12, median 372535, all found = P: True
* c = 3.2, n = 300: sorted conflicts [44k, 48k, 49k, 66k, 771k, 964k, then 6 censored at 1M]. The median is ≥ 0.98M (censored).
* c = 3.35, n = 300: 2 of 7 solved within 1M conflicts (run stopped at 7 keys for time). The median is > 1M.

## 3. CDCL growth fits


| c | points (n: median) | exp fit: bits per port of W | R2 exp | power fit exponent (in n) | R2 power | preferred |
|---|---|---|---|---|---|---|
| 3.0 | 90: 40, 120: 238, 150: 356, 180: 485, 210: 2194, 240: 1586, 360: 372535 | 0.0585 | 0.961 | 5.84 | 0.865 | exp |
| 3.2 | 90: 278, 120: 244, 150: 1491, 180: 7502, 210: 10663, 240: 30318 | 0.0643 | 0.951 | 5.25 | 0.917 | exp |
| 3.35 | 90: 526, 120: 1598, 150: 9874, 180: 45990, 210: 52956, 240: 177203 | 0.0727 | 0.965 | 6.07 | 0.978 | power |
| 3.5 | 90: 562, 120: 2209, 150: 13100, 180: 134640 | 0.1068 | 0.988 | 7.73 | 0.953 | exp |
| 3.6 | 90: 713, 120: 2732, 150: 37532, 180: 168207 | 0.1174 | 0.989 | 8.14 | 0.968 | exp |
| 3.65 | 90: 646, 120: 6884, 150: 32887 | 0.1158 | 0.988 | 7.72 | 0.998 | power |
| 4.0 | 90: 1620, 120: 8794, 150: 38139 | 0.0954 | 0.997 | 6.17 | 0.999 | power |

With the censored point c = 3.2, n = 300 (median ≥ 0.98M): the local growth from n = 240 to 300 is ×32 for 46 W-ports, ≥ 0.11 bits per port. A power law n^5.25 would predict ×3.2. The exponential is favoured, with a small constant.

## 4. Message passing: decimation (8 BP restarts + SP) and random-init BP (30 inits)


| c | n | inst | inst solved by BP-dec | runs ok/total | inst solved by BP- or SP-dec | 95% upper bound on per-instance success (if 0) | BP AUC | cover != P found |
|---|---|---|---|---|---|---|---|---|
| 3.0 | 120 | 12 | 5 | 40/96 | 8 |  | 0.872 | 0 |
| 3.0 | 240 | 12 | 5 | 35/96 | 5 |  | 0.888 | 0 |
| 3.0 | 480 | 36 | 7 | 48/288 | 8 |  | 0.852 | 0 |
| 3.0 | 960 | 24 | 1 | 8/192 | 1 |  | 0.845 | 0 |
| 3.0 | 1500 | 12 | 0 | 0/96 | 0 | 0.221 | 0.829 | 0 |
| 3.2 | 120 | 12 | 1 | 8/96 | 3 |  | 0.828 | 0 |
| 3.2 | 240 | 12 | 0 | 0/96 | 1 |  | 0.821 | 0 |
| 3.2 | 480 | 36 | 0 | 0/288 | 0 | 0.080 | 0.810 | 0 |
| 3.2 | 960 | 36 | 0 | 0/288 | 0 | 0.080 | 0.810 | 0 |
| 3.2 | 1500 | 12 | 0 | 0/96 | 0 | 0.221 | 0.809 | 0 |
| 3.35 | 120 | 12 | 1 | 8/96 | 3 |  | 0.819 | 0 |
| 3.35 | 240 | 12 | 1 | 6/96 | 1 |  | 0.795 | 0 |
| 3.35 | 480 | 12 | 0 | 0/96 | 0 | 0.221 | 0.792 | 0 |
| 3.35 | 960 | 12 | 0 | 0/96 | 0 | 0.221 | 0.782 | 0 |
| 3.35 | 1500 | 12 | 0 | 0/96 | 0 | 0.221 | 0.785 | 0 |
| 3.5 | 120 | 12 | 1 | 6/96 | 3 |  | 0.762 | 0 |
| 3.5 | 240 | 12 | 0 | 0/96 | 0 | 0.221 | 0.762 | 0 |
| 3.5 | 480 | 12 | 0 | 0/96 | 0 | 0.221 | 0.762 | 0 |
| 3.6 | 120 | 12 | 0 | 0/96 | 1 |  | 0.769 | 0 |
| 3.6 | 240 | 12 | 0 | 0/96 | 0 | 0.221 | 0.762 | 0 |
| 3.6 | 480 | 12 | 0 | 0/96 | 0 | 0.221 | 0.747 | 0 |
| 3.65 | 120 | 12 | 1 | 8/96 | 1 |  | 0.745 | 1 |
| 3.65 | 240 | 12 | 0 | 0/96 | 0 | 0.221 | 0.755 | 0 |
| 3.65 | 480 | 12 | 0 | 0/96 | 0 | 0.221 | 0.756 | 0 |
| 4.0 | 120 | 12 | 1 | 1/96 | 1 |  | 0.713 | 1 |
| 4.0 | 240 | 12 | 0 | 0/96 | 0 | 0.221 | 0.732 | 0 |

Random-init BP (as lsa-stress/bpinit.py, BP part only):

| c | n | keys | keys where some init lands exactly on P | inits on P / total | cover != P found | mean best AUC over 30 inits |
|---|---|---|---|---|---|---|
| 3.0 | 120 | 36 | 12 | 214/1080 | 0 | 0.878 |
| 3.0 | 240 | 36 | 7 | 181/1080 | 0 | 0.854 |
| 3.0 | 480 | 36 | 5 | 150/1080 | 0 | 0.852 |
| 3.0 | 960 | 108 | 5 | 145/3240 | 0 | 0.846 |
| 3.0 | 1500 | 108 | 0 | 0/3240 | 0 | 0.843 |
| 3.0 | 3000 | 36 | 0 | 0/1080 | 0 | 0.840 |
| 3.2 | 120 | 36 | 4 | 88/1080 | 0 | 0.812 |
| 3.2 | 240 | 36 | 2 | 60/1080 | 0 | 0.827 |
| 3.2 | 480 | 36 | 0 | 0/1080 | 0 | 0.810 |
| 3.2 | 960 | 108 | 0 | 0/3240 | 0 | 0.809 |
| 3.2 | 1500 | 108 | 0 | 0/3240 | 0 | 0.807 |
| 3.2 | 3000 | 36 | 0 | 0/1080 | 0 | 0.804 |
| 3.35 | 120 | 36 | 3 | 80/1080 | 0 | 0.810 |
| 3.35 | 240 | 36 | 0 | 0/1080 | 0 | 0.793 |
| 3.35 | 480 | 36 | 0 | 0/1080 | 0 | 0.789 |
| 3.35 | 960 | 36 | 0 | 0/1080 | 0 | 0.780 |
| 3.35 | 1500 | 36 | 0 | 0/1080 | 0 | 0.782 |
| 3.35 | 3000 | 36 | 0 | 0/1080 | 0 | 0.784 |
| 3.5 | 240 | 36 | 0 | 0/1080 | 0 | 0.763 |
| 3.5 | 480 | 36 | 0 | 0/1080 | 0 | 0.762 |
| 3.5 | 960 | 36 | 0 | 0/1080 | 0 | 0.764 |
| 3.5 | 1500 | 36 | 0 | 0/1080 | 0 | 0.771 |

## 5. BP-guided CDCL (stage C)


| c | n | inst | plain solved | plain median conf | BP-phase solved | BP-phase median conf | solutions = P |
|---|---|---|---|---|---|---|---|
| 3.0 | 240 | 12 | 12/12 | 1586 | 12/12 | 2980 | 24 |
| 3.2 | 240 | 12 | 11/12 | 30318 | 10/12 | 19113 | 21 |
| 3.2 | 480 | 12 | - | - | 1/12 | >400k | 1 |
| 3.35 | 240 | 12 | 8/12 | 177203 | 8/12 | 184056 | 16 |
| 3.35 | 480 | 12 | - | - | 0/12 | >400k | 0 |

The BP phase hint does not help at c ≥ 3.2: 19k vs 30k conflicts at n = 240, and 1/12 solved within 400k at n = 480 for c = 3.2.

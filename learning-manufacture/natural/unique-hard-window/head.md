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

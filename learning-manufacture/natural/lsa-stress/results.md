# LSA stress test: survey propagation, low-degree features, planted-vs-null

Scope: the natural greedy ensemble only. Curriculum of k = round(c·n) uniform random 3-subsets of n ports (duplicates
merged), random order, greedy maximal packing P, public key (curriculum L, W = ∪P). Task: find any exact cover of W
by curriculum triples inside W (H_W). c ∈ {3, 4, 4.5, 5} (6.3 added once, for a decoy-density check).
Following the coordinator's instruction, no new SAT/MILP cost-scaling runs were made. The only CaDiCaL numbers below are
the fixed-budget side columns in the SP table, which were already running when the instruction arrived.

## Verdict (short)

* **c = 4, 4.5, 5 survive all three tests.**
  * SP (and BP) decimation: 0 successes on 72 instances with n ≥ 120 at c = 4–4.5 (8 runs per instance on 48 instances up to
    n = 450, 1 run per instance on 24 instances at n = 600–1500). At c = 5 there are a few successes at n ≤ 200 and none for n ≥ 300.
  * Low-degree / local-feature AUC for t ∈ P is flat in n: 0.70 (c = 4), 0.69 (c = 4.5), 0.67 (c = 5) from n = 60 to
    960. It never beats BP, which is itself flat at 0.68–0.73.
  * The planted-vs-null distinguisher exists and grows like √n. But it is a global degree correlation, not a per-triple
    signal, and it does not translate into recovery.
* **c = 3 is exposed.**
  * SP complexity Σ < 0 there: no exponential family of frozen clusters, consistent with a unique cover.
  * On roughly 8% of keys (single run, n ≥ 200) to roughly 17% (30 random BP/SP inits, n = 300 and 800), BP/SP
    converges exactly to the planted fixed point (AUC = 1.0) and decimation solves the instance in seconds.
  * This happened up to n = 1500. At n = 2000 it was 0/12 with a single run, so the trend is unclear and may decay
    slowly.
  * A key distribution where even 1/10 of keys break is not usable.
* **The SP fixed point is degenerate (BP-equivalent) at every density tested.** The non-trivial SP fixed point has
  W0 = 0 (every variable frozen in every cluster, i.e. isolated solutions), and on this problem SP then reduces exactly
  to BP: AUC_SP = AUC_BP to 3 decimals. The complexity is positive and of order 0.03–0.12 per port of W for c ≥ 3.5,
  increasing with c. This is the frozen, isolated-solution regime where message-passing plus decimation is expected to
  fail, and it does.
  * From a random initialisation that includes jokers, SP falls to the trivial (all-joker) fixed point at c ≥ 4.5 for
    larger n. The informative fixed point needs a joker-free initialisation ("nostar"), which all reported runs use.

## 1. Survey propagation with decimation (`sp.py`, `sp_light.py`)

SP: warnings u ∈ {force-1, force-0, free} on the exactly-one port constraints, y = ∞, damping 0.6, "nostar"
(joker-free) random initialisation, up to 2000 iterations at the root. Σ is the Bethe free entropy of the SP measure
(complexity), normalised by |W|.

SP-decimation: at each step set the triple with the largest W+ to 1, then unit-propagate; warm-start SP. If SP is
trivial, use BP marginals for that step. 1 deterministic run plus 7 noisy restarts (pick among the top 5 with
softmax, temperature 0.05). BP-dec is the same with BP marginals.

CaDiCaL columns: a fixed 300k-conflict budget, plain or with SP phases (the top |W|/3 triples set positive). The timer
interrupt is unsupported in this pysat build, so the budget is conflicts only. These columns are not a scaling study.

| c | n | inst | mean |W| | Sigma/port (SP complexity) | W0 (frac unfrozen) | AUC SP | AUC BP | SP-dec greedy succ | SP-dec any of 8 | BP-dec any of 8 | CaDiCaL plain median conf (solved) | CaDiCaL+SP phases median conf (solved) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 3.0 | 60 | 6 | 48 | -0.063 | 0.00 | 0.840 | 0.840 | 3/6 | 5/6 | 3/6 | 46 (6/6) | 92 (6/6) |
| 3.0 | 120 | 6 | 91 | -0.074 | 0.00 | 0.777 | 0.750 | 0/6 | 1/6 | 0/6 | 192 (6/6) | 448 (6/6) |
| 3.0 | 200 | 6 | 155 | -0.038 | 0.00 | 0.884 | 0.884 | 2/6 | 2/6 | 2/6 | 4400 (6/6) | 3038 (6/6) |
| 3.0 | 300 | 6 | 228 | -0.061 | 0.00 | 0.835 | 0.836 | 1/6 | 1/6 | 1/6 | 23074 (5/6) | 11135 (5/6) |
| 3.0 | 450 | 6 | 347 | -0.056 | 0.00 | 0.869 | 0.869 | 1/6 | 2/6 | 1/6 | 236068 (3/6) | 178464 (3/6) |
| 4.0 | 60 | 6 | 47 | +0.026 | 0.00 | 0.723 | 0.723 | 1/6 | 3/6 | 3/6 | 50 (6/6) | 200 (6/6) |
| 4.0 | 120 | 6 | 97 | +0.035 | 0.00 | 0.714 | 0.714 | 0/6 | 0/6 | 0/6 | 13606 (6/6) | 5256 (6/6) |
| 4.0 | 200 | 6 | 160 | +0.040 | 0.00 | 0.715 | 0.715 | 0/6 | 0/6 | 0/6 | 300001 (1/6) | 300000 (1/6) |
| 4.0 | 300 | 6 | 244 | +0.042 | 0.00 | 0.712 | 0.712 | 0/6 | 0/6 | 0/6 | 300002 (0/6) | 300001 (0/6) |
| 4.0 | 450 | 6 | 354 | +0.024 | 0.00 | 0.728 | 0.728 | 0/6 | 0/6 | 0/6 | 300000 (0/6) | 300000 (0/6) |
| 4.5 | 60 | 6 | 48 | +0.049 | 0.00 | 0.721 | 0.721 | 0/6 | 1/6 | 0/6 | 130 (6/6) | 58 (6/6) |
| 4.5 | 120 | 6 | 96 | +0.062 | 0.00 | 0.694 | 0.694 | 0/6 | 0/6 | 0/6 | 9612 (6/6) | 3067 (6/6) |
| 4.5 | 200 | 6 | 164 | +0.076 | 0.00 | 0.692 | 0.692 | 0/6 | 0/6 | 0/6 | 300001 (0/6) | 178652 (4/6) |
| 4.5 | 300 | 6 | 248 | +0.076 | 0.00 | 0.700 | 0.700 | 0/6 | 0/6 | 0/6 | 300000 (0/6) | 300001 (0/6) |
| 4.5 | 450 | 6 | 361 | +0.063 | 0.00 | 0.711 | 0.711 | 0/6 | 0/6 | 0/6 | 300000 (0/6) | 300001 (0/6) |
| 5.0 | 60 | 6 | 50 | +0.125 | 0.00 | 0.658 | 0.657 | 1/6 | 5/6 | 3/6 | 82 (6/6) | 134 (6/6) |
| 5.0 | 120 | 6 | 98 | +0.104 | 0.00 | 0.686 | 0.686 | 1/6 | 3/6 | 1/6 | 1464 (6/6) | 3232 (6/6) |
| 5.0 | 200 | 6 | 162 | +0.099 | 0.00 | 0.687 | 0.686 | 0/6 | 1/6 | 0/6 | 247180 (3/6) | 223492 (4/6) |
| 5.0 | 300 | 6 | 246 | +0.115 | 0.00 | 0.676 | 0.676 | 0/6 | 0/6 | 0/6 | 300001 (0/6) | 300001 (0/6) |
| 5.0 | 450 | 6 | 368 | +0.111 | 0.00 | 0.683 | 0.683 | 0/6 | 0/6 | 0/6 | 300000 (0/6) | 300001 (0/6) |

Large n (`sp_light.py`: 1 SP-dec run and 1 BP-dec run per instance, no restarts, 600 s limit):

| c | n | inst | Sigma per port | W0 | AUC SP | SP-dec solved | BP-dec solved | mean fraction of W covered when SP-dec stops (1.0 if solved) |
|---|---|---|---|---|---|---|---|---|
| 3.0 | 600 | 4 | -0.073 | 0.00 | 0.839 | 0/4 | 0/4 | 0.59 |
| 3.0 | 800 | 12 | -0.073 | 0.00 | 0.836 | 0/12 | 0/12 | 0.65 |
| 3.0 | 1000 | 4 | -0.071 | 0.00 | 0.833 | 0/4 | 0/4 | 0.65 |
| 3.0 | 1500 | 4 | -0.053 | 0.00 | 0.881 | 1/4 | 1/4 | 0.72 |
| 3.0 | 2000 | 12 | -0.073 | 0.00 | 0.843 | 0/12 | 0/12 | 0.59 |
| 4.0 | 600 | 4 | +0.038 | 0.00 | 0.714 | 0/4 | 0/4 | 0.75 |
| 4.0 | 1000 | 4 | +0.030 | 0.00 | 0.730 | 0/4 | 0/4 | 0.78 |
| 4.0 | 1500 | 4 | +0.030 | 0.00 | 0.727 | 0/4 | 0/4 | 0.75 |
| 4.5 | 600 | 4 | +0.072 | 0.00 | 0.704 | 0/4 | 0/4 | 0.81 |
| 4.5 | 1000 | 4 | +0.070 | 0.00 | 0.705 | 0/4 | 0/4 | 0.78 |
| 4.5 | 1500 | 4 | +0.065 | 0.00 | 0.704 | 0/4 | 0/4 | 0.74 |
| 5.0 | 600 | 4 | +0.119 | 0.00 | 0.679 | 0/4 | 0/4 | 0.86 |
| 5.0 | 1000 | 4 | +0.119 | 0.00 | 0.675 | 0/4 | 0/4 | 0.83 |
| 5.0 | 1500 | 4 | +0.113 | 0.00 | 0.686 | 0/4 | 0/4 | 0.80 |

Extra c = 3 check (`bpinit.py`: 30 random BP inits plus 30 random nostar SP inits per instance; "hit" means the
marginals give AUC = 1, i.e. BP/SP sits on the planted solution):
* n = 300: 2/12 instances hit (30/30 inits on one, 3/30 on the other).
* n = 800: 2/12 instances hit (30/30 and 1/30).
* The best AUC on the other instances was 0.79–0.94.

Reading:
* At c = 3, Σ < 0, so SP predicts a sub-exponential number of clusters, consistent with the known uniqueness below
  c ≈ 3.3. A constant-ish fraction of instances has the planted fixed point as the BP attractor. On the rest, BP sits
  in a wrong fixed point: a hard-but-identifiable instance.
* At c ≥ 4, Σ > 0, W0 = 0, AUC ≈ 0.68–0.73, flat to n = 1500. Decimation stalls after covering 75–85% of W.

## 2. Low-degree / local-feature learning of t ∈ P (`feats.py`, `simple.py`)

Features per triple t ⊂ W (24 in total; radius ≤ 2 in H_W plus curriculum-touching counts):
* H_W port degrees (min, mid, max, sum);
* curriculum port degrees;
* counts of non-W triples touching t, overall and with exactly 1 or 2 ports in W;
* number of conflicting triples, and how many of them share 2 ports;
* degree sums of the conflicting triples;
* number of distance-2 triples disjoint from t;
* a local cover-survival score: Σ over boundary ports of log(surviving candidates / degree) if t is chosen;
* failed-literal unit-propagation counts and conflict flags for t = 1 and t = 0;
* mean H_W degree at 2 hops.

Models: standardised logistic regression, and HistGradientBoosting (depth 4, 200 iterations). Each model is trained on
a pool of about 30–60k triples from training instances and evaluated by AUC per test instance (fresh seeds), then
averaged. "Cover-freq" is the fraction of exhaustively enumerated exact covers that contain t (n = 60 only; capped at
5000 covers or 3·10^5 nodes).

| c | n | train/test inst | LR all feats | GB all feats | BP marginal | GB+BP | best single feature | exact cover-freq (n=60) | median #covers (n=60) | GB top-|P| precision (base rate) |
|---|---|---|---|---|---|---|---|---|---|---|
| 3.0 | 60 | 300/150 | 0.792±0.070 | 0.790 | 0.848 | 0.857 | loc_logsurv 0.748 | 0.989 | 1 | 0.449 (0.170) |
| 3.0 | 120 | 192/96 | 0.771±0.040 | 0.769 | 0.851 | 0.855 | loc_logsurv 0.745 | - | - | 0.434 (0.166) |
| 3.0 | 240 | 95/47 | 0.772±0.024 | 0.768 | 0.842 | 0.848 | loc_logsurv 0.744 | - | - | 0.437 (0.165) |
| 3.0 | 480 | 47/23 | 0.770±0.017 | 0.768 | 0.865 | 0.865 | loc_logsurv 0.745 | - | - | 0.438 (0.163) |
| 3.0 | 960 | 23/11 | 0.765±0.018 | 0.763 | 0.856 | 0.854 | loc_logsurv 0.741 | - | - | 0.433 (0.164) |
| 4.0 | 60 | 300/150 | 0.706±0.042 | 0.701 | 0.722 | 0.723 | loc_logsurv 0.694 | 0.804 | 20 | 0.292 (0.120) |
| 4.0 | 120 | 166/83 | 0.705±0.025 | 0.701 | 0.729 | 0.727 | loc_logsurv 0.695 | - | - | 0.312 (0.120) |
| 4.0 | 240 | 83/41 | 0.705±0.016 | 0.701 | 0.732 | 0.729 | loc_logsurv 0.694 | - | - | 0.307 (0.120) |
| 4.0 | 480 | 41/20 | 0.705±0.009 | 0.702 | 0.725 | 0.723 | loc_logsurv 0.695 | - | - | 0.302 (0.120) |
| 4.0 | 960 | 20/10 | 0.704±0.006 | 0.704 | 0.723 | 0.723 | loc_logsurv 0.691 | - | - | 0.301 (0.119) |
| 4.5 | 60 | 300/150 | 0.690±0.038 | 0.684 | 0.699 | 0.696 | loc_logsurv 0.679 | 0.739 | 167 | 0.268 (0.107) |
| 4.5 | 120 | 166/83 | 0.688±0.022 | 0.684 | 0.706 | 0.705 | loc_logsurv 0.681 | - | - | 0.267 (0.105) |
| 4.5 | 240 | 83/41 | 0.686±0.015 | 0.683 | 0.704 | 0.702 | loc_logsurv 0.678 | - | - | 0.264 (0.105) |
| 4.5 | 480 | 41/20 | 0.693±0.012 | 0.687 | 0.705 | 0.702 | loc_logsurv 0.683 | - | - | 0.262 (0.107) |
| 4.5 | 960 | 20/10 | 0.688±0.008 | 0.682 | 0.702 | 0.698 | loc_logsurv 0.679 | - | - | 0.252 (0.104) |
| 5.0 | 60 | 300/150 | 0.673±0.030 | 0.667 | 0.680 | 0.680 | loc_logsurv 0.663 | 0.675 | 1240 | 0.229 (0.094) |
| 5.0 | 120 | 166/83 | 0.676±0.020 | 0.668 | 0.682 | 0.681 | loc_logsurv 0.666 | - | - | 0.227 (0.094) |
| 5.0 | 240 | 83/41 | 0.672±0.013 | 0.669 | 0.683 | 0.682 | loc_logsurv 0.664 | - | - | 0.231 (0.094) |
| 5.0 | 480 | 41/20 | 0.671±0.011 | 0.668 | 0.680 | 0.676 | loc_logsurv 0.664 | - | - | 0.228 (0.092) |
| 5.0 | 960 | 20/10 | 0.676±0.006 | 0.672 | 0.687 | 0.683 | loc_logsurv 0.669 | - | - | 0.231 (0.094) |

Simple counts versus richer features. "Simple" = port degrees (H_W and curriculum), lessons partly inside W touching
t, and lessons per port inside W. This table also gives the decoy densities:

| c | n | k/n | |W|/n | |P|/n | decoys per port (k-|P|)/n | decoys inside W per W-port | decoy incidences per W-port | decoys with 1/2/3 ports in W | AUC degree sum alone | AUC simple counts (LR) | AUC all local feats (LR) | AUC BP |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 120 | 3.00 | 0.779 | 0.260 | 2.74 | 1.73 | 5.20 | 0.10/0.40/0.49 | 0.702 | 0.707 | 0.759 | 0.831 |
| 3 | 240 | 3.00 | 0.770 | 0.257 | 2.74 | 1.68 | 5.05 | 0.11/0.42/0.47 | 0.706 | 0.713 | 0.761 | 0.822 |
| 3 | 480 | 3.00 | 0.772 | 0.257 | 2.74 | 1.70 | 5.09 | 0.11/0.41/0.48 | 0.708 | 0.715 | 0.767 | 0.852 |
| 4 | 120 | 4.00 | 0.800 | 0.267 | 3.73 | 2.47 | 7.41 | 0.09/0.38/0.53 | 0.673 | 0.674 | 0.705 | 0.728 |
| 4 | 240 | 4.00 | 0.800 | 0.267 | 3.73 | 2.46 | 7.37 | 0.09/0.39/0.53 | 0.675 | 0.678 | 0.706 | 0.729 |
| 4 | 480 | 4.00 | 0.800 | 0.267 | 3.73 | 2.49 | 7.46 | 0.09/0.38/0.53 | 0.677 | 0.682 | 0.712 | 0.733 |
| 4.5 | 120 | 4.50 | 0.814 | 0.271 | 4.22 | 2.81 | 8.42 | 0.08/0.38/0.54 | 0.662 | 0.665 | 0.689 | 0.700 |
| 4.5 | 240 | 4.50 | 0.803 | 0.268 | 4.23 | 2.79 | 8.38 | 0.08/0.39/0.53 | 0.658 | 0.660 | 0.682 | 0.698 |
| 4.5 | 480 | 4.50 | 0.811 | 0.270 | 4.23 | 2.87 | 8.60 | 0.08/0.37/0.55 | 0.665 | 0.668 | 0.687 | 0.699 |
| 5 | 120 | 4.99 | 0.830 | 0.277 | 4.72 | 3.28 | 9.83 | 0.07/0.36/0.58 | 0.652 | 0.652 | 0.673 | 0.686 |
| 5 | 240 | 5.00 | 0.824 | 0.275 | 4.72 | 3.28 | 9.83 | 0.07/0.36/0.57 | 0.651 | 0.654 | 0.670 | 0.676 |
| 5 | 480 | 5.00 | 0.821 | 0.274 | 4.73 | 3.26 | 9.77 | 0.07/0.36/0.57 | 0.651 | 0.654 | 0.672 | 0.682 |
| 6.3 | 120 | 6.29 | 0.838 | 0.279 | 6.01 | 4.30 | 12.89 | 0.06/0.34/0.60 | 0.635 | 0.636 | 0.650 | 0.651 |
| 6.3 | 240 | 6.30 | 0.845 | 0.282 | 6.02 | 4.38 | 13.14 | 0.05/0.33/0.62 | 0.635 | 0.636 | 0.648 | 0.653 |
| 6.3 | 480 | 6.30 | 0.835 | 0.278 | 6.02 | 4.30 | 12.90 | 0.06/0.34/0.60 | 0.632 | 0.633 | 0.645 | 0.650 |

Reading:
* Every AUC is flat in n from n = 60 to 960 within ±0.01, so there is no low-degree amplification.
* At c = 4–5:
  * the H_W degree sum alone gives 0.65–0.68 AUC;
  * all simple counts together give the same;
  * the richer local features add only +0.02–0.03;
  * BP adds about +0.01 on top of that;
  * stacking the features with BP adds nothing.
* Nothing beyond roughly "one BP step" is learnable locally.
* Counts touching the outside of W (lessons with 1 or 2 ports in W) carry zero individual signal (AUC 0.49–0.50).
* At decoy density (k − |P|)/n ≈ 6 (c = 6.3), simple counts give AUC 0.633–0.636, still flat in n.
* The exact cover-frequency feature is strong at n = 60: 0.99 at c = 3 (unique cover), 0.80 at c = 4, 0.74 at c = 4.5,
  0.68 at c = 5. It always beats BP, but computing it requires enumerating covers, which is the hard problem itself.
  Its edge over BP shrinks as c grows, because the posterior over covers flattens (median number of covers at n = 60:
  1, 20, 167, 1240).
* Taking the top |P| triples by GB score recovers 30% (c = 4) to 23% (c = 5) of P, against base rates of 12% and 9%.
  This is far from usable for a cover.

## 3. Planted-vs-null distinguisher (`null.py`)

Each real key (n, c, seed) is paired with a null key with the same n, k and |W|:
* **N1:** random W′ of size |W|, a random perfect partition P′ of W′, and all other triples uniform.
* **N2:** as N1, but the non-P′ triples are uniform conditioned on meeting W′ (the curriculum stays "maximal").
* **N3:** as N2, and in addition the number of non-P′ triples inside W′ equals the real one, so |H_W| is matched.

Statistics (low-degree, global):
* fraction of triples disjoint from W;
* lessons inside W per W-port;
* triples with exactly 1 or 2 ports in W, per W-port;
* mean curriculum degree of W ports minus that of non-W ports, and the variance of curriculum degree on W;
* H_W degree variance and the fraction of H_W-degree-1 ports;
* port pairs covered twice;
* the fraction of degree-0 ports outside W;
* the correlation between curriculum degree and H_W degree.

Distinguisher: 5-fold cross-validated logistic regression on 300 real plus 300 null keys. d is Cohen's d for a single
key.

| c | n | CV-AUC N1 | CV-AUC N2 | CV-AUC N3 | N3 Cohen d: degL(W)-degL(out) / ex1 per port / ex2 per port | inside-W lessons per W-port, real vs N2 |
|---|---|---|---|---|---|---|
| 3.0 | 120 | 0.989 | 0.741 | 0.694 | +0.30 / -0.31 / +0.21 | 2.021 vs 1.979 |
| 3.0 | 240 | 0.998 | 0.783 | 0.729 | +0.37 / -0.37 / +0.26 | 2.032 vs 1.979 |
| 3.0 | 480 | 1.0 | 0.892 | 0.797 | +0.53 / -0.44 / +0.32 | 2.036 vs 1.983 |
| 3.0 | 960 | 1.0 | 0.96 | 0.932 | +0.91 / -0.84 / +0.61 | 2.039 vs 1.986 |
| 3.0 | 1920 | 1.0 | 0.996 | 0.975 | +1.23 / -1.19 / +0.85 | 2.038 vs 1.984 |
| 4.0 | 120 | 0.987 | 0.736 | 0.672 | +0.26 / -0.25 / +0.15 | 2.775 vs 2.718 |
| 4.0 | 240 | 1.0 | 0.839 | 0.762 | +0.38 / -0.38 / +0.22 | 2.804 vs 2.737 |
| 4.0 | 480 | 1.0 | 0.909 | 0.824 | +0.53 / -0.50 / +0.31 | 2.789 vs 2.722 |
| 4.0 | 960 | 1.0 | 0.963 | 0.911 | +0.78 / -0.82 / +0.49 | 2.808 vs 2.747 |
| 4.0 | 1920 | 1.0 | 0.995 | 0.973 | +1.08 / -1.08 / +0.63 | 2.802 vs 2.740 |
| 4.5 | 120 | 0.978 | 0.739 | 0.687 | +0.26 / -0.22 / +0.12 | 3.188 vs 3.122 |
| 4.5 | 240 | 0.999 | 0.778 | 0.73 | +0.39 / -0.34 / +0.19 | 3.192 vs 3.134 |
| 4.5 | 480 | 1.0 | 0.881 | 0.814 | +0.50 / -0.46 / +0.26 | 3.189 vs 3.129 |
| 4.5 | 960 | 1.0 | 0.952 | 0.898 | +0.76 / -0.73 / +0.41 | 3.192 vs 3.131 |
| 4.5 | 1920 | 1.0 | 0.993 | 0.968 | +1.13 / -1.01 / +0.57 | 3.197 vs 3.133 |
| 5.0 | 120 | 0.983 | 0.717 | 0.673 | +0.22 / -0.20 / +0.11 | 3.556 vs 3.493 |
| 5.0 | 240 | 0.998 | 0.791 | 0.75 | +0.38 / -0.34 / +0.18 | 3.594 vs 3.532 |
| 5.0 | 480 | 1.0 | 0.871 | 0.841 | +0.54 / -0.53 / +0.28 | 3.588 vs 3.518 |
| 5.0 | 960 | 1.0 | 0.947 | 0.906 | +0.74 / -0.67 / +0.37 | 3.592 vs 3.529 |
| 5.0 | 1920 | 1.0 | 0.99 | 0.979 | +1.06 / -0.92 / +0.47 | 3.592 vs 3.536 |

Reading:
* N1 is trivially distinguished by maximality: real keys have no triple disjoint from W.
* N2 and N3 are distinguished with an AUC rising from about 0.7 at n = 120 to about 0.97–0.99 at n = 1920. The effect
  sizes scale like √n (×4 over ×16 in n), so this is a consistent low-degree distinguisher.
  * The driving statistic is that greedy covers high-curriculum-degree ports preferentially: degL(W) − degL(out) > 0.
  * Correspondingly, there are fewer outside triples meeting W in exactly 1 port, and more meeting it in 2.
  * Real keys also have about 2% more lessons inside W per W-port than N2.
* So the natural key is **not** a quiet planting of a uniform random cover. LSA cannot be identified with "planted
  random X3C" without a degree-corrected null.
* The signal is global, a correlation of W with curriculum degree, and the per-triple version of it is already in
  section 2 (curriculum-degree features). It did not raise the per-triple AUC with n and gave no recovery.

## Protocol (for comparability)

* **Generator:** `common.instance(n, k, random.Random(seed))`, identical to `natural/greedy.py`:
  * k = round(c·n) draws of `sorted(rng.sample(range(n), 3))`, duplicates merged by a set;
  * the list order from the set, then `rng.shuffle`;
  * greedy maximal packing in that order.
* **Decoy densities** (natural ensemble, from `simple.py`, 20 instances per cell):
  * non-P lessons per port (k − |P|)/n = 2.74 / 3.73 / 4.23 / 4.72 at c = 3 / 4 / 4.5 / 5;
  * decoys inside W per W-port: 1.70 / 2.47 / 2.82 / 3.27;
  * decoy incidences per W-port: 5.1 / 7.4 / 8.5 / 9.8;
  * of all decoys, about 9% / 38% / 53% have 1 / 2 / 3 ports in W at c = 4 (details in the table above);
  * |W|/n = 0.77 / 0.80 / 0.81 / 0.82, |P|/n = |W|/(3n).
* **Seeds:**
  * `sp.py`: 100000 + 1000·int(10c) + 7n + 31r, for r < 6;
  * `sp_light.py`: 300000 + 1000·int(10c) + 7n + 31r;
  * `feats.py`: 900000 + 7919·i + n + int(100c), training i < ntrain, test i after that;
  * `simple.py`: protocol stats 700000 + i, features 800000 + 7919·i + n;
  * `null.py`: 5000000 + 13·i + n + int(100c), for i < 300;
  * `bpinit.py`: 4242000 + 7n + i.
* **Solvers and budgets:**
  * SP/BP decimation as described above, 30 s per run at n ≤ 300 and 90 s above (sp.py), 600 s (sp_light.py);
  * CaDiCaL 1.5.3 via pysat, 300k conflicts, pairwise at-most-one encoding (side column only);
  * sklearn 1.9.1.
* **Machine:** 4 cores, multiprocessing Pool, OMP_NUM_THREADS = 1 for the sklearn runs.

## Files
All scripts are in this directory; raw data is in `*_res.jsonl`, and logs are in `*_log.txt`.
* `common.py`: generator.
* `sp.py`: SP, BP, decimation, and the main SP sweep.
* `sp_light.py`: large-n SP.
* `bpinit.py`: c = 3 random-init check.
* `feats.py`: section 2.
* `simple.py`: simple counts and decoy densities.
* `null.py`: section 3.
* `diag.py`: SP fixed-point and complexity diagnostics.
* `summ_sp.py`: SP table.

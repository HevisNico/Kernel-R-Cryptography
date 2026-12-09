# Exact deniability of training examples, hinge-loss SGD on real data

**Question.** A linear model is trained by SGD on the hinge loss. Given the training set and the final weights, could the same weights have been obtained without one given training example? The theorems of `lean/HingeSGD.lean`, `lean/MinibatchSGD.lean` and `lean/Pegasos.lean` say that deciding this exactly is NP-complete in the worst case. This folder measures what happens on a real dataset.

## Setting

- **Data.** SMS Spam Collection v.1 (Almeida, Gómez Hidalgo and Yamakami, 2011): 5,574 messages, 747 spam. File `SMSSpamCollection` (tab-separated `label<TAB>text`), md5 `1949b64a224790d01335c2bf8a0e48b2`, available from the UCI repository and many mirrors. The data are not copied here. Exact duplicates are removed: 5,171 messages, 653 spam.
- **Features.** Binary bag of words, tokens `[a-z0-9]+` after lower-casing, vocabulary restricted to the k most frequent words (k = 30 to all 8,745).
- **Model.** Linear, no bias, no regularisation, hinge loss, batch size 1, learning rate 1, one epoch in a seeded random order; spam = +1, ham = −1. Weights are integers, and the final weights V are the sum of y·x over the examples that updated (the *writers*).
- **Question for a writer e.** Necessary condition for a forgery in which each example updates at most once: some subset S of the data without e has Σ_S y·x = V (the *count condition*, 0/1 per example; see "Soundness of the undeniable verdicts" below). Certificates:
  - **deniable, any sequence** (Thudi et al.'s feasibility): an order of S in which every example updates when presented, reproducing V exactly;
  - **deniable, one epoch**: the whole dataset without e presented once, reproducing V.
- **Verdicts.**
  - **T0, T1** (trivially deniable): e has no feature, or an unused example with the same features and label takes its place. One-epoch certificate, checked by exact simulation.
  - **U0** (undeniable by the 0/1 test): a counting bound on one feature, exact for counts in {0, 1}.
  - **U1** (undeniable by the 0/1 test): the count condition is infeasible according to HiGHS (scipy `milp`).
  - **D1** (deniable, any sequence): certificate checked by exact simulation.
  - **D2** (deniable, one epoch): certificate checked by exact simulation.
  - **QO** (undecided): the count condition has a solution, but no order was found by the heuristics.
  - **QT** (undecided): HiGHS reached its time limit (60 s) on the count condition.
- 20 writers per setting, seed 0. `forgery_sms.py` runs one setting (formats sms, youtube, sentiment, synthetic), `summarize.py` builds the tables, `crosscheck_sat.py` re-checks verdicts with CaDiCaL (exact CNF, one totalizer per feature), `longrun.py` re-runs undecided cases with a longer limit, and `first_moment.py` and `law.py` give and test the critical density.

### Soundness of the undeniable verdicts

The 0/1 count condition is a valid certificate of undeniability only when each example updates at most once: one epoch over a fixed order, where the final weights are a subset sum of the update vectors and a forgery is a 0/1 subset relation (Lean `single_pass_nodup`, `single_pass_weights`, `committed_forgery_subset` in `lean/ZeroPort.lean`). It then proves that no one-epoch forgery exists.

Under the any-sequence notion used for the deniable verdicts (D1, Thudi et al.), with labels ±1, it is not a valid certificate. A negative-label update lowers margins, so the same example can update again; the Lean equivalence `hinge_anySequence_iff_exactCover` is proved for positive examples only, which never update twice.
- **Counterexample** (`../protocol/counterexample.py`; n = 14, s = 3, k = 10, seed 2, writer 3): no subset of the other 13 examples sums to V (all 8,192 subsets checked), yet the sequence (6, 7, 11, 7), without e, updates at every presentation and ends exactly at V; example 7 updates twice.
- **Rate, n = 18** (`../protocol/repeat_census.py`, exhaustive for counts ≤ 2, seeds 1–5): of 228 writers with an infeasible 0/1 condition, 27 are any-sequence deniable (s = 3: 0 of 2 at k = 6, 2 of 3 at k = 8, 10 of 14 at k = 10, 6 of 32 at k = 12, 0 of 40 at k = 14; s = 5: 9 of 22 at k = 10, none of 115 at k = 14 to 22).
- **n = 300** (`../protocol/repeat_scale.py`, s = 5, 6 writers × 2 seeds, HiGHS 10 s): at k = 200 all 12 writers have an infeasible 0/1 condition, and with counts up to 3, 6 of the 12 are no longer refuted (undecided; none shown feasible). At k = 250 and 300 all 18 stay refuted with counts up to 3.

Hence the U0 and U1 verdicts below certify that no one-epoch forgery exists. For the any-sequence notion they are the outcome of the **0/1 test**, pending a recheck of the integer system {c ∈ ℕⁿ : c_e = 0, Σ cᵢ·yᵢxᵢ = V} with Farkas certificates (a vector y with y·uᵢ ≤ 0 for every i ≠ e and y·V > 0 refutes it). U0 cases in which no other example of the needed sign carries the feature are unaffected by repetitions. The columns "undeniable" below count U0 and U1 and are read in this sense; no number is changed.

## Results

### Vocabulary size, all 5,171 messages

| features | messages | updates | train acc. | featureless | T0 | T1 | D2 | D1 | QO | QT | U1 | U0 | deniable | undeniable | undecided | median solver s |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 30 | 5171 | 1237 | 0.806 | 328 | 5 | 6 | 0 | 9 | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0.14 |
| 50 | 5171 | 997 | 0.828 | 189 | 6 | 3 | 0 | 11 | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 0.22 |
| 100 | 5171 | 705 | 0.887 | 101 | 4 | 4 | 0 | 7 | 5 | 0 | 0 | 0 | 15 | 0 | 5 | 0.16 |
| 200 | 5171 | 511 | 0.931 | 58 | 2 | 1 | 0 | 8 | 9 | 0 | 0 | 0 | 11 | 0 | 9 | 0.20 |
| 300 | 5171 | 476 | 0.949 | 43 | 3 | 0 | 0 | 5 | 7 | 5 | 0 | 0 | 8 | 0 | 12 | 27.55 |
| 500 | 5171 | 430 | 0.961 | 28 | 3 | 1 | 0 | 0 | 0 | 16 | 0 | 0 | 4 | 0 | 16 | 60.02 |
| 1000 | 5171 | 412 | 0.970 | 17 | 0 | 1 | 0 | 0 | 0 | 12 | 7 | 0 | 1 | 7 | 12 | 60.01 |
| 2000 | 5171 | 401 | 0.965 | 13 | 0 | 0 | 0 | 0 | 0 | 0 | 17 | 3 | 0 | 20 | 0 | 0.07 |
| 3000 | 5171 | 398 | 0.965 | 9 | 2 | 0 | 0 | 0 | 0 | 0 | 15 | 3 | 2 | 18 | 0 | 0.06 |
| 8745 | 5171 | 397 | 0.969 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 14 | 0 | 20 | 0 | 0.08 |

### Dataset size, vocabulary = 10 % of the number of messages

| messages | features | updates | T0 | T1 | D2 | D1 | QO | QT | U1 | U0 | undecided | median solver s |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1000 | 100 | 161 | 2 | 0 | 0 | 4 | 14 | 0 | 0 | 0 | 14 | 0.03 |
| 2000 | 200 | 267 | 3 | 0 | 0 | 5 | 12 | 0 | 0 | 0 | 12 | 4.99 |
| 3000 | 300 | 312 | 1 | 1 | 0 | 0 | 0 | 18 | 0 | 0 | 18 | 60.01 |
| 4000 | 400 | 370 | 1 | 1 | 0 | 0 | 0 | 18 | 0 | 0 | 18 | 60.01 |

The last point of this series is the 500-word row of the first table (5,171 messages; 16 of 20 undecided, median ≥ 60 s).

### Cross-checks with an exact SAT solver (CaDiCaL 2.1.2)

- **U1 verdicts at 2,000 words:** 5 of 5 confirmed unsatisfiable, about 1 s each.
- **U1 verdicts at 1,000 words:** 2 of 5 confirmed; the other 3 were unknown after 300 s. Those rest on HiGHS alone.
- **QT cases:** at 500 words, 2 of 2 were still unknown after 300 s; at 1,000 words, 3 of 3.
- **Longer runs** (`runs_scaling/longrun_n3000.log`; 3,000 messages, 300 words, 1,200 s): of 4 QT cases, 2 were found satisfiable after 525 s and 592 s, and 2 were still unknown at 1,200 s. Against a median of 0.03 s at 1,000 messages and 5 s at 2,000, this is a growth of about four orders of magnitude while the dataset triples.

## Robustness: three datasets, three seeds

Same protocol on two more datasets, with 15 sampled writers per run (20 for the seed-0 SMS runs above):
- **YouTube Spam Collection** (Alberto, Lochter and Almeida, 2015): 5 files, 1,760 distinct comments, 841 spam (+1);
- **Sentiment Labelled Sentences** (Kotzias et al., 2015): Amazon, IMDb and Yelp files together, 2,983 distinct sentences, 1,490 positive (+1).

The md5 of every input file is in the header of each run (`runs_robust/`). `python3 summarize.py --robust` rebuilds the tables.

**sms** (5171 distinct texts)

| words | seeds | examples | deniable | undeniable | undecided | undecided per seed | median solver s | train acc. |
|---|---|---|---|---|---|---|---|---|
| 50 | 3 | 50 | 50 | 0 | 0 | 0 of 20, 0 of 15, 0 of 15 | 0.17 | 0.824 |
| 200 | 3 | 50 | 24 | 0 | 26 | 9 of 20, 7 of 15, 10 of 15 | 0.19 | 0.924 |
| 500 | 3 | 50 | 9 | 0 | 41 | 16 of 20, 11 of 15, 14 of 15 | 60.02 | 0.948 |
| 1000 | 3 | 50 | 6 | 25 | 19 | 12 of 20, 7 of 15, 0 of 15 | 3.65 | 0.967 |
| 2000 | 3 | 50 | 1 | 49 | 0 | 0 of 20, 0 of 15, 0 of 15 | 0.06 | 0.971 |
| 8745 | 3 | 50 | 0 | 50 | 0 | 0 of 20, 0 of 15, 0 of 15 | 0.06 | 0.971 |

**youtube** (1760 distinct texts)

| words | seeds | examples | deniable | undeniable | undecided | undecided per seed | median solver s | train acc. |
|---|---|---|---|---|---|---|---|---|
| 20 | 3 | 45 | 44 | 0 | 1 | 0 of 15, 1 of 15, 0 of 15 | 0.04 | 0.696 |
| 50 | 3 | 45 | 33 | 0 | 12 | 0 of 15, 6 of 15, 6 of 15 | 0.05 | 0.790 |
| 150 | 3 | 45 | 15 | 0 | 30 | 13 of 15, 8 of 15, 9 of 15 | 0.09 | 0.872 |
| 300 | 3 | 45 | 12 | 2 | 31 | 14 of 15, 9 of 15, 8 of 15 | 60.01 | 0.879 |
| 600 | 3 | 45 | 13 | 30 | 2 | 0 of 15, 1 of 15, 1 of 15 | 0.04 | 0.905 |
| 4491 | 3 | 45 | 4 | 41 | 0 | 0 of 15, 0 of 15, 0 of 15 | 0.02 | 0.930 |

**sentiment** (2983 distinct texts)

| words | seeds | examples | deniable | undeniable | undecided | undecided per seed | median solver s | train acc. |
|---|---|---|---|---|---|---|---|---|
| 20 | 3 | 45 | 45 | 0 | 0 | 0 of 15, 0 of 15, 0 of 15 | 0.07 | 0.563 |
| 50 | 3 | 45 | 45 | 0 | 0 | 0 of 15, 0 of 15, 0 of 15 | 0.08 | 0.597 |
| 150 | 3 | 45 | 43 | 0 | 2 | 1 of 15, 1 of 15, 0 of 15 | 0.08 | 0.678 |
| 300 | 3 | 45 | 30 | 0 | 15 | 5 of 15, 4 of 15, 6 of 15 | 0.10 | 0.738 |
| 600 | 3 | 45 | 0 | 0 | 45 | 15 of 15, 15 of 15, 15 of 15 | 60.02 | 0.796 |
| 5185 | 3 | 45 | 1 | 44 | 0 | 0 of 15, 0 of 15, 0 of 15 | 0.03 | 0.844 |

**Reading.**
- **The three regimes appear in all three datasets and all three seeds.**
  - Small vocabulary: almost everything is deniable (SMS 50 of 50, YouTube 44 of 45, sentiment 45 of 45).
  - Full vocabulary: almost everything is undeniable by the 0/1 test (50 of 50, 41 of 45, 44 of 45).
  - In between, most cases are undecided: SMS at 500 words 41 of 50, YouTube at 150–300 words 30–31 of 45, sentiment at 600 words 45 of 45.
- **The solver cost peaks in the undecided band in every dataset:** median 60 s (the limit) there, against 0.02–0.2 s at both ends.
- **Where the band sits depends on the dataset:** about 150–300 words for 1,760 comments, 600 for 2,983 sentences, and 500–1,000 for 5,171 messages.
- **The seeds agree** on the regimes. The width of the band varies: SMS at 1,000 words had 12 and 7 undecided cases out of 20 and 15 for seeds 0 and 1, and 0 out of 15 for seed 2.

## A critical density: features per update

**Why the count condition is a subset sum.** With a loss whose gradient is constant where it is not zero (hinge, perceptron), every update adds the fixed vector y·x of its example. The final weights are therefore a sum over a subset of the data, and the count condition asks for another subset with the same sum: a multidimensional subset-sum problem. For subset sum, hardness concentrates near a critical density, the ratio of the length of the target to the number of unknowns; this is where Impagliazzo and Naor (1996) obtain one-way functions. Here the target has k coordinates (features) and the relevant unknowns are the u updates. This suggests that the transition is governed by k/u.

**First-moment prediction** (`first_moment.py`). Synthetic model:
- n examples, each with exactly s active features out of k, labels from a random linear teacher.
- A forgery of a writer e is a signed combination of examples, with e removed, whose y·x sum to zero. Both signs then carry m/2 vectors and the same multiset of features.
- Treating feature occurrences as independent and uniform, the expected number of forgeries of size m is C(n/2, m/2 − 1)·C(n/2, m/2)·P(match), with P(match) computed exactly by a saddle point.
- The predicted edge k* is where the maximum over m of that expectation crosses 1. It is linear in n: k*/n ≈ 0.50 for s = 3 and ≈ 0.38 for s = 5.

**Test** (`law.py`, `runs_law/`).
- n ∈ {150, 300, 600}, s ∈ {3, 5}, k/n from 0.15 to 1.4.
- 3 synthetic datasets × 8 writers per point; HiGHS with a 60 s limit.
- *Feasible* = the count condition has a solution (T0, T1, D1, D2, QO); *infeasible* = U0, U1; *undecided* = QT.

| n | s | k | k/n | k/u | writers | feasible | infeasible | undecided | median solver s |
|---|---|---|---|---|---|---|---|---|---|
| 150 | 3 | 22 | 0.15 | 0.48 | 24 | 24 | 0 | 0 | 0.01 |
| 150 | 3 | 38 | 0.25 | 0.70 | 24 | 24 | 0 | 0 | 0.01 |
| 150 | 3 | 52 | 0.35 | 0.90 | 24 | 24 | 0 | 0 | 0.01 |
| 150 | 3 | 75 | 0.50 | 1.17 | 24 | 21 | 3 | 0 | 0.28 |
| 150 | 3 | 105 | 0.70 | 1.46 | 24 | 0 | 24 | 0 | 0.00 |
| 150 | 3 | 150 | 1.00 | 1.98 | 24 | 0 | 24 | 0 | 0.00 |
| 150 | 3 | 210 | 1.40 | 2.50 | 24 | 0 | 24 | 0 | 0.00 |
| 150 | 5 | 22 | 0.15 | 0.51 | 24 | 24 | 0 | 0 | 0.14 |
| 150 | 5 | 38 | 0.25 | 0.82 | 24 | 24 | 0 | 0 | 5.93 |
| 150 | 5 | 52 | 0.35 | 1.03 | 24 | 1 | 8 | 15 | 60.00 |
| 150 | 5 | 75 | 0.50 | 1.33 | 24 | 0 | 24 | 0 | 0.47 |
| 150 | 5 | 105 | 0.70 | 1.77 | 24 | 0 | 24 | 0 | 0.02 |
| 150 | 5 | 150 | 1.00 | 2.11 | 24 | 0 | 24 | 0 | 0.00 |
| 150 | 5 | 210 | 1.40 | 2.60 | 24 | 0 | 24 | 0 | 0.00 |
| 300 | 3 | 45 | 0.15 | 0.51 | 24 | 24 | 0 | 0 | 0.01 |
| 300 | 3 | 75 | 0.25 | 0.70 | 24 | 24 | 0 | 0 | 0.02 |
| 300 | 3 | 105 | 0.35 | 0.85 | 24 | 24 | 0 | 0 | 1.62 |
| 300 | 3 | 150 | 0.50 | 1.08 | 24 | 19 | 2 | 3 | 20.31 |
| 300 | 3 | 210 | 0.70 | 1.48 | 24 | 0 | 24 | 0 | 0.01 |
| 300 | 3 | 300 | 1.00 | 1.93 | 24 | 0 | 24 | 0 | 0.00 |
| 300 | 3 | 420 | 1.40 | 2.42 | 24 | 0 | 24 | 0 | 0.00 |
| 300 | 5 | 45 | 0.15 | 0.58 | 24 | 16 | 0 | 8 | 35.81 |
| 300 | 5 | 75 | 0.25 | 0.81 | 24 | 0 | 0 | 24 | 60.01 |
| 300 | 5 | 105 | 0.35 | 1.01 | 24 | 0 | 0 | 24 | 60.01 |
| 300 | 5 | 150 | 0.50 | 1.32 | 24 | 0 | 2 | 22 | 60.00 |
| 300 | 5 | 210 | 0.70 | 1.50 | 24 | 0 | 24 | 0 | 0.06 |
| 300 | 5 | 300 | 1.00 | 2.10 | 24 | 0 | 24 | 0 | 0.00 |
| 300 | 5 | 420 | 1.40 | 2.72 | 24 | 0 | 24 | 0 | 0.00 |
| 600 | 3 | 90 | 0.15 | 0.53 | 24 | 24 | 0 | 0 | 0.02 |
| 600 | 3 | 150 | 0.25 | 0.70 | 24 | 19 | 0 | 5 | 24.71 |
| 600 | 3 | 210 | 0.35 | 0.86 | 24 | 0 | 0 | 24 | 60.01 |
| 600 | 3 | 300 | 0.50 | 1.13 | 24 | 0 | 1 | 23 | 60.01 |
| 600 | 3 | 420 | 0.70 | 1.43 | 24 | 0 | 24 | 0 | 0.01 |
| 600 | 3 | 600 | 1.00 | 1.88 | 24 | 0 | 24 | 0 | 0.00 |
| 600 | 3 | 840 | 1.40 | 2.43 | 24 | 0 | 24 | 0 | 0.00 |
| 600 | 5 | 90 | 0.15 | 0.55 | 24 | 0 | 0 | 24 | 60.01 |
| 600 | 5 | 150 | 0.25 | 0.77 | 24 | 0 | 0 | 24 | 60.01 |
| 600 | 5 | 210 | 0.35 | 0.95 | 24 | 0 | 0 | 24 | 60.01 |
| 600 | 5 | 300 | 0.50 | 1.24 | 24 | 0 | 0 | 24 | 60.01 |
| 600 | 5 | 420 | 0.70 | 1.57 | 24 | 0 | 24 | 0 | 0.11 |
| 600 | 5 | 600 | 1.00 | 2.07 | 24 | 0 | 24 | 0 | 0.00 |
| 600 | 5 | 840 | 1.40 | 2.83 | 24 | 0 | 24 | 0 | 0.00 |

| n | s | bracket: last k/n mostly feasible – first k/n mostly infeasible | observed edge k/n | predicted edge k*/n | predicted inside bracket | observed / predicted |
|---|---|---|---|---|---|---|
| 150 | 3 | 0.50 – 0.70 | 0.586 | 0.493 | no | 1.19 |
| 150 | 5 | 0.25 – 0.50 | – | 0.380 | yes | – |
| 300 | 3 | 0.50 – 0.70 | 0.589 | 0.503 | yes | 1.17 |
| 300 | 5 | 0.15 – 0.70 | – | 0.380 | yes | – |
| 600 | 3 | 0.25 – 0.70 | – | 0.505 | yes | – |
| 600 | 5 | – | – | 0.385 | – | – |

An exploratory sweep at n = 1,500 and s = 5 (`runs_synthetic/`, 30 s limit) shows the same picture:

| k | k/u | writers | feasible | infeasible | undecided | median solver s |
|---|---|---|---|---|---|---|
| 20 | 0.10 | 12 | 12 | 0 | 0 | 0.03 |
| 50 | 0.19 | 10 | 0 | 0 | 10 | 30.00 |
| 100 | 0.31 | 12 | 0 | 0 | 12 | 30.01 |
| 200 | 0.45 | 12 | 0 | 0 | 12 | 30.01 |
| 400 | 0.80 | 12 | 0 | 0 | 12 | 30.00 |
| 800 | 1.34 | 12 | 0 | 0 | 12 | 30.03 |
| 1586 | 2.19 | 12 | 0 | 12 | 0 | 0.01 |
| 2911 | 3.60 | 12 | 0 | 12 | 0 | 0.01 |

**Reading.**
- **The prediction holds.**
  - Where the edge can be measured (s = 3, n = 150 and 300), it lies at k/n ≈ 0.59, against a prediction of 0.49–0.50 (ratio 1.17–1.19).
  - Elsewhere the predicted edge falls inside the observed bracket, between the last point that is mostly feasible and the first that is mostly infeasible (4 of the 5 measurable brackets).
- **In k/u, the edge does not depend on s.** It lies at k/u ≈ 1.2 for s = 3 and between 0.8 and 1.3 for s = 5, whereas in k/n it moves from 0.59 to about 0.35. The transition sits where the number of features reaches the number of updates, as the subset-sum picture suggests.
- **Hardness concentrates at the edge and grows with n.**
  - For s = 3, the median solver time at k/n = 0.5 goes from 0.28 s (n = 150) to 20 s (n = 300) and to the 60 s limit (n = 600).
  - The undecided band widens with n. For s = 5 it covers one point at n = 150, four points at n = 300, and the whole range from 0.15 to 0.5 at n = 600 (96 of 96 writers).
  - Certified infeasibility always starts at k/n = 0.7 (k/u ≈ 1.4–1.6).
- **The real datasets fit the same frame.** Among decided cases, the count condition is always feasible up to k/u ≈ 1.15. The undecided cases concentrate at k/u ≈ 0.6–1.2, and infeasibility dominates from k/u ≈ 2. Interpolating the feasible share gives an edge at k/u ≈ 1.6 (YouTube) and ≈ 1.9 (SMS), against ≈ 1–1.3 on synthetic data: the same order, shifted upwards. Near-duplicates and shared phrasing in real text make forgeries easier.

**Limits of this test.**
- The first moment ignores the order constraint and the dependence between features of one example; it predicts existence, not hardness.
- "Undecided" means HiGHS failed within 60 s. Lattice reduction, the classical attack on subset sum, is tested in the next section.
- Sizes are small (n ≤ 1,500 synthetic, 5,171 real).

## Kill test: lattice reduction on the hard band

**Why.** Lattice reduction is the classical attack on subset sum. If it broke the undecided band, the band would be an artefact of the solvers used above.

**Attack** (`latred.c`, `lattice_attack.py`). Written here, no external library:
- LLL with floating-point Gram–Schmidt over a 64-bit integer basis (δ = 0.99);
- BKZ-β with Schnorr–Euchner enumeration in each block, without pruning (β = 10, 20, up to 8 tours).

For a writer e, a forgery is s ∈ {0,1}^N over the other examples with Σ s_i c_i = y_e·x_e. Here c_i = y_i x_i for an example that did not update (it is added) and −y_i x_i for a writer (it is dropped). The Lagarias–Odlyzko embedding uses rows (e_i, W·c_i, 0) and (0, −W·t, 1), with W = ⌈2√N⌉. Every reduced row, and every sum or difference of two reduced rows, is tested, and a hit is verified exactly in integers. LLL, then BKZ-10, then BKZ-20 are run until a hit, each with a 300 s limit.

**Calibration** (`lattice_calibration.py`, `runs_lattice/calibration.md`). On planted instances of the same shape (N = 150 sparse ±1 vectors with 5 nonzero entries, target = sum of a planted subset), the attack works at low density and fails at high density, as expected for subset sum:

| N | k | k/N | s | planted size | beta | solved |
|---|---|---|---|---|---|---|
| 150 | 15 | 0.1 | 5 | 5 | 0 | 0 of 6 |
| 150 | 15 | 0.1 | 5 | 5 | 10 | 0 of 6 |
| 150 | 15 | 0.1 | 5 | 30 | 0 | 0 of 6 |
| 150 | 15 | 0.1 | 5 | 30 | 10 | 0 of 6 |
| 150 | 37 | 0.25 | 5 | 5 | 0 | 0 of 6 |
| 150 | 37 | 0.25 | 5 | 5 | 10 | 0 of 6 |
| 150 | 37 | 0.25 | 5 | 30 | 0 | 0 of 6 |
| 150 | 37 | 0.25 | 5 | 30 | 10 | 0 of 6 |
| 150 | 75 | 0.5 | 5 | 5 | 0 | 5 of 6 |
| 150 | 75 | 0.5 | 5 | 5 | 10 | 6 of 6 |
| 150 | 75 | 0.5 | 5 | 30 | 0 | 0 of 6 |
| 150 | 75 | 0.5 | 5 | 30 | 10 | 0 of 6 |
| 150 | 150 | 1.0 | 5 | 5 | 0 | 6 of 6 |
| 150 | 150 | 1.0 | 5 | 5 | 10 | 6 of 6 |
| 150 | 150 | 1.0 | 5 | 30 | 0 | 6 of 6 |
| 150 | 150 | 1.0 | 5 | 30 | 10 | 6 of 6 |

**On the synthetic runs of the law** (`runs_lattice/`; up to 8 writers per run for n = 150 and 4 for n = 300, three datasets):

| n | s | k | k/n | writers | integer programming: feasible / infeasible / undecided | lattice forgery found (LLL, BKZ-10, BKZ-20) |
|---|---|---|---|---|---|---|
| 150 | 3 | 52 | 0.35 | 24 | 24 / 0 / 0 | 4 of 24 |
| 150 | 3 | 75 | 0.50 | 24 | 21 / 3 / 0 | 1 of 24 |
| 150 | 5 | 38 | 0.25 | 24 | 24 / 0 / 0 | 0 of 24 |
| 150 | 5 | 52 | 0.35 | 24 | 1 / 8 / 15 | 0 of 24 |
| 150 | 5 | 75 | 0.50 | 24 | 0 / 24 / 0 | 0 of 24 |
| 300 | 3 | 105 | 0.35 | 12 | 12 / 0 / 0 | 0 of 12 |
| 300 | 3 | 150 | 0.50 | 12 | 9 / 0 / 3 | 0 of 12 |
| 300 | 5 | 45 | 0.15 | 12 | 7 / 0 / 5 | 0 of 12 |
| 300 | 5 | 75 | 0.25 | 12 | 0 / 0 / 12 | 0 of 12 |
| 300 | 5 | 105 | 0.35 | 12 | 0 / 0 / 12 | 0 of 12 |
| 300 | 5 | 150 | 0.50 | 12 | 0 / 1 / 11 | 0 of 12 |

**Reading.**
- **Of 192 writers attacked, the lattice found 5 forgeries,** all on instances the integer program had also solved (n = 150, s = 3, k/n = 0.35 and 0.5).
- **On the 58 instances the integer program left undecided, LLL, BKZ-10 and BKZ-20 found nothing (0 of 58).**
- **The hard band resists the three attack families tried:** integer programming, SAT, and lattice reduction. Each works outside the band: integer programming and SAT at both ends, and lattice reduction on planted low-density instances.
- **Not tried:** BKZ with larger blocks or pruning; the representation techniques for subset sum (Howgrave-Graham–Joux, Becker–Coron–Joux); generalised birthday attacks. These are the next attacks to try before calling the band hard in a cryptographic sense.

## Irreversible counters: upward forgery, second door and single door

**Question.** In an irreversible substrate a signed weight is a pair of counters that only grow: P_f counts the +1 updates on feature f, N_f the −1 updates (w = P − N). Reading the body gives (P, N). Can a cheater who trained with e make the body read as a state reached without e?

**Two cheaters**, for every writer of `runs_law/` and `runs_robust/` (1,728 writers):
- **second door:** the cheater writes counters directly, upward only (irreversibility), up to the counters (P', N') ≥ (P, N) of a sequence of examples without e, each updating when presented (a witness);
- **single door:** the cheater can only present lessons of its choice (any features, any label) through the learning rule, and must reach the counters of a witness exactly.

Two searches (`upward_summary.py`, `cheater_summary.py`; data in `runs_upward/`, `runs_cheater/`):
- `upward.py`: greedy witnesses, one single-door target per writer;
- `cheater.py` (stronger): exact forgery of the counters ordered from the integer-program solution; the honest order without e as a seed; up to 40 witness targets per writer (the updating prefix and the full epoch of each greedy restart); 5 randomised single-door attempts per target.
Every cheat found is verified by exact simulation.

**Results.**

| | count |
|---|---|
| writers | 1,728 |
| signed weights: undeniable by the 0/1 test (U0, U1) | 666 |
| counters: exact forgery certified impossible (0/1 integer program infeasible) | **1,119** |
| of the 644 writers undecided for the signed weights, now certified | 417 |
| certified writers, second door: cheat found (either search) | **62 (5.5 %)** |
| certified writers, second door: impossible by counting | 573 |
| certified writers, single door: cheat found (stronger search) | **8 (0.7 %)** |

- The 8 single-door cheats: 7 at low density (n = 150, k = 22 and 38; writers deniable or undecided for the signed weights), 2 to 17 lessons each; 1 at n = 600, k = 573, a writer undeniable for the signed weights (U1), hidden with 2 lessons: the body plus these lessons reads exactly as the honest order without e.
- Over all writers the stronger single-door cheater succeeds for 306, almost all where an exact forgery of the counters is feasible or undecided.

**Reading.**
- Irreversible counters record much more than the weights: 1,119 traces certified against 666.
- Irreversibility alone does not certify: through a second door, 5.5 % of the certified traces can be covered.
- A single door divides that rate by about 8 but does not make it zero for this rule: 8 certified traces were hidden through the learning rule alone, one of them undeniable for the signed weights.
- **Pumping.** The rule admits lessons that only add to the record: with differential counters, +{f} when w_f ≤ 0 then −{f} when w_f ≥ 0 raises P_f and N_f and leaves w unchanged. The guard confines this to weights near 0 and the target must be hit exactly, which is why most attempts fail. A certificate that holds for every writer needs a single door **and** a rule without such lessons; that is a property of the rule, to be proved.

**Limits.** Heuristic cheaters: "not found" is not impossibility (in the stronger search, 494 certified writers have no second-door verdict). Single-door lessons are unrestricted; restricting them to the training examples would only make cheating harder.

## Reading

- **Three regimes.**
  - With a small vocabulary, every sampled writer is deniable: a certified forgery was found, often trivially (an example with no feature, or a twin).
  - With a rich vocabulary (2,000 words or more), every non-trivial writer is undeniable by the 0/1 test: a counting bound or an infeasible count condition certifies that no one-epoch forgery exists (for any-sequence forgeries, see "Soundness of the undeniable verdicts"). Rare words make each example's contribution unique.
  - In between (300 to 1,000 words), most cases are undecided: neither an integer-programming solver nor a SAT solver settles the count condition in the time given.
- **Solver cost peaks between the regimes.** The median time on the count condition is 0.1–0.2 s up to 200 words, 27.6 s at 300, ≥ 60 s at 500 and 1,000, and 0.06–0.08 s from 2,000 words on. This is the profile of a phase transition, as for the natural keys of `natural/`.
- **Cost grows with size at a fixed ratio.** With 10 % as many words as messages, the median time goes from 0.03 s (1,000 messages) to 5 s (2,000) to the 60 s limit (3,000 and 4,000), where the longer runs took 525 s, 592 s, or more than 1,200 s.
- **What this does and does not show.**
  - Certified verdicts (T0, T1, D1, U0, U1) are exact, each for its own notion: D1 for any-sequence forgeries, U0 and U1 for one-epoch forgeries.
  - Undecided verdicts are solver failures within the limits given, not proofs of hardness.
  - The count condition is only necessary, and only for one-epoch forgeries. An undecided count condition blocks both sides: the forger needs a solution, and the audit needs a proof that none exists.
  - No one-epoch certificate (D2) beyond the trivial ones was found; the deniable cases are certified in Thudi et al.'s any-sequence sense.

## Limits

- Three datasets, three seeds, 15 to 20 writers per point, one epoch, learning rate 1, no bias, no regularisation.
- Ordering is heuristic (QO cases may be deniable).
- Time limits are 60 s (HiGHS, longer for four cases) and 300 s (CaDiCaL).
- The undeniable verdicts (U0, U1) rest on counts in {0, 1}: they hold for one-epoch forgeries; for any-sequence forgeries with labels ±1 they await a recheck of the integer system with Farkas certificates (section "Soundness of the undeniable verdicts").
- These verdicts concern a forger who acts after training. A forger who plans the run is measured in [`../protocol/`](../protocol/README.md).

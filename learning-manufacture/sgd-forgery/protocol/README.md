# Threat model of an exact SGD audit, and a measured protocol

**Question.** The hardness results for exact audits of hinge-loss SGD (`lean/HingeSGD.lean`, `lean/MinibatchSGD.lean`, `lean/Pegasos.lean`, and the measured band of [`../sms/`](../sms/results.md)) concern a forger who acts **after the fact**: the honest run is fixed, and the forger must find another history without an example e that reaches the same weights (a second preimage). A forger who **plans** the run before training plays a different game: it may pick the two runs together (a collision). This folder measures that game under three rules for the order of presentation, and derives a protocol from the measurements.

Every success reported here is an exact forgery checked by integer replay, and every stored certificate was re-verified by an independent pure-Python replay ([`results/verification.txt`](results/verification.txt)).

## Setting

- **Model.** The synthetic model of `../sms/forgery_sms.py`: n examples, each with s = 5 active binary features out of k, labels from a random linear teacher; rows are drawn until n distinct (features, label) pairs exist (`plant.data`). Hinge-loss SGD, batch size 1, learning rate 1, no bias, weights start at 0; an example updates when y·⟨w, x⟩ < 1 and then adds u = y·x.
- **Instances.** n = 300 and k = 45, 60, 75, 105 (k/u ≈ 0.55, –, 0.77, 0.91 on seed 1, where u is the number of honest updates), seeds 1–3: the band where the after-the-fact game is undecided for HiGHS (`../sms/`, section "A critical density": 24 of 24 writers undecided at n = 300, s = 5, k = 75 and 105). The random-order runs add n = 50 to 1,200.
- **Forgery for e.** A run in which e updates and a run without e that end at identical weights. Which runs are admissible is fixed by the threat model.

## Threat models

| Axis | Options |
|---|---|
| When the forger acts | **after the fact**: sees the data and the final weights; the honest run is fixed. **Planned**: chooses the run before training. In **model B** the data are given; in **model A** the forger may also add rows to the training data (labels consistent with the teacher). |
| Who fixes the order | **free**: any admissible history is accepted. **Trainer-committed**: the trainer commits to one order before training; the audit replays that order without e. **Public random**: the data are committed first, then one order is drawn from public randomness that the trainer does not control; the audit replays it with and without e. |
| Admissible histories | **any sequence** (Thudi et al.): presentations of examples of the data without e, repetitions allowed. **Single epoch**: each example presented at most once. |

What the Lean package already says about the planned game:
- a forgery gives an integer vector z with Σ zᵢuᵢ = 0 and z_e ≠ 0 (`forgery_gives_short_kernel_vector`, `ForgerySIS.lean`);
- in a single epoch each example updates 0 or 1 times, whatever the guard (`single_pass_nodup`), and a forgery is a 0/1 subset relation: S ∋ e and S′ ∌ e with Σ_S u = Σ_{S′} u (`committed_forgery_subset`, `ZeroPort.lean`).

A planning forger therefore needs a relation z ∈ {−1, 0, 1}ⁿ through e, and orders in which its two halves update.

## 1. Free order: planned forgeries

**Construction.** Lattice reduction of the embedding (eᵢ | 1000·uᵢ) gives short kernel vectors of the update matrix (`kergen.py`, using `../sms/latred.c`: LLL, or BKZ-20 without pruning). For a {−1, 0, 1} relation z through e, let S₁ = {z = +1} ∋ e and S₂ = {z = −1}. If o₁ orders S₁ and o₂ orders S₂ so that every member updates after a common prefix p, then
- R₁ = p + o₁ + c is a full epoch over all the data, in which e updates;
- R₂ = p + o₂ + c never presents e;

and both end at the same weights for every continuation c, because the learner is deterministic and both reach the same weights after the prefixes. R₂ is an any-sequence history: S₂ appears in o₂ and again in c.

**Results** (n = 300, s = 5; "covered" = examples that lie in the support of some candidate relation; every planted forgery certified by exact replay).

| k | reduction | reduced {−1,0,1} vectors only (`kerlat.py`): covered → planted | plus sums and differences of two reduced vectors (`realise.py`): covered → planted, seeds 1 / 2 / 3 |
|---|---|---|---|
| 45 | LLL | seed 1: 184 → **131** of 300 | 294 → 238, 286 → 151, 280 → 179 |
| 60 | BKZ-20 | seed 1: 235 → **198** of 300 | 297 → 273, 276 → 96, 285 → 131 |
| 75 | BKZ-20 | 161 → 78, 158 → 0, 165 → 2 | 182 → **105**, 170 → **0**, 197 → **2** |
| 105 | BKZ-20 | 70 → 0 (seeds 2, 3: no {−1,0,1} vector) | 70 → 0 |

- On the same k = 75, seed 1 instance, the after-the-fact 0/1 count condition is undecided for 4 of 4 sampled writers (`after.py`, HiGHS, 60 s).
- **The planted forgeries use repetitions.** At k = 75, seed 1, R₂ makes some example update twice in 104 of the 105 plants (444 examples updating twice in total). With R₂ restricted to one epoch over the data without e, `kerlat.py` planted 6 (k = 45), 2 (k = 60) and 0 (k = 75) examples.
- Direct planting by integer programming (`plant.py`, a ±1 relation through e as an integer program, HiGHS 60 s) found no relation for 4 of 4 targets at k = 45, 75, 105 and 150. Lattice reduction is what finds the relations.

**Steering the prefix** (`energy.py`, `steer.py`, `peel.py`; k = 75, BKZ-20). Along any order in which every member of a set S updates from w₀, Σ ⟨w_before, u⟩ = ⟨w₀, T⟩ + E(S), with T = Σ_S u and E(S) = Σ_{i<j∈S} ⟨uᵢ, uⱼ⟩. Each term is ≤ 0 (integer weights, threshold 1), so ⟨w₀, T⟩ + E(S) ≤ 0 is necessary for S to be orderable, and it is linear in w₀. A common prefix of examples outside the support with ⟨u, T⟩ < 0 lowers it for both halves at once.

| seed | relations with both halves E ≤ 0 | planted relations (first 40), w₀ = 0 → steered | examples deniable on demand, w₀ = 0 → steered |
|---|---|---|---|
| 1 | 54 of 72 | 21 → 30 | 144 → **154** of 300 |
| 2 | 4 of 49 | 0 → 10 | 0 → **137** of 300 |
| 3 | 31 of 95 | 2 → 17 | 69 → **133** of 300 |

Every steered success is certified as above (R₁ a full epoch in which e updates, R₂ without e, equal weights). With signed examples, greedy peeling is not confluent: on 800 random sets, 31 orderable sets were missed by 30 random greedy peelings, against 0 for unsigned data (`peel.py`).

**Reading.** With a free order, a planning forger can make 44–51 % of the examples deniable on demand on each of three instances at k/u ≈ 0.77, where the after-the-fact search is undecided. The obstacle left is the lattice: at k = 105 a single {−1, 0, 1} vector was found on one seed out of three, and nothing was planted.

## 2. Trainer-committed order

Under commitment the accepted history after removing e is the committed order without e. A forgery is one permutation π of all the data in which e updates and replay(π) = replay(π without e). After e, the difference d of the two runs starts at u_e; a step that updates in one run only adds or subtracts its u; d must return to 0. So z is a {−1, 0, 1} kernel vector through e, and both halves must interleave in **one** order, each member silent in the other run when it is presented (`commit.py`, exact depth-first search over interleavings).

- **Model A** (the forger adds rows and chooses the order): three crafted rows p, q₁, q₂ with labels y_e (x_p disjoint from x_e, q₁ = 3 features of e and 2 of p, q₂ the other five, so u_e + u_p = u_{q₁} + u_{q₂}) and π = [e, q₁, p, q₂] + rest give a committed forgery for **300 of 300** targets on each of the 12 instances (`commit_model_a.py`). Commitment gives no protection in model A.
- **Model B** (data given): genuine forgeries remain. Counts are lower bounds and depend strongly on search effort (compare the two effort levels).

| instance (k, seed) | default effort: committed / covered | free order, same candidates | high effort, same 60 sampled examples: committed | free order |
|---|---|---|---|---|
| 45, 1 | 4 / 294 | 238 | 39 | 53 |
| 45, 2 | 0 / 286 | 151 | 16 | 29 |
| 45, 3 | 6 / 280 | 179 | 27 | 43 |
| 60, 1 | 16 / 297 | 273 | 50 | 54 |
| 60, 2 | 1 / 276 | 96 | 4 | 19 |
| 60, 3 | 1 / 285 | 131 | 11 | 28 |
| 75, 1 | 1 / 182 | 105 | 11 | 33 |
| 75, 2 | 0 / 170 | 0 | 0 | 0 |
| 75, 3 | 0 / 197 | 2 | 2 | 1 |
| 105, 1 | 0 / 70 | 0 | 0 | 0 |

- With energy steering under commitment (`commit_steer.py`, first 40 relations), 67, 27 and 53 of 300 examples are deniable on seeds 1–3 (154, 137 and 133 with a free order).
- All 385 committed certificates use a nonempty common prefix (length 1–47, median 5); supports 14–60 (median 40). A direct search without the lattice (`commit_direct.py`) found 0 of 20.
- Silencing e (a same-label neighbour presented first) is possible for 300 of 300 targets, but then e has no effect on the weights: that is an honest outcome, not a forgery.

Details and raw outputs: [`results/committed.txt`](results/committed.txt).

## 3. Public random order, drawn after the data are committed

The data are committed, then one uniform permutation π is drawn from public randomness. A forgery for e is a draw in which e updates and replay(π) = replay(π without e) (`mc.c`, C Monte Carlo; `random_model_a.py` for crafted rows; `mc2.c` for several epochs).

**Model B, one draw** ([`results/random_order_b.tsv`](results/random_order_b.tsv); all 300 targets at n = 300 and 10⁵ draws per target; otherwise 100 targets, or all 50 with 2 × 10⁵ draws at n = 50). e updates in 26–36 % of draws at n = 300; otherwise e is silent and removing it changes nothing.

| n | k | draws in which e updates | forgeries | per updating draw |
|---|---|---|---|---|
| 50 | 10 | 8.6 × 10⁶ | 27,264 | 3.2 × 10⁻³ |
| 100 | 20 | 9.1 × 10⁶ | 280 | 3.1 × 10⁻⁵ |
| 150 | 30 | 9.1 × 10⁶ | 61 | 6.7 × 10⁻⁶ |
| 300 | 45, 60, 75, 105 | 1.08 × 10⁸ | **2** (k = 45, seed 2, targets 25 and 242) | 1.8 × 10⁻⁸ |
| 300 | 60 | 2.6 × 10⁷ | 0 | < 1.2 × 10⁻⁷ (95 %) |
| 600 | 120 | 9.5 × 10⁶ | 0 | < 3.1 × 10⁻⁷ |
| 1,200 | 240 | 9.4 × 10⁶ | 0 | < 3.2 × 10⁻⁷ |

- At k = n/5 the rate falls by more than four orders of magnitude from n = 50 to n = 300; the local exponents are about 6.7 (n = 50 → 100), 3.8 (100 → 150) and more than 5.8 (150 → 300). This is consistent with a faster-than-polynomial decrease, but three sizes with hits do not separate it from a steep power law. Beyond n = 300 there are only upper bounds.
- At fixed k = 60: 0 forgeries at n = 50, 100, 150, 300 and 1,200; 2 at n = 600 (seed 2).

**Model A, one draw** (n = 300, 12 instances, 30 targets × 2 × 10⁴ draws each; [`results/random_order_a.tsv`](results/random_order_a.tsv)). The forger adds rows for one target before the data are committed.

| rows added | exact duplicates | P(e silent) | forgery per draw (instance means) | best of 1,000 draws |
|---|---|---|---|---|
| 1 exact copy of e | yes | 0.73–0.79 | 1.0–2.6 × 10⁻² | 0.93–1.00 |
| 5 copies of e | yes | 0.82–0.88 | 2.5–4.2 × 10⁻² | 0.995–1.00 |
| one 3-row gadget (p, q₁, q₂) | no | 0.71–0.78 | 3 × 10⁻⁶ – 1.1 × 10⁻⁴ | 0.003–0.098 |
| 10 copies of one gadget | yes | 0.80–0.88 | 3.6 × 10⁻⁴ – 1.8 × 10⁻³ | 0.28–0.71 |
| 30 copies of one gadget | yes | 0.85–0.91 | 1.0–2.0 × 10⁻³ | 0.55–0.83 |
| 5 distinct gadgets (15 rows) | no | 0.80–0.87 | 2.8 × 10⁻⁵ – 1.6 × 10⁻⁴ | 0.027–0.143 |
| 10 distinct gadgets (30 rows) | no | 0.86–0.93 | 2.5 × 10⁻⁵ – 9.2 × 10⁻⁵ | 0.025–0.085 |
| 3 distinct 6-row gadgets (15 rows) | no | 0.74–0.83 | 0 in 7.2 × 10⁶ draws | 0 |

- A copy of e leaves e's content in the data, so "removing e" removes nothing informational; with exact duplicates banned, the highest instance mean is 1.6 × 10⁻⁴ per draw, and about 250, 470 and 340 forgeries occurred in 7.2 × 10⁶ draws for one gadget, 5 and 10 distinct gadgets. Other arrangements (one p with 10 splits, 30 distinct gadgets) gave 1.2 × 10⁻⁵ and 1.0 × 10⁻⁵ on one instance.
- **Grinding.** If the trainer can draw R orders and keep a favourable one, the success probability is close to 1 − (1 − p)^R: at R = 1,000 it reaches 0.003–0.14 with legal gadgets and 0.93–1.00 with a copy of e. The protocol therefore allows **one** draw, fixed by randomness revealed after the commitment.
- Scaling of 10 distinct gadgets (mean per draw over 3 seeds, one epoch): at k = n/5, 4.9 × 10⁻⁵ (n = 150), 3.5 × 10⁻⁵ (300), 3.8 × 10⁻⁵ (600), 2.6 × 10⁻⁵ (1,200), roughly flat; at k = 60, 1.1 × 10⁻⁴ (150), 3.5 × 10⁻⁵ (300), 1.0 × 10⁻⁵ (600), 1.0 × 10⁻⁶ (1,200).

**Several epochs and repeated audits do not compound** (per-draw forgery rate, n = 300, range of instance means).

| rows added | 1 epoch | 2 epochs | 5 epochs | 3 independent one-epoch audits |
|---|---|---|---|---|
| one 3-row gadget | 3 × 10⁻⁶ – 1.1 × 10⁻⁴ | 7 × 10⁻⁶ – 1.3 × 10⁻⁴ | 5 × 10⁻⁶ – 1.6 × 10⁻⁴ | 2.3 × 10⁻⁵ (one instance) |
| 5 distinct gadgets | 2.8 × 10⁻⁵ – 1.6 × 10⁻⁴ | 3.0 × 10⁻⁵ – 1.7 × 10⁻⁴ | 3.7 × 10⁻⁵ – 2.7 × 10⁻⁴ | – |
| 10 distinct gadgets | 2.5 × 10⁻⁵ – 9.2 × 10⁻⁵ | 3.2 × 10⁻⁵ – 1.3 × 10⁻⁴ | 4.5 × 10⁻⁵ – 1.9 × 10⁻⁴ | 5.2 × 10⁻⁵ – 2.2 × 10⁻⁴ |
| 30 copies of one gadget (duplicates) | 1.0 – 2.0 × 10⁻³ | 1.0 – 1.9 × 10⁻³ | 0.9 – 1.9 × 10⁻³ | 2.2 – 4.8 × 10⁻³ |
| 3 distinct 6-row gadgets | 0 in 7.2 × 10⁶ | 0 in 7.2 × 10⁶ | 2 in 7.2 × 10⁶ | – |

The rate does not fall like p^E; it stays flat or rises slightly. The mechanism, measured on the verified multi-epoch forgeries ([`results/epochs.txt`](results/epochs.txt), `epochs.py`): on datasets without duplicates, 2,081 of 2,412 have identical weights in both runs at the end of epoch 1 and at the end of every later epoch, and in 1,812 of them e updates in epoch 1 only (with duplicates: 4,143 and 4,047 of 4,219). Once the two runs coincide after the epoch in which the cancellation happens, every later epoch presents the same examples to the same weights in both runs, and e itself, now fitted (margin ≥ 1), stays silent. A further epoch therefore mostly re-tests the same event: in most multi-epoch forgeries, the audit passes because a cancellation happened in epoch 1. Independent audits, each a fresh one-epoch replay from w = 0, pass whenever e is silent or cancelled in each of them; since silence is frequent (P ≈ 0.7–0.9) the pass rate grows with the number of audits.

## 4. Detecting gadgets in the committed data

Every crafted forgery above rests on a short relation among the committed rows. The **4-row relation test** counts pairs of pairs with u_a + u_b = u_c + u_d among distinct rows (`detect.py`, O(n²) pair sums; the target e is not needed). A dataset is flagged when the count is positive. Results: [`results/detection.txt`](results/detection.txt).

- **Crafted datasets** (n = 300, 12 instances × 30 targets per strategy): every dataset built with 3-row gadgets and no duplicates is flagged, 1,440 of 1,440 (one gadget, 5 and 10 distinct gadgets, one p with 10 splits; 360 each), and e lies in a flagged relation in all of them.
- **Honest synthetic data** (20 seeds per row): 0 of 20 flagged at n = 300 (k = 60, 75, 105), n = 600 (k = 120), n = 1,200 (k = 240) and n = 150 (k = 60). Many false positives on small or dense data: 20 of 20 (n = 50, k = 10), 19 of 20 (n = 100, k = 20), 9 of 20 (n = 150, k = 30), 15 of 20 (n = 1,200, k = 60); 1 of 20 at n = 300, k = 45 and at n = 600, k = 60.
- **6-row gadgets** (u_e + u_{p₁} + u_{p₂} = u_{q₁} + u_{q₂} + u_{q₃}) evade the 4-row test (0 of 360 flagged) but forged 0 times in 7.2 × 10⁶ one-epoch draws (table above). The 6-row test (`detect.py --d6`) counts 3–6 relations on 4 such datasets, against 0 and 0 on honest data at n = 300, k = 105, 2 and 1 at k = 45, and 5 and 8 at n = 150, k = 30.
- **Untested on real data.** No real feature matrix was tested. Real text has near-duplicates and shared phrasing (`../sms/results.md`), so the false-positive rate there is unknown.

## 5. The protocol, and what it achieves

1. **Commit the data** (for example by a hash) before the order is known.
2. **Ban exact duplicates** (same features and label).
3. **Run the relation test** on the committed data; a flagged dataset is not accepted for an exact audit.
4. **Draw one order** from public randomness revealed after the commitment. No re-draw.
5. **Train one epoch** in that order and publish the weights.
6. **Audit the removal of e** by replaying exactly the committed data without e in the same order, and comparing the weights bit for bit.

In one epoch over a fixed order, a forgery is a 0/1 subset relation (`committed_forgery_subset`), and the audit is a replay: no hardness assumption is used.

| Forger | Free order | Trainer-committed order | Protocol |
|---|---|---|---|
| after the fact, data given | the measured band of `../sms/`: undecided for exact solvers, not a proof of hardness | replay; the forger must cancel e inside the committed order | replay, as for a committed order, with an order the forger did not choose |
| planned, data given (model B) | 0–273 examples of ~300 per instance at k/u ≈ 0.55–0.77; 44–51 % with steering at k = 75 | 0–50 of 60 sampled (lower bounds); 27–67 of 300 with steering | 2 forgeries in 1.08 × 10⁸ updating draws at n = 300; 0 at n = 600 and 1,200 at k = n/5 (bounds about 3 × 10⁻⁷) |
| planned, adds rows (model A) | 300 of 300 | 300 of 300 with 3 rows | copies of e banned; every 3-row gadget dataset flagged (1,440 of 1,440); 6-row gadgets pass the test and forged 0 times in 7.2 × 10⁶ draws (2 at 5 epochs) |
| trainer re-draws the order R times | – | – | success ≈ R·p: excluded by step 4 |

**Not covered.** Real data (relation-test false positives unknown); learners other than hinge SGD with binary features; gadgets of 8 rows or more and relations that are not gadgets of the forms tested; a forger who influences the public randomness; minibatches. The protocol needs the data for the replay, unlike the zero-port check (`../../OVERVIEW.md`, section 6), which reads only the ports of the lesson.

## Files and how to run

Run every script from this folder (`python3 -I script.py ...`). Build the C programs once:

```sh
cc -O2 -o latred ../sms/latred.c -lm      # LLL / BKZ of ../sms/
cc -O2 -o mc mc.c && cc -O2 -o mc2 mc2.c
```

| File | Content |
|---|---|
| `plant.py` | shared model (`data`, `sim`, kernel loading, candidate relations) and direct planting by integer programming |
| `kergen.py` | reduced kernel vectors of the update matrix → `kernels/` (stored: k = 45 LLL, k = 60, 75, 105 BKZ-20, seeds 1–3) |
| `kerlat.py`, `realise.py`, `after.py` | free-order planting; the after-the-fact count condition on the same instances |
| `energy.py`, `steer.py`, `peel.py` | energy bound, steered planting, confluence of peeling |
| `commit.py`, `commit_model_a.py`, `commit_direct.py`, `commit_steer.py` | committed order: lattice-guided search, model A, direct search, steering |
| `gen.py`, `mc.c`, `mc2.c`, `random_model_a.py`, `summarize_random.py` | public random order: instances, Monte Carlo (one epoch; several epochs or audits), crafted rows, tables |
| `detect.py` | 4-row and 6-row relation tests |
| `epochs.py` | why several epochs do not compound |
| `verify_committed.py`, `verify_random.py`, `verify_random_epochs.py` | independent replays of the certificates |
| `counterexample.py`, `repeat_census.py`, `repeat_scale.py` | the 0/1 count condition under repetitions (see `../sms/results.md`, "Soundness of the undeniable verdicts") |
| `certificates/` | the 385 committed-order forgeries and the two model-B random-order forgeries at n = 300 |
| `results/` | raw outputs and tables of every run quoted here |

Examples of the measured runs:

```sh
python3 -I kergen.py 300 75 5 1 20 && python3 -I realise.py 300 75 5 1 20        # 105 planted
python3 -I kerlat.py 300 45 5 1 0                                               # 131 planted
python3 -I steer.py 2 3000 40
python3 -I commit.py 300 60 5 1 20                                              # default effort
TGT=60 NZ=8 NPREF=12 PMIN=3 PMAX=40 TAG=_eff python3 -I commit.py 300 60 5 1 20  # high effort
python3 -I commit_model_a.py 300 75 5 1
python3 -I gen.py 300 45 5 2 b.in && ./mc 100000 2045 20 bdump_300_45_2.txt < b.in > bout_300_45_2.txt
python3 -I random_model_a.py 300 60 1 gadf 10 30 20000 5 0                      # 10 gadgets, 5 epochs
python3 -I detect.py honest 300 60 1
python3 -I verify_committed.py certificates/committed/*.gz
```

Bulk Monte Carlo dumps are not stored (each line carries its dataset); the scripts regenerate them with fixed seeds.

## Limits

- Synthetic data only, n ≤ 1,200, s = 5, 3 seeds per point; 30 targets per instance for crafted rows.
- Search counts (free and committed order) are lower bounds; the planting heuristics are not exhaustive.
- Random-order rates of 0 are upper bounds at 95 % confidence, not proofs.
- The relation test was tested against the gadget families listed, not against an adaptive forger who knows the test and searches for relations of other shapes.

# Kernel-R-Unforgeable-Learning

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**Can a trained model's history be forged?** Could the same weights have been produced without a given training example? This is what an audit of machine unlearning, or a proof-of-learning, has to decide.

> For learners whose updates are discrete and stop on success, the answer has three layers.
> - **Worst case.** Deciding it exactly is NP-complete. This covers kernel-R's analog cell, Rosenblatt's perceptron, and SGD on the hinge loss with minibatches, a bias, or L2 regularisation as in Pegasos.
> - **Lattices.** Any forgery is a short vector of the lattice of update vectors: a solution of SIS, the problem behind post-quantum lattice cryptography. On real data these lattices are measurably easier than cryptographic ones, so this is not a hardness guarantee.
> - **Random and real data.** Audits change regime near **one feature per update**. Below it, forgeries exist; above it, their absence is certified in seconds. In between, integer programming, SAT and lattice reduction all fail, and the cost grows with the data.
>
> Every theorem is checked in Lean 4.

**"Forge"** here means producing *some* admissible training history that reaches the public state *exactly*. Recovering the one that was lived is a weaker goal. Approximate forgeries are a different question, discussed [below](#related-work).

This repository grew out of [kernel-R](https://github.com/HevisNico/kernel-R), a small analog learning cell whose final memory can be computed before the run. Its starting point is the dichotomy of [section 6](#6-the-origin-predictable-before-the-run-or-untraceable-after-it): a learning system is either predictable before the run or untraceable after it, never both. The results below carry that dichotomy from the cell to standard machine learning.

## Main results

| Result | Where | Status |
|---|---|---|
| A guarded learner's lived order is a degeneracy order: a writer set is lived iff its co-port multigraph is (t − 1)-degenerate | `OrderDegeneracy.lean` | Lean |
| With 2-port lessons, the order alone makes the past NP-hard (Hamiltonian path), while the per-port constraint is in P | `OrderHamilton.lean` | Lean |
| Deciding whether a lesson is *deniable* is NP-complete, even when an honest history is given; without the guard it is a count | `Deniability.lean` | Lean |
| Rosenblatt's perceptron is the guarded learner on positive examples; at threshold 1 it converges in one pass | `Perceptron.lean` | Lean |
| SGD on the hinge loss is the guarded learner with threshold ⌈1/η⌉; exact feasibility without an example is NP-complete, also in Thudi et al.'s any-sequence sense | `HingeSGD.lean` | Lean |
| The same for minibatch SGD, for every batch size, learning rate and feature value | `MinibatchSGD.lean` | Lean |
| The same with a bias input, and for Pegasos (L2 regularisation, η_t = 1/(λt)), whose weights are an order-free average | `BiasSGD.lean`, `Pegasos.lean` | Lean |
| A forgery of any run whose steps add fixed update vectors, with weights in any ring such as ZMod 2^B, yields a short nonzero vector of the update lattice (SIS) | `ForgerySIS.lean` | Lean |
| A lesson with a port at 0 was never written, whatever the history, even with direct writes that only raise gains. The owner of a lesson checks unlearning by reading its ports, without the rest of the data; a private tag port makes the check always conclude after an honest unlearning | `OwnerCheck.lean`, `natural/private_check.py` | Lean; checked |
| Real update vectors are not uniform modulo q: lattice reduction finds vectors about 8 times shorter (median) than for uniform matrices, so SIS hardness does not carry over to real training | `sgd-forgery/gradients/` | checked; kill test fired |
| On three text datasets and three seeds, exact deniability has three regimes: deniable, undecided, certified undeniable | `sgd-forgery/sms/` | checked |
| The transition sits near one feature per update; a first-moment count predicts it; the hard band resists integer programming, SAT and LLL/BKZ, and widens with n | `sgd-forgery/sms/` | checked |
| The original dichotomy, its Goldreich equivalence, and lower bounds against proof systems | [section 6](#6-the-origin-predictable-before-the-run-or-untraceable-after-it) | Lean |

## 1. What "forging" means

**Setting.** A learning rule, a public training set (the curriculum), and its admissible histories: the orders, or sequences of batches, in which examples are presented. Running a history gives a final state, for example the weights. The honest trainer lives one history; its final state is public.

| Notion | Definition |
|---|---|
| **Forgery** | any admissible history that reaches the public state exactly |
| **Deniable example** | the public state has a lived past without that example: an audit cannot prove the example was used |
| **Feasible** (Thudi et al.) | some sequence of examples of a dataset, repetitions allowed, produces the state |
| **Unforgeable** | no efficient adversary outputs a forgery, except with negligible probability |
| **Exact** | equal weights, in exact or fixed-point arithmetic, where addition is associative, as Baluta et al. require |

In machine-learning terms, a forgery without an example *x* is a proof-of-unlearning that never touched *x*, or a spoofed proof-of-learning.

## 2. From kernel-R's cell to SGD

kernel-R's rule has three ingredients:
- **a silence guard:** a cell that fires writes nothing;
- **forward-only writes;**
- **whole doses.**

The same three ingredients appear in standard learners:

| kernel-R | Perceptron | SGD on the hinge loss |
|---|---|---|
| silence guard | no update on a correct prediction | zero gradient when the margin is met (the flat part of the loss) |
| whole doses | +1 per active input | constant learning rate, binary features |
| threshold t | θ | ⌈1/η⌉ (with minibatches, ⌈b/(η·a²)⌉) |

The bridges are exact theorems (`prun_positive`, `hrun_positive`, `hbrun_positive`). On positive examples, the weights are a fixed multiple of the guarded learner's state, for every order. The bias version and Pegasos are proved separately; for Pegasos, `pegasos_invariant` shows that weight decay with η_t = 1/(λt) makes T·w the sum of all updates, whatever their order.

## 3. Worst case: exact audits are NP-complete

- **Lived pasts** (`lived_iff`). A writer set is lived iff its counts match, the non-writers are blocked, and its co-port multigraph is (t − 1)-degenerate. Greedy peeling decides the last condition (`peel_exact`). At t = 1 this is an exact cover.
- **The order alone creates hardness** (`twoPort_lived_iff_hamPath`). With 2-port lessons at t = 2, a state has a lived past iff a graph has a Hamiltonian s–t path. The per-port constraint is a degree factor, which is in P, and t = 1 is a perfect matching, also in P.
- **Deniability** (`deniable_witness_iff_exactCover`). Even when an honest history is given, deciding whether an example could have been left out is X3C.
- **SGD** (`hinge_deniable_witness_iff_exactCover`, `hinge_minibatch_pads_iff_exactCover`, `hinge_minibatch_uniform_iff_exactCover`, `hinge_bias_uniform_iff_exactCover`, `pegasos_pads_iff_exactCover`, `pegasos_uniform_iff_exactCover`). Exact feasibility of hinge-SGD weights without an example is NP-complete for every learning rate, batch size and feature value. This holds with a bias and with L2 regularisation (Pegasos), and with or without featureless padding examples.

## 4. Forgery and lattices: SIS

`forgery_gives_short_kernel_vector`. Take any run whose steps add fixed update vectors u_i, selected by any rule, with weights in any commutative ring; ZMod 2^B is fixed-point arithmetic. If an honest run in which *e* updates and a forged run that never presents *e* end at the same weights, then the difference of their update counts is a nonzero integer vector *z* with Σ z_i·u_i = 0 and small entries.

A forger therefore solves SIS for the matrix of update vectors. When those vectors are uniformly random modulo q, SIS is as hard on average as standard lattice problems are in the worst case (Ajtai 1996; Micciancio–Regev 2007; Gentry–Peikert–Vaikuntanathan 2008; Micciancio–Peikert 2013 for q = 2^B). The reduction is proved. The hypothesis that real update vectors behave like uniform ones was tested and fails ([`sgd-forgery/gradients/`](learning-manufacture/sgd-forgery/gradients/results.md)):
- fixed-point updates are small next to the weight range, so they are far from uniform modulo q;
- on two real datasets, for a linear model and a small network, LLL and BKZ find vectors about 8 times shorter (median) in their lattices than in uniform ones.

The SIS link therefore says what a forger must solve, but gives no hardness guarantee for real training. It does not make forging easy either: a short lattice vector is a forgery only if it splits into two admissible runs.

## 5. Real and random data: a critical density

**Real data** (`sgd-forgery/sms/`). Hinge SGD, learning rate 1, binary bag of words restricted to the k most frequent words. For each sampled example that updated, the protocol tries two things: decide whether a subset of the other examples has the same Σ y·x (integer programming, cross-checked with SAT), and build a certified forgery by exact simulation.

| Dataset | Small vocabulary: deniable | Middle band: undecided | Full vocabulary: undeniable |
|---|---|---|---|
| SMS Spam Collection (5,171 messages) | 50 of 50 | 41 of 50 (500 words) | 50 of 50 |
| YouTube Spam Collection (1,760 comments) | 44 of 45 | 31 of 45 (300 words) | 41 of 45 |
| Sentiment Labelled Sentences (2,983 sentences) | 45 of 45 | 45 of 45 (600 words) | 44 of 45 |

The median solver time reaches the 60 s limit in the middle band of every dataset, against 0.02–0.2 s at both ends. On SMS, at a fixed ratio of words to messages, it grows from 0.03 s (1,000 messages) to 5 s (2,000) to more than 60 s (3,000); with 1,200 s, two of four cases were solved, in 525 s and 592 s.

**Why one feature per update.** With hinge or perceptron losses, the weights are a subset sum of the data, so an audit is a multidimensional subset-sum problem. A first-moment count of forgeries (`first_moment.py`) predicts the edge on synthetic data. Where the edge can be measured, it lies at 1.17–1.19 times the prediction; elsewhere the prediction falls inside the observed bracket in 4 of 5 cases. In features per update (k/u) the edge sits near 1 whatever the sparsity. The hard band widens with n: for 5 active features and n = 600 it covers k/n from 0.15 to 0.5 (96 of 96 cases undecided). Real data fit the same frame, with the edge at k/u ≈ 1.6–1.9.

**Kill test: lattice reduction.** LLL and BKZ-10/20 were written here (`latred.c`). Calibrated on planted instances, they solve low-density cases (24 of 24 at k/N = 1) and fail at high density, as expected. On 192 attacked writers they found 5 forgeries, all on instances integer programming had already solved, and **none of the 58 instances it left undecided**.

| Regime | Forgeries | What decides it |
|---|---|---|
| k/u well below 1 | exist | found by integer programming, often trivially |
| k/u near 1 | exist below the edge, absent above it | nothing tried decides it within the limits: integer programming, SAT, LLL/BKZ |
| k/u above about 2 | absent | certified in seconds: a counting bound or an infeasible integer program |

"Undecided" is a solver failure within stated limits, not a proof of hardness. The worst-case statements of sections 3 and 4 are the proved part.

## 6. The origin: predictable before the run, or untraceable after it

> In a learning system, a final state that can be computed before the run and a past that cannot be traced back exclude each other. Competition decides at the level of systems, exactly: a system can hide a past if and only if one of its lessons moves a reachable state, and on any curriculum two different finals require two competing lessons. Without competition, the final state is a closed formula of the curriculum. With it, recovering the lived history is NP-complete in the worst case, and on average exactly as hard as inverting a one-way function.

| Claim | Proved in Lean | Checked | Not done |
|---|---|---|---|
| Without competition the final state is a formula; with it a secret past is possible | every deterministic system (`Universal.lean`, `Headline.lean`) | | |
| A system can carry every one-way function iff a lesson moves a reachable state | every deterministic system (`owfComplete_iff_moves`); linear-size compiler | | polynomial running time of encoder and extractor as a theorem |
| The dichotomy relativizes | every oracle (`dichotomy_relativizes`) | | |
| Recovering a lived past is NP-complete | one guarded cell (`oneCell_lived_iff_exactCover`); native networks through the gadget | | |
| Average-case hardness = existence of one-way functions | both directions, explicit maps | | |
| Recovering a history = inverting Goldreich's function | idealised network and native-cell gadget (`GoldKey.lean`, `NativeGadget.lean`) | | |
| The native cell realises the discrete system (bridges M1–M5) | ±0.3 % box; M5 for lives of the honest shape, from a decidable timing certificate, proved for the race, `U'`, `U` and detector cells (`netCertB_of_upper`) | bridges hold to ±7.76 % in simulation; the tree-node and readout part of the certificate passes on 352 lives | that part in Lean; Lean certificates for wide boxes; lives outside the honest shape |
| An interface admits only honest-shape histories: every presentation of lines ends at `post(f(x))` or fails the public check | discrete model, atomic cells (`iface_post_or_fail`, `iface_keys_iff_preimage`, `NativeInterface.lean`) | | an interface built from native cells; its timed version |
| Lower bounds for certificates of non-forgeability | resolution exp(Ω(n)); tree-like Res(⊕) 2^Ω(n); polynomial calculus degree Ω(n); general Res(⊕) assuming Pang's relation | parity-aware solvers exponential on MAJ5∘XOR₃ | Pang's relation in Lean |

The adversary model for the physical cell (full read, limited read, curriculum lessons only, arbitrary lessons, physical control), the native bridges and the tolerance boxes are detailed in [`RESULTS.md`](learning-manufacture/RESULTS.md), [`lean-native/`](learning-manufacture/lean-native/README.md) and [`PAPER.md`](PAPER.md). `PAPER.md` covers this section; the results of sections 2–5 are written up in `RESULTS.md`.

## Related work

- **Thudi, Jia, Shumailov and Papernot** (USENIX Security 2022) define forging maps and feasibility, and show that *approximate* forgeries exist for minibatch SGD with large batches. Here forgeries are exact, and exact feasibility is NP-complete for every batch size.
- **Baluta, Nikolić, Jain, Aggarwal and Saxena** (CCS 2023) prove that single SGD steps of deep networks are exactly unforgeable in fixed point when there are more parameters than examples. They leave open whole traces and final models, the regime with more examples than parameters, and the complexity of finding a forgery. Sections 3–5 address these three points, for linear models with a flat-region loss.
- **Kong, Roy Chowdhury and Chaudhuri** (AISec 2022) relate forgeability to membership inference. **Jia et al.** (IEEE S&P 2021) introduce proof-of-learning, and **Fang et al.** (2023) spoof it.
- **Impagliazzo and Naor** (1996) build one-way functions from subset sum near density 1. **Ajtai** (1996) and successors base SIS on worst-case lattice problems.

## Limits

- **Models.** The hardness theorems cover linear models with hinge or perceptron losses: constant gradient where it is not zero, binary features. Smooth losses (logistic, squared), deep networks, Adam, constant-rate weight decay and Pegasos's projection step are not covered.
- **Owner's check.** It certifies that the lesson, as presented, was never written; not that the body is a retraining without it. A modified copy of the lesson escapes it, as it escapes every approach in which the provider encodes the data.
- **Worst case.** The NP-completeness instances are reached honestly, but they are built to be hard.
- **SIS.** The reduction is proved. The uniformity of real update vectors modulo q, which would make forging as hard as lattice problems, was tested and fails; no hardness guarantee for real training follows from SIS.
- **Experiments.** n ≤ 600 synthetic for the law and the lattice test (1,500 exploratory), up to 5,171 real messages, 15–24 examples per point. The order of a forgery is found by heuristics, and certified forgeries are in the any-sequence sense. Stronger attacks were not tried: BKZ with large blocks and pruning, representation techniques for subset sum.
- **Physical cell.** No transistor-level runs of the gadget, and no chip.
- **Not new cryptography.** Any one-way function already gives identification and signatures. The contribution is the machine-checked bridge from learning rules to combinatorial and lattice hardness, and the measured location of the hard regime.

## How to check it

Lean 4.35.0 and Mathlib v4.35.0:

```sh
cd learning-manufacture/lean
lake exe cache get   # download the prebuilt Mathlib
lake build           # builds every proof with warnings as errors, then runs the axiom audit
```

`Audit.lean` checks every declaration of the package and fails on anything other than `propext`, `Classical.choice` and `Quot.sound`; a `sorry` would show up as `sorryAx`. GitHub Actions runs the same build on every push to `main` and on every pull request.

- **Brute-force checks of the Lean statements:** `learning-manufacture/dichotomy/order-collapse/check_*.py`, with their logs.
- **Real-data experiments:** `learning-manufacture/sgd-forgery/sms/`; protocol, tables and data sources in its `results.md`. Needs Python 3 with numpy and scipy, a CaDiCaL binary for the SAT cross-checks, and a C compiler for `latred.c`. The datasets are public and not copied here; every run records the md5 of its input files.
- **Gradient-lattice test:** `learning-manufacture/sgd-forgery/gradients/`; needs numpy and scikit-learn (the datasets ship with it) and `latred`.
- **The native bridges** compile inside kernel-R's `research/recursive-learning/native` package; see [`lean-native/README.md`](learning-manufacture/lean-native/README.md).

## Repository map

| Path | Content |
|---|---|
| [`learning-manufacture/lean/`](learning-manufacture/lean/) | the Lean package: the dichotomy, universality, Goldreich equivalence, native gadget, proof-complexity bounds; degeneracy, Hamiltonian paths, deniability; perceptron, hinge SGD, minibatch SGD, bias, Pegasos; the SIS reduction; the owner's check |
| [`learning-manufacture/sgd-forgery/`](learning-manufacture/sgd-forgery/sms/results.md) | exact deniability on real and synthetic data, the critical density, the lattice attack; [`gradients/`](learning-manufacture/sgd-forgery/gradients/results.md): real update vectors against uniform SIS |
| [`learning-manufacture/dichotomy/`](learning-manufacture/dichotomy/) | order collapse and its checks, polymorphism census, native competition, read at entry, tolerance boxes |
| [`learning-manufacture/lean-native/`](learning-manufacture/lean-native/README.md) | bridges in kernel-R's native cell semantics (M1–M5) |
| [`learning-manufacture/hardness/`](learning-manufacture/hardness/) | attacks and lower bounds for the original dichotomy; the history ring (closed) |
| [`learning-manufacture/natural/`](learning-manufacture/natural/) | natural learners: plurality, deniability, stress tests, moments, density thresholds |
| [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md) | every result, with its protocol |

## Origin, AI assistance and license

This repository is the companion of [kernel-R](https://github.com/HevisNico/kernel-R), which computes a network's final memory before the run. Here the question is the other side: when the past can be secret, and how hard it is to recover.

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) on models, code, proofs and documentation. Lean checks the proof terms against their definitions and hypotheses. Physical assumptions, cited results that are not formalised (such as Pang's degree–size relation) and claims outside those proofs remain subject to independent review.

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0 under [LICENSE-docs.md](LICENSE-docs.md).

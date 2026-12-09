# Kernel-R-Unforgeable-Learning

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**Predictable before the run, or untraceable after it — never both.**

> In a learning system, a final state that can be computed before the run and a past that cannot be traced back exclude each other. Competition between lessons decides: a system can hide its past if and only if one of its lessons moves a reachable state. Learners that write only while they are wrong and never undo a write — kernel-R's analog cell, Rosenblatt's perceptron, SGD on the hinge loss — sit on the hard side: deciding whether their final state could have been reached without a given lesson is NP-complete.

Here, **forging** means producing *some* admissible history that reaches the public state exactly, not merely recovering the one that was lived.

Each half has known relatives: order independence in abelian networks, Goldreich's local one-way functions, forged training histories in machine unlearning. What is specific here is the combination:
- the dichotomy is proved for **every deterministic learning system**, and carried down to **a physical analog cell**, the native cell of [kernel-R](https://github.com/HevisNico/kernel-R);
- the hard side is established three ways: **NP-complete** in the worst case, **equivalent to one-way functions** on average, and **unconditionally hard** for resolution, Res(⊕) and polynomial calculus;
- the same law is, by exact theorems, **the update rule of the perceptron and of hinge-loss SGD**, so the hardness transfers to exact audits of trained models against a forger who acts after training (a forger who plans the run is [measured separately](learning-manufacture/sgd-forgery/protocol/README.md));
- the combinatorial statements are checked in Lean 4: every reduction's correctness, and an exact embedding of every circuit with explicit maps of linear size (`compiler_size`); polynomial running times and NP membership, on which NP-completeness and the equivalence with one-way functions rest, are argued on paper.

## What is proved, what is checked, what is not done

| Claim | Proved in Lean | Checked | Not done |
|---|---|---|---|
| Predictable and untraceable exclude each other; competition is the boundary | every deterministic system | | |
| Composites of a system embed every circuit exactly iff a lesson moves a reachable state | every deterministic system; maps of linear size | | polynomial running time of the maps in Lean (argued on paper) |
| Recovering or forging a past is NP-complete | the reductions: one guarded cell; the order alone already suffices with 2-port lessons | brute force | NP membership and running time in Lean (standard, on paper) |
| On average, forging is exactly as hard as inverting a one-way function | both directions, as counting inequalities with explicit maps | | running time of the maps in Lean (on paper); the existence of one-way functions |
| Certificates that no history exists are large | resolution, tree-like Res(⊕), polynomial calculus; general Res(⊕) exp(Ω(n)) on bounded-degree expanders, exp(Ω(n/(log¹⁰n·(log log n)²))) on random wirings, by Braun's method | parity-aware solvers | general Res(⊕) exp(Ω(n)) on random wirings without Pang's relation |
| Perceptron and hinge SGD are guarded learners; exact audits without an example are NP-complete | minibatches, bias, Pegasos | three text datasets: three regimes, edge near one feature per update | smooth losses, deep networks |
| A zero port proves a lesson was never written, and is the only proof from those reads | every threshold; signed SGD and perceptron on split counters | 20,000 random lives | a test on the weights themselves (unsound) |
| kernel-R's native cell realises the discrete system | ±0.3 % box; honest-shape lives | ±7.76 % in simulation | wide boxes in Lean; a native interface |

Every claim, with its Lean names: [detailed overview](learning-manufacture/OVERVIEW.md).

## 1. The dichotomy

Without competition, every admissible order ends at a closed formula of the curriculum: the final state is known before the run, as kernel-R computes it. With competition, the order can leave a mark, and composing copies of a system lets that mark carry any circuit — exactly when some lesson moves a reachable state. Per curriculum, the line is one final versus several; kernel-R's *room* condition is a sufficient local test. [`PAPER.md`](PAPER.md)

## 2. From the cell to trained models

kernel-R's cell writes only while silent, never lowers a gain, and writes whole doses. The perceptron (no update on a correct answer) and hinge-loss SGD (zero gradient once the margin is met) do the same. Consequences, proved in Lean (for NP-completeness, the reduction; its running time is on paper): deciding whether an example could have been left out is NP-complete, even given an honest history; any forgery yields a short vector of the update lattice; and one zero port certifies that a lesson was never written, without the data and without the order. [Overview](learning-manufacture/OVERVIEW.md) · [real data](learning-manufacture/sgd-forgery/sms/results.md)

## 3. Down to the physical cell

Five bridges (M1–M5) prove that kernel-R's native analog cell executes the discrete model, so the dichotomy and the hardness hold for networks of real cells within stated tolerance boxes. [`lean-native/`](learning-manufacture/lean-native/README.md)

## Scope

- **Average case:** forging is equivalent to inverting a one-way function, in both directions. Lean proves the exact embedding of every circuit and both counting inequalities; the polynomial running time of the maps, which the cryptographic equivalence needs, is argued on paper.
- **Machine learning:** linear models with hinge or perceptron losses and binary features, with minibatches, bias and Pegasos. The lattice link is a reduction; real update lattices are measured, not assumed uniform.
- **Physical cell:** kernel-R's native cell model (`CELL.md`), lives of the honest shape for M5, the interface in the discrete model.

## Related work

Thudi et al. (USENIX Security 2022) and Baluta et al. (CCS 2023) on forging SGD traces; Jia et al. (S&P 2021) and Fang et al. (2023) on proof-of-learning; Sommer et al. (PETS 2022) on verifying unlearning; Goldreich (2000) on local one-way functions; Liu and Pass (FOCS 2020, CCC 2022) on an NP-complete problem whose average-case hardness is equivalent to one-way functions; Braun (2026) and Pang (2026), preprints not peer-reviewed, on Res(⊕) lower bounds; Mazurkiewicz traces and chip-firing on order independence. Details in the [overview](learning-manufacture/OVERVIEW.md).

## How to check it

```sh
cd learning-manufacture/lean
lake exe cache get   # prebuilt Mathlib (Lean 4.35.0, Mathlib v4.35.0)
lake build           # every proof, warnings as errors, then the axiom audit
```

`Audit.lean` fails on any axiom other than `propext`, `Classical.choice` and `Quot.sound`; a `sorry` would show up as `sorryAx`. GitHub Actions runs it on every push and pull request. Simulations and experiments run from their own folders; see [`RESULTS.md`](learning-manufacture/RESULTS.md).

## Repository map

| Path | Content |
|---|---|
| [`PAPER.md`](PAPER.md) | the write-up of the dichotomy and its hard side |
| [`learning-manufacture/OVERVIEW.md`](learning-manufacture/OVERVIEW.md) | every claim with its Lean names; adversaries; native bridges |
| [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md) | every result, with its protocol |
| [`learning-manufacture/lean/`](learning-manufacture/lean/) | the Lean package |
| [`learning-manufacture/lean-native/`](learning-manufacture/lean-native/README.md) | bridges in kernel-R's native cell semantics |
| [`learning-manufacture/sgd-forgery/`](learning-manufacture/sgd-forgery/sms/results.md) | exact audits on real and synthetic data |
| `learning-manufacture/dichotomy/`, `hardness/`, `natural/` | checks, attacks and natural learners |

## Origin, AI assistance and license

Companion of [kernel-R](https://github.com/HevisNico/kernel-R), which computes a network's final memory before the run; here, the other side: when the past can be secret, and how hard it is to recover. Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses; physical assumptions and results cited without formalisation (such as Pang's degree–size relation) remain subject to independent review.

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0 under [LICENSE-docs.md](LICENSE-docs.md).

# Kernel-R-Unforgeable-Learning

> **Learning that ends by itself in a state computed before the run, and whose path no one can forge: weights that prove their own training.**

[kernel-R](https://github.com/HevisNico/kernel-R) established the first half of this sentence. A guarded learning cell stops learning by itself, with a machine-checked proof, and its final memory can be computed before the run. This repository establishes the second half: **from the final weights alone, nobody can forge a training path that leads to them.** This rests on three ingredients of the learning law:
- the **silence guard**: a cell writes only while it errs;
- **forward-only** writes;
- **whole doses**.

The first two are proved necessary in Lean, the third is shown necessary in simulation. Sufficiency is proved for the Goldreich-wired curriculum and measured for natural random curricula.

The work uses theory, simulation and machine-checked proofs in Lean 4. The full write-up is [`PAPER.md`](PAPER.md).

---

## Why the two halves fit together

The forward direction is easy: the lived training fixes the final weights, which can be computed in advance. The inverse direction is hard: given the weights alone, finding *any* admissible training history that ends there is hard.

`GoldKey.lean` shows both directions in one object. The honest weights are a function of what was lived. Forging a path to them is exactly inverting Goldreich's one-way function.

## What "proving its own training" means here, and what it does not

**Threat model.** The curriculum, i.e. the set of lessons available for training, is **committed in advance**: it is public and fixed, for example by a common random string or a hash of the dataset. If a forger could choose its own lessons, forging would be trivial: cut the weights into lessons and live them.

There are two different forgery goals, with different status:

| Forgery goal | Status |
|---|---|
| **Inversion.** Given only the published weights, produce any admissible training path to them. | **Proved** for the Goldreich-wired curriculum (`GoldKey.lean`: as hard as inverting Goldreich's one-way function). **Measured** for natural random curricula: NP-complete in the worst case, exponential-looking at c = 4–5, broken on 8–17 % of keys at c = 3. |
| **Second path.** Knowing the true path, produce a *different* path to the same weights (as in the attacks on proof-of-unlearning). | **Not established.** Below c₁ ≈ 3.65 the path is unique with high probability (proved on paper), so no second path exists. Above c₁, second paths exist and our attacks find them with only about 0.015–0.03 bits per port of work (B1). Whether a density window exists where the path is both unique and hard to find is open. |

**What it gives.** For a committed curriculum, whoever presents an admissible path to someone else's published weights has either received the path or inverted a one-way function.

**What it does not give.**
- It proves *knowledge* of a valid path, not that the presenter lived it.
- It holds for the guarded-cell learning model, not for gradient descent.
- The Goldreich equivalence assumes the device can be written only by learning (write integrity).
- Natural-curriculum hardness is not reduced to a standard assumption.

## What we have

### Proved in Lean 4
No `sorry`, only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), warnings treated as errors.

| Result | File |
|---|---|
| **A learned key is a Goldreich one-way function.** Any secret history yields a preimage, any preimage yields a secret history, the public state reveals f(x) and nothing else, and the reduction is tight with linear-time maps. | [`GoldKey.lean`](learning-manufacture/lean/GoldKey.lean) |
| **A guarded network computes Goldreich's local function.** Manufacture by learning is OWF-complete. | [`OrderGoldreich.lean`](learning-manufacture/lean/OrderGoldreich.lean) |
| **The secrets of a natural learned key are exactly the exact covers of what was learned.** Every cover is reachable by some lived order: the state keeps the content and erases the authorship. | [`Plurality.lean`](learning-manufacture/lean/Plurality.lean) |
| **Each ingredient is needed.** Without the silence guard no secret exists. With free erasures every key inverts in linear time. | [`Plurality.lean`](learning-manufacture/lean/Plurality.lean) |
| A one-time memory made of learning, history-independence of behaviour, trace rigidity and the damage-map law. | in kernel-R, `research/order-necessity/` |

### Proved on paper
- **Uniqueness.** Below c₁ ≈ 3.65 lessons per port, the lived history is the only one, with high probability.
- **Isolation.** At any density, every other valid history differs from the lived one in at least 54 / 42 / 35 % of its lessons, at c = 4 / 4.5 / 5.

Details: [`natural/moments/`](learning-manufacture/natural/moments/).

### Measured
Sizes and protocols are in [`RESULTS.md`](learning-manufacture/RESULTS.md).
- **The natural key holds at c = 4–5.** It survives SAT and MILP solvers, belief and survey propagation up to n = 1,500 (0 of 72 solved at n ≥ 120), and low-degree statistics, whose AUC stays flat as n grows. The density c = 3 is broken.
- **The hardness is specific to the law.**

| Law | Cost of recovering the past |
|---|---|
| kernel-R: guard + forward-only + whole doses | exponential-looking (×5–10 per +30 ports) |
| no silence guard | none: the final state does not depend on the order |
| guard + depression | collapses to ≈ n^1.7 |
| guard + clipped doses | at most ≈ n^2.5 |
| standard stop-learning synapse (Brader–Senn–Fusi type) | polynomial, ≈ P^3 |

- **Plurality.** At c ≥ 4, one set of final weights has many valid training paths. Knowing the lived one does not help find another, and re-living never reproduces the same weights.

### What this is not
- **Not new cryptography.** Any one-way function already gives identification and signatures. The contribution is the exact, machine-checked bridge between *learning* and *one-way functions*, and which parts of the learning law carry the hardness.
- **Not unconditional.**
  - The Goldreich equivalence assumes the device can be written only by learning (write integrity).
  - Plurality above c₁ is a conjecture.
  - At the sizes measured, exponential growth is not yet separated from high-degree polynomial growth.

---

## The exploration around it

The research runs as a kill loop: propose, look for prior art and killers, test, and either keep the idea or record why it died.

### Kept
- the learned key and its Goldreich equivalence;
- the natural key at c = 4–5;
- the three-ingredient law;
- authorship erasure: content kept, author erased.

### Tested and killed (reasons in [`RESULTS.md`](learning-manufacture/RESULTS.md))

| Idea | Why it died |
|---|---|
| A learned PUF | no fabrication entropy |
| "Physical" no-cloning by a new law | any classical state that can be read and rewritten can be cloned |
| Partial doses as extra entropy | a cut write signs its author ("the present notarises the past") |
| Re-living as key rotation or group key | re-living never returns the same state |
| A key generator that forgets by law | same as a classical streaming generator, and analog residues leak |
| Resilient Goldreich predicates from random guarded networks | guarded cells are monotone threshold gates, never resilient |

### Closed: keys and commitments
The research first looked for a cryptographic key, then for a commitment grown by learning. Both were tested to the end and recorded:
- **B2 (hiding by plurality)** passed at c ≥ 4.5.
- **B1 (binding)** failed, because hiding and binding pull in opposite directions.
- **Reading at entry into the present** leaks the gains through latency in the native law.

They are kept in `RESULTS.md` and `ROADMAP.md`. The focus is now the claim above.

### Open problems
- Prove plurality above c₁ (closing a small second-moment gap).
- Bring the natural key under a recognised hardness assumption.
- Show the three-ingredient law holds against restricted classes of algorithms.

---

## Repository map

| Path | Content |
|---|---|
| [`PAPER.md`](PAPER.md) | paper draft |
| [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md) | full synthesis: methods, tables, audits, killed ideas |
| [`learning-manufacture/ROADMAP.md`](learning-manufacture/ROADMAP.md) | milestones and kill tests for both routes |
| `learning-manufacture/lean/` | Lean proofs |
| `learning-manufacture/natural/` | natural learners: plurality, stress tests, moments, density thresholds |
| `learning-manufacture/classification/` | which learning laws make the past hard to recover |
| `learning-manufacture/*/` | other studies, one folder each (hardness, goldreich, keys, interface, one-time-memory, timed-presents, puf-entropy, quietness, bsf-comparison) |

## Reproduce

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

The Lean proofs form a standalone Lake package in `learning-manufacture/lean/`. It pins Lean v4.35.0 and Mathlib v4.35.0, the same as kernel-R.

```bash
cd learning-manufacture/lean
lake exe cache get   # download the prebuilt Mathlib
lake build           # builds every proof with warnings as errors, then runs the axiom audit
```

`Audit.lean` checks every declaration of the package. It fails the build if any of them depends on anything other than `propext`, `Classical.choice` and `Quot.sound`; a `sorry` would show up as `sorryAx`. GitHub Actions runs the same build on every push to `main` and on every pull request ([`.github/workflows/lean.yml`](.github/workflows/lean.yml)).

Simulations: run each script from its own folder. Scripts that need the kernel-R model read its location from `KERNEL_R`; by default they look for a `kernel-R` checkout next to this repository.

## License

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0, under [LICENSE-docs.md](LICENSE-docs.md). This matches kernel-R.

# Kernel-R-Cryptography

**Can a key be lived rather than chosen?**

Cryptographic keys are normally chosen: a random number, drawn and stored. A learner holds another kind of secret, its own past. This repository builds keys out of that past. A learning device follows the [kernel-R](https://github.com/HevisNico/kernel-R) law. The *secret* is the history it lived: which lessons it kept, in what order. The *public key* is the state that history leaves behind.

The work uses theory, simulation and machine-checked proofs in Lean 4. The full write-up is [`PAPER.md`](PAPER.md): *Learning-only manufacture: a machine-checked OWF equivalence and a guarded-learning hardness law*.

---

## The main result

> **Recovering the past of a guarded learner is exactly as hard as inverting a one-way function. The hardness comes from three ingredients of the kernel-R law: the silence guard, forward-only writes and whole doses.**

## How a lived key works

A kernel-R cell has four properties:
- it writes only while it is **silent** (it errs);
- it **stops** once it succeeds;
- it learns **forward only**;
- it writes in **whole doses**.

A lived key is made in three steps:

| Step | What happens | Who sees it |
|---|---|---|
| 1. Live | The device goes through a curriculum of lessons in a private random order. A lesson writes only where the device was silent, and each write is a whole dose. | private |
| 2. Publish | The final state W: *what* was learned. | public key |
| 3. Remember | The lessons that wrote, i.e. the learner's mistakes P: *how* it was learned. | secret key |

Breaking the key means finding *some* history that a genuine device could have lived and that ends in W. This is the inverse problem of learning.

---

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

- **Plurality.** At c ≥ 4, one public key has many valid secrets. Knowing the lived one does not help find another, and re-living never reproduces the same state.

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

### In progress: the lived commitment
Commit by living on a public random curriculum, publish the learned state, and open by revealing the mistakes.
- **Hiding** comes from the plurality of lived pasts.
- **Binding** comes from the hardness of finding two lives that end in the same state.

Two kill tests are running:
- **B1:** attacks on binding (SAT, dedicated search, GF(2) with repair, lattices, LP).
- **B2:** the min-entropy of the secret given the state.

Milestones: [`ROADMAP.md`](learning-manufacture/ROADMAP.md).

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

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Cryptography/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Cryptography/actions/workflows/lean.yml)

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

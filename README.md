# Kernel-R-Unforgeable-Learning

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**Predictable before the run, or untraceable after it — never both. Competition between lessons decides.**

> In a learning system, a final state that can be computed before the run and a past that cannot be traced back exclude each other. The boundary is exact: whether lessons compete. Without competition, the final state is a closed formula of the curriculum. With it, recovering the lived history is NP-complete in the worst case — one guarded cell already suffices — and, on average, exactly as hard as inverting a one-way function.

**In this repository, "unforgeable" means that producing *an* admissible history reaching the public state is hard — not merely recovering the one that was lived.** The precise definitions are [below](#what-unforgeable-means-here).

Each half has known relatives. Order-independence without competition is a theme of abelian networks. Learning hard to reverse echoes Goldreich's local one-way functions, and hardness of certificates is studied in proof complexity. What is specific here is the combination:
- the boundary is proved exact for **every deterministic learning system**;
- it is carried down, bridge by bridge, to **a physical analog cell**, the native cell of [kernel-R](https://github.com/HevisNico/kernel-R), not a model of it;
- the hard side is proved three ways: **NP-complete** in the worst case (one guarded cell suffices); **equivalent to one-way functions** on average, in both directions and for every system with a moving lesson; and **unconditionally hard** for resolution, tree-like resolution over parities and polynomial calculus;
- all of it is checked in Lean 4.

To our knowledge no earlier work has all four; the search was not exhaustive.

There is no chip. The physical claims are about kernel-R's cell as specified in [`model/CELL.md`](https://github.com/HevisNico/kernel-R/blob/main/model/CELL.md), within stated tolerance boxes.

## What "unforgeable" means here

**Setting.** A learning system, a public curriculum `K`, and its admissible histories (orders of presentation of the lessons of `K`). Running a history `h` gives a final state `run(h)`. A device lives a history `h*` drawn by the honest procedure, and its final state `y = run(h*)` is public.

| Notion | Definition | Kind of statement |
|---|---|---|
| **Forgery** | any admissible history `h` with `run(h) = y` | the object an adversary must produce |
| **Unforgeable** | no efficient adversary given `(K, y)` outputs a forgery, except with negligible probability over the honest `h*` | average case, against all efficient algorithms |
| **Untraceable** | no efficient adversary given `(K, y)` recovers the lived history `h*` itself | weaker than unforgeable: a forger may find another history |
| **NP-hard** | deciding whether `y` has any admissible history is NP-complete | worst case, over instances |
| **One-way** | the honest map from inputs to public states is hard to invert on average | the standard assumption; here equivalent to unforgeability, both directions (Lean) |
| **Hard to certify** | every proof, in a given proof system, that `y` has no admissible history is large | unconditional, per proof system (resolution, Res(⊕), PC) |
| **Unclonable** | producing a second device in state `y` requires a forgery | needs write integrity (a device is written only by learning) and an interface (below) |
| **Predictable** | `run(h)` is the same for every admissible `h` and computable from `K` | the opposite regime: no competition |

What is proved:
- **Predictable vs. unforgeable** are exclusive for every system (Lean).
- **NP-hardness** holds for one guarded cell (Lean).
- **Unforgeable ⇔ one-way** holds for every system with a moving lesson, in both directions, with explicit maps (Lean).
- **Hard to certify** holds for resolution, tree-like Res(⊕) and polynomial calculus (Lean), and for DAG-like Res(⊕) assuming Pang's relation.
- **Unforgeability itself** is the one-way-function assumption.
- **Unclonability** is conditional on write integrity and on the interface; neither is proved.

## The adversary

Each statement holds against a named adversary.

| Adversary | Capabilities | What holds against it |
|---|---|---|
| **A0, full read, offline** | reads the whole public state `y` and the curriculum `K`; unlimited offline computation | NP-hardness (worst case); unforgeable ⇔ one-way (average case); certificate lower bounds for the proof systems above |
| **A1, limited read** | reads at most δ·n outputs of `y`, adaptively | zero advantage on every input bit for expanding wirings with a resilient predicate (paper; the standard expansion-plus-resilience argument); a native learner running fewer than about log n rounds learns nothing about input bits |
| **A2, presents curriculum lessons** | drives a genuine device only through lessons of `K`, in any admissible order of the honest shape (each pair at most twice; E, R, F once) | the device follows the discrete model: histories ↔ preimages on the real cell, with b carried (Lean, assuming the timing certificate `NetCertB`, checked numerically) |
| **A2⁺, presents arbitrary lessons** | drives the device with any lesson, including single lines or repeats outside the honest shape | **no claim**: the raw gadget reaches any public state (230 of 256 checked cases), and repeated E after R breaks the readout. An interface that admits only the honest shape is required and is not yet built |
| **A3, physical control** | chooses timing, writes cells directly, probes analog residues or firing latency | **no claim**: write integrity is assumed, and firing latency is known to leak gains (`dichotomy/read-at-entry/`) |

## Words used here

| Word | Meaning |
|---|---|
| **lesson**, **curriculum** | one presentation of input pulses to a set of ports; the list of lessons a system is trained on |
| **history**, **lived history** | the order in which the lessons were actually presented |
| **final state**, **public state** | the memory left after training (the gains), which anyone may read |
| **competition** | two lessons whose order changes the final state (they do not commute on a reachable state) |
| **guard**, **whole dose** | kernel-R's rule: a cell that fires writes nothing; a silent read writes one fixed dose on each pulsed port |
| **native cell** | kernel-R's continuous hybrid cell (`CELL.md`), as opposed to the discrete guarded network `Net` |
| **gadget** | a network of native cells whose admissible histories encode the inputs of a circuit |
| **forging**, **non-forgeability certificate** | producing a history that reaches a given public state; a proof that none exists |
| **one-way function (OWF)** | a function easy to compute and hard to invert on average; Goldreich's local functions are standard candidates |
| **proof system** | resolution, Res(⊕) (lines are disjunctions of linear equations over GF(2)), polynomial calculus (PC); a lower bound says every certificate in that system is large |
| **Lean** | a proof assistant: a Lean result is a theorem checked by a machine |

## What is proved, what is checked by simulation, what is not done

| Claim | Proved in Lean | Checked (simulation or exact computation) | Not done |
|---|---|---|---|
| Without competition the final state is a formula; with it a secret past is possible | every deterministic system (`Universal.lean`, `Headline.lean`) | | |
| A system can carry every one-way function iff a lesson moves a reachable state | every deterministic system (`owfComplete_iff_moves`); the compiler has linear size (`compiler_size`) | | the polynomial running time of the encoder and extractor stated as a theorem |
| The dichotomy relativizes | for every oracle (`dichotomy_relativizes`): a separation built on it needs a non-relativizing ingredient | | |
| Recovering a lived past is NP-complete | one guarded cell (threshold 1, cap 1): a state is reachable iff the curriculum contains an exact cover (`oneCell_lived_iff_exactCover`); native networks through the gadget | | |
| Average-case hardness of recovering the past = existence of one-way functions | both directions, explicit maps, every adversary (`circuit_transfer`, `converse_transfer`, `Embedding.transfer`) | | |
| Recovering a history = inverting Goldreich's function | idealised network and native-cell gadget, both directions (`GoldKey.lean`, `NativeGadget.lean`) | | |
| The native cell realises the discrete system (M1, M2) | every device of the ±0.3 % box; per device with a 1/8000 margin | 41 constants perturbed: bridges hold to ±7.76 % by design | Lean certificates for the wide boxes |
| A gadget of native cells (M3), its cell match and timing (M4) | every device in the box, b reset per lesson | | |
| b carried across lessons (M5) | the key equivalence on the real device for lives of the honest shape, from a decidable timing certificate (`netCertB_sound`); 1944 local certificates for xorAnd and MAJ5 checked | the certificate passes numerically on 352 lives (11 predicates); event-exact runs with b carried | the certificate's coverage of all reachable states; lives outside the honest shape |
| Resolution lower bound | exp(Ω(n)) for almost all wirings | degree-3 algebra inverts small instances only | |
| Tree-like Res(⊕) lower bound | 2^Ω(n) for 3-forcing predicates | | the predicate x₀⊕x₁⊕x₂⊕x₃x₄ |
| Polynomial calculus lower bound | degree Ω(n), every field, 2-stifled predicates | | |
| General Res(⊕) lower bound | exp(Ω(n)), assuming Pang's degree–size relation (an unrefereed preprint) | | Pang's relation in Lean |
| MAJ5∘XOR₃ as the predicate | the gadget computes it; PC degree bound | parity-aware solvers exponential; the noisy-quadratic structure gives no attack at linear stretch; r = 2 broken | |
| Hardness against all algorithms | | | conditional on one-way functions existing |

## 1. The dichotomy, for every system

**Structural half.** For any deterministic system and curriculum, if the lessons commute on reachable states, every admissible order ends at a closed formula of the curriculum, and every admissible history is a valid path to it.

**Hard half, exactly characterised.** Compose copies of a system so that a lesson may depend on a bounded number of other copies. Such compositions carry every Boolean circuit, with histories ↔ preimages and both counting inequalities, **if and only if** some lesson moves some reachable state. A race suffices but is not necessary, and a frozen system carries nothing hard.

[`Universal.lean`](learning-manufacture/lean/Universal.lean) · [`Headline.lean`](learning-manufacture/lean/Headline.lean) · [`GoldKey.lean`](learning-manufacture/lean/GoldKey.lean)

## 2. Down to kernel-R's native cell

| Bridge | Statement | Status |
|---|---|---|
| M1, batch lesson | from rest, a batch either fires (nothing written) or writes exactly one whole dose per port | Lean |
| M2, lesson system | spaced native lessons execute a discrete whole-dose system; dichotomy per device | Lean, ±0.3 % box and per device |
| M3, native gadget | cells with ≤ 3 ports and threshold ≤ 1 keep histories ↔ preimages for every circuit | Lean |
| M2 on the gadget | every cell matches the native cell along admissible histories | Lean |
| M4, timing | the native network realises every lesson cell by cell (depth 5, worst slack 0.131) | Lean, b reset per lesson |
| M5, b across lessons | b rises only in skewed FIRE batches; with the guard `oE` at 49/20 it changes nothing observable | Lean for the honest shape, with a per-predicate timing certificate checked numerically |

[`lean-native/`](learning-manufacture/lean-native/README.md) · [bridge map](learning-manufacture/lean-bridges/lean_map.md)

**Tolerance.** All 41 constants of `CELL.md` are perturbed independently, with the law fixed:
- with design choices, the bridges hold up to ±7.76 % in simulation;
- competition survives up to 5–10.8 %, depending on the mechanism;
- the Lean certificates cover ±0.3 %.

[`dichotomy/native-robustness/`](learning-manufacture/dichotomy/native-robustness/)

## 3. How hard is tracing the past?

**Worst case: NP-complete, proved.** On a single guarded cell (threshold 1, cap 1), a public state is reachable iff the curriculum contains an exact cover (`oneCell_lived_iff_exactCover`, Lean). Through the native gadget, the same holds for networks of native cells, which have at most 3 ports each.

**Average case: exactly one-way functions, proved in both directions.** An adversary that recovers lived histories inverts the embedded circuit, and an inverter recovers histories, with explicit maps and both counting inequalities, for every system with a moving lesson. Hardness against all algorithms is therefore exactly the existence of one-way functions, which is not proved here.

**Unconditional, against proof systems.** These bounds hold for certificates that a public state has no lived history:

| Proof system | Bound | Status |
|---|---|---|
| Resolution (hence CDCL, through the Beame–Kautz–Sabharwal simulation) | exp(Ω(n)), almost all wirings | Lean |
| Tree-like Res(⊕) | 2^Ω(n), 3-forcing predicates (maj5) | Lean |
| Polynomial calculus, every field | degree Ω(n), 2-stifled predicates (maj5, MAJ5∘XOR₃) | Lean (via Mikša–Nordström) |
| General Res(⊕) | exp(Ω(n)), same predicates | Lean, assuming Pang's degree–size relation |

The provable constants are weak, so these bounds are exponential only asymptotically.

**The predicate MAJ5∘XOR₃.** It is the majority of five block parities, with 15 inputs. It is 2-stifled, so the proof bounds apply, and 2-resilient, the usual requirement on the one-way side. The native gadget computes it.

**Measured.**
- Parity-aware CDCL and guess-and-determine are exponential (2^(0.32–0.62·n) for MAJ5∘XOR₃, against 2^(0.05–0.16·n) for x₀⊕x₁⊕x₂⊕x₃x₄).
- Degree-3 algebra inverts small instances only.
- The noisy-quadratic structure of MAJ5 gives no attack at linear stretch.

[`hardness/`](learning-manufacture/hardness/) · [`RESULTS.md`](learning-manufacture/RESULTS.md)

## Limits

- **Physical scope.** The native results concern the cell of `CELL.md` within stated boxes. There are no transistor-level runs of the gadget and no chip.
- **M5.** The equivalence on the real device covers lives of the honest shape: each pair at most twice; E, R and F at most once. It assumes a per-predicate timing certificate that is checked numerically, not yet in Lean for all reachable states. Repeated E lessons after R break the readout physically.
- **The proof-complexity bounds.**
  - **Constants.** They are astronomically small.
  - **Pang's relation.** The general Res(⊕) bound rests on it, and it is not refereed.
  - **The predicate x₀⊕x₁⊕x₂⊕x₃x₄.** The Res(⊕) bounds do not cover it: they must use its AND term.
- **Hardness against all algorithms** is the one-way-function assumption. No unconditional statement of that kind is claimed.
- **Not new cryptography.** Any one-way function already gives identification and signatures. The contribution is the exact, machine-checked bridge between a physical learning law and one-way functions.

## How to check it

Lean 4.35.0 and Mathlib v4.35.0:

```sh
cd learning-manufacture/lean
lake exe cache get   # download the prebuilt Mathlib
lake build           # builds every proof with warnings as errors, then runs the axiom audit
```

`Audit.lean` checks every declaration of the package and fails on anything other than `propext`, `Classical.choice` and `Quot.sound`; a `sorry` would show up as `sorryAx`. GitHub Actions runs the same build on every push to `main` and on every pull request.

The native bridges import kernel-R's native cell semantics and compile inside kernel-R's `research/recursive-learning/native` package; the steps are in [`lean-native/README.md`](learning-manufacture/lean-native/README.md). Simulations run from their own folders; scripts that need the kernel-R model read its location from `KERNEL_R`.

## The exploration around it

The research runs as a kill loop: propose, look for prior art and killers, test, and either keep the idea or record why it closed. Closed so far:
- a learned PUF;
- physical no-cloning by a new law;
- partial doses as entropy;
- re-living as key rotation;
- a forgetting key generator;
- resilient predicates from random guarded networks;
- a commitment grown by learning (binding fails);
- reading at entry into the present (latency leaks the gains).

Reasons and data are in [`RESULTS.md`](learning-manufacture/RESULTS.md); milestones in [`ROADMAP.md`](learning-manufacture/ROADMAP.md); the write-up in [`PAPER.md`](PAPER.md).

## Repository map

| Path | Content |
|---|---|
| [`learning-manufacture/lean/`](learning-manufacture/lean/) | the Lean package: dichotomy, universality, Goldreich equivalence, native gadget, MAJ5∘XOR₃, and the resolution, Res(⊕) and PC bounds; `notes/` holds detailed write-ups |
| [`learning-manufacture/lean-native/`](learning-manufacture/lean-native/README.md) | bridges in kernel-R's native cell semantics (M1–M5) |
| [`learning-manufacture/dichotomy/`](learning-manufacture/dichotomy/) | order collapse, polymorphism census, native competition, read at entry, tolerance boxes |
| [`learning-manufacture/hardness/`](learning-manufacture/hardness/) | attacks and lower bounds: algebraic degree, parity solvers, general Res(⊕), MAJ5∘XOR₃ |
| [`learning-manufacture/natural/`](learning-manufacture/natural/) | natural learners: plurality, stress tests, moments, density thresholds |
| [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md) | every result, with its protocol |

## Origin, AI assistance and license

This repository is the companion of [kernel-R](https://github.com/HevisNico/kernel-R), which computes a network's final memory before the run. Here the question is the other side: when the past can be secret, and how hard it is to recover.

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) on models, code, proofs and documentation. Lean checks the proof terms against their definitions and hypotheses. Physical assumptions, cited results that are not formalised (such as Pang's degree–size relation) and claims outside those proofs remain subject to independent review.

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0 under [LICENSE-docs.md](LICENSE-docs.md).

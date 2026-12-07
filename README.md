# Kernel-R-Unforgeable-Learning

> **Predictable before the run, or untraceable after it — never both. Competition between lessons decides.**

**Main theorem.** In guarded learning, a final state that can be computed before the run and a past that cannot be traced back exclude each other, and the boundary is exact: whether lessons compete for the same cell. The core is machine-checked in Lean 4 (`learning-manufacture/lean/Headline.lean`, theorem `prediction_excludes_secret`):
- **Without competition, the state is predictable and the past is public.** Every reachable final state equals a closed formula computed from the curriculum alone. This is the regime of [kernel-R](https://github.com/HevisNico/kernel-R), whose memory is computed before the run. A secret-free round-robin run reaches every final state, so any path is as good as the lived one.
- **The past can be secret only with competition.** Two distinct reachable finals imply competition (`order_trace_needs_competition`).
- **With competition, tracing the past can be exactly as hard as inverting a one-way function.** In the Goldreich-wired guarded network, every race cell has competition (`goldNet_competition`). The learning stops by itself, and the final state is easy to compute from the history that produced it. Yet producing *any* admissible history from the final state alone is exactly inverting Goldreich's function: both directions are proved, and the state reveals f(x) and nothing else (`headline`).

The work uses theory, simulation and machine-checked proofs in Lean 4. The full write-up is [`PAPER.md`](PAPER.md).

## Scope — what is proved, and what is not

- **The model.** The idealised guarded network of `OrderNecessity.lean` (cap 1). It is not kernel-R's analog cell, and not gradient descent.
- **Proved in Lean:**
  - the dichotomy;
  - learning stops by itself (`run_final`, at most |Port| writing lessons);
  - the forward map is easy;
  - the inversion equivalence.
- **Conditional:** the hardness of tracing back rests on Goldreich's one-way-function conjecture, for suitable predicates and wiring, e.g. P5 with random wiring and m = n.
- **Not claimed:**
  - **No second-history resistance.** f need not be injective, and above c₁ natural curricula have many valid histories.
  - **One-shot proof.** Presenting a history proves knowledge of a preimage, not that anyone lived it, and revealing it reveals the secret.
  - **No standard assumption for natural random curricula.** Their hardness is measured (NP-complete in the worst case, exponential-looking at c = 4–5), but not reduced to a standard assumption.
- **The curriculum is fixed and public.** Write integrity is needed only to read a device's state as evidence that a history was lived, not for the equivalence itself.

## What we have

### Proved in Lean 4
No `sorry`, only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), warnings treated as errors.

| Result | File |
|---|---|
| **Predictable or untraceable, never both.** Without competition every reachable final equals a formula of the curriculum and a secret-free run reaches it; distinct finals need competition; the Goldreich net has competition, stops by itself, and inverting its final state is inverting Goldreich's function. | [`Headline.lean`](learning-manufacture/lean/Headline.lean) |
| **Every deterministic system, exactly characterised.** Compositions of a system carry every one-way function if and only if some lesson moves some reachable state; a frozen system carries none. Combined with the structural half into `dichotomy_all_systems`. | [`Universal.lean`](learning-manufacture/lean/Universal.lean) |
| **A gadget made only of native cells.** Every cell has at most 3 ports and threshold ≤ 1, which is the fragment the native cell realises. Histories still correspond exactly to preimages, for Goldreich's function and every circuit. | [`NativeGadget.lean`](learning-manufacture/lean/NativeGadget.lean) |
| **A learned key is a Goldreich one-way function.** Any secret history yields a preimage, any preimage yields a secret history, the public state reveals f(x) and nothing else, and the reduction is tight with linear-time maps. | [`GoldKey.lean`](learning-manufacture/lean/GoldKey.lean) |
| **Unconditional resolution size bound.** For all but a 128K⁴/n fraction of wirings (K = 4e⁵Δ), every resolution proof that a public state of the Goldreich net cannot be forged has exp(Ω(n)) lines. This includes the Ben-Sasson–Wigderson size–width relation and the first moment for expansion, both formalised. | [`HardHalfExpansion.lean`](learning-manufacture/lean/HardHalfExpansion.lean) |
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

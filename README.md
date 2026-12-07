# Kernel-R-Unforgeable-Learning

> **Predictable before the run, or untraceable after it — never both. Competition between lessons decides.**

**Main theorem.** In guarded learning, a final state that can be computed before the run and a past that cannot be traced back exclude each other. The boundary is exact: whether lessons compete for the same cell.

The theorem is machine-checked in Lean 4 at three levels:
1. **Every deterministic learning system** (`learning-manufacture/lean/Universal.lean`, `dichotomy_all_systems`):
   - **Without competition** (lessons commute on reachable states), the final state is a closed formula of the curriculum, and every admissible history is a valid path to it.
   - **Otherwise,** compositions of the system can carry every one-way function **if and only if** some lesson moves some reachable state (`owfComplete_iff_moves`). Recovering a history is then exactly inverting a circuit.
   - **A frozen system** carries nothing hard.
2. **The idealised guarded network** (`Headline.lean`, `GoldKey.lean`). In the Goldreich-wired network, the learning stops by itself and the final state is easy to compute from the history. Yet producing *any* admissible history from the final state alone is exactly inverting Goldreich's function. Both directions are proved, and the state reveals f(x) and nothing else.
3. **The native kernel-R cell** (`learning-manufacture/lean-native/`, `lean/NativeGadget.lean`). This is the hybrid analog cell of [kernel-R](https://github.com/HevisNico/kernel-R) (`model/CELL.md`), not a model of it:
   - With spaced lessons, the native cell executes a discrete system of whole doses, step by step.
   - The dichotomy applies to every device whose own firing level is cleared with a 1/8000 margin.
   - A gadget made only of native cells keeps the exact correspondence between histories and preimages.
   - With the timing between cells (M4) and the recovery variable b carried across lessons (M5), the native key equivalence holds on the real device, with b never reset, for lives of the honest shape. One per-predicate timing certificate and the removal of the shape condition remain.

The work uses theory, simulation and machine-checked proofs. The full write-up is [`PAPER.md`](PAPER.md); every result, with its protocol, is in [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md).

## From the abstract theorem to the native cell

| Step | Statement | Status |
|---|---|---|
| Dichotomy, all systems | structural half for every system; hard half iff a lesson moves a reachable state | Lean (`Universal.lean`) |
| Idealised network | the Goldreich net stops by itself; inverting its final state is inverting Goldreich's function | Lean (`Headline.lean`, `GoldKey.lean`, `OrderGoldreich.lean`) |
| M1, native batch lesson | from rest, a batch either fires (nothing written) or writes exactly one whole dose per port, with clipping and uniqueness | Lean (`lean-native/NativeBatch*.lean`) |
| M2, native lesson system | spaced native lessons execute a discrete whole-dose system; dichotomy per device; every device of the ±0.3 % box realises the same system (certified interval check) | Lean (`lean-native/NativeLesson*.lean`) |
| M3, native gadget | a gadget of native cells (≤ 3 ports, threshold ≤ 1) keeps histories ↔ preimages for Goldreich and every circuit | Lean (`lean/NativeGadget.lean`) |
| M2 on the gadget | every gadget cell matches the native cell along admissible histories; native parameters per cell type certified over the box | Lean (`lean-native/NativeGadgetM2.lean`) |
| M4, timing between cells | native execution composed cell by cell; arrival and FIRE windows layer by layer (depth 5, worst slack 0.131); `native_keys_iff_preimage` | Lean (`lean-native/M4/`), for every device in the box, with b restarted at each lesson |
| M5, b across lessons | b rises by 1/10 per protected MARK section, up to 11/10, only in skewed FIRE batches; with the guard `oE` at 49/20 it changes nothing observable; `native_keys_iff_preimage_star` | Lean (`lean-native/M5/`) for lives of the honest shape, assuming a per-predicate timing certificate checked numerically (margin 0.40) |

**Tolerance.** All 41 constants of `CELL.md` are perturbed independently, and the cell's law is kept fixed. With design choices alone:
- the bridges hold up to **±7.76 %** in simulation (`dichotomy/native-robustness/wide-box/`);
- competition, which the hard half needs, survives up to **5–10.8 %** depending on the mechanism (`wide-box-competition/`);
- the Lean certificates currently cover **±0.3 %**.

## How hard is tracing the past?

**Conditional.** Recovering a lived history is *equivalent* to inverting a one-way function. The two counting inequalities are proved in both directions, for every adversary. Hardness against all algorithms is therefore the one-way-function assumption, e.g. Goldreich's function with a suitable predicate, random wiring and m = n.

**Unconditional, against proof systems.** These bounds concern certificates that a public state has *no* lived history:

| Proof system | Bound | Status |
|---|---|---|
| Resolution (hence CDCL, through the Beame–Kautz–Sabharwal simulation) | exp(Ω(n)) for all but a 128K⁴/n fraction of wirings | Lean (`HardHalfSize.lean`, `HardHalfExpansion.lean`) |
| Tree-like resolution over parities, Res(⊕) | 2^Ω(n) for almost all wirings, for predicates where 3 positions force the output (e.g. maj5) | Lean (`TreeResLin*.lean`) |
| Polynomial Calculus, every field | degree Ω(n) for almost all wirings, for 2-stifled predicates (e.g. maj5) | Lean (`PCBasic.lean`, `PCExpander.lean`, `LemmaG*.lean`) |
| General (DAG-like) Res(⊕) | exp(Ω(n)) for the same predicates and wirings | Lean from the degree bound, assuming Pang's degree–size relation (`PangDegreeSize`, an unrefereed preprint) |

The provable constants are weak, so these bounds are exponential only asymptotically. For the predicate x₀⊕x₁⊕x₂⊕x₃x₄ used so far, the resolution bound holds. The Res(⊕) bounds must use its AND term, and that case is open.

**One predicate for both sides: MAJ5∘XOR₃** (majority of 5 block parities, 15 inputs).
- It is 2-stifled and 2-resilient.
- The native gadget computes it through an extended CSP, and lived histories ↔ preimages is proved in Lean.
- The PC degree bound and, assuming Pang, the Res(⊕) bound hold for it in Lean.
- It resists every attack measured so far, including its noisy-quadratic structure, far better than xorAnd (`lean/MajXor*.lean`, `hardness/majxor/`).

**Measured.**
- **Parity-aware solvers.** CryptoMiniSat with Gauss–Jordan scales exponentially, like plain CDCL. The best attack found, guess-and-determine, costs 2^(0.09–0.16·n), and concrete parameters must be set against it (`hardness/parity-solvers/`).
- **Degree-3 algebraic attack.** It inverts small instances only. The density it needs rises with n: it fails at m = n from n ≈ 50, and at Δ = 1.5 from n = 80 (`hardness/pc-degree/`).
- **The natural learned key at c = 4–5** survives SAT, MILP and message-passing solvers up to n = 1,500. Its hardness is specific to the law: without the silence guard there is no secret, and with depression or clipped doses the past is recovered in polynomial time.

## Scope — what is claimed, and what is not

- **The model.** At the native level, the claims concern kernel-R's hybrid cell as specified in `model/CELL.md`, within stated tolerance boxes and design rules. They do not concern gradient descent.
- **Curriculum and integrity.** The curriculum is fixed and public. Write integrity is needed only to read a device's state as evidence that a history was lived, not for the equivalence itself.
- **Not claimed:**
  - **No second-history resistance.** f need not be injective, and above c₁ ≈ 3.65 natural curricula have many valid histories.
  - **One-shot proof.** Presenting a history proves knowledge of a preimage, not that anyone lived it.
  - **Not new cryptography.** Any one-way function already gives identification and signatures. The contribution is the exact, machine-checked bridge between a physical learning law and one-way functions, and which parts of the law carry the hardness.

## Next steps

- **M5.** Prove the per-predicate timing certificate and drop the shape condition, so that the native key equivalence holds on the real device for every admissible life.
- **Pang's relation in Lean**, building on Braun's Lean development, so that the general Res(⊕) bound has no remaining hypothesis.
- **The predicate.** Carry the native bridges (M2–M5) over to the MAJ5∘XOR₃ gadget, and extend the Res(⊕) bounds to the AND term of x₀⊕x₁⊕x₂⊕x₃x₄.
- **Wider boxes in Lean.** Bring the Lean certificates to the wide-box designs.
- **Better constants** in the unconditional bounds.

---

## The exploration around it

The research runs as a kill loop: propose, look for prior art and killers, test, and either keep the idea or record why it died.

**Kept:**
- the learned key and its Goldreich equivalence;
- the natural key at c = 4–5;
- the three-ingredient law (silence guard, forward-only writes, whole doses);
- authorship erasure: content kept, author erased.

**Tested and closed** (reasons in [`RESULTS.md`](learning-manufacture/RESULTS.md)):

| Idea | Why it closed |
|---|---|
| A learned PUF | no fabrication entropy |
| "Physical" no-cloning by a new law | any classical state that can be read and rewritten can be cloned |
| Partial doses as extra entropy | a cut write signs its author |
| Re-living as key rotation or group key | re-living never returns the same state |
| A key generator that forgets by law | same as a classical streaming generator, and analog residues leak |
| Resilient Goldreich predicates from random guarded networks | guarded cells are monotone threshold gates, never resilient |
| A commitment grown by learning | hiding by plurality passes at c ≥ 4.5; binding fails, because the two pull in opposite directions |
| Reading at entry into the present | the gains leak through firing latency in the native law |

## Repository map

| Path | Content |
|---|---|
| [`PAPER.md`](PAPER.md) | paper draft |
| [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md) | full synthesis: methods, tables, closed ideas |
| [`learning-manufacture/ROADMAP.md`](learning-manufacture/ROADMAP.md) | milestones and kill tests |
| `learning-manufacture/lean/` | the Lean package: dichotomy, Goldreich equivalence, universality, native gadget, and the resolution, tree-like Res(⊕) and Polynomial Calculus bounds; `notes/` holds detailed write-ups |
| `learning-manufacture/lean-native/` | Lean bridges in kernel-R's native cell semantics (M1, M2, the gadget's cell match, M4, M5) |
| `learning-manufacture/lean-bridges/` | the map of bridges between the idealised network and the native cell |
| `learning-manufacture/dichotomy/` | order collapse, polymorphism census, native competition, read at entry, tolerance boxes |
| `learning-manufacture/hardness/` | attacks and lower bounds: algebraic degree, parity solvers, general Res(⊕), solver baselines |
| `learning-manufacture/natural/` | natural learners: plurality, stress tests, moments, density thresholds |
| `learning-manufacture/classification/` | which learning laws make the past hard to recover |
| `learning-manufacture/*/` | other studies, one folder each |

## Reproduce

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

The main Lean proofs form a standalone Lake package in `learning-manufacture/lean/`. It pins Lean v4.35.0 and Mathlib v4.35.0, the same as kernel-R.

```bash
cd learning-manufacture/lean
lake exe cache get   # download the prebuilt Mathlib
lake build           # builds every proof with warnings as errors, then runs the axiom audit
```

`Audit.lean` checks every declaration of the package. It fails the build if any of them depends on anything other than `propext`, `Classical.choice` and `Quot.sound`; a `sorry` would show up as `sorryAx`. GitHub Actions runs the same build on every push to `main` and on every pull request ([`.github/workflows/lean.yml`](.github/workflows/lean.yml)).

The native bridges in `learning-manufacture/lean-native/` import kernel-R's native cell semantics. They compile inside kernel-R's `research/recursive-learning/native` package; the steps are in [`lean-native/README.md`](learning-manufacture/lean-native/README.md).

Simulations: run each script from its own folder. Scripts that need the kernel-R model read its location from `KERNEL_R`; by default they look for a `kernel-R` checkout next to this repository.

## License

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0, under [LICENSE-docs.md](LICENSE-docs.md). This matches kernel-R.

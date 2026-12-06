# Kernel-R-Cryptography

Cryptography grown from the [kernel-R](https://github.com/HevisNico/kernel-R) learning law. A kernel-R cell writes only while it is silent, stops once it succeeds, learns forward only and writes in whole doses.

This repository asks one question: **can a key be lived rather than chosen?** In the key studied here:
- the secret is a learning history (which lessons were kept, in what order);
- the public key is the state that this history leaves behind.

The work is done with theory, simulation and machine-checked proofs (Lean 4).

## What is established

**Proved in Lean**
- **Breaking the learned key is exactly as hard as inverting Goldreich's one-way function.** This holds for the key whose curriculum is built from Goldreich's wiring. Both directions of the reduction are proved, the conversion maps are explicit, and the reduction is tight on the key-generation distribution. Files: [`lean/GoldKey.lean`](learning-manufacture/lean/GoldKey.lean), built on [`lean/OrderGoldreich.lean`](learning-manufacture/lean/OrderGoldreich.lean).
- **Cloning a learned device by learning alone means inverting a one-way function.** Manufacture by learning is OWF-complete.
- **A one-time memory made of learning**, together with history independence of behaviour, trace rigidity and the damage-map law. These are in kernel-R under `research/order-necessity/`.

**Measured** (simulation, in [`learning-manufacture/`](learning-manufacture/))
- **Recovering a learner's own past is NP-complete in general.** On natural random curricula its cost grows exponentially once lessons overlap enough. The transition starts near 2.2 lessons per port and is hardest around 4 to 4.5.
- **Overlap erases authorship but keeps content.** Above a threshold, the state still says *what* was learned and no longer says *which* lesson did the writing.
- **Partial doses leak.** A write cut short by the cell's own present signs its author, so anonymity needs whole doses.
- **The guards matter.** A standard stop-learning synapse (Brader–Senn–Fusi type) has an order-dependent final state, but its past is recoverable at polynomial cost at the sizes tested. The exponential behaviour appears tied to kernel-R's guards.

Failed ideas stay documented, with the reason each one failed. Examples: a learned PUF, which has no fabrication entropy, and "physical" no-cloning, which runs into the classical read/write barrier.

## Direction

The goal is a key whose security rests on the kernel-R law. The milestones below come with kill tests. Full plan: [`learning-manufacture/ROADMAP.md`](learning-manufacture/ROADMAP.md).

1. **Stress the natural key.**
   - Attacks: low-degree statistics, belief and survey propagation (including boundary lessons), and large instances.
   - Measure how much hidden entropy the secret keeps given the public state.
2. **Classification.** Test whether guarded learning laws are one-way above an overlap threshold while unguarded laws stay polynomial. Benchmarks: two-level cells, guards with depression, a larger stop-learning control.
3. **Theory.**
   - A Lean proof that each guard is necessary.
   - A second-moment proof that many histories fit one state above the threshold.
4. **Natural key to standard assumption.** Bring the natural random key (random curriculum, greedy packing) under a recognised hardness assumption, as `GoldKey.lean` already does for the designed curriculum.
5. **Device side.**
   - An interface that never cuts a write.
   - One-time signatures with lived keys inside the learning interface model.

## Layout

- [`PAPER.md`](PAPER.md): the paper draft, *Learning-only manufacture: a machine-checked OWF equivalence and a guarded-learning hardness law*.
- [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md): the full synthesis, with methods, tables, audits and failed ideas.
- [`learning-manufacture/ROADMAP.md`](learning-manufacture/ROADMAP.md): milestones and kill tests.
- `learning-manufacture/lean/`: Lean proofs (build instructions in `build.sh`).
- `learning-manufacture/*/`: simulation code and data, one folder per study.

Scripts that need the kernel-R model read its location from the `KERNEL_R` environment variable. By default they look for a `kernel-R` checkout next to this repository.

## License

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0, under [LICENSE-docs.md](LICENSE-docs.md). This matches kernel-R.

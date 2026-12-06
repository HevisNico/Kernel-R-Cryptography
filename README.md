# Kernel-R-Cryptography

Cryptography grown from the [kernel-R](https://github.com/HevisNico/kernel-R) learning law. A kernel-R cell writes only while it is silent, stops once it succeeds, learns forward only and writes in whole doses.

This repository asks one question: **can a key be lived rather than chosen?** In the key studied here:
- the secret is a learning history (which lessons were kept, in what order);
- the public key is the state that this history leaves behind.

The work is done with theory, simulation and machine-checked proofs (Lean 4). The full write-up is in [`PAPER.md`](PAPER.md): *Learning-only manufacture: a machine-checked OWF equivalence and a guarded-learning hardness law*.

## Main result

> **Recovering the past of a guarded learner is exactly as hard as inverting a one-way function. The hardness comes from three ingredients of the kernel-R law: the silence guard, forward-only writes and whole doses.**

### Proved in Lean 4
No `sorry`; only the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

- **Learned key = Goldreich's one-way function** ([`GoldKey.lean`](learning-manufacture/lean/GoldKey.lean), built on [`OrderGoldreich.lean`](learning-manufacture/lean/OrderGoldreich.lean)).
  - Any secret history yields a preimage, and any preimage yields a secret history.
  - The public state reveals f(x) and nothing else.
  - The conversion maps are explicit and run in linear time, and the reduction is tight on the key-generation distribution.
- **The secrets of the natural learned key are exactly the exact covers of what was learned** ([`Plurality.lean`](learning-manufacture/lean/Plurality.lean)).
  - Every such cover is reachable by some lived order, so the public state keeps the content and erases the authorship.
  - Without the silence guard no secret exists.
  - With free erasures every key inverts in linear time.
- **Supporting results in kernel-R** (`research/order-necessity/`): a one-time memory made of learning, history-independence of behaviour, trace rigidity and the damage-map law.

### Proved on paper ([`natural/moments/`](learning-manufacture/natural/moments/))
- **Uniqueness threshold.** Below c₁ ≈ 3.65 lessons per port, the lived history is the only one with high probability.
- **Isolation.** At any density, no other valid history lies within 54 / 42 / 35 % of the lived one at c = 4 / 4.5 / 5.

### Measured (simulation; sizes in [`RESULTS.md`](learning-manufacture/RESULTS.md))
- **The natural key survives every attack tried at c = 4–5:**
  - CaDiCaL;
  - MILP;
  - belief and survey propagation up to n = 1,500 (0 of 72 solved at n ≥ 120);
  - low-degree statistics, whose AUC is flat in n.

  The survey-propagation complexity is positive, consistent with the counted number of secrets. The density c = 3 is broken.
- **Hardness needs all three ingredients:**
  - without the guard, the final state is order-free;
  - with depression, cost collapses to about n^1.7;
  - with clipped doses, cost is at most about n^2.5.

  Only guarded, monotone, whole-dose laws show exponential-looking growth. A standard stop-learning synapse (Brader–Senn–Fusi type) stays polynomial at the sizes tested.

### What this is not
- **Not new cryptography.** Any one-way function already gives identification and signatures. The contribution is the exact, machine-checked bridge between learning and one-way functions, and which ingredients of the learning law carry the hardness.
- **Not unconditional.** The Goldreich equivalence assumes the device can be written only by learning (write integrity). Plurality above c₁ is still a conjecture, and exponential growth is not separated from high-degree polynomial growth at the sizes measured.

Failed ideas stay documented, each with the reason it failed. Examples: a learned PUF, "physical" no-cloning (the classical read/write barrier), partial doses (they sign their author), and re-living as key rotation.

## Direction

- **First route** (natural key under a standard assumption): written up. Its open problems are listed in `PAPER.md`.
- **Second route: the lived commitment.**
  - Commit by living on a public random curriculum, publish the learned state, and open by revealing the mistakes.
  - Hiding comes from the plurality of lived pasts. Binding comes from the hardness of finding two lives with the same state.
  - Milestones and kill tests: [`learning-manufacture/ROADMAP.md`](learning-manufacture/ROADMAP.md).

## Layout

- [`PAPER.md`](PAPER.md): the paper draft, *Learning-only manufacture: a machine-checked OWF equivalence and a guarded-learning hardness law*.
- [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md): the full synthesis, with methods, tables, audits and failed ideas.
- [`learning-manufacture/ROADMAP.md`](learning-manufacture/ROADMAP.md): milestones and kill tests.
- `learning-manufacture/lean/`: Lean proofs (build instructions in `build.sh`).
- `learning-manufacture/*/`: simulation code and data, one folder per study.

Scripts that need the kernel-R model read its location from the `KERNEL_R` environment variable. By default they look for a `kernel-R` checkout next to this repository.

## License

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0, under [LICENSE-docs.md](LICENSE-docs.md). This matches kernel-R.

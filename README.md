# Kernel-R-Unforgeable-Learning

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**Predictable before the run, or untraceable after it — never both.**

> In a learning system, a final state that can be computed before the run and a past that cannot be traced back exclude each other. Competition between lessons decides: a system can hide its past if and only if one of its lessons moves a reachable state. Learners that write only while they are wrong and never undo a write — kernel-R's analog cell, Rosenblatt's perceptron, SGD on the hinge loss — sit on the hard side: forging their past is NP-hard, and for keys built on expanding wirings, every proof that a forged state has no past is exponentially long in resolution and in DAG-like resolution over parities, and needs linear degree in polynomial calculus.

Here, **forging** means producing *some* admissible history that reaches the public state exactly. The results below follow this hardness from the dichotomy down to one open question: a superpolynomial circuit lower bound for recognising the possible outputs of a product map over $A_5$, which would give $\mathrm{NP}\not\subseteq\mathrm{P/poly}$.

## Main results

"Lean" means machine-checked against the standard axioms; "paper" means a written proof, refereed where stated. The [status table](#what-is-proved-what-is-checked-what-is-not-done) gives the exact scope of each formalisation.

### 1. The dichotomy, for every deterministic learning system (Lean)

Without competition between lessons, every admissible order ends at a closed formula of the curriculum: the final state is known before the run, as kernel-R computes it. With competition, composing copies of a system embeds every circuit exactly, and this happens exactly when some lesson moves a reachable state. On one cell the boundary is exact: a curriculum has a single final iff every covered port's clique of lessons is strong, a condition that no polynomial-time test captures for unbounded lessons unless P = NP. kernel-R's *room* condition is a sufficient local test. [`archive/PAPER-learning-systems.md`](archive/PAPER-learning-systems.md)

### 2. Forging or recovering a past is NP-complete (Lean reductions)

One guarded cell already suffices, and with 2-port lessons the order alone does. Across the grid of guarded laws on one cell, history recovery is in P or NP-complete, with two families open. On average, forging is equivalent to inverting a one-way function, in both directions. NP membership and the running times are on paper.

### 3. Proofs that a forged state has no past are exponentially long (Lean)

For random-like wirings with 3-forcing predicates, including the MAJ5∘XOR₃ learner: resolution needs size exp(Ω(n)), polynomial calculus needs degree Ω(n), and DAG-like resolution over parities needs size exp(Ω(n)) on bounded-degree expanders, by two independent proofs that use no unproved degree–size relation, and on uniform random wirings, through a pinned Lean proof of Pang's degree–size relation. Braun's generic subspace criterion applies with a separated space given by the Mikša–Nordström operator, and an alteration argument supplies its density. [`hardness/reslin-general/`](learning-manufacture/hardness/reslin-general/README.md)

### 4. Circuits made of kernel-R cells (Lean)

Inverter-free kernel-R networks need size 2^Ω(N^(1/4)/√log N) for Andreev's polynomial function and quasi-polynomial size for clique. With up to log n − 4 log log n inverters anywhere they still need superpolynomial size for a monotone NP function, and with Fisch(n) − 2 NOT gates exponential size for an NP function, one gate from NP ⊄ P/poly.

### 5. The perceptron and hinge-loss SGD (Lean, measured on data)

kernel-R's cell writes only while silent, never lowers a gain, and writes whole doses. The perceptron and hinge-loss SGD do the same, by exact theorems covering minibatches, bias and Pegasos. So deciding whether an example could have been left out is NP-complete, even given an honest history; any forgery yields a short vector of the update lattice; and one zero port certifies that a lesson was never written, without the data and without the order. A forger who plans the run is [measured separately](learning-manufacture/sgd-forgery/protocol/README.md). [Overview](learning-manufacture/OVERVIEW.md) · [real data](learning-manufacture/sgd-forgery/sms/results.md)

### 6. Down to the physical cell (Lean, within tolerance boxes)

Five bridges (M1–M5) prove that kernel-R's native analog cell executes the discrete model within a ±0.3 % box, so the dichotomy and the hardness hold for networks of real cells. [`lean-native/`](learning-manufacture/lean-native/README.md)

### 7. The host map over A₅ and the erased bit

Give each of $n$ vertices a hidden label in $A_5$, the group of even permutations of five objects. Each output of $F_H$ is the ordered product of the labels on one triple of vertices. Given only the output list, **could any labelling have produced it?**

- **It is the native question (Lean).** For the curriculum built from the list, the answer is yes exactly when an admissible history reaches the full state, and the reduction preserves circuit size. On designed hosts membership is NP-complete (paper), so a superpolynomial circuit lower bound for some family of $A_5$ hosts is equivalent to $\mathrm{NP}\not\subseteq\mathrm{P/poly}$. [`ImageBridge.lean`](learning-manufacture/lean/ImageBridge.lean)
- **Recognising a possible output (paper, refereed; Lean in part).** On random 3-uniform, 4-regular hosts, with high probability, polynomial-size constant-depth circuits with mod-$p$ gates cannot decide membership exactly, for each fixed prime $p$. A word program planted in a tree of constraints gives NC¹-hardness under non-uniform projections. Every degree-two test over $\mathbb F_p$ on the one-hot encoding has exponentially small distinguishing advantage. Lean checks the deterministic MOD projection (`ImageRung.lean`), with the host properties and the circuit bound as hypotheses.
- **The erased bit (paper, refereed; Lean in part).** Erase one output and ask for a fixed balanced bit $b(y_j)$ of the missing permutation. If every polynomial-size predictor has error at least $e^{-\sqrt n}$ on a family of good hosts for infinitely many sizes, then $\mathrm{NP}\not\subseteq\mathrm{P/poly}$; the rarity of incompatible completions behind this was completed in refereeing and has not been re-refereed. On random hosts the bit has error 1/2 − o(1) against AC⁰, and against AC⁰[p] for every p at size exp(n^{0.0967/h − ε}); products of local phases correlate with it at most $e^{-cn}$; MAJ∘THR circuits need exp(n^{0.1934 − o(1)}) gates for error $e^{-\sqrt n}$; and resolution refutations of its wrong value need width Ω(n) and size exp(Ω(n)). Lean checks the word gauge, the planted inner-product rectangle with Lindsey's lemma, and the resolution bounds (`WordGauge`, `PlantedRectangle`, `Lindsey`, `BitResolution`).

[Host map, §§1.13, 3.3, 3.6](learning-manufacture/last-gate/HOST-MAP.md)

### The open question

A superpolynomial lower bound for unrestricted circuits, for membership or for the erased bit at error $e^{-\sqrt n}$, would give $\mathrm{NP}\not\subseteq\mathrm{P/poly}$. It is open. Three facts constrain any proof:

- with the seeds fixed, every target above is a program over $A_5$, so these techniques stop at NC¹;
- explicit hosts $H'$ and $H''$ share every local property used so far and still have decoders of size $O(\sqrt n)$ and $O(n)$ in depth $O(\log n)$;
- the $\mathbb Z_2$ twin has an exact linear decoder on the same random hosts.

So a proof must use a property of the host that fails on $H''$ and a property of the group, such as perfectness, that fails for $\mathbb Z_2$. [`last-gate/`](learning-manufacture/last-gate/README.md)

## What is proved, what is checked, what is not done

| Claim | Proved in Lean | Checked | Not done |
|---|---|---|---|
| Predictable and untraceable exclude each other; competition is the boundary | every deterministic system | | |
| The exact boundary on one cell: a port is fixed iff its clique is strong; a single final iff every covered clique is strong | `StrongClique.lean` | brute force | single-final coNP-hardness with ≤ 3-port lessons (conjecture) |
| Composites of a system embed every circuit exactly iff a lesson moves a reachable state | every deterministic system; maps of linear size | | polynomial running time of the maps in Lean |
| Recovering or forging a past is NP-complete | the reductions: one guarded cell; the order alone already suffices with 2-port lessons | brute force | NP membership and running time in Lean (standard, on paper) |
| Guarded laws on one cell: history recovery is in P or NP-complete across the parameter grid; with 2-port lessons the order alone makes it NP-complete from threshold 2 | reductions and gadgets for every closed cell (`LawReduce`, `LawBands`, `LawPreload`, `LawHub`) | brute force | two open families (the CHF3 line; capped 2-port lessons) |
| Certificates that no history exists are large | resolution exp(Ω(n)); tree-like Res(⊕); polynomial-calculus degree Ω(n); DAG-like Res(⊕) exp(Ω(n)) on bounded-degree expanders (two independent proofs) and on uniform random wirings (with Attia Ahmed's Lean proof of Pang's relation, a pinned dependency) | parity-aware solvers | DAG-like Res(⊕) exp(Ω(n)) on uniform random wirings without Pang's relation |
| Inverter-free kernel-R networks need exponential size for an explicit NP function, superpolynomial size for clique | 2^Ω(N^(1/4)/√log N) for Andreev's polynomial function; quasi-polynomial for clique | | an exponential monotone bound for clique |
| With few inverter cells, kernel-R networks still need superpolynomial size | up to log n − 4 log log n inverters anywhere for a monotone NP function (Kardeş's recursive majority over Andreev's function), abstract inverter model; exponential size at Fisch(n) − 2 NOT gates for an NP function, one gate from NP ⊄ P/poly | | link to kernel-R's timed inverters; the last gate |
| Perceptron and hinge SGD are guarded learners; exact audits without an example are NP-complete | minibatches, bias, Pegasos | three text datasets: three regimes, edge near one feature per update | smooth losses, deep networks |
| A zero port proves a lesson was never written | every threshold; signed SGD and perceptron on split counters | 20,000 random lives | a test on the weights themselves (unsound) |
| Host-image membership reduces to deciding whether the full state has an admissible history | `ImageBridge.lean`, including circuit-size transfer | | superpolynomial size for unrestricted circuits |
| On typical A₅ hosts, image membership is outside AC⁰[p] for each fixed prime p and is NC¹-hard under projections | deterministic MOD projection in `ImageRung.lean`, conditional on host properties and the circuit bound | paper proofs and checks in [#48](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/48) | unconditional separation from ACC⁰ or P/poly |
| On random A₅ hosts the erased bit has error 1/2 − o(1) against AC⁰ and AC⁰[p]; MAJ∘THR and resolution bounds | the word gauge, the planted inner-product rectangle and Lindsey's lemma, the resolution width and size bounds (`WordGauge`, `PlantedRectangle`, `Lindsey`, `BitResolution`) | paper proofs, refereed, with numerical checks | any bound beyond NC¹; unrestricted circuits |
| kernel-R's native cell realises the discrete system | ±0.3 % box; honest-shape lives | ±7.76 % in simulation | wide boxes in Lean; a native interface |

The [detailed overview](learning-manufacture/OVERVIEW.md) gives the Lean names for the learning results.

## Scope

- **Average case:** forging is equivalent to inverting a one-way function, in both directions. Lean proves the exact embedding of every circuit and both counting inequalities; the polynomial running time of the maps is argued on paper.
- **Proof complexity:** the constants are astronomically large; exp(Ω(n)) for DAG-like Res(⊕) on uniform random wirings combines our PC-degree bound with Pang's degree–size relation (a preprint), whose Theorem 1.1 at p = 2, r = 1 is machine-checked in Lean by Attia Ahmed; without it, Braun's method loses a polylogarithmic factor there.
- **Machine learning:** linear models with hinge or perceptron losses and binary features. The lattice link is a reduction; real update lattices are measured, not assumed uniform.
- **Physical cell:** kernel-R's native cell model (`CELL.md`), lives of the honest shape for M5, the interface in the discrete model.

## Related work

Each half of the dichotomy has known relatives: order independence in abelian networks, Goldreich's local one-way functions, forged training histories in machine unlearning. What is specific here is the combination: the dichotomy for every deterministic learning system, unconditional proof-complexity bounds on its hard side, its transfer to the perceptron and hinge-loss SGD, and its realisation in a physical analog cell.

Braun (2026) on DAG-like Res(⊕) lower bounds and the generic subspace criterion, whose Lean code is vendored here under its MIT licence; Pang (2026) on a degree–size relation for resolution over polynomials (both preprints, not peer-reviewed), and Ahmed (2026) on its Lean formalisation at p = 2, r = 1, used here as a Lake dependency under its Apache-2.0 licence; Mikša and Nordström on polynomial-calculus degree; Liu and Pass (FOCS 2020, CCC 2022) on an NP-complete problem whose average-case hardness is equivalent to one-way functions; Tao, Yang and Zang (2026, preprint) on recognising CIS graphs; Thudi et al. (USENIX Security 2022) and Baluta et al. (CCS 2023) on forging SGD traces; Goldreich (2000) on local one-way functions; Mazurkiewicz traces and chip-firing on order independence. Details in the [overview](learning-manufacture/OVERVIEW.md).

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
| [`PAPER.md`](PAPER.md) | research draft: erased-bit prediction for the A₅ host map |
| [`archive/PAPER-learning-systems.md`](archive/PAPER-learning-systems.md) | the write-up of the dichotomy and its hard side |
| [`learning-manufacture/OVERVIEW.md`](learning-manufacture/OVERVIEW.md) | every claim with its Lean names; adversaries; native bridges |
| [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md) | every result, with its protocol |
| [`learning-manufacture/last-gate/`](learning-manufacture/last-gate/README.md) | host maps, circuit lower bounds and the open P/poly question |
| [`learning-manufacture/lean/`](learning-manufacture/lean/) | the Lean package (Braun's code in `BraunPort/`) |
| [`learning-manufacture/lean-native/`](learning-manufacture/lean-native/README.md) | bridges in kernel-R's native cell semantics |
| [`learning-manufacture/hardness/`](learning-manufacture/hardness/) | proof-complexity bounds and attacks |
| [`learning-manufacture/sgd-forgery/`](learning-manufacture/sgd-forgery/sms/results.md) | exact audits on real and synthetic data, and the audit protocol |
| `learning-manufacture/dichotomy/`, `natural/` | checks and natural learners |

## Origin, AI assistance and license

Companion of [kernel-R](https://github.com/HevisNico/kernel-R), which computes a network's final memory before the run; here, the other side: when the past can be secret, and how hard it is to recover. Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses; physical assumptions and results cited without formalisation (such as Pang's degree–size relation) remain subject to independent review.

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0 under [LICENSE-docs.md](LICENSE-docs.md).

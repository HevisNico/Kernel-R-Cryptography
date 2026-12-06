# Learning-only manufacture: a machine-checked OWF equivalence and a guarded-learning hardness law

**Nicolas Breuillaud**

Draft, December 2026.

---

## Abstract

*In one sentence:* predictable before the run, or untraceable after it, never both. In guarded learning, a final state computable before the run and a past that cannot be traced back exclude each other, and competition between lessons is the exact boundary (Lean, `Headline.lean`). With competition, recovering any admissible history from the final state can be exactly as hard as inverting Goldreich's one-way function.

We ask whether a cryptographic key can be *lived* rather than chosen. In the keys we study, the secret is a learning history (which lessons were kept, and in what order) and the public key is the state that history leaves in a learning device. The device obeys the kernel-R guarded learning law: a cell writes only while it is silent, stops once it succeeds, learns forward only, and writes in whole doses.

We prove two results in Lean 4, with no `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). (i) For a curriculum wired from Goldreich's local function, breaking the learned key is *exactly* inverting Goldreich's function: both directions of the reduction are proved, the conversion maps are explicit and linear-time, and the reduction is tight on the key-generation distribution. Given a write-integrity assumption, objects that stay unclonable under full read access therefore exist if and only if one-way functions exist, and guarded learning matter realises them. (ii) For the *natural* key, made from a random curriculum and a greedy learner with threshold 1, the valid secrets of a public key are exactly the exact covers of the written set W. Every exact cover can be reached by some lived order. Dropping either the silence guard or monotone writes makes the inverse trivial.

On paper we prove a uniqueness threshold for the planted model: below δ₁ = 2.1915 decoys per port of W (c₁ ≈ 3.65 lessons per port in natural units) the lived secret is the only one, with high probability. We also prove an isolation theorem: at any density, no other secret lies within 54 / 42 / 35 % of the lived one at c = 4 / 4.5 / 5. Plurality above the threshold (c₂ = c₁) stays a conjecture: the degree-conditioned second moment fails by a small exponent, e^{εN} with ε ≈ 0.001–0.003.

Measured evidence supports average-case hardness at c = 4–5. CaDiCaL cost grows about ×10 per +30 ports. SP and BP decimation solve 0 of 72 instances at n ≥ 120. Low-degree AUC is flat in n from 60 to 960, and the survey-propagation complexity is positive. The density c = 3 is exposed: BP lands exactly on the secret for 8–17 % of keys. Classification experiments indicate that hardness needs both the guards and monotone writes. These are presented as evidence, not theorems.

---

## 1. Introduction

Cryptographic keys are normally *chosen*: sampled uniformly and stored. Biological and artificial learners hold a different kind of secret, their own past. Two learners that lived different curricula end in different states. A state can sometimes be explained by many histories, and recovering *one* explaining history can be expensive. This paper asks whether that asymmetry can be made precise and turned into a key:

> **Can a key be lived rather than chosen?**

The secret is the history: which lessons were kept, in what order. The public key is the state that history leaves behind. Breaking the key means finding *some* history that a genuine device could have lived and that ends in the published state. This is the *inverse problem of learning*. A second reading is manufacture. If a genuine device can be written only by learning (a write-integrity seal), then cloning a device whose state is fully readable means solving that inverse problem. Unclonability then becomes a statement about computational hardness rather than physics.

The learning law is the idealised guarded cell of kernel-R [KR]. Its four properties (silence guard, stop on success, forward-only, whole doses) make order matter exactly where pulsed lesson sets compete. That is the source of everything below.

### Contributions

Each item is tagged **[Lean]** (machine-checked, no `sorry`), **[rigorous on paper]** (proof written, not formalised), or **[measured]** (simulation; sizes given).

1. **[Lean] OWF equivalence for a designed curriculum.** An honest cap-1 guarded network computes Goldreich's local function f(x)_j = P(x_{S_j}), for every n, m, wiring S and predicate P, whenever each output reads at least two distinct inputs. For the resulting learned key: any secret yields a preimage, and any preimage yields a secret (its honest life, 2n + 1 lessons). The public state reveals f(x) and nothing else. The reduction is tight on the keygen distribution (`GoldKey.lean`, on top of the 840-line `OrderGoldreich.lean`).
2. **[Lean] Secrets of the natural key are exact covers.** For the greedy t = 1 learner on any curriculum: the kept family is a maximal packing; every exact cover of W by curriculum lessons is the kept family of some reordering; valid secrets are *exactly* the exact covers of W; without the silence guard no secret exists; with free erase steps every key is inverted by a fixed linear-time map (`Plurality.lean`).
3. **[rigorous on paper] Uniqueness and isolation thresholds.** These are an exact first-moment formula for the number of other covers in the planted model, uniqueness below δ₁ = 2.1915 (2.2195 conditioned on degrees), and an isolation radius x_lo(δ) valid at every density. Mapped to the natural key through a measured density, they give c₁ ≈ 3.65.
4. **[measured] Plurality and its limits.** For c ≥ 4, W has more than one exact cover in almost every instance up to n = 180. Re-living a random order reproduces W with probability ≈ e^{−0.38n}, so a second secret cannot be obtained by living again.
5. **[measured] Hardness evidence.** This covers SAT/MILP scaling, SP/BP decimation, low-degree statistics and a planted-versus-null distinguisher. The density window c = 4–5 survives every attack tried; c = 3 does not.
6. **[measured] Classification evidence.** A two-level cell (t = 2) is at least as hard as t = 1. Adding weak depression to the guarded cell collapses hardness to ≈ n^1.7. A standard stop-learning synapse (Brader–Senn–Fusi type) stays polynomial-preferred (≈ P^3).
7. **Negative results.** We record ideas that failed and why: a learned PUF, "physical" no-cloning, partial doses, re-living as key rotation, and others.

We do not claim new cryptography: any one-way function already gives identification and signatures. The contribution is learning-theoretic: an exact, machine-checked link between *recovering a learner's past* and *inverting a one-way function*, and a characterisation of which ingredients of the learning law carry the hardness.

---

## 2. The kernel-R guarded cell

The base model is the idealised guarded-cell model of kernel-R (https://github.com/HevisNico/kernel-R; the model is `research/order-necessity/closure.py`, the Lean model `OrderNecessity.lean`, the native laws `model/CELL.md`). A verbatim copy of `OrderNecessity.lean` is shipped alongside our proofs.

**Law.**
- The device is a DAG of cells. Each port carries an integer gain in [0, C] (the cap).
- A *lesson* is a set of active external lines. Pulses propagate along the DAG.
- A cell *fires* iff the sum of its pulsed gains is at least its threshold θ.
- A pulsed cell that stays silent is in *error*. It adds one whole dose to every pulsed port, up to the cap.
- A firing cell writes nothing.

The four properties used throughout are:

| Property | Meaning | Where it matters |
|---|---|---|
| Silence guard | writes happen only in error | without it, the final state forgets order (Thm 4.5) |
| Stop on success | once the cell fires, the lesson writes nothing | creates *races* between lessons that share ports |
| Forward-only (monotone) | gains never decrease | with erasure, inversion is trivial (Thm 4.4); depression kills hardness (§7) |
| Whole doses | every write is one parameter-independent unit | a cut, fractional write signs its author (§8) |

**Single-cell, t = 1 specialisation.** Take one cell with θ = 1 and cap C = 1, ports {1, …, n}, and 3-element lessons. A lesson writes iff all its ports are still 0, and then sets them all to 1. Living a curriculum in some order is therefore the *greedy disjoint packing* algorithm. The kept lessons P are pairwise disjoint, and the written set is W = ∪P. Deciding whether the all-ones state is reachable from a curriculum of 3-sets is exactly X3C, so the general inverse problem is NP-complete. **[rigorous on paper]**; checked on 6,000 random instances with 0 disagreements.

**Threat model and the seal.** The attacker may read the full state of a genuine device. A genuine copy can be produced only by living a history on a genuine body; we call this assumption *write-integrity*. It is a hardware assumption, and we do not claim it follows from physics (§8). Under it, cloning means producing a lived history that reaches a public state.

---

## 3. Learned keys and the Goldreich equivalence

### 3.1 Construction

Fix n inputs, m outputs, a wiring S : [m] → [n]⁵ and a predicate P : {0,1}⁵ → {0,1}. Goldreich's function [Gol00] is f(x)_j = P(x_{S_j(1)}, …, x_{S_j(5)}). The network `net P S` has cap 1 and 2n + 35m cells.

- **Lines:** a_i, b_i, c_i for each input i.
- **Race cells:** R_{i,v} (θ = 1), with one port on a_i (v = 1) or b_i (v = 0) and one port on c_i.
- **Minterm cells:** M_{j,y} (θ = 5), one for each y ∈ {0,1}⁵, fed by R_{S_j(k), y_k}.
- **Merge cells:** Z_{j,v} (θ = 0), owned by the value P(y).
- **Readout:** O_j (θ = 1).

The lessons are A_i = {a_i, c_i}, B_i = {b_i, c_i} and E = {a_i, b_i : all i}.

Each input bit is an *order race*. The first lesson of pair i that is lived sets x_i, and stop-on-success locks the other. Second presentations train the minterm cells. The read lesson E then fires exactly the minterm of x restricted to S_j, and the readout records P. A history h is *admissible* if E is presented only after every pair has had at least two presentations. We write xOf(h) for the race-determined input. The honest life of x is `honest x`: each pair i presented twice with letter x_i, then E.

### 3.2 Statements (Lean)

From `OrderGoldreich.lean`, under the side condition hS ("every output reads at least two distinct inputs", which excludes only constant tuples; the standard XOR-AND predicate is allowed):

- `soundness`: every admissible history containing E ends in exactly post(f(xOf h)).
- `final_hiding`: two such histories end in the same state iff they have the same f(xOf h).
- `realisable`: for every x, `honest x` is admissible, contains E, has xOf = x and ends in post(f(x)).
- The phase lemmas `step_pre`, `step_E` and `step_post` carry the induction. `mt_silent` states that no minterm fires before E.

From `GoldKey.lean`, with IsKey(y, h) :⇔ Admissible h ∧ E ∈ h ∧ final h = post y:

| Theorem | Statement |
|---|---|
| `key_gives_preimage` | IsKey(y, h) ⇒ f(xOf h) = y |
| `preimage_gives_key` | f(x) = y ⇒ IsKey(y, honest x) |
| `keygen_correct` | IsKey(f(x), honest x) |
| `key_exists_iff` | (∃h, IsKey(y, h)) ⇔ (∃x, f(x) = y) |
| `public_key_inj` | post y = post y′ ⇔ y = y′ |
| `honest_length` | \|honest x\| = 2n + 1 |

All hold for every n, m, S, P satisfying hS. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. The proof was also cross-checked exhaustively in Python for n = 6–8 and m = 2–4: 0 spurious final states and 0 mismatches.

### 3.3 Tightness

Key generation samples x uniformly, lives `honest x`, and publishes (S, P, post(f(x))). Suppose an adversary finds a secret with probability ε in time T. Composing with xOf, which is linear time, gives an inverter of f on uniform x with probability ε in time T + O(|h|). Conversely, an inverter composed with `honest`, also linear time, breaks the key with the same probability. The two problems are therefore equivalent on the keygen distribution, with no loss in success probability and additive linear overhead in both directions. By `final_hiding`, the public key reveals exactly f(x), so nothing else about the history leaks through the state.

### 3.4 What this does and does not give

**It gives:**
- *OWF-completeness of learning-only manufacture.* Applebaum–Ishai–Kushilevitz [AIK06] compile every one-way function computable in ⊕L/poly (including every NC¹ candidate) into a local one. Hence hardness of standard assumptions transfers to finding a lived history. One caveat: AIK's local functions may use a different predicate per output, while `GoldKey.lean` fixes one P. The gadget's merge cells are already per output, so the generalisation is routine, but it is not formalised. The converse is immediate. History ↦ state is efficiently computable, so average-case hard manufacture *is* a one-way function. Given write-integrity, objects unclonable under full read access exist iff one-way functions exist, and guarded learning matter realises them.
- *Commitments verified by re-living* **[rigorous on paper]**. To commit, live x, fire E and publish the state s(f(x)). To open, reveal x; anyone re-lives x on any genuine body and checks bit-exact equality. Exactness comes from parameter-free whole doses. Binding needs f injective, and hiding rests on one-wayness.

**It does not give:**
- *Novel cryptography.* Any OWF already yields identification and Lamport signatures [Lam79]. As cryptography the result is neat, not new.
- *A natural key.* The curriculum is designed (Goldreich wiring); a random curriculum lived by a plain learner is a different ensemble (§4–§6). A gadget reduction to the natural ensemble is not expected. Its attribution hypergraph is locally tree-like, so no gadget-based reduction from Goldreich or planted 1-in-3 SAT can produce its distribution (a paper argument). This is the open problem of §9.
- *Physics.* The model is the atomic, cap-1 one. The seal is assumed, and the timed native cell (partial doses) is excluded by hypothesis.

A companion interface **[measured]** removes the trusted arbiter that enforces admissibility: "two or more lines" detectors with garble gain ≥ θ make every multi-line lesson a no-op in every state, and an early E is publicly detectable. Exhaustive BFS (n = 3, 4, 5; m = 1, 2) found 0 violations; an unprotected control at n = 3 admits 8 and 24 wrong-x histories.

---

## 4. Natural learners: secrets are exact covers

### 4.1 The natural key

- Draw k = c·n uniform 3-subsets of n ports; duplicates are merged.
- Live them in a uniformly random order through the single t = 1 cell. This greedy maximal packing yields P and W = ∪P.
- The public key is (curriculum, W). The secret is P, or any order that produces it.

No design is involved: this is a plain learner meeting random experience.

### 4.2 Statements (Lean, `Plurality.lean`)

`Plurality.lean` is a standalone model. Ports form any type with decidable equality. Lessons are arbitrary `Finset`s, with no size constraint. kept(U, c) is the greedy run from state U, and W(c) = final(∅, c). A secret for (c, w) is ValidSecret(c, w, P) :⇔ ∃c′ ~ c, kept(∅, c′) = P ∧ W(c′) = w, where ~ denotes permutation. ExactCover(c, w, P) :⇔ P is a sub-multiset of c, pairwise disjoint, with union w.

**Theorem 4.1 (maximality; `greedy_maximal`, `kept_maximal_packing`).** Every nonempty curriculum lesson meets W(c). The kept family is a sub-list of c, pairwise disjoint, with union W(c).

**Theorem 4.2 (reachability; `cover_reachable`).** Assume all lessons are nonempty. If P is a pairwise-disjoint sub-multiset of c with ∪P = W(c), then some reordering c′ ~ c (P first, then the rest) satisfies kept(∅, c′) = P and W(c′) = W(c).

*Idea.* By maximality every other lesson meets W = ∪P. So once P has been lived, every remaining lesson is blocked (`kept_of_packing`, `kept_of_blocked`).

**Theorem 4.3 (characterisation; `secret_iff_cover`, `plurality`).** For a genuine public key (all lessons nonempty, w produced by some order of c): ValidSecret(c, w, P) ⇔ ExactCover(c, w, P). Hence any two exact covers are both valid secrets. `plurality_example` exhibits, by `decide`, a 4-port curriculum with two distinct secrets {01, 23} and {02, 13}.

**Theorem 4.4 (monotonicity is necessary; `reset_trivial_secret`, `reset_secret_iff`).** Allow free erase steps (depression/reset) between guarded writes. Then for every w ⊆ ∪c, a fixed history computed in linear time from public data is a valid secret: erase each lesson's ports before living it, then erase everything outside w. The publicly reachable states are exactly the subsets of ∪c. *Scope:* this covers free erasures. Erasures that are themselves public curriculum steps are not formalised; §7 treats them experimentally.

**Theorem 4.5 (the silence guard is necessary; `unguarded_order_free`, `unguarded_no_secret`).** Without the guard (every lesson writes), the final state is ∪c for every order. A public (c, w) has a secret iff w = ∪c, and then every ordering is a secret. The secret carries no information.

All five theorems build warning-free (`-DwarningAsError=true`) and depend only on the three standard axioms.

### 4.3 What the characterisation means

Theorem 4.3 converts the cryptographic question into a combinatorial one. Breaking the natural key means finding an exact cover of W inside H_W, the curriculum triples contained in W. The key is *ambiguous* exactly when H_W has more than one perfect matching. One-wayness of natural learners is thus equivalent to average-case hardness of a well-defined "planted random X3C" problem. That problem is not a standard assumption.

Two further facts are proved on paper:
- *Weak hardness suffices* **[rigorous on paper]**. If every efficient algorithm fails on a 1/poly fraction of keys, the map (curriculum, order) ↦ (curriculum, W) is a weak OWF, and Yao amplification [Yao82] gives a standard one.
- *Locality of easy cases* **[rigorous on paper]**. Recovery is polynomial whenever attribution is local: ports with a single admissible lesson, pairwise or nested competitions, or acyclic or bounded-treewidth attribution hypergraphs. Hardness requires global attribution, meaning overlapping lessons that pack.

### 4.4 Measured plurality

The plurality study **[measured]** used Knuth's DLX in C (cap 1,000 or 10⁶ covers) and CaDiCaL 1.5.3, with 10–20 instances per cell.

| n | c = 3 | c = 3.5 | c = 4 | c = 4.5 | c = 5 |
|---|---|---|---|---|---|
| 60: instances with > 1 cover | 5/20 | 13/20 | 16/20 | 20/20 | 20/20 |
| 60: median covers | 1 | 2.5 | 29.5 | 65.5 | ≥ 1000 (capped) |
| 120: instances with > 1 cover | 0/20 | 10/20 | 20/20 | 20/20 | 20/20 |
| 90 (exact, 10 inst.): median covers | — | 2.5 | ≈ 63 | ≈ 6,900 | — |

- All 66,063 enumerated covers are maximal packings, as Theorem 4.2 requires.
- *Re-living does not reproduce W.* P(W′ = W) under a fresh order falls like ≈ e^{−0.38n}: 3.9·10⁻² at n = 12 and c = 3, and ≈ 10⁻⁶ at n = 45. There were 0 hits in 2.04 million re-lives at n ≥ 60. When W′ = W does occur (small n), P′ ≠ P in 70–98 % of cases.
- *Knowing P does not help.* The nearest other cover differs in ≈ 50–70 % of P's triples: median 16–20 triples at n = 120, 30–36 at n = 180, 56–68 at n = 240–300. Local swaps of ≤ 3 triples occur in 0 instances at n ≥ 120. Finding a second cover given P takes as long as finding any cover from scratch: 0.5–0.7 s at n = 120, and both searches time out at about 20 s for n ≥ 240 and c ≥ 3.5.
- *Caveat.* At n ≥ 240, no solver finds even one cover within 20–30 s, so plurality there is inferred, not measured.

The holder of a secret has no shortcut to a second one. Plurality is real witness ambiguity, but it does not allow group keys or key rotation by re-living.

---

## 5. Thresholds

Let N = |W|, m = N/3 = |P|, and let D = H_W \ P be the decoys, with M = |D| and **δ = M/N**, the number of decoys inside W per port of W. Z is the number of exact covers other than P, and a cover's distance from P is x = |P \ C|/m.

### 5.1 Structure of the natural key [sketch, matches simulation]

The differential-equation method gives |W|/n → 1 − (1 + 6c)^{−1/2}. At n = 6,000 this predicts 0.7706 / 0.8000 / 0.8204 against measured 0.7705 / 0.7982 / 0.8175 at c = 3 / 4 / 5. The measured natural densities are δ_nat = 1.699 / 2.454 / 2.847 / 3.249 at c = 3 / 4 / 4.5 / 5. These are 2–4 % above what a uniform W would give, because greedy preferentially covers high-degree ports.

### 5.2 First moment [rigorous on paper]

The planted model PL(N, M) has P a fixed partition of W and D a uniform M-subset of the T′ = C(N,3) − m other triples. A cover at distance r keeps m − r triples of P and partitions the freed 3r ports into r decoys that are not P-triples. Exactly,

  E[Z] = Σ_{r=2}^{m} C(m, r) · D_r · (M)_r / (T′)_r,  D_r = Σ_i (−1)^i C(r, i) · (3(r−i))! / ((r−i)! 6^{r−i}),

where (a)_r is the falling factorial. On 25–40 planted instances per cell with real (N, M), the DLX sample mean matches the formula (for example 145 against 115, and 2.7·10³ against 2.1·10³). With r = xN/3, the exponent per port of W is

  **φ(x; δ) = H(x)/3 + (x/3)·ln(3δx²/e²) + δ·g(x/(3δ)),  g(y) = −(1−y)ln(1−y) − y.**

For small x, φ ≈ (x/3)(ln(3δx) − 1) < 0, and covers at bounded distance r have expectation O(N^{−r}). The r = 2 term is 18δ²/N².

**Theorem 5.1 (uniqueness).** Fix δ < δ₁ = 2.1915. In PL(N, δN), P(Z ≥ 1) ≤ E[Z] = O(N⁻²). The same holds in the configuration model with a near-Poisson(3δ) decoy degree law for δ < δ₁^deg = 2.2195. *Proof:* Markov's inequality, the exact formula, Stirling bounds with explicit constants for r ≥ εN, and (Cr/N)^r for r ≤ εN. Transfer to the simple uniform hypergraph uses P(simple) = Ω(1). ∎

Mapping δ₁ through the measured δ_nat(c) gives **c₁ ≈ 3.65** (3.69 degree-conditioned). Two steps are not rigorous: using the measured δ_nat(c), and the natural-to-planted transfer (§5.5). Without the greedy bias the threshold would be c ≈ 3.74, so greedy lowers it by ≈ 0.10. The earlier estimate c* ≈ 3.55 came from a cruder G(N, p) model and is superseded.

**Theorem 5.2 (isolation radius).** For every δ and every x < x_lo(δ), where x_lo is the lower zero of φ(·; δ), with high probability no cover other than P lies within distance x·m of P. Numerically, x_lo = 0.54 / 0.42 / 0.35 at c = 4 / 4.5 / 5. *Proof:* as for Theorem 5.1, restricted to r < xm. ∎

Every other secret differs from the lived one in at least ≈ 54 / 42 / 35 % of its triples. This is why local search and swap moves never help.

### 5.3 Above the threshold

| c | δ_nat | φ* per port of W | typical distance x* | x_lo | SP complexity Σ (measured, n ≤ 1500) |
|---|---|---|---|---|---|
| 3 | 1.699 | −0.066 | — | — | −0.04 to −0.09 |
| 3.5 | 2.091 | −0.013 | — | — | — |
| 4 | 2.454 | +0.032 | 0.81 | 0.54 | +0.03 to +0.05 |
| 4.5 | 2.847 | +0.075 | 0.85 | 0.42 | +0.05 to +0.08 |
| 5 | 3.249 | +0.115 | 0.87 | 0.35 | +0.10 to +0.13 |

- The annealed cover entropy φ* matches the SP complexity Σ at every density.
- SP has W0 = 0: every variable is frozen in every cluster. Each cluster is therefore a single isolated cover, and quenched = annealed within error, with no sign of condensation.
- The predicted overlap of other covers with P (0.20 / 0.17 / 0.14 at c = 4 / 4.5 / 5) matches the measured 0.20 / 0.17 / 0.12–0.14.
- Where counts are complete, the median Z is within a factor ≈ 2 of E[Z]: 6,934 measured against 4.1·10³ predicted at n = 90, c = 4.5.
- *Finite size.* At c = 3.5, φ* = −0.013 is so small that E[Z] = 2.9 / 1.65 / 0.46 / 0.04 at n = 60 / 120 / 240 / 480. The measured "half unique" at n ≤ 180 is therefore pre-asymptotic and should become "unique w.h.p." for n ≳ 500. This is a testable prediction.

### 5.4 The plurality conjecture and the second-moment gap

**Conjecture 5.3 (plurality).** For δ > δ₁^deg = 2.2195 (c₂ ≈ 3.69), Z ≥ e^{(φ*−o(1))N} with high probability.

What is established:
- **Annealed second moment (Proposition, numerical).** E[Z²]/E[Z]² = e^{Θ(N)} with an excess of 0.003–0.008 per port for δ ∈ [2.2, 4]. The maximiser is positively correlated: both covers keep the same P-triples more often than independence predicts. 60–75 % of the excess comes from degree fluctuations.
- **Degree-conditioned second moment (computer-assisted, not interval-certified).** Conditioning on degrees in the configuration model leaves E[Z² | d]/E[Z | d]² = e^{εN} with ε ≈ 0.0030 / 0.0024 / 0.0017 / 0.0011 at δ = 2.25 / 2.47 / 2.82 / 3.27. This is reliable to about ±6·10⁻⁴, so it is clearly positive at δ ≤ 2.82 and marginal at c = 5. Paley–Zygmund gives only P(Z ≥ 1 | d) ≥ e^{−εN}: ≈ 0.85 at N = 70 and ≈ 0.6 at N = 200 for c = 4, which is not a high-probability statement.
- **Source of the gap.** Some P-triples are kept preferentially beyond what their degree weight explains: a soft backbone. This is the same extra information BP carries over degree features in the stress test (AUC 0.72 against 0.65–0.68 at c = 4).
- **Heuristic support for c₂ = c₁.** SP complexity equals φ*. ln Z = ln E[Z] + O(1), with sd 0.5–1.0 on real and planted keys at N ≤ 75. The quenched–annealed gap is at most ≈ 0.0012 per port.

**Route to closure.** The plan is to (a) condition the second moment on a richer local profile per P-triple (depth-2 type or BP field, in the spirit of BP-guided second moments [CP16]); (b) certify by interval arithmetic that the global maximum sits at the independent point; (c) compute the Laplace prefactor; and (d) apply small-subgraph conditioning [RW94, Jan95] to upgrade "≥ constant" to w.h.p. Cooper, Frieze, Molloy and Reed [CFMR96] carried out this programme for regular uniform hypergraphs. Our setting adds the planted P and a Poisson degree law.

### 5.5 Natural versus planted

All theorems in this section are stated for the planted and configuration models on W. The natural law of H_W given (W, P) weights P by the number of orders producing it. **[measured]** Inside W, nothing beyond (N, M) matters. Cover counts of natural keys match a degree-preserving shuffle, uniform decoys, and natural decoys with P redrawn: 250 instances at n = 60–90, all counts complete, with no difference beyond sampling noise. A proof of contiguity is open.

---

## 6. Hardness evidence

This section is entirely **[measured]**. None of it is a lower bound. Sizes are modest, and instance counts per cell are 4–20.

**Methodological warning.** If lessons are indexed in lived order, CaDiCaL's default decisions replay the greedy order, giving 0 conflicts at every size. All measurements below publish the curriculum sorted or shuffled. The leaky run is retained for the record.

### 6.1 Planted regular X3C (the designed-hardness baseline)

These instances have a planted exact cover plus configuration-model decoys, with every port in exactly d = 4 lessons, so degrees leak nothing. Medians:

| Attack | n = 240 | n = 360 | n = 480 |
|---|---|---|---|
| CaDiCaL | 0.35 s | 28 s | unsolved > 25 min |
| HiGHS MILP | 11–16 s | 205 s or time-out at 240 s | 2/2 unsolved at 1,500 s |
| WalkSAT-style | 0/5 | — | 0/5 (also 0/5 at n = 960) |
| BP + decimation | 0/6 (already from n = 120) | — | 0/6 |
| SP + decimation + restarts | 1/5 | — | 0/5 |

- At n = 600, both CaDiCaL and HiGHS time out at 2,400 s.
- The LP relaxation is fully fractional, BP/SP fixed points are exactly uniform (1/d), and local leak tests give AUC 0.49–0.51.
- The plant is typical under a size-biased null (all p ≥ 0.11) and almost always the unique solution (P(random cover) ≈ e^{−0.114n}).

### 6.2 Natural keys: SAT scaling and the density window

CaDiCaL median conflicts, 4 instances per cell, budget 2·10⁶:

| c = k/n | n = 60 | 90 | 120 | 180 | 240 |
|---|---|---|---|---|---|
| 3 | 6 | 118 | 42 | 649 | 267,896 |
| 4 | 130 | 879 | 8,094 | 214,780 | > 2·10⁶ (4/4 unsolved) |
| 5 | 112 | 880 | 6,930 | 82,836 | — |

At c = 4 the cost grows by roughly ×10 per +30 ports. An independent t = 1 series in §7 (6 instances per cell) gives ×8.2 per +30 (R² = 0.995) with rising local log-log exponents 5.7 → 8.7 → 7.4 → 10.9.

A density scan (660 instances, c = 1.5–6, n = 60–240) separates three phenomena:
1. A *core transition* near c ≈ 2.2, where the unit-propagation kernel goes from empty to giant. This is necessary for hardness.
2. An *exponential onset in n* from c ≈ 2.75. At c = 3.25, cost goes from 44 to over 300k conflicts between n = 60 and 240. For c = 3.25–6, nothing is solved within a few 10⁵ conflicts at n = 240.
3. A broad *cost peak* at c ≈ 4–4.5.

This is not a sharp computational phase transition.

Other attacks on natural keys fail to scale. Greedy restarts restricted to H_W found 0 covers in 120,000 tries per (c, n) (c = 4, 5; n = 60–240). CaDiCaL with BP or degree-feature phases gains a constant 2–4×, and n = 240 stays unsolved in 170 s. MILP, feature-ordered DPLL, packing local search, kernelisation and LP do not scale either; after unit propagation and failed-literal probing the kernel is essentially the whole instance.

### 6.3 Survey and belief propagation

SP [MPZ02] was run with warnings on the exactly-one constraints at y = ∞ and a joker-free initialisation. Decimation used 1 deterministic run plus 7 noisy restarts at n ≤ 450, and one run at n = 600–1500.

- The informative SP fixed point has W0 = 0 at every density. SP then reduces exactly to BP (AUC_SP = AUC_BP to 3 decimals).
- **c = 4 and 4.5:** 0 of 72 instances solved at n ≥ 120, by SP- or BP-decimation, including n = 1,000 and 1,500. Decimation stalls after covering 75–85 % of W.
- **c = 5:** a few successes at n ≤ 200, none at n ≥ 300.
- **c = 3 is exposed.** Σ < 0. BP/SP converges exactly onto P (AUC = 1) for ≈ 8 % of keys with a single run at n ≥ 200, and ≈ 17 % with 30 random initialisations (2/12 at n = 300 and at n = 800). This was still seen at n = 1,500 (1/4) but not at n = 2,000 (0/12, single run). A key distribution in which a tenth of keys break is not usable.

### 6.4 Low-degree statistics: flat in n

We used 24 local features of radius ≤ 2 (degrees, conflict counts, failed-literal probes, a local cover-survival score) with logistic regression and gradient boosting. Training pools held 30–60k triples, and testing was on fresh instances.

| c | LR, n = 60 | LR, n = 960 | BP marginal (n = 60 → 960) | top-\|P\| recovery (base rate) |
|---|---|---|---|---|
| 3 | 0.792 | 0.765 | 0.85 → 0.86 | 43 % (16 %) |
| 4 | 0.706 | 0.704 | 0.72 → 0.72 | 30 % (12 %) |
| 4.5 | 0.690 | 0.688 | 0.70 → 0.70 | 25 % (10 %) |
| 5 | 0.673 | 0.676 | 0.68 → 0.69 | 23 % (9 %) |

- Every AUC is flat within ±0.01 over a 16-fold range of n, so there is no low-degree amplification.
- At c = 4–5, the H_W degree sum alone gives 0.65–0.68. Richer features add 0.02–0.03, BP adds ≈ 0.01 more, and stacking adds nothing.
- Counts touching the outside of W carry no individual signal (AUC 0.49–0.50).
- The exact cover-frequency feature (n = 60, which requires enumerating covers) reaches 0.80 at c = 4. It always beats BP, but computing it is the hard problem itself.

### 6.5 Planted versus null: a global signal outside W

Real keys were compared with nulls matched in n, k and |W|. Against N2 (all other triples meet W) and N3 (also matching |H_W|), a 5-fold cross-validated logistic regression on 300 + 300 keys gives an AUC that rises from 0.67–0.74 at n = 120 to 0.97–0.99 at n = 1,920. Cohen's d grows like √n.

- *Cause.* Greedy covers high-curriculum-degree ports preferentially, so fewer outside triples meet W in exactly one port, and there are ≈ 2 % more triples inside W per port.
- *Consequence.* The full natural key is not a quiet planting, and any reduction must use a degree-corrected null.
- The signal is global and lives in triples *outside* W. Z depends only on (W, H_W), and inside W natural keys match planted nulls (§5.5). The signal produced no recovery gain.

### 6.6 Summary of the hardness evidence

| Density | Uniqueness | SP Σ | Message passing | Low-degree AUC | SAT growth | Status |
|---|---|---|---|---|---|---|
| c = 3 | unique w.h.p. (< c₁) | < 0 | lands on P for 8–17 % of keys | 0.77 / 0.85 (BP), flat | slower (≈ ×2.4 per +30) | exposed |
| c = 3.5 | finite-size regime | ≈ 0 | — | — | exponential onset | pre-asymptotic |
| c = 4–5 | plural (conjectured), isolated | +0.03 to +0.13 | 0 / 72 at n ≥ 120 | 0.67–0.73, flat | ×6–10 per +30 | survives |

No attack tried makes c = 4–5 easy at the sizes reached. About 80-bit security would require n in the thousands, where we have only message-passing data. Algebraic attacks were not tried.

---

## 7. Classification evidence

The **Classification Conjecture** says that guarded, monotone learning laws make history recovery exponentially hard above an overlap threshold c*(t, C), while laws lacking these ingredients stay polynomial. It is established class by class: unconditionally against resolution/CDCL (`HardHalf.lean`), next against low-degree, SQ and SoS algorithms, toward hardness against every algorithm. It belongs to the planted-CSP and Goldreich family studied by Applebaum, Feldman–Perkins–Vempala [FPV15], Allen–O'Donnell–Witmer [AOW15] and Kothari–Mori–O'Donnell–Witmer [KMOW17].

Everything in this section is **evidence, not theorem** **[measured]**. Every recovered history was re-simulated from zero and reproduced the public state exactly. Each cell had 6 instances, with CaDiCaL 1.5.3 and a budget of 2·10⁶ conflicts.

**Two-level guarded learner (t = 2, C = 2).** The inverse is to find lessons covering port p exactly g_p times, such that lessons sharing a saturated port form a forest.

| Series | n = 120 | 150 | 180 | 210 | ×/+30 (R²) | power fit (R²) |
|---|---|---|---|---|---|---|
| t = 1, c = 4 | 11,737 | 60,910 | 444,670 | ≥ 2·10⁶ | ×8.2 (0.995) | n^7.7 (0.988) |
| t = 2, c = 3 | 43,566 | 402,616 | ≥ 2·10⁶ | — | ×8.4 (0.981) | n^6.8 (0.934) |
| t = 2, c = 4 | 8,188 | 97,852 | 240,294 | 754,762 (2/6 uns.) | ×4.9 (0.983) | n^6.3 (0.969) |
| t = 2, c = 5 | 25,524 | 48,622 | 379,282 | 534,462 | ×5.6 (0.935) | n^7.1 (0.986) |

- t = 2 is at least as costly as t = 1 at equal size.
- At c = 3, where t = 1 stays cheap near the identifiability edge, t = 2 is the hardest series.
- Any power-law fit needs an exponent of 6–7. Exponential and high-degree polynomial growth cannot be separated by R² over n = 60–210.
- Kill test "t = 2 is polynomial": not triggered.

**Guards plus weak depression (t = 1).** A firing non-target lesson resets its dosed ports with probability q per port.

| q | n = 180 | n = 240 | n = 960 | Preferred fit |
|---|---|---|---|---|
| 0 (same instances) | 785,782 | ≥ 2·10⁶ (5/6 uns.) | — | exponential, ×8.5 per +30 (R² 0.990) |
| 0.05 | 2,704 | 12,448 | (130,728 at n = 360) | indistinguishable |
| 0.2 | 916 | 1,434 | 7,706 | n^1.7 (R² 0.950) |

Depression destroys hardness *with the guards still in place*. This is the experimental counterpart of Theorem 4.4: clears allow re-writes, so writers need not be disjoint and the inverse becomes loose. Kill test "guards plus depression stay exponential": not triggered.

**Stop-learning control (Brader–Senn–Fusi type [BSF07]).** The control uses binary synapses, potentiation and depression gated by a margin, patterns with 10 active inputs, and λ = mP/N = 4. The rule is the discrete form of the BSF rule, reconstructed and not checked line by line against the original paper.

- The final state depends on order in 100 % of instances once λ ≥ 1.
- Recovery cost rises ≈ 20× from λ = 0.25 to λ ≥ 3 and then levels off.
- Median conflicts are 2,831 / 33,268 / 137,791 / 221,807 at P = 16 / 32 / 48 / 64, and the single completed P = 80 run took 551,646.
- Fits: P^3.04 (R² 0.978) against exponential (R² 0.896). The hard tail is growing (2/3 of instances above 500k at P = 80), and P ≥ 96 was not reached.
- The inverse is very degenerate: the solver almost never returns the true order.

**Unguarded and clipped controls** (`classification/unguarded-control/`).
- **No guard ("write unless saturated"):** the final state is g_p = min(C, number of lessons containing p) for every order. There is no secret, and SAT needs 0 conflicts at every size tested (up to n = 960).
- **Guard plus per-port saturation:** every variant is fully order-dependent, but cost depends on whether a write can be clipped.
  - *Unclipped (t ≤ C):* every write adds a whole dose to all three ports. Cost grows ×2–9 per +30 ports: for (t, C) = (1, 1), 648k conflicts at n = 180 (c = 4); for (2, 2), censored at n = 180.
  - *Clipped (t > C):* cost stays flat to ~n^2.5; for example, (3, 2) needs 28k–59k conflicts at n = 360. A saturated port then only says "at least C writers", so the counting constraints become inequalities.
- **BSF with depression off:** still order-dependent, but *cheaper* than with depression (P^2.85; 64k conflicts at P = 128). Its margin gate sits in the clipping regime.

**Reading.** Making the past *costly* to recover is generic. At the sizes tested, exponential-looking, authorship-erasing hardness appears exactly when three ingredients hold together:
- the **silence guard**, needed in Lean and experimentally;
- **monotone writes**, needed in Lean for free erasure and experimentally for stochastic depression;
- **whole, unclipped doses**, with t ≤ C, needed experimentally. This matches the partial-dose audit, where a cut write signs its author.

Exponential and high-degree polynomial growth cannot be separated at n ≤ 180. The claim rests on the 3–5 decade cost gap between regimes that are equally order-dependent.

---

## 8. Limitations and negative results

### 8.1 Limitations

- **The seal.** Write-integrity is a hardware assumption. Other physical write paths exist (FIB, e-beam, UV; glutamate uncaging in tissue).
- **Classical clone barrier.** Any classical law whose state can be read and rewritten at its working precision can be cloned. Security must therefore come from complexity, not from the substrate.
- **The model is atomic.** In the timed native cell, partial doses must be excluded by the interface (refractory entry, delayed delivery). Otherwise the inverse becomes a linear programme. The timed interface has not been simulated.
- **Natural key versus standard assumption.** No reduction is known. A reduction to LWR is ruled out: LWR needs a public matrix, linear outputs and wrap-around arithmetic, whereas here the matrix is the secret and the cap saturates.
- **Sizes and statistics.** Few instances per cell; n ≤ 2,000 for message passing and ≤ 600 for complete solvers. Exponential and degree-6 polynomial growth are not separable at n ≤ 210. The work is exploratory and not preregistered.
- **Theorems are model theorems.** Thresholds are proved for planted and configuration models, and the natural-to-planted transfer is measured, not proved.
- **Second-moment computations** are numerical maximisations without interval certificates.

### 8.2 Ideas tested and killed

| Idea | Why it failed |
|---|---|
| Learned strong PUF (body certification) | Full-dose identities make fabrication mismatch carry no entropy (H = 0 without history; 400 devices per setting, 0.3–3 % mismatch). History gives 0.6–2 bits per cell, below the 31–46-bit interface budget. A model-based attacker predicts 0.97–0.99 after 5–10 queries. |
| "Physical" no-cloning / write-side room budget | An emulator needs no room, and physical constants are measurable. Classical physics prices manufacture but never forbids it; every route reduces to a read/write resolution gap or a seal. |
| Partial doses as extra hardness | The opposite: every port written by a cut lesson gets the same fractional part, so a cut write signs its author. Labels propagate and break the isolated-cluster structure, and fractions also leak partial order. Anonymity needs whole doses. |
| Re-living for group keys or key rotation | P(W′ = W) ≈ e^{−0.38n}; 0 hits in 2.04·10⁶ re-lives at n ≥ 60. |
| "Swallow, never cut" as hardness | The attacker needs only some consistent history, and swallowing adds freedom. It survives only as the cut-free interface mechanism. |
| Twin cells (shared remainder; mutual tuning) | A positive secrecy rate needs an eavesdropper coarser than about 0.05 pulse-width. Speed-up-only learning leaks through the transient (cf. KLJN [Kis06]). |
| Remainder or hidden-subspace keys; chaos asymmetry; 0+ ring | Steerable and readable by timing; physical-only security; synchronisation and OGY control; EM sensing. |
| "Identity = history" shared between exact twins | Twins need a dealer or a common source. Per cell, the interface budget exceeds the entropy, so the state is readable. |
| Interface where every read writes, as a new primitive | Essentially stateful tamper-proof hardware, where one-time memories and programs are known [GISVW10]. It is a model result; the one new twist is Lamport keys made of lived packings. |

---

## 9. Open problems

1. **Plurality via conditioned second moment and small-subgraph conditioning.** Find a local conditioning (BP field or depth-2 type) under which the second-moment excess vanishes, certify the maximum, and apply small-subgraph conditioning. This would prove c₂ = c₁ and Z = e^{(φ*+o(1))N} w.h.p. A natural-to-planted contiguity result, for example via the differential-equation method for greedy jointly with the H_W degree profile, would carry it to the natural key.
2. **Natural key to a standard assumption.** Do for the random-curriculum greedy key what `GoldKey.lean` does for the designed one. Options are a reduction from planted 1-in-k SAT or Goldreich's function (gadgets are excluded by local tree-likeness, so it must be distributional), or a proof that OWFs exist iff the natural ensemble is hard on average. Lower bounds against restricted classes (low-degree, SQ, SoS) for planted random X3C at c = 4–5 would be a meaningful intermediate step, consistent with the flat AUC of §6.4.
3. **Sufficiency of the classification.** Is "guarded + monotone + whole doses" sufficient for exponential recovery cost above c*(t, C), and is each ingredient necessary under realistic (public, non-free) erasure? This needs an unguarded monotone control, larger BSF sizes (P ≥ 96), and t ≥ 3. Formalising necessity for public erasure steps is open.
4. **Exposed densities.** Why does BP sit exactly on P for a constant-ish fraction of c = 3 keys, and does that fraction decay with n?
5. **Device side.** Simulate the timed interface that never cuts a write, and measure the cut rate and fractional-attribution AUC. One-time signatures with lived keys in the learning interface model are also open.

---

## Reproducibility

All material is in the public repository *Kernel-R-Unforgeable-Learning* (https://github.com/HevisNico/Kernel-R-Unforgeable-Learning), under `learning-manufacture/`. Code is MIT-licensed; documents, proofs and data are CC BY 4.0.

| Path | Contents |
|---|---|
| `lean/OrderGoldreich.lean` | Goldreich gadget: soundness, hiding, realisability (840 lines) |
| `lean/GoldKey.lean` | Key ↔ preimage equivalence (§3) |
| `lean/GoldAudit.lean` | Axiom audit |
| `lean/Plurality.lean` | Natural key: maximality, reachability, characterisation, guard and monotonicity necessity (§4) |
| `lean/OrderNecessity.lean` | Unchanged copy of the kernel-R base model |
| `goldreich/`, `interface/` | Exhaustive Python/C checks of the gadget and the arbiter-free interface |
| `hardness/`, `quietness/` | Planted X3C generator, X3C equivalence check, CDCL/MILP/DLX/local search/BP attacks, quietness and SP |
| `natural/` | Natural greedy ensemble; `scaling.txt`, `threshold/`, `attacks/` |
| `natural/plurality/` | Cover enumeration (`dlx.c`), re-living, second-cover search |
| `natural/moments/` | First and second moments, finite-N formula, natural-vs-planted nulls |
| `natural/lsa-stress/` | SP/BP decimation, low-degree features, planted-vs-null distinguisher |
| `classification/` | t = 2, guards + depression, scaled BSF control; `exp1_leaky_order.jsonl` kept as a warning |
| `bsf-comparison/` | Original stop-learning control |
| `one-time-memory/`, `timed-presents/`, `puf-entropy/`, `keys/` | Side studies and killed ideas |

**Lean.** Build against kernel-R's pinned Lean/Mathlib package. First run `lake build` (or `lake exe cache get`) in `$KERNEL_R/proof/lean`, then:

```bash
cd learning-manufacture/lean
KERNEL_R=/path/to/kernel-R ./build.sh OrderGoldreich
KERNEL_R=/path/to/kernel-R ./build.sh GoldKey
KERNEL_R=/path/to/kernel-R ./build.sh GoldAudit
KERNEL_R=/path/to/kernel-R ./build.sh Plurality
```

`build.sh` compiles with `-DwarningAsError=true`. Each file ends with `#print axioms` for its main theorems.

**Simulations.** Scripts that need the kernel-R model read its location from `KERNEL_R`, and by default look for a `kernel-R` checkout next to this repository. Run each script from its own folder, for example `cd hardness && python3 x3c.py 1 200`, or `cd natural/plurality && gcc -O2 -o dlx dlx.c && ./run_all.sh`. Seeds, budgets and solver versions are listed in each folder's `results.md`: CaDiCaL 1.5.3 and 1.9.5 via pysat, HiGHS, and scikit-learn.

**Base model reference.** kernel-R commit `b421e64ce` (PR #213).

---

## References

- [AIK06] B. Applebaum, Y. Ishai, E. Kushilevitz. Cryptography in NC⁰. *SIAM J. Comput.* 36(4), 2006 (FOCS 2004).
- [AOW15] S. R. Allen, R. O'Donnell, D. Witmer. How to refute a random CSP. *FOCS* 2015.
- [BSF07] J. M. Brader, W. Senn, S. Fusi. Learning real-world stimuli in a neural network with spike-driven synaptic dynamics. *Neural Computation* 19(11), 2007.
- [CFMR96] C. Cooper, A. Frieze, M. Molloy, B. Reed. Perfect matchings in random r-regular, s-uniform hypergraphs. *Combin. Probab. Comput.* 5, 1996.
- [CP16] A. Coja-Oghlan, K. Panagiotou. The asymptotic k-SAT threshold. *Adv. Math.* 288, 2016.
- [FPV15] V. Feldman, W. Perkins, S. Vempala. On the complexity of random satisfiability problems with planted solutions. *STOC* 2015.
- [GISVW10] V. Goyal, Y. Ishai, A. Sahai, R. Venkatesan, A. Wadia. Founding cryptography on tamper-proof hardware tokens. *TCC* 2010.
- [Gol00] O. Goldreich. Candidate one-way functions based on expander graphs. *ECCC* TR00-090, 2000.
- [Jan95] S. Janson. Random regular graphs: asymptotic distributions and contiguity. *Combin. Probab. Comput.* 4, 1995.
- [Kis06] L. B. Kish. Totally secure classical communication utilizing Johnson(-like) noise and Kirchhoff's law. *Phys. Lett. A* 352, 2006.
- [KMOW17] P. K. Kothari, R. Mori, R. O'Donnell, D. Witmer. Sum of squares lower bounds for refuting any CSP. *STOC* 2017.
- [KR] kernel-R: a guarded learning law. https://github.com/HevisNico/kernel-R
- [Lam79] L. Lamport. Constructing digital signatures from a one-way function. SRI Technical Report CSL-98, 1979.
- [MPZ02] M. Mézard, G. Parisi, R. Zecchina. Analytic and algorithmic solution of random satisfiability problems. *Science* 297, 2002.
- [RW94] R. W. Robinson, N. C. Wormald. Almost all regular graphs are Hamiltonian. *Random Struct. Algorithms* 5, 1994.
- [Yao82] A. C. Yao. Theory and applications of trapdoor functions. *FOCS* 1982.

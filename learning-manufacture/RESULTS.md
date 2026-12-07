# Learning-only manufacture: unclonability from the learning law

Exploration, not preregistered. The base model is the idealised guarded-cell model of
[kernel-R](https://github.com/HevisNico/kernel-R) (`research/order-necessity/closure.py`; Lean `OrderNecessity.lean`;
native laws `model/CELL.md`). Reference commit: kernel-R `b421e64ce` on branch `research/history-rewrite` (PR #213).

Results are tagged:

| Tag | Meaning |
|---|---|
| **Lean** | machine-checked, no `sorry` |
| **checked** | exhaustive or measured |
| **conjecture** | open |

## The model in one paragraph

- A DAG of cells. Each port carries an integer gain in [0, C].
- A lesson is a set of active external lines.
- A cell fires iff its pulsed gains sum to at least θ.
- A pulsed silent cell (an error) adds one dose to every pulsed port, up to the cap. A firing cell writes nothing: it stops on success and learns forward only.
- Order matters exactly where pulsed sets compete. This and the hidden-memory results are in kernel-R.

## Main result: cloning means inverting a one-way function

**Threat model.**
- The attacker may read the original's full state.
- A genuine copy can be written only by learning, i.e. by living a history. That is the write-integrity seal, discussed below.
- Cloning therefore means finding a lived history that reaches a public target state: the *inverse problem of learning*.

**1. The inverse problem is NP-complete** (checked, with a paper proof).
- At one cell with t = 1, a lesson writes iff all its ports are 0, so the written lessons are pairwise disjoint.
- The all-ones state is reachable iff the 3-set curriculum has an exact cover (X3C).
- Check: 6,000 random instances, 0 disagreements (`hardness/x3c.py`).

**2. Goldreich reduction** (Lean: `lean/OrderGoldreich.lean`, 840 lines; audit `GoldAudit.lean`).
- An honest cap-1 network computes Goldreich's local function f(x)_j = P(x_{S_j}) for any n, m, subsets S and predicate P.
- Construction:
  - Each input bit is an *order race*: the first-lived lesson of pair i sets x_i, and stop-on-success locks the other.
  - Minterm cells are trained by the second presentations.
  - A read lesson E fires exactly the minterm of x restricted to S_j, and a readout records P.
- Theorems, under the side condition "no output reads the same bit in all five positions":
  - `soundness`: every admissible history containing E ends in exactly post(f(x)), where x is the race-determined input.
  - `final_hiding`: two such histories give the same final state iff they have the same f(x).
  - `realisable`: every x is reached by an honest history.
  - Phase lemmas `step_pre`, `step_E`, `step_post`.
- Axioms used: `propext`, `Classical.choice`, `Quot.sound`.
- Exhaustive Python check (`goldreich/`): n = 6–8, m = 2–4, 0 spurious finals, 0 mismatches.
- Consequence: finding a lived history that reaches the public state is as hard as inverting Goldreich's function. By Applebaum–Ishai–Kushilevitz, this extends to one-way functions computable in ⊕L/poly (which include factoring, discrete log and LWE), not to every one-way function; for every one-way function, see the circuit-compiled learner in `lean/HardHalf.lean`. The converse is trivial: average-case hard manufacture is a one-way function.
- So, given write-integrity, **objects unclonable under full read access exist iff one-way functions exist**, and learning matter realises them.
- Prior-art search (author's audit): certificates of authenticity and physical one-way functions rest on physical randomness. No computational "hardness of manufacture" through a learning write channel was found.

**3. Average-case hardness of planted X3C** (checked; `hardness/`, `quietness/`).
- Instances: planted exact cover plus configuration-model decoys, so every port lies in exactly d lessons and degrees leak nothing.
- Results at d = 4 (medians):

| Attack | n = 240 | n = 360 | n = 480 |
|---|---|---|---|
| CaDiCaL | 0.35 s | 28 s | unsolved after > 25 min |
| HiGHS MILP | 11–16 s | 205 s, or time-out at 240 s | 2/2 unsolved at 1,500 s |
| Algorithm X (MRV) | 339k nodes | — | — |
| WalkSAT-style local search | 0/5 | — | 0/5 (also 0/5 at n = 960) |
| BP + decimation | 0/6 (already 0/6 from n = 120) | — | 0/6 |
| Survey propagation + decimation + restarts | 1/5 | — | 0/5 (d = 5: 0/5 from n = 120) |

- The LP relaxation is fully fractional.
- Local leak tests: AUC of planted vs decoy triples is 0.49–0.51.
- Quietness: the plant is a typical solution (size-biased null: solution count and overlap rank all p ≥ 0.11).
- At d = 4, random instances almost never have a cover (P ≈ e^(−0.114 n)), so the plant is almost always the unique solution.
- On regular instances, BP and SP fixed points are exactly uniform (1/d), hence uninformative.
- About 40% (SP) to 80% (BP) of the plant must be revealed before message passing locks onto it.
- Large sizes (`hardness/large/`): at n = 600, both CaDiCaL and HiGHS time out after 2,400 s. Runs at n = 720 and 960 are in progress.
- Caveats: few instances per cell; sizes up to about 1,000; no algebraic attacks tried. About 80-bit security needs n in the thousands.

## One-time memory made of learning

- **Lean**, in kernel-R `research/order-necessity/Lean/OrderOTM.lean`:
  - Two keys in dual rail. The first non-empty read erases both by the learning rule (every key cell in error learns to 1).
  - Gates and outputs sit at the cap and record nothing (the saturation sink).
  - Along any read sequence, the exposed analog view depends on at most one key.
  - Exactly one write per bit.
- **Spike-level access** (checked, `one-time-memory/`): the adversary may force any source neuron and record every spike, but cannot pulse a single synapse or read sub-threshold potential.
  - 15 designs pass exhaustive adaptive checks.
  - 9 erase by cap clipping. 6 push the other key into the 0+ margin, where it is kept but no spike expresses it.
  - Boundary on 3 designs: sub-threshold injection breaks them, and so does synapse-level access.
  - With synapse access a single cell cannot work: 0 of about 2.7M tables. A firing read writes nothing, so the other key stays readable.
- **Cell-local presents** (checked, `timed-presents/`):
  - "Shield" attack: a cell inside its present admits nothing, so it escapes erasure.
  - Fix: the garble gain is at least θ, so both key cells enter their presents together. With this fix, both mechanisms (clipping and the 0+) survive with fixed presents.
  - If the present's length tracks learning, every write becomes observable and every design breaks.
- **Lemma** (paper): with identical spike transcripts, two states merge only through cap clipping. Forgetting without telling needs saturation.

## Interface-bounded strong PUF: tested and killed (checked, `puf-entropy/`)

**Idea.** The damage law and `card_traces_le` (Lean, kernel-R) bound everything an attacker can extract through the interface by B = room × log2(writer sets). If the cell's 0+ response had entropy H ≥ B + 128 bits, model-building would be impossible information-theoretically.

**Setup.** The native R cell (engine), with fabrication mismatch of 0.3–3%, 400 devices per setting.

**Results.**
- **Mismatch carries no entropy.** The full-dose identities make every whole dose parameter-independent (Δz = 0.6, Δb = 0.1). With no history, or with a shared history, all devices answer identically: H = 0.
- **Lived history gives about 0.6–2 bits of min-entropy per cell,** with a generous ceiling of 6–8 bits.
- **B is 31–46 bits per cell,** so H < B at every array size.
- **The device saturates within 20–39 queries** and then always fires.
- **A model-based sequential attacker,** using the public simulator, predicts the original device with 0.97–0.99 accuracy after 5–10 queries.

**Lesson.** R's robustness to fabrication, which is a design goal backed by theorems, is exactly what makes it a poor PUF. Individuality in R comes from history, not from the body.

## Natural learners: can a learner recover its own past? (preliminary, `natural/`)

**When the past is recoverable.** It depends on whether each written port's writer can be identified locally, not on whether history is "order" or "quantity".
- Recoverable in polynomial time when attribution is local:
  - ports with a single admissible lesson;
  - pairwise or nested competitions (Lemma L orientations);
  - acyclic or bounded-treewidth attribution hypergraphs.
- NP-hard when attribution is global: overlapping lessons that pack, as in single-cell X3C. This is order-only: at t = 1 a lesson writes once.

**Natural instances, not planted-regular.**
- Setup: a random curriculum of k random 3-sets on n ports, and a random lived order. The cell builds a random greedy maximal packing with union W.
- Recovering any history amounts to an exact cover of W by lessons inside W.
- At k/n = 1–2, CaDiCaL solves it with 0 conflicts up to n = 2,400: attribution is nearly forced.
- At k/n = 4, n = 300 (|W| ≈ 246), CaDiCaL fails on 2 of 2 instances within 2M conflicts.
- A transition seems to separate a recoverable past from a computationally sealed one once experiences overlap enough.

**Scaling** (`natural/scaling.txt`; CaDiCaL median conflicts, 4 instances per cell, budget 2M):

| k/n | n = 60 | n = 90 | n = 120 | n = 180 | n = 240 |
|---|---|---|---|---|---|
| 3 | 6 | 118 | 42 | 649 | 267,896 |
| 4 | 130 | 879 | 8,094 | 214,780 | >2M (4/4 unsolved) |
| 5 | 112 | 880 | 6,930 | 82,836 | — |

The cost grows by roughly ×10 per +30 ports at k/n = 4: exponential growth on natural, unplanted-by-design instances.

**Theory** (`natural/sim.py`, `over.py`, `sig.py`). Sections P1–P3 are proved; S1–S3 are sketches that match simulation.
- **P1, inverting = finding a cover.** Inverting the map (lessons, order) → (lessons, W) is exactly finding a perfect matching of the lessons inside W, H_W.
- **P2, weak hardness suffices.** If every efficient algorithm fails on a 1/poly fraction of instances, the map is a weak one-way function, and Yao amplification gives a standard one-way function.
- **P3, no gadget reduction.** H_W is locally tree-like, so no gadget-based reduction from Goldreich or planted 1-in-3 SAT can produce this distribution. No standard-assumption reduction is known.
- **S1, structure.** The differential-equation method gives |W|/n → 1 − (1+6c)^(−1/2), where c = k/n, and the extra-lesson density inside W, which matches simulation at n = 3,000.
- **S2, first moment.** The expected number of covers per port turns positive near c* ≈ 3.55. So k/n = 4 sits just above the point where extra covers appear, which is the regime where planted problems are typically hardest. This matches where the solver cost explodes.
- **S3, solution space.** At n = 60–90, c ≤ 3 gives 1–2 covers, and c = 4 gives 3–638 covers. Overlap with P is 0.2–0.55, and the backbone is about 0: an isolated-cluster picture.
- **Status.** One-wayness of natural learners is equivalent to average-case hardness of a "planted random X3C" problem. That problem is well defined, but it is not a standard assumption.

**Density scan** (`natural/threshold/`, 660 instances, k/n = 1.5–6, n = 60–240). Three distinct things appear, and none is a single sharp "irrecoverability" step.
- **A core transition:** the unit-propagation kernel of the attribution hypergraph goes from empty to giant around k/n ≈ 2.2. It is all-or-nothing within an instance and is necessary for hardness.
- **An exponential onset in n, from k/n ≈ 2.75:**
  - at k/n = 3, cost goes 26 → 2,930 conflicts from n = 60 to 240;
  - at k/n = 3.25, it goes 44 → over 300k;
  - for k/n from 3.25 to 6, nothing is solved within a few 10⁵ conflicts at n = 240.
- **A broad cost peak at k/n ≈ 4–4.5,** where instances have tens to hundreds of covers.
- **The true history stops being identifiable at k/n ≈ 3.3.** Below that density P is the unique cover (but the problem is easy); above it, many covers exist.
- **Honest framing:** this is a core transition followed by exponential-in-n hardness, plus loss of identifiability at about 3.3. It is not a sharp computational phase transition.

**Attacks on natural instances** (`natural/attacks/`, `natural/restart.py`). None makes the problem easy.
- **Greedy-restart attack:** rerun random sequential packing restricted to the lessons inside W, with fresh orders. 0 exact covers in 120,000 tries for each (c, n) with c = 4, 5 and n = 60–240.
- **Strongest attacks:** CaDiCaL with BP-marginal or degree-feature phases gains a constant factor of 2–4×.
  - Growth stays super-polynomial: at c = 4, 5, cost goes from about 10⁴ to about 2·10⁵ between n = 120 and 180, and n = 240 is unsolved in 170 s.
- **Other attacks also fail to scale:** MILP (zero, greedy-like and random objectives), DPLL with feature ordering, BP decimation, WalkSAT-style packing search, kernelisation, LP.
  - The kernel left after unit propagation and failed-literal probing is essentially the whole instance.
  - The LP solution is mostly fractional.
- **Greedy-bias features carry weak signal:** AUC 0.65–0.72 for degree features. BP marginals reach 0.68–0.73 at c = 4, 5, and 0.80–0.89 at c = 3, rising with n.
  - c = 3 is the most exposed density.
  - c ≈ 4–5, just above the cover-count threshold e²/3 ≈ 2.46 lessons per port of W, is the hardest.
- **Not yet tried:** survey propagation or reinforced BP at c = 3; better exactly-one encodings; larger samples.

**Open.** Three questions remain:
- whether the transition is sharp;
- whether the cost grows exponentially above it;
- whether other attacks fail too (BP, MILP, local rules exploiting the greedy bias).

If confirmed, ordinary learners would become one-way functions spontaneously, with no design.

## Candidate law: overlap erases authorship but keeps content (audited, under test)

**Statement.** In stop-on-success learning matter there is an overlap threshold c*, around 3.55 lessons per port at t = 1, such that:
- **Below c*,** the record determines the life. The authorship of every written trace (which experience wrote it) is unique and recoverable.
- **Above c*,** the learner keeps exactly what it learned (which ports are written: its competence), but irreversibly loses who taught it. Many lives fit the same self. Identical states behave identically under every future, including lesion and relearning, so no experiment can tell which life was lived. Finding even one consistent life is computationally hard.

**How it is achieved.** No erasure mechanism is involved: the learning law plus overlap does it.

**Neural prediction.** Pattern separation would keep a learner below c*, which preserves source memory. Above c*, source memory should fail sharply with input overlap, while item memory stays intact.

**What would make it a law:**
- (a) universality beyond t = 1, including an external model (Brader–Senn–Fusi);
- (b) average-case hardness surviving the attacks;
- (c) support from existing source-memory data.

## Other surviving results (paper, audited)

- **Commitments verified by re-living.**
  - Live a secret x, fire E, and publish the device in state s(f(x)).
  - To open, reveal x. Anyone re-lives x on any genuine body and checks bit-exact equality.
  - Exactness comes from R's parameter-free whole doses.
  - Binding needs f injective. Hiding rests on one-wayness.
- **Reduction for fabrication-invariant bodies.** Every proposed key reduces to one of three cases:
  - a one-way function evaluated by matter;
  - a secret distributed by a dealer or a common source;
  - a stored secret readable through the interface.

## Bridge M1: the native cell executes the batch step of the idealised network (Lean, `lean-native/`)

`native_batch_step` is proved in kernel-R's native hybrid-cell semantics, with no open obligation. It holds for a 3-port cell at rest, with fabrication parameters in the ±0.3 % or ±10 % box and thresholds in the `BatchConfig` range. For a duplicate-free batch S delivered simultaneously, the execution reaches rest with b unchanged, and exactly one of two things happens:
- **the cell fires exactly once,** and every gain is unchanged;
- **the cell stays silent,** every port of S ends at min(z + dose, log cap), and the other ports are unchanged.

**Uniqueness** (`native_batch_step_unique`). Every complete execution has the same end state, the same b and the same firing date.

**Supporting results:**
- **The monotone firing score.** Firing is monotone in Σ_{p∈S} e^{z_p} and in S (`batchFires_mono`, `batchFires_subset`).
- **A fire writes no b.** No MARK section is active at the firing instant (`early_quiet`).
- **The overlapping multi-port write.** Overlapping ERROR sections each deposit exactly one dose (`settle_write`).
- **Clipping at the cap** (`settle_write_clipped`).

**Checks.**
- No `sorry`.
- Only the axioms propext, Classical.choice and Quot.sound.
- kernel-R's native audit passes with the modules included: 6,643 declarations from 88 modules.

**Building.** These files compile inside kernel-R's `research/recursive-learning/native` package; see `lean-native/README.md`.

## Tree-like Res(⊕): an exponential lower bound for almost all wirings, for 3-forcing predicates (Lean: `lean/TreeResLin*.lean`)

**Claim.** For a predicate in which any 3 positions can be set to force either output bit, such as maj5, consider all but a 128K⁴/n fraction of wirings (K = 4e⁵Δ). For each of them, every tree-like Res(⊕) certificate that a public state has no lived history has size 2^(Ω(n)). No computational assumption is used.

**Proved in Lean** (no `sorry`; the audit checks 2270 declarations, standard axioms only).
- **The model.** Linear clauses over GF(2), tree-like Res(⊕) proof trees and parity decision trees, with soundness and size-preserving conversions both ways. Also a general Prover–Delayer lemma: a Delayer that scores K points forces 2^K leaves.
- **`pdt_lower_bound`.** For a 3-forcing predicate on a wiring satisfying `Expands S s`, every refutation has at least 2^K leaves whenever 4K ≤ 3s.
- **`treeResLin_exp_linear`, `treeResLin_exp_linear_maj5`.** The random-wiring statement, with size ≥ 2^⌊n/(2M)⌋ and M = ⌈64K⁴⌉. It reuses `card_not_expands_le`. Refutations exist for unsatisfiable targets (`canonCNF_pdt_complete`), so the bound is not vacuous.
- **What the bound for xorAnd must use.**
  - `xorAnd_not_forcing`: xorAnd is not 3-forcing.
  - `xor5_pdt_refutation`: pure parity has the same resolution lower bounds, yet a parity-tree refutation with 32m + 1 leaves.

  So a bound for xorAnd must use its x₃x₄ term. It is stated as `XorAndTreeResLinHard` in `TreeResLinScaffold.lean`.

**Scope.**
- **Constants.** The exponent is about n/(1.6·10¹³Δ⁴). It is consistent with the measured guess-and-determine rates for xorAnd, which are an upper bound for a different predicate.
- **maj5 and the one-way side.** maj5 correlates with its inputs, which weakens it as a one-way predicate. Joining a forcing part to a resilient part is the next step.
- **Next.** Regular and DAG-like Res(⊕).

## The dichotomy relativizes; the compiler has linear size (Lean, `lean/Oracle.lean`)

**Proved** (no `sorry`, standard axioms only).
- `dichotomy_relativizes`: for every system whose step may query any oracle (`List Bool → Bool`), adaptively, `owfComplete_iff_moves`, `dichotomy_all_systems` and `secret_needs_noncommuting` hold verbatim. `dichotomy_relativizes_oneQuery` covers the single-query form.
- `prediction_excludes_secret_rel`: the guarded-network theorem holds with the Goldreich predicate given as an oracle.
- `flip_side_depends_on_oracle`: an oracle can decide which side of the dichotomy a system falls on, but never breaks the dichotomy.
- `compiler_size`: the universal compiler uses 2(n+G)+2m copies, total wiring at most 6·(2(n+G)+2m), and admissible histories of exactly 2(n+G)+2m lessons. All three are linear in the circuit size.

**Consequence.** By Baker–Gill–Solovay, any separation argument built on these theorems must add an ingredient that fails relative to some oracle. Candidates in this development:
- the native cell's dynamics (guard counts, monotone gains, bounded writes);
- the history ring used combinatorially;
- the resilience and girth of MAJ5∘XOR₃;
- proof lengths for fixed formulas.

## Bridge M5: b carried across lessons; the key equivalence on the real device for lives of the honest shape (Lean + simulation, `lean-native/M5/`)

**Claim.** b only rises, by 1/10 per protected MARK section up to 11/10, and only in FIRE batches whose pulses arrive on several dates. Race cells keep b = 2/25. With one change to M4, the guard `oE` arriving at 49/20 instead of 7/10, carrying b changes nothing observable. The native key equivalence then holds on the real device with b never reset, for lives of the honest shape.

**A correction.** An earlier reading attributed M4's failure under carried b to the drift of b itself. The cause is the guard's timing. With the guard at 7/10, the tree roots reach the readout 0.78–0.90 after its FIRE, and each such lesson adds two protected MARK sections there. The bounded interface that reading proposed is not needed by the device: its flagged failures were extra doses on `oE`, a port already at its `Net` cap.

**Validation.**
- The single-cell simulator is identical bit for bit to `cell.py`.
- Event-exact network runs with b carried: 36/36 bounded histories exact on every port, and 24/24 unbounded 47-lesson lives with no functional failure.

**Proved in Lean** (no `sorry`, standard axioms only).
- `skewedFireStepCarried`: the skewed FIRE step at any carried b in [0.07, 1.1].
- `sameDateStepWide` and `skewedFireStepBand_at`.
- The b invariant along every life.
- **`native_keys_iff_preimage_star`**: the key equivalence on the real device, for lives of the honest shape (each pair at most twice; E, R, F at most once).

**Open.**
- **`CarriedTimingStar`.** The per-predicate network timing certificate, checked numerically with minimum margin 0.40.
- **Removing the bounded-shape condition.** It is needed by the proof, not by the device.

**Update** (`M5/Cert.lean`, `NetCert.lean`, `StarB.lean`, `Device.lean`, `CertXorAnd.lean`, `CertMaj.lean`). The timing statement now follows from a decidable network certificate (`netCertB_sound`), with a recovery budget tracked along the life. 1944 local certificates for xorAnd and MAJ5 are checked in Lean, and 352 bounded lives pass numerically. `native_keys_iff_preimage_device` holds assuming the certificate on the histories considered. Two points stay open: the certificate's coverage of all reachable states, and lives that repeat E after R, which break the readout physically.

## Bridge M4: timing between cells; the native key equivalence on the native network (Lean, `lean-native/M4/`)

**Claim.** Run in kernel-R's native semantics, the native gadget's network realises every gadget lesson cell by cell. Hence lived histories correspond exactly to preimages on the native network, for every device in the ±0.3 % box.

**Proved in Lean** (no `sorry`; the 29 main theorems use only the standard axioms).
- `Network.lean`: the native execution of one lesson of any `Net`, composed cell by cell through kernel-R's acyclic-network lemma (`phys_eq_of_cells`).
- `Latency.lean`: the FIRE-date window and 7 rational latency certificates.
- `Gadget.lean`: arrival and FIRE windows for every cell type and lesson (`timing_*`). In the read lesson, at depth 5, the root fires in [1.833, 2.441] and the readout in [1.96, 2.922]. The worst slack is 0.131. Then `gadget_M4CoincidenceOn` and **`native_keys_iff_preimage`**, whose only hypothesis is a `Device` in the box.
- `SkewFire.lean` (with `SkewFlow`, `SkewTimeline`, `SkewRun`): `skewedFireStep`, M1's FIRE branch for pulses on different dates, with a minimal arrival lead of 1/20. All M4 certificates use leads ≥ 0.055.
- **Design change:** the physical OR cells use gains 39/10 with cap count 1. Gains of 2 break the readout when one read lesson follows another. `fire_match` and `step_match` show the `Net` model is unchanged. No re-timing cell is needed.

**Open.**
- **Drift of b across lessons (bridge M5).** M4's interface restarts each lesson at b = 2/25. On the real device b carries over. Only the guard `oE` needs to move, to 49/20; see the M5 section above.

## The M3 gadget's cells match the native cell along admissible histories; only M4 remains (Lean, `lean-native/NativeGadgetM2.lean`)

**Claim.** Every cell of the native gadget behaves as its `Net` counterpart on every (state, lesson) pair that an admissible history presents. Hence the native gadget's key ↔ preimage equivalence holds assuming only the timing between cells (M4).

**Proved in Lean** (no `sorry`; the 42 main theorems use only the standard axioms).
- `NetMatchOn`, `agreeOn`: M2's agreement on an invariant set.
- `race_table`, `det_table`, `read_table`: the per-cell pulsed-set table along admissible histories.
- Native parameters per cell type (dose 3/5, cap 4), each certified for the ±0.3 % box by a `decide +kernel` interval check, with slack 8–25 %.
- `gadget_M2CellMatchOn` and **`native_keys_iff_preimage_M4On`**.
- `gadgetCells_not_M2CellMatch`: the unrestricted `M2CellMatch` of the M3 scaffold is false for native cells, because non-admissible orders can make a native detector fire where the `Net` cell stays silent. The restricted form is what the key equivalence needs.

**Remaining.** M4, the timing between cells along admissible histories.

## Bridge M3: a gadget made only of native cells keeps the key equivalence (Lean: `lean/NativeCells.lean`, `lean/NativeGadget.lean`)

**Claim.** There is a gadget whose cells all have at most 3 ports and threshold 0, or threshold 1 with cap 1. That is exactly the fragment the native cell realises (bridge M2). For Goldreich's function and for every circuit, the gadget keeps the same correspondence between lived histories and preimages as the original gadget.

**Proved in Lean** (no `sorry`; the audit covers 2811 declarations, standard axioms only).
- `Net.NativeCells` defines the native fragment, and `Net.step_eq_cell` decomposes one network lesson cell by cell. Each cell then acts as M2's single cell on its pulsed ports.
- **Design.** With θ ≤ 1, firing alone cannot compute an AND, so the gadget computes it with a write: a detector writes its port only when its inhibitor (an OR of the disagreeing literals) is silent. A read lesson carries the written minterm through 2-input OR trees and erases it. This works for arbitrary per-output predicates and any wiring.
- `keys_iff_preimage`, `key_iff_sat`, `gold_key_iff_sat`: histories reaching `post y` correspond exactly to preimages of y. The constraint system is the same as `HardHalf.goldCSP`, so the resolution bounds apply unchanged.
- `circuit_transfer`, `converse_transfer`, `goldEmbedding`: the circuit compiler, both counting inequalities, and a `Universal.Embedding`.
- **Size.** 2n + 159m cells (the original gadget has 2n + 35m), keys of length 2n + 3. Logic depth: 2 non-learning layers in the write lesson, 5 in the read lesson.

**Findings.**
- **The original two-port race cell has no native counterpart, even on reachable states.** It would need one dose to at least double a gain, but e^dose ≈ 1.82 < 2. The new race cell has a third port and satisfies M2's matching condition as stated.
- **Detector and readout cells are realisable only on reachable states.** M2's matching condition must therefore be stated on an invariant set.

**Open, as named statements in `NativeGadgetScaffold.lean`.**
- `M2CellMatch`: M2 at the reachable (state, pulsed set) pairs of each cell. As stated it is too strong: it also covers states reached by non-admissible orders, where a native detector fires and the `Net` cell does not. So it is false for native cells, and `native_keys_iff_preimage` in the scaffold is vacuous for them. The follow-up proves the restricted form along admissible histories, which is all the key equivalence uses.
- `M4Coincidence`: timing between cells.

`native_keys_iff_preimage`, the key equivalence for the native network, is proved from these two statements.

## Bridge M2: the native cell realises a discrete lesson system, and the dichotomy applies to it (Lean, `lean-native/NativeLesson*.lean`)

**Claim.** If lessons are spaced, kernel-R's native cell executes, lesson by lesson, a discrete system of whole doses with certified cap counts. That system satisfies the dichotomy: without competition the final gains are given by a formula of the curriculum, and with a moving lesson the system is OWF-complete. This holds for every device in the ±0.3 % box, and for any device with a 1/8000 margin around its own firing level.

**Proved in Lean** (no `sorry`; the 39 main theorems use only the standard axioms).
- `native_lesson_step`, `native_lesson_run` and their uniqueness versions: the step-for-step realisation, with b unchanged along any spaced lesson sequence.
- `native_final_formula`, `native_owfComplete`, `native_dichotomy`: the two halves for the native cell.
- `agree`, `nativeRace`: agreement with a one-cell `Net` for θ ≤ 1 at fan-in ≤ 3, including the race cell.
- `one_dose_cap_fires`: a port that caps in one dose always fires, so cap-1 cells with θ ≥ 2 need a re-design (bridge M3).
- `t2BoxMargin`, `box_realises_nominal`, `nominal_dichotomy`: every device in the ±0.3 % box realises the same nominal system. The proof is a certified rational interval check over 1152 cases, run by `decide +kernel`.
- `device_realises_own_system`, `device_dichotomy`: the per-device version, needing only a 1/8000 relative margin.

**Scope.**
- **Remaining box dependence.** It is only in M1's hypotheses: `BatchConfig` thresholds, rest, the b band, spacing ≥ 24, same-date pulses.
- **How the boxes compare.** The box in the M1 statement perturbs fewer constants than the 41-constant simulation box of `dichotomy/native-robustness/`. Aligning the two is the next step.
- **Still open.** Bridges M3 (a fan-in-3 gadget), M4 (timing at depth) and M5 (spacing in long lives) remain.

## Universality for every deterministic system (Lean: `lean/Universal.lean`)

**Claim.** Take any deterministic system and compose copies of it, where a lesson may depend on a bounded number of other copies. Such compositions can carry every Boolean circuit, and so every one-way function, **if and only if** some lesson moves some reachable state.

**Proved in Lean.**
- `owfComplete_iff_moves`: `OWFComplete T ↔ ∃ reachable s, ∃ a, T.step s a ≠ s`. The compiler `circuitEmbedding` is 6-local. Each copy serves as a write-once flag, and each wire is carried on two rails.
- `Embedding.paths_iff_preimage`, `Embedding.transfer`, `Embedding.converse_transfer`: in a compiled system, the admissible histories reaching the public state of y correspond exactly to the preimages of y. Both counting inequalities hold for every adversary.
- `owfComplete_of_race`: a race (the first of two lessons decides a recorded bit) suffices. `counter_no_race_but_owfComplete` shows a race is not necessary: composition itself creates the non-commuting pair (`Embedding.not_commuteOn`).
- `not_owfComplete_of_frozen`: a system in which no lesson moves any reachable state embeds only constant circuits.
- `dichotomy_all_systems`: the three statements together, for every system and every curriculum.
  - Without competition, the final state is predictable and every admissible history is a valid path.
  - With a race, recovering a history is equivalent to inverting an arbitrary circuit.
  - A frozen system carries nothing hard.
- `netRace`, `dichotomy_net`, `goldEmbedding`: the guarded network is an instance. Here a single native network embeds every circuit with at least 2 wires.
- `Audit.lean` checks 1938 declarations of the package (including `Universal`) and finds only the standard axioms.

**Scope** (details in `lean/notes/Universal_results.md`).
- **Resource bounds.** The maps are polynomial-time by construction, with 2(n+G)+2m copies, but this is not stated as a complexity theorem.
- **Starting state.** Copies start at a reachable state. A setup phase from the initial state is not formalised; it is not needed when that state is the initial one, as in `netRace`.
- **One network.** A composite of network copies is not proved to be a single `OrderNecessity.Net`. The single-network statement is `goldEmbedding`.
- **Hardness.** OWF-completeness is a reduction. That some circuit family is hard to invert remains the one-way-function assumption.

## MAJ5∘XOR₃: one predicate for both the proof bounds and one-way resilience (Lean: `lean/MajXor*.lean`, `lean/PCSubst.lean`; checked: `hardness/majxor/`)

**The predicate.** 15 inputs in 5 blocks of 3. Each block gives its parity, and the output is the majority of the 5 parities. It is 2-stifled, balanced, of algebraic immunity 3 and 2-resilient. r = 3 is the smallest block size with resiliency ≥ 2.

**Proved in Lean** (no `sorry`; the audit checks 3758 declarations, standard axioms only; the only named hypothesis is `PangDegreeSize`).
- `ext_csp_iff`, `mx_keys_iff_preimage`, `mx_nativeCells`, `mx_size`. The native gadget (`NativeGold.net`, unchanged) runs on an extended CSP in which the 5m block parities are extra race bits, forced by XOR checks. Lived histories correspond exactly to preimages of MAJ5∘XOR₃. Size: 2n + 964m cells, logic depth unchanged.
- `stifled2_majXor` for every r ≥ 1.
- `majXor3_pc_degree`: PC degree > s/(1092·d₀) on expanding wirings. With `PCSubst` (Boolean and local completeness, substitution), the bound carries over to the extended CNF (`ext_pc_degree_char2`).
- `pc_hardness_random15`, `ext_pc_hardness_random`: the random-wiring version for 15-ary scopes.
- Assuming `PangDegreeSize`: `resLin_ext_random` gives Res(⊕) size exp(Ω(n)) on the extended CNF, and `resLin_certifies_no_mxkey`.

**Measured** (fits at small n).
- CDCL: log₂ time ≈ 0.32–0.40·n.
- Gauss–Jordan CDCL: 0.36–0.42·n, never faster than plain CDCL.
- Guess-and-determine: 0.60–0.62·n, against 0.09–0.16·n for xorAnd.
- At equal time (about 60 s), r = 3 stops near n ≈ 45–50, xorAnd near n ≈ 200–300.
- **r = 2 is broken:** a spectral attack plus clean-up finds preimages in polynomial time at Δ ≥ 2.

**The noisy-quadratic structure** (`hardness/majxor/noisy-quadratic/`). MAJ5 equals 1 + e₁ + e₂ of the block parities except on all-equal blocks, so each output is a quadratic equation true with probability 15/16. Three attacks fail at linear stretch:
- Degree-2 linearisation keeps an n-dimensional null space at every m.
- The noisy outputs are unobservable, and the exact relation has degree 7.
- The spectral attack that breaks r = 2 sees no signal up to n = 2000 for Δ from 1.5 to 10, because 2-resilience kills every Walsh coefficient of weight ≤ 2.

The known sub-n² tools act only from m ≳ n^1.5.

**Scope.**
- Pang's relation is assumed.
- The random version covers r = 3 only.
- The general-field transfer loses a factor r.
- The constants are astronomical (M ≈ 10³³Δ⁴).

## General Res(⊕): a linear PC degree bound in Lean, and an exponential Res(⊕) bound through Pang's relation (`lean/LemmaG*.lean`, `hardness/reslin-general/`)

**Status.** Lemma G and its random-wiring version are proved in Lean, with no `sorry`; the audit checks 3479 declarations, standard axioms only. The only unproved link is Pang's degree–size relation (arXiv 2610.00837, an unrefereed preprint). It is stated as the named Prop `PangDegreeSize` in `LemmaGScaffold.lean`.

**In Lean.**
- `PCBasic`, `PCReduce`: Polynomial Calculus over any field with Boolean axioms, its soundness, clause polynomials, Razborov's criterion, and normal forms.
- `PCExpander`: the Mikša–Nordström theorem (Thm 3.8) in the case used here (`Frame.mn_no_refutation`).
- `lemmaG_degree`: for every target and every field, PC degree > (1−2ε)s/(6·d₀·C(k−1,2)). `lemmaG_forcing3` gives degree > s/(72·d₀) for 3-forcing predicates such as maj5 on `Expands` wirings.
- `pc_hardness_random`, `maj5_pc_hardness_random`: for all but a (128K⁴ + 144MΛ)/n fraction of wirings, PC degree > ⌊n/(72MΛ)⌋. A union bound on variable occurrences replaces the bounded-degree hypothesis.
- `ResLin` (DAG-like Res(⊕)) with its soundness. Assuming `PangDegreeSize`, `resLin_hardness_random` gives Res(⊕) size ≥ exp(⌊n/(72MΛ)⌋²/(2048n)), and `resLin_certifies_no_key` links refutations to "post y has no lived history".

**The chain.**
1. **The object.** A 2-stifled predicate: for every pair of positions and either output bit, the other positions can be fixed to force that bit. For k = 5 this is `Forcing3` of `lean/TreeResLin*.lean`; maj5 is an example. The wiring has bounded variable degree and |N(T)| ≥ (k−1−ε)|T| for |T| ≤ s, with ε < 1/2. `Expands` gives this with ε = 1/4.
2. **Lemma G.** For every target y, Polynomial Calculus over every field (GF(2) included) needs degree > (1−2ε)s/(6·d₀·C(k−1,2)) = Ω(n) to refute the canonical CNF. The proof applies Mikša–Nordström, Thm 3.8 (no excluded clauses; (k−2)-subsets of the scopes as variable groups). The core step was checked exactly: 0 violations on the 59 small clusters where a constant fix exists.
3. **Pang.** PC degree > D ≥ max(32, 8w) gives Res(⊕) size ≥ exp(D²/(2048n)). Hence size exp(Ω(n)) for DAG-like Res(⊕).
4. **The learner.** `key_iff_sat` and the native gadget of `lean/NativeGadget.lean` cover any 5-input predicate. Certifying that a public state cannot be forged is therefore exactly refuting this CNF.

**Scope.**
- **Constants.** The provable constants are tiny: degree > 4·10⁻¹¹·n at k = 5, Δ = 1.5, from the first-moment expansion bound. The bound is exponential only asymptotically. Measured expansion is much better (smallest zero-boundary sets of size 14, 42, 135, 470 at n = 1000–8000), but that is evidence from a greedy search, not a proof.
- **Small sizes.** Exact PC degrees at n ≤ 30 sit at axiom degree + 1 for every predicate and show nothing at those sizes.
- **xorAnd.** For xorAnd the lemma stays open. Constant, affine and polynomial repair arguments all have zero boundary on random wirings up to size 200, because chains of constraints share linear variables.
- **Cost on the one-way side.** All 97,536 five-input 2-stifled predicates correlate with a single input (≥ 1/4). The composition MAJ5∘XOR_r is 2-stifled and (r−1)-resilient, at arity 5r. It is being evaluated as the learner's predicate.

## A wide tolerance box for the native bridges, with competition kept (checked, `dichotomy/native-robustness/wide-box*/`)

**Question.** How wide can the fabrication box be, all 41 constants of `model/CELL.md` perturbed independently, if the law stays fixed and only design parameters are chosen? The design parameters are gains, caps, dose grids, pulse skew, spacing, the b range and which cells learn.

**Bridges M1, per-device M2 and M4 at depth 4** (`wide-box/`).
- With design A, all three hold up to **±7.76 %**, a certified worst case. They hold at ±1 % and ±3 % with two different designs.
- **M2 has a ceiling from the law itself: ±8.139 %**, if all devices of the box must share one fire/silent table. The proof takes a few lines from `CELL.md`.
- M4 binds first: 7.79 % at depth 4, 7.40 % at depth 5 and 7.02 % at depth 6, unless a clock or re-timing input is added.
- M1 is limited by design, not by the law.
- **At ±10 %** M2 and M4 fail for every design.

**Competition kept** (`wide-box-competition/`). Designs A and B have no non-commuting pair of lessons (exhaustive check), so they fall on the predictable side. Designs that keep genuine competition:

| Mechanism | Best certified box |
|---|---|
| Race inside one cell, winner readable in the cell | 5.01 % (ceiling 5.04 %) |
| Race inside one cell, winner stored but not readable | 8.09 % (→ 8.139 %) |
| Composition: a flag cell drives two guarded learners | 8.139 % (the ceiling) |
| Temporal competition (blocked regime), b₀ = 0.08 | 7.16 % |
| Temporal competition, b₀ chosen by design | 10.82 % (law ceiling 1/9 ≈ 11.11 %) |

The temporal mechanism goes past 8.139 % because its outcome is stored in b and read by timing. The price is a refractory time that grows like 1/b₀.

**If devices may differ** (the per-device statement proved in Lean), M2 has no ceiling. The margin holds on 99.6–100 % of devices at any width, and 99.6 % of nominal devices keep competition at ±20 %. The price is that a fixed curriculum no longer gives the same table on every device: each device would need calibration.

**Validation.**
- An exact certificate.
- 801 sampled devices per box.
- Event-exact runs at the worst points and on a constructed worst-case device.
- An event-exact failure just past each ceiling.
- The event-exact runs added one M1 condition: ERROR must start after every pulse of the lesson has ended.

## Parity-aware solvers on the Goldreich learner: exponential, with a guess-and-determine exponent of 0.09–0.16·n (checked, `hardness/parity-solvers/`)

**Question.** Do solvers that reason with parities (CryptoMiniSat with Gauss–Jordan elimination on native XOR clauses, which is Res(⊕)-type reasoning) exploit the linear part of xorAnd on the learner's unsatisfiable instances (m = Δn, random wiring, random output)?

**Measured** (medians of 5, cap 600 s, every solved instance UNSAT).
- The parity-aware solver is never faster than plain CDCL (CryptoMiniSat, CaDiCaL), and often 10–35× slower at the top of the range. At Δ = 2 and n = 250 it times out on 4 of 5 instances.
- Times grow as log₂(time) ≈ b·n, with b = 0.056–0.072 for the parity-aware solver and 0.048–0.091 for plain CDCL. The exponential fit beats the polynomial fit everywhere, and the local log–log slope keeps rising.
- XOR detection on the plain CNF finds no XOR, so it reduces to plain CDCL.
- **Guess-and-determine** (guess enough variables to linearise every AND, then Gaussian elimination) costs 2^(α·n)·poly, with α ≈ 0.159 / 0.124 / 0.089 for Δ = 1.5 / 2 / 3. This is also a tree-like Res(⊕) refutation of that size.

**Conclusion.**
- The predicate resists parity reasoning exponentially, but with a small exponent that decreases as Δ grows.
- Concrete security must be computed against the guess-and-determine exponent, not against 2^n.
- These are measurements. A Res(⊕) lower bound remains to be proved.

## Degree-3 algebraic attack on the Goldreich learner: a small-size effect (checked, `hardness/pc-degree/`)

**Question.** Does Polynomial Calculus over GF(2) invert the learner's constraints (xorAnd, m = Δn, public wiring and output) in bounded degree?

**Measured.**
- For n ≤ 62 and Δ ∈ {1.5, 2, 3}, degree 3 refutes random outputs and recovers planted secrets completely.
- Degree 3 succeeds only above a density threshold Δ*₃(n), which rises with n: about 0.9 at n = 30, 1.2 at n = 50, 1.3 at n = 62, above 1.5 at n = 80. At Δ = 1.5 it still solves n = 70 and fails at n = 80 (at most 3 linear facts out of 80, on three planted instances).
- At m = n, degree 3 fails from n ≈ 50.
- Over the measured range the threshold grows roughly like n^0.6–0.7.
- Small instances are easy because they are dense. At n = 62, 98.5 % of constraints share at least two variables with another constraint, against 2.8 % at n = 10⁴.

**Conclusion.**
- This is a small-size effect, consistent with the known regime of algebraic attacks on local generators.
- No theorem is affected.
- Concrete instances need n well above 45–50·Δ.

## The native cell under parameter perturbation: M1, M2, M4 and temporal competition survive a ±0.3% box (checked, `dichotomy/native-robustness/`)

**Method.**
- `pcell.py` is the native cell simulator with all 41 constants of `model/CELL.md` as parameters (global and per port). At nominal it reproduces `cell.py` exactly.
- Each box is sampled at 801 points: nominal, 600 uniform and 200 corners.
- A closed-form engine runs the sweeps, and the event-exact simulator checks it (FIRE dates agree to ≤ 5e-12 at ±0.3%).

**Results at ±0.3%.**

| Test | Outcome | Tightest point |
|---|---|---|
| T1, native batch lesson (M1) | no partial dose, no cross-port write, no b change, energy gate open (E ≥ 96.7); about 75k event-exact runs | fire time − end of MARK window ≥ 0.0092 (three capped ports, skew 0.01) |
| T2, fire margin (M2) | uniform margin μ = 2.79% between G and G* | S = {0,2}, k = (1,2), silent side; the margin vanishes beyond ±0.81% |
| T3, temporal competition | merged → blocked → leak → free at 131 of 131 points; whole doses outside the edge windows | blocked range (0.173, 8.158) by sampling |
| T4, timing at depth (M4) | depth 4 works with 2-input coincidence cells that do not learn; margins ≥ 26% | 3-input coincidence cells keep 13% |

**At ±10%, M1, M2 and M4 fail.**
- **M1:** 38% of points give a partial b dose.
- **M2:** G* ranges over [1.33, 1.95].
- **M4:** no fixed chain keeps both margins at depth 4.
- **Temporal competition:** keeps its order at 117 of 131 points.

**For the Lean bridges.**
- **What to prove.** State M1, M2 and M4 for boxes up to about ±0.8%. The M1 hypotheses are:
  - skew ≤ 0.01;
  - b ∈ [0.07, b_max];
  - latency ≥ 0.0499 against MARK end ≤ 0.041;
  - ERROR onset ≥ fire time + 0.35;
  - aux cycle end ≥ pulse end + 0.24.
- **Cap margin.** Port 1's initial gain puts one grid level 0.4% under the cap. Move it, or certify the per-port cap counts.
- **Blocking writes one b dose per knocking port.** `native_block_step` must therefore carry b, and the blocked window shrinks as b grows: upper edge 8.2 at b = 0.08, 2.2 at b = 0.3.
- **Not tested here:** M3 (the fan-in-3 gadget) and multi-lesson histories.

## The two halves of the dichotomy, proved in general (Lean: `lean/General.lean`, `lean/HardHalf.lean`, `lean/OrderGoldreichL.lean`)

The full package builds with warnings as errors and no `sorry`. The audit covers 1,513 declarations and finds only propext, Classical.choice and Quot.sound. Details are in `lean/notes/`.

**Structural half, for every deterministic transition system (`General.lean`).**
- **Commuting lessons and predictability.** Lessons commute on reachable states iff the final state is order-independent from every reachable state (`commuteOn_iff_orderFree`).
- **No secret without competition.** A predictable system has no secret path: every admissible order, including the published listing of the curriculum, is a path to the final (`published_order_is_path`).
- **A secret past needs non-commuting lessons** at some reachable state (`secret_needs_noncommuting`).
- **Bridge to the guarded Net.** No competition implies commuting lessons, which implies predictability (`commuteOn_of_noCompetition`). This re-proves `order_trace_needs_competition` independently.
- **Two proved counterexamples separate the notions.** Predictability does not imply commutation, and competition does not imply non-commutation.

The abstract core is known: the permutation lemma, Mazurkiewicz traces and abelian-sandpile arguments. The bridge and the separations are new here.

**Hard half, in three forms (`HardHalf.lean`, `OrderGoldreichL.lean`).**
1. **Unconditional lower bound against resolution and CDCL.**
   - *Lean:* an abstract Ben-Sasson–Wigderson width theorem (`width_lower_bound`, `width_lower_bound_of_expansion`); forgery as constraint satisfaction (`key_iff_sat`); and the learner instance (`gold_width_lower_bound`). With predicate x0⊕x1⊕x2⊕x3x4 and an expanding wiring, every refutation has a clause of width at least e.
   - *Paper:* random wiring with m = Δn expands with high probability, and size ≥ exp(Ω(width²/n)).
   - *Consequence:* with random wiring and Δ > 1, almost every public state is not an image, and every CDCL solver needs 2^Ω(n) steps to certify that it cannot be forged.
   - *Limit:* there is no such bound on satisfiable (genuine) keys, and the bound is specific to the race-bit encoding.
2. **One-way functions exist iff recovering a guarded learner's past is hard on average.**
   - *Lean:* every Boolean circuit compiles into a guarded network with locality-3 checks, and success-counting transfer holds in both directions (`circuit_transfer`, `converse_transfer`).
   - *Paper:* only the polynomial-time bookkeeping.
   - *Consequence:* guarded learning with competition is complete for one-way functions.
3. **NP-hardness on the native model.** On `OrderNecessity.Net` with one cell of threshold 1 and cap 1, the all-ports state is lived iff the curriculum contains an exact cover (`oneCell_lived_iff_exactCover`). Exact cover by 3-sets reduces to the inverse problem by the identity map.

**Open.**

| Item | Effort |
|---|---|
| Lean proof of random-wiring expansion | 2–4 weeks |
| Lean proof of the size–width relation | 1–3 weeks |
| Linking the race-bit and timed-history encodings | — |
| Resolution lower bound for the natural keys' exact-cover encoding | — |
| Average-case hardness of the natural key from a standard assumption | — |

## Unconditional resolution size bound for almost all wirings (Lean: `lean/HardHalfSize.lean`, `lean/HardHalfExpansion.lean`)

**Claim.** On the Goldreich-wired guarded learner with predicate x₀⊕x₁⊕x₂⊕x₃x₄ and m ≤ Δn outputs, consider all but a 128K⁴/n fraction of wirings, with K = 4e⁵Δ. For each of them, every resolution proof that a public state has no lived history has exp(Ω(n)) lines, for every target. No computational assumption is used.

**Proved in Lean.**
- `bsw_size_width`, `size_of_width`: the Ben-Sasson–Wigderson size–width relation, in the general DAG form, for the resolution system of `HardHalf.lean`.
- `gold_size_lower_bound`: the width bound of `gold_width_lower_bound` turned into a size bound.
- `privLin_ge`, `expands_peel`, `card_not_expands_le`: random wirings expand. This is the first moment as an exact count over all wirings, together with unique-neighbour counting.
- `hardness_exp_linear`: the combination. For n ≥ 720·⌈64K⁴⌉, the size bound is exp(n/(1152·⌈64K⁴⌉²)).
- `Audit.lean` checks 1645 declarations, with only the standard axioms.

**Scope.**
- **Constants.** They are explicit but weak: the bound applies from n ≈ 5.7·10¹⁵Δ⁴, with exponent ≈ n/(7.3·10²⁸Δ⁸). Sharpening them is a next step.
- **CDCL.** CDCL inherits the bound through the published simulation of CDCL by resolution (Beame–Kautz–Sabharwal; Pipatsrisawat–Darwiche). Its shape is stated as `CDCLSimulation` in `HardHalfScaffold.lean`, but there is no Lean model of CDCL.
- **Existence of certificates.** `CanonComplete`, completeness of resolution for the canonical CNF, is stated but not proved. The lower bound does not need it.
- **Certifying non-forgeability vs. finding a key.** The bound is about certifying non-forgeability (y outside the image). Hardness of finding a key for y = f(x) against myopic DPLL is the next step on this route (`notes/HardHalf_results.md`).

## A window where the lived past is unique and hard to find: c ≈ 3.2–3.35 (checked, `natural/unique-hard-window/`)

**Question.** Is there a density where the natural greedy learner's past is both the *only* valid history of its final state and hard to find? If the past is unique, a second path does not exist at all.

**Protocol.**
- **Densities and sizes:** c ∈ {3.0, 3.2, 3.35, 3.5, 3.6, 3.65, 4.0} at n = 120–480, with 12 keys per cell. n = 960 and 1,500 were run for c = 3.0, 3.2 and 3.35 only.
- **Attacks:** random-initialisation BP up to n = 3,000; CaDiCaL up to n = 360.
- **Checks:** the curriculum is published sorted, and every recovered cover is checked as an exact cover of W.

**Results.**

| c | Uniqueness | Attacks (BP landing on P, decimation, SAT) | Status |
|---|---|---|---|
| 3.0 | unique | BP lands on P on a fraction that shrinks with n (12/36 at n = 120, down to 0/108 at n = 1,500) | exposed up to n ≈ 1,000 |
| **3.2** | unique from n ≈ 240 (11/12 certified at n = 240) | BP 0 from n = 480; decimation 0; SAT median ≥ 0.98M conflicts at n = 300 | **window** |
| **3.35** | unique from n ≈ 480 (median E[Z_i] = 6·10⁻⁴) | BP 0/36 at every n from 240 to 3,000; decimation 0; SAT 177k conflicts at n = 240 | **window, best c** |
| 3.5–3.65 | plural at the sizes measured | 0 | fails uniqueness |

**Further findings.**
- **"c = 3 is exposed" is a finite-size effect.** BP's success decays with n at every density.
- **Each key's planted first moment E[Z_i] predicts plurality,** with AUC 0.946 on 84 keys.

**Limits.**
- Hardness is exponential-looking but with a small constant: about 0.06–0.11 bits per port, so 80 bits would need n ≈ 1,000–1,700.
- Uniqueness beyond n = 240 is inferred, not certified.

## The cell's own present is a native, temporal competition (checked in the native simulator, `dichotomy/native-competition/`)

In the event-exact native simulator (`dichotomy/read-at-entry/cell.py`), lesson A fires the cell and lesson B arrives Δ later. Four regimes appear:

| Δ | Regime | What B does |
|---|---|---|
| < 0.14 | merged | joins A's single fire |
| 0.16–8.3 | blocked | writes no z, adds two whole b doses |
| 8.9–12.55 | leak | learns z and still knocks b |
| > 12.65 | free | acts as an independent lesson |

**Doses.** Partial doses appear only in two narrow edge windows: 9 of 69 offsets scanned, of widths about 0.03 and 0.5.

**What it means.**
- **The blocked lesson leaves only an anonymous count in b.** This is D1's "counts plus blocked non-writers" structure, produced natively.
- **The blocking window is itself learned.** Each knock shortens later presents.
- **It could replace wired race cells.** The refractory present could stand in for part of the wired race cells in the physical-dichotomy plan, provided lesson schedules keep a certified margin from the edge windows.

**Coincidence check.** A twin pulse recognised inside the merge window writes no z and no b: the cell ends bit-identical to one that recognised nothing (native forgetting). But the coincidence advances the firing date continuously (0.1948 → 0.1785), so any listener can see it. No secret comes from it.

## Lean map and two more missing bridges (`lean-bridges/`)

Both Lean trees are mapped in `lean_map.md`. The cryptographic Lean (`OrderGoldreich`, `GoldKey`, `Plurality`, `Headline`) lives on the idealised `Net`. Its only bridge goes to the discrete `Layered.Cell`; nothing connects it to kernel-R's native cell yet.

**Missing bridges.**
- **M1–M5** are listed in `physical_dichotomy_lean_vision.md`. M1, the native batch lesson, comes first.
- **M6, interface confinement.** The key theorems cover curriculum histories in the right phase order. On the raw Goldreich gadget, simple single-line lessons reach `post y` for many y, including y outside the image of f: 230 of 256 cases at n = 6–9 (`forge_raw_gadget.py`). The Lean theorems remain correct. "Unforgeable" holds only behind the companion interface, which is checked by exhaustive search for n ≤ 5 and has no Lean proof.
- **M7, leakage:** firing latency, and the energy reserve's slow relaxation.

**Anchor-trapdoor public-key encryption: killed.** Anchors were only 4.5–10 % of the kept packing, and peeling from them recovered nothing more (`anchor_test.py`).

## Dichotomy D2: polymorphism census of 99 learning rules (checked, `dichotomy/polymorphism-census/`)

**Rules.** 99 Boolean single-cell rules:
- guarded with t = 1–6 and C = 1–3, with clipped or all-or-none doses;
- unguarded;
- hidden external gate.

Each was run at lesson size k = 2, 3 and 4. Further rules covered graded doses, erasure and parity.

**Classification.** Each history language was classified by Schaefer's theorem (k ≥ 3) or by general-factor theory (k = 2). A computer search for Siggers polymorphisms agreed with Schaefer on all 99 rules.

**Measurement.** CaDiCaL cost at n = 60–240, with the curriculum always published sorted. Every solution was re-simulated: 5,299 of 5,299 reproduced the final state.

**Agreement.**
- **Predicted P (53 rules):** 52 measured easy or polynomial. The exception, parity at k = 4, is solved instantly by Gaussian elimination.
- **Predicted NP-hard (46 rules):** 34 measured hard, once the three-ingredient k = 4 rules are re-measured at overlap density. The other 10 easy cases are distributional: random curricula almost never produce the hard relation, as with clipped guards at t > C, although the worst case is still NP-hard.

**Corrections to the roadmap's claim.**
- **"P iff weak near-unanimity polymorphism" is false at k = 2.** Three-ingredient rules with 2-port lessons have no polymorphism yet are polynomial (perfect or b-matching). The theorem must be indexed by (Γ_R, k): Schaefer and Bulatov–Zhuk for k ≥ 3, edge-CSP and general-factor theory for k = 2.
- **Order collapse fails for guarded t ≥ 2,** consistent with D1. The history language there must include ordering, which puts it outside the finite-template dichotomy.
- **The silence guard as such is not necessary for hardness.** Unguarded all-or-none rules, where a write is vetoed if any port is saturated, are NP-hard; at C = 1 such a rule is literally the t = 1 guard. What is needed is a hidden per-lesson yes/no choice, whole doses and k ≥ 3, plus forward-only writes for the rule-to-constraint map to exist.
- **Graded doses {0, 1, 2}.** Exact and clipped graded sums are NP-hard; max-level, min-level and mod-3 rules are P. Only continuous doses (an LP) are tractable in general.
- **Erasure.** Signed overwrite is solved by reverse peeling in milliseconds.

**BSF.** Its final state with depression is not a function of who wrote. With depression off, its count language is "at least one writer", which is dual-Horn and so predicted P, consistent with the measured ≈ P^2.85.

## Read at entry into the present (0+): not a one-bit, write-on-read interface in the native law (checked, `dichotomy/read-at-entry/`)

**Hypothesis (owner).** The only read of the lived (the learned gains z) is the entry into the present at 0+, each read writes a whole dose into b, and a cell kept in the present seals its lived.

**Simulator.** A new event-exact integrator of the CELL.md equations, with exact threshold crossings, cap projection and energy tracking. It reproduces the full-dose identities exactly (Δz = 0.6, Δb = 0.1), MARK at [0.020, 0.040] after onset, and SLOW lasting ln(2.5)/b. Energy stayed at or above 96.7 in every run.

**T1, one bit per read: killed.**
- From rest, the cell fires iff the summed gain of the pulsed ports G ≥ 1.614.
- Firing latency is then a strictly monotone, continuous function of G (h(L) = 0.9/G).
- Bits per probe out of 7.755: 1.79 with one port, 3.84 with two, 5.57 with three. For continuous z, a single probe gives about 6.3 / 9.5 / ≥ 11.6 bits at timing resolution 10⁻² / 10⁻³ / 10⁻⁴.
- Exact readout of z takes 3–6 probes; half of the states are read without any write.

**T2, each read writes b: killed.**
- The triggering pulse's MARK ends at 0.04, before the earliest firing (0.057), so a read that fires from rest writes nothing. 1,512 runs gave Δb = Δz = 0, and repeated identical reads gave identical results.
- A failed read writes exactly one z dose per pulsed port.
- b grows only from MARK sections that overlap protection: knocks during the present (whole doses), pre-charged entries (partial or whole doses, depending on timing) and re-admission. b caps after about 10–11 doses.

**T3, sealed present: impossible from any reachable state.**
- Reopen happens when ∫b dt over SLOW reaches ln 2.5. Since b ≥ 0.08 and never decreases, the present always ends.
- b = 0 locks the cell, but that state is unreachable from birth.
- Inputs during the present shorten it rather than lengthen it.
- Natively, re-entry needs no reset and erases nothing.

**Leak channels:**
1. firing latency;
2. reopen time;
3. reads that fire from rest, which change no state and can be repeated without limit;
4. failed probes as a staircase (+0.6 each);
5. residual sub-threshold charge, which shifts the next latency;
6. b doses, which are partial or whole depending on timing.

**What holds:** the output pulse carries nothing beyond its firing date, SLOW duration says nothing about z, all writes are monotone, and a firing read from rest never writes z.

**Consequence.** "Reading is living" is not a property of the native law. It would need a modified interface:
- output quantised to "fired within a window";
- firing gated by energy;
- MARK starting no earlier than the fire.

Even then, analog probing (the clone barrier) remains.

## Dichotomy D1: order collapses only at t = 1; for t ≥ 2 the order becomes a degeneracy condition (checked and proved, `dichotomy/order-collapse/`)

**Question.** For which rules is the inverse problem of learning just a per-port constraint problem (CSP) over writer variables, i.e. where every count-consistent writer set is reachable by some lived order?

**Method.** Exact enumeration of every writer assignment: 9,000 random curricula, n = 8–12, k = n–1.5n. A subset DP decides reachability. Three independent cross-checks (all lived orders on small instances, random orders, closed forms) gave 0 mismatches.

**Theorem** (dose 1, t ≤ C; proved, then verified). A writer set S is the writer set of some lived order iff:
1. each port's final value equals the number of writers covering it;
2. every non-writer has summed final state ≥ t;
3. the co-port multigraph G(S) is (t − 1)-degenerate. G(S) has one vertex per writer, and |T ∩ U| edges between writers T and U.

**Proof idea.** The last writer sees exactly its degree in G(S), so greedy peeling decides reachability.
- **At t = 1,** condition 3 says "no edges", which is the exact-cover condition of `Plurality.lean`: order collapses.
- **At t = 2,** condition 3 says G(S) is a forest. This is M1's forest condition, now characterised.

**Results.**

| Rule | Order collapses? | Instances with spurious solutions |
|---|---|---|
| t = 1, any lesson size (2, 3, 4) | yes: exact cover | 0 / 1,800 |
| dose 2 on an empty state, else 1 | yes, reduces to t = 1 | 217 / 800 (unary constraint only) |
| t = 2, C = 2 or 3, dose 1 | no: forest condition | 633 / 900 (C = 2), 632 / 900 (C = 3) |
| doses {1, 2} (fixed or hidden) | no | 827 / 900 and 794 / 800 |
| t = 3, C = 3 | no: 2-degenerate | 702 / 900 |
| guard with per-port saturation, (3, 2) and (4, 2) | no, and the count CSP is very loose | 899 / 900 and 900 / 900 |

- **Explicit counterexample families.** At t = 2, the cycle family of every length L is count-consistent and fully blocked, but unreachable. At t = 3, writers on 3-regular graphs (K4, prism) do the same.
- **Minimal obstructions grow with n:** up to 4 lessons at t = 2, 8 at t = 3, 11 at (4, 2), for n = 12.
- **The order condition carries real weight.** Spurious count-solutions are 8–9 % of the reachable ones for dose-1 rules, 33–50 % with doses {1, 2}, and 4.8–15.7× as many as the reachable ones under saturation.

**Consequence for the dichotomy programme.** For t ≥ 2 the inverse problem is CSP(Γ_R) plus a global hereditary order constraint: (t − 1)-degeneracy, or capped peeling under saturation.
- **It stays in NP,** because the order constraint is checkable in polynomial time for a given S.
- **It is not a finite-template CSP,** because the minimal obstructions are unbounded. So the polymorphism dichotomy applies as stated only to the order-collapsing class (t = 1 and rules reducing to it).
- **The hardness side is unaffected.** The three kernel-R ingredients still give "exactly one of k ≥ 3".
- **Lemma for D4:** every (t − 1)-degenerate solution of Γ_R is reachable.

## Lived commitment, B1: binding fails the kill test (checked, `lived-commitment/binding/`)

Binding asks whether a cheater can find a *switch*: two disjoint families of lessons that exactly cover the same ports, on an unplanted random curriculum.

**Protocol.**
- k = c·n distinct uniform triples; c ∈ {3, 4, 5, 6, 8}; n from 60 up to 600–1,200.
- Attacks, run on the 2-core:
  - CDCL (CaDiCaL);
  - dedicated growth search;
  - LP dive;
  - LLL and BKZ-20 on the integer kernel;
  - GF(2) even covers with repair;
  - dense core.
- Every reported switch was verified.

**Result.**
- **No attack is polynomial.** The cost per switch grows exponentially in n for every attack. Large-n points separate this from a power law (LP dive: 0/32 at n = 450 for c = 4).
- **But the security constant is tiny, and it falls as c grows.** The smallest switch has about α(c)·n ports, with α = 0.035 / 0.0195 / 0.012 / 0.0085 / 0.0048 at c = 3 / 4 / 5 / 6 / 8, and the growth search pays a few bits per extra lesson pair. Estimated cost per port:

| c | 3 | 4 | 5 | 6 | 8 |
|---|---|---|---|---|---|
| bits per port | 0.04–0.09 | 0.023–0.052 | 0.014–0.033 | 0.010–0.023 | 0.006–0.013 |

  A meet-in-the-middle variant would roughly halve these values.
- **Lattice reduction is polynomial per run** and finds verified switches at every size tried (BKZ-20: four 27-port switches at c = 4, n = 300 in about 5 minutes). Its yield decays at roughly 0.016–0.022 bits per port.
- **Finite sizes are worse.** Six-port switches exist with constant probability whenever n ≲ 9c², and are found in milliseconds.

**Verdict.**
- **The window clashes.** Inside the hiding window (c ≥ 4.5, from B2), binding is at most about 0.03 bits per port, so the kill clause (< 0.03 bits per port) triggers. Binding is strongest at c = 3, which is below the hiding threshold c₁ ≈ 3.65: hiding and binding pull in opposite directions.
- **Cost of 80-bit security:** about 2,500–4,000 ports at c = 4, before meet-in-the-middle.
- **The lived commitment is not a viable cryptographic primitive at useful parameters.** It remains a valid, exponentially binding construction with a small constant.

## Lived commitment, B2: hiding holds for c ≥ 4.5 (checked, `lived-commitment/hiding/`)

The lived commitment hides the lived packing P behind the public state W. Hiding is measured by H∞(P | W), with the exact greedy posterior over the exact covers of W.

**The exact weighting.** A random order outputs a cover P′ iff every lesson outside P′ comes after some P′ lesson it meets. This gives a recursion:
- f(∅) = 1;
- f(T) = Σ_{x∈T} f(T∖x) / (|T| + a(T)), where a(T) is the number of non-P′ lessons all of whose P′-neighbours lie in T.

It is computed exactly for |P′| ≤ 21 and by tuned importance sampling above that. Against 10⁸ simulated orders on three instances, χ² p = 0.34 / 0.65 / 0.78.

**Results** (570 instances, n = 30–120, c = 3.5–6).
- **The greedy weighting barely concentrates the posterior.** The heaviest and lightest covers differ by at most ×30, and log₂Z − H∞ ≤ 2.5 bits. Hiding is governed by the number of covers.
- **H∞/|W| (bits per port of W), at n = 90 / 120:**

| c | n = 90 | n = 120 |
|---|---|---|
| 3.5 | 0.015 | 0.007 (→ 0) |
| 4 | 0.065 | 0.058 |
| 4.5 | 0.097 | 0.095 |
| 5 | 0.146 (≈0.155 by estimate) | — |
| 6 | ≈0.26 (estimate) | — |

  Values with c ≥ 4.5 at n = 120 hit the enumeration cap and are lower bounds.
- **Backbone** (lived lessons present in every cover): it rises at c = 3.5 (0.33–0.54); falls to 0.004 at c = 4 (n = 120); and is about 0 at c ≥ 4.5.
- **The lived P is a typical draw from the posterior,** not its most likely cover. Its mean marginal is 0.09–0.43.
- **Parity bias of a public XOR hash of P:** median 0.004–0.009 at c ≥ 5 (n ≥ 60), heavy-tailed at c = 4, and 0.2–0.5 at c = 3.5.

**Verdict.**
- **c ≥ 4.5 passes:** about 0.10–0.26 bits per port, no backbone, negligible bias.
- **c = 4 passes marginally:** about 0.03 bits per port projected asymptotically.
- **c = 3.5 fails,** as expected below c₁ ≈ 3.65.
- **Caveat:** the asymptotic statements assume log Z per port converges to the first-moment rate, i.e. the open plurality conjecture.

## M2 on paper: the uniqueness threshold is proved; plurality is not yet (`natural/moments/`)

**Setup.**
- N = |W|, m = |P|, and δ = decoys inside W per port of W.
- Planted model: P plus δN uniform decoy triples inside W.
- x = fraction of P's triples that a cover drops, i.e. its distance from P.

**First moment.** E[Z], the expected number of covers other than P, has an exact closed form, a sum over the number of dropped P-triples. Its exponent per port of W is

  φ(x; δ) = H(x)/3 + (x/3)·ln(3δx²/e²) + δ·g(x/3δ),  where g(y) = −(1−y)ln(1−y) − y.

**What is rigorous.**
- **Theorem 1 (uniqueness).** For δ < 2.1915 (2.2195 conditioned on the decoy degrees), P(another cover exists) ≤ E[Z] = O(N⁻²). Mapped to the natural key with δ measured at n = 6,000, this gives **c₁ ≈ 3.65** (3.69 conditioned on degrees). The older estimate c* ≈ 3.55 came from a cruder model.
- **Theorem 2 (no nearby cover).** At any δ, with high probability no other cover lies within x_lo·m of P. Every other secret differs from the lived one in at least about 54 / 42 / 35 % of its triples at c = 4 / 4.5 / 5. This explains why local swaps never work.

**Above the threshold.**
- **Cover entropy φ\*:**

| c | φ\* per port of W | SP complexity Σ (stress test) |
|---|---|---|
| 3 | −0.066 | negative |
| 4 | +0.032 | +0.03–0.05 |
| 4.5 | +0.075 | +0.05–0.08 |
| 5 | +0.115 | +0.10–0.13 |

  φ\* matches Σ, and each SP cluster is a single isolated cover, so there is no sign of condensation.
- **Typical overlap with P:** other covers keep 19 / 15 / 13 % of P's triples at c = 4 / 4.5 / 5, against 20 / 17 / 12–14 % measured.

**What is not proved: plurality (c₂).**
- **The gap.** The second moment fails by a small exponential factor, e^{εN} with ε ≈ 0.001–0.003 after degree conditioning. The excess shrinks as δ grows and is borderline at c = 5.
- **Where it comes from.** Some P-triples are kept preferentially beyond their degrees, which matches the extra signal BP picks up over degree features.
- **What would close it.** A second moment conditioned on richer local data (e.g. BP fields), certified by interval arithmetic, plus small-subgraph conditioning.
- **Until then,** c₂ = c₁ is a conjecture. It is supported by the agreement with SP, by ln Z = ln E[Z] − O(1), and by a quenched–annealed gap of at most about 0.001 per port.

**Greedy bias.**
- **Decoy density:** real keys have 2–4 % more decoys inside W, which shifts c₁ by about −0.10.
- **Inside W, nothing else:** cover counts are the same for natural keys, a degree-preserving shuffle, uniform decoys, and natural decoys with P redrawn (250 instances, n = 60–90). So the planted-vs-null signal of the stress test sits in the triples outside W, which do not affect the secrets.

**Prediction.**
- **Measured agreement:** E[Z] matches the measurements, e.g. 4.1·10³ predicted vs a median of 6,934 measured at n = 90, c = 4.5.
- **Testable consequence:** c = 3.5 is pre-asymptotic. "Half unique" at n ≤ 180 should become "unique with high probability" for n ≳ 500.

## M2 in Lean: secrets of the natural key are exactly the exact covers of W (Lean, `lean/Plurality.lean`)

**Standalone model.**
- Ports are any type with decidable equality, and lessons are Finsets.
- Greedy t = 1 law: a lesson is kept iff it is disjoint from the current state.
- A secret is any reordering of the curriculum whose greedy run keeps P and ends at w.

The file builds warning-free, has no `sorry`, and every theorem depends only on the axioms propext, Classical.choice and Quot.sound.

**What is proved.**
- **Maximality:** `greedy_maximal`, `kept_maximal_packing`. Every nonempty lesson meets W.
- **Plurality:** `cover_reachable`. Any exact cover of W by curriculum lessons is kept by some reordering (the cover first, then the rest), and that reordering ends at the same W.
- **Key characterisation:** `secret_iff_cover`, `plurality`. Valid secrets are exactly the exact covers of W. `plurality_example` gives a 4-port curriculum with two distinct valid secrets, checked by `decide`.
- **Monotonicity is needed:** `reset_secret_iff`, `reset_trivial_secret`. If per-port erase steps are free, every reachable key is inverted by a fixed linear-time map, and the reachable keys are exactly the subsets of the union. This holds only for free erasures. Erasures that are public curriculum steps are not formalised.
- **The silence guard is needed:** `unguarded_order_free`, `unguarded_no_secret`. Without the guard the final state is the union of the curriculum whatever the order, so no secret exists.

## Control M1b: the silence guard is necessary but not sufficient; doses must be whole (checked, `classification/unguarded-control/`)

All recovered histories were re-simulated and verified. The curriculum was always published sorted.

- **B. No guard ("write unless saturated"):** g_p = min(C, number of lessons containing p) for every order, so there is no secret. SAT needs 0 conflicts up to n = 960.
- **C. Guard plus per-port saturation:**

| (t, C) | Regime | Median conflicts | Scaling |
|---|---|---|---|
| (1, 1) | t ≤ C | 648k at n = 180, c = 4 | ×1.8–5.2 per +30 ports |
| (2, 2) | t ≤ C | 801k at n = 150 (c = 3), censored at n = 180 | ×4.9–8.7 per +30 ports |
| (3, 2) | t > C | 28k–59k at n = 360 | ~n^2–2.5 |
| (4, 2) | t > C | ≤ 12k at n = 300 | ~n^1.2–2.3 |
| (5, 2) | t > C | ≤ 40 at n = 300 | trivial |
| (2, 1) | t > C | 28–145 at n = 180 | flat |

  Every row is fully order-dependent: 100 random orders give 100 different final states. Only the unclipped rows (t ≤ C, where every write is a whole +1 on all ports) look exponential.
- **A. BSF with depression off (λ = 4):** still order-dependent (100/100 distinct finals at P = 160), but cheaper than with depression. Fits P^2.85, with 64k conflicts at P = 128. BSF's margin gate is in the clipping regime.

**Reading.** At the sizes tested, the hardness ingredients appear to be the silence guard, monotone writes and whole, unclipped doses (t ≤ C). This connects with the partial-dose law, where a cut write signs its author. Exponential and high-degree polynomial growth cannot be told apart at n ≤ 180; the evidence is the 3–5 decade cost gap between regimes with the same order dependence.

## Classification test M1: guarded laws vs depression (checked, `classification/`)

The Classification Conjecture says that guarded learning laws make history recovery exponential above an overlap threshold, while other laws stay polynomial. M1 tests it with three experiments, cost measured as median CaDiCaL conflicts, with every recovered history re-simulated and verified.

**Two-level guarded learner (t = 2, C = 2).** The inverse is to find lessons covering each port exactly g_p times, such that lessons that share a saturated port form a forest.
- Its cost grows by about ×5–8 per +30 ports, as at t = 1, and is at least as high as t = 1 at the same size.
- At c = 4: 98k conflicts at n = 150, 240k at n = 180, 755k at n = 210 (2/6 unsolved).
- The exponential fits slightly better at c = 3–4. A power-law fit would need an exponent of 6–7.
- **Kill test "t = 2 is polynomial": not triggered.**

**Guards plus weak depression (t = 1).** A firing non-target lesson resets masked dosed ports, with probability q per port.

| q | Median conflicts | Fit |
|---|---|---|
| 0 (control, same instances) | 786k at n = 180, ≥ 2M at n = 240 | exponential preferred |
| 0.2 | 1.4k at n = 240, 7.7k at n = 960 | ~n^1.7 |

- **Depression destroys hardness even with the guards in place,** so the kill test "guards plus depression stay exponential" is not triggered.
- **Monotone (forward-only) writes are a necessary ingredient.** That is consistent with the polynomial BSF control, which has depression.
- **Untested:** the half "unguarded but monotone laws are easy" has no control yet. It needs BSF with depression off, or a cell that writes whether or not it fires.

**BSF control scaled to P = 80** (λ = 4).
- Power law P^3.04 (R² 0.978) against exponential (R² 0.896).
- Still polynomial-preferred, with a growing hard tail. P = 96–128 could not be reached.

**Methodological warning.** If lessons are numbered in lived order, CaDiCaL's default choices replay the true greedy order, with 0 conflicts at every size. Every SAT-cost measurement must publish the curriculum in an order unrelated to the lived order (sorted or shuffled). The leaky run is kept as `classification/exp1_leaky_order.jsonl`.

**Verdict.** The conjecture survives M1. The hardness ingredients look like guards plus monotone writes. Telling an exponential apart from a high-degree polynomial needs larger n.

## Stress test of the natural key: c = 4–5 survive, c = 3 is exposed (checked, `natural/lsa-stress/`)

Natural greedy ensemble, c = k/n ∈ {3, 4, 4.5, 5}, n up to 1,500–2,000.

**Survey propagation with decimation.**
- **SP collapses to BP** on the useful fixed point (all variables frozen).
- **Complexity Σ per port of W:**

| c | Σ per port of W |
|---|---|
| 3 | −0.04 to −0.09 |
| 4 | +0.03 to +0.05 |
| 4.5 | +0.05 to +0.08 |
| 5 | +0.10 to +0.13 |

  A positive Σ means exponentially many isolated, frozen solution clusters, the classical hard phase.
- **Decimation:**
  - c = 4 and 4.5: 0 of 72 instances solved at n ≥ 120;
  - c = 5: 0 solved at n ≥ 300;
  - c = 3: BP/SP lands exactly on P for about 8–17% of keys, still seen at n = 1,500. **c = 3 is exposed.**

**Low-degree features** (24 local features, logistic regression and gradient boosting, n = 60 to 960).
- **Test AUC for "triple ∈ P" is flat in n:**

| c | Logistic regression | BP marginal |
|---|---|---|
| 3 | 0.77 | 0.85 |
| 4 | 0.705 | 0.725 |
| 4.5 | 0.69 | 0.70 |
| 5 | 0.67 | 0.68 |

- **Most of the signal is port degree inside W:** 0.65–0.68 on its own. Richer features add only 0.02–0.03.
- **Recovery is weak:** taking the top |P| triples recovers 23–30% of P, against base rates of 9–12%.

**Real keys against a planted null.**
- **What is detectable:** real keys can be told apart from a null in which all other triples meet W and the count inside W is matched. The AUC rises from 0.67–0.74 at n = 120 to 0.97–0.99 at n = 1,920, and the effect grows like √n.
- **Cause:** greedy covers high-degree ports preferentially, so fewer outside triples meet W in exactly one port, and there are about 2% more triples inside W per port.
- **What it means:** the full natural key is not a quiet planting, and a reduction must use a degree-corrected null. The signal is global and has given no gain for recovery so far.

## Plurality: one public key, many valid secrets, no second lived secret (checked, `natural/plurality/`)

Natural greedy key: a random curriculum of k = c·n triples, a random order, greedy maximal packing P, and W = ∪P.

**Theorem: every exact cover of W can be reached by greedy.** P is maximal, so every curriculum triple meets W. It therefore meets some triple of any exact cover P′ of W, which makes P′ a maximal packing. Living the triples of P′ first then makes greedy produce P′. As a check, all 66,063 enumerated covers are maximal packings.

**Measured results.**
- **W has many exact covers.**
  - At c = 3, W usually has a single cover; at c = 3.5 it is about half and half.
  - At c ≥ 4, W has more than one cover in almost every instance, up to n = 180. Examples: 20/20 at n = 90, with a median of about 7,000 covers at c = 4.5; 60/60 at n = 120, where most instances reach the 1,000-cover cap.
  - At n ≥ 240 no solver finds even one cover within 20–30 s, so plurality there is inferred from the trend, not measured.
- **Re-living almost never gives back the same W.** The probability falls like about e^(−0.38n): roughly 10⁻² at n = 12 and 10⁻⁶ at n = 45, with 0 hits in 2.04 million re-lives at n ≥ 60. When W does come back (small n only), the secret differs 70–98 % of the time.
- **Knowing P does not help find a second cover.**
  - The nearest other cover differs in about 50–70 % of P's triples, e.g. median 56–68 triples at n = 240–300.
  - Finding a second cover given P takes as long as finding any cover from scratch.
  - At n ≥ 240 and c ≥ 3.5 both searches time out.

**What this means for the key.**
- **What holds: ambiguity.** For c ≥ 4, the public key does not determine which secret was lived.
- **What fails: "many lived secrets".** A second secret cannot be obtained by living again, so a group key or key rotation by re-living is ruled out.
- **The holder has no shortcut.** A second secret is as hard to find for the holder as breaking the key is for an attacker.

## The learned key is exactly as hard to break as Goldreich's function is to invert (Lean, `lean/GoldKey.lean`)

**Setting.**
- Public key: the wiring S, the predicate P and the learned state post(f(x)).
- Secret key: an admissible lived history containing E that ends at that state.

**Proved theorems.**
- `key_gives_preimage`: any secret key gives a preimage of y.
- `preimage_gives_key`: any preimage gives a key, its honest life.
- `key_exists_iff`: a public state has a secret key iff it is the image of some input.
- `public_key_inj`: the public state determines y and nothing else.
- `honest_length`: the honest key has 2n + 1 lessons.

The proofs have no `sorry` and depend only on the axioms propext, Classical.choice and Quot.sound. They hold for every n, m, S, P with every output reading at least two distinct inputs, so the standard XOR-AND predicate is allowed.

**Audit.**
- On keygen's distribution the reduction is tight in both directions.
- Both conversion maps run in linear time.
- The model is the atomic one with cap 1.
- Grade: major as a learning-theory result. As cryptography it is neat, but not new, because any one-way function already gives identification and signatures.

**Not covered: the natural random key.** That is the key from a random curriculum and greedy packing. Covering it is the next target.

## Partial doses: the present notarises the past (audited, paper)

Question: do partial doses, where the cell's own present cuts an ERROR section, make key recovery harder?
Answer: no. They make it easier.

- **A cut write is signed.** Every port written by a lesson that is cut gets the same fractional part, fixed by one arrival gap. Ports that share a fraction share an author, so each cut triple of P can be read straight off the analog state.
- **The leak compounds.** Labelled triples are fixed, and propagation shrinks what is left of the exact cover. Even a few labels break the isolated-cluster structure that makes c = 4 to 5 hard.
- **Order leaks too.** A fraction encodes a gap between two lessons, which is a partial-order constraint.

**Law.** Authorship erasure needs anonymous writes: every author leaves an identical whole dose. Quantisation into whole doses is what keeps the past plural and private, and wherever the present cuts a write, it re-signs that write.

**Design rule for K1.**
- Use the atomic, integral variant. The public key is integer data only (curriculum plus W).
- A physical device must guarantee that no write is ever cut, by using a refractory entry and delayed delivery.
- The device must never be open to analog readout.

**Kill test, not run yet.** In the timed simulator:
- measure the fraction of cut lessons;
- check that attribution from fractional parts has an AUC of about 1;
- show that the quantised interface brings the cut rate to 0.

## Control: a standard stop-learning synapse (Brader-Senn-Fusi type) is not one-way (checked, `bsf-comparison/`)

We ran the same inverse problem ("given the initial and final states, find an order that reproduces the final state") on a standard stop-learning network. It has binary synapses, potentiation or depression gated by a margin δ, and patterns with exactly 10 active inputs. The rule is the discrete form of the Brader, Senn & Fusi 2007 rule, taken from memory and not checked against the paper.

- **The final state depends on order.** This holds for 100% of instances once the overlap λ = mP/N ≥ 1, and still holds at convergence. Depression turns the network into a recency palimpsest.
- **Recovery gets harder with overlap.** At equal size, cost is about 20× higher at λ ≥ 3 than at λ = 0.25. The effect then levels off.
- **The cost grows polynomially, not exponentially.** CaDiCaL conflicts grow like P^3.2–3.6, measured up to P = 64 patterns. The power law fits better than an exponential at every overlap, and there is no sharp transition. The only hint of a hard tail is 2 failures out of 7 instances at λ = 4, P = 64.
- **The inverse is very degenerate.** Many orders reproduce the same final state, and the solver almost never returns the true order.

**Reading.** Making the past costly to recover is generic. Making it exponential and authorship-erasing is not, at least at these sizes. That stronger behaviour comes from the kernel-R guards: a cell writes only while silent, stops on success, and writes whole doses. The control suggests the one-way behaviour belongs to the kernel-R law rather than to stop-learning in general, but larger BSF sizes could still turn exponential, so this is not settled.

## Ideas tested and killed (and why)

| Idea | Killer |
|---|---|
| Remainder ρ as a key | A timed teacher steers it; latency reads it. |
| Inexpressible subspace as a computational key | Its security is physical only. |
| Twins that resemble each other (shared remainder, native cell) | A positive secrecy rate needs an eavesdropper coarser than about 0.05 pulse-width. At fine timing, a perfect nominal cell beats the imperfect twins. |
| Twins that tune to each other (sum public, difference secret) | Speed-up-only learning moves the meeting point to the fastest cell; the transient leaks. Prior art: KLJN. |
| Write-side no-cloning by the room budget | An emulator needs no room; physical constants are measurable. |
| SIMPL-style speed advantage | An analog emulator with trims. |
| Two-device relation secret | Use implies computability; it is just secret sharing. |
| Native 0+ fragility | Criticality exists only during a lesson; storage is static at rest. |
| Reverberating 0+ ring | EM sensing; thermal noise dilemma. |
| Verify the history (remainder field) | Copying copies the field. |
| Chaos read/write asymmetry | Synchronisation and OGY control. |
| Moving-state bound | Tracking plus tolerance. |
| Barrier seal | Engineering only. |
| Thermodynamic and causal floor on the present | A cost, not a floor; the emulator escapes. |
| Learning-consumed strong PUF (body certification) | Mismatch carries no entropy (full-dose identities); history gives only a few bits per cell, below the interface budget. |
| "Identity = history" as a key; exact twins sharing a secret order | Twins need a dealer or a common source; per cell, B > H makes the state readable; after E only f(x) remains. |
| Storage as the integral of a gated current; living tissue as a seal; one-time memory plus OWF manufacture | Other physical write paths exist (FIB, e-beam, UV; glutamate uncaging); the verifiable state is public; an emulator never touches the original. |

General lesson: classical physics prices manufacture (energy, power, time) but never forbids it. Every route to a *law* of classical unclonability so far reduces to a read/write resolution gap or a seal.

## Interface built from the learning law (checked, `interface/`)

The trusted arbiter is removed in the atomic model.

**Design.** Every line and preset is public and identical on every device. All cells are capped (C = 1).
- One external line per lesson, plus a hardwired line L_E.
- Capped OR gates feed the gadget's lines.
- Five copies of a capped "two or more lines" detector (θ = 2).
- Every writable cell has garble ports from these detectors, with total garble gain ≥ θ.

**What the design achieves.**
- Any lesson with two or more lines is a no-op: every pulsed writable cell fires, so nothing writes. A static per-cell check shows this holds in every state, not only in reached states.
- Rules "one lesson per read" and "only these lessons" therefore become unreachable violations.
- "E only after two presentations" cannot be enforced by a monotone, inhibition-free law. But an early E is always publicly detectable, through the gadget's own 01/10 readout check. An optional tamper-bit latch makes it explicit.

**Exhaustive BFS over all 2^(2n+1) − 1 subsets of lines, in every order, for n = 3, 4, 5 and m = 1, 2.**
- Every final is either exactly s(f(x)), where x is set by the first-lived lesson of each pair, or fails the public check.
- 0 violations and 0 leaking multi-line lessons.
- Every x is reachable, and the state still depends only on f(x).
- Control without protection, n = 3: 8 and 24 wrong-x histories land on valid finals.

**Timed caveat.** The timed version needs four additions with known delay and jitter bounds:
- refractory entry cells;
- a detector window covering interaction plus writing;
- delayed delivery of data behind the garble;
- refractory gadget cells.

These must exclude partial doses. This has not been simulated.

## Open
- **The timed native cell:** partial doses must be excluded. Otherwise the inverse problem becomes a linear programme.
- **Scale:** n ≥ 1,500; algebraic attacks.
- **The seal:** write-integrity is a hardware assumption. A substrate where the state is reachable only through history would remove this assumption.

## Files

| Folder | Contents |
|---|---|
| `lean/` | Goldreich gadget proof. `OrderNecessity.lean` is an unchanged copy from kernel-R. `build.sh` expects kernel-R's pinned `proof/lean` package; adjust the paths inside. |
| `goldreich/` | Python and C exhaustive checks of the gadget and its relaxations. |
| `hardness/` | Planted generator and attacks: CDCL, Algorithm X, local search, BP, MILP, leak test, X3C equivalence. Plus raw logs. |
| `quietness/` | Quietness test, survey propagation, basin test, and their logs. |
| `one-time-memory/` | Learning-law one-time memories: atomic, analog, dual-rail, spike-level searches. |
| `timed-presents/` | Cell-local presents: shield attack, synchronisation, learning-proportional presents. |
| `keys/` | Twin-cell experiments (abstraction and native R engine) and the inexpressible-subspace search. |

**Running the scripts.**
- Scripts that use the kernel-R model (`closure.py`, or the native engine in `archive/reciprocal/experiments/reciprocal/`) look for kernel-R in the `KERNEL_R` environment variable. By default they look for a `kernel-R` checkout next to this repository.
- Run each script from its own folder, e.g. `cd hardness && python3 x3c.py 1 200`.
- Lean: `cd lean && KERNEL_R=/path/to/kernel-R ./build.sh OrderGoldreich && ./build.sh GoldAudit`.

# D2: polymorphism census of learning rules vs measured history-recovery cost

This is exploration, not a preregistered study. Everything lives in `learning-manufacture/dichotomy/polymorphism-census/`. The repositories were only read, never modified. The run took about 2 h of wall time on 3 worker processes, sharing a 4-core box with the D1 task.

## 0. Verdict (short)

**Agreement.** Prediction and measurement were compared on 99 Boolean writer-CSP rules (table in §7).
- **Predicted P (53 rules):** 52 measured easy or polynomial. One is "P but CDCL-hard": the affine toggle rule at k = 4. Here CaDiCaL looks exponential while Gaussian elimination is instant. That is a known resolution weakness on XOR, not a real disagreement.
- **Predicted NP-hard (46 rules):** 27 measured exponential-looking (censored at n ≤ 240, or an exponential fit). 2 are undetermined (wall-limited CEGAR). 17 are easy or polynomial on random curricula.
- **7 of the 17 are the k = 4 three-ingredient rules, and they were only below the overlap regime.** Re-run at mean port degree 24, all of them blow up: censored by n = 90–150. Three of them, (t=1,C=1), all-or-none C=1 and unguarded all-or-none C=1, have identical dynamics to a re-run rule. After this density correction, 34 of 46 NP-hard rules are measured hard.
- **The other 10 are distributional.** Four are clipped guards with t > C, four are exogenous clip rules and two are Boolean mod-3. Each has a specific, checkable reason, and none says the worst-case classification is wrong (§4).

**Kill criterion 1 ("a polymorphism-free rule that is clearly polynomial on random curricula").**
- **Literally, it is triggered**, for example by clipped guarded rules with t > C, such as (t,C,k) = (3,2,3): n^2.7, matching M1b's n^2.
- **In substance, it is not.** These rules are NP-hard only through relations that random curricula almost never produce: unsaturated "exactly-g" ports, outnumbered by saturated "at-least-C" ports. A planted worst-case target, such as g ≡ 1 on W (an X3C embedding), makes the same rule hard.
- The criterion must be restated for the *effective* language of the instance distribution, not the worst-case language.
- **BSF is not a candidate at all.** It has depression, so it is not a writer-CSP. Its depression-off variant has a dual-Horn count language, so a polymorphism exists and P is predicted. That matches the measured P^2.85 (§6).

**Kill criterion 2 ("a rule with all three kernel-R ingredients that has a polymorphism").** Not triggered by any rule with k ≥ 3: every guard + forward-only + whole-dose rule has Γ_R containing exactly-g-of-d, with no Siggers operation. **But the dichotomy as stated in the ROADMAP is false at lesson size k = 2.**
- Three-ingredient rules with 2-port lessons have no polymorphism, yet their count constraints are polynomial in the worst case: exact general factor or perfect matching (Cornuéjols 1988). The full inverse problem is polynomial only at threshold 1; from threshold 2 on, the order condition makes it NP-complete even with 2-port lessons (`twoPort_lived_iff_hamPath`, `bipartite_lived_iff_hamPath`; see `lean/notes/LearningLawDichotomy.md`).
- The reason is that each lesson variable occurs in exactly k port constraints. The right statement is a dichotomy indexed by (Γ_R, k):
  - k ≥ 3: Schaefer / Bulatov–Zhuk;
  - k = 2: edge-CSP / Δ-matroid theory.

**The ingredient story needs two corrections.**
1. *"Without the silence guard the past is a trivial union"* holds only for clipped doses.
   - An unguarded all-or-none rule, where a write is vetoed if any port is saturated, is NP-hard and measured exponential. With C = 1 it is literally the t = 1 guarded rule.
   - An exogenous hidden gate, such as an unobserved reward with whole doses, is also NP-hard.
   - What is needed is *a hidden per-lesson binary choice*. A guard, a saturation veto or an exogenous gate can supply it.
2. **Order collapse fails for guarded rules with t ≥ 2 that can bite on partly written lessons.**
   - Only 0–99 % of count-CSP solutions are realisable by a lived order, depending on the rule.
   - For these rules the inverse problem is a mixed Boolean + temporal CSP, outside the finite-template dichotomy. Bodirsky–Kára temporal CSPs are the natural extension.

## 1. Protocol

**Rule family.** Single cell; ports g ∈ {0..C}; a curriculum of m distinct uniformly random k-sets; one pass (`rules.py`). 99 Boolean rules:
- **lived, guarded:** t = 1–6, C = 1–3, mode `clip` (+1 to unsaturated ports) or `allnone` (+1 to all ports, or nothing if any port is saturated), k = 2, 3, 4;
- **lived, unguarded:** clip or all-or-none;
- **exogenous gate** ("free": writer status hidden, planted Bernoulli(ρ = ½)), with dose toggle, OR, count, clip2, clip3 or mod3.

On top of that:
- 6 non-Boolean rules (§5), Siggers search only;
- 2 erasure rules (§6);
- 1 extra XOR experiment.

**Deriving Γ_R** (`derive.py`). The residual symmetric relations on non-constant writer variables, collected from 400 realised small instances per rule.
- Classified by Schaefer: closure under const0, const1, AND, OR, majority and minority (`schaefer.py`).
- Cross-checked by a SAT search for an idempotent 4-ary Siggers operation at arity ≤ 4. It agreed with Schaefer on all 99 rules.
- For k = 2: Cornuéjols' gap criterion.

**Measurement** (`measure.py`, `ordersolve.py`).
- **Instances:** n ∈ {60, 90, 120, 150, 180, 240}, 5 reps. Mean port degree D = k·m/n ∈ {9, 12}, i.e. c = m/n = 4.5/6 (k = 2), 3/4 (k = 3), 2.25/3 (k = 4). The table reports the harder of the two densities.
- **Publication:** the curriculum is **published sorted**, and the lived order is never visible to the encoder.
- **Solver:** CaDiCaL 1.5.3 via pysat. Budget 200k conflicts or 30 s per instance. A series stops after the first n where at least 3 of 5 runs are censored.
- **Collapse-exact rules:** count-CSP CNF (pairwise exactly-one, sequential-counter cardinalities, one-hot DFA for mod constraints). A lived order is reconstructed and re-simulated.
- **Guarded t ≥ 2 rules (collapse fails):** an exact order-aware encoding adapted from M1b `capped.py`. It uses writer bits, precedence literals with eager same-port triangles and lazy cycle cuts, and per-writer guard counters.
- **Verification:** every solved instance was re-simulated from zero and reproduces the final state: 5,299 / 5,299 solved runs.
- **Labels:**
  - "EXP": censored at some n ≤ 240, or an exponential fit with a power exponent > 4 that beats the power fit;
  - "easy": max median ≤ 1,000 conflicts;
  - otherwise "poly";
  - "wall": at least half the runs at some n hit the 30 s wall clock with < 20k conflicts, i.e. time spent in CEGAR rounds rather than search.
- **A harness artefact, excluded from censoring:** in unguarded clip rules the count model may declare a no-op lesson a "writer". My order heuristic rejects it, which costs blocking rounds at 0 conflicts and caused some 30 s stops at n = 240.

**Collapse probe** (t ≥ 2 guarded rules, n ≤ 90). Take 5 distinct count-CSP solutions per instance and decide exactly whether each is realisable by a lived order.

**Caveats.**
- 5 reps per cell; a power law and an exponential cannot be told apart reliably over n = 60–240. The strong signal is the 2–4 decade cost gap and the censoring.
- The k = 4 densities turned out to lie below the overlap regime (see the extra runs in §4).
- Γ_R is derived from sampled realised instances. Its worst-case realisability (whether every CSP(Γ_R) instance with k occurrences arises as a curriculum and target) is argued explicitly only for the exactly-g rows (X3C / j-fold exact cover embeddings).

## 2. From rule to history language: what Γ_R is and where the map is exact

**Variables and constraints.** Writer bits x_T ∈ {0,1}, one per lesson. Constraints sit at ports. A port of degree d with final value g allows a set A ⊆ {0..d} of writer counts. Every Γ_R in this family is a set of *symmetric* Boolean relations R_{A,d} = {x : Σx ∈ A}, plus the constants 0 and 1:
- **Constant 0:** a lesson that touches an unwritten port.
- **Constant 1:** a "forced writer", i.e. a lesson that would still write at the final state. In a monotone rule a non-writer can be moved to the end without loss, so a lesson that is not a no-op at the end must be a writer.

Γ_R is reported as the **residual** relations on non-constant variables after the rule-forced constants and trivial propagation. Without that step, "unguarded clip" would look NP-hard because exactly-g relations appear in it, although every variable in those relations is forced. `derive.py` collects the residual relations from 400 realised random instances per rule (n = 10–40, mean port degree 1.5–14, arity ≤ 6).

| rule ingredient | allowed counts at a port with final g | relation |
|---|---|---|
| whole dose: all-or-none, or guard with t ≤ C (the guard silences a lesson before any of its ports saturates) | {g} | exactly-g-of-d |
| clipped dose (t > C, or no guard), port not saturated (g < C) | {g} | exactly-g-of-d |
| clipped dose, saturated port (g = C) | {C,…,d} | at-least-C (upward closed, so dual-Horn) |
| no guard, clip | every lesson touching an unsaturated port is forced to 1 | residual: at-least-j only, 1-valid |
| exogenous gate, toggle dose | {a ≡ g mod 2} | affine |
| exogenous gate, mod-3 counter | {a ≡ g mod 3} | not Schaefer; general-factor gap 2 |

**Lesson size is the occurrence bound.**
- Each lesson variable occurs in exactly k port constraints, so the inverse problem is not CSP(Γ_R) but **CSP(Γ_R) with every variable occurring exactly k times**.
- **k ≥ 3.** With constants available, bounded occurrence does not change Schaefer's dichotomy; hardness is realised directly by X3C with each element in at most 3 sets. (I believe Dalmau–Ford, MFCS 2003, state this in general; I did not re-check the exact statement.)
- **k = 2** is the *edge-CSP*. Its theory is Δ-matroids (Feder), not polymorphisms. For symmetric relations it is the **general factor problem**: Cornuéjols (1988) showed it is polynomial when every allowed set has gaps of length at most 1, and NP-complete otherwise (Lovász's {0,3} example).
- So "exactly one writer" with k = 2 is perfect matching, which is in P, even though 1-in-d has no Schaefer polymorphism.
- Lesson size 2 is therefore a *counterexample to the literal claim "P iff WNU polymorphism"*. The statement has to be indexed by (Γ_R, k).

**Order collapse: where the count CSP is exactly the inverse problem.** Proved here, all elementary:
- **t = 1, any C.** A writer needs all its ports at 0, so writers are pairwise disjoint and any order of S works.
- **Guard off, all-or-none.** Exact counts ≤ C guarantee that a writer never meets a saturated port, so any order of S works.
- **Guard off, clip.** Trivial.
- **Exogenous gate.** There is no order condition at all.
- **A guard that never bites (t ≥ kC).** Equivalent to guard off.
- **Guarded all-or-none, C = 1.** Same argument as t = 1.

**Where it fails (the shaky region): guarded rules with t ≥ 2 that can bite on partly written lessons.**
- A writer must satisfy Σ_p min(C, #earlier writers on p) ≤ t − 1. That is a *precedence* condition on S, the "forest" condition of M1. It is not a finite-domain constraint on writer bits.
- Exact test: take 5 distinct solutions of the count CSP and ask an exact order solver whether each is realisable. Depending on the rule, between 0 % and 100 % of the tested solutions are realisable (the "collapse" column in the table); most rules are well below 100 %. For example:
  - t = 3, C = 2, k = 3: 0/50 realisable;
  - t = 2, C = 2, k = 3: 31/50;
  - all-or-none t = 3, C = 2: 50/50.
- For these rules the inverse problem is a **mixed Boolean + temporal CSP**: writer bits plus a strict order over (ℚ, <). The finite-template dichotomy does not apply as stated. The natural home is Bodirsky–Kára's temporal-CSP classification, combined with the Boolean part.
- I measured these rules with an exact order-aware solver (`ordersolve.py`, adapted from M1b `capped.py`). Their "predicted" class is the class of the count relaxation, flagged *collapse fails*.

## 3. Worst-case classification: summary

- **k ≥ 3, P side (dual-Horn / 1-valid / affine):**
  - every unguarded clip rule;
  - guarded clip rules with C = 1 and t ≥ 2: the count relaxation is "at least one writer" (OR), and the guard only adds order;
  - guards that never bite (t ≥ kC);
  - exogenous OR and toggle (affine).
- **k ≥ 3, NP-hard side** (exactly-g-of-d with 1 ≤ g ≤ d − 1, d ≥ 3, or a mix such as at-least-2 with exactly-1 that leaves every Schaefer class):
  - every rule with whole doses and a hidden per-lesson choice: guarded t ≤ C, all-or-none with or without a guard, exogenous count;
  - clipped guarded rules with C ≥ 2 and t < kC;
  - exogenous clip2, clip3 and Boolean mod3.
- **k = 2:** everything is P (gaps ≤ 1: exact b-matching or general factor) except exogenous mod3, whose allowed sets {0,3,6,…} have gap 2 (NP-complete by Cornuéjols/Lovász).
  - *Later correction:* this reads Γ_R only. For rules whose order does not collapse, such as guarded t = 2 with C = 2 or 3 (rules 11 and 20), the order condition alone makes the worst case NP-complete (`lean/OrderHamilton.lean`, Hamiltonian s–t paths). The easy measurements are on random curricula.
- **Boundary detail:** for C = 2, k = 3, the guard threshold t = 5 still gives an NP-hard language, and t = 6 = kC collapses to unguarded, hence P.

**Explicit worst-case embeddings for the exactly-g rows** (k = 3; ports outside W have g = 0):
- **Guarded t ≤ 3 (any C ≥ 1), or all-or-none (any C):** target g ≡ 1 on W.
  - The writers are disjoint, every write is whole, and every non-writer inside W has final sum 3 ≥ t, so it is silent.
  - The target is reachable iff an exact cover exists (X3C).
- **Guarded t ∈ {4,5,6}, C = 3:** target g ≡ 2 (2-fold exact cover, NP-complete).
  - Any non-writer has final sum 6 ≥ t.
  - Writers need an order with prefix sums < t, which is the collapse question. For t = 4 it is not automatic.
- **Clipped t > C (for example (3,2)):** the g ≡ 1 target above. No port saturates, so clipping never occurs and the instance is X3C.

## 4. Why 17 predicted-NP-hard rules are easy on random curricula (average case ≠ worst case)

| group | rules | measured | reason |
|---|---|---|---|
| clipped guards, t > C (C = 2, t = 3, 4, 5; C = 3, t = 4) | 4 | n^2.5–2.9 or flat | **The hard relation is rare.** At the overlap densities almost every written port is saturated, giving dual-Horn "≥ C", and the few unsaturated "exactly-g" ports do not form a giant core. Collapse also fails (0–49 % realisable), so the true problem is the order-aware one, which M1b also measured polynomial at (3,2). The X3C embedding of §3 shows the worst case is still hard. **This is the kill-1 trigger, and it is distributional.** |
| exogenous clip2 / clip3, k = 3, 4 | 4 | 0 conflicts | A planted Bernoulli(½) gate saturates almost every port, making them "≥ C". Extra runs with ρ = 0.1–0.2 leave most ports at 0 and are also 0 conflicts: the planted random gate never lands in the exactly-g-heavy regime. |
| exogenous mod3 | k = 2 (gap-2 general factor), k = 3 | flat; n^3.6 with 1/5 censored at 240 | k = 2: gap-2 sets occur only at high-degree ports, a small fraction. k = 3 is borderline: costs reach 1.5·10^5 at n = 240, so it is not clearly polynomial. |
| three-ingredient rules at k = 4 (t = 1, C = 1–3; all-or-none C = 1; unguarded all-or-none C = 1; t = 2, C = 3) | 7 | 0 conflicts or n^2.1 (main grid); **EXP at D = 24** | **Below the overlap regime.** At mean port degree ≤ 12 with 4-sets, few lessons lie inside W, and unit propagation forces the whole cover (0 conflicts). Extra runs at D = 24 (c = 6): see below. |

**Extra runs (k = 4 at mean port degree 24; low-ρ exogenous clip):**

| rule | D (mean port degree) | median conflicts by n (censored/5) |
|---|---|---|
| lived G t=1 C=1 clip k=4 | 24 | 60:131 90:1360 120:18956 150:32774(2/5) |
| lived G t=2 C=2 clip k=4 | 24 | 60:37769(1/5) 90:≥200k(5/5) |
| lived G t=1 C=2 clip k=4 | 24 | 60:117 90:431 120:9005(2/5) 150:184137(2/5) |
| lived G t=2 C=3 clip k=4 | 24 | 60:7969 90:≥200k(4/5) |
| free clip2 k=3 rho=0.12 | 9 | 60:0 90:0 120:0 150:1 |
| free clip3 k=3 rho=0.2 | 9 | 60:1 90:16 120:6 150:5 |
| free clip2 k=4 rho=0.1 | 9 | 60:0 90:0 120:0 150:0 |

**Result.** With 4-sets in the overlap regime (c = 6), the three-ingredient rules are exponential-looking: t = 1 goes 131 → 32,774 conflicts (2/5 censored) by n = 150, and t = 2 with C = 2 or 3 is censored at n = 90. The k = 4 'easy' entries in the main table were a density artefact. Low-ρ exogenous clip rules stay trivial, a distributional effect of the planted Bernoulli gate.

**No rule is "clearly polynomial" in a regime where its hard relation has positive density in the propagation core.** Where the core is giant and made of exactly-g relations, the cost explodes, in all 27 such rules. To rule out a real kill-1 one would need, per rule, the density at which the exactly-g core appears, and then a measurement there. For the k = 4 three-ingredient family that is what the D = 24 runs do.

## 5. Non-Boolean writer domains (dose levels / multiplicities in {0,1,2})

`nonbool.py` runs a SAT search for a 4-ary Siggers operation s(r,a,r,e) = s(a,r,e,a). The search is idempotent, with all three constants added, as forced lessons and zero ports realise them. The relations are each rule's port relations at arity 2–3 and every value g. Named polymorphisms are checked as well.
- If arities 2–3 already admit no Siggers operation, the language is NP-hard: Kearnes–Marković–McKenzie, with Bulatov–Zhuk.
- When a Siggers operation exists, tractability comes from the named operation, which preserves the relation at every arity by an elementary argument.

| rule (variable = dose level / multiplicity of a lesson) | Siggers (idempotent) | named polymorphism | class |
|---|---|---|---|
| NB1 graded or multiple whole doses, exact sum Σx = g | none | – | NP-hard (contains 1-in-3 on {0,1}) |
| NB2 graded doses clipped at C = 2 | none | – | NP-hard |
| NB3 level write g = max(current, level) | yes | max (semilattice) | P (arc consistency) |
| NB4 level erasure g = min | yes | min | P |
| NB5 cyclic counter Σx mod 3 = g, x ∈ {0,1,2} | yes | x−y+z mod 3 (Maltsev) | P (Gaussian elimination over Z₃) |
| NB6 guarded t = 1 with dose levels {1,2} | none | – | NP-hard |

**Readings.**
- Graded integer doses do not rescue tractability. Only *continuous* doses do: Σx = g over ℝ≥0 is an LP. This matches the ROADMAP's "partial doses make the problem LP-solvable", but only in the continuous limit. The measured leak of cut doses is a different mechanism: fractional parts that sign the author.
- The domain matters: "Σ ≡ g mod 3" is NP-hard with Boolean writers (free mod3, k ≥ 3) but in P when each lesson can deposit 0, 1 or 2 units (NB5).

## 6. Rules with erasure (outside the writer-CSP class) and BSF

**Erasure breaks the map.** With depression the final state is not a function of the writer multiset, so Γ_R as a writer-bit CSP does not exist. Two cases:
- **DEP1, signed overwrite (no guard, C = 1).** Each lesson has a public sign and sets its ports to that sign.
  - Inverse by reverse peeling: a lesson can be placed last among the remaining lessons when every port it disagrees with has already been "freed" by a later lesson.
  - This is a Horn least fixpoint: peel(T) ← ∧ freed(p) over the disagreeing ports p, and freed(p) ← peel(U) for each U ∋ p. Greedy peeling is complete.
  - Measured: 60/60 recovered and verified, from n = 60 to 960 and k = 2–4, in milliseconds (`depress.py`, `depress.txt`).
  - "Free erasures add lattice operations" is right in this sense: erasure turns the problem into a Horn fixpoint.
- **DEP2, guarded t = 1 with deterministic reset.** A firing lesson zeroes its ports.
  - Here the backward step is disjunctive: "some port was 1".
  - I found no polymorphism argument and no polynomial algorithm. Random orders reproduce the final state with probability 0/200, since each order gives a different final state.
  - Not classified and not measured beyond that. M1 measured the q = 0.2 stochastic variant as ~n^1.7.

**Is BSF in the class? No.** BSF, the Brader–Senn–Fusi-type stop-learning control in `bsf-comparison/`, has:
- a margin gate on the summed input. This is a guard of the kernel-R type: whole-pattern silence.
- binary synapses, i.e. C = 1 with clipped writes. Potentiating an active synapse that is already 1 is a no-op, so writes are clipped.
- depression for σ = 0 patterns: erasure.

It therefore lacks two of the three ingredients: forward-only writes and whole doses. With depression it is not a writer-CSP at all; its nearest relative is DEP1 plus a gate.

**BSF with depression off (M1b exp A)** is in the class, with clipped C = 1 writes and a margin guard:
- Its count language is "J_i = 1 ⇒ at least one writer, J_i = 0 ⇒ none" plus constants. That is at-least-1 (OR), which is dual-Horn, so **P is predicted**. The guard adds order constraints (collapse fails), exactly as for the G t ≥ 2, C = 1 rules here, which are also measured easy.
- Measured P^2.85, so prediction and measurement **agree**.

**BSF is not a polymorphism-free rule, so it cannot trigger kill criterion 1.**

## 7. Rule table (99 Boolean rules) and agreement matrix

How to read the columns:
- **Γ_R:** the most frequent residual relations, written '=g/d' (exactly g of d), '≥g/d', 'par' (parity) or a set; the trailing digits are the constants present.
- **ingredients:** G = guard that can bite; sat-veto = all-or-none; gate = exogenous hidden gate; mono = forward-only; whole = unclipped whole doses.
- **collapse:** 'exact' means the count CSP is the inverse problem (proved, §2); otherwise the share of count-CSP solutions that are realisable, with the exact order-aware solver used for the measurement.
- **median conflicts:** '≥200k(x/5)' marks censoring; '[wall x]' marks wall-clock stops with few conflicts (CEGAR time).
- **agree?:** 'avg-easy' = predicted NP-hard but easy on this random-curriculum distribution (§4); 'NO (P but CDCL-hard)' = affine, solved instantly by Gaussian elimination (§6b).

| # | rule | ingredients | Γ_R (top residual relations; consts) | class (Schaefer / k=2 general factor) | pred | collapse | median conflicts by n (worst of D=9,12) | fit exp vs power | measured | agree? |
|---|---|---|---|---|---|---|---|---|---|---|
| 0 | lived G t=1 C=1 clip k=2 | G,mono,whole | =1/3 =1/2 =1/4 =1/6; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 1 | lived G t=2 C=1 clip k=2 | G,mono | ≥1/2 ≥1/3 ≥1/4 ≥1/5; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 2 | lived G t=3 C=1 clip k=2 | mono | ≥1/2 ≥1/3 ≥1/4 ≥1/5; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 3 | lived G t=4 C=1 clip k=2 | mono | ≥1/2 ≥1/3 ≥1/4 ≥1/5; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 4 | lived G t=5 C=1 clip k=2 | mono | ≥1/2 ≥1/3 ≥1/4 ≥1/5; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 5 | lived G t=6 C=1 clip k=2 | mono | ≥1/2 ≥1/3 ≥1/4 ≥1/5; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 6 | lived G t=2 C=1 allnone k=2 | G,sat-veto,mono,whole | =1/3 =1/2 =1/4 =1/6; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 7 | lived G t=3 C=1 allnone k=2 | sat-veto,mono,whole | =1/3 =1/2 =1/4 =1/6; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 8 | lived noG C=1 clip k=2 | mono | ≥1/2 ≥1/3 ≥1/4 ≥1/5; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 9 | lived noG C=1 allnone k=2 | sat-veto,mono,whole | =1/3 =1/2 =1/4 =1/6; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 10 | lived G t=1 C=2 clip k=2 | G,mono,whole | =1/3 =1/2 =1/4 =1/6; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 11 | lived G t=2 C=2 clip k=2 | G,mono,whole | =1/2 =1/3 =1/4 =1/5; 01 | k=2 edge-CSP, general factor, max gap 0 | P | fails (89/100 realisable) | D=12: 60:0 90:0 120:59 150:0 180:60 240:98 | ×1.1/30 (R² 0.77) vs n^0.7 (R² 0.69) | easy | yes |
| 12 | lived G t=3 C=2 clip k=2 | G,mono | ≥2/4 ≥2/5 ≥2/6 ≥2/3; 01 | k=2 edge-CSP, general factor, max gap 0 | P | fails (2/100 realisable) | D=12: 60:281 90:403 120:466 150:556 180:715 240:960 | ×1.2/30 (R² 0.98) vs n^0.9 (R² 0.98) | easy | yes |
| 13 | lived G t=4 C=2 clip k=2 | G,mono | ≥2/3 ≥2/4 ≥2/5 ≥2/6; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 14 | lived G t=5 C=2 clip k=2 | mono | ≥2/3 ≥2/4 ≥2/5 ≥2/6; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 15 | lived G t=6 C=2 clip k=2 | mono | ≥2/3 ≥2/4 ≥2/5 ≥2/6; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 16 | lived G t=3 C=2 allnone k=2 | G,sat-veto,mono,whole | =2/6 =2/4 =2/5 =1/2; 01 | k=2 edge-CSP, general factor, max gap 0 | P | fails (100/100 realisable) | D=9: 60:50 90:126 120:0 150:119 180:0 240:0 | ×1.3/30 (R² 0.52) vs n^0.9 (R² 0.64) | easy | yes |
| 17 | lived noG C=2 clip k=2 | mono | ≥2/3 ≥2/4 ≥2/5 ≥2/6; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 18 | lived noG C=2 allnone k=2 | sat-veto,mono,whole | =2/6 =2/4 =2/5 =1/2; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=12: 60:0 90:0 120:0 150:0 180:3 240:2 | – | easy | yes |
| 19 | lived G t=1 C=3 clip k=2 | G,mono,whole | =1/3 =1/2 =1/4 =1/6; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 20 | lived G t=2 C=3 clip k=2 | G,mono,whole | =1/2 =1/3 =1/4 =1/5; 01 | k=2 edge-CSP, general factor, max gap 0 | P | fails (86/100 realisable) | D=12: 60:0 90:0 120:0 150:0 180:0 240:97 | – | easy | yes |
| 21 | lived G t=3 C=3 clip k=2 | G,mono,whole | =1/2 =2/4 =2/6 =2/3; 01 | k=2 edge-CSP, general factor, max gap 0 | P | fails (100/100 realisable) | D=12: 60:92 90:90 120:125 150:88 180:107 240:138 | ×1.1/30 (R² 0.45) vs n^0.2 (R² 0.39) | easy | yes |
| 22 | lived G t=4 C=3 clip k=2 | G,mono | =2/3 =1/2 =2/4 ≥3/6; 01 | k=2 edge-CSP, general factor, max gap 0 | P | fails (13/100 realisable) | D=12: 60:341 90:412 120:546 150:666 180:671 240:979 | ×1.2/30 (R² 0.97) vs n^0.7 (R² 0.97) | easy | yes |
| 23 | lived G t=5 C=3 clip k=2 | G,mono | ≥3/6 ≥3/5 ≥3/4 ≥2/3; 01 | k=2 edge-CSP, general factor, max gap 0 | P | fails (39/100 realisable) | D=12: 60:295 90:389 120:390 150:485 180:598 240:870 | ×1.2/30 (R² 0.98) vs n^0.7 (R² 0.91) | easy | yes |
| 24 | lived G t=6 C=3 clip k=2 | G,mono | ≥3/6 ≥3/5 ≥3/4 ≥2/3; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 25 | lived noG C=3 clip k=2 | mono | ≥3/6 ≥3/5 ≥3/4 ≥2/3; 1 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 26 | lived noG C=3 allnone k=2 | sat-veto,mono,whole | =3/6 =1/2 =3/5 =2/3; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=12: 60:0 90:0 120:1 150:0 180:0 240:6 | – | easy | yes |
| 27 | free toggle k=2 | gate,mono | par0/2 =1/2 par1/3 par0/3; 01 | k=2 edge-CSP, general factor, max gap 1 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 28 | free or k=2 | gate,mono | ≥1/2 ≥1/3 ≥1/4 ≥1/5; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 29 | free count k=2 | gate,mono,whole | =1/2 =1/3 =2/3 =2/4; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=12: 60:2 90:6 120:14 150:9 180:8 240:43 | ×1.5/30 (R² 0.75) vs n^1.8 (R² 0.77) | easy | yes |
| 30 | free clip2 k=2 | gate,mono | ≥2/6 ≥2/5 ≥2/4 ≥2/3; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 31 | free clip3 k=2 | gate,mono | =1/2 ≥3/6 ≥3/5 =1/3; 01 | k=2 edge-CSP, general factor, max gap 0 | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 32 | free mod3 k=2 | gate,mono | =1/2 =2/3 =1/3 =2/4; 01 | k=2 edge-CSP, general factor, max gap 2 (mod3 gaps in big ports) | NP-hard | exact | D=12: 60:601 90:909 120:1065 150:1082 180:1085 240:1120 | ×1.1/30 (R² 0.59) vs n^0.4 (R² 0.78) | poly | avg-easy |
| 33 | lived G t=1 C=1 clip k=3 | G,mono,whole | =1/6 =1/5 =1/4 =1/3; 01 | Schaefer: none | NP-hard | exact | D=12: 60:54 90:509 120:12368 150:50340 180:≥200k(4/5) | ×10.7/30 (R² 0.98) vs n^7.7 (R² 0.98) | EXP | yes |
| 34 | lived G t=2 C=1 clip k=3 | G,mono | ≥1/3 ≥1/2 ≥1/4 ≥1/5; 01 | Schaefer: dual-Horn | P | fails (1/100 realisable) | D=12: 60:51 90:25 120:52 150:58 180:165 240:113 | ×1.3/30 (R² 0.57) vs n^1.0 (R² 0.51) | easy | yes |
| 35 | lived G t=3 C=1 clip k=3 | G,mono | ≥1/3 ≥1/2 ≥1/4 ≥1/5; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 36 | lived G t=4 C=1 clip k=3 | mono | ≥1/3 ≥1/2 ≥1/4 ≥1/5; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 37 | lived G t=5 C=1 clip k=3 | mono | ≥1/3 ≥1/2 ≥1/4 ≥1/5; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 38 | lived G t=6 C=1 clip k=3 | mono | ≥1/3 ≥1/2 ≥1/4 ≥1/5; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 39 | lived G t=2 C=1 allnone k=3 | G,sat-veto,mono,whole | =1/6 =1/5 =1/4 =1/3; 01 | Schaefer: none | NP-hard | exact | D=12: 60:207 90:579 120:2228 150:50148(1/5) 180:≥200k(4/5) | ×5.9/30 (R² 0.93) vs n^5.6 (R² 0.85) | EXP | yes |
| 40 | lived G t=3 C=1 allnone k=3 | G,sat-veto,mono,whole | =1/6 =1/5 =1/4 =1/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:24 90:386 120:28 150:721 180:2170 240:26015(1/5) | ×3.0/30 (R² 0.80) vs n^4.5 (R² 0.72) | EXP | yes |
| 41 | lived noG C=1 clip k=3 | mono | ≥1/3 ≥1/2 ≥1/4 ≥1/5; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 42 | lived noG C=1 allnone k=3 | sat-veto,mono,whole | =1/6 =1/5 =1/4 =1/3; 01 | Schaefer: none | NP-hard | exact | D=12: 60:230 90:1952 120:9350 150:79653(1/5) 180:193079(2/5) 240:≥200k(5/5) | ×5.6/30 (R² 0.99) vs n^6.3 (R² 0.99) | EXP | yes |
| 43 | lived G t=1 C=2 clip k=3 | G,mono,whole | =1/6 =1/5 =1/4 =1/3; 01 | Schaefer: none | NP-hard | exact | D=12: 60:196 90:1517 120:11444 150:46248 180:≥200k(3/5) | ×6.3/30 (R² 0.99) vs n^6.0 (R² 0.99) | EXP | yes |
| 44 | lived G t=2 C=2 clip k=3 | G,mono,whole | =1/6 =1/5 =1/3 =1/4; 01 | Schaefer: none | NP-hard | fails (71/100 realisable) | D=12: 60:410 90:2926 120:6201 150:53422(1/5) 180:≥200k(4/5) | ×4.6/30 (R² 0.97) vs n^5.0 (R² 0.95) | EXP | yes |
| 45 | lived G t=3 C=2 clip k=3 | G,mono | =1/3 =1/4 =1/2 =1/6; 01 | Schaefer: none | NP-hard | fails (0/100 realisable) | D=12: 60:700 90:1568 120:2324 150:15320 180:7083 240:30585(1/5) | ×1.9/30 (R² 0.87) vs n^2.7 (R² 0.89) | poly | avg-easy |
| 46 | lived G t=4 C=2 clip k=3 | G,mono | ≥2/6 ≥2/5 ≥2/4 ≥2/3; 01 | Schaefer: none | NP-hard | fails (9/100 realisable) | D=12: 60:92 90:269 120:663 150:259 180:2396 240:3255 | ×1.8/30 (R² 0.81) vs n^2.5 (R² 0.80) | poly | avg-easy |
| 47 | lived G t=5 C=2 clip k=3 | G,mono | ≥2/6 ≥2/5 ≥2/4 ≥2/3; 01 | Schaefer: none | NP-hard | fails (49/100 realisable) | D=12: 60:7 90:0 120:8 150:5 180:17 240:17 | ×1.2/30 (R² 0.48) vs n^0.6 (R² 0.37) | easy | avg-easy |
| 48 | lived G t=6 C=2 clip k=3 | G,mono | ≥2/6 ≥2/3 ≥2/4 ≥2/5; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 49 | lived G t=3 C=2 allnone k=3 | G,sat-veto,mono,whole | =1/3 =1/4 =2/5 =2/6; 01 | Schaefer: none | NP-hard | fails (100/100 realisable) | D=12: 60:357 90:1330 120:11451 150:43377 180:184094(2/5) 240:≥200k(5/5) | ×4.9/30 (R² 0.99) vs n^5.8 (R² 0.97) | EXP | yes |
| 50 | lived noG C=2 clip k=3 | mono | ≥2/6 ≥2/3 ≥2/4 ≥2/5; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 51 | lived noG C=2 allnone k=3 | sat-veto,mono,whole | =2/6 =2/5 =2/4 =2/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:800 90:4264 120:13524 150:163642(1/5) 180:≥200k(5/5) | ×5.5/30 (R² 0.98) vs n^5.5 (R² 0.94) | EXP | yes |
| 52 | lived G t=1 C=3 clip k=3 | G,mono,whole | =1/6 =1/5 =1/4 =1/3; 01 | Schaefer: none | NP-hard | exact | D=12: 60:90 90:964 120:3583 150:74777 180:≥200k(4/5) | ×8.6/30 (R² 0.98) vs n^6.9 (R² 0.95) | EXP | yes |
| 53 | lived G t=2 C=3 clip k=3 | G,mono,whole | =1/6 =1/5 =1/3 =1/4; 01 | Schaefer: none | NP-hard | fails (65/100 realisable) | D=9: 60:401 90:4980 120:128017(1/5) 150:53469(1/5) 180:≥200k(5/5) | ×6.0/30 (R² 0.80) vs n^6.1 (R² 0.87) | EXP | yes |
| 54 | lived G t=3 C=3 clip k=3 | G,mono,whole | =1/3 =1/4 =1/6 =1/5; 01 | Schaefer: none | NP-hard | fails (99/100 realisable) | D=9: 60:123 90:1859 120:37455 150:138427(1/5) 180:≥200k(5/5) | ×11.1/30 (R² 0.98) vs n^7.9 (R² 0.99) | EXP | yes |
| 55 | lived G t=4 C=3 clip k=3 | G,mono | =1/3 =2/6 =2/5 =1/2; 01 | Schaefer: none | NP-hard | fails (46/100 realisable) | D=12: 60:147 90:591 120:1388 150:1390 180:1710 240:14349(1/5) | ×1.9/30 (R² 0.91) vs n^2.9 (R² 0.90) | poly | avg-easy |
| 56 | lived G t=5 C=3 clip k=3 | G,mono | =1/2 =2/6 =2/4 =2/5; 01 | Schaefer: none | NP-hard | fails (13/100 realisable) | D=12: 60:311 90:1950 120:2438 150:3732(1/5) 180:≥200k(3/5) | ×2.2/30 (R² 0.82) vs n^2.6 (R² 0.90) | EXP | yes |
| 57 | lived G t=6 C=3 clip k=3 | G,mono | ≥3/6 =1/2 =2/4 =2/3; 01 | Schaefer: none | NP-hard | fails (16/100 realisable) | D=9: 60:107 90:890 120:1004 150:408 180:5710[wall 2] 240:3335[wall 5] | ×1.7/30 (R² 0.62) vs n^2.4 (R² 0.68) | wall | undetermined |
| 58 | lived noG C=3 clip k=3 | mono | ≥3/6 ≥3/5 ≥3/4 ≥1/2; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 59 | lived noG C=3 allnone k=3 | sat-veto,mono,whole | =3/6 =1/2 =3/5 =2/4; 01 | Schaefer: none | NP-hard | exact | D=12: 60:620 90:2963 120:7883 150:40789 180:177119(2/5) 240:≥200k(5/5) | ×4.0/30 (R² 1.00) vs n^5.0 (R² 0.96) | EXP | yes |
| 60 | free toggle k=3 | gate,mono | par0/3 par1/5 par1/3 par0/4; 01 | Schaefer: affine | P | exact | D=12: 60:11 90:3 120:107 150:23 180:85 240:1061 | ×2.2/30 (R² 0.73) vs n^3.3 (R² 0.64) | poly | yes |
| 61 | free or k=3 | gate,mono | ≥1/2 ≥1/3 ≥1/4 ≥1/5; 01 | Schaefer: dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 62 | free count k=3 | gate,mono,whole | =1/2 =3/6 =2/4 =2/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:925 90:4574 120:13895 150:134633(2/5) 180:129998(1/5) 240:≥200k(5/5) | ×3.8/30 (R² 0.95) vs n^4.9 (R² 0.95) | EXP | yes |
| 63 | free clip2 k=3 | gate,mono | ≥2/6 ≥2/5 ≥2/4 ≥2/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | avg-easy |
| 64 | free clip3 k=3 | gate,mono | ≥3/6 ≥3/5 =1/2 ≥3/4; 01 | Schaefer: none | NP-hard | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | avg-easy |
| 65 | free mod3 k=3 | gate,mono | =2/3 =1/3 {0,3}/5 =2/4; 01 | Schaefer: none | NP-hard | exact | D=12: 60:1139 90:1505 120:7595 150:9081 180:32261 240:147357(1/5) | ×2.3/30 (R² 0.97) vs n^3.6 (R² 0.92) | poly | avg-easy |
| 66 | lived G t=1 C=1 clip k=4 | G,mono,whole | =1/4 =1/5 =1/6 =1/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | avg-easy |
| 67 | lived G t=2 C=1 clip k=4 | G,mono | ≥1/3 ≥1/4 ≥1/5 ≥1/6; 01 | Schaefer: dual-Horn | P | fails (0/100 realisable) | D=12: 60:519 90:1563 120:5225 150:12195 180:16279 240:42300 | ×2.1/30 (R² 0.94) vs n^3.2 (R² 0.99) | poly | yes |
| 68 | lived G t=3 C=1 clip k=4 | G,mono | ≥1/2 ≥1/3 ≥1/4 ≥1/5; 01 | Schaefer: dual-Horn | P | fails (39/100 realisable) | D=12: 60:2 90:4 120:8 150:14 180:6 240:19 | ×1.4/30 (R² 0.72) vs n^1.5 (R² 0.79) | easy | yes |
| 69 | lived G t=4 C=1 clip k=4 | G,mono | ≥1/2 ≥1/3 ≥1/4 ≥1/6; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 70 | lived G t=5 C=1 clip k=4 | mono | ≥1/2 ≥1/3 ≥1/4 ≥1/6; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 71 | lived G t=6 C=1 clip k=4 | mono | ≥1/2 ≥1/3 ≥1/4 ≥1/6; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 72 | lived G t=2 C=1 allnone k=4 | G,sat-veto,mono,whole | =1/4 =1/5 =1/6 =1/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | avg-easy |
| 73 | lived G t=3 C=1 allnone k=4 | G,sat-veto,mono,whole | =1/4 =1/5 =1/6 =1/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | avg-easy |
| 74 | lived noG C=1 clip k=4 | mono | ≥1/2 ≥1/3 ≥1/4 ≥1/6; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 75 | lived noG C=1 allnone k=4 | sat-veto,mono,whole | =1/4 =1/5 =1/6 =1/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | avg-easy |
| 76 | lived G t=1 C=2 clip k=4 | G,mono,whole | =1/4 =1/5 =1/6 =1/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | avg-easy |
| 77 | lived G t=2 C=2 clip k=4 | G,mono,whole | =1/5 =1/6 =1/4 =1/3; 01 | Schaefer: none | NP-hard | fails (20/20 realisable) | D=12: 60:30 90:88 120:313 150:234 180:1553 240:11961 | ×2.6/30 (R² 0.96) vs n^4.1 (R² 0.90) | EXP | yes |
| 78 | lived G t=3 C=2 clip k=4 | G,mono | =1/6 =1/5 =1/4 =1/3; 01 | Schaefer: none | NP-hard | fails (6/97 realisable) | D=9: 60:635 90:585 120:6916 150:14653(1/5) 180:≥200k(3/5) | ×3.3/30 (R² 0.87) vs n^3.7 (R² 0.81) | EXP | yes |
| 79 | lived G t=4 C=2 clip k=4 | G,mono | =1/6 ≥2/6 ≥2/5 =1/3; 01 | Schaefer: none | NP-hard | fails (0/100 realisable) | D=9: 60:9775 90:28031 120:≥200k(4/5) | – | EXP | yes |
| 80 | lived G t=5 C=2 clip k=4 | G,mono | ≥2/6 ≥2/4 ≥2/5 =1/2; 01 | Schaefer: none | NP-hard | fails (8/100 realisable) | D=9: 60:255 90:15514 120:57055(2/5) 150:≥200k(3/5) | ×15.0/30 (R² 0.92) vs n^8.0 (R² 0.96) | EXP | yes |
| 81 | lived G t=6 C=2 clip k=4 | G,mono | ≥2/6 ≥2/5 ≥2/4 ≥2/3; 01 | Schaefer: none | NP-hard | fails (24/100 realisable) | D=9: 60:8 90:57 120:60 150:366 180:1351 240:2235[wall 4] | ×2.6/30 (R² 0.92) vs n^4.2 (R² 0.95) | wall | undetermined |
| 82 | lived G t=3 C=2 allnone k=4 | G,sat-veto,mono,whole | =1/6 =1/5 =1/4 =1/3; 01 | Schaefer: none | NP-hard | fails (18/18 realisable) | D=12: 60:2798 90:12819 120:146198(2/5) 150:≥200k(3/5) | ×7.2/30 (R² 0.98) vs n^5.6 (R² 0.95) | EXP | yes |
| 83 | lived noG C=2 clip k=4 | mono | ≥2/6 ≥2/3 ≥2/4 ≥2/5; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 84 | lived noG C=2 allnone k=4 | sat-veto,mono,whole | =2/6 =2/5 =1/4 =1/3; 01 | Schaefer: none | NP-hard | exact | D=12: 60:4255 90:1674 120:162901(2/5) 150:≥200k(4/5) | ×6.2/30 (R² 0.57) vs n^4.8 (R² 0.47) | EXP | yes |
| 85 | lived G t=1 C=3 clip k=4 | G,mono,whole | =1/4 =1/5 =1/6 =1/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | avg-easy |
| 86 | lived G t=2 C=3 clip k=4 | G,mono,whole | =1/5 =1/6 =1/4 =1/3; 01 | Schaefer: none | NP-hard | fails (20/20 realisable) | D=12: 60:133 90:271 120:237 150:646 180:1531 240:1975 | ×1.6/30 (R² 0.91) vs n^2.1 (R² 0.89) | poly | avg-easy |
| 87 | lived G t=3 C=3 clip k=4 | G,mono,whole | =1/6 =1/5 =1/4 =1/3; 01 | Schaefer: none | NP-hard | fails (20/20 realisable) | D=12: 60:1890 90:14801 120:95941(2/5) 150:151214(2/5) 180:≥200k(4/5) | ×4.5/30 (R² 0.94) vs n^5.0 (R² 0.98) | EXP | yes |
| 88 | lived G t=4 C=3 clip k=4 | G,mono | =1/6 =1/4 =1/5 =2/6; 01 | Schaefer: none | NP-hard | fails (18/23 realisable) | D=9: 60:631 90:6560 120:10503 150:≥200k(3/5) | ×4.1/30 (R² 0.87) vs n^4.2 (R² 0.93) | EXP | yes |
| 89 | lived G t=5 C=3 clip k=4 | G,mono | =2/6 =1/6 =1/3 =2/5; 01 | Schaefer: none | NP-hard | fails (41/67 realisable) | D=12: 60:9000 90:38371(1/5) 120:≥200k(3/5) | – | EXP | yes |
| 90 | lived G t=6 C=3 clip k=4 | G,mono | =2/6 =1/2 =2/5 =2/4; 01 | Schaefer: none | NP-hard | fails (66/100 realisable) | D=9: 60:443 90:2165 120:15826 150:47140 180:69757 240:≥200k(5/5) | ×3.7/30 (R² 0.95) vs n^4.9 (R² 0.98) | EXP | yes |
| 91 | lived noG C=3 clip k=4 | mono | ≥3/6 ≥3/5 ≥2/3 ≥1/2; 1 | Schaefer: 1-valid,dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 92 | lived noG C=3 allnone k=4 | sat-veto,mono,whole | =3/6 =2/6 =2/5 =3/5; 01 | Schaefer: none | NP-hard | exact | D=9: 60:6131 90:≥200k(4/5) | – | EXP | yes |
| 93 | free toggle k=4 | gate,mono | par0/3 par0/4 par0/5 par1/5; 01 | Schaefer: affine | P | exact | D=9: 60:188 90:290 120:1179 150:8622 180:11051 240:48946(1/5) | ×2.7/30 (R² 0.95) vs n^4.3 (R² 0.94) | EXP | NO (P but CDCL-hard) |
| 94 | free or k=4 | gate,mono | ≥1/5 ≥1/6 ≥1/4 ≥1/3; 01 | Schaefer: dual-Horn | P | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | yes |
| 95 | free count k=4 | gate,mono,whole | =2/5 =3/6 =2/6 =3/5; 01 | Schaefer: none | NP-hard | exact | D=9: 60:99620(2/5) 90:≥200k(3/5) | – | EXP | yes |
| 96 | free clip2 k=4 | gate,mono | ≥2/6 ≥2/5 ≥2/4 ≥2/3; 01 | Schaefer: none | NP-hard | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | avg-easy |
| 97 | free clip3 k=4 | gate,mono | ≥3/6 ≥3/5 =2/5 =2/4; 01 | Schaefer: none | NP-hard | exact | D=9: 60:0 90:0 120:0 150:0 180:0 240:0 | – | easy | avg-easy |
| 98 | free mod3 k=4 | gate,mono | {2,5}/6 {2,5}/5 {0,3}/5 {1,4}/6; 01 | Schaefer: none | NP-hard | exact | D=9: 60:54249 90:≥200k(3/5) | – | EXP | yes |

| predicted \ measured | easy (≤1k) | poly | wall-limited (CEGAR, undetermined) | EXP? | EXP (censored or exp-fit) |
|---|---|---|---|---|---|
| P | 50 | 2 | 0 | 0 | 1 |
| NP-hard | 11 | 6 | 2 | 0 | 27 |


The 7 k = 4 'avg-easy' rows become EXP at D = 24 (§4 extra table).

## 6b. A polymorphism rule that CDCL finds hard (affine)

Exogenous toggle (parity) is affine, so P by Gaussian elimination. CaDiCaL on its CNF:
- **k = 4 in the main grid:** 188 → 48,946 conflicts from n = 60 to 240, which fits as exponential (×2.7 per +30 ports).
- **k = 3 with (3,3)-regular incidence (`xorexp.py`, `xorexp.txt`):** 15 → 6,299 conflicts from n = 30 to 150. Gaussian elimination solves every instance in ≤ 2 ms.

This is the known resolution lower bound for XOR (Tseitin-type). **The agreement matrix must therefore be read against the best algorithm for the class, not against CDCL alone.** Measured CDCL cost is a sound hardness signal only for languages without a polymorphism.

## 8. Verdict

1. **The rule → Γ_R map works and is mechanical** for every monotone rule where order collapses: t = 1, saturation veto (all-or-none), exogenous gates, and unguarded rules.
   - Γ_R is always a set of symmetric count relations plus constants.
   - Schaefer and Siggers agree on all 99 Boolean rules.
   - For non-Boolean doses a 4-ary Siggers search decides the 6 cases: exact graded sums are hard; max, min and mod-3 levels are tractable.
2. **The predicted class matches measured scaling wherever the prediction is about the instances actually generated:**
   - 52/53 P rules are easy or polynomial; the exception is CDCL-on-XOR.
   - 34/46 NP-hard rules are exponential-looking: 27 in the main grid plus the 7 k = 4 rules re-measured at the overlap density.
   - The other 10 are distributional (§4) and 2 are undetermined (wall-limited).
3. **Kill 1 is triggered literally but not substantively.** The literal triggers are clipped guarded rules (t > C) and planted-gate clip rules. They are worst-case NP-hard via X3C-type targets, but random curricula rarely produce the hard relation.
   - Recommended restatement: *"a rule whose effective (propagation-core) language is polymorphism-free, measured where that core is giant, yet polynomial"*.
   - **BSF is not a candidate:** its depression-off count language is dual-Horn (P, agreeing with P^2.85), and with depression it is outside the writer-CSP class.
4. **Kill 2 is not triggered for k ≥ 3.** But the theorem as phrased ("polynomial iff WNU") is **false for 2-port lessons**: three ingredients, no polymorphism, P by matching for the count constraints (the inverse problem itself is NP-complete from threshold 2, through the order alone).
   - Lesson size is the occurrence bound and must be part of the statement: Schaefer/Bulatov–Zhuk for k ≥ 3, general factor/Δ-matroids for k = 2.
5. **Order collapse is the real weak point.**
   - It is exact for t = 1, saturation-veto and exogenous rules.
   - For guarded t ≥ 2 it fails (collapse probe 0–99 % realisable). The history language there must include precedence: a Boolean × temporal CSP, where the finite-domain dichotomy says nothing yet.
   - D1's question is answered negatively for the *count* CSP. Whether a richer finite encoding exists is open.
6. **Ingredient refinement.** Hardness (k ≥ 3) needs:
   - (i) a hidden per-lesson binary choice: a guard, a saturation veto or an exogenous gate;
   - (ii) unclipped whole doses on the ports that matter (exactly-g relations);
   - (iii) forward-only writes, for the map to exist at all; erasure gives Horn peeling (DEP1) or leaves the class (DEP2, BSF).

"Silence guard" is one way to get (i), not a necessary one.

## Files

All in `learning-manufacture/dichotomy/polymorphism-census/`:
- `rules.py`: the rule family, simulator, rule → constraint map and order heuristic.
- `schaefer.py`: Schaefer closure, Cornuéjols gap test, Siggers SAT search.
- `derive.py` → `derive.json`: Γ_R and classification for each rule.
- `measure.py` → `main.jsonl`, `main.log`: the main measurement.
- `ordersolve.py`: exact order-aware solver for t ≥ 2.
- `extra.py` → `extra.jsonl`: extra runs.
- `nonbool.py` → `nonbool.json`: non-Boolean Siggers search.
- `depress.py` → `depress.txt`: erasure rules.
- `xorexp.py` → `xorexp.txt`: affine vs CDCL.
- `analyze.py`, `mdtable.py` → `table.json`, `table.md`, `analyze.txt`: aggregation and tables.

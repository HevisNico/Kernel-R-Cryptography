# LOGIC GENIUS: Lean study and vision. Is "predictable xor untraceable" attached to the physical cell?

## 1. Layer map (as checked out: kernel-R `research/history-rewrite`; crypto repo `research/lived-commitment`)

| Layer | What it is | Key files and statements |
|---|---|---|
| **L0 native hybrid cell** | CELL.md semantics: the ODEs for q, m, z, b, E; modes; first crossings; caps as projections; ±0.3%/±10% parameter boxes | `KernelR/HybridParameterExecution` (`ParameterExecution θ route s u`), `HybridParameterFlowUniqueness`, `HybridExecutionUniqueness`, `HybridNonZeno`, `HybridPhysicalInvariant`; trusted base in `proof/lean/Audit.lean` |
| **L1 dose counting** | Whole ERROR section while READY ⇒ Δz = 0.6; whole MARK under protection ⇒ Δb = 0.1; sums over complete exposed sections, conditional on section covers | `HybridDoseCounting*`, `HybridErrorSectionCovers`, `HybridMarkSectionCovers`, `docs/EXACT_DOSE_COUNTING.md` |
| **L2 native one-cell legs** | One pulse on one port, from rest | `recursive-learning/native/Training/SilentStep.silent_step_exists` (gain of the pulsed port +1 dose, others and b unchanged); `FiringStep.firing_step_exists` (one FIRE, every z and b unchanged); `NativeStopLearning.native_stop_training` (doses until the first FIRE); `JointRead.staggered_read_exists` / `trained_read_exists` (two-port *reads*, not writes) |
| **L3 native networks** | Legs woven across cells | `network-stability/NativeWeakStep`, `NativeStrongStep.strong_transaction_exists`, `native-multitoken/SynchronizedProduct` (distinct cells, no deliveries inside a segment), the finite-chain headline, `NativeRefinement`. That last one is a *partial* refinement to `MarkFeedback`, explicitly "does not instantiate `network_memory`" |
| **L4 discrete guarded cell** | `LearnedCoincidence.Layered.Cell`: gate, threshold, dose, initial gain, stop rule | `research/learned-coincidence/*`. Its own "Native refinement plan" (DESIGN.md, steps 1–4) is **a plan, not done** |
| **L5 idealised Net** | `OrderNecessity.Net`: integer gains from 0, uniform cap, integer θ, linear sum, synchronous DAG lesson | `OrderNecessity`, `OrderOffsets` (per-set thresholds and offsets), `OrderBridge(Offsets)` (L5 ↔ L4), `OrderRigidity`, `OrderDamage`, `OrderOTM` |
| **L6 Unforgeable-Learning** | Copy of `OrderNecessity` + `OrderGoldreich` + `GoldKey` + `Plurality` + `Headline` (`prediction_excludes_secret`, `headline`) | `kernel-r-cryptography/learning-manufacture/lean/` |

## 2. Is L6 attached to the physical core? **No. It is a free-standing idealisation.**

**What exists.**
- **L5 ↔ L4.** `OrderBridge` covers one cell, two ports, zero initial gain and zero bias. `OrderBridgeOffsets` covers any offsets, all groups of a cell, and nodes of a cascade. Both stay inside discrete models.
- **L2.** Native legs for **one active port**.
- **L1.** Order-free native gain *bookkeeping*: z depends only on counts of complete sections, given covers. That is native Thm A for the *state*.

**What is missing.** No chain L0 → L5 exists. There are five concrete gaps.

- **M1. Native batch lesson (the core gap).** A lesson in Net pulses a *set* of ports at once. Natively, only single-port silent and firing legs and two-port reads are proved.
  - Required: a simultaneous pulse on S ⊆ Fin 3 at a rest state ends, at rest, with **either** one FIRE and Δz = 0, Δb = 0, **or** no FIRE and exactly one whole ERROR dose on each port of S (clipped only at the cap) and none elsewhere.
  - Numerically this already holds (`dichotomy/read-at-entry/results.md`):
    - the trigger's MARK window [0.02, 0.04] ends before the earliest FIRE, at 0.057, so a fire from rest writes no b;
    - its ERROR window [1.10, 1.25] ends before the earliest READY return, at 0.057 + 1 + 0.833 ≈ 1.89, so a fire writes no z;
    - on silence, ERROR falls in READY.
- **M2. Firing predicate.** Native from rest: the cell fires iff G_S = Σ_{i∈S} e^{z_i} ≥ 0.9/h(1) ≈ 1.614. This score is exponential in dose counts, with per-port initial gain z0 and per-port cap Cᵢ. Net uses a linear Σk ≥ θ with gains starting at 0 and a uniform cap.
  - The no-competition proof only needs a *monotone* score per pulsed set, so L5 must be generalised to `ScoreNet`: per-port initial dose, per-port cap, and a monotone `fires : Finset Port → (Port → ℕ) → Prop`. `OrderOffsets` is halfway there.
- **M3. Fan-in.** The native `Port` is `Fin 3`. The Goldreich gadget has minterm cells with 5 ports (θ = 5), merge cells `Z` with up to 32 ports (θ = 0), and readouts with 2.
  - Needed: a fan-in-≤3 gadget. AND and OR trees can be built from *non-learning* native gates, by setting per-port cap = initial gain so that ERROR is projected to zero. Natively legal (Cᵢ is per-port); Net cannot express it today.
- **M4. Timing within a lesson.** Net propagates synchronously. Natively, FIRE latency runs from 0.057 to 1.0 and is strictly decreasing in G. Downstream cells need coincidence windows (WideDoseRead / JointRead give the two-port pattern). With cap-1 learning cells, G takes finitely many values, so latencies form a finite set, and windows are a finite certificate.
- **M5. Settling and b.** Lessons must be spaced at least 22–24 units apart, as the existing legs already assume. b must stay in the band the legs require, e.g. `7/100 ≤ b ≤ 1/10` in `firing_step_exists`. Because b is untouched on both branches (M1), this is invariant.

**The precise missing bridge.**
> **Native refinement of the physical Headline.** Fix a family of parameter boxes (±0.3%) for a fan-in-3 Goldreich gadget `G'`, with initial gains and per-port caps certified by margins. For every admissible lesson word h, the native execution of h from birth exists, is unique (by `HybridExecutionUniqueness`), and ends in a rest state whose dose vector, i.e. (zᵢ − z0ᵢ)/0.6 per port, equals `ScoreNet.run G' h`. At every lesson, its FIRE set equals the ScoreNet firing set.

**Difficulty.**
- M1: 3–6 weeks, given the template of `silent_step_exists` (≈900 lines for one port).
- M2 + Net generalisation and re-proof: 1–2 weeks.
- M3 (gadget re-design plus the Headline re-proof on `G'`): 2–3 weeks.
- M4 (DAG lesson timing with finite latency certificates): 4–8 weeks.
- Total: roughly 3–5 months of expert-equivalent work. Every piece has a proved precedent in the repository.

## 3. Vision: which direction gives > 5% revolutionary?

**(a) + (c), merged: "the Physical Dichotomy".** A single machine-checked theorem about the CELL.md hybrid ODE model:
- **No-competition side.** For every native network and curriculum satisfying the structural witness, the native final dose vector equals `formula K`, which is computable before the run. kernel-R's existing "memory computed before the run" results, the finite-chain headline included, become instances.
- **Competition side.** There is a native network, the fan-in-3 gadget `G'`, whose learned physical state is
  - easy to compute from its lived history,
  - as hard to trace back as Goldreich's OWF is to invert (both directions, tight),
  - and whose state *stops by itself*.

**Why this could be revolutionary.** To my knowledge it would be the first machine-checked reduction from the executions of a *continuous-time physical dynamical system* (hybrid ODE semantics with uniqueness, non-Zeno and parameter boxes) to a cryptographic hardness assumption. It would also be a theorem that *a physical learning law computes a one-way function exactly where lessons compete*. Neither formal crypto nor neuromorphic theory has anything like it, and it is the owner's sentence as a physics theorem.

**Honest odds.**
- Completion: about 45%.
- Recognised as revolutionary, given completion: about 15%.
- Overall: **≈ 7%**. The theorem is first-of-its-kind and attaches the crypto result to physics.

**(b) Generalising to every guarded rule.** D1 shows order collapse only for t = 1. Beyond that, the characterisation is degeneracy (forests, 2-degenerate graphs, capped peeling), with unbounded obstructions. This is a nice idealised classification, but it stays in L5 and is not physical. About 2%.

**(c) on its own** is a unification of existing results: major, about 1–2%.

**(d) A better variant, inside (a).** Add the *native* Thm A as part of the same statement: native z is order-free given section counts (L1 already). The physical theorem then reads: *"the physical state forgets the order of what was lived; whether it can be predicted, or only traced back by inverting an OWF, depends only on competition."* This costs little extra and is worth keeping.

## 4. First concrete theorem to prove

`native_batch_step` lives in `recursive-learning/native/Training/BatchStep.lean`. The sketch mirrors `silent_step_exists`:

```lean
theorem native_batch_step {θ ε s rest} {S : Finset Port} {later : List (Delivery 1)}
    (box : @PhysicalBox 1 θ ε) (state : RestState θ s)
    (recovery : 7/100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 1/10)
    (queue : s.pending = (S.toList.map fun p => (⟨0, p, s.time⟩ : Delivery 1)) ++ later)
    (wait : s.time + 24 ≤ rest) (laterDue : ∀ d ∈ later, rest ≤ d.due)
    (margin : (∑ p ∈ S, Real.exp (s.x 0 (.z p))) ≤ Gfire θ * (1 - μ) ∨
              Gfire θ * (1 + μ) ≤ ∑ p ∈ S, Real.exp (s.x 0 (.z p))) :
    ∃ u n, Runs θ s u n ∧ RestState θ u ∧ u.time = rest ∧ u.pending = later ∧
      u.x 0 .b = s.x 0 .b ∧
      ( (Gfire θ * (1 + μ) ≤ ∑ p ∈ S, Real.exp (s.x 0 (.z p))) →
          n = 1 ∧ ∀ q, u.x 0 (.z q) = s.x 0 (.z q) ) ∧
      ( (∑ p ∈ S, Real.exp (s.x 0 (.z p))) ≤ Gfire θ * (1 - μ) →
          n = 0 ∧ (∀ q ∈ S, u.x 0 (.z q) = min (s.x 0 (.z q) + dose θ q) (Real.log ((θ 0).cap q))) ∧
          (∀ q ∉ S, u.x 0 (.z q) = s.x 0 (.z q)) )
```

Here `Gfire θ` ≈ (q_fire − r)/h(1) is the realised threshold, and μ is the certified margin.

**Dependencies.**
- `SilentStep` (`runs_mark_silent`, `silent_entry_exists`, `silent_write_exists`);
- `FiringStep` (`first_hit`, the duration bounds);
- `JointRead.readyPulse_add` (summed drive) and `staggered_read_exists`;
- `HybridArrivals` for same-date batch admission, using the confluence lemmas (`HybridJumpConfluence`, `HybridRawJumpConfluence`) so that the interleavings of simultaneous arrivals agree;
- `HybridClipping` for the cap.

**Effort.** 3–6 weeks.

**Then:**
1. `ScoreNet` and the no-competition theorem for monotone scores (1–2 weeks);
2. one-cell refinement by induction over lessons (1 week);
3. the fan-in-3 gadget and the Headline on it (2–3 weeks);
4. DAG timing (4–8 weeks).

**What would make it fail.**
- **(i)** Simultaneous ERROR sections on several ports interfere through the main charge or the energy gate. The MARK/ERROR exclusion would then fail on some branch. *Check:* the read-at-entry simulator with 2–3 simultaneous ports, across the parameter boxes.
- **(ii)** No margin μ > 0 exists uniformly over the ±0.3% box for the gadget's G-grid. Some reachable G would sit at about 1.614. This is fixable by choosing z0, but it must be certified.
- **(iii)** The fan-in-3 gadget loses the Goldreich equivalence: learning AND trees can leak or change the race semantics. *Mitigation:* make every non-race cell non-learning (cap = initial gain).
- **(iv)** DAG latency spread exceeds every coincidence window at depth > 2. The theorem would then hold only for shallow gadgets. Goldreich needs depth about 4: race → AND-tree → OR-tree → readout.

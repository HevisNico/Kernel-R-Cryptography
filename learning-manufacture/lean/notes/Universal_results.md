# Universal.lean: universality for every system with a moving lesson and composition

Build: `lake build` in `learning-manufacture/lean` (Lean v4.35.0, Mathlib v4.35.0, `warningAsError = true`).
`Universal` is in `lakefile.toml` (lib and default target) and in `Audit.lean` (import and
`auditedModules`). The build succeeds, and the audit reports "1806 declarations checked; only
propext, Classical.choice, Quot.sound" (1513 before). There is no `sorry`.

## Summary

For an arbitrary deterministic system `T : General.System σ α`:

* **Universality.** If some lesson moves some reachable state (`T.step s a ≠ s`), every Boolean
  circuit compiles into a 6-local guarded composition of copies of `T`. The admissible histories
  that reach the public state of `y` correspond exactly to the preimages of `y`, with explicit
  maps in both directions.
* **A race is sufficient.** A race gives a moving lesson.
* **The hypothesis is necessary.** If no lesson moves any reachable state, no composition of
  `T` embeds a non-constant circuit. So, for composition as defined here,
  `OWFComplete T ↔ ∃ reachable s, ∃ a, T.step s a ≠ s`.
* **A race is not necessary.** A one-lesson counter has no race and is circuit-complete. The race
  that hiding needs (`General.secret_needs_noncommuting`) is created by the enabling conditions
  of the composite. This is proved: an embedding of a non-constant circuit forces a
  non-commuting pair in the composite.

These combine with `General` into `dichotomy_all_systems`.

## Definitions

* **Race** (`Race T`): a reachable state `s`, lessons `a b`, and an observable `obs : σ → Bool`
  such that for every list `l` over `{a, b}`,
  `obs (runFrom (step s a) l) = true` and `obs (runFrom (step s b) l) = false`.
  So the first of `a`, `b` decides the bit, and the outcome is kept under any further `a`, `b`.
  `Race.noncommuting`: `step (step s a) b ≠ step (step s b) a`.
  `Race.moves`: `step s a ≠ s`.
* **Composition** (`Wiring σ α ι Λ`, `Wiring.sys T s₀`): this is the parallel product of copies
  of `T` (indexed by `ι`, each prepared at the same state `s₀`), plus enabling conditions:
  * a composite lesson `l : Λ` presents the base lesson `les l` to the copy `tgt l`;
  * it does so only when `en l` holds, and is a no-op otherwise;
  * `en l` depends only on the copies in the finite set `reads l` (field `local_`);
  * `Wiring.Local k` means `∀ l, (reads l).card ≤ k`.

  What composition requires, stated plainly:
  1. Independent copies can run side by side.
  2. A lesson can be made conditional on the current states of a bounded number of other
     copies, and is ignored when the condition fails.
  3. In the compiler, the only fact a condition reads about a copy is whether it still equals
     the prepared state `s₀` (one bit per copy).
* **Embedding** (`Embedding T adm C`, for `C : HardHalf.Circuit n G m`): it consists of
  `pub : (Fin m → Bool) → σ`, `dec : σ → Fin m → Bool`, `enc : (Fin n → Bool) → List α` and
  `ex : List α → Fin n → Bool`, with:
  * `dec (pub y) = y`;
  * `adm (enc x) ∧ run (enc x) = pub (C.eval x)`;
  * `ex (enc x) = x`;
  * `∀ h y, adm h → run h = pub y → C.eval (ex h) = y`.

  `Key y h := adm h ∧ run h = pub y`.
* **Circuit-completeness** (`CircuitComplete T`; historical alias `OWFComplete T`): for every `n G m` and `C : Circuit n G m`, there are
  a reachable `s₀`, types `ι Λ` (with `DecidableEq ι` and `Fintype Λ`) and `W : Wiring σ α ι Λ`
  such that `W.Local 6` holds and `Nonempty (Embedding (W.sys T s₀) (Admissible univ.val) C)`.
  The admissible histories are the enumerations of the curriculum "every composite lesson
  once", which is `General.System.Admissible`.
  No running-time condition is imposed on `enc`, `dec`, `ex`, `pub`: the predicate says only
  that every circuit embeds, with histories ↔ preimages and both counting inequalities. The
  compiler's maps are explicit and of linear size (`Oracle.compiler_size`); their polynomial
  running time, hence the equivalence with one-way functions in the cryptographic sense, is
  argued on paper, not proved in Lean.
* `Frozen T := ∀ s, Reach univ s → ∀ a, step s a = s`.

## Statements proved

### Embeddings in general

* `Embedding.paths_iff_preimage`: `(∃ h, E.Key y h ∧ E.ex h = x) ↔ C.eval x = y`.
* `Embedding.pub_inj`: `E.pub y = E.pub y' → y = y'`.
* `Embedding.transfer`: for every adversary `A : σ → List α`,
  `#{x | Key (C x) (A (pub (C x)))} ≤ #{x | C (ex (A (pub (C x)))) = C x}`.
* `Embedding.converse_transfer`: for every inverter `I`,
  `#{x | C (I (C x)) = C x} ≤ #{x | Key (C x) (enc (I (dec (pub (C x)))))}`.
* `Embedding.transfers`: both inequalities together (`Embedding.Transfers`).
* `Embedding.not_commuteOn`: for an embedding with `adm = Admissible K`,
  `C.eval x ≠ C.eval x' → ¬ T.CommuteOn {l | l ∈ K}`.

### The compiler (for any `T`, `s`, `a` with `T.step s a ≠ s`)

* `Rail N m`: the composite's copies are the wire rails `w k u` (two per wire) and the output
  rails `o j v` (two per output).
* `Circuit.wiring s a`: rail `r` presents `a` to copy `r` when
  `copy r = s ∧ C.psi (flags s g) r` holds. The condition `psi` is:
  * on the first rail of an input wire: `True`;
  * on the first rail of a gate wire: the other rail is untouched, and both gate inputs are
    readable (exactly one rail written) with values `va vb` such that `op va vb = u`;
  * on the second rail of any wire: allowed once the first rail is written;
  * on an output rail `(j, v)`: the other output rail is untouched and the output wire reads `v`.
* `Circuit.wiring_local`: `(C.wiring s a).Local 6`.
* `step_lift`, `run_lift0`: the composite run equals `lift` of a run on write-once flags. Here
  `lift F i = if F i then T.step s a else s`, and `lift` is injective (`lift_inj`).
* `Inv`, `inv_step`, `inv_run`: invariant of every flag run. The ghost `V` records the value
  of each wire (the rail written first). It states:
  * a readable wire reads `V`;
  * every written gate satisfies its equation in `V`, and its inputs are written;
  * every written output rail `(j, v)` has `V (out j) = v`.
* `sound_flags`: ending at the public flags of `y` gives `C.eval (inputs V) = y`.
* `honest`, `honest_run`, `honest_adm`: the honest history writes the first rails of all wires
  in topological order, then the output rails, then the second rails. It enumerates every rail
  exactly once and ends at `(pubF (C.eval x), C.wire x)`.
* **`circuitEmbedding C ht : Embedding ((C.wiring s a).sys T s) (Admissible univ.val) C`**, with:
  * `pub y = lift (pubF y)`: all wire rails written, output rail `(j, y j)` written;
  * `enc = honest C`;
  * `ex h = inputs` of the ghost of `h`, which reads, for each input wire, which of its two
    rails was written first;
  * `dec g j = flags s g (o j true)`.

  The input values do not appear in the public state. They live only in the order of the
  writes.

### Universality, necessity, characterisation

* **`owfComplete_of_moves`**: `(∃ s, T.Reach univ s ∧ ∃ a, T.step s a ≠ s) → OWFComplete T`.
* **`owfComplete_of_race`**: `Race T → OWFComplete T`.
* `frozen_run`: in a frozen system, every composite prepared at a reachable state stays at its
  initial state.
* `Embedding.const_of_frozen`: an embedding into such a composite forces `C` to be constant.
* **`not_owfComplete_of_frozen`**: `Frozen T → ¬ OWFComplete T` (witness: the identity circuit
  `idCircuit`).
* **`owfComplete_iff_moves`**: `OWFComplete T ↔ ∃ s, T.Reach univ s ∧ ∃ a, T.step s a ≠ s`.
* `counter_no_race_but_owfComplete`: `IsEmpty (Race counter) ∧ OWFComplete counter`, where
  `counter : System ℕ Unit` steps `k ↦ k + 1`. A race is sufficient but not necessary.

### The guarded network

* `netRace : Race (NetBridge.sys (oneCell (Fin 3)))`: one cell (threshold 1, cap 1), with
  `s = 0`, `a = {0, 2}`, `b = {1, 2}` and `obs g = (g 0 = 1)`. The first lesson writes its
  ports, and the shared port 2 blocks the other lesson forever.
* `net_owfComplete`: the guarded net is circuit-complete.
* `goldEmbedding C h2`: for every circuit with `2 ≤ n + G` wires, the native network
  `GoldLocal.net C.chkP (C.chkS h2)` of `HardHalf` is an `Embedding` with:
  * admissibility "interface condition and `E` presented";
  * `pub = HardHalf.pub`;
  * `enc = honest ∘ C.wire`;
  * `ex = inputs ∘ xOf`.

  This uses `chk_inverts'`, the version of `Circuit.chk_inverts` for an arbitrary output word.
  So `HardHalf`'s compiler is an instance of the abstract notion, with one network per circuit.

### The dichotomy

**`dichotomy_all_systems (T : System σ α) (K : Multiset α)`** is the conjunction of:

* **(A)** `T.CommuteOn {x | x ∈ K} → T.Predictable K ∧ ∀ h h', Admissible K h → Admissible K h' → h' ∈ T.Paths K (T.run h)`.
* **(B)** `Race T → OWFComplete T ∧ ∀ n G m (C : Circuit n G m), ∃ s₀, T.Reach univ s₀ ∧ ∃ W : Wiring σ α (Rail (n+G) m) (Rail (n+G) m), W.Local 6 ∧ ∃ E : Embedding (W.sys T s₀) (Admissible univ.val) C, E.Transfers ∧ (∀ y x, (∃ h, E.Key y h ∧ E.ex h = x) ↔ C.eval x = y) ∧ ∀ x x', C.eval x ≠ C.eval x' → ¬ (W.sys T s₀).CommuteOn {l | l ∈ univ.val}`.
* **(C)** `Frozen T → ¬ OWFComplete T`.

`dichotomy_net` instantiates (A) and (B) for the one-cell guarded network.

## Scope and what remains

* **The race hypothesis is weaker than it looks.** Once composition allows enabling conditions,
  universality needs only a moving lesson, and this is exactly necessary
  (`owfComplete_iff_moves`). The competition that `General` shows to be necessary for a secret
  past is supplied by the enabling conditions of the composite (`Embedding.not_commuteOn`), not
  by the base system. A statement "race + composition ⇒ circuit-complete" is therefore true
  (`owfComplete_of_race`), but its race hypothesis can be weakened to a moving lesson and no
  further.
* **Forgetting comes from the order of writes.** Each wire is held on two rails. Once both
  rails are written, the state no longer shows which rail came first. So no erasing primitive
  is required of the base system.
* **What is not formalised** (scaffold at the end of `Universal.lean`):
  * **S1, resource bounds.** The wiring has `2(n+G) + 2m` copies, and each enabling condition
    reads at most 6 copies (`Oracle.compiler_size`). Polynomial time for `enc`, `ex` and the
    wiring is argued on paper, not stated or proved in Lean.
  * **S2, preparation.** Copies start at a reachable `s₀`. A guarded setup phase from
    `T.init` is not formalised; it is not needed when `s₀ = T.init`, as in `netRace`.
  * **S3, single network.** The composite of network copies is a guarded product. It is not
    proved to be a single `OrderNecessity.Net`. The native one-network statement is
    `goldEmbedding`.
  * **S4, hardness.** Circuit-completeness is a reduction. That some circuit family is hard to
    invert remains an assumption.

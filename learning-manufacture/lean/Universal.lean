import General
import HardHalf
import Mathlib.Tactic.DeriveFintype

/-! # Universality: every system with a moving lesson and composition compiles every circuit

This module completes the dichotomy of `General` for an **arbitrary** deterministic system
`T : General.System σ α`.

## Definitions

* `Race T`: a reachable state `s`, two lessons `a b` and an observable bit `obs : σ → Bool` such
  that the first of `a`, `b` decides `obs`, and the decision is kept under any further
  presentations of `a` and `b`. A race is a non-commuting pair at a reachable state with a
  recorded outcome (`Race.noncommuting`).
* `Wiring σ α ι Λ` and `Wiring.sys`: **composition**. Copies of `T`, indexed by `ι`, run in
  parallel, each prepared in the same reachable state `s₀`. A composite lesson `l : Λ` presents
  the base lesson `les l` to the copy `tgt l` when its enabling condition `en l` holds and is a
  no-op otherwise; `en l` reads only the copies in the finite set `reads l`. `Wiring.Local k`
  bounds the number of copies an enabling condition reads. This is the parallel product of
  copies together with "feeding recorded outcomes as enabling conditions of later lessons".
* `Embedding T adm C`: a circuit embedding. A public-state map `pub`, a decoder `dec`, an
  encoder `enc` (inputs to histories) and an extractor `ex` (histories to inputs) such that
  `enc x` is an admissible history reaching `pub (C x)`, `ex (enc x) = x`, and **every**
  admissible history reaching `pub y` is mapped by `ex` to a preimage of `y`.
* `CircuitComplete T` (historical alias `OWFComplete T`): every Boolean circuit
  (`HardHalf.Circuit`) has an embedding into some `6`-local wiring of copies of `T` prepared at
  a reachable state, with the curriculum "every composite lesson once" as the admissibility
  condition. No running-time condition is imposed on the maps of an embedding: the predicate is
  combinatorial. The compiler's maps are explicit and of linear size (`Oracle.compiler_size`);
  their polynomial running time, hence the equivalence with one-way functions in the
  cryptographic sense, is argued on paper, not proved in Lean.

## Main results

* `Embedding.paths_iff_preimage`, `Embedding.transfer`, `Embedding.converse_transfer`: an
  embedding makes recovering a history to `pub y` equivalent to inverting `C` on `y`, with
  explicit maps, and gives both counting inequalities of `HardHalf` for every adversary.
* `Embedding.not_commuteOn`: a curriculum embedding of a non-constant circuit forces a
  non-commuting pair at a reachable state of the composite (composition creates races).
* `owfComplete_of_moves`: **universality.** If some reachable state of `T` is moved by some
  lesson (`T.step s a ≠ s`), every circuit compiles into a `6`-local wiring of copies of `T`
  (`circuitEmbedding`).
* `Race.moves`, `owfComplete_of_race`: a race gives a moving lesson, hence universality.
  `counter_no_race_but_owfComplete`: the converse fails (a one-lesson counter has no race and
  is circuit-complete); under composition with enabling conditions the race is produced by the
  composite itself (`Embedding.not_commuteOn`).
* `not_owfComplete_of_frozen`, `owfComplete_iff_moves`: the moving-lesson hypothesis is
  necessary. If every lesson fixes every reachable state, every composite is constant and only
  constant circuits embed. So `OWFComplete T ↔ ∃ reachable s, ∃ a, T.step s a ≠ s`.
* `netRace`, `net_owfComplete`: the guarded `Net` (one cell of `HardHalf.oneCell`) has a race,
  hence is circuit-complete; `goldEmbedding`: the native per-circuit networks of `HardHalf` are
  embeddings in the sense of this module (interface admissibility).
* `dichotomy_all_systems`: for every system and curriculum, (A) commutation on reachable states
  gives predictability and makes every admissible order a path; (B) a race (with composition)
  gives circuit-completeness with both transfer inequalities; (C) without any moving lesson, no
  non-constant circuit embeds.

## How the compiler works

Every copy is used as a write-once flag: "untouched" is the prepared state `s₀`, "written" is
`T.step s₀ a ≠ s₀`, and every composite lesson is enabled only on an untouched copy. Each wire
`k` of the circuit has two rails `(k, true)`, `(k, false)`. The rail written first carries the
wire's value; it can be read by a gate while the other rail is still untouched. Writing the
first rail of a gate wire is enabled only if the gate equation holds for the values read from
its two inputs. Writing the second rail is enabled once the first is written; it erases the
value from the state (both rails written). Output rails `(j, v)` are written once, only when
the output wire reads `v`. The public state for `y` has every wire rail written and output rail
`(j, y j)` written. The value of a wire is not visible in that state; it lives in the order in
which its two rails were written, which `ex` reads from the history. -/

set_option linter.unusedSectionVars false

namespace Universal

open General General.System HardHalf Finset

variable {σ α : Type*}

/-! ## Races -/

/-- A race at a reachable state `s`: the first of `a`, `b` decides the observable bit `obs`,
and the outcome is kept under any further presentations of `a` and `b`. -/
structure Race (T : System σ α) where
  s : σ
  a : α
  b : α
  obs : σ → Bool
  reach : T.Reach Set.univ s
  keepA : ∀ l : List α, (∀ x ∈ l, x = a ∨ x = b) → obs (T.runFrom (T.step s a) l) = true
  keepB : ∀ l : List α, (∀ x ∈ l, x = a ∨ x = b) → obs (T.runFrom (T.step s b) l) = false

variable {T : System σ α}

/-- A race is a non-commuting pair at a reachable state. -/
theorem Race.noncommuting (R : Race T) :
    T.step (T.step R.s R.a) R.b ≠ T.step (T.step R.s R.b) R.a := by
  intro e
  have h1 := R.keepA [R.b] (by simp)
  have h2 := R.keepB [R.a] (by simp)
  simp only [runFrom_cons, runFrom_nil] at h1 h2
  rw [e, h2] at h1
  exact Bool.false_ne_true h1

/-- A race moves its state: `a` changes `s`. -/
theorem Race.moves (R : Race T) : T.step R.s R.a ≠ R.s := by
  intro e
  have h1 := R.keepA [R.b] (by simp)
  have h2 := R.keepB [] (by simp)
  simp only [runFrom_cons, runFrom_nil] at h1 h2
  rw [e, h2] at h1
  exact Bool.false_ne_true h1

/-! ## Composition -/

/-- **Composition.** Copies of a system indexed by `ι` run in parallel. Composite lesson `l`
presents base lesson `les l` to copy `tgt l` when `en l` holds; `en l` reads only the copies
in `reads l`. -/
structure Wiring (σ α ι Λ : Type*) where
  tgt : Λ → ι
  les : Λ → α
  reads : Λ → Finset ι
  en : Λ → (ι → σ) → Prop
  local_ : ∀ l (g g' : ι → σ), (∀ i ∈ reads l, g i = g' i) → (en l g ↔ en l g')

/-- Every enabling condition reads at most `k` copies. -/
def Wiring.Local {ι Λ : Type*} (W : Wiring σ α ι Λ) (k : ℕ) : Prop := ∀ l, (W.reads l).card ≤ k

open Classical in
/-- The composite system: every copy prepared at `s₀`; a disabled lesson is a no-op. -/
noncomputable def Wiring.sys {ι Λ : Type*} [DecidableEq ι] (W : Wiring σ α ι Λ)
    (T : System σ α) (s₀ : σ) : System (ι → σ) Λ where
  step g l := if W.en l g then Function.update g (W.tgt l) (T.step (g (W.tgt l)) (W.les l)) else g
  init := fun _ => s₀

/-! ## Circuit embeddings -/

/-- A circuit embedding into `T` with admissibility condition `adm`. -/
structure Embedding (T : System σ α) (adm : List α → Prop) {n G m : ℕ} (C : Circuit n G m) where
  pub : (Fin m → Bool) → σ
  dec : σ → Fin m → Bool
  enc : (Fin n → Bool) → List α
  ex : List α → Fin n → Bool
  dec_pub : ∀ y, dec (pub y) = y
  keygen : ∀ x, adm (enc x) ∧ T.run (enc x) = pub (C.eval x)
  enc_ex : ∀ x, ex (enc x) = x
  sound : ∀ h y, adm h → T.run h = pub y → C.eval (ex h) = y

namespace Embedding

variable {adm : List α → Prop} {n G m : ℕ} {C : Circuit n G m}

/-- A key for the public state of `y`: an admissible history that reaches it. -/
def Key (E : Embedding T adm C) (y : Fin m → Bool) (h : List α) : Prop :=
  adm h ∧ T.run h = E.pub y

/-- **Exact correspondence.** `x` is the extracted input of some key for `pub y` iff `x` is a
preimage of `y`. Keys are sent to preimages by `ex`, preimages to keys by `enc`, and
`ex ∘ enc = id`. -/
theorem paths_iff_preimage (E : Embedding T adm C) (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h, E.Key y h ∧ E.ex h = x) ↔ C.eval x = y := by
  constructor
  · rintro ⟨h, ⟨ha, hr⟩, rfl⟩
    exact E.sound h y ha hr
  · rintro rfl
    exact ⟨E.enc x, E.keygen x, E.enc_ex x⟩

/-- The public state determines the output. -/
theorem pub_inj (E : Embedding T adm C) {y y' : Fin m → Bool} (e : E.pub y = E.pub y') :
    y = y' := by
  rw [← E.dec_pub y, e, E.dec_pub]

open Classical in
/-- **Transfer (recovering the past is as hard as inverting `C`).** For every adversary `A`
mapping public states to histories, the inverter `x ↦ ex (A (pub (C x)))` succeeds on at least
as many inputs as `A` produces keys. -/
theorem transfer (E : Embedding T adm C) (A : σ → List α) :
    (univ.filter fun x : Fin n → Bool => E.Key (C.eval x) (A (E.pub (C.eval x)))).card ≤
      (univ.filter fun x : Fin n → Bool =>
        C.eval (E.ex (A (E.pub (C.eval x)))) = C.eval x).card := by
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact E.sound _ _ hx.1 hx.2

open Classical in
/-- **Converse transfer.** For every inverter `I` of `C`, the key adversary
`σ ↦ enc (I (dec σ))` produces keys on at least as many inputs as `I` inverts. -/
theorem converse_transfer (E : Embedding T adm C) (I : (Fin m → Bool) → Fin n → Bool) :
    (univ.filter fun x : Fin n → Bool => C.eval (I (C.eval x)) = C.eval x).card ≤
      (univ.filter fun x : Fin n → Bool =>
        E.Key (C.eval x) (E.enc (I (E.dec (E.pub (C.eval x)))))).card := by
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  rw [E.dec_pub]
  refine ⟨(E.keygen _).1, ?_⟩
  rw [(E.keygen _).2, hx]

/-- **Composition creates races.** A curriculum embedding of a non-constant circuit forces two
lessons of the curriculum that do not commute at some reachable state. -/
theorem not_commuteOn {K : Multiset α} (E : Embedding T (Admissible K) C) {x x' : Fin n → Bool}
    (ne : C.eval x ≠ C.eval x') : ¬ T.CommuteOn {l | l ∈ K} := by
  intro hc
  have hp := predictable_of_commuteOn hc
  apply ne
  apply E.pub_inj
  rw [← (E.keygen x).2, ← (E.keygen x').2]
  exact hp _ _ (E.keygen x).1 (E.keygen x').1

end Embedding

/-- **Circuit-completeness.** Every circuit embeds into some `6`-local wiring of copies of `T`
prepared at a reachable state, with the curriculum "every composite lesson once".

Scope: the maps `enc`, `dec`, `ex`, `pub` of an `Embedding` carry no efficiency condition. The
predicate states only that every circuit embeds, with histories corresponding exactly to
preimages and both counting inequalities (`Embedding.transfer`, `Embedding.converse_transfer`).
The maps of the universal compiler are explicit and of linear size (`Oracle.compiler_size`);
their polynomial running time, hence the equivalence with one-way functions in the
cryptographic sense, is argued on paper, not proved in Lean. -/
def CircuitComplete (T : System σ α) : Prop :=
  ∀ (n G m : ℕ) (C : Circuit n G m), ∃ s₀, T.Reach Set.univ s₀ ∧
    ∃ (ι Λ : Type) (_ : DecidableEq ι) (_ : Fintype Λ) (W : Wiring σ α ι Λ), W.Local 6 ∧
      Nonempty (Embedding (W.sys T s₀) (Admissible (univ : Finset Λ).val) C)

/-- Historical name of `CircuitComplete`, kept so that existing statements are unchanged. It
asserts exact circuit embeddings, not cryptographic one-wayness: running time is not part of
the definition (see `CircuitComplete`). -/
abbrev OWFComplete (T : System σ α) : Prop := CircuitComplete T

/-! ## The compiler -/

/-- Rails: two per wire, two per output. -/
inductive Rail (N m : ℕ) where
  | w (k : Fin N) (u : Bool)
  | o (j : Fin m) (v : Bool)
  deriving DecidableEq, Fintype

section Compiler

variable {n G m : ℕ} (C : Circuit n G m)

/-- Wire `k` reads `u`: rail `(k, u)` written, rail `(k, ¬u)` untouched. -/
def Rd (F : Rail (n + G) m → Bool) (k : Fin (n + G)) (u : Bool) : Prop :=
  F (.w k u) = true ∧ F (.w k (!u)) = false

/-- The gate of a non-input wire. -/
def gateOf {k : Fin (n + G)} (h : ¬ k.val < n) : Fin G := ⟨k.val - n, by have := k.isLt; omega⟩

theorem gw_gateOf {k : Fin (n + G)} (h : ¬ k.val < n) : gw (gateOf h) = k :=
  Fin.ext (by simp [gw, gateOf]; omega)

/-- Enabling condition of a rail, on the written flags `F` (besides "the rail is untouched"). -/
def _root_.HardHalf.Circuit.psi (F : Rail (n + G) m → Bool) : Rail (n + G) m → Prop
  | .w k u => if h : k.val < n then True else
      (F (.w k (!u)) = false ∧ ∃ va vb, Rd F (C.a (gateOf h)) va ∧ Rd F (C.b (gateOf h)) vb ∧
        C.op (gateOf h) va vb = u) ∨ F (.w k (!u)) = true
  | .o j v => F (.o j (!v)) = false ∧ Rd F (C.out j) v

/-- Full enabling condition on flags. -/
def _root_.HardHalf.Circuit.phi (F : Rail (n + G) m → Bool) (r : Rail (n + G) m) : Prop :=
  F r = false ∧ C.psi F r

/-- The rails an enabling condition reads. -/
def _root_.HardHalf.Circuit.reads : Rail (n + G) m → Finset (Rail (n + G) m)
  | .w k u => if h : k.val < n then [.w k u].toFinset else
      [.w k u, .w k (!u), .w (C.a (gateOf h)) true, .w (C.a (gateOf h)) false,
        .w (C.b (gateOf h)) true, .w (C.b (gateOf h)) false].toFinset
  | .o j v => [.o j v, .o j (!v), .w (C.out j) true, .w (C.out j) false].toFinset

theorem _root_.HardHalf.Circuit.reads_card (r : Rail (n + G) m) : (C.reads r).card ≤ 6 := by
  cases r with
  | w k u =>
    dsimp only [Circuit.reads]
    split_ifs
    · exact (List.toFinset_card_le _).trans (by simp)
    · exact (List.toFinset_card_le _).trans (by simp)
  | o j v => exact (List.toFinset_card_le _).trans (by simp)

theorem rd_congr {F F' : Rail (n + G) m → Bool} {k : Fin (n + G)}
    (h : ∀ v, F (.w k v) = F' (.w k v)) (u : Bool) : Rd F k u ↔ Rd F' k u := by
  simp only [Rd, h]

theorem _root_.HardHalf.Circuit.psi_congr {F F' : Rail (n + G) m → Bool} {r : Rail (n + G) m}
    (h : ∀ i ∈ C.reads r, F i = F' i) : C.psi F r ↔ C.psi F' r := by
  cases r with
  | w k u =>
    dsimp only [Circuit.psi]
    split_ifs with hk
    · exact Iff.rfl
    · have m : ∀ i ∈ [Rail.w k u, .w k (!u), .w (C.a (gateOf hk)) true,
          .w (C.a (gateOf hk)) false, .w (C.b (gateOf hk)) true,
          .w (C.b (gateOf hk)) false], F i = F' i := by
        intro i hi; apply h; simp only [Circuit.reads, hk, dite_false]; exact List.mem_toFinset.2 hi
      have e1 : F (.w k (!u)) = F' (.w k (!u)) := m _ (by simp)
      have ea : ∀ v, F (.w (C.a (gateOf hk)) v) = F' (.w (C.a (gateOf hk)) v) := by
        intro v; cases v
        · exact m _ (by simp)
        · exact m _ (by simp)
      have eb : ∀ v, F (.w (C.b (gateOf hk)) v) = F' (.w (C.b (gateOf hk)) v) := by
        intro v; cases v
        · exact m _ (by simp)
        · exact m _ (by simp)
      simp only [e1, rd_congr ea, rd_congr eb]
  | o j v =>
    have m : ∀ i ∈ [Rail.o j v, .o j (!v), .w (C.out j) true, .w (C.out j) false],
        F i = F' i := by
      intro i hi; apply h; exact List.mem_toFinset.2 hi
    have e1 : F (.o j (!v)) = F' (.o j (!v)) := m _ (by simp)
    have eo : ∀ u, F (.w (C.out j) u) = F' (.w (C.out j) u) := by
      intro u; cases u
      · exact m _ (by simp)
      · exact m _ (by simp)
    simp only [Circuit.psi, e1, rd_congr eo]

/-! ### The flag run with its ghost (the value of each wire) -/

/-- Ghost update: a first write of rail `(k, u)` sets the value of wire `k` to `u`. -/
def gup (F : Rail (n + G) m → Bool) (V : Fin (n + G) → Bool) : Rail (n + G) m → Fin (n + G) → Bool
  | .w k u => if F (.w k (!u)) = false then Function.update V k u else V
  | .o _ _ => V

open Classical in
/-- One step on flags and ghost. -/
noncomputable def _root_.HardHalf.Circuit.gstep (p : (Rail (n + G) m → Bool) × (Fin (n + G) → Bool))
    (r : Rail (n + G) m) : (Rail (n + G) m → Bool) × (Fin (n + G) → Bool) :=
  if C.phi p.1 r then (Function.update p.1 r true, gup p.1 p.2 r) else p

/-- Run on flags and ghost from `p`. -/
noncomputable def _root_.HardHalf.Circuit.grunFrom (p : (Rail (n + G) m → Bool) × (Fin (n + G) → Bool))
    (h : List (Rail (n + G) m)) : (Rail (n + G) m → Bool) × (Fin (n + G) → Bool) :=
  h.foldl C.gstep p

/-- Initial flags and ghost. -/
def p0 : (Rail (n + G) m → Bool) × (Fin (n + G) → Bool) := (fun _ => false, fun _ => false)

/-! ### Simulation by any system with a moving lesson -/

variable {C}

section Sim

variable (s : σ) (a : α)

open Classical in
/-- Written flags of a composite state: copy `i` differs from the prepared state `s`. -/
noncomputable def flags (s : σ) (g : Rail (n + G) m → σ) : Rail (n + G) m → Bool :=
  fun i => decide (g i ≠ s)

/-- The circuit's wiring of copies of `T`: rail `r` presents `a` to copy `r`, enabled when copy
`r` is untouched (`= s`) and `psi` holds on the written flags. -/
def _root_.HardHalf.Circuit.wiring (C : Circuit n G m) (s : σ) (a : α) :
    Wiring σ α (Rail (n + G) m) (Rail (n + G) m) where
  tgt r := r
  les _ := a
  reads r := insert r (C.reads r)
  en r g := g r = s ∧ C.psi (flags s g) r
  local_ r g g' h := by
    have e : g r = g' r := h r (mem_insert_self _ _)
    rw [e, C.psi_congr (F := flags s g) (F' := flags s g')
      (fun i hi => by simp only [flags]; rw [h i (mem_insert_of_mem hi)])]

theorem _root_.HardHalf.Circuit.wiring_local (C : Circuit n G m) : (C.wiring s a).Local 6 := by
  intro r
  show (insert r (C.reads r)).card ≤ 6
  rw [Finset.insert_eq_of_mem]
  · exact C.reads_card r
  · cases r with
    | w k u =>
      dsimp only [Circuit.reads]; split_ifs <;> simp
    | o j v => simp [Circuit.reads]

open Classical in
/-- Flags as copy states: untouched `s`, written `T.step s a`. -/
noncomputable def lift (T : System σ α) (F : Rail (n + G) m → Bool) : Rail (n + G) m → σ :=
  fun i => if F i then T.step s a else s

variable {s a}

theorem flags_lift (ht : T.step s a ≠ s) (F : Rail (n + G) m → Bool) :
    flags s (lift s a T F) = F := by
  funext i; unfold flags lift; cases F i <;> simp [ht]

theorem lift_inj (ht : T.step s a ≠ s) {F F' : Rail (n + G) m → Bool}
    (e : lift s a T F = lift s a T F') : F = F' := by
  rw [← flags_lift ht F, ← flags_lift ht F', e]

theorem step_lift (ht : T.step s a ≠ s) (F : Rail (n + G) m → Bool) (V : Fin (n + G) → Bool)
    (r : Rail (n + G) m) :
    ((C.wiring s a).sys T s).step (lift s a T F) r = lift s a T (C.gstep (F, V) r).1 := by
  have en : (C.wiring s a).en r (lift s a T F) ↔ C.phi F r := by
    show lift s a T F r = s ∧ _ ↔ _
    rw [flags_lift ht]
    unfold Circuit.phi lift
    cases F r <;> simp [ht]
  unfold Wiring.sys Circuit.gstep
  simp only
  by_cases hp : C.phi F r
  · simp only [en, hp, ↓reduceIte]
    have hr : F r = false := hp.1
    funext i
    by_cases hi : i = r
    · subst hi; simp [lift, Circuit.wiring, hr]
    · simp [Function.update_of_ne hi, lift, Circuit.wiring]
  · simp only [en, hp, ↓reduceIte]

theorem run_lift (ht : T.step s a ≠ s) (h : List (Rail (n + G) m)) :
    ∀ p, ((C.wiring s a).sys T s).runFrom (lift s a T p.1) h = lift s a T (C.grunFrom p h).1 := by
  induction h with
  | nil => intro p; rfl
  | cons r h ih =>
    intro p
    rw [runFrom_cons, step_lift ht p.1 p.2 r, ih]
    rfl

theorem run_lift0 (ht : T.step s a ≠ s) (h : List (Rail (n + G) m)) :
    ((C.wiring s a).sys T s).run h = lift s a T (C.grunFrom p0 h).1 := by
  have : ((C.wiring s a).sys T s).init = lift s a T (p0 (n := n) (G := G) (m := m)).1 := by
    funext i; simp [lift, p0, Wiring.sys]
  rw [run, this, run_lift ht]

end Sim

/-! ### The invariant: written rails are consistent with the ghost wire values -/

/-- Wire `k` has a written rail. -/
def Wr (F : Rail (n + G) m → Bool) (k : Fin (n + G)) : Prop := ∃ u, F (.w k u) = true

variable (C) in
/-- The invariant of every run of the flag system. -/
structure Inv (F : Rail (n + G) m → Bool) (V : Fin (n + G) → Bool) : Prop where
  rd : ∀ k u, F (.w k u) = true → F (.w k (!u)) = false → V k = u
  gate : ∀ g : Fin G, Wr F (gw g) →
    V (gw g) = C.op g (V (C.a g)) (V (C.b g)) ∧ Wr F (C.a g) ∧ Wr F (C.b g)
  out : ∀ j v, F (.o j v) = true → V (C.out j) = v ∧ Wr F (C.out j) ∧ F (.o j (!v)) = false

theorem inv_p0 : Inv C (p0 (n := n) (G := G) (m := m)).1 (p0 (n := n) (G := G) (m := m)).2 :=
  ⟨fun _ _ h _ => by simp [p0] at h, fun _ ⟨_, h⟩ => by simp [p0] at h,
    fun _ _ h => by simp [p0] at h⟩

theorem inv_step {F : Rail (n + G) m → Bool} {V : Fin (n + G) → Bool} (I : Inv C F V)
    (r : Rail (n + G) m) : Inv C (C.gstep (F, V) r).1 (C.gstep (F, V) r).2 := by
  unfold Circuit.gstep
  by_cases hp : C.phi F r
  swap
  · simp only [hp, ↓reduceIte]; exact I
  simp only [hp, ↓reduceIte]
  obtain ⟨hr, hψ⟩ := hp
  cases r with
  | o j v =>
    obtain ⟨hno, hrd⟩ := hψ
    simp only [gup]
    have fw : ∀ k u, Function.update F (.o j v) true (.w k u) = F (.w k u) :=
      fun k u => Function.update_of_ne (by simp) _ _
    have wr : ∀ k, Wr (Function.update F (.o j v) true) k ↔ Wr F k := fun k => by
      simp only [Wr, fw]
    refine ⟨fun k u h1 h2 => I.rd k u (by rwa [fw] at h1) (by rwa [fw] at h2),
      fun g hg => ?_, fun j' v' h => ?_⟩
    · rw [wr] at hg; rw [wr, wr]; exact I.gate g hg
    · by_cases e : j' = j ∧ v' = v
      · obtain ⟨rfl, rfl⟩ := e
        refine ⟨I.rd _ _ hrd.1 hrd.2, (wr _).2 ⟨_, hrd.1⟩, ?_⟩
        rw [Function.update_of_ne (by simp)]; exact hno
      · have h' : F (.o j' v') = true := by
          rwa [Function.update_of_ne (fun h => e (Rail.o.inj h))] at h
        obtain ⟨o1, o2, o3⟩ := I.out j' v' h'
        refine ⟨o1, (wr _).2 o2, ?_⟩
        rw [Function.update_of_ne]
        · exact o3
        · intro e'
          obtain ⟨rfl, hv⟩ := Rail.o.inj e'
          subst hv
          simp only [Bool.not_not] at hno
          rw [hno] at h'; exact absurd h' (by simp)
  | w k u =>
    simp only [gup]
    have hne : ∀ k' u', Rail.w k' u' ≠ Rail.w k u →
        Function.update F (.w k u) true (.w k' u') = F (.w k' u') :=
      fun _ _ h => Function.update_of_ne h _ _
    have fo : ∀ j v, Function.update F (.w k u) true (.o j v) = F (.o j v) :=
      fun j v => Function.update_of_ne (by simp) _ _
    have mono : ∀ k', Wr F k' → Wr (Function.update F (.w k u) true) k' := by
      rintro k' ⟨u', h⟩
      refine ⟨u', ?_⟩
      by_cases e : (Rail.w k' u' : Rail (n + G) m) = Rail.w k u
      · rw [e]; simp
      · rw [hne _ _ e]; exact h
    by_cases h1 : F (.w k (!u)) = false
    · simp only [h1, ↓reduceIte]
      have nw : ¬ Wr F k := by
        rintro ⟨u', h'⟩
        cases u' <;> cases u <;> simp_all
      have ne_k : ∀ k', Wr F k' → k' ≠ k := fun k' h e => nw (e ▸ h)
      refine ⟨fun k' u' a1 a2 => ?_, fun g hg => ?_, fun j v hj => ?_⟩
      · by_cases e : k' = k
        · subst e
          rw [Function.update_self]
          by_contra hu
          have : u' = !u := by cases u <;> cases u' <;> simp_all
          subst this
          rw [hne _ _ (by simp), h1] at a1
          exact absurd a1 (by simp)
        · rw [Function.update_of_ne e]
          rw [hne _ _ (by simp [e])] at a1 a2
          exact I.rd k' u' a1 a2
      · by_cases e : gw g = k
        · have hk : ¬ k.val < n := by rw [← e]; simp [gw]
          have hg' : gateOf hk = g := by apply Fin.ext; simp [gateOf, ← e, gw]
          simp only [Circuit.psi, hk, dite_false] at hψ
          rcases hψ with ⟨-, va, vb, ra, rb, hop⟩ | h2
          · rw [hg'] at ra rb hop
            have ea := I.rd _ _ ra.1 ra.2
            have eb := I.rd _ _ rb.1 rb.2
            have na : C.a g ≠ k := ne_k _ ⟨_, ra.1⟩
            have nb : C.b g ≠ k := ne_k _ ⟨_, rb.1⟩
            rw [e, Function.update_self, Function.update_of_ne na, Function.update_of_ne nb, ea, eb,
              hop]
            exact ⟨rfl, mono _ ⟨_, ra.1⟩, mono _ ⟨_, rb.1⟩⟩
          · rw [h1] at h2; exact absurd h2 (by simp)
        · have hg2 : Wr F (gw g) := by
            obtain ⟨u', h'⟩ := hg; exact ⟨u', by rwa [hne _ _ (by simp [e])] at h'⟩
          obtain ⟨g1, g2, g3⟩ := I.gate g hg2
          rw [Function.update_of_ne e, Function.update_of_ne (ne_k _ g2),
            Function.update_of_ne (ne_k _ g3)]
          exact ⟨g1, mono _ g2, mono _ g3⟩
      · rw [fo] at hj
        obtain ⟨o1, o2, o3⟩ := I.out j v hj
        rw [Function.update_of_ne (ne_k _ o2), fo]
        exact ⟨o1, mono _ o2, o3⟩
    · simp only [h1]
      have h1' : F (.w k (!u)) = true := by simpa using h1
      have back : ∀ k', Wr (Function.update F (.w k u) true) k' → Wr F k' := by
        rintro k' ⟨u', h'⟩
        by_cases e : k' = k
        · subst e; exact ⟨_, h1'⟩
        · exact ⟨u', by rwa [hne _ _ (by simp [e])] at h'⟩
      refine ⟨fun k' u' a1 a2 => ?_, fun g hg => ?_, fun j v hj => ?_⟩
      · by_cases e : k' = k
        · subst e
          exfalso
          by_cases hu : u' = u
          · subst hu; rw [hne _ _ (by simp), h1'] at a2; exact absurd a2 (by simp)
          · have : (!u') = u := by cases u <;> cases u' <;> simp_all
            rw [this, Function.update_self] at a2; exact absurd a2 (by simp)
        · rw [hne _ _ (by simp [e])] at a1 a2; exact I.rd k' u' a1 a2
      · obtain ⟨g1, g2, g3⟩ := I.gate g (back _ hg); exact ⟨g1, mono _ g2, mono _ g3⟩
      · rw [fo] at hj
        obtain ⟨o1, o2, o3⟩ := I.out j v hj
        exact ⟨o1, mono _ o2, by rw [fo]; exact o3⟩

theorem inv_run (h : List (Rail (n + G) m)) :
    ∀ p : (Rail (n + G) m → Bool) × (Fin (n + G) → Bool), Inv C p.1 p.2 →
      Inv C (C.grunFrom p h).1 (C.grunFrom p h).2 := by
  induction h with
  | nil => intro p I; exact I
  | cons r h ih => intro p I; exact ih _ (inv_step I r)

/-- The public flags for output `y`: every wire rail written, output rail `(j, y j)` written. -/
def pubF (y : Fin m → Bool) : Rail (n + G) m → Bool
  | .w _ _ => true
  | .o j v => decide (v = y j)

/-- **Soundness on flags.** If a run with ghost `V` ends at the public flags of `y`, the input
part of `V` is a preimage of `y`. -/
theorem sound_flags {F : Rail (n + G) m → Bool} {V : Fin (n + G) → Bool} (I : Inv C F V)
    {y : Fin m → Bool} (e : F = pubF y) : C.eval (inputs V) = y := by
  subst e
  have gates : ∀ g, V (gw g) = C.op g (V (C.a g)) (V (C.b g)) :=
    fun g => (I.gate g ⟨true, rfl⟩).1
  funext j
  have := (I.out j (y j) (by simp [pubF])).1
  rw [Circuit.eval, ← wire_of_consistent C V gates, this]

/-! ### The honest history -/

/-- `f 0, …, f (k-1)` (those below `N`). -/
def upto {N : ℕ} {β : Type*} (f : Fin N → β) : ℕ → List β
  | 0 => []
  | k + 1 => upto f k ++ (if h : k < N then [f ⟨k, h⟩] else [])

theorem upto_lt {N : ℕ} {β : Type*} (f : Fin N → β) {k : ℕ} (hk : k < N) :
    upto f (k + 1) = upto f k ++ [f ⟨k, hk⟩] := by simp [upto, hk]

theorem mem_upto {N : ℕ} {β : Type*} {f : Fin N → β} {b : β} :
    ∀ {k : ℕ}, b ∈ upto f k ↔ ∃ j : Fin N, j.val < k ∧ f j = b
  | 0 => by simp [upto]
  | k + 1 => by
    rw [upto, List.mem_append, mem_upto]
    constructor
    · rintro (⟨j, hj, rfl⟩ | h)
      · exact ⟨j, by omega, rfl⟩
      · split_ifs at h with hk
        · exact ⟨⟨k, hk⟩, by simp, (List.mem_singleton.1 h).symm⟩
        · simp at h
    · rintro ⟨j, hj, rfl⟩
      by_cases e : j.val < k
      · exact Or.inl ⟨j, e, rfl⟩
      · right
        have hjk : j.val = k := by omega
        have hk : k < N := hjk ▸ j.isLt
        have : j = ⟨k, hk⟩ := Fin.ext hjk
        simp [hk, this]

theorem nodup_upto {N : ℕ} {β : Type*} {f : Fin N → β} (hf : Function.Injective f) :
    ∀ k, (upto f k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [upto]
    split_ifs with hk
    · rw [List.nodup_append]
      refine ⟨nodup_upto hf k, List.nodup_singleton _, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      obtain ⟨j, hj, rfl⟩ := mem_upto.1 hx
      intro e
      have := congrArg Fin.val (hf e)
      simp at this; omega
    · simpa using nodup_upto hf k

theorem grunFrom_append (p : (Rail (n + G) m → Bool) × (Fin (n + G) → Bool))
    (l l' : List (Rail (n + G) m)) :
    C.grunFrom p (l ++ l') = C.grunFrom (C.grunFrom p l) l' := List.foldl_append

variable (C) in
/-- The honest history of input `x`: first rails of all wires in topological order, output
rails, then the second rails of all wires. -/
def honest (x : Fin n → Bool) : List (Rail (n + G) m) :=
  upto (fun k => Rail.w k (C.wire x k)) (n + G) ++
    (upto (fun j => Rail.o j (C.eval x j)) m ++ upto (fun j => Rail.o j (!C.eval x j)) m) ++
    upto (fun k => Rail.w k (!C.wire x k)) (n + G)

/-- Flags after the first rails of the wires below `k`. -/
def F1 (Wv : Fin (n + G) → Bool) (k : ℕ) : Rail (n + G) m → Bool
  | .w j u => decide (j.val < k ∧ u = Wv j)
  | .o _ _ => false

/-- Flags with second rails written below `kw` and output rails written below `ko`. -/
def St (Wv : Fin (n + G) → Bool) (Y : Fin m → Bool) (kw ko : ℕ) : Rail (n + G) m → Bool
  | .w j u => decide (u = Wv j ∨ j.val < kw)
  | .o j v => decide (j.val < ko ∧ v = Y j)

theorem phase1 (x : Fin n → Bool) :
    ∀ k, k ≤ n + G → C.grunFrom p0 (upto (fun k => Rail.w k (C.wire x k)) k) =
      (F1 (C.wire x) k, fun j => decide (j.val < k) && C.wire x j)
  | 0, _ => by
    simp only [upto, Circuit.grunFrom, List.foldl_nil, p0]
    refine Prod.ext (funext fun r => ?_) (funext fun j => ?_)
    · cases r <;> simp [F1]
    · simp
  | k + 1, hk => by
    have hk' : k < n + G := by omega
    rw [upto_lt _ hk', grunFrom_append, phase1 x k (by omega)]
    set kk : Fin (n + G) := ⟨k, hk'⟩ with hkk
    have en : C.phi (F1 (C.wire x) k) (.w kk (C.wire x kk)) := by
      refine ⟨by simp [F1, kk], ?_⟩
      simp only [Circuit.psi]
      split_ifs with hn
      · have hn' : ¬ k < n := hn
        left
        refine ⟨by simp [F1, kk], C.wire x (C.a (gateOf hn)), C.wire x (C.b (gateOf hn)),
          ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · have := C.ha (gateOf hn); simp [F1, gateOf, kk] at this ⊢; omega
        · simp [F1]
        · have := C.hb (gateOf hn); simp [F1, gateOf, kk] at this ⊢; omega
        · simp [F1]
        · conv_rhs => rw [Circuit.wire]
          simp only [kk] at hn ⊢
          simp only [hn, dite_false]
          rfl
    show C.gstep _ _ = _
    unfold Circuit.gstep
    simp only [en, ↓reduceIte, gup]
    have e0 : F1 (m := m) (C.wire x) k (.w kk (!C.wire x kk)) = false := by simp [F1, kk]
    simp only [e0, ↓reduceIte]
    refine Prod.ext (funext fun r => ?_) (funext fun j => ?_)
    · cases r with
      | w j u =>
        simp only [Function.update_apply, Rail.w.injEq, F1]
        by_cases e : j = kk
        · subst e; by_cases hu : u = C.wire x kk <;> simp [hu, kk]
        · have : j.val ≠ k := fun h => e (Fin.ext h)
          simp only [e, false_and, ↓reduceIte]
          by_cases hj : j.val < k
          · simp [hj, show j.val < k + 1 by omega]
          · simp [hj, show ¬ j.val < k + 1 by omega]
      | o j v => simp [F1]
    · simp only [Function.update_apply]
      by_cases e : j = kk
      · subst e; simp [kk]
      · have : j.val ≠ k := fun h => e (Fin.ext h)
        simp only [e, ↓reduceIte]
        by_cases hj : j.val < k
        · simp [hj, show j.val < k + 1 by omega]
        · simp [hj, show ¬ j.val < k + 1 by omega]

theorem phase2a (x : Fin n → Bool) :
    ∀ k, k ≤ m → C.grunFrom (St (C.wire x) (C.eval x) 0 0, C.wire x)
      (upto (fun j => Rail.o j (C.eval x j)) k) = (St (C.wire x) (C.eval x) 0 k, C.wire x)
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < m := by omega
    rw [upto_lt _ hk', grunFrom_append, phase2a x k (by omega)]
    set kk : Fin m := ⟨k, hk'⟩
    have en : C.phi (St (C.wire x) (C.eval x) 0 k) (.o kk (C.eval x kk)) := by
      refine ⟨by simp [St, kk], by simp [St, kk], ?_, ?_⟩
      · simp [St, Circuit.eval]
      · simp [St, Circuit.eval]
    show C.gstep _ _ = _
    unfold Circuit.gstep
    simp only [en, ↓reduceIte, gup]
    refine Prod.ext (funext fun r => ?_) rfl
    cases r with
    | w j u => simp [St]
    | o j v =>
      simp only [Function.update_apply, Rail.o.injEq, St]
      by_cases e : j = kk
      · subst e; by_cases hv : v = C.eval x kk <;> simp [hv, kk]
      · have : j.val ≠ k := fun h => e (Fin.ext h)
        simp only [e, false_and, ↓reduceIte]
        by_cases hj : j.val < k
        · simp [hj, show j.val < k + 1 by omega]
        · simp [hj, show ¬ j.val < k + 1 by omega]

theorem phase2b (x : Fin n → Bool) :
    ∀ k, C.grunFrom (St (C.wire x) (C.eval x) 0 m, C.wire x)
      (upto (fun j => Rail.o j (!C.eval x j)) k) = (St (C.wire x) (C.eval x) 0 m, C.wire x)
  | 0 => rfl
  | k + 1 => by
    by_cases hk : k < m
    · rw [upto_lt _ hk, grunFrom_append, phase2b x k]
      have en : ¬ C.phi (St (C.wire x) (C.eval x) 0 m) (.o ⟨k, hk⟩ (!C.eval x ⟨k, hk⟩)) := by
        rintro ⟨-, h, -⟩
        simp [St, hk] at h
      show C.gstep _ _ = _
      unfold Circuit.gstep
      simp only [en, ↓reduceIte]
    · simp only [upto, hk, dite_false, List.append_nil]; exact phase2b x k

theorem phase3 (x : Fin n → Bool) :
    ∀ k, k ≤ n + G → C.grunFrom (St (C.wire x) (C.eval x) 0 m, C.wire x)
      (upto (fun k => Rail.w k (!C.wire x k)) k) = (St (C.wire x) (C.eval x) k m, C.wire x)
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < n + G := by omega
    rw [upto_lt _ hk', grunFrom_append, phase3 x k (by omega)]
    set kk : Fin (n + G) := ⟨k, hk'⟩
    have en : C.phi (St (C.wire x) (C.eval x) k m) (.w kk (!C.wire x kk)) := by
      refine ⟨by simp [St, kk], ?_⟩
      simp only [Circuit.psi]
      split_ifs with hn
      · right; simp [St]
    show C.gstep _ _ = _
    unfold Circuit.gstep
    have e0 : St (C.wire x) (C.eval x) k m (.w kk (!!C.wire x kk)) = true := by simp [St]
    simp only [en, ↓reduceIte, gup, e0, Bool.true_eq_false]
    refine Prod.ext (funext fun r => ?_) rfl
    cases r with
    | w j u =>
      simp only [Function.update_apply, Rail.w.injEq, St]
      by_cases e : j = kk
      · subst e
        by_cases hu : u = C.wire x kk
        · simp [hu, kk]
        · have : u = !C.wire x kk := by cases u <;> cases h : C.wire x kk <;> simp_all
          simp [this, kk]
      · have : j.val ≠ k := fun h => e (Fin.ext h)
        simp only [e, false_and, ↓reduceIte]
        by_cases hj : j.val < k
        · simp [hj, show j.val < k + 1 by omega]
        · simp [hj, show ¬ j.val < k + 1 by omega]
    | o j v => simp [St]

theorem honest_run (x : Fin n → Bool) :
    C.grunFrom p0 (honest C x) = (pubF (C.eval x), C.wire x) := by
  unfold honest
  rw [grunFrom_append, grunFrom_append, phase1 x _ le_rfl]
  have e1 : ((F1 (m := m) (C.wire x) (n + G), fun j => decide (j.val < n + G) && C.wire x j) :
      (Rail (n + G) m → Bool) × (Fin (n + G) → Bool)) = (St (C.wire x) (C.eval x) 0 0, C.wire x) := by
    refine Prod.ext (funext fun r => ?_) (funext fun j => ?_)
    · cases r with
      | w j u => simp [F1, St, j.isLt]
      | o j v => simp [F1, St]
    · simp [j.isLt]
  rw [e1, grunFrom_append, phase2a x _ le_rfl, phase2b, phase3 x _ le_rfl]
  refine Prod.ext (funext fun r => ?_) rfl
  cases r with
  | w j u => simp [St, pubF, j.isLt]
  | o j v => simp [St, pubF, j.isLt]

theorem honest_adm (x : Fin n → Bool) :
    Admissible (univ : Finset (Rail (n + G) m)).val (honest C x) := by
  have i1 : ∀ f : Fin (n + G) → Bool, Function.Injective fun k => Rail.w (m := m) k (f k) :=
    fun f k k' e => (Rail.w.inj e).1
  have i2 : ∀ f : Fin m → Bool, Function.Injective fun j => Rail.o (N := n + G) j (f j) :=
    fun f j j' e => (Rail.o.inj e).1
  have nd : (honest C x).Nodup := by
    unfold honest
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨nodup_upto (i1 _) _,
      List.nodup_append.2 ⟨nodup_upto (i2 _) _, nodup_upto (i2 _) _, ?_⟩, ?_⟩,
      nodup_upto (i1 _) _, ?_⟩
    · intro r hr r' hr'
      obtain ⟨j, -, rfl⟩ := mem_upto.1 hr
      obtain ⟨j', -, rfl⟩ := mem_upto.1 hr'
      intro e; obtain ⟨rfl, h⟩ := Rail.o.inj e
      cases hh : C.eval x j <;> rw [hh] at h <;> exact absurd h (by decide)
    · intro r hr r' hr'
      obtain ⟨j, -, rfl⟩ := mem_upto.1 hr
      rcases List.mem_append.1 hr' with hr' | hr' <;>
        obtain ⟨j', -, rfl⟩ := mem_upto.1 hr' <;> simp
    · intro r hr r' hr'
      obtain ⟨j', -, rfl⟩ := mem_upto.1 hr'
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨j, -, rfl⟩ := mem_upto.1 hr
        intro e; obtain ⟨rfl, h⟩ := Rail.w.inj e
        cases hh : C.wire x j <;> rw [hh] at h <;> exact absurd h (by decide)
      · rcases List.mem_append.1 hr with hr | hr <;>
          obtain ⟨j, -, rfl⟩ := mem_upto.1 hr <;> simp
  unfold Admissible
  rw [Multiset.Nodup.ext (Multiset.coe_nodup.2 nd) univ.nodup]
  intro r
  simp only [Multiset.mem_coe, Finset.mem_val, Finset.mem_univ, iff_true]
  unfold honest
  simp only [List.mem_append]
  cases r with
  | w k u =>
    by_cases hu : u = C.wire x k
    · exact Or.inl (Or.inl (mem_upto.2 ⟨k, k.isLt, by rw [hu]⟩))
    · exact Or.inr (mem_upto.2 ⟨k, k.isLt, by cases u <;> simp_all⟩)
  | o j v =>
    by_cases hv : v = C.eval x j
    · exact Or.inl (Or.inr (Or.inl (mem_upto.2 ⟨j, j.isLt, by rw [hv]⟩)))
    · exact Or.inl (Or.inr (Or.inr (mem_upto.2 ⟨j, j.isLt, by cases v <;> simp_all⟩)))

theorem inputs_wire (x : Fin n → Bool) : inputs (C.wire x) = x := by
  funext i
  simp only [inputs]
  rw [Circuit.wire]
  simp

variable (C) in
/-- **The compiler.** For a moving lesson `a` at `s`, every circuit embeds into the `6`-local
wiring `C.wiring s a` of copies of `T` prepared at `s`, with the curriculum "every rail once". -/
noncomputable def circuitEmbedding {s : σ} {a : α} (ht : T.step s a ≠ s) :
    Embedding ((C.wiring s a).sys T s) (Admissible (univ : Finset (Rail (n + G) m)).val) C where
  pub y := lift s a T (pubF y)
  dec g j := flags s g (.o j true)
  enc x := honest C x
  ex h := inputs (C.grunFrom p0 h).2
  dec_pub y := by
    funext j
    show flags s (lift s a T (pubF y)) (.o j true) = y j
    rw [flags_lift ht]
    cases h : y j <;> simp [pubF, h]
  keygen x := ⟨honest_adm x, by rw [run_lift0 ht, honest_run]⟩
  enc_ex x := by simp only [honest_run, inputs_wire]
  sound h y _ e := by
    rw [run_lift0 ht] at e
    exact sound_flags (inv_run h p0 inv_p0) (lift_inj ht e)

end Compiler

/-! ## Universality and its converse -/

/-- **Universality.** A reachable state moved by some lesson makes `T` circuit-complete: every
circuit embeds into a `6`-local wiring of copies of `T` (`circuitEmbedding`). -/
theorem owfComplete_of_moves (h : ∃ s, T.Reach Set.univ s ∧ ∃ a, T.step s a ≠ s) :
    OWFComplete T := by
  obtain ⟨s, hs, a, ht⟩ := h
  intro n G m C
  exact ⟨s, hs, Rail (n + G) m, Rail (n + G) m, inferInstance, inferInstance, C.wiring s a,
    C.wiring_local s a, ⟨circuitEmbedding C ht⟩⟩

/-- **Universality from a race.** -/
theorem owfComplete_of_race (R : Race T) : OWFComplete T :=
  owfComplete_of_moves ⟨R.s, R.reach, R.a, R.moves⟩

/-- `T` is frozen: every lesson fixes every reachable state. -/
def Frozen (T : System σ α) : Prop := ∀ s, T.Reach Set.univ s → ∀ a, T.step s a = s

/-- Every composite of a frozen system, prepared at a reachable state, stays at its initial
state. -/
theorem frozen_run {ι Λ : Type*} [DecidableEq ι] (W : Wiring σ α ι Λ) {s₀ : σ}
    (hs : T.Reach Set.univ s₀) (fz : Frozen T) (h : List Λ) :
    (W.sys T s₀).run h = (W.sys T s₀).init := by
  have st : ∀ l, (W.sys T s₀).step (fun _ => s₀) l = fun _ => s₀ := by
    intro l
    unfold Wiring.sys
    simp only
    split_ifs
    · funext i
      by_cases hi : i = W.tgt l
      · subst hi; simp [fz s₀ hs]
      · simp [Function.update_of_ne hi]
    · rfl
  have : ∀ h : List Λ, (W.sys T s₀).runFrom (fun _ => s₀) h = fun _ => s₀ := by
    intro h
    induction h with
    | nil => rfl
    | cons l h ih => rw [runFrom_cons, st, ih]
  exact this h

/-- An embedding into a frozen composite forces the circuit to be constant. -/
theorem Embedding.const_of_frozen {ι Λ : Type*} [DecidableEq ι] {W : Wiring σ α ι Λ} {s₀ : σ}
    (hs : T.Reach Set.univ s₀) (fz : Frozen T) {adm : List Λ → Prop} {n G m : ℕ}
    {C : Circuit n G m} (E : Embedding (W.sys T s₀) adm C) (x x' : Fin n → Bool) :
    C.eval x = C.eval x' := by
  rw [← E.dec_pub (C.eval x), ← E.dec_pub (C.eval x'), ← (E.keygen x).2, ← (E.keygen x').2,
    frozen_run W hs fz, frozen_run W hs fz]

/-- The one-wire identity circuit. -/
def idCircuit : Circuit 1 0 1 where
  op g := g.elim0
  a g := g.elim0
  b g := g.elim0
  ha g := g.elim0
  hb g := g.elim0
  out _ := 0

theorem idCircuit_eval (x : Fin 1 → Bool) : idCircuit.eval x 0 = x 0 := by
  simp only [Circuit.eval, idCircuit]
  rw [Circuit.wire]
  simp

/-- **Necessity.** A frozen system is not circuit-complete: no composite embeds the identity
circuit. -/
theorem not_owfComplete_of_frozen (fz : Frozen T) : ¬ OWFComplete T := by
  intro H
  obtain ⟨s₀, hs, ι, Λ, _, _, W, -, ⟨E⟩⟩ := H 1 0 1 idCircuit
  have := congrFun (E.const_of_frozen hs fz (fun _ => true) (fun _ => false)) 0
  rw [idCircuit_eval, idCircuit_eval] at this
  exact Bool.noConfusion this

/-- **Characterisation.** `T` is circuit-complete iff some lesson moves some reachable state. -/
theorem owfComplete_iff_moves :
    OWFComplete T ↔ ∃ s, T.Reach Set.univ s ∧ ∃ a, T.step s a ≠ s := by
  refine ⟨fun H => ?_, owfComplete_of_moves⟩
  by_contra h
  push Not at h
  exact not_owfComplete_of_frozen h H

/-- A moving lesson does not give a race: a system with one lesson has no race (a race needs
two lessons with different outcomes), yet it can move its state. -/
def counter : System ℕ Unit := ⟨fun k _ => k + 1, 0⟩

theorem counter_no_race_but_owfComplete : IsEmpty (Race counter) ∧ OWFComplete counter := by
  refine ⟨⟨fun R => ?_⟩, owfComplete_of_moves ⟨0, .init, (), by simp [counter]⟩⟩
  have h1 := R.keepA [] (by simp)
  have h2 := R.keepB [] (by simp)
  have : R.a = R.b := Subsingleton.elim _ _
  rw [this] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

/-! ## The guarded network is an instance -/

section NetInstance

open OrderNecessity

/-- One guarded cell (threshold `1`, cap `1`, three lines): lessons `{0, 2}` and `{1, 2}` race at
the zero state; the first one presented is written and blocks the other forever. -/
def netRace : Race (NetBridge.sys (oneCell (Fin 3))) where
  s := fun _ => 0
  a := {0, 2}
  b := {1, 2}
  obs g := decide (g 0 = 1)
  reach := .init
  keepA := by
    intro l hl
    have z : (fun _ => 0 : State (Fin 3)) = ind ∅ := by funext p; simp [ind]
    have e0 : (NetBridge.sys (oneCell (Fin 3))).step (ind ∅) {0, 2} = ind {0, 2} := by
      show (oneCell (Fin 3)).step _ _ = _
      rw [oneCell_step]; simp
    have keep : ∀ l : List (Lesson (Fin 3)), (∀ x ∈ l, x = {0, 2} ∨ x = {1, 2}) →
        (NetBridge.sys (oneCell (Fin 3))).runFrom (ind {0, 2}) l = ind {0, 2} := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [runFrom_cons]
        have : (NetBridge.sys (oneCell (Fin 3))).step (ind {0, 2}) x = ind {0, 2} := by
          show (oneCell (Fin 3)).step _ _ = _
          rw [oneCell_step]
          rcases hl x (by simp) with rfl | rfl
          · congr 1
          · congr 1
        rw [this]
        exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [z, e0, keep l hl]
    simp [ind]
  keepB := by
    intro l hl
    have z : (fun _ => 0 : State (Fin 3)) = ind ∅ := by funext p; simp [ind]
    have e0 : (NetBridge.sys (oneCell (Fin 3))).step (ind ∅) {1, 2} = ind {1, 2} := by
      show (oneCell (Fin 3)).step _ _ = _
      rw [oneCell_step]; simp
    have keep : ∀ l : List (Lesson (Fin 3)), (∀ x ∈ l, x = {0, 2} ∨ x = {1, 2}) →
        (NetBridge.sys (oneCell (Fin 3))).runFrom (ind {1, 2}) l = ind {1, 2} := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [runFrom_cons]
        have : (NetBridge.sys (oneCell (Fin 3))).step (ind {1, 2}) x = ind {1, 2} := by
          show (oneCell (Fin 3)).step _ _ = _
          rw [oneCell_step]
          rcases hl x (by simp) with rfl | rfl
          · congr 1
          · congr 1
        rw [this]
        exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [z, e0, keep l hl]
    simp [ind]

/-- The guarded network is circuit-complete (through `netRace`). -/
theorem net_owfComplete : OWFComplete (NetBridge.sys (oneCell (Fin 3))) :=
  owfComplete_of_race netRace

end NetInstance

/-! ## The native per-circuit networks of `HardHalf` are embeddings -/

section Native

open OrderNecessity

variable {n G m : ℕ}

/-- The per-output-predicate gadget of `OrderGoldreichL` as a system on named lessons. -/
def goldSys {N M : ℕ} (P : Fin M → (Fin 5 → Bool) → Bool) (S : Fin M → Fin 5 → Fin N) :
    System (State (GoldLocal.Port N M)) (GoldLocal.Lsn N) :=
  ⟨fun g l => (GoldLocal.net P S).step g l.lesson, fun _ => 0⟩

theorem goldSys_run {N M : ℕ} (P : Fin M → (Fin 5 → Bool) → Bool) (S : Fin M → Fin 5 → Fin N)
    (h : List (GoldLocal.Lsn N)) : (goldSys P S).run h = GoldLocal.final P S h := rfl

/-- Gate checks against an arbitrary output word (the version of `Circuit.chk_inverts` for `y`
not assumed to be in the range). -/
theorem chk_inverts' (C : Circuit n G m) (h2 : 2 ≤ n + G) {y : Fin m → Bool}
    {W : Fin (n + G) → Bool} (hW : GoldLocal.f C.chkP (C.chkS h2) W = pattern y) :
    C.eval (inputs W) = y := by
  have gates : ∀ g, W (gw g) = C.op g (W (C.a g)) (W (C.b g)) := by
    intro g
    have := congrFun hW ⟨g.val, by omega⟩
    simp only [GoldLocal.f, Circuit.chkP, Circuit.chkS, pattern, g.isLt, dite_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, beq_iff_eq] at this
    exact this
  funext o
  have := congrFun hW ⟨G + o.val, by omega⟩
  have hn : ¬ (G + o.val < G) := by omega
  simp only [GoldLocal.f, Circuit.chkP, Circuit.chkS, pattern, hn, dite_false,
    Matrix.cons_val_zero] at this
  have ho : (⟨G + o.val - G, by omega⟩ : Fin m) = o := Fin.ext (by simp)
  rw [ho] at this
  rw [Circuit.eval, ← wire_of_consistent C W gates, this]

/-- **The native compiler is an embedding.** For every circuit with at least two wires, the
guarded network `GoldLocal.net C.chkP (C.chkS h2)` of `HardHalf`, with the interface
admissibility "`E` only after two presentations of every pair, and `E` presented", is an
embedding: public state `HardHalf.pub y`, encoder `honest ∘ C.wire`, extractor
`inputs ∘ xOf`. -/
def goldEmbedding (C : Circuit n G m) (h2 : 2 ≤ n + G) :
    Embedding (goldSys C.chkP (C.chkS h2))
      (fun h => GoldLocal.Admissible h ∧ GoldLocal.Lsn.E ∈ h) C where
  pub y := HardHalf.pub y
  dec g o := decide (g (.oZ ⟨G + o.val, by omega⟩ true) = 1)
  enc x := GoldLocal.honest (C.wire x)
  ex h := inputs (GoldLocal.xOf h)
  dec_pub y := by
    funext o
    cases hy : y o <;> simp [HardHalf.pub, GoldLocal.post, pattern, hy]
  keygen x := by
    obtain ⟨adm, hE, hf⟩ := C.circuit_keygen h2 x
    exact ⟨⟨adm, hE⟩, hf⟩
  enc_ex x := by
    rw [(GoldLocal.realisable (P := C.chkP) (C.chkS_distinct h2) (C.wire x)).2.2.1]
    exact inputs_wire x
  sound h y hadm e :=
    chk_inverts' C h2 (GoldLocal.post_inj ((GoldLocal.soundness (C.chkS_distinct h2) h hadm.1
      hadm.2).symm.trans e))

end Native

/-! ## The dichotomy for every system -/

namespace Embedding

variable {adm : List α → Prop} {n G m : ℕ} {C : Circuit n G m}

open Classical in
/-- Both transfer inequalities of an embedding. -/
def Transfers (E : Embedding T adm C) : Prop :=
  (∀ A : σ → List α,
    (univ.filter fun x : Fin n → Bool => E.Key (C.eval x) (A (E.pub (C.eval x)))).card ≤
      (univ.filter fun x : Fin n → Bool =>
        C.eval (E.ex (A (E.pub (C.eval x)))) = C.eval x).card) ∧
  (∀ I : (Fin m → Bool) → Fin n → Bool,
    (univ.filter fun x : Fin n → Bool => C.eval (I (C.eval x)) = C.eval x).card ≤
      (univ.filter fun x : Fin n → Bool =>
        E.Key (C.eval x) (E.enc (I (E.dec (E.pub (C.eval x)))))).card)

theorem transfers (E : Embedding T adm C) : E.Transfers := ⟨E.transfer, E.converse_transfer⟩

end Embedding

/-- **The dichotomy, for every deterministic system `T` and curriculum `K`.**

(A) If the lessons of `K` commute at every state reachable with them, the final is predictable
and every admissible order is a path to the final of every admissible order: there is no
secret past.

(B) If `T` has a race, then (with composition) `T` is circuit-complete: for every circuit `C` there
is a `6`-local wiring of copies of `T`, prepared at a reachable state, and an embedding of `C`
into it with the curriculum "every composite lesson once"; keys for `pub y` correspond exactly to
preimages of `y`, both transfer inequalities hold, and when `C` is not constant the composite
has a non-commuting pair at a reachable state.

(C) If no lesson moves a reachable state, `T` is not circuit-complete. -/
theorem dichotomy_all_systems (T : System σ α) (K : Multiset α) :
    (T.CommuteOn {x | x ∈ K} →
      T.Predictable K ∧ ∀ h h', Admissible K h → Admissible K h' → h' ∈ T.Paths K (T.run h)) ∧
    (Race T → OWFComplete T ∧
      ∀ (n G m : ℕ) (C : Circuit n G m), ∃ s₀, T.Reach Set.univ s₀ ∧
        ∃ W : Wiring σ α (Rail (n + G) m) (Rail (n + G) m), W.Local 6 ∧
          ∃ E : Embedding (W.sys T s₀) (Admissible (univ : Finset (Rail (n + G) m)).val) C,
            E.Transfers ∧ (∀ y x, (∃ h, E.Key y h ∧ E.ex h = x) ↔ C.eval x = y) ∧
            ∀ x x', C.eval x ≠ C.eval x' →
              ¬ (W.sys T s₀).CommuteOn {l | l ∈ (univ : Finset (Rail (n + G) m)).val}) ∧
    (Frozen T → ¬ OWFComplete T) := by
  refine ⟨fun hc => ?_, fun R => ?_, not_owfComplete_of_frozen⟩
  · have hp := predictable_of_commuteOn hc
    exact ⟨hp, fun h h' ah ah' => ⟨ah', hp h' h ah' ah⟩⟩
  · refine ⟨owfComplete_of_race R, fun n G m C => ?_⟩
    let E := circuitEmbedding C R.moves
    exact ⟨R.s, R.reach, C.wiring R.s R.a, C.wiring_local R.s R.a, E, E.transfers,
      E.paths_iff_preimage, fun x x' ne => E.not_commuteOn ne⟩

/-- The dichotomy instantiated to the guarded network: (B) applies through `netRace`. -/
theorem dichotomy_net (K : Multiset (OrderNecessity.Lesson (Fin 3))) :
    ((NetBridge.sys (oneCell (Fin 3))).CommuteOn {x | x ∈ K} →
      (NetBridge.sys (oneCell (Fin 3))).Predictable K) ∧
    OWFComplete (NetBridge.sys (oneCell (Fin 3))) :=
  ⟨fun hc => ((dichotomy_all_systems _ K).1 hc).1,
    ((dichotomy_all_systems _ K).2.1 netRace).1⟩


/-! ## Scaffold: what is not proved here (comments only; nothing below is claimed)

* **S1 (resource bounds).** The wiring `C.wiring s a` has `2 (n + G) + 2 m` copies and every
  enabling condition reads at most `6` copies (proved: `Oracle.compiler_size`); the encoder
  writes each rail once and the extractor replays the flag run once. That these maps run in
  time polynomial in the size of `C` is argued on paper, not stated or proved in Lean; the
  equivalence of average-case recovery with one-way functions in the cryptographic sense rests
  on it.
* **S2 (preparation phase).** Copies are prepared at a reachable state `s₀` (`Wiring.sys` starts
  every copy at `s₀`). Reaching `s₀` from `T.init` by a guarded setup phase inside the composite
  is not formalised; when `s₀ = T.init` (as in `netRace`) nothing is needed.
* **S3 (single native network).** The composite of copies of the one-cell network is a guarded
  product, not itself proved to be one `OrderNecessity.Net`. The native statement is
  `goldEmbedding` (one network per circuit, from `HardHalf`).
* **S4 (hardness).** Circuit-completeness is a reduction (both transfer inequalities). Whether any
  circuit family is hard to invert is an assumption, not a theorem. -/

end Universal

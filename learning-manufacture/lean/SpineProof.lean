import HardHalf
import ArrowInvariant
import NegPoly
import GadgetCurriculum
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! # Proofs behind `Spine.lean`: from the learner to a complexity statement (phase 1)

`Spine.lean` states the spine with textbook definitions: a machine-checked chain from the natural
learner (one guarded cell of kernel-R's network) to `NP ⊄ P/poly` and `P ≠ NP`, with exactly one
open hypothesis, `MissingLowerBound`. This file proves it. Its definitions have the same bodies as
those of `Spine.lean`, so each theorem there is `by exact` a theorem here. The definitions are
non-recursive (`List.foldl`, `List.ofFn`) or refer to repository types (`MonoCircuit.NSeq`,
`GadgetCurriculum.curriculum`, Mathlib's `Turing.TM2ComputableInPolyTime`), so that the two copies
are definitionally equal. Every decision of a non-decidable proposition uses the instance
`Classical.propDecidable`, written explicitly, in both files.

Model (`Plurality.lean`, `ArrowPair.lean`, namespace `M2`): ports form a finite type `α`, a lesson
is a `Finset α`, a curriculum `c` is a list of lessons. A lived step writes a lesson iff it is
disjoint from the current state (`learnStep`). `M2.arrowA c` is the set of packing unions and
`M2.arrowB c` the set of their complements.

Main results (link and item numbers of the spine design: links L0–L8, items M1–M4)
1. The learner (M1). `cell_eq_learn` (L0): living a curriculum on one guarded cell of
   `OrderNecessity.Net` (threshold 1, cap 1; `HardHalf.oneCell_foldl`) produces the state of the
   non-recursive learner `learn`, which is `M2.final` (`learn_eq_final`). `livedPast_eq`,
   `livedFuture_eq` (L1a, L1b): the lived pasts are `M2.arrowA c`, the lived futures are
   `M2.arrowB c`. `native_disjoint_iff` (L1c): the native pair is disjoint iff there is no exact
   cover. `invariant_separates`, `livedPast_invariant_iff` (L2a, L2b): every invariant separates,
   and the lived pasts are an invariant iff there is no exact cover.
2. Circuits (M2). `CircuitSizeLE f s`: `f` is an entry of a straight-line program
   (`MonoCircuit.NSeq`, NegPoly.lean) with at most `s` entries. `CircuitSizeLE.subst` (renaming
   variables and fixing constants keeps the size, `MonoCircuit.NSeq.subst`), `CircuitSizeLE.not`
   (one more entry for a negation). `exists_circuitSizeLE`: every Boolean function of finitely many
   bits has a circuit (Shannon expansion), so a size bound is a genuine restriction.
3. The three lower-bound strengths (M2). `SepLowerBound`, `InvLowerBound`, `MemLowerBound` on a
   family of curricula `C i` over the ports `Fin (N i)`; `sep_to_inv` (L2a), `inv_to_mem` (L2b).
   `hardwire` (L5): fixing the incidence bits of the native slice to those of one curriculum
   (`wireSubst`, a substitution of constants) turns a slice circuit into a circuit of the same size
   for the lived pasts of that curriculum. `spine_mem`, `spine_inv`, `spine_sep`: each strength
   refutes `NativeInPpoly`.
4. The `A₅` instance curricula (M3). `instanceCurriculum W b`: the instance curriculum `C_b` of
   `GadgetCurriculum.lean`, relabelled onto the ports `Fin |Port|` by `Fintype.equivFin`.
   `exactCover_map_iff`: exact covers are transported along any relabelling of ports.
   `instanceCurriculum_hasExactCover_iff`: `C_b` has an exact cover iff `b` is satisfiable
   (`GadgetCurriculum.satisfiable_iff_exists_exactCover`). `MissingLowerBound`, and `spine`.
5. Strings (M4). `encodeEC` writes the slice `(m, k)` as `1^m 0 1^k 0`, then the `k m` incidence
   bits, then the `m` state bits; `encodeEC_mem_iff`: the unary header makes the encoding
   self-delimiting, so membership in `ExactCoverLang` is the native function.
   `nativeInPpoly_of_inPpoly` (L6): a substitution of header constants (`encSubst`) turns circuits
   for the string language into circuits for the native slices, with exponent `2e`.
   `spine_ec`: `MissingLowerBound → ¬ InPpoly ExactCoverLang`.
6. Classes (L7, L8). `InP`, `InNP` on Mathlib's multi-stack Turing machines
   (`Turing.TM2ComputableInPolyTime`); `np_not_in_ppoly`, `p_ne_np` are pure logic from `spine_ec`
   and the explicit hypotheses `ECinNP`, `PsubPpoly`.

Non-vacuity: `separatesNative_livedPast`, `exists_separator_circuit` (with no exact cover a
separator exists and has a circuit of finite size) and `exists_instance_noCover` (some `A₅` instance
curriculum has no exact cover). Orientation: `separatesNative_not`.

Status. This is a reduction pipeline, not a lower bound: all the difficulty is in
`MissingLowerBound`. It is the one open hypothesis; it implies `NP ⊄ P/poly` (with `ECinNP`), so
it faces the known barriers. Two classical facts enter as explicit hypotheses (definitions of
propositions, never postulated): `ECinNP` (Exact Cover is in NP; immediate on paper, the witness
is the selection vector of the lessons) and `PsubPpoly` (`P ⊆ P/poly`; Savage 1972,
Pippenger–Fischer 1979). Not formalised: those two facts on Mathlib's Turing machines, and the
Cook–Levin step that makes the hypothesis canonical. Not in this file (later phases): the rungs
(decision trees, degree invariants, AC⁰ and AC⁰[p] through literal projections; S1 and S2 are
proved in `GadgetCurriculum.lean` and `RankBounds.lean` but not wired in) and the universality
branch (`UniversalPair.lean` with a size bound). Everything else in the chain is proved.
-/

namespace SpineProof

open Finset
open scoped List

/-! ## Part A. The learner and its native pair (links L0–L2, item M1) -/

section Learner

variable {α : Type} [DecidableEq α]

/-- One lived step of the natural learner: lesson `L` is written iff it is disjoint from the
current state `U`. -/
def learnStep (U L : Finset α) : Finset α := if Disjoint L U then U ∪ L else U

/-- The state reached by living the lessons of `c`, in this order, from the state `U`. -/
def learn (U : Finset α) (c : List (Finset α)) : Finset α := c.foldl learnStep U

/-- Lived pasts: the states produced from the blank state by living a sub-multiset of `c`, in
some order. -/
def LivedPast (c : List (Finset α)) : Set (Finset α) :=
  {w | ∃ c' : List (Finset α), c' <+~ c ∧ learn ∅ c' = w}

/-- The non-recursive learner is the greedy learner `M2.final` of `Plurality.lean`. -/
theorem learn_eq_final (U : Finset α) (c : List (Finset α)) : learn U c = M2.final U c := by
  induction c generalizing U with
  | nil => rfl
  | cons L c ih =>
    show learn (learnStep U L) c = M2.final U (L :: c)
    rw [ih]
    by_cases h : Disjoint L U <;> simp [learnStep, M2.final, h]

/-- **L1a.** Lived pasts are exactly the packing unions `M2.arrowA c`: the lessons a lived past
keeps form a packing whose union is the state (`M2.final_eq`, `M2.kept_packing`), and a packing
lived alone is kept entirely (`M2.kept_of_packing`). -/
theorem livedPast_eq (c : List (Finset α)) : LivedPast c = M2.arrowA c := by
  ext w
  constructor
  · rintro ⟨c', hc', rfl⟩
    refine ⟨M2.kept ∅ c', (M2.kept_sublist ∅ c').subperm.trans hc', (M2.kept_packing ∅ c').1, ?_⟩
    rw [learn_eq_final, M2.final_eq, Finset.empty_union]
  · rintro ⟨P, hP, hd, rfl⟩
    refine ⟨P, hP, ?_⟩
    rw [learn_eq_final, (M2.kept_of_packing ∅ P hd fun L _ => Finset.disjoint_empty_right L).2,
      Finset.empty_union]

end Learner

section Native

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Lived futures: the states from which living a sub-multiset of `c` reaches the full state. -/
def LivedFuture (c : List (Finset α)) : Set (Finset α) :=
  {w | ∃ c' : List (Finset α), c' <+~ c ∧ learn w c' = univ}

/-- The curriculum has an exact cover of all ports: the full state is a lived past. -/
def HasExactCover (c : List (Finset α)) : Prop := (univ : Finset α) ∈ LivedPast c

/-- An invariant of the learner: contains the blank state, excludes the full state, closed under
lived steps. (The body of `ArrowInvariant.Invariant`.) -/
def IsInvariant (c : List (Finset α)) (I : Set (Finset α)) : Prop :=
  (∅ : Finset α) ∈ I ∧ (univ : Finset α) ∉ I ∧
    ∀ w L, w ∈ I → L ∈ c → Disjoint L w → w ∪ L ∈ I

/-- The state written in the port bits `x`. -/
def stateOf (x : α → Bool) : Finset α := univ.filter fun p => x p = true

/-- A separator of the native pair: `true` on every lived past, `false` on every lived future
(the orientation of `M2.Separates`). -/
def SeparatesNative (c : List (Finset α)) (f : (α → Bool) → Bool) : Prop :=
  (∀ x, stateOf x ∈ LivedPast c → f x = true) ∧ ∀ x, stateOf x ∈ LivedFuture c → f x = false

/-- The indicator of a set of states, read on the port bits (classical decision). -/
noncomputable def indicator (I : Set (Finset α)) : (α → Bool) → Bool :=
  fun x => @decide (stateOf x ∈ I) (Classical.propDecidable _)

omit [DecidableEq α] in
theorem indicator_eq_true {I : Set (Finset α)} {x : α → Bool} :
    indicator I x = true ↔ stateOf x ∈ I :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

omit [DecidableEq α] in
theorem indicator_eq_false {I : Set (Finset α)} {x : α → Bool} :
    indicator I x = false ↔ stateOf x ∉ I :=
  @decide_eq_false_iff_not _ (Classical.propDecidable _)

/-- **L0.** Living a curriculum on one guarded cell of `OrderNecessity.Net` (threshold 1, cap 1)
produces the state of the learner (`HardHalf.oneCell_foldl`). -/
theorem cell_eq_learn (U : Finset α) (c : List (Finset α)) :
    c.foldl (fun g L => (HardHalf.oneCell α).step g L) (HardHalf.ind U) =
      HardHalf.ind (learn U c) := by
  rw [HardHalf.oneCell_foldl, learn_eq_final]

/-- **L1b.** Lived futures are exactly the complements of packing unions `M2.arrowB c`: the
lessons kept from `w` avoid `w`, so their union is `univ \ w`. -/
theorem livedFuture_eq (c : List (Finset α)) : LivedFuture c = M2.arrowB c := by
  ext w
  constructor
  · rintro ⟨c', hc', hw⟩
    rw [learn_eq_final, M2.final_eq] at hw
    obtain ⟨hd, hdw⟩ := M2.kept_packing w c'
    refine ⟨M2.kept w c', (M2.kept_sublist w c').subperm.trans hc', hd, ?_⟩
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hp hpw
      obtain ⟨L, hL, hpL⟩ := M2.mem_bigU.1 hp
      exact Finset.disjoint_left.1 (hdw L hL) hpL hpw
    · intro hpw
      have hp : p ∈ w ∪ M2.bigU (M2.kept w c') := by rw [hw]; exact Finset.mem_univ p
      rcases Finset.mem_union.1 hp with h | h
      · exact absurd h hpw
      · exact h
  · rintro ⟨P, hP, hd, hU⟩
    refine ⟨P, hP, ?_⟩
    have hdw : ∀ L ∈ P, Disjoint L w := fun L hL => by
      have hL' : L ⊆ univ \ w := by rw [← hU]; exact M2.subset_bigU hL
      exact Finset.disjoint_of_subset_left hL' Finset.sdiff_disjoint
    rw [learn_eq_final, (M2.kept_of_packing w P hd hdw).2, hU,
      Finset.union_sdiff_of_subset (Finset.subset_univ w)]

/-- An exact cover of all ports in the sense of `Plurality.lean`. -/
theorem hasExactCover_iff (c : List (Finset α)) :
    HasExactCover c ↔ ∃ P, M2.ExactCover c univ P := by
  unfold HasExactCover
  rw [livedPast_eq]
  exact M2.mem_arrowA_iff

/-- **L1c.** The native pair is disjoint iff there is no exact cover (`M2.arrow_disjoint_iff`). -/
theorem native_disjoint_iff (c : List (Finset α)) :
    Disjoint (LivedPast c) (LivedFuture c) ↔ ¬ HasExactCover c := by
  rw [livedPast_eq, livedFuture_eq, hasExactCover_iff]
  exact M2.arrow_disjoint_iff c

/-- **L2a.** Every invariant separates (`ArrowInvariant.invariant_separates`). -/
theorem invariant_separates {c : List (Finset α)} {I : Set (Finset α)} (hI : IsInvariant c I) :
    SeparatesNative c (indicator I) := by
  obtain ⟨h1, h2⟩ := ArrowInvariant.invariant_separates (c := c) (I := I) hI
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [livedPast_eq] at hx
    exact indicator_eq_true.2 (h1 hx)
  · rw [livedFuture_eq] at hx
    exact indicator_eq_false.2 fun hxI => Set.disjoint_left.1 h2 hxI hx

/-- **L2b.** The lived pasts form an invariant iff there is no exact cover
(`ArrowInvariant.invariant_arrowA_iff`). -/
theorem livedPast_invariant_iff (c : List (Finset α)) :
    IsInvariant c (LivedPast c) ↔ ¬ HasExactCover c := by
  rw [livedPast_eq, hasExactCover_iff]
  exact ArrowInvariant.invariant_arrowA_iff c

/-- Separators exist as soon as there is no exact cover: the indicator of the lived pasts. -/
theorem separatesNative_livedPast {c : List (Finset α)} (h : ¬ HasExactCover c) :
    SeparatesNative c (indicator (LivedPast c)) :=
  invariant_separates ((livedPast_invariant_iff c).2 h)

/-- **Orientation.** A test that is `false` on lived pasts and `true` on lived futures (the
orientation of CIRCUIT-RUNGS and of `PinnedSplit.IsSeparator`) gives a native separator by one
negation. -/
theorem separatesNative_not {c : List (Finset α)} {g : (α → Bool) → Bool}
    (hA : ∀ x, stateOf x ∈ LivedPast c → g x = false)
    (hB : ∀ x, stateOf x ∈ LivedFuture c → g x = true) :
    SeparatesNative c (fun x => !g x) :=
  ⟨fun x hx => by simp [hA x hx], fun x hx => by simp [hB x hx]⟩

end Native

/-! ## Part B. Circuits (link L4, item M2) -/

section Circuits

variable {X : Type}

/-- Circuit size: `f` is an entry of a straight-line program over AND, OR, NOT, variables and
constants (`MonoCircuit.NSeq`) with at most `s` entries. -/
def CircuitSizeLE (f : (X → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (l : List ((X → Bool) → Bool)) (k : ℕ), MonoCircuit.NSeq l k ∧ f ∈ l ∧ l.length ≤ s

theorem CircuitSizeLE.mono {f : (X → Bool) → Bool} {s s' : ℕ} (h : CircuitSizeLE f s)
    (hs : s ≤ s') : CircuitSizeLE f s' := by
  obtain ⟨l, k, hl, hf, hls⟩ := h
  exact ⟨l, k, hl, hf, hls.trans hs⟩

/-- A negation costs one entry (so the orientation of separators changes sizes by at most 1). -/
theorem CircuitSizeLE.not {f : (X → Bool) → Bool} {s : ℕ} (h : CircuitSizeLE f s) :
    CircuitSizeLE (fun x => !f x) (s + 1) := by
  obtain ⟨l, k, hl, hf, hls⟩ := h
  exact ⟨_, k + 1, hl.neg hf, List.mem_cons_self, by simpa using hls⟩

/-- Renaming variables and fixing constants keeps the size (`MonoCircuit.NSeq.subst`). -/
theorem CircuitSizeLE.subst {Y : Type} [DecidableEq X] [DecidableEq Y] {f : (X → Bool) → Bool}
    {s : ℕ} (h : CircuitSizeLE f s) (σ : MonoCircuit.Subst X Y) :
    CircuitSizeLE (f ∘ σ.apply) s := by
  obtain ⟨l, k, hl, hf, hls⟩ := h
  exact ⟨_, k, hl.subst σ, List.mem_map_of_mem hf, by simpa using hls⟩

/-- Two programs side by side form a program (the newer one reads only its own entries). -/
theorem nseq_append {l₁ l₂ : List ((X → Bool) → Bool)} {k₁ k₂ : ℕ}
    (h₁ : MonoCircuit.NSeq l₁ k₁) (h₂ : MonoCircuit.NSeq l₂ k₂) :
    MonoCircuit.NSeq (l₁ ++ l₂) (k₂ + k₁) := by
  induction h₁ with
  | nil => simpa using h₂
  | var i _ ih => exact ih.var i
  | const b _ ih => exact ih.const b
  | and _ hf hg ih => exact ih.and (List.mem_append_left _ hf) (List.mem_append_left _ hg)
  | or _ hf hg ih => exact ih.or (List.mem_append_left _ hf) (List.mem_append_left _ hg)
  | neg _ hf ih => exact ih.neg (List.mem_append_left _ hf)

/-- Shannon expansion: a function that depends only on the variables of `S` is computed by some
program. -/
theorem exists_nseq_of_dependsOn [DecidableEq X] (S : Finset X) :
    ∀ f : (X → Bool) → Bool, (∀ x y, (∀ v ∈ S, x v = y v) → f x = f y) →
      ∃ l k, MonoCircuit.NSeq l k ∧ f ∈ l := by
  induction S using Finset.induction_on with
  | empty =>
    intro f hf
    refine ⟨[fun _ => f fun _ => false], 0, MonoCircuit.NSeq.nil.const _, ?_⟩
    have e : f = fun _ => f fun _ => false :=
      funext fun x => hf x _ fun v hv => absurd hv (Finset.notMem_empty v)
    rw [List.mem_singleton]
    exact e
  | insert v S hv ih =>
    intro f hf
    have key : ∀ b : Bool, ∀ x y : X → Bool, (∀ u ∈ S, x u = y u) →
        f (Function.update x v b) = f (Function.update y v b) := by
      intro b x y hxy
      refine hf _ _ fun u hu => ?_
      by_cases huv : u = v
      · subst huv; simp
      · rw [Function.update_of_ne huv, Function.update_of_ne huv]
        exact hxy u ((Finset.mem_insert.1 hu).resolve_left huv)
    obtain ⟨l₀, k₀, h₀, hf₀⟩ := ih (fun x => f (Function.update x v false)) (key false)
    obtain ⟨l₁, k₁, h₁, hf₁⟩ := ih (fun x => f (Function.update x v true)) (key true)
    have hb := nseq_append h₁ h₀
    have h1 := hb.var v
    have h2 := h1.neg (f := fun x => x v) List.mem_cons_self
    have h3 := h2.and (f := fun x => x v) (g := fun x => f (Function.update x v true))
      (by simp) (by simp [hf₁])
    have h4 := h3.and (f := fun x => !(fun x => x v) x)
      (g := fun x => f (Function.update x v false)) (by simp) (by simp [hf₀])
    have h5 := h4.or (f := fun x => (fun x => x v) x && f (Function.update x v true))
      (g := fun x => (fun x => !(fun x => x v) x) x && f (Function.update x v false))
      (by simp) (by simp)
    refine ⟨_, _, h5, ?_⟩
    have e : f = fun x => (fun x => (fun x => x v) x && f (Function.update x v true)) x ||
        (fun x => (fun x => !(fun x => x v) x) x && f (Function.update x v false)) x := by
      funext x
      have hx : ∀ b, x v = b → f x = f (Function.update x v b) := by
        intro b hb
        refine hf _ _ fun u _ => ?_
        by_cases huv : u = v
        · subst huv; simp [hb]
        · rw [Function.update_of_ne huv]
      cases h : x v <;> simp [h, ← hx _ h]
    exact List.mem_cons.2 (Or.inl e)

/-- **Every Boolean function of finitely many bits has a circuit** of some finite size. So a
bound "no circuit of size `s`" is a restriction on size, never a statement about expressibility. -/
theorem exists_circuitSizeLE [Fintype X] [DecidableEq X] (f : (X → Bool) → Bool) :
    ∃ s, CircuitSizeLE f s := by
  obtain ⟨l, k, hl, hf⟩ := exists_nseq_of_dependsOn (univ : Finset X) f
    fun x y h => congrArg f (funext fun v => h v (Finset.mem_univ v))
  exact ⟨l.length, l, k, hl, hf, le_rfl⟩

end Circuits

/-- **Non-vacuity of separator bounds.** With no exact cover, the native pair has a separator,
and it has a circuit of some finite size. -/
theorem exists_separator_circuit {α : Type} [Fintype α] [DecidableEq α] {c : List (Finset α)}
    (h : ¬ HasExactCover c) : ∃ f s, SeparatesNative c f ∧ CircuitSizeLE f s := by
  obtain ⟨s, hs⟩ := exists_circuitSizeLE (indicator (LivedPast c))
  exact ⟨_, s, separatesNative_livedPast h, hs⟩

/-! ## Part C. The three lower bounds and the native slices (link L5, item M2) -/

/-- **(Mem)** For every degree `e`, the lived pasts of some member have no circuit of size
`(N i + |C i| + 2)^e`. -/
def MemLowerBound (N : ℕ → ℕ) (C : (i : ℕ) → List (Finset (Fin (N i)))) : Prop :=
  ∀ e : ℕ, ∃ i, ¬ CircuitSizeLE (indicator (LivedPast (C i))) ((N i + (C i).length + 2) ^ e)

/-- **(Inv)** No exact cover anywhere, and for every degree `e` some member has no invariant with
a circuit of size `(N i + |C i| + 2)^e`. -/
def InvLowerBound (N : ℕ → ℕ) (C : (i : ℕ) → List (Finset (Fin (N i)))) : Prop :=
  (∀ i, ¬ HasExactCover (C i)) ∧
    ∀ e : ℕ, ∃ i, ∀ I, IsInvariant (C i) I →
      ¬ CircuitSizeLE (indicator I) ((N i + (C i).length + 2) ^ e)

/-- **(Sep)** No exact cover anywhere, and for every degree `e` some member has no separator with
a circuit of size `(N i + |C i| + 2)^e`. -/
def SepLowerBound (N : ℕ → ℕ) (C : (i : ℕ) → List (Finset (Fin (N i)))) : Prop :=
  (∀ i, ¬ HasExactCover (C i)) ∧
    ∀ e : ℕ, ∃ i, ∀ f, SeparatesNative (C i) f →
      ¬ CircuitSizeLE f ((N i + (C i).length + 2) ^ e)

/-- (Sep) ⇒ (Inv), by L2a. -/
theorem sep_to_inv {N : ℕ → ℕ} {C : (i : ℕ) → List (Finset (Fin (N i)))}
    (h : SepLowerBound N C) : InvLowerBound N C := by
  refine ⟨h.1, fun e => ?_⟩
  obtain ⟨i, hi⟩ := h.2 e
  exact ⟨i, fun I hI => hi _ (invariant_separates hI)⟩

/-- (Inv) ⇒ (Mem), by L2b: with no exact cover the lived pasts are an invariant. -/
theorem inv_to_mem {N : ℕ → ℕ} {C : (i : ℕ) → List (Finset (Fin (N i)))}
    (h : InvLowerBound N C) : MemLowerBound N C := by
  intro e
  obtain ⟨i, hi⟩ := h.2 e
  exact ⟨i, hi _ ((livedPast_invariant_iff _).2 (h.1 i))⟩

/-- Variables of the native slice `(m, k)`: the incidence bits `(i, p)` ("lesson `i` holds port
`p`") and the state bits `p`. -/
abbrev NVar (m k : ℕ) := (Fin k × Fin m) ⊕ Fin m

/-- The curriculum written in the incidence bits. -/
def curOf {m k : ℕ} (x : NVar m k → Bool) : List (Finset (Fin m)) :=
  List.ofFn fun i : Fin k => univ.filter fun p => x (.inl (i, p)) = true

/-- The state written in the state bits. -/
def stOf {m k : ℕ} (x : NVar m k → Bool) : Finset (Fin m) :=
  univ.filter fun p => x (.inr p) = true

/-- The native-pair function, slice `(m, k)`: is the written state a lived past of the written
curriculum? -/
noncomputable def nativeFn (m k : ℕ) (x : NVar m k → Bool) : Bool :=
  @decide (stOf x ∈ LivedPast (curOf x)) (Classical.propDecidable _)

/-- The native-pair language is in P/poly: one polynomial bounds the circuit size of every
slice. -/
def NativeInPpoly : Prop :=
  ∃ e : ℕ, ∀ m k : ℕ, CircuitSizeLE (nativeFn m k) ((m + k + 2) ^ e)

/-- The hard-wiring substitution of a curriculum: incidence bits become the constants of `c`,
state bits stay variables. -/
def wireSubst {m : ℕ} (c : List (Finset (Fin m))) : MonoCircuit.Subst (NVar m c.length) (Fin m)
  | .inl (i, p) => .inr (decide (p ∈ c.get i))
  | .inr p => .inl p

theorem nativeFn_comp_wireSubst {m : ℕ} (c : List (Finset (Fin m))) :
    nativeFn m c.length ∘ (wireSubst c).apply = indicator (LivedPast c) := by
  funext y
  have h1 : curOf ((wireSubst c).apply y) = c := by
    calc curOf ((wireSubst c).apply y) = List.ofFn c.get := by
          unfold curOf
          congr 1
          funext i
          ext p
          simp [MonoCircuit.Subst.apply, wireSubst]
      _ = c := List.ofFn_get c
  have h2 : stOf ((wireSubst c).apply y) = stateOf y := by
    ext p
    simp only [stOf, stateOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  simp only [Function.comp, nativeFn, indicator]
  rw [h1, h2]

/-- **L5 (hard-wiring).** A circuit for the slice `(m, |c|)` gives a circuit of the same size for
the lived pasts of `c`. -/
theorem hardwire {m : ℕ} (c : List (Finset (Fin m))) {s : ℕ}
    (h : CircuitSizeLE (nativeFn m c.length) s) : CircuitSizeLE (indicator (LivedPast c)) s := by
  have h' := h.subst (wireSubst c)
  rwa [nativeFn_comp_wireSubst] at h'

/-- **Spine, weakest hypothesis.** -/
theorem spine_mem {N : ℕ → ℕ} {C : (i : ℕ) → List (Finset (Fin (N i)))}
    (h : MemLowerBound N C) : ¬ NativeInPpoly := by
  rintro ⟨e, he⟩
  obtain ⟨i, hi⟩ := h e
  exact hi (hardwire (C i) (he (N i) (C i).length))

/-- **Spine, invariant form.** -/
theorem spine_inv {N : ℕ → ℕ} {C : (i : ℕ) → List (Finset (Fin (N i)))}
    (h : InvLowerBound N C) : ¬ NativeInPpoly :=
  spine_mem (inv_to_mem h)

/-- **Spine, separator form.** -/
theorem spine_sep {N : ℕ → ℕ} {C : (i : ℕ) → List (Finset (Fin (N i)))}
    (h : SepLowerBound N C) : ¬ NativeInPpoly :=
  spine_inv (sep_to_inv h)

/-! ## Part C'. The `A₅` instance curricula and the missing lower bound (item M3) -/

section Relabel

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem bigU_map (e : α ↪ β) : ∀ P : List (Finset α),
    M2.bigU (P.map (Finset.map e)) = (M2.bigU P).map e
  | [] => by simp [M2.bigU]
  | L :: P => by simp [M2.bigU, bigU_map e P, Finset.map_union]

variable [Fintype α] [Fintype β]

/-- A relabelling of ports maps exact covers to exact covers. -/
theorem exactCover_map (e : α ≃ β) {c P : List (Finset α)} (h : M2.ExactCover c univ P) :
    M2.ExactCover (c.map (Finset.map e.toEmbedding)) univ (P.map (Finset.map e.toEmbedding)) := by
  obtain ⟨hP, hd, hU⟩ := h
  refine ⟨hP.map (Finset.map_injective _), List.pairwise_map.2 (hd.imp fun h => ?_), ?_⟩
  · exact (Finset.disjoint_map _).2 h
  · rw [bigU_map, hU, Finset.map_univ_equiv]

/-- Exact covers of all ports are transported along any relabelling of ports. -/
theorem exactCover_map_iff (e : α ≃ β) (c : List (Finset α)) :
    (∃ P, M2.ExactCover (c.map (Finset.map e.toEmbedding)) univ P) ↔
      ∃ P, M2.ExactCover c univ P := by
  constructor
  · rintro ⟨P, hP⟩
    have h := exactCover_map e.symm hP
    have hc : (c.map (Finset.map e.toEmbedding)).map (Finset.map e.symm.toEmbedding) = c := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id c]
      congr 1
      funext s
      ext x
      simp
    rw [hc] at h
    exact ⟨_, h⟩
  · rintro ⟨P, hP⟩
    exact ⟨_, exactCover_map e hP⟩

end Relabel

/-- The instance curriculum `C_b` of the group system `(W, b)` (`GadgetCurriculum.curriculum`),
relabelled onto the ports `Fin |Port m G|` by `Fintype.equivFin`. -/
noncomputable def instanceCurriculum {n m : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) :
    List (Finset (Fin (Fintype.card (GadgetCurriculum.Port m G)))) :=
  (GadgetCurriculum.curriculum W b).map
    (Finset.map (Fintype.equivFin (GadgetCurriculum.Port m G)).toEmbedding)

/-- **M3.** The relabelled instance curriculum has an exact cover iff `b` is satisfiable. -/
theorem instanceCurriculum_hasExactCover_iff {n m : ℕ} {G : Type} [Group G] [Fintype G]
    [DecidableEq G] (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) :
    HasExactCover (instanceCurriculum W b) ↔ GadgetCurriculum.Satisfiable W b := by
  rw [hasExactCover_iff, GadgetCurriculum.satisfiable_iff_exists_exactCover]
  exact exactCover_map_iff _ _

/-- The double transposition `(0 1)(2 3)`, an element of `A₅`. -/
def a5Involution : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    rfl)⟩

theorem a5Involution_ne_one : a5Involution ≠ 1 := by
  intro h
  have h0 := congrArg (fun g : alternatingGroup (Fin 5) => (g : Equiv.Perm (Fin 5)) 0) h
  exact absurd h0 (by decide)

/-- **Non-vacuity of "no exact cover".** Two constraints on one scope with right-hand sides `1` and
`(0 1)(2 3)` form an unsatisfiable `A₅` system, so its instance curriculum has no exact cover. -/
theorem exists_instance_noCover :
    ∃ (W : Fin 2 → Fin 3 → Fin 3) (b : Fin 2 → alternatingGroup (Fin 5)),
      ¬ HasExactCover (instanceCurriculum W b) := by
  refine ⟨fun _ => id, ![1, a5Involution], ?_⟩
  rw [instanceCurriculum_hasExactCover_iff]
  rintro ⟨x, hx⟩
  have h0 : x 0 * x 1 * x 2 = 1 := hx 0
  have h1 : x 0 * x 1 * x 2 = a5Involution := hx 1
  exact a5Involution_ne_one (h1.symm.trans h0)

/-- **The missing lower bound** [open]: some sequence of `A₅` systems has instance curricula with
no exact cover and no polynomial-size circuit separating lived pasts from lived futures. (See
`Spine.MissingLowerBound` for the remarks on non-vacuity.) -/
def MissingLowerBound : Prop :=
  ∃ (n m : ℕ → ℕ) (W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i))
    (b : (i : ℕ) → Fin (m i) → alternatingGroup (Fin 5)),
    SepLowerBound (fun i => Fintype.card (GadgetCurriculum.Port (m i) (alternatingGroup (Fin 5))))
      (fun i => instanceCurriculum (W i) (b i))

/-- **Spine.** -/
theorem spine (h : MissingLowerBound) : ¬ NativeInPpoly := by
  obtain ⟨n, m, W, b, hF⟩ := h
  exact spine_sep hF

/-! ## Part D. Strings, P/poly, P and NP (links L6–L8, item M4) -/

/-- A language: a set of bit strings. -/
abbrev Language := Set (List Bool)

/-- `L ∈ P/poly`. -/
def InPpoly (L : Language) : Prop :=
  ∃ e : ℕ, ∀ N : ℕ, CircuitSizeLE
    (fun x : Fin N → Bool => @decide (List.ofFn x ∈ L) (Classical.propDecidable _)) ((N + 2) ^ e)

/-- The encoding of an instance of the slice `(m, k)`: `1^m 0 1^k 0`, the `k m` incidence bits
(lesson-major, `finProdFinEquiv`), the `m` state bits. -/
def encodeEC {m k : ℕ} (x : NVar m k → Bool) : List Bool :=
  List.replicate m true ++ false :: (List.replicate k true ++ false ::
    (List.ofFn (fun t : Fin (k * m) => x (.inl (finProdFinEquiv.symm t))) ++
      List.ofFn (fun p : Fin m => x (.inr p))))

/-- Exact Cover (the native-pair language) as a set of strings. -/
def ExactCoverLang : Language :=
  {l | ∃ (m k : ℕ) (x : NVar m k → Bool), l = encodeEC x ∧ nativeFn m k x = true}

/-- Header parsing: a unary block ended by `0` is read off uniquely. -/
theorem replicate_false_cancel : ∀ {a a' : ℕ} {r r' : List Bool},
    List.replicate a true ++ false :: r = List.replicate a' true ++ false :: r' → a = a' ∧ r = r'
  | 0, 0, r, r', h => by simpa using h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, a' + 1, r, r', h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := replicate_false_cancel h
    exact ⟨by rw [h1], h2⟩

/-- The encoding is injective (across slices), so membership of `encodeEC x` is `nativeFn`. -/
theorem encodeEC_mem_iff {m k : ℕ} (x : NVar m k → Bool) :
    encodeEC x ∈ ExactCoverLang ↔ nativeFn m k x = true := by
  constructor
  · rintro ⟨m', k', x', h, hx'⟩
    unfold encodeEC at h
    obtain ⟨rfl, h⟩ := replicate_false_cancel h
    obtain ⟨rfl, h⟩ := replicate_false_cancel h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have e1 := List.ofFn_injective h1
    have e2 := List.ofFn_injective h2
    have hxx : x = x' := by
      funext v
      rcases v with ⟨i, p⟩ | p
      · simpa using congrFun e1 (finProdFinEquiv (i, p))
      · exact congrFun e2 p
    subst hxx
    exact hx'
  · exact fun hx => ⟨m, k, x, rfl, hx⟩

/-- The symbols of the encoding of the slice `(m, k)`: header constants and input variables. -/
def encSyms (m k : ℕ) : List (NVar m k ⊕ Bool) :=
  List.replicate m (.inr true) ++ .inr false :: (List.replicate k (.inr true) ++ .inr false ::
    (List.ofFn (fun t : Fin (k * m) => .inl (.inl (finProdFinEquiv.symm t))) ++
      List.ofFn (fun p : Fin m => .inl (.inr p))))

/-- The substitution that reads the strings of length `|encSyms m k|` through the encoding. -/
def encSubst (m k : ℕ) : MonoCircuit.Subst (Fin (encSyms m k).length) (NVar m k) :=
  (encSyms m k).get

theorem ofFn_encSubst {m k : ℕ} (x : NVar m k → Bool) :
    List.ofFn ((encSubst m k).apply x) = encodeEC x := by
  have h1 : (encSubst m k).apply x = Sum.elim x id ∘ (encSyms m k).get := by
    funext t
    simp only [MonoCircuit.Subst.apply, encSubst, Function.comp]
    cases (encSyms m k).get t <;> rfl
  rw [h1, ← List.map_ofFn, List.ofFn_get]
  simp [encSyms, encodeEC, Function.comp_def]

theorem length_encSyms (m k : ℕ) : (encSyms m k).length + 2 ≤ (m + k + 2) ^ 2 := by
  simp only [encSyms, List.length_append, List.length_replicate, List.length_cons,
    List.length_ofFn]
  nlinarith

/-- **L6.** `ExactCoverLang ∈ P/poly` gives `NativeInPpoly`, with exponent `2e`: the slice
`(m, k)` sits at length `2m + k + km + 2`, at most `(m + k + 2)^2 - 2`, and the header is
hard-wired. -/
theorem nativeInPpoly_of_inPpoly (h : InPpoly ExactCoverLang) : NativeInPpoly := by
  obtain ⟨e, he⟩ := h
  refine ⟨2 * e, fun m k => ?_⟩
  have h1 := (he (encSyms m k).length).subst (encSubst m k)
  have h2 : (fun x : Fin (encSyms m k).length → Bool =>
      @decide (List.ofFn x ∈ ExactCoverLang) (Classical.propDecidable _)) ∘ (encSubst m k).apply =
      nativeFn m k := by
    funext x
    rw [Function.comp_apply, ofFn_encSubst]
    exact Bool.eq_iff_iff.2
      ((@decide_eq_true_iff _ (Classical.propDecidable _)).trans (encodeEC_mem_iff x))
  rw [h2] at h1
  refine h1.mono ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (length_encSyms m k) e

/-- **Spine, string form.** -/
theorem spine_ec (h : MissingLowerBound) : ¬ InPpoly ExactCoverLang :=
  fun hp => spine h (nativeInPpoly_of_inPpoly hp)

open Turing Computability in
/-- `L ∈ P`, on Mathlib's multi-stack Turing machines. -/
def InP (L : Language) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
    (fun x => @decide (x ∈ L) (Classical.propDecidable _)))

open Turing Computability in
/-- `L ∈ NP`: a polynomial-time verifier on pairs (input, witness) and a polynomial bound on the
witness length. -/
def InNP (L : Language) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (e : ℕ),
    Nonempty (TM2ComputableInPolyTime
      (encodingProd (encodingList Bool) (encodingList Bool)).encode encodeBool V) ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ x.length ^ e + e ∧ V (x, w) = true

/-- `P ⊆ P/poly` [classical]. -/
def PsubPpoly : Prop := ∀ L, InP L → InPpoly L

/-- `Exact Cover ∈ NP` [classical]. -/
def ECinNP : Prop := InNP ExactCoverLang

/-- `NP ⊄ P/poly`. -/
def NPnotInPpoly : Prop := ∃ L, InNP L ∧ ¬ InPpoly L

/-- `P ≠ NP`. -/
def PneNP : Prop := ∃ L, InNP L ∧ ¬ InP L

/-- **L7.** -/
theorem np_not_in_ppoly (hEC : ECinNP) (h : MissingLowerBound) : NPnotInPpoly :=
  ⟨ExactCoverLang, hEC, spine_ec h⟩

/-- **L8.** -/
theorem p_ne_np (hP : PsubPpoly) (hEC : ECinNP) (h : MissingLowerBound) : PneNP :=
  ⟨ExactCoverLang, hEC, fun hp => spine_ec h (hP _ hp)⟩

end SpineProof

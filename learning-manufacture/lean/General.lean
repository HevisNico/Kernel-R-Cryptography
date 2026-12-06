import Mathlib.Data.Multiset.Basic
import OrderNecessity

/-! # The structural half of the dichotomy, for every deterministic system

`OrderNecessity` proves, for the guarded `Net`, that without competition the final does not
depend on the order of the lessons. This module isolates the structural content of that
statement for an **arbitrary** deterministic transition system.

* A `System σ α` is a state type `σ`, a lesson type `α`, a step `σ → α → σ` and an initial
  state. A history is a `List α`; `run h` folds the step over `h`.
* A curriculum is a multiset `K` of lessons; an admissible history is any enumeration of `K`
  (`(h : Multiset α) = K`, i.e. a permutation). Fair infinite orders are treated separately.
* `CommuteOn A`: any two lessons of `A` commute at every state reachable with lessons of `A`
  (the diamond property of a deterministic labelled system, restricted to reachable states).
  This is the general form of "no competition".

Main results:
1. `runFrom_perm`, `predictable_of_commuteOn`: commuting on reachable states ⇒ every admissible
   order ends at the same state (predictable before the run).
   `commuteOn_iff_orderFree`: commutation is *equivalent* to order-freeness from every reachable
   state; `predictable_not_commuteOn` shows it is not necessary for order-freeness from the
   initial state alone (so (3) below is a one-way implication).
2. `paths_eq_admissible`, `published_order_is_path`: if the final is predictable, every
   admissible order is a path to it, in particular any enumeration of the published curriculum;
   there is no secret path.
3. `secret_needs_noncommuting`: two admissible orders with different finals ⇒ two distinct
   lessons of `K` fail to commute at some reachable state ("a secret past needs competition").
   `final_unique_of_commuteOn`, `fair_limit_unique`: the same for reachable fixed points and for
   the limits of fair infinite orders.
4. Bridge to the guarded net: `Net.commuteOn_of_noCompetition` (no competition ⇒ commutation on
   reachable states), hence `order_trace_needs_competition'`, a new proof of
   `OrderNecessity.Net.order_trace_needs_competition` that does not use `final_eq_formula`;
   `competition_not_noncommuting` shows that competition does **not** imply non-commutation.

**Scope.** This is the structural half only: it says when the past *can* be hidden (some
non-commuting pair at a reachable state is necessary) and when it cannot (commutation makes
every enumeration of the curriculum a valid path). It says nothing about computational hardness:
non-commutation does not make a path hard to find. -/

namespace General

/-- A deterministic transition system: lessons `α` act on states `σ`. -/
structure System (σ α : Type*) where
  step : σ → α → σ
  init : σ

namespace System

variable {σ α : Type*} (T : System σ α)

/-- The state after the history `h`, started at `s`. -/
def runFrom (s : σ) (h : List α) : σ := h.foldl T.step s

/-- The state after the history `h`, started at the initial state. -/
def run (h : List α) : σ := T.runFrom T.init h

/-- States reachable from the initial state with lessons of `A`. -/
inductive Reach (A : Set α) : σ → Prop
  | init : Reach A T.init
  | step {s : σ} {a : α} : Reach A s → a ∈ A → Reach A (T.step s a)

/-- Any two lessons of `A` commute at every state reachable with lessons of `A`. -/
def CommuteOn (A : Set α) : Prop :=
  ∀ s, T.Reach A s → ∀ a ∈ A, ∀ b ∈ A, T.step (T.step s a) b = T.step (T.step s b) a

/-- Order-freeness from every reachable state: permuted histories over `A` agree. -/
def OrderFree (A : Set α) : Prop :=
  ∀ s, T.Reach A s → ∀ l l' : List α, l.Perm l' → (∀ x ∈ l, x ∈ A) →
    T.runFrom s l = T.runFrom s l'

/-- An admissible history enumerates the curriculum `K` (a permutation of it). -/
def Admissible (K : Multiset α) (h : List α) : Prop := (h : Multiset α) = K

/-- Predictable before the run: all admissible orders end at the same state. -/
def Predictable (K : Multiset α) : Prop :=
  ∀ h h', Admissible K h → Admissible K h' → T.run h = T.run h'

/-- The paths to `s`: admissible histories that end at `s`. -/
def Paths (K : Multiset α) (s : σ) : Set (List α) := {h | Admissible K h ∧ T.run h = s}

/-- `s` is fixed by every lesson of `A` (a final state). -/
def Final (A : Set α) (s : σ) : Prop := ∀ a ∈ A, T.step s a = s

variable {T}

@[simp] theorem runFrom_nil (s : σ) : T.runFrom s [] = s := rfl

@[simp] theorem runFrom_cons (s : σ) (a : α) (l : List α) :
    T.runFrom s (a :: l) = T.runFrom (T.step s a) l := rfl

theorem runFrom_append (s : σ) (l l' : List α) :
    T.runFrom s (l ++ l') = T.runFrom (T.runFrom s l) l' := List.foldl_append

theorem reach_runFrom {A : Set α} {l : List α} :
    ∀ {s : σ}, T.Reach A s → (∀ x ∈ l, x ∈ A) → T.Reach A (T.runFrom s l) := by
  induction l with
  | nil => intro s hs _; exact hs
  | cons a l ih =>
    intro s hs hl
    exact ih (hs.step (hl a (List.mem_cons_self ..))) fun x hx => hl x (List.mem_cons_of_mem _ hx)

theorem reach_iff {A : Set α} {s : σ} :
    T.Reach A s ↔ ∃ l : List α, (∀ x ∈ l, x ∈ A) ∧ T.run l = s := by
  constructor
  · intro hs
    induction hs with
    | init => exact ⟨[], by simp, rfl⟩
    | @step s a _ ha ih =>
      obtain ⟨l, hl, rfl⟩ := ih
      refine ⟨l ++ [a], ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hl x hx
        · rw [List.mem_singleton.1 hx]; exact ha
      · simp [run, runFrom_append]
  · rintro ⟨l, hl, rfl⟩
    exact reach_runFrom .init hl

/-! ## (1) Commutation on reachable states ⇒ order independence -/

/-- **Permutation lemma.** If lessons of `A` commute at reachable states, permuted histories
over `A` from a reachable state end at the same state. -/
theorem runFrom_perm {A : Set α} (hc : T.CommuteOn A) {l l' : List α} (p : l.Perm l') :
    ∀ {s : σ}, T.Reach A s → (∀ x ∈ l, x ∈ A) → T.runFrom s l = T.runFrom s l' := by
  induction p with
  | nil => intros; rfl
  | cons x _ ih =>
    intro s hs hl
    simp only [runFrom_cons]
    exact ih (hs.step (hl x (List.mem_cons_self ..)))
      fun y hy => hl y (List.mem_cons_of_mem _ hy)
  | swap x y l =>
    intro s hs hl
    simp only [runFrom_cons]
    rw [hc s hs y (hl y (by simp)) x (hl x (by simp))]
  | trans p₁ _ ih₁ ih₂ =>
    intro s hs hl
    exact (ih₁ hs hl).trans (ih₂ hs fun x hx => hl x (p₁.symm.subset hx))

/-- **Equivalence.** Commutation on reachable states is exactly order-freeness from every
reachable state. -/
theorem commuteOn_iff_orderFree {A : Set α} : T.CommuteOn A ↔ T.OrderFree A := by
  constructor
  · intro hc s hs l l' p hl
    exact runFrom_perm hc p hs hl
  · intro ho s hs a ha b hb
    have := ho s hs [a, b] [b, a] (List.Perm.swap b a []) (by simp [ha, hb])
    simpa using this

/-- **Theorem (1).** If the lessons of the curriculum commute at every state reachable with
them, the final state does not depend on the order: it is predictable before the run. -/
theorem predictable_of_commuteOn {K : Multiset α} (hc : T.CommuteOn {x | x ∈ K}) :
    T.Predictable K := by
  intro h h' ah ah'
  have p : h.Perm h' := Multiset.coe_eq_coe.1 (ah.trans ah'.symm)
  exact runFrom_perm hc p .init fun x hx => by
    change x ∈ K; rw [← ah]; exact Multiset.mem_coe.2 hx

/-! ## (2) Predictable ⇒ no secret path -/

/-- **Theorem (2).** If the final is predictable, the paths to the final of any admissible
order are *all* admissible orders: knowing `K` suffices to produce a path. -/
theorem paths_eq_admissible {K : Multiset α} (hp : T.Predictable K) {h : List α}
    (ah : Admissible K h) : T.Paths K (T.run h) = {h' | Admissible K h'} := by
  ext h'
  exact ⟨fun H => H.1, fun H => ⟨H, hp h' h H ah⟩⟩

/-- In particular, the published curriculum, read in its own listed order, is a path to the
final of every admissible order. -/
theorem published_order_is_path {l : List α} (hp : T.Predictable (l : Multiset α)) {h : List α}
    (ah : Admissible l h) : l ∈ T.Paths l (T.run h) :=
  ⟨rfl, hp l h rfl ah⟩

/-! ## (3) A secret past needs non-commuting lessons -/

/-- **Theorem (3).** If two admissible orders end at different states, two distinct lessons of
the curriculum fail to commute at some state reachable with lessons of the curriculum. -/
theorem secret_needs_noncommuting {K : Multiset α} {h h' : List α}
    (ah : Admissible K h) (ah' : Admissible K h') (ne : T.run h ≠ T.run h') :
    ∃ s a b, T.Reach {x | x ∈ K} s ∧ a ∈ K ∧ b ∈ K ∧ a ≠ b ∧
      T.step (T.step s a) b ≠ T.step (T.step s b) a := by
  by_contra none
  simp only [not_exists, not_and, not_not] at none
  refine ne (predictable_of_commuteOn ?_ h h' ah ah')
  intro s hs a ha b hb
  by_cases ab : a = b
  · rw [ab]
  · exact none s a b hs ha hb ab

theorem runFrom_final {A : Set α} {g : σ} (fg : T.Final A g) :
    ∀ {l : List α}, (∀ x ∈ l, x ∈ A) → T.runFrom g l = g
  | [], _ => rfl
  | a :: l, hl => by
    rw [runFrom_cons, fg a (hl a (List.mem_cons_self ..))]
    exact runFrom_final fg fun x hx => hl x (List.mem_cons_of_mem _ hx)

/-- Commutation on reachable states ⇒ at most one reachable final state (whatever the
histories, with repetitions, that reach them). -/
theorem final_unique_of_commuteOn {A : Set α} (hc : T.CommuteOn A) {g g' : σ}
    (hg : T.Reach A g) (fg : T.Final A g) (hg' : T.Reach A g') (fg' : T.Final A g') :
    g = g' := by
  obtain ⟨l, hl, rfl⟩ := reach_iff.1 hg
  obtain ⟨l', hl', rfl⟩ := reach_iff.1 hg'
  have hll : ∀ x ∈ l ++ l', x ∈ A := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · exact hl' x hx
  have e := runFrom_perm hc (List.perm_append_comm (l₁ := l) (l₂ := l')) .init hll
  rw [runFrom_append, runFrom_append] at e
  exact (runFrom_final fg hl').symm.trans (e.trans (runFrom_final fg' hl))

/-- Contrapositive: two different reachable finals ⇒ a non-commuting pair at a reachable state. -/
theorem noncommuting_of_two_finals {A : Set α} {g g' : σ}
    (hg : T.Reach A g) (fg : T.Final A g) (hg' : T.Reach A g') (fg' : T.Final A g')
    (ne : g ≠ g') : ∃ s a b, T.Reach A s ∧ a ∈ A ∧ b ∈ A ∧ a ≠ b ∧
      T.step (T.step s a) b ≠ T.step (T.step s b) a := by
  by_contra none
  simp only [not_exists, not_and, not_not] at none
  refine ne (final_unique_of_commuteOn ?_ hg fg hg' fg')
  intro s hs a ha b hb
  by_cases ab : a = b
  · rw [ab]
  · exact none s a b hs ha hb ab

/-! ### Fair infinite orders -/

/-- An infinite order over `A` in which every lesson of `A` recurs forever. -/
structure FairOrder (A : Set α) where
  lesson : ℕ → α
  mem : ∀ i, lesson i ∈ A
  recurs : ∀ a ∈ A, ∀ m, ∃ i, m ≤ i ∧ lesson i = a

variable (T) in
/-- The state after the first `i` lessons of an infinite order. -/
def runSeq (f : ℕ → α) : ℕ → σ
  | 0 => T.init
  | i + 1 => T.step (runSeq f i) (f i)

theorem runSeq_reach {A : Set α} (f : FairOrder A) : ∀ i, T.Reach A (T.runSeq f.lesson i)
  | 0 => .init
  | i + 1 => .step (runSeq_reach f i) (f.mem i)

/-- The run of `f` stabilises at `g` from time `m` on. -/
def Stabilises (f : ℕ → α) (m : ℕ) (g : σ) : Prop := ∀ i, m ≤ i → T.runSeq f i = g

/-- The limit of a stabilising fair run is a reachable final. -/
theorem limit_final {A : Set α} (f : FairOrder A) {m : ℕ} {g : σ}
    (hf : T.Stabilises f.lesson m g) : T.Reach A g ∧ T.Final A g := by
  refine ⟨hf m le_rfl ▸ runSeq_reach f m, fun a ha => ?_⟩
  obtain ⟨i, hi, hfi⟩ := f.recurs a ha m
  have e1 := hf i hi
  have e2 := hf (i + 1) (by omega)
  change T.step (T.runSeq f.lesson i) (f.lesson i) = g at e2
  rwa [e1, hfi] at e2

/-- **Fair orders.** Under commutation on reachable states, all stabilising fair runs have the
same limit, which is the unique reachable final. Stabilisation itself is not automatic (a
counter modulo 2 commutes and never stabilises); for the guarded net it is
`OrderNecessity.Net.run_final`. -/
theorem fair_limit_unique {A : Set α} (hc : T.CommuteOn A) (f f' : FairOrder A)
    {m m' : ℕ} {g g' : σ} (hf : T.Stabilises f.lesson m g) (hf' : T.Stabilises f'.lesson m' g') :
    g = g' :=
  final_unique_of_commuteOn hc (limit_final f hf).1 (limit_final f hf).2
    (limit_final f' hf').1 (limit_final f' hf').2

end System

/-! ## Commutation is sufficient, not necessary, for predictability -/

/-- A five-state witness: lessons `true`, `false`. Both orders of `{true, false}` end at `3`,
but at the reachable state `1` the two lessons do not commute. -/
def witness : System ℕ Bool where
  init := 0
  step
    | 0, true => 1
    | 0, false => 2
    | 1, false => 3
    | 2, true => 3
    | 1, true => 4
    | 4, false => 5
    | 3, true => 6
    | s, _ => s

/-- Predictability does not imply commutation on reachable states. -/
theorem predictable_not_commuteOn :
    witness.Predictable ({true, false} : Multiset Bool) ∧
      ¬ witness.CommuteOn {x | x ∈ ({true, false} : Multiset Bool)} := by
  constructor
  · intro h h' ah ah'
    have perm : ∀ k : List Bool, System.Admissible {true, false} k →
        k = [true, false] ∨ k = [false, true] := by
      intro k hk
      have p : k.Perm [true, false] := Multiset.coe_eq_coe.1 hk
      have len := p.length_eq
      match k, len with
      | [x, y], _ =>
        have := p.mem_iff (a := true); have := p.mem_iff (a := false)
        cases x <;> cases y <;> simp_all
    rcases perm h ah with rfl | rfl <;> rcases perm h' ah' with rfl | rfl <;> rfl
  · intro hc
    have r1 : witness.Reach {x | x ∈ ({true, false} : Multiset Bool)} 1 :=
      System.Reach.step (a := true) .init (by simp)
    have := hc 1 r1 true (by simp) false (by simp)
    exact absurd this (by decide)

/-! ## (4) The bridge to the guarded net of `OrderNecessity` -/

namespace NetBridge

open OrderNecessity Finset

variable {n : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]

/-- The guarded net as a deterministic system: start at all-zero, step by `Net.step`. -/
def sys (N : Net n Port Line) : System (State Port) (Lesson Line) := ⟨N.step, fun _ => 0⟩

theorem reach_iff (N : Net n Port Line) (K : Finset (Lesson Line)) (g : State Port) :
    (sys N).Reach {L | L ∈ K} g ↔ N.Reach K g := by
  constructor
  · intro h
    induction h with
    | init => exact .zero
    | step _ hL ih => exact .step ih hL
  · intro h
    induction h with
    | zero => exact .init
    | step _ hL ih => exact .step ih hL

theorem final_iff (N : Net n Port Line) (K : Finset (Lesson Line)) (g : State Port) :
    (sys N).Final {L | L ∈ K} g ↔ N.Final K g := Iff.rfl

variable {N : Net n Port Line} {K : Finset (Lesson Line)}

theorem step_not_mem {h : State Port} {L : Lesson Line} {p : Port} {c : Fin n}
    (own : N.owner p = c) (hp : p ∉ N.pulsed h L c) : N.step h L p = h p := by
  subst own; unfold Net.step; simp [hp]

theorem step_congr {h h' : State Port} {L L' : Lesson Line} {p : Port} {c : Fin n}
    (own : N.owner p = c) (e : p ∈ N.pulsed h L c ↔ p ∈ N.pulsed h' L' c)
    (f : N.fires h L c = N.fires h' L' c) (v : h p = h' p) : N.step h L p = N.step h' L' p := by
  subst own; unfold Net.step; simp only [e, f, v]

theorem fires_congr {h h' : State Port} {L L' : Lesson Line} {c : Fin n}
    (e : N.pulsed h L c = N.pulsed h' L' c) (agree : ∀ p ∈ N.pulsed h L c, h p = h' p) :
    N.fires h L c = N.fires h' L' c := by
  rw [Net.fires_eq, Net.fires_eq, Finset.sum_congr rfl agree, e]

theorem fires_empty {h : State Port} {L : Lesson Line} {c : Fin n}
    (e : N.pulsed h L c = ∅) : N.fires h L c = false := by
  rw [Net.fires_eq, e]; simp

theorem decide_mem_pulsed {h : State Port} {L : Lesson Line} {p : Port} {c : Fin n}
    (own : N.owner p = c) :
    decide (p ∈ N.pulsed h L c) = Net.srcActive (N.fires h L) L (N.src p) := by
  cases w : Net.srcActive (N.fires h L) L (N.src p) <;> simp [Net.mem_pulsed, own, ← w]

/-- Without competition, a non-empty pulsed set does not change when another lesson is taken
first (pulsed sets only grow, and two intersecting occurring sets are equal). -/
theorem pulsed_stable (nc : N.NoCompetition K) {g : State Port} (hg : N.Reach K g)
    {a b : Lesson Line} (ha : a ∈ K) (hb : b ∈ K) {c : Fin n} (ne : (N.pulsed g a c).Nonempty) :
    N.pulsed (N.step g b) a c = N.pulsed g a c := by
  obtain ⟨p, hp⟩ := ne
  have sub : N.pulsed g a c ⊆ N.pulsed (N.step g b) a c :=
    Net.pulsed_mono fun q _ => Net.step_ge g b q
  exact Net.eq_of_competition_free nc (Net.occurs_pulsed (Net.Reach.step hg hb) ha (sub hp))
    (Net.occurs_pulsed hg ha hp) (sub hp) hp

/-- Activation identity at port `p` of cell `c`: `p` is pulsed as often along `a·b` as
along `b·a`. -/
def AId (N : Net n Port Line) (g : State Port) (a b : Lesson Line) (c : Fin n) (p : Port) : Prop :=
  (decide (p ∈ N.pulsed g a c)).toNat + (decide (p ∈ N.pulsed (N.step g a) b c)).toNat =
    (decide (p ∈ N.pulsed g b c)).toNat + (decide (p ∈ N.pulsed (N.step g b) a c)).toNat

/-- Firing identity at cell `c`: `c` fires as often along `a·b` as along `b·a`. -/
def FId (N : Net n Port Line) (g : State Port) (a b : Lesson Line) (c : Fin n) : Prop :=
  (N.fires g a c).toNat + (N.fires (N.step g a) b c).toNat =
    (N.fires g b c).toNat + (N.fires (N.step g b) a c).toNat

theorem cell_case (nc : N.NoCompetition K) {g : State Port} (hg : N.Reach K g)
    {a b : Lesson Line} (ha : a ∈ K) (hb : b ∈ K) {c : Fin n}
    (hA : ∀ p, N.owner p = c → AId N g a b c p) (hPb : N.pulsed g b c = ∅) :
    FId N g a b c ∧ ∀ p, N.owner p = c → N.step (N.step g a) b p = N.step (N.step g b) a p := by
  have gbg : ∀ p, N.owner p = c → N.step g b p = g p :=
    fun p own => step_not_mem own (by simp [hPb])
  have fb : N.fires g b c = false := fires_empty hPb
  by_cases hPa : (N.pulsed g a c).Nonempty
  · have ea := pulsed_stable nc hg ha hb hPa
    have eb' : N.pulsed (N.step g a) b c = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      have := hA p (N.owner_of_mem_pulsed hp)
      simp [AId, hp, hPb, ea] at this
    have fa : N.fires (N.step g b) a c = N.fires g a c :=
      fires_congr ea fun p hp => gbg p (N.owner_of_mem_pulsed hp)
    refine ⟨?_, fun p own => ?_⟩
    · unfold FId; rw [fb, fires_empty eb', fa]; simp
    · rw [step_not_mem own (by simp [eb'])]
      exact step_congr own (by rw [ea]) fa.symm (gbg p own).symm
  · have hPa0 : N.pulsed g a c = ∅ := Finset.not_nonempty_iff_eq_empty.1 hPa
    have gag : ∀ p, N.owner p = c → N.step g a p = g p :=
      fun p own => step_not_mem own (by simp [hPa0])
    have fa0 : N.fires g a c = false := fires_empty hPa0
    have e' : N.pulsed (N.step g a) b c = N.pulsed (N.step g b) a c := by
      ext p
      constructor
      · intro hp
        have := hA p (N.owner_of_mem_pulsed hp)
        simp only [AId, hp, hPa0, hPb, Finset.notMem_empty, decide_true, decide_false,
          Bool.toNat_true, Bool.toNat_false] at this
        by_contra q; simp [q] at this
      · intro hp
        have := hA p (N.owner_of_mem_pulsed hp)
        simp only [AId, hp, hPa0, hPb, Finset.notMem_empty, decide_true, decide_false,
          Bool.toNat_true, Bool.toNat_false] at this
        by_contra q; simp [q] at this
    have f' : N.fires (N.step g a) b c = N.fires (N.step g b) a c :=
      fires_congr e' fun p hp => by
        have own := N.owner_of_mem_pulsed hp
        rw [gag p own, gbg p own]
    refine ⟨by unfold FId; rw [fa0, fb, f'], fun p own => ?_⟩
    exact step_congr own (by rw [e']) f' (by rw [gag p own, gbg p own])

/-- The cell lemma: the activation identity at the ports of `c` gives the firing identity at
`c` and the equality of `a·b` and `b·a` at the ports of `c`. -/
theorem cell (nc : N.NoCompetition K) {g : State Port} (hg : N.Reach K g)
    {a b : Lesson Line} (ha : a ∈ K) (hb : b ∈ K) {c : Fin n}
    (hA : ∀ p, N.owner p = c → AId N g a b c p) :
    FId N g a b c ∧ ∀ p, N.owner p = c → N.step (N.step g a) b p = N.step (N.step g b) a p := by
  by_cases hPb : N.pulsed g b c = ∅
  · exact cell_case nc hg ha hb hA hPb
  by_cases hPa : N.pulsed g a c = ∅
  · have := cell_case nc hg hb ha (fun p own => (hA p own).symm) hPa
    exact ⟨this.1.symm, fun p own => (this.2 p own).symm⟩
  have nPa := Finset.nonempty_iff_ne_empty.2 hPa
  have nPb := Finset.nonempty_iff_ne_empty.2 hPb
  have ea := pulsed_stable nc hg ha hb nPa
  have eb := pulsed_stable nc hg hb ha nPb
  by_cases same : N.pulsed g a c = N.pulsed g b c
  · have fab : N.fires g a c = N.fires g b c := fires_congr same fun _ _ => rfl
    have agree : ∀ p, N.owner p = c → N.step g a p = N.step g b p :=
      fun p own => step_congr own (by rw [same]) fab rfl
    have f' : N.fires (N.step g a) b c = N.fires (N.step g b) a c :=
      fires_congr (eb.trans (same.symm.trans ea.symm))
        fun p hp => agree p (N.owner_of_mem_pulsed hp)
    refine ⟨by unfold FId; rw [fab, f'], fun p own => ?_⟩
    exact step_congr own (by rw [eb, ea, same]) f' (agree p own)
  · have dj : Disjoint (N.pulsed g a c) (N.pulsed g b c) := by
      by_contra w
      exact nc c ⟨_, _, Net.occurs_pulsed hg ha nPa.choose_spec,
        Net.occurs_pulsed hg hb nPb.choose_spec, same, w⟩
    have gag : ∀ p ∈ N.pulsed g b c, N.step g a p = g p := fun p hp =>
      step_not_mem (N.owner_of_mem_pulsed hp) (Finset.disjoint_right.1 dj hp)
    have gbg : ∀ p ∈ N.pulsed g a c, N.step g b p = g p := fun p hp =>
      step_not_mem (N.owner_of_mem_pulsed hp) (Finset.disjoint_left.1 dj hp)
    have fb' : N.fires (N.step g a) b c = N.fires g b c :=
      fires_congr eb fun p hp => gag p (eb ▸ hp)
    have fa' : N.fires (N.step g b) a c = N.fires g a c :=
      fires_congr ea fun p hp => gbg p (ea ▸ hp)
    refine ⟨by unfold FId; rw [fb', fa', Nat.add_comm], fun p own => ?_⟩
    by_cases pa : p ∈ N.pulsed g a c
    · have pb : p ∉ N.pulsed g b c := Finset.disjoint_left.1 dj pa
      rw [step_not_mem own (by rw [eb]; exact pb)]
      exact step_congr own (by rw [ea]) fa'.symm (gbg p pa).symm
    · by_cases pb : p ∈ N.pulsed g b c
      · rw [step_not_mem (h := N.step g b) own (by rw [ea]; exact pa)]
        exact step_congr own (by rw [eb]) fb' (gag p pb)
      · rw [step_not_mem own (by rw [eb]; exact pb), step_not_mem (h := N.step g b) own
          (by rw [ea]; exact pa), step_not_mem own pa, step_not_mem own pb]

/-- Firing identities upstream give the activation identity at the ports of `c`. -/
theorem aid_of_fid {g : State Port} {a b : Lesson Line} {c : Fin n}
    (hF : ∀ u, u < c → FId N g a b u) : ∀ p, N.owner p = c → AId N g a b c p := by
  intro p own
  unfold AId
  simp only [decide_mem_pulsed own]
  cases hs : N.src p with
  | line l => simp only [Net.srcActive]; omega
  | cell u => exact hF u (own ▸ N.acyclic p u hs)

theorem fid_all (nc : N.NoCompetition K) {g : State Port} (hg : N.Reach K g)
    {a b : Lesson Line} (ha : a ∈ K) (hb : b ∈ K) : ∀ c, FId N g a b c := by
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih => exact (cell nc hg ha hb (aid_of_fid ih)).1

/-- **Bridge.** In the guarded net, no competition implies that any two lessons of the
curriculum commute at every reachable state. -/
theorem commuteOn_of_noCompetition (nc : N.NoCompetition K) :
    (sys N).CommuteOn {L | L ∈ K} := by
  intro s hs a ha b hb
  have hg := (reach_iff N K s).1 hs
  funext p
  exact (cell nc hg ha hb (aid_of_fid fun u _ => fid_all nc hg ha hb u)).2 p rfl

/-- Contrapositive of the bridge: a non-commuting pair at a reachable state forces competition. -/
theorem competition_of_noncommuting {g : State Port} {a b : Lesson Line} (hg : N.Reach K g)
    (ha : a ∈ K) (hb : b ∈ K) (ne : N.step (N.step g a) b ≠ N.step (N.step g b) a) :
    ∃ c, N.Competition K c := by
  by_contra none
  exact ne (commuteOn_of_noCompetition (fun c hc => none ⟨c, hc⟩) g ((reach_iff N K g).2 hg)
    a ha b hb)

/-- Instance of (1): without competition, every enumeration of the curriculum (each lesson
once, any order) ends at the same state. -/
theorem predictable_of_noCompetition (nc : N.NoCompetition K) : (sys N).Predictable K.val :=
  System.predictable_of_commuteOn (by simpa using commuteOn_of_noCompetition nc)

/-- Instance of (3), recovering `OrderNecessity.Net.order_trace_needs_competition` through the
general framework, without `final_eq_formula`: two different reachable finals ⇒ two distinct
lessons fail to commute at a reachable state ⇒ competition. -/
theorem order_trace_needs_competition' {g h : State Port}
    (hg : N.Reach K g) (fg : N.Final K g) (hh : N.Reach K h) (fh : N.Final K h)
    (ne : g ≠ h) : ∃ c, N.Competition K c := by
  obtain ⟨s, a, b, hs, ha, hb, -, nc⟩ := System.noncommuting_of_two_finals
    ((reach_iff N K g).2 hg) fg ((reach_iff N K h).2 hh) fh ne
  exact competition_of_noncommuting ((reach_iff N K s).1 hs) ha hb nc

/-! ### Competition does not imply non-commutation -/

/-- One cell, two ports fed by lines `0` and `1`, threshold `1`, cap `0`. -/
def capZero : Net 1 (Fin 2) (Fin 2) where
  owner _ := 0
  src p := .line p
  acyclic _ _ h := by cases h
  threshold _ := 1
  cap := 0

/-- The curriculum `{{0, 1}, {0}}`. -/
def capZeroK : Finset (Lesson (Fin 2)) := {{0, 1}, {0}}

theorem capZero_pulsed (g : State (Fin 2)) (L : Lesson (Fin 2)) : capZero.pulsed g L 0 = L := by
  ext p; simp [Net.mem_pulsed, capZero, Net.srcActive]

/-- The pulsed sets `{0, 1}` and `{0}` compete at the only cell, yet every pair of lessons
commutes at every state (nothing is ever written). So competition is necessary for a
secret past (`order_trace_needs_competition'`) but does not by itself produce one. -/
theorem competition_not_noncommuting :
    capZero.Competition capZeroK 0 ∧ (sys capZero).CommuteOn {L | L ∈ capZeroK} := by
  constructor
  · refine ⟨{0, 1}, {0}, ⟨fun _ => 0, {0, 1}, .zero, by simp [capZeroK], capZero_pulsed _ _,
      by simp⟩, ⟨fun _ => 0, {0}, .zero, by simp [capZeroK], capZero_pulsed _ _, by simp⟩,
      by decide, by simp⟩
  · have triv : ∀ g L, capZero.step g L = g := fun g L => by
      funext p; unfold Net.step; simp [capZero]
    intro s _ a _ b _
    change capZero.step (capZero.step s a) b = capZero.step (capZero.step s b) a
    rw [triv, triv, triv, triv]

end NetBridge

end General

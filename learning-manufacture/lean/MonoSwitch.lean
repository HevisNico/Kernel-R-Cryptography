import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Monotone circuits and the monotone switching lemma

* `MonoSeq l`: `l` is a monotone straight-line program, listed newest first. Each entry is a
  variable, a constant, or the AND / OR of two earlier entries. A function has a monotone
  circuit of size `s` iff it occurs in some `MonoSeq` list of length `s` (sharing allowed).
  `MonoSeq.monotone`: every entry is monotone.
* `CNF.eval`, `DNF.eval`: a family of variable sets read as a monotone CNF / DNF.
* `switch_cnf_dnf` (**monotone switching lemma**, Jukna's form): every monotone CNF with
  clauses of size `≤ s` lies between a monotone DNF with monomials of size `< d` and that DNF
  together with at most `s ^ d` monomials of size `≥ d`.
* `switch_dnf_cnf`: the dual statement, by complementing the input.

The proof is a depth-`d` branching on the variables of a clause: no sunflower lemma. -/

namespace MonoCircuit

open Finset

set_option linter.unusedSectionVars false

variable {X : Type} [DecidableEq X]

/-! ## Monotone straight-line programs -/

/-- `MonoSeq l`: `l` (newest entry first) is a monotone straight-line program over the
variables `X`: each entry is a variable, a constant, or the AND or OR of two earlier entries. -/
inductive MonoSeq : List ((X → Bool) → Bool) → Prop
  | nil : MonoSeq []
  | var {l} (i : X) : MonoSeq l → MonoSeq ((fun x => x i) :: l)
  | const {l} (b : Bool) : MonoSeq l → MonoSeq ((fun _ => b) :: l)
  | and {l} {f g} : MonoSeq l → f ∈ l → g ∈ l → MonoSeq ((fun x => f x && g x) :: l)
  | or {l} {f g} : MonoSeq l → f ∈ l → g ∈ l → MonoSeq ((fun x => f x || g x) :: l)

/-- Pointwise order on inputs. -/
def Le (x y : X → Bool) : Prop := ∀ i, x i = true → y i = true

/-- A monotone Boolean function. -/
def Mono (f : (X → Bool) → Bool) : Prop := ∀ x y, Le x y → f x = true → f y = true

/-- Every entry of a monotone straight-line program computes a monotone function. -/
theorem MonoSeq.monotone {l : List ((X → Bool) → Bool)} (h : MonoSeq l) :
    ∀ f ∈ l, Mono f := by
  induction h with
  | nil => intro f hf; cases hf
  | var i _ ih =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · intro x y hxy hx; exact hxy i hx
    · exact ih f hf
  | const b _ ih =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · intro x y _ hx; exact hx
    · exact ih f hf
  | and _ hf hg ih =>
    intro f' hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · intro x y hxy hx
      simp only [Bool.and_eq_true] at hx ⊢
      exact ⟨ih _ hf x y hxy hx.1, ih _ hg x y hxy hx.2⟩
    · exact ih f' hf'
  | or _ hf hg ih =>
    intro f' hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · intro x y hxy hx
      simp only [Bool.or_eq_true] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (ih _ hf x y hxy hx)
      · exact Or.inr (ih _ hg x y hxy hx)
    · exact ih f' hf'

/-- `f` has a monotone circuit with at most `s` gates (inputs, constants and AND / OR gates
are all counted). -/
def HasMonoCircuit (f : (X → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ l, MonoSeq l ∧ f ∈ l ∧ l.length ≤ s

theorem HasMonoCircuit.mono {f : (X → Bool) → Bool} {s : ℕ} (hf : HasMonoCircuit f s) :
    Mono f := by
  obtain ⟨l, hl, hm, -⟩ := hf; exact hl.monotone f hm

/-! ## Monotone CNFs and DNFs -/

/-- A family of clauses read as a monotone CNF. -/
def CNF.eval (F : Finset (Finset X)) (x : X → Bool) : Prop := ∀ C ∈ F, ∃ i ∈ C, x i = true

/-- A family of monomials read as a monotone DNF. -/
def DNF.eval (F : Finset (Finset X)) (x : X → Bool) : Prop := ∃ m ∈ F, ∀ i ∈ m, x i = true

/-- All members have at most `w` elements. -/
def Width (F : Finset (Finset X)) (w : ℕ) : Prop := ∀ C ∈ F, C.card ≤ w

/-- The variables occurring in `F`. -/
def vars (F : Finset (Finset X)) : Finset X := F.biUnion id

theorem subset_vars {F : Finset (Finset X)} {C : Finset X} (h : C ∈ F) : C ⊆ vars F :=
  fun _ hi => Finset.mem_biUnion.2 ⟨C, h, hi⟩

/-- **Monotone switching lemma.** A monotone CNF `F` with clauses of size `≤ s` has, for every
depth `d`, a monotone DNF `G` with monomials of size `< d` and a family `M` of at most `s ^ d`
monomials of size `≥ d` with `G ≤ F ≤ G ∨ M`. -/
theorem switch_cnf_dnf (s : ℕ) :
    ∀ (d : ℕ) (F : Finset (Finset X)), Width F s →
      ∃ G M : Finset (Finset X),
        (∀ m ∈ G, m.card < d) ∧ (∀ S ∈ M, d ≤ S.card) ∧ M.card ≤ s ^ d ∧
        (∀ S ∈ G ∪ M, S ⊆ vars F) ∧
        ∀ x, (DNF.eval G x → CNF.eval F x) ∧ (CNF.eval F x → DNF.eval G x ∨ DNF.eval M x) := by
  intro d
  induction d with
  | zero =>
    intro F _
    refine ⟨∅, {∅}, by simp, by simp, by simp, ?_, ?_⟩
    · intro S hS; simp at hS; subst hS; exact Finset.empty_subset _
    · intro x; refine ⟨fun ⟨m, hm, _⟩ => by simp at hm, fun _ => Or.inr ⟨∅, by simp, by simp⟩⟩
  | succ d ih =>
    intro F hF
    by_cases hE : F = ∅
    · subst hE
      refine ⟨{∅}, ∅, by simp, by simp, by simp, ?_, ?_⟩
      · intro S hS; simp at hS; subst hS; exact Finset.empty_subset _
      · intro x; exact ⟨fun _ C hC => by simp at hC, fun _ => Or.inl ⟨∅, by simp, by simp⟩⟩
    obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hE
    -- branch on the variables of the clause `C`
    have hsub : ∀ i, Width (F.filter fun D => i ∉ D) s := fun i D hD => hF D (mem_filter.1 hD).1
    choose G M hG hM hMc hV hcor using fun i => ih (F.filter fun D => i ∉ D) (hsub i)
    refine ⟨C.biUnion fun i => (G i).image (insert i), C.biUnion fun i => (M i).image (insert i),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      simp only [mem_biUnion, mem_image] at hm
      obtain ⟨i, -, m', hm', rfl⟩ := hm
      exact lt_of_le_of_lt (card_insert_le _ _) (by have := hG i m' hm'; omega)
    · intro S hS
      simp only [mem_biUnion, mem_image] at hS
      obtain ⟨i, -, S', hS', rfl⟩ := hS
      have hi : i ∉ S' := by
        intro hi
        have := hV i S' (mem_union_right _ hS') hi
        obtain ⟨D, hD, hiD⟩ := Finset.mem_biUnion.1 this
        exact (mem_filter.1 hD).2 hiD
      rw [card_insert_of_notMem hi]; have := hM i S' hS'; omega
    · calc (C.biUnion fun i => (M i).image (insert i)).card
          ≤ ∑ i ∈ C, ((M i).image (insert i)).card := card_biUnion_le
        _ ≤ ∑ _i ∈ C, s ^ d := sum_le_sum fun i _ => (card_image_le).trans (hMc i)
        _ = C.card * s ^ d := by simp
        _ ≤ s * s ^ d := Nat.mul_le_mul_right _ (hF C hC)
        _ = s ^ (d + 1) := (pow_succ' s d).symm
    · intro S hS
      have hvf : ∀ i, vars (F.filter fun D => i ∉ D) ⊆ vars F := fun i j hj => by
        obtain ⟨D, hD, hjD⟩ := Finset.mem_biUnion.1 hj
        exact Finset.mem_biUnion.2 ⟨D, (mem_filter.1 hD).1, hjD⟩
      simp only [mem_union, mem_biUnion, mem_image] at hS
      rcases hS with ⟨i, hi, S', hS', rfl⟩ | ⟨i, hi, S', hS', rfl⟩
      · exact insert_subset (subset_vars hC hi)
          ((hV i S' (mem_union_left _ hS')).trans (hvf i))
      · exact insert_subset (subset_vars hC hi)
          ((hV i S' (mem_union_right _ hS')).trans (hvf i))
    · intro x
      constructor
      · rintro ⟨m, hm, hx⟩
        simp only [mem_biUnion, mem_image] at hm
        obtain ⟨i, -, m', hm', rfl⟩ := hm
        have hxi : x i = true := hx i (mem_insert_self _ _)
        have hF' := ((hcor i x).1 ⟨m', hm', fun j hj => hx j (mem_insert_of_mem hj)⟩)
        intro D hD
        by_cases hiD : i ∈ D
        · exact ⟨i, hiD, hxi⟩
        · exact hF' D (mem_filter.2 ⟨hD, hiD⟩)
      · intro hx
        obtain ⟨i, hiC, hxi⟩ := hx C hC
        have hF' : CNF.eval (F.filter fun D => i ∉ D) x := fun D hD => hx D (mem_filter.1 hD).1
        rcases (hcor i x).2 hF' with ⟨m, hm, hxm⟩ | ⟨m, hm, hxm⟩
        · refine Or.inl ⟨insert i m, mem_biUnion.2 ⟨i, hiC, mem_image_of_mem _ hm⟩, ?_⟩
          intro j hj; rcases mem_insert.1 hj with rfl | hj; exacts [hxi, hxm j hj]
        · refine Or.inr ⟨insert i m, mem_biUnion.2 ⟨i, hiC, mem_image_of_mem _ hm⟩, ?_⟩
          intro j hj; rcases mem_insert.1 hj with rfl | hj; exacts [hxi, hxm j hj]

theorem dnf_eval_compl (F : Finset (Finset X)) (x : X → Bool) :
    DNF.eval F x ↔ ¬ CNF.eval F (fun i => !x i) := by
  simp [DNF.eval, CNF.eval]

theorem cnf_eval_compl (F : Finset (Finset X)) (x : X → Bool) :
    CNF.eval F x ↔ ¬ DNF.eval F (fun i => !x i) := by
  simp [DNF.eval, CNF.eval]

/-- **Dual switching lemma.** A monotone DNF `G` with monomials of size `≤ s` has, for every
depth `d`, a monotone CNF `H` with clauses of size `< d` and a family `K` of at most `s ^ d`
clauses of size `≥ d` with `H ∧ K ≤ G ≤ H`. -/
theorem switch_dnf_cnf (s d : ℕ) (G : Finset (Finset X)) (hG : Width G s) :
    ∃ H K : Finset (Finset X),
      (∀ C ∈ H, C.card < d) ∧ (∀ S ∈ K, d ≤ S.card) ∧ K.card ≤ s ^ d ∧
      ∀ x, (CNF.eval H x → CNF.eval K x → DNF.eval G x) ∧ (DNF.eval G x → CNF.eval H x) := by
  obtain ⟨H, K, hH, hK, hKc, -, hcor⟩ := switch_cnf_dnf s d G hG
  refine ⟨H, K, hH, hK, hKc, fun x => ⟨fun h1 h2 => ?_, fun h => ?_⟩⟩
  · rw [dnf_eval_compl]
    intro hc
    rcases (hcor _).2 hc with h | h
    · exact (cnf_eval_compl H x).1 h1 h
    · exact (cnf_eval_compl K x).1 h2 h
  · rw [cnf_eval_compl]
    intro hd
    exact (dnf_eval_compl G x).1 h ((hcor _).1 hd)

/-! ## Disjunction of two CNFs -/

/-- The CNF of `F₁ ∨ F₂`: all unions of a clause of `F₁` and a clause of `F₂`. -/
def orCNF (F₁ F₂ : Finset (Finset X)) : Finset (Finset X) :=
  (F₁ ×ˢ F₂).image fun p => p.1 ∪ p.2

theorem orCNF_eval (F₁ F₂ : Finset (Finset X)) (x : X → Bool) :
    CNF.eval (orCNF F₁ F₂) x ↔ CNF.eval F₁ x ∨ CNF.eval F₂ x := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨h1, h2⟩ := hn
    simp only [CNF.eval, not_forall, not_exists, not_and] at h1 h2
    obtain ⟨C, hC, hC'⟩ := h1
    obtain ⟨D, hD, hD'⟩ := h2
    obtain ⟨i, hi, hxi⟩ := h (C ∪ D) (mem_image.2 ⟨(C, D), mem_product.2 ⟨hC, hD⟩, rfl⟩)
    rcases mem_union.1 hi with hi | hi
    · exact absurd hxi (by simpa using hC' i hi)
    · exact absurd hxi (by simpa using hD' i hi)
  · rintro (h | h) E hE
    · obtain ⟨⟨C, D⟩, hCD, rfl⟩ := mem_image.1 hE
      obtain ⟨i, hi, hxi⟩ := h C (mem_product.1 hCD).1
      exact ⟨i, mem_union_left _ hi, hxi⟩
    · obtain ⟨⟨C, D⟩, hCD, rfl⟩ := mem_image.1 hE
      obtain ⟨i, hi, hxi⟩ := h D (mem_product.1 hCD).2
      exact ⟨i, mem_union_right _ hi, hxi⟩

theorem orCNF_width {F₁ F₂ : Finset (Finset X)} {r : ℕ} (h1 : Width F₁ r) (h2 : Width F₂ r) :
    Width (orCNF F₁ F₂) (r + r) := by
  intro E hE
  obtain ⟨⟨C, D⟩, hCD, rfl⟩ := mem_image.1 hE
  exact (card_union_le _ _).trans
    (Nat.add_le_add (h1 C (mem_product.1 hCD).1) (h2 D (mem_product.1 hCD).2))

/-- **Approximating an OR gate.** For CNFs `F₁, F₂` with clauses of size `≤ r` there is a CNF
`H` with clauses of size `≤ r`, a family `M` of at most `(2r)^(r+1)` monomials of size `≥ r+1`
and a family `K` of at most `r^(r+1)` clauses of size `≥ r+1` such that `H` errs on the
accepting side only where some monomial of `M` holds, and on the rejecting side only where some
clause of `K` fails. -/
theorem or_approx (r : ℕ) (F₁ F₂ : Finset (Finset X)) (h1 : Width F₁ r) (h2 : Width F₂ r) :
    ∃ H M K : Finset (Finset X), Width H r ∧
      (∀ S ∈ M, r + 1 ≤ S.card) ∧ M.card ≤ (r + r) ^ (r + 1) ∧
      (∀ S ∈ K, r + 1 ≤ S.card) ∧ K.card ≤ r ^ (r + 1) ∧
      ∀ x, ((CNF.eval F₁ x ∨ CNF.eval F₂ x) → ¬ CNF.eval H x → DNF.eval M x) ∧
        (CNF.eval H x → ¬ (CNF.eval F₁ x ∨ CNF.eval F₂ x) → ¬ CNF.eval K x) := by
  obtain ⟨G, M, hG, hM, hMc, -, hcor⟩ := switch_cnf_dnf (r + r) (r + 1) (orCNF F₁ F₂)
    (orCNF_width h1 h2)
  have hGw : Width G r := fun m hm => Nat.lt_succ_iff.1 (hG m hm)
  obtain ⟨H, K, hH, hK, hKc, hcor'⟩ := switch_dnf_cnf r (r + 1) G hGw
  refine ⟨H, M, K, fun C hC => Nat.lt_succ_iff.1 (hH C hC), hM, hMc, hK, hKc, fun x => ⟨?_, ?_⟩⟩
  · intro hF hH'
    rw [← orCNF_eval] at hF
    rcases (hcor x).2 hF with hg | hm
    · exact absurd ((hcor' x).2 hg) hH'
    · exact hm
  · intro hH' hF hK'
    rw [← orCNF_eval] at hF
    exact hF ((hcor x).1 ((hcor' x).1 hH' hK'))

/-! ## The approximation method -/

section Approx

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

/-- **Approximation.** Fix positive tests `a : P → input` and negative tests `b : Q → input`,
and `r ≥ 1`. Suppose every monomial of size `≥ r+1` holds on at most `α` positive tests and
every clause of size `≥ r+1` fails on at most `β` negative tests. Then for a monotone
straight-line program `l` there are error sets `EA`, `EB` with
`|EA| ≤ |l| (2r)^(r+1) α`, `|EB| ≤ |l| r^(r+1) β`, such that every entry `f` of `l` has a CNF
approximator `F` with clauses of size `≤ r` that accepts every positive test outside `EA`
accepted by `f`, and rejects every negative test outside `EB` rejected by `f`. -/
theorem approx (r α β : ℕ) (hr : 1 ≤ r) (a : P → X → Bool) (b : Q → X → Bool)
    (hα : ∀ S : Finset X, r + 1 ≤ S.card →
      (univ.filter fun p => ∀ i ∈ S, a p i = true).card ≤ α)
    (hβ : ∀ S : Finset X, r + 1 ≤ S.card →
      (univ.filter fun q => ∀ i ∈ S, b q i = false).card ≤ β)
    {l : List ((X → Bool) → Bool)} (hl : MonoSeq l) :
    ∃ (EA : Finset P) (EB : Finset Q),
      EA.card ≤ l.length * ((r + r) ^ (r + 1) * α) ∧ EB.card ≤ l.length * (r ^ (r + 1) * β) ∧
      ∀ f ∈ l, ∃ F : Finset (Finset X), Width F r ∧
        (∀ p, p ∉ EA → f (a p) = true → CNF.eval F (a p)) ∧
        (∀ q, q ∉ EB → CNF.eval F (b q) → f (b q) = true) := by
  induction hl with
  | nil => exact ⟨∅, ∅, by simp, by simp, fun f hf => by cases hf⟩
  | @var l i _ ih =>
    obtain ⟨EA, EB, hA, hB, hf⟩ := ih
    refine ⟨EA, EB, hA.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
      hB.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    intro f hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · refine ⟨{{i}}, fun C hC => by simp at hC; subst hC; simpa using hr, ?_, ?_⟩
      · intro p _ h C hC; simp at hC; subst hC; exact ⟨i, by simp, h⟩
      · intro q _ h; obtain ⟨j, hj, h'⟩ := h {i} (by simp); simp at hj; subst hj; exact h'
    · exact hf f hf'
  | @const l c _ ih =>
    obtain ⟨EA, EB, hA, hB, hf⟩ := ih
    refine ⟨EA, EB, hA.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
      hB.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    intro f hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · cases c
      · refine ⟨{∅}, fun C hC => by simp at hC; subst hC; simp, fun p _ h => by simp at h, ?_⟩
        intro q _ h; obtain ⟨j, hj, -⟩ := h ∅ (by simp); simp at hj
      · exact ⟨∅, fun C hC => by simp at hC, fun p _ _ C hC => by simp at hC, fun _ _ _ => rfl⟩
    · exact hf f hf'
  | @and l f g _ hf hg ih =>
    obtain ⟨EA, EB, hA, hB, happ⟩ := ih
    refine ⟨EA, EB, hA.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
      hB.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    intro f' hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · obtain ⟨F, hFw, hF1, hF2⟩ := happ f hf
      obtain ⟨G, hGw, hG1, hG2⟩ := happ g hg
      refine ⟨F ∪ G, fun C hC => (mem_union.1 hC).elim (hFw C) (hGw C), ?_, ?_⟩
      · intro p hp h
        simp only [Bool.and_eq_true] at h
        intro C hC
        rcases mem_union.1 hC with hC | hC
        exacts [hF1 p hp h.1 C hC, hG1 p hp h.2 C hC]
      · intro q hq h
        simp only [Bool.and_eq_true]
        exact ⟨hF2 q hq fun C hC => h C (mem_union_left _ hC),
          hG2 q hq fun C hC => h C (mem_union_right _ hC)⟩
    · exact happ f' hf'
  | @or l f g _ hf hg ih =>
    obtain ⟨EA, EB, hA, hB, happ⟩ := ih
    obtain ⟨F, hFw, hF1, hF2⟩ := happ f hf
    obtain ⟨G, hGw, hG1, hG2⟩ := happ g hg
    obtain ⟨H, M, K, hHw, hM, hMc, hK, hKc, hcor⟩ := or_approx r F G hFw hGw
    -- new errors
    let NA : Finset P := M.biUnion fun S => univ.filter fun p => ∀ i ∈ S, a p i = true
    let NB : Finset Q := K.biUnion fun S => univ.filter fun q => ∀ i ∈ S, b q i = false
    have hNA : NA.card ≤ (r + r) ^ (r + 1) * α :=
      card_biUnion_le.trans ((sum_le_sum fun S hS => hα S (hM S hS)).trans
        (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hMc))
    have hNB : NB.card ≤ r ^ (r + 1) * β :=
      card_biUnion_le.trans ((sum_le_sum fun S hS => hβ S (hK S hS)).trans
        (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hKc))
    refine ⟨EA ∪ NA, EB ∪ NB, (card_union_le _ _).trans ?_, (card_union_le _ _).trans ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]; exact Nat.add_le_add hA hNA
    · simp only [List.length_cons, Nat.succ_mul]; exact Nat.add_le_add hB hNB
    intro f' hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · refine ⟨H, hHw, ?_, ?_⟩
      · intro p hp h
        simp only [mem_union, not_or] at hp
        by_contra hH
        have hFG : CNF.eval F (a p) ∨ CNF.eval G (a p) := by
          simp only [Bool.or_eq_true] at h
          rcases h with h | h
          exacts [Or.inl (hF1 p hp.1 h), Or.inr (hG1 p hp.1 h)]
        obtain ⟨S, hS, hSa⟩ := (hcor (a p)).1 hFG hH
        exact hp.2 (mem_biUnion.2 ⟨S, hS, mem_filter.2 ⟨mem_univ _, hSa⟩⟩)
      · intro q hq h
        simp only [mem_union, not_or] at hq
        by_contra hfg
        have hn : ¬ (CNF.eval F (b q) ∨ CNF.eval G (b q)) := by
          rintro (h' | h')
          · exact hfg (by simp [hF2 q hq.1 h'])
          · exact hfg (by simp [hG2 q hq.1 h'])
        have hK' := (hcor (b q)).2 h hn
        simp only [CNF.eval, not_forall, not_exists, not_and] at hK'
        obtain ⟨S, hS, hSb⟩ := hK'
        exact hq.2 (mem_biUnion.2 ⟨S, hS, mem_filter.2 ⟨mem_univ _, fun i hi => by
          simpa using hSb i hi⟩⟩)
    · obtain ⟨F', hw, h1', h2'⟩ := happ f' hf'
      refine ⟨F', hw, fun p hp => h1' p fun h => hp (mem_union_left _ h),
        fun q hq => h2' q fun h => hq (mem_union_left _ h)⟩

/-- **Lower-bound criterion.** In the setting of `approx`, assume moreover that every clause of
size `≤ r` is satisfied by at most half of the positive tests. If a monotone circuit with `s`
gates accepts every positive test and rejects every negative test, then
`|Q| ≤ s r^(r+1) β` or `|P| ≤ 2 s (2r)^(r+1) α`. -/
theorem criterion (r α β : ℕ) (hr : 1 ≤ r) (a : P → X → Bool) (b : Q → X → Bool)
    (hα : ∀ S : Finset X, r + 1 ≤ S.card →
      (univ.filter fun p => ∀ i ∈ S, a p i = true).card ≤ α)
    (hβ : ∀ S : Finset X, r + 1 ≤ S.card →
      (univ.filter fun q => ∀ i ∈ S, b q i = false).card ≤ β)
    (hhalf : ∀ C : Finset X, C.card ≤ r →
      2 * (univ.filter fun p => ∃ i ∈ C, a p i = true).card ≤ Fintype.card P)
    {f : (X → Bool) → Bool} {s : ℕ} (hf : HasMonoCircuit f s)
    (hpos : ∀ p, f (a p) = true) (hneg : ∀ q, f (b q) = false) :
    Fintype.card Q ≤ s * (r ^ (r + 1) * β) ∨
      Fintype.card P ≤ 2 * (s * ((r + r) ^ (r + 1) * α)) := by
  obtain ⟨l, hl, hfl, hs⟩ := hf
  obtain ⟨EA, EB, hA, hB, happ⟩ := approx r α β hr a b hα hβ hl
  obtain ⟨F, hFw, hF1, hF2⟩ := happ f hfl
  by_cases hF : F = ∅
  · left
    subst hF
    have : (univ : Finset Q) ⊆ EB := by
      intro q _
      by_contra hq
      have := hF2 q hq (fun C hC => by simp at hC)
      rw [hneg q] at this; exact Bool.false_ne_true this
    calc Fintype.card Q = (univ : Finset Q).card := rfl
      _ ≤ EB.card := card_le_card this
      _ ≤ l.length * (r ^ (r + 1) * β) := hB
      _ ≤ s * (r ^ (r + 1) * β) := Nat.mul_le_mul_right _ hs
  · right
    obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hF
    have hsub : (univ : Finset P) ⊆ EA ∪ univ.filter fun p => ∃ i ∈ C, a p i = true := by
      intro p _
      by_cases hp : p ∈ EA
      · exact mem_union_left _ hp
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hF1 p hp (hpos p) C hC⟩)
    have h1 := card_le_card hsub
    have h2 := hhalf C (hFw C hC)
    have h3 : EA.card ≤ s * ((r + r) ^ (r + 1) * α) :=
      hA.trans (Nat.mul_le_mul_right _ hs)
    have h4 := card_union_le EA (univ.filter fun p => ∃ i ∈ C, a p i = true)
    change Fintype.card P ≤ _ at h1
    omega

end Approx

end MonoCircuit

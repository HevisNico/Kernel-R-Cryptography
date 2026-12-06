import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Fintype.Basic

/-! # M2: plurality of secrets for the natural t = 1 greedy learner

Standalone combinatorial model (independent of `OrderNecessity`).

* ports: any type `α` with decidable equality (e.g. `Fin n`);
* lessons: `Finset α` (no size constraint);
* curriculum: `List (Finset α)`;
* greedy t = 1 law (monotone writes + silence guard): a lesson is kept iff it is
  disjoint from the union `U` of the lessons kept so far; `W` = final union.

Main results
1. `greedy_maximal`   : every nonempty curriculum lesson meets `W`.
2. `cover_reachable`  : every exact cover of `W` by curriculum lessons is the kept
                        family of some reordering of the curriculum, with the same `W`.
3. `secret_iff_cover` : valid secrets of a public key `(c, W)` = exact covers of `W`.
4. `reset_*`          : with free erase steps (non-monotone writes) a valid history is
                        computed from the public data alone, for every `W ⊆ ⋃ c`.
5. `unguarded_*`      : without the silence guard the final state is `⋃ c` for every
                        order, so every ordering is a "secret" and none carries information.
-/

namespace M2

open scoped List

variable {α : Type*} [DecidableEq α]

/-- Union of a list of lessons. -/
def bigU : List (Finset α) → Finset α
  | [] => ∅
  | L :: c => L ∪ bigU c

theorem mem_bigU {x : α} : ∀ {c : List (Finset α)}, x ∈ bigU c ↔ ∃ L ∈ c, x ∈ L
  | [] => by simp [bigU]
  | L :: c => by simp [bigU, mem_bigU]

theorem bigU_perm {c c' : List (Finset α)} (h : c ~ c') : bigU c = bigU c' := by
  ext x; simp only [mem_bigU]
  exact ⟨fun ⟨L, hL, hx⟩ => ⟨L, h.subset hL, hx⟩, fun ⟨L, hL, hx⟩ => ⟨L, h.symm.subset hL, hx⟩⟩

/-! ## The greedy t = 1 learner -/

/-- Lessons kept by the greedy learner run from state `U`, in order. -/
def kept : Finset α → List (Finset α) → List (Finset α)
  | _, [] => []
  | U, L :: c => if Disjoint L U then L :: kept (U ∪ L) c else kept U c

/-- Final state of the greedy learner run from state `U`. -/
def final : Finset α → List (Finset α) → Finset α
  | U, [] => U
  | U, L :: c => if Disjoint L U then final (U ∪ L) c else final U c

/-- The public state produced by living curriculum `c` in this order from scratch. -/
def W (c : List (Finset α)) : Finset α := final ∅ c

theorem subset_final : ∀ (U : Finset α) (c : List (Finset α)), U ⊆ final U c
  | U, [] => by simp [final]
  | U, L :: c => by
    unfold final; split_ifs
    · exact Finset.subset_union_left.trans (subset_final _ c)
    · exact subset_final U c

theorem final_eq : ∀ (U : Finset α) (c : List (Finset α)), final U c = U ∪ bigU (kept U c)
  | U, [] => by simp [final, kept, bigU]
  | U, L :: c => by
    unfold final kept; split_ifs
    · rw [final_eq, bigU, Finset.union_assoc]
    · exact final_eq U c

theorem W_eq (c : List (Finset α)) : W c = bigU (kept ∅ c) := by
  rw [W, final_eq, Finset.empty_union]

theorem kept_sublist : ∀ (U : Finset α) (c : List (Finset α)), kept U c <+ c
  | U, [] => by simp [kept]
  | U, L :: c => by
    unfold kept; split_ifs
    · exact (kept_sublist _ c).cons_cons L
    · exact (kept_sublist U c).cons L

theorem kept_packing : ∀ (U : Finset α) (c : List (Finset α)),
    (kept U c).Pairwise Disjoint ∧ ∀ L ∈ kept U c, Disjoint L U
  | U, [] => by simp [kept]
  | U, L :: c => by
    unfold kept; split_ifs with h
    · obtain ⟨ih1, ih2⟩ := kept_packing (U ∪ L) c
      refine ⟨List.pairwise_cons.2 ⟨fun M hM => ?_, ih1⟩, ?_⟩
      · exact ((Finset.disjoint_union_right.1 (ih2 M hM)).2).symm
      · intro M hM
        rcases List.mem_cons.1 hM with rfl | hM
        · exact h
        · exact (Finset.disjoint_union_right.1 (ih2 M hM)).1
    · exact kept_packing U c

/-- **Theorem 1 (maximality).** Every nonempty lesson of the curriculum meets the final
state: the kept family is a maximal packing. -/
theorem greedy_maximal : ∀ (U : Finset α) (c : List (Finset α)),
    ∀ L ∈ c, L.Nonempty → ¬ Disjoint L (final U c)
  | U, [] => by simp
  | U, M :: c => by
    intro L hL hne hd
    rcases List.mem_cons.1 hL with rfl | hL
    · unfold final at hd
      split_ifs at hd with h
      · obtain ⟨x, hx⟩ := hne
        exact Finset.disjoint_left.1 hd hx
          (subset_final _ c (Finset.mem_union_right _ hx))
      · exact h (hd.mono_right (subset_final U c))
    · unfold final at hd
      split_ifs at hd
      · exact greedy_maximal _ c L hL hne hd
      · exact greedy_maximal U c L hL hne hd

/-- The public key of a curriculum lived from scratch, as a maximal packing: the kept
lessons are curriculum lessons, pairwise disjoint, with union `W c`, and every nonempty
curriculum lesson meets `W c`. -/
theorem kept_maximal_packing (c : List (Finset α)) :
    kept ∅ c <+ c ∧ (kept ∅ c).Pairwise Disjoint ∧ bigU (kept ∅ c) = W c ∧
      ∀ L ∈ c, L.Nonempty → ¬ Disjoint L (W c) :=
  ⟨kept_sublist ∅ c, (kept_packing ∅ c).1, (W_eq c).symm, greedy_maximal ∅ c⟩

/-! ## Plurality -/

theorem kept_append : ∀ (U : Finset α) (a b : List (Finset α)),
    kept U (a ++ b) = kept U a ++ kept (final U a) b ∧ final U (a ++ b) = final (final U a) b
  | U, [], b => by simp [kept, final]
  | U, L :: a, b => by
    simp only [List.cons_append, kept, final]
    split_ifs
    · rw [(kept_append _ a b).1, (kept_append _ a b).2]; simp
    · exact kept_append U a b

theorem kept_of_packing : ∀ (U : Finset α) (P : List (Finset α)),
    P.Pairwise Disjoint → (∀ L ∈ P, Disjoint L U) → kept U P = P ∧ final U P = U ∪ bigU P
  | U, [], _, _ => by simp [kept, final, bigU]
  | U, L :: P, hp, hU => by
    obtain ⟨hL, hp⟩ := List.pairwise_cons.1 hp
    have hLU : Disjoint L U := hU L List.mem_cons_self
    have h' : ∀ M ∈ P, Disjoint M (U ∪ L) := fun M hM =>
      Finset.disjoint_union_right.2 ⟨hU M (List.mem_cons_of_mem _ hM), (hL M hM).symm⟩
    obtain ⟨ih1, ih2⟩ := kept_of_packing (U ∪ L) P hp h'
    simp only [kept, final, hLU, ↓reduceIte, ih1, ih2, bigU, Finset.union_assoc, true_and]

theorem kept_of_blocked : ∀ (U : Finset α) (r : List (Finset α)),
    (∀ L ∈ r, ¬ Disjoint L U) → kept U r = [] ∧ final U r = U
  | U, [], _ => by simp [kept, final]
  | U, L :: r, h => by
    simp only [kept, final, h L List.mem_cons_self, ↓reduceIte]
    exact kept_of_blocked U r fun M hM => h M (List.mem_cons_of_mem _ hM)

/-- **Theorem 2 (every exact cover is reachable).** Let all curriculum lessons be
nonempty. If `P` is a sub-multiset of the curriculum, pairwise disjoint, with union exactly
`W c`, then some reordering `c'` of the curriculum (namely `P` first, then the rest) makes
the greedy learner keep exactly `P` and end in the same public state. -/
theorem cover_reachable {c P : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty)
    (hP : P <+~ c) (hdis : P.Pairwise Disjoint) (hcov : bigU P = W c) :
    ∃ c', c' ~ c ∧ kept ∅ c' = P ∧ W c' = W c := by
  obtain ⟨l, hlP, hlc⟩ := hP
  obtain ⟨r, hr⟩ := hlc.exists_perm_append
  refine ⟨P ++ r, (hlP.symm.append_right r).trans hr.symm, ?_⟩
  obtain ⟨hk, hf⟩ := kept_of_packing ∅ P hdis (fun L _ => Finset.disjoint_empty_right L)
  rw [Finset.empty_union] at hf
  have hblk : ∀ L ∈ r, ¬ Disjoint L (bigU P) := by
    intro L hL
    have hLc : L ∈ c := hr.symm.subset (List.mem_append_right _ hL)
    rw [hcov]; exact greedy_maximal ∅ c L hLc (hne L hLc)
  obtain ⟨hk', hf'⟩ := kept_of_blocked _ r hblk
  obtain ⟨ha1, ha2⟩ := kept_append ∅ P r
  refine ⟨?_, ?_⟩
  · rw [ha1, hk, hf, hk', List.append_nil]
  · rw [W, ha2, hf, hf', hcov]

/-! ## The key characterisation -/

/-- A valid secret for the public key `(c, w)` (curriculum as a multiset, final state):
a packing `P` that is the kept family of some lived order of `c` ending in `w`. -/
def ValidSecret (c : List (Finset α)) (w : Finset α) (P : List (Finset α)) : Prop :=
  ∃ c', c' ~ c ∧ kept ∅ c' = P ∧ W c' = w

/-- An exact cover of `w` by curriculum lessons (as a sub-multiset of `c`). -/
def ExactCover (c : List (Finset α)) (w : Finset α) (P : List (Finset α)) : Prop :=
  P <+~ c ∧ P.Pairwise Disjoint ∧ bigU P = w

/-- Every valid secret is an exact cover (no hypotheses needed). -/
theorem secret_is_cover {c P : List (Finset α)} {w : Finset α} (h : ValidSecret c w P) :
    ExactCover c w P := by
  obtain ⟨c', hp, hk, hw⟩ := h
  subst hk hw
  exact ⟨(kept_sublist ∅ c').subperm.trans hp.subperm, (kept_packing ∅ c').1, (W_eq c').symm⟩

/-- **Theorem 3 (key characterisation).** For a genuine public key `(c, w)` (all lessons
nonempty and `w` produced by some lived order of `c`), the valid secrets are exactly the
exact covers of `w` by curriculum lessons. -/
theorem secret_iff_cover {c P : List (Finset α)} {w : Finset α} (hne : ∀ L ∈ c, L.Nonempty)
    (hkey : ∃ c0, c0 ~ c ∧ W c0 = w) : ValidSecret c w P ↔ ExactCover c w P := by
  refine ⟨secret_is_cover, fun ⟨hP, hdis, hcov⟩ => ?_⟩
  obtain ⟨c0, h0, hw0⟩ := hkey
  subst hw0
  obtain ⟨c', hp', hk, hw⟩ :=
    cover_reachable (fun L hL => hne L (h0.subset hL)) (hP.trans h0.symm.subperm) hdis hcov
  exact ⟨c', hp'.trans h0, hk, hw⟩

/-- **Plurality.** Any two exact covers of a genuine public key are both valid secrets for
the same public data: the public key does not determine the lived packing. -/
theorem plurality {c P₁ P₂ : List (Finset α)} {w : Finset α} (hne : ∀ L ∈ c, L.Nonempty)
    (hkey : ∃ c0, c0 ~ c ∧ W c0 = w) (h₁ : ExactCover c w P₁) (h₂ : ExactCover c w P₂) :
    ValidSecret c w P₁ ∧ ValidSecret c w P₂ :=
  ⟨(secret_iff_cover hne hkey).2 h₁, (secret_iff_cover hne hkey).2 h₂⟩

/-- A concrete instance on 4 ports: one public key, two distinct lived secrets. -/
theorem plurality_example :
    let c : List (Finset (Fin 4)) := [{0, 1}, {2, 3}, {0, 2}, {1, 3}]
    W c = Finset.univ ∧ ValidSecret c Finset.univ [{0, 1}, {2, 3}] ∧
      ValidSecret c Finset.univ [{0, 2}, {1, 3}] ∧
      ([{0, 1}, {2, 3}] : List (Finset (Fin 4))) ≠ [{0, 2}, {1, 3}] := by
  refine ⟨by decide, ⟨_, List.Perm.refl _, by decide, by decide⟩,
    ⟨[{0, 2}, {1, 3}, {0, 1}, {2, 3}], by decide, by decide, by decide⟩, by decide⟩

/-! ## Necessity of monotonicity: free erase steps make the inverse trivial -/

/-- A step of the non-monotone learner: a guarded write, or an erase (depression/reset)
of a set of ports. -/
inductive Step (α : Type*)
  | write (L : Finset α)
  | erase (S : Finset α)

/-- Non-monotone learner: writes keep the silence guard, erases remove ports. -/
def runR : Finset α → List (Step α) → Finset α
  | U, [] => U
  | U, .write L :: h => runR (if Disjoint L U then U ∪ L else U) h
  | U, .erase S :: h => runR (U \ S) h

/-- The write lessons of a history. -/
def writes : List (Step α) → List (Finset α)
  | [] => []
  | .write L :: h => L :: writes h
  | .erase _ :: h => writes h

/-- A valid secret in the reset model: a history living every curriculum lesson exactly
once (any order, erase steps free) and ending in `w`. -/
def ValidSecretR (c : List (Finset α)) (w : Finset α) (h : List (Step α)) : Prop :=
  writes h ~ c ∧ runR ∅ h = w

/-- The trivial history, computed from public data in linear time: before each lesson,
erase its ports (so it is written); at the end, erase everything outside `w`. -/
def trivialHistory (c : List (Finset α)) (w : Finset α) : List (Step α) :=
  c.flatMap (fun L => [.erase L, .write L]) ++ [.erase (bigU c \ w)]

theorem runR_append : ∀ (U : Finset α) (a b : List (Step α)),
    runR U (a ++ b) = runR (runR U a) b
  | _, [], _ => rfl
  | _, .write _ :: a, b => runR_append _ a b
  | _, .erase _ :: a, b => runR_append _ a b

omit [DecidableEq α] in
theorem writes_append : ∀ (a b : List (Step α)), writes (a ++ b) = writes a ++ writes b
  | [], b => rfl
  | .write L :: a, b => by simp [writes, writes_append a b]
  | .erase S :: a, b => by simp [writes, writes_append a b]

theorem runR_flat : ∀ (U : Finset α) (c : List (Finset α)),
    runR U (c.flatMap (fun L => [.erase L, .write L])) = U ∪ bigU c ∧
      writes (c.flatMap (fun L => [Step.erase L, .write L])) = c
  | U, [] => by simp [runR, writes, bigU]
  | U, L :: c => by
    have hd : Disjoint L (U \ L) := Finset.disjoint_sdiff
    obtain ⟨ih1, ih2⟩ := runR_flat (U ∪ L) c
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, runR, hd, ↓reduceIte,
      Finset.sdiff_union_self_eq_union, ih1, bigU, Finset.union_assoc, writes, ih2, and_self]

/-- **Theorem 4a.** With free erase steps, every `w ⊆ ⋃ c` has the trivial history as a
valid secret: the inverse problem is solved by a fixed linear-time map of public data. -/
theorem reset_trivial_secret (c : List (Finset α)) (w : Finset α) (hw : w ⊆ bigU c) :
    ValidSecretR c w (trivialHistory c w) := by
  obtain ⟨h1, h2⟩ := runR_flat ∅ c
  refine ⟨?_, ?_⟩
  · rw [trivialHistory, writes_append, h2]; simp [writes]
  · rw [trivialHistory, runR_append, h1, Finset.empty_union]
    simp only [runR]
    exact Finset.sdiff_sdiff_eq_self hw

theorem runR_subset : ∀ (U : Finset α) (h : List (Step α)),
    runR U h ⊆ U ∪ bigU (writes h)
  | U, [] => by simp [runR, writes, bigU]
  | U, .write L :: h => by
    intro x hx
    simp only [runR] at hx
    have := runR_subset _ h hx
    split_ifs at this <;>
      simp only [writes, bigU, Finset.mem_union] at this ⊢ <;> tauto
  | U, .erase S :: h => by
    intro x hx
    simp only [runR] at hx
    have := runR_subset _ h hx
    simp only [writes, Finset.mem_union, Finset.mem_sdiff] at this ⊢; tauto

/-- **Theorem 4b.** In the reset model the public states having a secret are exactly the
subsets of `⋃ c`; together with 4a, every public key is trivially invertible. -/
theorem reset_secret_iff (c : List (Finset α)) (w : Finset α) :
    (∃ h, ValidSecretR c w h) ↔ w ⊆ bigU c := by
  refine ⟨fun ⟨h, hp, hw⟩ => ?_, fun hw => ⟨_, reset_trivial_secret c w hw⟩⟩
  subst hw
  have := runR_subset ∅ h
  rwa [Finset.empty_union, bigU_perm hp] at this

/-! ## Necessity of the silence guard: unguarded writes carry no secret -/

/-- Unguarded learner: every lesson writes. -/
def finalU : Finset α → List (Finset α) → Finset α
  | U, [] => U
  | U, L :: c => finalU (U ∪ L) c

theorem finalU_eq : ∀ (U : Finset α) (c : List (Finset α)), finalU U c = U ∪ bigU c
  | U, [] => by simp [finalU, bigU]
  | U, L :: c => by rw [finalU, finalU_eq, bigU, Finset.union_assoc]

/-- **Theorem 5a.** Without the guard the final state is `⋃ c`, whatever the order. -/
theorem unguarded_order_free {c c' : List (Finset α)} (h : c' ~ c) :
    finalU ∅ c' = bigU c := by
  rw [finalU_eq, Finset.empty_union, bigU_perm h]

/-- A "secret" of the unguarded learner: a lived order of `c` ending in `w`. -/
def ValidSecretU (c : List (Finset α)) (w : Finset α) (c' : List (Finset α)) : Prop :=
  c' ~ c ∧ finalU ∅ c' = w

/-- **Theorem 5b.** In the unguarded model a public `(c, w)` has a secret iff `w = ⋃ c`,
and then *every* ordering of `c` (in particular `c` itself) is a secret: the public state
is a function of the public curriculum and the secret carries no information. -/
theorem unguarded_no_secret (c : List (Finset α)) (w : Finset α) :
    ((∃ c', ValidSecretU c w c') ↔ w = bigU c) ∧
      (w = bigU c → ∀ c', c' ~ c → ValidSecretU c w c') := by
  refine ⟨⟨fun ⟨c', hp, hw⟩ => ?_, fun hw => ⟨c, List.Perm.refl c, ?_⟩⟩,
    fun hw c' hp => ⟨hp, ?_⟩⟩
  · rw [← hw, unguarded_order_free hp]
  · rw [unguarded_order_free (List.Perm.refl c), hw]
  · rw [unguarded_order_free hp, hw]

end M2

#print axioms M2.greedy_maximal
#print axioms M2.kept_maximal_packing
#print axioms M2.cover_reachable
#print axioms M2.secret_is_cover
#print axioms M2.secret_iff_cover
#print axioms M2.plurality
#print axioms M2.plurality_example
#print axioms M2.reset_trivial_secret
#print axioms M2.reset_secret_iff
#print axioms M2.unguarded_order_free
#print axioms M2.unguarded_no_secret

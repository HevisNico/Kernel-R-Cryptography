import Plurality
import HardHalf

/-! # The boundary of the dichotomy as a strong-clique condition

One guarded cell, threshold `1`, cap `1` (`HardHalf.oneCell`): a lesson writes iff it is disjoint
from the ports already written (`HardHalf.oneCell_step`, `HardHalf.oneCell_foldl`). The greedy
model is `M2.final` / `M2.W` (`Plurality.lean`).

The *competition graph* of a curriculum `c` has the lessons as vertices and an edge between two
lessons that share a port. Its independent sets are the packings (pairwise disjoint
sub-multisets of `c`), and its maximal independent sets are the maximal packings `MaxPacking`.
For a port `v`, the lessons containing `v` form a clique `C_v`; it is *strong* (`Strong c v`)
when it meets every maximal independent set, i.e. every maximal packing contains a lesson
through `v`.

Statements (all lessons non-empty):

* `lived_iff_maxPacking`: the lived finals are exactly the unions of maximal packings.
* `fixed_iff_strong`: port `v` is written in every final iff `C_v` is strong.
* `determined_iff`: port `v` has the same value in every final iff no lesson contains `v`
  or `C_v` is strong (an empty `C_v` meets no maximal packing, and a non-empty one always meets
  some, so "strong or meets none" is "strong or empty").
* `predictable_iff`: the curriculum has a single final iff `C_v` is strong for every port `v`
  covered by some lesson; `predictable_iff_perfect`: iff every maximal packing covers every
  covered port.
* `not_strong_iff`: `v` is missable iff some packing of lessons avoiding `v` meets every lesson
  through `v` (the certificate of the coNP complement).
* `twoPort_not_strong_iff`: with lessons of at most two ports, `v` is missable iff `{v}` is not a
  lesson and some packing of lessons avoiding `v` covers every other port of a lesson through
  `v` (a matching that saturates `N(v)`: polynomial by maximum-weight matching).
* `gadget_fixed_iff`: for `H` inside `U` and `v ∉ U`, port `v` is fixed in
  `H ++ [{v, u} | u ∈ U]` iff `H` has no exact cover of `U`. With `H` a family of 3-sets
  (`gadget_card_le`: lessons of at most 3 ports) this is the reduction X3C ≤ co-FIXED-PORT.
* `oneCell_fixed_iff_strong`, `oneCell_predictable_iff`, `oneCell_gadget_fixed_iff`: the same
  statements on the native one-cell network.

Not proved here: polynomial running time of the maps, NP-completeness of X3C (Karp), the
polynomiality of maximum-weight matching (Edmonds). -/

set_option linter.unusedSectionVars false

namespace StrongClique

open M2
open scoped List

variable {α : Type*} [DecidableEq α]

/-- A maximal packing of `c`: a pairwise disjoint sub-multiset of the curriculum that meets every
lesson (a maximal independent set of the competition graph, for non-empty lessons). -/
def MaxPacking (c P : List (Finset α)) : Prop :=
  P <+~ c ∧ P.Pairwise Disjoint ∧ ∀ L ∈ c, ¬ Disjoint L (bigU P)

/-- The clique `C_v` of lessons through `v` is strong: it meets every maximal packing. -/
def Strong (c : List (Finset α)) (v : α) : Prop :=
  ∀ P, MaxPacking c P → ∃ L ∈ P, v ∈ L

/-- Port `v` is written in every final of `c`. -/
def Fixed (c : List (Finset α)) (v : α) : Prop := ∀ c', c' ~ c → v ∈ W c'

/-- Port `v` has the same value in every final of `c`. -/
def Determined (c : List (Finset α)) (v : α) : Prop :=
  ∀ c₁ c₂, c₁ ~ c → c₂ ~ c → (v ∈ W c₁ ↔ v ∈ W c₂)

/-- All orders of `c` end in the same final. -/
def Predictable (c : List (Finset α)) : Prop := ∀ c₁ c₂, c₁ ~ c → c₂ ~ c → W c₁ = W c₂

/-! ## Finals are the unions of maximal packings -/

theorem exists_perm_prefix {c P : List (Finset α)} (hP : P <+~ c) : ∃ r, P ++ r ~ c := by
  obtain ⟨l, hlP, hlc⟩ := hP
  obtain ⟨r, hr⟩ := hlc.exists_perm_append
  exact ⟨r, (hlP.symm.append_right r).trans hr.symm⟩

theorem W_packing_append {P : List (Finset α)} (hdis : P.Pairwise Disjoint) (r : List (Finset α)) :
    W (P ++ r) = final (bigU P) r := by
  obtain ⟨-, hf⟩ := kept_of_packing ∅ P hdis (fun L _ => Finset.disjoint_empty_right L)
  rw [Finset.empty_union] at hf
  rw [W, (kept_append ∅ P r).2, hf]

/-- Every maximal packing is the kept family of some order (no hypothesis needed). -/
theorem lived_of_maxPacking {c P : List (Finset α)} (h : MaxPacking c P) :
    ∃ c', c' ~ c ∧ W c' = bigU P := by
  obtain ⟨hP, hdis, hmax⟩ := h
  obtain ⟨r, hr⟩ := exists_perm_prefix hP
  refine ⟨P ++ r, hr, ?_⟩
  rw [W_packing_append hdis]
  exact (kept_of_blocked _ r fun L hL => hmax L (hr.subset (List.mem_append_right _ hL))).2

/-- Every order keeps a maximal packing. -/
theorem maxPacking_of_perm {c c' : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty) (hp : c' ~ c) :
    MaxPacking c (kept ∅ c') ∧ bigU (kept ∅ c') = W c' := by
  obtain ⟨hs, hdis, hU, hmax⟩ := kept_maximal_packing c'
  refine ⟨⟨hs.subperm.trans hp.subperm, hdis, fun L hL => ?_⟩, hU⟩
  rw [hU]
  exact hmax L (hp.symm.subset hL) (hne L hL)

/-- **Finals = unions of maximal independent sets of the competition graph.** -/
theorem lived_iff_maxPacking {c : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty) (w : Finset α) :
    HardHalf.Lived c w ↔ ∃ P, MaxPacking c P ∧ bigU P = w := by
  constructor
  · rintro ⟨c', hp, rfl⟩
    exact ⟨_, maxPacking_of_perm hne hp⟩
  · rintro ⟨P, hP, rfl⟩
    exact lived_of_maxPacking hP

/-! ## Fixed port = strong clique -/

/-- **A port is written in every final iff its clique is strong.** -/
theorem fixed_iff_strong {c : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty) (v : α) :
    Fixed c v ↔ Strong c v := by
  constructor
  · intro hf P hP
    obtain ⟨c', hp, hw⟩ := lived_of_maxPacking hP
    have := hf c' hp
    rw [hw] at this
    exact mem_bigU.1 this
  · intro hs c' hp
    obtain ⟨hP, hU⟩ := maxPacking_of_perm hne hp
    rw [← hU]
    exact mem_bigU.2 (hs _ hP)

theorem W_subset_bigU (c : List (Finset α)) : W c ⊆ bigU c := by
  intro x hx
  rw [W_eq] at hx
  obtain ⟨L, hL, hxL⟩ := mem_bigU.1 hx
  exact mem_bigU.2 ⟨L, (kept_sublist ∅ c).subset hL, hxL⟩

theorem exists_perm_mem {c : List (Finset α)} {L : Finset α} {v : α} (hL : L ∈ c) (hv : v ∈ L) :
    ∃ c', c' ~ c ∧ v ∈ W c' := by
  refine ⟨L :: c.erase L, (List.perm_cons_erase hL).symm, ?_⟩
  have : W (L :: c.erase L) = final (∅ ∪ L) (c.erase L) := by
    simp [W, final]
  rw [this]
  exact subset_final _ _ (by simpa using hv)

/-- **Exact statement for one port.** Port `v` has the same value in every final iff no lesson
contains `v` (then it is never written) or `C_v` is strong (then it is always written). -/
theorem determined_iff {c : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty) (v : α) :
    Determined c v ↔ (∀ L ∈ c, v ∉ L) ∨ Strong c v := by
  constructor
  · intro hd
    by_cases h : ∀ L ∈ c, v ∉ L
    · exact Or.inl h
    · push Not at h
      obtain ⟨L, hL, hv⟩ := h
      obtain ⟨c'', hp'', hw''⟩ := exists_perm_mem hL hv
      refine Or.inr ((fixed_iff_strong hne v).1 fun c' hp => (hd c'' c' hp'' hp).1 hw'')
  · rintro (h | h) c₁ c₂ h₁ h₂
    · have hn : ∀ c', c' ~ c → v ∉ W c' := fun c' hp hv => by
        obtain ⟨L, hL, hvL⟩ := mem_bigU.1 (W_subset_bigU c' hv)
        exact h L (hp.subset hL) hvL
      exact iff_of_false (hn c₁ h₁) (hn c₂ h₂)
    · have hf := (fixed_iff_strong hne v).2 h
      exact iff_of_true (hf c₁ h₁) (hf c₂ h₂)

/-- **Single final = every covered port has a strong clique.** -/
theorem predictable_iff {c : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty) :
    Predictable c ↔ ∀ v, (∃ L ∈ c, v ∈ L) → Strong c v := by
  constructor
  · rintro hp v ⟨L, hL, hv⟩
    have hd : Determined c v := fun c₁ c₂ h₁ h₂ => by rw [hp c₁ c₂ h₁ h₂]
    rcases (determined_iff hne v).1 hd with h | h
    · exact absurd hv (h L hL)
    · exact h
  · intro hs c₁ c₂ h₁ h₂
    ext v
    have hd : Determined c v := by
      rw [determined_iff hne]
      by_cases h : ∃ L ∈ c, v ∈ L
      · exact Or.inr (hs v h)
      · push Not at h
        exact Or.inl h
    exact hd c₁ c₂ h₁ h₂

/-- **Single final = every maximal packing is perfect** (covers every covered port). -/
theorem predictable_iff_perfect {c : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty) :
    Predictable c ↔ ∀ P, MaxPacking c P → bigU P = bigU c := by
  rw [predictable_iff hne]
  constructor
  · intro hs P hP
    ext x
    constructor
    · intro hx
      obtain ⟨L, hL, hxL⟩ := mem_bigU.1 hx
      exact mem_bigU.2 ⟨L, hP.1.subset hL, hxL⟩
    · intro hx
      exact mem_bigU.2 (hs x (mem_bigU.1 hx) P hP)
  · rintro hperf v hv P hP
    have : v ∈ bigU P := by rw [hperf P hP]; exact mem_bigU.2 hv
    exact mem_bigU.1 this

/-! ## The certificate of a missable port -/

/-- **Missable port.** `C_v` is not strong iff some packing of lessons avoiding `v` meets every
lesson through `v`. -/
theorem not_strong_iff {c : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty) (v : α) :
    ¬ Strong c v ↔ ∃ Q, Q <+~ c ∧ Q.Pairwise Disjoint ∧ (∀ L ∈ Q, v ∉ L) ∧
      ∀ L ∈ c, v ∈ L → ¬ Disjoint L (bigU Q) := by
  constructor
  · intro hs
    simp only [Strong, not_forall, not_exists, not_and, exists_prop] at hs
    obtain ⟨P, ⟨hP, hdis, hmax⟩, hav⟩ := hs
    exact ⟨P, hP, hdis, hav, fun L hL _ => hmax L hL⟩
  · rintro ⟨Q, hQ, hdis, hav, hhit⟩ hs
    obtain ⟨r, hr⟩ := exists_perm_prefix hQ
    have hv := (fixed_iff_strong hne v).2 hs _ hr
    rw [W_packing_append hdis, final_eq] at hv
    rcases Finset.mem_union.1 hv with h | h
    · obtain ⟨L, hL, hvL⟩ := mem_bigU.1 h
      exact hav L hL hvL
    · obtain ⟨L, hL, hvL⟩ := mem_bigU.1 h
      have hLc : L ∈ c := hr.subset (List.mem_append_right _ ((kept_sublist _ r).subset hL))
      exact hhit L hLc hvL ((kept_packing _ r).2 L hL)

/-- **Two-port lessons: missability is a matching-saturation question.** If every lesson has at
most two ports, `v` is missable iff `{v}` is not a lesson and some packing of lessons avoiding
`v` covers the other port of every lesson through `v`. -/
theorem twoPort_not_strong_iff {c : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty)
    (h2 : ∀ L ∈ c, L.card ≤ 2) (v : α) :
    ¬ Strong c v ↔ ({v} : Finset α) ∉ c ∧ ∃ Q, Q <+~ c ∧ Q.Pairwise Disjoint ∧
      (∀ L ∈ Q, v ∉ L) ∧ ∀ L ∈ c, v ∈ L → L.erase v ⊆ bigU Q := by
  rw [not_strong_iff hne]
  have hvQ : ∀ Q : List (Finset α), (∀ L ∈ Q, v ∉ L) → v ∉ bigU Q := fun Q hav h => by
    obtain ⟨L, hL, hvL⟩ := mem_bigU.1 h
    exact hav L hL hvL
  constructor
  · rintro ⟨Q, hQ, hdis, hav, hhit⟩
    refine ⟨fun hs => ?_, Q, hQ, hdis, hav, fun L hL hvL => ?_⟩
    · obtain ⟨x, hx, hxQ⟩ := Finset.not_disjoint_iff.1 (hhit _ hs (Finset.mem_singleton_self v))
      rw [Finset.mem_singleton] at hx
      subst hx
      exact hvQ Q hav hxQ
    · obtain ⟨x, hx, hxQ⟩ := Finset.not_disjoint_iff.1 (hhit L hL hvL)
      have hxv : x ≠ v := fun h => hvQ Q hav (h ▸ hxQ)
      have hxe : x ∈ L.erase v := Finset.mem_erase.2 ⟨hxv, hx⟩
      have hc : (L.erase v).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hvL]; have := h2 L hL; omega
      intro y hy
      rw [Finset.card_le_one] at hc
      rw [hc y hy x hxe]
      exact hxQ
  · rintro ⟨hs, Q, hQ, hdis, hav, hcov⟩
    refine ⟨Q, hQ, hdis, hav, fun L hL hvL => ?_⟩
    have hne' : (L.erase v).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      apply hs
      have : L = {v} := by
        ext y
        constructor
        · intro hy
          by_contra hyv
          have : y ∈ L.erase v := Finset.mem_erase.2 ⟨by simpa using hyv, hy⟩
          rw [he] at this
          simp at this
        · intro hy
          rw [Finset.mem_singleton] at hy
          exact hy ▸ hvL
      exact this ▸ hL
    obtain ⟨x, hx⟩ := hne'
    exact Finset.not_disjoint_iff.2 ⟨x, Finset.mem_of_mem_erase hx, hcov L hL hvL hx⟩

/-! ## FIXED-PORT is coNP-hard with lessons of at most three ports -/

/-- The X3C gadget: the family `H` plus one pair `{v, u}` for each `u ∈ U`. -/
noncomputable def gadget (H : List (Finset α)) (U : Finset α) (v : α) : List (Finset α) :=
  H ++ U.toList.map fun u => ({v, u} : Finset α)

theorem mem_gadget {H : List (Finset α)} {U : Finset α} {v : α} {L : Finset α} :
    L ∈ gadget H U v ↔ L ∈ H ∨ ∃ u ∈ U, L = {v, u} := by
  simp only [gadget, List.mem_append, List.mem_map, Finset.mem_toList]
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, rfl⟩

/-- The gadget's lessons have at most three ports when `H` has. -/
theorem gadget_card_le {H : List (Finset α)} {U : Finset α} {v : α}
    (h3 : ∀ L ∈ H, L.card ≤ 3) : ∀ L ∈ gadget H U v, L.card ≤ 3 := by
  intro L hL
  rcases mem_gadget.1 hL with h | ⟨u, -, rfl⟩
  · exact h3 L h
  · exact (Finset.card_le_two).trans (by omega)

theorem gadget_nonempty {H : List (Finset α)} {U : Finset α} {v : α}
    (hne : ∀ L ∈ H, L.Nonempty) : ∀ L ∈ gadget H U v, L.Nonempty := by
  intro L hL
  rcases mem_gadget.1 hL with h | ⟨u, -, rfl⟩
  · exact hne L h
  · exact ⟨v, Finset.mem_insert_self v _⟩

theorem subperm_of_append {Q a b : List (Finset α)} (h : Q <+~ a ++ b) (hb : ∀ L ∈ Q, L ∉ b) :
    Q <+~ a := by
  rw [List.subperm_ext_iff] at h ⊢
  intro L hL
  have := h L hL
  rwa [List.count_append, List.count_eq_zero_of_not_mem (hb L hL), Nat.add_zero] at this

/-- **X3C ≤ co-FIXED-PORT.** For non-empty `H` inside `U` and `v ∉ U`, port `v` is written in
every final of `gadget H U v` iff `H` has no exact cover of `U`. -/
theorem gadget_fixed_iff {H : List (Finset α)} {U : Finset α} {v : α}
    (hne : ∀ L ∈ H, L.Nonempty) (hsub : ∀ L ∈ H, L ⊆ U) (hv : v ∉ U) :
    Fixed (gadget H U v) v ↔ ¬ ∃ P, ExactCover H U P := by
  rw [fixed_iff_strong (gadget_nonempty hne), ← not_iff_not, not_not,
    not_strong_iff (gadget_nonempty hne)]
  constructor
  · rintro ⟨Q, hQ, hdis, hav, hhit⟩
    have hQH : Q <+~ H := by
      refine subperm_of_append hQ fun L hL hb => ?_
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hb
      exact hav _ hL (Finset.mem_insert_self v _)
    refine ⟨Q, hQH, hdis, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨L, hL, hxL⟩ := mem_bigU.1 hx
      exact hsub L (hQH.subset hL) hxL
    · intro hx
      obtain ⟨y, hy, hyQ⟩ := Finset.not_disjoint_iff.1
        (hhit {v, x} (mem_gadget.2 (Or.inr ⟨x, hx, rfl⟩)) (Finset.mem_insert_self v _))
      rcases Finset.mem_insert.1 hy with rfl | hy
      · obtain ⟨L, hL, hvL⟩ := mem_bigU.1 hyQ
        exact absurd hvL (hav L hL)
      · rw [Finset.mem_singleton] at hy
        exact hy ▸ hyQ
  · rintro ⟨P, hP, hdis, hcov⟩
    refine ⟨P, hP.trans (List.sublist_append_left H _).subperm, hdis,
      fun L hL hvL => hv (hsub L (hP.subset hL) hvL), fun L hL hvL => ?_⟩
    rcases mem_gadget.1 hL with h | ⟨u, hu, rfl⟩
    · exact absurd (hsub L h hvL) hv
    · rw [hcov]
      exact Finset.not_disjoint_iff.2 ⟨u, by simp, hu⟩

end StrongClique

/-! ## On the native one-cell network -/

namespace StrongClique

open M2 HardHalf OrderNecessity
open scoped List

variable {α : Type} [Fintype α] [DecidableEq α]

theorem oneCell_run (c : List (Finset α)) :
    c.foldl (fun g L => (oneCell α).step g L) (fun _ => 0) = ind (W c) := by
  have z : (fun _ => 0 : State α) = ind ∅ := by funext p; simp [ind]
  rw [z, oneCell_foldl]
  rfl

/-- **Fixed port = strong clique, on the cell.** -/
theorem oneCell_fixed_iff_strong {c : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty) (v : α) :
    (∀ c', c' ~ c → c'.foldl (fun g L => (oneCell α).step g L) (fun _ => 0) v = 1) ↔
      Strong c v := by
  rw [← fixed_iff_strong hne]
  refine forall_congr' fun c' => imp_congr_right fun _ => ?_
  rw [oneCell_run]
  by_cases h : v ∈ W c' <;> simp [ind, h]

/-- **Single final = strong cliques, on the cell.** -/
theorem oneCell_predictable_iff {c : List (Finset α)} (hne : ∀ L ∈ c, L.Nonempty) :
    (∀ c₁ c₂, c₁ ~ c → c₂ ~ c →
        c₁.foldl (fun g L => (oneCell α).step g L) (fun _ => 0) =
          c₂.foldl (fun g L => (oneCell α).step g L) (fun _ => 0)) ↔
      ∀ v, (∃ L ∈ c, v ∈ L) → Strong c v := by
  rw [← predictable_iff hne]
  refine forall_congr' fun c₁ => forall_congr' fun c₂ => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [oneCell_run, oneCell_run]
  exact ⟨ind_inj, fun h => h ▸ rfl⟩

/-- **coNP-hardness of one bit, on the cell.** -/
theorem oneCell_gadget_fixed_iff {H : List (Finset α)} {U : Finset α} {v : α}
    (hne : ∀ L ∈ H, L.Nonempty) (hsub : ∀ L ∈ H, L ⊆ U) (hv : v ∉ U) :
    (∀ c', c' ~ gadget H U v →
        c'.foldl (fun g L => (oneCell α).step g L) (fun _ => 0) v = 1) ↔
      ¬ ∃ P, ExactCover H U P := by
  rw [oneCell_fixed_iff_strong (gadget_nonempty hne), ← fixed_iff_strong (gadget_nonempty hne)]
  exact gadget_fixed_iff hne hsub hv

end StrongClique

import ArrowPair

/-! # The forest criterion and the girth corollary

Model of `Plurality.lean` and `ArrowPair.lean` (namespace `M2`): ports form a type `α`, lessons
are `Finset α`, a family or curriculum is a `List (Finset α)`, and a packing is a sub-multiset
`P <+~ c` whose lessons are pairwise disjoint, with union `bigU P`. `Covered c S` says that some
packing union contains the port set `S`.

This file proves the paper step of `../last-gate/README.md` §6 behind depth `Ω(log n)` for the
arrow-of-time pair of a curriculum of large Berge girth.

* `Peelable F`: the family `F` can be built lesson by lesson so that each new lesson meets the
  union of the earlier ones in at most one port. This is the formal notion of a Berge-acyclic
  family used here (see the docstring of `Peelable` for the equivalence with "the incidence graph
  is a forest").
* `deg F p`: the number of lessons of `F` (with multiplicity) that contain the port `p`.

Main results
1. `forest_cover`, `covered_of_peelable` : **forest criterion.** If `F` is peelable and every port
   of `S` has degree at least 2 in `F`, some packing `P <+ F` covers `S`. In particular
   `Covered c S` whenever `F <+~ c`.
2. `covered_of_girth`, `depth_gt_of_girth`, `div_lt_depth_of_girth` : **girth corollary.** If every
   sub-family of `c` with at most `g` lessons is peelable in some order (`AcyclicUpTo c g`), every
   port has degree at least 2 and at most `d` in `c`, then every set of `k` ports with `d k ≤ g` is
   covered. Hence every decision tree separating the arrow-of-time pair has depth `> ⌊g / d⌋`.
   (With Berge girth `g₀`, take `g = g₀ - 1`: depth `≥ ⌊(g₀ - 1) / d⌋ + 1`.)
3. Examples, checked `by decide`: a path of 3 lessons on 7 ports covers its 2 middle ports; in
   the triangle every port has degree 2 and the 3 ports are not covered, so acyclicity is needed.

Not formalised: the incidence graph itself and the equivalence of `Peelable` (in some order)
with "the incidence graph is a forest" (argued in the docstring of `Peelable`), and the
probabilistic statement that random regular curricula have large girth.
-/

namespace M2

open scoped List
open Finset

variable {α : Type*} [DecidableEq α]

/-! ## Peelable families and degrees -/

/-- **Peelable family** (Berge-acyclic family, given by a construction order). The head `L` of
`L :: F` is the last lesson added: it meets the union of the earlier lessons `F` in at most one
port.

Why this captures "the incidence graph is a forest". The incidence graph of a family is the
bipartite graph on ports and lessons with an edge `p — L` when `p ∈ L`.

* A peelable family has a forest as incidence graph: adding the lesson `L` adds a vertex `L`
  joined to at most one old port (the one in `L ∩ bigU F`) and to new ports, which lie in no
  earlier lesson and so are leaves. A star attached at one point at most closes no cycle.
* Conversely, if the incidence graph is a forest, root each tree at a port (at its lesson, for a
  tree with no port) and list the lessons breadth-first. A lesson `L` is adjacent only to its
  parent port and its child ports. A child port `q` of `L` lies in no earlier lesson: the other
  neighbours of `q` are its children, which are deeper than `L` and so are listed later. Distinct
  trees share no port. So `L` meets the earlier lessons at most in its parent port, and reversing
  the list (the last lesson listed becomes the head) gives a peelable family.

In particular two lessons of a peelable family share at most one port, and a lesson with at least
two ports occurs at most once. -/
inductive Peelable : List (Finset α) → Prop
  | nil : Peelable []
  | cons {L : Finset α} {F : List (Finset α)} :
      Peelable F → (L ∩ bigU F).card ≤ 1 → Peelable (L :: F)

/-- The degree of a port in a family: the number of its lessons (with multiplicity) containing
the port. -/
def deg (F : List (Finset α)) (p : α) : ℕ := F.countP (fun L => p ∈ L)

@[simp] theorem deg_nil (p : α) : deg ([] : List (Finset α)) p = 0 := rfl

theorem deg_cons (L : Finset α) (F : List (Finset α)) (p : α) :
    deg (L :: F) p = deg F p + if p ∈ L then 1 else 0 := by
  simp [deg, List.countP_cons]

/-- A port has positive degree iff it lies in the union of the family. -/
theorem deg_pos_iff {F : List (Finset α)} {p : α} : 0 < deg F p ↔ p ∈ bigU F := by
  rw [deg, List.countP_pos_iff, mem_bigU]
  simp

/-- The degree does not depend on the order of the lessons. -/
theorem deg_perm {F F' : List (Finset α)} (h : F ~ F') (p : α) : deg F p = deg F' p :=
  h.countP_eq _

/-- Keeping every lesson that contains `p` keeps the degree of `p`. -/
theorem deg_filter_of {q : Finset α → Bool} {p : α} :
    ∀ {F : List (Finset α)}, (∀ L ∈ F, p ∈ L → q L = true) → deg (F.filter q) p = deg F p
  | [], _ => rfl
  | L :: F, h => by
    have ih := deg_filter_of (F := F) fun M hM => h M (List.mem_cons_of_mem L hM)
    by_cases hq : q L = true
    · rw [List.filter_cons_of_pos hq, deg_cons, deg_cons, ih]
    · have hpL : p ∉ L := fun hpL => hq (h L List.mem_cons_self hpL)
      rw [List.filter_cons_of_neg hq, deg_cons, ih, ite_eq_right hpL, Nat.add_zero]

/-! ## The forest criterion -/

/-- **Forest criterion.** If the family `F` is peelable and every port of `S` lies in at least
two lessons of `F`, some packing `P <+ F` covers `S`.

Induction on the construction: peel the head `L` of `L :: F`. The ports of `S` that keep degree
at least 2 in `F` form `S'`; by induction a packing `P' <+ F` covers `S'`. If `P'` already covers
`S`, keep it. Otherwise some port `q ∈ S` is missed by `P'`; then `q ∉ S'`, so `q` lies in `L` and
in exactly one lesson of `F`, hence `q ∈ L ∩ bigU F`. Take `L :: P'`.
* It covers `S`: a port of `S` outside `S'` lost a lesson when `L` was peeled, so it lies in `L`.
* It is a packing: a port `x` of `L` in a lesson of `P'` lies in `L ∩ bigU F`, which has at most
  one element and contains `q`, so `x = q`; but `q` is missed by `P'`. -/
theorem forest_cover : ∀ {F : List (Finset α)}, Peelable F → ∀ {S : Finset α},
    (∀ p ∈ S, 2 ≤ deg F p) → ∃ P, P <+ F ∧ P.Pairwise Disjoint ∧ S ⊆ bigU P
  | _, Peelable.nil, S, hS => by
    refine ⟨[], List.Sublist.slnil, List.Pairwise.nil, fun p hp => ?_⟩
    have := hS p hp
    rw [deg_nil] at this
    omega
  | _, @Peelable.cons _ _ L F hF hcard, S, hS => by
    obtain ⟨P', hP'F, hdP', hS'⟩ := forest_cover hF (S := S.filter fun p => 2 ≤ deg F p)
      fun p hp => (Finset.mem_filter.1 hp).2
    -- a port of `S` of degree at most 1 in `F` lies in `L`
    have hlost : ∀ p ∈ S, ¬ 2 ≤ deg F p → p ∈ L := by
      intro p hp hp2
      have h := hS p hp
      rw [deg_cons] at h
      by_contra hpL
      rw [ite_eq_right hpL] at h
      omega
    by_cases hcov : S ⊆ bigU P'
    · exact ⟨P', hP'F.cons L, hdP', hcov⟩
    · obtain ⟨q, hqS, hqP'⟩ := Finset.not_subset.1 hcov
      have hq2 : ¬ 2 ≤ deg F q := fun hq2 => hqP' (hS' (Finset.mem_filter.2 ⟨hqS, hq2⟩))
      have hqL : q ∈ L := hlost q hqS hq2
      have hqF : q ∈ bigU F := by
        have h := hS q hqS
        rw [deg_cons, ite_eq_left hqL] at h
        exact deg_pos_iff.1 (by omega)
      have hq : q ∈ L ∩ bigU F := Finset.mem_inter.2 ⟨hqL, hqF⟩
      refine ⟨L :: P', hP'F.cons_cons L, List.pairwise_cons.2 ⟨fun M hM => ?_, hdP'⟩, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hxL hxM
        have hxF : x ∈ bigU F := subset_bigU (hP'F.subset hM) hxM
        have hxq : x = q :=
          Finset.card_le_one.1 hcard x (Finset.mem_inter.2 ⟨hxL, hxF⟩) q hq
        exact hqP' (hxq ▸ subset_bigU hM hxM)
      · intro p hp
        show p ∈ L ∪ bigU P'
        by_cases hp2 : 2 ≤ deg F p
        · exact Finset.mem_union_right _ (hS' (Finset.mem_filter.2 ⟨hp, hp2⟩))
        · exact Finset.mem_union_left _ (hlost p hp hp2)

/-- **Forest criterion, for a curriculum.** If a sub-multiset `F` of the curriculum `c` is
peelable and every port of `S` lies in at least two lessons of `F`, then `S` lies inside some
packing union of `c`. -/
theorem covered_of_peelable {c F : List (Finset α)} {S : Finset α} (hFc : F <+~ c)
    (hF : Peelable F) (hS : ∀ p ∈ S, 2 ≤ deg F p) : Covered c S := by
  obtain ⟨P, hPF, hdP, hSP⟩ := forest_cover hF hS
  exact ⟨P, hPF.subperm.trans hFc, hdP, hSP⟩

/-- The forest criterion is insensitive to the order of the family: it is enough that some
reordering of `F` is peelable. -/
theorem covered_of_perm_peelable {c F F' : List (Finset α)} {S : Finset α} (hFc : F <+~ c)
    (hF' : F' ~ F) (hpeel : Peelable F') (hS : ∀ p ∈ S, 2 ≤ deg F p) : Covered c S :=
  covered_of_peelable (hF'.subperm.trans hFc) hpeel fun p hp => (deg_perm hF' p).symm ▸ hS p hp

/-! ## The girth corollary -/

/-- **Local acyclicity.** Every sub-family of `c` with at most `g` lessons is peelable in some
order. For a curriculum of Berge girth `g₀` (no Berge cycle on fewer than `g₀` lessons) this holds
with `g = g₀ - 1`. The definition quantifies over sublists; `acyclicUpTo_iff_subperm` shows that
quantifying over sub-multisets gives the same notion. -/
def AcyclicUpTo (c : List (Finset α)) (g : ℕ) : Prop :=
  ∀ F, F <+ c → F.length ≤ g → ∃ F', F' ~ F ∧ Peelable F'

/-- `AcyclicUpTo` with sub-multisets in place of sublists. -/
theorem acyclicUpTo_iff_subperm {c : List (Finset α)} {g : ℕ} :
    AcyclicUpTo c g ↔ ∀ F, F <+~ c → F.length ≤ g → ∃ F', F' ~ F ∧ Peelable F' := by
  constructor
  · rintro h F ⟨F₀, hF₀F, hF₀c⟩ hlen
    obtain ⟨F', hF'F₀, hpeel⟩ := h F₀ hF₀c (hF₀F.length_eq ▸ hlen)
    exact ⟨F', hF'F₀.trans hF₀F, hpeel⟩
  · exact fun h F hF hlen => h F hF.subperm hlen

/-- The lessons of `c` meeting `S` are at most `∑_{p ∈ S} deg c p` (a lesson meeting `S` is
counted once on the left and at least once on the right). -/
theorem length_filter_meets_le (S : Finset α) :
    ∀ c : List (Finset α), (c.filter fun L => (L ∩ S).Nonempty).length ≤ ∑ p ∈ S, deg c p
  | [] => by simp
  | L :: c => by
    have ih := length_filter_meets_le S c
    have hsum : ∑ p ∈ S, deg (L :: c) p = ∑ p ∈ S, deg c p + (L ∩ S).card := by
      simp only [deg_cons, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      congr 2
      ext x
      simp [and_comm]
    rw [hsum]
    by_cases hL : (L ∩ S).Nonempty
    · rw [List.filter_cons_of_pos (p := fun L => decide (L ∩ S).Nonempty) (decide_eq_true hL),
        List.length_cons]
      have := Finset.card_pos.2 hL
      omega
    · rw [List.filter_cons_of_neg (p := fun L => decide (L ∩ S).Nonempty)
        (fun h => hL (of_decide_eq_true h))]
      omega

/-- **Girth corollary.** Let every sub-family of `c` with at most `g` lessons be peelable in some
order, and let every port of `S` lie in at least 2 and at most `d` lessons of `c`. If `d |S| ≤ g`,
then `S` lies inside some packing union of `c`.

Take `F` = the lessons of `c` meeting `S` (a sublist of `c`). It has at most `∑_{p∈S} deg c p ≤
d |S| ≤ g` lessons, so some reordering of it is peelable, and each port of `S` keeps all its
lessons, hence degree at least 2. Apply the forest criterion. -/
theorem covered_of_girth {c : List (Finset α)} {g d : ℕ} {S : Finset α}
    (hgirth : AcyclicUpTo c g) (hmin : ∀ p ∈ S, 2 ≤ deg c p) (hmax : ∀ p ∈ S, deg c p ≤ d)
    (hS : d * S.card ≤ g) : Covered c S := by
  set F := c.filter fun L => (L ∩ S).Nonempty with hFdef
  have hFc : F <+ c := List.filter_sublist
  have hlen : F.length ≤ g := by
    calc F.length ≤ ∑ p ∈ S, deg c p := length_filter_meets_le S c
      _ ≤ S.card • d := Finset.sum_le_card_nsmul _ _ _ hmax
      _ = d * S.card := by rw [smul_eq_mul, Nat.mul_comm]
      _ ≤ g := hS
  obtain ⟨F', hF'F, hpeel⟩ := hgirth F hFc hlen
  refine covered_of_perm_peelable hFc.subperm hF'F hpeel fun p hp => ?_
  rw [hFdef, deg_filter_of fun L _ hpL =>
    decide_eq_true ⟨p, Finset.mem_inter.2 ⟨hpL, hp⟩⟩]
  exact hmin p hp

/-- **Girth corollary, uncovered sets are large.** Under the same hypotheses for every port, a set
of ports lying in no packing union has more than `⌊g / d⌋` ports. -/
theorem div_lt_card_of_not_covered {c : List (Finset α)} {g d : ℕ} {S : Finset α}
    (hgirth : AcyclicUpTo c g) (hmin : ∀ p, 2 ≤ deg c p) (hmax : ∀ p, deg c p ≤ d)
    (hS : ¬ Covered c S) : g / d < S.card := by
  by_contra hle
  refine hS (covered_of_girth hgirth (fun p _ => hmin p) (fun p _ => hmax p) ?_)
  calc d * S.card ≤ d * (g / d) := Nat.mul_le_mul_left d (Nat.le_of_not_lt hle)
    _ ≤ g := Nat.mul_div_le g d

/-- **Girth corollary, decision trees.** If every sub-family of `c` with at most `g` lessons is
peelable in some order and every port lies in at least 2 and at most `d` lessons of `c`, every
decision tree separating the arrow-of-time pair has depth greater than every `k` with `d k ≤ g`. -/
theorem depth_gt_of_girth [Fintype α] {T : DTree α} {c : List (Finset α)} {g d k : ℕ}
    (hgirth : AcyclicUpTo c g) (hmin : ∀ p, 2 ≤ deg c p) (hmax : ∀ p, deg c p ≤ d)
    (hk : d * k ≤ g) (hT : Separates T c) : k < T.depth :=
  depth_gt_of_covered (fun _ hS => covered_of_girth hgirth (fun p _ => hmin p)
    (fun p _ => hmax p) ((Nat.mul_le_mul_left d hS).trans hk)) hT

/-- **Girth corollary, decision trees, with `⌊g / d⌋`.** Under the same hypotheses every decision
tree separating the arrow-of-time pair has depth greater than `⌊g / d⌋`. -/
theorem div_lt_depth_of_girth [Fintype α] {T : DTree α} {c : List (Finset α)} {g d : ℕ}
    (hgirth : AcyclicUpTo c g) (hmin : ∀ p, 2 ≤ deg c p) (hmax : ∀ p, deg c p ≤ d)
    (hT : Separates T c) : g / d < T.depth :=
  depth_gt_of_girth hgirth hmin hmax (Nat.mul_div_le g d) hT

/-! ## Example -/

/-- A path of 3 lessons on 7 ports, `{0,1,2} — {2,3,4} — {4,5,6}`, built from the left (the head
is the last lesson added). Its two middle ports have degree 2, so they lie in one packing union
(here that of `{0,1,2}` and `{4,5,6}`). -/
example : Covered ([{4, 5, 6}, {2, 3, 4}, {0, 1, 2}] : List (Finset (Fin 7))) {2, 4} :=
  covered_of_peelable (List.Subperm.refl _)
    (Peelable.cons (Peelable.cons (Peelable.cons Peelable.nil (by decide)) (by decide))
      (by decide))
    (by decide)

/-- The acyclicity hypothesis cannot be dropped: in the triangle `{0,1}, {1,2}, {0,2}` every port
has degree 2, but no packing union contains all three ports (the all-ones `ZMod 2` certificate of
`ArrowPair.lean`). -/
example : (∀ p : Fin 3, 2 ≤ deg ([{0, 1}, {1, 2}, {0, 2}] : List (Finset (Fin 3))) p) ∧
    ¬ Covered ([{0, 1}, {1, 2}, {0, 2}] : List (Finset (Fin 3))) univ :=
  ⟨by decide, fun ⟨P, hP, hdP, hU⟩ =>
    no_exactCover_of_linear (a := fun _ => (1 : ZMod 2)) (by decide) (by decide)
      ⟨P, hP, hdP, Finset.eq_univ_of_forall fun x => hU (Finset.mem_univ x)⟩⟩

end M2

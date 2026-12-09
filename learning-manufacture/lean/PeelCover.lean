import ForestCover

/-! # Peel cover: small port sets of an expanding curriculum are covered (round 8)

Model of `Plurality.lean`, `ArrowPair.lean` and `ForestCover.lean` (namespace `M2`): ports form a
type `α`, lessons are `Finset α`, a curriculum `c` is a `List (Finset α)`, a packing is a
sub-multiset `P <+~ c` whose lessons are pairwise disjoint, `Covered c S` says that some packing
union contains `S`, and `deg c p` counts the lessons of `c` through `p`. The curriculum is
assumed to have no repeated lesson (`c.Nodup`), so that families of lessons are `Finset`s of
`c.toFinset`, and its lessons have at most 3 ports (the 3-uniform case is included).

* `Expands74 c s`: every nonempty family `X` of at most `s` lessons of `c` has
  `7 |X| < 4 |N(X)|`, where `N(X) = X.biUnion id`.
* `MinObstruction c G`: `G` is not covered but every `G.erase u` (`u ∈ G`) is.
* For a family `C` and a port set `G`: `meeting C G = F` (lessons meeting `G`),
  `meetingOne C G = F₁` (meeting `G` once), `meetingTwo C G = F₂` (at least twice),
  `fdeg C u = a(u)` (lessons of `C` through `u`), `lessonNbhd X = N(X)`.
* `PeelBlocked C G`: every `F₁` lesson has a port outside `G` lying in another `F` lesson.

Main results
1. `covered_of_peel` : **peel step.** If the packing `P` covers `G.erase u`, `u` is outside the
   lessons of `P` meeting `G.erase u`, and some lesson `L ∋ u` has `L.erase u` disjoint from
   every lesson meeting `G.erase u`, then `[L] ++` (those lessons of `P`) covers `G`.
   `exists_minObstruction`, `MinObstruction.peelBlocked` : every non-covered set contains a
   minimal obstruction, and in a minimal obstruction the peel is blocked.
2. **Key Lemma**, for any family `C` of lessons with at most 3 ports and blocked peel:
   (i) `sum_card_inter_meeting` : `∑_{L ∈ F} |L ∩ G| = ∑_{u ∈ G} a(u)`;
   (ii) `outside_bound` : `2 |N(F) \ G| + |F₁| + 2 ∑ a(u) ≤ 6 |F|`;
   (iii) `key_lemma` : `4 |N(F)| + ∑ a(u) + |F₂| ≤ 7 |F| + 4 |G|`;
   (iv) `key_lemma_expanding` : if `7 |F| < 4 |N(F)|`, then `∑ a(u) + |F₂| < 4 |G|`.
3. `covered_of_expanding` : **Lemma 5.** With `Expands74 c s`, `4 ≤ deg c p ≤ Δ` on `S` and
   `Δ |S| ≤ s`, the set `S` is covered. `covered_of_expanding_sum` : the same under the sum
   condition `4 |G| ≤ ∑_{u ∈ G} a(u) + |F₂(G)|` for nonempty `G ⊆ S`, and `∑_{u ∈ S} a(u) ≤ s`.
4. Consequences, with `4 ≤ deg c p ≤ Δ` for every port:
   `div_lt_card_of_not_covered_expanding` : uncovered sets have more than `⌊s / Δ⌋` ports;
   `div_lt_kappaOne_of_expanding` : `κ₁ > ⌊s / Δ⌋` (if some set is uncovered);
   `depth_gt_of_expanding` : every decision tree separating the arrow-of-time pair has depth
   `> ⌊s / Δ⌋`.
5. **Lemma 5′ (IN / OUT).** A lesson is `Available Z OUT` when it is not in `OUT` and is disjoint
   from `Z = ∪ IN`; `CoveredAvoid c Z OUT S` asks for a packing of available lessons covering `S`
   (`coveredAvoid_iff` : this is `Covered (availList c Z OUT) S`). `coveredAvoid_of_expanding` :
   if `4 ≤ a(u) ≤ Δ` on `S` (available degrees) and `Δ |S| ≤ s`, then `CoveredAvoid c Z OUT S`;
   `coveredAvoid_of_expanding'` takes `Δ` bounding the degree in `c`;
   `coveredAvoid_of_expanding_sum` is the sum form. The hypothesis `S ∩ Z = ∅` is not needed: it
   follows from `a(u) ≥ 1` (`not_mem_of_deg_availList_pos`).

Remark on `c.Nodup`. With `deg` counting lessons with multiplicity, Lemma 5 fails for curricula
with repeated lessons: on ports `1, …, 5`, take `A = {1,3,4}` and `B = {2,3,5}`, each four
times. Then `c.toFinset = {A, B}` expands (`7 < 12`, `14 < 20`), ports 1 and 2 have degree 4, but
`{1, 2}` is not covered (`A` and `B` meet at 3). This is checked in the example at the end.
-/

namespace M2

open scoped List
open Finset

variable {α : Type*} [DecidableEq α]

/-! ## Double counting and the Key Lemma -/

/-- Incidences between a port set `s` and a family `B`, counted lesson by lesson and port by
port. -/
theorem sum_card_inter_eq_sum_card_filter (s : Finset α) (B : Finset (Finset α)) :
    ∑ t ∈ B, (s ∩ t).card = ∑ a ∈ s, (B.filter fun t => a ∈ t).card := by
  simp_rw [← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- The number of lessons of a family `C` (a `Finset`) through the port `p`. -/
def fdeg (C : Finset (Finset α)) (p : α) : ℕ := (C.filter fun L => p ∈ L).card

/-- For a curriculum without repeated lessons, the degree is the `Finset` degree. -/
theorem deg_eq_fdeg {c : List (Finset α)} (hnd : c.Nodup) (p : α) :
    deg c p = fdeg c.toFinset p := by
  rw [deg, List.countP_eq_length_filter, fdeg, ← List.toFinset_card_of_nodup (hnd.filter _),
    List.toFinset_filter]
  rfl

/-- The lessons of `C` meeting the port set `G`. -/
def meeting (C : Finset (Finset α)) (G : Finset α) : Finset (Finset α) :=
  C.filter fun L => (L ∩ G).Nonempty

/-- **Key Lemma (i).** `∑_{L ∈ F} |L ∩ G| = ∑_{u ∈ G} a(u)`. -/
theorem sum_card_inter_meeting (C : Finset (Finset α)) (G : Finset α) :
    ∑ L ∈ meeting C G, (L ∩ G).card = ∑ u ∈ G, fdeg C u := by
  rw [meeting, sum_filter_of_ne fun L _ h => Finset.card_ne_zero.1 h]
  simp_rw [Finset.inter_comm _ G]
  exact sum_card_inter_eq_sum_card_filter G C

/-- The neighbourhood `N(X)` of a family of lessons: the ports lying in some lesson of `X`. -/
def lessonNbhd (X : Finset (Finset α)) : Finset α := X.biUnion id

/-- The lessons of `C` meeting `G` in exactly one port (`F₁`). -/
def meetingOne (C : Finset (Finset α)) (G : Finset α) : Finset (Finset α) :=
  (meeting C G).filter fun L => (L ∩ G).card = 1

/-- The lessons of `C` meeting `G` in at least two ports (`F₂`). -/
def meetingTwo (C : Finset (Finset α)) (G : Finset α) : Finset (Finset α) :=
  (meeting C G).filter fun L => 2 ≤ (L ∩ G).card

/-- **Blocked peel.** Every lesson `L` of `C` meeting `G` in a single port has a port `v ∉ G`
that lies in another lesson of `C` meeting `G`. This is what a minimal obstruction gives
(`MinObstruction.peelBlocked`). -/
def PeelBlocked (C : Finset (Finset α)) (G : Finset α) : Prop :=
  ∀ L ∈ C, (L ∩ G).card = 1 → ∃ v ∈ L, v ∉ G ∧ ∃ M ∈ C, M ≠ L ∧ (M ∩ G).Nonempty ∧ v ∈ M

/-- `|F| = |F₁| + |F₂|` and `|F₁| + 2 |F₂| ≤ ∑_{u ∈ G} a(u)`. -/
theorem card_meeting_split (C : Finset (Finset α)) (G : Finset α) :
    (meeting C G).card = (meetingOne C G).card + (meetingTwo C G).card ∧
      (meetingOne C G).card + 2 * (meetingTwo C G).card ≤ ∑ u ∈ G, fdeg C u := by
  have hpos : ∀ L ∈ meeting C G, 1 ≤ (L ∩ G).card := fun L hL =>
    Finset.card_pos.2 (Finset.mem_filter.1 hL).2
  have htwo : (meeting C G).filter (fun L => ¬ (L ∩ G).card = 1) = meetingTwo C G := by
    rw [meetingTwo]
    refine Finset.filter_congr fun L hL => ?_
    have := hpos L hL
    omega
  refine ⟨?_, ?_⟩
  · rw [meetingOne, ← htwo, Finset.card_filter_add_card_filter_not]
  · rw [← sum_card_inter_meeting, ← Finset.sum_filter_add_sum_filter_not (meeting C G)
      (fun L => (L ∩ G).card = 1), htwo]
    refine Nat.add_le_add (le_of_eq ?_) ?_
    · rw [meetingOne, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun L hL => ((Finset.mem_filter.1 hL).2).symm
    · rw [Nat.mul_comm, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun L hL => (Finset.mem_filter.1 hL).2

/-- **Key Lemma (ii), doubled.** If every lesson has at most 3 ports and the peel is blocked,
`2 |N(F) \ G| + |F₁| + 2 ∑_{u ∈ G} a(u) ≤ 6 |F|`. -/
theorem outside_bound (C : Finset (Finset α)) (G : Finset α) (hC3 : ∀ L ∈ C, L.card ≤ 3)
    (hblock : PeelBlocked C G) :
    2 * (lessonNbhd (meeting C G) \ G).card + (meetingOne C G).card + 2 * ∑ u ∈ G, fdeg C u ≤
      6 * (meeting C G).card := by
  set F := meeting C G with hF
  set O := lessonNbhd F \ G with hO
  -- the `F`-degree of an outside port
  set k : α → ℕ := fun v => (F.filter fun L => v ∈ L).card with hk
  -- (a) outside incidences, counted both ways
  have ha : ∑ v ∈ O, k v = ∑ L ∈ F, (L \ G).card := by
    rw [← sum_card_inter_eq_sum_card_filter O F]
    refine Finset.sum_congr rfl fun L hL => congrArg Finset.card ?_
    ext x
    simp only [hO, lessonNbhd, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, id]
    constructor
    · rintro ⟨⟨-, hxG⟩, hxL⟩
      exact ⟨hxL, hxG⟩
    · rintro ⟨hxL, hxG⟩
      exact ⟨⟨⟨L, hL, hxL⟩, hxG⟩, hxL⟩
  -- (b) a lesson has at most 3 ports
  have hb : ∑ L ∈ F, (L \ G).card + ∑ u ∈ G, fdeg C u ≤ 3 * F.card := by
    rw [← sum_card_inter_meeting, ← Finset.sum_add_distrib, Nat.mul_comm, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun L hL => ?_
    rw [Finset.card_sdiff_add_card_inter]
    exact hC3 L (Finset.mem_filter.1 hL).1
  -- (c) each `F₁` lesson has an outside port of `F`-degree at least 2
  have hc : (meetingOne C G).card ≤ ∑ v ∈ O, 2 * (k v - 1) := by
    have hsub : meetingOne C G ⊆ (O.filter fun v => 2 ≤ k v).biUnion
        (fun v => F.filter fun L => v ∈ L) := by
      intro L hL
      obtain ⟨hLF, h1⟩ := Finset.mem_filter.1 hL
      obtain ⟨v, hvL, hvG, M, hM, hML, hMG, hvM⟩ := hblock L (Finset.mem_filter.1 hLF).1 h1
      have hMF : M ∈ F := Finset.mem_filter.2 ⟨hM, hMG⟩
      have hvO : v ∈ O := Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨L, hLF, hvL⟩, hvG⟩
      have hk2 : 2 ≤ k v := by
        have hpair : ({L, M} : Finset (Finset α)) ⊆ F.filter fun L => v ∈ L := by
          intro N hN
          rcases Finset.mem_insert.1 hN with rfl | hN
          · exact Finset.mem_filter.2 ⟨hLF, hvL⟩
          · rw [Finset.mem_singleton.1 hN]
            exact Finset.mem_filter.2 ⟨hMF, hvM⟩
        have := Finset.card_le_card hpair
        rwa [Finset.card_pair (Ne.symm hML)] at this
      exact Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨hvO, hk2⟩,
        Finset.mem_filter.2 ⟨hLF, hvL⟩⟩
    calc (meetingOne C G).card
        ≤ ∑ v ∈ O.filter (fun v => 2 ≤ k v), (F.filter fun L => v ∈ L).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ v ∈ O.filter (fun v => 2 ≤ k v), 2 * (k v - 1) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have := (Finset.mem_filter.1 hv).2
          show k v ≤ 2 * (k v - 1)
          omega
      _ ≤ ∑ v ∈ O, 2 * (k v - 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- (d) an outside port has positive `F`-degree
  have hd : ∑ v ∈ O, k v = O.card + ∑ v ∈ O, (k v - 1) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨L, hLF, hvL⟩ := Finset.mem_biUnion.1 (Finset.mem_sdiff.1 hv).1
    have : 1 ≤ k v := Finset.card_pos.2 ⟨L, Finset.mem_filter.2 ⟨hLF, hvL⟩⟩
    omega
  rw [← Finset.mul_sum] at hc
  omega

/-- **Key Lemma (iii).** If every lesson has at most 3 ports and the peel is blocked,
`4 |N(F)| + ∑_{u ∈ G} a(u) + |F₂| ≤ 7 |F| + 4 |G|`. -/
theorem key_lemma (C : Finset (Finset α)) (G : Finset α) (hC3 : ∀ L ∈ C, L.card ≤ 3)
    (hblock : PeelBlocked C G) :
    4 * (lessonNbhd (meeting C G)).card + ∑ u ∈ G, fdeg C u + (meetingTwo C G).card ≤
      7 * (meeting C G).card + 4 * G.card := by
  have h1 := outside_bound C G hC3 hblock
  have h2 := card_meeting_split C G
  have h3 : (lessonNbhd (meeting C G)).card ≤ (lessonNbhd (meeting C G) \ G).card + G.card :=
    Finset.card_le_card_sdiff_add_card
  omega

/-- **Key Lemma (iv).** If moreover `F` expands (`7 |F| < 4 |N(F)|`), then
`∑_{u ∈ G} a(u) + |F₂| < 4 |G|`. -/
theorem key_lemma_expanding (C : Finset (Finset α)) (G : Finset α) (hC3 : ∀ L ∈ C, L.card ≤ 3)
    (hblock : PeelBlocked C G)
    (hexp : 7 * (meeting C G).card < 4 * (lessonNbhd (meeting C G)).card) :
    ∑ u ∈ G, fdeg C u + (meetingTwo C G).card < 4 * G.card := by
  have := key_lemma C G hC3 hblock
  omega


/-! ## The peel step and minimal obstructions -/

/-- The empty port set is covered (by the empty packing). -/
theorem covered_empty (c : List (Finset α)) : Covered c ∅ :=
  ⟨[], List.nil_subperm, List.Pairwise.nil, Finset.empty_subset _⟩

/-- Restricting a cover of `G.erase u` to the lessons meeting `G.erase u` keeps the cover. -/
theorem subset_bigU_filter {P : List (Finset α)} {H : Finset α} (hHP : H ⊆ bigU P) :
    H ⊆ bigU (P.filter fun M => (M ∩ H).Nonempty) := by
  intro x hx
  obtain ⟨M, hM, hxM⟩ := mem_bigU.1 (hHP hx)
  exact mem_bigU.2 ⟨M, List.mem_filter.2 ⟨hM, decide_eq_true ⟨x, Finset.mem_inter.2 ⟨hxM, hx⟩⟩⟩,
    hxM⟩

/-- If `G` is not covered and the packing `P` covers `G.erase u`, the lessons of `P` meeting
`G.erase u` miss `u`. -/
theorem not_mem_bigU_filter_of_not_covered {c P : List (Finset α)} {G : Finset α} {u : α}
    (hG : ¬ Covered c G) (hP : P <+~ c) (hdP : P.Pairwise Disjoint) (hGP : G.erase u ⊆ bigU P) :
    u ∉ bigU (P.filter fun M => (M ∩ G.erase u).Nonempty) := by
  intro hu
  refine hG ⟨P.filter fun M => (M ∩ G.erase u).Nonempty, List.filter_sublist.subperm.trans hP,
    hdP.sublist List.filter_sublist, fun x hx => ?_⟩
  by_cases hxu : x = u
  · exact hxu ▸ hu
  · exact subset_bigU_filter hGP (Finset.mem_erase.2 ⟨hxu, hx⟩)

/-- **Peel step.** Let the packing `P` cover `G.erase u`, with `u` outside the union of the
lessons of `P` meeting `G.erase u`. If some lesson `L ∋ u` of `c` has `L.erase u` disjoint from
every lesson of `c` meeting `G.erase u`, then `G` is covered, by `[L] ++` (the lessons of `P`
meeting `G.erase u`). -/
theorem covered_of_peel {c P : List (Finset α)} {G L : Finset α} {u : α}
    (hP : P <+~ c) (hdP : P.Pairwise Disjoint) (hGP : G.erase u ⊆ bigU P)
    (hu : u ∉ bigU (P.filter fun M => (M ∩ G.erase u).Nonempty))
    (hL : L ∈ c) (huL : u ∈ L)
    (hdisj : ∀ M ∈ c, (M ∩ G.erase u).Nonempty → Disjoint (L.erase u) M) :
    Covered c G := by
  set P' := P.filter fun M => decide (M ∩ G.erase u).Nonempty with hP'
  have hP'P : P' <+ P := List.filter_sublist
  have hLP' : ∀ M ∈ [L], M ∉ P' := by
    intro M hM hM'
    rw [List.mem_singleton.1 hM] at hM'
    exact hu (subset_bigU hM' huL)
  refine ⟨[L] ++ P', subperm_append_of_disjoint (List.singleton_subperm_iff.2 hL)
    (hP'P.subperm.trans hP) hLP', List.pairwise_append.2 ⟨List.pairwise_singleton _ _,
    hdP.sublist hP'P, fun L' hL' M hM => ?_⟩, fun x hx => ?_⟩
  · rw [List.mem_singleton.1 hL']
    obtain ⟨hMP, hMG⟩ := List.mem_filter.1 hM
    have hd := hdisj M (hP.subset hMP) (of_decide_eq_true hMG)
    rw [Finset.disjoint_left] at hd ⊢
    intro x hxL hxM
    by_cases hxu : x = u
    · exact hu (subset_bigU hM (hxu ▸ hxM))
    · exact hd (Finset.mem_erase.2 ⟨hxu, hxL⟩) hxM
  · rw [mem_bigU]
    by_cases hxu : x = u
    · exact ⟨L, List.mem_cons_self, hxu ▸ huL⟩
    · obtain ⟨M, hM, hxM⟩ := mem_bigU.1 (subset_bigU_filter hGP (Finset.mem_erase.2 ⟨hxu, hx⟩))
      exact ⟨M, List.mem_append_right _ hM, hxM⟩

/-- A **minimal obstruction**: a port set that is not covered, while every proper erasure of it
is covered. -/
def MinObstruction (c : List (Finset α)) (G : Finset α) : Prop :=
  ¬ Covered c G ∧ ∀ u ∈ G, Covered c (G.erase u)

/-- Every non-covered port set contains a minimal obstruction. -/
theorem exists_minObstruction {c : List (Finset α)} (S : Finset α) (hS : ¬ Covered c S) :
    ∃ G ⊆ S, MinObstruction c G := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∀ u ∈ S, Covered c (S.erase u)
    · exact ⟨S, Finset.Subset.refl S, hS, h⟩
    · push Not at h
      obtain ⟨u, hu, hnc⟩ := h
      obtain ⟨G, hGS, hG⟩ := ih (S.erase u) (Finset.erase_ssubset hu) hnc
      exact ⟨G, hGS.trans (Finset.erase_subset u S), hG⟩

/-- A minimal obstruction is nonempty. -/
theorem MinObstruction.nonempty {c : List (Finset α)} {G : Finset α} (hG : MinObstruction c G) :
    G.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact hG.1 (covered_empty c)

/-- In a minimal obstruction `G`, every lesson `L ∋ u` (`u ∈ G`) has a port `v ≠ u` in some
lesson of `c` meeting `G.erase u` (otherwise the peel step covers `G`). -/
theorem MinObstruction.exists_blocker {c : List (Finset α)} {G : Finset α}
    (hG : MinObstruction c G) {u : α} (hu : u ∈ G) {L : Finset α} (hL : L ∈ c) (huL : u ∈ L) :
    ∃ M ∈ c, (M ∩ G.erase u).Nonempty ∧ ¬ Disjoint (L.erase u) M := by
  by_contra h
  push Not at h
  obtain ⟨P, hP, hdP, hGP⟩ := hG.2 u hu
  exact hG.1 (covered_of_peel hP hdP hGP (not_mem_bigU_filter_of_not_covered hG.1 hP hdP hGP)
    hL huL h)

/-- In a minimal obstruction the peel is blocked: a lesson meeting `G` in the single port `u`
has a port `v ∉ G` lying in another lesson that meets `G`. -/
theorem MinObstruction.peelBlocked {c : List (Finset α)} {G : Finset α}
    (hG : MinObstruction c G) : PeelBlocked c.toFinset G := by
  intro L hL h1
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
  have huLG : u ∈ L ∩ G := hu ▸ Finset.mem_singleton_self u
  obtain ⟨huL, huG⟩ := Finset.mem_inter.1 huLG
  -- a port of `L` in `G` is `u`
  have honly : ∀ w ∈ L, w ∈ G → w = u := fun w hwL hwG =>
    Finset.mem_singleton.1 (hu ▸ Finset.mem_inter.2 ⟨hwL, hwG⟩)
  obtain ⟨M, hM, hMG, hnd⟩ := hG.exists_blocker huG (List.mem_toFinset.1 hL) huL
  obtain ⟨v, hvL', hvM⟩ := Finset.not_disjoint_iff.1 hnd
  obtain ⟨hvu, hvL⟩ := Finset.mem_erase.1 hvL'
  obtain ⟨w, hw⟩ := hMG
  obtain ⟨hwM, hwG'⟩ := Finset.mem_inter.1 hw
  obtain ⟨hwu, hwG⟩ := Finset.mem_erase.1 hwG'
  refine ⟨v, hvL, fun hvG => hvu (honly v hvL hvG), M, List.mem_toFinset.2 hM, ?_,
    ⟨w, Finset.mem_inter.2 ⟨hwM, hwG⟩⟩, hvM⟩
  rintro rfl
  exact hwu (honly w hwM hwG)

/-! ## Lemma 5: small port sets of an expanding curriculum are covered -/

/-- **Expansion** of the curriculum `c` up to `s` lessons: every nonempty family `X` of at most
`s` distinct lessons of `c` has `7 |X| < 4 |N(X)|`. -/
def Expands74 (c : List (Finset α)) (s : ℕ) : Prop :=
  ∀ X ⊆ c.toFinset, 1 ≤ X.card → X.card ≤ s → 7 * X.card < 4 * (X.biUnion id).card

/-- **Lemma 5, sum form.** Let `c` have no repeated lesson, lessons of at most 3 ports, and
expansion `Expands74 c s`. Suppose every nonempty `G ⊆ S` has
`4 |G| ≤ ∑_{u ∈ G} a(u) + |F₂(G)|` (with `a = deg c` and `F₂(G)` the lessons meeting `G` at least
twice), and `∑_{u ∈ S} a(u) ≤ s`. Then `S` is covered.

A minimal obstruction `G ⊆ S` has a blocked peel (`MinObstruction.peelBlocked`). The family `F`
of lessons meeting `G` has `|F| ≤ ∑_{u ∈ G} a(u) ≤ s`, and `F ≠ ∅` since `∑ a(u) ≤ 3 |F|` and
`F₂ ⊆ F`. So Key Lemma (iv) gives `∑_{u ∈ G} a(u) + |F₂| < 4 |G|`, against the hypothesis. -/
theorem covered_of_expanding_sum {c : List (Finset α)} {s : ℕ} {S : Finset α}
    (hnd : c.Nodup) (h3 : ∀ L ∈ c, L.card ≤ 3) (hexp : Expands74 c s)
    (hsum : ∀ G ⊆ S, G.Nonempty →
      4 * G.card ≤ ∑ u ∈ G, deg c u + (meetingTwo c.toFinset G).card)
    (hsmall : ∑ u ∈ S, deg c u ≤ s) :
    Covered c S := by
  by_contra hSc
  obtain ⟨G, hGS, hG⟩ := exists_minObstruction S hSc
  set C := c.toFinset with hC
  have hC3 : ∀ L ∈ C, L.card ≤ 3 := fun L hL => h3 L (List.mem_toFinset.1 hL)
  have hdeg : ∀ T : Finset α, ∑ u ∈ T, deg c u = ∑ u ∈ T, fdeg C u := fun T =>
    Finset.sum_congr rfl fun u _ => deg_eq_fdeg hnd u
  have hsumG := hsum G hGS hG.nonempty
  have hGs : ∑ u ∈ G, deg c u ≤ s := (Finset.sum_le_sum_of_subset hGS).trans hsmall
  rw [hdeg] at hsumG hGs
  have hinc := sum_card_inter_meeting C G
  -- `|F| ≤ ∑ a(u) ≤ 3 |F|` and `|F₂| ≤ |F|`
  have hFle : (meeting C G).card ≤ ∑ u ∈ G, fdeg C u := by
    rw [← hinc, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun L hL => Finset.card_pos.2 (Finset.mem_filter.1 hL).2
  have hF3 : ∑ u ∈ G, fdeg C u ≤ 3 * (meeting C G).card := by
    rw [← hinc, Nat.mul_comm, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun L hL =>
      (Finset.card_le_card Finset.inter_subset_left).trans (hC3 L (Finset.mem_filter.1 hL).1)
  have hF2 : (meetingTwo C G).card ≤ (meeting C G).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hG1 : 1 ≤ G.card := Finset.card_pos.2 hG.nonempty
  have hexpF := hexp (meeting C G) (Finset.filter_subset _ _) (by omega) (by omega)
  have := key_lemma_expanding C G hC3 hG.peelBlocked hexpF
  omega

/-- **Lemma 5.** Let `c` have no repeated lesson, lessons of at most 3 ports (e.g. 3-uniform),
and expansion `Expands74 c s`. If every port of `S` has degree at least 4 and at most `Δ` in `c`,
and `Δ |S| ≤ s`, then `S` is covered. (From the sum form: `4 |G| ≤ ∑_{u ∈ G} a(u)` and
`∑_{u ∈ S} a(u) ≤ Δ |S| ≤ s`.) -/
theorem covered_of_expanding {c : List (Finset α)} {s Δ : ℕ} {S : Finset α}
    (hnd : c.Nodup) (h3 : ∀ L ∈ c, L.card ≤ 3) (hexp : Expands74 c s)
    (hmin : ∀ p ∈ S, 4 ≤ deg c p) (hmax : ∀ p ∈ S, deg c p ≤ Δ) (hS : Δ * S.card ≤ s) :
    Covered c S := by
  refine covered_of_expanding_sum hnd h3 hexp (fun G hGS _ => ?_) ?_
  · rw [Nat.mul_comm, ← smul_eq_mul]
    exact (Finset.card_nsmul_le_sum _ _ _ fun u hu => hmin u (hGS hu)).trans
      (Nat.le_add_right _ _)
  · refine (Finset.sum_le_card_nsmul _ _ _ hmax).trans ?_
    rw [smul_eq_mul, Nat.mul_comm]
    exact hS

/-- **Uncovered sets are large.** Under the hypotheses of Lemma 5 for every port, a port set
lying in no packing union has more than `⌊s / Δ⌋` ports. -/
theorem div_lt_card_of_not_covered_expanding {c : List (Finset α)} {s Δ : ℕ} {S : Finset α}
    (hnd : c.Nodup) (h3 : ∀ L ∈ c, L.card ≤ 3) (hexp : Expands74 c s)
    (hmin : ∀ p, 4 ≤ deg c p) (hmax : ∀ p, deg c p ≤ Δ) (hS : ¬ Covered c S) :
    s / Δ < S.card := by
  by_contra hle
  refine hS (covered_of_expanding hnd h3 hexp (fun p _ => hmin p) (fun p _ => hmax p) ?_)
  calc Δ * S.card ≤ Δ * (s / Δ) := Nat.mul_le_mul_left Δ (Nat.le_of_not_lt hle)
    _ ≤ s := Nat.mul_div_le s Δ

/-- **κ₁ is linear.** Under the hypotheses of Lemma 5 for every port, if some port set lies in no
packing union, then `κ₁ > ⌊s / Δ⌋`. -/
theorem div_lt_kappaOne_of_expanding {c : List (Finset α)} {s Δ : ℕ}
    (hnd : c.Nodup) (h3 : ∀ L ∈ c, L.card ≤ 3) (hexp : Expands74 c s)
    (hmin : ∀ p, 4 ≤ deg c p) (hmax : ∀ p, deg c p ≤ Δ) (hunc : ∃ S : Finset α, ¬ Covered c S) :
    s / Δ < kappaOne c := by
  obtain ⟨S, hS⟩ := hunc
  have hne : {k | ∃ S : Finset α, S.card = k ∧ ¬ Covered c S}.Nonempty := ⟨S.card, S, rfl, hS⟩
  obtain ⟨S', hS'card, hS'⟩ := Nat.sInf_mem hne
  rw [kappaOne, ← hS'card]
  exact div_lt_card_of_not_covered_expanding hnd h3 hexp hmin hmax hS'

/-- **Decision trees, linear depth.** Under the hypotheses of Lemma 5 for every port, every
decision tree separating the arrow-of-time pair has depth greater than `⌊s / Δ⌋`. -/
theorem depth_gt_of_expanding [Fintype α] {T : DTree α} {c : List (Finset α)} {s Δ : ℕ}
    (hnd : c.Nodup) (h3 : ∀ L ∈ c, L.card ≤ 3) (hexp : Expands74 c s)
    (hmin : ∀ p, 4 ≤ deg c p) (hmax : ∀ p, deg c p ≤ Δ) (hT : Separates T c) :
    s / Δ < T.depth :=
  depth_gt_of_covered (fun _ hS => covered_of_expanding hnd h3 hexp (fun p _ => hmin p)
    (fun p _ => hmax p) ((Nat.mul_le_mul_left Δ hS).trans (Nat.mul_div_le s Δ))) hT


/-! ## Lemma 5′: covering with IN / OUT -/

/-- A lesson is **available** when it is not in `OUT` and is disjoint from `Z` (`Z = ∪ IN`, the
ports already used by the lessons put IN). -/
def Available (Z : Finset α) (OUT : Finset (Finset α)) (L : Finset α) : Prop :=
  L ∉ OUT ∧ Disjoint L Z

instance (Z : Finset α) (OUT : Finset (Finset α)) : DecidablePred (Available Z OUT) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The available lessons of `c`, in order. -/
def availList (c : List (Finset α)) (Z : Finset α) (OUT : Finset (Finset α)) :
    List (Finset α) :=
  c.filter fun L => decide (Available Z OUT L)

/-- `S` is covered avoiding `IN` / `OUT`: some packing of available lessons of `c` covers `S`. -/
def CoveredAvoid (c : List (Finset α)) (Z : Finset α) (OUT : Finset (Finset α))
    (S : Finset α) : Prop :=
  ∃ P, P <+~ c ∧ P.Pairwise Disjoint ∧ (∀ L ∈ P, Available Z OUT L) ∧ S ⊆ bigU P

/-- Covering avoiding `IN` / `OUT` is covering by the available lessons. -/
theorem coveredAvoid_iff {c : List (Finset α)} {Z : Finset α} {OUT : Finset (Finset α)}
    {S : Finset α} : CoveredAvoid c Z OUT S ↔ Covered (availList c Z OUT) S := by
  constructor
  · rintro ⟨P, hP, hdP, havail, hS⟩
    have hPP : P.filter (fun L => decide (Available Z OUT L)) = P :=
      List.filter_eq_self.2 fun L hL => decide_eq_true (havail L hL)
    exact ⟨P, hPP ▸ hP.filter _, hdP, hS⟩
  · rintro ⟨P, hP, hdP, hS⟩
    exact ⟨P, hP.trans List.filter_sublist.subperm, hdP,
      fun L hL => of_decide_eq_true (List.mem_filter.1 (hP.subset hL)).2, hS⟩

/-- A port of positive available degree lies outside `Z`. In particular the hypothesis
`S ∩ Z = ∅` of Lemma 5′ follows from `a(u) ≥ 4` on `S`. -/
theorem not_mem_of_deg_availList_pos {c : List (Finset α)} {Z : Finset α}
    {OUT : Finset (Finset α)} {u : α} (hu : 0 < deg (availList c Z OUT) u) : u ∉ Z := by
  obtain ⟨L, hL, huL⟩ := mem_bigU.1 (deg_pos_iff.1 hu)
  exact Finset.disjoint_left.1 (of_decide_eq_true (List.mem_filter.1 hL).2).2 huL

/-- The available lessons inherit the hypotheses of Lemma 5 on the curriculum: no repeated
lesson, at most 3 ports per lesson, and expansion. -/
theorem availList_hyps {c : List (Finset α)} {s : ℕ} (Z : Finset α) (OUT : Finset (Finset α))
    (hnd : c.Nodup) (h3 : ∀ L ∈ c, L.card ≤ 3) (hexp : Expands74 c s) :
    (availList c Z OUT).Nodup ∧ (∀ L ∈ availList c Z OUT, L.card ≤ 3) ∧
      Expands74 (availList c Z OUT) s := by
  have hsub : ∀ {L}, L ∈ availList c Z OUT → L ∈ c := fun hL => List.mem_of_mem_filter hL
  exact ⟨hnd.filter _, fun L hL => h3 L (hsub hL),
    fun X hX => hexp X fun L hL => List.mem_toFinset.2 (hsub (List.mem_toFinset.1 (hX hL)))⟩

/-- **Lemma 5′, sum form.** With `a(u) = deg (availList c Z OUT) u` and `F₂(G)` the available
lessons meeting `G` at least twice: if every nonempty `G ⊆ S` has `4 |G| ≤ ∑_{u ∈ G} a(u) +
|F₂(G)|` and `∑_{u ∈ S} a(u) ≤ s`, then a packing of available lessons covers `S`. -/
theorem coveredAvoid_of_expanding_sum {c : List (Finset α)} {Z : Finset α}
    {OUT : Finset (Finset α)} {s : ℕ} {S : Finset α}
    (hnd : c.Nodup) (h3 : ∀ L ∈ c, L.card ≤ 3) (hexp : Expands74 c s)
    (hsum : ∀ G ⊆ S, G.Nonempty → 4 * G.card ≤
      ∑ u ∈ G, deg (availList c Z OUT) u + (meetingTwo (availList c Z OUT).toFinset G).card)
    (hsmall : ∑ u ∈ S, deg (availList c Z OUT) u ≤ s) :
    CoveredAvoid c Z OUT S := by
  obtain ⟨hnd', h3', hexp'⟩ := availList_hyps Z OUT hnd h3 hexp
  exact coveredAvoid_iff.2 (covered_of_expanding_sum hnd' h3' hexp' hsum hsmall)

/-- **Lemma 5′ (IN / OUT).** Let `c` have no repeated lesson, lessons of at most 3 ports, and
expansion `Expands74 c s`. Let `a(u) = deg (availList c Z OUT) u` be the number of available
lessons through `u`. If `4 ≤ a(u) ≤ Δ` for every `u ∈ S` and `Δ |S| ≤ s`, then a packing of
available lessons covers `S`. (Same proof as Lemma 5, run on the available lessons, which
inherit the expansion. `S ∩ Z = ∅` is not assumed: it follows, see
`not_mem_of_deg_availList_pos`.) -/
theorem coveredAvoid_of_expanding {c : List (Finset α)} {Z : Finset α}
    {OUT : Finset (Finset α)} {s Δ : ℕ} {S : Finset α}
    (hnd : c.Nodup) (h3 : ∀ L ∈ c, L.card ≤ 3) (hexp : Expands74 c s)
    (hmin : ∀ u ∈ S, 4 ≤ deg (availList c Z OUT) u)
    (hmax : ∀ u ∈ S, deg (availList c Z OUT) u ≤ Δ) (hS : Δ * S.card ≤ s) :
    CoveredAvoid c Z OUT S := by
  obtain ⟨hnd', h3', hexp'⟩ := availList_hyps Z OUT hnd h3 hexp
  exact coveredAvoid_iff.2 (covered_of_expanding hnd' h3' hexp' hmin hmax hS)

/-- **Lemma 5′, with the curriculum's maximum degree.** As `coveredAvoid_of_expanding`, with
`Δ` bounding the degree in `c` (an available degree is at most the degree in `c`). -/
theorem coveredAvoid_of_expanding' {c : List (Finset α)} {Z : Finset α}
    {OUT : Finset (Finset α)} {s Δ : ℕ} {S : Finset α}
    (hnd : c.Nodup) (h3 : ∀ L ∈ c, L.card ≤ 3) (hexp : Expands74 c s)
    (hmin : ∀ u ∈ S, 4 ≤ deg (availList c Z OUT) u)
    (hmax : ∀ u ∈ S, deg c u ≤ Δ) (hS : Δ * S.card ≤ s) :
    CoveredAvoid c Z OUT S :=
  coveredAvoid_of_expanding hnd h3 hexp hmin
    (fun u hu => (List.filter_sublist.countP_le).trans (hmax u hu)) hS


/-! ## Example: repeated lessons -/

/-- Ports `1, …, 5`, lessons `A = {1,3,4}` and `B = {2,3,5}`, each four times. -/
private abbrev twinCurriculum : List (Finset (Fin 6)) :=
  [{1,3,4}, {1,3,4}, {1,3,4}, {1,3,4}, {2,3,5}, {2,3,5}, {2,3,5}, {2,3,5}]

/-- **`c.Nodup` cannot be dropped** from Lemma 5 when `deg` counts lessons with multiplicity:
the curriculum `twinCurriculum` (with repeated lessons) has lessons of 3 ports, expansion
`Expands74 c 8`, and ports 1 and 2 of degree 4 (`Δ = 4`, `Δ |S| = 8`), but `{1, 2}` is not
covered. -/
example : ¬ twinCurriculum.Nodup ∧ (∀ L ∈ twinCurriculum, L.card ≤ 3) ∧
    Expands74 twinCurriculum 8 ∧
    (∀ p ∈ ({1, 2} : Finset (Fin 6)), 4 ≤ deg twinCurriculum p ∧ deg twinCurriculum p ≤ 4) ∧
    ¬ Covered twinCurriculum {1, 2} := by
  have hc : ∀ L ∈ twinCurriculum, L = {1,3,4} ∨ L = {2,3,5} := by decide
  refine ⟨by decide, by decide, fun X hX h1 _ => ?_, by decide, ?_⟩
  · have htf : twinCurriculum.toFinset = {{1,3,4}, {2,3,5}} := by decide
    have hpow : X ∈ ({∅, {{1,3,4}}, {{2,3,5}}, {{1,3,4}, {2,3,5}}} :
        Finset (Finset (Finset (Fin 6)))) := by
      have : ({{1,3,4}, {2,3,5}} : Finset (Finset (Fin 6))).powerset =
          {∅, {{1,3,4}}, {{2,3,5}}, {{1,3,4}, {2,3,5}}} := by decide
      rw [← this]
      exact Finset.mem_powerset.2 (htf ▸ hX)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpow
    rcases hpow with rfl | rfl | rfl | rfl
    · simp at h1
    all_goals decide
  · rintro ⟨P, hP, hdP, hS⟩
    obtain ⟨L, hL, h1L⟩ := mem_bigU.1 (hS (show (1 : Fin 6) ∈ ({1, 2} : Finset (Fin 6)) by decide))
    obtain ⟨M, hM, h2M⟩ := mem_bigU.1 (hS (show (2 : Fin 6) ∈ ({1, 2} : Finset (Fin 6)) by decide))
    rcases hc L (hP.subset hL) with rfl | rfl
    · rcases hc M (hP.subset hM) with rfl | rfl
      · exact absurd h2M (by decide)
      · exact absurd (hdP.forall hL hM (by decide)) (by decide)
    · exact absurd h1L (by decide)

end M2

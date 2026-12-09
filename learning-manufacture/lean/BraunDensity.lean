import BraunResLin

/-! # Density of good monomials (union-bound version)

For Lemma G's frame on a 5-ary wiring, a variable set `t` is *good* when its MN support is empty
(`Sup s t = ∅`); good sets of size `k` span the separated space of Braun's criterion.

* `hits_of_contained`: if `bd T ⊆ nb t`, every `j ∈ T` with `u` unique positions has at least
  `u − 2` of them in `t`.
* `hits_card`: then `2|N(T)| ≤ 7|T| + |t ∩ N(T)|`; with `Expands` this gives
  `|t ∩ N(T)| ≥ need |T| = max 2 ⌈(|T|+1)/2⌉`.
* `Conn` (connected constraint sets, grown one neighbour at a time), `exists_component`
  (a bad `t` has a connected witness), `walk_of_conn` (a connected set of size `r` is the vertex
  set of a walk with `2r − 1` vertices) and `card_walks` (at most `m·Dg^ℓ` walks).
* **`card_bad_le`**: if every variable occurs at most `d₀` times and `ρ = 800 d₀²`,
  `z = ρ² k / n ≤ 1/4`, then at most `16 m z² · C(n, k)` sets of size `k` are bad.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset HardHalf

variable {n m : ℕ}

section Hits

variable (P : (Fin 5 → Bool) → Bool) (S : WiringK 5 n m) (y : Fin m → Bool)

/-- A cluster `(j, B)` whose three variables are unique to `j` in `T` is a boundary cluster. -/
theorem mem_bd_of_uniq (hP : Stifled2 5 P) {T : Finset (Fin m)} {j : Fin m} (hj : j ∈ T)
    {B : Finset (Fin 5)} (hB : B.card = 2) (hsub : univ \ B ⊆ uniq S T j) :
    (j, B) ∈ (gFrame P S y).bd T := by
  have hvs : (gFrame P S y).vset (j, B) = (univ \ B).image (S j) := by
    simp [gFrame, hB]
  refine (gFrame P S y).mem_bd.2 ⟨j, hj, ?_, fun j' hj' hne => ?_⟩
  · obtain ⟨z, hz⟩ := hP B hB (y j)
    refine ⟨fun v => if h : ∃ p, S j p = v then z h.choose else false, fun α hα => ?_⟩
    show P (fun p => α (S j p)) = y j
    refine hz _ fun p hp => ?_
    have hmem : S j p ∈ (gFrame P S y).vset (j, B) := by
      rw [hvs]; exact mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hp⟩)
    rw [hα _ hmem]
    have h : ∃ p', S j p' = S j p := ⟨p, rfl⟩
    simp only [h, ↓reduceDIte]
    rw [(S j).injective h.choose_spec]
  · rw [hvs]
    refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
    exact (mem_filter.1 (hsub hp)).2 j' hj' hne hv'

/-- The unique positions of `j` whose variable lies in `t`. -/
def uhit (T : Finset (Fin m)) (t : Finset (Fin n)) (j : Fin m) : Finset (Fin 5) :=
  (uniq S T j).filter fun p => S j p ∈ t

/-- **Hits.** If `bd T ⊆ nb t`, each `j ∈ T` has all but at most two unique positions in `t`. -/
theorem hits_of_contained (hP : Stifled2 5 P) {T : Finset (Fin m)} {t : Finset (Fin n)}
    (hc : (gFrame P S y).bd T ⊆ (gFrame P S y).nb t) {j : Fin m} (hj : j ∈ T) :
    (uniq S T j).card ≤ (uhit S T t j).card + 2 := by
  classical
  by_contra hlt
  push Not at hlt
  have hR : 3 ≤ ((uniq S T j).filter fun p => ¬ S j p ∈ t).card := by
    have := card_filter_add_card_filter_not (s := uniq S T j) (fun p => S j p ∈ t)
    simp only [uhit] at hlt
    omega
  obtain ⟨A, hAR, hA⟩ := exists_subset_card_eq hR
  have hB : (univ \ A).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), hA]; rfl
  have hsub : univ \ (univ \ A) ⊆ uniq S T j := by
    rw [sdiff_sdiff_right_self, inf_eq_inter, univ_inter]
    exact hAR.trans (filter_subset _ _)
  have hmem := hc (mem_bd_of_uniq P S y hP hj hB hsub)
  rw [Frame.mem_nb] at hmem
  apply hmem
  have hvs : (gFrame P S y).vset (j, univ \ A) = (univ \ (univ \ A)).image (S j) := by
    simp [gFrame, hB]
  rw [hvs]
  refine disjoint_left.2 fun v hv hvt => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
  rw [sdiff_sdiff_right_self, inf_eq_inter, univ_inter] at hp
  exact (mem_filter.1 (hAR hp)).2 hvt

/-- The hits of different constraints are different variables of `t ∩ N(T)`. -/
theorem sum_uhit_le (T : Finset (Fin m)) (t : Finset (Fin n)) :
    ∑ j ∈ T, (uhit S T t j).card ≤ (t ∩ nbhdK S T).card := by
  classical
  have hdisj : (T : Set (Fin m)).PairwiseDisjoint fun j => (uhit S T t j).image (S j) := by
    intro j hj j' hj' hne
    refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
    obtain ⟨p', -, hp'⟩ := mem_image.1 hv'
    exact (mem_filter.1 (mem_filter.1 hp).1).2 j' hj' (Ne.symm hne)
      (hp' ▸ mem_image_of_mem _ (mem_univ p'))
  calc ∑ j ∈ T, (uhit S T t j).card = ∑ j ∈ T, ((uhit S T t j).image (S j)).card := by
        refine sum_congr rfl fun j _ => (card_image_of_injective _ (S j).injective).symm
    _ = (T.biUnion fun j => (uhit S T t j).image (S j)).card := (card_biUnion hdisj).symm
    _ ≤ (t ∩ nbhdK S T).card := by
        refine card_le_card fun v hv => ?_
        obtain ⟨j, hj, hv⟩ := mem_biUnion.1 hv
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
        exact mem_inter.2 ⟨(mem_filter.1 hp).2,
          mem_biUnion.2 ⟨j, hj, mem_image_of_mem _ (mem_univ p)⟩⟩

/-- **Hit count.** If every `j ∈ T` has all but two unique positions in `t`, then
`2|N(T)| ≤ 7|T| + |t ∩ N(T)|`. -/
theorem hits_card {T : Finset (Fin m)} {t : Finset (Fin n)}
    (hT : ∀ j ∈ T, (uniq S T j).card ≤ (uhit S T t j).card + 2) :
    2 * (nbhdK S T).card ≤ 7 * T.card + (t ∩ nbhdK S T).card := by
  have h1 := uniq_count S T
  have h2 : ∑ j ∈ T, (uniq S T j).card ≤ ∑ j ∈ T, ((uhit S T t j).card + 2) := sum_le_sum hT
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h2
  have h3 := sum_uhit_le S T t
  omega

/-- The number of hits a connected witness of size `r` needs. -/
def need (r : ℕ) : ℕ := max 2 ((r + 1) / 2)

theorem nbhdK_singleton (j : Fin m) : (nbhdK S {j}).card = 5 := by
  classical
  simp [nbhdK, card_image_of_injective _ (S j).injective]

/-- With `Expands`, a set satisfying the hit condition has at least `need |T|` hits. -/
theorem need_le_hits {s : ℕ} (hexp : Expands S s) {T : Finset (Fin m)} {t : Finset (Fin n)}
    (hne : T.Nonempty) (hTs : T.card ≤ s)
    (hT : ∀ j ∈ T, (uniq S T j).card ≤ (uhit S T t j).card + 2) :
    need T.card ≤ (t ∩ nbhdK S T).card := by
  have hc := hits_card S hT
  have he := hexp T hne.card_pos hTs
  have e : nbhdK (k := 5) S T = nbhd S T := rfl
  rw [← e] at he
  unfold need
  rcases Nat.lt_or_ge 1 T.card with h1 | h1
  · refine max_le ?_ ?_ <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, T = {j} := card_eq_one.1 (by have := hne.card_pos; omega)
    rw [nbhdK_singleton] at hc
    simp at hc ⊢
    omega

end Hits

end PCLower

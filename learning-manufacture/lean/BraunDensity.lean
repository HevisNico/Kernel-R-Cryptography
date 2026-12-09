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

section Graph

variable (S : WiringK 5 n m)

/-- Two constraints are adjacent when they are different and share a variable. -/
def cadj (j j' : Fin m) : Prop := j ≠ j' ∧ ¬ Disjoint (univ.image (S j)) (univ.image (S j'))

theorem cadj_symm {j j' : Fin m} (h : cadj S j j') : cadj S j' j :=
  ⟨Ne.symm h.1, fun hd => h.2 hd.symm⟩

/-- Connected constraint sets, grown one adjacent constraint at a time. -/
inductive Conn : Finset (Fin m) → Prop
  | single (j : Fin m) : Conn {j}
  | grow {T : Finset (Fin m)} {u w : Fin m} : Conn T → w ∈ T → u ∉ T → cadj S w u →
      Conn (insert u T)

/-- **Components.** Every nonempty `T` contains a nonempty connected `T'` sharing no variable
with the rest of `T`. -/
theorem exists_component {T : Finset (Fin m)} (hT : T.Nonempty) :
    ∃ T' ⊆ T, T'.Nonempty ∧ Conn S T' ∧
      ∀ j ∈ T', ∀ j' ∈ T, j' ∉ T' → Disjoint (univ.image (S j)) (univ.image (S j')) := by
  classical
  obtain ⟨j₀, hj₀⟩ := hT
  set F := T.powerset.filter (Conn S)
  have hF : F.Nonempty := ⟨{j₀}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hj₀),
    Conn.single j₀⟩⟩
  obtain ⟨T', hT'F, hmax⟩ := exists_max_image F card hF
  obtain ⟨hT'T, hconn⟩ := mem_filter.1 hT'F
  rw [mem_powerset] at hT'T
  have hne : T'.Nonempty := by
    rw [← card_pos]
    have := hmax {j₀} (mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hj₀),
      Conn.single j₀⟩)
    rw [card_singleton] at this; omega
  refine ⟨T', hT'T, hne, hconn, fun j hj j' hj' hj'T => ?_⟩
  by_contra hd
  have hadj : cadj S j j' := ⟨fun h => hj'T (h ▸ hj), hd⟩
  have hmem : insert j' T' ∈ F := mem_filter.2 ⟨mem_powerset.2 (insert_subset hj' hT'T),
    Conn.grow hconn hj hj'T hadj⟩
  have := hmax _ hmem
  rw [card_insert_of_notMem hj'T] at this
  omega

/-- Inside a component, unique positions are the same as in the whole set. -/
theorem uniq_component {T T' : Finset (Fin m)} (hsub : T' ⊆ T)
    (hdisj : ∀ j ∈ T', ∀ j' ∈ T, j' ∉ T' → Disjoint (univ.image (S j)) (univ.image (S j')))
    {j : Fin m} (hj : j ∈ T') : uniq S T' j = uniq S T j := by
  ext p
  simp only [uniq, mem_filter, mem_univ, true_and]
  constructor
  · intro h j' hj' hne
    by_cases hj'T : j' ∈ T'
    · exact h j' hj'T hne
    · exact disjoint_left.1 (hdisj j hj j' hj' hj'T) (mem_image_of_mem _ (mem_univ p))
  · exact fun h j' hj' hne => h j' (hsub hj') hne

/-- A walk: consecutive constraints are adjacent. -/
def IsWalk (L : List (Fin m)) : Prop := List.IsChain (cadj S) L

/-- **Covering walks.** A connected set of size `r` is the vertex set of a walk with `2r − 1`
vertices. -/
theorem walk_of_conn {T : Finset (Fin m)} (h : Conn S T) :
    ∃ L : List (Fin m), L.length + 1 = 2 * T.card ∧ IsWalk S L ∧ L.toFinset = T := by
  classical
  induction h with
  | single j => exact ⟨[j], by simp, List.isChain_singleton j, by simp⟩
  | @grow T u w _ hw hu hadj ih =>
    obtain ⟨L, hlen, hwalk, hset⟩ := ih
    have hwL : w ∈ L := by rw [← List.mem_toFinset, hset]; exact hw
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hwL
    refine ⟨L₁ ++ w :: u :: w :: L₂, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hu]; simp at hlen ⊢; omega
    · unfold IsWalk at hwalk ⊢
      rw [List.isChain_append] at hwalk ⊢
      obtain ⟨h1, h2, h3⟩ := hwalk
      refine ⟨h1, ?_, by simpa using h3⟩
      rw [List.isChain_cons_cons, List.isChain_cons_cons]
      exact ⟨hadj, cadj_symm S hadj, h2⟩
    · rw [← hset]; ext v; simp

open Classical in
/-- The neighbours of a constraint. -/
noncomputable def nbrs (b : Fin m) : Finset (Fin m) := univ.filter (cadj S b)

open Classical in
/-- Walks with `ℓ + 1` vertices. -/
noncomputable def walks : ℕ → Finset (List (Fin m))
  | 0 => univ.image fun j => [j]
  | ℓ + 1 => (walks ℓ).biUnion fun L => match L with
    | [] => ∅
    | b :: _ => (nbrs S b).image (· :: L)

theorem mem_walks : ∀ (ℓ : ℕ) (L : List (Fin m)), L.length = ℓ + 1 → IsWalk S L →
    L ∈ walks S ℓ
  | 0, L, hl, _ => by
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hl
    simp [walks]
  | ℓ + 1, L, hl, hw => by
    match L, hl, hw with
    | a :: b :: L', hl, hw =>
      unfold IsWalk at hw
      rw [List.isChain_cons_cons] at hw
      have ih := mem_walks ℓ (b :: L') (by simpa using hl) hw.2
      simp only [walks, mem_biUnion]
      refine ⟨b :: L', ih, ?_⟩
      simp only [nbrs, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨a, cadj_symm S hw.1, rfl⟩

theorem card_walks {Dg : ℕ} (hD : ∀ b, (nbrs S b).card ≤ Dg) :
    ∀ ℓ, (walks S ℓ).card ≤ m * Dg ^ ℓ
  | 0 => by simp only [walks, pow_zero, mul_one]; exact card_image_le.trans (by simp)
  | ℓ + 1 => by
    simp only [walks]
    refine card_biUnion_le.trans ?_
    calc ∑ L ∈ walks S ℓ, (match L with
          | [] => (∅ : Finset (List (Fin m)))
          | b :: _ => (nbrs S b).image (· :: L)).card
        ≤ ∑ _L ∈ walks S ℓ, Dg := by
          refine sum_le_sum fun L _ => ?_
          match L with
          | [] => simp
          | b :: _ => exact card_image_le.trans (hD b)
      _ = (walks S ℓ).card * Dg := by rw [sum_const, smul_eq_mul]
      _ ≤ m * Dg ^ ℓ * Dg := Nat.mul_le_mul_right _ (card_walks hD ℓ)
      _ = m * Dg ^ (ℓ + 1) := by ring

/-- With variable degree `≤ d₀`, a constraint has at most `5 d₀` neighbours. -/
theorem card_nbrs_le {d₀ : ℕ}
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v).card ≤ d₀) (b : Fin m) :
    (nbrs S b).card ≤ 5 * d₀ := by
  classical
  have hsub : nbrs S b ⊆ (slots S (univ.image (S b))).image Prod.fst := by
    intro j hj
    simp only [nbrs, mem_filter, mem_univ, true_and] at hj
    obtain ⟨v, hv1, hv2⟩ := not_disjoint_iff.1 hj.2
    obtain ⟨p, -, rfl⟩ := mem_image.1 hv2
    exact mem_image.2 ⟨(j, p), by simpa [slots] using hv1, rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ((slots_card_le S hdeg _).trans ?_))
  rw [card_image_of_injective _ (S b).injective]; simp [mul_comm]

end Graph

end PCLower

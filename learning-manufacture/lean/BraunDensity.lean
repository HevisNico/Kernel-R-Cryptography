import BraunResLin

/-! # Density of good monomials (union-bound version)

For Lemma G's frame on an `ar`-ary wiring, a variable set `t` is *good* when its MN support is empty
(`Sup s t = ∅`); good sets of size `k` span the separated space of Braun's criterion.

* `hits_of_contained`: if `bd T ⊆ nb t`, every `j ∈ T` with `u` unique positions has at least
  `u − (ar − 3)` of them in `t`.
* `hits_card`: then `2|N(T)| ≤ (2ar − 3)|T| + |t ∩ N(T)|`; with expansion this gives
  `|t ∩ N(T)| ≥ need |T| = max 2 ⌊(|T|+1)/2⌋`.
* `Conn` (connected constraint sets, grown one neighbour at a time), `exists_component`
  (a bad `t` has a connected witness), `walk_of_conn` (a connected set of size `r` is the vertex
  set of a walk with `2r − 1` vertices) and `card_walks` (at most `m·Dg^ℓ` walks).
* **`card_bad_le`**: if every constraint has at most `Dg ≥ 1` neighbours, `ρ = 4^ar·Dg²` and
  `z = ρ² k / n ≤ 1/4`, then at most `32 m z² · C(n, k)` sets of size `k` are bad.

Everything is stated for arity `ar ≥ 3` and Lemma G expansion `|N(T)| ≥ (ar − 1 − 1/4)|T|`
(`ar = 5`: the canonical CNF; `ar = 15`: MAJ5∘XOR₃).
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset HardHalf

variable {n m ar : ℕ}

section Hits

variable (P : (Fin ar → Bool) → Bool) (S : WiringK ar n m) (y : Fin m → Bool)

/-- A cluster `(j, B)` whose three variables are unique to `j` in `T` is a boundary cluster. -/
theorem mem_bd_of_uniq (hP : Stifled2 ar P) {T : Finset (Fin m)} {j : Fin m} (hj : j ∈ T)
    {B : Finset (Fin ar)} (hB : B.card = 2) (hsub : univ \ B ⊆ uniq S T j) :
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
def uhit (T : Finset (Fin m)) (t : Finset (Fin n)) (j : Fin m) : Finset (Fin ar) :=
  (uniq S T j).filter fun p => S j p ∈ t

/-- **Hits.** If `bd T ⊆ nb t`, each `j ∈ T` has all but at most `ar − 3` unique positions in
`t`. -/
theorem hits_of_contained (har : 3 ≤ ar) (hP : Stifled2 ar P) {T : Finset (Fin m)}
    {t : Finset (Fin n)} (hc : (gFrame P S y).bd T ⊆ (gFrame P S y).nb t) {j : Fin m}
    (hj : j ∈ T) : (uniq S T j).card ≤ (uhit S T t j).card + (ar - 3) := by
  classical
  by_contra hlt
  push Not at hlt
  have hR : ar - 2 ≤ ((uniq S T j).filter fun p => ¬ S j p ∈ t).card := by
    have := card_filter_add_card_filter_not (s := uniq S T j) (fun p => S j p ∈ t)
    simp only [uhit] at hlt
    omega
  obtain ⟨A, hAR, hA⟩ := exists_subset_card_eq hR
  have hB : (univ \ A).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), hA]; simp; omega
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

/-- **Hit count.** If every `j ∈ T` has all but `ar − 3` unique positions in `t`, then
`2|N(T)| ≤ (2ar − 3)|T| + |t ∩ N(T)|`. -/
theorem hits_card (har : 3 ≤ ar) {T : Finset (Fin m)} {t : Finset (Fin n)}
    (hT : ∀ j ∈ T, (uniq S T j).card ≤ (uhit S T t j).card + (ar - 3)) :
    2 * (nbhdK S T).card ≤ (2 * ar - 3) * T.card + (t ∩ nbhdK S T).card := by
  have h1 := uniq_count S T
  have h2 : ∑ j ∈ T, (uniq S T j).card ≤ ∑ j ∈ T, ((uhit S T t j).card + (ar - 3)) :=
    sum_le_sum hT
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h2
  have h3 := sum_uhit_le S T t
  have e : (2 * ar - 3) * T.card = ar * T.card + T.card * (ar - 3) := by
    rcases Nat.exists_eq_add_of_le har with ⟨c, rfl⟩
    simp only [Nat.add_sub_cancel_left]
    rw [show 2 * (3 + c) - 3 = 3 + 2 * c by omega]; ring
  rw [e]; omega

/-- The number of hits a connected witness of size `r` needs. -/
def need (r : ℕ) : ℕ := max 2 ((r + 1) / 2)

theorem nbhdK_singleton (j : Fin m) : (nbhdK S {j}).card = ar := by
  classical
  simp [nbhdK, card_image_of_injective _ (S j).injective]

/-- With Lemma G expansion `|N(T)| ≥ (ar − 1 − 1/4)|T|`, a set satisfying the hit condition has
at least `need |T|` hits. -/
theorem need_le_hits (har : 3 ≤ ar) {s : ℕ}
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → ((ar : ℝ) - 1 - 1 / 4) * T.card ≤ (nbhdK S T).card)
    {T : Finset (Fin m)} {t : Finset (Fin n)} (hne : T.Nonempty) (hTs : T.card ≤ s)
    (hT : ∀ j ∈ T, (uniq S T j).card ≤ (uhit S T t j).card + (ar - 3)) :
    need T.card ≤ (t ∩ nbhdK S T).card := by
  have hc := hits_card S har hT
  have he : (4 * ar - 5) * T.card ≤ 4 * (nbhdK S T).card := by
    have h1 := hexp T hTs
    have h2 : (((4 * ar - 5) * T.card : ℕ) : ℝ) ≤ ((4 * (nbhdK S T).card : ℕ) : ℝ) := by
      push_cast [show 5 ≤ 4 * ar by omega]
      linarith
    exact_mod_cast h2
  have hpos := hne.card_pos
  have e1 : (2 * ar - 3) * T.card = 2 * (ar * T.card) - 3 * T.card := by
    rw [Nat.sub_mul, mul_assoc]
  have e2 : (4 * ar - 5) * T.card = 4 * (ar * T.card) - 5 * T.card := by
    rw [Nat.sub_mul, mul_assoc]
  have e3 : 3 * T.card ≤ ar * T.card := Nat.mul_le_mul_right _ har
  rw [e1] at hc; rw [e2] at he
  have k1 : 4 * (ar * T.card) - 5 * T.card ≤ 2 * (2 * (ar * T.card) - 3 * T.card) +
      2 * (t ∩ nbhdK S T).card := by omega
  have k2 : T.card ≤ 2 * (t ∩ nbhdK S T).card := by omega
  have k3 : T.card = 2 → 2 ≤ (t ∩ nbhdK S T).card := by
    intro h2
    rw [h2] at hc he
    omega
  unfold need
  rcases Nat.lt_or_ge 1 T.card with h1 | h1
  · refine max_le ?_ ?_ <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, T = {j} := card_eq_one.1 (by omega)
    rw [nbhdK_singleton] at hc
    simp only [card_singleton, mul_one] at hc ⊢
    omega

end Hits

section Graph

variable (S : WiringK ar n m)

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
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin ar => S q.1 q.2 = v).card ≤ d₀) (b : Fin m) :
    (nbrs S b).card ≤ ar * d₀ := by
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

section Count

/-- `C(n − h, k − h) · n^h ≤ C(n, k) · k^h` for `h ≤ k ≤ n`. -/
theorem choose_sub_mul_pow_le {N K : ℕ} (hKN : K ≤ N) :
    ∀ h, h ≤ K → (N - h).choose (K - h) * N ^ h ≤ N.choose K * K ^ h
  | 0, _ => by simp
  | h + 1, hh => by
    have ih := choose_sub_mul_pow_le hKN h (by omega)
    set a := N - (h + 1)
    set b := K - (h + 1)
    have ha : N - h = a + 1 := by omega
    have hb : K - h = b + 1 := by omega
    rw [ha, hb] at ih
    have e := Nat.add_one_mul_choose_eq a b
    -- `C(a,b)·N ≤ C(a+1,b+1)·K`
    have h1 : (b + 1) * N ≤ (a + 1) * K := by
      have : (K - h) * N ≤ (N - h) * K := by
        rw [Nat.sub_mul, Nat.sub_mul]
        have : h * K ≤ h * N := Nat.mul_le_mul_left _ hKN
        rw [mul_comm K N]; omega
      rwa [ha, hb] at this
    have h2 : a.choose b * N ≤ (a + 1).choose (b + 1) * K := by
      have h3 : (a + 1) * (a.choose b * N) ≤ (a + 1) * ((a + 1).choose (b + 1) * K) := by
        calc (a + 1) * (a.choose b * N) = (a + 1).choose (b + 1) * ((b + 1) * N) := by
              rw [← mul_assoc, e]; ring
          _ ≤ (a + 1).choose (b + 1) * ((a + 1) * K) := Nat.mul_le_mul_left _ h1
          _ = (a + 1) * ((a + 1).choose (b + 1) * K) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    calc a.choose b * N ^ (h + 1) = a.choose b * N * N ^ h := by ring
      _ ≤ (a + 1).choose (b + 1) * K * N ^ h := Nat.mul_le_mul_right _ h2
      _ = (a + 1).choose (b + 1) * N ^ h * K := by ring
      _ ≤ N.choose K * K ^ h * K := Nat.mul_le_mul_right _ ih
      _ = N.choose K * K ^ (h + 1) := by ring

/-- The `k`-sets containing `H` are at most `C(n,k)·(k/n)^{|H|}`. -/
theorem card_supersets_le (hn : 0 < n) (k : ℕ) (H : Finset (Fin n)) :
    (((powersetCard k (univ : Finset (Fin n))).filter (H ⊆ ·)).card : ℝ) ≤
      n.choose k * ((k : ℝ) / n) ^ H.card := by
  classical
  by_cases hHk : H.card ≤ k ∧ k ≤ n
  · obtain ⟨hHk, hkn⟩ := hHk
    have hinj : ((powersetCard k (univ : Finset (Fin n))).filter (H ⊆ ·)).card ≤
        (n - H.card).choose (k - H.card) := by
      have := card_le_card_of_injOn (fun t => t \ H)
        (s := (powersetCard k (univ : Finset (Fin n))).filter (H ⊆ ·)) (t := powersetCard (k - H.card) (univ \ H)) (fun t ht => by
          obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
          rw [mem_powersetCard] at ht1
          rw [mem_coe, mem_powersetCard]
          exact ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl,
            by rw [card_sdiff_of_subset ht2, ht1.2]⟩)
        (fun a ha b hb hab => by
          have h1 := (mem_filter.1 ha).2
          have h2 := (mem_filter.1 hb).2
          simp only at hab
          rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, hab])
      refine this.trans (le_of_eq ?_)
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have key := choose_sub_mul_pow_le hkn H.card hHk
    have hnr : (0 : ℝ) < (n : ℝ) ^ H.card := by positivity
    rw [div_pow, mul_div_assoc', le_div_iff₀ hnr]
    calc (_ : ℝ) * n ^ H.card ≤ ((n - H.card).choose (k - H.card) : ℕ) * (n : ℝ) ^ H.card := by
          gcongr
      _ ≤ n.choose k * (k : ℝ) ^ H.card := by exact_mod_cast key
  · have : (powersetCard k (univ : Finset (Fin n))).filter (H ⊆ ·) = ∅ := by
      ext t
      simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false, not_and]
      intro ht hHt
      have h1 := card_le_card hHt
      have h2 := card_le_univ t
      simp only [Fintype.card_fin] at h2
      exact hHk ⟨ht.2 ▸ h1, ht.2 ▸ h2⟩
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- The geometric step: for `ρ ≥ 1`, `z = ρ² q ≤ 1/4` and `1 ≤ r`,
`ρ^r q^{need r} ≤ 16 z² 2^{−r}`. -/
theorem term_le {ρ q : ℝ} (hρ : 1 ≤ ρ) (hq : 0 ≤ q) (hz : ρ ^ 2 * q ≤ 1 / 4) (r : ℕ) :
    ρ ^ r * q ^ need r ≤ 16 * (ρ ^ 2 * q) ^ 2 * (1 / 2) ^ r := by
  set z := ρ ^ 2 * q
  have hz0 : 0 ≤ z := by positivity
  have hr : r ≤ 2 * need r := by unfold need; omega
  have h2 : 2 ≤ need r := le_max_left _ _
  have e1 : ρ ^ r * q ^ need r ≤ z ^ need r := by
    calc ρ ^ r * q ^ need r ≤ ρ ^ (2 * need r) * q ^ need r := by
          gcongr
      _ = z ^ need r := by rw [pow_mul, ← mul_pow]
  have e2 : z ^ need r ≤ z ^ 2 * (1 / 4) ^ (need r - 2) := by
    rw [show need r = 2 + (need r - 2) by omega, pow_add, Nat.add_sub_cancel_left]
    gcongr
  have e3 : (1 / 4 : ℝ) ^ (need r - 2) = 16 * (1 / 2) ^ (2 * need r) := by
    obtain ⟨N, hN⟩ : ∃ N, need r = N + 2 := ⟨need r - 2, by omega⟩
    rw [hN, Nat.add_sub_cancel, pow_mul, pow_add]
    norm_num
    ring
  have e4 : (1 / 2 : ℝ) ^ (2 * need r) ≤ (1 / 2) ^ r :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
  calc ρ ^ r * q ^ need r ≤ z ^ 2 * (1 / 4) ^ (need r - 2) := e1.trans e2
    _ = 16 * z ^ 2 * (1 / 2) ^ (2 * need r) := by rw [e3]; ring
    _ ≤ 16 * z ^ 2 * (1 / 2) ^ r := by gcongr

variable (P : (Fin ar → Bool) → Bool) (S : WiringK ar n m) (y : Fin m → Bool)

/-- Bad `k`-sets (nonempty MN support) are covered by walk/hit-set pairs. -/
theorem bad_subset (har : 3 ≤ ar) (hP : Stifled2 ar P) {s : ℕ}
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → ((ar : ℝ) - 1 - 1 / 4) * T.card ≤ (nbhdK S T).card)
    (k : ℕ) :
    (powersetCard k univ).filter (fun t => (gFrame P S y).Sup s t ≠ ∅) ⊆
      (Icc 1 s).biUnion fun r => (walks S (2 * r - 2)).biUnion fun L =>
        (powersetCard (need r) (nbhdK S L.toFinset)).biUnion fun H =>
          (powersetCard k univ).filter (H ⊆ ·) := by
  classical
  intro t ht
  obtain ⟨htk, hsup⟩ := mem_filter.1 ht
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hsup
  obtain ⟨T, ⟨hTs, hc⟩, hjT⟩ := (gFrame P S y).mem_Sup.1 hj
  obtain ⟨T', hsub, hne, hconn, hdisj⟩ := exists_component S ⟨j, hjT⟩
  have hhit : ∀ j ∈ T', (uniq S T' j).card ≤ (uhit S T' t j).card + (ar - 3) := by
    intro i hi
    have e := uniq_component S hsub hdisj hi
    have := hits_of_contained P S y har hP hc (hsub hi)
    simp only [uhit, e] at this ⊢
    exact this
  have hT's : T'.card ≤ s := (card_le_card hsub).trans hTs
  have hneed := need_le_hits S har hexp hne hT's hhit
  obtain ⟨L, hlen, hwalk, hset⟩ := walk_of_conn S hconn
  obtain ⟨H, hHsub, hHcard⟩ := exists_subset_card_eq hneed
  have hr := hne.card_pos
  simp only [mem_biUnion, mem_Icc]
  refine ⟨T'.card, ⟨hr, hT's⟩, L, mem_walks S _ L (by omega) hwalk, H, ?_, ?_⟩
  · rw [mem_powersetCard, hset]
    exact ⟨hHsub.trans inter_subset_right, hHcard⟩
  · exact mem_filter.2 ⟨htk, hHsub.trans inter_subset_left⟩

/-- **Density (union bound).** With at most `Dg ≥ 1` neighbours per constraint, `ρ = 1024 Dg²`
and `z = ρ² k / n ≤ 1/4`, at most `32 m z² · C(n,k)` sets of size `k` have nonempty MN support. -/
theorem card_bad_le (har : 3 ≤ ar) (hP : Stifled2 ar P) {s : ℕ}
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → ((ar : ℝ) - 1 - 1 / 4) * T.card ≤ (nbhdK S T).card)
    {Dg : ℕ}
    (hD : ∀ b, (nbrs S b).card ≤ Dg) (hDg : 1 ≤ Dg) (hn : 0 < n) (k : ℕ)
    (hz : ((4 ^ ar * Dg ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n) ≤ 1 / 4) :
    (((powersetCard k univ).filter (fun t => (gFrame P S y).Sup s t ≠ ∅)).card : ℝ) ≤
      32 * m * ((((4 ^ ar * Dg ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2) * n.choose k := by
  classical
  set ρ : ℝ := ((4 ^ ar * Dg ^ 2 : ℕ) : ℝ)
  set q : ℝ := (k : ℝ) / n
  set z := ρ ^ 2 * q
  have hρ : 1 ≤ ρ := by
    have : 1 ≤ 4 ^ ar * Dg ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    show (1 : ℝ) ≤ ((4 ^ ar * Dg ^ 2 : ℕ) : ℝ)
    exact_mod_cast this
  have hq : 0 ≤ q := by positivity
  refine (Nat.cast_le.2 (card_le_card (bad_subset P S y har hP hexp k))).trans ?_
  -- the per-`r` bound
  have hr : ∀ r ∈ Icc 1 s, ((((walks S (2 * r - 2)).biUnion fun L =>
      (powersetCard (need r) (nbhdK S L.toFinset)).biUnion fun H =>
        (powersetCard k (univ : Finset (Fin n))).filter (H ⊆ ·)).card : ℕ) : ℝ) ≤
      m * (16 * z ^ 2 * (1 / 2) ^ r) * n.choose k := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
    have hL : ∀ L ∈ walks S (2 * r - 2),
        ((((powersetCard (need r) (nbhdK S L.toFinset)).biUnion fun H =>
          (powersetCard k (univ : Finset (Fin n))).filter (H ⊆ ·)).card : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (2 * ar * r) * (n.choose k * q ^ need r) := by
      intro L hLw
      refine (Nat.cast_le.2 card_biUnion_le).trans ?_
      push_cast
      have hNle : (nbhdK S L.toFinset).card ≤ 2 * ar * r := by
        have hlen : L.length = 2 * r - 1 := by
          -- every walk in `walks ℓ` has `ℓ + 1` vertices
          have : ∀ ℓ, ∀ L ∈ walks S ℓ, L.length = ℓ + 1 := by
            intro ℓ
            induction ℓ with
            | zero => intro L hL; simp [walks] at hL; obtain ⟨j, rfl⟩ := hL; rfl
            | succ ℓ ih =>
              intro L hL
              simp only [walks, mem_biUnion] at hL
              obtain ⟨L', hL', hmem⟩ := hL
              match L', hL', hmem with
              | [], _, hmem => simp at hmem
              | b :: L'', hL', hmem =>
                obtain ⟨a, -, rfl⟩ := mem_image.1 hmem
                have := ih _ hL'
                simp only [List.length_cons] at this ⊢
                omega
          have := this _ L hLw; omega
        have h1 : (nbhdK S L.toFinset).card ≤ ar * L.toFinset.card := by
          refine card_biUnion_le.trans ?_
          calc ∑ j ∈ L.toFinset, (univ.image (S j)).card ≤ ∑ _j ∈ L.toFinset, ar :=
                sum_le_sum fun j _ => card_image_le.trans (by simp)
            _ = ar * L.toFinset.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 := List.toFinset_card_le L
        have h3 : ar * L.toFinset.card ≤ ar * L.length := Nat.mul_le_mul_left _ h2
        have h4 : ar * L.length ≤ 2 * ar * r :=
          calc ar * L.length ≤ ar * (2 * r) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * ar * r := by ring
        omega
      calc ∑ H ∈ powersetCard (need r) (nbhdK S L.toFinset),
            (((powersetCard k (univ : Finset (Fin n))).filter (H ⊆ ·)).card : ℝ)
          ≤ ∑ _H ∈ powersetCard (need r) (nbhdK S L.toFinset), (n.choose k * q ^ need r : ℝ) := by
            refine sum_le_sum fun H hH => ?_
            have := card_supersets_le hn k H
            rwa [(mem_powersetCard.1 hH).2] at this
        _ = ((nbhdK S L.toFinset).card.choose (need r) : ℝ) * (n.choose k * q ^ need r) := by
            rw [sum_const, card_powersetCard, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (2 * ar * r) * (n.choose k * q ^ need r) := by
            gcongr
            calc ((nbhdK S L.toFinset).card.choose (need r) : ℝ)
                ≤ ((2 ^ (nbhdK S L.toFinset).card : ℕ) : ℝ) := by
                  exact_mod_cast Nat.choose_le_two_pow _ _
              _ ≤ (2 : ℝ) ^ (2 * ar * r) := by
                  push_cast; exact pow_le_pow_right₀ (by norm_num) hNle
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine (sum_le_sum hL).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hW : ((walks S (2 * r - 2)).card : ℝ) ≤ m * (Dg : ℝ) ^ (2 * r - 2) := by
      exact_mod_cast card_walks S hD _
    have hT := term_le hρ hq (by simpa using hz) r
    have hDr : (Dg : ℝ) ^ (2 * r - 2) * 2 ^ (2 * ar * r) ≤ ρ ^ r := by
      have hDg' : (1 : ℝ) ≤ Dg := by exact_mod_cast hDg
      calc (Dg : ℝ) ^ (2 * r - 2) * 2 ^ (2 * ar * r) ≤ (Dg : ℝ) ^ (2 * r) * 2 ^ (2 * ar * r) := by
            gcongr
            · omega
        _ = ρ ^ r := by
            simp only [ρ]; push_cast
            rw [mul_pow, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
            ring_nf
    have hC : (0 : ℝ) ≤ n.choose k := by positivity
    calc ((walks S (2 * r - 2)).card : ℝ) * (2 ^ (2 * ar * r) * (n.choose k * q ^ need r))
        ≤ m * (Dg : ℝ) ^ (2 * r - 2) * (2 ^ (2 * ar * r) * (n.choose k * q ^ need r)) := by
          gcongr
      _ = m * ((Dg : ℝ) ^ (2 * r - 2) * 2 ^ (2 * ar * r)) * q ^ need r * n.choose k := by ring
      _ ≤ m * ρ ^ r * q ^ need r * n.choose k := by gcongr
      _ = m * (ρ ^ r * q ^ need r) * n.choose k := by ring
      _ ≤ m * (16 * z ^ 2 * (1 / 2) ^ r) * n.choose k := by gcongr
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  refine (sum_le_sum hr).trans ?_
  rw [← sum_mul, ← mul_sum, ← mul_sum]
  have hgeo : ∑ r ∈ Icc 1 s, (1 / 2 : ℝ) ^ r ≤ 2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range (s + 1)) ?_ ?_)
      (sum_geometric_two_le _)
    · intro r hr; simp at hr ⊢; omega
    · intros; positivity
  have hm : (0 : ℝ) ≤ m := by positivity
  have hC : (0 : ℝ) ≤ n.choose k := by positivity
  calc (m : ℝ) * (16 * z ^ 2 * ∑ r ∈ Icc 1 s, (1 / 2 : ℝ) ^ r) * n.choose k
      ≤ m * (16 * z ^ 2 * 2) * n.choose k := by gcongr
    _ = 32 * m * z ^ 2 * n.choose k := by ring

end Count

end PCLower

import PresenceAbsence

/-! # Presence of a typical lesson: the lessons of the honest past, natural absent lessons

`PresenceHard.lean` proves the Res(⊕) bound for the presence of the full-port lesson `W*`, added
to the indicator-gadget curriculum `E(S, y)`; `PresenceAbsence.lean` adds decoys (copies of gadget
lessons with a fresh port). Here neither is used. The curriculum is `E(S, y) + R`, where `y` is
planted by a hidden point `x*` (`y_j = maj5(x*_{S j})`) and `R` is any family of further lessons
that meet the gadget ports and stick out of them (`SticksOut`: each has a port among `r` extra
ports). The honest past writes the exact cover of `x*` (`A_v` or `B_v` for every variable,
`L_{j, x*|S j}` for every constraint); every lesson of `R` meets the state and is blocked. The
published state is one dose on every gadget port, the extra ports at 0.

Main results.
1. **`lemmaGX`** (Lemma G with one exceptional constraint): if constraint `j0` is strengthened by
   a clause `C0` on its variables, implied by a local condition `Q` that the other `k − 1`
   positions can enforce whenever one position `i ≠ p0` is left free, then under
   `4|N(T)| > (4k − 5)|T|` the canonical CNF plus `C0` has no PC refutation of low degree. The
   boundary loses at most one cluster (`bd_card_geX`: `|T| ≤ 12|bd T|`); the small sets `|T| ≤ 2`
   are treated directly (`uniq_single`, `uniq_pair_card`). Instances: a unit literal
   `x_{S j0 p0} = c` (`unit_hQ`) and a forbidden pattern `x_{S j} ≠ z` (`pattern_hQ`).
2. **`pcHardX_random`**: for random wirings (all but a `(128K⁴ + 480MΛ')/n` fraction), the
   canonical `maj5` CNF plus the clause `unsel L` ("lesson `L` is not selected") has PC degree
   `> ⌊n/(240MΛ')⌋`, for every target and every lesson `L` whose variable occurs.
3. **`undeniable_iff_frozen`**, **`undeniable_iff_presCNF_unsat`**: in the honest state, a gadget
   lesson is undeniable iff it is frozen (every solution selects it) iff the presence certificate
   CNF `presCNF` (exact-cover clauses on the gadget ports over all lessons, `¬s_L` for every
   lesson with an extra port, `¬s_{L0}`) is unsatisfiable. The further lessons never enter an
   exact cover.
4. **`pres_to_canon`**: a degree-`D` PC refutation of `presCNF` gives a degree-`k·max(D, 2)` PC
   refutation of the canonical CNF plus `unsel L0` (`s_L ↦ ψ(L)` on gadget lessons, `s_R ↦ 0`).
5. **`absence_natural`**, **`zero_port_natural`**: every further lesson has an extra port at 0,
   which certifies its absence for every history; the zero-port reader certifies exactly them.
6. **`presence_typical_random`**: the combination with `pangDegreeSize_holds`: every Res(⊕)
   refutation of `presCNF` has size `≥ exp(⌊a/5⌋² / (2048(2n + 16m + q)))`, `a = ⌊n/(240MΛ')⌋`.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset HardHalf

variable {k n m : ℕ}

/-! ## Lemma G with one exceptional constraint -/

/-- The frame of Lemma G in which constraint `j0` is strengthened by a local condition `Q` on
`x_{S j0}`. The clusters of `j0` fix all positions but one position `i ≠ p0`; the clusters of the
other constraints fix all positions but two, as in `gFrame`. -/
def gFrameX (P : (Fin k → Bool) → Bool) (S : WiringK k n m) (y : Fin m → Bool) (j0 : Fin m)
    (Q : (Fin k → Bool) → Prop) (p0 : Fin k) :
    Frame (Fin n) (Fin m) (Fin m × Finset (Fin k)) where
  con j α := P (fun p => α (S j p)) = y j ∧ (j = j0 → Q (fun p => α (S j p)))
  vars j := univ.image (S j)
  local_ j α β h hα := by
    have : (fun p => β (S j p)) = fun p => α (S j p) :=
      funext fun p => (h _ (mem_image_of_mem _ (mem_univ p))).symm
    simp only [this]; exact hα
  vset c := if c.1 = j0 then (if c.2.card = 1 ∧ p0 ∉ c.2 then (univ \ c.2).image (S c.1) else ∅)
    else (if c.2.card = 2 then (univ \ c.2).image (S c.1) else ∅)

section ClaimsX

variable (P : (Fin k → Bool) → Bool) (S : WiringK k n m) (y : Fin m → Bool)

/-- In a pair of constraints, both have the same number of unique positions. -/
theorem uniq_pair_card {a b : Fin m} (hab : a ≠ b) :
    (uniq S {a, b} a).card = (uniq S {a, b} b).card := by
  classical
  have key : ∀ a b : Fin m, a ≠ b → (uniq S {a, b} a).card +
      ((univ.image (S a)) ∩ (univ.image (S b))).card = k := by
    intro a b hab
    have e1 : uniq S {a, b} a = univ.filter fun p => S a p ∉ univ.image (S b) := by
      ext p
      simp only [uniq, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro h; exact h b (Or.inr rfl) (Ne.symm hab)
      · rintro h j' (rfl | rfl) hne
        · exact absurd rfl hne
        · exact h
    have e2 : (univ.filter fun p => S a p ∉ univ.image (S b)).image (S a) =
        univ.image (S a) \ univ.image (S b) := by
      ext v; simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, rfl⟩, by simpa using hp⟩
      · rintro ⟨⟨p, rfl⟩, h⟩; exact ⟨p, by simpa using h, rfl⟩
    have hc : (univ.image (S a)).card = k := by
      rw [card_image_of_injective _ (S a).injective]; simp
    rw [e1, ← card_image_of_injective _ (S a).injective, e2, card_sdiff_add_card_inter, hc]
  have h1 := key a b hab
  have h2 := key b a (Ne.symm hab)
  rw [show ({b, a} : Finset (Fin m)) = {a, b} from pair_comm b a, inter_comm] at h2
  omega

/-- A single constraint has all its positions unique. -/
theorem uniq_single (j : Fin m) : uniq S {j} j = univ := by
  ext p; simp [uniq]

/-- **Claim 1 with an exceptional constraint.** Under the expansion `4|N(T)| > (4k − 5)|T|`, the
frame `gFrameX` has at least `|T|/12` boundary clusters for every nonempty `T`. -/
theorem bd_card_geX (hk : 3 ≤ k) (hP : Stifled2 k P) (j0 : Fin m) (Q : (Fin k → Bool) → Prop)
    (p0 : Fin k)
    (hQ : ∀ i, i ≠ p0 → ∃ z : Fin k → Bool,
      ∀ w : Fin k → Bool, (∀ p, p ≠ i → w p = z p) → P w = y j0 ∧ Q w)
    (T : Finset (Fin m)) (hT1 : 1 ≤ T.card)
    (hT : (4 * k - 5) * T.card < 4 * (nbhdK S T).card) :
    T.card ≤ 12 * ((gFrameX P S y j0 Q p0).bd T).card := by
  classical
  set G := gFrameX P S y j0 Q p0
  set t := T.card with ht
  set good := T.filter fun j => k ≤ (uniq S T j).card + 2
  have huk : ∀ j, (uniq S T j).card ≤ k := fun j => (card_le_univ _).trans (by simp)
  have hsum : ∑ j ∈ T, (uniq S T j).card + 3 * t ≤ k * t + 3 * good.card := by
    have : ∀ j ∈ T, (uniq S T j).card + 3 ≤ k + 3 * (if k ≤ (uniq S T j).card + 2 then 1 else 0) := by
      intro j _
      have := huk j
      split_ifs with h <;> omega
    have := sum_le_sum this
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole] at this
    simpa [good, mul_comm] using this
  have hc := uniq_count S T
  set N := (nbhdK S T).card
  set U := ∑ j ∈ T, (uniq S T j).card
  set K := k * t with hK
  have hT' : 4 * K + 1 ≤ 4 * N + 5 * t := by
    have : (4 * k - 5) * t = 4 * K - 5 * t := by rw [Nat.sub_mul, hK]; ring_nf
    have h5 : 5 * t ≤ 4 * K := by rw [hK]; nlinarith
    omega
  have hg6 : t + 1 ≤ 6 * good.card := by omega
  -- clusters of the ordinary good constraints
  have hB : ∀ j, ∃ B : Finset (Fin k), j ∈ good → univ \ uniq S T j ⊆ B ∧ B.card = 2 := by
    intro j
    by_cases hj : j ∈ good
    · have h2 := (mem_filter.1 hj).2
      have hc : (univ \ uniq S T j).card ≤ 2 := by
        rw [card_sdiff_of_subset (subset_univ _)]; simp; omega
      obtain ⟨B, h1, -, h3⟩ := exists_subsuperset_card_eq (subset_univ _) hc
        (by simp; omega : 2 ≤ (univ : Finset (Fin k)).card)
      exact ⟨B, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hj⟩
  choose B hB using hB
  have hmaps : ∀ j ∈ good.erase j0, (j, B j) ∈ G.bd T := by
    intro j hj
    obtain ⟨hjne, hj⟩ := mem_erase.1 hj
    obtain ⟨hsub, hcard⟩ := hB j hj
    have hjT := (mem_filter.1 hj).1
    have hvs : G.vset (j, B j) = (univ \ B j).image (S j) := by
      simp [G, gFrameX, hcard, hjne]
    refine G.mem_bd.2 ⟨j, hjT, ?_, fun j' hj' hne => ?_⟩
    · obtain ⟨z, hz⟩ := hP (B j) hcard (y j)
      refine ⟨fun v => if h : ∃ p, S j p = v then z h.choose else false, fun α hα => ?_⟩
      refine ⟨hz _ fun p hp => ?_, fun h => absurd h hjne⟩
      have hmem : S j p ∈ G.vset (j, B j) := by
        rw [hvs]; exact mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hp⟩)
      rw [hα _ hmem]
      have h : ∃ p', S j p' = S j p := ⟨p, rfl⟩
      simp only [h, ↓reduceDIte]
      rw [(S j).injective h.choose_spec]
    · rw [hvs]
      refine disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      have hpu : p ∈ uniq S T j := by
        by_contra h
        exact (mem_sdiff.1 hp).2 (hsub (mem_sdiff.2 ⟨mem_univ _, h⟩))
      exact (mem_filter.1 hpu).2 j' hj' hne hv'
  -- the cluster of the exceptional constraint
  set G0 : Prop := j0 ∈ T ∧ ∃ i, i ≠ p0 ∧ univ \ uniq S T j0 ⊆ {i}
  have hmaps0 : ∀ i, j0 ∈ T → i ≠ p0 → univ \ uniq S T j0 ⊆ {i} → (j0, {i}) ∈ G.bd T := by
    intro i hj0 hi hsub
    have hvs : G.vset (j0, {i}) = (univ \ {i}).image (S j0) := by
      simp [G, gFrameX, Ne.symm hi]
    refine G.mem_bd.2 ⟨j0, hj0, ?_, fun j' hj' hne => ?_⟩
    · obtain ⟨z, hz⟩ := hQ i hi
      refine ⟨fun v => if h : ∃ p, S j0 p = v then z h.choose else false, fun α hα => ?_⟩
      have hw : ∀ p, p ≠ i → (fun p => α (S j0 p)) p = z p := by
        intro p hp
        have hmem : S j0 p ∈ G.vset (j0, {i}) := by
          rw [hvs]; exact mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, by simpa using hp⟩)
        simp only
        rw [hα _ hmem]
        have h : ∃ p', S j0 p' = S j0 p := ⟨p, rfl⟩
        simp only [h, ↓reduceDIte]
        rw [(S j0).injective h.choose_spec]
      exact ⟨(hz _ hw).1, fun _ => (hz _ hw).2⟩
    · rw [hvs]
      refine disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      have hpu : p ∈ uniq S T j0 := by
        by_contra h
        have := hsub (mem_sdiff.2 ⟨mem_univ _, h⟩)
        exact (mem_sdiff.1 hp).2 this
      exact (mem_filter.1 hpu).2 j' hj' hne hv'
  -- counting the clusters
  have hbd : (good.erase j0).card + (if G0 then 1 else 0) ≤ (G.bd T).card := by
    have h1 : ((good.erase j0).image fun j => (j, B j)).card = (good.erase j0).card :=
      card_image_of_injOn fun a _ b _ h => congrArg Prod.fst h
    have h1s : (good.erase j0).image (fun j => (j, B j)) ⊆ G.bd T := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
      exact hmaps j hj
    by_cases h0 : G0
    · obtain ⟨hj0, i, hi, hsub⟩ := h0
      have hnot : (j0, ({i} : Finset (Fin k))) ∉ (good.erase j0).image fun j => (j, B j) := by
        intro h
        obtain ⟨j, hj, he⟩ := mem_image.1 h
        exact (mem_erase.1 hj).1 (congrArg Prod.fst he)
      have := card_le_card (insert_subset (hmaps0 i hj0 hi hsub) h1s)
      rw [card_insert_of_notMem hnot, h1] at this
      simp only [show G0 from ⟨hj0, i, hi, hsub⟩, ite_true]
      exact this
    · simp only [h0, ite_false, add_zero]
      exact h1 ▸ card_le_card h1s
  -- some cluster always exists
  have hone : 1 ≤ (good.erase j0).card + (if G0 then 1 else 0) := by
    by_contra hcon
    push Not at hcon
    have he : (good.erase j0).card = 0 := by omega
    have hG0 : ¬ G0 := fun h => by simp [h] at hcon
    by_cases hj0 : j0 ∈ T
    swap
    · have : good.erase j0 = good := erase_eq_of_notMem fun h => hj0 (mem_filter.1 h).1
      rw [this] at he; omega
    have hother : ∀ j ∈ T, j ≠ j0 → (uniq S T j).card + 3 ≤ k := by
      intro j hj hne
      by_contra h
      have : j ∈ good.erase j0 := mem_erase.2 ⟨hne, mem_filter.2 ⟨hj, by omega⟩⟩
      rw [card_eq_zero.1 he] at this; simp at this
    have hu0 : (uniq S T j0).card + 1 ≤ k := by
      by_contra h
      have hfull : uniq S T j0 = univ := eq_univ_of_card _ (by simp; have := huk j0; omega)
      obtain ⟨i, hi⟩ : ∃ i : Fin k, i ≠ p0 := by
        by_cases h0 : p0 = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
      exact hG0 ⟨hj0, i, hi, by rw [hfull]; simp⟩
    have hU : U + 3 * t ≤ K + 2 := by
      have hs := sum_erase_add T (fun j => (uniq S T j).card) hj0
      have hrest : ∑ j ∈ T.erase j0, (uniq S T j).card + 3 * (T.erase j0).card ≤
          k * (T.erase j0).card := by
        have := sum_le_sum fun j hj => hother j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at this
        linarith
      have hce : (T.erase j0).card + 1 = t := card_erase_add_one hj0
      have : k * (T.erase j0).card + k = K := by rw [hK, ← hce]; ring
      omega
    have ht3 : t ≤ 3 := by omega
    have hN : k * t ≤ N + t := by omega
    have ht2 : t ≤ 2 := by omega
    interval_cases t
    · -- one constraint: it is `j0`, all of whose positions are unique
      obtain ⟨a, ha⟩ := card_eq_one.1 ht.symm
      have : a = j0 := by rw [ha] at hj0; exact (mem_singleton.1 hj0).symm
      subst this
      rw [ha, uniq_single] at hu0
      simp at hu0
    · obtain ⟨a, b, hab, hTab⟩ := card_eq_two.1 ht.symm
      have hpair := uniq_pair_card S hab
      rw [← hTab] at hpair
      have hsum2 : U = (uniq S T a).card + (uniq S T b).card := by
        simp only [U, hTab, sum_pair hab]
      rw [hTab] at hj0
      rcases mem_insert.1 hj0 with rfl | hb
      · have := hother b (by rw [hTab]; simp) (Ne.symm hab)
        omega
      · have hb' := mem_singleton.1 hb
        subst hb'
        have := hother a (by rw [hTab]; simp) hab
        omega
  -- the combination
  have := pred_card_le_card_erase (s := good) (a := j0)
  omega


/-- Overlap in `gFrameX`: the clusters meeting `X` number at most `C(k−1,2) + (k−1)` per
occurrence. -/
theorem nb_card_leX (j0 : Fin m) (Q : (Fin k → Bool) → Prop) (p0 : Fin k) (X : Finset (Fin n)) :
    ((gFrameX P S y j0 Q p0).nb X).card ≤ ((k - 1).choose 2 + (k - 1)) * (slots S X).card := by
  classical
  have hsub : (gFrameX P S y j0 Q p0).nb X ⊆ (slots S X).biUnion fun q =>
      (powersetCard 2 (univ.erase q.2) ∪ powersetCard 1 (univ.erase q.2)).image
        fun B => (q.1, B) := by
    rintro ⟨j, B⟩ hc
    rw [Frame.mem_nb] at hc
    obtain ⟨v, hv, hvX⟩ := not_disjoint_iff.1 hc
    simp only [gFrameX] at hv
    have key : ∀ p, p ∉ B → S j p = v → (B.card = 2 ∨ B.card = 1) →
        (j, B) ∈ (slots S X).biUnion fun q =>
          (powersetCard 2 (univ.erase q.2) ∪ powersetCard 1 (univ.erase q.2)).image
            fun B => (q.1, B) := by
      intro p hp hpv hB
      refine mem_biUnion.2 ⟨(j, p), by simp [slots, hpv, hvX], mem_image.2 ⟨B, ?_, rfl⟩⟩
      have hBs : B ⊆ univ.erase p := fun b hb => mem_erase.2 ⟨by rintro rfl; exact hp hb, mem_univ _⟩
      rcases hB with hB | hB
      · exact mem_union_left _ (mem_powersetCard.2 ⟨hBs, hB⟩)
      · exact mem_union_right _ (mem_powersetCard.2 ⟨hBs, hB⟩)
    split_ifs at hv with h1 h2 h3
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      exact key p (mem_sdiff.1 hp).2 rfl (Or.inr h2.1)
    · simp at hv
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      exact key p (mem_sdiff.1 hp).2 rfl (Or.inl h3)
    · simp at hv
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [mul_comm]
  refine (sum_le_sum fun q _ => card_image_le.trans (card_union_le _ _)).trans ?_
  simp only [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    sum_const, smul_eq_mul, Nat.choose_one_right]
  rfl

/-- The axioms of the canonical CNF plus one clause `C0` local to `j0` (and implied there by `Q`)
are local to the constraints of `gFrameX`. -/
theorem canon_axiomsX (j0 : Fin m) (Q : (Fin k → Bool) → Prop) (p0 : Fin k) (C0 : Clause (Fin n))
    (hC0v : ∀ l ∈ C0, l.1 ∈ univ.image (S j0))
    (hC0 : ∀ α : Fin n → Bool, Q (fun p => α (S j0 p)) → C0.Sat α) (F : Type*) [Field F] :
    ∀ f ∈ clausePoly F '' (canonCNFk P S y ∪ {C0}), ∃ j,
      f.vars ⊆ (gFrameX P S y j0 Q p0).vars j ∧
      ∀ α, (gFrameX P S y j0 Q p0).con j α → MvPolynomial.eval (fun v => bval F (α v)) f = 0 := by
  rintro _ ⟨C, hC, rfl⟩
  rcases hC with ⟨j, z, hz, rfl⟩ | hC
  · refine ⟨j, (vars_clausePoly _).trans ?_, fun α hα => ?_⟩
    · intro v hv
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hv
      obtain ⟨p, -, rfl⟩ := mem_image.1 hl
      exact mem_image_of_mem _ (mem_univ p)
    · rw [eval_clausePoly]
      have hne : (fun p => α (S j p)) ≠ z := fun e => hz (e ▸ hα.1)
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
      refine ⟨(S j p, !z p), mem_image.2 ⟨p, mem_univ _, rfl⟩, ?_⟩
      simp only
      cases h : α (S j p) <;> cases h' : z p <;> simp_all
  · rw [Set.mem_singleton_iff] at hC
    rw [hC]
    refine ⟨j0, (vars_clausePoly _).trans fun v hv => ?_, fun α hα => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hv
      exact hC0v l hl
    · exact (eval_clausePoly C0 α).2 (hC0 α (hα.2 rfl))

/-- **Lemma G with one exceptional constraint.** Let `P` be 2-stifled of arity `k ≥ 3`, and let
`C0` be a clause on the variables of constraint `j0`, implied by a local condition `Q` such that,
for every position `i ≠ p0`, the other `k − 1` positions of `j0` can be fixed so that
`P = y j0` and `Q` hold. If `4|N(T)| > (4k − 5)|T|` for `1 ≤ |T| ≤ s` and every set of at most
`max D k` variables has `L` occurrences with `24(C(k−1,2) + k − 1)L ≤ s`, there is no PC refutation
of degree `≤ D` of the canonical CNF plus `C0`, over any field. -/
theorem lemmaGX (F : Type*) [Field F] {P : (Fin k → Bool) → Bool} (hk : 3 ≤ k)
    (hP : Stifled2 k P) (S : WiringK k n m) (y : Fin m → Bool) (j0 : Fin m)
    (Q : (Fin k → Bool) → Prop) (p0 : Fin k)
    (hQ : ∀ i, i ≠ p0 → ∃ z : Fin k → Bool,
      ∀ w : Fin k → Bool, (∀ p, p ≠ i → w p = z p) → P w = y j0 ∧ Q w)
    (C0 : Clause (Fin n)) (hC0v : ∀ l ∈ C0, l.1 ∈ univ.image (S j0))
    (hC0 : ∀ α : Fin n → Bool, Q (fun p => α (S j0 p)) → C0.Sat α) {s D : ℕ} (hs : 2 ≤ s)
    (hexp : ∀ T : Finset (Fin m), 1 ≤ T.card → T.card ≤ s →
      (4 * k - 5) * T.card < 4 * (nbhdK S T).card)
    (hL : ∀ X : Finset (Fin n), X.card ≤ max D k →
      24 * ((k - 1).choose 2 + (k - 1)) * (slots S X).card ≤ s) :
    ¬ PCRefutes (clausePoly F '' (canonCNFk P S y ∪ {C0})) D := by
  set G := gFrameX P S y j0 Q p0
  have hnb : ∀ X : Finset (Fin n), X.card ≤ max D k →
      2 * ((G.nb X).card : ℝ) ≤ 1 / 12 * s := by
    intro X hX
    have h1 := nb_card_leX P S y j0 Q p0 X
    have h2 := hL X hX
    have : 24 * (G.nb X).card ≤ s := by
      calc 24 * (G.nb X).card ≤ 24 * (((k - 1).choose 2 + (k - 1)) * (slots S X).card) :=
            Nat.mul_le_mul_left _ h1
        _ = 24 * ((k - 1).choose 2 + (k - 1)) * (slots S X).card := by ring
        _ ≤ s := h2
    have : (24 * (G.nb X).card : ℝ) ≤ s := by exact_mod_cast this
    linarith
  refine G.mn_no_refutation (by norm_num : (0 : ℝ) < 1 / 12) hs (fun T hT => ?_)
    (fun X hX => hnb X (hX.trans (le_max_left _ _))) (fun j => hnb _ ?_)
    (canon_axiomsX P S y j0 Q p0 C0 hC0v hC0 F)
  · rcases Nat.eq_zero_or_pos T.card with h0 | hpos
    · simp [h0]
    have := bd_card_geX P S y hk hP j0 Q p0 hQ T hpos (hexp T hpos hT)
    have : (T.card : ℝ) ≤ 12 * (G.bd T).card := by exact_mod_cast this
    linarith
  · refine (card_image_le.trans ?_).trans (le_max_right _ _)
    simp

/-- The condition of `lemmaGX` for a unit literal `x_{S j0 p0} = c`. -/
theorem unit_hQ {P : (Fin k → Bool) → Bool} (hP : Stifled2 k P) (b c : Bool) (p0 : Fin k) :
    ∀ i, i ≠ p0 → ∃ z : Fin k → Bool,
      ∀ w : Fin k → Bool, (∀ p, p ≠ i → w p = z p) → P w = b ∧ w p0 = c := by
  intro i hi
  obtain ⟨z, hz⟩ := hP {i, p0} (card_pair hi) b
  refine ⟨Function.update z p0 c, fun w hw => ⟨hz w fun p hp => ?_, ?_⟩⟩
  · have hpi : p ≠ i := fun h => hp (by simp [h])
    have hp0 : p ≠ p0 := fun h => hp (by simp [h])
    rw [hw p hpi, Function.update_of_ne hp0]
  · rw [hw p0 (Ne.symm hi), Function.update_self]

/-- The condition of `lemmaGX` for a forbidden pattern `x_{S j0} ≠ z0` (`k ≥ 2`). -/
theorem pattern_hQ {P : (Fin k → Bool) → Bool} (hk : 2 ≤ k) (hP : Stifled2 k P) (b : Bool)
    (z0 : Fin k → Bool) (p0 : Fin k) :
    ∀ i, i ≠ p0 → ∃ z : Fin k → Bool,
      ∀ w : Fin k → Bool, (∀ p, p ≠ i → w p = z p) → P w = b ∧ w ≠ z0 := by
  intro i _
  obtain ⟨r, hr⟩ : ∃ r : Fin k, r ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  obtain ⟨z, hz⟩ := hP {i, r} (card_pair (Ne.symm hr)) b
  refine ⟨Function.update z r (!z0 r), fun w hw => ⟨hz w fun p hp => ?_, fun he => ?_⟩⟩
  · have hpi : p ≠ i := fun h => hp (by simp [h])
    have hpr : p ≠ r := fun h => hp (by simp [h])
    rw [hw p hpi, Function.update_of_ne hpr]
  · have := hw r hr
    rw [Function.update_self, he] at this
    cases h : z0 r <;> simp [h] at this

end ClaimsX

end PCLower

namespace PresenceTypical

open Finset MvPolynomial HardHalf PCLower PresenceHard

variable {k n m : ℕ} {P : (Fin k → Bool) → Bool} {y : Fin m → Bool}

/-! ## The clause "lesson `L` is not selected", in the original variables -/

/-- The canonical clause stating that the lesson `L` is not in the cover of `x`: `x_v = c` for the
variable lesson `(v, c)`, and `x_{S j} ≠ z` for the constraint lesson `(j, z)`. -/
def unsel (S : WiringK k n m) : Les n P y → Clause (Fin n)
  | .inl (v, c) => {(v, c)}
  | .inr q => univ.image fun p => (S q.1.1 p, !q.1.2 p)

theorem unsel_sat_iff (S : WiringK k n m) (α : Fin n → Bool) (L : Les n P y) :
    (unsel S L).Sat α ↔ betaL S α L = false := by
  rcases L with ⟨v, c⟩ | q
  · simp only [unsel, Clause.Sat, mem_singleton, exists_eq_left, betaL]
    cases c <;> cases α v <;> simp
  · simp only [unsel, Clause.Sat, mem_image, mem_univ, true_and, betaL, decide_eq_false_iff_not,
      not_forall]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, h⟩
      refine ⟨p, fun h' => ?_⟩
      simp only at h
      rw [h'] at h
      cases q.1.2 p <;> simp at h
    · rintro ⟨p, hp⟩
      refine ⟨_, ⟨p, rfl⟩, ?_⟩
      simp only
      cases h1 : α (S q.1.1 p) <;> cases h2 : q.1.2 p <;> simp_all

/-- `ψ(s_L)` is the clause polynomial of `unsel L`. -/
theorem psiL_eq_clausePoly (F : Type*) [Field F] (S : WiringK k n m) (L : Les n P y) :
    psiL F S L = clausePoly F (unsel S L) := by
  rcases L with ⟨v, c⟩ | q
  · cases c <;> simp [psiL, unsel, clausePoly]
  · simp only [psiL, unsel, clausePoly]
    rw [prod_image fun a _ b _ h => (S q.1.1).injective (congrArg Prod.fst h)]
    refine prod_congr rfl fun p _ => ?_
    cases q.1.2 p <;> simp

/-- The lesson `L` touches the instance: a variable lesson whose variable occurs in some scope,
or any constraint lesson. -/
def Occurs (S : WiringK k n m) : Les n P y → Prop
  | .inl (v, _) => ∃ j p, S j p = v
  | .inr _ => True

/-! ## Lemma G plus one clause, on random wirings -/

/-- Every PC refutation (every field, every target, every occurring lesson `L`) of the canonical
CNF of `maj5` plus the clause `unsel L` has degree `> D₀`. -/
def PCHardX (S : Wiring n m) (D₀ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] (y : Fin m → Bool) (L : Les n maj5 y) (D : ℕ), Occurs S L →
    PCRefutes (clausePoly F '' (canonCNFk maj5 S y ∪ {unsel S L})) D → D₀ < D

/-- Expansion plus the occurrence bound give `PCHardX` (via `lemmaGX`). -/
theorem pcHardX_of {S : Wiring n m} {s a : ℕ} (hs : 2 ≤ s) (ha : 5 ≤ a) (hexp : Expands S s)
    (hH : HeavyOK S a (s / 240)) : PCHardX S a := by
  intro F _ y L D hocc hD
  by_contra hle
  push Not at hle
  have hexp' : ∀ T : Finset (Fin m), 1 ≤ T.card → T.card ≤ s →
      (4 * 5 - 5) * T.card < 4 * (nbhdK (k := 5) S T).card := fun T h1 h2 => hexp T h1 h2
  have hL : ∀ X : Finset (Fin n), X.card ≤ max D 5 →
      24 * ((5 - 1).choose 2 + (5 - 1)) * (slots (k := 5) S X).card ≤ s := by
    intro X hX
    have h1 := hH X (hX.trans (max_le hle ha))
    have h2 := Nat.div_mul_le_self s 240
    have hC : 24 * ((5 - 1).choose 2 + (5 - 1)) = 240 := by norm_num [Nat.choose]
    rw [hC]; nlinarith
  rcases L with ⟨v, c⟩ | ⟨⟨j, z⟩, hz⟩
  · obtain ⟨j0, p0, rfl⟩ := hocc
    refine lemmaGX F (k := 5) (by norm_num) stifled2_maj5 S y j0 (fun w => w p0 = c) p0
      (unit_hQ stifled2_maj5 (y j0) c p0) _ (fun l hl => ?_) (fun α hα => ?_) hs hexp' hL hD
    · rw [show unsel S (.inl (S j0 p0, c) : Les n maj5 y) = {(S j0 p0, c)} from rfl,
        mem_singleton] at hl
      rw [hl]; exact mem_image_of_mem _ (mem_univ _)
    · exact ⟨(S j0 p0, c), mem_singleton_self _, hα⟩
  · refine lemmaGX F (k := 5) (by norm_num) stifled2_maj5 S y j (fun w => w ≠ z) 0
      (pattern_hQ (by norm_num) stifled2_maj5 (y j) z 0) _ (fun l hl => ?_) (fun α hα => ?_)
      hs hexp' hL hD
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hl
      exact mem_image_of_mem _ (mem_univ _)
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 hα
      refine ⟨(S j p, !z p), mem_image.2 ⟨p, mem_univ _, rfl⟩, ?_⟩
      simp only at hp ⊢
      cases h1 : α (S j p) <;> cases h2 : z p <;> simp_all

/-- The constant `Λ' = ⌈960eM + 20eΔ⌉ + 4` (with `M = ⌈64K⁴⌉`). -/
noncomputable def LcX (Δ : ℝ) : ℕ := ⌈960 * Real.exp 1 * Mc Δ + 20 * Real.exp 1 * Δ⌉₊ + 4

open Classical in
/-- **Lemma G plus one clause, for random wirings.** Let `m ≤ Δn` with `Δ ≥ 1`, `M = ⌈64K⁴⌉`,
`K = 4e⁵Δ`, `Λ' = LcX Δ`, and `n ≥ 1200MΛ'`. All but a `(128K⁴ + 480MΛ')/n` fraction of the
wirings satisfy `PCHardX S ⌊n/(240MΛ')⌋`. -/
theorem pcHardX_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 1200 * Mc Δ * LcX Δ ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ PCHardX S (n / (240 * Mc Δ * LcX Δ))).card : ℝ) ≤
      (128 * Kc Δ ^ 4 + 480 * Mc Δ * LcX Δ) / n * Fintype.card (Wiring n m) := by
  set M := Mc Δ with hMdef
  set Λ := LcX Δ with hΛdef
  have hK1 := one_le_Kc hΔ
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hM : 64 * Kc Δ ^ 4 ≤ (M : ℝ) := Nat.le_ceil _
  have hMpos : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  have hΛ4 : 4 ≤ Λ := by simp [hΛdef, LcX]
  have hΛge : 960 * Real.exp 1 * M + 20 * Real.exp 1 * Δ ≤ (Λ : ℝ) := by
    rw [hΛdef, LcX]; push_cast
    have := Nat.le_ceil (960 * Real.exp 1 * Mc Δ + 20 * Real.exp 1 * Δ)
    linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hΛ20 : 20 * Real.exp 1 * Δ ≤ (Λ : ℝ) := by nlinarith [Real.exp_pos 1]
  set s := n / M with hsdef
  set L := s / 240 with hLdef
  set a := L / Λ with hadef
  have ha_eq : a = n / (240 * M * Λ) := by
    rw [hadef, hLdef, hsdef, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; ring_nf
  have hN : 0 < 240 * M * Λ := by positivity
  have ha5 : 5 ≤ a := by
    rw [ha_eq, Nat.le_div_iff_mul_le hN]; nlinarith
  have hs2 : 2 ≤ s := by
    have : 240 * Λ * 5 ≤ s := by
      rw [hsdef, Nat.le_div_iff_mul_le (by omega)]; nlinarith
    omega
  have hn40 : 40 ≤ n := by nlinarith
  have han : a ≤ n := by rw [ha_eq]; exact Nat.div_le_self _ _
  have hΛa : Λ * a ≤ L + 1 := by
    have := Nat.div_mul_le_self L Λ; rw [← hadef] at this; nlinarith
  have hsub : (univ.filter fun S : Wiring n m => ¬ PCHardX S (n / (240 * M * Λ))) ⊆
      (univ.filter fun S : Wiring n m => ¬ Expands S s) ∪
        (univ.filter fun S : Wiring n m => ¬ HeavyOK S a L) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_union] at hS ⊢
    by_contra h
    push Not at h
    apply hS
    rw [← ha_eq]
    exact pcHardX_of hs2 ha5 h.1 h.2
  refine (Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
  push_cast
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hE : ((univ.filter fun S : Wiring n m => ¬ Expands S s).card : ℝ) ≤
      128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) := by
    refine card_not_expands_le hΔ hm (by omega) ?_
    have : M * s ≤ n := Nat.mul_div_le n M
    calc 64 * Kc Δ ^ 4 * (s : ℝ) ≤ M * s := by gcongr
      _ ≤ n := by exact_mod_cast this
  have hH : ((univ.filter fun S : Wiring n m => ¬ HeavyOK S a L).card : ℝ) ≤
      480 * M * Λ / n * Fintype.card (Wiring n m) := by
    refine (card_not_heavy_le hn40 han).trans ?_
    gcongr
    have hT := heavy_term hΔ hm (by omega) (by omega : 1 ≤ a) hΛa hΛ20
    refine hT.trans ?_
    have hap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hna : (n : ℝ) ≤ 480 * M * Λ * a := by
      have h1 := Nat.div_add_mod n (240 * M * Λ)
      have h2 := Nat.mod_lt n hN
      rw [← ha_eq] at h1
      have : n ≤ 480 * M * Λ * a := by nlinarith
      exact_mod_cast this
    have h2Λ : 960 * Real.exp 1 * M * Λ ≤ (2 : ℝ) ^ Λ := by
      have h1 : ((Λ ^ 2 : ℕ) : ℝ) ≤ ((2 ^ Λ : ℕ) : ℝ) := by exact_mod_cast sq_le_two_pow hΛ4
      push_cast at h1
      have : 960 * Real.exp 1 * M * Λ ≤ (Λ : ℝ) * Λ := by
        have hΛ0 : (0 : ℝ) ≤ Λ := by positivity
        have : 960 * Real.exp 1 * M ≤ (Λ : ℝ) := by nlinarith [Real.exp_pos 1]
        nlinarith
      nlinarith
    have hbase : (n : ℝ) * Real.exp 1 / a * (1 / 2) ^ Λ ≤ 1 / 2 := by
      rw [one_div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2pos : (0 : ℝ) < 2 ^ Λ := by positivity
      nlinarith [Real.exp_pos 1]
    have hb0 : 0 ≤ (n : ℝ) * Real.exp 1 / a * (1 / 2) ^ Λ := by positivity
    calc ((n : ℝ) * Real.exp 1 / a * (1 / 2) ^ Λ) ^ a ≤ (1 / 2) ^ a := by gcongr
      _ ≤ 1 / a := by
          rw [one_div_pow, one_div_le_one_div (by positivity) hap]
          exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ 480 * M * Λ / n := by
          rw [div_le_div_iff₀ hap hnpos]; linarith
  have := add_le_add hE hH
  calc _ ≤ _ := this
    _ = _ := by ring


/-! ## Covers at `t = 1` in the state `ind W` -/

section Cover

variable {α : Type*} [DecidableEq α]

/-- A sub-multiset of the curriculum that covers `W` exactly is a lived past of `ind W`, when every
lesson of the curriculum meets `W` (all other lessons are then blocked). -/
theorem lived_of_cover {C : ℕ} (hC : 1 ≤ C) {c S : Multiset (Finset α)} {W : Finset α}
    (hmeet : ∀ U ∈ c, (U ∩ W).Nonempty) (hS : S ≤ c) (hcnt : D1.cnt S = D1.ind W) :
    D1.Lived 1 C c (D1.ind W) S := by
  refine (D1.lived_iff hC c _ S).2 ⟨hS, fun T hT => ?_, hcnt.symm, fun T hT hP => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hmeet T (Multiset.mem_of_le hS hT); exact ⟨p, (mem_inter.1 hp).1⟩
  · have hT' := Multiset.mem_of_le (Multiset.sub_le_self _ _) hT
    have := D1.load_ind_pos' (hmeet T hT')
    exact absurd hP.1 (by omega)
  · rw [D1.degenerate_one_iff, hcnt]; intro p; unfold D1.ind; split_ifs <;> omega

/-- **Deniability in the state `ind W` is exact cover without the lesson**, when every lesson of
the curriculum meets `W`. -/
theorem deniable_ind_iff {C : ℕ} (hC : 1 ≤ C) {c : Multiset (Finset α)} {W T : Finset α}
    (hmeet : ∀ U ∈ c, (U ∩ W).Nonempty) :
    D1.Deniable 1 C c (D1.ind W) T ↔ ∃ S ≤ c.erase T, D1.cnt S = D1.ind W := by
  unfold D1.Deniable
  constructor
  · rintro ⟨S, hL⟩
    obtain ⟨hSc, -, hg, -, -⟩ := (D1.lived_iff hC _ _ S).1 hL
    exact ⟨S, hSc, hg.symm⟩
  · rintro ⟨S, hSc, hS⟩
    exact ⟨S, lived_of_cover hC (fun U hU => hmeet U (Multiset.mem_of_le (Multiset.erase_le T c) hU))
      hSc hS⟩

theorem cnt_map_fin {ι : Type*} (f : ι → Finset α) (U : Finset ι) (q : α) :
    D1.cnt (U.val.map f) q = (U.filter fun i => q ∈ f i).card := by
  unfold D1.cnt
  rw [Multiset.filter_map, Multiset.card_map]
  simp only [Function.comp_def]
  rfl

end Cover

theorem exactAt_iff_card {ι π : Type*} [Fintype ι] [DecidableEq ι] (mem : ι → π → Bool)
    (β : ι → Bool) (p : π) :
    ExactAt mem β p ↔ (univ.filter fun i => mem i p = true ∧ β i = true).card = 1 := by
  rw [card_eq_one]
  constructor
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => hu j h, fun h => h ▸ hi⟩
  · rintro ⟨i, hi⟩
    have hmem : ∀ j, (mem j p = true ∧ β j = true) ↔ j = i := fun j => by
      have h := Finset.ext_iff.1 hi j
      simpa using h
    exact ⟨i, (hmem i).2 rfl, fun j hj => (hmem j).1 hj⟩

/-! ## Exact covers of `E(S, y)` are the covers of solutions -/

/-- At `u_v`, exactly one of `A_v`, `B_v` is selected. -/
theorem exact_var (S : WiringK k n m) {β : Les n P y → Bool}
    (hβ : ∀ p, ExactAt (lmem S) β p) (v : Fin n) :
    β (.inl (v, true)) = !β (.inl (v, false)) := by
  obtain ⟨L, ⟨hL, hβL⟩, hu⟩ := hβ (.inl v)
  rcases L with ⟨v', c⟩ | q
  · simp only [lmem, decide_eq_true_eq] at hL
    subst hL
    cases c
    · have h2 : β (.inl (v', true)) = false := by
        by_contra h
        have := hu (.inl (v', true)) ⟨by simp [lmem], by simpa using h⟩
        simp at this
      rw [h2, hβL]; rfl
    · have h2 : β (.inl (v', false)) = false := by
        by_contra h
        have := hu (.inl (v', false)) ⟨by simp [lmem], by simpa using h⟩
        simp at this
      rw [h2, hβL]; rfl
  · simp [lmem] at hL

/-- A selected constraint lesson `(j, z)` reads `z` on the selected variable lessons. -/
theorem exact_con (S : WiringK k n m) {β : Les n P y → Bool}
    (hβ : ∀ p, ExactAt (lmem S) β p) {j : Fin m} {z : Fin k → Bool} (hz : P z = y j)
    (hon : β (.inr ⟨(j, z), hz⟩) = true) : ∀ i, β (.inl (S j i, false)) = z i := by
  intro i
  have hoff : β (.inl (S j i, z i)) = false := by
    obtain ⟨M, -, hM⟩ := hβ (.inr (.inr (j, i, z i)))
    by_contra h
    have e1 := hM (.inl (S j i, z i)) ⟨by simp [lmem], by simpa using h⟩
    have e2 := hM (.inr ⟨(j, z), hz⟩) ⟨by simp [lmem], hon⟩
    rw [← e2] at e1
    exact absurd e1 (by simp)
  cases hzi : z i
  · rw [hzi] at hoff; exact hoff
  · rw [hzi] at hoff
    have := exact_var S hβ (S j i)
    rw [hoff] at this
    cases h : β (.inl (S j i, false))
    · rw [h] at this; simp at this
    · rfl

/-- **An exact cover of `E(S, y)` is the cover of a solution**: the point
`x_v = β(A_v)` selects exactly the lessons of `β`. -/
theorem exact_eq_betaL (S : WiringK k n m) {β : Les n P y → Bool}
    (hβ : ∀ p, ExactAt (lmem S) β p) (L : Les n P y) :
    β L = betaL S (fun v => β (.inl (v, false))) L := by
  rcases L with ⟨v, c⟩ | ⟨⟨j, z⟩, hz⟩
  · cases c
    · simp [betaL]
    · rw [exact_var S hβ v]; simp [betaL]
  · simp only [betaL]
    by_cases hon : β (.inr ⟨(j, z), hz⟩) = true
    · rw [hon]; exact (decide_eq_true (exact_con S hβ hz hon)).symm
    · rw [Bool.not_eq_true] at hon
      rw [hon]
      symm
      rw [decide_eq_false_iff_not]
      intro hx
      obtain ⟨L', ⟨hL', hβL'⟩, -⟩ := hβ (.inr (.inl j))
      rcases L' with ⟨v', c⟩ | ⟨⟨j', z'⟩, hz'⟩
      · simp [lmem] at hL'
      simp only [lmem, decide_eq_true_eq] at hL'
      subst hL'
      have := exact_con S hβ hz' hβL'
      have hzz : z' = z := funext fun i => (this i).symm.trans (hx i)
      subst hzz
      rw [hon] at hβL'; exact absurd hβL' (by simp)

theorem exact_sol (S : WiringK k n m) {β : Les n P y → Bool}
    (hβ : ∀ p, ExactAt (lmem S) β p) :
    ∀ j, P (fun i => β (.inl (S j i, false))) = y j := by
  intro j
  obtain ⟨L, ⟨hL, hβL⟩, -⟩ := hβ (.inr (.inl j))
  rcases L with ⟨v', c⟩ | ⟨⟨j', z⟩, hz⟩
  · simp [lmem] at hL
  simp only [lmem, decide_eq_true_eq] at hL
  subst hL
  rw [show (fun i => β (.inl (S j' i, false))) = z from funext (exact_con S hβ hz hβL)]
  exact hz

/-! ## The curriculum with natural absent lessons -/

/-- Lessons of the extended curriculum: the lessons of `E(S, y)` and `q` further lessons. -/
abbrev LesX (n : ℕ) (P : (Fin k → Bool) → Bool) (y : Fin m → Bool) (q : ℕ) := Les n P y ⊕ Fin q

/-- Decidable equality of the extended ports (stated explicitly: default instance search exceeds
its size limit inside predicates on lessons). -/
instance instDecEqPortX (k n m r : ℕ) : DecidableEq (PortX k n m r) := inferInstance

/-- Port membership: the gadget lessons on the gadget ports, and the further lessons `R i` on any
ports (gadget ports `inl p` and extra ports `inr x`). -/
def memX (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r)) :
    LesX n P y q → PortX k n m r → Bool
  | .inl L, .inl p => lmem S L p
  | .inl _, .inr _ => false
  | .inr i, x => decide (x ∈ R i)

/-- The lesson as a set of ports. -/
def lessonX (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r))
    (L : LesX n P y q) : Finset (PortX k n m r) :=
  univ.filter fun x => memX S R L x = true

variable (P y) in
/-- The extended curriculum `E(S, y) + R`. -/
def currT (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r)) :
    Multiset (Finset (PortX k n m r)) :=
  (univ : Finset (LesX n P y q)).val.map (lessonX S R)

theorem lessonX_inr (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r)) (i : Fin q) :
    lessonX (P := P) (y := y) S R (.inr i) = R i := by
  ext x; unfold lessonX; rw [Finset.mem_filter]; simp [memX]

theorem lessonX_inl (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r))
    (L : Les n P y) : lessonX (P := P) (y := y) S R (.inl L) = (lessonSet S L).map Function.Embedding.inl := by
  ext x
  unfold lessonX; rw [Finset.mem_filter]
  rcases x with p | x <;> simp [memX, lessonSet]

/-- `R` sticks out of the gadget: every further lesson meets the gadget ports and an extra port. -/
def SticksOut {r q : ℕ} (R : Fin q → Finset (PortX k n m r)) : Prop :=
  ∀ i, (∃ p, Sum.inl p ∈ R i) ∧ ∃ x, Sum.inr x ∈ R i

theorem lessonX_meet (S : WiringK k n m) {r q : ℕ} {R : Fin q → Finset (PortX k n m r)}
    (hR : SticksOut R) (L : LesX n P y q) :
    (lessonX S R L ∩ WstarX r).Nonempty := by
  rcases L with L | i
  · obtain ⟨p, hp⟩ := lessonSet_nonempty S L
    exact ⟨.inl p, by simp [lessonX_inl, hp, WstarX, Wstar]⟩
  · obtain ⟨⟨p, hp⟩, -⟩ := hR i
    exact ⟨.inl p, by simp [lessonX_inr, hp, WstarX, Wstar]⟩

/-- `β` is an exact cover of the gadget ports that selects no lesson with an extra port. -/
def CoverX (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r))
    (β : LesX n P y q → Bool) : Prop :=
  (∀ p, ExactAt (fun L p => memX S R L (.inl p)) β p) ∧
    ∀ L x, memX S R L (.inr x) = true → β L = false

theorem cnt_coverX (S : WiringK k n m) {r q : ℕ} {R : Fin q → Finset (PortX k n m r)}
    {β : LesX n P y q → Bool} (hβ : CoverX S R β) :
    D1.cnt ((univ.filter fun L => β L = true).val.map (lessonX S R)) = D1.ind (WstarX r) := by
  funext x
  rw [cnt_map_fin]
  rcases x with p | x
  · have h := (exactAt_iff_card _ _ _).1 (hβ.1 p)
    have e : ((univ.filter fun L => β L = true).filter
        fun (L : LesX n P y q) => (Sum.inl p : PortX k n m r) ∈ lessonX S R L) =
        univ.filter fun L => memX S R L (.inl p) = true ∧ β L = true := by
      ext L; simp [lessonX, and_comm]
    rw [e, h]; simp [D1.ind, mem_WstarX_iff]
  · have e : ((univ.filter fun L => β L = true).filter
        fun (L : LesX n P y q) => (Sum.inr x : PortX k n m r) ∈ lessonX S R L) = ∅ := by
      ext L
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hL hx
      have := hβ.2 L x (by simpa [lessonX] using hx)
      rw [hL] at this; exact absurd this (by simp)
    rw [e]; simp [D1.ind, mem_WstarX_iff]

theorem coverX_of_cnt (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r))
    (U : Finset (LesX n P y q))
    (hU : D1.cnt (U.val.map (lessonX S R)) = D1.ind (WstarX r)) :
    CoverX S R fun L => decide (L ∈ U) := by
  refine ⟨fun p => ?_, fun L x hx => ?_⟩
  · rw [exactAt_iff_card]
    have h := congrFun hU (.inl p)
    rw [cnt_map_fin] at h
    have e : (U.filter fun (L : LesX n P y q) => (Sum.inl p : PortX k n m r) ∈ lessonX S R L) =
        univ.filter fun L => memX S R L (.inl p) = true ∧ decide (L ∈ U) = true := by
      ext L; simp [lessonX, and_comm]
    rw [← e, h]; simp [D1.ind, mem_WstarX_iff]
  · have h := congrFun hU (.inr x)
    rw [cnt_map_fin] at h
    simp only [D1.ind, mem_WstarX_iff, Sum.isLeft_inr, Bool.false_eq_true, ite_false] at h
    simp only [decide_eq_false_iff_not]
    intro hL
    have hpos : 0 < (U.filter
        fun (L : LesX n P y q) => (Sum.inr x : PortX k n m r) ∈ lessonX S R L).card :=
      card_pos.2 ⟨L, mem_filter.2 ⟨hL, by simpa [lessonX] using hx⟩⟩
    omega

/-- **Deniability is an exact cover avoiding the lesson.** In the state `ind W` (gadget ports at
1, extra ports at 0), the lesson `L0` of `E(S, y) + R` is deniable iff some exact cover of the
gadget ports by lessons without extra ports does not select `L0`. -/
theorem deniable_iff_coverX {C : ℕ} (hC : 1 ≤ C) (S : WiringK k n m) {r q : ℕ}
    {R : Fin q → Finset (PortX k n m r)} (hR : SticksOut R) (L0 : LesX n P y q) :
    D1.Deniable 1 C (currT P y S R) (D1.ind (WstarX r)) (lessonX S R L0) ↔
      ∃ β, CoverX S R β ∧ β L0 = false := by
  have hmeet : ∀ U ∈ currT P y S R, (U ∩ WstarX r).Nonempty := by
    intro U hU
    obtain ⟨L, -, rfl⟩ := Multiset.mem_map.1 hU
    exact lessonX_meet S hR L
  rw [deniable_ind_iff hC hmeet]
  have herase : (currT P y S R).erase (lessonX S R L0) =
      (univ.erase L0 : Finset (LesX n P y q)).val.map (lessonX S R) := by
    rw [currT, erase_val, Multiset.map_erase_of_mem _ _ (mem_univ L0)]
  rw [herase]
  constructor
  · rintro ⟨T, hle, hcnt⟩
    obtain ⟨u, hu, rfl⟩ := le_map_exists _ _ hle
    have hnd : u.Nodup := Multiset.nodup_of_le hu (univ.erase L0).nodup
    set U : Finset (LesX n P y q) := ⟨u, hnd⟩
    refine ⟨fun L => decide (L ∈ U), coverX_of_cnt S R U hcnt, ?_⟩
    simp only [decide_eq_false_iff_not]
    intro h
    exact Finset.notMem_erase L0 _ (Multiset.mem_of_le hu h)
  · rintro ⟨β, hβ, h0⟩
    refine ⟨_, Multiset.map_le_map ?_, cnt_coverX S hβ⟩
    rw [val_le_iff]
    intro L hL
    exact mem_erase.2 ⟨fun h => by rw [h] at hL; simp [h0] at hL, mem_univ _⟩

/-- A further lesson is never selected by such a cover; on the gadget lessons the cover is exact. -/
theorem coverX_gadget (S : WiringK k n m) {r q : ℕ} {R : Fin q → Finset (PortX k n m r)}
    (hR : SticksOut R) {β : LesX n P y q → Bool} (hβ : CoverX S R β) :
    (∀ i, β (.inr i) = false) ∧ ∀ p, ExactAt (lmem S) (fun L => β (.inl L)) p := by
  have hoff : ∀ i, β (.inr i) = false := by
    intro i
    obtain ⟨-, x, hx⟩ := hR i
    exact hβ.2 (.inr i) x (by simp [memX, hx])
  refine ⟨hoff, fun p => ?_⟩
  obtain ⟨L, ⟨hL, hβL⟩, hu⟩ := hβ.1 p
  rcases L with L | i
  · refine ⟨L, ⟨hL, hβL⟩, fun L' hL' => ?_⟩
    exact Sum.inl_injective (hu (.inl L') hL')
  · rw [hoff] at hβL; exact absurd hβL (by simp)

/-- The cover of a solution, extended by "no further lesson", is a `CoverX`. -/
theorem coverX_of_sol (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r))
    {x : Fin n → Bool} (hx : ∀ j, P (fun i => x (S j i)) = y j) :
    CoverX (P := P) (y := y) (q := q) S R (Sum.elim (betaL S x) fun _ => false) := by
  refine ⟨fun p => ?_, fun L x' hL => ?_⟩
  · have h : ExactAt (lmem (P := P) (y := y) S) (betaL S x) p := by
      rcases p with v | j | ⟨j, i, b⟩
      · exact exact_u S x v
      · exact exact_q S x j (hx j)
      · exact exact_e S x j i b (hx j)
    obtain ⟨L, ⟨hL, hβL⟩, hu⟩ := h
    refine ⟨.inl L, ⟨hL, hβL⟩, fun L' ⟨hL', hβ'⟩ => ?_⟩
    rcases L' with L' | i
    · exact congrArg Sum.inl (hu L' ⟨hL', hβ'⟩)
    · simp at hβ'
  · rcases L with L | i
    · simp [memX] at hL
    · rfl

/-- **Presence is frozenness.** In the state `ind W`, the gadget lesson `L0` is undeniable iff every
solution of `P(x_{S j}) = y j` selects it (every solution agrees with the lesson: `x_v = 1 − c` for
`(v, c)`, `x_{S j} = z` for `(j, z)`). The further lessons never matter. -/
theorem undeniable_iff_frozen {C : ℕ} (hC : 1 ≤ C) (S : WiringK k n m) {r q : ℕ}
    {R : Fin q → Finset (PortX k n m r)} (hR : SticksOut R) (L0 : Les n P y) :
    D1.Undeniable 1 C (currT P y S R) (D1.ind (WstarX r)) (lessonX S R (.inl L0)) ↔
      ∀ x : Fin n → Bool, (∀ j, P (fun i => x (S j i)) = y j) → betaL S x L0 = true := by
  unfold D1.Undeniable
  rw [deniable_iff_coverX hC S hR]
  constructor
  · intro h x hx
    by_contra h0
    exact h ⟨_, coverX_of_sol S R hx, by simpa using h0⟩
  · rintro h ⟨β, hβ, h0⟩
    obtain ⟨-, hg⟩ := coverX_gadget S hR hβ
    have := h (fun v => β (.inl (.inl (v, false)))) (exact_sol S hg)
    have e := exact_eq_betaL S hg L0
    rw [← e] at this
    rw [this] at h0; exact absurd h0 (by simp)

/-- **The honest past.** For a solution `x*` (e.g. the hidden point of a planted target), the
cover of `x*` is a lived past of `ind W` in `E(S, y) + R`, of any curriculum between the cover and
`E(S, y) + R`: every further lesson is blocked because it meets the state. -/
theorem lived_honest {C : ℕ} (hC : 1 ≤ C) (S : WiringK k n m) {r q : ℕ}
    {R : Fin q → Finset (PortX k n m r)} (hR : SticksOut R) {x : Fin n → Bool}
    (hx : ∀ j, P (fun i => x (S j i)) = y j) {c : Multiset (Finset (PortX k n m r))}
    (hc1 : (univ.filter fun L : LesX n P y q => Sum.elim (betaL S x) (fun _ => false) L = true).val.map
      (lessonX S R) ≤ c) (hc2 : c ≤ currT P y S R) :
    D1.Lived 1 C c (D1.ind (WstarX r))
      ((univ.filter fun L : LesX n P y q => Sum.elim (betaL S x) (fun _ => false) L = true).val.map
        (lessonX S R)) := by
  refine lived_of_cover hC (fun U hU => ?_) hc1 (cnt_coverX S (coverX_of_sol S R hx))
  obtain ⟨L, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le hc2 hU)
  exact lessonX_meet S hR L


/-! ## The presence certificate CNF of the extended curriculum -/

variable (n P y) in
/-- The number of lessons of `E(S, y) + R`. -/
noncomputable def nX (q : ℕ) : ℕ := Fintype.card (LesX n P y q)

variable (n P y) in
/-- The indexing of the lessons of `E(S, y) + R` by `Fin (nX n P y q)`. -/
noncomputable def eX (q : ℕ) : LesX n P y q ≃ Fin (nX n P y q) := Fintype.equivFin _

/-- **The presence certificate CNF of the lesson `L0`** in the state `ind W` of `E(S, y) + R`: one
variable per lesson; for every gadget port the exact-cover clauses over all lessons through it
(further lessons included); for every lesson with an extra port (a port at 0) the unit clause
`¬s_L`; and the unit clause `¬s_{L0}`. It is satisfiable iff `L0` is deniable
(`undeniable_iff_presCNF_unsat`). -/
noncomputable def presCNF (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r))
    (L0 : LesX n P y q) : Set (Clause (Fin (nX n P y q))) :=
  ecCNF (fun i p => memX S R ((eX n P y q).symm i) (.inl p)) ∪
    {C | ∃ i x, memX S R ((eX n P y q).symm i) (.inr x) = true ∧ C = {(i, false)}} ∪
    {{(eX n P y q L0, false)}}

theorem sat_unit {ι : Type*} (β : ι → Bool) (i : ι) : Clause.Sat {(i, false)} β ↔ β i = false := by
  simp [Clause.Sat]

theorem presCNF_sat_iff (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r))
    (L0 : LesX n P y q) :
    (∃ β : Fin (nX n P y q) → Bool, ∀ C ∈ presCNF S R L0, C.Sat β) ↔
      ∃ β, CoverX S R β ∧ β L0 = false := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨fun L => β (eX n P y q L), ⟨fun p => ?_, fun L x hx => ?_⟩, ?_⟩
    · have hex := (ecCNF_sat_iff _ β).1 fun C hC => hβ C (Or.inl (Or.inl hC))
      rw [← exactAt_equiv (eX n P y q)]
      simpa using hex p
    · have := hβ {(eX n P y q L, false)} (Or.inl (Or.inr ⟨_, x, by simpa using hx, rfl⟩))
      exact (sat_unit _ _).1 this
    · exact (sat_unit _ _).1 (hβ _ (Or.inr rfl))
  · rintro ⟨β, hβ, h0⟩
    refine ⟨fun i => β ((eX n P y q).symm i), fun C hC => ?_⟩
    rcases hC with (hC | ⟨i, x, hx, rfl⟩) | hC
    · exact (ecCNF_sat_iff _ _).2 (fun p => (exactAt_equiv (eX n P y q) _ _ p).2 (hβ.1 p)) C hC
    · exact (sat_unit _ _).2 (hβ.2 _ x hx)
    · rw [Set.mem_singleton_iff] at hC
      rw [hC, sat_unit]
      simpa using h0

/-- **Presence is unsatisfiability of the certificate CNF.** -/
theorem undeniable_iff_presCNF_unsat {C : ℕ} (hC : 1 ≤ C) (S : WiringK k n m) {r q : ℕ}
    {R : Fin q → Finset (PortX k n m r)} (hR : SticksOut R) (L0 : LesX n P y q) :
    D1.Undeniable 1 C (currT P y S R) (D1.ind (WstarX r)) (lessonX S R L0) ↔
      ¬ ∃ β : Fin (nX n P y q) → Bool, ∀ Cl ∈ presCNF S R L0, Cl.Sat β := by
  unfold D1.Undeniable
  rw [deniable_iff_coverX hC S hR, presCNF_sat_iff]

/-! ## Transfer of the certificate CNF to the canonical CNF plus one clause -/

theorem pc_ax_mono {F : Type*} [Field F] {Ax Ax' : Set (MvPolynomial (Fin n) F)} (hA : Ax ⊆ Ax')
    {D : ℕ} {p : MvPolynomial (Fin n) F} (h : PCDerivable Ax D p) : PCDerivable Ax' D p := by
  induction h with
  | ax hp hd => exact .ax (hA hp) hd
  | bool i h2 => exact .bool i h2
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mul i _ hd ih => exact .mul i ih hd

/-- Exactness at a gadget port transfers to `E(S, y) + R` when no further lesson is selected. -/
theorem exactX_of_exact (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r))
    {β : Les n P y → Bool} {p : Port k n m} (h : ExactAt (lmem S) β p) :
    ExactAt (fun (L : LesX n P y q) p => memX S R L (.inl p)) (Sum.elim β fun _ => false) p := by
  obtain ⟨L, ⟨hL, hβL⟩, hu⟩ := h
  refine ⟨.inl L, ⟨hL, hβL⟩, fun L' ⟨hL', hβ'⟩ => ?_⟩
  rcases L' with L' | i
  · exact congrArg Sum.inl (hu L' ⟨hL', hβ'⟩)
  · simp at hβ'

/-- **Transfer.** Over any field, a degree-`D` PC refutation of the presence certificate CNF of the
gadget lesson `L0` gives a degree-`k · max(D, 2)` PC refutation of the canonical CNF of
`P(x_{S j}) = y j` plus the clause `unsel L0`. The substitution is the one of `gadget_to_canon` on
the gadget lessons, and `s_L ↦ 0` on the further lessons. -/
theorem pres_to_canon (F : Type*) [Field F] (hk : 1 ≤ k) (S : WiringK k n m) {r q : ℕ}
    (R : Fin q → Finset (PortX k n m r)) (L0 : Les n P y) {D : ℕ}
    (h : PCRefutes (clausePoly F '' presCNF S R (.inl L0 : LesX n P y q)) D) :
    PCRefutes (clausePoly F '' (canonCNFk P S y ∪ {unsel S L0})) (k * max D 2) := by
  set Ax := clausePoly F '' (canonCNFk P S y ∪ {unsel S L0})
  set D' := k * max D 2 with hD'
  have h2 : 2 ≤ D' := by
    have := Nat.mul_le_mul hk (le_max_right D 2); omega
  have hkD : k ≤ D' := by
    have := Nat.mul_le_mul_left k (show 1 ≤ max D 2 by omega); omega
  have hn : 0 < n := by
    rcases L0 with ⟨v, c⟩ | q'
    · exact lt_of_le_of_lt (Nat.zero_le _) v.2
    · exact lt_of_le_of_lt (Nat.zero_le _) (S q'.1.1 ⟨0, hk⟩).2
  have hsub : clausePoly F '' canonCNFk P S y ⊆ Ax :=
    Set.image_mono Set.subset_union_left
  have h0 : PCDerivable Ax D' 0 := pc_zero_of_var ⟨0, hn⟩ h2
  have h0c : PCDerivable (clausePoly F '' canonCNFk P S y) D' 0 := pc_zero_of_var ⟨0, hn⟩ h2
  set e := eX n P y q
  set ψ : Fin (nX n P y q) → MvPolynomial (Fin n) F :=
    fun i => Sum.elim (psiL F S) (fun _ => 0) (e.symm i) with hψ
  set βx : (Fin n → Bool) → Fin (nX n P y q) → Bool :=
    fun α i => Sum.elim (betaL S α) (fun _ => false) (e.symm i) with hβx
  have he : ∀ i, (ψ i).totalDegree ≤ k := by
    intro i
    simp only [hψ]
    cases e.symm i with
    | inl L => exact totalDegree_psiL hk S L
    | inr j => simp
  have hev1 : ∀ (α : Fin n → Bool) i,
      eval (fun u => bval F (α u)) (ψ i) = bval F (βx α i) := by
    intro α i
    simp only [hψ, hβx]
    cases e.symm i with
    | inl L => exact eval_psiL S α L
    | inr j => simp [bval]
  have hev : ∀ (α : Fin n → Bool) (f : MvPolynomial (Fin (nX n P y q)) F),
      eval (fun u => bval F (α u)) (bind₁ ψ f) = eval (fun i => bval F (βx α i)) f := by
    intro α f
    rw [eval_bind₁']
    simp only [hev1]
  have := pc_subst (Ax := Ax) ψ he (Nat.mul_le_mul_left k (le_max_left D 2)) ?_ ?_ h
  · rw [map_one] at this; exact this
  · rintro _ ⟨C, hC, rfl⟩ hdC
    have hdeg : (bind₁ ψ (clausePoly F C)).totalDegree ≤ D' :=
      (totalDegree_bind₁_le _ he _).trans
        ((Nat.mul_le_mul_left k hdC).trans (Nat.mul_le_mul_left k (le_max_left D 2)))
    rcases hC with (hC | ⟨i, x, hx, rfl⟩) | hC
    · -- an exact-cover clause of a gadget port
      obtain ⟨p, hmem, hsat⟩ := ecCNF_port hC
      have hz : ∀ α : Fin n → Bool, ExactAt (lmem (P := P) (y := y) S) (betaL S α) p →
          eval (fun v => bval F (α v)) (bind₁ ψ (clausePoly F C)) = 0 := by
        intro α hα
        rw [hev]
        refine (eval_clausePoly (F := F) C (βx α)).2 (hsat _ ?_)
        exact (exactAt_equiv e (fun (L : LesX n P y q) p => memX S R L (.inl p)) _ p).2
          (exactX_of_exact S R hα)
      have hloc : ∀ j, (p = .inr (.inl j) ∨ ∃ i b, p = .inr (.inr (j, i, b))) →
          ∀ α β : Fin n → Bool, (∀ i, α (S j i) = β (S j i)) →
            eval (fun v => bval F (α v)) (bind₁ ψ (clausePoly F C)) =
              eval (fun v => bval F (β v)) (bind₁ ψ (clausePoly F C)) := by
        intro j hp α β hαβ
        rw [hev, hev]
        refine eval_clausePoly_congr C fun l hl => ?_
        have hm := hmem l hl
        simp only [hβx]
        revert hm
        cases e.symm l.1 with
        | inl L => intro hm; exact betaL_local S hαβ hp hm
        | inr j' => intro _; rfl
      have hdC' : PCDerivable Ax D' (bind₁ ψ (clausePoly F C)) := by
        rcases p with v | j | ⟨j, i, b⟩
        · exact bool_complete h2 h0 hdeg fun α => hz α (exact_u S α v)
        · exact pc_ax_mono hsub (local_complete P S y j hkD h2 h0c hdeg (hloc j (Or.inl rfl))
            fun α hα => hz α (exact_q S α j hα))
        · exact pc_ax_mono hsub (local_complete P S y j hkD h2 h0c hdeg
            (hloc j (Or.inr ⟨i, b, rfl⟩)) fun α hα => hz α (exact_e S α j i b hα))
      exact hdC'
    · -- the unit clause of a further lesson
      refine bool_complete h2 h0 hdeg fun α => ?_
      rw [hev]
      refine (eval_clausePoly (F := F) _ (βx α)).2 ⟨(i, false), mem_singleton_self _, ?_⟩
      simp only [hβx]
      revert hx
      cases e.symm i with
      | inl L => intro hx; simp [memX] at hx
      | inr j' => intro _; rfl
    · -- the unit clause of `L0`
      rw [Set.mem_singleton_iff] at hC
      subst hC
      have e1 : bind₁ ψ (clausePoly F {(e (.inl L0), false)}) = clausePoly F (unsel S L0) := by
        simp only [clausePoly, prod_singleton, Bool.false_eq_true, ite_false, bind₁_X_right, hψ,
          Equiv.symm_apply_apply, Sum.elim_inl]
        exact psiL_eq_clausePoly F S L0
      rw [e1]
      refine .ax ⟨unsel S L0, Or.inr rfl, rfl⟩ ?_
      rw [← psiL_eq_clausePoly]
      exact (totalDegree_psiL hk S L0).trans hkD
  · intro _ i
    refine bool_complete h2 h0 ((totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans
      ?_) ((he i).trans hkD))) fun α => ?_
    · have := he i
      have : 2 * k ≤ D' := by rw [hD', mul_comm k]; exact Nat.mul_le_mul_right k (le_max_right D 2)
      omega
    · rw [map_sub, map_pow, hev1]
      cases βx α i <;> simp [bval]

/-! ## Width and size -/

theorem card_les_through_le (S : WiringK 5 n m) (p : Port 5 n m) :
    (univ.filter fun L : Les n maj5 y => lmem S L p = true).card ≤ 16 := by
  have hC := gCNF_maj5_width S y (posClause (gMem S) p) (Or.inl ⟨p, rfl⟩)
  rw [posClause, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_gMem] at hC
  exact hC

/-- With at most `r0` further lessons through every gadget port, the certificate CNF has width
`16 + r0` (for `maj5`). -/
theorem presCNF_width (S : WiringK 5 n m) {r q r0 : ℕ} (R : Fin q → Finset (PortX 5 n m r))
    (hRdeg : ∀ p, (univ.filter fun i => (Sum.inl p : PortX 5 n m r) ∈ R i).card ≤ r0)
    (L0 : LesX n maj5 y q) : ∀ C ∈ presCNF S R L0, C.card ≤ 16 + r0 := by
  rintro C ((hC | ⟨i, x, -, rfl⟩) | hC)
  · refine ecCNF_width _ (by omega) (fun p => ?_) C hC
    rw [card_equiv (eX n maj5 y q).symm (t := univ.filter fun L : LesX n maj5 y q =>
      memX S R L (.inl p) = true) fun i => by simp]
    have hsub : (univ.filter fun L : LesX n maj5 y q => memX S R L (.inl p) = true) ⊆
        (univ.filter fun L : Les n maj5 y => lmem S L p = true).map Function.Embedding.inl ∪
          (univ.filter fun i => (Sum.inl p : PortX 5 n m r) ∈ R i).map Function.Embedding.inr := by
      intro L hL
      replace hL := (mem_filter.1 hL).2
      rcases L with L | i
      · exact mem_union_left _ (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hL⟩))
      · exact mem_union_right _ (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, by simpa [memX] using hL⟩))
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_map, card_map]
    exact add_le_add (card_les_through_le S p) (hRdeg p)
  · simp; omega
  · rw [Set.mem_singleton_iff] at hC; rw [hC]; simp; omega

theorem nX_maj5 (q : ℕ) : nX n maj5 y q = 2 * n + 16 * m + q := by
  rw [nX, Fintype.card_sum]
  have := gN_maj5 (n := n) y
  rw [gN] at this
  rw [this, Fintype.card_fin]


/-! ## Natural absent lessons -/

variable (P y) in
/-- The honest lived past of `E(S, y) + R` for the point `x`: the cover of `x` (`A_v` or `B_v` for
every variable, `L_{j, x|S j}` for every constraint); the further lessons are all blocked. -/
def honest (S : WiringK k n m) {r q : ℕ} (R : Fin q → Finset (PortX k n m r)) (x : Fin n → Bool) :
    Multiset (Finset (PortX k n m r)) :=
  (univ.filter fun L : LesX n P y q => Sum.elim (betaL S x) (fun _ => false) L = true).val.map
    (lessonX S R)

/-- **Absence of the further lessons is cheap.** In the honest state, every further lesson `R i` is
in the curriculum; the retraining without it (the same cover) lives the same state; it has an
extra port that reads 0; and for every history, reading 0 there certifies that `R i` is not
written. -/
theorem absence_natural {C : ℕ} (hC : 1 ≤ C) (S : WiringK k n m) {r q : ℕ}
    {R : Fin q → Finset (PortX k n m r)} (hR : SticksOut R) {x : Fin n → Bool}
    (hx : ∀ j, P (fun i => x (S j i)) = y j) (i : Fin q) :
    R i ∈ currT P y S R ∧
      D1.Lived 1 C ((currT P y S R).erase (R i)) (D1.ind (WstarX r)) (honest P y S R x) ∧
      ∃ z, (Sum.inr z : PortX k n m r) ∈ R i ∧
        D1.ind (WstarX (k := k) (n := n) (m := m) r) (Sum.inr z) = 0 ∧
        ∀ h : List (Finset (PortX k n m r)),
          (D1.run 1 C 0 h).1 (Sum.inr z) = 0 → R i ∉ (D1.run 1 C 0 h).2 := by
  have hRi : lessonX (P := P) (y := y) S R (.inr i) = R i := lessonX_inr S R i
  refine ⟨Multiset.mem_map.2 ⟨.inr i, by simp, hRi⟩, ?_, ?_⟩
  · have herase : (currT P y S R).erase (R i) =
        (univ.erase (.inr i) : Finset (LesX n P y q)).val.map (lessonX S R) := by
      rw [← hRi, currT, erase_val, Multiset.map_erase_of_mem _ _ (mem_univ _)]
    refine lived_honest hC S hR hx ?_ (Multiset.erase_le _ _)
    rw [herase]
    refine Multiset.map_le_map (val_le_iff.2 fun L hL => mem_erase.2 ⟨?_, mem_univ _⟩)
    rintro rfl
    simp at hL
  · obtain ⟨-, z, hz⟩ := hR i
    exact ⟨z, hz, by simp [D1.ind, mem_WstarX_iff],
      fun h hr => D1.not_written_of_zero hC h hz hr⟩

/-- **The zero-port reader is exact and certifies exactly the further lessons.** For every lesson
`T` of `E(S, y) + R`, the state `ind W` read on `T` certifies absence (over every history that
contains `T`) iff `T` has a port at 0, and the lessons with a port at 0 are exactly the further
lessons. -/
theorem zero_port_natural {C : ℕ} (hC : 1 ≤ C) (S : WiringK k n m) {r q : ℕ}
    {R : Fin q → Finset (PortX k n m r)} (hR : SticksOut R) {T : Finset (PortX k n m r)}
    (hT : T ∈ currT P y S R) :
    ((∀ h : List (Finset (PortX k n m r)), T ∈ h →
        (∀ p ∈ T, (D1.run 1 C 0 h).1 p = D1.ind (WstarX r) p) → T ∉ (D1.run 1 C 0 h).2) ↔
      ∃ p ∈ T, D1.ind (WstarX r) p = 0) ∧
    ((∃ p ∈ T, D1.ind (WstarX r) p = 0) ↔ ∃ i, T = R i) := by
  obtain ⟨L, -, rfl⟩ := Multiset.mem_map.1 hT
  have hzero : ∀ U : Finset (PortX k n m r), (∃ p ∈ U, D1.ind (WstarX r) p = 0) ↔
      ∃ p ∈ U, p ∉ WstarX r := fun U => by
    constructor
    · rintro ⟨p, hp, h0⟩; exact ⟨p, hp, fun hpW => by simp [D1.ind, hpW] at h0⟩
    · rintro ⟨p, hp, hpW⟩; exact ⟨p, hp, by simp [D1.ind, hpW]⟩
  have hne : (lessonX S R L).Nonempty := by
    obtain ⟨p, hp⟩ := lessonX_meet S hR L; exact ⟨p, (mem_inter.1 hp).1⟩
  refine ⟨by rw [D1.ind_reader_exact hC hne, hzero], ?_⟩
  rw [hzero]
  constructor
  · rintro ⟨p, hp, hpW⟩
    rcases L with L | i
    · rw [lessonX_inl] at hp
      obtain ⟨p', -, rfl⟩ := mem_map.1 hp
      exact absurd (by simp [mem_WstarX_iff]) hpW
    · exact ⟨i, lessonX_inr S R i⟩
  · rintro ⟨i, hi⟩
    rw [hi]
    obtain ⟨-, z, hz⟩ := hR i
    exact ⟨_, hz, by simp [mem_WstarX_iff]⟩

/-! ## The theorem on random wirings -/

/-- The target planted by the hidden point `x`. -/
def plant (S : WiringK k n m) (P : (Fin k → Bool) → Bool) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => P (fun i => x (S j i))

open Classical in
/-- **Theorem (presence of a typical lesson is exponentially hard to certify in Res(⊕)).** Let
`m ≤ Δn`, `Δ ≥ 1`, `M = ⌈64K⁴⌉`, `K = 4e⁵Δ`, `Λ' = ⌈960eM + 20eΔ⌉ + 4`, `a = ⌊n/(240MΛ')⌋`, and
`r0` with `128 + 8r0 ≤ ⌊a/5⌋`. All but a `(128K⁴ + 480MΛ')/n` fraction of the `maj5` wirings `S`
satisfy: for every hidden point `x*` with planted target `y = maj5(x*_{S j})`, every lesson `L0` of
`E(S, y)`, every family `R` of `q` further lessons on the gadget ports and `r` extra ports that
stick out of the gadget, with at most `r0` of them through each gadget port, and every cap
`C ≥ 1` of the guarded `t = 1` learner on `E(S, y) + R`:
* the honest past (the cover of `x*`; every further lesson blocked) lives the state `ind W`;
* `L0` is undeniable iff it is frozen (every solution selects it), iff the presence certificate CNF
  is unsatisfiable;
* every Res(⊕) refutation of the certificate CNF (a proof that `L0` is present) has at least
  `exp(⌊a/5⌋² / (2048(2n + 16m + q)))` lines;
* every further lesson has the one-port absence certificate of `absence_natural`. -/
theorem presence_typical_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) {r0 : ℕ}
    (hr0 : 128 + 8 * r0 ≤ n / (240 * Mc Δ * LcX Δ) / 5) :
    ((univ.filter fun S : Wiring n m => ¬ ∀ (x : Fin n → Bool) (L0 : Les n maj5 (plant S maj5 x))
        (r q : ℕ) (R : Fin q → Finset (PortX 5 n m r)), SticksOut R →
        (∀ p, (univ.filter fun i => (Sum.inl p : PortX 5 n m r) ∈ R i).card ≤ r0) →
        ∀ C : ℕ, 1 ≤ C →
        D1.Lived 1 C (currT maj5 (plant S maj5 x) S R) (D1.ind (WstarX r))
          (honest maj5 (plant S maj5 x) S R x) ∧
        (D1.Undeniable 1 C (currT maj5 (plant S maj5 x) S R) (D1.ind (WstarX r))
            (lessonX S R (.inl L0)) ↔
          ∀ x' : Fin n → Bool, (∀ j, maj5 (fun i => x' (S j i)) = plant S maj5 x j) →
            betaL S x' L0 = true) ∧
        (D1.Undeniable 1 C (currT maj5 (plant S maj5 x) S R) (D1.ind (WstarX r))
            (lessonX S R (.inl L0)) ↔
          ¬ ∃ β : Fin (nX n maj5 (plant S maj5 x) q) → Bool,
            ∀ Cl ∈ presCNF S R (.inl L0 : LesX n maj5 (plant S maj5 x) q), Cl.Sat β) ∧
        (∀ l : List (LinClause (nX n maj5 (plant S maj5 x) q)),
          ResLin (presCNF S R (.inl L0 : LesX n maj5 (plant S maj5 x) q)) l →
          (∅ : LinClause (nX n maj5 (plant S maj5 x) q)) ∈ l →
            Real.exp ((((n / (240 * Mc Δ * LcX Δ)) / 5 : ℕ) : ℝ) ^ 2 /
              (2048 * (2 * n + 16 * m + q))) ≤ l.length) ∧
        ∀ i, R i ∈ currT maj5 (plant S maj5 x) S R ∧
          D1.Lived 1 C ((currT maj5 (plant S maj5 x) S R).erase (R i)) (D1.ind (WstarX r))
            (honest maj5 (plant S maj5 x) S R x) ∧
          ∃ z, (Sum.inr z : PortX 5 n m r) ∈ R i ∧
            D1.ind (WstarX (k := 5) (n := n) (m := m) r) (Sum.inr z) = 0 ∧
            ∀ h : List (Finset (PortX 5 n m r)),
              (D1.run 1 C 0 h).1 (Sum.inr z) = 0 → R i ∉ (D1.run 1 C 0 h).2).card : ℝ) ≤
      (128 * Kc Δ ^ 4 + 480 * Mc Δ * LcX Δ) / n * Fintype.card (Wiring n m) := by
  set a := n / (240 * Mc Δ * LcX Δ) with ha
  have hMpos : 1 ≤ Mc Δ := by
    have hK1 := one_le_Kc hΔ
    have : (1 : ℝ) ≤ Mc Δ := by
      have : 64 * Kc Δ ^ 4 ≤ (Mc Δ : ℝ) := Nat.le_ceil _
      nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  have hΛ : 4 ≤ LcX Δ := by simp [LcX]
  have ha640 : 640 ≤ a := by omega
  have hn : 1200 * Mc Δ * LcX Δ ≤ n := by
    have h1 := Nat.div_mul_le_self n (240 * Mc Δ * LcX Δ)
    rw [← ha] at h1
    nlinarith
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (pcHardX_random hΔ hm hn)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  intro hH
  apply hS
  intro x L0 r q R hR hRdeg C hC
  have hx : ∀ j, maj5 (fun i => x (S j i)) = (plant S maj5 x) j := fun j => rfl
  refine ⟨lived_honest hC S hR hx (Multiset.map_le_map (val_le_iff.2 (filter_subset _ _))) le_rfl,
    undeniable_iff_frozen hC S hR L0, undeniable_iff_presCNF_unsat hC S hR _, fun l hl hbot => ?_,
    fun i => absence_natural hC S hR hx i⟩
  by_cases hocc : Occurs S L0
  · have hnot : ¬ PCRefutes
        (clausePoly (ZMod 2) '' presCNF S R (.inl L0 : LesX n maj5 (plant S maj5 x) q)) (a / 5) := by
      intro h
      have h1 := hH (ZMod 2) (plant S maj5 x) L0 _ hocc
        (pres_to_canon (ZMod 2) (by norm_num) S R L0 h)
      rw [max_eq_left (by omega : 2 ≤ a / 5)] at h1
      omega
    have hP := pangDegreeSize_holds (nX n maj5 (plant S maj5 x) q)
      (presCNF S R (.inl L0 : LesX n maj5 (plant S maj5 x) q))
      (16 + r0) (a / 5) (presCNF_width S R hRdeg _) (by omega) hnot l hl hbot
    have hN : ((nX n maj5 (plant S maj5 x) q : ℕ) : ℝ) = 2 * n + 16 * m + q := by
      rw [nX_maj5]; push_cast; ring
    rw [hN] at hP
    exact hP
  · -- a variable lesson of a variable in no scope: the certificate CNF is satisfiable
    exfalso
    rcases L0 with ⟨v, c⟩ | L0
    swap
    · exact hocc trivial
    have hv : ∀ j i, S j i ≠ v := fun j i h => hocc ⟨j, i, h⟩
    set x' := Function.update x v c
    have hx' : ∀ j, maj5 (fun i => x' (S j i)) = (plant S maj5 x) j := by
      intro j
      have : (fun i => x' (S j i)) = fun i => x (S j i) :=
        funext fun i => Function.update_of_ne (hv j i) _ _
      rw [this]; exact hx j
    have hsat : ∃ β : Fin (nX n maj5 (plant S maj5 x) q) → Bool,
        ∀ Cl ∈ presCNF S R (.inl (.inl (v, c)) : LesX n maj5 (plant S maj5 x) q), Cl.Sat β := by
      rw [presCNF_sat_iff]
      refine ⟨_, coverX_of_sol S R hx', ?_⟩
      simp [betaL, x']
    obtain ⟨β, hβ⟩ := hsat
    obtain ⟨_, hq, -⟩ := resLin_sound hβ hl ∅ hbot
    simp at hq

end PresenceTypical

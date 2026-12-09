import BraunMajXor

/-! # Density of good monomials at linear size (L4) and exp(Ω(n)) Res(⊕) bounds

The union bound of `BraunDensity.card_bad_le` only shows that *most* `k`-sets are good, which
forces `k = O(√n)`. Here we count good sets at `k = Θ(n)`, where a random `k`-set is bad with
probability `1 − e^{−Θ(n)}`, by **alteration**: a random `k`-set contains few witnesses on
average; deleting one variable of each witness leaves a good set, and each good set arises from
few `k`-sets.

* `wcount S s t`: the number of witness triples `(r, L, H)` (`L` a walk with `2r − 1` vertices,
  `H` a `need r`-subset of `N(L)`) with `H ⊆ t`; `bad_has_wit`: every bad set (of any size)
  contains a witness.
* `sum_wcount_le`: `∑_{|t| = k} wcount t ≤ 32 m z² C(n, k)` (the double-counted union bound).
* **`card_good_ge`** (L4): if `64 m z² ≤ w + 1` then
  `C(n, k − w) ≤ 2 C(k, w) · #{good (k − w)-sets}`; with `w = Θ(k²/n)` this is
  `#good ≥ C(n, k') e^{−O((k²/n) log(n/k))}`, i.e. `e^{−A k²/n}` for `k = Θ(n)`.
* **`resLin_braun_linear`**, **`resLin_ext_braun_linear`**: the Res(⊕) bounds with the new
  density, `exp((h−1)(k−w)²/n) ≤ 2 C(k,w) (3·size + 32m)`, and their random-wiring versions.
* **`resLin_braun_expanding_lin`**: explicit `exp(c n)` for bounded-degree expanders.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset HardHalf

variable {n m ar : ℕ}

section Witness

variable (S : WiringK ar n m)

/-- The number of witness triples inside `t`. -/
noncomputable def wcount (s : ℕ) (t : Finset (Fin n)) : ℕ :=
  ∑ r ∈ Icc 1 s, ∑ L ∈ walks S (2 * r - 2),
    ((powersetCard (need r) (nbhdK S L.toFinset)).filter (· ⊆ t)).card

open Classical in
/-- The witnesses inside `t`, as a set of variable sets. -/
noncomputable def wits (s : ℕ) (t : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Icc 1 s).biUnion fun r => (walks S (2 * r - 2)).biUnion fun L =>
    (powersetCard (need r) (nbhdK S L.toFinset)).filter (· ⊆ t)

theorem card_wits_le (s : ℕ) (t : Finset (Fin n)) : (wits S s t).card ≤ wcount S s t := by
  classical
  refine card_biUnion_le.trans (sum_le_sum fun r _ => ?_)
  refine card_biUnion_le.trans (le_of_eq ?_)
  rfl

theorem mem_wits {s : ℕ} {t H : Finset (Fin n)} (hH : H ∈ wits S s t) :
    H ⊆ t ∧ H.Nonempty := by
  classical
  simp only [wits, mem_biUnion, mem_filter, mem_powersetCard] at hH
  obtain ⟨r, -, L, -, ⟨-, hc⟩, ht⟩ := hH
  refine ⟨ht, ?_⟩
  rw [← card_pos, hc]
  exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem wits_mono {s : ℕ} {t t' H : Finset (Fin n)} (hH : H ∈ wits S s t') (h : t' ⊆ t) :
    H ∈ wits S s t := by
  classical
  simp only [wits, mem_biUnion, mem_filter] at hH ⊢
  obtain ⟨r, hr, L, hL, hHp, ht⟩ := hH
  exact ⟨r, hr, L, hL, hHp, ht.trans h⟩

variable (P : (Fin ar → Bool) → Bool) (y : Fin m → Bool)

/-- **Witnesses.** Every set with nonempty MN support contains a witness. -/
theorem bad_has_wit (har : 3 ≤ ar) (hP : Stifled2 ar P) {s : ℕ}
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → ((ar : ℝ) - 1 - 1 / 4) * T.card ≤ (nbhdK S T).card)
    {t : Finset (Fin n)} (hsup : (gFrame P S y).Sup s t ≠ ∅) : ∃ H, H ∈ wits S s t := by
  classical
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
  refine ⟨H, ?_⟩
  simp only [wits, mem_biUnion, mem_Icc, mem_filter]
  refine ⟨T'.card, ⟨hr, hT's⟩, L, mem_walks S _ L (by omega) hwalk, ?_,
    hHsub.trans inter_subset_left⟩
  rw [mem_powersetCard, hset]
  exact ⟨hHsub.trans inter_subset_right, hHcard⟩

end Witness

section Sum

theorem length_of_mem_walks (S : WiringK ar n m) :
    ∀ ℓ, ∀ L ∈ walks S ℓ, L.length = ℓ + 1 := by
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

/-- Double counting: `∑_t #{H ∈ A : H ⊆ t} = ∑_{H ∈ A} #{t : H ⊆ t}`. -/
theorem sum_card_filter_subset (C A : Finset (Finset (Fin n))) :
    ∑ t ∈ C, (A.filter (· ⊆ t)).card = ∑ H ∈ A, (C.filter (H ⊆ ·)).card := by
  classical
  simp only [card_filter]
  exact sum_comm

/-- The `k`-sets containing `H` are at most `C(n − |H|, k − |H|)`. -/
theorem card_supersets_le_choose (k : ℕ) (H : Finset (Fin n)) :
    ((powersetCard k (univ : Finset (Fin n))).filter (H ⊆ ·)).card ≤
      (n - H.card).choose (k - H.card) := by
  classical
  have := card_le_card_of_injOn (fun t => t \ H)
    (s := (powersetCard k (univ : Finset (Fin n))).filter (H ⊆ ·))
    (t := powersetCard (k - H.card) (univ \ H)) (fun t ht => by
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

variable (S : WiringK ar n m)

/-- The per-walk term of the union bound. -/
theorem sum_walk_le (hn : 0 < n) (k : ℕ) {r : ℕ} (hr1 : 1 ≤ r) {L : List (Fin m)}
    (hLw : L ∈ walks S (2 * r - 2)) :
    ∑ H ∈ powersetCard (need r) (nbhdK S L.toFinset),
      (((powersetCard k (univ : Finset (Fin n))).filter (H ⊆ ·)).card : ℝ) ≤
      (2 : ℝ) ^ (2 * ar * r) * (n.choose k * ((k : ℝ) / n) ^ need r) := by
  classical
  have hNle : (nbhdK S L.toFinset).card ≤ 2 * ar * r := by
    have hlen : L.length = 2 * r - 1 := by
      have := length_of_mem_walks S _ L hLw; omega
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
      ≤ ∑ _H ∈ powersetCard (need r) (nbhdK S L.toFinset),
          (n.choose k * ((k : ℝ) / n) ^ need r : ℝ) := by
        refine sum_le_sum fun H hH => ?_
        have := card_supersets_le hn k H
        rwa [(mem_powersetCard.1 hH).2] at this
    _ = ((nbhdK S L.toFinset).card.choose (need r) : ℝ) *
          (n.choose k * ((k : ℝ) / n) ^ need r) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (2 * ar * r) * (n.choose k * ((k : ℝ) / n) ^ need r) := by
        gcongr
        calc ((nbhdK S L.toFinset).card.choose (need r) : ℝ)
            ≤ ((2 ^ (nbhdK S L.toFinset).card : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_le_two_pow _ _
          _ ≤ (2 : ℝ) ^ (2 * ar * r) := by
              push_cast; exact pow_le_pow_right₀ (by norm_num) hNle

/-- **Expected witnesses.** With at most `Dg ≥ 1` neighbours per constraint, `ρ = 4^ar Dg²`
and `z = ρ² k / n ≤ 1/4`, the `k`-sets contain at most `32 m z² C(n, k)` witnesses in total. -/
theorem sum_wcount_le {Dg : ℕ} (hD : ∀ b, (nbrs S b).card ≤ Dg) (hDg : 1 ≤ Dg) (hn : 0 < n)
    (s k : ℕ) (hz : ((4 ^ ar * Dg ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n) ≤ 1 / 4) :
    (∑ t ∈ powersetCard k (univ : Finset (Fin n)), (wcount S s t : ℝ)) ≤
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
  set C := powersetCard k (univ : Finset (Fin n))
  have hswap : ∑ t ∈ C, wcount S s t = ∑ r ∈ Icc 1 s, ∑ L ∈ walks S (2 * r - 2),
      ∑ H ∈ powersetCard (need r) (nbhdK S L.toFinset), (C.filter (H ⊆ ·)).card := by
    unfold wcount
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun L _ => sum_card_filter_subset C _
  have hcast : (∑ t ∈ C, (wcount S s t : ℝ)) = ((∑ t ∈ C, wcount S s t : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hswap]
  push_cast
  have hr : ∀ r ∈ Icc 1 s, ∑ L ∈ walks S (2 * r - 2),
      ∑ H ∈ powersetCard (need r) (nbhdK S L.toFinset), ((C.filter (H ⊆ ·)).card : ℝ) ≤
      m * (16 * z ^ 2 * (1 / 2) ^ r) * n.choose k := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
    refine (sum_le_sum fun L hL => sum_walk_le S hn k hr1 hL).trans ?_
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

end Sum

section Good

/-- A hitting set: a family of sets each meeting `t` is hit by at most `|F|` elements of `t`. -/
theorem exists_hitting (t : Finset (Fin n)) :
    ∀ F : Finset (Finset (Fin n)), (∀ H ∈ F, (H ∩ t).Nonempty) →
      ∃ R ⊆ t, R.card ≤ F.card ∧ ∀ H ∈ F, ¬ Disjoint H R := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty => intro _; exact ⟨∅, empty_subset _, by simp, by simp⟩
  | @insert H F hH ih =>
    intro hF
    obtain ⟨R, hRt, hRc, hR⟩ := ih fun H' hH' => hF H' (mem_insert_of_mem hH')
    obtain ⟨v, hv⟩ := hF H (mem_insert_self _ _)
    refine ⟨insert v R, insert_subset (mem_inter.1 hv).2 hRt, ?_, ?_⟩
    · rw [card_insert_of_notMem hH]
      exact (card_insert_le _ _).trans (by omega)
    · intro H' hH'
      rcases mem_insert.1 hH' with rfl | hH'
      · exact not_disjoint_iff.2 ⟨v, (mem_inter.1 hv).1, mem_insert_self _ _⟩
      · exact fun hd => hR H' hH' (hd.mono_right (subset_insert _ _))

variable (P : (Fin ar → Bool) → Bool) (S : WiringK ar n m) (y : Fin m → Bool)

/-- **Density at linear size (L4).** Under the hypotheses of the union bound, if
`64 m z² ≤ w + 1` (`z = ρ² k / n`, `ρ = 4^ar Dg²`) and `w ≤ k ≤ n`, then
`C(n, k − w) ≤ 2 C(k, w) · #{(k − w)-sets with empty MN support}`. -/
theorem card_good_ge (har : 3 ≤ ar) (hP : Stifled2 ar P) {s : ℕ}
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → ((ar : ℝ) - 1 - 1 / 4) * T.card ≤ (nbhdK S T).card)
    {Dg : ℕ} (hD : ∀ b, (nbrs S b).card ≤ Dg) (hDg : 1 ≤ Dg) (hn : 0 < n) (k w : ℕ)
    (hwk : w ≤ k) (hkn : k ≤ n)
    (hz : ((4 ^ ar * Dg ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n) ≤ 1 / 4)
    (hE : 64 * m * ((((4 ^ ar * Dg ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2) ≤ w + 1) :
    ((n.choose (k - w) : ℕ) : ℝ) ≤ 2 * k.choose w *
      ((powersetCard (k - w) (univ : Finset (Fin n))).filter
        fun t => (gFrame P S y).Sup s t = ∅).card := by
  classical
  set C := powersetCard k (univ : Finset (Fin n))
  set Good := (powersetCard (k - w) (univ : Finset (Fin n))).filter
    fun t => (gFrame P S y).Sup s t = ∅
  set M := C.filter fun t => wcount S s t ≤ w
  have hsum := sum_wcount_le S hD hDg hn s k hz
  set E := 32 * m * ((((4 ^ ar * Dg ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2)
  have hCk : C.card = n.choose k := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  -- Markov: at most half the `k`-sets have more than `w` witnesses
  have hMarkov : ((C.filter fun t => ¬ wcount S s t ≤ w).card : ℝ) * (w + 1) ≤
      E * n.choose k := by
    refine le_trans ?_ hsum
    have h1 : ((C.filter fun t => ¬ wcount S s t ≤ w).card : ℝ) * (w + 1) ≤
        ∑ t ∈ C.filter (fun t => ¬ wcount S s t ≤ w), (wcount S s t : ℝ) := by
      have h := card_nsmul_le_sum (C.filter fun t => ¬ wcount S s t ≤ w)
        (fun t => (wcount S s t : ℝ)) ((w : ℝ) + 1) fun t ht => by
          have := (mem_filter.1 ht).2
          have : w + 1 ≤ wcount S s t := by omega
          exact_mod_cast this
      rwa [nsmul_eq_mul] at h
    exact h1.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
  have hsplit := card_filter_add_card_filter_not (s := C) (fun t => wcount S s t ≤ w)
  have hM : (n.choose k : ℝ) ≤ 2 * M.card := by
    have h1 : ((M.card : ℕ) : ℝ) + ((C.filter fun t => ¬ wcount S s t ≤ w).card : ℝ) =
        n.choose k := by rw [← hCk]; exact_mod_cast hsplit
    have hw : (0 : ℝ) < w + 1 := by positivity
    have hC0 : (0 : ℝ) ≤ n.choose k := by positivity
    have h2 : ((C.filter fun t => ¬ wcount S s t ≤ w).card : ℝ) * (w + 1) ≤
        (w + 1) / 2 * n.choose k := by
      refine hMarkov.trans ?_
      have : E ≤ (w + 1) / 2 := by simp only [E]; linarith
      exact mul_le_mul_of_nonneg_right this hC0
    have h3 : ((C.filter fun t => ¬ wcount S s t ≤ w).card : ℝ) ≤ n.choose k / 2 := by
      have := h2
      rw [show (w + 1 : ℝ) / 2 * n.choose k = (n.choose k / 2) * (w + 1) by ring] at this
      exact le_of_mul_le_mul_right this hw
    linarith
  -- each good `(k − w)`-set is inside every surviving `k`-set's alteration
  have hcover : M ⊆ Good.biUnion fun g => C.filter (g ⊆ ·) := by
    intro t ht
    obtain ⟨htC, htw⟩ := mem_filter.1 ht
    have htk : t.card = k := (mem_powersetCard.1 htC).2
    obtain ⟨R, hRt, hRc, hR⟩ := exists_hitting t (wits S s t) fun H hH => by
      obtain ⟨h1, h2⟩ := mem_wits S hH
      rwa [inter_eq_left.2 h1]
    have hRw : R.card ≤ w := hRc.trans ((card_wits_le S s t).trans htw)
    have hcard : k - w ≤ (t \ R).card := by rw [card_sdiff_of_subset hRt]; omega
    obtain ⟨g, hg, hgc⟩ := exists_subset_card_eq hcard
    refine mem_biUnion.2 ⟨g, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hgc⟩, ?_⟩,
      mem_filter.2 ⟨htC, hg.trans sdiff_subset⟩⟩
    by_contra hbad
    obtain ⟨H, hH⟩ := bad_has_wit S P y har hP hexp hbad
    have hHt := wits_mono S hH (hg.trans sdiff_subset)
    obtain ⟨hHg, -⟩ := mem_wits S hH
    refine hR H hHt (disjoint_left.2 fun v hvH hvR => ?_)
    exact (mem_sdiff.1 (hg (hHg hvH))).2 hvR
  have hMle : M.card ≤ Good.card * (n - (k - w)).choose w := by
    refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
    calc ∑ g ∈ Good, (C.filter (g ⊆ ·)).card ≤ ∑ _g ∈ Good, (n - (k - w)).choose w := by
          refine sum_le_sum fun g hg => ?_
          have hgc : g.card = k - w := (mem_powersetCard.1 (mem_filter.1 hg).1).2
          have := card_supersets_le_choose k g
          rwa [hgc, show k - (k - w) = w by omega] at this
      _ = Good.card * (n - (k - w)).choose w := by rw [sum_const, smul_eq_mul]
  -- `C(n,k) C(k,w) = C(n,k−w) C(n−(k−w), w)`
  have hid : n.choose k * k.choose w = n.choose (k - w) * (n - (k - w)).choose w := by
    have := Nat.choose_mul (n := n) (k := k) (s := k - w) (by omega)
    rwa [Nat.choose_symm hwk, show k - (k - w) = w by omega] at this
  have hpos : (0 : ℝ) < (n - (k - w)).choose w := by
    exact_mod_cast Nat.choose_pos (by omega)
  have key : ((n.choose (k - w) : ℕ) : ℝ) * (n - (k - w)).choose w ≤
      (2 * k.choose w * Good.card) * (n - (k - w)).choose w := by
    have e : ((n.choose (k - w) : ℕ) : ℝ) * (n - (k - w)).choose w =
        (n.choose k : ℝ) * k.choose w := by exact_mod_cast hid.symm
    rw [e]
    have hMle' : (M.card : ℝ) ≤ Good.card * (n - (k - w)).choose w := by exact_mod_cast hMle
    have hkw : (0 : ℝ) ≤ k.choose w := by positivity
    calc (n.choose k : ℝ) * k.choose w ≤ 2 * M.card * k.choose w :=
          mul_le_mul_of_nonneg_right hM hkw
      _ ≤ 2 * (Good.card * (n - (k - w)).choose w) * k.choose w := by gcongr
      _ = (2 * k.choose w * Good.card) * (n - (k - w)).choose w := by ring
  exact le_of_mul_le_mul_right key hpos

/-- `C(k, w) ≤ e^w (k/w)^w`, i.e. `ln C(k,w) ≤ w (1 + ln(k/w))`. -/
theorem choose_le_exp {k w : ℕ} (hw : 1 ≤ w) :
    (k.choose w : ℝ) ≤ Real.exp (w * (1 + Real.log (k / w))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp; positivity
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Nat.choose_le_pow_div (α := ℝ) w k
  have h2 := Real.pow_div_factorial_le_exp _ (le_of_lt hw0) w
  have hf : (0 : ℝ) < (w.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos w
  have e : Real.exp (w * (1 + Real.log (k / w))) = Real.exp w * ((k : ℝ) / w) ^ w := by
    rw [mul_add, mul_one, Real.exp_add, ← Real.log_rpow (by positivity),
      Real.exp_log (by positivity), Real.rpow_natCast]
  rw [e]
  refine h1.trans ?_
  rw [div_le_iff₀ hf, div_pow]
  have h3 : (w : ℝ) ^ w ≤ Real.exp w * w.factorial := by rwa [div_le_iff₀ hf] at h2
  have hwp : (0 : ℝ) < (w : ℝ) ^ w := by positivity
  calc (k : ℝ) ^ w = (k : ℝ) ^ w / (w : ℝ) ^ w * (w : ℝ) ^ w := by field_simp
    _ ≤ (k : ℝ) ^ w / (w : ℝ) ^ w * (Real.exp w * w.factorial) := by gcongr
    _ = Real.exp w * ((k : ℝ) ^ w / (w : ℝ) ^ w) * w.factorial := by ring

end Good

end PCLower

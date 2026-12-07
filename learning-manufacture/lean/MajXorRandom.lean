import MajXorPC
import LemmaGRandom

/-! # Lemma G for random 15-wirings (MAJ5∘XOR_3), all but an `O(1/n)` fraction

The first-moment machinery of `HardHalfExpansion` / `LemmaGRandom`, redone at arity `15`:

* `Expands15 S s`: every set `T` of `1..s` outputs has `4|N(T)| > 55|T|`, i.e. Lemma G's
  expansion `(15 − 1 − ε)|T|` with `ε = 1/4`.
* **`card_not_expands15_le`**: with `m ≤ Δn`, `K = 14e¹⁵Δ`, `224K⁴s ≤ n`, at most a `448K⁴/n`
  fraction of the `(n)₁₅^m` wirings (`W15 n m`, uniform injective 15-scopes) fail it.
* `HeavyOK15 S a L`, **`card_not_heavy15_le`** + `heavy_term15` (union bound over heavy boxes,
  `Λ ≥ 60eΔ`).
* **`pc_hardness_random15`**: with `M = ⌈224K⁴⌉`, `Λ = ⌈4368eM + 60eΔ⌉ + 4`, `n ≥ 16380MΛ`: all
  but a `(448K⁴ + 2184MΛ)/n` fraction of the wirings have, for every 2-stifled 15-ary `P`
  (e.g. `majXor 3`), every field and every `y`, every PC refutation of the canonical CNF of degree
  `> ⌊n/(1092MΛ)⌋`.
* **`ext_pc_hardness_random`**: the same wirings have every characteristic-2 PC refutation of the
  learner's extended CNF of degree `> ⌊n/(1092MΛ)⌋`.
-/

set_option linter.unusedSectionVars false

namespace MajXor

open Finset HardHalf PCLower

variable {n m : ℕ}

/-- Uniform injective 15-scopes. -/
abbrev W15 (n m : ℕ) := WiringK 15 n m

/-- Expansion at arity 15: every set of `1..s` outputs has more than `55/4` neighbours each. -/
def Expands15 (S : W15 n m) (s : ℕ) : Prop :=
  ∀ T : Finset (Fin m), 1 ≤ T.card → T.card ≤ s → 55 * T.card < 4 * (nbhdK S T).card

/-- The constant `K = 14e¹⁵Δ`. -/
noncomputable def K15 (Δ : ℝ) : ℝ := 14 * Real.exp 15 * Δ

theorem one_le_K15 {Δ : ℝ} (hΔ : 1 ≤ Δ) : 1 ≤ K15 Δ := by
  have : 1 ≤ Real.exp 15 := Real.one_le_exp (by norm_num)
  unfold K15; nlinarith

/-! ## Expansion -/

theorem card_emb_into15 (R : Finset (Fin n)) :
    (univ.filter fun e : Fin 15 ↪ Fin n => ∀ k, e k ∈ R).card = R.card.descFactorial 15 := by
  rw [← Fintype.card_subtype]
  · let e : {e : Fin 15 ↪ Fin n // ∀ k, e k ∈ R} ≃ (Fin 15 ↪ R) :=
      { toFun := fun e => ⟨fun k => ⟨e.1 k, e.2 k⟩,
          fun a b h => e.1.injective (congrArg Subtype.val h)⟩
        invFun := fun f => ⟨f.trans (Function.Embedding.subtype _), fun k => (f k).2⟩
        left_inv := fun e => by ext; rfl
        right_inv := fun f => by ext; rfl }
    rw [Fintype.card_congr e, Fintype.card_embedding_eq]; simp

theorem card_wiring15 : Fintype.card (W15 n m) = (n.descFactorial 15) ^ m := by
  simp [Fintype.card_embedding_eq]

/-- Wirings whose outputs in `T` read only inputs in `R`. -/
noncomputable def boxed15 (T : Finset (Fin m)) (R : Finset (Fin n)) : Finset (W15 n m) :=
  Fintype.piFinset fun j => if j ∈ T then univ.filter (fun e : Fin 15 ↪ Fin n => ∀ k, e k ∈ R)
    else univ

theorem card_boxed15 (T : Finset (Fin m)) (R : Finset (Fin n)) :
    (boxed15 T R).card = (R.card.descFactorial 15) ^ T.card * (n.descFactorial 15) ^ (m - T.card) := by
  classical
  rw [boxed15, Fintype.card_piFinset]
  have : ∀ j, (if j ∈ T then univ.filter (fun e : Fin 15 ↪ Fin n => ∀ k, e k ∈ R) else univ).card
      = if j ∈ T then R.card.descFactorial 15 else n.descFactorial 15 := by
    intro j; split_ifs
    · exact card_emb_into15 R
    · simp [Fintype.card_embedding_eq]
  simp only [this]
  rw [prod_ite, prod_const, prod_const]
  congr 2
  · congr 1; ext j; simp
  · rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]
    congr 1
    · simp
    · congr 1; ext j; simp

theorem card_boxed15_le (T : Finset (Fin m)) (R : Finset (Fin n)) (hn : 15 ≤ n) :
    ((boxed15 T R).card : ℝ) ≤ ((R.card : ℝ) / n) ^ (15 * T.card) * Fintype.card (W15 n m) := by
  rw [card_boxed15, card_wiring15]
  have hT : T.card ≤ m := (card_le_univ T).trans (by simp)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hRn : R.card ≤ n := (card_le_univ R).trans (by simp)
  have hd := descFactorial_mul_pow_le hRn 15
  have hd' : ((R.card.descFactorial 15 : ℕ) : ℝ) ≤ ((R.card : ℝ) / n) ^ 15 * (n.descFactorial 15 : ℕ) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hd
  have hsplit : (n.descFactorial 15) ^ m = (n.descFactorial 15) ^ T.card *
      (n.descFactorial 15) ^ (m - T.card) := by rw [← pow_add]; congr 1; omega
  rw [hsplit]
  push_cast
  rw [pow_mul, ← mul_assoc, ← mul_pow]
  gcongr

/-! ### The first-moment estimate -/

theorem term15_le {Δ : ℝ} (hΔ : 1 ≤ Δ) {n m t : ℕ} (hm : (m : ℝ) ≤ Δ * n) (ht : 1 ≤ t)
    (hz : 224 * K15 Δ ^ 4 * t ≤ n) (hρn : 55 * t / 4 ≤ n) :
    (m.choose t : ℝ) * (n.choose (55 * t / 4)) * (((55 * t / 4 : ℕ) : ℝ) / n) ^ (15 * t) ≤
      224 * K15 Δ ^ 4 / n * (t / 2 ^ t) := by
  set ρ := 55 * t / 4 with hρdef
  set K := K15 Δ with hK
  have hK1 : 1 ≤ K := one_le_K15 hΔ
  have hρ1 : 1 ≤ ρ := by omega
  have hρ4 : ρ ≤ 14 * t := by omega
  set q := 14 * t - ρ with hqdef
  have hq : t ≤ 4 * q := by omega
  have hq1 : 1 ≤ q := by omega
  have h5 : 15 * t = ρ + t + q := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  have hρp : (0 : ℝ) < ρ := by exact_mod_cast hρ1
  set a : ℝ := (ρ : ℝ) / n with ha
  have ha0 : 0 < a := by positivity
  have hρ4' : (ρ : ℝ) ≤ 14 * t := by exact_mod_cast hρ4
  have ha4 : a ≤ 14 * t / n := by rw [ha]; gcongr
  -- binomial bounds
  have c1 := choose_le_exp m t ht
  have c2 := choose_le_exp n ρ hρ1
  have step1 : (m.choose t : ℝ) * (n.choose ρ) * a ^ (15 * t) ≤
      (((m : ℝ) / t) ^ t * Real.exp t) * (((n : ℝ) / ρ) ^ ρ * Real.exp ρ) * a ^ (15 * t) := by
    gcongr
  have hinv : ((n : ℝ) / ρ) ^ ρ * a ^ ρ = 1 := by
    rw [← mul_pow, ha, div_mul_div_comm, mul_comm (n : ℝ), div_self (by positivity), one_pow]
  have step2 : (((m : ℝ) / t) ^ t * Real.exp t) * (((n : ℝ) / ρ) ^ ρ * Real.exp ρ) * a ^ (15 * t)
      = ((m : ℝ) / t * a) ^ t * a ^ q * (Real.exp t * Real.exp ρ) := by
    rw [h5, pow_add, pow_add]
    calc _ = (((n : ℝ) / ρ) ^ ρ * a ^ ρ) * (((m : ℝ) / t) ^ t * a ^ t) * a ^ q *
          (Real.exp t * Real.exp ρ) := by ring
      _ = _ := by rw [hinv, ← mul_pow]; ring
  have hma : (m : ℝ) / t * a ≤ 14 * Δ := by
    rw [ha, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : (m : ℝ) * ρ ≤ (Δ * n) * (14 * t) := mul_le_mul hm hρ4' (by positivity) (by nlinarith)
    nlinarith
  have hexp : Real.exp t * Real.exp ρ ≤ Real.exp 15 ^ t := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : (ρ : ℝ) ≤ 14 * t := hρ4'
    linarith
  have step3 : ((m : ℝ) / t * a) ^ t * a ^ q * (Real.exp t * Real.exp ρ) ≤ K ^ t * a ^ q := by
    calc _ ≤ (14 * Δ) ^ t * a ^ q * Real.exp 15 ^ t := by
          gcongr
      _ = K ^ t * a ^ q := by rw [hK, K15]; ring
  set z : ℝ := K ^ 4 * (14 * t / n) with hz'
  have hz0 : 0 ≤ z := by positivity
  have hz16 : z ≤ 1 / 16 := by
    rw [hz', mul_div_assoc', div_le_iff₀ hn]; nlinarith
  have step4 : K ^ t * a ^ q ≤ z ^ q := by
    calc K ^ t * a ^ q ≤ K ^ (4 * q) * a ^ q := by
          gcongr
      _ = (K ^ 4 * a) ^ q := by rw [pow_mul, mul_pow]
      _ ≤ z ^ q := by rw [hz']; gcongr
  have step5 : z ^ q ≤ z * (16 / 2 ^ t) := by
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hr, pow_succ, mul_comm]
    gcongr
    calc z ^ r ≤ (1 / 16) ^ r := by gcongr
      _ = 16 / 16 ^ (r + 1) := by rw [pow_succ]; field_simp; rw [← mul_pow]; norm_num
      _ ≤ 16 / 2 ^ t := by
          gcongr
          calc (2 : ℝ) ^ t ≤ 2 ^ (4 * (r + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 16 ^ (r + 1) := by rw [pow_mul]; norm_num
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ _ := step3
    _ ≤ _ := step4
    _ ≤ _ := step5
    _ = 224 * K ^ 4 / n * (t / 2 ^ t) := by rw [hz']; field_simp; ring

open Classical in
/-- **Random 15-wirings expand** (first moment): with `m ≤ Δn`, `Δ ≥ 1`, `K = 14e¹⁵Δ`, `n ≥ 15`
and `224K⁴s ≤ n`, at most a `448K⁴/n` fraction of the `(n)₁₅^m` wirings fail `Expands15 S s`. -/
theorem card_not_expands15_le {Δ : ℝ} (hΔ : 1 ≤ Δ) {s : ℕ} (hm : (m : ℝ) ≤ Δ * n) (hn : 15 ≤ n)
    (hs : 224 * K15 Δ ^ 4 * s ≤ n) :
    ((univ.filter fun S : W15 n m => ¬ Expands15 S s).card : ℝ) ≤
      448 * K15 Δ ^ 4 / n * Fintype.card (W15 n m) := by
  classical
  have hK1 := one_le_K15 hΔ
  have hs4 : 14 * s ≤ n := by
    have : (14 * s : ℝ) ≤ n := by
      have : (1 : ℝ) ≤ K15 Δ ^ 4 := one_le_pow₀ hK1
      have hs0 : (0 : ℝ) ≤ s := by positivity
      nlinarith
    exact_mod_cast this
  set total := (Fintype.card (W15 n m) : ℝ)
  have hsub : (univ.filter fun S : W15 n m => ¬ Expands15 S s) ⊆
      (Icc 1 s).biUnion fun t => (powersetCard t (univ : Finset (Fin m))).biUnion fun T =>
        (powersetCard (55 * t / 4) (univ : Finset (Fin n))).biUnion fun R => boxed15 T R := by
    intro S hS
    have hS := (mem_filter.1 hS).2
    simp only [Expands15, not_forall, not_lt] at hS
    obtain ⟨T, h1, h2, h3⟩ := hS
    have hN : (nbhdK S T).card ≤ 55 * T.card / 4 := by omega
    obtain ⟨R, hNR, hR⟩ := exists_superset_card_eq hN (by simp; omega)
    simp only [mem_biUnion, mem_Icc, mem_powersetCard]
    refine ⟨T.card, ⟨h1, h2⟩, T, ⟨subset_univ _, rfl⟩, R, ⟨subset_univ _, hR⟩, ?_⟩
    simp only [boxed15, Fintype.mem_piFinset]
    intro j
    split_ifs with hj
    · exact mem_filter.2 ⟨mem_univ _, fun k => hNR (mem_biUnion.2
        ⟨j, hj, mem_image.2 ⟨k, mem_univ _, rfl⟩⟩)⟩
    · exact mem_univ _
  have hc := card_le_card hsub
  have hc' : ((univ.filter fun S : W15 n m => ¬ Expands15 S s).card : ℝ) ≤
      ∑ t ∈ Icc 1 s, ∑ T ∈ powersetCard t (univ : Finset (Fin m)),
        ∑ R ∈ powersetCard (55 * t / 4) (univ : Finset (Fin n)), ((boxed15 T R).card : ℝ) := by
    refine (Nat.cast_le.2 (hc.trans card_biUnion_le)).trans ?_
    push_cast
    refine sum_le_sum fun t _ => ?_
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine sum_le_sum fun T _ => ?_
    exact_mod_cast card_biUnion_le
  refine hc'.trans ?_
  calc _ ≤ ∑ t ∈ Icc 1 s, ∑ T ∈ powersetCard t (univ : Finset (Fin m)),
        ∑ R ∈ powersetCard (55 * t / 4) (univ : Finset (Fin n)),
          (((55 * t / 4 : ℕ) : ℝ) / n) ^ (15 * t) * total := by
        refine sum_le_sum fun t _ => sum_le_sum fun T hT => sum_le_sum fun R hR => ?_
        have := card_boxed15_le T R hn
        rw [(mem_powersetCard.1 hT).2, (mem_powersetCard.1 hR).2] at this
        exact this
    _ = ∑ t ∈ Icc 1 s, ((m.choose t : ℝ) * (n.choose (55 * t / 4)) *
          (((55 * t / 4 : ℕ) : ℝ) / n) ^ (15 * t)) * total := by
        refine sum_congr rfl fun t _ => ?_
        simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ t ∈ Icc 1 s, (224 * K15 Δ ^ 4 / n * (t / 2 ^ t)) * total := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨ht1, hts⟩ := mem_Icc.1 ht
        refine mul_le_mul_of_nonneg_right (term15_le hΔ hm ht1 ?_ (by omega)) (by positivity)
        have : (t : ℝ) ≤ s := by exact_mod_cast hts
        have h0 : (0 : ℝ) ≤ 224 * K15 Δ ^ 4 := by positivity
        exact (mul_le_mul_of_nonneg_left this h0).trans hs
    _ = 224 * K15 Δ ^ 4 / n * (∑ t ∈ Icc 1 s, (t : ℝ) / 2 ^ t) * total := by
        rw [← sum_mul, ← mul_sum]
    _ ≤ 224 * K15 Δ ^ 4 / n * 2 * total := by
        gcongr; exact sum_Icc_div_two_pow_le s
    _ = 448 * K15 Δ ^ 4 / n * total := by ring

/-! ## Occurrence bounds -/

/-- Every set of at most `a` variables has at most `L` occurrences. -/
def HeavyOK15 (S : W15 n m) (a L : ℕ) : Prop :=
  ∀ X : Finset (Fin n), X.card ≤ a → (slots (k := 15) S X).card ≤ L

/-- Wirings in which the occurrences `Q` all read variables of `X`. -/
noncomputable def heavyBox15 (X : Finset (Fin n)) (Q : Finset (Fin m × Fin 15)) :
    Finset (W15 n m) :=
  Fintype.piFinset fun j => univ.filter fun e : Fin 15 ↪ Fin n => ∀ p, (j, p) ∈ Q → e p ∈ X

theorem card_emb_constr15 (P : Finset (Fin 15)) (X : Finset (Fin n)) :
    (univ.filter fun e : Fin 15 ↪ Fin n => ∀ p, p ∈ P → e p ∈ X).card ≤
      X.card ^ P.card * n ^ (15 - P.card) := by
  classical
  have h := card_le_card_of_injOn (s := univ.filter fun e : Fin 15 ↪ Fin n => ∀ p, p ∈ P → e p ∈ X)
    (t := Fintype.piFinset fun p : Fin 15 => if p ∈ P then X else univ)
    (fun e => (⇑e : Fin 15 → Fin n))
    (fun e he => by
      have he' : ∀ p, p ∈ P → e p ∈ X := by simpa using he
      rw [mem_coe, Fintype.mem_piFinset]
      intro p
      split_ifs with hp
      · exact he' p hp
      · exact mem_univ _)
    (fun a _ b _ hab => DFunLike.coe_injective hab)
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, Fintype.card_fin]
  rw [prod_ite, prod_const, prod_const]
  congr 2
  · congr 1; ext p; simp
  · rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]
    have : (univ.filter fun p : Fin 15 => p ∈ P) = P := by ext p; simp
    rw [this]; simp

theorem pow15_le (hn : 350 ≤ n) : (n : ℝ) ^ 15 ≤ 2 * (n.descFactorial 15 : ℕ) := by
  have h1 : ((n + 1 - 15) ^ 15 : ℕ) ≤ n.descFactorial 15 := Nat.pow_sub_le_descFactorial n 15
  have h2 : ((n - 14 : ℕ) : ℝ) = (n : ℝ) - 14 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h1' : ((n : ℝ) - 14) ^ 15 ≤ (n.descFactorial 15 : ℕ) := by
    rw [← h2]; exact_mod_cast (show n + 1 - 15 = n - 14 by omega) ▸ h1
  have hn' : (350 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (24 / 25 * (n : ℝ)) ^ 15 ≤ ((n : ℝ) - 14) ^ 15 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 15
  have h4 : (n : ℝ) ^ 15 ≤ 2 * (24 / 25 * (n : ℝ)) ^ 15 := by
    rw [mul_pow]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ n by positivity) 15]
  linarith

theorem card_fiber15_le (hn : 350 ≤ n) (P : Finset (Fin 15)) (X : Finset (Fin n)) :
    ((univ.filter fun e : Fin 15 ↪ Fin n => ∀ p, p ∈ P → e p ∈ X).card : ℝ) ≤
      (2 * (X.card : ℝ) / n) ^ P.card * (n.descFactorial 15 : ℕ) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [Fintype.card_embedding_eq]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq := hP.card_pos
  have hq5 : P.card ≤ 15 := (card_le_univ P).trans (by simp)
  have h1 : ((univ.filter fun e : Fin 15 ↪ Fin n => ∀ p, p ∈ P → e p ∈ X).card : ℝ) ≤
      (X.card : ℝ) ^ P.card * (n : ℝ) ^ (15 - P.card) := by
    exact_mod_cast card_emb_constr15 P X
  refine h1.trans ?_
  have e : (X.card : ℝ) ^ P.card * (n : ℝ) ^ (15 - P.card) =
      ((X.card : ℝ) / n) ^ P.card * (n : ℝ) ^ 15 := by
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hq5]
  rw [e]
  have h2 : (1 : ℝ) * 2 ≤ 2 ^ P.card := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ P.card := pow_le_pow_right₀ (by norm_num) hq
    simpa using this
  have h5 := pow15_le hn
  have e2 : (2 * (X.card : ℝ) / n) = 2 * ((X.card : ℝ) / n) := by ring
  rw [e2, mul_pow]
  have hx : (0 : ℝ) ≤ ((X.card : ℝ) / n) ^ P.card := by positivity
  have hD : (0 : ℝ) ≤ (n.descFactorial 15 : ℕ) := by positivity
  calc ((X.card : ℝ) / n) ^ P.card * (n : ℝ) ^ 15
      ≤ ((X.card : ℝ) / n) ^ P.card * (2 * (n.descFactorial 15 : ℕ)) :=
        mul_le_mul_of_nonneg_left h5 hx
    _ ≤ ((X.card : ℝ) / n) ^ P.card * (2 ^ P.card * (n.descFactorial 15 : ℕ)) := by
        gcongr; linarith
    _ = _ := by ring

theorem card_eq_sum_fibers15 (Q : Finset (Fin m × Fin 15)) :
    Q.card = ∑ j, (univ.filter fun p : Fin 15 => (j, p) ∈ Q).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  have : Q.filter (fun q => q.1 = j) =
      (univ.filter fun p : Fin 15 => (j, p) ∈ Q).map ⟨fun p => (j, p), fun a b h => (Prod.mk.inj h).2⟩ := by
    ext ⟨j', p⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨hq, rfl⟩; exact ⟨p, hq, rfl⟩
    · rintro ⟨p', hp', h⟩
      have h1 : j = j' := congrArg Prod.fst h
      have h2 : p' = p := congrArg Prod.snd h
      subst h1 h2
      exact ⟨hp', rfl⟩
  rw [this, card_map]

/-- One heavy box has probability at most `(2|X|/n)^{|Q|}`. -/
theorem card_heavyBox15_le (hn : 350 ≤ n) (X : Finset (Fin n)) (Q : Finset (Fin m × Fin 15)) :
    ((heavyBox15 X Q).card : ℝ) ≤ (2 * (X.card : ℝ) / n) ^ Q.card * Fintype.card (W15 n m) := by
  rw [heavyBox15, Fintype.card_piFinset, card_wiring15]
  push_cast
  calc (∏ j, ((univ.filter fun e : Fin 15 ↪ Fin n => ∀ p, (j, p) ∈ Q → e p ∈ X).card : ℝ))
      ≤ ∏ j : Fin m, ((2 * (X.card : ℝ) / n) ^ (univ.filter fun p : Fin 15 => (j, p) ∈ Q).card *
          (n.descFactorial 15 : ℕ)) := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
        have := card_fiber15_le hn (univ.filter fun p : Fin 15 => (j, p) ∈ Q) X
        simpa using this
    _ = (2 * (X.card : ℝ) / n) ^ Q.card * ((n.descFactorial 15 : ℕ) : ℝ) ^ m := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← card_eq_sum_fibers15, prod_const, card_univ,
          Fintype.card_fin]

open Classical in
/-- The non-`HeavyOK15` wirings are covered by heavy boxes. -/
theorem card_not_heavy15_le (hn : 350 ≤ n) {a L : ℕ} (han : a ≤ n) :
    ((univ.filter fun S : W15 n m => ¬ HeavyOK15 S a L).card : ℝ) ≤
      (n.choose a : ℝ) * ((m * 15).choose (L + 1)) * (2 * a / n) ^ (L + 1) *
        Fintype.card (W15 n m) := by
  classical
  have hsub : (univ.filter fun S : W15 n m => ¬ HeavyOK15 S a L) ⊆
      (powersetCard a (univ : Finset (Fin n))).biUnion fun X =>
        (powersetCard (L + 1) (univ : Finset (Fin m × Fin 15))).biUnion fun Q => heavyBox15 X Q := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, HeavyOK15, not_forall, not_le] at hS
    obtain ⟨X₀, hX₀, hL⟩ := hS
    obtain ⟨X, hX₀X, -, hX⟩ := exists_subsuperset_card_eq (subset_univ X₀) hX₀
      (by simpa using han)
    have hsl : slots (k := 15) S X₀ ⊆ slots (k := 15) S X := by
      intro q hq; simp only [slots, mem_filter, mem_univ, true_and] at hq ⊢; exact hX₀X hq
    obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (s := slots (k := 15) S X)
      (n := L + 1) (by have := card_le_card hsl; omega)
    simp only [mem_biUnion, mem_powersetCard]
    refine ⟨X, ⟨subset_univ _, hX⟩, Q, ⟨subset_univ _, hQc⟩, ?_⟩
    simp only [heavyBox15, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    intro j p hp
    have := hQ hp
    simp only [slots, mem_filter, mem_univ, true_and] at this
    exact this
  refine (Nat.cast_le.2 (card_le_card hsub)).trans ?_
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  calc ∑ X ∈ powersetCard a (univ : Finset (Fin n)),
        (((powersetCard (L + 1) (univ : Finset (Fin m × Fin 15))).biUnion
          fun Q => heavyBox15 X Q).card : ℝ)
      ≤ ∑ X ∈ powersetCard a (univ : Finset (Fin n)),
          ∑ Q ∈ powersetCard (L + 1) (univ : Finset (Fin m × Fin 15)),
            (2 * (a : ℝ) / n) ^ (L + 1) * Fintype.card (W15 n m) := by
        refine sum_le_sum fun X hX => ?_
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        push_cast
        refine sum_le_sum fun Q hQ => ?_
        have := card_heavyBox15_le hn X Q
        rwa [(mem_powersetCard.1 hX).2, (mem_powersetCard.1 hQ).2] at this
    _ = _ := by
        simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, Fintype.card_prod,
          nsmul_eq_mul]
        ring

/-- The union-bound term. -/
theorem heavy_term15 {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hn : 0 < n) {a ℓ Λ : ℕ}
    (ha : 1 ≤ a) (hℓ : Λ * a ≤ ℓ) (hΛ : 60 * Real.exp 1 * Δ ≤ Λ) :
    (n.choose a : ℝ) * ((m * 15).choose ℓ) * (2 * a / n) ^ ℓ ≤
      ((n : ℝ) * Real.exp 1 / a * (1 / 2) ^ Λ) ^ a := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hΛ1 : 1 ≤ Λ := by
    have : (1 : ℝ) ≤ Λ := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    exact_mod_cast this
  have hℓ1 : 1 ≤ ℓ := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hℓ
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hap : (0 : ℝ) < a := by exact_mod_cast ha
  have hℓp : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have c1 := choose_le_exp n a ha
  have c2 := choose_le_exp (m * 15) ℓ hℓ1
  rw [← Real.exp_one_pow] at c1 c2
  have hr : ((((m * 15 : ℕ) : ℝ) / ℓ) * Real.exp 1 * (2 * a / n)) ≤ 1 / 2 := by
    have hΛa : (Λ : ℝ) * a ≤ ℓ := by exact_mod_cast hℓ
    push_cast
    rw [div_mul_eq_mul_div, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : (m : ℝ) * 15 * Real.exp 1 * (2 * a) ≤ (Δ * n) * 15 * Real.exp 1 * (2 * a) := by
      gcongr
    have h2 : (60 * Real.exp 1 * Δ) * a ≤ (Λ : ℝ) * a := by gcongr
    nlinarith
  calc (n.choose a : ℝ) * ((m * 15).choose ℓ) * (2 * a / n) ^ ℓ
      ≤ (((n : ℝ) / a) ^ a * Real.exp 1 ^ a) * ((((m * 15 : ℕ) : ℝ) / ℓ) ^ ℓ * Real.exp 1 ^ ℓ) *
          (2 * a / n) ^ ℓ := by gcongr
    _ = ((n : ℝ) * Real.exp 1 / a) ^ a *
          ((((m * 15 : ℕ) : ℝ) / ℓ) * Real.exp 1 * (2 * a / n)) ^ ℓ := by
        rw [show (n : ℝ) * Real.exp 1 / a = n / a * Real.exp 1 by ring, mul_pow, mul_pow, mul_pow]
        ring
    _ ≤ ((n : ℝ) * Real.exp 1 / a) ^ a * (1 / 2) ^ ℓ := by gcongr
    _ ≤ ((n : ℝ) * Real.exp 1 / a) ^ a * (1 / 2) ^ (Λ * a) := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hℓ) (by positivity)
    _ = _ := by rw [pow_mul, ← mul_pow]


/-! ## The random-wiring theorem -/

/-- `M = ⌈224K⁴⌉`. -/
noncomputable def M15 (Δ : ℝ) : ℕ := ⌈224 * K15 Δ ^ 4⌉₊

/-- `Λ = ⌈4368eM + 60eΔ⌉ + 4`. -/
noncomputable def L15 (Δ : ℝ) : ℕ := ⌈4368 * Real.exp 1 * M15 Δ + 60 * Real.exp 1 * Δ⌉₊ + 4

/-- All PC refutations (every field, every `y`) of the canonical CNF have degree `> D₀`. -/
def PCHard15 (P : (Fin 15 → Bool) → Bool) (S : W15 n m) (D₀ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] (y : Fin m → Bool) (D : ℕ),
    PCRefutes (clausePoly F '' canonCNFk P S y) D → D₀ < D

theorem expands15_hexp {S : W15 n m} {s : ℕ} (h : Expands15 S s) :
    ∀ T : Finset (Fin m), T.card ≤ s →
      (((15 : ℕ) : ℝ) - 1 - 1 / 4) * T.card ≤ (nbhdK S T).card := by
  intro T hT
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · simp [h0]
  have := h T hpos hT
  have : (55 * T.card : ℝ) < 4 * (nbhdK S T).card := by exact_mod_cast this
  push_cast
  linarith

/-- Expansion plus the occurrence bound give PC hardness for every 2-stifled `P` (Lemma G). -/
theorem pcHard15_of {P : (Fin 15 → Bool) → Bool} (hP : Stifled2 15 P) {S : W15 n m} {s a : ℕ}
    (hs : 2 ≤ s) (ha : 15 ≤ a) (hexp : Expands15 S s) (hH : HeavyOK15 S a (s / 1092)) :
    PCHard15 P S a := by
  intro F _ y D hD
  by_contra hle
  push Not at hle
  refine lemmaG F (k := 15) (by norm_num) hP S y (ε := 1 / 4) (by norm_num) hs
    (expands15_hexp hexp) (fun X hX => ?_) hD
  have h1 := hH X (hX.trans (max_le hle ha))
  have hC : ((15 - 1).choose 2 : ℝ) = 91 := by norm_num [Nat.choose]
  rw [hC]
  have h2 : 1092 * (slots (k := 15) S X).card ≤ s := by
    have := Nat.div_mul_le_self s 1092; omega
  have : (1092 * (slots (k := 15) S X).card : ℝ) ≤ s := by exact_mod_cast h2
  linarith

open Classical in
/-- **Lemma G for random 15-wirings.** Let `m ≤ Δn` with `Δ ≥ 1`, `K = 14e¹⁵Δ`, `M = ⌈224K⁴⌉`,
`Λ = ⌈4368eM + 60eΔ⌉ + 4` and `n ≥ 16380MΛ`. Then all but a `(448K⁴ + 2184MΛ)/n` fraction of the
`(n)₁₅^m` wirings are such that, for every 2-stifled 15-ary `P` (e.g. `majXor 3`), every field and
every target `y`, every PC refutation of the canonical CNF has degree `> ⌊n/(1092MΛ)⌋`. -/
theorem pc_hardness_random15 {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 16380 * M15 Δ * L15 Δ ≤ n) :
    ((univ.filter fun S : W15 n m =>
        ¬ ∀ P, Stifled2 15 P → PCHard15 P S (n / (1092 * M15 Δ * L15 Δ))).card : ℝ) ≤
      (448 * K15 Δ ^ 4 + 2184 * M15 Δ * L15 Δ) / n * Fintype.card (W15 n m) := by
  set M := M15 Δ with hMdef
  set Λ := L15 Δ with hΛdef
  have hK1 := one_le_K15 hΔ
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hM : 224 * K15 Δ ^ 4 ≤ (M : ℝ) := Nat.le_ceil _
  have hMpos : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  have hΛ4 : 4 ≤ Λ := by simp [hΛdef, L15]
  have hΛge : 4368 * Real.exp 1 * M + 60 * Real.exp 1 * Δ ≤ (Λ : ℝ) := by
    rw [hΛdef, L15]; push_cast
    have := Nat.le_ceil (4368 * Real.exp 1 * M15 Δ + 60 * Real.exp 1 * Δ)
    linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hΛ60 : 60 * Real.exp 1 * Δ ≤ (Λ : ℝ) := by nlinarith [Real.exp_pos 1]
  set s := n / M with hsdef
  set L := s / 1092 with hLdef
  set a := L / Λ with hadef
  have ha_eq : a = n / (1092 * M * Λ) := by
    rw [hadef, hLdef, hsdef, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; ring_nf
  have hN : 0 < 1092 * M * Λ := by positivity
  have ha15 : 15 ≤ a := by
    rw [ha_eq, Nat.le_div_iff_mul_le hN]; nlinarith
  have hs2 : 2 ≤ s := by
    have : 1092 * Λ * 15 ≤ s := by
      rw [hsdef, Nat.le_div_iff_mul_le (by omega)]; nlinarith
    omega
  have hn350 : 350 ≤ n := by nlinarith
  have han : a ≤ n := by rw [ha_eq]; exact Nat.div_le_self _ _
  have hΛa : Λ * a ≤ L + 1 := by
    have := Nat.div_mul_le_self L Λ; rw [← hadef] at this; nlinarith
  have hsub : (univ.filter fun S : W15 n m =>
        ¬ ∀ P, Stifled2 15 P → PCHard15 P S (n / (1092 * M * Λ))) ⊆
      (univ.filter fun S : W15 n m => ¬ Expands15 S s) ∪
        (univ.filter fun S : W15 n m => ¬ HeavyOK15 S a L) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_union] at hS ⊢
    by_contra h
    push Not at h
    apply hS
    intro P hP
    rw [← ha_eq]
    exact pcHard15_of hP hs2 ha15 h.1 h.2
  refine (Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
  push_cast
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hE : ((univ.filter fun S : W15 n m => ¬ Expands15 S s).card : ℝ) ≤
      448 * K15 Δ ^ 4 / n * Fintype.card (W15 n m) := by
    refine card_not_expands15_le hΔ hm (by omega) ?_
    have : M * s ≤ n := Nat.mul_div_le n M
    calc 224 * K15 Δ ^ 4 * (s : ℝ) ≤ M * s := by gcongr
      _ ≤ n := by exact_mod_cast this
  have hH : ((univ.filter fun S : W15 n m => ¬ HeavyOK15 S a L).card : ℝ) ≤
      2184 * M * Λ / n * Fintype.card (W15 n m) := by
    refine (card_not_heavy15_le hn350 han).trans ?_
    gcongr
    have hT := heavy_term15 hΔ hm (by omega) (by omega : 1 ≤ a) hΛa hΛ60
    refine hT.trans ?_
    have hap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hna : (n : ℝ) ≤ 2184 * M * Λ * a := by
      have h1 := Nat.div_add_mod n (1092 * M * Λ)
      have h2 := Nat.mod_lt n hN
      rw [← ha_eq] at h1
      have : n ≤ 2184 * M * Λ * a := by nlinarith
      exact_mod_cast this
    have h2Λ : 4368 * Real.exp 1 * M * Λ ≤ (2 : ℝ) ^ Λ := by
      have h1 : ((Λ ^ 2 : ℕ) : ℝ) ≤ ((2 ^ Λ : ℕ) : ℝ) := by exact_mod_cast sq_le_two_pow hΛ4
      push_cast at h1
      have : 4368 * Real.exp 1 * M * Λ ≤ (Λ : ℝ) * Λ := by
        have hΛ0 : (0 : ℝ) ≤ Λ := by positivity
        have : 4368 * Real.exp 1 * M ≤ (Λ : ℝ) := by nlinarith [Real.exp_pos 1]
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
      _ ≤ 2184 * M * Λ / n := by
          rw [div_le_div_iff₀ hap hnpos]; linarith
  have := add_le_add hE hH
  calc _ ≤ _ := this
    _ = _ := by ring

open Classical in
/-- **MAJ5∘XOR_3 on random wirings, canonical CNF and the learner's extended CNF.** Under the
hypotheses of `pc_hardness_random15`, all but a `(448K⁴ + 2184MΛ)/n` fraction of the wirings have,
for every `y`: every PC refutation (any field) of the canonical CNF of MAJ5∘XOR_3, and every PC
refutation over a field of characteristic 2 of the learner's extended CNF, of degree
`> ⌊n/(1092MΛ)⌋`. -/
theorem ext_pc_hardness_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 16380 * M15 Δ * L15 Δ ≤ n) :
    ((univ.filter fun S : W15 n m => ¬ (PCHard15 (majXor 3) S (n / (1092 * M15 Δ * L15 Δ)) ∧
        ∀ (F : Type) [Field F], (2 : F) = 0 → ∀ (y : Fin m → Bool) (D : ℕ),
          PCRefutes (clausePoly F '' extCNF 3 S y) D → n / (1092 * M15 Δ * L15 Δ) < D)).card : ℝ) ≤
      (448 * K15 Δ ^ 4 + 2184 * M15 Δ * L15 Δ) / n * Fintype.card (W15 n m) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (pc_hardness_random15 hΔ hm hn)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  intro h
  apply hS
  have hP := h (majXor 3) (stifled2_majXor (r := 3) (by norm_num))
  refine ⟨hP, fun F _ h2F y D hD => ?_⟩
  -- `a ≥ 15`
  have h15 : 15 ≤ n / (1092 * M15 Δ * L15 Δ) := by
    have hK1 := one_le_K15 hΔ
    have hMpos : 1 ≤ M15 Δ := by
      have : (1 : ℝ) ≤ M15 Δ := by
        have : 224 * K15 Δ ^ 4 ≤ (M15 Δ : ℝ) := Nat.le_ceil _
        nlinarith [one_le_pow₀ (n := 4) hK1]
      exact_mod_cast this
    have hΛ : 4 ≤ L15 Δ := by simp [L15]
    rw [Nat.le_div_iff_mul_le (by positivity)]; nlinarith
  have := hP F y _ (ext_to_x_char2 h2F 3 (by norm_num) (by norm_num) S y hD)
  rcases le_total D 15 with hle | hle
  · rw [max_eq_right (by simpa using hle)] at this; omega
  · rwa [max_eq_left (by simpa using hle)] at this

end MajXor

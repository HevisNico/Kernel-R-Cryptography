import HardHalfSize
import Mathlib

/-! # Random Goldreich wirings expand (first moment, as a counting statement)

A *wiring* is a list of `m` injective 5-tuples of inputs (`Fin m → (Fin 5 ↪ Fin n)`), all
equally likely. We show:

* `privLin_ge`: unique-neighbour counting, `2|N(T)| ≤ 7|T| + #(private linear-position bits)`.
* `Expands S s` (every set `T` of `1..s` outputs has `4|N(T)| > 15|T|`) gives the two hypotheses
  `hpeel`, `hexp` of `gold_width_lower_bound` with `e = s/4` (`expands_peel`, `expands_exp`).
* **`card_not_expands_le`** (first moment / union bound): with `m ≤ Δn`, `Δ ≥ 1`,
  `K = 4e⁵Δ` and `64K⁴s ≤ n`, the number of non-expanding wirings is at most
  `(128K⁴/n) · #wirings`.
* **`hardness_of_random_wiring`** (combination): for all those wirings, every target `y` and every
  resolution certificate of non-forgeability has size `≥ exp((s/12)²/(2n))`; with `s = ⌊n/M⌋`
  this is `exp(n/C)` (`hardness_exp_linear`).
-/

namespace HardHalf

open Finset

section Expansion

variable {n m : ℕ}

/-- A wiring: `m` injective 5-tuples of inputs. -/
abbrev Wiring (n m : ℕ) := Fin m → (Fin 5 ↪ Fin n)

/-- The neighbourhood of a set of outputs (all five positions). -/
def nbhd (S : Wiring n m) (T : Finset (Fin m)) : Finset (Fin n) :=
  T.biUnion fun j => univ.image fun k => S j k

/-- Private linear-position bits of `T`: read in a linear position (`k < 3`) of some `j ∈ T` and by
no other member of `T`. -/
def privLin (S : Wiring n m) (T : Finset (Fin m)) : Finset (Fin n) :=
  (nbhd S T).filter fun v => ∃ j ∈ T, ∃ k : Fin 5, k.val < 3 ∧ S j k = v ∧
    ∀ j' ∈ T, j' ≠ j → v ∉ univ.image fun k => S j' k

/-- Expansion: every set of `1..s` outputs has more than `15/4` neighbours per output. -/
def Expands (S : Wiring n m) (s : ℕ) : Prop :=
  ∀ T : Finset (Fin m), 1 ≤ T.card → T.card ≤ s → 15 * T.card < 4 * (nbhd S T).card

/-- Unique-neighbour counting. -/
theorem privLin_ge (S : Wiring n m) (T : Finset (Fin m)) :
    2 * (nbhd S T).card ≤ 7 * T.card + (privLin S T).card := by
  classical
  set N := nbhd S T
  set E : Finset (Fin m × Fin 5) := T ×ˢ univ
  set EA : Finset (Fin m × Fin 5) := T ×ˢ (univ.filter fun k : Fin 5 => 3 ≤ k.val)
  set φ : Fin m × Fin 5 → Fin n := fun p => S p.1 p.2
  have maps : ∀ F ⊆ E, Set.MapsTo φ F N := by
    intro F hF p hp
    obtain ⟨h1, -⟩ := mem_product.1 (hF hp)
    exact mem_biUnion.2 ⟨p.1, h1, mem_image.2 ⟨p.2, mem_univ _, rfl⟩⟩
  have hEA : EA ⊆ E := product_subset_product_right (filter_subset _ _)
  have cE : E.card = ∑ v ∈ N, (E.filter fun p => φ p = v).card :=
    card_eq_sum_card_fiberwise (maps E subset_rfl)
  have cEA : EA.card = ∑ v ∈ N, (EA.filter fun p => φ p = v).card :=
    card_eq_sum_card_fiberwise (maps EA hEA)
  have cP : (privLin S T).card = ∑ v ∈ N, if v ∈ privLin S T then 1 else 0 := by
    rw [← card_filter]; congr 1; ext v; simp [privLin, N]
  have hE5 : E.card = 5 * T.card := by simp [E, card_product, mul_comm]
  have hEA2 : EA.card = 2 * T.card := by
    have : (univ.filter fun k : Fin 5 => 3 ≤ k.val).card = 2 := by decide
    simp only [EA, card_product, this, mul_comm]
  have per : ∀ v ∈ N, 2 ≤ (E.filter fun p => φ p = v).card +
      (EA.filter fun p => φ p = v).card + (if v ∈ privLin S T then 1 else 0) := by
    intro v hv
    obtain ⟨j, hj, hv'⟩ := mem_biUnion.1 hv
    obtain ⟨k, -, rfl⟩ := mem_image.1 hv'
    have hjk : (j, k) ∈ E.filter fun p => φ p = S j k := mem_filter.2 ⟨by simp [E, hj], rfl⟩
    have h1 : 1 ≤ (E.filter fun p => φ p = S j k).card := card_pos.2 ⟨_, hjk⟩
    by_cases h2 : 2 ≤ (E.filter fun p => φ p = S j k).card
    · omega
    by_cases hk : 3 ≤ k.val
    · have : 1 ≤ (EA.filter fun p => φ p = S j k).card :=
        card_pos.2 ⟨(j, k), mem_filter.2 ⟨by simp [EA, hj, hk], rfl⟩⟩
      omega
    · have hP : S j k ∈ privLin S T := by
        refine mem_filter.2 ⟨hv, j, hj, k, by omega, rfl, fun j' hj' hne hmem => ?_⟩
        obtain ⟨k', -, hk'⟩ := mem_image.1 hmem
        have hj'k' : (j', k') ∈ E.filter fun p => φ p = S j k :=
          mem_filter.2 ⟨by simp [E, hj'], hk'⟩
        have := card_le_one.1 (by omega) _ hj'k' _ hjk
        exact hne (congrArg Prod.fst this)
      simp only [hP, ↓reduceIte]; omega
  have := sum_le_sum per
  rw [sum_add_distrib, sum_add_distrib, ← cE, ← cEA, ← cP, sum_const, smul_eq_mul] at this
  omega

theorem privLin_spec {S : Wiring n m} {T : Finset (Fin m)} {v : Fin n} (hv : v ∈ privLin S T) :
    ∃ j ∈ T, ∃ k : Fin 5, k.val < 3 ∧ S j k = v ∧
      ∀ j' ∈ T, j' ≠ j → v ∉ univ.image fun k => S j' k := (mem_filter.1 hv).2

theorem expands_privLin {S : Wiring n m} {s : ℕ} (h : Expands S s) {T : Finset (Fin m)}
    (h1 : 1 ≤ T.card) (h2 : T.card ≤ s) : T.card + 1 ≤ 2 * (privLin S T).card := by
  have := h T h1 h2
  have := privLin_ge S T
  omega

/-- Expansion gives the peeling hypothesis of `gold_width_lower_bound`. -/
theorem expands_peel {S : Wiring n m} {s : ℕ} (h : Expands S s) :
    ∀ T : Finset (Fin m), T.card ≤ s → T.Nonempty →
      ∃ j ∈ T, ∃ k : Fin 5, k.val < 3 ∧ ∀ j' ∈ T, j' ≠ j →
        (fun j k => S j k) j k ∉ univ.image ((fun j k => S j k) j') := by
  intro T hT hne
  have := expands_privLin h (card_pos.2 hne) hT
  obtain ⟨v, hv⟩ : (privLin S T).Nonempty := card_pos.1 (by omega)
  obtain ⟨j, hj, k, hk, rfl, hout⟩ := privLin_spec hv
  exact ⟨j, hj, k, hk, hout⟩

/-- Expansion gives the boundary-expansion hypothesis of `gold_width_lower_bound`, `e = s/4`. -/
theorem expands_exp {S : Wiring n m} {s : ℕ} (h : Expands S s) :
    ∀ T : Finset (Fin m), s / 2 < T.card → T.card ≤ s →
      ∃ B : Finset (Fin n), s / 4 ≤ B.card ∧ ∀ v ∈ B, ∃ j ∈ T, ∃ k : Fin 5, k.val < 3 ∧
        (fun j k => S j k) j k = v ∧ ∀ j' ∈ T, j' ≠ j → v ∉ univ.image ((fun j k => S j k) j') := by
  intro T h1 h2
  have := expands_privLin h (by omega) h2
  exact ⟨privLin S T, by omega, fun v hv => privLin_spec hv⟩

/-! ### Counting wirings inside a box -/

theorem card_emb_into (R : Finset (Fin n)) :
    (univ.filter fun e : Fin 5 ↪ Fin n => ∀ k, e k ∈ R).card = R.card.descFactorial 5 := by
  rw [← Fintype.card_subtype]
  · let e : {e : Fin 5 ↪ Fin n // ∀ k, e k ∈ R} ≃ (Fin 5 ↪ R) :=
      { toFun := fun e => ⟨fun k => ⟨e.1 k, e.2 k⟩,
          fun a b h => e.1.injective (congrArg Subtype.val h)⟩
        invFun := fun f => ⟨f.trans (Function.Embedding.subtype _), fun k => (f k).2⟩
        left_inv := fun e => by ext; rfl
        right_inv := fun f => by ext; rfl }
    rw [Fintype.card_congr e, Fintype.card_embedding_eq]; simp

theorem card_wiring : Fintype.card (Wiring n m) = (n.descFactorial 5) ^ m := by
  simp [Wiring, Fintype.card_embedding_eq]

/-- Wirings whose outputs in `T` read only inputs in `R`. -/
noncomputable def boxed (T : Finset (Fin m)) (R : Finset (Fin n)) : Finset (Wiring n m) :=
  Fintype.piFinset fun j => if j ∈ T then univ.filter (fun e : Fin 5 ↪ Fin n => ∀ k, e k ∈ R)
    else univ

theorem card_boxed (T : Finset (Fin m)) (R : Finset (Fin n)) :
    (boxed T R).card = (R.card.descFactorial 5) ^ T.card * (n.descFactorial 5) ^ (m - T.card) := by
  classical
  rw [boxed, Fintype.card_piFinset]
  have : ∀ j, (if j ∈ T then univ.filter (fun e : Fin 5 ↪ Fin n => ∀ k, e k ∈ R) else univ).card
      = if j ∈ T then R.card.descFactorial 5 else n.descFactorial 5 := by
    intro j; split_ifs
    · exact card_emb_into R
    · simp [Fintype.card_embedding_eq]
  simp only [this]
  rw [prod_ite, prod_const, prod_const]
  congr 2
  · congr 1; ext j; simp
  · rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]
    congr 1
    · simp
    · congr 1; ext j; simp

theorem descFactorial_mul_pow_le {r n : ℕ} (h : r ≤ n) (k : ℕ) :
    r.descFactorial k * n ^ k ≤ r ^ k * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have key : (r - k) * n ≤ r * (n - k) := by
      rcases le_or_gt k r with hk | hk
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_sub_cancel_left, show k + a + c - k = a + c by omega]
        nlinarith
      · rw [Nat.sub_eq_zero_of_le hk.le]; simp
    calc (r - k) * r.descFactorial k * (n ^ k * n)
        = (r.descFactorial k * n ^ k) * ((r - k) * n) := by ring
      _ ≤ (r ^ k * n.descFactorial k) * (r * (n - k)) := Nat.mul_le_mul ih key
      _ = r ^ k * r * ((n - k) * n.descFactorial k) := by ring

/-- One box has probability at most `(|R|/n)^{5|T|}`. -/
theorem card_boxed_le (T : Finset (Fin m)) (R : Finset (Fin n)) (hn : 5 ≤ n) :
    ((boxed T R).card : ℝ) ≤ ((R.card : ℝ) / n) ^ (5 * T.card) * Fintype.card (Wiring n m) := by
  rw [card_boxed, card_wiring]
  have hT : T.card ≤ m := (card_le_univ T).trans (by simp)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hRn : R.card ≤ n := (card_le_univ R).trans (by simp)
  have hd := descFactorial_mul_pow_le hRn 5
  have hd' : ((R.card.descFactorial 5 : ℕ) : ℝ) ≤ ((R.card : ℝ) / n) ^ 5 * (n.descFactorial 5 : ℕ) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hd
  have hsplit : (n.descFactorial 5) ^ m = (n.descFactorial 5) ^ T.card *
      (n.descFactorial 5) ^ (m - T.card) := by rw [← pow_add]; congr 1; omega
  rw [hsplit]
  push_cast
  rw [pow_mul, ← mul_assoc, ← mul_pow]
  gcongr

/-! ### The first-moment estimate -/

/-- The constant `K = 4e⁵Δ`. -/
noncomputable def Kc (Δ : ℝ) : ℝ := 4 * Real.exp 5 * Δ

theorem one_le_Kc {Δ : ℝ} (hΔ : 1 ≤ Δ) : 1 ≤ Kc Δ := by
  have : 1 ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
  unfold Kc; nlinarith

theorem choose_le_exp (a t : ℕ) (ht : 1 ≤ t) :
    (a.choose t : ℝ) ≤ ((a : ℝ) / t) ^ t * Real.exp t := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) t a
  have h2 := Real.pow_div_factorial_le_exp (t : ℝ) (by positivity) t
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  have e : (a : ℝ) ^ t / t.factorial = ((a : ℝ) / t) ^ t * ((t : ℝ) ^ t / t.factorial) := by
    rw [div_pow]; field_simp
  rw [e] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- One term of the union bound. -/
theorem term_le {Δ : ℝ} (hΔ : 1 ≤ Δ) {n m t : ℕ} (hm : (m : ℝ) ≤ Δ * n) (ht : 1 ≤ t)
    (hz : 64 * Kc Δ ^ 4 * t ≤ n) (hρn : 15 * t / 4 ≤ n) :
    (m.choose t : ℝ) * (n.choose (15 * t / 4)) * (((15 * t / 4 : ℕ) : ℝ) / n) ^ (5 * t) ≤
      64 * Kc Δ ^ 4 / n * (t / 2 ^ t) := by
  set ρ := 15 * t / 4 with hρdef
  set K := Kc Δ with hK
  have hK1 : 1 ≤ K := one_le_Kc hΔ
  have hρ1 : 1 ≤ ρ := by omega
  have hρ4 : ρ ≤ 4 * t := by omega
  set q := 4 * t - ρ with hqdef
  have hq : t ≤ 4 * q := by omega
  have hq1 : 1 ≤ q := by omega
  have h5 : 5 * t = ρ + t + q := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  have hρp : (0 : ℝ) < ρ := by exact_mod_cast hρ1
  set a : ℝ := (ρ : ℝ) / n with ha
  have ha0 : 0 < a := by positivity
  have hρ4' : (ρ : ℝ) ≤ 4 * t := by exact_mod_cast hρ4
  have ha4 : a ≤ 4 * t / n := by rw [ha]; gcongr
  -- binomial bounds
  have c1 := choose_le_exp m t ht
  have c2 := choose_le_exp n ρ hρ1
  have step1 : (m.choose t : ℝ) * (n.choose ρ) * a ^ (5 * t) ≤
      (((m : ℝ) / t) ^ t * Real.exp t) * (((n : ℝ) / ρ) ^ ρ * Real.exp ρ) * a ^ (5 * t) := by
    gcongr
  have hinv : ((n : ℝ) / ρ) ^ ρ * a ^ ρ = 1 := by
    rw [← mul_pow, ha, div_mul_div_comm, mul_comm (n : ℝ), div_self (by positivity), one_pow]
  have step2 : (((m : ℝ) / t) ^ t * Real.exp t) * (((n : ℝ) / ρ) ^ ρ * Real.exp ρ) * a ^ (5 * t)
      = ((m : ℝ) / t * a) ^ t * a ^ q * (Real.exp t * Real.exp ρ) := by
    rw [h5, pow_add, pow_add]
    calc _ = (((n : ℝ) / ρ) ^ ρ * a ^ ρ) * (((m : ℝ) / t) ^ t * a ^ t) * a ^ q *
          (Real.exp t * Real.exp ρ) := by ring
      _ = _ := by rw [hinv, ← mul_pow]; ring
  have hma : (m : ℝ) / t * a ≤ 4 * Δ := by
    rw [ha, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : (m : ℝ) * ρ ≤ (Δ * n) * (4 * t) := mul_le_mul hm hρ4' (by positivity) (by nlinarith)
    nlinarith
  have hexp : Real.exp t * Real.exp ρ ≤ Real.exp 5 ^ t := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : (ρ : ℝ) ≤ 4 * t := hρ4'
    linarith
  have step3 : ((m : ℝ) / t * a) ^ t * a ^ q * (Real.exp t * Real.exp ρ) ≤ K ^ t * a ^ q := by
    calc _ ≤ (4 * Δ) ^ t * a ^ q * Real.exp 5 ^ t := by
          gcongr
      _ = K ^ t * a ^ q := by rw [hK, Kc]; ring
  set z : ℝ := K ^ 4 * (4 * t / n) with hz'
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
    _ = 64 * K ^ 4 / n * (t / 2 ^ t) := by rw [hz']; field_simp; ring

theorem sum_div_two_pow (N : ℕ) :
    ∑ t ∈ range N, (t : ℝ) / 2 ^ t + 2 * (N + 1) / 2 ^ N = 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    have : (2 : ℝ) * (N + 1) / 2 ^ N = 2 * ((N : ℝ) + 1 + 1) / 2 ^ (N + 1) + N / 2 ^ N := by
      rw [pow_succ]; field_simp; ring
    push_cast
    linarith

theorem sum_Icc_div_two_pow_le (s : ℕ) : ∑ t ∈ Icc 1 s, (t : ℝ) / 2 ^ t ≤ 2 := by
  have h := sum_div_two_pow (s + 1)
  have h0 : 0 ≤ 2 * ((s + 1 : ℕ) + 1 : ℝ) / 2 ^ (s + 1) := by positivity
  have hsub : ∑ t ∈ Icc 1 s, (t : ℝ) / 2 ^ t ≤ ∑ t ∈ range (s + 1), (t : ℝ) / 2 ^ t :=
    sum_le_sum_of_subset_of_nonneg (fun t ht => by simp at ht ⊢; omega)
      (fun _ _ _ => by positivity)
  push_cast at h h0
  linarith

open Classical in
/-- **Random wirings expand (first moment, counting form).** Let `m ≤ Δn` with `Δ ≥ 1`,
`K = 4e⁵Δ`, `n ≥ 5` and `64K⁴s ≤ n`. Among all `(n)₅^m` wirings, at most a `128K⁴/n` fraction
fail `Expands S s`. -/
theorem card_not_expands_le {Δ : ℝ} (hΔ : 1 ≤ Δ) {s : ℕ} (hm : (m : ℝ) ≤ Δ * n) (hn : 5 ≤ n)
    (hs : 64 * Kc Δ ^ 4 * s ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ Expands S s).card : ℝ) ≤
      128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) := by
  classical
  have hK1 := one_le_Kc hΔ
  have hs4 : 4 * s ≤ n := by
    have : (4 * s : ℝ) ≤ n := by
      have : (1 : ℝ) ≤ Kc Δ ^ 4 := one_le_pow₀ hK1
      have hs0 : (0 : ℝ) ≤ s := by positivity
      nlinarith
    exact_mod_cast this
  set total := (Fintype.card (Wiring n m) : ℝ)
  have hsub : (univ.filter fun S : Wiring n m => ¬ Expands S s) ⊆
      (Icc 1 s).biUnion fun t => (powersetCard t (univ : Finset (Fin m))).biUnion fun T =>
        (powersetCard (15 * t / 4) (univ : Finset (Fin n))).biUnion fun R => boxed T R := by
    intro S hS
    have hS := (mem_filter.1 hS).2
    simp only [Expands, not_forall, not_lt] at hS
    obtain ⟨T, h1, h2, h3⟩ := hS
    have hN : (nbhd S T).card ≤ 15 * T.card / 4 := by omega
    obtain ⟨R, hNR, hR⟩ := exists_superset_card_eq hN (by simp; omega)
    simp only [mem_biUnion, mem_Icc, mem_powersetCard]
    refine ⟨T.card, ⟨h1, h2⟩, T, ⟨subset_univ _, rfl⟩, R, ⟨subset_univ _, hR⟩, ?_⟩
    simp only [boxed, Fintype.mem_piFinset]
    intro j
    split_ifs with hj
    · exact mem_filter.2 ⟨mem_univ _, fun k => hNR (mem_biUnion.2
        ⟨j, hj, mem_image.2 ⟨k, mem_univ _, rfl⟩⟩)⟩
    · exact mem_univ _
  have hc := card_le_card hsub
  have hc' : ((univ.filter fun S : Wiring n m => ¬ Expands S s).card : ℝ) ≤
      ∑ t ∈ Icc 1 s, ∑ T ∈ powersetCard t (univ : Finset (Fin m)),
        ∑ R ∈ powersetCard (15 * t / 4) (univ : Finset (Fin n)), ((boxed T R).card : ℝ) := by
    refine (Nat.cast_le.2 (hc.trans card_biUnion_le)).trans ?_
    push_cast
    refine sum_le_sum fun t _ => ?_
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine sum_le_sum fun T _ => ?_
    exact_mod_cast card_biUnion_le
  refine hc'.trans ?_
  calc _ ≤ ∑ t ∈ Icc 1 s, ∑ T ∈ powersetCard t (univ : Finset (Fin m)),
        ∑ R ∈ powersetCard (15 * t / 4) (univ : Finset (Fin n)),
          (((15 * t / 4 : ℕ) : ℝ) / n) ^ (5 * t) * total := by
        refine sum_le_sum fun t _ => sum_le_sum fun T hT => sum_le_sum fun R hR => ?_
        have := card_boxed_le T R hn
        rw [(mem_powersetCard.1 hT).2, (mem_powersetCard.1 hR).2] at this
        exact this
    _ = ∑ t ∈ Icc 1 s, ((m.choose t : ℝ) * (n.choose (15 * t / 4)) *
          (((15 * t / 4 : ℕ) : ℝ) / n) ^ (5 * t)) * total := by
        refine sum_congr rfl fun t _ => ?_
        simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ t ∈ Icc 1 s, (64 * Kc Δ ^ 4 / n * (t / 2 ^ t)) * total := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨ht1, hts⟩ := mem_Icc.1 ht
        refine mul_le_mul_of_nonneg_right (term_le hΔ hm ht1 ?_ (by omega)) (by positivity)
        have : (t : ℝ) ≤ s := by exact_mod_cast hts
        have h0 : (0 : ℝ) ≤ 64 * Kc Δ ^ 4 := by positivity
        exact (mul_le_mul_of_nonneg_left this h0).trans hs
    _ = 64 * Kc Δ ^ 4 / n * (∑ t ∈ Icc 1 s, (t : ℝ) / 2 ^ t) * total := by
        rw [← sum_mul, ← mul_sum]
    _ ≤ 64 * Kc Δ ^ 4 / n * 2 * total := by
        gcongr; exact sum_Icc_div_two_pow_le s
    _ = 128 * Kc Δ ^ 4 / n * total := by ring

end Expansion

/-! ## Combination: random wirings give exponentially hard non-forgeability certificates -/

section Combine

open OrderNecessity OrderNecessity.GoldLocal

variable {n m : ℕ}

/-- Every resolution certificate of non-forgeability for wiring `S` has at least `exp c` lines:
for every target `y` and every axiom set of width `≤ 5` whose clauses each follow from one output
constraint of `goldCSP xorAnd S y` (e.g. the canonical CNF), every refutation has length `≥ exp c`.
By `key_iff_sat`, such a refutation exists exactly when `post y` has no lived key. -/
def HardCert (S : Wiring n m) (c : ℝ) : Prop :=
  ∀ (y : Fin m → Bool) (Ax : Set (Clause (Fin n))),
    (∀ C ∈ Ax, (goldCSP (fun _ => xorAnd) (fun j k => S j k) y).Imp C 1) →
    (∀ C ∈ Ax, C.card ≤ 5) →
    ∀ l, Derivation Ax l → (∅ : Clause (Fin n)) ∈ l → Real.exp c ≤ l.length

/-- An expanding wiring gives certificates of size `≥ exp((s/12)²/(2n))`. -/
theorem hardCert_of_expands {S : Wiring n m} {s : ℕ} (h : Expands S s) (hs : 60 ≤ s)
    (hsn : s ≤ n) : HardCert S (((s / 12 : ℕ) : ℝ) ^ 2 / (2 * n)) := by
  intro y Ax hAx hw l hd hbot
  have := gold_size_lower_bound (S := fun j k => S j k) (fun j => (S j).injective)
    (s := s) (e := s / 4) (by omega) (expands_peel h) (expands_exp h) hAx (w₀ := 5)
    (W := s / 12) (b := s / 12) hw (by omega) (by omega) (by omega) hd hbot
  simpa [sq] using this

open Classical in
/-- **Combination (counting form).** With `m ≤ Δn`, `Δ ≥ 1`, `K = 4e⁵Δ`, `n ≥ 5`,
`64K⁴s ≤ n` and `s ≥ 60`: all but a `128K⁴/n` fraction of the `(n)₅^m` wirings have every
non-forgeability certificate of resolution size `≥ exp((s/12)²/(2n))`. -/
theorem hardness_of_random_wiring {Δ : ℝ} (hΔ : 1 ≤ Δ) {s : ℕ} (hm : (m : ℝ) ≤ Δ * n)
    (hn : 5 ≤ n) (hs : 64 * Kc Δ ^ 4 * s ≤ n) (hs60 : 60 ≤ s) :
    ((univ.filter fun S : Wiring n m => ¬ HardCert S (((s / 12 : ℕ) : ℝ) ^ 2 / (2 * n))).card : ℝ)
      ≤ 128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) := by
  have hsn : s ≤ n := by
    have : (1 : ℝ) ≤ Kc Δ ^ 4 := one_le_pow₀ (one_le_Kc hΔ)
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have : (s : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (card_not_expands_le hΔ hm hn hs)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  exact fun h => hS (hardCert_of_expands h hs60 hsn)

/-- The integer `M = ⌈64K⁴⌉`. -/
noncomputable def Mc (Δ : ℝ) : ℕ := ⌈64 * Kc Δ ^ 4⌉₊

open Classical in
/-- **Headline (exp(Ω(n)) form).** Let `m ≤ Δn` with `Δ ≥ 1`, `M = ⌈64K⁴⌉`, `K = 4e⁵Δ`, and
`n ≥ 720M`. Then all but a `128K⁴/n` fraction of the wirings (a fraction `→ 0` as `n → ∞`) have
every resolution certificate of non-forgeability of size `≥ exp(n / (1152 M²))`. -/
theorem hardness_exp_linear {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 720 * Mc Δ ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ HardCert S ((n : ℝ) / (1152 * (Mc Δ : ℝ) ^ 2))).card : ℝ)
      ≤ 128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) := by
  set M := Mc Δ with hMdef
  have hK1 := one_le_Kc hΔ
  have hM : 64 * Kc Δ ^ 4 ≤ (M : ℝ) := Nat.le_ceil _
  have hMpos : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  set s := n / M with hsdef
  have hs60 : 60 ≤ s := by
    rw [hsdef, Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have hs : 64 * Kc Δ ^ 4 * s ≤ n := by
    have : M * s ≤ n := Nat.mul_div_le n M
    calc 64 * Kc Δ ^ 4 * (s : ℝ) ≤ M * s := by gcongr
      _ ≤ n := by exact_mod_cast this
  have main := hardness_of_random_wiring hΔ hm (by omega) hs hs60
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) main
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  intro h
  apply hS
  intro y Ax hAx hw l hd hbot
  refine le_trans (Real.exp_le_exp.2 ?_) (h y Ax hAx hw l hd hbot)
  -- exponent comparison: n/(1152 M²) ≤ ⌊⌊n/M⌋/12⌋² / (2n)
  set L := 12 * M with hL
  have hdiv : s / 12 = n / L := by rw [hsdef, hL, Nat.div_div_eq_div_mul, mul_comm]
  rw [hdiv]
  set x : ℕ := n / L with hx
  have hLpos : (0 : ℝ) < L := by rw [hL]; positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hxL : (n : ℝ) < L * (x + 1) := by
    have h1 := Nat.div_add_mod n L
    have h2 := Nat.mod_lt n (show 0 < L by omega)
    have : n < L * (x + 1) := by rw [hx]; nlinarith
    exact_mod_cast this
  have hn2L : 2 * (L : ℝ) ≤ n := by
    have : 2 * L ≤ n := by omega
    exact_mod_cast this
  have hxge : (n : ℝ) / (2 * L) ≤ x := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hML : (L : ℝ) = 12 * M := by rw [hL]; push_cast; ring
  calc (n : ℝ) / (1152 * (M : ℝ) ^ 2) = ((n : ℝ) / (2 * L)) ^ 2 / (2 * n) := by
        rw [hML]; field_simp; ring
    _ ≤ (x : ℝ) ^ 2 / (2 * n) := by gcongr

/-- The exceptional fraction `128K⁴/n` tends to `0`. -/
theorem exceptional_fraction_tendsto (Δ : ℝ) :
    Filter.Tendsto (fun n : ℕ => 128 * Kc Δ ^ 4 / (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_div_atTop_nhds_zero_nat _

/-- The canonical CNF of `goldCSP P S y`: for each output `j` and each local assignment `z` that
violates `P j (z) = y j`, the clause excluding `z` on the inputs `S j`. -/
def canonCNF (P : Fin m → (Fin 5 → Bool) → Bool) (S : Fin m → Fin 5 → Fin n)
    (y : Fin m → Bool) : Set (Clause (Fin n)) :=
  {C | ∃ j z, P j z ≠ y j ∧ C = univ.image fun k => (S j k, !z k)}

theorem canonCNF_imp (P : Fin m → (Fin 5 → Bool) → Bool) (S : Fin m → Fin 5 → Fin n)
    (y : Fin m → Bool) : ∀ C ∈ canonCNF P S y, (goldCSP P S y).Imp C 1 := by
  rintro _ ⟨j, z, hz, rfl⟩
  refine ⟨{j}, by simp, fun α hα => ?_⟩
  have hj := hα j (mem_singleton_self j)
  simp only [goldCSP, decide_eq_true_eq] at hj
  have hne : (fun k => α (S j k)) ≠ z := fun e => hz (e ▸ hj)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  refine ⟨(S j k, !z k), mem_image.2 ⟨k, mem_univ _, rfl⟩, ?_⟩
  simp only
  cases h : α (S j k) <;> cases hz' : z k <;> simp_all

theorem canonCNF_width (P : Fin m → (Fin 5 → Bool) → Bool) (S : Fin m → Fin 5 → Fin n)
    (y : Fin m → Bool) : ∀ C ∈ canonCNF P S y, C.card ≤ 5 := by
  rintro _ ⟨j, z, -, rfl⟩
  exact card_image_le.trans (by simp)

/-- The headline specialised to the canonical CNF: for all but a `128K⁴/n` fraction of wirings,
for every target `y`, every resolution refutation of the canonical CNF of "`post y` has a lived
key" has at least `exp(n/(1152M²))` lines. -/
theorem canonCNF_hard {S : Wiring n m} {c : ℝ} (h : HardCert S c) (y : Fin m → Bool)
    {l : List (Clause (Fin n))}
    (hd : Derivation (canonCNF (fun _ => xorAnd) (fun j k => S j k) y) l)
    (hbot : (∅ : Clause (Fin n)) ∈ l) : Real.exp c ≤ l.length :=
  h y _ (canonCNF_imp _ _ y) (canonCNF_width _ _ y) l hd hbot

end Combine

end HardHalf

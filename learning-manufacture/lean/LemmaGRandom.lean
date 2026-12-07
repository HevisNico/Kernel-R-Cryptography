import LemmaG

/-! # Lemma G for random wirings (counting form, all but an `O(1/n)` fraction)

Uniform random wirings (`Wiring n m`, all `(n)₅^m` equally likely) do **not** have bounded maximum
variable degree, so instead of a degree bound we use the occurrence bound of `lemmaG`:

* `HeavyOK S a L`: every set of at most `a` variables has at most `L` occurrences.
* `card_not_heavy_le` + `heavy_term` (first moment / union bound): with `m ≤ Δn`,
  `a ≥ 1`, `Λa ≤ L + 1` and `Λ ≥ 20eΔ`, the non-`HeavyOK` wirings are at most a
  `(ne/a · 2^{−Λ})^a` fraction.
* **`pc_hardness_random`**: with `M = ⌈64K⁴⌉` (as in `hardness_exp_linear`), `K = 4e⁵Δ`,
  `Λ = ⌈288eM + 20eΔ⌉ + 4` and `n ≥ 360MΛ`: all but a `(128K⁴ + 144MΛ)/n` fraction of the
  wirings have, for every 3-forcing `P` (e.g. `maj5`), every field and every `y`, every PC
  refutation of the canonical CNF of degree `> ⌊n/(72MΛ)⌋`.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset HardHalf

variable {n m : ℕ}

/-! ## Occurrence bounds -/

/-- Every set of at most `a` variables has at most `L` occurrences. -/
def HeavyOK (S : Wiring n m) (a L : ℕ) : Prop :=
  ∀ X : Finset (Fin n), X.card ≤ a → (slots (k := 5) S X).card ≤ L

/-- Wirings in which the occurrences `Q` all read variables of `X`. -/
noncomputable def heavyBox (X : Finset (Fin n)) (Q : Finset (Fin m × Fin 5)) :
    Finset (Wiring n m) :=
  Fintype.piFinset fun j => univ.filter fun e : Fin 5 ↪ Fin n => ∀ p, (j, p) ∈ Q → e p ∈ X

theorem card_emb_constr (P : Finset (Fin 5)) (X : Finset (Fin n)) :
    (univ.filter fun e : Fin 5 ↪ Fin n => ∀ p, p ∈ P → e p ∈ X).card ≤
      X.card ^ P.card * n ^ (5 - P.card) := by
  classical
  have h := card_le_card_of_injOn (s := univ.filter fun e : Fin 5 ↪ Fin n => ∀ p, p ∈ P → e p ∈ X)
    (t := Fintype.piFinset fun p : Fin 5 => if p ∈ P then X else univ)
    (fun e => (⇑e : Fin 5 → Fin n))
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
    have : (univ.filter fun p : Fin 5 => p ∈ P) = P := by ext p; simp
    rw [this]; simp

theorem pow_five_le (hn : 40 ≤ n) : (n : ℝ) ^ 5 ≤ 2 * (n.descFactorial 5 : ℕ) := by
  have h1 : ((n + 1 - 5) ^ 5 : ℕ) ≤ n.descFactorial 5 := Nat.pow_sub_le_descFactorial n 5
  have h2 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h1' : ((n : ℝ) - 4) ^ 5 ≤ (n.descFactorial 5 : ℕ) := by
    rw [← h2]; exact_mod_cast (show n + 1 - 5 = n - 4 by omega) ▸ h1
  have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (9 / 10 * (n : ℝ)) ^ 5 ≤ ((n : ℝ) - 4) ^ 5 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 5
  have h4 : (n : ℝ) ^ 5 ≤ 2 * (9 / 10 * (n : ℝ)) ^ 5 := by
    rw [mul_pow]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ n by positivity) 5]
  linarith

theorem card_fiber_le (hn : 40 ≤ n) (P : Finset (Fin 5)) (X : Finset (Fin n)) :
    ((univ.filter fun e : Fin 5 ↪ Fin n => ∀ p, p ∈ P → e p ∈ X).card : ℝ) ≤
      (2 * (X.card : ℝ) / n) ^ P.card * (n.descFactorial 5 : ℕ) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp [Fintype.card_embedding_eq]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq := hP.card_pos
  have hq5 : P.card ≤ 5 := (card_le_univ P).trans (by simp)
  have h1 : ((univ.filter fun e : Fin 5 ↪ Fin n => ∀ p, p ∈ P → e p ∈ X).card : ℝ) ≤
      (X.card : ℝ) ^ P.card * (n : ℝ) ^ (5 - P.card) := by
    exact_mod_cast card_emb_constr P X
  refine h1.trans ?_
  have e : (X.card : ℝ) ^ P.card * (n : ℝ) ^ (5 - P.card) =
      ((X.card : ℝ) / n) ^ P.card * (n : ℝ) ^ 5 := by
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hq5]
  rw [e]
  have h2 : (1 : ℝ) * 2 ≤ 2 ^ P.card := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ P.card := pow_le_pow_right₀ (by norm_num) hq
    simpa using this
  have h5 := pow_five_le hn
  have e2 : (2 * (X.card : ℝ) / n) = 2 * ((X.card : ℝ) / n) := by ring
  rw [e2, mul_pow]
  have hx : (0 : ℝ) ≤ ((X.card : ℝ) / n) ^ P.card := by positivity
  have hD : (0 : ℝ) ≤ (n.descFactorial 5 : ℕ) := by positivity
  calc ((X.card : ℝ) / n) ^ P.card * (n : ℝ) ^ 5
      ≤ ((X.card : ℝ) / n) ^ P.card * (2 * (n.descFactorial 5 : ℕ)) :=
        mul_le_mul_of_nonneg_left h5 hx
    _ ≤ ((X.card : ℝ) / n) ^ P.card * (2 ^ P.card * (n.descFactorial 5 : ℕ)) := by
        gcongr; linarith
    _ = _ := by ring

theorem card_eq_sum_fibers (Q : Finset (Fin m × Fin 5)) :
    Q.card = ∑ j, (univ.filter fun p : Fin 5 => (j, p) ∈ Q).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  have : Q.filter (fun q => q.1 = j) =
      (univ.filter fun p : Fin 5 => (j, p) ∈ Q).map ⟨fun p => (j, p), fun a b h => (Prod.mk.inj h).2⟩ := by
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
theorem card_heavyBox_le (hn : 40 ≤ n) (X : Finset (Fin n)) (Q : Finset (Fin m × Fin 5)) :
    ((heavyBox X Q).card : ℝ) ≤ (2 * (X.card : ℝ) / n) ^ Q.card * Fintype.card (Wiring n m) := by
  rw [heavyBox, Fintype.card_piFinset, card_wiring]
  push_cast
  calc (∏ j, ((univ.filter fun e : Fin 5 ↪ Fin n => ∀ p, (j, p) ∈ Q → e p ∈ X).card : ℝ))
      ≤ ∏ j : Fin m, ((2 * (X.card : ℝ) / n) ^ (univ.filter fun p : Fin 5 => (j, p) ∈ Q).card *
          (n.descFactorial 5 : ℕ)) := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
        have := card_fiber_le hn (univ.filter fun p : Fin 5 => (j, p) ∈ Q) X
        simpa using this
    _ = (2 * (X.card : ℝ) / n) ^ Q.card * ((n.descFactorial 5 : ℕ) : ℝ) ^ m := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← card_eq_sum_fibers, prod_const, card_univ,
          Fintype.card_fin]

open Classical in
/-- The non-`HeavyOK` wirings are covered by heavy boxes. -/
theorem card_not_heavy_le (hn : 40 ≤ n) {a L : ℕ} (han : a ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ HeavyOK S a L).card : ℝ) ≤
      (n.choose a : ℝ) * ((m * 5).choose (L + 1)) * (2 * a / n) ^ (L + 1) *
        Fintype.card (Wiring n m) := by
  classical
  have hsub : (univ.filter fun S : Wiring n m => ¬ HeavyOK S a L) ⊆
      (powersetCard a (univ : Finset (Fin n))).biUnion fun X =>
        (powersetCard (L + 1) (univ : Finset (Fin m × Fin 5))).biUnion fun Q => heavyBox X Q := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, HeavyOK, not_forall, not_le] at hS
    obtain ⟨X₀, hX₀, hL⟩ := hS
    obtain ⟨X, hX₀X, -, hX⟩ := exists_subsuperset_card_eq (subset_univ X₀) hX₀
      (by simpa using han)
    have hsl : slots (k := 5) S X₀ ⊆ slots (k := 5) S X := by
      intro q hq; simp only [slots, mem_filter, mem_univ, true_and] at hq ⊢; exact hX₀X hq
    obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (s := slots (k := 5) S X)
      (n := L + 1) (by have := card_le_card hsl; omega)
    simp only [mem_biUnion, mem_powersetCard]
    refine ⟨X, ⟨subset_univ _, hX⟩, Q, ⟨subset_univ _, hQc⟩, ?_⟩
    simp only [heavyBox, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    intro j p hp
    have := hQ hp
    simp only [slots, mem_filter, mem_univ, true_and] at this
    exact this
  refine (Nat.cast_le.2 (card_le_card hsub)).trans ?_
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  calc ∑ X ∈ powersetCard a (univ : Finset (Fin n)),
        (((powersetCard (L + 1) (univ : Finset (Fin m × Fin 5))).biUnion
          fun Q => heavyBox X Q).card : ℝ)
      ≤ ∑ X ∈ powersetCard a (univ : Finset (Fin n)),
          ∑ Q ∈ powersetCard (L + 1) (univ : Finset (Fin m × Fin 5)),
            (2 * (a : ℝ) / n) ^ (L + 1) * Fintype.card (Wiring n m) := by
        refine sum_le_sum fun X hX => ?_
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        push_cast
        refine sum_le_sum fun Q hQ => ?_
        have := card_heavyBox_le hn X Q
        rwa [(mem_powersetCard.1 hX).2, (mem_powersetCard.1 hQ).2] at this
    _ = _ := by
        simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, Fintype.card_prod,
          nsmul_eq_mul]
        ring

/-- The union-bound term. -/
theorem heavy_term {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hn : 0 < n) {a ℓ Λ : ℕ}
    (ha : 1 ≤ a) (hℓ : Λ * a ≤ ℓ) (hΛ : 20 * Real.exp 1 * Δ ≤ Λ) :
    (n.choose a : ℝ) * ((m * 5).choose ℓ) * (2 * a / n) ^ ℓ ≤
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
  have c2 := choose_le_exp (m * 5) ℓ hℓ1
  rw [← Real.exp_one_pow] at c1 c2
  have hr : ((((m * 5 : ℕ) : ℝ) / ℓ) * Real.exp 1 * (2 * a / n)) ≤ 1 / 2 := by
    have hΛa : (Λ : ℝ) * a ≤ ℓ := by exact_mod_cast hℓ
    push_cast
    rw [div_mul_eq_mul_div, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : (m : ℝ) * 5 * Real.exp 1 * (2 * a) ≤ (Δ * n) * 5 * Real.exp 1 * (2 * a) := by
      gcongr
    have h2 : (20 * Real.exp 1 * Δ) * a ≤ (Λ : ℝ) * a := by gcongr
    nlinarith
  calc (n.choose a : ℝ) * ((m * 5).choose ℓ) * (2 * a / n) ^ ℓ
      ≤ (((n : ℝ) / a) ^ a * Real.exp 1 ^ a) * ((((m * 5 : ℕ) : ℝ) / ℓ) ^ ℓ * Real.exp 1 ^ ℓ) *
          (2 * a / n) ^ ℓ := by gcongr
    _ = ((n : ℝ) * Real.exp 1 / a) ^ a *
          ((((m * 5 : ℕ) : ℝ) / ℓ) * Real.exp 1 * (2 * a / n)) ^ ℓ := by
        rw [show (n : ℝ) * Real.exp 1 / a = n / a * Real.exp 1 by ring, mul_pow, mul_pow, mul_pow]
        ring
    _ ≤ ((n : ℝ) * Real.exp 1 / a) ^ a * (1 / 2) ^ ℓ := by gcongr
    _ ≤ ((n : ℝ) * Real.exp 1 / a) ^ a * (1 / 2) ^ (Λ * a) := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hℓ) (by positivity)
    _ = _ := by rw [pow_mul, ← mul_pow]

theorem sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

/-! ## The random-wiring theorem -/

/-- The constant `Λ = ⌈288eM + 20eΔ⌉ + 4` (with `M = ⌈64K⁴⌉`). -/
noncomputable def Lc (Δ : ℝ) : ℕ := ⌈288 * Real.exp 1 * Mc Δ + 20 * Real.exp 1 * Δ⌉₊ + 4

/-- All PC refutations (every field, every target `y`) of the canonical CNF of `goldCSP P S y`
have degree `> D₀`. -/
def PCHard (P : (Fin 5 → Bool) → Bool) (S : Wiring n m) (D₀ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] (y : Fin m → Bool) (D : ℕ),
    PCRefutes (clausePoly F '' canonCNF (fun _ => P) (fun j k => S j k) y) D → D₀ < D

/-- Expansion plus the occurrence bound give PC hardness (via `lemmaG`). -/
theorem pcHard_of {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P) {S : Wiring n m} {s a : ℕ}
    (hs : 2 ≤ s) (ha : 5 ≤ a) (hexp : Expands S s) (hH : HeavyOK S a (s / 72)) :
    PCHard P S a := by
  intro F _ y D hD
  by_contra hle
  push Not at hle
  refine lemmaG F (k := 5) (by norm_num) (stifled2_of_forcing3 hP) S y (ε := 1 / 4) (by norm_num)
    hs (expands_hexp hexp) (fun X hX => ?_) (by rwa [canonCNFk_eq])
  have h1 := hH X (hX.trans (max_le hle ha))
  have hC : ((5 - 1).choose 2 : ℝ) = 6 := by norm_num [Nat.choose]
  rw [hC]
  have h2 : 72 * (slots (k := 5) S X).card ≤ s := by
    have := Nat.div_mul_le_self s 72; omega
  have : (72 * (slots (k := 5) S X).card : ℝ) ≤ s := by exact_mod_cast h2
  linarith

open Classical in
/-- **Lemma G for random wirings.** Let `m ≤ Δn` with `Δ ≥ 1`, `M = ⌈64K⁴⌉`, `K = 4e⁵Δ`,
`Λ = Lc Δ`, and `n ≥ 360MΛ`. Then all but a `(128K⁴ + 144MΛ)/n` fraction of the `(n)₅^m`
wirings are such that, for every 3-forcing `P` (e.g. `maj5`), every field and every target `y`,
every PC refutation of the canonical CNF has degree `> ⌊n/(72MΛ)⌋`. -/
theorem pc_hardness_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 360 * Mc Δ * Lc Δ ≤ n) :
    ((univ.filter fun S : Wiring n m =>
        ¬ ∀ P, Forcing3 P → PCHard P S (n / (72 * Mc Δ * Lc Δ))).card : ℝ) ≤
      (128 * Kc Δ ^ 4 + 144 * Mc Δ * Lc Δ) / n * Fintype.card (Wiring n m) := by
  set M := Mc Δ with hMdef
  set Λ := Lc Δ with hΛdef
  have hK1 := one_le_Kc hΔ
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hM : 64 * Kc Δ ^ 4 ≤ (M : ℝ) := Nat.le_ceil _
  have hMpos : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  have hΛ4 : 4 ≤ Λ := by simp [hΛdef, Lc]
  have hΛge : 288 * Real.exp 1 * M + 20 * Real.exp 1 * Δ ≤ (Λ : ℝ) := by
    rw [hΛdef, Lc]; push_cast
    have := Nat.le_ceil (288 * Real.exp 1 * Mc Δ + 20 * Real.exp 1 * Δ)
    linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hΛ20 : 20 * Real.exp 1 * Δ ≤ (Λ : ℝ) := by nlinarith [Real.exp_pos 1]
  set s := n / M with hsdef
  set L := s / 72 with hLdef
  set a := L / Λ with hadef
  have ha_eq : a = n / (72 * M * Λ) := by
    rw [hadef, hLdef, hsdef, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; ring_nf
  have hN : 0 < 72 * M * Λ := by positivity
  have ha5 : 5 ≤ a := by
    rw [ha_eq, Nat.le_div_iff_mul_le hN]; nlinarith
  have hs2 : 2 ≤ s := by
    have : 72 * Λ * 5 ≤ s := by
      rw [hsdef, Nat.le_div_iff_mul_le (by omega)]; nlinarith
    omega
  have hn40 : 40 ≤ n := by nlinarith
  have han : a ≤ n := by rw [ha_eq]; exact Nat.div_le_self _ _
  have hΛa : Λ * a ≤ L + 1 := by
    have := Nat.div_mul_le_self L Λ; rw [← hadef] at this; nlinarith
  -- the two exceptional sets
  have hsub : (univ.filter fun S : Wiring n m =>
        ¬ ∀ P, Forcing3 P → PCHard P S (n / (72 * M * Λ))) ⊆
      (univ.filter fun S : Wiring n m => ¬ Expands S s) ∪
        (univ.filter fun S : Wiring n m => ¬ HeavyOK S a L) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_union] at hS ⊢
    by_contra h
    push Not at h
    apply hS
    intro P hP
    rw [← ha_eq]
    exact pcHard_of hP hs2 ha5 h.1 h.2
  refine (Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
  push_cast
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- expansion part
  have hE : ((univ.filter fun S : Wiring n m => ¬ Expands S s).card : ℝ) ≤
      128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) := by
    refine card_not_expands_le hΔ hm (by omega) ?_
    have : M * s ≤ n := Nat.mul_div_le n M
    calc 64 * Kc Δ ^ 4 * (s : ℝ) ≤ M * s := by gcongr
      _ ≤ n := by exact_mod_cast this
  -- occurrence part
  have hH : ((univ.filter fun S : Wiring n m => ¬ HeavyOK S a L).card : ℝ) ≤
      144 * M * Λ / n * Fintype.card (Wiring n m) := by
    refine (card_not_heavy_le hn40 han).trans ?_
    gcongr
    have hT := heavy_term hΔ hm (by omega) (by omega : 1 ≤ a) hΛa hΛ20
    refine hT.trans ?_
    -- `n/a ≤ 144MΛ`
    have hap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hna : (n : ℝ) ≤ 144 * M * Λ * a := by
      have h1 := Nat.div_add_mod n (72 * M * Λ)
      have h2 := Nat.mod_lt n hN
      rw [← ha_eq] at h1
      have : n ≤ 144 * M * Λ * a := by nlinarith
      exact_mod_cast this
    have h2Λ : 288 * Real.exp 1 * M * Λ ≤ (2 : ℝ) ^ Λ := by
      have h1 : ((Λ ^ 2 : ℕ) : ℝ) ≤ ((2 ^ Λ : ℕ) : ℝ) := by exact_mod_cast sq_le_two_pow hΛ4
      push_cast at h1
      have : 288 * Real.exp 1 * M * Λ ≤ (Λ : ℝ) * Λ := by
        have hΛ0 : (0 : ℝ) ≤ Λ := by positivity
        have : 288 * Real.exp 1 * M ≤ (Λ : ℝ) := by nlinarith [Real.exp_pos 1]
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
      _ ≤ 144 * M * Λ / n := by
          rw [div_le_div_iff₀ hap hnpos]; linarith
  have := add_le_add hE hH
  calc _ ≤ _ := this
    _ = _ := by ring

open Classical in
/-- `maj5` instance. -/
theorem maj5_pc_hardness_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 360 * Mc Δ * Lc Δ ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ PCHard maj5 S (n / (72 * Mc Δ * Lc Δ))).card : ℝ) ≤
      (128 * Kc Δ ^ 4 + 144 * Mc Δ * Lc Δ) / n * Fintype.card (Wiring n m) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (pc_hardness_random hΔ hm hn)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  exact fun h => hS (h maj5 forcing3_maj5)

end PCLower

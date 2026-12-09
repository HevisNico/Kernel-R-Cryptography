import BraunDensity

/-! # Unconditional DAG-like Res(⊕) lower bounds by Braun's method

No named hypothesis: Braun's generic CNF subspace criterion (vendored in `BraunPort/`,
arXiv:2609.23015) + the MN separation (`BraunSep`) + the union-bound density
(`BraunDensity`).

* **`resLin_braun_expanding`** (deterministic): let `S` be a 5-wiring with `Expands S s`, every
  variable in at most `d₀ ≥ 1` constraints, `m ≥ 1`, `P` 3-forcing (e.g. `maj5`). Let
  `h, k ≥ 1` with `72 d₀ k (max(2h+5, 4h+1)+1) ≤ s`, `360 d₀ ≤ s`, `h(k+1)+1 ≤ n`, and, with
  `ρ = 1024 (5 d₀)²`, `z = ρ² k / n ≤ 1/4` and `64 m z² ≤ 1`. Then every Res(⊕) refutation of
  the canonical CNF (for every `y`) has `exp((h−1)k²/n) ≤ 2(3·size + 32m)`.
  For bounded `d₀`, `s = Θ(n)`, `m = Θ(n)`, taking `k = Θ(√n)` and `h = Θ(√n)` gives size
  `exp(Ω(√n))`.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset HardHalf

variable {n m : ℕ}

/-- `C(N', k)·N^k ≤ C(N, k)·N'^k` for `N' ≤ N`. -/
theorem choose_mul_pow_le_of_le {N' N : ℕ} (hN : N' ≤ N) :
    ∀ k, N'.choose k * N ^ k ≤ N.choose k * N' ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := choose_mul_pow_le_of_le hN k
    have e1 := Nat.choose_succ_right_eq N' k
    have e2 := Nat.choose_succ_right_eq N k
    have hstep : (N' - k) * N ≤ (N - k) * N' := by
      rw [Nat.sub_mul, Nat.sub_mul]
      have : k * N' ≤ k * N := Nat.mul_le_mul_left _ hN
      rw [mul_comm N' N]; omega
    have key : N'.choose (k + 1) * N ^ (k + 1) * (k + 1) ≤
        N.choose (k + 1) * N' ^ (k + 1) * (k + 1) := by
      calc N'.choose (k + 1) * N ^ (k + 1) * (k + 1)
          = N'.choose k * N ^ k * ((N' - k) * N) := by rw [mul_right_comm, e1]; ring
        _ ≤ N.choose k * N' ^ k * ((N - k) * N') := Nat.mul_le_mul ih hstep
        _ = N.choose (k + 1) * N' ^ (k + 1) * (k + 1) := by
          rw [show N.choose (k + 1) * N' ^ (k + 1) * (k + 1) =
            N.choose (k + 1) * (k + 1) * N' ^ (k + 1) by ring, e2]; ring
    exact Nat.le_of_mul_le_mul_right key (by omega)

/-- The canonical CNF has at most `32m` clauses. -/
theorem card_canonIdx_le (P : (Fin 5 → Bool) → Bool) (y : Fin m → Bool) :
    Fintype.card (CanonIdx P y) ≤ 32 * m := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp [Fintype.card_prod, mul_comm]

/-- **Unconditional Res(⊕) lower bound on an expanding bounded-degree wiring.** -/
theorem resLin_braun_expanding {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    (S : Wiring n m) (hm : 0 < m) {s d₀ : ℕ} (hexp : Expands S s) (hd₀ : 1 ≤ d₀)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v).card ≤ d₀)
    (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hB : 72 * d₀ * (k * (max (2 * h + 5) (4 * h + 1) + 1)) ≤ s) (hs : 360 * d₀ ≤ s)
    (hhk : h * (k + 1) + 1 ≤ n)
    (hz : ((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n) ≤ 1 / 4)
    (hz2 : 64 * m * ((((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2) ≤ 1)
    (y : Fin m → Bool) {l : List (LinClause n)}
    (hl : ResLin (canonCNF (fun _ => P) (fun j k => S j k) y) l)
    (hbot : (∅ : LinClause n) ∈ l) :
    Real.exp (((h - 1 : ℕ) : ℝ) * k ^ 2 / n) ≤ 2 * (3 * l.length + 32 * m) := by
  classical
  have hP2 := stifled2_of_forcing3 hP
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- a canonical clause exists
  have : Nonempty (CanonIdx P y) := by
    obtain ⟨z, hz⟩ := hP {0, 1, 2} (by decide) (!y ⟨0, hm⟩)
    exact ⟨⟨(⟨0, hm⟩, z), by rw [hz z fun _ _ => rfl]; cases y ⟨0, hm⟩ <;> decide⟩⟩
  set G := gFrame P S y
  -- the MN occurrence conditions
  have hnb : ∀ X : Finset (Fin n), d₀ * X.card * 72 ≤ s →
      2 * ((G.nb X).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := by
    intro X hX
    have h1 := nb_card_le P S y X
    have h2 := slots_card_le S hdeg X
    have hC : (5 - 1).choose 2 = 6 := by decide
    rw [hC] at h1
    have : 2 * (G.nb X).card * 6 ≤ s := by nlinarith
    have : (2 * (G.nb X).card * 6 : ℝ) ≤ s := by exact_mod_cast this
    linarith
  have hD : ∀ X : Finset (Fin n), X.card ≤ k * (max (2 * h + 5) (4 * h + 1) + 1) →
      2 * ((G.nb X).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := fun X hX =>
    hnb X (by nlinarith)
  have hvars : ∀ j, 2 * ((G.nb (G.vars j)).card : ℝ) ≤ (1 - 2 * (1 / 4)) / 3 * s := by
    intro j
    refine hnb _ ?_
    have : (G.vars j).card ≤ 5 := card_image_le.trans (by simp)
    nlinarith
  -- the good family
  set Good := (powersetCard k (univ : Finset (Fin n))).filter fun t => G.Sup s t = ∅
  have hGk : ∀ t ∈ Good, t.card ≤ k := fun t ht => (mem_powersetCard.1 (mem_filter.1 ht).1).2.le
  have hGs : ∀ t ∈ Good, G.Sup s t = ∅ := fun t ht => (mem_filter.1 ht).2
  have hbraun := resLin_good_bound hP2 S y (by omega) (expands_hexp hexp) h k hh hk hD hvars
    Good hGk hGs (by rwa [canonCNFk_eq]) hbot
  -- the density
  have hbad := card_bad_le (ar := 5) P S y (by norm_num) hP2 (expands_hexp hexp)
    (card_nbrs_le S hdeg) (Dg := 5 * d₀) (by omega) hn k (by norm_num; push_cast at hz; exact hz)
  norm_num at hbad
  have hsplit := card_filter_add_card_filter_not (s := powersetCard k (univ : Finset (Fin n)))
    (fun t => G.Sup s t = ∅)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hsplit
  set A := n.choose k
  have hkn : k ≤ n := by nlinarith
  have hA : 0 < A := Nat.choose_pos hkn
  have hGood : (A : ℝ) ≤ 2 * Good.card := by
    have h1 : ((Good.card : ℕ) : ℝ) + (((powersetCard k (univ : Finset (Fin n))).filter
        fun t => ¬ G.Sup s t = ∅).card : ℝ) = A := by exact_mod_cast hsplit
    have hz2' := hz2
    norm_num at hz2'
    have h2 : (32 * m * (((1024 * (5 * (d₀ : ℝ)) ^ 2) ^ 2 * ((k : ℝ) / n)) ^ 2)) * A ≤
        A / 2 := by
      have hA0 : (0 : ℝ) ≤ A := by positivity
      nlinarith
    have := hbad.trans h2
    linarith
  clear hbad hz hz2
  -- binomial comparison
  obtain ⟨N', hN'⟩ : ∃ N', N' = n - (h * (k + 1) + 1) + k := ⟨_, rfl⟩
  rw [← hN'] at hbraun
  have hhk1 : k + 1 ≤ h * (k + 1) := Nat.le_mul_of_pos_left _ hh
  have hN'n : N' ≤ n := by omega
  have hN'k : k ≤ N' := by omega
  have hcomp := choose_mul_pow_le_of_le hN'n k
  set Lc := 3 * l.length + Fintype.card (CanonIdx P y)
  -- `n^k ≤ 2 Lc N'^k`
  have hpow : (n : ℝ) ^ k ≤ 2 * Lc * (N' : ℝ) ^ k := by
    have hb : (Good.card : ℝ) ≤ Lc * N'.choose k := by exact_mod_cast hbraun
    have hnk : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
    have hL0 : (0 : ℝ) ≤ Lc := by positivity
    have h0 : (A : ℝ) ≤ 2 * Lc * N'.choose k := by linarith
    have h2 : ((N'.choose k * n ^ k : ℕ) : ℝ) ≤ ((A * N' ^ k : ℕ) : ℝ) := by exact_mod_cast hcomp
    push_cast at h2
    have hA' : (0 : ℝ) < A := by exact_mod_cast hA
    have : (A : ℝ) * n ^ k ≤ A * (2 * Lc * (N' : ℝ) ^ k) :=
      calc (A : ℝ) * n ^ k ≤ 2 * Lc * N'.choose k * n ^ k := mul_le_mul_of_nonneg_right h0 hnk
        _ = 2 * Lc * (N'.choose k * n ^ k) := by ring
        _ ≤ 2 * Lc * (A * N' ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = A * (2 * Lc * (N' : ℝ) ^ k) := by ring
    exact le_of_mul_le_mul_left this hA'
  -- `exp(k (n − N')/n) ≤ (n/N')^k`
  have hN'pos : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hgap : ((h - 1 : ℕ) : ℝ) * k ≤ (n : ℝ) - N' := by
    have : (h - 1) * k + N' ≤ n := by
      have : (h - 1) * k + k ≤ h * (k + 1) + 1 := by
        rcases Nat.exists_eq_add_of_le hh with ⟨h', rfl⟩
        simp only [Nat.add_sub_cancel_left]; nlinarith
      omega
    have : (((h - 1) * k + N' : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have hratio : Real.exp (((h - 1 : ℕ) : ℝ) * k / n) ≤ n / N' := by
    rw [le_div_iff₀ hN'pos]
    have h1 := Real.add_one_le_exp (-(((h - 1 : ℕ) : ℝ) * k / n))
    have h2 : Real.exp (((h - 1 : ℕ) : ℝ) * k / n) * Real.exp (-(((h - 1 : ℕ) : ℝ) * k / n)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : (N' : ℝ) ≤ n * (-(((h - 1 : ℕ) : ℝ) * k / n) + 1) := by
      rw [mul_add, mul_one, mul_neg, mul_div_cancel₀ _ hnpos.ne']; linarith
    have hE : 0 < Real.exp (((h - 1 : ℕ) : ℝ) * k / n) := Real.exp_pos _
    calc Real.exp (((h - 1 : ℕ) : ℝ) * k / n) * N'
        ≤ Real.exp (((h - 1 : ℕ) : ℝ) * k / n) * (n * Real.exp (-(((h - 1 : ℕ) : ℝ) * k / n))) := by
          gcongr; exact h3.trans (by gcongr)
      _ = n := by rw [mul_left_comm, h2, mul_one]
  have hfin : Real.exp (((h - 1 : ℕ) : ℝ) * k ^ 2 / n) ≤ 2 * Lc := by
    have e : Real.exp (((h - 1 : ℕ) : ℝ) * k ^ 2 / n) = Real.exp (((h - 1 : ℕ) : ℝ) * k / n) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e]
    calc Real.exp (((h - 1 : ℕ) : ℝ) * k / n) ^ k ≤ ((n : ℝ) / N') ^ k := by
          gcongr
      _ = (n : ℝ) ^ k / (N' : ℝ) ^ k := div_pow _ _ _
      _ ≤ 2 * Lc := by rw [div_le_iff₀ (by positivity)]; exact hpow
  have hJ := card_canonIdx_le P y
  have : (Lc : ℝ) ≤ 3 * l.length + 32 * m := by
    have : Lc ≤ 3 * l.length + 32 * m := by omega
    exact_mod_cast this
  linarith

/-- Every Res(⊕) refutation (every 3-forcing `P`, every `y`) of the canonical CNF has
`exp(c) ≤ 2(3·size + 32m)`. -/
def HardResLinBraun (S : Wiring n m) (c : ℝ) : Prop :=
  ∀ P : (Fin 5 → Bool) → Bool, Forcing3 P → ∀ (y : Fin m → Bool) (l : List (LinClause n)),
    ResLin (canonCNF (fun _ => P) (fun j k => S j k) y) l → (∅ : LinClause n) ∈ l →
      Real.exp c ≤ 2 * (3 * l.length + 32 * m)

open Classical in
/-- **Unconditional Res(⊕) lower bound for uniformly random wirings.** Let `m ≤ Δn`
(`Δ ≥ 1`, `m ≥ 1`), `n ≥ 40`, `64K⁴s ≤ n` (`K = 4e⁵Δ`), `d₀ + 1 ≥ 20eΔ`, and `h, k` satisfy
the conditions of `resLin_braun_expanding` for `s` and `d₀`. Then all but a
`128K⁴/n + e·n·2^{−(d₀+1)}` fraction of the `(n)₅^m` wirings satisfy `HardResLinBraun` with
exponent `(h−1)k²/n`. (Uniform wirings have unbounded maximum degree; the second term pays for
the maximum degree `≤ d₀`, so `d₀ ≈ 2 log₂ n` makes it `O(1/n)`.) -/
theorem resLin_braun_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hm1 : 0 < m)
    (hn : 40 ≤ n) {s d₀ : ℕ} (hsn : 64 * Kc Δ ^ 4 * s ≤ n) (hd₀ : 20 * Real.exp 1 * Δ ≤ d₀ + 1)
    (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hB : 72 * d₀ * (k * (max (2 * h + 5) (4 * h + 1) + 1)) ≤ s) (hs : 360 * d₀ ≤ s)
    (hhk : h * (k + 1) + 1 ≤ n)
    (hz : ((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n) ≤ 1 / 4)
    (hz2 : 64 * m * ((((1024 * (5 * d₀) ^ 2 : ℕ) : ℝ) ^ 2 * ((k : ℝ) / n)) ^ 2) ≤ 1) :
    ((univ.filter fun S : Wiring n m =>
        ¬ HardResLinBraun S (((h - 1 : ℕ) : ℝ) * k ^ 2 / n)).card : ℝ) ≤
      (128 * Kc Δ ^ 4 / n + n * Real.exp 1 * (1 / 2) ^ (d₀ + 1)) * Fintype.card (Wiring n m) := by
  have hd₁ : 1 ≤ d₀ := by
    -- `d₀ + 1 ≥ 20eΔ ≥ 20e > 2`
    have h2 : (2 : ℝ) < d₀ + 1 := by
      have := Real.add_one_le_exp (1 : ℝ); nlinarith
    have : (1 : ℝ) < d₀ := by linarith
    exact_mod_cast this.le
  have hsub : (univ.filter fun S : Wiring n m =>
        ¬ HardResLinBraun S (((h - 1 : ℕ) : ℝ) * k ^ 2 / n)) ⊆
      (univ.filter fun S : Wiring n m => ¬ Expands S s) ∪
        (univ.filter fun S : Wiring n m => ¬ HeavyOK S 1 d₀) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_union] at hS ⊢
    by_contra hc
    push Not at hc
    apply hS
    intro P hP y l hl hbot
    have hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v).card ≤ d₀ := by
      intro v
      have := hc.2 {v} (by simp)
      have e : slots (k := 5) S {v} = univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v := by
        ext q; simp [slots]
      rwa [e] at this
    exact resLin_braun_expanding hP S hm1 hc.1 hd₁ hdeg h k hh hk hB hs hhk hz hz2 y hl hbot
  refine (Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
  push_cast
  have hE := card_not_expands_le hΔ hm (by omega) hsn
  have hH := card_not_heavy_le (m := m) hn (a := 1) (L := d₀) (by omega)
  have hT := heavy_term hΔ hm (by omega) (a := 1) (ℓ := d₀ + 1) (Λ := d₀ + 1) le_rfl (by omega)
    (by exact_mod_cast hd₀)
  simp only [Nat.cast_one, div_one, pow_one] at hT
  have hW : (0 : ℝ) ≤ Fintype.card (Wiring n m) := by positivity
  have hH' : ((univ.filter fun S : Wiring n m => ¬ HeavyOK S 1 d₀).card : ℝ) ≤
      n * Real.exp 1 * (1 / 2) ^ (d₀ + 1) * Fintype.card (Wiring n m) := by
    refine hH.trans ?_
    simp only [Nat.cast_one] at hT ⊢
    exact mul_le_mul_of_nonneg_right hT hW
  calc _ ≤ 128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) +
        n * Real.exp 1 * (1 / 2) ^ (d₀ + 1) * Fintype.card (Wiring n m) := add_le_add hE hH'
    _ = _ := by ring

end PCLower

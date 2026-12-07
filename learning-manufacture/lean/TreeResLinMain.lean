import TreeResLinBarrier

/-! # Tree-like Res(⊕) hardness of non-forgeability for random wirings

* `HardCertLin P S c`: for every target `y` and every clause set whose clauses each follow from
  one output constraint of `goldCSP P S y` (e.g. the canonical CNF), every PDT refutation, hence
  every tree-like Res(⊕) refutation (`HardCertLin.tres`), has at least `2^c` leaves.
* `hardCertLin_of_expands`: a `Forcing3` predicate on a wiring with `Expands S s` gives
  `HardCertLin P S K` for `4K ≤ 3s`.
* **`treeResLin_exp_linear`** (counting form, same exceptional fraction as `hardness_exp_linear`):
  for `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 5`, all but a `128K⁴/n` fraction of the `(n)₅^m` wirings
  (`K = 4e⁵Δ`) have every tree-like Res(⊕) certificate of non-forgeability of size
  `≥ 2^⌊n/(2M)⌋`, `M = ⌈64K⁴⌉`, for every `Forcing3` predicate; `treeResLin_exp_linear_maj5`
  instantiates it to the threshold predicate `maj5`.
* Non-vacuity: `canonCNF_pdt_complete` (an unsatisfiable instance has a PDT refutation of its
  canonical CNF, of size `2^n`) and `card_sat_targets_le` (at most `2^n` of the `2^m` targets are
  satisfiable).
-/

namespace HardHalf

open Finset

section Main

variable {n m : ℕ}

/-- Every PDT (tree-like Res(⊕)) certificate of non-forgeability for predicate `P` and wiring `S`
has at least `2^c` leaves. -/
def HardCertLin (P : (Fin 5 → Bool) → Bool) (S : Wiring n m) (c : ℕ) : Prop :=
  ∀ (y : Fin m → Bool) (Ax : Set (Clause (Fin n))),
    (∀ C ∈ Ax, (goldCSP (fun _ => P) (fun j k => S j k) y).Imp C 1) →
    ∀ t : PDT n (Clause (Fin n)), t.Refutes Ax → 2 ^ c ≤ t.size

theorem hardCertLin_of_expands {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P) {S : Wiring n m}
    {s K : ℕ} (h : Expands S s) (hK : 4 * K ≤ 3 * s) : HardCertLin P S K :=
  fun y _ hAx _ ht => pdt_lower_bound hP h hK y hAx ht

/-- The bound for tree-like Res(⊕) proof trees (number of axiom leaves). -/
theorem HardCertLin.tres {P : (Fin 5 → Bool) → Bool} {S : Wiring n m} {c : ℕ}
    (h : HardCertLin P S c) (y : Fin m → Bool) {Ax : Set (Clause (Fin n))}
    (hAx : ∀ C ∈ Ax, (goldCSP (fun _ => P) (fun j k => S j k) y).Imp C 1) (π : TRes Ax ∅) :
    2 ^ c ≤ π.leaves := by
  rw [← TRes.toPDT_size]; exact h y Ax hAx _ π.toPDT_refutes

/-- The bound for the canonical CNF. -/
theorem HardCertLin.canon {P : (Fin 5 → Bool) → Bool} {S : Wiring n m} {c : ℕ}
    (h : HardCertLin P S c) (y : Fin m → Bool) {t : PDT n (Clause (Fin n))}
    (ht : t.Refutes (canonCNF (fun _ => P) (fun j k => S j k) y)) : 2 ^ c ≤ t.size :=
  h y _ (canonCNF_imp _ _ y) t ht

open Classical in
/-- **Combination (counting form).** For a `Forcing3` predicate, `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 5`,
`64K⁴s ≤ n` and `4K' ≤ 3s`: all but a `128K⁴/n` fraction of the wirings have every tree-like
Res(⊕) certificate of non-forgeability of size `≥ 2^K'`. -/
theorem treeResLin_of_random_wiring {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P) {Δ : ℝ}
    (hΔ : 1 ≤ Δ) {s K : ℕ} (hm : (m : ℝ) ≤ Δ * n) (hn : 5 ≤ n) (hs : 64 * Kc Δ ^ 4 * s ≤ n)
    (hK : 4 * K ≤ 3 * s) :
    ((univ.filter fun S : Wiring n m => ¬ HardCertLin P S K).card : ℝ) ≤
      128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (card_not_expands_le hΔ hm hn hs)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  exact fun h => hS (hardCertLin_of_expands hP h hK)

open Classical in
/-- **Headline (exp(Ω(n)) form).** For every `Forcing3` predicate, `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 5`:
all but a `128K⁴/n` fraction of the wirings (`K = 4e⁵Δ`) have every tree-like Res(⊕)
certificate of non-forgeability of size `≥ 2^⌊n/(2M)⌋`, `M = ⌈64K⁴⌉`. -/
theorem treeResLin_exp_linear {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P) {Δ : ℝ}
    (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hn : 5 ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ HardCertLin P S (n / (2 * Mc Δ))).card : ℝ) ≤
      128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) := by
  set M := Mc Δ with hMdef
  have hK1 := one_le_Kc hΔ
  have hM : 64 * Kc Δ ^ 4 ≤ (M : ℝ) := Nat.le_ceil _
  set s := n / M with hsdef
  have hs : 64 * Kc Δ ^ 4 * s ≤ n := by
    have : M * s ≤ n := Nat.mul_div_le n M
    calc 64 * Kc Δ ^ 4 * (s : ℝ) ≤ M * s := by gcongr
      _ ≤ n := by exact_mod_cast this
  refine treeResLin_of_random_wiring hP hΔ hm hn hs ?_
  have : n / (2 * M) = s / 2 := by rw [hsdef, Nat.div_div_eq_div_mul, mul_comm]
  omega

open Classical in
/-- The headline for the threshold predicate `maj5`. -/
theorem treeResLin_exp_linear_maj5 {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hn : 5 ≤ n) :
    ((univ.filter fun S : Wiring n m => ¬ HardCertLin maj5 S (n / (2 * Mc Δ))).card : ℝ) ≤
      128 * Kc Δ ^ 4 / n * Fintype.card (Wiring n m) :=
  treeResLin_exp_linear forcing3_maj5 hΔ hm hn

/-! ### Non-vacuity -/

open Classical in
/-- **Completeness for the canonical CNF.** If `goldCSP P S y` is unsatisfiable (by `key_iff_sat`:
`post y` has no lived key), its canonical CNF has a PDT refutation, of size `2^n`. -/
theorem canonCNF_pdt_complete (P : (Fin 5 → Bool) → Bool) (S : Wiring n m) (y : Fin m → Bool)
    (h : ¬ ∃ x : Fin n → Bool, ∀ j, P (fun k => x (S j k)) = y j) :
    ∃ t : PDT n (Clause (Fin n)),
      t.Refutes (canonCNF (fun _ => P) (fun j k => S j k) y) ∧ t.size = 2 ^ n := by
  let lab : (Fin n → Bool) → Clause (Fin n) := fun z =>
    if hz : ∃ j, P (fun k => z (S j k)) ≠ y j then canonCl S hz.choose z else ∅
  refine ⟨qt lab (univ : Finset (Fin n)).toList fun _ => false, ?_, ?_⟩
  · refine qt_valid _ lab (fun _ => True) univ ?_ _ _ _ ∅ (fun _ h => h)
      (fun _ _ _ h => absurd h (Finset.notMem_empty _))
      (fun v _ => Or.inr (mem_toList.2 (mem_univ v)))
    intro z x _ hz
    have hxz : x = z := funext fun v => hz v (mem_univ v)
    subst hxz
    have hex : ∃ j, P (fun k => x (S j k)) ≠ y j := by
      by_contra hne; push Not at hne; exact h ⟨x, hne⟩
    have hl : lab x = canonCl S hex.choose x := by simp only [lab, hex, ↓reduceDIte]
    rw [hl]
    refine ⟨⟨hex.choose, fun k => x (S hex.choose k), hex.choose_spec, rfl⟩, ?_⟩
    rintro ⟨l, hl', hle⟩
    obtain ⟨k, -, rfl⟩ := mem_image.1 hl'
    cases hc : x (S hex.choose k) <;> simp [hc] at hle
  · rw [qt_size, length_toList, card_univ, Fintype.card_fin]

open Classical in
/-- At most `2^n` of the `2^m` targets are satisfiable (have a lived key); for `m > n` almost every
target has no key, and then `canonCNF_pdt_complete` and `HardCertLin` apply. -/
theorem card_sat_targets_le (P : (Fin 5 → Bool) → Bool) (S : Wiring n m) :
    (univ.filter fun y : Fin m → Bool => ∃ x : Fin n → Bool, ∀ j, P (fun k => x (S j k)) = y j).card
      ≤ 2 ^ n := by
  calc _ ≤ (univ.image fun x : Fin n → Bool => fun j => P (fun k => x (S j k))).card := by
        refine card_le_card fun y hy => ?_
        obtain ⟨x, hx⟩ := (mem_filter.1 hy).2
        exact mem_image.2 ⟨x, mem_univ _, funext hx⟩
    _ ≤ (univ : Finset (Fin n → Bool)).card := card_image_le
    _ = 2 ^ n := by simp

end Main

end HardHalf

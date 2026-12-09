import CspGadget
import MajXorRandom

/-! # The CSP-to-curriculum gadget for MAJ5∘XOR₃ (README §8ter)

`CspGadget` turns any CSP `K` into a curriculum `gadgetCurr K` and proves: every decision tree
separating its arrow-of-time pair has depth `> s` as soon as `K` is `s`-locally satisfiable
(`depth_gt_of_locallySat`). There this is instantiated for Goldreich's 5-ary `xorAnd`, whose
local satisfiability comes from a single always-sensitive private variable
(`HardHalf.locallySat_of_peel`). Here it is instantiated for the 15-ary predicate MAJ5∘XOR₃
(`MajXor.majXor 3`), which has no always-sensitive variable: one input flip changes one block
parity, and that need not change the majority.

* `Forcible K i B`: constraint `i` can be satisfied from every assignment by changing only the
  variables of `B`. **`locallySat_of_force`** (forcing peel): if every non-empty family `T` of
  `≤ s` constraints has a member `i` with such a `B` that no other member of `T` reads, then `K`
  is `s`-locally satisfiable. `locallySat_of_peel` is the special case `B = {v}`
  (`forcible_of_sens`).
* `par_flip`: flipping one bit flips a parity. **`majXor_force`**: if the free positions `Q` of a
  `5r`-word meet at least three blocks, the word can be changed on `Q` alone so that
  MAJ5∘XOR_r outputs any prescribed bit: flip one free bit per chosen block to set that block's
  parity, and three equal block parities fix `maj5`. `three_blocks`: at most two non-free
  positions leave at least three blocks entirely free.
* `mxK S y` (`S : W15 n m`): the CSP "MAJ5∘XOR₃ on the wiring `S` outputs `y`".
  `mxK_sat_iff`: it is satisfiable iff `y` has a preimage under `mxF 3`; `mx_arrow_disjoint_iff`:
  the arrow-of-time pair of its gadget is disjoint iff `y ∉ Im (mxF 3 S)`. `mxK_forcible`: a
  scope is forcible through any set of its positions meeting three blocks.
* `exists_uniq13`: on an `Expands15` wiring every `1 ≤ |T| ≤ s` has a member with `≥ 13` private
  positions (unique-neighbour count `PCLower.uniq_count`: `Σ #private > 12.5 |T|`).
  **`mxK_locallySat`**: an `Expands15` wiring makes `mxK S y` `s`-locally satisfiable, for
  every `y`.
* Decision trees: `mx_gadget_depth_of_expands`, `mx_gadget_kappaOne_of_expands`,
  **`mx_gadget_depth_random`** (all but a `448K⁴/n` fraction of the `(n)₁₅^m` wirings, `K =
  14e¹⁵Δ`, `224K⁴s ≤ n`: depth `> s` for every `y`) and **`mx_gadget_depth_linear`** (depth
  `> ⌊n/M⌋`, `M = ⌈224K⁴⌉`).
-/

set_option linter.unusedSectionVars false

namespace CspGadget

open Finset M2 HardHalf MajXor PCLower

/-! ## 1. The forcing peel -/

section Force

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- Constraint `i` of `K` is **forcible through `B`**: from every assignment, changing only
variables of `B` satisfies it. -/
def Forcible (K : CSP V ι) (i : ι) (B : Finset V) : Prop :=
  ∀ α : V → Bool, ∃ β : V → Bool, (∀ u ∉ B, β u = α u) ∧ K.con i β = true

variable {K : CSP V ι}

/-- An always-sensitive variable forces its constraint. -/
theorem forcible_of_sens {i : ι} {v : V} (h : K.Sens i v) : Forcible K i {v} := by
  intro α
  by_cases hc : K.con i α = true
  · exact ⟨α, fun _ _ => rfl, hc⟩
  · refine ⟨Function.update α v (!α v), fun u hu => ?_, ?_⟩
    · rw [Function.update_of_ne (fun e => hu (mem_singleton.2 e))]
    · rw [h]; simpa using hc

/-- **Forcing peel.** If every non-empty family `T` of at most `s` constraints has a member `i`
forcible through a set `B` of variables read by no other member of `T`, then every family of at
most `s` constraints is satisfiable. (Strong induction: satisfy `T.erase i`, then force `i`
without touching the variables of the others.) -/
theorem locallySat_of_force {s : ℕ}
    (hforce : ∀ T : Finset ι, T.card ≤ s → T.Nonempty → ∃ i ∈ T, ∃ B : Finset V,
      (∀ j ∈ T, j ≠ i → Disjoint B (K.vars j)) ∧ Forcible K i B) :
    K.LocallySat s := by
  classical
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => false, by simp⟩
    obtain ⟨i, hi, B, hdis, hB⟩ := hforce T hT hne
    obtain ⟨α, hα⟩ := ih (T.erase i) (erase_ssubset hi) ((card_erase_le).trans hT)
    obtain ⟨β, hβ, hβi⟩ := hB α
    refine ⟨β, fun j hj => ?_⟩
    by_cases e : j = i
    · subst e; exact hβi
    · rw [K.local_ j β α fun u hu => hβ u fun huB => disjoint_left.1 (hdis j hj e) huB hu]
      exact hα j (mem_erase.2 ⟨e, hj⟩)

/-- `locallySat_of_peel` is the special case `B = {v}` of the forcing peel. -/
theorem locallySat_of_peel' {s : ℕ}
    (hpeel : ∀ T : Finset ι, T.card ≤ s → T.Nonempty → ∃ v, K.Boundary T v) :
    K.LocallySat s := by
  refine locallySat_of_force fun T hT hne => ?_
  obtain ⟨v, i, hi, hsens, hout⟩ := hpeel T hT hne
  exact ⟨i, hi, {v}, fun j hj hji => disjoint_singleton_left.2 (hout j hj hji),
    forcible_of_sens hsens⟩

end Force

/-! ## 2. Forcing MAJ5∘XOR_r -/

section WordForce

/-- Flipping one bit flips the parity. -/
theorem par_flip : ∀ {r : ℕ} (w : Fin r → Bool) (i₀ : Fin r),
    par (fun i => if i = i₀ then !w i else w i) = !par w
  | 0, _, i₀ => i₀.elim0
  | r + 1, w, i₀ => by
    refine Fin.cases ?_ (fun k => ?_) i₀
    · simp [par, Fin.succ_ne_zero]
    · have ih := par_flip (fun i => w i.succ) k
      simp only [par, (Fin.succ_ne_zero k).symm, ↓reduceIte, Fin.succ_inj] at ih ⊢
      rw [ih]; simp

/-- **Forcing MAJ5∘XOR_r.** If the free positions `Q` meet at least three blocks (`A`), every
word `w` can be changed on `Q` alone so that MAJ5∘XOR_r outputs `b`: for each `t ∈ A` flip one
free bit of block `t` if the parity of block `t` is not `b`; then three block parities equal `b`
and `maj5` outputs `b`. -/
theorem majXor_force {r : ℕ} (Q : Finset (Fin (5 * r))) (A : Finset (Fin 5)) (hA : 3 ≤ A.card)
    (hQ : ∀ t ∈ A, ∃ i, bpos r t i ∈ Q) (w : Fin (5 * r) → Bool) (b : Bool) :
    ∃ w' : Fin (5 * r) → Bool, (∀ p ∉ Q, w' p = w p) ∧ majXor r w' = b := by
  classical
  obtain ⟨t₀, ht₀⟩ : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨i₀, -⟩ := hQ t₀ ht₀
  have hQ' : ∀ t, ∃ i : Fin r, t ∈ A → bpos r t i ∈ Q := fun t => by
    by_cases ht : t ∈ A
    · obtain ⟨i, hi⟩ := hQ t ht; exact ⟨i, fun _ => hi⟩
    · exact ⟨i₀, fun h => absurd h ht⟩
  choose c hc using hQ'
  set w' : Fin (5 * r) → Bool := fun p =>
    if (finProdFinEquiv.symm p).1 ∈ A ∧ (finProdFinEquiv.symm p).2 = c (finProdFinEquiv.symm p).1 ∧
      blk r w (finProdFinEquiv.symm p).1 ≠ b then !w p else w p
  have hw' : ∀ t i, w' (bpos r t i) =
      if t ∈ A ∧ i = c t ∧ blk r w t ≠ b then !w (bpos r t i) else w (bpos r t i) := by
    intro t i
    simp only [w', bpos, Equiv.symm_apply_apply]
  refine ⟨w', fun p hp => ?_, ?_⟩
  · simp only [w']
    split_ifs with h
    · exfalso
      obtain ⟨h1, h2, -⟩ := h
      refine hp ?_
      have : p = bpos r (finProdFinEquiv.symm p).1 (c (finProdFinEquiv.symm p).1) := by
        rw [← h2]; simp only [bpos, Prod.mk.eta, Equiv.apply_symm_apply]
      rw [this]; exact hc _ h1
    · rfl
  · refine maj5_of_three _ b A hA fun t ht => ?_
    have hblk : (fun i => w' (bpos r t i)) =
        fun i => if i = c t ∧ blk r w t ≠ b then !w (bpos r t i) else w (bpos r t i) :=
      funext fun i => by rw [hw']; simp only [ht, true_and]
    show par (fun i => w' (bpos r t i)) = b
    rw [hblk]
    by_cases hb : blk r w t = b
    · simp only [hb, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      exact hb
    · simp only [hb, ne_eq, not_false_eq_true, and_true]
      rw [par_flip (fun i => w (bpos r t i)) (c t)]
      change (!blk r w t) = b
      cases b <;> cases h : blk r w t <;> simp_all

/-- At most two non-free positions leave at least three blocks entirely free (in particular
meeting the free set). -/
theorem three_blocks {r : ℕ} (hr : 1 ≤ r) (Q : Finset (Fin (5 * r)))
    (hQ : (univ \ Q).card ≤ 2) :
    ∃ A : Finset (Fin 5), 3 ≤ A.card ∧ ∀ t ∈ A, ∃ i, bpos r t i ∈ Q := by
  classical
  let bo : Fin (5 * r) → Fin 5 := fun p => (finProdFinEquiv.symm p).1
  refine ⟨univ \ (univ \ Q).image bo, ?_, fun t ht => ⟨⟨0, hr⟩, ?_⟩⟩
  · have h1 : ((univ \ Q).image bo).card ≤ 2 := card_image_le.trans hQ
    rw [card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ, Fintype.card_fin]
    omega
  · by_contra hn
    exact (mem_sdiff.1 ht).2 (mem_image.2 ⟨bpos r t ⟨0, hr⟩, mem_sdiff.2 ⟨mem_univ _, hn⟩,
      by simp only [bo, bpos, Equiv.symm_apply_apply]⟩)

end WordForce

/-! ## 3. The MAJ5∘XOR₃ CSP -/

section MxCSP

variable {n m : ℕ}

/-- The CSP "MAJ5∘XOR₃ on the 15-wiring `S` outputs `y`": constraint `j` is
`majXor 3 (x_{S j 0}, …, x_{S j 14}) = y j`, reading the variables `S j`. -/
def mxK (S : W15 n m) (y : Fin m → Bool) : CSP (Fin n) (Fin m) where
  con j x := decide (majXor 3 (fun p => x (S j p)) = y j)
  vars j := univ.map (S j)
  local_ j α β h := by
    have : (fun p => α (S j p)) = fun p => β (S j p) :=
      funext fun p => h _ (mem_map_of_mem _ (mem_univ p))
    simp only [this]

/-- `mxK S y` is satisfiable iff `y` has a preimage under MAJ5∘XOR₃ on `S`. -/
theorem mxK_sat_iff (S : W15 n m) (y : Fin m → Bool) :
    (∃ x : Fin n → Bool, ∀ j, (mxK S y).con j x = true) ↔
      ∃ x : Fin n → Bool, mxF 3 (fun j p => S j p) x = y := by
  simp only [mxK, decide_eq_true_eq]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, funext hx⟩, fun ⟨x, hx⟩ => ⟨x, fun j => congrFun hx j⟩⟩

/-- **The arrow pair is disjoint iff `y ∉ Im f`.** -/
theorem mx_arrow_disjoint_iff (S : W15 n m) (y : Fin m → Bool) :
    Disjoint (arrowA (gadgetCurr (mxK S y))) (arrowB (gadgetCurr (mxK S y))) ↔
      ¬ ∃ x : Fin n → Bool, mxF 3 (fun j p => S j p) x = y := by
  rw [arrow_disjoint_iff_unsat, mxK_sat_iff]

/-- **Forcing a MAJ5∘XOR₃ constraint.** If the positions `Q` of scope `j` meet at least three
blocks, constraint `j` is forcible through the variables `S j (Q)`. -/
theorem mxK_forcible (S : W15 n m) (y : Fin m → Bool) (j : Fin m) (Q : Finset (Fin 15))
    (A : Finset (Fin 5)) (hA : 3 ≤ A.card) (hQ : ∀ t ∈ A, ∃ i, bpos 3 t i ∈ Q) :
    Forcible (mxK S y) j (Q.map (S j)) := by
  classical
  intro α
  obtain ⟨w', hw', hmaj⟩ := majXor_force (r := 3) Q A hA hQ (fun p => α (S j p)) (y j)
  let β : Fin n → Bool := fun u => if h : ∃ p, S j p = u then w' h.choose else α u
  have hβ : ∀ p, β (S j p) = w' p := by
    intro p
    have h : ∃ p', S j p' = S j p := ⟨p, rfl⟩
    simp only [β, h, ↓reduceDIte]
    rw [(S j).injective h.choose_spec]
  refine ⟨β, fun u hu => ?_, ?_⟩
  · by_cases h : ∃ p, S j p = u
    · obtain ⟨p, rfl⟩ := h
      rw [hβ, hw' p fun hp => hu (mem_map_of_mem _ hp)]
    · simp only [β, h, ↓reduceDIte]
  · have : (fun p => β (S j p)) = w' := funext hβ
    simp only [mxK, this, hmaj, decide_true]

/-! ## 4. Expansion gives three private blocks -/

/-- On an `Expands15` wiring, every set `T` of `1..s` outputs has a member with at least `13`
positions read by no other member of `T`: by the unique-neighbour count
`2|N(T)| ≤ 15|T| + Σ_{j ∈ T} #private(j)` and `4|N(T)| > 55|T|`, `Σ #private(j) > 12.5|T|`. -/
theorem exists_uniq13 {S : W15 n m} {s : ℕ} (h : Expands15 S s) (T : Finset (Fin m))
    (h1 : 1 ≤ T.card) (hs : T.card ≤ s) : ∃ j ∈ T, 13 ≤ (uniq S T j).card := by
  have hc := uniq_count S T
  have he := h T h1 hs
  by_contra hne
  have hle : ∀ j ∈ T, (uniq S T j).card ≤ 12 := fun j hj => by
    by_contra h'; exact hne ⟨j, hj, by omega⟩
  have hsum : ∑ j ∈ T, (uniq S T j).card ≤ ∑ _j ∈ T, 12 := sum_le_sum hle
  rw [sum_const, smul_eq_mul] at hsum
  omega

/-- **Local satisfiability of MAJ5∘XOR₃.** An `Expands15` wiring makes the MAJ5∘XOR₃ CSP
`s`-locally satisfiable, for every target `y`: in every `1 ≤ |T| ≤ s` some member has `≥ 13`
private positions, hence `≥ 3` entirely private blocks, hence is forcible through private
variables (forcing peel). -/
theorem mxK_locallySat {S : W15 n m} {s : ℕ} (h : Expands15 S s) (y : Fin m → Bool) :
    (mxK S y).LocallySat s := by
  refine locallySat_of_force fun T hT hne => ?_
  obtain ⟨j, hj, h13⟩ := exists_uniq13 h T (card_pos.2 hne) hT
  have hQ : (univ \ uniq S T j).card ≤ 2 := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, hA, hAQ⟩ := three_blocks (r := 3) (by norm_num) (uniq S T j) hQ
  refine ⟨j, hj, (uniq S T j).map (S j), fun j' hj' hne' => ?_,
    mxK_forcible S y j _ A hA hAQ⟩
  refine disjoint_left.2 fun u hu hu' => ?_
  obtain ⟨p, hp, rfl⟩ := mem_map.1 hu
  obtain ⟨q, -, hq⟩ := mem_map.1 hu'
  exact (mem_filter.1 hp).2 j' hj' hne' (mem_image.2 ⟨q, mem_univ _, hq⟩)

/-! ## 5. Decision trees -/

/-- **Expanding wiring.** For an `Expands15` wiring and every target `y`, every decision tree
separating the arrow-of-time pair of the gadget curriculum of the MAJ5∘XOR₃ CSP has depth
`> s`. -/
theorem mx_gadget_depth_of_expands {S : W15 n m} {s : ℕ} (h : Expands15 S s) (y : Fin m → Bool)
    {T : DTree (Port (mxK S y))} (hT : Separates T (gadgetCurr (mxK S y))) : s < T.depth :=
  depth_gt_of_locallySat (mxK_locallySat h y) hT

/-- If moreover `y` has no preimage, `κ₁ > s`. -/
theorem mx_gadget_kappaOne_of_expands {S : W15 n m} {s : ℕ} (h : Expands15 S s)
    (y : Fin m → Bool) (hy : ¬ ∃ x : Fin n → Bool, mxF 3 (fun j p => S j p) x = y) :
    s < kappaOne (gadgetCurr (mxK S y)) :=
  kappaOne_gt_of_locallySat (mxK_locallySat h y) fun hs => hy ((mxK_sat_iff S y).1 hs)

open Classical in
/-- **Random 15-wirings (counting form).** With `m ≤ Δn`, `Δ ≥ 1`, `K = 14e¹⁵Δ`, `n ≥ 15` and
`224K⁴s ≤ n`: all but a `448K⁴/n` fraction of the `(n)₁₅^m` wirings have, for every target `y`,
every decision tree separating the arrow-of-time pair of the MAJ5∘XOR₃ gadget curriculum of
depth `> s`. -/
theorem mx_gadget_depth_random {Δ : ℝ} (hΔ : 1 ≤ Δ) {s : ℕ} (hm : (m : ℝ) ≤ Δ * n)
    (hn : 15 ≤ n) (hs : 224 * K15 Δ ^ 4 * s ≤ n) :
    ((univ.filter fun S : W15 n m => ¬ ∀ (y : Fin m → Bool) (T : DTree (Port (mxK S y))),
        Separates T (gadgetCurr (mxK S y)) → s < T.depth).card : ℝ) ≤
      448 * K15 Δ ^ 4 / n * Fintype.card (W15 n m) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (card_not_expands15_le hΔ hm hn hs)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  exact fun h => hS fun y T hT => mx_gadget_depth_of_expands h y hT

open Classical in
/-- **Random 15-wirings, linear depth.** With `m ≤ Δn`, `Δ ≥ 1`, `M = ⌈224K⁴⌉` and `n ≥ 15`:
all but a `448K⁴/n` fraction of the wirings have, for every target `y`, every decision tree
separating the arrow-of-time pair of the MAJ5∘XOR₃ gadget curriculum of depth `> ⌊n/M⌋`. -/
theorem mx_gadget_depth_linear {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hn : 15 ≤ n) :
    ((univ.filter fun S : W15 n m => ¬ ∀ (y : Fin m → Bool) (T : DTree (Port (mxK S y))),
        Separates T (gadgetCurr (mxK S y)) → n / M15 Δ < T.depth).card : ℝ) ≤
      448 * K15 Δ ^ 4 / n * Fintype.card (W15 n m) := by
  have hM : 224 * K15 Δ ^ 4 ≤ (M15 Δ : ℝ) := Nat.le_ceil _
  have hs : 224 * K15 Δ ^ 4 * ((n / M15 Δ : ℕ) : ℝ) ≤ n := by
    have : M15 Δ * (n / M15 Δ) ≤ n := Nat.mul_div_le n (M15 Δ)
    calc 224 * K15 Δ ^ 4 * ((n / M15 Δ : ℕ) : ℝ) ≤ M15 Δ * ((n / M15 Δ : ℕ) : ℝ) := by gcongr
      _ ≤ n := by exact_mod_cast this
  exact mx_gadget_depth_random hΔ hm hn hs

end MxCSP

/-! ## Example -/

/-- Each scope is forcible through all of its variables. -/
example {n m : ℕ} (S : W15 n m) (y : Fin m → Bool) (j : Fin m) :
    Forcible (mxK S y) j (univ.map (S j)) :=
  mxK_forcible S y j univ univ (by simp) fun _ _ => ⟨0, mem_univ _⟩

end CspGadget

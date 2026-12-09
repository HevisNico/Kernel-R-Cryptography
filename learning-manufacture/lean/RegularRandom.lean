import PeelCover
import SwitchRandom

/-! # Random regular curricula: Lemma 5 holds unconditionally

`PeelCover.lean` proves Lemma 5 (`depth_gt_of_expanding`): a curriculum with no repeated lesson,
lessons of at most 3 ports, expansion `Expands74 c s` and all degrees in `[4, Δ]` has separating
depth greater than `⌊s / Δ⌋`. This file removes the expansion hypothesis for random `d`-regular
3-uniform curricula, by the first-moment count of `SwitchRandom.lean`.

Model. The ports are `Fin (3q)` (`n = 3q`). A random `d`-regular curriculum is a tuple
`σ : Fin d → Equiv.Perm (Fin (3q))` of `d` permutations, all `(n!)^d` tuples equally likely
(`Layers d q`). Layer `k` cuts the ports into the `q` lessons `{σ k (3i), σ k (3i+1),
σ k (3i+2)}`, `i < q`; the curriculum `regCurr σ` lists these `dq` lessons. So the curriculum is
the union of `d` independent uniform partitions of the ports into triples (not the configuration
model), and every port has degree exactly `d` (`deg_regCurr`). Lessons may repeat across layers;
expansion rules repeats out.

Main results
1. `card_perm_box_mul`, `card_perm_box_le` : the permutations mapping a position set `P` into a
   port set `R` number `(|R|)_{|P|} · n! / (n)_{|P|} ≤ (|R|/n)^{|P|} · n!`.
2. `card_layerWiring_boxed3_le` : the layer tuples putting a set `T` of lessons inside `R` are at
   most a `(|R|/n)^{3|T|}` fraction (the box bound of `SwitchRandom.lean` for this model).
3. `card_not_expands3_layerWiring_le` : with `d ≥ 3`, `K = Kc3 (d/3) = 2e³d/3`, `q ≥ 1` and
   `32K⁴s ≤ n`, at most a `64K⁴/n` fraction of the tuples fail `Expands3` (via
   `card_not_expands3_le_of_box`, with `m = dq = (d/3) n` lessons).
4. `regHyps_of_expands` : an expanding tuple (`s ≥ 2`) gives a curriculum with the hypotheses of
   Lemma 5 (`RegHyps`: no repeated lesson, 3-port lessons, `Expands74`, all degrees `d`).
   `card_not_regHyps_le` : with `d ≥ 4`, `M = Mc3 (d/3) = ⌈32K⁴⌉`, `n ≥ 2M` and `s = ⌊n/M⌋`, all
   but a `64K⁴/n` fraction of the tuples satisfy `RegHyps σ s`.
5. `depth_linear_random_regular` : under the same conditions, all but a `64K⁴/n` fraction of the
   tuples have every decision tree separating the arrow-of-time pair of depth `> ⌊⌊n/M⌋/d⌋`.
   `exceptional_fraction_regular_tendsto` : the fraction `64K⁴/(3q)` tends to `0`.

The constants are tiny: at `d = 4`, `K ≈ 53.6` and `M ≈ 2.6 · 10⁸`.
-/

namespace M2
open Finset

section PermBox

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The restriction of a permutation to the position set `P`, as an embedding. -/
def permRestrict (P : Finset α) (τ : Equiv.Perm α) : P ↪ α :=
  (Function.Embedding.subtype _).trans τ.toEmbedding

omit [Fintype α] [DecidableEq α] in
@[simp] theorem permRestrict_apply (P : Finset α) (τ : Equiv.Perm α) (x : P) :
    permRestrict P τ x = τ x := rfl

/-- Every embedding of `P` extends to a permutation. -/
theorem permRestrict_surjective (P : Finset α) : Function.Surjective (permRestrict P) := by
  intro f
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset α))
    (s := P) (f := fun x => if h : x ∈ P then f ⟨x, h⟩ else x) (by simp)
    (subset_univ _) (by
      intro x hx y hy hxy
      simp only [mem_coe] at hx hy
      simp only [hx, hy, dite_true] at hxy
      exact congrArg Subtype.val (f.injective hxy))
  refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), ?_⟩
  ext ⟨x, hx⟩
  simp [hg x hx, hx]

/-- All fibres of the restriction have the same size (left multiplication moves one onto
another). -/
theorem card_fiber_permRestrict (P : Finset α) (f : P ↪ α) :
    (univ.filter fun τ => permRestrict P τ = f).card =
      (univ.filter fun τ => permRestrict P τ = permRestrict P 1).card := by
  obtain ⟨τf, hτf⟩ := permRestrict_surjective P f
  refine card_bij' (fun σ _ => τf⁻¹ * σ) (fun σ _ => τf * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    ext x
    have h1 := DFunLike.congr_fun hσ x
    have h2 := DFunLike.congr_fun hτf x
    simp only [permRestrict_apply] at h1 h2
    simp [Equiv.Perm.mul_apply, h1, ← h2]
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    ext x
    have h1 := DFunLike.congr_fun hσ x
    have h2 := DFunLike.congr_fun hτf x
    simp only [permRestrict_apply, Equiv.Perm.one_apply] at h1 h2
    simp [Equiv.Perm.mul_apply, h1, h2]
  · intro σ _; simp
  · intro σ _; simp

/-- **One layer in a box.** The permutations of `α` mapping the position set `P` into the port
set `R` number exactly `(|R|)_{|P|} · |α|! / (|α|)_{|P|}`. -/
theorem card_perm_box_mul (P R : Finset α) :
    (univ.filter fun τ : Equiv.Perm α => ∀ x ∈ P, τ x ∈ R).card *
        (Fintype.card α).descFactorial P.card =
      R.card.descFactorial P.card * (Fintype.card α).factorial := by
  set c := (univ.filter fun τ => permRestrict P τ = permRestrict P 1).card with hc
  set E := univ.filter fun f : P ↪ α => ∀ x, f x ∈ R with hE
  have hEcard : E.card = R.card.descFactorial P.card := by
    rw [hE, ← Fintype.card_subtype]
    · let e : {f : P ↪ α // ∀ x, f x ∈ R} ≃ (P ↪ R) :=
        { toFun := fun f => ⟨fun x => ⟨f.1 x, f.2 x⟩,
            fun a b h => f.1.injective (congrArg Subtype.val h)⟩
          invFun := fun g => ⟨g.trans (Function.Embedding.subtype _), fun x => (g x).2⟩
          left_inv := fun f => by ext; rfl
          right_inv := fun g => by ext; rfl }
      rw [Fintype.card_congr e, Fintype.card_embedding_eq]; simp
  have hall : (Fintype.card α).factorial = (Fintype.card α).descFactorial P.card * c := by
    rw [← Fintype.card_perm, ← card_univ,
      card_eq_sum_card_fiberwise (f := permRestrict P) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    simp only [card_fiber_permRestrict, sum_const, card_univ, smul_eq_mul,
      Fintype.card_embedding_eq, Fintype.card_coe, ← hc]
  have hbox : (univ.filter fun τ : Equiv.Perm α => ∀ x ∈ P, τ x ∈ R).card = E.card * c := by
    rw [card_eq_sum_card_fiberwise (f := permRestrict P) (t := E) ?_]
    · rw [sum_congr rfl fun f hf => ?_, sum_const, smul_eq_mul]
      rw [filter_filter, hc, ← card_fiber_permRestrict P f]
      congr 1
      ext τ
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl x hx
      exact (mem_filter.1 hf).2 ⟨x, hx⟩
    · intro τ hτ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hE, permRestrict_apply] at hτ ⊢
      exact fun x => hτ x x.2
  rw [hbox, hall, hEcard]; ring

/-- **One layer in a box, probability form.** At most a `(|R|/|α|)^{|P|}` fraction of the
permutations of `α` map `P` into `R`. -/
theorem card_perm_box_le (P R : Finset α) :
    ((univ.filter fun τ : Equiv.Perm α => ∀ x ∈ P, τ x ∈ R).card : ℝ) ≤
      ((R.card : ℝ) / Fintype.card α) ^ P.card * (Fintype.card α).factorial := by
  set N := Fintype.card α
  set A := (univ.filter fun τ : Equiv.Perm α => ∀ x ∈ P, τ x ∈ R).card
  have hP : P.card ≤ N := card_le_univ P
  have hR : R.card ≤ N := card_le_univ R
  have hpos : 0 < N.descFactorial P.card := Nat.descFactorial_pos.2 hP
  have h1 := card_perm_box_mul P R
  have h2 := HardHalf.descFactorial_mul_pow_le hR P.card
  have h3 : A * N ^ P.card ≤ R.card ^ P.card * N.factorial := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc A * N ^ P.card * N.descFactorial P.card
        = (A * N.descFactorial P.card) * N ^ P.card := by ring
      _ = R.card.descFactorial P.card * N ^ P.card * N.factorial := by rw [h1]; ring
      _ ≤ R.card ^ P.card * N.descFactorial P.card * N.factorial := by gcongr
      _ = R.card ^ P.card * N.factorial * N.descFactorial P.card := by ring
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · have : P.card = 0 := by omega
    have hA : A ≤ N.factorial := by
      have := card_le_univ (univ.filter fun τ : Equiv.Perm α => ∀ x ∈ P, τ x ∈ R)
      rwa [Fintype.card_perm] at this
    rw [this, pow_zero, one_mul]; exact_mod_cast hA
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast h3

end PermBox

/-! ### Random regular curricula -/

section Regular

variable {d q : ℕ}

/-- `d` layers of permutations of the `3q` ports. -/
abbrev Layers (d q : ℕ) := Fin d → Equiv.Perm (Fin (3 * q))

/-- The position `3i + a` of port `a` of block `i`. -/
def slotPos (q : ℕ) : Fin q × Fin 3 ≃ Fin (3 * q) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm q 3))

/-- The three positions of block `i`. -/
def blockEmb (q : ℕ) (i : Fin q) : Fin 3 ↪ Fin (3 * q) :=
  ⟨fun a => slotPos q (i, a), fun a b h => by simpa using (slotPos q).injective h⟩

/-- The wiring of `d` layers: lesson `j`, with `j ↔ (k, i)`, reads the ports
`σ k (3i), σ k (3i+1), σ k (3i+2)`. -/
def layerWiring (σ : Layers d q) : Wiring3 (3 * q) (d * q) := fun j =>
  (blockEmb q (finProdFinEquiv.symm j).2).trans (σ (finProdFinEquiv.symm j).1).toEmbedding

/-- Port `a` of lesson `j` is `σ k (3i + a)`, with `j ↔ (k, i)`. -/
theorem layerWiring_apply (σ : Layers d q) (j : Fin (d * q)) (a : Fin 3) :
    layerWiring σ j a = σ (finProdFinEquiv.symm j).1 (slotPos q ((finProdFinEquiv.symm j).2, a)) :=
  rfl

/-- The curriculum of `d` layers: its `dq` lessons. -/
def regCurr (σ : Layers d q) : List (Finset (Fin (3 * q))) := curr (layerWiring σ)

/-- Counting along `List.ofFn` is counting indices. -/
theorem countP_ofFn_eq_card {β : Type*} {m : ℕ} (f : Fin m → β) (P : β → Bool) :
    (List.ofFn f).countP P = (univ.filter fun j => P (f j)).card := by
  rw [card_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Fin.sum_univ_succ]
    split_ifs <;> simp_all; omega

/-- A port `p` lies in lesson `j ↔ (k, i)` exactly when `σ k⁻¹ p` lies in block `i`. -/
theorem mem_lesson_layerWiring (σ : Layers d q) (j : Fin (d * q)) (p : Fin (3 * q)) :
    p ∈ lesson (layerWiring σ) j ↔
      ((slotPos q).symm ((σ (finProdFinEquiv.symm j).1).symm p)).1 =
        (finProdFinEquiv.symm j).2 := by
  set k := (finProdFinEquiv.symm j).1
  set i := (finProdFinEquiv.symm j).2
  simp only [lesson, mem_image, mem_univ, true_and, layerWiring_apply]
  constructor
  · rintro ⟨a, ha⟩
    rw [← ha]; simp [k, i]
  · intro h
    refine ⟨((slotPos q).symm ((σ k).symm p)).2, ?_⟩
    rw [← Equiv.eq_symm_apply]
    change (slotPos q) (i, ((slotPos q).symm ((σ k).symm p)).2) = (σ k).symm p
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

/-- **Every port has degree `d`**: it lies in exactly one lesson of each layer. -/
theorem deg_regCurr (σ : Layers d q) (p : Fin (3 * q)) : deg (regCurr σ) p = d := by
  rw [deg, regCurr, curr, countP_ofFn_eq_card, card_filter]
  simp only [decide_eq_true_eq, mem_lesson_layerWiring]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun x : Fin d × Fin q => if ((slotPos q).symm ((σ x.1).symm p)).1 = x.2 then 1 else 0)
    (fun _ => rfl), Fintype.sum_prod_type]
  simp

/-- There are `(n!)^d` layer tuples. -/
theorem card_layers : Fintype.card (Layers d q) = (3 * q).factorial ^ d := by
  simp [Layers, Fintype.card_perm]

/-- The positions read in layer `k` by the lessons of `T`. -/
def layerPos (T : Finset (Fin (d * q))) (k : Fin d) : Finset (Fin (3 * q)) :=
  ((univ.filter fun i : Fin q => finProdFinEquiv (k, i) ∈ T) ×ˢ (univ : Finset (Fin 3))).map
    (slotPos q).toEmbedding

/-- The lessons of `T` read `3|T|` positions in all. -/
theorem sum_card_layerPos (T : Finset (Fin (d * q))) :
    ∑ k, (layerPos T k).card = 3 * T.card := by
  simp only [layerPos, card_map, card_product, card_univ, Fintype.card_fin]
  rw [← sum_mul, mul_comm]
  congr 1
  simp only [card_filter]
  rw [← Fintype.sum_prod_type' (f := fun k i => if finProdFinEquiv (k, i) ∈ T then 1 else 0),
    Fintype.sum_equiv finProdFinEquiv _ (fun j => if j ∈ T then 1 else 0) (fun _ => rfl),
    ← card_filter, filter_mem_eq_inter, univ_inter]

/-- The tuples putting the lessons of `T` inside `R` form a product over the layers. -/
theorem filter_layerWiring_mem_boxed3 (T : Finset (Fin (d * q))) (R : Finset (Fin (3 * q))) :
    (univ.filter fun σ : Layers d q => layerWiring σ ∈ boxed3 T R) =
      Fintype.piFinset fun k => univ.filter fun τ : Equiv.Perm (Fin (3 * q)) =>
        ∀ x ∈ layerPos T k, τ x ∈ R := by
  ext σ
  simp only [mem_filter, mem_univ, true_and, boxed3, Fintype.mem_piFinset, layerPos, mem_map,
    mem_product, Equiv.coe_toEmbedding]
  constructor
  · rintro h k x ⟨⟨i, a⟩, ⟨hi, -⟩, rfl⟩
    have hj := h (finProdFinEquiv (k, i))
    simp only [hi, ↓reduceIte] at hj
    have := (mem_filter.1 hj).2 a
    simpa [layerWiring_apply] using this
  · intro h j
    split_ifs with hj
    · refine mem_filter.2 ⟨mem_univ _, fun a => ?_⟩
      rw [layerWiring_apply]
      exact h _ _ ⟨((finProdFinEquiv.symm j).2, a), ⟨by
        change finProdFinEquiv (finProdFinEquiv.symm j) ∈ T
        rw [Equiv.apply_symm_apply]; exact hj, trivial⟩, rfl⟩
    · exact mem_univ _

/-- **Box bound for layers.** At most a `(|R|/n)^{3|T|}` fraction of the layer tuples put all
lessons of `T` inside `R`. -/
theorem card_layerWiring_boxed3_le (T : Finset (Fin (d * q))) (R : Finset (Fin (3 * q))) :
    ((univ.filter fun σ : Layers d q => layerWiring σ ∈ boxed3 T R).card : ℝ) ≤
      ((R.card : ℝ) / ((3 * q : ℕ) : ℝ)) ^ (3 * T.card) * Fintype.card (Layers d q) := by
  rw [filter_layerWiring_mem_boxed3, Fintype.card_piFinset, card_layers, Nat.cast_prod,
    ← sum_card_layerPos T, ← prod_pow_eq_pow_sum, Nat.cast_pow,
    show ((3 * q).factorial : ℝ) ^ d = ∏ _k : Fin d, ((3 * q).factorial : ℝ) by simp,
    ← prod_mul_distrib]
  gcongr with k
  have := card_perm_box_le (layerPos T k) R
  rw [Fintype.card_fin] at this
  convert this using 4

/-- The 3-uniform curriculum of an expanding wiring (`s ≥ 2`) satisfies `Expands74`. -/
theorem expands74_curr {n m : ℕ} {S : Wiring3 n m} {s : ℕ} (h : Expands3 S s) (hs : 2 ≤ s) :
    Expands74 (curr S) s := by
  intro X hX h1 h2
  have hinj : Function.Injective (lesson S) := List.nodup_ofFn.1 (curr_nodup h hs)
  set T := univ.filter fun j => lesson S j ∈ X with hTdef
  have hTX : T.image (lesson S) = X := by
    ext L
    simp only [mem_image, hTdef, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hL
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_toFinset.1 (hX hL))
      exact ⟨j, hL, rfl⟩
  have hcard : T.card = X.card := by rw [← hTX, card_image_of_injective _ hinj]
  have hN : nbhd3 S T = X.biUnion id := by
    rw [← hTX, image_biUnion]; rfl
  have := h T (by omega) (by omega)
  rwa [hN, hcard] at this

/-- **The hypotheses of Lemma 5** for the curriculum of `d` layers, at radius `s`: no repeated
lesson, 3-port lessons, `Expands74` up to `s`, and every port of degree `d`. -/
def RegHyps (σ : Layers d q) (s : ℕ) : Prop :=
  (regCurr σ).Nodup ∧ (∀ L ∈ regCurr σ, L.card = 3) ∧ Expands74 (regCurr σ) s ∧
    ∀ p, deg (regCurr σ) p = d

/-- An expanding wiring (`s ≥ 2`) gives the hypotheses of Lemma 5. -/
theorem regHyps_of_expands {σ : Layers d q} {s : ℕ} (h : Expands3 (layerWiring σ) s)
    (hs : 2 ≤ s) : RegHyps σ s :=
  ⟨curr_nodup h hs, curr_card _, expands74_curr h hs, deg_regCurr σ⟩

/-- Every decision tree separating the arrow-of-time pair of the curriculum has depth `> k`. -/
def DepthAbove (σ : Layers d q) (k : ℕ) : Prop :=
  ∀ T : DTree (Fin (3 * q)), Separates T (regCurr σ) → k < T.depth

/-- **Lemma 5 for `d` layers.** Under `RegHyps σ s` with `d ≥ 4`, separating depth exceeds
`⌊s / d⌋`. -/
theorem depthAbove_of_regHyps {σ : Layers d q} {s : ℕ} (hd : 4 ≤ d) (h : RegHyps σ s) :
    DepthAbove σ (s / d) := fun _ hT =>
  depth_gt_of_expanding h.1 (fun L hL => (h.2.1 L hL).le) h.2.2.1
    (fun p => (h.2.2.2 p).symm ▸ hd) (fun p => (h.2.2.2 p).le) hT

open Classical in
/-- **First moment for `d` layers.** With `d ≥ 3`, `K = Kc3 (d/3) = 2e³d/3`, `q ≥ 1` and
`32K⁴s ≤ 3q`, at most a `64K⁴/(3q)` fraction of the layer tuples have a wiring failing
`Expands3`. (The `dq` lessons on `n = 3q` ports give `m = (d/3) n`.) -/
theorem card_not_expands3_layerWiring_le (hd : 3 ≤ d) (hq : 1 ≤ q) {s : ℕ}
    (hs : 32 * Kc3 ((d : ℝ) / 3) ^ 4 * s ≤ ((3 * q : ℕ) : ℝ)) :
    ((univ.filter fun σ : Layers d q => ¬ Expands3 (layerWiring σ) s).card : ℝ) ≤
      64 * Kc3 ((d : ℝ) / 3) ^ 4 / ((3 * q : ℕ) : ℝ) * Fintype.card (Layers d q) := by
  refine card_not_expands3_le_of_box layerWiring card_layerWiring_boxed3_le ?_ ?_ (by omega) hs
  · rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (show 3 ≤ d from hd)
  · exact le_of_eq (by push_cast; ring)

open Classical in
/-- **Headline (counting form).** Let `d ≥ 4`, `K = 2e³d/3` (`Kc3 (d/3)`), `M = ⌈32K⁴⌉`
(`Mc3 (d/3)`), `n = 3q ≥ 2M` and `s = ⌊n/M⌋`. All but a `64K⁴/n` fraction of the `(n!)^d`
layer tuples give a curriculum with the hypotheses of Lemma 5 at radius `s` (no repeated lesson,
3-port lessons, `Expands74 c s`, every degree equal to `d`). -/
theorem card_not_regHyps_le (hd : 4 ≤ d) (hn : 2 * Mc3 ((d : ℝ) / 3) ≤ 3 * q) :
    ((univ.filter fun σ : Layers d q => ¬ RegHyps σ (3 * q / Mc3 ((d : ℝ) / 3))).card : ℝ) ≤
      64 * Kc3 ((d : ℝ) / 3) ^ 4 / ((3 * q : ℕ) : ℝ) * Fintype.card (Layers d q) := by
  set Δ : ℝ := (d : ℝ) / 3 with hΔdef
  set M := Mc3 Δ with hMdef
  have hΔ : 1 ≤ Δ := by
    rw [hΔdef, le_div_iff₀ (by norm_num)]; exact_mod_cast (show 3 ≤ d by omega)
  have hK1 := one_le_Kc3 hΔ
  have hM : 32 * Kc3 Δ ^ 4 ≤ (M : ℝ) := Nat.le_ceil _
  have hMpos : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  set s := 3 * q / M with hsdef
  have hs2 : 2 ≤ s := by
    rw [hsdef, Nat.le_div_iff_mul_le (by omega)]; omega
  have hs : 32 * Kc3 Δ ^ 4 * s ≤ ((3 * q : ℕ) : ℝ) := by
    have : M * s ≤ 3 * q := Nat.mul_div_le (3 * q) M
    calc 32 * Kc3 Δ ^ 4 * (s : ℝ) ≤ M * s := by gcongr
      _ ≤ ((3 * q : ℕ) : ℝ) := by exact_mod_cast this
  refine le_trans (Nat.cast_le.2 (card_le_card ?_))
    (card_not_expands3_layerWiring_le (by omega) (by omega) hs)
  intro σ hσ
  simp only [mem_filter, mem_univ, true_and] at hσ ⊢
  exact fun h => hσ (regHyps_of_expands h hs2)

open Classical in
/-- **Headline: linear separating depth for random regular curricula.** Let `d ≥ 4`,
`K = 2e³d/3`, `M = ⌈32K⁴⌉`, `n = 3q ≥ 2M` and `s = ⌊n/M⌋`. For all but a `64K⁴/n` fraction of
the `(n!)^d` layer tuples, every decision tree separating the arrow-of-time pair of the
`d`-regular curriculum has depth greater than `⌊s/d⌋`. -/
theorem depth_linear_random_regular (hd : 4 ≤ d) (hn : 2 * Mc3 ((d : ℝ) / 3) ≤ 3 * q) :
    ((univ.filter fun σ : Layers d q =>
        ¬ DepthAbove σ (3 * q / Mc3 ((d : ℝ) / 3) / d)).card : ℝ) ≤
      64 * Kc3 ((d : ℝ) / 3) ^ 4 / ((3 * q : ℕ) : ℝ) * Fintype.card (Layers d q) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (card_not_regHyps_le hd hn)
  intro σ hσ
  simp only [mem_filter, mem_univ, true_and] at hσ ⊢
  exact fun h => hσ (depthAbove_of_regHyps hd h)

/-- The exceptional fraction `64K⁴/(3q)` tends to `0` as `q → ∞`. -/
theorem exceptional_fraction_regular_tendsto (d : ℕ) :
    Filter.Tendsto (fun q : ℕ => 64 * Kc3 ((d : ℝ) / 3) ^ 4 / ((3 * q : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
  (exceptional_fraction3_tendsto _).comp
    (Filter.tendsto_atTop_mono (fun q => by simp only [id]; omega) Filter.tendsto_id)

end Regular
end M2

import SwitchRadius
import HardHalfExpansion

/-! # Random 3-port curricula: every switch is large, unconditionally

`SwitchRadius.lean` proves that in a curriculum of distinct `k`-port lessons that expands up to
`s` (`LessonExpanding k c s`), every switch has more than `s` lessons, two lived secrets of one
state are equal or far apart, and every denial is far. This file removes the expansion
hypothesis for random 3-port curricula, by a first-moment count in the style of
`HardHalfExpansion.lean` (which does the same count for 5-port wirings).

Model. A 3-port *wiring* is a list of `m` injective 3-tuples of ports
(`Wiring3 n m = Fin m → (Fin 3 ↪ Fin n)`), all equally likely. Its curriculum `curr S` is the
list of the `m` lessons `{S j 0, S j 1, S j 2}`. Lessons may repeat; expansion rules repeats out.

Main results
1. `card_not_expands3_le` : with `m ≤ Δn`, `Δ ≥ 1`, `K = 2e³Δ`, `n ≥ 1` and `32K⁴s ≤ n`, at most
                            `(64K⁴/n) · #wirings` wirings fail `Expands3 S s` (every set `T` of
                            `1 ≤ |T| ≤ s` lessons has `7|T| < 4|N(T)|`).
   `card_not_expands3_le_of_box` : the same count for any random wiring `W ω` whose boxes have
                            probability at most `(|R|/n)^{3|T|}` (used by `RegularRandom.lean`).
2. `curr_nodup`, `lessonExpanding_curr` : an expanding wiring (`s ≥ 2`) has distinct lessons and
                            its curriculum satisfies `LessonExpanding 3 (curr S) s`.
3. `pastRigid_of_expands` : the conclusions of `switch_radius`, `secret_perm_or_far` and
                            `denial_far` hold for `curr S`.
4. `card_not_pastRigid_le` : with `M = ⌈32K⁴⌉`, `s = ⌊n/M⌋` and `n ≥ 2M`, all but a `64K⁴/n`
                            fraction of wirings have a rigid past (`PastRigid S s`);
   `exceptional_fraction3_tendsto` : that fraction tends to `0`.
-/

namespace M2

open Finset

section Random3

variable {n m : ℕ}

/-- A 3-port wiring: `m` injective 3-tuples of ports. -/
abbrev Wiring3 (n m : ℕ) := Fin m → (Fin 3 ↪ Fin n)

/-- Lesson `j` of a wiring: its three ports. -/
def lesson (S : Wiring3 n m) (j : Fin m) : Finset (Fin n) := univ.image (S j)

/-- The neighbourhood of a set of lessons. -/
def nbhd3 (S : Wiring3 n m) (T : Finset (Fin m)) : Finset (Fin n) := T.biUnion (lesson S)

/-- Expansion: every set of `1..s` lessons covers more than `7/4` ports per lesson. This is
`(4k − 5)|T| < 4|N(T)|` at `k = 3`. -/
def Expands3 (S : Wiring3 n m) (s : ℕ) : Prop :=
  ∀ T : Finset (Fin m), 1 ≤ T.card → T.card ≤ s → 7 * T.card < 4 * (nbhd3 S T).card

theorem card_lesson (S : Wiring3 n m) (j : Fin m) : (lesson S j).card = 3 := by
  rw [lesson, card_image_of_injective _ (S j).injective]; simp

/-! ### Counting wirings inside a box -/

theorem card_emb3_into (R : Finset (Fin n)) :
    (univ.filter fun e : Fin 3 ↪ Fin n => ∀ k, e k ∈ R).card = R.card.descFactorial 3 := by
  rw [← Fintype.card_subtype]
  · let e : {e : Fin 3 ↪ Fin n // ∀ k, e k ∈ R} ≃ (Fin 3 ↪ R) :=
      { toFun := fun e => ⟨fun k => ⟨e.1 k, e.2 k⟩,
          fun a b h => e.1.injective (congrArg Subtype.val h)⟩
        invFun := fun f => ⟨f.trans (Function.Embedding.subtype _), fun k => (f k).2⟩
        left_inv := fun e => by ext; rfl
        right_inv := fun f => by ext; rfl }
    rw [Fintype.card_congr e, Fintype.card_embedding_eq]; simp

theorem card_wiring3 : Fintype.card (Wiring3 n m) = (n.descFactorial 3) ^ m := by
  simp [Wiring3, Fintype.card_embedding_eq]

/-- Wirings whose lessons in `T` read only ports in `R`. -/
noncomputable def boxed3 (T : Finset (Fin m)) (R : Finset (Fin n)) : Finset (Wiring3 n m) :=
  Fintype.piFinset fun j => if j ∈ T then univ.filter (fun e : Fin 3 ↪ Fin n => ∀ k, e k ∈ R)
    else univ

theorem card_boxed3 (T : Finset (Fin m)) (R : Finset (Fin n)) :
    (boxed3 T R).card = (R.card.descFactorial 3) ^ T.card * (n.descFactorial 3) ^ (m - T.card) := by
  classical
  rw [boxed3, Fintype.card_piFinset]
  have : ∀ j, (if j ∈ T then univ.filter (fun e : Fin 3 ↪ Fin n => ∀ k, e k ∈ R) else univ).card
      = if j ∈ T then R.card.descFactorial 3 else n.descFactorial 3 := by
    intro j; split_ifs
    · exact card_emb3_into R
    · simp [Fintype.card_embedding_eq]
  simp only [this]
  rw [prod_ite, prod_const, prod_const]
  congr 2
  · congr 1; ext j; simp
  · rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]
    congr 1
    · simp
    · congr 1; ext j; simp

/-- One box has probability at most `(|R|/n)^{3|T|}`. -/
theorem card_boxed3_le (T : Finset (Fin m)) (R : Finset (Fin n)) (hn : 1 ≤ n) :
    ((boxed3 T R).card : ℝ) ≤ ((R.card : ℝ) / n) ^ (3 * T.card) * Fintype.card (Wiring3 n m) := by
  rw [card_boxed3, card_wiring3]
  have hT : T.card ≤ m := (card_le_univ T).trans (by simp)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hRn : R.card ≤ n := (card_le_univ R).trans (by simp)
  have hd := HardHalf.descFactorial_mul_pow_le hRn 3
  have hd' : ((R.card.descFactorial 3 : ℕ) : ℝ) ≤
      ((R.card : ℝ) / n) ^ 3 * (n.descFactorial 3 : ℕ) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hd
  have hsplit : (n.descFactorial 3) ^ m = (n.descFactorial 3) ^ T.card *
      (n.descFactorial 3) ^ (m - T.card) := by rw [← pow_add]; congr 1; omega
  rw [hsplit]
  push_cast
  rw [pow_mul, ← mul_assoc, ← mul_pow]
  gcongr

/-! ### The first-moment estimate -/

/-- The constant `K = 2e³Δ`. -/
noncomputable def Kc3 (Δ : ℝ) : ℝ := 2 * Real.exp 3 * Δ

theorem one_le_Kc3 {Δ : ℝ} (hΔ : 1 ≤ Δ) : 1 ≤ Kc3 Δ := by
  have : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  unfold Kc3; nlinarith

/-- One term of the union bound: a bad set of `t` lessons sits inside `⌊7t/4⌋` ports. -/
theorem term3_le {Δ : ℝ} (hΔ : 1 ≤ Δ) {n m t : ℕ} (hm : (m : ℝ) ≤ Δ * n) (ht : 1 ≤ t)
    (hz : 32 * Kc3 Δ ^ 4 * t ≤ n) (hρn : 7 * t / 4 ≤ n) :
    (m.choose t : ℝ) * (n.choose (7 * t / 4)) * (((7 * t / 4 : ℕ) : ℝ) / n) ^ (3 * t) ≤
      32 * Kc3 Δ ^ 4 / n * (t / 2 ^ t) := by
  set ρ := 7 * t / 4 with hρdef
  set K := Kc3 Δ with hK
  have hK1 : 1 ≤ K := one_le_Kc3 hΔ
  have hρ1 : 1 ≤ ρ := by omega
  have hρ2 : ρ ≤ 2 * t := by omega
  set q := 2 * t - ρ with hqdef
  have hq : t ≤ 4 * q := by omega
  have h3 : 3 * t = ρ + t + q := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  have hρp : (0 : ℝ) < ρ := by exact_mod_cast hρ1
  set a : ℝ := (ρ : ℝ) / n with ha
  have ha0 : 0 < a := by positivity
  have hρ2' : (ρ : ℝ) ≤ 2 * t := by exact_mod_cast hρ2
  have ha2 : a ≤ 2 * t / n := by rw [ha]; gcongr
  have c1 := HardHalf.choose_le_exp m t ht
  have c2 := HardHalf.choose_le_exp n ρ hρ1
  have step1 : (m.choose t : ℝ) * (n.choose ρ) * a ^ (3 * t) ≤
      (((m : ℝ) / t) ^ t * Real.exp t) * (((n : ℝ) / ρ) ^ ρ * Real.exp ρ) * a ^ (3 * t) := by
    gcongr
  have hinv : ((n : ℝ) / ρ) ^ ρ * a ^ ρ = 1 := by
    rw [← mul_pow, ha, div_mul_div_comm, mul_comm (n : ℝ), div_self (by positivity), one_pow]
  have step2 : (((m : ℝ) / t) ^ t * Real.exp t) * (((n : ℝ) / ρ) ^ ρ * Real.exp ρ) * a ^ (3 * t)
      = ((m : ℝ) / t * a) ^ t * a ^ q * (Real.exp t * Real.exp ρ) := by
    rw [h3, pow_add, pow_add]
    calc _ = (((n : ℝ) / ρ) ^ ρ * a ^ ρ) * (((m : ℝ) / t) ^ t * a ^ t) * a ^ q *
          (Real.exp t * Real.exp ρ) := by ring
      _ = _ := by rw [hinv, ← mul_pow]; ring
  have hma : (m : ℝ) / t * a ≤ 2 * Δ := by
    rw [ha, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : (m : ℝ) * ρ ≤ (Δ * n) * (2 * t) := mul_le_mul hm hρ2' (by positivity) (by nlinarith)
    nlinarith
  have hexp : Real.exp t * Real.exp ρ ≤ Real.exp 3 ^ t := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    linarith
  have step3 : ((m : ℝ) / t * a) ^ t * a ^ q * (Real.exp t * Real.exp ρ) ≤ K ^ t * a ^ q := by
    calc _ ≤ (2 * Δ) ^ t * a ^ q * Real.exp 3 ^ t := by
          gcongr
      _ = K ^ t * a ^ q := by rw [hK, Kc3]; ring
  set z : ℝ := K ^ 4 * (2 * t / n) with hz'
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
    _ = 32 * K ^ 4 / n * (t / 2 ^ t) := by rw [hz']; field_simp; ring

open Classical in
/-- **First moment from a box bound.** Let `W` map a finite probability space `Ω` (uniform
measure) to wirings, and suppose every box has probability at most `(|R|/n)^{3|T|}`: the points
`ω` whose wiring `W ω` lies in `boxed3 T R` are at most a `(|R|/n)^{3|T|}` fraction of `Ω`. Then,
with `m ≤ Δn`, `Δ ≥ 1`, `K = 2e³Δ`, `n ≥ 1` and `32K⁴s ≤ n`, at most a `64K⁴/n` fraction of `Ω`
has a wiring failing `Expands3 (W ω) s`. (`card_not_expands3_le` is the case `W = id`.) -/
theorem card_not_expands3_le_of_box {Ω : Type*} [Fintype Ω] (W : Ω → Wiring3 n m)
    (hbox : ∀ (T : Finset (Fin m)) (R : Finset (Fin n)),
      ((univ.filter fun ω => W ω ∈ boxed3 T R).card : ℝ) ≤
        ((R.card : ℝ) / n) ^ (3 * T.card) * Fintype.card Ω)
    {Δ : ℝ} (hΔ : 1 ≤ Δ) {s : ℕ} (hm : (m : ℝ) ≤ Δ * n) (hn : 1 ≤ n)
    (hs : 32 * Kc3 Δ ^ 4 * s ≤ n) :
    ((univ.filter fun ω => ¬ Expands3 (W ω) s).card : ℝ) ≤
      64 * Kc3 Δ ^ 4 / n * Fintype.card Ω := by
  classical
  have hK1 := one_le_Kc3 hΔ
  have hs2 : 2 * s ≤ n := by
    have : (2 * s : ℝ) ≤ n := by
      have : (1 : ℝ) ≤ Kc3 Δ ^ 4 := one_le_pow₀ hK1
      have hs0 : (0 : ℝ) ≤ s := by positivity
      nlinarith
    exact_mod_cast this
  set total := (Fintype.card Ω : ℝ)
  have hsub : (univ.filter fun ω => ¬ Expands3 (W ω) s) ⊆
      (Icc 1 s).biUnion fun t => (powersetCard t (univ : Finset (Fin m))).biUnion fun T =>
        (powersetCard (7 * t / 4) (univ : Finset (Fin n))).biUnion fun R =>
          univ.filter fun ω => W ω ∈ boxed3 T R := by
    intro ω hS
    have hS := (mem_filter.1 hS).2
    set S := W ω with hSdef
    simp only [Expands3, not_forall, not_lt] at hS
    obtain ⟨T, h1, h2, h3⟩ := hS
    have hN : (nbhd3 S T).card ≤ 7 * T.card / 4 := by omega
    obtain ⟨R, hNR, hR⟩ := exists_superset_card_eq hN (by simp; omega)
    simp only [mem_biUnion, mem_Icc, mem_powersetCard]
    refine ⟨T.card, ⟨h1, h2⟩, T, ⟨subset_univ _, rfl⟩, R, ⟨subset_univ _, hR⟩,
      mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [← hSdef]
    simp only [boxed3, Fintype.mem_piFinset]
    intro j
    split_ifs with hj
    · exact mem_filter.2 ⟨mem_univ _, fun k => hNR (mem_biUnion.2
        ⟨j, hj, mem_image.2 ⟨k, mem_univ _, rfl⟩⟩)⟩
    · exact mem_univ _
  have hc := card_le_card hsub
  have hc' : ((univ.filter fun ω => ¬ Expands3 (W ω) s).card : ℝ) ≤
      ∑ t ∈ Icc 1 s, ∑ T ∈ powersetCard t (univ : Finset (Fin m)),
        ∑ R ∈ powersetCard (7 * t / 4) (univ : Finset (Fin n)),
          ((univ.filter fun ω => W ω ∈ boxed3 T R).card : ℝ) := by
    refine (Nat.cast_le.2 (hc.trans card_biUnion_le)).trans ?_
    push_cast
    refine sum_le_sum fun t _ => ?_
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine sum_le_sum fun T _ => ?_
    exact_mod_cast card_biUnion_le
  refine hc'.trans ?_
  calc _ ≤ ∑ t ∈ Icc 1 s, ∑ T ∈ powersetCard t (univ : Finset (Fin m)),
        ∑ R ∈ powersetCard (7 * t / 4) (univ : Finset (Fin n)),
          (((7 * t / 4 : ℕ) : ℝ) / n) ^ (3 * t) * total := by
        refine sum_le_sum fun t _ => sum_le_sum fun T hT => sum_le_sum fun R hR => ?_
        have := hbox T R
        rw [(mem_powersetCard.1 hT).2, (mem_powersetCard.1 hR).2] at this
        exact this
    _ = ∑ t ∈ Icc 1 s, ((m.choose t : ℝ) * (n.choose (7 * t / 4)) *
          (((7 * t / 4 : ℕ) : ℝ) / n) ^ (3 * t)) * total := by
        refine sum_congr rfl fun t _ => ?_
        simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ t ∈ Icc 1 s, (32 * Kc3 Δ ^ 4 / n * (t / 2 ^ t)) * total := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨ht1, hts⟩ := mem_Icc.1 ht
        refine mul_le_mul_of_nonneg_right (term3_le hΔ hm ht1 ?_ (by omega)) (by positivity)
        have : (t : ℝ) ≤ s := by exact_mod_cast hts
        have h0 : (0 : ℝ) ≤ 32 * Kc3 Δ ^ 4 := by positivity
        exact (mul_le_mul_of_nonneg_left this h0).trans hs
    _ = 32 * Kc3 Δ ^ 4 / n * (∑ t ∈ Icc 1 s, (t : ℝ) / 2 ^ t) * total := by
        rw [← sum_mul, ← mul_sum]
    _ ≤ 32 * Kc3 Δ ^ 4 / n * 2 * total := by
        gcongr; exact HardHalf.sum_Icc_div_two_pow_le s
    _ = 64 * Kc3 Δ ^ 4 / n * total := by ring

open Classical in
/-- **Random 3-port wirings expand (first moment, counting form).** Let `m ≤ Δn` with `Δ ≥ 1`,
`K = 2e³Δ`, `n ≥ 1` and `32K⁴s ≤ n`. Among all `(n)₃^m` wirings, at most a `64K⁴/n` fraction
fail `Expands3 S s`. -/
theorem card_not_expands3_le {Δ : ℝ} (hΔ : 1 ≤ Δ) {s : ℕ} (hm : (m : ℝ) ≤ Δ * n) (hn : 1 ≤ n)
    (hs : 32 * Kc3 Δ ^ 4 * s ≤ n) :
    ((univ.filter fun S : Wiring3 n m => ¬ Expands3 S s).card : ℝ) ≤
      64 * Kc3 Δ ^ 4 / n * Fintype.card (Wiring3 n m) :=
  card_not_expands3_le_of_box id (fun T R => by
    simpa only [id, filter_mem_eq_inter, univ_inter] using card_boxed3_le T R hn) hΔ hm hn hs

/-! ### Bridge to curricula -/

/-- The curriculum of a wiring: its `m` lessons, in order. -/
def curr (S : Wiring3 n m) : List (Finset (Fin n)) := List.ofFn (lesson S)

theorem curr_card (S : Wiring3 n m) : ∀ L ∈ curr S, L.card = 3 := by
  intro L hL
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hL
  exact card_lesson S j

/-- An expanding wiring (`s ≥ 2`) has distinct lessons: two equal lessons would be two lessons
covering three ports, and `14 < 12` fails. -/
theorem curr_nodup {S : Wiring3 n m} {s : ℕ} (h : Expands3 S s) (hs : 2 ≤ s) :
    (curr S).Nodup := by
  rw [curr, List.nodup_ofFn]
  intro i j hij
  by_contra hne
  have hT : ({i, j} : Finset (Fin m)).card = 2 := card_pair hne
  have hN : nbhd3 S {i, j} = lesson S i := by
    simp [nbhd3, biUnion_insert, hij]
  have := h {i, j} (by omega) (by omega)
  rw [hN, card_lesson, hT] at this
  omega

theorem bigU_map {ι : Type*} [DecidableEq ι] {α : Type*} [DecidableEq α] (f : ι → Finset α)
    (l : List ι) : bigU (l.map f) = l.toFinset.biUnion f := by
  ext x
  simp [mem_bigU]

/-- An expanding wiring gives an expanding curriculum, in the sense of `SwitchRadius.lean`. -/
theorem lessonExpanding_curr {S : Wiring3 n m} {s : ℕ} (h : Expands3 S s) :
    LessonExpanding 3 (curr S) s := by
  intro X hX h1 h2
  obtain ⟨X', hperm, hsub⟩ := hX
  rw [curr, List.ofFn_eq_map, List.sublist_map_iff] at hsub
  obtain ⟨l, hl, rfl⟩ := hsub
  have hnd : l.Nodup := (List.nodup_finRange m).sublist hl
  have hlen : X.length = l.toFinset.card := by
    rw [← hperm.length_eq, List.length_map, List.toFinset_card_of_nodup hnd]
  have hU : bigU X = nbhd3 S l.toFinset := by rw [← bigU_perm hperm, bigU_map]; rfl
  have := h l.toFinset (by omega) (by omega)
  rw [hU, hlen]
  omega

/-! ### A rigid past -/

/-- The conclusions of `SwitchRadius.lean` for the curriculum of `S`, at radius `s`: every
switch has more than `s` lessons; two lived secrets of one state are the same family or each has
more than `s / 2` lessons outside the other; a denial of a lesson of a lived secret (counter model
of `Deniability.lean`, threshold 1, cap 1, one dose on `w`) is an exact cover of `w` without that
lesson missing more than `s / 2` lessons of the lived secret. -/
def PastRigid (S : Wiring3 n m) (s : ℕ) : Prop :=
  (∀ M₁ M₂ : List (Finset (Fin n)), Switch (curr S) M₁ M₂ → s < M₁.length + M₂.length) ∧
  (∀ (w : Finset (Fin n)) (P₁ P₂ : List (Finset (Fin n))),
    ValidSecret (curr S) w P₁ → ValidSecret (curr S) w P₂ →
      P₁.Perm P₂ ∨ (s < 2 * (P₁.filter (fun L => L ∉ P₂)).length ∧
        s < 2 * (P₂.filter (fun L => L ∉ P₁)).length)) ∧
  (∀ (w T : Finset (Fin n)) (P : List (Finset (Fin n))), ValidSecret (curr S) w P → T ∈ P →
    D1.Deniable 1 1 ((curr S : List (Finset (Fin n))) : Multiset (Finset (Fin n))) (D1.ind w) T →
      ∃ Q, ExactCover (curr S) w Q ∧ T ∉ Q ∧ s < 2 * (P.filter (fun L => L ∉ Q)).length)

/-- An expanding wiring (`s ≥ 2`) has a rigid past at radius `s`. -/
theorem pastRigid_of_expands {S : Wiring3 n m} {s : ℕ} (h : Expands3 S s) (hs : 2 ≤ s) :
    PastRigid S s :=
  ⟨fun _ _ hsw => switch_radius le_rfl (curr_card S) (lessonExpanding_curr h) hsw,
   fun _ _ _ h₁ h₂ => secret_perm_or_far le_rfl (curr_nodup h hs) (curr_card S)
     (lessonExpanding_curr h) h₁ h₂,
   fun _ _ _ hP hT hden => denial_far le_rfl (curr_nodup h hs) (curr_card S)
     (lessonExpanding_curr h) hP hT hden⟩

/-- The integer `M = ⌈32K⁴⌉`. -/
noncomputable def Mc3 (Δ : ℝ) : ℕ := ⌈32 * Kc3 Δ ^ 4⌉₊

open Classical in
/-- **Headline (counting form).** Let `m ≤ Δn` with `Δ ≥ 1`, `K = 2e³Δ`, `M = ⌈32K⁴⌉` and
`n ≥ 2M`. Then all but a `64K⁴/n` fraction of the `(n)₃^m` wirings have a rigid past at radius
`s = ⌊n/M⌋`: every switch of their curriculum has more than `s` lessons, two lived secrets of one
state are equal or each has more than `s/2` lessons outside the other, and every denial of a lived
lesson misses more than `s/2` lessons of the lived secret. -/
theorem card_not_pastRigid_le {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n)
    (hn : 2 * Mc3 Δ ≤ n) :
    ((univ.filter fun S : Wiring3 n m => ¬ PastRigid S (n / Mc3 Δ)).card : ℝ) ≤
      64 * Kc3 Δ ^ 4 / n * Fintype.card (Wiring3 n m) := by
  set M := Mc3 Δ with hMdef
  have hK1 := one_le_Kc3 hΔ
  have hM : 32 * Kc3 Δ ^ 4 ≤ (M : ℝ) := Nat.le_ceil _
  have hMpos : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by nlinarith [one_le_pow₀ (n := 4) hK1]
    exact_mod_cast this
  set s := n / M with hsdef
  have hs2 : 2 ≤ s := by
    rw [hsdef, Nat.le_div_iff_mul_le (by omega)]; omega
  have hs : 32 * Kc3 Δ ^ 4 * s ≤ n := by
    have : M * s ≤ n := Nat.mul_div_le n M
    calc 32 * Kc3 Δ ^ 4 * (s : ℝ) ≤ M * s := by gcongr
      _ ≤ n := by exact_mod_cast this
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (card_not_expands3_le hΔ hm (by omega) hs)
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  exact fun h => hS (pastRigid_of_expands h hs2)

/-- The exceptional fraction `64K⁴/n` tends to `0`. -/
theorem exceptional_fraction3_tendsto (Δ : ℝ) :
    Filter.Tendsto (fun n : ℕ => 64 * Kc3 Δ ^ 4 / (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_div_atTop_nhds_zero_nat _

end Random3

end M2

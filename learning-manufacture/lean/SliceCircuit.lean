import FischPoly
import SliceBand

/-! # The top-down chain, circuit side: Berkowitz on the slice and the band recurrence

Circuits are the straight-line programs of `MonoSwitch.lean` and `NegPoly.lean`: `MonoSeq`
(monotone), `NSeq` (NOT gates anywhere), `HasMonoCircuit f s`, `HasNegCircuit f s t`. Every gate,
inputs and constants included, is counted. `weight x` is the Hamming weight (`FischPoly.lean`),
`thr` the threshold of `MonoNet.lean`, built by `thr_seq`.

Main results
1. `not_eq_thrOut` : on the slice `weight x = w`, `¬x_q = T_w(x ∖ q)`.
2. `berkowitz_slice` (**Lemma B**) : a circuit of size `s`, with any number of NOT gates anywhere,
   agrees on the slice `w` with a monotone circuit of size `≤ 2s + N(3 + 2N(w + 1))`. Dual rail:
   every gate gets a positive and a negative copy, and the negated input `¬x_q` is `T_w(x ∖ q)`
   (`dual_rail`).
3. `bandFn` : the band function `f_e = band pos w e` of `SliceBand.lean` on inputs
   `Fin N → Bool`. `bandFn_slice` : on the slice every `f_b` is the family of positives.
   `sep_to_band_zero` : a monotone circuit agreeing with the positives on the slice gives one for
   `f₀` on all inputs, `f₀ = T_{w+1} ∨ (T_w ∧ g)`.
4. `band_succ_circuit` (**the band recurrence in circuit form**) : for `w + e + 1 ≤ N`, a
   monotone circuit of size `s` for `f_e` gives one of size `N s + 2 + 2N(N + 1)` for `f_{e+1}`,
   the threshold
   `N − (w + e)` of the `N` restrictions `x_q := 0` (`bandFn_succ`, from `SliceBand.band_succ`).
   `band_circuit` : size `N^b (s + b(2 + 2N(N + 1)))` for `f_b`, from size `s` for `f₀`
   (`w + b ≤ N`).
5. `band_zero_circuit` : conversely, `f₀ = f_b ∨ T_{w+1}` costs `N + 3 + 2N(w + 2)` more gates.
6. `slice_to_band` : the chain. For `w + b ≤ N`, a circuit of size `s` (NOT gates anywhere)
   deciding the positives on the slice gives a monotone circuit for `f_b` of size
   `N^b (2s + N(3 + 2N(w + 1)) + N + 4 + 2N(w + 2) + b(2 + 2N(N + 1)))`.

Reading (`last-gate/TOPDOWN.md`). For fixed `b`, the general circuit size of the slice separator,
the monotone size of `f₀` and the monotone size of `f_b` are polynomially related; a monotone
lower bound for `f_b` that beats the factor `N^b` is a general lower bound for the separator.
-/

set_option linter.unusedSectionVars false

namespace SliceCircuit

open Finset MonoCircuit

/-! ## Thresholds on the cube -/

section General

variable {X : Type} [DecidableEq X] [Fintype X]

/-- The threshold `T_v` on all coordinates. -/
noncomputable def thrAll (v : ℕ) : (X → Bool) → Bool :=
  thr ((univ : Finset X).toList.map fun i => (1, fun x : X → Bool => x i)) v

/-- The threshold `T_v` on the coordinates other than `q`. -/
noncomputable def thrOut (v : ℕ) (q : X) : (X → Bool) → Bool :=
  thr ((univ.erase q).toList.map fun i => (1, fun x : X → Bool => x i)) v

theorem thr_ones_apply (s : Finset X) (v : ℕ) (x : X → Bool) :
    thr (s.toList.map fun i => (1, fun x : X → Bool => x i)) v x =
      decide (v ≤ (s.filter fun i => x i = true).card) := by
  simp only [thr, wsum_toList, card_filter]

theorem thrAll_apply (v : ℕ) (x : X → Bool) : thrAll v x = decide (v ≤ weight x) :=
  thr_ones_apply _ _ _

/-- **Berkowitz on the slice.** If `x` has weight `w`, then `¬x_q = T_w(x ∖ q)`. -/
theorem not_eq_thrOut {w : ℕ} {x : X → Bool} (hx : weight x = w) (q : X) :
    (!x q) = thrOut w q x := by
  rw [thrOut, thr_ones_apply, filter_erase]
  unfold weight at hx
  cases hq : x q
  · have hn : q ∉ univ.filter fun i => x i = true := by simp [hq]
    rw [erase_eq_of_notMem hn, hx]
    simp
  · have hm : q ∈ univ.filter fun i => x i = true := by simp [hq]
    have hw : 0 < w := hx ▸ card_pos.2 ⟨q, hm⟩
    rw [card_erase_of_mem hm, hx]
    simp only [Bool.not_true, Bool.false_eq, decide_eq_false_iff_not, not_le]
    omega

/-- A monotone program listing every variable. -/
theorem vars_prog : ∃ B : List ((X → Bool) → Bool), MonoSeq B ∧
    B.length = Fintype.card X ∧ ∀ i, (fun x : X → Bool => x i) ∈ B := by
  obtain ⟨B, hB, hlen, hmem⟩ := vars_seq (univ : Finset X).toList
  exact ⟨B, hB, by rw [hlen, length_toList, card_univ],
    fun i => hmem i (mem_toList.2 (mem_univ i))⟩

/-- A monotone program containing `T_w(x ∖ q)` for every `q`. -/
theorem out_prog (w : ℕ) : ∃ B : List ((X → Bool) → Bool), MonoSeq B ∧
    B.length ≤ Fintype.card X * (3 + 2 * Fintype.card X * (w + 1)) ∧
    ∀ q, thrOut w q ∈ B := by
  obtain ⟨V, hV, hVlen, hVmem⟩ := vars_prog (X := X)
  have key : ∀ qs : List X, ∃ B, MonoSeq B ∧ (∀ f ∈ V, f ∈ B) ∧
      B.length ≤ V.length + qs.length * (2 + 2 * Fintype.card X * (w + 1)) ∧
      ∀ q ∈ qs, thrOut w q ∈ B := by
    intro qs
    induction qs with
    | nil => exact ⟨V, hV, fun f hf => hf, by simp, fun q hq => by cases hq⟩
    | cons q qs ih =>
      obtain ⟨B, hB, hsub, hlen, hmem⟩ := ih
      obtain ⟨B', hext, hlen', hthr⟩ := thr_seq w
        ((univ.erase q).toList.map fun i => (1, fun x : X → Bool => x i)) B hB
        (fun p hp => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
          exact hsub _ (hVmem i))
      refine ⟨B', hext.1, fun f hf => hext.2 f (hsub f hf), ?_, fun q' hq' => ?_⟩
      · have hl : ((univ.erase q).toList.map fun i => (1, fun x : X → Bool => x i)).length ≤
            Fintype.card X := by
          rw [List.length_map, length_toList]
          exact card_erase_le.trans card_univ.le
        have h2 : 2 * ((univ.erase q).toList.map fun i => (1, fun x : X → Bool => x i)).length *
            (w + 1) ≤ 2 * Fintype.card X * (w + 1) := by gcongr
        simp only [List.length_cons, add_mul, one_mul]
        omega
      · rcases List.mem_cons.1 hq' with rfl | hq'
        · exact hthr w le_rfl
        · exact hext.2 _ (hmem q' hq')
  obtain ⟨B, hB, -, hlen, hmem⟩ := key (univ : Finset X).toList
  refine ⟨B, hB, ?_, fun q => hmem q (mem_toList.2 (mem_univ q))⟩
  rw [length_toList, card_univ, hVlen] at hlen
  calc B.length ≤ _ := hlen
    _ = _ := by ring

/-! ## Lemma B: dual rail -/

/-- **Dual rail.** Given a monotone program `B` containing every `T_w(x ∖ q)`, every program
`l` (NOT gates anywhere) has, for each of its entries `f`, a positive copy `fp` and a negative
copy `fn` in a monotone program extending `B` by at most `2|l|` gates, with `fp = f` and
`fn = ¬f` on the slice `w`. -/
theorem dual_rail (w : ℕ) {B : List ((X → Bool) → Bool)} (hB : MonoSeq B)
    (hthr : ∀ q, thrOut w q ∈ B) {l : List ((X → Bool) → Bool)} {k : ℕ} (h : NSeq l k) :
    ∃ l', MonoSeq l' ∧ (∀ u ∈ B, u ∈ l') ∧ l'.length ≤ B.length + 2 * l.length ∧
      ∀ f ∈ l, ∃ fp ∈ l', ∃ fn ∈ l', ∀ x, weight x = w → fp x = f x ∧ fn x = !f x := by
  induction h with
  | nil => exact ⟨B, hB, fun u hu => hu, by simp, fun f hf => by cases hf⟩
  | var i _ ih =>
    obtain ⟨l', hl', hsub, hlen, hrail⟩ := ih
    refine ⟨(fun x => x i) :: l', hl'.var i, fun u hu => List.mem_cons_of_mem _ (hsub u hu),
      by simp only [List.length_cons]; omega, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨_, List.mem_cons_self, thrOut w i, List.mem_cons_of_mem _ (hsub _ (hthr i)),
        fun x hx => ⟨rfl, (not_eq_thrOut hx i).symm⟩⟩
    · obtain ⟨fp, hfp, fn, hfn, hr⟩ := hrail f hf
      exact ⟨fp, List.mem_cons_of_mem _ hfp, fn, List.mem_cons_of_mem _ hfn, hr⟩
  | const b _ ih =>
    obtain ⟨l', hl', hsub, hlen, hrail⟩ := ih
    refine ⟨(fun _ => !b) :: (fun _ => b) :: l', (hl'.const b).const (!b),
      fun u hu => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub u hu)),
      by simp only [List.length_cons]; omega, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_self,
        fun x _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨fp, hfp, fn, hfn, hr⟩ := hrail f hf
      exact ⟨fp, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hfp), fn,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hfn), hr⟩
  | and _ hf hg ih =>
    obtain ⟨l', hl', hsub, hlen, hrail⟩ := ih
    obtain ⟨fp, hfp, fn, hfn, hrf⟩ := hrail _ hf
    obtain ⟨gp, hgp, gn, hgn, hrg⟩ := hrail _ hg
    refine ⟨(fun x => fn x || gn x) :: (fun x => fp x && gp x) :: l',
      (hl'.and hfp hgp).or (List.mem_cons_of_mem _ hfn) (List.mem_cons_of_mem _ hgn),
      fun u hu => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub u hu)),
      by simp only [List.length_cons]; omega, fun f' hf' => ?_⟩
    rcases List.mem_cons.1 hf' with rfl | hf'
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_self,
        fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := hrf x hx
      obtain ⟨h3, h4⟩ := hrg x hx
      constructor <;> simp only [h1, h2, h3, h4, Bool.not_and]
    · obtain ⟨fp', hfp', fn', hfn', hr⟩ := hrail f' hf'
      exact ⟨fp', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hfp'), fn',
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hfn'), hr⟩
  | or _ hf hg ih =>
    obtain ⟨l', hl', hsub, hlen, hrail⟩ := ih
    obtain ⟨fp, hfp, fn, hfn, hrf⟩ := hrail _ hf
    obtain ⟨gp, hgp, gn, hgn, hrg⟩ := hrail _ hg
    refine ⟨(fun x => fn x && gn x) :: (fun x => fp x || gp x) :: l',
      (hl'.or hfp hgp).and (List.mem_cons_of_mem _ hfn) (List.mem_cons_of_mem _ hgn),
      fun u hu => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub u hu)),
      by simp only [List.length_cons]; omega, fun f' hf' => ?_⟩
    rcases List.mem_cons.1 hf' with rfl | hf'
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_self,
        fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := hrf x hx
      obtain ⟨h3, h4⟩ := hrg x hx
      constructor <;> simp only [h1, h2, h3, h4, Bool.not_or]
    · obtain ⟨fp', hfp', fn', hfn', hr⟩ := hrail f' hf'
      exact ⟨fp', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hfp'), fn',
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hfn'), hr⟩
  | neg _ hf ih =>
    obtain ⟨l', hl', hsub, hlen, hrail⟩ := ih
    obtain ⟨fp, hfp, fn, hfn, hr⟩ := hrail _ hf
    refine ⟨l', hl', hsub, by simp only [List.length_cons]; omega, fun f' hf' => ?_⟩
    rcases List.mem_cons.1 hf' with rfl | hf'
    · exact ⟨fn, hfn, fp, hfp, fun x hx =>
        ⟨(hr x hx).2, by simp only [(hr x hx).1, Bool.not_not]⟩⟩
    · exact hrail f' hf'

/-- **Lemma B (Berkowitz on the slice).** A circuit of size `s`, with NOT gates anywhere, agrees
on the slice `weight x = w` with a monotone circuit of size `≤ 2s + N(3 + 2N(w + 1))`,
`N = |X|`. -/
theorem berkowitz_slice {f : (X → Bool) → Bool} {s t : ℕ} (hf : HasNegCircuit f s t) (w : ℕ) :
    ∃ g, HasMonoCircuit g (2 * s + Fintype.card X * (3 + 2 * Fintype.card X * (w + 1))) ∧
      ∀ x, weight x = w → g x = f x := by
  obtain ⟨l, k, hl, hfl, hls, -⟩ := hf
  obtain ⟨B, hB, hBlen, hthr⟩ := out_prog (X := X) w
  obtain ⟨l', hl', -, hlen, hrail⟩ := dual_rail w hB hthr hl
  obtain ⟨fp, hfp, fn, -, hr⟩ := hrail f hfl
  exact ⟨fp, ⟨l', hl', hfp, by omega⟩, fun x hx => (hr x hx).1⟩

end General

/-! ## The band functions as circuits -/

section Band

variable {N : ℕ} {pos : Finset (Fin N) → Prop} {w : ℕ}

/-- The set of coordinates set to `1`. -/
def ones (x : Fin N → Bool) : Finset (Fin N) := univ.filter fun i => x i = true

theorem card_ones (x : Fin N → Bool) : (ones x).card = weight x := rfl

open Classical in
/-- The band function `f_e = band pos w e` of `SliceBand.lean`, on inputs `Fin N → Bool`. -/
noncomputable def bandFn (pos : Finset (Fin N) → Prop) (w e : ℕ) : (Fin N → Bool) → Bool :=
  fun x => decide (SliceBand.band pos w e (ones x))

/-- Setting coordinate `q` to `0`. -/
def zeroAt (q : Fin N) : Subst (Fin N) (Fin N) := fun i => if i = q then .inr false else .inl i

theorem zeroAt_apply (q : Fin N) (x : Fin N → Bool) (i : Fin N) :
    (zeroAt q).apply x i = if i = q then false else x i := by
  simp only [Subst.apply, zeroAt]
  split_ifs <;> rfl

theorem ones_zeroAt (q : Fin N) (x : Fin N → Bool) :
    ones ((zeroAt q).apply x) = (ones x).erase q := by
  ext i
  simp only [ones, mem_filter, mem_univ, true_and, mem_erase, zeroAt_apply]
  by_cases h : i = q <;> simp [h]

open Classical in
/-- On the slice, every band function is the family of positives. -/
theorem bandFn_slice (hw : ∀ P, pos P → P.card = w) (b : ℕ) {x : Fin N → Bool}
    (hx : weight x = w) : bandFn pos w b x = decide (pos (ones x)) := by
  have hc : (ones x).card = w := hx
  have h0 := SliceBand.band_zero_slice hw hc
  rw [SliceBand.band_zero_iff b] at h0
  simp only [bandFn]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro h; exact h0.1 (Or.inl h)
  · intro h
    rcases h0.2 h with h | h
    · exact h
    · omega

open Classical in
/-- **From the slice to `f₀`.** A monotone circuit agreeing with the positives on the slice `w`
gives a monotone circuit for `f₀ = band pos w 0` on all inputs: `f₀ = T_{w+1} ∨ (T_w ∧ g)`. -/
theorem sep_to_band_zero (hw : ∀ P, pos P → P.card = w) {g : (Fin N → Bool) → Bool} {s : ℕ}
    (hg : HasMonoCircuit g s) (hsep : ∀ x, weight x = w → g x = decide (pos (ones x))) :
    HasMonoCircuit (bandFn pos w 0) (s + N + 4 + 2 * N * (w + 2)) := by
  obtain ⟨lg, hlg, hglg, hlgs⟩ := hg
  obtain ⟨V, hV, hVlen, hVmem⟩ := vars_prog (X := Fin N)
  obtain ⟨L, hext, hLlen, hthr⟩ := thr_seq (w + 1)
    ((univ : Finset (Fin N)).toList.map fun i => (1, fun x : Fin N → Bool => x i)) (V ++ lg)
    (hlg.append hV) (fun p hp => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      exact List.mem_append_left _ (hVmem i))
  have hgL : g ∈ L := hext.2 _ (List.mem_append_right _ hglg)
  have h1 : thrAll (w + 1) ∈ L := hthr (w + 1) le_rfl
  have h0 : thrAll w ∈ L := hthr w (by omega)
  have hO := (hext.1.and h0 hgL).or (List.mem_cons_of_mem _ h1) List.mem_cons_self
  refine ⟨_, hO, ?_, ?_⟩
  · have e : bandFn pos w 0 = fun x => thrAll (w + 1) x || (fun x => thrAll w x && g x) x := by
      funext x
      have hc : (ones x).card = weight x := rfl
      simp only [bandFn, thrAll_apply]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
      unfold SliceBand.band
      rw [hc]
      rcases lt_trichotomy (weight x) w with hlt | heq | hgt
      · constructor
        · rintro (h | ⟨P, hP, hPx⟩)
          · omega
          · have := card_le_card hPx
            rw [hw P hP, hc] at this
            omega
        · rintro (h | ⟨h, -⟩) <;> omega
      · have hs := hsep x heq
        have hb := SliceBand.band_zero_slice hw (x := ones x) (by rw [hc, heq])
        unfold SliceBand.band at hb
        rw [hc] at hb
        rw [hb, hs, decide_eq_true_eq]
        constructor
        · intro h; exact Or.inr ⟨by omega, h⟩
        · rintro (h | ⟨-, h⟩)
          · omega
          · exact h
      · constructor
        · intro _; exact Or.inl (by omega)
        · intro _; exact Or.inl (by omega)
    rw [e]
    exact List.mem_cons_self
  · rw [List.length_map, length_toList, card_univ, Fintype.card_fin, List.length_append,
      hVlen, Fintype.card_fin] at hLlen
    have e2 : 2 * N * (w + 1 + 1) = 2 * N * (w + 2) := by ring
    rw [e2] at hLlen
    simp only [List.length_cons]
    omega

open Classical in
/-- The band recurrence on `Fin N → Bool`, for `w + e + 1 ≤ N`: `f_{e+1}` is the threshold
`N − (w + e)` of the `N` restrictions `f_e(x with x_q := 0)`. -/
theorem bandFn_succ (hw : ∀ P, pos P → P.card = w) {e : ℕ} (hN : w + e + 1 ≤ N) :
    bandFn pos w (e + 1) =
      thr ((univ : Finset (Fin N)).toList.map fun q => (1, bandFn pos w e ∘ (zeroAt q).apply))
        (N - (w + e)) := by
  funext x
  simp only [thr, wsum_toList, bandFn, Function.comp, ones_zeroAt]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, SliceBand.band_succ hw hN,
    card_filter]
  simp only [decide_eq_true_eq]

/-- **The band recurrence in circuit form.** For `w + e + 1 ≤ N`, a monotone circuit of size `s`
for `f_e` gives one of size `N s + 2 + 2N(N + 1)` for `f_{e+1}`. -/
theorem band_succ_circuit (hw : ∀ P, pos P → P.card = w) {e : ℕ} (hN : w + e + 1 ≤ N) {s : ℕ}
    (h : HasMonoCircuit (bandFn pos w e) s) :
    HasMonoCircuit (bandFn pos w (e + 1)) (N * s + (2 + 2 * N * (N + 1))) := by
  have key : ∀ qs : List (Fin N), ∃ L, MonoSeq L ∧ L.length ≤ qs.length * s ∧
      ∀ q ∈ qs, bandFn pos w e ∘ (zeroAt q).apply ∈ L := by
    intro qs
    induction qs with
    | nil => exact ⟨[], .nil, by simp, fun q hq => by cases hq⟩
    | cons q qs ih =>
      obtain ⟨L, hL, hlen, hmem⟩ := ih
      obtain ⟨l, hl, hfl, hls⟩ := h.subst (zeroAt q)
      refine ⟨l ++ L, hL.append hl, ?_, fun q' hq' => ?_⟩
      · simp only [List.length_append, List.length_cons, add_mul, one_mul]
        omega
      · rcases List.mem_cons.1 hq' with rfl | hq'
        · exact List.mem_append_left _ hfl
        · exact List.mem_append_right _ (hmem q' hq')
  obtain ⟨L, hL, hlen, hmem⟩ := key (univ : Finset (Fin N)).toList
  obtain ⟨L', hext, hlen', hthr⟩ := thr_seq (N - (w + e))
    ((univ : Finset (Fin N)).toList.map fun q => (1, bandFn pos w e ∘ (zeroAt q).apply)) L hL
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hmem q hq)
  refine ⟨L', hext.1, ?_, ?_⟩
  · rw [bandFn_succ hw hN]
    exact hthr _ le_rfl
  · rw [length_toList, card_univ, Fintype.card_fin] at hlen
    rw [List.length_map, length_toList, card_univ, Fintype.card_fin] at hlen'
    have hm : 2 * N * (N - (w + e) + 1) ≤ 2 * N * (N + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- **The band chain.** A monotone circuit of size `s` for `f₀` gives one of size
`N^b (s + b(2 + 2N(N + 1)))` for `f_b`, whenever `w + b ≤ N`. -/
theorem band_circuit (hw : ∀ P, pos P → P.card = w) {b : ℕ} (hN : w + b ≤ N) {s : ℕ}
    (h0 : HasMonoCircuit (bandFn pos w 0) s) :
    HasMonoCircuit (bandFn pos w b) (N ^ b * (s + b * (2 + 2 * N * (N + 1)))) := by
  induction b with
  | zero => simpa using h0
  | succ e ih =>
    have he := band_succ_circuit hw (e := e) (by omega) (ih (by omega))
    refine he.mono_size ?_
    have hN1 : 1 ≤ N ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
    have hc : 2 + 2 * N * (N + 1) ≤ N ^ (e + 1) * (2 + 2 * N * (N + 1)) :=
      Nat.le_mul_of_pos_left _ hN1
    calc N * (N ^ e * (s + e * (2 + 2 * N * (N + 1)))) + (2 + 2 * N * (N + 1))
        ≤ N * (N ^ e * (s + e * (2 + 2 * N * (N + 1)))) +
            N ^ (e + 1) * (2 + 2 * N * (N + 1)) := Nat.add_le_add_left hc _
      _ = N ^ (e + 1) * (s + (e + 1) * (2 + 2 * N * (N + 1))) := by ring

/-- **Back to `f₀`.** `f₀ = f_b ∨ T_{w+1}`, so a monotone circuit of size `s` for `f_b` gives one
of size `s + N + 3 + 2N(w + 2)` for `f₀`. -/
theorem band_zero_circuit {b s : ℕ} (h : HasMonoCircuit (bandFn pos w b) s) :
    HasMonoCircuit (bandFn pos w 0) (s + N + 3 + 2 * N * (w + 2)) := by
  obtain ⟨lb, hlb, hblb, hlbs⟩ := h
  obtain ⟨V, hV, hVlen, hVmem⟩ := vars_prog (X := Fin N)
  obtain ⟨L, hext, hLlen, hthr⟩ := thr_seq (w + 1)
    ((univ : Finset (Fin N)).toList.map fun i => (1, fun x : Fin N → Bool => x i)) (V ++ lb)
    (hlb.append hV) (fun p hp => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      exact List.mem_append_left _ (hVmem i))
  have hbL : bandFn pos w b ∈ L := hext.2 _ (List.mem_append_right _ hblb)
  have h1 : thrAll (w + 1) ∈ L := hthr (w + 1) le_rfl
  refine ⟨_, hext.1.or hbL h1, ?_, ?_⟩
  · have e : bandFn pos w 0 = fun x => bandFn pos w b x || thrAll (w + 1) x := by
      funext x
      have hc : (ones x).card = weight x := rfl
      simp only [bandFn, thrAll_apply]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      rw [SliceBand.band_zero_iff b, hc]
    rw [e]
    exact List.mem_cons_self
  · rw [List.length_map, length_toList, card_univ, Fintype.card_fin, List.length_append,
      hVlen, Fintype.card_fin] at hLlen
    have e2 : 2 * N * (w + 1 + 1) = 2 * N * (w + 2) := by ring
    rw [e2] at hLlen
    simp only [List.length_cons]
    omega

open Classical in
/-- **The top-down chain, circuit side.** A circuit of size `s` (NOT gates anywhere) deciding the
positives on the slice `w` gives a monotone circuit for the band function `f_b`, `w + b ≤ N`, of
size `N^b (2s + N(3 + 2N(w + 1)) + N + 4 + 2N(w + 2) + b(2 + 2N(N + 1)))`. -/
theorem slice_to_band (hw : ∀ P, pos P → P.card = w) {b : ℕ} (hN : w + b ≤ N)
    {f : (Fin N → Bool) → Bool} {s t : ℕ} (hf : HasNegCircuit f s t)
    (hsep : ∀ x, weight x = w → f x = decide (pos (ones x))) :
    HasMonoCircuit (bandFn pos w b)
      (N ^ b * (2 * s + N * (3 + 2 * N * (w + 1)) + N + 4 + 2 * N * (w + 2) +
        b * (2 + 2 * N * (N + 1)))) := by
  obtain ⟨g, hg, hgf⟩ := berkowitz_slice hf w
  rw [Fintype.card_fin] at hg
  exact band_circuit hw hN (sep_to_band_zero hw hg fun x hx => (hgf x hx).trans (hsep x hx))

end Band

end SliceCircuit

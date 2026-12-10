import Mathlib

/-! # Slice and band: one missing inverter costs a factor `N`

States are sets `x ⊆ [N]` of ports. Fix a family of **positives** `pos`, all of size `w` (for
kernel-R: the lived states of weight `w` of a curriculum). For a band width `b`, the **band
function** is

  `band pos w b x  :⇔  w + b + 1 ≤ |x|  ∨  x contains a positive`.

It is monotone (`band_mono`). `band pos w 0` is the slice function: on `|x| = w` it is "`x` is a
positive" (`band_zero_slice`), and it accepts everything heavier. A monotone circuit for
`band pos w b` rejects every set of weight `≤ w + b` that contains no positive (the negatives may
be up to `b` ports heavier than the positives) and accepts every heavier set.

Main results
1. `band_succ` (the band recurrence): for `w + e + 1 ≤ N`,
   `band (e + 1) x ⇔ at least N − (w + e) ports q satisfy band e (x ∖ {q})`.
   So a monotone circuit for `band (e + 1)` is `N` copies of one for `band e` (port `q` set to `0`
   in copy `q`) under one monotone threshold: `mon(band (e+1)) ≤ N·mon(band e) + O(N²)`, and by
   induction a band of width `b` costs at most a factor `N^b` over the slice.
2. `band_zero_iff`: `band 0 x ⇔ band b x ∨ w + 1 ≤ |x|`, the converse direction (one threshold).
3. `band_zero_slice`: on the slice `|x| = w`, `band 0 x ⇔ pos x`.
4. `band_mono`: every band function is monotone.

With Berkowitz's theorem (on the slice, `¬x_q = T_w(x ∖ q)` is monotone), the general circuit
complexity of the positives on the slice and the monotone complexity of `band pos w b` agree up to
a factor `poly(N)·N^b`. A monotone lower bound `2^β` for some band `b` with
`β > b·log₂ N + ω(log N)` is therefore a general lower bound (`last-gate/TOPDOWN.md`). This file
proves the Boolean identities; the circuit-size statements are in `SliceCircuit.lean`
(`berkowitz_slice`, `band_succ_circuit`, `slice_to_band`).
-/

namespace SliceBand

open Finset

variable {N : ℕ}

/-- `x` contains a positive. -/
def Up (pos : Finset (Fin N) → Prop) (x : Finset (Fin N)) : Prop := ∃ P, pos P ∧ P ⊆ x

/-- The band function of width `b`: heavier than `w + b`, or containing a positive. -/
def band (pos : Finset (Fin N) → Prop) (w b : ℕ) (x : Finset (Fin N)) : Prop :=
  w + b + 1 ≤ x.card ∨ Up pos x

variable {pos : Finset (Fin N) → Prop} {w : ℕ}

theorem up_mono {x y : Finset (Fin N)} (h : x ⊆ y) : Up pos x → Up pos y :=
  fun ⟨P, hP, hPx⟩ => ⟨P, hP, hPx.trans h⟩

/-- Every band function is monotone. -/
theorem band_mono {b : ℕ} {x y : Finset (Fin N)} (h : x ⊆ y) :
    band pos w b x → band pos w b y := by
  rintro (hc | hu)
  · exact Or.inl (hc.trans (card_le_card h))
  · exact Or.inr (up_mono h hu)

/-- A positive inside a set strictly heavier than `w` survives the removal of some port of the
set. -/
theorem up_erase (hw : ∀ P, pos P → P.card = w) {x : Finset (Fin N)} (hx : w < x.card)
    (hu : Up pos x) : ∃ q ∈ x, Up pos (x.erase q) := by
  obtain ⟨P, hP, hPx⟩ := hu
  have hne : (x \ P).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hPx]
    have := hw P hP
    omega
  obtain ⟨q, hq⟩ := hne
  rw [mem_sdiff] at hq
  exact ⟨q, hq.1, P, hP, fun p hp => mem_erase.2 ⟨fun h => hq.2 (h ▸ hp), hPx hp⟩⟩

theorem card_le_N (x : Finset (Fin N)) : x.card ≤ N := by
  simpa using card_le_univ x

open Classical in
/-- **The band recurrence.** A band of width `e + 1` is a threshold of `N` restrictions of the
band of width `e`: `x` is accepted iff at least `N − (w + e)` of the sets `x ∖ {q}`, `q ∈ [N]`,
are accepted at width `e`. (For `q ∉ x`, `x ∖ {q} = x`.) -/
theorem band_succ (hw : ∀ P, pos P → P.card = w) {e : ℕ} (hN : w + e + 1 ≤ N)
    (x : Finset (Fin N)) :
    band pos w (e + 1) x ↔
      N - (w + e) ≤ (univ.filter fun q => band pos w e (x.erase q)).card := by
  set S := univ.filter fun q => band pos w e (x.erase q) with hS
  have hNx := card_le_N x
  have hcx : xᶜ.card = N - x.card := by rw [card_compl, Fintype.card_fin]
  have hout : ∀ q ∉ x, x.erase q = x := fun q hq => erase_eq_of_notMem hq
  rcases lt_trichotomy x.card (w + e + 1) with hlt | heq | hgt
  · -- `|x| ≤ w + e`: every test reduces to "contains a positive"
    have hb : ∀ y ⊆ x, band pos w e y ↔ Up pos y := fun y hy => by
      have := card_le_card hy
      unfold band
      constructor
      · rintro (h | h)
        · omega
        · exact h
      · exact Or.inr
    constructor
    · rintro (h | hu)
      · omega
      · have hsub : xᶜ ⊆ S := by
          intro q hq
          rw [mem_compl] at hq
          rw [hS, mem_filter, hout q hq]
          exact ⟨mem_univ _, (hb x subset_rfl).2 hu⟩
        have := card_le_card hsub
        omega
    · intro hc
      have hpos : 0 < S.card := by omega
      obtain ⟨q, hq⟩ := card_pos.1 hpos
      rw [hS, mem_filter] at hq
      exact Or.inr (up_mono (erase_subset q x) ((hb _ (erase_subset q x)).1 hq.2))
  · -- `|x| = w + e + 1`: the ports outside `x` always pass; one port inside must pass
    constructor
    · rintro (h | hu)
      · omega
      · obtain ⟨q, hqx, hq⟩ := up_erase hw (by omega) hu
        have hsub : insert q xᶜ ⊆ S := by
          intro r hr
          rw [mem_insert] at hr
          rw [hS, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rcases hr with rfl | hr
          · exact Or.inr hq
          · rw [mem_compl] at hr
            rw [hout r hr]
            exact Or.inl heq.ge
        have h1 := card_le_card hsub
        rw [card_insert_of_notMem (by simpa using hqx)] at h1
        omega
    · intro hc
      by_contra hneg
      have hnot : ¬ Up pos x := fun hu => hneg (Or.inr hu)
      have hsub : S ⊆ xᶜ := by
        intro q hq
        rw [hS, mem_filter] at hq
        rw [mem_compl]
        intro hqx
        rcases hq.2 with h | h
        · rw [card_erase_of_mem hqx] at h
          omega
        · exact hnot (up_mono (erase_subset q x) h)
      have := card_le_card hsub
      omega
  · -- `|x| ≥ w + e + 2`: every test passes
    have hall : S = univ := by
      apply eq_univ_of_forall
      intro q
      rw [hS, mem_filter]
      refine ⟨mem_univ _, Or.inl ?_⟩
      by_cases hqx : q ∈ x
      · rw [card_erase_of_mem hqx]
        omega
      · rw [hout q hqx]
        omega
    constructor
    · intro _
      rw [hall, card_univ, Fintype.card_fin]
      omega
    · intro _
      exact Or.inl (by omega)

/-- The converse direction: the slice function is a band function or a threshold. -/
theorem band_zero_iff (b : ℕ) (x : Finset (Fin N)) :
    band pos w 0 x ↔ band pos w b x ∨ w + 1 ≤ x.card := by
  unfold band
  constructor
  · rintro (h | h)
    · exact Or.inr (by omega)
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | h)
    · exact Or.inl (by omega)
    · exact Or.inr h
    · exact Or.inl (by omega)

/-- On the slice, the slice function is the family of positives. -/
theorem band_zero_slice (hw : ∀ P, pos P → P.card = w) {x : Finset (Fin N)}
    (hx : x.card = w) : band pos w 0 x ↔ pos x := by
  unfold band
  constructor
  · rintro (h | ⟨P, hP, hPx⟩)
    · omega
    · have : P = x := eq_of_subset_of_card_le hPx (by rw [hx, hw P hP])
      exact this ▸ hP
  · intro h
    exact Or.inr ⟨x, h, subset_rfl⟩

end SliceBand

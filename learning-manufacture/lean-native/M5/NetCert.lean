import M5.StarT
import M5.Cert

/-! # M5c: the network certificate and its soundness

A **network certificate** for `D*` on a device consists of rational FIRE windows `WQ g L κ`
(structure-aware: one per state, lesson and cell) and, for every lesson `l` of a life `u ++ [l]`
of the bounded interface and every cell `κ`, a local batch `B` (rational arrival and gain
intervals per slot), a plan (`skew` with leader, `hi`, `T`; or `same` with `t`, `lo`, `hi`) and a
rational allowance `Λ`, such that

* `B` **covers** the cell: its pulsed slots are the native batch; every slot fed by a line contains
  the line date, every slot fed by a cell contains that cell's window shifted by the wire delay;
  every gain interval contains the device's gain at the synchronous count;
* the **decidable** check `planOK` passes (rational arithmetic, `decide +kernel`);
* `Λ ≤ lamOf b` and `Λ ≤ lamW b` for the recovery `b` the cell carries into the lesson.

`netCert_sound` lifts a network certificate to `CarriedTimingStarT`, hence (with
`native_keys_iff_preimage_starT`) to the key equivalence. -/

namespace RecursiveLearning.Native.M4.Cert
open KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.M4

/-- The two kinds of local plan. -/
inductive Plan
  | skew (p0 : Port) (lead : Bool) (hi T : ℚ)
  | same (t lo hi : ℚ)
  | single (q : Port) (lo hi : ℚ)
  deriving DecidableEq, Repr

/-- **The decidable local check.** -/
def planOK (B : Batch) (pl : Plan) (fires : Bool) (Λ W0 W1 : ℚ) : Bool :=
  match pl with
  | .skew p0 lead hi T => fires && skewOK B p0 lead hi T Λ W0 W1
  | .same t lo hi => sameOK B fires t lo hi W0 W1
  | .single q lo hi => singleOK B q fires lo hi W0 W1

/-- The number of possibly late slots a plan declares (recovery budget, in tenths). -/
def planNL (B : Batch) : Plan → ℕ
  | .skew _ _ _ T => nlOf B T
  | _ => 0

theorem planNL_le (B : Batch) (pl : Plan) : planNL B pl ≤ 3 := by
  cases pl <;> simp only [planNL] <;> first | exact nlOf_le _ _ | omega

theorem TimingT.mono {Λ Λ' Λw Λw' level W0 W1 score : ℝ} {nl nl' : ℕ} {S : Finset Port}
    {a gain : Port → ℝ} {fires : Bool} (h : TimingT Λ Λw nl level S a W0 W1 score gain fires)
    (hΛ : Λ ≤ Λ') (hΛw : Λw ≤ Λw') (hnl : nl ≤ nl') :
    TimingT Λ' Λw' nl' level S a W0 W1 score gain fires := by
  cases h with
  | empty hS => exact .empty hS
  | same t lo hi ht lat => exact .same t lo hi ht lat
  | skew p0 hi T hf hp0 lead hT1 h0 h1 below above H1 H2 hn w0 w1 =>
    exact .skew p0 hi T hf hp0 lead hT1 h0 h1 below above H1 (fun p hp => (H2 p hp).trans (by linarith))
      (hn.trans hnl) w0 w1
  | skewW p0 hi T hf hp0 hT1 h0 h1 below above H1 H2 hn w0 w1 =>
    exact .skewW p0 hi T hf hp0 hT1 h0 h1 below above H1 (fun p hp => (H2 p hp).trans (by linarith))
      (hn.trans hnl) w0 w1

/-- **Soundness of the local check.** -/
theorem planOK_sound {B : Batch} {pl : Plan} {fires : Bool} {Λ W0 W1 : ℚ}
    (h : planOK B pl fires Λ W0 W1 = true) {S : Finset Port}
    (hS : ∀ q, q ∈ S ↔ (B q).on = true) {a gain : Port → ℝ}
    (ha : ∀ q ∈ S, ((B q).alo : ℝ) ≤ a q ∧ a q ≤ (B q).ahi)
    (hg : ∀ q ∈ S, ((B q).glo : ℝ) ≤ gain q ∧ gain q ≤ (B q).ghi)
    {level : ℝ} (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) :
    TimingT (Λ : ℝ) (Λ : ℝ) (planNL B pl) level S a W0 W1 (∑ q ∈ S, gain q) gain fires := by
  cases pl with
  | skew p0 lead hi T =>
    simp only [planOK, Bool.and_eq_true] at h
    exact skewOK_sound le_rfl h.2 hS ha hg lv h.1
  | same t lo hi => exact sameOK_sound h hS ha hg lv Λ _
  | single q lo hi => exact singleOK_sound h hS ha hg lv Λ _

end RecursiveLearning.Native.M4.Cert

namespace OrderNecessity.NativeGold

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.Batch RecursiveLearning.Native.M4 OrderNecessity.M4 OrderNecessity.M5
  RecursiveLearning.Native.M4.Cert

set_option linter.unusedSectionVars false

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- Rational structure-aware windows. -/
abbrev WinQ (n m : ℕ) := State (Port n m) → Lesson (Line n) → Kind n m → ℚ × ℚ

/-- Their real form. -/
def WinQ.toR (WQ : WinQ n m) : WinFam n m := fun g L κ => (((WQ g L κ).1 : ℝ), ((WQ g L κ).2 : ℝ))

variable (P S) in
/-- **Coverage** of cell `κ` in lesson `L` at state `g` by the local batch `B`. -/
def Covers (dev : Device n m) (WQ : WinQ n m) (g : State (Port n m)) (L : Lesson (Line n))
    (κ : Kind n m) (B : Batch) : Prop :=
  (∀ q, (B q).on = true ↔ q ∈ Tc (P := P) (S := S) g L κ) ∧
  (∀ p ∈ (net P S).pulsed g L κ.idx, ∀ l, (net P S).src p = .line l →
    ((B (slot p)).alo : ℝ) ≤ delayStar p ∧ delayStar p ≤ (B (slot p)).ahi) ∧
  (∀ p ∈ (net P S).pulsed g L κ.idx, ∀ κ' : Kind n m, (net P S).src p = .cell κ'.idx →
    ((B (slot p)).alo : ℝ) ≤ (WQ g L κ').1 + delayStar p ∧
      ((WQ g L κ').2 : ℝ) + delayStar p ≤ (B (slot p)).ahi) ∧
  (∀ q ∈ Tc (P := P) (S := S) g L κ,
    ((B q).glo : ℝ) ≤ Real.exp ((gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K).z q
      (kc (P := P) (S := S) g κ q)) ∧
    Real.exp ((gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K).z q
      (kc (P := P) (S := S) g κ q)) ≤ (B q).ghi)

variable (P S) in
/-- **The network certificate of `D*`** on a device: rational windows, and for every lesson of a
life of the bounded interface and every cell, a covering local batch whose decidable check
passes, with an allowance below the carried recovery's `lamOf`. -/
def NetCertI (ι : Interface n) (dev : Device n m) (WQ : WinQ n m) : Prop :=
  (∀ g L κ, (0 : ℚ) ≤ (WQ g L κ).1 ∧ (WQ g L κ).2 ≤ 5) ∧
  ∀ (u : List (Lsn n)) (l : Lsn n), ι.I (u ++ [l]) → ∀ κ : Kind n m,
    ∃ (B : Batch) (pl : Plan) (Λ : ℚ),
      Covers P S dev WQ (final P S u) l.lesson κ B ∧
      planOK B pl ((physDesign κ).sys.fire (kc (P := P) (S := S) (final P S u) κ)
        (Tc (P := P) (S := S) (final P S u) l.lesson κ)) Λ (WQ (final P S u) l.lesson κ).1
        (WQ (final P S u) l.lesson κ).2 = true ∧
      (2 / 25 ≤ (devRunS P S dev u κ.idx).x 0 .b →
        (Λ : ℝ) ≤ lamOf ((devRunS P S dev u κ.idx).x 0 .b) ∧
        (Λ : ℝ) ≤ lamW ((devRunS P S dev u κ.idx).x 0 .b))

variable (P S) in
/-- The network certificate on the bounded interface. -/
abbrev NetCert (dev : Device n m) (WQ : WinQ n m) : Prop := NetCertI P S ifaceB dev WQ

/-- **Soundness of the network certificate.** -/
theorem netCert_sound {ι : Interface n} {dev : Device n m} {WQ : WinQ n m}
    (nc : NetCertI P S ι dev WQ) : CarriedTimingStarI P S ι dev WQ.toR := by
  refine ⟨fun g L κ => ⟨by simp only [WinQ.toR]; exact_mod_cast (nc.1 g L κ).1,
    by simp only [WinQ.toR]; exact_mod_cast (nc.1 g L κ).2⟩, ?_⟩
  intro u l hB dates κ below a level arr lv e hb
  obtain ⟨B, pl, Λ, ⟨hon, hline, hcell, hgain⟩, ok, hΛ⟩ := nc.2 u l hB κ
  have hS : ∀ q, q ∈ Tc (P := P) (S := S) (final P S u) l.lesson κ ↔ (B q).on = true :=
    fun q => (hon q).symm
  have ha : ∀ q ∈ Tc (P := P) (S := S) (final P S u) l.lesson κ,
      ((B q).alo : ℝ) ≤ a q ∧ a q ≤ (B q).ahi := by
    intro q hq
    obtain ⟨p, hp, rfl, haq⟩ := arr q hq
    rw [haq]
    cases hs : (net P S).src p with
    | line l' =>
      rw [arr_lineS hs]; exact hline p hp l' hs
    | cell c =>
      obtain ⟨κ', rfl⟩ := Kind.idx_surj c
      obtain ⟨t, w0, w1, et⟩ := arr_cellS (dev := dev) below hp hs
      rw [et]
      have := hcell p hp κ' hs
      simp only [WinQ.toR] at w0 w1
      constructor <;> linarith [this.1, this.2]
  have tm := planOK_sound ok hS ha hgain lv
  exact TimingT.mono tm (hΛ hb).1 (hΛ hb).2 (planNL_le B pl)

/-- A rational allowance `≤ 3/10` meets the allowance condition at every carried recovery. -/
theorem allowance_of_cap {Λ : ℚ} (h : (Λ : ℝ) ≤ 3 / 10) {b : ℝ} :
    2 / 25 ≤ b → (Λ : ℝ) ≤ lamOf b ∧ (Λ : ℝ) ≤ lamW b := fun hb =>
  ⟨h.trans (lamOf_cap (by linarith)), h.trans (lamW_cap (by linarith))⟩

/-- **The key equivalence on the real device of `D*` from a network certificate.** -/
theorem native_keys_iff_preimage_cert {ι : Interface n} {WQ : WinQ n m} (dev : Device n m)
    (nc : NetCertI P S ι dev WQ) (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h : List (Lsn n), ι.I h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (realisationStar P S dev).readOf (devRunS P S dev h) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y :=
  M5.native_keys_iff_preimage_starT dev (netCert_sound nc) y x

end OrderNecessity.NativeGold

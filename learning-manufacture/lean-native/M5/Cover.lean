import M5.CoverTab
import M5.Device

/-! # M5d: coverage of the network certificate by the lower cells of `D*`

`NetCertB` asks, for every lesson of every life of the bounded interface and every cell, a
covering local batch whose decidable check passes, with a recovery budget. This file proves it
for the **lower cells** (the `2n` race cells and, per output, the `32 + 32` cells `U'`, `U` and the
`32` detectors `D`) on every device of the ±0.3 % box, for every predicate `P` and every wiring
`S`, and reduces the whole certificate to the tree nodes and readouts.

* **Cone abstraction.** A lower cell's batch is built from its own counts, its pulsed set and the
  windows of its sources (`lowB`); coverage holds at every state by construction
  (`lower_covers`). Its plan and window are read from the finite tables of `CoverTab.lean`
  (`lowL`).
* **The bounded interface in closed form** (`phaseB`): before `E` the state is `pre` and the
  lesson a pair with at most one earlier presentation, or `E`; after `E`, `R` from `mid`, or `F`
  from `mid` or `out`. In each phase the batch of every lower cell is one of finitely many closed
  terms (`uaL_pair`, `ubL_pair`, `dL_pair`, `uaL_E`, …, `dL_R`), all in the tables
  (`lower_found`).
* **Budget.** Every lower entry has allowance `≤ 3/10`, valid at any recovery, except one `U`
  batch (a wiring repeating a variable at positions `0`, `1` and one of `2, 3, 4`), allowance
  `≤ 1`, paid by the potential `potL` (`pot_step`, `lam_ge_one`).
* **`netCertB_of_upper`**: `NetCertB P S ifaceB dev` holds as soon as the tree nodes and readouts
  meet their part of it (`UpperCert`), with the lower cells' windows as their inputs; hence
  `native_keys_iff_preimage_upper`.

No `native_decide`: every table check is `decide +kernel`. -/

namespace OrderNecessity.NativeGold

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.Batch RecursiveLearning.Native.M4 OrderNecessity.M4 OrderNecessity.M5
  RecursiveLearning.Native.M4.Cert

set_option linter.unusedSectionVars false

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-! ## Rational delays, batches, FIRE decisions -/

/-- The delays of `D*`, in `ℚ`. -/
def delayQ : Port n m → ℚ
  | .rL _ _ => 0
  | .rC _ _ => 0
  | .rW _ _ => 0
  | .dP _ _ => 43 / 50
  | .oE _ => 49 / 20
  | .ubP _ _ _ => 3 / 25
  | _ => 1 / 50

theorem delayQ_cast (p : Port n m) : ((delayQ p : ℚ) : ℝ) = delayStar p := by
  cases p <;> simp [delayQ, delayStar, delayOf]

/-- The batch of a cell of design `D` at counts `k`, pulsed set `T`, arrivals `a`. -/
def bat (D : Design) (k : Counts) (T : Finset KernelR.Hybrid.Port)
    (a : KernelR.Hybrid.Port → ℚ × ℚ) : Batch :=
  batQ D (k 0) (k 1) (k 2) (decide ((0 : KernelR.Hybrid.Port) ∈ T))
    (decide ((1 : KernelR.Hybrid.Port) ∈ T)) (decide ((2 : KernelR.Hybrid.Port) ∈ T)) (a 0) (a 1)
    (a 2)

theorem bat_on {D : Design} {k : Counts} {T : Finset KernelR.Hybrid.Port}
    {a : KernelR.Hybrid.Port → ℚ × ℚ} {q : KernelR.Hybrid.Port} (hq : q ∈ T) :
    bat D k T a q = ⟨true, (a q).1, (a q).2, D.LQ q (k q), D.UQ q (k q)⟩ := by
  fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hq <;>
    simp [bat, batQ, B3, sl, hq]

theorem bat_on_iff {D : Design} {k : Counts} {T : Finset KernelR.Hybrid.Port}
    {a : KernelR.Hybrid.Port → ℚ × ℚ} (q : KernelR.Hybrid.Port) :
    (bat D k T a q).on = true ↔ q ∈ T := by
  fin_cases q <;> simp only [bat, batQ, B3, sl] <;> split_ifs <;> simp_all [offS]

/-- On a bounded count, the design's decision is the robust Boolean one. -/
theorem fire_eq_rfB {D : Design} (hc : D.CapCheck) (hm : D.MarginCheck) {k : Counts}
    (hk : ∀ p, k p ≤ D.K p) (T : Finset KernelR.Hybrid.Port) :
    D.sys.fire k T = D.rfB (k 0) (k 1) (k 2) (decide ((0 : KernelR.Hybrid.Port) ∈ T))
      (decide ((1 : KernelR.Hybrid.Port) ∈ T)) (decide ((2 : KernelR.Hybrid.Port) ∈ T)) := by
  have b : ∀ p, k p < D.K p + 1 := fun p => Nat.lt_succ_of_le (hk p)
  have m := hm ⟨k 0, b 0⟩ ⟨k 1, b 1⟩ ⟨k 2, b 2⟩ ((0 : KernelR.Hybrid.Port) ∈ T)
    ((1 : KernelR.Hybrid.Port) ∈ T) ((2 : KernelR.Hybrid.Port) ∈ T)
  cases h : D.rfB (k 0) (k 1) (k 2) (decide ((0 : KernelR.Hybrid.Port) ∈ T))
      (decide ((1 : KernelR.Hybrid.Port) ∈ T)) (decide ((2 : KernelR.Hybrid.Port) ∈ T))
  · have rs : D.rsB (k 0) (k 1) (k 2) (decide ((0 : KernelR.Hybrid.Port) ∈ T))
        (decide ((1 : KernelR.Hybrid.Port) ∈ T)) (decide ((2 : KernelR.Hybrid.Port) ∈ T)) = true := by
      simpa [h] using m
    exact Design.silent_of_rs hc rs
  · exact Design.fire_of_rf hc h


/-! ## The certificate of the lower cells -/

variable (P S) in
/-- The FIRE decision of cell `κ` (its design's discrete system). -/
noncomputable def fr (g : State (Port n m)) (L : Lesson (Line n)) (κ : Kind n m) : Bool :=
  (physDesign κ).sys.fire (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ)

variable (P S) in
/-- Race cells: the table entry of their batch. -/
noncomputable def raceL (g : State (Port n m)) (L : Lesson (Line n)) (i : Fin n) (v : Bool) :
    Option LCert :=
  look raceTab (bat raceDesign (kc (P := P) (S := S) g (.r i v))
    (Tc (P := P) (S := S) g L (.r i v)) fun _ => (0, 0)) (fr P S g L (.r i v))

variable (P S) in
/-- Arrival intervals at `U'(j,y)`. -/
noncomputable def uaArr (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    KernelR.Hybrid.Port → ℚ × ℚ := fun k =>
  sh (winL (raceL P S g L (S j (pos2 k)) (!dec y (pos2 k)))) (1 / 50)

variable (P S) in
noncomputable def uaL (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    Option LCert :=
  look uaTab (bat orPhys (kc (P := P) (S := S) g (.ua j y)) (Tc (P := P) (S := S) g L (.ua j y))
    (uaArr P S g L j y)) (fr P S g L (.ua j y))

variable (P S) in
/-- Arrival intervals at `U(j,y)`. -/
noncomputable def ubArr (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    KernelR.Hybrid.Port → ℚ × ℚ :=
  ![sh (winL (raceL P S g L (S j (pos0 0)) (!dec y (pos0 0)))) (3 / 25),
    sh (winL (raceL P S g L (S j (pos0 1)) (!dec y (pos0 1)))) (3 / 25),
    sh (winL (uaL P S g L j y)) (1 / 50)]

variable (P S) in
noncomputable def ubL (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    Option LCert :=
  look ubTab (bat orPhys (kc (P := P) (S := S) g (.ub j y)) (Tc (P := P) (S := S) g L (.ub j y))
    (ubArr P S g L j y)) (fr P S g L (.ub j y))

variable (P S) in
/-- Arrival intervals at `D(j,y)`. -/
noncomputable def dArr (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    KernelR.Hybrid.Port → ℚ × ℚ :=
  ![(43 / 50, 43 / 50), sh (winL (ubL P S g L j y)) (1 / 50), (0, 0)]

/-- The lower cells: race, `U'`, `U`, detectors. -/
def isLow : Kind n m → Bool
  | .r _ _ => true
  | .ua _ _ => true
  | .ub _ _ => true
  | .d _ _ => true
  | _ => false

/-- The table of each lower cell type. -/
def tabOf : Kind n m → List LCert
  | .r _ _ => raceTab
  | .ua _ _ => uaTab
  | .ub _ _ => ubTab
  | .d _ _ => dTab
  | _ => []

variable (P S) in
/-- The arrival intervals of each lower cell. -/
noncomputable def lowA (g : State (Port n m)) (L : Lesson (Line n)) :
    Kind n m → KernelR.Hybrid.Port → ℚ × ℚ
  | .r _ _ => fun _ => (0, 0)
  | .ua j y => uaArr P S g L j y
  | .ub j y => ubArr P S g L j y
  | .d j y => dArr P S g L j y
  | _ => fun _ => (0, 0)

variable (P S) in
/-- **The batch of a lower cell**: pulsed slots, arrival intervals propagated from the windows of
its sources, gain enclosures at its counts. -/
noncomputable def lowB (g : State (Port n m)) (L : Lesson (Line n)) (κ : Kind n m) : Batch :=
  bat (physDesign κ) (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ) (lowA P S g L κ)

variable (P S) in
/-- **The table entry of a lower cell.** -/
noncomputable def lowL (g : State (Port n m)) (L : Lesson (Line n)) (κ : Kind n m) :
    Option LCert :=
  look (tabOf κ) (lowB P S g L κ) (fr P S g L κ)

theorem lowL_r (g : State (Port n m)) (L : Lesson (Line n)) (i : Fin n) (v : Bool) :
    lowL P S g L (.r i v) = raceL P S g L i v := rfl
theorem lowL_ua (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    lowL P S g L (.ua j y) = uaL P S g L j y := rfl
theorem lowL_ub (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    lowL P S g L (.ub j y) = ubL P S g L j y := rfl

variable (P S) in
/-- **The windows**: the lower cells' from their table entries, the others from `WQu`. -/
noncomputable def mergeWQ (WQu : WinQ n m) : WinQ n m := fun g L κ =>
  if isLow κ then winL (lowL P S g L κ) else WQu g L κ

/-- Every port of a lower cell reads its arrival interval from its source. -/
theorem port_arr (WQu : WinQ n m) (g : State (Port n m)) (L : Lesson (Line n)) (p : Port n m)
    (hp : isLow (p.kind P) = true) :
    (∀ l, (net P S).src p = .line l → lowA P S g L (p.kind P) (slot p) = (delayQ p, delayQ p)) ∧
    (∀ κ' : Kind n m, (net P S).src p = .cell κ'.idx →
      lowA P S g L (p.kind P) (slot p) = sh (mergeWQ P S WQu g L κ') (delayQ p)) := by
  cases p with
  | rL i v => exact ⟨fun _ _ => rfl, fun _ h => by simp [net, Port.src] at h⟩
  | rC i v => exact ⟨fun _ _ => rfl, fun _ h => by simp [net, Port.src] at h⟩
  | rW i v => exact ⟨fun _ _ => rfl, fun _ h => by simp [net, Port.src] at h⟩
  | uaP j y k =>
    refine ⟨fun _ h => by simp [net, Port.src] at h, fun κ' h => ?_⟩
    simp only [net, Port.src, Source.cell.injEq] at h
    rw [← Kind.idx_inj h]
    rfl
  | ubP j y k =>
    refine ⟨fun _ h => by simp [net, Port.src] at h, fun κ' h => ?_⟩
    simp only [net, Port.src, Source.cell.injEq] at h
    rw [← Kind.idx_inj h]
    fin_cases k <;> rfl
  | ubU j y =>
    refine ⟨fun _ h => by simp [net, Port.src] at h, fun κ' h => ?_⟩
    simp only [net, Port.src, Source.cell.injEq] at h
    rw [← Kind.idx_inj h]
    rfl
  | dP j y => exact ⟨fun _ _ => rfl, fun _ h => by simp [net, Port.src] at h⟩
  | dQ j y =>
    refine ⟨fun _ h => by simp [net, Port.src] at h, fun κ' h => ?_⟩
    simp only [net, Port.src, Source.cell.injEq] at h
    rw [← Kind.idx_inj h]
    rfl
  | tC => simp [Port.kind, isLow] at hp
  | zM => simp [Port.kind, isLow] at hp
  | oZ => simp [Port.kind, isLow] at hp
  | oE => simp [Port.kind, isLow] at hp

/-- **Coverage of every lower cell, at every state and lesson.** -/
theorem lower_covers (dev : Device n m) (WQu : WinQ n m) (g : State (Port n m))
    (L : Lesson (Line n)) (κ : Kind n m) (hκ : isLow κ = true) :
    Covers P S dev (mergeWQ P S WQu) g L κ (lowB P S g L κ) := by
  have slotT : ∀ p ∈ (net P S).pulsed g L κ.idx, p.kind P = κ ∧
      slot p ∈ Tc (P := P) (S := S) g L κ := by
    intro p hp
    obtain ⟨ho, ha⟩ := ((net P S).mem_pulsed).1 hp
    have hk : p.kind P = κ := Kind.idx_inj ho
    exact ⟨hk, (mem_Tc_at hk).2 ha⟩
  refine ⟨fun q => bat_on_iff q, ?_, ?_, ?_⟩
  · intro p hp l hl
    obtain ⟨hk, hT⟩ := slotT p hp
    have e := (port_arr (S := S) WQu g L p (hk ▸ hκ)).1 l hl
    rw [hk] at e
    unfold lowB; rw [bat_on hT, e]
    simp only [delayQ_cast, le_refl, and_self]
  · intro p hp κ' hs
    obtain ⟨hk, hT⟩ := slotT p hp
    have e := (port_arr (S := S) WQu g L p (hk ▸ hκ)).2 κ' hs
    rw [hk] at e
    unfold lowB; rw [bat_on hT, e]
    simp only [sh]; push_cast; rw [delayQ_cast]
    exact ⟨le_rfl, le_rfl⟩
  · intro q hq
    unfold lowB; rw [bat_on hq]
    exact dev_encl dev κ q _


/-! ## The phases of a life of the bounded interface -/

/-- **The (state, lesson) pairs of the bounded interface.** Before `E`: the state is `pre` and the
lesson is a pair with at most one earlier presentation, or `E` after two of every pair. After
`E`: the lesson is `R` or `F`, the state is `mid`, or `out` before an `F`. -/
theorem phaseB {u : List (Lsn n)} {l : Lsn n} (h : AdmissibleB (u ++ [l])) :
    (Lsn.E ∉ u ∧ Lsn.F ∉ u ∧ final P S u = pre S (fun i => count i u) (xOf u) ∧
      ((∃ i v, l = .pair i v ∧ count i u ≤ 1) ∨ (l = .E ∧ ∀ i, 2 ≤ count i u))) ∨
    (Lsn.E ∈ u ∧ ((l = .R ∧ ∃ ω z, final P S u = mid ω z) ∨
      (l = .F ∧ ((∃ ω z, final P S u = mid ω z) ∨
        ∃ ω, ∃ z : Fin m → Fin 5 → Bool, final P S u = out ω (fun j => P j (z j)))))) := by
  obtain ⟨adm, hc, hE1, hR1, hF1⟩ := h
  by_cases hE : Lsn.E ∈ u
  · right
    refine ⟨hE, ?_⟩
    obtain ⟨u1, w, rfl, hu1⟩ := split_first Lsn.E hE
    have adm' : Admissible (u1 ++ Lsn.E :: (w ++ [l])) := by simpa using adm
    have h2 := adm'.1 u1 _ rfl
    have hR1' : Lsn.R ∉ u1 := by
      intro hm
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.R hm
      exact hu1 (List.mem_append_left _ (adm'.2.1 u' (w' ++ Lsn.E :: (w ++ [l])) (by simp)))
    have hF1' : Lsn.F ∉ u1 := by
      intro hm
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.F hm
      exact hu1 (List.mem_append_left _ (adm'.2.2 u' (w' ++ Lsn.E :: (w ++ [l])) (by simp)))
    have e1 := final_pre (P := P) (S := S) u1 hu1 hR1' hF1'
    have e2 : final P S (u1 ++ Lsn.E :: w) =
        w.foldl (fun g l => (net P S).step g l.lesson)
          (mid (fun i v => decide (xOf u1 i ≠ v)) (fun j k => xOf u1 (S j k))) := by
      unfold final at e1 ⊢
      rw [List.foldl_append, e1, List.foldl_cons]
      change List.foldl (fun g l => (net P S).step g l.lesson)
        ((net P S).step (pre S (fun i => count i u1) (xOf u1)) lessonE) w = _
      rw [step_E _ _ h2]
    rw [e2, run_mid]
    have cE : 1 ≤ (u1 ++ Lsn.E :: w).count Lsn.E := by simp; omega
    cases l with
    | pair i v =>
      exfalso
      have := hc i
      have h3 := h2 i
      simp only [count_append, count] at this
      simp at this
      omega
    | E =>
      exfalso
      simp only [List.count_append, List.count_singleton_self] at hE1 cE
      omega
    | R =>
      left
      refine ⟨rfl, ?_⟩
      by_cases hRw : Lsn.R ∈ w
      · exfalso
        have : 0 < (u1 ++ Lsn.E :: w).count Lsn.R := by
          rw [List.count_pos_iff]; simp [hRw]
        simp only [List.count_append, List.count_singleton_self] at hR1 this
        omega
      · simp only [hRw, ↓reduceIte]; exact ⟨_, _, rfl⟩
    | F =>
      right
      refine ⟨rfl, ?_⟩
      by_cases hRw : Lsn.R ∈ w
      · simp only [hRw, ↓reduceIte]; exact Or.inr ⟨_, _, rfl⟩
      · simp only [hRw, ↓reduceIte]; exact Or.inl ⟨_, _, rfl⟩
  · left
    have hR : Lsn.R ∉ u := fun hm => by
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.R hm
      exact hE (List.mem_append_left _ (adm.2.1 u' (w' ++ [l]) (by simp)))
    have hF : Lsn.F ∉ u := fun hm => by
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.F hm
      exact hE (List.mem_append_left _ (adm.2.2 u' (w' ++ [l]) (by simp)))
    refine ⟨hE, hF, final_pre u hE hR hF, ?_⟩
    cases l with
    | pair i v =>
      left
      refine ⟨i, v, rfl, ?_⟩
      have := hc i
      simp only [count_append, count] at this
      simp at this; omega
    | E => exact Or.inr ⟨rfl, adm.1 u [] rfl⟩
    | R => exact absurd (adm.2.1 u [] rfl) hE
    | F => exact absurd (adm.2.2 u [] rfl) hE


/-! ## Counts and pulsed sets of the lower cells -/

section Slots
variable {g : State (Port n m)} {L : Lesson (Line n)}

theorem kc_r (i : Fin n) (v : Bool) :
    kc (P := P) (S := S) g (.r i v) 0 = g (.rL i v) ∧ kc (P := P) (S := S) g (.r i v) 1 = g (.rC i v) ∧
      kc (P := P) (S := S) g (.r i v) 2 = g (.rW i v) :=
  ⟨kc_at (p := .rL i v) rfl, kc_at (p := .rC i v) rfl, kc_at (p := .rW i v) rfl⟩

theorem Tc_r (i : Fin n) (v : Bool) :
    ((0 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.r i v) ↔ lit i v ∈ L) ∧
    ((1 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.r i v) ↔ Line.c i ∈ L) ∧
    ((2 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.r i v) ↔ Line.w ∈ L) := by
  have h0 := mem_Tc_at (P := P) (S := S) (g := g) (L := L) (p := .rL i v) rfl
  have h1 := mem_Tc_at (P := P) (S := S) (g := g) (L := L) (p := .rC i v) rfl
  have h2 := mem_Tc_at (P := P) (S := S) (g := g) (L := L) (p := .rW i v) rfl
  simp only [slot, Port.src, Net.srcActive, decide_eq_true_eq] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

theorem kc_ua (j : Fin m) (y : Fin 32) (k : Fin 3) :
    kc (P := P) (S := S) g (.ua j y) k = g (.uaP j y k) :=
  kc_at (p := .uaP j y k) rfl

theorem Tc_ua (j : Fin m) (y : Fin 32) (k : Fin 3) :
    k ∈ Tc (P := P) (S := S) g L (.ua j y) ↔
      (net P S).fires g L (Kind.r (S j (pos2 k)) (!dec y (pos2 k))).idx = true := by
  exact mem_Tc_at (P := P) (S := S) (g := g) (L := L) (p := .uaP j y k) rfl

theorem kc_ub (j : Fin m) (y : Fin 32) :
    kc (P := P) (S := S) g (.ub j y) 0 = g (.ubP j y 0) ∧
      kc (P := P) (S := S) g (.ub j y) 1 = g (.ubP j y 1) ∧
      kc (P := P) (S := S) g (.ub j y) 2 = g (.ubU j y) :=
  ⟨kc_at (p := .ubP j y 0) rfl, kc_at (p := .ubP j y 1) rfl, kc_at (p := .ubU j y) rfl⟩

theorem Tc_ub (j : Fin m) (y : Fin 32) :
    ((0 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.ub j y) ↔
      (net P S).fires g L (Kind.r (S j 0) (!dec y 0)).idx = true) ∧
    ((1 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.ub j y) ↔
      (net P S).fires g L (Kind.r (S j 1) (!dec y 1)).idx = true) ∧
    ((2 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.ub j y) ↔
      (net P S).fires g L (Kind.ua j y).idx = true) := by
  have h0 := mem_Tc_at (P := P) (S := S) (g := g) (L := L) (p := .ubP j y 0) rfl
  have h1 := mem_Tc_at (P := P) (S := S) (g := g) (L := L) (p := .ubP j y 1) rfl
  have h2 := mem_Tc_at (P := P) (S := S) (g := g) (L := L) (p := .ubU j y) rfl
  simp only [slot, Port.src, Net.srcActive] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

theorem kc_d (j : Fin m) (y : Fin 32) :
    kc (P := P) (S := S) g (.d j y) 0 = g (.dP j y) ∧ kc (P := P) (S := S) g (.d j y) 1 = g (.dQ j y) ∧
      kc (P := P) (S := S) g (.d j y) 2 = 0 :=
  ⟨kc_at (p := .dP j y) rfl, kc_at (p := .dQ j y) rfl,
    kc_free (by intro p hp; cases p <;> simp_all [Port.kind, slot])⟩

theorem Tc_d (j : Fin m) (y : Fin 32) :
    ((0 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.d j y) ↔ Line.d ∈ L) ∧
    ((1 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.d j y) ↔
      (net P S).fires g L (Kind.ub j y).idx = true) ∧
    (2 : KernelR.Hybrid.Port) ∉ Tc (P := P) (S := S) g L (.d j y) := by
  have h0 := mem_Tc_at (P := P) (S := S) (g := g) (L := L) (p := .dP j y) rfl
  have h1 := mem_Tc_at (P := P) (S := S) (g := g) (L := L) (p := .dQ j y) rfl
  simp only [slot, Port.src, Net.srcActive, decide_eq_true_eq] at h0 h1
  exact ⟨h0, h1, not_mem_Tc_free (by intro p hp; cases p <;> simp_all [Port.kind, slot])⟩

end Slots

theorem sl_congr {b : Bool} {a a' : ℚ × ℚ} {g0 g1 : ℚ} (h : b = true → a = a') :
    sl b a g0 g1 = sl b a' g0 g1 := by
  cases b
  · rfl
  · rw [h rfl]

theorem batQ_congr {D : Design} {k0 k1 k2 : ℕ} {b0 b1 b2 : Bool} {a0 a1 a2 a0' a1' a2' : ℚ × ℚ}
    (h0 : b0 = true → a0 = a0') (h1 : b1 = true → a1 = a1') (h2 : b2 = true → a2 = a2') :
    batQ D k0 k1 k2 b0 b1 b2 a0 a1 a2 = batQ D k0 k1 k2 b0 b1 b2 a0' a1' a2' := by
  unfold batQ; rw [sl_congr h0, sl_congr h1, sl_congr h2]


/-! ## The table entries in closed form -/

section Views
variable {g : State (Port n m)}

theorem kcK (hb : ∀ p, g p ≤ 1) (κ : Kind n m) :
    ∀ q, kc (P := P) (S := S) g κ q ≤ (physDesign κ).K q :=
  fun q => (kc_le hb q).trans (physDesign_K κ q)

theorem raceL_eq (hb : ∀ p, g p ≤ 1) (L : Lesson (Line n)) (i : Fin n) (v : Bool) :
    raceL P S g L i v = raceC (g (.rL i v)) (g (.rC i v)) (g (.rW i v)) (decide (lit i v ∈ L))
      (decide (Line.c i ∈ L)) (decide (Line.w ∈ L)) := by
  obtain ⟨k0, k1, k2⟩ := kc_r (P := P) (S := S) (g := g) i v
  obtain ⟨t0, t1, t2⟩ := Tc_r (P := P) (S := S) (g := g) (L := L) i v
  unfold raceL fr bat raceC
  rw [fire_eq_rfB (physDesign_cap _) (physDesign_margin _) (kcK hb _)]
  simp only [k0, k1, k2, t0, t1, t2]
  rfl

theorem uaL_eq (hb : ∀ p, g p ≤ 1) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    uaL P S g L j y = look uaTab (batQ orPhys (g (.uaP j y 0)) (g (.uaP j y 1)) (g (.uaP j y 2))
      ((net P S).fires g L (Kind.r (S j (pos2 0)) (!dec y (pos2 0))).idx)
      ((net P S).fires g L (Kind.r (S j (pos2 1)) (!dec y (pos2 1))).idx)
      ((net P S).fires g L (Kind.r (S j (pos2 2)) (!dec y (pos2 2))).idx)
      (uaArr P S g L j y 0) (uaArr P S g L j y 1) (uaArr P S g L j y 2))
      (orPhys.rfB (g (.uaP j y 0)) (g (.uaP j y 1)) (g (.uaP j y 2))
        ((net P S).fires g L (Kind.r (S j (pos2 0)) (!dec y (pos2 0))).idx)
        ((net P S).fires g L (Kind.r (S j (pos2 1)) (!dec y (pos2 1))).idx)
        ((net P S).fires g L (Kind.r (S j (pos2 2)) (!dec y (pos2 2))).idx)) := by
  unfold uaL fr bat
  rw [fire_eq_rfB (physDesign_cap _) (physDesign_margin _) (kcK hb _)]
  simp only [kc_ua, Tc_ua, Bool.decide_eq_true]
  rfl

theorem ubL_eq (hb : ∀ p, g p ≤ 1) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    ubL P S g L j y = look ubTab (batQ orPhys (g (.ubP j y 0)) (g (.ubP j y 1)) (g (.ubU j y))
      ((net P S).fires g L (Kind.r (S j 0) (!dec y 0)).idx)
      ((net P S).fires g L (Kind.r (S j 1) (!dec y 1)).idx)
      ((net P S).fires g L (Kind.ua j y).idx)
      (sh (winL (raceL P S g L (S j 0) (!dec y 0))) (3 / 25))
      (sh (winL (raceL P S g L (S j 1) (!dec y 1))) (3 / 25))
      (sh (winL (uaL P S g L j y)) (1 / 50)))
      (orPhys.rfB (g (.ubP j y 0)) (g (.ubP j y 1)) (g (.ubU j y))
        ((net P S).fires g L (Kind.r (S j 0) (!dec y 0)).idx)
        ((net P S).fires g L (Kind.r (S j 1) (!dec y 1)).idx)
        ((net P S).fires g L (Kind.ua j y).idx)) := by
  obtain ⟨k0, k1, k2⟩ := kc_ub (P := P) (S := S) (g := g) j y
  obtain ⟨t0, t1, t2⟩ := Tc_ub (P := P) (S := S) (g := g) (L := L) j y
  unfold ubL fr bat
  rw [fire_eq_rfB (physDesign_cap _) (physDesign_margin _) (kcK hb _)]
  simp only [k0, k1, k2, t0, t1, t2, Bool.decide_eq_true]
  rfl

theorem dL_eq (hb : ∀ p, g p ≤ 1) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    lowL P S g L (.d j y) = look dTab (batQ unitDesign (g (.dP j y)) (g (.dQ j y)) 0
      (decide (Line.d ∈ L)) ((net P S).fires g L (Kind.ub j y).idx) false (43 / 50, 43 / 50)
      (sh (winL (ubL P S g L j y)) (1 / 50)) (0, 0))
      (unitDesign.rfB (g (.dP j y)) (g (.dQ j y)) 0 (decide (Line.d ∈ L))
        ((net P S).fires g L (Kind.ub j y).idx) false) := by
  obtain ⟨k0, k1, k2⟩ := kc_d (P := P) (S := S) (g := g) j y
  obtain ⟨t0, t1, t2⟩ := Tc_d (P := P) (S := S) (g := g) (L := L) j y
  unfold lowL lowB fr bat
  rw [fire_eq_rfB (physDesign_cap _) (physDesign_margin _) (kcK hb _)]
  simp only [k0, k1, k2, t0, t1, t2, Bool.decide_eq_true, decide_false]
  rfl

end Views


/-! ## Phase (a): a pair lesson before `E` -/

variable (S) in
/-- The source pattern of a pair lesson `(i0, v0)` at position `k` of output `j`, minterm `y`:
the race cell read there fires iff `S j k = i0` (and `i0` was presented once before); it is
then the cell of value `v0` or the other one. -/
def oP (cnt : Fin n → ℕ) (i0 : Fin n) (v0 : Bool) (j : Fin m) (y : Fin 32) (k : Fin 5) :
    Option Bool :=
  if S j k = i0 ∧ 1 ≤ cnt i0 then some (decide ((!dec y k) = v0)) else none

theorem pre_le_one (cnt : Fin n → ℕ) (x : Fin n → Bool) (p : Port n m) :
    (pre S cnt x : State (Port n m)) p ≤ 1 := by
  cases p <;> simp only [pre] <;> (try split_ifs) <;> omega

section PairPhase
variable {cnt : Fin n → ℕ} {x : Fin n → Bool} {i0 : Fin n} {v0 : Bool}

theorem fires_r_oP (hc : cnt i0 ≤ 1) (j : Fin m) (y : Fin 32) (k : Fin 5) :
    (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.r (S j k) (!dec y k)).idx =
      (oP S cnt i0 v0 j y k).isSome := by
  rw [fires_r_pre]; unfold oP
  by_cases h : S j k = i0
  · subst h; by_cases h1 : 1 ≤ cnt (S j k) <;> simp [h1]
  · simp [h]

theorem arr_oP (hc : cnt i0 ≤ 1) (j : Fin m) (y : Fin 32) (k : Fin 5) (d : ℚ)
    (h : (oP S cnt i0 v0 j y k).isSome = true) :
    sh (winL (raceL P S (pre S cnt x) (pairL i0 v0) (S j k) (!dec y k))) d =
      ow (decide (x i0 = v0)) d (oP S cnt i0 v0 j y k) := by
  unfold oP at h ⊢
  split_ifs at h ⊢ with e
  · obtain ⟨e1, e2⟩ := e
    have c1 : cnt i0 = 1 := by omega
    rw [raceL_eq (pre_le_one cnt x), e1]
    simp only [ow, raceWP, pre, c1, le_refl, true_and, lit_mem_pair, c_mem_pair, w_mem_pair,
      decide_true, decide_false, ↓reduceIte]
    congr 3
    cases hx : x i0 <;> cases hv : v0 <;> cases dec y k <;> simp_all
  · simp at h

theorem uaL_pair (hc : cnt i0 ≤ 1) (j : Fin m) (y : Fin 32) :
    uaL P S (pre S cnt x) (pairL i0 v0) j y = uaPC (decide (x i0 = v0)) (oP S cnt i0 v0 j y 2)
      (oP S cnt i0 v0 j y 3) (oP S cnt i0 v0 j y 4) := by
  rw [uaL_eq (pre_le_one cnt x)]
  have p0 : pos2 0 = 2 := rfl
  have p1 : pos2 1 = 3 := rfl
  have p2 : pos2 2 = 4 := rfl
  simp only [uaArr, p0, p1, p2, fires_r_oP hc]
  unfold uaPC
  have e : ∀ k : Fin 3, (pre S cnt x : State (Port n m)) (.uaP j y k) = 0 := fun _ => rfl
  simp only [e]
  rw [batQ_congr (arr_oP hc j y _ _) (arr_oP hc j y _ _) (arr_oP hc j y _ _)]

theorem fires_ua_oP (hc : cnt i0 ≤ 1) (j : Fin m) (y : Fin 32) :
    (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.ua j y).idx =
      ((oP S cnt i0 v0 j y 2).isSome || (oP S cnt i0 v0 j y 3).isSome ||
        (oP S cnt i0 v0 j y 4).isSome) := by
  rw [Bool.eq_iff_iff, fires_ua]
  simp only [fires_r_oP hc, Bool.or_eq_true]
  constructor
  · rintro ⟨k, hk⟩; fin_cases k <;> simp_all [pos2]
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem ubL_pair (hc : cnt i0 ≤ 1) (j : Fin m) (y : Fin 32) :
    ubL P S (pre S cnt x) (pairL i0 v0) j y = ubPC (decide (x i0 = v0)) (oP S cnt i0 v0 j y 0)
      (oP S cnt i0 v0 j y 1) (oP S cnt i0 v0 j y 2) (oP S cnt i0 v0 j y 3)
      (oP S cnt i0 v0 j y 4) := by
  rw [ubL_eq (pre_le_one cnt x), uaL_pair hc, fires_ua_oP hc]
  simp only [fires_r_oP hc]
  unfold ubPC
  have e0 : (pre S cnt x : State (Port n m)) (.ubP j y 0) = 0 := rfl
  have e1 : (pre S cnt x : State (Port n m)) (.ubP j y 1) = 0 := rfl
  have e2 : (pre S cnt x : State (Port n m)) (.ubU j y) = 0 := rfl
  rw [e0, e1, e2, batQ_congr (arr_oP hc j y _ _) (arr_oP hc j y _ _) (fun _ => rfl)]

theorem fires_ub_oP (hc : cnt i0 ≤ 1) (j : Fin m) (y : Fin 32) :
    (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.ub j y).idx =
      ((oP S cnt i0 v0 j y 0).isSome || (oP S cnt i0 v0 j y 1).isSome ||
        (oP S cnt i0 v0 j y 2).isSome || (oP S cnt i0 v0 j y 3).isSome ||
        (oP S cnt i0 v0 j y 4).isSome) := by
  rw [Bool.eq_iff_iff, fires_U]
  simp only [fires_r_oP hc, Bool.or_eq_true]
  constructor
  · rintro ⟨k, hk⟩; fin_cases k <;> simp_all
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩

theorem dL_pair (hc : cnt i0 ≤ 1) (j : Fin m) (y : Fin 32) :
    lowL P S (pre S cnt x) (pairL i0 v0) (.d j y) = dPC (decide (x i0 = v0))
      (oP S cnt i0 v0 j y 0) (oP S cnt i0 v0 j y 1) (oP S cnt i0 v0 j y 2) (oP S cnt i0 v0 j y 3)
      (oP S cnt i0 v0 j y 4) (if ∃ k, 2 ≤ cnt (S j k) then 1 else 0) := by
  rw [dL_eq (pre_le_one cnt x), ubL_pair hc, fires_ub_oP hc]
  unfold dPC
  have e0 : (pre S cnt x : State (Port n m)) (.dP j y) = 0 := rfl
  have e1 : (pre S cnt x : State (Port n m)) (.dQ j y) =
      if ∃ k, 2 ≤ cnt (S j k) then 1 else 0 := rfl
  rw [e0, e1]
  simp only [d_mem_pair, decide_false]
  rw [batQ_congr (a0' := (0, 0)) (fun h => absurd h (by decide)) (fun _ => rfl) (fun _ => rfl)]

end PairPhase


theorem batQ_off0 (D : Design) (k0 k1 k2 : ℕ) (b1 b2 : Bool) (a0 a1 a2 : ℚ × ℚ) :
    batQ D k0 k1 k2 false b1 b2 a0 a1 a2 = batQ D 0 k1 k2 false b1 b2 (0, 0) a1 a2 := rfl

theorem rfB_off0 (D : Design) (k0 k1 k2 : ℕ) (b1 b2 : Bool) :
    D.rfB k0 k1 k2 false b1 b2 = D.rfB 0 k1 k2 false b1 b2 := rfl

/-! ## Phase (c): `E` after two presentations of every pair -/

variable (S) in
/-- Under `E`, the race cell read at position `k` of output `j`, minterm `y`, fires iff
`x (S j k) = ¬ y_k`. -/
def bE (x : Fin n → Bool) (j : Fin m) (y : Fin 32) (k : Fin 5) : Bool := decide (x (S j k) = !dec y k)

section EPhase
variable {cnt : Fin n → ℕ} {x : Fin n → Bool}

theorem fires_r_bE (h2 : ∀ i, 2 ≤ cnt i) (j : Fin m) (y : Fin 32) (k : Fin 5) :
    (net P S).fires (pre S cnt x) lessonE (Kind.r (S j k) (!dec y k)).idx = bE S x j y k := by
  have h1 : 1 ≤ cnt (S j k) := by have := h2 (S j k); omega
  rw [Bool.eq_iff_iff, fires_r]
  simp only [pre, bE, h1, lit_mem_E, c_mem_E, w_mem_E, true_and, false_and, or_false, true_and,
    lt_self_iff_false, decide_eq_true_eq]
  split_ifs with h <;> simp [h]

theorem arr_E (h2 : ∀ i, 2 ≤ cnt i) (j : Fin m) (y : Fin 32) (k : Fin 5) (d : ℚ)
    (h : bE S x j y k = true) :
    sh (winL (raceL P S (pre S cnt x) lessonE (S j k) (!dec y k))) d = sh Ew d := by
  have h1 : 1 ≤ cnt (S j k) := by have := h2 (S j k); omega
  simp only [bE, decide_eq_true_eq] at h
  rw [raceL_eq (pre_le_one cnt x)]
  simp [pre, h1, h, Ew]

theorem uaL_E (h2 : ∀ i, 2 ≤ cnt i) (j : Fin m) (y : Fin 32) :
    uaL P S (pre S cnt x) lessonE j y = uaWC Ew (bE S x j y 2) (bE S x j y 3) (bE S x j y 4) := by
  rw [uaL_eq (pre_le_one cnt x)]
  have p0 : pos2 0 = 2 := rfl
  have p1 : pos2 1 = 3 := rfl
  have p2 : pos2 2 = 4 := rfl
  simp only [uaArr, p0, p1, p2, fires_r_bE h2]
  unfold uaWC
  have e : ∀ k : Fin 3, (pre S cnt x : State (Port n m)) (.uaP j y k) = 0 := fun _ => rfl
  simp only [e]
  rw [batQ_congr (arr_E h2 j y _ _) (arr_E h2 j y _ _) (arr_E h2 j y _ _)]

theorem fires_ua_bE (h2 : ∀ i, 2 ≤ cnt i) (j : Fin m) (y : Fin 32) :
    (net P S).fires (pre S cnt x) lessonE (Kind.ua j y).idx =
      (bE S x j y 2 || bE S x j y 3 || bE S x j y 4) := by
  rw [Bool.eq_iff_iff, fires_ua]
  simp only [fires_r_bE h2, Bool.or_eq_true]
  constructor
  · rintro ⟨k, hk⟩; fin_cases k <;> simp_all [pos2]
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem ubL_E (h2 : ∀ i, 2 ≤ cnt i) (j : Fin m) (y : Fin 32) :
    ubL P S (pre S cnt x) lessonE j y =
      ubWC Ew (bE S x j y 0) (bE S x j y 1) (bE S x j y 2) (bE S x j y 3) (bE S x j y 4) := by
  rw [ubL_eq (pre_le_one cnt x), uaL_E h2, fires_ua_bE h2]
  simp only [fires_r_bE h2]
  unfold ubWC
  have e0 : (pre S cnt x : State (Port n m)) (.ubP j y 0) = 0 := rfl
  have e1 : (pre S cnt x : State (Port n m)) (.ubP j y 1) = 0 := rfl
  have e2 : (pre S cnt x : State (Port n m)) (.ubU j y) = 0 := rfl
  rw [e0, e1, e2, batQ_congr (arr_E h2 j y _ _) (arr_E h2 j y _ _) (fun _ => rfl)]

theorem fires_ub_bE (h2 : ∀ i, 2 ≤ cnt i) (j : Fin m) (y : Fin 32) :
    (net P S).fires (pre S cnt x) lessonE (Kind.ub j y).idx =
      (bE S x j y 0 || bE S x j y 1 || bE S x j y 2 || bE S x j y 3 || bE S x j y 4) := by
  rw [Bool.eq_iff_iff, fires_U]
  simp only [fires_r_bE h2, Bool.or_eq_true]
  constructor
  · rintro ⟨k, hk⟩; fin_cases k <;> simp_all
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩

theorem dL_E (h2 : ∀ i, 2 ≤ cnt i) (j : Fin m) (y : Fin 32) :
    lowL P S (pre S cnt x) lessonE (.d j y) =
      dEC (bE S x j y 0) (bE S x j y 1) (bE S x j y 2) (bE S x j y 3) (bE S x j y 4) := by
  rw [dL_eq (pre_le_one cnt x), ubL_E h2, fires_ub_bE h2]
  unfold dEC
  have e0 : (pre S cnt x : State (Port n m)) (.dP j y) = 0 := rfl
  have e1 : (pre S cnt x : State (Port n m)) (.dQ j y) = 1 := by
    have : ∃ k, 2 ≤ cnt (S j k) := ⟨0, h2 _⟩
    simp [pre, this]
  rw [e0, e1]
  simp only [d_mem_E, decide_true]

end EPhase

/-! ## Phases (d), (e): `F` and `R` after `E` -/

/-- The facts on a state after `E` that the lower cells read. -/
structure AfterE (g : State (Port n m)) (ω : Fin n → Bool → Bool) : Prop where
  rL : ∀ i v, g (.rL i v) = 1
  rC : ∀ i v, g (.rC i v) = 1
  rW : ∀ i v, g (.rW i v) = if ω i v then 1 else 0
  ua : ∀ j y k, g (.uaP j y k) = 0
  ubP : ∀ j y k, g (.ubP j y k) = 0
  ubU : ∀ j y, g (.ubU j y) = 0
  dQ : ∀ j y, g (.dQ j y) = 1
  le : ∀ p, g p ≤ 1

theorem afterE_mid (ω : Fin n → Bool → Bool) (z : Fin m → Fin 5 → Bool) :
    AfterE (mid ω z : State (Port n m)) ω :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun p => by cases p <;> simp only [mid] <;> (try split_ifs) <;> omega⟩

theorem afterE_out (ω : Fin n → Bool → Bool) (y : Fin m → Bool) :
    AfterE (out ω y : State (Port n m)) ω :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun p => by cases p <;> simp only [out] <;> (try split_ifs) <;> omega⟩

variable (S) in
/-- Under `F`, the race cell read at position `k` of output `j`, minterm `y`, fires iff its `rW`
port is filled. -/
def bF (ω : Fin n → Bool → Bool) (j : Fin m) (y : Fin 32) (k : Fin 5) : Bool := ω (S j k) (!dec y k)

section FPhase
variable {g : State (Port n m)} {ω : Fin n → Bool → Bool}

theorem fires_r_bF (hg : AfterE g ω) (j : Fin m) (y : Fin 32) (k : Fin 5) :
    (net P S).fires g lessonF (Kind.r (S j k) (!dec y k)).idx = bF S ω j y k := by
  rw [Bool.eq_iff_iff, fires_r]
  simp only [lit_mem_F, c_mem_F, w_mem_F, false_and, true_and, false_or, hg.rW, bF]
  split_ifs with h <;> simp [h]

theorem arr_F (hg : AfterE g ω) (j : Fin m) (y : Fin 32) (k : Fin 5) (d : ℚ)
    (h : bF S ω j y k = true) :
    sh (winL (raceL P S g lessonF (S j k) (!dec y k))) d = sh Fw d := by
  simp only [bF] at h
  rw [raceL_eq hg.le]
  simp [hg.rL, hg.rC, hg.rW, h, Fw]

theorem uaL_F (hg : AfterE g ω) (j : Fin m) (y : Fin 32) :
    uaL P S g lessonF j y = uaWC Fw (bF S ω j y 2) (bF S ω j y 3) (bF S ω j y 4) := by
  rw [uaL_eq hg.le]
  have p0 : pos2 0 = 2 := rfl
  have p1 : pos2 1 = 3 := rfl
  have p2 : pos2 2 = 4 := rfl
  simp only [uaArr, p0, p1, p2, fires_r_bF hg, hg.ua]
  unfold uaWC
  rw [batQ_congr (arr_F hg j y _ _) (arr_F hg j y _ _) (arr_F hg j y _ _)]

theorem fires_ua_bF (hg : AfterE g ω) (j : Fin m) (y : Fin 32) :
    (net P S).fires g lessonF (Kind.ua j y).idx = (bF S ω j y 2 || bF S ω j y 3 || bF S ω j y 4) := by
  rw [Bool.eq_iff_iff, fires_ua]
  simp only [fires_r_bF hg, Bool.or_eq_true]
  constructor
  · rintro ⟨k, hk⟩; fin_cases k <;> simp_all [pos2]
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem ubL_F (hg : AfterE g ω) (j : Fin m) (y : Fin 32) :
    ubL P S g lessonF j y =
      ubWC Fw (bF S ω j y 0) (bF S ω j y 1) (bF S ω j y 2) (bF S ω j y 3) (bF S ω j y 4) := by
  rw [ubL_eq hg.le, uaL_F hg, fires_ua_bF hg]
  simp only [fires_r_bF hg, hg.ubP, hg.ubU]
  unfold ubWC
  rw [batQ_congr (arr_F hg j y _ _) (arr_F hg j y _ _) (fun _ => rfl)]

theorem fires_ub_bF (hg : AfterE g ω) (j : Fin m) (y : Fin 32) :
    (net P S).fires g lessonF (Kind.ub j y).idx =
      (bF S ω j y 0 || bF S ω j y 1 || bF S ω j y 2 || bF S ω j y 3 || bF S ω j y 4) := by
  rw [Bool.eq_iff_iff, fires_U]
  simp only [fires_r_bF hg, Bool.or_eq_true]
  constructor
  · rintro ⟨k, hk⟩; fin_cases k <;> simp_all
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩

theorem dL_F (hg : AfterE g ω) (j : Fin m) (y : Fin 32) :
    lowL P S g lessonF (.d j y) =
      dFC (bF S ω j y 0) (bF S ω j y 1) (bF S ω j y 2) (bF S ω j y 3) (bF S ω j y 4) := by
  rw [dL_eq hg.le, ubL_F hg, fires_ub_bF hg]
  unfold dFC
  simp only [d_mem_F, decide_false, hg.dQ]
  rw [batQ_off0, rfB_off0]

theorem fires_ua_lR (j : Fin m) (y : Fin 32) :
    (net P S).fires g lessonR (Kind.ua j y).idx = false := by
  rw [Bool.eq_false_iff]; intro h
  obtain ⟨k, hk⟩ := (fires_ua _ _ j y).1 h
  rw [fires_r_R] at hk; exact Bool.false_ne_true hk

theorem uaL_R (hg : AfterE g ω) (j : Fin m) (y : Fin 32) :
    uaL P S g lessonR j y = uaWC Ew false false false := by
  rw [uaL_eq hg.le]
  simp only [fires_r_R, hg.ua]
  unfold uaWC
  have v : false = true → False := by decide
  rw [batQ_congr (a0' := sh Ew (1 / 50)) (a1' := sh Ew (1 / 50)) (a2' := sh Ew (1 / 50))
    (fun h => (v h).elim) (fun h => (v h).elim) (fun h => (v h).elim)]

theorem ubL_R (hg : AfterE g ω) (j : Fin m) (y : Fin 32) :
    ubL P S g lessonR j y = ubWC Ew false false false false false := by
  rw [ubL_eq hg.le]
  simp only [fires_r_R, fires_ua_lR, hg.ubP, hg.ubU]
  unfold ubWC
  have v : false = true → False := by decide
  rw [batQ_congr (a0' := sh Ew (3 / 25)) (a1' := sh Ew (3 / 25))
    (a2' := sh (winL (uaWC Ew false false false)) (1 / 50))
    (fun h => (v h).elim) (fun h => (v h).elim) (fun h => (v h).elim)]
  rfl

theorem dL_R (hg : AfterE g ω) (j : Fin m) (y : Fin 32) :
    lowL P S g lessonR (.d j y) = dRC (g (.dP j y)) := by
  rw [dL_eq hg.le]
  simp only [fires_U_R, hg.dQ, d_mem_R, decide_true]
  rfl

end FPhase


/-! ## Every lower cell finds its batch in its table -/

theorem look_spec {tab : List LCert} {B : Batch} {f : Bool} {c : LCert}
    (h : look tab B f = some c) : c ∈ tab ∧ c.B = B ∧ c.f = f := by
  unfold look at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, beqB_iff.1 hp.1, hp.2⟩

theorem fnd_spec {o : Option LCert} {lam : ℚ} (h : fnd o lam = true) :
    ∃ c, o = some c ∧ c.Λ ≤ lam := by
  cases o with
  | none => simp [fnd] at h
  | some c => exact ⟨c, rfl, by simpa [fnd] using h⟩

theorem tabOf_ok (κ : Kind n m) : ∀ c ∈ tabOf κ, c.ok = true := by
  cases κ <;> simp only [tabOf]
  · exact List.all_eq_true.1 raceTab_ok
  · exact List.all_eq_true.1 uaTab_ok
  · exact List.all_eq_true.1 ubTab_ok
  · exact List.all_eq_true.1 dTab_ok
  all_goals intro c h; simp at h

theorem tabOf_win (κ : Kind n m) : ∀ c ∈ tabOf κ, 0 ≤ c.W0 ∧ c.W1 ≤ 5 := by
  have h := List.all_eq_true.1 tab_win
  intro c hc
  have : c ∈ raceTab ++ uaTab ++ ubTab ++ dTab := by
    cases κ <;> simp only [tabOf] at hc
    · simp [hc]
    · simp [hc]
    · simp [hc]
    · simp [hc]
    · exact absurd hc List.not_mem_nil
    · exact absurd hc List.not_mem_nil
  have := h c this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- The budget potential of a lower cell: for `U(j,y)`, the positions of output `j` whose pair has
had its two presentations, plus three for each of `E` and `F`; for the others, three per lesson. -/
def potL (S : Fin m → Fin 5 → Fin n) (u : List (Lsn n)) : Kind n m → ℕ
  | .ub j _ => (univ.filter fun k : Fin 5 => 2 ≤ count (S j k) u).card + 3 * u.count Lsn.E +
      3 * u.count Lsn.F
  | _ => 3 * u.length

theorem card_three_le {S : Fin m → Fin 5 → Fin n} {u : List (Lsn n)} {j : Fin m} {i : Fin n}
    (hu : count i u = 1) (k : Fin 5) (hk : 2 ≤ k.val) (h0 : S j 0 = i) (h1 : S j 1 = i)
    (h2 : S j k = i) : (univ.filter fun k : Fin 5 => 2 ≤ count (S j k) u).card ≤ 2 := by
  have sub : (univ.filter fun k : Fin 5 => 2 ≤ count (S j k) u) ⊆
      univ.filter fun k' : Fin 5 => k' ≠ 0 ∧ k' ≠ 1 ∧ k' ≠ k := by
    intro k' hk'
    simp only [mem_filter, mem_univ, true_and] at hk' ⊢
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;> simp_all
  refine (card_le_card sub).trans ?_
  have : k = 2 ∨ k = 3 ∨ k = 4 := by
    rcases k with ⟨k, hk5⟩; simp only [Fin.ext_iff]; simp at hk ⊢; omega
  rcases this with rfl | rfl | rfl <;> decide

/-- **Every lower cell of every lesson of the bounded interface finds its batch in its table**,
with an allowance `≤ 3/10`, or `≤ 1` for a `U` cell whose budget potential is at most `2`. -/
theorem lower_found {u : List (Lsn n)} {l : Lsn n} (h : AdmissibleB (u ++ [l])) (κ : Kind n m)
    (hκ : isLow κ = true) :
    ∃ c, lowL P S (final P S u) l.lesson κ = some c ∧
      (c.Λ ≤ 3 / 10 ∨ (c.Λ ≤ 1 ∧ potL S u κ ≤ 2)) := by
  have hb := final_le_one (P := P) (S := S) u
  have lt : ∀ p, final P S u p < 2 := fun p => Nat.lt_succ_of_le (hb p)
  cases κ with
  | r i v =>
    obtain ⟨c, hc, hΛ⟩ := fnd_spec (race_found ⟨_, lt (.rL i v)⟩ ⟨_, lt (.rC i v)⟩
      ⟨_, lt (.rW i v)⟩ (decide (lit i v ∈ l.lesson)) (decide (Line.c i ∈ l.lesson))
      (decide (Line.w ∈ l.lesson)))
    refine ⟨c, ?_, Or.inl (hΛ.trans (by norm_num))⟩
    rw [lowL_r, raceL_eq hb]; exact hc
  | t => simp [isLow] at hκ
  | o => simp [isLow] at hκ
  | ua j y =>
    rw [lowL_ua]
    rcases phaseB h with ⟨-, -, hg, ⟨i, v, rfl, hc⟩ | ⟨rfl, h2⟩⟩ | ⟨-, ⟨rfl, ω, z, hg⟩ | ⟨rfl, hm⟩⟩
    · rw [hg]; simp only [Lsn.lesson]; rw [uaL_pair hc]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (ua_pair_found _ _ _ _); exact ⟨c, e, Or.inl hΛ⟩
    · rw [hg]; simp only [Lsn.lesson]; rw [uaL_E h2]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (ua_w_found _ _ _).1; exact ⟨c, e, Or.inl hΛ⟩
    · rw [hg]; simp only [Lsn.lesson]; rw [uaL_R (afterE_mid ω z)]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (ua_w_found _ _ _).1; exact ⟨c, e, Or.inl hΛ⟩
    · have hA : ∃ ω, AfterE (final P S u) ω := by
        rcases hm with ⟨ω, z, hg⟩ | ⟨ω, z, hg⟩
        · exact ⟨ω, hg ▸ afterE_mid ω z⟩
        · exact ⟨ω, hg ▸ afterE_out ω _⟩
      obtain ⟨ω, hA⟩ := hA
      simp only [Lsn.lesson]; rw [uaL_F hA]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (ua_w_found _ _ _).2; exact ⟨c, e, Or.inl hΛ⟩
  | ub j y =>
    rw [lowL_ub]
    rcases phaseB h with ⟨hE, hF, hg, ⟨i, v, rfl, hc⟩ | ⟨rfl, h2⟩⟩ | ⟨-, ⟨rfl, ω, z, hg⟩ | ⟨rfl, hm⟩⟩
    · rw [hg]; simp only [Lsn.lesson]; rw [ubL_pair hc]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (ub_pair_found _ _ _ _ _ _)
      refine ⟨c, e, ?_⟩
      split_ifs at hΛ with hthree
      · right
        refine ⟨hΛ, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, oP, Option.isSome_ite] at hthree
        obtain ⟨⟨⟨h0, c0⟩, ⟨h1, -⟩⟩, h234⟩ := hthree
        have cu : count i u = 1 := by omega
        have e0 : u.count Lsn.E = 0 := List.count_eq_zero.2 hE
        have f0 : u.count Lsn.F = 0 := List.count_eq_zero.2 hF
        simp only [potL, e0, f0, mul_zero, add_zero]
        rcases h234 with ((⟨h2, -⟩ | ⟨h2, -⟩) | ⟨h2, -⟩)
        · exact card_three_le cu 2 (by decide) h0 h1 h2
        · exact card_three_le cu 3 (by decide) h0 h1 h2
        · exact card_three_le cu 4 (by decide) h0 h1 h2
      · exact Or.inl hΛ
    · rw [hg]; simp only [Lsn.lesson]; rw [ubL_E h2]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (ub_w_found _ _ _ _ _).1; exact ⟨c, e, Or.inl hΛ⟩
    · rw [hg]; simp only [Lsn.lesson]; rw [ubL_R (afterE_mid ω z)]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (ub_w_found _ _ _ _ _).1; exact ⟨c, e, Or.inl hΛ⟩
    · have hA : ∃ ω, AfterE (final P S u) ω := by
        rcases hm with ⟨ω, z, hg⟩ | ⟨ω, z, hg⟩
        · exact ⟨ω, hg ▸ afterE_mid ω z⟩
        · exact ⟨ω, hg ▸ afterE_out ω _⟩
      obtain ⟨ω, hA⟩ := hA
      simp only [Lsn.lesson]; rw [ubL_F hA]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (ub_w_found _ _ _ _ _).2; exact ⟨c, e, Or.inl hΛ⟩
  | d j y =>
    rcases phaseB h with ⟨-, -, hg, ⟨i, v, rfl, hc⟩ | ⟨rfl, h2⟩⟩ | ⟨-, ⟨rfl, ω, z, hg⟩ | ⟨rfl, hm⟩⟩
    · rw [hg]; simp only [Lsn.lesson]; rw [dL_pair hc]
      have hq : (if ∃ k, 2 ≤ count (S j k) u then 1 else 0) < 2 := by split_ifs <;> omega
      obtain ⟨c, e, hΛ⟩ := fnd_spec (d_pair_found (decide (xOf u i = v)) _ _ _ _ _ ⟨_, hq⟩)
      exact ⟨c, e, Or.inl hΛ⟩
    · rw [hg]; simp only [Lsn.lesson]; rw [dL_E h2]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (d_e_found _ _ _ _ _); exact ⟨c, e, Or.inl hΛ⟩
    · simp only [Lsn.lesson]; 
      rw [dL_R (hg ▸ afterE_mid ω z)]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (d_r_found ⟨_, lt (.dP j y)⟩); exact ⟨c, e, Or.inl hΛ⟩
    · have hA : ∃ ω, AfterE (final P S u) ω := by
        rcases hm with ⟨ω, z, hg⟩ | ⟨ω, z, hg⟩
        · exact ⟨ω, hg ▸ afterE_mid ω z⟩
        · exact ⟨ω, hg ▸ afterE_out ω _⟩
      obtain ⟨ω, hA⟩ := hA
      simp only [Lsn.lesson]; rw [dL_F hA]
      obtain ⟨c, e, hΛ⟩ := fnd_spec (d_f_found _ _ _ _ _); exact ⟨c, e, Or.inl hΛ⟩


/-! ## The recovery budget of the lower cells -/

/-- The number of pulsed slots of a batch. -/
def onCount (B : Batch) : ℕ :=
  (if (B 0).on then 1 else 0) + (if (B 1).on then 1 else 0) + (if (B 2).on then 1 else 0)

theorem planNL_le_on (B : Batch) (pl : Plan) : planNL B pl ≤ onCount B := by
  cases pl with
  | skew p0 lead hi T =>
    simp only [planNL, nlOf, onCount]
    split_ifs <;> simp_all
  | same => simp [planNL]
  | single => simp [planNL]

theorem onCount_le_card : ∀ o : Fin 5 → Bool,
    (if o 0 then 1 else 0) + (if o 1 then 1 else 0) + (if (o 2 || o 3 || o 4) then 1 else 0) ≤
      (univ.filter fun k => o k = true).card := by decide

theorem count_le_append (i : Fin n) (u : List (Lsn n)) (l : Lsn n) :
    count i u ≤ count i (u ++ [l]) := by
  rw [count_append]; omega

theorem card_mono (j : Fin m) (u : List (Lsn n)) (l : Lsn n) :
    (univ.filter fun k : Fin 5 => 2 ≤ count (S j k) u).card ≤
      (univ.filter fun k : Fin 5 => 2 ≤ count (S j k) (u ++ [l])).card :=
  card_le_card fun k hk => by
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact hk.trans (count_le_append _ _ _)

theorem onCount_lowB_ub (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    onCount (lowB P S g L (.ub j y)) =
      (if (net P S).fires g L (Kind.r (S j 0) (!dec y 0)).idx then 1 else 0) +
      (if (net P S).fires g L (Kind.r (S j 1) (!dec y 1)).idx then 1 else 0) +
      (if (net P S).fires g L (Kind.ua j y).idx then 1 else 0) := by
  obtain ⟨t0, t1, t2⟩ := Tc_ub (P := P) (S := S) (g := g) (L := L) j y
  have b0 : (lowB P S g L (.ub j y) 0).on = true ↔ _ := bat_on_iff 0
  have b1 : (lowB P S g L (.ub j y) 1).on = true ↔ _ := bat_on_iff 1
  have b2 : (lowB P S g L (.ub j y) 2).on = true ↔ _ := bat_on_iff 2
  rw [t0] at b0; rw [t1] at b1; rw [t2] at b2
  unfold onCount
  congr 1; congr 1
  · by_cases h : (net P S).fires g L (Kind.r (S j 0) (!dec y 0)).idx = true <;> simp_all
  · by_cases h : (net P S).fires g L (Kind.r (S j 1) (!dec y 1)).idx = true <;> simp_all
  · by_cases h : (net P S).fires g L (Kind.ua j y).idx = true <;> simp_all

/-- **The budget potential pays for the declared late pulses** of every lower cell. -/
theorem pot_step {u : List (Lsn n)} {l : Lsn n} (h : AdmissibleB (u ++ [l])) (κ : Kind n m)
    (hκ : isLow κ = true) (pl : Plan) :
    potL S u κ + planNL (lowB P S (final P S u) l.lesson κ) pl ≤ potL S (u ++ [l]) κ := by
  have h3 := planNL_le (lowB P S (final P S u) l.lesson κ) pl
  cases κ with
  | t => simp [isLow] at hκ
  | o => simp [isLow] at hκ
  | r => simp only [potL, List.length_append, List.length_singleton]; omega
  | ua => simp only [potL, List.length_append, List.length_singleton]; omega
  | d => simp only [potL, List.length_append, List.length_singleton]; omega
  | ub j y =>
    have hc := card_mono (S := S) j u l
    have hon := planNL_le_on (lowB P S (final P S u) l.lesson (.ub j y)) pl
    rw [onCount_lowB_ub] at hon
    simp only [potL, List.count_append]
    rcases phaseB h with ⟨-, -, hg, ⟨i, v, rfl, hci⟩ | ⟨rfl, -⟩⟩ | ⟨-, ⟨rfl, ω, z, hg⟩ | ⟨rfl, -⟩⟩
    · simp only [Lsn.lesson] at hon ⊢
      have f0 : (net P S).fires (final P S u) (pairL i v) (Kind.r (S j 0) (!dec y 0)).idx =
          (oP S (fun i => count i u) i v j y 0).isSome := by rw [hg]; exact fires_r_oP hci j y 0
      have f1 : (net P S).fires (final P S u) (pairL i v) (Kind.r (S j 1) (!dec y 1)).idx =
          (oP S (fun i => count i u) i v j y 1).isSome := by rw [hg]; exact fires_r_oP hci j y 1
      have f2 : (net P S).fires (final P S u) (pairL i v) (Kind.ua j y).idx =
          ((oP S (fun i => count i u) i v j y 2).isSome ||
            (oP S (fun i => count i u) i v j y 3).isSome ||
            (oP S (fun i => count i u) i v j y 4).isSome) := by rw [hg]; exact fires_ua_oP hci j y
      simp only [f0, f1, f2] at hon
      have hk := onCount_le_card (fun k => (oP S (fun i => count i u) i v j y k).isSome)
      have sub : (univ.filter fun k : Fin 5 => 2 ≤ count (S j k) u) ∪
          (univ.filter fun k => (oP S (fun i => count i u) i v j y k).isSome = true) ⊆
          univ.filter fun k : Fin 5 => 2 ≤ count (S j k) (u ++ [Lsn.pair i v]) := by
        intro k hk
        simp only [mem_union, mem_filter, mem_univ, true_and] at hk ⊢
        rcases hk with hk | hk
        · exact hk.trans (count_le_append _ _ _)
        · simp only [oP, Option.isSome_ite] at hk
          obtain ⟨e, c1⟩ := hk
          rw [count_append, e]; simp [count]; omega
      have dis : Disjoint (univ.filter fun k : Fin 5 => 2 ≤ count (S j k) u)
          (univ.filter fun k => (oP S (fun i => count i u) i v j y k).isSome = true) := by
        rw [disjoint_filter]
        intro k _ hk h'
        simp only [oP, Option.isSome_ite] at h'
        rw [h'.1] at hk; omega
      have := card_le_card sub
      rw [card_union_of_disjoint dis] at this
      simp only [List.count_cons, List.count_nil, reduceCtorEq, beq_iff_eq, ite_false, add_zero]
      omega
    · simp only [List.count_singleton_self]
      simp only [List.count_cons, List.count_nil, reduceCtorEq, beq_iff_eq, ite_false]
      omega
    · have hon' : planNL (lowB P S (final P S u) (Lsn.R : Lsn n).lesson (.ub j y)) pl = 0 := by
        have := hon
        simp only [Lsn.lesson, fires_r_R, fires_ua_lR, Bool.false_eq_true, ↓reduceIte,
          add_zero] at this
        exact Nat.le_zero.1 this
      simp only [List.count_cons, List.count_nil, reduceCtorEq, beq_iff_eq, ite_false]
      omega
    · simp only [List.count_singleton_self]
      simp only [List.count_cons, List.count_nil, reduceCtorEq, beq_iff_eq, ite_false]
      omega

theorem lam_ge_one {b : ℝ} (h0 : 0 ≤ b) (h : b ≤ 7 / 25) : 1 ≤ lamOf b ∧ 1 ≤ lamW b := by
  unfold lamOf lamW
  rw [min_eq_right (by linarith : b + 1 / 5 ≤ (11 / 10 : ℝ)),
    min_eq_right (by linarith : b + 3 / 10 ≤ (11 / 10 : ℝ))]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; nlinarith
  · rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; nlinarith


/-! ## The network certificate from the upper cells alone -/

variable (P S) in
/-- **The certificate**: the lower cells' batch, plan and allowance from their table entries, the
others from `Cu`. -/
noncomputable def mergeC (Cu : List (Lsn n) → Lsn n → Kind n m → Batch × Plan × ℚ) :
    List (Lsn n) → Lsn n → Kind n m → Batch × Plan × ℚ := fun u l κ =>
  if isLow κ then
    (lowB P S (final P S u) l.lesson κ,
      ((lowL P S (final P S u) l.lesson κ).map LCert.pl).getD (.same 0 0 0),
      ((lowL P S (final P S u) l.lesson κ).map LCert.Λ).getD 0)
  else Cu u l κ

variable (S) in
/-- **The recovery budget**: `2/25` plus a tenth of the potential for the lower cells, `Bdu` for
the others. -/
noncomputable def mergeBd (Bdu : List (Lsn n) → Kind n m → ℝ) : List (Lsn n) → Kind n m → ℝ :=
  fun u κ => if isLow κ then 2 / 25 + (potL S u κ : ℝ) / 10 else Bdu u κ

variable (P S) in
/-- **What remains: the certificate of the tree nodes and readouts.** The conditions of
`NetCertB` on the bounded interface, for the cells that are not lower cells (tree nodes `T` and
readouts `O`), with the lower cells' windows of `mergeWQ` as their sources' windows. -/
def UpperCert (dev : Device n m) (WQu : WinQ n m)
    (Cu : List (Lsn n) → Lsn n → Kind n m → Batch × Plan × ℚ)
    (Bdu : List (Lsn n) → Kind n m → ℝ) : Prop :=
  (∀ g L κ, isLow κ = false → (0 : ℚ) ≤ (WQu g L κ).1 ∧ (WQu g L κ).2 ≤ 5) ∧
  (∀ κ, isLow κ = false → 2 / 25 ≤ Bdu [] κ) ∧
  (∀ u l κ, isLow κ = false → AdmissibleB (u ++ [l]) →
    Bdu u κ + (planNL (Cu u l κ).1 (Cu u l κ).2.1 : ℝ) / 10 ≤ Bdu (u ++ [l]) κ) ∧
  ∀ (u : List (Lsn n)) (l : Lsn n), AdmissibleB (u ++ [l]) → ∀ κ : Kind n m, isLow κ = false →
    Covers P S dev (mergeWQ P S WQu) (final P S u) l.lesson κ (Cu u l κ).1 ∧
    planOK (Cu u l κ).1 (Cu u l κ).2.1
      ((physDesign κ).sys.fire (kc (P := P) (S := S) (final P S u) κ)
        (Tc (P := P) (S := S) (final P S u) l.lesson κ)) (Cu u l κ).2.2
      (WQu (final P S u) l.lesson κ).1 (WQu (final P S u) l.lesson κ).2 = true ∧
    ((Cu u l κ).2.2 : ℝ) ≤ lamOf (min (Bdu u κ) (11 / 10)) ∧
    ((Cu u l κ).2.2 : ℝ) ≤ lamW (min (Bdu u κ) (11 / 10))

/-- **Coverage of the lower cells.** On every device of the box, for every predicate and wiring,
the race cells, `U'`, `U` and the detectors meet the network certificate along every life of the
bounded interface; the certificate of `D*` follows from that of the tree nodes and readouts. -/
theorem netCertB_of_upper {WQu : WinQ n m}
    {Cu : List (Lsn n) → Lsn n → Kind n m → Batch × Plan × ℚ}
    {Bdu : List (Lsn n) → Kind n m → ℝ} (dev : Device n m) (hu : UpperCert P S dev WQu Cu Bdu) :
    NetCertB P S ifaceB dev (mergeWQ P S WQu) (mergeC P S Cu) (mergeBd S Bdu) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g L κ
    unfold mergeWQ
    cases hκ : isLow κ
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hu.1 g L κ hκ
    · simp only [↓reduceIte]
      cases hc : lowL P S g L κ with
      | none => simp [winL]
      | some c => exact tabOf_win κ c (look_spec hc).1
  · intro κ
    unfold mergeBd
    cases hκ : isLow κ
    · simpa using hu.2.1 κ hκ
    · simp only [↓reduceIte]
      have : (0 : ℝ) ≤ (potL S [] κ : ℝ) / 10 := by positivity
      linarith
  · intro u l κ h
    unfold mergeBd mergeC
    cases hκ : isLow κ
    · simpa using hu.2.2.1 u l κ hκ h
    · simp only [↓reduceIte]
      have := pot_step (P := P) (S := S) h κ hκ
        (((lowL P S (final P S u) l.lesson κ).map LCert.pl).getD (.same 0 0 0))
      have : (potL S u κ : ℝ) + (planNL (lowB P S (final P S u) l.lesson κ)
          (((lowL P S (final P S u) l.lesson κ).map LCert.pl).getD (.same 0 0 0)) : ℝ) ≤
          potL S (u ++ [l]) κ := by exact_mod_cast this
      linarith
  · intro u l h κ
    cases hκ : isLow κ
    · simp only [mergeC, mergeWQ, hκ, Bool.false_eq_true, ↓reduceIte, mergeBd]
      exact hu.2.2.2 u l h κ hκ
    · obtain ⟨c, hc, hΛ⟩ := lower_found (P := P) (S := S) h κ hκ
      obtain ⟨hm, hB, hf⟩ := look_spec hc
      have ok := tabOf_ok κ c hm
      simp only [mergeC, mergeWQ, mergeBd, hκ, ↓reduceIte, hc, Option.map_some,
        Option.getD_some, winL]
      refine ⟨lower_covers dev WQu _ _ κ hκ, ?_, ?_⟩
      · unfold LCert.ok at ok
        rw [hB, hf] at ok
        exact ok
      · have b0 : (0 : ℝ) ≤ min (2 / 25 + (potL S u κ : ℝ) / 10) (11 / 10) :=
          le_min (by positivity) (by norm_num)
        rcases hΛ with hΛ | ⟨hΛ, hp⟩
        · have q : (c.Λ : ℝ) ≤ 3 / 10 := by
            have := (Rat.cast_le (K := ℝ)).2 hΛ; push_cast at this; exact this
          exact ⟨q.trans (lamOf_cap b0), q.trans (lamW_cap b0)⟩
        · have q : (c.Λ : ℝ) ≤ 1 := by exact_mod_cast hΛ
          have hp' : (potL S u κ : ℝ) ≤ 2 := by exact_mod_cast hp
          have b1 : min (2 / 25 + (potL S u κ : ℝ) / 10) (11 / 10) ≤ 7 / 25 :=
            (min_le_left _ _).trans (by linarith)
          obtain ⟨l1, l2⟩ := lam_ge_one b0 b1
          exact ⟨q.trans l1, q.trans l2⟩

/-- **The key equivalence on the real device of `D*`, from the certificate of the tree nodes and
readouts alone** (lives of the bounded interface, `b` carried, every device of the box). -/
theorem native_keys_iff_preimage_upper {WQu : WinQ n m}
    {Cu : List (Lsn n) → Lsn n → Kind n m → Batch × Plan × ℚ}
    {Bdu : List (Lsn n) → Kind n m → ℝ} (dev : Device n m) (hu : UpperCert P S dev WQu Cu Bdu)
    (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h : List (Lsn n), AdmissibleB h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (realisationStar P S dev).readOf (devRunS P S dev h) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y :=
  native_keys_iff_preimage_bounded dev (netCertB_of_upper dev hu) y x

end OrderNecessity.NativeGold

import M4.Network

/-! # M4 for the native gadget: devices, delays, windows, and the cell-level match

* **Physical designs** (`physDesign`): race cells `raceDesign`, detectors and readouts
  `unitDesign` (M2's certified designs, unchanged); the `θ = 0` OR cells (`U'`, `U`, tree nodes)
  use `orPhys`: birth gains `39/10`, cap count `1` (instead of M2's `orDesign`, gains `2`). This
  is a **design change** of the physical OR cells only: the faster, nearly gain-independent OR
  latency (`L(3.89) ≤ 0.204`) keeps the depth-5 read tree inside the readout's coincidence window
  (`R` after `R`). It does not change the discrete systems `gadgetCells` (an OR cell's step is the
  identity on every admissible pair in both designs).
* **Delays** (`delayOf`): race lines at the lesson date; line `d` reaches `dP` at `43/50`, line
  `e` reaches `oE` at `7/10`; every wire `1/50`, except the race → `U` wires `3/25`.
* **Devices** (`Device`): every cell in kernel-R's ±0.3 % box, M1's `BatchConfig`, FIRE level and
  ERROR thresholds ±0.3 %, birth gains ±0.3 % of its design.
* **Windows** (`winOf`): the FIRE-date window of every cell type, for the read lesson `R` and for
  the other lessons; tree level `ℓ` adds `[0.106, 0.224]` per level. -/

namespace OrderNecessity.NativeGold

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.Batch RecursiveLearning.Native.M4 OrderNecessity.M4

set_option linter.unusedSectionVars false

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-! ## Designs, delays, devices -/

/-- Physical `θ = 0` OR cells: birth gains `39/10`, cap count `1`. -/
def orPhys : Design := ⟨fun _ => 39 / 10, fun _ => 1⟩

set_option maxRecDepth 100000 in
theorem orPhys_cap : orPhys.CapCheck := by unfold Design.CapCheck; decide +kernel
set_option maxRecDepth 100000 in
theorem orPhys_margin : orPhys.MarginCheck := by unfold Design.MarginCheck; decide +kernel
set_option maxRecDepth 100000 in
/-- Every non-empty batch of an OR cell is robustly firing (counts `≤ 1`). -/
theorem orPhys_rf : ∀ j0 j1 j2 : Fin 2, ∀ b0 b1 b2 : Bool, (b0 || b1 || b2) = true →
    orPhys.rfB j0 j1 j2 b0 b1 b2 = true := by decide +kernel

/-- The physical design of each cell type. -/
def physDesign : Kind n m → Design
  | .r _ _ => raceDesign
  | .d _ _ => unitDesign
  | .o _ => unitDesign
  | _ => orPhys

theorem physDesign_cap (κ : Kind n m) : (physDesign κ).CapCheck := by
  cases κ
  · exact raceDesign_cap
  · exact orPhys_cap
  · exact orPhys_cap
  · exact unitDesign_cap
  · exact orPhys_cap
  · exact unitDesign_cap

theorem physDesign_margin (κ : Kind n m) : (physDesign κ).MarginCheck := by
  cases κ
  · exact raceDesign_margin
  · exact orPhys_margin
  · exact orPhys_margin
  · exact unitDesign_margin
  · exact orPhys_margin
  · exact unitDesign_margin

theorem physDesign_K (κ : Kind n m) (q : KernelR.Hybrid.Port) : 1 ≤ (physDesign κ).K q := by
  cases κ <;> simp only [physDesign] <;>
    first | exact raceDesign_K q | exact unitDesign_K q | (show 1 ≤ 1; exact le_rfl)

/-- Line schedules and wire delays. -/
noncomputable def delayOf : Port n m → ℝ
  | .rL _ _ => 0
  | .rC _ _ => 0
  | .rW _ _ => 0
  | .dP _ _ => 43 / 50
  | .oE _ => 7 / 10
  | .ubP _ _ _ => 3 / 25
  | _ => 1 / 50

/-- A native device for the gadget, in kernel-R's ±0.3 % box. -/
structure Device (n m : ℕ) where
  θ : Fin (size n m) → Fin 1 → Parameters
  level : Fin (size n m) → ℝ
  z0 : Fin (size n m) → KernelR.Hybrid.Port → ℝ
  box : ∀ c, @PhysicalBox 1 (θ c) (3 / 1000)
  config : ∀ c, BatchConfig (θ c) (level c)
  lv : ∀ c, InRelativeBox (3 / 1000) 1 (level c)
  thr : ∀ c p, InRelativeBox (3 / 1000) (2 / 25) ((θ c 0).thresholds.error p) ∧
    InRelativeBox (3 / 1000) (1 / 200) ((θ c 0).thresholds.auxReady p)
  gains : ∀ (κ : Kind n m) p,
    InRelativeBox (3 / 1000) ((physDesign κ).g p : ℝ) (Real.exp (z0 κ.idx p))

/-! ## Every cell index is a cell type -/

theorem Kind.idx_surj (c : Fin (size n m)) : ∃ κ : Kind n m, κ.idx = c := by
  obtain ⟨c, hc⟩ := c
  unfold size at hc
  by_cases h1 : c < 2 * n
  · refine ⟨.r ⟨c / 2, by omega⟩ (c % 2 = 1), Fin.ext ?_⟩
    simp only [Kind.idx, bit]
    split_ifs with h <;> simp_all <;> omega
  by_cases h2 : c < 2 * n + 32 * m
  · refine ⟨.ua ⟨(c - 2 * n) / 32, by omega⟩ ⟨(c - 2 * n) % 32, by omega⟩, Fin.ext ?_⟩
    simp only [Kind.idx]; omega
  by_cases h3 : c < 2 * n + 64 * m
  · refine ⟨.ub ⟨(c - 2 * n - 32 * m) / 32, by omega⟩ ⟨(c - 2 * n - 32 * m) % 32, by omega⟩,
      Fin.ext ?_⟩
    simp only [Kind.idx]; omega
  by_cases h4 : c < 2 * n + 96 * m
  · refine ⟨.d ⟨(c - 2 * n - 64 * m) / 32, by omega⟩ ⟨(c - 2 * n - 64 * m) % 32, by omega⟩,
      Fin.ext ?_⟩
    simp only [Kind.idx]; omega
  by_cases h5 : c < 2 * n + 158 * m
  · let r := c - 2 * n - 96 * m
    refine ⟨.t ⟨r / 62, by omega⟩ (31 ≤ r % 62) ⟨30 - r % 62 % 31, by omega⟩, Fin.ext ?_⟩
    simp only [Kind.idx, bit]
    split_ifs with h <;> simp_all <;> omega
  · refine ⟨.o ⟨c - 2 * n - 158 * m, by omega⟩, Fin.ext ?_⟩
    simp only [Kind.idx]; omega

/-- The type of a cell. -/
noncomputable def kindOf (c : Fin (size n m)) : Kind n m := (Kind.idx_surj c).choose

theorem kindOf_idx (κ : Kind n m) : kindOf κ.idx = κ := Kind.idx_inj (Kind.idx_surj _).choose_spec

theorem idx_kindOf (c : Fin (size n m)) : (kindOf c).idx = c := (Kind.idx_surj c).choose_spec

variable (P S) in
/-- **The native realisation of the gadget** by a device. -/
noncomputable def realisation (dev : Device n m) : Realisation (net P S) :=
  ⟨slot, delayOf, dev.θ, dev.level, dev.z0, fun c => (physDesign (kindOf c)).K⟩

/-! ## Windows -/

/-- Tree level: `0` at the root, `4` for the nodes that read the detectors. -/
def lvl (i : Fin 31) : ℕ :=
  if i.val = 0 then 0 else if i.val ≤ 2 then 1 else if i.val ≤ 6 then 2
  else if i.val ≤ 14 then 3 else 4

theorem lvl_child (i : Fin 15) (b : Bool) : lvl (child i b) = lvl (up i) + 1 := by
  revert i b; decide

theorem lvl_leaf (y : Fin 32) : lvl (leafPar y) = 4 := by revert y; decide

theorem lvl_le (i : Fin 31) : lvl i ≤ 4 := by revert i; decide

/-- The detectors' FIRE window. -/
noncomputable def winD (isR : Bool) : ℝ × ℝ :=
  if isR then (1303 / 1000, 1321 / 1000) else (341 / 1000, 1929 / 1000)

/-- The FIRE window of a tree node of level `l`. -/
noncomputable def winT (isR : Bool) (l : ℕ) : ℝ × ℝ :=
  ((winD isR).1 + ((5 - l : ℕ) : ℝ) * (53 / 500), (winD isR).2 + ((5 - l : ℕ) : ℝ) * (28 / 125))

/-- **The FIRE window of every cell type** (`isR`: the read lesson). -/
noncomputable def winOf (isR : Bool) : Kind n m → ℝ × ℝ
  | .r _ _ => (0, 1)
  | .ua _ _ => (3 / 40, 153 / 125)
  | .ub _ _ => (3 / 20, 181 / 125)
  | .d _ _ => winD isR
  | .t _ _ i => winT isR (lvl i)
  | .o _ => if isR then (49 / 25, 1461 / 500) else (807 / 1000, 1161 / 1000)

variable (P S) in
/-- **The timing description of a cell** in a lesson: at most one FIRE, in its window, and a FIRE
exactly when the synchronous `Net` cell fires. -/
def Spec (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin (size n m))
    (dates : Fin (size n m) → List ℝ) : Prop :=
  (dates j = [] ∨ ∃ t, dates j = [t] ∧ (winOf (decide (L = lessonR)) (kindOf j)).1 ≤ t ∧
    t ≤ (winOf (decide (L = lessonR)) (kindOf j)).2) ∧
  (dates j = [] ↔ (net P S).fires g L j = false)

/-! ## The cell-level match: counts, pulsed sets, FIRE and step -/

section Link

variable {dev : Device n m} {g : State (Port n m)} {L : Lesson (Line n)}

theorem owner_eq (p : Port n m) : (net P S).owner p = (p.kind P).idx := rfl

theorem kOf_eq (κ : Kind n m) :
    (realisation P S dev).kOf g κ.idx = kc (P := P) (S := S) g κ := by
  funext q
  unfold Realisation.kOf
  by_cases h : ∃ p, (net P S).owner p = κ.idx ∧ (realisation P S dev).slot p = q
  · rw [dite_eq_left h]
    obtain ⟨p, hp, hq⟩ := id h
    have hk : p.kind P = κ := Kind.idx_inj hp
    have hc := h.choose_spec
    have e : h.choose = p :=
      slot_inj (P := P) ((Kind.idx_inj hc.1).trans hk.symm) (hc.2.trans hq.symm)
    rw [e]
    change g p = kc g κ q
    rw [← show slot p = q from hq]; exact (kc_at hk).symm
  · rw [dite_eq_right h]
    symm; apply kc_free; intro p hp hs
    exact h ⟨p, by rw [owner_eq, hp], hs⟩

theorem active_eq {dates : Fin (size n m) → List ℝ} (κ : Kind n m)
    (hd : ∀ i, i < κ.idx → (dates i = [] ↔ (net P S).fires g L i = false)) :
    Realisation.activePorts (net P S) L dates κ.idx = (net P S).pulsed g L κ.idx := by
  ext p
  simp only [Realisation.activePorts, Finset.mem_filter, Finset.mem_univ, true_and, Net.mem_pulsed]
  constructor
  · rintro ⟨ho, h⟩
    refine ⟨ho, ?_⟩
    cases hs : (net P S).src p with
    | line l => simpa [hs, lineIn, cellActive, srcCell, Net.srcActive] using h
    | cell u =>
      have lt : u < κ.idx := ho ▸ (net P S).acyclic p u hs
      simp only [hs, lineIn, cellActive, srcCell, Bool.false_eq_true, false_or] at h
      simp only [Net.srcActive]
      cases hf : (net P S).fires g L u
      · have := (hd u lt).2 hf; rw [this] at h; simp at h
      · rfl
  · rintro ⟨ho, h⟩
    refine ⟨ho, ?_⟩
    cases hs : (net P S).src p with
    | line l => simpa [hs, lineIn, cellActive, srcCell, Net.srcActive] using h
    | cell u =>
      have lt : u < κ.idx := ho ▸ (net P S).acyclic p u hs
      simp only [hs, Net.srcActive] at h
      right
      simp only [cellActive, srcCell, hs]
      cases hdu : dates u
      · have := (hd u lt).1 hdu; rw [this] at h; exact absurd h (by simp)
      · simp

theorem Tc_eq (κ : Kind n m) :
    ((net P S).pulsed g L κ.idx).image slot = Tc (P := P) (S := S) g L κ := by
  ext q
  simp only [Tc, Net.pulsedSub, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, (net P S).owner_of_mem_pulsed hp⟩⟩,
      Finset.mem_subtype.2 hp, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, Finset.mem_subtype.1 hx, rfl⟩

/-- A design never fires on an empty batch. -/
theorem fire_empty {D : Design} (k : Counts) : D.sys.fire k ∅ = false := by
  change decide (thrOf 1 ≤ D.grid.score k ∅) = false
  rw [decide_eq_false_iff_not]
  have : D.grid.score k ∅ = 0 := by simp [Grid.score]
  rw [this]
  unfold thrOf
  exact not_le.2 (div_pos (by norm_num) response_one_pos)

theorem Tc_empty_iff (κ : Kind n m) :
    Tc (P := P) (S := S) g L κ = ∅ ↔ (net P S).pulsed g L κ.idx = ∅ := by
  rw [← Tc_eq, Finset.image_eq_empty]

/-- The pulsed sum, read in the native slots. -/
theorem sum_Tc (κ : Kind n m) :
    ∑ q ∈ Tc (P := P) (S := S) g L κ, kc (P := P) (S := S) g κ q =
      ∑ p ∈ (net P S).pulsed g L κ.idx, g p := by
  rw [← Tc_eq, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro p hp
    exact kc_at (Kind.idx_inj ((net P S).owner_of_mem_pulsed hp))
  · intro p hp q hq e
    exact slot_inj (P := P)
      (Kind.idx_inj (((net P S).owner_of_mem_pulsed hp).trans
        ((net P S).owner_of_mem_pulsed hq).symm)) e

theorem orPhys_fire {k : Counts} (hk : ∀ q, k q ≤ 1) {T : Finset KernelR.Hybrid.Port} :
    orPhys.sys.fire k T = decide T.Nonempty := by
  by_cases hT : T.Nonempty
  · rw [decide_eq_true hT]
    apply Design.fire_of_rf orPhys_cap
    obtain ⟨q, hq⟩ := hT
    have := orPhys_rf ⟨k 0, by have := hk 0; omega⟩ ⟨k 1, by have := hk 1; omega⟩
      ⟨k 2, by have := hk 2; omega⟩ ((0 : KernelR.Hybrid.Port) ∈ T) ((1 : KernelR.Hybrid.Port) ∈ T)
      ((2 : KernelR.Hybrid.Port) ∈ T) (by fin_cases q <;> simp_all)
    exact this
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    rw [fire_empty]; rfl

theorem orPhys_step {k : Counts} (hk : ∀ q, k q ≤ 1) (T : Finset KernelR.Hybrid.Port) :
    orPhys.sys.step k T = k := by
  by_cases hT : T.Nonempty
  · exact LessonSys.step_fire (by rw [orPhys_fire hk, decide_eq_true hT])
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    funext q; exact LessonSys.step_not_mem (Finset.notMem_empty q)

theorem kc_le_one (hJ : AdmPair P S g L) (κ : Kind n m) (q : KernelR.Hybrid.Port) :
    kc (P := P) (S := S) g κ q ≤ 1 := kc_le (admPair_le_one hJ) q

/-- **FIRE match.** At an admissible pair, the physical design fires on the native batch of a
cell exactly when the synchronous `Net` cell fires. -/
theorem fire_match (hJ : AdmPair P S g L) (κ : Kind n m) :
    (physDesign κ).sys.fire (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ) =
      (net P S).fires g L κ.idx := by
  have hk : kc (P := P) (S := S) g κ ∈ {k : Counts | ∀ p, k p ≤ 1} := kc_le_one hJ κ
  have learn : ∀ D : Design, ∀ θ : ℕ, ∀ occ : Design.Occ,
      NetMatchOn D.sys θ 1 {k | ∀ p, k p ≤ 1} (Design.occA occ) → occ = occOf κ →
      θ = κ.θ →
      D.sys.fire (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ) =
        (net P S).fires g L κ.idx := by
    intro D θ occ hm ho hθ
    subst ho hθ
    rcases occ_mem hJ κ with he | hT
    · rw [he, fire_empty]
      have hp := (Tc_empty_iff κ).1 he
      symm; rw [Bool.eq_false_iff]; intro hf
      have := ((net P S).fires_iff g L κ.idx).1 hf
      rw [hp] at this; exact Finset.not_nonempty_empty this.1
    · by_cases hne : (Tc (P := P) (S := S) g L κ).Nonempty
      · rw [Bool.eq_iff_iff, hm.fire _ hk _ hT hne, (net P S).fires_iff, sum_Tc,
          show (net P S).threshold κ.idx = κ.θ from thr_idx κ]
        have : ((net P S).pulsed g L κ.idx).Nonempty := by
          rw [← Tc_eq] at hne; exact Finset.image_nonempty.1 hne
        exact ⟨fun h => ⟨this, h⟩, fun h => h.2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, fire_empty]
        have hp := (Tc_empty_iff κ).1 hne
        symm; rw [Bool.eq_false_iff]; intro hf
        have := ((net P S).fires_iff g L κ.idx).1 hf
        rw [hp] at this; exact Finset.not_nonempty_empty this.1
  have orc : (net P S).threshold κ.idx = 0 →
      orPhys.sys.fire (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ) =
        (net P S).fires g L κ.idx := by
    intro h0
    rw [orPhys_fire (kc_le_one hJ κ), Bool.eq_iff_iff, decide_eq_true_iff, (net P S).fires_iff,
      h0, ← Tc_eq]
    simp
  cases κ with
  | r i v => exact learn _ _ _ RecursiveLearning.Native.Lesson.race_netMatchOn rfl rfl
  | ua j y => exact orc (thr_idx _)
  | ub j y => exact orc (thr_idx _)
  | d j y => exact learn _ _ _ RecursiveLearning.Native.Lesson.det_netMatchOn rfl rfl
  | t j v i => exact orc (thr_idx _)
  | o j => exact learn _ _ _ RecursiveLearning.Native.Lesson.read_netMatchOn rfl rfl

/-- **Step match.** At an admissible pair, the physical design's step on the native batch is the
synchronous `Net` step, port by port. -/
theorem step_match (hJ : AdmPair P S g L) {κ : Kind n m} {p : Port n m} (hp : p.kind P = κ) :
    (physDesign κ).sys.step (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ) (slot p) =
      (net P S).step g L p := by
  have hm : p ∈ (net P S).portsOf κ.idx := mem_portsOf hp
  have m2 := congrFun (gadget_M2CellMatchOn (P := P) (S := S) g L hJ κ.idx) ⟨p, hm⟩
  rw [gadgetCells_idx] at m2
  have e2 := ((net P S).step_eq_cell g L κ.idx ⟨p, hm⟩).symm
  have learn : (designOf κ).sys.step (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ)
      (slot p) = (net P S).step g L p := m2.trans e2
  have orc : (net P S).threshold κ.idx = 0 →
      orPhys.sys.step (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ) (slot p) =
        (net P S).step g L p := by
    intro h0
    rw [orPhys_step (kc_le_one hJ κ), kc_at hp, (net P S).step_thr0 (by rw [owner_eq, hp]; exact h0)]
  cases κ with
  | r i v => exact learn
  | ua j y => exact orc (thr_idx _)
  | ub j y => exact orc (thr_idx _)
  | d j y => exact learn
  | t j v i => exact orc (thr_idx _)
  | o j => exact learn

end Link

/-! ## Arrival dates -/

section Arrivals

variable {dev : Device n m} {g : State (Port n m)} {L : Lesson (Line n)}

theorem arr_cell {dates : Fin (size n m) → List ℝ} {c : Fin (size n m)}
    (below : ∀ i, i < c → Spec P S g L i dates) {p : Port n m}
    (hp : p ∈ (net P S).pulsed g L c) {κ' : Kind n m} (hs : (net P S).src p = .cell κ'.idx) :
    ∃ t, (winOf (decide (L = lessonR)) κ').1 ≤ t ∧ t ≤ (winOf (decide (L = lessonR)) κ').2 ∧
      (realisation P S dev).arrDate 0 dates p = t + delayOf p := by
  have ho := (net P S).owner_of_mem_pulsed hp
  have lt : κ'.idx < c := ho ▸ (net P S).acyclic p _ hs
  obtain ⟨h1, h2⟩ := below _ lt
  have act := ((net P S).mem_pulsed.1 hp).2
  rw [hs] at act
  simp only [Net.srcActive] at act
  rcases h1 with h | ⟨t, ht, w0, w1⟩
  · have := h2.1 h; rw [this] at act; exact absurd act (by simp)
  · rw [kindOf_idx] at w0 w1
    refine ⟨t, w0, w1, ?_⟩
    simp only [Realisation.arrDate, hs, srcCell, ht, List.headD_cons]
    rfl

theorem arr_line {dates : Fin (size n m) → List ℝ} {p : Port n m} {l : Line n}
    (hs : (net P S).src p = .line l) :
    (realisation P S dev).arrDate 0 dates p = delayOf p := by
  simp only [Realisation.arrDate, hs, srcCell, zero_add]
  rfl

end Arrivals

/-! ## The OR timing -/

/-- **Timing of an OR cell** (`θ = 0`, every port fires alone): arrivals in `[A0, A1]`. -/
theorem timing_or {level W0 W1 A0 A1 lo hi Gmax Gmin score : ℝ} {T : Finset KernelR.Hybrid.Port}
    {a gain : KernelR.Hybrid.Port → ℝ} {fire : Bool}
    (hfire : fire = decide T.Nonempty) (hscore : score = ∑ q ∈ T, gain q)
    (hsmax : score ≤ Gmax) (hgain : ∀ q ∈ T, Gmin ≤ gain q)
    (clo : ∀ G, 0 ≤ G → G ≤ Gmax → 1 / 10 + 1 / 10000 + G * response lo < level)
    (chi : ∀ G, Gmin ≤ G → level ≤ 1 / 10 + G * response hi)
    (harr : ∀ q ∈ T, A0 ≤ a q ∧ a q ≤ A1) (spread : A1 ≤ A0 + lo + 12 / 5)
    (w0 : W0 ≤ A0 + lo) (w1 : A1 + hi ≤ W1) (l0 : 0 ≤ lo) (l1 : lo ≤ 1) (h0 : 0 ≤ hi) (h1 : hi ≤ 1)
    (gpos : ∀ q, 0 ≤ gain q) :
    M4.Timing level T a W0 W1 score gain fire := by
  have s0 : 0 ≤ score := by rw [hscore]; exact Finset.sum_nonneg fun q _ => gpos q
  by_cases hT : T = ∅
  · exact .empty hT
  have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hT
  by_cases hc : T.card ≤ 1
  · obtain ⟨q, rfl⟩ := Finset.card_le_one_iff_subsingleton_coe.1 hc |> fun _ =>
      Finset.card_eq_one.1 (le_antisymm hc (Finset.card_pos.2 hne))
    refine .same (a q) lo hi (fun q' hq' => by rw [Finset.mem_singleton.1 hq']) fun _ => ?_
    have sc : score = gain q := by rw [hscore, Finset.sum_singleton]
    have aq := harr q (Finset.mem_singleton_self q)
    exact ⟨l0, l1, h0, h1, clo _ s0 hsmax, by rw [sc]; exact chi _ (hgain q (Finset.mem_singleton_self q)),
      by linarith, by linarith⟩
  · obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image T a hne
    have hf : fire = true := by rw [hfire, decide_eq_true hne]
    refine .skew p0 lo hi hf hp0 l0 l1 h0 h1 (clo _ s0 hsmax) (chi _ (hgain p0 hp0)) ?_ ?_ ?_ ?_
    · intro p hp; have := hmin p hp; linarith
    · intro p hp q hq; have := (harr p hp).2; have := (harr q hq).1; linarith
    · intro q hq; have := (harr q hq).1; linarith
    · have := (harr p0 hp0).2; linarith

/-! ## Gains of the devices -/

theorem dev_encl (dev : Device n m) (κ : Kind n m) :
    (physDesign κ).Encl (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K) := by
  have dB : ∀ p, 597 / 1000 ≤ dose (dev.θ κ.idx) p ∧ dose (dev.θ κ.idx) p ≤ 603 / 1000 := by
    intro p
    obtain ⟨⟨e1, e2⟩, ⟨a1, a2⟩⟩ := dev.thr κ.idx p
    unfold dose
    constructor <;> linarith
  intro p j
  have c : InRelativeBox (3 / 1000) 4 (Real.exp (Real.log ((dev.θ κ.idx 0).cap p))) := by
    rw [Real.exp_log ((dev.box κ.idx).cap_positive 0 p)]; exact ((dev.box κ.idx).2 0 p).1
  exact term_bounds (Design.gLo_nonneg (physDesign_cap κ) p)
    (Design.gain_bounds' (dev.gains κ p)) (exp_d_bounds (dB p).1 (dB p).2) (cap_bounds c) j

theorem or_gain {c : Grid} (he : orPhys.Encl c) {q : KernelR.Hybrid.Port} {k : ℕ} (hk : k ≤ 1) :
    (38883 / 10000 : ℝ) ≤ Real.exp (c.z q k) ∧ Real.exp (c.z q k) ≤ 4012 / 1000 := by
  obtain ⟨h1, h2⟩ := he q k
  interval_cases k <;>
  · simp only [Design.LQ, Design.UQ, Design.gLo, Design.gHi, orPhys, ELo, EHi, capLo, capHi]
      at h1 h2
    norm_num at h1 h2
    constructor <;> linarith

theorem unit_gain1 {c : Grid} (he : unitDesign.Encl c) (q : KernelR.Hybrid.Port) :
    (21726624 / 10000000 : ℝ) ≤ Real.exp (c.z q 1) ∧ Real.exp (c.z q 1) ≤ 22001808 / 10000000 := by
  obtain ⟨h1, h2⟩ := he q 1
  simp only [Design.LQ, Design.UQ, Design.gLo, Design.gHi, unitDesign, ELo, EHi, capLo, capHi]
    at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

theorem unit_gain0 {c : Grid} (he : unitDesign.Encl c) (q : KernelR.Hybrid.Port) :
    Real.exp (c.z q 0) ≤ 12036 / 10000 := by
  obtain ⟨-, h2⟩ := he q 0
  simp only [Design.UQ, Design.gHi, unitDesign, EHi, capHi] at h2
  norm_num at h2
  linarith

theorem unit_gain_le {c : Grid} (he : unitDesign.Encl c) (q : KernelR.Hybrid.Port) {k : ℕ}
    (hk : k ≤ 1) : Real.exp (c.z q k) ≤ 22001808 / 10000000 := by
  interval_cases k
  · have := unit_gain0 he q; linarith
  · exact (unit_gain1 he q).2

/-- A unit port that fires alone holds a dose. -/
theorem unit_single_one {c : Grid} {level : ℝ} (he : unitDesign.Encl c) {k : Counts}
    (hk : k q ≤ 1) (lv : 997 / 1000 ≤ level)
    (h : level ≤ 1 / 10 + Real.exp (c.z q (k q)) * response 1) : k q = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with h0 | h1
  · exfalso
    rw [h0] at h
    have g0 := unit_gain0 he q
    have r1 := response_uniform_upper (show (0 : ℝ) ≤ 1 by norm_num)
    have r0 := response_nonnegative (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith [Real.exp_pos (c.z q 0)]
  · exact h1

/-! ## Timing certificates, cell type by cell type -/

section TimingKinds

variable {dev : Device n m} {g : State (Port n m)} {L : Lesson (Line n)}
  {dates : Fin (size n m) → List ℝ} {a : KernelR.Hybrid.Port → ℝ} {level : ℝ}

/-- The arrival hypothesis: every native slot of the batch is the slot of a pulsed port, and its
arrival date is that port's. -/
def ArrOK (dev : Device n m) (g : State (Port n m)) (L : Lesson (Line n))
    (dates : Fin (size n m) → List ℝ) (a : KernelR.Hybrid.Port → ℝ) (κ : Kind n m) : Prop :=
  ∀ q ∈ Tc (P := P) (S := S) g L κ, ∃ p ∈ (net P S).pulsed g L κ.idx,
    slot p = q ∧ a q = (realisation P S dev).arrDate 0 dates p

theorem kind_of_pulsed {κ : Kind n m} {p : Port n m} (hp : p ∈ (net P S).pulsed g L κ.idx) :
    p.kind P = κ := Kind.idx_inj ((net P S).owner_of_mem_pulsed hp)

theorem sum_le_three {T : Finset KernelR.Hybrid.Port} {f : KernelR.Hybrid.Port → ℝ} {B : ℝ}
    (h : ∀ q ∈ T, f q ≤ B) (hB : 0 ≤ B) : ∑ q ∈ T, f q ≤ 3 * B := by
  have h1 := Finset.sum_le_card_nsmul T f B h
  have c : (T.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  simp only [nsmul_eq_mul] at h1
  nlinarith

theorem sum_le_two {T : Finset KernelR.Hybrid.Port} {f : KernelR.Hybrid.Port → ℝ} {B : ℝ}
    (h : ∀ q ∈ T, f q ≤ B) (hB : 0 ≤ B) (h2 : (2 : KernelR.Hybrid.Port) ∉ T) :
    ∑ q ∈ T, f q ≤ 2 * B := by
  have h1 := Finset.sum_le_card_nsmul T f B h
  have c : (T.card : ℝ) ≤ 2 := by
    have : T ⊆ {0, 1} := by
      intro q hq; fin_cases q <;> simp_all
    have := Finset.card_le_card this
    have e : ({0, 1} : Finset KernelR.Hybrid.Port).card = 2 := by decide
    exact_mod_cast this.trans e.le
  simp only [nsmul_eq_mul] at h1
  nlinarith

theorem or3_sum (T : Finset KernelR.Hybrid.Port) (f : KernelR.Hybrid.Port → ℝ)
    (hf : ∀ q, f q ≤ 4012 / 1000) : ∑ q ∈ T, f q ≤ 12036 / 1000 := by
  have := sum_le_three (T := T) (fun q _ => hf q) (by norm_num); linarith

theorem or2_sum {T : Finset KernelR.Hybrid.Port} (h2 : (2 : KernelR.Hybrid.Port) ∉ T)
    (f : KernelR.Hybrid.Port → ℝ) (hf : ∀ q, f q ≤ 4012 / 1000) : ∑ q ∈ T, f q ≤ 8024 / 1000 := by
  have := sum_le_two (T := T) (fun q _ => hf q) (by norm_num) h2; linarith

theorem timing_r (i : Fin n) (v : Bool) (ha : ArrOK (P := P) (S := S) dev g L dates a (.r i v))
    (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000)
    (bdd : ∀ q, kc (P := P) (S := S) g (.r i v) q ≤ (physDesign (Kind.r i v : Kind n m)).K q)
    (cert : Certified (gridOf (dev.θ (Kind.r i v).idx) (dev.z0 (Kind.r i v).idx)
      (physDesign (Kind.r i v : Kind n m)).K) level (physDesign (Kind.r i v : Kind n m)).sys.fire) :
    M4.Timing level (Tc (P := P) (S := S) g L (.r i v)) a
      (winOf (decide (L = lessonR)) (Kind.r i v : Kind n m)).1
      (winOf (decide (L = lessonR)) (Kind.r i v : Kind n m)).2
      ((gridOf (dev.θ (Kind.r i v).idx) (dev.z0 (Kind.r i v).idx)
        (physDesign (Kind.r i v : Kind n m)).K).score (kc (P := P) (S := S) g (.r i v))
        (Tc (P := P) (S := S) g L (.r i v)))
      (fun q => Real.exp ((gridOf (dev.θ (Kind.r i v).idx) (dev.z0 (Kind.r i v).idx)
        (physDesign (Kind.r i v : Kind n m)).K).z q (kc (P := P) (S := S) g (.r i v) q)))
      ((physDesign (Kind.r i v : Kind n m)).sys.fire (kc (P := P) (S := S) g (.r i v))
        (Tc (P := P) (S := S) g L (.r i v))) := by
  refine .same 0 0 1 ?_ ?_
  · intro q hq
    obtain ⟨p, hp, -, hq⟩ := ha q hq
    have hk := kind_of_pulsed hp
    rw [hq]
    cases p <;> simp only [Port.kind, reduceCtorEq, Kind.r.injEq] at hk <;>
      obtain ⟨rfl, rfl⟩ := hk <;> rw [arr_line rfl] <;> rfl
  · intro hf
    have c := (cert _ bdd _).1 hf
    refine ⟨le_rfl, zero_le_one, zero_le_one, le_rfl, ?_, c, ?_, ?_⟩
    · rw [response_zero]; linarith [lv.1]
    · simp [winOf]
    · simp [winOf]
/-- The timing data of cell `κ` in its lesson (the hypothesis of `cell_step`). -/
def TimingAt (dev : Device n m) (g : State (Port n m)) (L : Lesson (Line n))
    (a : KernelR.Hybrid.Port → ℝ) (level : ℝ) (κ : Kind n m) : Prop :=
  M4.Timing level (Tc (P := P) (S := S) g L κ) a (winOf (decide (L = lessonR)) κ).1
    (winOf (decide (L = lessonR)) κ).2
    ((gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K).score (kc (P := P) (S := S) g κ)
      (Tc (P := P) (S := S) g L κ))
    (fun q => Real.exp ((gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K).z q
      (kc (P := P) (S := S) g κ q)))
    ((physDesign κ).sys.fire (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ))

/-- **OR cells**: arrivals in `[A0, A1]`, at most `c` ports. -/
theorem timing_orKind {κ : Kind n m} (hJ : AdmPair P S g L) (hor : physDesign κ = orPhys)
    {A0 A1 lo Gmax : ℝ} (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000)
    (harr : ∀ q ∈ Tc (P := P) (S := S) g L κ, A0 ≤ a q ∧ a q ≤ A1)
    (hsmax : ∀ f : KernelR.Hybrid.Port → ℝ, (∀ q, f q ≤ 4012 / 1000) →
      ∑ q ∈ Tc (P := P) (S := S) g L κ, f q ≤ Gmax)
    (clo : ∀ G, 0 ≤ G → G ≤ Gmax → 1 / 10 + 1 / 10000 + G * response lo < level)
    (spread : A1 ≤ A0 + lo + 12 / 5) (w0 : (winOf (decide (L = lessonR)) κ).1 ≤ A0 + lo)
    (w1 : A1 + 51 / 250 ≤ (winOf (decide (L = lessonR)) κ).2) (l0 : 0 ≤ lo) (l1 : lo ≤ 1) :
    TimingAt (P := P) (S := S) dev g L a level κ := by
  have he := dev_encl dev κ
  rw [hor] at he
  have hk := kc_le_one hJ κ
  unfold TimingAt
  rw [hor]
  refine timing_or (orPhys_fire hk) rfl ?_ (fun q _ => (or_gain he (hk q)).1) clo
    (fun G hG => latHi_or1 hG lv.2) harr spread w0 w1 l0 l1 (by norm_num) (by norm_num)
    (fun q => (Real.exp_pos _).le)
  exact hsmax _ (fun q => (or_gain he (hk q)).2)

theorem timing_ua (j : Fin m) (y : Fin 32) (hJ : AdmPair P S g L)
    (below : ∀ i, i < (Kind.ua j y : Kind n m).idx → Spec P S g L i dates)
    (ha : ArrOK (P := P) (S := S) dev g L dates a (.ua j y))
    (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) :
    TimingAt (P := P) (S := S) dev g L a level (.ua j y) := by
  refine timing_orKind (A0 := 1 / 50) (A1 := 51 / 50) (lo := 11 / 200) (Gmax := 12036 / 1000)
    hJ rfl lv ?_ (or3_sum _) (fun G _ hG => latLo_or3 (by linarith) lv.1)
    (by norm_num) (by simp [winOf]; norm_num) (by simp [winOf]; norm_num) (by norm_num) (by norm_num)
  intro q hq
  obtain ⟨p, hp, -, he0⟩ := ha q hq
  have hk := kind_of_pulsed hp
  cases p <;> simp only [Port.kind, reduceCtorEq, Kind.ua.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  obtain ⟨t, w0, w1, e⟩ := arr_cell (dev := dev) below hp rfl
  simp only [winOf] at w0 w1
  rw [he0, e]
  simp only [delayOf]
  constructor <;> linarith

theorem timing_ub (j : Fin m) (y : Fin 32) (hJ : AdmPair P S g L)
    (below : ∀ i, i < (Kind.ub j y : Kind n m).idx → Spec P S g L i dates)
    (ha : ArrOK (P := P) (S := S) dev g L dates a (.ub j y))
    (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) :
    TimingAt (P := P) (S := S) dev g L a level (.ub j y) := by
  refine timing_orKind (A0 := 19 / 200) (A1 := 311 / 250) (lo := 11 / 200)
    (Gmax := 12036 / 1000)
    hJ rfl lv ?_ (or3_sum _) (fun G _ hG => latLo_or3 (by linarith) lv.1)
    (by norm_num) (by simp [winOf]; norm_num) (by simp [winOf]; norm_num) (by norm_num) (by norm_num)
  intro q hq
  obtain ⟨p, hp, -, he0⟩ := ha q hq
  have hk := kind_of_pulsed hp
  cases p <;> simp only [Port.kind, reduceCtorEq, Kind.ub.injEq] at hk
  · obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨t, w0, w1, e⟩ := arr_cell (dev := dev) below hp rfl
    simp only [winOf] at w0 w1
    rw [he0, e]; simp only [delayOf]; constructor <;> linarith
  · obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨t, w0, w1, e⟩ := arr_cell (dev := dev) below hp rfl
    simp only [winOf] at w0 w1
    rw [he0, e]; simp only [delayOf]; constructor <;> linarith

theorem lesson_e (hJ : AdmPair P S g L) : Line.e ∈ L ↔ L ≠ lessonR := by
  obtain ⟨u, l, -, -, rfl⟩ := hJ
  constructor
  · intro h e; rw [e] at h; exact e_mem_R h
  · intro h
    cases l with
    | pair i v => exact e_mem_pair
    | E => exact e_mem_E
    | R => exact absurd rfl h
    | F => exact e_mem_F

theorem winT_five (b : Bool) : winT b 5 = winD b := by
  simp [winT]

theorem timing_t (j : Fin m) (v : Bool) (i : Fin 31) (hJ : AdmPair P S g L)
    (below : ∀ i', i' < (Kind.t j v i : Kind n m).idx → Spec P S g L i' dates)
    (ha : ArrOK (P := P) (S := S) dev g L dates a (.t j v i))
    (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) :
    TimingAt (P := P) (S := S) dev g L a level (.t j v i) := by
  have h2 : (2 : KernelR.Hybrid.Port) ∉ Tc (P := P) (S := S) g L (.t j v i) := by
    apply not_mem_Tc_free
    intro p hp hs
    cases p <;> simp only [Port.kind, reduceCtorEq] at hp <;> simp [slot, Fin.ext_iff] at hs
    · rename_i b; cases b <;> simp [bit] at hs
    · omega
  set b := decide (L = lessonR) with hb
  clear_value b
  set l := lvl i with hl
  have l4 : l ≤ 4 := lvl_le i
  refine timing_orKind (A0 := (winT b (l + 1)).1 + 1 / 50) (A1 := (winT b (l + 1)).2 + 1 / 50)
    (lo := 43 / 500) (Gmax := 8024 / 1000) hJ rfl lv ?_ (or2_sum h2)
    (fun G _ hG => latLo_or2 (by linarith) lv.1) ?_ ?_ ?_ (by norm_num) (by norm_num)
  · intro q hq
    obtain ⟨p, hp, -, he0⟩ := ha q hq
    have hk := kind_of_pulsed hp
    cases p <;> simp only [Port.kind, reduceCtorEq, Kind.t.injEq] at hk
    · rename_i j' v' i' b'
      obtain ⟨rfl, rfl, rfl⟩ := hk
      obtain ⟨t, w0, w1, e⟩ := arr_cell (dev := dev) below hp rfl
      simp only [winOf, lvl_child, ← hb] at w0 w1
      rw [he0, e]; simp only [delayOf]; constructor <;> linarith
    · rename_i j' y'
      obtain ⟨rfl, rfl, rfl⟩ := hk
      obtain ⟨t, w0, w1, e⟩ := arr_cell (dev := dev) below hp rfl
      simp only [winOf, ← hb] at w0 w1
      rw [he0, e]; simp only [delayOf]
      rw [hl, lvl_leaf, winT_five]; constructor <;> linarith
  · interval_cases l <;> cases b <;> simp [winT, winD] <;> norm_num
  · simp only [winOf, ← hl, ← hb]
    interval_cases l <;> cases b <;> simp [winT, winD] <;> norm_num
  · simp only [winOf, ← hl, ← hb]
    interval_cases l <;> cases b <;> simp [winT, winD] <;> norm_num

/-- **A unit cell (detector or readout) with one pulsed port.** -/
theorem timing_unit_single {κ : Kind n m} (hJ : AdmPair P S g L) (hu : physDesign κ = unitDesign)
    (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000)
    (bdd : ∀ q, kc (P := P) (S := S) g κ q ≤ (physDesign κ).K q)
    (cert : Certified (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K) level
      (physDesign κ).sys.fire)
    {q : KernelR.Hybrid.Port} (hT : Tc (P := P) (S := S) g L κ = {q}) {t : ℝ} (ht : a q = t)
    (w0 : (winOf (decide (L = lessonR)) κ).1 ≤ t + 443 / 1000)
    (w1 : t + 461 / 1000 ≤ (winOf (decide (L = lessonR)) κ).2) :
    TimingAt (P := P) (S := S) dev g L a level κ := by
  unfold TimingAt
  set c := gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K with hc
  have he : (physDesign κ).Encl c := dev_encl dev κ
  rw [hu] at he
  have hk := kc_le_one hJ κ
  rw [hT]
  refine .same t (443 / 1000) (461 / 1000) (fun q' hq' => by rw [Finset.mem_singleton.1 hq', ht])
    fun hf => ?_
  have c0 := (cert _ bdd _).1 hf
  simp only [Grid.score, Finset.sum_singleton] at c0 ⊢
  have one := unit_single_one he (hk q) lv.1 c0
  rw [one]
  have gq := unit_gain1 he q
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, latLo_u1 (by linarith) lv.1,
    latHi_u1 (by linarith) lv.2, w0, w1⟩

/-- **A unit cell with several pulsed ports and a dosed leader `p0`.** -/
theorem timing_unit_skew {κ : Kind n m} (hJ : AdmPair P S g L) (hu : physDesign κ = unitDesign)
    (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) {p0 : KernelR.Hybrid.Port}
    (hp0 : p0 ∈ Tc (P := P) (S := S) g L κ) (one : kc (P := P) (S := S) g κ p0 = 1)
    (hf : (net P S).fires g L κ.idx = true) {lo Gmax : ℝ}
    (hsmax : ∀ f : KernelR.Hybrid.Port → ℝ, (∀ q, f q ≤ 22001808 / 10000000) →
      ∑ q ∈ Tc (P := P) (S := S) g L κ, f q ≤ Gmax)
    (clo : ∀ G, 0 ≤ G → G ≤ Gmax → 1 / 10 + 1 / 10000 + G * response lo < level)
    (l0 : 0 ≤ lo) (l1 : lo ≤ 1)
    (H1 : ∀ p ∈ Tc (P := P) (S := S) g L κ, a p0 + 461 / 1000 < a p + 6 / 5)
    (H2 : ∀ p ∈ Tc (P := P) (S := S) g L κ, ∀ q ∈ Tc (P := P) (S := S) g L κ,
      a p ≤ a q + lo + 12 / 5)
    (w0 : ∀ q ∈ Tc (P := P) (S := S) g L κ, (winOf (decide (L = lessonR)) κ).1 ≤ a q + lo)
    (w1 : a p0 + 461 / 1000 ≤ (winOf (decide (L = lessonR)) κ).2) :
    TimingAt (P := P) (S := S) dev g L a level κ := by
  set c := gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K with hc
  have he : (physDesign κ).Encl c := dev_encl dev κ
  rw [hu] at he
  have hk := kc_le_one hJ κ
  have hfire : (physDesign κ).sys.fire (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ) =
      true := by rw [fire_match hJ κ, hf]
  unfold TimingAt
  refine .skew p0 lo (461 / 1000) hfire hp0 l0 l1 (by norm_num) (by norm_num) ?_ ?_ H1 H2 w0 w1
  · have := hsmax (fun q => Real.exp (c.z q (kc (P := P) (S := S) g κ q)))
      (fun q => unit_gain_le he q (hk q))
    exact clo _ (Finset.sum_nonneg fun q _ => (Real.exp_pos _).le) this
  · simp only [one]
    have := unit_gain1 he p0
    exact latHi_u1 (by linarith [this.1]) lv.2

theorem fires_of_one {κ : Kind n m} (hθ : κ.θ = 1) {q : KernelR.Hybrid.Port}
    (hq : q ∈ Tc (P := P) (S := S) g L κ) (one : kc (P := P) (S := S) g κ q = 1) :
    (net P S).fires g L κ.idx = true := by
  rw [(net P S).fires_iff, show (net P S).threshold κ.idx = κ.θ from thr_idx κ, hθ, ← sum_Tc]
  refine ⟨?_, ?_⟩
  · have : (Tc (P := P) (S := S) g L κ).Nonempty := ⟨q, hq⟩
    rw [← Tc_eq] at this; exact Finset.image_nonempty.1 this
  · rw [← one]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq

theorem timing_d (j : Fin m) (y : Fin 32) (hJ : AdmPair P S g L)
    (below : ∀ i, i < (Kind.d j y : Kind n m).idx → Spec P S g L i dates)
    (ha : ArrOK (P := P) (S := S) dev g L dates a (.d j y))
    (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000)
    (bdd : ∀ q, kc (P := P) (S := S) g (.d j y) q ≤ (physDesign (Kind.d j y : Kind n m)).K q)
    (cert : Certified (gridOf (dev.θ (Kind.d j y).idx) (dev.z0 (Kind.d j y).idx)
      (physDesign (Kind.d j y : Kind n m)).K) level (physDesign (Kind.d j y : Kind n m)).sys.fire) :
    TimingAt (P := P) (S := S) dev g L a level (.d j y) := by
  have b0 := mem_Tc_at (g := g) (L := L) (P := P) (S := S) (κ := .d j y) (p := .dP j y) rfl
  have b1 := mem_Tc_at (g := g) (L := L) (P := P) (S := S) (κ := .d j y) (p := .dQ j y) rfl
  simp only [slot, Port.src, Net.srcActive, decide_eq_true_eq] at b0 b1
  have h2 : (2 : KernelR.Hybrid.Port) ∉ Tc (P := P) (S := S) g L (.d j y) :=
    not_mem_Tc_free (by intro p hp; cases p <;> simp_all [Port.kind, slot])
  have a0 : (0 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.d j y) → a 0 = 43 / 50 := by
    intro hq
    obtain ⟨p, hp, hs, he0⟩ := ha 0 hq
    have hk := kind_of_pulsed hp
    cases p <;> simp only [Port.kind, reduceCtorEq, Kind.d.injEq] at hk <;>
      obtain ⟨rfl, rfl⟩ := hk <;> simp [slot] at hs
    rw [he0, arr_line rfl]; rfl
  have a1 : (1 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.d j y) →
      17 / 100 ≤ a 1 ∧ a 1 ≤ 367 / 250 := by
    intro hq
    obtain ⟨p, hp, hs, he0⟩ := ha 1 hq
    have hk := kind_of_pulsed hp
    cases p <;> simp only [Port.kind, reduceCtorEq, Kind.d.injEq] at hk <;>
      obtain ⟨rfl, rfl⟩ := hk <;> simp [slot] at hs
    obtain ⟨t, w0, w1, e⟩ := arr_cell (dev := dev) below hp rfl
    simp only [winOf] at w0 w1
    rw [he0, e]; simp only [delayOf]; constructor <;> linarith
  have nR : (1 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.d j y) → L ≠ lessonR := by
    intro hq e
    have := b1.1 hq
    rw [e, fires_U_R] at this; exact Bool.false_ne_true this
  by_cases m0 : (0 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.d j y) <;>
    by_cases m1 : (1 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.d j y)
  · -- both ports: leader `dQ`
    have hd : Line.d ∈ L := b0.1 m0
    have one : kc (P := P) (S := S) g (.d j y) 1 = 1 := by
      have e1 := kc_at (g := g) (P := P) (S := S) (κ := .d j y) (p := .dQ j y) rfl
      simp only [slot] at e1
      rw [e1]
      rcases det_table hJ j y with h | ⟨-, h⟩
      · exact h
      · exact absurd hd h
    have r0 := a0 m0
    have r1 := a1 m1
    have nr : decide (L = lessonR) = false := decide_eq_false (nR m1)
    have mem : ∀ q ∈ Tc (P := P) (S := S) g L (.d j y), q = 0 ∨ q = 1 := by
      intro q hq; fin_cases q <;> simp_all
    refine timing_unit_skew (lo := 171 / 1000) (Gmax := 44003616 / 10000000) hJ rfl lv m1 one
      (fires_of_one rfl m1 one) (fun f hf => by
        have := sum_le_two (T := Tc (P := P) (S := S) g L (.d j y)) (fun q _ => hf q)
          (by norm_num) h2
        linarith)
      (fun G _ hG => latLo_u2 (by linarith) lv.1) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · intro p hp; rcases mem p hp with rfl | rfl <;> linarith
    · intro p hp q hq
      rcases mem p hp with rfl | rfl <;> rcases mem q hq with rfl | rfl <;> linarith
    · intro q hq; simp only [winOf, winD, nr]; rcases mem q hq with rfl | rfl <;> norm_num <;>
        linarith
    · simp only [winOf, winD, nr]; norm_num; linarith
  · -- `dP` alone
    have hT : Tc (P := P) (S := S) g L (.d j y) = {0} := by
      ext q; fin_cases q <;> simp_all
    refine timing_unit_single hJ rfl lv bdd cert hT (a0 m0) ?_ ?_ <;>
      cases decide (L = lessonR) <;> simp [winOf, winD] <;> norm_num
  · -- `dQ` alone
    have hT : Tc (P := P) (S := S) g L (.d j y) = {1} := by
      ext q; fin_cases q <;> simp_all
    have r1 := a1 m1
    have nr : decide (L = lessonR) = false := decide_eq_false (nR m1)
    refine timing_unit_single hJ rfl lv bdd cert hT rfl ?_ ?_ <;>
      simp only [winOf, winD, nr] <;> norm_num <;> linarith
  · have hT : Tc (P := P) (S := S) g L (.d j y) = ∅ := by
      ext q; fin_cases q <;> simp_all
    unfold TimingAt; exact .empty hT

theorem timing_o (j : Fin m) (hJ : AdmPair P S g L)
    (below : ∀ i, i < (Kind.o j : Kind n m).idx → Spec P S g L i dates)
    (ha : ArrOK (P := P) (S := S) dev g L dates a (.o j))
    (lv : 997 / 1000 ≤ level ∧ level ≤ 1003 / 1000)
    (bdd : ∀ q, kc (P := P) (S := S) g (.o j) q ≤ (physDesign (Kind.o j : Kind n m)).K q)
    (cert : Certified (gridOf (dev.θ (Kind.o j).idx) (dev.z0 (Kind.o j).idx)
      (physDesign (Kind.o j : Kind n m)).K) level (physDesign (Kind.o j : Kind n m)).sys.fire) :
    TimingAt (P := P) (S := S) dev g L a level (.o j) := by
  have b0 := mem_Tc_at (g := g) (L := L) (P := P) (S := S) (κ := .o j) (p := .oZ j true) rfl
  have b1 := mem_Tc_at (g := g) (L := L) (P := P) (S := S) (κ := .o j) (p := .oZ j false) rfl
  have b2 := mem_Tc_at (g := g) (L := L) (P := P) (S := S) (κ := .o j) (p := .oE j) rfl
  simp only [slot, Port.src, Net.srcActive, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true]
    at b0 b1 b2
  have a2 : (2 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.o j) → a 2 = 7 / 10 := by
    intro hq
    obtain ⟨p, hp, hs, he0⟩ := ha 2 hq
    have hk := kind_of_pulsed hp
    cases p <;> simp only [Port.kind, reduceCtorEq, Kind.o.injEq] at hk <;> subst hk
    · rename_i v; cases v <;> simp [slot] at hs
    · rw [he0, arr_line rfl]; rfl
  have aZ : ∀ q, q ≠ 2 → q ∈ Tc (P := P) (S := S) g L (.o j) →
      (winT (decide (L = lessonR)) 0).1 + 1 / 50 ≤ a q ∧
        a q ≤ (winT (decide (L = lessonR)) 0).2 + 1 / 50 := by
    intro q hq2 hq
    obtain ⟨p, hp, hs, he0⟩ := ha q hq
    have hk := kind_of_pulsed hp
    cases p <;> simp only [Port.kind, reduceCtorEq, Kind.o.injEq] at hk <;> subst hk
    · obtain ⟨t, w0, w1, e⟩ := arr_cell (dev := dev) below hp rfl
      simp only [winOf] at w0 w1
      rw [he0, e]; simp only [delayOf]
      have l0 : lvl (0 : Fin 31) = 0 := rfl
      rw [l0] at w0 w1
      constructor <;> linarith
    · simp [slot] at hs; exact absurd hs.symm hq2
  have hE := lesson_e hJ
  by_cases m2 : (2 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.o j)
  · have nr : decide (L = lessonR) = false := decide_eq_false (hE.1 (b2.1 m2))
    rw [nr] at aZ
    have r2 := a2 m2
    by_cases mz : (0 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.o j) ∨
        (1 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.o j)
    · have one : kc (P := P) (S := S) g (.o j) 2 = 1 := by
        have e2 := kc_at (g := g) (P := P) (S := S) (κ := .o j) (p := .oE j) rfl
        simp only [slot] at e2
        rw [e2]
        have le := admPair_le_one hJ (.oE j)
        by_contra h0
        have h0 : g (.oE j) = 0 := by omega
        obtain ⟨f0, f1, -, -⟩ := (read_table hJ j).1 (b2.1 m2) h0
        rcases mz with m | m
        · have := b0.1 m; rw [f0] at this; exact Bool.false_ne_true this
        · have := b1.1 m; rw [f1] at this; exact Bool.false_ne_true this
      have bnd : ∀ q ∈ Tc (P := P) (S := S) g L (.o j), 7 / 10 ≤ a q ∧ a q ≤ 3069 / 1000 := by
        intro q hq
        by_cases h : q = 2
        · subst h; rw [r2]; norm_num
        · have := aZ q h hq; simp [winT, winD] at this; constructor <;> linarith [this.1, this.2]
      refine timing_unit_skew (lo := 107 / 1000) (Gmax := 66005424 / 10000000) hJ rfl lv m2 one
        (fires_of_one rfl m2 one) (fun f hf => by
          have := sum_le_three (T := Tc (P := P) (S := S) g L (.o j)) (fun q _ => hf q)
            (by norm_num)
          linarith)
        (fun G _ hG => latLo_u3 (by linarith) lv.1) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
      · intro p hp; have := bnd p hp; linarith
      · intro p hp q hq; have := bnd p hp; have := bnd q hq; linarith
      · intro q hq; have := bnd q hq; simp only [winOf, nr]; norm_num; linarith
      · simp only [winOf, nr]; norm_num; linarith
    · push Not at mz
      have hT : Tc (P := P) (S := S) g L (.o j) = {2} := by
        ext q; fin_cases q <;> simp_all
      refine timing_unit_single hJ rfl lv bdd cert hT r2 ?_ ?_ <;>
        simp only [winOf, nr] <;> norm_num
  · have isR : decide (L = lessonR) = true := by
      rw [decide_eq_true_iff]; by_contra h; exact m2 (b2.2 (hE.2 h))
    rw [isR] at aZ
    have bnd : ∀ q ∈ Tc (P := P) (S := S) g L (.o j), 1853 / 1000 ≤ a q ∧ a q ≤ 2461 / 1000 := by
      intro q hq
      have h : q ≠ 2 := fun h => m2 (h ▸ hq)
      have := aZ q h hq; simp [winT, winD] at this; constructor <;> linarith [this.1, this.2]
    by_cases m0 : (0 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.o j) <;>
      by_cases m1 : (1 : KernelR.Hybrid.Port) ∈ Tc (P := P) (S := S) g L (.o j)
    · -- both roots, read lesson: the dosed one leads
      have e0 := kc_at (g := g) (P := P) (S := S) (κ := .o j) (p := .oZ j true) rfl
      have e1 := kc_at (g := g) (P := P) (S := S) (κ := .o j) (p := .oZ j false) rfl
      simp only [slot, ↓reduceIte, Bool.false_eq_true] at e0 e1
      have hB := (read_table hJ j).2 (b0.1 m0) (b1.1 m1) (fun h => m2 (b2.2 h))
      have fin : ∀ p0 ∈ Tc (P := P) (S := S) g L (.o j), kc (P := P) (S := S) g (.o j) p0 = 1 →
          TimingAt (P := P) (S := S) dev g L a level (.o j) := by
        intro p0 hp0 one
        refine timing_unit_skew (lo := 107 / 1000) (Gmax := 66005424 / 10000000) hJ rfl lv hp0 one
          (fires_of_one rfl hp0 one) (fun f hf => by
            have := sum_le_three (T := Tc (P := P) (S := S) g L (.o j)) (fun q _ => hf q)
              (by norm_num)
            linarith)
          (fun G _ hG => latLo_u3 (by linarith) lv.1) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
        · intro p hp; have := bnd p hp; have := bnd p0 hp0; linarith
        · intro p hp q hq; have := bnd p hp; have := bnd q hq; linarith
        · intro q hq; have := bnd q hq; simp only [winOf, isR]; norm_num; linarith
        · have := bnd p0 hp0; simp only [winOf, isR]; norm_num; linarith
      rcases hB with h | h
      · exact fin 0 m0 (e0.trans h)
      · exact fin 1 m1 (e1.trans h)
    · have hT : Tc (P := P) (S := S) g L (.o j) = {0} := by
        ext q; fin_cases q <;> simp_all
      have := bnd 0 m0
      refine timing_unit_single hJ rfl lv bdd cert hT rfl ?_ ?_ <;>
        simp only [winOf, isR] <;> norm_num <;> linarith
    · have hT : Tc (P := P) (S := S) g L (.o j) = {1} := by
        ext q; fin_cases q <;> simp_all
      have := bnd 1 m1
      refine timing_unit_single hJ rfl lv bdd cert hT rfl ?_ ?_ <;>
        simp only [winOf, isR] <;> norm_num <;> linarith
    · have hT : Tc (P := P) (S := S) g L (.o j) = ∅ := by
        ext q; fin_cases q <;> simp_all
      unfold TimingAt; exact .empty hT

end TimingKinds

/-! ## One cell of a gadget lesson, and M4 -/

theorem physDesign_g_le (κ : Kind n m) (q : KernelR.Hybrid.Port) :
    ((physDesign κ).g q : ℝ) ≤ 39 / 10 := by
  cases κ <;> simp only [physDesign, raceDesign, unitDesign, orPhys] <;>
    first | (split_ifs <;> norm_num) | norm_num

theorem z0_lt_cap (dev : Device n m) (κ : Kind n m) (q : KernelR.Hybrid.Port) :
    dev.z0 κ.idx q < Real.log ((dev.θ κ.idx 0).cap q) := by
  have hg := (dev.gains κ q).2
  have hc := (((dev.box κ.idx).2 0 q).1).1
  have := physDesign_g_le κ q
  rw [Real.lt_log_iff_exp_lt ((dev.box κ.idx).cap_positive 0 q)]
  nlinarith

theorem readK_grid {θ : Fin 1 → Parameters} {z0 : KernelR.Hybrid.Port → ℝ}
    {K : KernelR.Hybrid.Port → ℕ} {q : KernelR.Hybrid.Port} {k : ℕ} (hk : k ≤ 1)
    (hz : z0 q < Real.log ((θ 0).cap q)) (hd : 0 < dose θ q) :
    readK ((gridOf θ z0 K).z q k) (z0 q) = k := by
  unfold readK
  interval_cases k
  · simp only [Grid.z, gridOf, CharP.cast_eq_zero, zero_mul, add_zero, min_eq_left hz.le,
      ↓reduceIte]
  · split_ifs with h
    · exfalso
      simp only [Grid.z, gridOf, Nat.cast_one, one_mul] at h
      rcases min_choice (z0 q + dose θ q) (Real.log ((θ 0).cap q)) with e | e <;> rw [e] at h <;>
        linarith
    · rfl

theorem win_bounds (b : Bool) (κ : Kind n m) : 0 ≤ (winOf b κ).1 ∧ (winOf b κ).2 ≤ 4 := by
  cases κ with
  | t j v i =>
    have := lvl_le i
    simp only [winOf, winT, winD]
    interval_cases (lvl i) <;> cases b <;> norm_num
  | d j y => simp only [winOf, winD]; cases b <;> norm_num
  | o j => simp only [winOf]; cases b <;> norm_num
  | _ => simp only [winOf]; norm_num

theorem delayOf_bounds (p : Port n m) : 0 ≤ delayOf p ∧ delayOf p ≤ 1 := by
  cases p <;> simp only [delayOf] <;> norm_num

theorem arr_bounds {dev : Device n m} {g : State (Port n m)} {L : Lesson (Line n)}
    {dates : Fin (size n m) → List ℝ} {c : Fin (size n m)}
    (below : ∀ i, i < c → Spec P S g L i dates) {p : Port n m}
    (hp : p ∈ (net P S).pulsed g L c) :
    0 ≤ (realisation P S dev).arrDate 0 dates p ∧ (realisation P S dev).arrDate 0 dates p ≤ 5 := by
  have hd := delayOf_bounds p
  cases hs : (net P S).src p with
  | line l => rw [arr_line hs]; constructor <;> linarith
  | cell u =>
    obtain ⟨κ', rfl⟩ := Kind.idx_surj u
    obtain ⟨t, w0, w1, e⟩ := arr_cell (dev := dev) below hp hs
    have wb := win_bounds (decide (L = lessonR)) κ'
    rw [e]; constructor <;> linarith

theorem delay_pos (p : Port n m) (u : Fin (size n m)) (h : (net P S).src p = .cell u) :
    0 < delayOf p := by
  change Port.src S p = _ at h
  cases p <;> simp only [delayOf] <;> first | (simp [Port.src] at h; done) | norm_num

/-- **One cell of one lesson of the gadget**, in the native semantics: the hypothesis of the
composition theorem, for every cell, from M1 (same-date batches), the named obligation
`SkewedFireStep` (several dates) and the timing certificates. -/
theorem cell_run (skewed : SkewedFireStep) (dev : Device n m) {g : State (Port n m)}
    {L : Lesson (Line n)} (hJ : AdmPair P S g L) (dates : Fin (size n m) → List ℝ)
    (j : Fin (size n m)) (below : ∀ i, i < j → Spec P S g L i dates) :
    ∃ (Pq : List (Delivery 1)) (u : Snapshot 1) (out : List ℝ) (count : ℕ),
      (Pq : Multiset (Delivery 1)) =
        (((realisation P S dev).lessonStart g L 0 j).pending : Multiset (Delivery 1)) +
          incoming (realisation P S dev).route dates j ∧
      Reach ((realisation P S dev).θ j)
        (requeued ((realisation P S dev).lessonStart g L 0 j) Pq) u out count ∧
      RestState ((realisation P S dev).θ j) u ∧ u.time = 0 + 30 ∧ u.pending = [] ∧
      Spec P S g L j (Function.update dates j out) ∧
      ∀ p, (net P S).owner p = j →
        readK (u.x 0 (.z ((realisation P S dev).slot p)))
          ((realisation P S dev).z0 j ((realisation P S dev).slot p)) = (net P S).step g L p := by
  classical
  obtain ⟨κ, rfl⟩ := Kind.idx_surj j
  set R := realisation P S dev with hR
  have hd : ∀ i, i < κ.idx → dates i = [] ∨ ∃ t, dates i = [t] := fun i h => by
    rcases (below i h).1 with h' | ⟨t, ht, -⟩
    · exact Or.inl h'
    · exact Or.inr ⟨t, ht⟩
  have hd' : ∀ i, i < κ.idx → (dates i = [] ↔ (net P S).fires g L i = false) :=
    fun i h => (below i h).2
  have hA := active_eq (dates := dates) (g := g) (L := L) κ hd'
  let A := (net P S).pulsed g L κ.idx
  let a : KernelR.Hybrid.Port → ℝ := fun q =>
    if h : ∃ p ∈ A, slot p = q then R.arrDate 0 dates h.choose else 0
  have inj : ∀ p q, (net P S).owner p = κ.idx → (net P S).owner q = κ.idx → R.slot p = R.slot q →
      p = q := fun p q hp hq e => slot_inj (P := P) (Kind.idx_inj (hp.trans hq.symm)) e
  have ha : ∀ p ∈ A, a (slot p) = R.arrDate 0 dates p := by
    intro p hp
    have h : ∃ p' ∈ A, slot p' = slot p := ⟨p, hp, rfl⟩
    simp only [a, dite_eq_left h]
    have hc := h.choose_spec
    rw [inj _ _ ((net P S).owner_of_mem_pulsed hc.1) ((net P S).owner_of_mem_pulsed hp) hc.2]
  have arrOK : ArrOK (P := P) (S := S) dev g L dates a κ := by
    intro q hq
    rw [← Tc_eq] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨p, hp, rfl, ha p hp⟩
  have hq := R.queue_eq L 0 dates κ.idx hd inj a (by rw [hA]; exact ha)
  rw [hA] at hq
  change (((arrivalQueue (((net P S).pulsed g L κ.idx).image slot) a) : List (Delivery 1)) :
    Multiset (Delivery 1)) = _ at hq
  rw [Tc_eq] at hq
  have hK : R.K κ.idx = (physDesign κ).K := by
    show (physDesign (kindOf κ.idx)).K = _; rw [kindOf_idx]
  obtain ⟨capCount, cert⟩ := Design.boxMargin (physDesign_cap κ) (physDesign_margin κ)
    (dev.box κ.idx) (dev.lv κ.idx) (dev.thr κ.idx) (dev.gains κ)
  have lv : 997 / 1000 ≤ dev.level κ.idx ∧ dev.level κ.idx ≤ 1003 / 1000 := by
    obtain ⟨l1, l2⟩ := dev.lv κ.idx; constructor <;> linarith
  have bdd : ∀ q, kc (P := P) (S := S) g κ q ≤ (physDesign κ).K q :=
    fun q => (kc_le_one hJ κ q).trans (physDesign_K κ q)
  let s := requeued (R.lessonStart g L 0 κ.idx) (arrivalQueue (Tc (P := P) (S := S) g L κ) a)
  have state : RestState (dev.θ κ.idx) s := Realisation.restSnap_rest (fun q => min_le_right _ _)
  have corr : Corr (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K) s
      (kc (P := P) (S := S) g κ) := by
    intro q
    show (gridOf (R.θ κ.idx) (R.z0 κ.idx) (R.K κ.idx)).z q (R.kOf g κ.idx q) = _
    rw [hK, kOf_eq]; rfl
  have arr : ∀ q ∈ Tc (P := P) (S := S) g L κ, s.time ≤ a q ∧ a q + 24 ≤ 0 + 30 := by
    intro q hq
    obtain ⟨p, hp, -, he0⟩ := arrOK q hq
    have := arr_bounds (dev := dev) below hp
    rw [he0]
    show (0 : ℝ) ≤ _ ∧ _
    constructor <;> linarith
  have timing : TimingAt (P := P) (S := S) dev g L a (dev.level κ.idx) κ := by
    cases κ with
    | r i v => exact timing_r i v arrOK lv bdd cert
    | ua j y => exact timing_ua j y hJ below arrOK lv
    | ub j y => exact timing_ub j y hJ below arrOK lv
    | d j y => exact timing_d j y hJ below arrOK lv bdd cert
    | t j v i => exact timing_t j v i hJ below arrOK lv
    | o j => exact timing_o j hJ below arrOK lv bdd cert
  obtain ⟨u, out, count, reach, rested, date, pend, corr2, hout, shape, win⟩ :=
    cell_step skewed (dev.box κ.idx) (dev.config κ.idx) state (by show 7 / 100 ≤ (2 / 25 : ℝ) ∧ (2 / 25 : ℝ) ≤ 1 / 10; norm_num)
      capCount cert corr bdd rfl arr (by show (0 : ℝ) ≤ 0 + 30; norm_num) timing
  refine ⟨_, u, out, count, hq, reach, rested, date, pend, ?_, ?_⟩
  · unfold Spec
    rw [Function.update_self, kindOf_idx]
    refine ⟨?_, ?_⟩
    · rcases shape with h | ⟨t, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, rfl, win t (List.mem_singleton_self t)⟩
    · rw [hout, fire_match hJ κ]
  · intro p hp
    have hk : p.kind P = κ := Kind.idx_inj hp
    have cz := corr2 (slot p)
    rw [Design.sys_eq, step_match hJ hk] at cz
    show readK (u.x 0 (.z (slot p))) (dev.z0 κ.idx (slot p)) = _
    rw [cz]
    obtain ⟨u0, l, adm, rfl, rfl⟩ := hJ
    have le1 : (net P S).step (final P S u0) l.lesson p ≤ 1 := by
      have := final_le_one (P := P) (S := S) (u0 ++ [l]) p
      unfold final at this; rw [List.foldl_append] at this; exact this
    exact readK_grid le1 (z0_lt_cap dev κ (slot p)) (dose_pos (dev.config κ.idx) (slot p))

/-- **M4 for the native gadget**, on the admissible pairs: the physical lesson (`Phys`, the
native execution of the whole network, read in counts) is, cell by cell, the native cell system
`gadgetCells` presented with its synchronous pulsed set. Assumes only the single-cell physical
obligation `SkewedFireStep` and a device in the stated box. -/
theorem gadget_M4CoincidenceOn (skewed : SkewedFireStep) (dev : Device n m) :
    (net P S).M4CoincidenceOn (gadgetCells P S) ((realisation P S dev).Phys 0 30) (AdmPair P S) := by
  intro g L hJ c p
  by_cases pos : 0 < size n m
  · have hphys : (realisation P S dev).Phys 0 30 g L = (net P S).step g L :=
      (realisation P S dev).phys_eq_of_cells pos (fun p u h => delay_pos p u h) dev.box dev.config
        (fun c q => min_le_right _ _) (fun j dates => Spec P S g L j dates)
        (fun j dates dates' h sp => by
          unfold Spec at sp ⊢; rw [← h j le_rfl]; exact sp)
        (cell_run skewed dev hJ)
    rw [hphys, (net P S).step_eq_cell g L c p, gadget_M2CellMatchOn g L hJ c]
    rfl
  · exact absurd c.isLt (by omega)

end OrderNecessity.NativeGold

namespace OrderNecessity.NativeGold.M4

open RecursiveLearning.Native.M4

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- **The native key equivalence (final).** For every device of the gadget in kernel-R's ±0.3 %
box (`Device`: M1's threshold family, FIRE level and ERROR thresholds ±0.3 %, birth gains ±0.3 %
of the designs `physDesign`), with the line schedules and wire delays `delayOf`, the native
execution of the whole network, lesson by lesson (`Phys`), satisfies: a physical admissible
history containing `R` and `F` reaches `post y` iff its race input is a preimage of `y`.
The only hypothesis beyond the box and the design is `SkewedFireStep`, the single-cell physical
obligation for FIRE batches whose pulses arrive on several dates (see `M4/Cell.lean`). -/
theorem native_keys_iff_preimage (skewed : SkewedFireStep) (dev : Device n m)
    (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h : List (Lsn n), Admissible h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (h.map Lsn.lesson).foldl ((realisation P S dev).Phys 0 30) (fun _ => 0) = post y ∧
        xOf h = x) ↔
      GoldLocal.f P S x = y :=
  native_keys_iff_preimage_M4On (gadget_M4CoincidenceOn skewed dev) y x

end OrderNecessity.NativeGold.M4

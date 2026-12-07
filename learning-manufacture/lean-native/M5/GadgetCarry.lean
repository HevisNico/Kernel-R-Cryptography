import M4.Gadget
import M5.Carry
import M5.CellBand
import M5.Wide

/-! # M5 for the native gadget: the real device, without a per-lesson reset of `b`

The gadget, its devices (`Device`), designs (`physDesign`), delays (`delayOf`) and windows
(`winOf`) are M4's. The device now **carries its state** from one lesson to the next
(`devRun`, from `birth`): nothing is reset, in particular not the recovery `b`.

* `CInv dev σ g` (the invariant): every carried cell is at rest, its gains sit on the grid of the
  counts `g`, and its recovery is in its band: `b = 2/25` on race cells (`bandHi = 2/25`),
  `2/25 ≤ b ≤ 11/10` on every other cell.
* `carried_step` (**proved**, from the named obligations below): one admissible lesson keeps the
  invariant and moves the counts by the synchronous `Net` step. Race cells keep `b = 2/25`
  exactly (all their batches are same-date); every other cell's `b` only moves up, by at most
  `1/10` per delivery, and stays below the cap.
* `devRun_inv`, `readOf_devRun` (**proved**): along every admissible history the carried device
  reads exactly `final P S h`.
* `native_keys_iff_preimage_carried` (**proved**, from the named obligations): the key
  equivalence on the real device.

**Named obligations** (hypotheses of the final theorem):
* `SameDateStepWide` (M5/CellBand): M1's same-date step at `b ∈ [7/100, 11/10]`;
* `SkewedFireStepBand Λ (11/10)` (M5/CellBand): the skewed FIRE step at a carried recovery up to
  the cap, with late allowance `Λ`; physically `Λ ≤ 0.31` for a port below its cap
  (`M5/py/consts.py`: `lamL(1.1) = 0.3103`);
* `CarriedTiming dev Λ` (here): the timing certificates of every cell type with late allowance
  `Λ`. M4 proved them for `Λ = 12/5` (`carriedTiming_M4`); for `Λ ≤ 0.31` they are **false**
  for M4's delays (see `M5/results.md`, §2), which is why `M5/results.md` proposes a new
  design. -/

namespace OrderNecessity.NativeGold

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.Batch RecursiveLearning.Native.M4 OrderNecessity.M4 OrderNecessity.M5

set_option linter.unusedSectionVars false

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- The top of the recovery band of each cell type: race cells never leave `2/25`. -/
noncomputable def bandHi : Kind n m → ℝ
  | .r _ _ => 2 / 25
  | _ => 11 / 10

theorem bandHi_le (κ : Kind n m) : bandHi κ ≤ 11 / 10 := by
  cases κ <;> simp only [bandHi] <;> norm_num

variable (P S) in
/-- **The carried invariant** at counts `g`. -/
def CInv (dev : Device n m) (σ : Fin (size n m) → Snapshot 1) (g : State (Port n m)) : Prop :=
  ∀ κ : Kind n m, RestState (dev.θ κ.idx) (σ κ.idx) ∧
    Corr (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K) (σ κ.idx)
      (kc (P := P) (S := S) g κ) ∧
    2 / 25 ≤ (σ κ.idx).x 0 .b ∧ (σ κ.idx).x 0 .b ≤ bandHi κ

variable (P S) in
/-- Birth: every cell at the canonical rest state, at counts `0`, recovery `2/25`. -/
noncomputable def birth (dev : Device n m) : Fin (size n m) → Snapshot 1 :=
  fun c => (realisation P S dev).lessonStart (fun _ => 0) ∅ 0 c

variable (P S) in
/-- **The real device along a history**: the state is carried from lesson to lesson; every
lesson runs on `[0, 30]` in its own clock (see `M5/Carry.lean`). -/
noncomputable def devRun (dev : Device n m) (h : List (Lsn n)) : Fin (size n m) → Snapshot 1 :=
  (realisation P S dev).runFrom 0 30 (birth P S dev) (h.map Lsn.lesson)

variable (P S) in
/-- **Named obligation: the timing certificates with late allowance `Λ`**, for every cell type
at every admissible pair (the hypothesis M4 discharges with `timing_*` for `Λ = 12/5`). -/
def CarriedTiming (dev : Device n m) (Λ : ℝ) : Prop :=
  ∀ {g : State (Port n m)} {L : Lesson (Line n)}, AdmPair P S g L →
    ∀ (dates : Fin (size n m) → List ℝ) (κ : Kind n m),
    (∀ i, i < κ.idx → Spec P S g L i dates) →
    ∀ (a : KernelR.Hybrid.Port → ℝ) (level : ℝ), ArrOK (P := P) (S := S) dev g L dates a κ →
    (997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) → level = dev.level κ.idx →
    TimingL Λ level (Tc (P := P) (S := S) g L κ) a (winOf (decide (L = lessonR)) κ).1
      (winOf (decide (L = lessonR)) κ).2
      ((gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K).score (kc (P := P) (S := S) g κ)
        (Tc (P := P) (S := S) g L κ))
      (fun q => Real.exp ((gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K).z q
        (kc (P := P) (S := S) g κ q)))
      ((physDesign κ).sys.fire (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ))

/-- M4's certificates are `CarriedTiming` with `Λ = 12/5`. -/
theorem carriedTiming_M4 (dev : Device n m) : CarriedTiming P S dev (12 / 5) := by
  intro g L hJ dates κ below a level arrOK lv hl
  subst hl
  have bdd : ∀ q, kc (P := P) (S := S) g κ q ≤ (physDesign κ).K q :=
    fun q => (kc_le_one hJ κ q).trans (physDesign_K κ q)
  obtain ⟨-, cert⟩ := Design.boxMargin (physDesign_cap κ) (physDesign_margin κ)
    (dev.box κ.idx) (dev.lv κ.idx) (dev.thr κ.idx) (dev.gains κ)
  apply TimingL.of_timing
  cases κ with
  | r i v => exact timing_r i v arrOK lv bdd cert
  | ua j y => exact timing_ua j y hJ below arrOK lv
  | ub j y => exact timing_ub j y hJ below arrOK lv
  | d j y => exact timing_d j y hJ below arrOK lv bdd cert
  | t j v i => exact timing_t j v i hJ below arrOK lv
  | o j => exact timing_o j hJ below arrOK lv bdd cert

/-- A native slot outside the ports of a cell is never pulsed. -/
theorem not_mem_Tc {g : State (Port n m)} {L : Lesson (Line n)} {κ : Kind n m}
    {q : KernelR.Hybrid.Port} (h : ∀ p : Port n m, p.kind P = κ → slot p ≠ q) :
    q ∉ Tc (P := P) (S := S) g L κ := by
  intro hq
  unfold Tc at hq
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
  exact h x.1 (kind_of_mem x.2 rfl) rfl

/-- **The step on all three native slots**: at an admissible pair, the design's step on the
native batch is the `Net` step read in the native slots (`step_match` on used slots, `0` on the
free ones). -/
theorem step_kc {g : State (Port n m)} {L : Lesson (Line n)} (hJ : AdmPair P S g L)
    (κ : Kind n m) (q : KernelR.Hybrid.Port) :
    (physDesign κ).sys.step (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ) q =
      kc (P := P) (S := S) ((net P S).step g L) κ q := by
  by_cases h : ∃ p : Port n m, p.kind P = κ ∧ slot p = q
  · obtain ⟨p, hp, rfl⟩ := h
    rw [step_match hJ hp, kc_at hp]
  · push Not at h
    rw [LessonSys.step_not_mem (not_mem_Tc h), kc_free h, kc_free h]

/-- Race cells: every delivery of a lesson arrives on one date (the lesson date). -/
theorem race_same_date {dev : Device n m} {g : State (Port n m)} {L : Lesson (Line n)}
    {dates : Fin (size n m) → List ℝ} {a : KernelR.Hybrid.Port → ℝ} {i : Fin n} {v : Bool}
    (ha : ArrOK (P := P) (S := S) dev g L dates a (.r i v)) :
    ∃ t, ∀ q ∈ Tc (P := P) (S := S) g L (.r i v), a q = t := by
  refine ⟨0, fun q hq => ?_⟩
  obtain ⟨p, hp, -, hq⟩ := ha q hq
  have hk := kind_of_pulsed hp
  rw [hq]
  cases p <;> simp only [Port.kind, reduceCtorEq, Kind.r.injEq] at hk <;>
    obtain ⟨rfl, rfl⟩ := hk <;> rw [arr_line rfl] <;> rfl

/-- **One cell of one lesson, from its carried state.** -/
theorem cell_run_carried {Λ : ℝ} (wide : SameDateStepWide)
    (skewed : SkewedFireStepBand Λ (11 / 10)) (dev : Device n m)
    (ct : CarriedTiming P S dev Λ) {g : State (Port n m)} {L : Lesson (Line n)}
    (hJ : AdmPair P S g L) {σ : Fin (size n m) → Snapshot 1} (inv : CInv P S dev σ g)
    (dates : Fin (size n m) → List ℝ) (j : Fin (size n m))
    (below : ∀ i, i < j → Spec P S g L i dates) :
    ∃ (Pq : List (Delivery 1)) (u : Snapshot 1) (out : List ℝ) (count : ℕ),
      (Pq : Multiset (Delivery 1)) =
        (((realisation P S dev).startFrom σ L 0 j).pending : Multiset (Delivery 1)) +
          incoming (realisation P S dev).route dates j ∧
      Reach ((realisation P S dev).θ j)
        (requeued ((realisation P S dev).startFrom σ L 0 j) Pq) u out count ∧
      RestState ((realisation P S dev).θ j) u ∧ u.time = 0 + 30 ∧ u.pending = [] ∧
      Spec P S g L j (Function.update dates j out) ∧
      ∀ κ : Kind n m, κ.idx = j →
        Corr (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K) u
          (kc (P := P) (S := S) ((net P S).step g L) κ) ∧
        2 / 25 ≤ u.x 0 .b ∧ u.x 0 .b ≤ bandHi κ := by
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
  obtain ⟨capCount, cert⟩ := Design.boxMargin (physDesign_cap κ) (physDesign_margin κ)
    (dev.box κ.idx) (dev.lv κ.idx) (dev.thr κ.idx) (dev.gains κ)
  have lv : 997 / 1000 ≤ dev.level κ.idx ∧ dev.level κ.idx ≤ 1003 / 1000 := by
    obtain ⟨l1, l2⟩ := dev.lv κ.idx; constructor <;> linarith
  have bdd : ∀ q, kc (P := P) (S := S) g κ q ≤ (physDesign κ).K q :=
    fun q => (kc_le_one hJ κ q).trans (physDesign_K κ q)
  obtain ⟨rest0, corr0, bl0, bh0⟩ := inv κ
  let s := requeued (R.startFrom σ L 0 κ.idx) (arrivalQueue (Tc (P := P) (S := S) g L κ) a)
  have state : RestState (dev.θ κ.idx) s :=
    ⟨rest0.main, rest0.aux, rest0.raw, rest0.charge, rest0.sensors, rest0.recovery, rest0.energy,
      rest0.caps⟩
  have corr : Corr (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K) s
      (kc (P := P) (S := S) g κ) := corr0
  have recovery : 7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ 11 / 10 :=
    ⟨by show 7 / 100 ≤ (σ κ.idx).x 0 .b; linarith,
      (show (σ κ.idx).x 0 .b ≤ 11 / 10 from bh0.trans (bandHi_le κ))⟩
  have arr : ∀ q ∈ Tc (P := P) (S := S) g L κ, s.time ≤ a q ∧ a q + 24 ≤ 0 + 30 := by
    intro q hq
    obtain ⟨p, hp, -, he0⟩ := arrOK q hq
    have := arr_bounds (dev := dev) below hp
    rw [he0]
    show (0 : ℝ) ≤ _ ∧ _
    constructor <;> linarith
  have timing := ct hJ dates κ below a (dev.level κ.idx) arrOK lv rfl
  obtain ⟨u, out, count, reach, rested, date, pend, corr2, hout, shape, win, bl, bh, bsame⟩ :=
    cell_step_band wide skewed le_rfl (dev.box κ.idx) (dev.config κ.idx) (dev.lv κ.idx)
      (dev.thr κ.idx) state recovery
      capCount cert corr bdd rfl arr (by show (0 : ℝ) ≤ 0 + 30; norm_num) timing
  refine ⟨_, u, out, count, hq, reach, rested, date, pend, ?_, ?_⟩
  · unfold Spec
    rw [Function.update_self, kindOf_idx]
    refine ⟨?_, ?_⟩
    · rcases shape with h | ⟨t, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, rfl, win t (List.mem_singleton_self t)⟩
    · rw [hout, fire_match hJ κ]
  · intro κ' hκ'
    have e : κ = κ' := (Kind.idx_inj hκ').symm
    subst e
    refine ⟨fun q => (corr2 q).trans ?_, ?_, ?_⟩
    · rw [Design.sys_eq, step_kc hJ κ q]
    · have : 2 / 25 ≤ s.x 0 .b := bl0
      linarith
    · cases κ with
      | r i v =>
        have e := bsame (race_same_date arrOK)
        have : s.x 0 .b ≤ 2 / 25 := bh0
        simp only [bandHi]; linarith
      | _ => simp only [bandHi]; exact rested.recovery.2

/-- **One admissible lesson keeps the carried invariant**, with the counts moving by the
synchronous step. -/
theorem carried_step {Λ : ℝ} (wide : SameDateStepWide) (skewed : SkewedFireStepBand Λ (11 / 10))
    (dev : Device n m) (ct : CarriedTiming P S dev Λ) {g : State (Port n m)}
    {L : Lesson (Line n)} (hJ : AdmPair P S g L) {σ : Fin (size n m) → Snapshot 1}
    (inv : CInv P S dev σ g) :
    CInv P S dev ((realisation P S dev).nextFrom σ L 0 30) ((net P S).step g L) := by
  by_cases pos : 0 < size n m
  · have key := (realisation P S dev).step_from pos (fun p u h => delay_pos p u h) dev.box
      dev.config (fun c => by obtain ⟨κ, rfl⟩ := Kind.idx_surj c; exact (inv κ).1)
      (fun j dates => Spec P S g L j dates)
      (fun j u => ∀ κ : Kind n m, κ.idx = j →
        Corr (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K) u
          (kc (P := P) (S := S) ((net P S).step g L) κ) ∧
        2 / 25 ≤ u.x 0 .b ∧ u.x 0 .b ≤ bandHi κ)
      (fun j dates dates' h sp => by
        unfold Spec at sp ⊢; rw [← h j le_rfl]; exact sp)
      (cell_run_carried wide skewed dev ct hJ inv)
    intro κ
    obtain ⟨fin, rested⟩ := key κ.idx
    exact ⟨rested, fin κ rfl⟩
  · intro κ; exact absurd κ.idx.isLt (by omega)

theorem birth_inv (dev : Device n m) : CInv P S dev (birth P S dev) (fun _ => 0) := by
  intro κ
  refine ⟨Realisation.restSnap_rest (fun q => min_le_right _ _), fun q => ?_, ?_, ?_⟩
  · show (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) ((physDesign (kindOf κ.idx)).K)).z q
      ((realisation P S dev).kOf (fun _ => 0) κ.idx q) = _
    rw [kOf_eq, kindOf_idx]
  · show (2 / 25 : ℝ) ≤ 2 / 25; exact le_rfl
  · show (2 / 25 : ℝ) ≤ bandHi κ
    cases κ <;> simp only [bandHi] <;> norm_num

/-- **The invariant along every admissible history.** -/
theorem devRun_inv {Λ : ℝ} (wide : SameDateStepWide) (skewed : SkewedFireStepBand Λ (11 / 10))
    (dev : Device n m) (ct : CarriedTiming P S dev Λ) {h : List (Lsn n)} (adm : Admissible h) :
    CInv P S dev (devRun P S dev h) (final P S h) := by
  have := (realisation P S dev).run_inv (T := 0) (span := 30) (CInv P S dev)
    (fun g L => ∃ u l, Admissible (u ++ [l]) ∧ g = final P S u ∧ L = Lsn.lesson l)
    (fun σ g L hI hK => carried_step wide skewed dev ct hK hI)
    (h.map Lsn.lesson) (birth P S dev) (fun _ => 0) (birth_inv dev) ?_
  · unfold devRun final
    rw [List.foldl_map] at this
    exact this
  · intro u L w e
    obtain ⟨u', l2, rfl, rfl, e2⟩ := List.map_eq_append_iff.1 e
    obtain ⟨l, w', rfl, rfl, -⟩ := List.map_eq_cons_iff.1 e2
    refine ⟨u', l, admissible_prefix (v := w') (by simpa using adm), ?_, rfl⟩
    unfold final
    rw [List.foldl_map]

/-- **The real device reads the synchronous counts** along every admissible history. -/
theorem readOf_devRun {Λ : ℝ} (wide : SameDateStepWide)
    (skewed : SkewedFireStepBand Λ (11 / 10)) (dev : Device n m) (ct : CarriedTiming P S dev Λ)
    {h : List (Lsn n)} (adm : Admissible h) :
    (realisation P S dev).readOf (devRun P S dev h) = final P S h := by
  have inv := devRun_inv wide skewed dev ct adm
  funext p
  obtain ⟨-, corr, -, -⟩ := inv (p.kind P)
  have cz := corr (slot p)
  rw [kc_at rfl] at cz
  show readK ((devRun P S dev h (p.kind P).idx).x 0 (.z (slot p)))
    (dev.z0 (p.kind P).idx (slot p)) = _
  rw [cz]
  exact readK_grid (final_le_one h p) (z0_lt_cap dev (p.kind P) (slot p))
    (dose_pos (dev.config (p.kind P).idx) (slot p))

end OrderNecessity.NativeGold

namespace OrderNecessity.NativeGold.M5

open RecursiveLearning.Native.M4 OrderNecessity.M4

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- **The native key equivalence on the real device, without a per-lesson reset.** The device
carries its whole state (gains, recovery `b`, charges, reserve) from one lesson to the next
(`devRun`). Hypotheses: a device in the box (`Device`), the single-cell obligations
`SameDateStepWide` and `SkewedFireStepBand Λ (11/10)`, and the timing certificates with late
allowance `Λ` (`CarriedTiming`). -/
theorem native_keys_iff_preimage_carried {Λ : ℝ} (wide : SameDateStepWide)
    (skewed : SkewedFireStepBand Λ (11 / 10)) (dev : Device n m)
    (ct : CarriedTiming P S dev Λ) (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h : List (Lsn n), Admissible h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (realisation P S dev).readOf (devRun P S dev h) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y := by
  rw [← keys_iff_preimage]
  constructor
  · rintro ⟨h, adm, hR, hF, hp, hx⟩
    exact ⟨h, ⟨adm, hR, hF, by rw [← readOf_devRun wide skewed dev ct adm]; exact hp⟩, hx⟩
  · rintro ⟨h, ⟨adm, hR, hF, hp⟩, hx⟩
    exact ⟨h, adm, hR, hF, by rw [readOf_devRun wide skewed dev ct adm]; exact hp, hx⟩

/-- **The invariant `b ∈ band(cell)` along every admissible history**: race cells keep
`b = 2/25`; every other cell has `2/25 ≤ b ≤ 11/10`. -/
theorem band_along {Λ : ℝ} (wide : SameDateStepWide) (skewed : SkewedFireStepBand Λ (11 / 10))
    (dev : Device n m) (ct : CarriedTiming P S dev Λ) {h : List (Lsn n)} (adm : Admissible h)
    (κ : Kind n m) :
    2 / 25 ≤ (devRun P S dev h κ.idx).x 0 .b ∧ (devRun P S dev h κ.idx).x 0 .b ≤ bandHi κ :=
  ((devRun_inv wide skewed dev ct adm) κ).2.2

/-- **The same, with both single-cell obligations discharged** (`M5/Wide.lean`): the only
remaining hypothesis is the timing certificate at late allowance `3/10`. For M4's delays
this certificate is false (the roots reach `O` about `0.8–0.9` after its FIRE in the pair, `E`
and `F` lessons), which is the failure the event-exact simulation shows; see
`M5/Star.lean` for the corrected design. -/
theorem native_keys_iff_preimage_carried_M4 (dev : Device n m)
    (ct : CarriedTiming P S dev (3 / 10)) (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h : List (Lsn n), Admissible h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (realisation P S dev).readOf (devRun P S dev h) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y :=
  native_keys_iff_preimage_carried sameDateStepWide skewedFireStepBand_cap dev ct y x

end OrderNecessity.NativeGold.M5

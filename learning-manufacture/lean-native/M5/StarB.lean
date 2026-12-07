import M5.NetCert

/-! # M5c: the carried invariant with a recovery budget

`CarriedTimingStarB ι dev W Bd NL` is the timing certificate in which the late allowance of cell
`κ` in lesson `l` after the life `u` is computed from a **budget** `Bd u κ` instead of the actual
recovery: `lamOf (min (Bd u κ) (11/10))`. The certificate declares, per lesson and cell, how many
of the cell's pulses may arrive after `T - 1/20` (`NL u l κ`; each raises the recovery by at most
`1/10`, `skewedFireStepCarriedT`), and the budget must grow at least that much. The invariant
carries `b ≤ Bd u κ` along every life of the interface; nothing about the actual recovery is
assumed. This is what makes a finite network certificate possible when some late pulses need
more than the cap allowance `3/10` (the tree's late children need up to `0.37`). -/

namespace OrderNecessity.NativeGold

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.Batch RecursiveLearning.Native.M4 OrderNecessity.M4 OrderNecessity.M5
  RecursiveLearning.Native.M4.Cert

set_option linter.unusedSectionVars false

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

variable (P S) in
/-- **The budgeted timing certificate of `D*`.** -/
def CarriedTimingStarB (ι : Interface n) (dev : Device n m) (W : WinFam n m)
    (Bd : List (Lsn n) → Kind n m → ℝ) (NL : List (Lsn n) → Lsn n → Kind n m → ℕ) : Prop :=
  (∀ g L κ, 0 ≤ (W g L κ).1 ∧ (W g L κ).2 ≤ 5) ∧
  (∀ κ, 2 / 25 ≤ Bd [] κ) ∧
  (∀ u l κ, ι.I (u ++ [l]) → Bd u κ + NL u l κ / 10 ≤ Bd (u ++ [l]) κ) ∧
  ∀ (u : List (Lsn n)) (l : Lsn n), ι.I (u ++ [l]) →
    ∀ (dates : Fin (size n m) → List ℝ) (κ : Kind n m),
    (∀ i, i < κ.idx → SpecW P S W (final P S u) l.lesson i dates) →
    ∀ (a : KernelR.Hybrid.Port → ℝ) (level : ℝ),
    ArrOKS (P := P) (S := S) dev (final P S u) l.lesson dates a κ →
    (997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) → level = dev.level κ.idx →
    TimingStarAtT P S dev W (final P S u) l.lesson κ a level
      (lamOf (min (Bd u κ) (11 / 10))) (lamW (min (Bd u κ) (11 / 10))) (NL u l κ)

/-- **One cell of one lesson of `D*`, from its carried state.** -/
theorem cell_run_carriedSB {ι : Interface n} {W : WinFam n m} {Bd : List (Lsn n) → Kind n m → ℝ}
    {NL : List (Lsn n) → Lsn n → Kind n m → ℕ} (dev : Device n m)
    (ct : CarriedTimingStarB P S ι dev W Bd NL) {u0 : List (Lsn n)} {l0 : Lsn n}
    (hB : ι.I (u0 ++ [l0])) {g : State (Port n m)} {L : Lesson (Line n)}
    (hg : g = final P S u0) (hL : L = l0.lesson)
    {σ : Fin (size n m) → Snapshot 1} (hσ : σ = devRunS P S dev u0) (inv : CInv P S dev σ g)
    (invB : ∀ κ : Kind n m, (σ κ.idx).x 0 .b ≤ Bd u0 κ)
    (dates : Fin (size n m) → List ℝ) (j : Fin (size n m))
    (below : ∀ i, i < j → SpecW P S W g L i dates) :
    ∃ (Pq : List (Delivery 1)) (u : Snapshot 1) (out : List ℝ) (count : ℕ),
      (Pq : Multiset (Delivery 1)) =
        (((realisationStar P S dev).startFrom σ L 0 j).pending : Multiset (Delivery 1)) +
          incoming (realisationStar P S dev).route dates j ∧
      Reach ((realisationStar P S dev).θ j)
        (requeued ((realisationStar P S dev).startFrom σ L 0 j) Pq) u out count ∧
      RestState ((realisationStar P S dev).θ j) u ∧ u.time = 0 + 30 ∧ u.pending = [] ∧
      SpecW P S W g L j (Function.update dates j out) ∧
      ∀ κ : Kind n m, κ.idx = j →
        Corr (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K) u
          (kc (P := P) (S := S) ((net P S).step g L) κ) ∧
        2 / 25 ≤ u.x 0 .b ∧ u.x 0 .b ≤ bandHi κ ∧ u.x 0 .b ≤ Bd u0 κ + NL u0 l0 κ / 10 := by
  classical
  have hJ : AdmPair P S g L := ⟨u0, l0, ι.adm hB, hg, hL⟩
  obtain ⟨κ, rfl⟩ := Kind.idx_surj j
  set R := realisationStar P S dev with hR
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
  have arrOK : ArrOKS (P := P) (S := S) dev g L dates a κ := by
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
    have := arr_boundsS (dev := dev) ct.1 below hp
    rw [he0]
    show (0 : ℝ) ≤ _ ∧ _
    constructor <;> linarith
  have sB : s.x 0 .b ≤ Bd u0 κ := by subst hσ; exact invB κ
  have bb1 : 7 / 100 ≤ min (Bd u0 κ) (11 / 10) := le_min (by linarith [recovery.1]) (by norm_num)
  have bb2 : min (Bd u0 κ) (11 / 10) ≤ 11 / 10 := min_le_right _ _
  have timing : TimingStarAtT P S dev W g L κ a (dev.level κ.idx)
      (lamOf (min (Bd u0 κ) (11 / 10))) (lamW (min (Bd u0 κ) (11 / 10))) (NL u0 l0 κ) := by
    have := ct.2.2.2 u0 l0 hB dates κ (by subst hg hL; exact below) a (dev.level κ.idx)
      (by subst hg hL; exact arrOK) lv rfl
    subst hg hL; exact this
  obtain ⟨u, out, count, reach, rested, date, pend, corr2, hout, shape, win, bl, bh, bsame⟩ :=
    cell_step_bandT sameDateStepWide (lamT_eq ▸ skewedFireStepBandT_at bb1)
      (skewedFireStepBandW_at bb1) bb2 (dev.box κ.idx)
      (dev.config κ.idx) (dev.lv κ.idx) (dev.thr κ.idx) state ⟨recovery.1, le_min sB recovery.2⟩
      capCount cert corr bdd rfl arr (by show (0 : ℝ) ≤ 0 + 30; norm_num) timing
  refine ⟨_, u, out, count, hq, reach, rested, date, pend, ?_, ?_⟩
  · unfold SpecW
    rw [Function.update_self, kindOf_idx]
    refine ⟨?_, ?_⟩
    · rcases shape with h | ⟨t, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, rfl, win t (List.mem_singleton_self t)⟩
    · rw [hout, fire_match hJ κ]
  · intro κ' hκ'
    have e : κ = κ' := (Kind.idx_inj hκ').symm
    subst e
    refine ⟨fun q => (corr2 q).trans ?_, ?_, ?_, ?_⟩
    · rw [Design.sys_eq, step_kc hJ κ q]
    · have : 2 / 25 ≤ s.x 0 .b := bl0
      linarith
    · cases κ with
      | r i v =>
        have e := bsame (race_same_dateS arrOK)
        have : s.x 0 .b ≤ 2 / 25 := bh0
        simp only [bandHi]; linarith
      | _ => simp only [bandHi]; exact rested.recovery.2
    · show u.x 0 .b ≤ _
      have : s.x 0 .b ≤ Bd u0 κ := sB
      linarith

/-- **One lesson of the bounded interface keeps the carried invariant** of `D*`. -/
theorem carried_stepSB {ι : Interface n} {W : WinFam n m} {Bd : List (Lsn n) → Kind n m → ℝ}
    {NL : List (Lsn n) → Lsn n → Kind n m → ℕ} (dev : Device n m)
    (ct : CarriedTimingStarB P S ι dev W Bd NL) {u0 : List (Lsn n)} {l0 : Lsn n}
    (hB : ι.I (u0 ++ [l0])) {g : State (Port n m)} {L : Lesson (Line n)}
    (hg : g = final P S u0) (hL : L = l0.lesson)
    {σ : Fin (size n m) → Snapshot 1} (hσ : σ = devRunS P S dev u0) (inv : CInv P S dev σ g)
    (invB : ∀ κ : Kind n m, (σ κ.idx).x 0 .b ≤ Bd u0 κ) :
    CInv P S dev ((realisationStar P S dev).nextFrom σ L 0 30) ((net P S).step g L) ∧
      ∀ κ : Kind n m, ((realisationStar P S dev).nextFrom σ L 0 30 κ.idx).x 0 .b ≤
        Bd (u0 ++ [l0]) κ := by
  by_cases pos : 0 < size n m
  · have key := (realisationStar P S dev).step_from pos
      (fun p u h => (delayStar_cell (P := P) (S := S) p u h).1) dev.box
      dev.config (fun c => by obtain ⟨κ, rfl⟩ := Kind.idx_surj c; exact (inv κ).1)
      (fun j dates => SpecW P S W g L j dates)
      (fun j u => ∀ κ : Kind n m, κ.idx = j →
        Corr (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K) u
          (kc (P := P) (S := S) ((net P S).step g L) κ) ∧
        2 / 25 ≤ u.x 0 .b ∧ u.x 0 .b ≤ bandHi κ ∧ u.x 0 .b ≤ Bd u0 κ + NL u0 l0 κ / 10)
      (fun j dates dates' h sp => by
        unfold SpecW at sp ⊢; rw [← h j le_rfl]; exact sp)
      (cell_run_carriedSB dev ct hB hg hL hσ inv invB)
    refine ⟨fun κ => ?_, fun κ => ?_⟩
    · obtain ⟨fin, rested⟩ := key κ.idx
      obtain ⟨c1, c2, c3, -⟩ := fin κ rfl
      exact ⟨rested, c1, c2, c3⟩
    · obtain ⟨fin, -⟩ := key κ.idx
      exact (fin κ rfl).2.2.2.trans (ct.2.2.1 u0 l0 κ hB)
  · exact ⟨fun κ => absurd κ.idx.isLt (by omega), fun κ => absurd κ.idx.isLt (by omega)⟩

/-- **The carried invariant with its recovery budget**, along every life of the interface. -/
theorem devRun_invSB {ι : Interface n} {W : WinFam n m} {Bd : List (Lsn n) → Kind n m → ℝ}
    {NL : List (Lsn n) → Lsn n → Kind n m → ℕ} (dev : Device n m)
    (ct : CarriedTimingStarB P S ι dev W Bd NL) {h : List (Lsn n)} (adm : ι.I h) :
    CInv P S dev (devRunS P S dev h) (final P S h) ∧
      ∀ κ : Kind n m, (devRunS P S dev h κ.idx).x 0 .b ≤ Bd h κ := by
  induction h using List.reverseRecOn with
  | nil =>
    refine ⟨birth_invS dev, fun κ => ?_⟩
    show (2 / 25 : ℝ) ≤ Bd [] κ
    exact ct.2.1 κ
  | append_singleton v l ih =>
    obtain ⟨hv, hb⟩ := ih (ι.pre adm)
    have e1 : devRunS P S dev (v ++ [l]) =
        (realisationStar P S dev).nextFrom (devRunS P S dev v) l.lesson 0 30 := by
      unfold devRunS; rw [List.map_append, runFrom_append]; rfl
    have e2 : final P S (v ++ [l]) = (net P S).step (final P S v) l.lesson := by
      unfold final; rw [List.foldl_append]; rfl
    rw [e1, e2]
    exact carried_stepSB dev ct adm rfl rfl rfl hv hb

/-- The device reads the synchronous counts along every life of the interface. -/
theorem readOf_devRunSB {ι : Interface n} {W : WinFam n m} {Bd : List (Lsn n) → Kind n m → ℝ}
    {NL : List (Lsn n) → Lsn n → Kind n m → ℕ} (dev : Device n m)
    (ct : CarriedTimingStarB P S ι dev W Bd NL) {h : List (Lsn n)} (adm : ι.I h) :
    (realisationStar P S dev).readOf (devRunS P S dev h) = final P S h := by
  have inv := (devRun_invSB dev ct adm).1
  funext p
  obtain ⟨-, corr, -, -⟩ := inv (p.kind P)
  have cz := corr (slot p)
  rw [kc_at rfl] at cz
  show readK ((devRunS P S dev h (p.kind P).idx).x 0 (.z (slot p)))
    (dev.z0 (p.kind P).idx (slot p)) = _
  rw [cz]
  exact readK_grid (final_le_one h p) (z0_lt_cap dev (p.kind P) (slot p))
    (dose_pos (dev.config (p.kind P).idx) (slot p))

/-- **The key equivalence from the budgeted certificate**, on the interface `ι`. -/
theorem native_keys_iff_preimage_starB {ι : Interface n} {W : WinFam n m}
    {Bd : List (Lsn n) → Kind n m → ℝ} {NL : List (Lsn n) → Lsn n → Kind n m → ℕ}
    (dev : Device n m) (ct : CarriedTimingStarB P S ι dev W Bd NL) (y : Fin m → Bool)
    (x : Fin n → Bool) :
    (∃ h : List (Lsn n), ι.I h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (realisationStar P S dev).readOf (devRunS P S dev h) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y := by
  constructor
  · rintro ⟨h, adm, hR, hF, hp, rfl⟩
    exact key_gives_preimage ⟨ι.adm adm, hR, hF, by rw [← readOf_devRunSB dev ct adm]; exact hp⟩
  · intro hx
    obtain ⟨-, hR, hF, hxx, -⟩ := realisable (P := P) (S := S) x
    refine ⟨honest x, ι.hon x, hR, hF, ?_, hxx⟩
    rw [readOf_devRunSB dev ct (ι.hon x)]
    exact (preimage_gives_key hx).2.2.2

end OrderNecessity.NativeGold

namespace OrderNecessity.NativeGold

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.Batch RecursiveLearning.Native.M4 OrderNecessity.M4 OrderNecessity.M5
  RecursiveLearning.Native.M4.Cert

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

variable (P S) in
/-- **The budgeted network certificate**: rational windows `WQ`, a certificate function `C`
(local batch, plan, allowance per lesson and cell) and a recovery budget `Bd`: the budget starts
at `2/25`, grows by the plan's declared late pulses (`planNL`, tenths), every local check passes,
every batch covers its cell, and every allowance is below `lamOf` and `lamW` of the budget. -/
def NetCertB (ι : Interface n) (dev : Device n m) (WQ : WinQ n m)
    (C : List (Lsn n) → Lsn n → Kind n m → Batch × Plan × ℚ)
    (Bd : List (Lsn n) → Kind n m → ℝ) : Prop :=
  (∀ g L κ, (0 : ℚ) ≤ (WQ g L κ).1 ∧ (WQ g L κ).2 ≤ 5) ∧
  (∀ κ, 2 / 25 ≤ Bd [] κ) ∧
  (∀ u l κ, ι.I (u ++ [l]) →
    Bd u κ + (planNL (C u l κ).1 (C u l κ).2.1 : ℝ) / 10 ≤ Bd (u ++ [l]) κ) ∧
  ∀ (u : List (Lsn n)) (l : Lsn n), ι.I (u ++ [l]) → ∀ κ : Kind n m,
    Covers P S dev WQ (final P S u) l.lesson κ (C u l κ).1 ∧
    planOK (C u l κ).1 (C u l κ).2.1
      ((physDesign κ).sys.fire (kc (P := P) (S := S) (final P S u) κ)
        (Tc (P := P) (S := S) (final P S u) l.lesson κ)) (C u l κ).2.2
      (WQ (final P S u) l.lesson κ).1 (WQ (final P S u) l.lesson κ).2 = true ∧
    ((C u l κ).2.2 : ℝ) ≤ lamOf (min (Bd u κ) (11 / 10)) ∧
    ((C u l κ).2.2 : ℝ) ≤ lamW (min (Bd u κ) (11 / 10))

/-- **Soundness of the budgeted network certificate.** -/
theorem netCertB_sound {ι : Interface n} {dev : Device n m} {WQ : WinQ n m}
    {C : List (Lsn n) → Lsn n → Kind n m → Batch × Plan × ℚ} {Bd : List (Lsn n) → Kind n m → ℝ}
    (nc : NetCertB P S ι dev WQ C Bd) :
    CarriedTimingStarB P S ι dev WQ.toR Bd (fun u l κ => planNL (C u l κ).1 (C u l κ).2.1) := by
  refine ⟨fun g L κ => ⟨by simp only [WinQ.toR]; exact_mod_cast (nc.1 g L κ).1,
    by simp only [WinQ.toR]; exact_mod_cast (nc.1 g L κ).2⟩, nc.2.1, nc.2.2.1, ?_⟩
  intro u l hB dates κ below a level arr lv e
  obtain ⟨⟨hon, hline, hcell, hgain⟩, ok, hΛ1, hΛ2⟩ := nc.2.2.2 u l hB κ
  have hS : ∀ q, q ∈ Tc (P := P) (S := S) (final P S u) l.lesson κ ↔ ((C u l κ).1 q).on = true :=
    fun q => (hon q).symm
  have ha : ∀ q ∈ Tc (P := P) (S := S) (final P S u) l.lesson κ,
      (((C u l κ).1 q).alo : ℝ) ≤ a q ∧ a q ≤ ((C u l κ).1 q).ahi := by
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
  exact TimingT.mono (planOK_sound ok hS ha hgain lv) hΛ1 hΛ2 le_rfl

/-- **The key equivalence on the real device of `D*` from a budgeted network certificate**, on
any interface (in particular on every admissible history, `ifaceAll`). -/
theorem native_keys_iff_preimage_certB {ι : Interface n} {WQ : WinQ n m}
    {C : List (Lsn n) → Lsn n → Kind n m → Batch × Plan × ℚ} {Bd : List (Lsn n) → Kind n m → ℝ}
    (dev : Device n m) (nc : NetCertB P S ι dev WQ C Bd) (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h : List (Lsn n), ι.I h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (realisationStar P S dev).readOf (devRunS P S dev h) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y :=
  native_keys_iff_preimage_starB dev (netCertB_sound nc) y x

end OrderNecessity.NativeGold

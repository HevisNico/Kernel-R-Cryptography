import M5.Star
import M5.CellT

/-! # M5c: the key equivalence of `D*` from the sharp timing certificate

`CarriedTimingStarT` is `CarriedTimingStar` with M4's crude skewed timing replaced by the sharp
form `TimingT` (FIRE lower bound by a date `T`, late pulses measured from `T`). It is implied by
`CarriedTimingStar` (`CarriedTimingStar.toT`), and is the statement the cell-level certificates
of `M5/Cert.lean` produce. The invariant and the key equivalence are re-derived from it. -/

namespace OrderNecessity.NativeGold

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.Batch RecursiveLearning.Native.M4 OrderNecessity.M4 OrderNecessity.M5

set_option linter.unusedSectionVars false

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

theorem lamT_eq {b : ℝ} : lamT b = lamOf b := rfl

/-- **An interface**: a prefix-closed set of admissible histories containing every honest key.
`ifaceB` is the bounded interface of `M5b` (`AdmissibleB`); `ifaceAll` is every admissible
history. -/
structure Interface (n : ℕ) where
  I : List (Lsn n) → Prop
  pre : ∀ {u v : List (Lsn n)}, I (u ++ v) → I u
  adm : ∀ {h : List (Lsn n)}, I h → Admissible h
  hon : ∀ x : Fin n → Bool, I (honest x)

/-- The bounded interface. -/
def ifaceB : Interface n := ⟨AdmissibleB, admissibleB_prefix, fun h => h.1, honest_admissibleB⟩

/-- Every admissible history. -/
def ifaceAll : Interface n := ⟨Admissible, admissible_prefix, id, fun x => (honest_admissibleB x).1⟩

variable (P S) in
/-- The sharp timing data of cell `κ` of `D*`. -/
def TimingStarAtT (dev : Device n m) (W : WinFam n m) (g : State (Port n m)) (L : Lesson (Line n))
    (κ : Kind n m) (a : KernelR.Hybrid.Port → ℝ) (level Λ Λw : ℝ) (nl : ℕ := 3) : Prop :=
  TimingT Λ Λw nl level (Tc (P := P) (S := S) g L κ) a (W g L κ).1 (W g L κ).2
    ((gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K).score (kc (P := P) (S := S) g κ)
      (Tc (P := P) (S := S) g L κ))
    (fun q => Real.exp ((gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K).z q
      (kc (P := P) (S := S) g κ q)))
    ((physDesign κ).sys.fire (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ))

theorem TimingStarAt.toT {dev : Device n m} {W : WinFam n m} {g : State (Port n m)}
    {L : Lesson (Line n)} {κ : Kind n m} {a : KernelR.Hybrid.Port → ℝ} {level Λ Λw : ℝ}
    (h : TimingStarAt P S dev W g L κ a level Λ) : TimingStarAtT P S dev W g L κ a level Λ Λw :=
  TimingT.of_timingL rfl (fun _ => (Real.exp_pos _).le)
    (by simpa using Finset.card_le_univ (Tc (P := P) (S := S) g L κ)) h

variable (P S) in
/-- **The sharp timing certificate of `D*` on the real device.** For every lesson `l` of a life
`u ++ [l]` of the bounded interface and every cell `κ`: with structure-aware windows `W` (in
`[0, 5]`), the timing data of `κ` satisfy `TimingT` with the late allowances `lamOf b` (a leading
pulse) and `lamW b` (none) of the recovery `b ≥ 2/25` that `κ` carries into the lesson. -/
def CarriedTimingStarI (ι : Interface n) (dev : Device n m) (W : WinFam n m) : Prop :=
  (∀ g L κ, 0 ≤ (W g L κ).1 ∧ (W g L κ).2 ≤ 5) ∧
  ∀ (u : List (Lsn n)) (l : Lsn n), ι.I (u ++ [l]) →
    ∀ (dates : Fin (size n m) → List ℝ) (κ : Kind n m),
    (∀ i, i < κ.idx → SpecW P S W (final P S u) l.lesson i dates) →
    ∀ (a : KernelR.Hybrid.Port → ℝ) (level : ℝ),
    ArrOKS (P := P) (S := S) dev (final P S u) l.lesson dates a κ →
    (997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) → level = dev.level κ.idx →
    2 / 25 ≤ (devRunS P S dev u κ.idx).x 0 .b →
    TimingStarAtT P S dev W (final P S u) l.lesson κ a level
      (lamOf ((devRunS P S dev u κ.idx).x 0 .b)) (lamW ((devRunS P S dev u κ.idx).x 0 .b))


variable (P S) in
/-- The sharp certificate on the bounded interface. -/
abbrev CarriedTimingStarT (dev : Device n m) (W : WinFam n m) : Prop :=
  CarriedTimingStarI P S ifaceB dev W

/-- The old certificate implies the sharp one. -/
theorem CarriedTimingStar.toT {dev : Device n m} {W : WinFam n m}
    (h : CarriedTimingStar P S dev W) : CarriedTimingStarT P S dev W :=
  ⟨h.1, fun u l hB dates κ below a level arr lv e _ =>
    (h.2 u l hB dates κ below a level arr lv e).toT⟩

/-- **One cell of one lesson of `D*`, from its carried state.** -/
theorem cell_run_carriedST {ι : Interface n} {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStarI P S ι dev W) {u0 : List (Lsn n)} {l0 : Lsn n}
    (hB : ι.I (u0 ++ [l0])) {g : State (Port n m)} {L : Lesson (Line n)}
    (hg : g = final P S u0) (hL : L = l0.lesson)
    {σ : Fin (size n m) → Snapshot 1} (hσ : σ = devRunS P S dev u0) (inv : CInv P S dev σ g)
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
        2 / 25 ≤ u.x 0 .b ∧ u.x 0 .b ≤ bandHi κ := by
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
  have timing : TimingStarAtT P S dev W g L κ a (dev.level κ.idx) (lamOf (s.x 0 .b))
      (lamW (s.x 0 .b)) := by
    have := ct.2 u0 l0 hB dates κ (by subst hg hL; exact below) a (dev.level κ.idx)
      (by subst hg hL; exact arrOK) lv rfl (by subst hσ; exact bl0)
    subst hg hL hσ; exact this
  obtain ⟨u, out, count, reach, rested, date, pend, corr2, hout, shape, win, bl, bh, bsame⟩ :=
    cell_step_bandT sameDateStepWide (lamT_eq ▸ skewedFireStepBandT_at recovery.1)
      (skewedFireStepBandW_at recovery.1) recovery.2 (dev.box κ.idx)
      (dev.config κ.idx) (dev.lv κ.idx) (dev.thr κ.idx) state ⟨recovery.1, le_rfl⟩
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
    refine ⟨fun q => (corr2 q).trans ?_, ?_, ?_⟩
    · rw [Design.sys_eq, step_kc hJ κ q]
    · have : 2 / 25 ≤ s.x 0 .b := bl0
      linarith
    · cases κ with
      | r i v =>
        have e := bsame (race_same_dateS arrOK)
        have : s.x 0 .b ≤ 2 / 25 := bh0
        simp only [bandHi]; linarith
      | _ => simp only [bandHi]; exact rested.recovery.2

/-- **One lesson of the bounded interface keeps the carried invariant** of `D*`. -/
theorem carried_stepST {ι : Interface n} {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStarI P S ι dev W) {u0 : List (Lsn n)} {l0 : Lsn n}
    (hB : ι.I (u0 ++ [l0])) {g : State (Port n m)} {L : Lesson (Line n)}
    (hg : g = final P S u0) (hL : L = l0.lesson)
    {σ : Fin (size n m) → Snapshot 1} (hσ : σ = devRunS P S dev u0) (inv : CInv P S dev σ g) :
    CInv P S dev ((realisationStar P S dev).nextFrom σ L 0 30) ((net P S).step g L) := by
  by_cases pos : 0 < size n m
  · have key := (realisationStar P S dev).step_from pos
      (fun p u h => (delayStar_cell (P := P) (S := S) p u h).1) dev.box
      dev.config (fun c => by obtain ⟨κ, rfl⟩ := Kind.idx_surj c; exact (inv κ).1)
      (fun j dates => SpecW P S W g L j dates)
      (fun j u => ∀ κ : Kind n m, κ.idx = j →
        Corr (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K) u
          (kc (P := P) (S := S) ((net P S).step g L) κ) ∧
        2 / 25 ≤ u.x 0 .b ∧ u.x 0 .b ≤ bandHi κ)
      (fun j dates dates' h sp => by
        unfold SpecW at sp ⊢; rw [← h j le_rfl]; exact sp)
      (cell_run_carriedST dev ct hB hg hL hσ inv)
    intro κ
    obtain ⟨fin, rested⟩ := key κ.idx
    exact ⟨rested, fin κ rfl⟩
  · intro κ; exact absurd κ.idx.isLt (by omega)

/-- **The carried invariant of `D*` along every history of the bounded interface**: every cell
at rest, on the grid of the synchronous counts, with its recovery in its band (`b = 2/25` on
race cells, `2/25 ≤ b ≤ 11/10` elsewhere). -/
theorem devRun_invST {ι : Interface n} {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStarI P S ι dev W) {h : List (Lsn n)} (adm : ι.I h) :
    CInv P S dev (devRunS P S dev h) (final P S h) := by
  induction h using List.reverseRecOn with
  | nil => exact birth_invS dev
  | append_singleton v l ih =>
    have hv := ih (ι.pre adm)
    have e1 : devRunS P S dev (v ++ [l]) =
        (realisationStar P S dev).nextFrom (devRunS P S dev v) l.lesson 0 30 := by
      unfold devRunS; rw [List.map_append, runFrom_append]; rfl
    have e2 : final P S (v ++ [l]) = (net P S).step (final P S v) l.lesson := by
      unfold final; rw [List.foldl_append]; rfl
    rw [e1, e2]
    exact carried_stepST dev ct adm rfl rfl rfl hv

/-- The real device of `D*` reads the synchronous counts along the bounded interface. -/
theorem readOf_devRunST {ι : Interface n} {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStarI P S ι dev W) {h : List (Lsn n)} (adm : ι.I h) :
    (realisationStar P S dev).readOf (devRunS P S dev h) = final P S h := by
  have inv := devRun_invST dev ct adm
  funext p
  obtain ⟨-, corr, -, -⟩ := inv (p.kind P)
  have cz := corr (slot p)
  rw [kc_at rfl] at cz
  show readK ((devRunS P S dev h (p.kind P).idx).x 0 (.z (slot p)))
    (dev.z0 (p.kind P).idx (slot p)) = _
  rw [cz]
  exact readK_grid (final_le_one h p) (z0_lt_cap dev (p.kind P) (slot p))
    (dose_pos (dev.config (p.kind P).idx) (slot p))

end OrderNecessity.NativeGold

namespace OrderNecessity.NativeGold.M5

open RecursiveLearning.Native.M4 OrderNecessity.M4

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- **The native key equivalence on the real device of `D*`, across a whole life.** The device
carries its whole state — gains, recovery `b`, charges, reserve — from one lesson to the next
(`devRunS`); nothing is reset. Hypotheses: a device in the ±0.3 % box (`Device`) and the
timing certificate of `D*` (`CarriedTimingStarT`: structure-aware windows, late allowance
`lamOf b` at the recovery `b` the cell actually carries). The single-cell steps at any carried recovery are theorems (`M5/Wide.lean`). -/
theorem native_keys_iff_preimage_starT {ι : Interface n} {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStarI P S ι dev W) (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h : List (Lsn n), ι.I h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (realisationStar P S dev).readOf (devRunS P S dev h) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y := by
  constructor
  · rintro ⟨h, adm, hR, hF, hp, rfl⟩
    exact key_gives_preimage ⟨ι.adm adm, hR, hF, by rw [← readOf_devRunST dev ct adm]; exact hp⟩
  · intro hx
    obtain ⟨-, hR, hF, hxx, -⟩ := realisable (P := P) (S := S) x
    refine ⟨honest x, ι.hon x, hR, hF, ?_, hxx⟩
    rw [readOf_devRunST dev ct (ι.hon x)]
    exact (preimage_gives_key hx).2.2.2

end OrderNecessity.NativeGold.M5

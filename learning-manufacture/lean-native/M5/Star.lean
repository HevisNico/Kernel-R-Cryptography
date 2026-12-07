import M5.GadgetCarry

/-! # M5, corrected: the native gadget on the real device, with the guard after the roots

**Design `D*`** (`realisationStar`): M4's devices (`Device`), designs (`physDesign`) and delays,
except that line `e` reaches the readout guard `oE` at `49/20` (M4: `7/10`). With M4's guard
the readout `O` fires `≈ 0.45` after `oE`, and the two roots of the tree arrive `0.8–0.9` after
that FIRE in every tree-active pair lesson, in `E` and in `F`: two protected MARK sections per
such lesson raise `b_O` by `1/10` each, and from `b_O ≈ 0.65` the roots' ERROR sections outlast
the shortened refractory period and write both readout ports. Moving the guard behind the roots
makes them early pulses: their ERROR sections start after the FIRE whatever `b` is. Nothing else
needs to change (simulation, `M5b/results.md`).

**What is proved here** (fully, nothing assumed beyond the hypotheses below):
* `devRun_invS`: along every history of the bounded interface (`AdmissibleB`), the carried device
  of `D*` keeps every cell at rest, on the grid of the synchronous counts, with
  `b = 2/25` on race cells and `2/25 ≤ b ≤ 11/10` elsewhere (the recovery is carried, never
  reset);
* `native_keys_iff_preimage_star`: the key equivalence on the real device of `D*`.

**Hypothesis** (named, not proved): `CarriedTimingStar dev W`, the timing certificate of `D*`
with **structure-aware windows** `W g L κ` (a FIRE window per admissible pair and cell) and the
late allowance `lamOf b` of `Skew.skewedFireStepCarried` at the recovery `b` the cell carries
into the lesson (`≥ 0.30` even at the cap, `lamOf_cap`). M4's
`P`-uniform interval windows cannot certify it (the tree's 1-child / 2-children latency spread
alone is `≈ 0.12` per level); for a fixed device the windows of the actual FIRE dates can be
taken as narrow as the rest-band uncertainty. The event-exact simulation of `M5b` checks its
content (no late pulse beyond `0.27` after a FIRE, no protected MARK at a learning port whose
ERROR overlaps READY) over bounded histories at the corners of the box.

**Interface** (`AdmissibleB`): `Admissible`, each pair presented at most twice, `E`, `R`, `F` at
most once each — the shape of the honest key. This bound is needed by the *proof*, not by the
device: on unbounded histories the guard `oE`, already at its `Net` cap, can collect extra
doses (an observationally irrelevant change, read as count `1`), which takes it off the exact
grid that the invariant `CInv` tracks. -/

namespace OrderNecessity.NativeGold

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.Batch RecursiveLearning.Native.M4 OrderNecessity.M4 OrderNecessity.M5

set_option linter.unusedSectionVars false

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- The delays of `D*`: M4's, with the guard `oE` at `49/20`. -/
noncomputable def delayStar : Port n m → ℝ
  | .oE _ => 49 / 20
  | p => delayOf p

variable (P S) in
/-- **The native realisation of `D*`** by a device. -/
noncomputable def realisationStar (dev : Device n m) : Realisation (net P S) :=
  ⟨slot, delayStar, dev.θ, dev.level, dev.z0, fun c => (physDesign (kindOf c)).K⟩

/-- Structure-aware FIRE windows: one per state, lesson and cell. -/
abbrev WinFam (n m : ℕ) := State (Port n m) → Lesson (Line n) → Kind n m → ℝ × ℝ

variable (P S) in
/-- The timing description of a cell with the windows `W`. -/
def SpecW (W : WinFam n m) (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin (size n m))
    (dates : Fin (size n m) → List ℝ) : Prop :=
  (dates j = [] ∨ ∃ t, dates j = [t] ∧ (W g L (kindOf j)).1 ≤ t ∧ t ≤ (W g L (kindOf j)).2) ∧
  (dates j = [] ↔ (net P S).fires g L j = false)

/-- The arrival hypothesis for `D*`. -/
def ArrOKS (dev : Device n m) (g : State (Port n m)) (L : Lesson (Line n))
    (dates : Fin (size n m) → List ℝ) (a : KernelR.Hybrid.Port → ℝ) (κ : Kind n m) : Prop :=
  ∀ q ∈ Tc (P := P) (S := S) g L κ, ∃ p ∈ (net P S).pulsed g L κ.idx,
    slot p = q ∧ a q = (realisationStar P S dev).arrDate 0 dates p

/-- **The bounded interface**: the honest key's shape. -/
def AdmissibleB (h : List (Lsn n)) : Prop :=
  Admissible h ∧ (∀ i, count i h ≤ 2) ∧ h.count Lsn.E ≤ 1 ∧ h.count Lsn.R ≤ 1 ∧
    h.count Lsn.F ≤ 1

theorem admissibleB_prefix {u v : List (Lsn n)} (h : AdmissibleB (u ++ v)) : AdmissibleB u := by
  obtain ⟨adm, c, e, r, f⟩ := h
  refine ⟨admissible_prefix adm, fun i => ?_, ?_, ?_, ?_⟩
  · have := c i; rw [count_append] at this; omega
  · have := e; rw [List.count_append] at this; omega
  · have := r; rw [List.count_append] at this; omega
  · have := f; rw [List.count_append] at this; omega

variable (P S) in
/-- Admissible pairs of the bounded interface. -/
def AdmPairB (g : State (Port n m)) (L : Lesson (Line n)) : Prop :=
  ∃ u l, AdmissibleB (u ++ [l]) ∧ g = final P S u ∧ L = Lsn.lesson l

theorem AdmPairB.adm {g : State (Port n m)} {L : Lesson (Line n)} (h : AdmPairB P S g L) :
    AdmPair P S g L := by
  obtain ⟨u, l, hb, hg, hL⟩ := h
  exact ⟨u, l, hb.1, hg, hL⟩

/-- **The late allowance at a carried recovery `b`** (from `Skew.skewedFireStepCarried`):
`log (5/2) / min (11/10) (b + 1/5) - 0.53`. It is `≥ 2.5` at `b ≤ 1/10`, `≥ 0.52` at `b ≤ 0.68`
and `≥ 0.30` at the cap. -/
noncomputable def lamOf (b : ℝ) : ℝ := 9162 / 10000 / min (11 / 10) (b + 1 / 5) - 530 / 1000

theorem lamOf_cap {b : ℝ} (hb : 0 ≤ b) : 3 / 10 ≤ lamOf b := by
  unfold lamOf
  have h : 0 < min (11 / 10 : ℝ) (b + 1 / 5) := lt_min (by norm_num) (by linarith)
  rw [le_sub_iff_add_le, le_div_iff₀ h]; nlinarith [min_le_left (11 / 10 : ℝ) (b + 1 / 5)]

variable (P S) in
/-- The timing data of cell `κ` of `D*` in lesson `L` at state `g`, windows `W`, allowance `Λ`. -/
def TimingStarAt (dev : Device n m) (W : WinFam n m) (g : State (Port n m)) (L : Lesson (Line n))
    (κ : Kind n m) (a : KernelR.Hybrid.Port → ℝ) (level Λ : ℝ) : Prop :=
  TimingL Λ level (Tc (P := P) (S := S) g L κ) a (W g L κ).1 (W g L κ).2
    ((gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K).score (kc (P := P) (S := S) g κ)
      (Tc (P := P) (S := S) g L κ))
    (fun q => Real.exp ((gridOf (dev.θ κ.idx) (dev.z0 κ.idx) (physDesign κ).K).z q
      (kc (P := P) (S := S) g κ q)))
    ((physDesign κ).sys.fire (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ))

end OrderNecessity.NativeGold

namespace RecursiveLearning.Native.M4
open KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.M4.Skew

/-- **The skewed FIRE step from a carried recovery `≤ b`, with the allowance `lamOf b`.** -/
theorem skewedFireStepBand_at {b : ℝ} (hb : 7 / 100 ≤ b) :
    SkewedFireStepBand (OrderNecessity.NativeGold.lamOf b) b := by
  intro θ level rest lo hi s S a p0 box config lvB thrB state recovery queue hp0 arr l0 l1 h0 h1
    below above H1 H2
  have Bpos : 0 < min (11 / 10 : ℝ) (b + 1 / 5) := lt_min (by norm_num) (by linarith)
  have card : ((S.card : ℝ) - 1) / 10 ≤ 1 / 5 := by
    have : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    have : (S.card : ℝ) ≤ 3 := by exact_mod_cast this
    linarith
  obtain ⟨u, tf, count, r, rested, date, pd, z, hlo, hhi, bl, bh, -⟩ :=
    skewedFireStepCarried (Bm := min (11 / 10) (b + 1 / 5)) box config lvB thrB state recovery.1
      (min_le_min le_rfl (by linarith [recovery.2]))
      (by
        unfold OrderNecessity.NativeGold.lamOf
        have e : 9162 / 10000 / min (11 / 10 : ℝ) (b + 1 / 5) * min (11 / 10) (b + 1 / 5) =
            9162 / 10000 := div_mul_cancel₀ _ Bpos.ne'
        have f : (9162 / 10000 / min (11 / 10 : ℝ) (b + 1 / 5) - 530 / 1000 + 529 / 1000) *
            min (11 / 10) (b + 1 / 5) = 9162 / 10000 / min (11 / 10 : ℝ) (b + 1 / 5) *
            min (11 / 10) (b + 1 / 5) - min (11 / 10) (b + 1 / 5) / 1000 := by ring
        rw [f, e]; linarith)
      queue hp0 arr l0 l1 h0 h1 below (above_of_leader hp0 h0 h1 above) H1 H2
  refine ⟨u, tf, count, r, rested, date, pd, z, hlo, hhi, bl, ?_⟩
  exact bh.trans ((min_le_right _ _).trans (by linarith))

end RecursiveLearning.Native.M4

namespace OrderNecessity.NativeGold

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.Batch RecursiveLearning.Native.M4 OrderNecessity.M4 OrderNecessity.M5

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

variable (P S) in
/-- Birth of `D*`: every cell at the canonical rest state, counts `0`, recovery `2/25`. -/
noncomputable def birthS (dev : Device n m) : Fin (size n m) → Snapshot 1 :=
  fun c => (realisationStar P S dev).lessonStart (fun _ => 0) ∅ 0 c

variable (P S) in
/-- **The real device of `D*` along a history**: the state is carried from lesson to lesson. -/
noncomputable def devRunS (dev : Device n m) (h : List (Lsn n)) : Fin (size n m) → Snapshot 1 :=
  (realisationStar P S dev).runFrom 0 30 (birthS P S dev) (h.map Lsn.lesson)

variable (P S) in
/-- **Named hypothesis: the timing certificate of `D*` on the real device.** For every lesson
`l` of a life `u ++ [l]` of the bounded interface and every cell `κ`: with structure-aware
windows `W` (in `[0, 5]`), the timing data of `κ` satisfy `TimingL` with the late allowance
`lamOf b` of the recovery `b` that `κ` actually carries into the lesson (`devRunS P S dev u`). -/
def CarriedTimingStar (dev : Device n m) (W : WinFam n m) : Prop :=
  (∀ g L κ, 0 ≤ (W g L κ).1 ∧ (W g L κ).2 ≤ 5) ∧
  ∀ (u : List (Lsn n)) (l : Lsn n), AdmissibleB (u ++ [l]) →
    ∀ (dates : Fin (size n m) → List ℝ) (κ : Kind n m),
    (∀ i, i < κ.idx → SpecW P S W (final P S u) l.lesson i dates) →
    ∀ (a : KernelR.Hybrid.Port → ℝ) (level : ℝ),
    ArrOKS (P := P) (S := S) dev (final P S u) l.lesson dates a κ →
    (997 / 1000 ≤ level ∧ level ≤ 1003 / 1000) → level = dev.level κ.idx →
    TimingStarAt P S dev W (final P S u) l.lesson κ a level
      (lamOf ((devRunS P S dev u κ.idx).x 0 .b))

section Arrivals

variable {dev : Device n m} {g : State (Port n m)} {L : Lesson (Line n)}

theorem delayStar_bounds (p : Port n m) : 0 ≤ delayStar p ∧ delayStar p ≤ 49 / 20 := by
  cases p <;> simp only [delayStar, delayOf] <;> norm_num

theorem delayStar_cell (p : Port n m) (u : Fin (size n m)) (h : (net P S).src p = .cell u) :
    0 < delayStar p ∧ delayStar p ≤ 3 / 25 := by
  change Port.src S p = _ at h
  cases p <;> simp only [delayStar, delayOf] <;> first | (simp [Port.src] at h; done) | norm_num

theorem arr_cellS {W : WinFam n m} {dates : Fin (size n m) → List ℝ} {c : Fin (size n m)}
    (below : ∀ i, i < c → SpecW P S W g L i dates) {p : Port n m}
    (hp : p ∈ (net P S).pulsed g L c) {κ' : Kind n m} (hs : (net P S).src p = .cell κ'.idx) :
    ∃ t, (W g L κ').1 ≤ t ∧ t ≤ (W g L κ').2 ∧
      (realisationStar P S dev).arrDate 0 dates p = t + delayStar p := by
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

theorem arr_lineS {dates : Fin (size n m) → List ℝ} {p : Port n m} {l : Line n}
    (hs : (net P S).src p = .line l) :
    (realisationStar P S dev).arrDate 0 dates p = delayStar p := by
  simp only [Realisation.arrDate, hs, srcCell, zero_add]
  rfl

theorem arr_boundsS {W : WinFam n m} (hW : ∀ g L κ, 0 ≤ (W g L κ).1 ∧ (W g L κ).2 ≤ 5)
    {dates : Fin (size n m) → List ℝ} {c : Fin (size n m)}
    (below : ∀ i, i < c → SpecW P S W g L i dates) {p : Port n m}
    (hp : p ∈ (net P S).pulsed g L c) :
    0 ≤ (realisationStar P S dev).arrDate 0 dates p ∧
      (realisationStar P S dev).arrDate 0 dates p ≤ 6 := by
  have hd := delayStar_bounds p
  cases hs : (net P S).src p with
  | line l => rw [arr_lineS hs]; constructor <;> linarith
  | cell u =>
    obtain ⟨κ', rfl⟩ := Kind.idx_surj u
    obtain ⟨t, w0, w1, e⟩ := arr_cellS (dev := dev) below hp hs
    have wb := hW g L κ'
    have dc := delayStar_cell (P := P) (S := S) p _ hs
    rw [e]; constructor <;> linarith

theorem kOf_eqS (κ : Kind n m) :
    (realisationStar P S dev).kOf g κ.idx = kc (P := P) (S := S) g κ :=
  kOf_eq (dev := dev) κ

/-- Race cells: every delivery of a lesson arrives on the lesson date. -/
theorem race_same_dateS {dates : Fin (size n m) → List ℝ} {a : KernelR.Hybrid.Port → ℝ}
    {i : Fin n} {v : Bool} (ha : ArrOKS (P := P) (S := S) dev g L dates a (.r i v)) :
    ∃ t, ∀ q ∈ Tc (P := P) (S := S) g L (.r i v), a q = t := by
  refine ⟨0, fun q hq => ?_⟩
  obtain ⟨p, hp, -, hq⟩ := ha q hq
  have hk := kind_of_pulsed hp
  rw [hq]
  cases p <;> simp only [Port.kind, reduceCtorEq, Kind.r.injEq] at hk <;>
    obtain ⟨rfl, rfl⟩ := hk <;> rw [arr_lineS rfl] <;> rfl

end Arrivals

/-- **One cell of one lesson of `D*`, from its carried state.** -/
theorem cell_run_carriedS {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStar P S dev W) {u0 : List (Lsn n)} {l0 : Lsn n}
    (hB : AdmissibleB (u0 ++ [l0])) {g : State (Port n m)} {L : Lesson (Line n)}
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
  have hJB : AdmPairB P S g L := ⟨u0, l0, hB, hg, hL⟩
  have hJ := hJB.adm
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
  have timing : TimingStarAt P S dev W g L κ a (dev.level κ.idx) (lamOf (s.x 0 .b)) := by
    have := ct.2 u0 l0 hB dates κ (by subst hg hL; exact below) a (dev.level κ.idx)
      (by subst hg hL; exact arrOK) lv rfl
    subst hg hL hσ; exact this
  obtain ⟨u, out, count, reach, rested, date, pend, corr2, hout, shape, win, bl, bh, bsame⟩ :=
    cell_step_band sameDateStepWide (skewedFireStepBand_at recovery.1) recovery.2 (dev.box κ.idx)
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
theorem carried_stepS {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStar P S dev W) {u0 : List (Lsn n)} {l0 : Lsn n}
    (hB : AdmissibleB (u0 ++ [l0])) {g : State (Port n m)} {L : Lesson (Line n)}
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
      (cell_run_carriedS dev ct hB hg hL hσ inv)
    intro κ
    obtain ⟨fin, rested⟩ := key κ.idx
    exact ⟨rested, fin κ rfl⟩
  · intro κ; exact absurd κ.idx.isLt (by omega)

theorem birth_invS (dev : Device n m) : CInv P S dev (birthS P S dev) (fun _ => 0) := by
  intro κ
  refine ⟨Realisation.restSnap_rest (fun q => min_le_right _ _), fun q => ?_, ?_, ?_⟩
  · show (gridOf (dev.θ κ.idx) (dev.z0 κ.idx) ((physDesign (kindOf κ.idx)).K)).z q
      ((realisationStar P S dev).kOf (fun _ => 0) κ.idx q) = _
    rw [kOf_eqS, kindOf_idx]
  · show (2 / 25 : ℝ) ≤ 2 / 25; exact le_rfl
  · show (2 / 25 : ℝ) ≤ bandHi κ
    cases κ <;> simp only [bandHi] <;> norm_num

theorem runFrom_append (R : Realisation (net P S)) (T span : ℝ)
    (σ : Fin (size n m) → Snapshot 1) (h1 h2 : List (Lesson (Line n))) :
    R.runFrom T span σ (h1 ++ h2) = R.runFrom T span (R.runFrom T span σ h1) h2 := by
  induction h1 generalizing σ with
  | nil => rfl
  | cons L t ih => exact ih _

/-- **The carried invariant of `D*` along every history of the bounded interface**: every cell
at rest, on the grid of the synchronous counts, with its recovery in its band (`b = 2/25` on
race cells, `2/25 ≤ b ≤ 11/10` elsewhere). -/
theorem devRun_invS {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStar P S dev W) {h : List (Lsn n)} (adm : AdmissibleB h) :
    CInv P S dev (devRunS P S dev h) (final P S h) := by
  induction h using List.reverseRecOn with
  | nil => exact birth_invS dev
  | append_singleton v l ih =>
    have hv := ih (admissibleB_prefix adm)
    have e1 : devRunS P S dev (v ++ [l]) =
        (realisationStar P S dev).nextFrom (devRunS P S dev v) l.lesson 0 30 := by
      unfold devRunS; rw [List.map_append, runFrom_append]; rfl
    have e2 : final P S (v ++ [l]) = (net P S).step (final P S v) l.lesson := by
      unfold final; rw [List.foldl_append]; rfl
    rw [e1, e2]
    exact carried_stepS dev ct adm rfl rfl rfl hv

/-- The real device of `D*` reads the synchronous counts along the bounded interface. -/
theorem readOf_devRunS {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStar P S dev W) {h : List (Lsn n)} (adm : AdmissibleB h) :
    (realisationStar P S dev).readOf (devRunS P S dev h) = final P S h := by
  have inv := devRun_invS dev ct adm
  funext p
  obtain ⟨-, corr, -, -⟩ := inv (p.kind P)
  have cz := corr (slot p)
  rw [kc_at rfl] at cz
  show readK ((devRunS P S dev h (p.kind P).idx).x 0 (.z (slot p)))
    (dev.z0 (p.kind P).idx (slot p)) = _
  rw [cz]
  exact readK_grid (final_le_one h p) (z0_lt_cap dev (p.kind P) (slot p))
    (dose_pos (dev.config (p.kind P).idx) (slot p))

/-- The honest key has the bounded shape. -/
theorem honest_admissibleB (x : Fin n → Bool) : AdmissibleB (honest x) := by
  refine ⟨(realisable (m := 0) (P := fun j => j.elim0) (S := fun j => j.elim0) x).1,
    fun i => ?_, ?_, ?_, ?_⟩
  · unfold honest
    rw [count_append, count_flat]
    simp [count, List.count_finRange]
  all_goals
    unfold honest
    rw [List.count_append]
    have : ∀ l : Lsn n, (l = .E ∨ l = .R ∨ l = .F) →
        ((List.finRange n).flatMap fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]).count l = 0 := by
      intro l hl
      rw [List.count_eq_zero]
      simp only [List.mem_flatMap, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false,
        true_and, not_exists]
      intro i h
      rcases hl with rfl | rfl | rfl <;> simp at h
    first
      | (rw [this _ (Or.inl rfl)]; simp)
      | (rw [this _ (Or.inr (Or.inl rfl))]; simp)
      | (rw [this _ (Or.inr (Or.inr rfl))]; simp)

end OrderNecessity.NativeGold

namespace OrderNecessity.NativeGold.M5

open RecursiveLearning.Native.M4 OrderNecessity.M4

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- **The native key equivalence on the real device of `D*`, across a whole life.** The device
carries its whole state — gains, recovery `b`, charges, reserve — from one lesson to the next
(`devRunS`); nothing is reset. Hypotheses: a device in the ±0.3 % box (`Device`) and the
timing certificate of `D*` (`CarriedTimingStar`: structure-aware windows, late allowance
`lamOf b` at the recovery `b` the cell actually carries). The single-cell steps at any carried recovery are theorems (`M5/Wide.lean`). -/
theorem native_keys_iff_preimage_star {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStar P S dev W) (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h : List (Lsn n), AdmissibleB h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (realisationStar P S dev).readOf (devRunS P S dev h) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y := by
  constructor
  · rintro ⟨h, adm, hR, hF, hp, rfl⟩
    exact key_gives_preimage ⟨adm.1, hR, hF, by rw [← readOf_devRunS dev ct adm]; exact hp⟩
  · intro hx
    obtain ⟨-, hR, hF, hxx, -⟩ := realisable (P := P) (S := S) x
    refine ⟨honest x, honest_admissibleB x, hR, hF, ?_, hxx⟩
    rw [readOf_devRunS dev ct (honest_admissibleB x)]
    exact (preimage_gives_key hx).2.2.2

/-- **The recovery band along every life of the bounded interface** (`D*`): race cells keep
`b = 2/25` exactly; every other cell has `2/25 ≤ b ≤ 11/10`. -/
theorem band_alongS {W : WinFam n m} (dev : Device n m)
    (ct : CarriedTimingStar P S dev W) {h : List (Lsn n)} (adm : AdmissibleB h)
    (κ : Kind n m) :
    2 / 25 ≤ (devRunS P S dev h κ.idx).x 0 .b ∧ (devRunS P S dev h κ.idx).x 0 .b ≤ bandHi κ :=
  ((devRun_invS dev ct adm) κ).2.2

end OrderNecessity.NativeGold.M5

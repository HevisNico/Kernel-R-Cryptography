import GadgetTable
import Training.NativeCellDesigns

/-! # Bridge M3 → M2 closed for the native gadget: only M4 remains

`NativeGadgetScaffold.lean` reduced the native key equivalence of `NativeGold.net P S` to two
named obligations, `M2CellMatch` and `M4Coincidence`. This file closes the M2 side.

* **The native cells.** `gadgetCells : (net P S).CellSystems` runs, at each cell, the discrete
  native system of a certified design (`Training/NativeCellDesigns.lean`), relabelled from the
  cell's ports to M2's `Port = Fin 3` by `slot`:
  - race cells `R(i,v)`: `raceDesign` (gains `43/100, 1, 1`);
  - detectors `D(j,y)` and readouts `O(j)`: `unitDesign` (gains `6/5`);
  - `θ = 0` OR cells (`U'`, `U`, tree nodes): `orDesign` (gains `2`).
  Each design is certified for every device of M2's ±0.3 % box (`Design.box_realises`).
* **`M2CellMatchOn`.** `M2CellMatch` restricted to the (state, lesson) pairs presented by
  admissible histories (`AdmPair`). Proved: `gadget_M2CellMatchOn`, from the formal table
  (`GadgetTable.lean`) and the per-design `NetMatchOn` (`Training/NativeLessonOn.lean`).
* **Why the restriction.** `M2CellMatch` as stated in the scaffold quantifies over every
  `Net.Reach` state of the curriculum, including non-admissible orders (e.g. one pair lesson,
  then `E`), where the detector is pulsed on `{dP, dQ}` at `(0,0)`. `gadgetCells_not_M2CellMatch`
  proves that `gadgetCells` violates `M2CellMatch` there (for `n, m ≥ 1`); more generally no native
  cell with `e^dose < 2` can follow `Net` on that pair and on the admissible pairs at once
  (`a + q < thr ≤ e^dose·min a q`). The key equivalence only ever presents admissible histories,
  so nothing is lost.
* **Result.** `native_keys_iff_preimage_M4`: given **only** `M4Coincidence` (the scaffold's Prop,
  unchanged) for `gadgetCells`, a physical admissible history containing `R` and `F` reaches
  `post y` iff its race input is a preimage of `y`. The weaker `M4CoincidenceOn … AdmPair`
  suffices (`native_keys_iff_preimage_M4On`). -/

namespace OrderNecessity

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. The M2/M4 obligations on a set of (state, lesson) pairs -/

namespace Net

variable {n : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]
variable (N : Net n Port Line)

/-- `M2CellMatch` on the pairs `J`. -/
def M2CellMatchOn (D : N.CellSystems) (J : State Port → Lesson Line → Prop) : Prop :=
  ∀ g L, J g L → ∀ c,
    D c (fun q => g q.1) (N.pulsedSub g L c) =
      (cellNet (N.portsOf c) (N.threshold c) N.cap).step (fun q => g q.1) (N.pulsedSub g L c)

/-- `M4Coincidence` on the pairs `J` (implied by `M4Coincidence` when `J` lies inside the
reachable pairs: `M4Coincidence.on`). -/
def M4CoincidenceOn (D : N.CellSystems) (Phys : State Port → Lesson Line → State Port)
    (J : State Port → Lesson Line → Prop) : Prop :=
  ∀ g L, J g L → ∀ c (p : N.portsOf c),
    Phys g L p.1 = D c (fun q => g q.1) (N.pulsedSub g L c) p

variable {N}

theorem M4Coincidence.on {D : N.CellSystems} {Phys : State Port → Lesson Line → State Port}
    {K : Finset (Lesson Line)} {J : State Port → Lesson Line → Prop}
    (m4 : N.M4Coincidence D Phys K) (hJ : ∀ g L, J g L → N.Reach K g ∧ L ∈ K) :
    N.M4CoincidenceOn D Phys J :=
  fun g L h => m4 g (hJ g L h).1 L (hJ g L h).2

/-- **One lesson transfers** at a pair of `J`. -/
theorem transfer_step_on {D : N.CellSystems} {Phys : State Port → Lesson Line → State Port}
    {J : State Port → Lesson Line → Prop} (m2 : N.M2CellMatchOn D J)
    (m4 : N.M4CoincidenceOn D Phys J) {g : State Port} {L : Lesson Line} (h : J g L) :
    Phys g L = N.step g L := by
  funext p
  have hp : p ∈ N.portsOf (N.owner p) := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  rw [m4 g L h (N.owner p) ⟨p, hp⟩, m2 g L h (N.owner p)]
  exact (N.step_eq_cell g L (N.owner p) ⟨p, hp⟩).symm

end Net

/-! ## 2. Relabelling a native cell onto the ports of a gadget cell -/

section Relabel

open RecursiveLearning.Native.Lesson (LessonSys)

variable {Q : Type} [Fintype Q] [DecidableEq Q] (σ : Q → Fin 3)

/-- The native counts of a gadget cell: the cell's counts moved to their slots, `0` on unused
slots. -/
noncomputable def extC (k : Q → ℕ) : RecursiveLearning.Native.Lesson.Counts :=
  Function.extend σ k 0

/-- A native discrete cell, run on the ports of a gadget cell through the slots `σ`. -/
noncomputable def relabel (Dn : LessonSys) (k : Q → ℕ) (T : Finset Q) : Q → ℕ :=
  fun q => Dn.step (extC σ k) (T.image σ) (σ q)

variable {σ}

theorem extC_apply (hσ : Function.Injective σ) (k : Q → ℕ) (q : Q) : extC σ k (σ q) = k q :=
  hσ.extend_apply k 0 q

theorem extC_le (k : Q → ℕ) (hk : ∀ q, k q ≤ 1) (i : Fin 3) : extC σ k i ≤ 1 := by
  unfold extC
  rw [Function.extend_def]
  split_ifs
  · exact hk _
  · exact Nat.zero_le _

/-- **Relabelling M2's single cell.** If the native cell steps like M2's `cellNet θ 1` on the
relabelled pair, the relabelled native cell steps like the gadget's one-cell view
`cellNet Q θ 1`. -/
theorem relabel_eq (hσ : Function.Injective σ) (Dn : LessonSys) (θ : ℕ) (k : Q → ℕ)
    (T : Finset Q)
    (h : Dn.step (extC σ k) (T.image σ) =
      (RecursiveLearning.Native.Lesson.cellNet θ 1).step (extC σ k) (T.image σ)) :
    relabel σ Dn k T = (cellNet Q θ 1).step k T := by
  funext q
  have sum : ∑ i ∈ T.image σ, extC σ k i = ∑ r ∈ T, k r := by
    rw [Finset.sum_image (fun a _ b _ e => hσ e)]
    exact Finset.sum_congr rfl fun r _ => extC_apply hσ k r
  have mem : σ q ∈ T.image σ ↔ q ∈ T := hσ.mem_finset_image
  have ne : (T.image σ).Nonempty ↔ T.Nonempty := Finset.image_nonempty
  unfold relabel
  rw [h, RecursiveLearning.Native.Lesson.step_cellNet, cellNet_step, extC_apply hσ, sum]
  simp only [mem, ne]

end Relabel

namespace NativeGold

open Net
open RecursiveLearning.Native.Lesson (Design LessonSys NetMatchOn raceDesign unitDesign orDesign
  raceOcc detOcc readOcc orOcc)

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-! ## 3. The gadget's native cells -/

/-- The design of each cell type. -/
def designOf : Kind n m → Design
  | .r _ _ => raceDesign
  | .d _ _ => unitDesign
  | .o _ => unitDesign
  | _ => orDesign

/-- The table of each cell type. -/
def occOf : Kind n m → Design.Occ
  | .r _ _ => raceOcc
  | .d _ _ => detOcc
  | .o _ => readOcc
  | _ => orOcc

/-- **Every cell type's design matches its `Net` cell on its table** (with margin). -/
theorem designOf_match (κ : Kind n m) :
    NetMatchOn (designOf κ).sys κ.θ 1 {k | ∀ p, k p ≤ 1} (Design.occA (occOf κ)) := by
  cases κ with
  | r i v => exact RecursiveLearning.Native.Lesson.race_netMatchOn
  | ua j y => exact RecursiveLearning.Native.Lesson.or_netMatchOn
  | ub j y => exact RecursiveLearning.Native.Lesson.or_netMatchOn
  | d j y => exact RecursiveLearning.Native.Lesson.det_netMatchOn
  | t j v i => exact RecursiveLearning.Native.Lesson.or_netMatchOn
  | o j => exact RecursiveLearning.Native.Lesson.read_netMatchOn

theorem kind_of_mem {c : Fin (size n m)} {q : Port n m} (hq : q ∈ (net P S).portsOf c)
    {κ : Kind n m} (hc : κ.idx = c) : q.kind P = κ :=
  Kind.idx_inj ((Finset.mem_filter.1 hq).2.trans hc.symm)

theorem mem_portsOf {κ : Kind n m} {p : Port n m} (hp : p.kind P = κ) :
    p ∈ (net P S).portsOf κ.idx :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← hp]; rfl⟩

variable (P S) in
/-- The slots of the ports of cell `c`. -/
def σc (c : Fin (size n m)) : (net P S).portsOf c → Fin 3 := fun q => slot q.1

theorem σc_inj (c : Fin (size n m)) : Function.Injective (σc P S c) := by
  intro q q' e
  have h1 := (Finset.mem_filter.1 q.2).2
  have h2 := (Finset.mem_filter.1 q'.2).2
  exact Subtype.ext (slot_inj (P := P) (Kind.idx_inj (h1.trans h2.symm)) e)

open Classical in
variable (P S) in
/-- **The native realisation of the gadget, cell by cell**: each cell runs the discrete system of
its type's design, relabelled to its ports. -/
noncomputable def gadgetCells : (net P S).CellSystems := fun c k T =>
  if h : ∃ κ : Kind n m, κ.idx = c then relabel (σc P S c) (designOf h.choose).sys k T else k

/-! ## 4. The table, read in the native slots -/

section Slots

variable {g : State (Port n m)} {L : Lesson (Line n)} {κ : Kind n m}

/-- The native counts of cell `κ`. -/
noncomputable def kc (g : State (Port n m)) (κ : Kind n m) : RecursiveLearning.Native.Lesson.Counts :=
  extC (σc P S κ.idx) (fun q => g q.1)

/-- The native pulsed set of cell `κ`. -/
noncomputable def Tc (g : State (Port n m)) (L : Lesson (Line n)) (κ : Kind n m) :
    Finset (Fin 3) :=
  ((net P S).pulsedSub g L κ.idx).image (σc P S κ.idx)

theorem kc_at {p : Port n m} (hp : p.kind P = κ) : kc (P := P) (S := S) g κ (slot p) = g p :=
  extC_apply (σc_inj κ.idx) (fun q => g q.1) ⟨p, mem_portsOf hp⟩

theorem kc_free {i : Fin 3} (h : ∀ p : Port n m, p.kind P = κ → slot p ≠ i) :
    kc (P := P) (S := S) g κ i = 0 := by
  unfold kc extC
  refine Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => h q.1 (kind_of_mem q.2 rfl) hq

theorem mem_Tc_at {p : Port n m} (hp : p.kind P = κ) :
    slot p ∈ Tc (P := P) (S := S) g L κ ↔
      srcActive ((net P S).fires g L) L (p.src S) = true := by
  change σc P S κ.idx ⟨p, mem_portsOf hp⟩ ∈ _ ↔ _
  unfold Tc
  rw [(σc_inj κ.idx).mem_finset_image, Net.pulsedSub, Finset.mem_subtype, Net.mem_pulsed]
  exact ⟨fun h => h.2, fun h => ⟨by subst hp; rfl, h⟩⟩

theorem not_mem_Tc_free {i : Fin 3} (h : ∀ p : Port n m, p.kind P = κ → slot p ≠ i) :
    i ∉ Tc (P := P) (S := S) g L κ := by
  intro hi
  obtain ⟨q, -, e⟩ := Finset.mem_image.1
    (show i ∈ ((net P S).pulsedSub g L κ.idx).image (σc P S κ.idx) from hi)
  exact h q.1 (kind_of_mem q.2 rfl) e

theorem kc_le (hg : ∀ p, g p ≤ 1) (i : Fin 3) : kc (P := P) (S := S) g κ i ≤ 1 := by
  unfold kc
  exact extC_le (σ := σc P S κ.idx) (fun q => g q.1) (fun q => hg q.1) i

/-- **The table in the native slots**: at an admissible pair, the native pulsed set of every
cell is empty or occurs in its type's table. -/
theorem occ_mem (hJ : AdmPair P S g L) (κ : Kind n m) :
    Tc (P := P) (S := S) g L κ = ∅ ∨
      Tc (P := P) (S := S) g L κ ∈ Design.occA (occOf κ) (kc (P := P) (S := S) g κ) := by
  have hb := admPair_le_one hJ
  simp only [Design.occA, Set.mem_ofPred_eq]
  cases κ with
  | r i v =>
    obtain ⟨u, l, -, -, rfl⟩ := hJ
    have b0 := mem_Tc_at (g := g) (L := l.lesson) (P := P) (S := S) (κ := .r i v) (p := .rL i v) rfl
    have b1 := mem_Tc_at (g := g) (L := l.lesson) (P := P) (S := S) (κ := .r i v) (p := .rC i v) rfl
    have b2 := mem_Tc_at (g := g) (L := l.lesson) (P := P) (S := S) (κ := .r i v) (p := .rW i v) rfl
    simp only [slot, Port.src, srcActive, decide_eq_true_eq] at b0 b1 b2
    rcases race_table l i v with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩
    rotate_left 4
    · left
      refine Finset.eq_empty_iff_forall_notMem.2 fun i => ?_
      fin_cases i <;> simp_all
    all_goals right; simp only [occOf, raceOcc, b0, b1, b2]; simp [h0, h1, h2]
  | ua j y => exact Or.inr rfl
  | ub j y => exact Or.inr rfl
  | t j v i => exact Or.inr rfl
  | d j y =>
    right
    have b0 := mem_Tc_at (g := g) (L := L) (P := P) (S := S) (κ := .d j y) (p := .dP j y) rfl
    have b2 : (2 : Fin 3) ∉ Tc (P := P) (S := S) g L (.d j y) := not_mem_Tc_free (by
      intro p hp; cases p <;> simp_all [Port.kind, slot])
    have e0 := kc_at (g := g) (P := P) (S := S) (κ := .d j y) (p := .dP j y) rfl
    have e1 := kc_at (g := g) (P := P) (S := S) (κ := .d j y) (p := .dQ j y) rfl
    simp only [slot, Port.src, srcActive, decide_eq_true_eq] at b0 e0 e1
    simp only [occOf, detOcc, b0, b2, e0, e1, decide_false, Bool.not_false, Bool.true_and]
    rcases det_table hJ j y with h | ⟨h0, h1⟩
    · simp [h]
    · simp [h0, h1]
  | o j =>
    right
    have b0 := mem_Tc_at (g := g) (L := L) (P := P) (S := S) (κ := .o j) (p := .oZ j true) rfl
    have b1 := mem_Tc_at (g := g) (L := L) (P := P) (S := S) (κ := .o j) (p := .oZ j false) rfl
    have b2 := mem_Tc_at (g := g) (L := L) (P := P) (S := S) (κ := .o j) (p := .oE j) rfl
    have e0 := kc_at (g := g) (P := P) (S := S) (κ := .o j) (p := .oZ j true) rfl
    have e1 := kc_at (g := g) (P := P) (S := S) (κ := .o j) (p := .oZ j false) rfl
    have e2 := kc_at (g := g) (P := P) (S := S) (κ := .o j) (p := .oE j) rfl
    simp only [slot, Port.src, srcActive, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true]
      at b0 b1 b2 e0 e1 e2
    simp only [occOf, readOcc, b0, b1, b2, e0, e1, e2]
    obtain ⟨hA, hB⟩ := read_table hJ j
    have q0 := hb (.oZ j true); have q1 := hb (.oZ j false); have q2 := hb (.oE j)
    by_cases he : Line.e ∈ L
    · by_cases ho : g (.oE j) = 1
      · simp [he, ho]
      · have ho0 : g (.oE j) = 0 := by omega
        obtain ⟨f0, f1, z0, z1⟩ := hA he ho0
        simp [he, f0, f1, z0, z1]
    · cases ht : (net P S).fires g L (Kind.t j true 0).idx <;>
        cases hf : (net P S).fires g L (Kind.t j false 0).idx <;> simp [he]
      rcases hB ht hf he with h | h
      · simp [h]
      · simp [h]

end Slots

/-! ## 5. `M2CellMatch` on the admissible pairs -/

/-- **M2 closed for the gadget** (on the pairs that admissible histories present). -/
theorem gadget_M2CellMatchOn : (net P S).M2CellMatchOn (gadgetCells P S) (AdmPair P S) := by
  intro g L hJ c
  by_cases h : ∃ κ : Kind n m, κ.idx = c
  · obtain ⟨κ, rfl⟩ := id h
    unfold gadgetCells
    rw [dite_eq_left h]
    have hch : h.choose = κ := Kind.idx_inj h.choose_spec
    rw [hch, show (net P S).threshold κ.idx = κ.θ from thr_idx κ,
      show (net P S).cap = 1 from rfl]
    refine relabel_eq (σc_inj κ.idx) _ κ.θ _ _ ?_
    have hk : kc (P := P) (S := S) g κ ∈ {k : RecursiveLearning.Native.Lesson.Counts | ∀ p, k p ≤ 1} :=
      fun i => kc_le (admPair_le_one hJ) i
    rcases occ_mem hJ κ with he | hm
    · change (designOf κ).sys.step (kc (P := P) (S := S) g κ) (Tc (P := P) (S := S) g L κ) =
        (RecursiveLearning.Native.Lesson.cellNet κ.θ 1).step (kc (P := P) (S := S) g κ)
          (Tc (P := P) (S := S) g L κ)
      rw [he]
      funext p
      rw [RecursiveLearning.Native.Lesson.step_cellNet,
        LessonSys.step_not_mem (Finset.notMem_empty p)]
      simp
    · exact (designOf_match κ).step_eq hk hm
  · funext q
    exact absurd ⟨q.1.kind P, (Finset.mem_filter.1 q.2).2⟩ h

/-! ## 6. The key equivalence, assuming only M4 -/

/-- Along an admissible history, the physical run is the `Net` run (given M4 on the admissible
pairs). -/
theorem phys_run {Phys : State (Port n m) → Lesson (Line n) → State (Port n m)}
    (m4 : (net P S).M4CoincidenceOn (gadgetCells P S) Phys (AdmPair P S)) :
    ∀ h : List (Lsn n), Admissible h →
      (h.map Lsn.lesson).foldl Phys (fun _ => 0) = final P S h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton u l ih =>
    intro adm
    have hu := ih (admissible_prefix adm)
    rw [List.map_append, List.foldl_append, hu]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [Net.transfer_step_on gadget_M2CellMatchOn m4 ⟨u, l, adm, rfl, rfl⟩]
    unfold final
    rw [List.foldl_append]
    rfl

/-- **The native key equivalence, assuming only M4 on the admissible pairs.** -/
theorem native_keys_iff_preimage_M4On
    {Phys : State (Port n m) → Lesson (Line n) → State (Port n m)}
    (m4 : (net P S).M4CoincidenceOn (gadgetCells P S) Phys (AdmPair P S)) (y : Fin m → Bool)
    (x : Fin n → Bool) :
    (∃ h : List (Lsn n), Admissible h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (h.map Lsn.lesson).foldl Phys (fun _ => 0) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y := by
  rw [← keys_iff_preimage]
  constructor
  · rintro ⟨h, a, r, f, e, hx⟩; exact ⟨h, ⟨a, r, f, by rw [← phys_run m4 h a]; exact e⟩, hx⟩
  · rintro ⟨h, ⟨a, r, f, e⟩, hx⟩; exact ⟨h, a, r, f, by rw [phys_run m4 h a]; exact e, hx⟩

/-- **The native key equivalence, assuming only the scaffold's `M4Coincidence`** for the native
cells `gadgetCells` (M2 is now proved): a physical admissible history containing `R` and `F`
reaches `post y` iff its race input is a preimage of `y`. -/
theorem native_keys_iff_preimage_M4
    {Phys : State (Port n m) → Lesson (Line n) → State (Port n m)}
    (m4 : (net P S).M4Coincidence (gadgetCells P S) Phys (curriculum n)) (y : Fin m → Bool)
    (x : Fin n → Bool) :
    (∃ h : List (Lsn n), Admissible h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (h.map Lsn.lesson).foldl Phys (fun _ => 0) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y :=
  native_keys_iff_preimage_M4On
    (m4.on fun _ _ hJ => ⟨by obtain ⟨u, -, -, rfl, -⟩ := hJ; exact reach_final u,
      admPair_lesson hJ⟩) y x

/-! ## 7. Why the restriction to admissible pairs is necessary -/

theorem gadgetCells_idx (κ : Kind n m) :
    gadgetCells P S κ.idx = relabel (σc P S κ.idx) (designOf κ).sys := by
  have h : ∃ κ' : Kind n m, κ'.idx = κ.idx := ⟨κ, rfl⟩
  unfold gadgetCells
  funext k T
  rw [dite_eq_left h, Kind.idx_inj h.choose_spec]

/-- **`M2CellMatch` over all reachable states fails for the native cells.** After one pair lesson
on a bit read by output `j0` and then `E` (a non-admissible order, but `Net`-reachable over the
curriculum), the detector `D(j0, y)` with `dec y = 0` is pulsed on `{dP, dQ}` at `(0, 0)`: the
`Net` cell is silent and writes `dP`, while the native detector (gains `6/5`, score `2.39`) fires.
No native detector with `e^dose < 2` can avoid this and also follow the admissible pairs, which
need `thr ≤ e^dose·gain` for `{dP}` and for `{dQ}` alone. -/
theorem gadgetCells_not_M2CellMatch (j0 : Fin m) :
    ¬ (net P S).M2CellMatch (gadgetCells P S) (curriculum n) := by
  intro m2
  set i := S j0 0
  obtain ⟨y, hy⟩ := dec_surj (fun _ => false)
  set g := final P S [Lsn.pair i true]
  have hg : g = pre S (fun i' => count i' [Lsn.pair i true]) (xOf [Lsn.pair i true]) :=
    final_pre _ (by simp) (by simp) (by simp)
  have hL : lessonE ∈ curriculum n := Finset.mem_image.2 ⟨Lsn.E, Finset.mem_univ _, rfl⟩
  have gL : g (.rL i true) = 1 := by rw [hg]; simp [pre, count, xOf]
  have gP : g (.dP j0 y) = 0 := by rw [hg]; simp [pre]
  have gQ : g (.dQ j0 y) = 0 := by
    rw [hg]; simp only [pre]
    split_ifs with hc
    · obtain ⟨k, hk⟩ := hc
      have : count (S j0 k) [Lsn.pair i true] ≤ 1 := by
        simp only [count]; split_ifs <;> omega
      omega
    · rfl
  have fR : (net P S).fires g lessonE (Kind.r i true).idx = true :=
    (fires_r _ _ _ _).2 (Or.inl ⟨lit_mem_E i true, by omega⟩)
  have fU : (net P S).fires g lessonE (Kind.ub j0 y).idx = true := by
    refine (fires_U _ _ j0 y).2 ⟨0, ?_⟩
    have : (!dec y 0) = true := by rw [hy]; rfl
    rw [this]; exact fR
  have hm := congrFun (m2 g (reach_final _) lessonE hL (Kind.d j0 y).idx)
    ⟨.dP j0 y, mem_portsOf rfl⟩
  rw [gadgetCells_idx] at hm
  -- the native side fires and keeps `dP` at `0`
  have b0 := mem_Tc_at (g := g) (L := lessonE) (P := P) (S := S) (κ := .d j0 y) (p := .dP j0 y) rfl
  have b1 := mem_Tc_at (g := g) (L := lessonE) (P := P) (S := S) (κ := .d j0 y) (p := .dQ j0 y) rfl
  have b2 : (2 : Fin 3) ∉ Tc (P := P) (S := S) g lessonE (.d j0 y) := not_mem_Tc_free (by
    intro p hp; cases p <;> simp_all [Port.kind, slot])
  have e0 := kc_at (g := g) (P := P) (S := S) (κ := .d j0 y) (p := .dP j0 y) rfl
  have e1 := kc_at (g := g) (P := P) (S := S) (κ := .d j0 y) (p := .dQ j0 y) rfl
  have e2 : kc (P := P) (S := S) g (.d j0 y) 2 = 0 := kc_free (by
    intro p hp; cases p <;> simp_all [Port.kind, slot])
  simp only [slot, Port.src, srcActive, d_mem_E, decide_true, fU, iff_true] at b0 b1 e0 e1
  have fire : (designOf (Kind.d j0 y : Kind n m)).sys.fire (kc (P := P) (S := S) g (.d j0 y))
      (Tc (P := P) (S := S) g lessonE (.d j0 y)) = true := by
    refine Design.fire_of_rf RecursiveLearning.Native.Lesson.unitDesign_cap ?_
    simp only [b0, b1, b2, e0, e1, e2, gP, gQ, decide_true, decide_false]
    decide +kernel
  have lhs : relabel (σc P S (Kind.d j0 y).idx) (designOf (Kind.d j0 y : Kind n m)).sys
      (fun q => g q.1) ((net P S).pulsedSub g lessonE (Kind.d j0 y).idx)
      ⟨.dP j0 y, mem_portsOf rfl⟩ = 0 := by
    change (designOf (Kind.d j0 y : Kind n m)).sys.step (kc (P := P) (S := S) g (.d j0 y))
      (Tc (P := P) (S := S) g lessonE (.d j0 y)) 0 = 0
    rw [LessonSys.step_fire fire, e0, gP]
  rw [lhs, cellNet_step, show (net P S).threshold (Kind.d j0 y).idx = 1 from thr_idx _,
    show (net P S).cap = 1 from rfl] at hm
  have hmem : (⟨.dP j0 y, mem_portsOf rfl⟩ : (net P S).portsOf (Kind.d j0 y).idx) ∈
      (net P S).pulsedSub g lessonE (Kind.d j0 y).idx := by
    rw [Net.pulsedSub, Finset.mem_subtype, Net.mem_pulsed]
    exact ⟨rfl, by simp [net, Port.src, srcActive]⟩
  have hsum : ∑ r ∈ (net P S).pulsedSub g lessonE (Kind.d j0 y).idx, g r.1 = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    have hk := kind_of_mem r.2 rfl
    rcases r with ⟨q, hq⟩
    cases q <;> simp only [Port.kind, Kind.d.injEq, reduceCtorEq] at hk
    · obtain ⟨rfl, rfl⟩ := hk; exact gP
    · obtain ⟨rfl, rfl⟩ := hk; exact gQ
  simp only [hmem, hsum, gP, true_and] at hm
  simp at hm

end NativeGold

end OrderNecessity

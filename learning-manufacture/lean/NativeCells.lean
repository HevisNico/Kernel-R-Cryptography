import OrderNecessity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-! # The native-realisable fragment of `OrderNecessity.Net`

M2 (`NativeLessonNet.lean`, kernel-R native package) proved that a single native cell agrees
exactly with a one-cell `Net` (`cellNet θ C`) in two cases only:

* `netMatch_one`: `θ = 1` and cap `C = 1` (native cap counts `K ≥ 1` allowed);
* `netMatch_zero`: `θ = 0`, any cap (the cell fires whenever pulsed and never writes).

`one_dose_cap_fires` rules out cap-1 cells with `θ ≥ 2`, and native cells have at most three
ports (`Port = Fin 3`). This file defines the corresponding fragment of `Net`:

* `Net.portsOf c`: the ports owned by cell `c`;
* `Net.NativeCells N`: every cell has at most `3` ports and either `θ = 0`, or `θ = 1` and the
  (uniform) cap is `1`.

It also proves the generic unfolding lemmas for such cells, and the **cell decomposition**
(`step_eq_cell`): one lesson of a multi-cell `Net`, seen at a cell `c`, is one lesson of the
single cell `cellNet θ_c C` (M2's object, re-declared here verbatim over an arbitrary port type)
whose lesson is the pulsed set of `c`. This is the statement through which M2's `agree` /
`NetMatch.step_eq` transfer cell by cell (see `NativeGadgetScaffold.lean` for what M4 must add). -/

namespace OrderNecessity

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]

namespace Net

variable (N : Net n Port Line)

/-- The ports owned by cell `c`. -/
def portsOf (c : Fin n) : Finset Port := univ.filter fun p => N.owner p = c

/-- **The native-realisable fragment.** Every cell has at most three ports, and is either a
`θ = 0` cell (M2 `netMatch_zero`, any cap) or a `θ = 1` cell with cap `1` (M2 `netMatch_one`). -/
def NativeCells : Prop :=
  ∀ c, (N.portsOf c).card ≤ 3 ∧ (N.threshold c = 0 ∨ (N.threshold c = 1 ∧ N.cap = 1))

variable {N}

/-- A `θ = 0` cell fires iff some port of it is pulsed. -/
theorem fires_thr0 {g : State Port} {L : Lesson Line} {c : Fin n} (h : N.threshold c = 0) :
    N.fires g L c = true ↔ ∃ p, N.owner p = c ∧ srcActive (N.fires g L) L (N.src p) = true := by
  rw [fires_iff, h]
  simp only [Nat.zero_le, and_true]
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p, (N.mem_pulsed).1 hp⟩
  · rintro ⟨p, hp⟩; exact ⟨p, (N.mem_pulsed).2 hp⟩

/-- A `θ = 1` cell fires iff some pulsed port of it holds a dose. -/
theorem fires_thr1 {g : State Port} {L : Lesson Line} {c : Fin n} (h : N.threshold c = 1) :
    N.fires g L c = true ↔
      ∃ p, N.owner p = c ∧ srcActive (N.fires g L) L (N.src p) = true ∧ 0 < g p := by
  rw [fires_iff, h]
  constructor
  · rintro ⟨-, hs⟩
    by_contra H
    push Not at H
    have : ∑ p ∈ N.pulsed g L c, g p = 0 :=
      Finset.sum_eq_zero fun p hp => by
        have := H p ((N.mem_pulsed).1 hp).1 ((N.mem_pulsed).1 hp).2; omega
    omega
  · rintro ⟨p, ho, ha, pos⟩
    have hp : p ∈ N.pulsed g L c := (N.mem_pulsed).2 ⟨ho, ha⟩
    exact ⟨⟨p, hp⟩, le_trans pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)⟩

/-- Ports of `θ = 0` cells are never written. -/
theorem step_thr0 {g : State Port} {L : Lesson Line} {p : Port}
    (h : N.threshold (N.owner p) = 0) : N.step g L p = g p := by
  unfold step
  rw [ite_eq_right_iff]
  rintro ⟨hp, sil, -⟩
  have : N.fires g L (N.owner p) = true := (fires_thr0 h).2 ⟨p, (N.mem_pulsed).1 hp⟩
  rw [sil] at this; exact (Bool.false_ne_true this).elim

/-- A port at the cap is never written. -/
theorem step_full {g : State Port} {L : Lesson Line} {p : Port} (h : N.cap ≤ g p) :
    N.step g L p = g p := by
  unfold step; rw [ite_eq_right_iff]; rintro ⟨-, -, lt⟩; omega

/-- A port whose source is inactive is never written. -/
theorem step_inactive {g : State Port} {L : Lesson Line} {p : Port}
    (h : srcActive (N.fires g L) L (N.src p) = false) : N.step g L p = g p := by
  unfold step; rw [ite_eq_right_iff]; rintro ⟨hp, -, -⟩
  rw [((N.mem_pulsed).1 hp).2] at h; exact Bool.noConfusion h

/-- A port of a firing cell is never written. -/
theorem step_fires {g : State Port} {L : Lesson Line} {p : Port}
    (h : N.fires g L (N.owner p) = true) : N.step g L p = g p := by
  unfold step; rw [ite_eq_right_iff]; rintro ⟨-, sil, -⟩
  rw [sil] at h; exact Bool.noConfusion h

/-- A pulsed port of a silent cell below the cap gains one dose. -/
theorem step_write {g : State Port} {L : Lesson Line} {p : Port}
    (ha : srcActive (N.fires g L) L (N.src p) = true) (hs : N.fires g L (N.owner p) = false)
    (hc : g p < N.cap) : N.step g L p = g p + 1 := by
  unfold step; exact ite_eq_left ⟨(N.mem_pulsed).2 ⟨rfl, ha⟩, hs, hc⟩

end Net

/-! ## Cell decomposition: a multi-cell lesson is a one-cell lesson at every cell -/

/-- M2's single cell (`RecursiveLearning.Native.Lesson.cellNet`), re-declared verbatim over an
arbitrary port type `Q`: one cell, ports fed by lines of the same name, threshold `θ`, cap `C`. -/
def cellNet (Q : Type) (θ C : ℕ) : Net 1 Q Q where
  owner _ := 0
  src p := .line p
  acyclic _ _ h := by cases h
  threshold _ := θ
  cap := C

theorem cellNet_step {Q : Type} [Fintype Q] [DecidableEq Q] (θ C : ℕ) (g : State Q)
    (L : Lesson Q) (q : Q) :
    (cellNet Q θ C).step g L q =
      if q ∈ L ∧ decide (L.Nonempty ∧ θ ≤ ∑ r ∈ L, g r) = false ∧ g q < C then g q + 1
      else g q := by
  have pl : (cellNet Q θ C).pulsed g L 0 = L := by
    ext r; rw [Net.mem_pulsed]; simp [cellNet, Net.srcActive]
  unfold Net.step
  rw [show (cellNet Q θ C).owner q = 0 from rfl, Net.fires_eq, pl]
  rfl

namespace Net

variable (N : Net n Port Line)

/-- **Cell decomposition.** For any port `p` of cell `c`, one lesson `L` of the whole network
acts on `p` exactly as one lesson of the single cell `cellNet θ_c C` (M2's object) whose ports
are the ports of `c`, whose state is the restriction of `g`, and whose lesson is the pulsed set
of `c` in `(g, L)`. So a multi-cell `Net` is a family of one-cell `Net`s, each presented, at
every lesson, with its own pulsed set; only the pulsed sets couple the cells. -/
theorem step_eq_cell (g : State Port) (L : Lesson Line) (c : Fin n) (p : N.portsOf c) :
    N.step g L p.1 =
      (cellNet (N.portsOf c) (N.threshold c) N.cap).step (fun q => g q.1)
        ((N.pulsed g L c).subtype fun q => q ∈ N.portsOf c) p := by
  have own : N.owner p.1 = c := (Finset.mem_filter.1 p.2).2
  rw [cellNet_step]
  have sum : ∑ r ∈ (N.pulsed g L c).subtype (fun q => q ∈ N.portsOf c), g r.1 =
      ∑ q ∈ N.pulsed g L c, g q := by
    rw [Finset.sum_subtype_eq_sum_filter]
    congr 1
    ext q
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hq
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, N.owner_of_mem_pulsed hq⟩
  have ne : ((N.pulsed g L c).subtype fun q => q ∈ N.portsOf c).Nonempty ↔
      (N.pulsed g L c).Nonempty := by
    constructor
    · rintro ⟨r, hr⟩; exact ⟨r.1, (Finset.mem_subtype.1 hr)⟩
    · rintro ⟨q, hq⟩
      exact ⟨⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, N.owner_of_mem_pulsed hq⟩⟩,
        Finset.mem_subtype.2 hq⟩
  have fz : N.fires g L c =
      decide ((N.pulsed g L c).Nonempty ∧ N.threshold c ≤ ∑ q ∈ N.pulsed g L c, g q) :=
    N.fires_eq g L c
  unfold step
  simp only [own, Finset.mem_subtype, sum, fz, ne]

/-- In the native fragment, the one-cell view of every cell has at most three ports, so its port
type embeds into M2's `Port = Fin 3`. -/
theorem nativeCells_embed (h : N.NativeCells) (c : Fin n) :
    Nonempty (N.portsOf c ↪ Fin 3) := by
  have hc : Fintype.card (N.portsOf c) ≤ Fintype.card (Fin 3) := by
    simpa using (h c).1
  exact Function.Embedding.nonempty_of_card_le hc

/-- In the native fragment the number of ports is at most three times the number of cells. -/
theorem card_port_le (h : N.NativeCells) : Fintype.card Port ≤ 3 * n := by
  classical
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := N.owner) (t := univ) (fun _ _ => Finset.mem_univ _)]
  calc ∑ c ∈ univ, (univ.filter fun p => N.owner p = c).card ≤ ∑ _c : Fin n, 3 :=
        Finset.sum_le_sum fun c _ => (h c).1
    _ = 3 * n := by simp [mul_comm]

end Net

end OrderNecessity

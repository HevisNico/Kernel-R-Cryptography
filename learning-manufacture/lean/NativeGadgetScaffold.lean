import NativeGadget

/-! # M3 → M2 → M4: the cell-by-cell transfer, and what M4 must provide

`NativeCells.lean` proves the **cell decomposition** `Net.step_eq_cell`: one lesson of a
multi-cell `Net`, at cell `c`, is one lesson of M2's single cell `cellNet θ_c C` presented with
the pulsed set of `c`. M2 (`NativeLessonNet.lean`) proves, under `NetMatch D θ C A`, that a native
cell's discrete step equals `cellNet θ C`'s step on lessons of `A` (`NetMatch.step_eq`, used in
`agree`). This file states, over an abstract native network:

* `CellSystems`: one discrete native cell per `Net` cell (M2's `LessonSys.step`, relabelled from
  `Fin 3` to the cell's ports, possible because `NativeCells` bounds the fan-in by `3`:
  `Net.nativeCells_embed`).
* `M2CellMatch`: the M2 obligation, **at the occurring (state, pulsed set) pairs only**. M2's
  `NetMatch.step_eq` gives it whenever the pulsed set lies in the cell's `A` and the state is
  bounded by the cap; M2 proves `NetMatch` from score inequalities (`netMatch_one`,
  `netMatch_zero`). See `results.md` for why the reachable-state form is needed for the detector
  and readout cells (a blanket `NetMatch` over all bounded states is infeasible there for
  `e^dose < 2`).
* `M4Coincidence`: **the M4 obligation** (timing between cells). The physical outcome of one
  network lesson, restricted to the ports of cell `c`, is the isolated native cell `c` presented
  with exactly the `Net` pulsed set of `c`: every upstream FIRE that the synchronous `Net` counts
  arrives inside `c`'s coincidence window, no other pulse does, and the cell responds as when
  alone.

Proved here (no `sorry`): `transfer_step`, `transfer_run`, and for the gadget
`native_keys_iff_preimage`: **given M2CellMatch and M4Coincidence, a native realisation of the
gadget has exactly the key/preimage correspondence of `NativeGold`.** Nothing about the physical
model is claimed beyond these two named hypotheses. -/

namespace OrderNecessity

open Finset

set_option linter.unusedSectionVars false

section Generic

variable {n : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]

namespace Net

variable (N : Net n Port Line)

/-- The pulsed set of `c`, as a lesson of the one-cell view of `c`. -/
def pulsedSub (g : State Port) (L : Lesson Line) (c : Fin n) : Finset (N.portsOf c) :=
  (N.pulsed g L c).subtype fun q => q ∈ N.portsOf c

/-- One discrete native cell per cell of `N` (M2's `LessonSys.step`, relabelled to the ports of
the cell). -/
abbrev CellSystems := (c : Fin n) → (N.portsOf c → ℕ) → Finset (N.portsOf c) → (N.portsOf c → ℕ)

/-- **M2 obligation (cell level, occurring pairs).** At every reachable state and lesson of the
curriculum, each native cell steps like M2's `cellNet θ_c C` on the pulsed set of `c`. -/
def M2CellMatch (D : N.CellSystems) (K : Finset (Lesson Line)) : Prop :=
  ∀ g, N.Reach K g → ∀ L ∈ K, ∀ c,
    D c (fun q => g q.1) (N.pulsedSub g L c) =
      (cellNet (N.portsOf c) (N.threshold c) N.cap).step (fun q => g q.1) (N.pulsedSub g L c)

/-- **M4 obligation (timing between cells).** `Phys g L` is the physical outcome of presenting
lesson `L` to the native network at gains `g`. At every reachable state and lesson of the
curriculum, its restriction to cell `c` is the isolated native cell `c` presented with exactly the
synchronous pulsed set of `c`. -/
def M4Coincidence (D : N.CellSystems) (Phys : State Port → Lesson Line → State Port)
    (K : Finset (Lesson Line)) : Prop :=
  ∀ g, N.Reach K g → ∀ L ∈ K, ∀ c (p : N.portsOf c),
    Phys g L p.1 = D c (fun q => g q.1) (N.pulsedSub g L c) p

variable {N}

/-- **One lesson transfers.** Under the two obligations, the physical lesson is the `Net` lesson. -/
theorem transfer_step {D : N.CellSystems} {Phys : State Port → Lesson Line → State Port}
    {K : Finset (Lesson Line)} (m2 : N.M2CellMatch D K) (m4 : N.M4Coincidence D Phys K)
    {g : State Port} (hg : N.Reach K g) {L : Lesson Line} (hL : L ∈ K) :
    Phys g L = N.step g L := by
  funext p
  have hp : p ∈ N.portsOf (N.owner p) := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have := m4 g hg L hL (N.owner p) ⟨p, hp⟩
  rw [this, m2 g hg L hL (N.owner p)]
  exact (N.step_eq_cell g L (N.owner p) ⟨p, hp⟩).symm

/-- **Every history transfers.** -/
theorem transfer_run {D : N.CellSystems} {Phys : State Port → Lesson Line → State Port}
    {K : Finset (Lesson Line)} (m2 : N.M2CellMatch D K) (m4 : N.M4Coincidence D Phys K) :
    ∀ (h : List (Lesson Line)) {g : State Port}, N.Reach K g → (∀ L ∈ h, L ∈ K) →
      h.foldl Phys g = h.foldl N.step g ∧ N.Reach K (h.foldl N.step g)
  | [], _, hg, _ => ⟨rfl, hg⟩
  | L :: t, g, hg, hh => by
    have hL : L ∈ K := hh L (List.mem_cons_self ..)
    simp only [List.foldl_cons]
    rw [transfer_step m2 m4 hg hL]
    exact transfer_run m2 m4 t (.step hg hL) fun L' h' => hh L' (List.mem_cons_of_mem _ h')

end Net

end Generic

namespace NativeGold

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- The gadget's curriculum: the lessons `pair i v`, `E`, `R`, `F`. -/
def curriculum (n : ℕ) : Finset (Lesson (Line n)) := univ.image Lsn.lesson

/-- **M2 shape, cell by cell.** Every cell of the gadget is an M2-matchable cell: `≤ 3` ports
(so its port type embeds into M2's `Port = Fin 3`), and either `θ = 1` with cap `1`
(`netMatch_one`) or `θ = 0` (`netMatch_zero`); and every network lesson acts on it as M2's
`cellNet θ_c 1` presented with its pulsed set. -/
theorem gadget_cells_M2_shape (c : Fin (size n m)) :
    Nonempty ((net P S).portsOf c ↪ Fin 3) ∧
    (((net P S).threshold c = 1 ∧ (net P S).cap = 1) ∨ (net P S).threshold c = 0) ∧
    ∀ g L (p : (net P S).portsOf c),
      (net P S).step g L p.1 =
        (cellNet ((net P S).portsOf c) ((net P S).threshold c) 1).step (fun q => g q.1)
          ((net P S).pulsedSub g L c) p := by
  refine ⟨(net P S).nativeCells_embed nativeCells c, ?_, fun g L p => (net P S).step_eq_cell g L c p⟩
  rcases (nativeCells (P := P) (S := S) c).2 with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- **The native key equivalence, conditional on M2 (occurring pairs) and M4.** If a physical
realisation `Phys` of the gadget satisfies `M2CellMatch` and `M4Coincidence` on the gadget's
curriculum, then a physical admissible history containing `R` and `F` reaches `post y` iff its
race input is a preimage of `y`; and every preimage is realised by `honest x`. -/
theorem native_keys_iff_preimage {D : (net P S).CellSystems}
    {Phys : State (Port n m) → Lesson (Line n) → State (Port n m)}
    (m2 : (net P S).M2CellMatch D (curriculum n))
    (m4 : (net P S).M4Coincidence D Phys (curriculum n)) (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h : List (Lsn n), Admissible h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (h.map Lsn.lesson).foldl Phys (fun _ => 0) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y := by
  have hrun : ∀ h : List (Lsn n),
      (h.map Lsn.lesson).foldl Phys (fun _ => 0) = final P S h := by
    intro h
    have := (Net.transfer_run m2 m4 (h.map Lsn.lesson) .zero (by
      intro L hL
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hL
      exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩)).1
    rw [this, List.foldl_map]
    rfl
  rw [← keys_iff_preimage]
  simp only [hrun, IsKey]
  constructor
  · rintro ⟨h, a, r, f, e, hx⟩; exact ⟨h, ⟨a, r, f, e⟩, hx⟩
  · rintro ⟨h, ⟨a, r, f, e⟩, hx⟩; exact ⟨h, a, r, f, e, hx⟩

end NativeGold

end OrderNecessity

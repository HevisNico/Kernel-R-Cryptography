import NativeHonest
import NetFront

/-! # An interface for the native gadget, built from the learning law (atomic model)

The key equivalence of the native gadget quantifies over curriculum lessons presented in an
admissible order. A device driven line by line can be presented with anything: several lines at
once, lessons out of order, repeats. This file builds, in the discrete model `Net`, a front end
made of the same cells (capped, guarded, whole-dose) that turns **every** sequence of line
presentations into an admissible history of the honest shape, and proves it.

## The front end `ifront`

One external line per lesson: `X = Lsn n` (`pair i v`, `E`, `R`, `F`). All cells have cap `1`.

```
 det         θ=2   one port per external line, preset 1: fires iff ≥ 2 lines are presented
 gc i        θ=0   ← pair i true, pair i false
 k1 i, k2 i  θ=1   ← gc i / ← k1 i, garble ← det: k1 fires from the 2nd presentation of pair i,
                   k2 from the 3rd
 kp t        θ=1   ← t (t = E, R, F), garble ← det: fires from the 2nd presentation of t
 gb          θ=0   ← det, k2 i, kp t: the garble signal
 gq i        θ=0   ← k1 i, E
 aE          θ=n+1 ← E (preset 1), q_i ← gq i, n+1 garble ports ← gb: the E gate; q_i is armed
                   by the 2nd presentation of pair i (or by an E that did not pass)
 ro t, ag t  θ=0 / θ=1  ro ← aE, R (t) or F; ag ← ro, garble ← gb: the R and F gates, armed by an
                   E that passed (or by an R / F that did not pass)
 dl l        θ=0   driver of gadget line l: a_i ← pair i true, aE; b_i ← pair i false, aE;
                   c_i ← pair i true, pair i false; d ← aE, ag R; e ← every pair, aE, ag F;
                   w ← aE, ag F
```

The composite `iface P S` puts the gadget `net P S` behind `ifront` (`Net.front`): each gadget
line is its driver, and each gadget cell gets one garble port fed by `gb`, preset at `1`.

## What is proved

* `iface_step`: one lesson of the composite, any set of lines, from an encoded state, is the step
  of an abstract machine `IState.stepL` on the front end, and on the gadget either nothing or one
  curriculum lesson (`gadgetStep`). Every lesson with two or more lines writes nothing anywhere
  (`iface_step_multi`), and so does every repeat beyond the honest shape.
* `iface_run`: after any history `H` of line presentations, the composite state is the encoded
  abstract state and the gadget state `final P S (effective H)`.
* `effective_admissibleH`: the effective history is always admissible and of the honest shape.
* `effective_accepts`: every admissible history of the honest shape, presented line by line, is
  passed unchanged; with the previous item, the interface accepts **exactly** those histories.
* `iface_post_or_fail`: **every** history of line presentations ends with the gadget either at
  `post (f x)`, the final state of the honest key of `x = xI H`, or not of the public form
  `post y` for any `y` (the public check fails).
* `iface_keys_iff_preimage`: `x` is the input of a history ending at `post y` iff `f x = y`;
  `iface_honest`: the honest presentation of `x` ends in a state that depends on `x` only through
  `f x` (front end included).

## Scope

This is the atomic (discrete) model. The detector `det` (`θ = 2`) and the gate `aE`
(`θ = n + 1`) are outside the native fragment (`NativeCells`): M2 rules out native cap-1 cells with
`θ ≥ 2`, and with `θ ≤ 1` firing is an OR of the presented lines, so no native network fires on
"two lines at once" (`Net.fires_union`, `Net.no_pair_detector` in `NetFront.lean`). The garble
port also raises the fan-in of gadget cells to four. A native or timed realisation is not
claimed. -/

namespace OrderNecessity
namespace NativeGold

open Finset Net

set_option linter.unusedSectionVars false

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-! ## Cells, ports, thresholds -/

/-- The lessons presented once: `E`, `R`, `F`. -/
inductive Ph where
  | E | R | F
  deriving DecidableEq

instance : Fintype Ph := ⟨{.E, .R, .F}, by intro x; cases x <;> simp⟩

/-- The lesson of a phase. -/
def Ph.lsn : Ph → Lsn n
  | .E => .E
  | .R => .R
  | .F => .F

def Ph.ix : Ph → ℕ
  | .E => 0
  | .R => 1
  | .F => 2

theorem Ph.ix_le (t : Ph) : t.ix ≤ 2 := by cases t <;> simp [Ph.ix]

/-- The once-lesson read by the gate `ag t`: `R` for `true`, `F` for `false`. -/
def tph (t : Bool) : Ph := if t then .R else .F

/-- Index of a gadget line. -/
def lineIx : Line n → ℕ
  | .a i => i
  | .b i => n + i
  | .c i => 2 * n + i
  | .d => 3 * n
  | .e => 3 * n + 1
  | .w => 3 * n + 2

theorem lineIx_lt (l : Line n) : lineIx l < 3 * n + 3 := by
  cases l <;> simp only [lineIx] <;> omega

theorem lineIx_inj {l l' : Line n} (h : lineIx l = lineIx l') : l = l' := by
  rcases l with i | i | i | _ | _ | _ <;> rcases l' with j | j | j | _ | _ | _ <;>
    simp only [lineIx, Line.a.injEq, Line.b.injEq, Line.c.injEq, reduceCtorEq] at h ⊢ <;>
    (try have := i.isLt) <;> (try have := j.isLt) <;> omega

/-- Cells of the front end. -/
inductive FKind (n : ℕ) where
  | gc (i : Fin n)
  | det
  | k1 (i : Fin n)
  | k2 (i : Fin n)
  | kp (t : Ph)
  | gb
  | gq (i : Fin n)
  | aE
  | ro (t : Bool)
  | ag (t : Bool)
  | dl (l : Line n)
  deriving DecidableEq

/-- Number of front-end cells. -/
def fsize (n : ℕ) : ℕ := 7 * n + 13

/-- Topological index. -/
def FKind.idx : FKind n → Fin (fsize n)
  | .gc i => ⟨i.val, by have := i.isLt; unfold fsize; omega⟩
  | .det => ⟨n, by unfold fsize; omega⟩
  | .k1 i => ⟨n + 1 + i.val, by have := i.isLt; unfold fsize; omega⟩
  | .k2 i => ⟨2 * n + 1 + i.val, by have := i.isLt; unfold fsize; omega⟩
  | .kp t => ⟨3 * n + 1 + t.ix, by have := t.ix_le; unfold fsize; omega⟩
  | .gb => ⟨3 * n + 4, by unfold fsize; omega⟩
  | .gq i => ⟨3 * n + 5 + i.val, by have := i.isLt; unfold fsize; omega⟩
  | .aE => ⟨4 * n + 5, by unfold fsize; omega⟩
  | .ro t => ⟨4 * n + 6 + bit t, by have := bit_le t; unfold fsize; omega⟩
  | .ag t => ⟨4 * n + 8 + bit t, by have := bit_le t; unfold fsize; omega⟩
  | .dl l => ⟨4 * n + 10 + lineIx l, by have := lineIx_lt l; unfold fsize; omega⟩

theorem FKind.idx_inj {a b : FKind n} (e : a.idx = b.idx) : a = b := by
  have e' := congrArg Fin.val e
  rcases a with i | _ | i | i | t | _ | i | _ | t | t | l <;>
    rcases b with i' | _ | i' | i' | t' | _ | i' | _ | t' | t' | l' <;>
    simp only [FKind.idx] at e' <;>
    (try have := i.isLt) <;> (try have := i'.isLt) <;> (try have := t.ix_le) <;>
    (try have := t'.ix_le) <;> (try have := bit_le t) <;> (try have := bit_le t') <;>
    (try have := lineIx_lt l) <;> (try have := lineIx_lt l') <;>
    (try omega) <;> (try rfl)
  all_goals first
    | (congr 1; exact Fin.ext (by omega))
    | (congr 1; exact bit_inj (by omega))
    | (cases t <;> cases t' <;> simp [Ph.ix] at e' ⊢)
    | (congr 1; exact lineIx_inj (by omega))

/-- Ports of the front end. -/
inductive FPort (n : ℕ) where
  | gcP (i : Fin n) (v : Bool)
  | detP (x : Lsn n)
  | k1P (i : Fin n)
  | k1G (i : Fin n)
  | k2P (i : Fin n)
  | k2G (i : Fin n)
  | kpP (t : Ph)
  | kpG (t : Ph)
  | gbD
  | gbK (i : Fin n)
  | gbT (t : Ph)
  | gqK (i : Fin n)
  | gqE (i : Fin n)
  | aEP
  | aEQ (i : Fin n)
  | aEG (k : Fin (n + 1))
  | roA (t : Bool)
  | roL (t : Bool)
  | agP (t : Bool)
  | agG (t : Bool)
  | daL (i : Fin n) (v : Bool)
  | daE (i : Fin n) (v : Bool)
  | dcL (i : Fin n) (v : Bool)
  | ddE
  | ddR
  | deL (i : Fin n) (v : Bool)
  | deE
  | deF
  | dwE
  | dwF
  deriving DecidableEq, Fintype

def FPort.kind : FPort n → FKind n
  | .gcP i _ => .gc i
  | .detP _ => .det
  | .k1P i => .k1 i
  | .k1G i => .k1 i
  | .k2P i => .k2 i
  | .k2G i => .k2 i
  | .kpP t => .kp t
  | .kpG t => .kp t
  | .gbD => .gb
  | .gbK _ => .gb
  | .gbT _ => .gb
  | .gqK i => .gq i
  | .gqE i => .gq i
  | .aEP => .aE
  | .aEQ _ => .aE
  | .aEG _ => .aE
  | .roA t => .ro t
  | .roL t => .ro t
  | .agP t => .ag t
  | .agG t => .ag t
  | .daL i v => .dl (lit i v)
  | .daE i v => .dl (lit i v)
  | .dcL i _ => .dl (.c i)
  | .ddE => .dl .d
  | .ddR => .dl .d
  | .deL _ _ => .dl .e
  | .deE => .dl .e
  | .deF => .dl .e
  | .dwE => .dl .w
  | .dwF => .dl .w

def FPort.src : FPort n → Source (fsize n) (Lsn n)
  | .gcP i v => .line (.pair i v)
  | .detP x => .line x
  | .k1P i => .cell (FKind.gc i).idx
  | .k1G _ => .cell FKind.det.idx
  | .k2P i => .cell (FKind.k1 i).idx
  | .k2G _ => .cell FKind.det.idx
  | .kpP t => .line t.lsn
  | .kpG _ => .cell FKind.det.idx
  | .gbD => .cell FKind.det.idx
  | .gbK i => .cell (FKind.k2 i).idx
  | .gbT t => .cell (FKind.kp t).idx
  | .gqK i => .cell (FKind.k1 i).idx
  | .gqE _ => .line .E
  | .aEP => .line .E
  | .aEQ i => .cell (FKind.gq i).idx
  | .aEG _ => .cell FKind.gb.idx
  | .roA _ => .cell FKind.aE.idx
  | .roL t => .line (tph t).lsn
  | .agP t => .cell (FKind.ro t).idx
  | .agG _ => .cell FKind.gb.idx
  | .daL i v => .line (.pair i v)
  | .daE _ _ => .cell FKind.aE.idx
  | .dcL i v => .line (.pair i v)
  | .ddE => .cell FKind.aE.idx
  | .ddR => .cell (FKind.ag true).idx
  | .deL i v => .line (.pair i v)
  | .deE => .cell FKind.aE.idx
  | .deF => .cell (FKind.ag false).idx
  | .dwE => .cell FKind.aE.idx
  | .dwF => .cell (FKind.ag false).idx

/-- The threshold of each kind. -/
def FKind.θ : FKind n → ℕ
  | .gc _ => 0
  | .det => 2
  | .k1 _ => 1
  | .k2 _ => 1
  | .kp _ => 1
  | .gb => 0
  | .gq _ => 0
  | .aE => n + 1
  | .ro _ => 0
  | .ag _ => 1
  | .dl _ => 0

/-- Thresholds of the front end. -/
noncomputable def fthr (n : ℕ) (c : Fin (fsize n)) : ℕ := by
  classical exact if h : ∃ k : FKind n, k.idx = c then h.choose.θ else 0

theorem fthr_idx (k : FKind n) : fthr n k.idx = k.θ := by
  classical
  have h : ∃ k' : FKind n, k'.idx = k.idx := ⟨k, rfl⟩
  unfold fthr
  rw [dite_eq_left_of_eq_true (eq_true h), FKind.idx_inj h.choose_spec]

/-- **The front end.** -/
noncomputable def ifront : Net (fsize n) (FPort n) (Lsn n) where
  owner p := p.kind.idx
  src := FPort.src
  acyclic := by
    intro p u e
    rcases p with ⟨i, v⟩ | x | i | i | i | i | t | t | _ | i | t | i | i | _ | i | k | t | t | t | t |
      ⟨i, v⟩ | ⟨i, v⟩ | ⟨i, v⟩ | _ | _ | ⟨i, v⟩ | _ | _ | _ | _ <;>
      simp only [FPort.src, Source.cell.injEq, reduceCtorEq] at e <;> subst e <;>
      simp only [FPort.kind, FKind.idx, Fin.mk_lt_mk] <;>
      (try have := i.isLt) <;> (try have := t.ix_le) <;> (try have := bit_le t) <;>
      first | omega | (simp [bit, lineIx]; omega)
  threshold := fthr n
  cap := 1

theorem ifront_owner (p : FPort n) : (ifront : Net _ _ (Lsn n)).owner p = p.kind.idx := rfl
theorem ifront_src (p : FPort n) : (ifront : Net _ _ (Lsn n)).src p = p.src := rfl
theorem ifront_threshold (κ : FKind n) : (ifront : Net _ _ (Lsn n)).threshold κ.idx = κ.θ :=
  fthr_idx κ

/-! ## Firing of the front-end cells, in any state -/

section Fires

variable (g : State (FPort n)) (L : Lesson (Lsn n))

/-- Embeddings of port families. -/
def detEmb : Lsn n ↪ FPort n := ⟨FPort.detP, fun _ _ h => by cases h; rfl⟩
def aEQEmb : Fin n ↪ FPort n := ⟨FPort.aEQ, fun _ _ h => by cases h; rfl⟩
def aEGEmb : Fin (n + 1) ↪ FPort n := ⟨FPort.aEG, fun _ _ h => by cases h; rfl⟩
@[simp] theorem detEmb_apply (x : Lsn n) : detEmb x = .detP x := rfl
@[simp] theorem aEQEmb_apply (i : Fin n) : aEQEmb i = .aEQ i := rfl
@[simp] theorem aEGEmb_apply (k : Fin (n + 1)) : aEGEmb k = .aEG k := rfl

/-- The kind of the owner of a port pulsed at cell `κ` is `κ`. -/
theorem kind_of_owner {p : FPort n} {κ : FKind n} (h : (ifront : Net _ _ (Lsn n)).owner p = κ.idx) :
    p.kind = κ := FKind.idx_inj h

theorem ffires_gc (i : Fin n) :
    ifront.fires g L (FKind.gc i).idx = true ↔ ∃ v, Lsn.pair i v ∈ L := by
  rw [fires_thr0 (fthr_idx (.gc i))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.gc.injEq, reduceCtorEq] at hk
    subst hk
    exact ⟨_, by simpa [ifront_src, FPort.src, srcActive] using act⟩
  · rintro ⟨v, hv⟩
    exact ⟨.gcP i v, rfl, by simpa [ifront_src, FPort.src, srcActive] using hv⟩

theorem ffires_det :
    ifront.fires g L FKind.det.idx = true ↔ L.Nonempty ∧ 2 ≤ ∑ x ∈ L, g (.detP x) := by
  have hp : ifront.pulsed g L FKind.det.idx = L.map detEmb := by
    ext p
    rw [mem_pulsed, Finset.mem_map]
    constructor
    · rintro ⟨hk, act⟩
      have hk := kind_of_owner hk
      cases p <;> simp only [FPort.kind, reduceCtorEq] at hk
      exact ⟨_, by simpa [ifront_src, FPort.src, srcActive] using act, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, by simpa [ifront_src, FPort.src, srcActive] using hx⟩
  rw [fires_iff, hp, Finset.map_nonempty, Finset.sum_map, ifront_threshold]
  rfl

theorem ffires_k1 (i : Fin n) :
    ifront.fires g L (FKind.k1 i).idx = true ↔
      (ifront.fires g L (FKind.gc i).idx = true ∧ 0 < g (.k1P i)) ∨
        (ifront.fires g L FKind.det.idx = true ∧ 0 < g (.k1G i)) := by
  rw [fires_thr1 (fthr_idx (.k1 i))]
  constructor
  · rintro ⟨p, hk, act, pos⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.k1.injEq, reduceCtorEq] at hk <;> subst hk
    · exact Or.inl ⟨by simpa [ifront_src, FPort.src, srcActive] using act, pos⟩
    · exact Or.inr ⟨by simpa [ifront_src, FPort.src, srcActive] using act, pos⟩
  · rintro (⟨h, pos⟩ | ⟨h, pos⟩)
    · exact ⟨.k1P i, rfl, by simpa [ifront_src, FPort.src, srcActive] using h, pos⟩
    · exact ⟨.k1G i, rfl, by simpa [ifront_src, FPort.src, srcActive] using h, pos⟩

theorem ffires_k2 (i : Fin n) :
    ifront.fires g L (FKind.k2 i).idx = true ↔
      (ifront.fires g L (FKind.k1 i).idx = true ∧ 0 < g (.k2P i)) ∨
        (ifront.fires g L FKind.det.idx = true ∧ 0 < g (.k2G i)) := by
  rw [fires_thr1 (fthr_idx (.k2 i))]
  constructor
  · rintro ⟨p, hk, act, pos⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.k2.injEq, reduceCtorEq] at hk <;> subst hk
    · exact Or.inl ⟨by simpa [ifront_src, FPort.src, srcActive] using act, pos⟩
    · exact Or.inr ⟨by simpa [ifront_src, FPort.src, srcActive] using act, pos⟩
  · rintro (⟨h, pos⟩ | ⟨h, pos⟩)
    · exact ⟨.k2P i, rfl, by simpa [ifront_src, FPort.src, srcActive] using h, pos⟩
    · exact ⟨.k2G i, rfl, by simpa [ifront_src, FPort.src, srcActive] using h, pos⟩

theorem ffires_kp (t : Ph) :
    ifront.fires g L (FKind.kp t).idx = true ↔
      (t.lsn ∈ L ∧ 0 < g (.kpP t)) ∨ (ifront.fires g L FKind.det.idx = true ∧ 0 < g (.kpG t)) := by
  rw [fires_thr1 (fthr_idx (.kp t))]
  constructor
  · rintro ⟨p, hk, act, pos⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.kp.injEq, reduceCtorEq] at hk <;> subst hk
    · exact Or.inl ⟨by simpa [ifront_src, FPort.src, srcActive] using act, pos⟩
    · exact Or.inr ⟨by simpa [ifront_src, FPort.src, srcActive] using act, pos⟩
  · rintro (⟨h, pos⟩ | ⟨h, pos⟩)
    · exact ⟨.kpP t, rfl, by simpa [ifront_src, FPort.src, srcActive] using h, pos⟩
    · exact ⟨.kpG t, rfl, by simpa [ifront_src, FPort.src, srcActive] using h, pos⟩

theorem ffires_gb :
    ifront.fires g L FKind.gb.idx = true ↔
      ifront.fires g L FKind.det.idx = true ∨ (∃ i, ifront.fires g L (FKind.k2 i).idx = true) ∨
        ∃ t, ifront.fires g L (FKind.kp t).idx = true := by
  rw [fires_thr0 (fthr_idx .gb)]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, reduceCtorEq] at hk
    · exact Or.inl (by simpa [ifront_src, FPort.src, srcActive] using act)
    · exact Or.inr (Or.inl ⟨_, by simpa [ifront_src, FPort.src, srcActive] using act⟩)
    · exact Or.inr (Or.inr ⟨_, by simpa [ifront_src, FPort.src, srcActive] using act⟩)
  · rintro (h | ⟨i, h⟩ | ⟨t, h⟩)
    · exact ⟨.gbD, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨.gbK i, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨.gbT t, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩

theorem ffires_gq (i : Fin n) :
    ifront.fires g L (FKind.gq i).idx = true ↔
      ifront.fires g L (FKind.k1 i).idx = true ∨ Lsn.E ∈ L := by
  rw [fires_thr0 (fthr_idx (.gq i))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.gq.injEq, reduceCtorEq] at hk <;> subst hk
    · exact Or.inl (by simpa [ifront_src, FPort.src, srcActive] using act)
    · exact Or.inr (by simpa [ifront_src, FPort.src, srcActive] using act)
  · rintro (h | h)
    · exact ⟨.gqK i, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨.gqE i, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩

theorem fmem_pulsed_aE (p : FPort n) :
    p ∈ ifront.pulsed g L FKind.aE.idx ↔
      (p = .aEP ∧ Lsn.E ∈ L) ∨ (∃ i, p = .aEQ i ∧ ifront.fires g L (FKind.gq i).idx = true) ∨
        (∃ k, p = .aEG k ∧ ifront.fires g L FKind.gb.idx = true) := by
  rw [mem_pulsed]
  constructor
  · rintro ⟨hk, act⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, reduceCtorEq] at hk
    · exact Or.inl ⟨rfl, by simpa [ifront_src, FPort.src, srcActive] using act⟩
    · exact Or.inr (Or.inl ⟨_, rfl, by simpa [ifront_src, FPort.src, srcActive] using act⟩)
    · exact Or.inr (Or.inr ⟨_, rfl, by simpa [ifront_src, FPort.src, srcActive] using act⟩)
  · rintro (⟨rfl, h⟩ | ⟨i, rfl, h⟩ | ⟨k, rfl, h⟩)
    · exact ⟨rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩

/-- The E gate fires on a garbled lesson. -/
theorem ffires_aE_garble (hg : ∀ k, g (.aEG k) = 1)
    (hb : ifront.fires g L FKind.gb.idx = true) : ifront.fires g L FKind.aE.idx = true := by
  have sub : (univ : Finset (Fin (n + 1))).map aEGEmb ⊆
      ifront.pulsed g L FKind.aE.idx := by
    intro p hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hp
    exact (fmem_pulsed_aE g L _).2 (Or.inr (Or.inr ⟨k, rfl, hb⟩))
  rw [fires_iff, ifront_threshold]
  refine ⟨⟨_, sub (Finset.mem_map_of_mem _ (Finset.mem_univ 0))⟩, ?_⟩
  calc n + 1 = ∑ p ∈ (univ : Finset (Fin (n + 1))).map aEGEmb,
        g p := by simp [hg]
    _ ≤ _ := Finset.sum_le_sum_of_subset sub

/-- With the garble silent, the E gate never fires without `E`. -/
theorem ffires_aE_noE (hq : ∀ i, g (.aEQ i) ≤ 1)
    (hb : ifront.fires g L FKind.gb.idx = false) (hE : Lsn.E ∉ L) :
    ifront.fires g L FKind.aE.idx = false := by
  have sub : ifront.pulsed g L FKind.aE.idx ⊆
      (univ : Finset (Fin n)).map aEQEmb := by
    intro p hp
    rcases (fmem_pulsed_aE g L p).1 hp with ⟨-, h⟩ | ⟨i, rfl, -⟩ | ⟨-, -, h⟩
    · exact absurd h hE
    · exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
    · rw [hb] at h; exact absurd h Bool.false_ne_true
  rw [Bool.eq_false_iff]
  intro h
  rw [fires_iff, ifront_threshold] at h
  have := le_trans h.2 (Finset.sum_le_sum_of_subset sub)
  have h2 : ∑ p ∈ (univ : Finset (Fin n)).map aEQEmb, g p ≤ n := by
    rw [Finset.sum_map]
    calc ∑ i : Fin n, g (FPort.aEQ i) ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hq i
      _ = n := by simp
  simp only [FKind.θ] at this
  omega

/-- With the garble silent and `E` presented, the E gate fires iff every `q` port is armed. -/
theorem ffires_aE_E (hq : ∀ i, g (.aEQ i) ≤ 1) (hP : g .aEP = 1)
    (hb : ifront.fires g L FKind.gb.idx = false) (hE : Lsn.E ∈ L) :
    ifront.fires g L FKind.aE.idx = true ↔ ∀ i, g (.aEQ i) = 1 := by
  have hgq : ∀ i, ifront.fires g L (FKind.gq i).idx = true := fun i => (ffires_gq g L i).2 (Or.inr hE)
  have hp : ifront.pulsed g L FKind.aE.idx =
      insert FPort.aEP ((univ : Finset (Fin n)).map aEQEmb) := by
    ext p
    rw [fmem_pulsed_aE, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (⟨rfl, -⟩ | ⟨i, rfl, -⟩ | ⟨-, -, h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Finset.mem_univ _, rfl⟩
      · rw [hb] at h; exact absurd h Bool.false_ne_true
    · rintro (rfl | ⟨i, -, rfl⟩)
      · exact Or.inl ⟨rfl, hE⟩
      · exact Or.inr (Or.inl ⟨i, rfl, hgq i⟩)
  have hnot : FPort.aEP ∉ (univ : Finset (Fin n)).map aEQEmb := by
    simp
  rw [fires_iff, ifront_threshold, hp, Finset.sum_insert hnot, Finset.sum_map, hP]
  simp only [FKind.θ, Finset.insert_nonempty, true_and, aEQEmb_apply]
  constructor
  · intro h i
    by_contra hi
    have hi' : g (.aEQ i) = 0 := by have := hq i; omega
    have : ∑ j : Fin n, g (FPort.aEQ j) < n := by
      calc ∑ j : Fin n, g (FPort.aEQ j) < ∑ _j : Fin n, 1 :=
            Finset.sum_lt_sum (fun j _ => hq j) ⟨i, Finset.mem_univ _, by omega⟩
        _ = n := by simp
    omega
  · intro h
    have : ∑ j : Fin n, g (FPort.aEQ j) = n := by simp [h]
    omega

theorem ffires_ro (t : Bool) :
    ifront.fires g L (FKind.ro t).idx = true ↔
      ifront.fires g L FKind.aE.idx = true ∨ (tph t).lsn ∈ L := by
  rw [fires_thr0 (fthr_idx (.ro t))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.ro.injEq, reduceCtorEq] at hk <;> subst hk
    · exact Or.inl (by simpa [ifront_src, FPort.src, srcActive] using act)
    · exact Or.inr (by simpa [ifront_src, FPort.src, srcActive] using act)
  · rintro (h | h)
    · exact ⟨.roA t, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨.roL t, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩

theorem ffires_ag (t : Bool) :
    ifront.fires g L (FKind.ag t).idx = true ↔
      (ifront.fires g L (FKind.ro t).idx = true ∧ 0 < g (.agP t)) ∨
        (ifront.fires g L FKind.gb.idx = true ∧ 0 < g (.agG t)) := by
  rw [fires_thr1 (fthr_idx (.ag t))]
  constructor
  · rintro ⟨p, hk, act, pos⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.ag.injEq, reduceCtorEq] at hk <;> subst hk
    · exact Or.inl ⟨by simpa [ifront_src, FPort.src, srcActive] using act, pos⟩
    · exact Or.inr ⟨by simpa [ifront_src, FPort.src, srcActive] using act, pos⟩
  · rintro (⟨h, pos⟩ | ⟨h, pos⟩)
    · exact ⟨.agP t, rfl, by simpa [ifront_src, FPort.src, srcActive] using h, pos⟩
    · exact ⟨.agG t, rfl, by simpa [ifront_src, FPort.src, srcActive] using h, pos⟩

theorem lit_eq_lit {i j : Fin n} {v w : Bool} : lit i v = lit j w ↔ i = j ∧ v = w := by
  cases v <;> cases w <;> simp [lit]
@[simp] theorem lit_ne_c {i j : Fin n} {v : Bool} : lit i v ≠ .c j := by cases v <;> simp [lit]
@[simp] theorem lit_ne_d {i : Fin n} {v : Bool} : lit i v ≠ .d := by cases v <;> simp [lit]
@[simp] theorem lit_ne_e {i : Fin n} {v : Bool} : lit i v ≠ .e := by cases v <;> simp [lit]
@[simp] theorem lit_ne_w {i : Fin n} {v : Bool} : lit i v ≠ .w := by cases v <;> simp [lit]
@[simp] theorem c_ne_lit {i j : Fin n} {v : Bool} : .c j ≠ lit i v := by cases v <;> simp [lit]
@[simp] theorem d_ne_lit {i : Fin n} {v : Bool} : .d ≠ lit i v := by cases v <;> simp [lit]
@[simp] theorem e_ne_lit {i : Fin n} {v : Bool} : .e ≠ lit i v := by cases v <;> simp [lit]
@[simp] theorem w_ne_lit {i : Fin n} {v : Bool} : .w ≠ lit i v := by cases v <;> simp [lit]

theorem ffires_dlit (i : Fin n) (v : Bool) :
    ifront.fires g L (FKind.dl (lit i v)).idx = true ↔
      Lsn.pair i v ∈ L ∨ ifront.fires g L FKind.aE.idx = true := by
  rw [fires_thr0 (fthr_idx (.dl (lit i v)))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.dl.injEq, reduceCtorEq, lit_eq_lit, c_ne_lit,
      d_ne_lit, e_ne_lit, w_ne_lit] at hk
    · obtain ⟨rfl, rfl⟩ := hk
      exact Or.inl (by simpa [ifront_src, FPort.src, srcActive] using act)
    · obtain ⟨rfl, rfl⟩ := hk
      exact Or.inr (by simpa [ifront_src, FPort.src, srcActive] using act)
  · rintro (h | h)
    · exact ⟨.daL i v, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨.daE i v, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩

theorem ffires_dc (i : Fin n) :
    ifront.fires g L (FKind.dl (.c i)).idx = true ↔ ∃ v, Lsn.pair i v ∈ L := by
  rw [fires_thr0 (fthr_idx (.dl (.c i)))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.dl.injEq, reduceCtorEq, Line.c.injEq] at hk
    · exact absurd hk lit_ne_c
    · exact absurd hk lit_ne_c
    · subst hk; exact ⟨_, by simpa [ifront_src, FPort.src, srcActive] using act⟩
  · rintro ⟨v, h⟩
    exact ⟨.dcL i v, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩

theorem ffires_dd :
    ifront.fires g L (FKind.dl .d).idx = true ↔
      ifront.fires g L FKind.aE.idx = true ∨ ifront.fires g L (FKind.ag true).idx = true := by
  rw [fires_thr0 (fthr_idx (.dl .d))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.dl.injEq, reduceCtorEq] at hk
    · exact absurd hk lit_ne_d
    · exact absurd hk lit_ne_d
    · exact Or.inl (by simpa [ifront_src, FPort.src, srcActive] using act)
    · exact Or.inr (by simpa [ifront_src, FPort.src, srcActive] using act)
  · rintro (h | h)
    · exact ⟨.ddE, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨.ddR, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩

theorem ffires_de :
    ifront.fires g L (FKind.dl .e).idx = true ↔
      (∃ i v, Lsn.pair i v ∈ L) ∨ ifront.fires g L FKind.aE.idx = true ∨
        ifront.fires g L (FKind.ag false).idx = true := by
  rw [fires_thr0 (fthr_idx (.dl .e))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.dl.injEq, reduceCtorEq] at hk
    · exact absurd hk lit_ne_e
    · exact absurd hk lit_ne_e
    · exact Or.inl ⟨_, _, by simpa [ifront_src, FPort.src, srcActive] using act⟩
    · exact Or.inr (Or.inl (by simpa [ifront_src, FPort.src, srcActive] using act))
    · exact Or.inr (Or.inr (by simpa [ifront_src, FPort.src, srcActive] using act))
  · rintro (⟨i, v, h⟩ | h | h)
    · exact ⟨.deL i v, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨.deE, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨.deF, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩

theorem ffires_dw :
    ifront.fires g L (FKind.dl .w).idx = true ↔
      ifront.fires g L FKind.aE.idx = true ∨ ifront.fires g L (FKind.ag false).idx = true := by
  rw [fires_thr0 (fthr_idx (.dl .w))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := kind_of_owner hk
    cases p <;> simp only [FPort.kind, FKind.dl.injEq, reduceCtorEq] at hk
    · exact absurd hk lit_ne_w
    · exact absurd hk lit_ne_w
    · exact Or.inl (by simpa [ifront_src, FPort.src, srcActive] using act)
    · exact Or.inr (by simpa [ifront_src, FPort.src, srcActive] using act)
  · rintro (h | h)
    · exact ⟨.dwE, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩
    · exact ⟨.dwF, rfl, by simpa [ifront_src, FPort.src, srcActive] using h⟩

/-- One lesson of the front end, port by port. -/
theorem fstep_eq (p : FPort n) :
    ifront.step g L p =
      if srcActive (ifront.fires g L) L p.src = true ∧ ifront.fires g L p.kind.idx = false ∧
        g p < 1 then g p + 1 else g p := by
  unfold Net.step
  simp only [Net.mem_pulsed, ifront_owner, true_and]
  rfl

end Fires

/-! ## The abstract machine and the encoding of front-end states -/

/-- Abstract state of the front end: presentations of each pair that reached the gadget (`cnt`),
the once-lessons already presented (`done`), and whether `E` passed its gate (`eff`). -/
@[ext] structure IState (n : ℕ) where
  cnt : Fin n → ℕ
  done : Ph → Bool
  eff : Bool

/-- The initial abstract state. -/
def IState.init : IState n := ⟨fun _ => 0, fun _ => false, false⟩

/-- `R` (`t = true`) or `F` (`t = false`) presented alone. -/
def IState.nextRF (σ : IState n) (t : Bool) : IState n × Option (Lsn n) :=
  if σ.done (tph t) = true then (σ, none)
  else (⟨σ.cnt, Function.update σ.done (tph t) true, σ.eff⟩,
    if σ.eff = true then some (tph t).lsn else none)

/-- **The abstract machine on one line presented alone.** The output is the curriculum lesson that
reaches the gadget, if any. -/
def IState.next (σ : IState n) : Lsn n → IState n × Option (Lsn n)
  | .pair i v =>
    if 2 ≤ σ.cnt i then (σ, none) else (⟨bump σ.cnt i, σ.done, σ.eff⟩, some (.pair i v))
  | .E =>
    if σ.done .E = true then (σ, none)
    else if ∀ i, 2 ≤ σ.cnt i then (⟨σ.cnt, Function.update σ.done .E true, true⟩, some .E)
    else (⟨σ.cnt, Function.update σ.done .E true, σ.eff⟩, none)
  | .R => σ.nextRF true
  | .F => σ.nextRF false

/-- **The abstract machine on any set of lines**: only a single line acts. -/
noncomputable def IState.stepL (σ : IState n) (L : Lesson (Lsn n)) : IState n × Option (Lsn n) :=
  if h : ∃ x, L = {x} then σ.next h.choose else (σ, none)

theorem IState.stepL_single (σ : IState n) (x : Lsn n) : σ.stepL {x} = σ.next x := by
  have h : ∃ y, ({x} : Finset (Lsn n)) = {y} := ⟨x, rfl⟩
  unfold IState.stepL
  rw [dite_eq_left_of_eq_true (eq_true h), ← Finset.singleton_inj.1 h.choose_spec]

theorem IState.stepL_not (σ : IState n) {L : Lesson (Lsn n)} (h : ¬ ∃ x, L = {x}) :
    σ.stepL L = (σ, none) := by
  unfold IState.stepL; rw [dite_eq_right_of_eq_false (eq_false h)]

/-- **The encoding** of an abstract state as gains of the front end. -/
def fstate (σ : IState n) : State (FPort n)
  | .detP _ => 1
  | .k1P i => if 1 ≤ σ.cnt i then 1 else 0
  | .k1G _ => 1
  | .k2P i => if 2 ≤ σ.cnt i then 1 else 0
  | .k2G _ => 1
  | .kpP t => if σ.done t = true then 1 else 0
  | .kpG _ => 1
  | .aEP => 1
  | .aEQ i => if 2 ≤ σ.cnt i ∨ σ.done .E = true then 1 else 0
  | .aEG _ => 1
  | .agP t => if σ.eff = true ∨ σ.done (tph t) = true then 1 else 0
  | .agG _ => 1
  | _ => 0

theorem pos_ite {c : Prop} [Decidable c] : (0 < if c then 1 else 0) ↔ c := by
  split_ifs with h <;> simp [h]

theorem fstate_le (σ : IState n) (p : FPort n) : fstate σ p ≤ 1 := by
  cases p <;> simp only [fstate] <;> (try split_ifs) <;> omega

/-- The gadget lines driven by the front end. -/
noncomputable def fdriven (σ : IState n) (L : Lesson (Lsn n)) : Lesson (Line n) :=
  univ.filter fun l => ifront.fires (fstate σ) L (FKind.dl l).idx = true

/-! ### A single line -/

section Single

variable (σ : IState n) (x : Lsn n)

theorem sfires_det : ifront.fires (fstate σ) {x} FKind.det.idx = false := by
  rw [Bool.eq_false_iff, Ne, ffires_det]
  simp [fstate]

theorem sfires_gc (j : Fin n) :
    ifront.fires (fstate σ) {x} (FKind.gc j).idx = decide (∃ v, x = .pair j v) := by
  rw [Bool.eq_iff_iff, ffires_gc, decide_eq_true_iff]
  simp only [Finset.mem_singleton]
  exact ⟨fun ⟨v, h⟩ => ⟨v, h.symm⟩, fun ⟨v, h⟩ => ⟨v, h.symm⟩⟩

theorem sfires_k1 (j : Fin n) :
    ifront.fires (fstate σ) {x} (FKind.k1 j).idx =
      decide ((∃ v, x = .pair j v) ∧ 1 ≤ σ.cnt j) := by
  rw [Bool.eq_iff_iff, ffires_k1, sfires_gc, sfires_det, decide_eq_true_iff]
  simp [fstate, pos_ite]

theorem sfires_k2 (j : Fin n) :
    ifront.fires (fstate σ) {x} (FKind.k2 j).idx =
      decide ((∃ v, x = .pair j v) ∧ 2 ≤ σ.cnt j) := by
  rw [Bool.eq_iff_iff, ffires_k2, sfires_k1, sfires_det, decide_eq_true_iff]
  simp only [fstate, pos_ite, decide_eq_true_eq, Bool.false_eq_true, false_and, or_false]
  constructor
  · rintro ⟨⟨h, -⟩, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨⟨h, by omega⟩, h2⟩

theorem sfires_kp (t : Ph) :
    ifront.fires (fstate σ) {x} (FKind.kp t).idx = decide (x = t.lsn ∧ σ.done t = true) := by
  rw [Bool.eq_iff_iff, ffires_kp, sfires_det, decide_eq_true_iff]
  simp only [Finset.mem_singleton, fstate, pos_ite, Bool.false_eq_true, false_and, or_false]
  exact ⟨fun ⟨h, d⟩ => ⟨h.symm, d⟩, fun ⟨h, d⟩ => ⟨h.symm, d⟩⟩

/-- The garble condition of a single line: a pair already presented twice, or a once-lesson
already presented. -/
def GbCond (σ : IState n) (x : Lsn n) : Prop :=
  (∃ j v, x = .pair j v ∧ 2 ≤ σ.cnt j) ∨ ∃ t, x = t.lsn ∧ σ.done t = true

instance (σ : IState n) (x : Lsn n) : Decidable (GbCond σ x) := by
  unfold GbCond; infer_instance

theorem sfires_gb : ifront.fires (fstate σ) {x} FKind.gb.idx = decide (GbCond σ x) := by
  rw [Bool.eq_iff_iff, ffires_gb, sfires_det, decide_eq_true_iff, GbCond]
  simp only [sfires_k2, sfires_kp, decide_eq_true_eq, Bool.false_eq_true, false_or]
  constructor
  · rintro (⟨j, ⟨v, rfl⟩, h⟩ | h)
    · exact Or.inl ⟨j, v, rfl, h⟩
    · exact Or.inr h
  · rintro (⟨j, v, rfl, h⟩ | h)
    · exact Or.inl ⟨j, ⟨v, rfl⟩, h⟩
    · exact Or.inr h

theorem sfires_gq (j : Fin n) :
    ifront.fires (fstate σ) {x} (FKind.gq j).idx =
      decide (((∃ v, x = .pair j v) ∧ 1 ≤ σ.cnt j) ∨ x = .E) := by
  rw [Bool.eq_iff_iff, ffires_gq, sfires_k1, decide_eq_true_iff, decide_eq_true_iff,
    Finset.mem_singleton, eq_comm (a := Lsn.E)]

theorem sfires_aE :
    ifront.fires (fstate σ) {x} FKind.aE.idx =
      decide (GbCond σ x ∨ (x = .E ∧ ∀ i, 2 ≤ σ.cnt i ∨ σ.done .E = true)) := by
  by_cases hg : GbCond σ x
  · rw [ffires_aE_garble _ _ (fun _ => rfl) (by rw [sfires_gb]; simpa using hg)]
    simp [hg]
  · have hb : ifront.fires (fstate σ) {x} FKind.gb.idx = false := by rw [sfires_gb]; simpa using hg
    by_cases hE : x = .E
    · subst hE
      rw [Bool.eq_iff_iff, ffires_aE_E _ _ (fun i => fstate_le σ _) rfl hb (Finset.mem_singleton_self _)]
      simp only [fstate, hg, true_and, false_or, decide_eq_true_eq]
      constructor
      · intro h i; have := h i; split_ifs at this with h'; exact h'
      · intro h i; simp [h i]
    · rw [ffires_aE_noE _ _ (fun i => fstate_le σ _) hb (by simpa [eq_comm] using hE)]
      simp [hg, hE]

theorem sfires_ro (t : Bool) :
    ifront.fires (fstate σ) {x} (FKind.ro t).idx =
      (ifront.fires (fstate σ) {x} FKind.aE.idx || decide (x = (tph t).lsn)) := by
  rw [Bool.eq_iff_iff, ffires_ro, Bool.or_eq_true, decide_eq_true_iff, Finset.mem_singleton,
    eq_comm (a := (tph t).lsn)]

theorem sfires_ag (t : Bool) :
    ifront.fires (fstate σ) {x} (FKind.ag t).idx =
      ((ifront.fires (fstate σ) {x} (FKind.ro t).idx &&
          decide (σ.eff = true ∨ σ.done (tph t) = true)) ||
        ifront.fires (fstate σ) {x} FKind.gb.idx) := by
  rw [Bool.eq_iff_iff, ffires_ag, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
  simp [fstate, pos_ite]

theorem sfires_dlit (i : Fin n) (v : Bool) :
    ifront.fires (fstate σ) {x} (FKind.dl (lit i v)).idx =
      (decide (x = .pair i v) || ifront.fires (fstate σ) {x} FKind.aE.idx) := by
  rw [Bool.eq_iff_iff, ffires_dlit, Bool.or_eq_true, decide_eq_true_iff, Finset.mem_singleton,
    eq_comm (a := Lsn.pair i v)]

theorem sfires_dc (i : Fin n) :
    ifront.fires (fstate σ) {x} (FKind.dl (.c i)).idx = decide (∃ v, x = .pair i v) := by
  rw [Bool.eq_iff_iff, ffires_dc, decide_eq_true_iff]
  simp only [Finset.mem_singleton]
  exact ⟨fun ⟨v, h⟩ => ⟨v, h.symm⟩, fun ⟨v, h⟩ => ⟨v, h.symm⟩⟩

theorem sfires_dd :
    ifront.fires (fstate σ) {x} (FKind.dl .d).idx =
      (ifront.fires (fstate σ) {x} FKind.aE.idx || ifront.fires (fstate σ) {x} (FKind.ag true).idx) := by
  rw [Bool.eq_iff_iff, ffires_dd, Bool.or_eq_true]

theorem sfires_de :
    ifront.fires (fstate σ) {x} (FKind.dl .e).idx =
      (decide (∃ i v, x = .pair i v) || ifront.fires (fstate σ) {x} FKind.aE.idx ||
        ifront.fires (fstate σ) {x} (FKind.ag false).idx) := by
  rw [Bool.eq_iff_iff, ffires_de, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, or_assoc]
  simp only [Finset.mem_singleton]
  exact Iff.or ⟨fun ⟨i, v, h⟩ => ⟨i, v, h.symm⟩, fun ⟨i, v, h⟩ => ⟨i, v, h.symm⟩⟩ Iff.rfl

theorem sfires_dw :
    ifront.fires (fstate σ) {x} (FKind.dl .w).idx =
      (ifront.fires (fstate σ) {x} FKind.aE.idx || ifront.fires (fstate σ) {x} (FKind.ag false).idx) := by
  rw [Bool.eq_iff_iff, ffires_dw, Bool.or_eq_true]

/-- A port holding `0` or `1` is set to `1` iff it is pulsed and its cell is silent. -/
theorem fstep_01 {g : State (FPort n)} {L : Lesson (Lsn n)} {p : FPort n} (hv : g p ≤ 1) :
    ifront.step g L p =
      if srcActive (ifront.fires g L) L p.src = true ∧ ifront.fires g L p.kind.idx = false
      then 1 else g p := by
  rw [fstep_eq]
  cases srcActive (ifront.fires g L) L p.src <;> cases ifront.fires g L p.kind.idx <;> simp
  split_ifs <;> omega

theorem sstep_k1P (j : Fin n) :
    ifront.step (fstate σ) {x} (.k1P j) =
      if ∃ v, x = .pair j v then 1 else fstate σ (.k1P j) := by
  rw [fstep_01 (fstate_le σ _)]
  simp only [FPort.src, FPort.kind, srcActive, sfires_gc, sfires_k1, decide_eq_true_eq,
    decide_eq_false_iff_not, not_and, not_le]
  by_cases h : ∃ v, x = .pair j v
  · by_cases hc : 1 ≤ σ.cnt j
    · simp [h, hc, fstate]
    · have hc' : σ.cnt j < 1 := by omega
      simp [h, hc']
  · simp [h]

theorem sstep_k2P (j : Fin n) :
    ifront.step (fstate σ) {x} (.k2P j) =
      if (∃ v, x = .pair j v) ∧ 1 ≤ σ.cnt j then 1 else fstate σ (.k2P j) := by
  rw [fstep_01 (fstate_le σ _)]
  simp only [FPort.src, FPort.kind, srcActive, sfires_k1, sfires_k2, decide_eq_true_eq,
    decide_eq_false_iff_not, not_and, not_le]
  by_cases h : (∃ v, x = .pair j v) ∧ 1 ≤ σ.cnt j
  · by_cases hc : 2 ≤ σ.cnt j
    · simp [h, hc, fstate]
    · have hc' : σ.cnt j < 2 := by omega
      simp [h, hc']
  · simp only [h, false_and, ite_false]

theorem sstep_kpP (t : Ph) :
    ifront.step (fstate σ) {x} (.kpP t) = if x = t.lsn then 1 else fstate σ (.kpP t) := by
  rw [fstep_01 (fstate_le σ _)]
  simp only [FPort.src, FPort.kind, srcActive, sfires_kp, decide_eq_true_eq,
    decide_eq_false_iff_not, not_and, Finset.mem_singleton]
  by_cases h : x = t.lsn
  · by_cases hc : σ.done t = true
    · simp [h, hc, fstate]
    · simp [h, hc]
  · simp [eq_comm (a := t.lsn), h]

theorem sstep_aEQ (j : Fin n) :
    ifront.step (fstate σ) {x} (.aEQ j) =
      if ifront.fires (fstate σ) {x} (FKind.gq j).idx = true ∧
        ifront.fires (fstate σ) {x} FKind.aE.idx = false then 1 else fstate σ (.aEQ j) := by
  rw [fstep_01 (fstate_le σ _)]
  rfl

theorem sstep_agP (t : Bool) :
    ifront.step (fstate σ) {x} (.agP t) =
      if ifront.fires (fstate σ) {x} (FKind.ro t).idx = true ∧
        ifront.fires (fstate σ) {x} (FKind.ag t).idx = false then 1 else fstate σ (.agP t) := by
  rw [fstep_01 (fstate_le σ _)]
  rfl

end Single

/-- Every port outside the five learning families keeps its value, in every lesson: it belongs to a
`θ = 0` cell or is preset at the cap. -/
theorem fstep_fixed (σ : IState n) (L : Lesson (Lsn n)) (p : FPort n)
    (h : ∀ i, p ≠ .k1P i) (h2 : ∀ i, p ≠ .k2P i) (h3 : ∀ t, p ≠ .kpP t) (h4 : ∀ i, p ≠ .aEQ i)
    (h5 : ∀ t, p ≠ .agP t) : ifront.step (fstate σ) L p = fstate σ p := by
  cases p <;> first
    | (apply Net.step_thr0; rw [ifront_owner, ifront_threshold]; rfl)
    | (apply Net.step_full; simp [ifront, fstate]; done)
    | exact absurd rfl (h _)
    | exact absurd rfl (h2 _)
    | exact absurd rfl (h3 _)
    | exact absurd rfl (h4 _)
    | exact absurd rfl (h5 _)

theorem gb_pair (σ : IState n) (i : Fin n) (v : Bool) : GbCond σ (.pair i v) ↔ 2 ≤ σ.cnt i := by
  constructor
  · rintro (⟨j, w, h, c⟩ | ⟨t, h, -⟩)
    · cases h; exact c
    · cases t <;> cases h
  · intro h; exact Or.inl ⟨i, v, rfl, h⟩

theorem gb_ph (σ : IState n) (t : Ph) : GbCond σ t.lsn ↔ σ.done t = true := by
  constructor
  · rintro (⟨j, w, h, -⟩ | ⟨t', h, d⟩)
    · cases t <;> cases h
    · cases t <;> cases t' <;> first | exact d | cases h
  · intro h; exact Or.inr ⟨t, rfl, h⟩

@[simp] theorem gb_E (σ : IState n) : GbCond σ .E ↔ σ.done .E = true := gb_ph σ .E
@[simp] theorem gb_R (σ : IState n) : GbCond σ .R ↔ σ.done .R = true := gb_ph σ .R
@[simp] theorem gb_F (σ : IState n) : GbCond σ .F ↔ σ.done .F = true := gb_ph σ .F

@[simp] theorem tph_true : tph true = .R := rfl
@[simp] theorem tph_false : tph false = .F := rfl

@[simp] theorem next_pair_done (σ : IState n) (i : Fin n) (v : Bool) :
    (σ.next (.pair i v)).1.done = σ.done := by
  simp only [IState.next]; split_ifs <;> rfl
@[simp] theorem next_pair_eff (σ : IState n) (i : Fin n) (v : Bool) :
    (σ.next (.pair i v)).1.eff = σ.eff := by
  simp only [IState.next]; split_ifs <;> rfl
@[simp] theorem next_E_cnt (σ : IState n) : (σ.next .E).1.cnt = σ.cnt := by
  simp only [IState.next]; split_ifs <;> rfl
@[simp] theorem next_E_done (σ : IState n) :
    (σ.next .E).1.done = Function.update σ.done .E true := by
  simp only [IState.next]
  split_ifs with h
  · funext t; by_cases ht : t = .E
    · subst ht; simp [h]
    · simp [Function.update_of_ne ht]
  · rfl
  · rfl
@[simp] theorem nextRF_cnt (σ : IState n) (t : Bool) : (σ.nextRF t).1.cnt = σ.cnt := by
  simp only [IState.nextRF]; split_ifs <;> rfl
@[simp] theorem nextRF_eff (σ : IState n) (t : Bool) : (σ.nextRF t).1.eff = σ.eff := by
  simp only [IState.nextRF]; split_ifs <;> rfl
@[simp] theorem nextRF_done (σ : IState n) (t : Bool) :
    (σ.nextRF t).1.done = Function.update σ.done (tph t) true := by
  simp only [IState.nextRF]
  split_ifs with h
  · funext s; by_cases hs : s = tph t
    · subst hs; simp [h]
    · simp [Function.update_of_ne hs]
  all_goals rfl
@[simp] theorem next_R (σ : IState n) : σ.next .R = σ.nextRF true := rfl
@[simp] theorem next_F (σ : IState n) : σ.next .F = σ.nextRF false := rfl

/-- **The front end follows the abstract machine** on a single line. -/
theorem front_next (σ : IState n) (x : Lsn n) :
    ifront.step (fstate σ) {x} = fstate (σ.next x).1 := by
  funext p
  cases p
  case k1P j =>
    rw [sstep_k1P]
    cases x with
    | pair i v =>
      by_cases hij : i = j
      · subst hij
        by_cases h2 : 2 ≤ σ.cnt i
        · simp [IState.next, h2, fstate]; omega
        · simp [IState.next, h2, fstate, bump]
      · have : ∀ v', Lsn.pair i v ≠ .pair j v' := fun v' h => hij (by cases h; rfl)
        by_cases h2 : 2 ≤ σ.cnt i <;> simp [IState.next, h2, fstate, bump, this, Ne.symm hij]
    | E => simp [fstate]
    | R => simp [fstate]
    | F => simp [fstate]
  case k2P j =>
    rw [sstep_k2P]
    cases x with
    | pair i v =>
      by_cases hij : i = j
      · subst hij
        by_cases h2 : 2 ≤ σ.cnt i
        · simp [IState.next, h2, fstate]
        · by_cases h1 : 1 ≤ σ.cnt i
          · simp [IState.next, h2, h1, fstate, bump]
          · simp [IState.next, h2, h1, fstate, bump]
      · have : ∀ v', Lsn.pair i v ≠ .pair j v' := fun v' h => hij (by cases h; rfl)
        by_cases h2 : 2 ≤ σ.cnt i <;> simp [IState.next, h2, fstate, bump, this, Ne.symm hij]
    | E => simp [fstate]
    | R => simp [fstate]
    | F => simp [fstate]
  case kpP t =>
    rw [sstep_kpP]
    cases x with
    | pair i v =>
      have : Lsn.pair i v ≠ t.lsn := by cases t <;> simp [Ph.lsn]
      by_cases h2 : 2 ≤ σ.cnt i <;> simp [IState.next, h2, fstate, this]
    | E => cases t <;> simp [fstate, Ph.lsn]
    | R => cases t <;> simp [fstate, Ph.lsn]
    | F => cases t <;> simp [fstate, Ph.lsn]
  case aEQ j =>
    rw [sstep_aEQ, sfires_gq, sfires_aE]
    cases x with
    | pair i v =>
      simp only [gb_pair]
      by_cases hij : i = j
      · subst hij
        by_cases h2 : 2 ≤ σ.cnt i
        · simp [IState.next, h2, fstate]
        · by_cases h1 : 1 ≤ σ.cnt i
          · simp [IState.next, h2, h1, fstate, bump]
          · simp [IState.next, h2, h1, fstate, bump]
      · have : ∀ v', Lsn.pair i v ≠ .pair j v' := fun v' h => hij (by cases h; rfl)
        by_cases h2 : 2 ≤ σ.cnt i <;> simp [IState.next, h2, fstate, bump, this, Ne.symm hij]
    | E =>
      by_cases h : σ.done .E = true
      · simp [IState.next, h, fstate]
      · by_cases ha : ∀ i, 2 ≤ σ.cnt i
        · simp [IState.next, h, ha, fstate, Function.update]
        · simp [IState.next, h, ha, fstate, Function.update]
    | R => by_cases h : σ.done .R = true <;> simp [IState.next, IState.nextRF, h, fstate, Function.update]
    | F => by_cases h : σ.done .F = true <;> simp [IState.next, IState.nextRF, h, fstate, Function.update]
  case agP t =>
    rw [sstep_agP, sfires_ag, sfires_ro, sfires_aE, sfires_gb]
    cases x with
    | pair i v =>
      simp only [gb_pair]
      have : (Lsn.pair i v : Lsn n) ≠ (tph t).lsn := by cases t <;> simp [Ph.lsn]
      by_cases h2 : 2 ≤ σ.cnt i <;> simp [IState.next, h2, fstate, this]
    | E =>
      have : (Lsn.E : Lsn n) ≠ (tph t).lsn := by cases t <;> simp [Ph.lsn]
      by_cases h : σ.done .E = true
      · simp [IState.next, h, fstate, this]
      · by_cases ha : ∀ i, 2 ≤ σ.cnt i
        · cases t <;> simp [IState.next, h, ha, fstate, Function.update, Ph.lsn] <;>
            split_ifs <;> simp_all
        · cases t <;> simp [IState.next, h, ha, fstate, Function.update, Ph.lsn] <;>
            split_ifs <;> simp_all
    | R =>
      by_cases h : σ.done .R = true
      · cases t
        · simp [h, fstate, Ph.lsn]
          split_ifs <;> simp_all
        · simp [IState.nextRF, h, fstate, Ph.lsn]
      · cases t
        · simp [h, fstate, Ph.lsn]
          split_ifs <;> simp_all
        · simp [IState.nextRF, h, fstate, Ph.lsn, Function.update]
    | F =>
      by_cases h : σ.done .F = true
      · cases t
        · simp [IState.nextRF, h, fstate, Ph.lsn]
        · simp [h, fstate, Ph.lsn]
          split_ifs <;> simp_all
      · cases t
        · simp [IState.nextRF, h, fstate, Ph.lsn, Function.update]
        · simp [h, fstate, Ph.lsn]
          split_ifs <;> simp_all
  all_goals
    rw [fstep_fixed _ _ _ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h)]
    rfl

/-! ### What reaches the gadget -/

/-- What the front end hands to the gadget: nothing (the garble fires, or no gadget line is
driven), or exactly the lines of one curriculum lesson with the garble silent. -/
def FrontOut (σ : IState n) (L : Lesson (Lsn n)) : Option (Lsn n) → Prop
  | none => ifront.fires (fstate σ) L FKind.gb.idx = true ∨ fdriven σ L = ∅
  | some l => ifront.fires (fstate σ) L FKind.gb.idx = false ∧ fdriven σ L = l.lesson

theorem sfires_da (σ : IState n) (x : Lsn n) (j : Fin n) :
    ifront.fires (fstate σ) {x} (FKind.dl (.a j)).idx =
      (decide (x = .pair j true) || ifront.fires (fstate σ) {x} FKind.aE.idx) :=
  sfires_dlit σ x j true

theorem sfires_db (σ : IState n) (x : Lsn n) (j : Fin n) :
    ifront.fires (fstate σ) {x} (FKind.dl (.b j)).idx =
      (decide (x = .pair j false) || ifront.fires (fstate σ) {x} FKind.aE.idx) :=
  sfires_dlit σ x j false

theorem mem_fdriven (σ : IState n) (L : Lesson (Lsn n)) (l : Line n) :
    l ∈ fdriven σ L ↔ ifront.fires (fstate σ) L (FKind.dl l).idx = true := by
  simp [fdriven]

theorem front_out_single (σ : IState n) (x : Lsn n) : FrontOut σ {x} (σ.next x).2 := by
  cases x with
  | pair i v =>
    by_cases h2 : 2 ≤ σ.cnt i
    · simp only [IState.next, h2, ite_true, FrontOut]
      left; rw [sfires_gb]; simpa [gb_pair] using h2
    · simp only [IState.next, h2, ite_false, FrontOut]
      have hg : ¬ GbCond σ (.pair i v) := by rw [gb_pair]; exact h2
      have haE : ifront.fires (fstate σ) {Lsn.pair i v} FKind.aE.idx = false := by
        rw [sfires_aE]; simp [hg]
      refine ⟨by rw [sfires_gb]; simpa using hg, ?_⟩
      ext l
      rw [mem_fdriven]
      cases l with
      | a j => rw [sfires_da, haE]; cases v <;> simp [Lsn.lesson, pairL, lit, eq_comm]
      | b j => rw [sfires_db, haE]; cases v <;> simp [Lsn.lesson, pairL, lit, eq_comm]
      | c j => rw [sfires_dc]; cases v <;> simp [Lsn.lesson, pairL, lit, eq_comm]
      | d =>
        rw [sfires_dd, haE, sfires_ag, sfires_ro, haE, sfires_gb]
        cases v <;> simp [Lsn.lesson, pairL, lit, hg, Ph.lsn]
      | e => rw [sfires_de]; cases v <;> simp [Lsn.lesson, pairL, lit]
      | w =>
        rw [sfires_dw, haE, sfires_ag, sfires_ro, haE, sfires_gb]
        cases v <;> simp [Lsn.lesson, pairL, lit, hg, Ph.lsn]
  | E =>
    by_cases hd : σ.done .E = true
    · simp only [IState.next, hd, ite_true, FrontOut]
      left; rw [sfires_gb]; simpa using hd
    · have hg : ¬ GbCond σ .E := by rw [gb_E]; exact hd
      have hb : ifront.fires (fstate σ) {Lsn.E} FKind.gb.idx = false := by
        rw [sfires_gb]; simpa using hg
      by_cases ha : ∀ i, 2 ≤ σ.cnt i
      · have hn : (σ.next .E).2 = some .E := by simp [IState.next, hd, ha]
        rw [hn]
        have haE : ifront.fires (fstate σ) {Lsn.E} FKind.aE.idx = true := by
          rw [sfires_aE]; simp [ha]
        refine ⟨hb, ?_⟩
        ext l
        rw [mem_fdriven]
        cases l with
        | a j => rw [sfires_da, haE]; simp [Lsn.lesson, lessonE]
        | b j => rw [sfires_db, haE]; simp [Lsn.lesson, lessonE]
        | c j => rw [sfires_dc]; simp [Lsn.lesson, lessonE]
        | d => rw [sfires_dd, haE]; simp [Lsn.lesson, lessonE]
        | e => rw [sfires_de, haE]; simp [Lsn.lesson, lessonE]
        | w => rw [sfires_dw, haE]; simp [Lsn.lesson, lessonE]
      · have hn : (σ.next .E).2 = none := by simp [IState.next, hd, ha]
        rw [hn]
        right
        have haE : ifront.fires (fstate σ) {Lsn.E} FKind.aE.idx = false := by
          rw [sfires_aE]; simp [hg, ha, hd]
        have hag : ∀ t, ifront.fires (fstate σ) {Lsn.E} (FKind.ag t).idx = false := by
          intro t; rw [sfires_ag, sfires_ro, haE, hb]; cases t <;> simp [Ph.lsn]
        ext l
        rw [mem_fdriven]
        cases l with
        | a j => rw [sfires_da, haE]; simp
        | b j => rw [sfires_db, haE]; simp
        | c j => rw [sfires_dc]; simp
        | d => rw [sfires_dd, haE, hag]; simp
        | e => rw [sfires_de, haE, hag]; simp
        | w => rw [sfires_dw, haE, hag]; simp
  | R => exact front_out_RF σ true
  | F => exact front_out_RF σ false
where
  front_out_RF (σ : IState n) (t : Bool) : FrontOut σ {(tph t).lsn} (σ.nextRF t).2 := by
    by_cases hd : σ.done (tph t) = true
    · simp only [IState.nextRF, hd, ite_true, FrontOut]
      left; rw [sfires_gb, decide_eq_true_iff, gb_ph]; exact hd
    · have hg : ¬ GbCond σ (tph t).lsn := by rw [gb_ph]; exact hd
      have hb : ifront.fires (fstate σ) {(tph t).lsn} FKind.gb.idx = false := by
        rw [sfires_gb]; simpa using hg
      have hE : ((tph t).lsn : Lsn n) ≠ .E := by cases t <;> simp [Ph.lsn]
      have haE : ifront.fires (fstate σ) {(tph t).lsn} FKind.aE.idx = false := by
        rw [sfires_aE]; simp [hg, hE]
      have hag : ∀ t', ifront.fires (fstate σ) {(tph t).lsn} (FKind.ag t').idx =
          (decide (t' = t) && σ.eff) := by
        intro t'
        rw [sfires_ag, sfires_ro, haE, hb]
        cases t <;> simp only [tph_true, tph_false] at hd <;> cases t' <;> simp [Ph.lsn, hd]
      have hpair : ∀ i v, ((tph t).lsn : Lsn n) ≠ .pair i v := by
        intro i v; cases t <;> simp [Ph.lsn]
      have hdr : ∀ l, l ∈ fdriven σ {(tph t).lsn} ↔
          (σ.eff = true ∧ ((t = true ∧ l = .d) ∨ (t = false ∧ (l = .e ∨ l = .w)))) := by
        intro l
        rw [mem_fdriven]
        cases l with
        | a j => rw [sfires_da, haE]; simp [hpair]
        | b j => rw [sfires_db, haE]; simp [hpair]
        | c j => rw [sfires_dc]; simp [hpair]
        | d => rw [sfires_dd, haE, hag]; cases t <;> simp
        | e => rw [sfires_de, haE, hag]; cases t <;> simp [Ph.lsn]
        | w => rw [sfires_dw, haE, hag]; cases t <;> simp
      by_cases he : σ.eff = true
      · simp only [IState.nextRF, hd, he, ite_true, ite_false, FrontOut, Bool.false_eq_true]
        refine ⟨hb, ?_⟩
        ext l
        rw [hdr]
        cases t <;> cases l <;> simp [he, Ph.lsn, Lsn.lesson, lessonR, lessonF]
      · simp only [IState.nextRF, hd, he, ite_false, FrontOut, Bool.false_eq_true]
        right
        ext l
        rw [hdr]
        simp [he]

/-! ### Two or more lines, and no line -/

/-- **Garble.** With two or more lines, the detector fires, every learning cell of the front end
fires, and nothing of the front end is written. -/
theorem front_multi (σ : IState n) {L : Lesson (Lsn n)} (hL : 2 ≤ L.card) :
    ifront.step (fstate σ) L = fstate σ ∧ ifront.fires (fstate σ) L FKind.gb.idx = true := by
  have hdet : ifront.fires (fstate σ) L FKind.det.idx = true := by
    rw [ffires_det]
    refine ⟨Finset.card_pos.1 (by omega), ?_⟩
    have : ∑ x ∈ L, fstate σ (.detP x) = L.card := by simp [fstate]
    omega
  have hgb : ifront.fires (fstate σ) L FKind.gb.idx = true := (ffires_gb _ _).2 (Or.inl hdet)
  refine ⟨?_, hgb⟩
  funext p
  cases p
  case k1P i => exact Net.step_fires ((ffires_k1 _ _ i).2 (Or.inr ⟨hdet, by simp [fstate]⟩))
  case k2P i => exact Net.step_fires ((ffires_k2 _ _ i).2 (Or.inr ⟨hdet, by simp [fstate]⟩))
  case kpP t => exact Net.step_fires ((ffires_kp _ _ t).2 (Or.inr ⟨hdet, by simp [fstate]⟩))
  case aEQ i => exact Net.step_fires (ffires_aE_garble _ _ (fun _ => rfl) hgb)
  case agP t => exact Net.step_fires ((ffires_ag _ _ t).2 (Or.inr ⟨hgb, by simp [fstate]⟩))
  all_goals
    exact fstep_fixed _ _ _ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h)

theorem card_ge_two {L : Lesson (Lsn n)} (h0 : L ≠ ∅) (h1 : ¬ ∃ x, L = {x}) : 2 ≤ L.card := by
  by_contra h
  rcases (by omega : L.card = 0 ∨ L.card = 1) with hc | hc
  · exact h0 (Finset.card_eq_zero.1 hc)
  · exact h1 (Finset.card_eq_one.1 hc)

/-- **The front end follows the abstract machine** on every set of lines, and hands the gadget
what `FrontOut` says. -/
theorem front_step (σ : IState n) (L : Lesson (Lsn n)) :
    ifront.step (fstate σ) L = fstate (σ.stepL L).1 ∧ FrontOut σ L (σ.stepL L).2 := by
  by_cases h1 : ∃ x, L = {x}
  · obtain ⟨x, rfl⟩ := h1
    rw [IState.stepL_single]
    exact ⟨front_next σ x, front_out_single σ x⟩
  · rw [IState.stepL_not σ h1]
    by_cases h0 : L = ∅
    · subst h0
      refine ⟨Net.step_empty _ _, Or.inr ?_⟩
      ext l; simp [mem_fdriven, Net.fires_empty]
    · obtain ⟨hs, hg⟩ := front_multi σ (card_ge_two h0 h1)
      exact ⟨hs, Or.inl hg⟩

/-! ## The composite: the gadget behind the front end -/

variable (P S) in
/-- **The interface and the gadget**: `net P S` behind `ifront`, every gadget line driven by its
driver, every gadget cell garbled by `gb`. -/
noncomputable abbrev iface : Net (fsize n + size n m) (CPort (FPort n) (Port n m) (size n m)) (Lsn n) :=
  Net.front ifront (net P S) (fun l => (FKind.dl l).idx) FKind.gb.idx

/-- The encoded composite state: front end `fstate σ`, gadget `g`, garble ports at `1`. -/
def cstate (σ : IState n) (g : State (Port n m)) : State (CPort (FPort n) (Port n m) (size n m))
  | .fr q => fstate σ q
  | .gd p => g p
  | .gb _ => 1

variable (P S) in
/-- What one lesson does to the gadget: nothing, or one curriculum lesson. -/
def gadgetStep (o : Option (Lsn n)) (g : State (Port n m)) : State (Port n m) :=
  match o with
  | none => g
  | some l => (net P S).step g l.lesson

theorem thr_le_one (c : Fin (size n m)) : (net P S).threshold c ≤ 1 := by
  show thr n m c ≤ 1
  unfold thr; split_ifs <;> omega

/-- **One lesson of the composite, any set of lines.** -/
theorem iface_step (σ : IState n) (g : State (Port n m)) (L : Lesson (Lsn n)) :
    (iface P S).step (cstate σ g) L = cstate (σ.stepL L).1 (gadgetStep P S (σ.stepL L).2 g) := by
  show (Net.front ifront (net P S) (fun l => (FKind.dl l).idx) FKind.gb.idx).step (cstate σ g) L = _
  obtain ⟨h1, h2⟩ := front_step σ L
  have hth : ∀ c, (net P S).threshold c ≤ (cstate σ g) (.gb c) := fun c => thr_le_one c
  have hfr : Net.frPart (cstate σ g) = fstate σ := rfl
  have hdr : Net.drivenSet ifront (fun l => (FKind.dl l).idx) (cstate (m := m) σ g) L = fdriven σ L :=
    rfl
  funext p
  cases p with
  | fr q =>
    rw [Net.front_step_fr (show (ifront : Net _ _ (Lsn n)).cap = (net P S).cap from rfl), hfr, h1]
    rfl
  | gb c => rw [Net.front_step_gb _ _ hth]; rfl
  | gd p =>
    revert h2
    cases (σ.stepL L).2 with
    | none =>
      intro h2
      cases hb : ifront.fires (fstate σ) L FKind.gb.idx with
      | true => rw [Net.front_step_gd_garble _ _ (by rw [hfr]; exact hb) hth]; rfl
      | false =>
        have hd : fdriven σ L = ∅ := by
          rcases h2 with h | h
          · rw [hb] at h; exact absurd h Bool.false_ne_true
          · exact h
        rw [Net.front_step_gd _ _ (by rw [hfr]; exact hb), hdr, hd]
        show (net P S).step g ∅ p = g p
        rw [Net.step_empty]
    | some l =>
      intro h2
      rw [Net.front_step_gd _ _ (by rw [hfr]; exact h2.1), hdr, h2.2]
      rfl

/-- **Garble, on the composite.** A lesson with two or more lines writes nothing anywhere. -/
theorem iface_step_multi (σ : IState n) (g : State (Port n m)) {L : Lesson (Lsn n)}
    (hL : 2 ≤ L.card) : (iface P S).step (cstate σ g) L = cstate σ g := by
  rw [iface_step]
  have : ¬ ∃ x, L = {x} := by rintro ⟨x, rfl⟩; simp at hL
  rw [IState.stepL_not σ this]
  rfl

/-! ## Histories of line presentations -/

/-- One step of the abstract run: the abstract state and the effective history (the curriculum
lessons that reached the gadget, in order). -/
noncomputable def irunStep (s : IState n × List (Lsn n)) (L : Lesson (Lsn n)) :
    IState n × List (Lsn n) :=
  ((s.1.stepL L).1, s.2 ++ (s.1.stepL L).2.toList)

/-- The abstract run of a history of line presentations. -/
noncomputable def irun (H : List (Lesson (Lsn n))) : IState n × List (Lsn n) :=
  H.foldl irunStep (IState.init, [])

/-- **The effective history** of a history of line presentations. -/
noncomputable def effective (H : List (Lesson (Lsn n))) : List (Lsn n) := (irun H).2

/-- The input fixed by a history of line presentations: the letter of the first presentation of
each pair that reached the gadget (`xI_eq_first` identifies it with the first single-line
presentation of the pair). -/
noncomputable def xI (H : List (Lesson (Lsn n))) : Fin n → Bool := xOf (effective H)

variable (P S) in
/-- The composite run from the preset state (detector, garble and `aE` guard ports at `1`). -/
noncomputable def crun (H : List (Lesson (Lsn n))) :
    State (CPort (FPort n) (Port n m) (size n m)) :=
  H.foldl (iface P S).step (cstate IState.init fun _ => 0)

theorem final_snoc_opt (h : List (Lsn n)) (o : Option (Lsn n)) :
    final P S (h ++ o.toList) = gadgetStep P S o (final P S h) := by
  cases o with
  | none => simp [gadgetStep]
  | some l => simp [gadgetStep, final, List.foldl_append]

theorem iface_run_from (H : List (Lesson (Lsn n))) (s : IState n × List (Lsn n)) :
    H.foldl (iface P S).step (cstate s.1 (final P S s.2)) =
      cstate (H.foldl irunStep s).1 (final P S (H.foldl irunStep s).2) := by
  induction H generalizing s with
  | nil => rfl
  | cons L t ih =>
    rw [List.foldl_cons, iface_step, ← final_snoc_opt, List.foldl_cons]
    have := ih (irunStep s L)
    simp only [irunStep] at this ⊢
    exact this

/-- **The composite run is the abstract run.** After any history `H` of line presentations, the
front end is the encoding of the abstract state and the gadget is in the state reached by the
effective history. -/
theorem iface_run (H : List (Lesson (Lsn n))) :
    crun P S H = cstate (irun H).1 (final P S (effective H)) := by
  have := iface_run_from (P := P) (S := S) H (IState.init, [])
  exact this

/-- The gadget part of the composite run. -/
theorem iface_gadget (H : List (Lesson (Lsn n))) :
    Net.gdPart (crun P S H) = final P S (effective H) := by
  rw [iface_run]; rfl

/-! ## The effective history is admissible and of the honest shape -/

theorem admissible_snoc {h : List (Lsn n)} {l : Lsn n} (adm : Admissible h)
    (hE : l = .E → ∀ i, 2 ≤ count i h) (hRF : l = .R ∨ l = .F → Lsn.E ∈ h) :
    Admissible (h ++ [l]) := by
  have key : ∀ x u w, h ++ [l] = u ++ x :: w → (u = h ∧ x = l) ∨ ∃ w', h = u ++ x :: w' := by
    intro x u w e
    rcases List.append_eq_append_iff.1 e with ⟨a, rfl, ha⟩ | ⟨c, rfl, hc⟩
    · cases a with
      | nil => simp only [List.nil_append, List.cons.injEq] at ha; exact Or.inl ⟨by simp, ha.1.symm⟩
      | cons y t =>
        simp only [List.cons_append, List.cons.injEq] at ha
        obtain ⟨-, ht⟩ := ha
        simp at ht
    · cases c with
      | nil => simp only [List.nil_append, List.cons.injEq] at hc; exact Or.inl ⟨by simp, hc.1⟩
      | cons y t =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        exact Or.inr ⟨t, rfl⟩
  refine ⟨fun u w e i => ?_, fun u w e => ?_, fun u w e => ?_⟩
  · rcases key _ u w e with ⟨rfl, rfl⟩ | ⟨w', rfl⟩
    · exact hE rfl i
    · exact adm.1 u w' rfl i
  · rcases key _ u w e with ⟨rfl, rfl⟩ | ⟨w', rfl⟩
    · exact hRF (Or.inl rfl)
    · exact adm.2.1 u w' rfl
  · rcases key _ u w e with ⟨rfl, rfl⟩ | ⟨w', rfl⟩
    · exact hRF (Or.inr rfl)
    · exact adm.2.2 u w' rfl

/-- The invariant of the abstract run. -/
def RunInv (s : IState n × List (Lsn n)) : Prop :=
  (∀ i, count i s.2 = s.1.cnt i) ∧ (∀ i, s.1.cnt i ≤ 2) ∧
  (Lsn.E ∈ s.2 ↔ s.1.eff = true) ∧ s.2.count .E ≤ 1 ∧
  (s.1.eff = true → s.1.done .E = true ∧ ∀ i, 2 ≤ s.1.cnt i) ∧
  (∀ t : Bool, ((tph t).lsn ∈ s.2 → s.1.done (tph t) = true) ∧ s.2.count (tph t).lsn ≤ 1) ∧
  Admissible s.2

theorem runInv_init : RunInv ((IState.init, []) : IState n × List (Lsn n)) := by
  refine ⟨fun i => rfl, fun i => by simp [IState.init], by simp [IState.init], by simp,
    by simp [IState.init], fun t => by simp, ?_⟩
  refine ⟨fun u w e => ?_, fun u w e => ?_, fun u w e => ?_⟩ <;> simp at e

theorem count_snoc_pair (i j : Fin n) (v : Bool) (h : List (Lsn n)) :
    count j (h ++ [.pair i v]) = count j h + if i = j then 1 else 0 := by
  rw [count_append]; simp [count]

theorem count_snoc_ph (j : Fin n) (t : Ph) (h : List (Lsn n)) :
    count j (h ++ [t.lsn]) = count j h := by
  rw [count_append]; cases t <;> simp [count, Ph.lsn]

theorem count_snoc_ne (h : List (Lsn n)) {a b : Lsn n} (hab : b ≠ a) :
    (h ++ [b]).count a = h.count a := by
  rw [List.count_append, List.count_eq_zero_of_not_mem (fun hm => hab (List.mem_singleton.1 hm).symm),
    Nat.add_zero]

theorem count_snoc_self (h : List (Lsn n)) (a : Lsn n) : (h ++ [a]).count a = h.count a + 1 := by
  rw [List.count_append]; simp

theorem runInv_step {s : IState n × List (Lsn n)} (hs : RunInv s) (L : Lesson (Lsn n)) :
    RunInv (irunStep s L) := by
  obtain ⟨σ, h⟩ := s
  obtain ⟨hc, hc2, hEe, hE1, heff, hRF, adm⟩ := hs
  dsimp only at hc hc2 hEe hE1 heff hRF adm
  by_cases h1 : ∃ x, L = {x}
  · obtain ⟨x, rfl⟩ := h1
    simp only [irunStep, IState.stepL_single]
    cases x with
    | pair i v =>
      by_cases h2 : 2 ≤ σ.cnt i
      · simp only [IState.next, h2, ite_true, Option.toList_none, List.append_nil]
        exact ⟨hc, hc2, hEe, hE1, heff, hRF, adm⟩
      · simp only [IState.next, h2, ite_false, Option.toList_some]
        have hne : ∀ t : Bool, (tph t).lsn ≠ (Lsn.pair i v : Lsn n) := by
          intro t; cases t <;> simp [Ph.lsn]
        simp only [RunInv]
        refine ⟨fun j => ?_, fun j => ?_, ?_, ?_, ?_, fun t => ?_, ?_⟩
        · rw [count_snoc_pair, hc j]; simp only [bump]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp only [bump]; split_ifs with hj
          · subst hj; omega
          · exact hc2 j
        · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]; exact hEe
        · rw [count_snoc_ne _ (by simp)]; exact hE1
        · intro he
          exact absurd (heff he).2 (fun h' => h2 (h' i))
        · refine ⟨fun hm => ?_, ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | hm
            · exact (hRF t).1 hm
            · exact absurd hm (hne t)
          · rw [count_snoc_ne _ (Ne.symm (hne t))]; exact (hRF t).2
        · exact admissible_snoc adm (fun h => by cases h) (fun h => by rcases h with h | h <;> cases h)
    | E =>
      by_cases hd : σ.done .E = true
      · simp only [IState.next, hd, ite_true, Option.toList_none, List.append_nil]
        exact ⟨hc, hc2, hEe, hE1, heff, hRF, adm⟩
      · have hnE : Lsn.E ∉ h := fun hm => hd (heff (hEe.1 hm)).1
        by_cases ha : ∀ i, 2 ≤ σ.cnt i
        · have hn : σ.next .E = (⟨σ.cnt, Function.update σ.done .E true, true⟩, some .E) := by
            simp [IState.next, hd, ha]
          rw [hn]
          simp only [Option.toList_some]
          have hne : ∀ t : Bool, (tph t).lsn ≠ (Lsn.E : Lsn n) := by
            intro t; cases t <;> simp [Ph.lsn]
          simp only [RunInv]
          refine ⟨fun j => ?_, hc2, ?_, ?_, ?_, fun t => ?_, ?_⟩
          · rw [count_append]; simp [count, hc j]
          · simp
          · rw [count_snoc_self, List.count_eq_zero_of_not_mem hnE]
          · intro _; exact ⟨by simp, ha⟩
          · refine ⟨fun hm => ?_, ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with hm | hm
              · have := (hRF t).1 hm
                rw [Function.update_of_ne (by cases t <;> simp [tph])]; exact this
              · exact absurd hm (hne t)
            · rw [count_snoc_ne _ (Ne.symm (hne t))]; exact (hRF t).2
          · exact admissible_snoc adm (fun _ i => by rw [hc i]; exact ha i)
              (fun h => by rcases h with h | h <;> cases h)
        · have hn : σ.next .E = (⟨σ.cnt, Function.update σ.done .E true, σ.eff⟩, none) := by
            simp [IState.next, hd, ha]
          rw [hn]
          simp only [Option.toList_none, List.append_nil]
          simp only [RunInv]
          refine ⟨hc, hc2, hEe, hE1, fun he => ⟨by simp, (heff he).2⟩, fun t => ⟨fun hm => ?_,
            (hRF t).2⟩, adm⟩
          rw [Function.update_of_ne (by cases t <;> simp [tph])]; exact (hRF t).1 hm
    | R => exact runInv_RF ⟨hc, hc2, hEe, hE1, heff, hRF, adm⟩ true
    | F => exact runInv_RF ⟨hc, hc2, hEe, hE1, heff, hRF, adm⟩ false
  · simp only [irunStep, IState.stepL_not σ h1, Option.toList_none, List.append_nil]
    exact ⟨hc, hc2, hEe, hE1, heff, hRF, adm⟩
where
  runInv_RF {σ : IState n} {h : List (Lsn n)} (hs : RunInv (σ, h)) (t : Bool) :
      RunInv ((σ.nextRF t).1, h ++ (σ.nextRF t).2.toList) := by
    obtain ⟨hc, hc2, hEe, hE1, heff, hRF, adm⟩ := hs
    dsimp only at hc hc2 hEe hE1 heff hRF adm
    by_cases hd : σ.done (tph t) = true
    · simp only [IState.nextRF, hd, ite_true, Option.toList_none, List.append_nil]
      exact ⟨hc, hc2, hEe, hE1, heff, hRF, adm⟩
    · have hnE : ((tph t).lsn : Lsn n) ≠ .E := by cases t <;> simp [Ph.lsn]
      have hupd : ∀ t', Function.update σ.done (tph t) true (tph t') = true ↔
          (t' = t ∨ σ.done (tph t') = true) := by
        intro t'
        by_cases e : t' = t
        · subst e; simp
        · rw [Function.update_of_ne (by cases t <;> cases t' <;> simp_all [tph])]; simp [e]
      by_cases he : σ.eff = true
      · simp only [IState.nextRF, hd, he, ite_true, ite_false, Bool.false_eq_true,
          Option.toList_some]
        simp only [RunInv]
        refine ⟨fun j => ?_, hc2, ?_, ?_, ?_, fun t' => ⟨fun hm => ?_, ?_⟩, ?_⟩
        · rw [count_snoc_ph, hc j]
        · simp only [List.mem_append, List.mem_singleton, Ne.symm hnE, or_false, iff_true]
          exact hEe.2 he
        · rw [count_snoc_ne _ hnE]; exact hE1
        · intro _
          exact ⟨by rw [Function.update_of_ne (by cases t <;> simp [tph])]; exact (heff he).1,
            (heff he).2⟩
        · rw [hupd]
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · exact Or.inr ((hRF t').1 hm)
          · left; cases t <;> cases t' <;> simp_all [Ph.lsn, tph]
        · by_cases e : t' = t
          · subst e
            have : (tph t').lsn ∉ h := fun hm => hd ((hRF t').1 hm)
            rw [count_snoc_self, List.count_eq_zero_of_not_mem this]
          · have : ((tph t).lsn : Lsn n) ≠ (tph t').lsn := by
              cases t <;> cases t' <;> simp_all [Ph.lsn]
            rw [count_snoc_ne _ this]; exact (hRF t').2
        · exact admissible_snoc adm (fun h' => absurd h' hnE) (fun _ => hEe.2 he)
      · simp only [IState.nextRF, hd, he, ite_false, Bool.false_eq_true, Option.toList_none,
          List.append_nil]
        simp only [RunInv]
        refine ⟨hc, hc2, by simpa [he] using hEe, hE1, fun h' => absurd h' Bool.false_ne_true,
          fun t' => ⟨fun hm => ?_, (hRF t').2⟩, adm⟩
        rw [hupd]; exact Or.inr ((hRF t').1 hm)

theorem runInv_irun (H : List (Lesson (Lsn n))) : RunInv (irun H) := by
  unfold irun
  suffices ∀ (H : List (Lesson (Lsn n))) s, RunInv s → RunInv (H.foldl irunStep s) from
    this H _ runInv_init
  intro H
  induction H with
  | nil => intro s hs; exact hs
  | cons L t ih => intro s hs; exact ih _ (runInv_step hs L)

/-- **The effective history of every history of line presentations is admissible and of the
honest shape.** -/
theorem effective_admissibleH (H : List (Lesson (Lsn n))) : AdmissibleH (effective H) := by
  obtain ⟨hc, hc2, -, hE1, -, hRF, adm⟩ := runInv_irun H
  unfold effective
  refine ⟨adm, fun i => by rw [hc i]; exact hc2 i, hE1, (hRF true).2, (hRF false).2⟩

/-! ## Every admissible history of the honest shape passes unchanged -/

/-- The abstract state reached by an effective history presented line by line. -/
def σOf (h : List (Lsn n)) : IState n :=
  ⟨fun i => count i h, fun t => decide (t.lsn ∈ h), decide (Lsn.E ∈ h)⟩

/-- A history presented line by line. -/
def lineByLine (h : List (Lsn n)) : List (Lesson (Lsn n)) := h.map fun l => {l}

theorem mem_snoc_ph (h : List (Lsn n)) (t : Ph) (l : Lsn n) :
    t.lsn ∈ h ++ [l] ↔ t.lsn ∈ h ∨ t.lsn = l := by simp

/-- **The interface passes every admissible history of the honest shape unchanged.** -/
theorem irun_lineByLine {h : List (Lsn n)} (adm : AdmissibleH h) :
    irun (lineByLine h) = (σOf h, h) := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h l ih =>
    have adm' := admissibleH_prefix adm
    unfold irun lineByLine at ih ⊢
    rw [List.map_append, List.foldl_append, ih adm']
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, irunStep,
      IState.stepL_single]
    obtain ⟨⟨a1, a2, a3⟩, hc, hE, hR, hF⟩ := adm
    cases l with
    | pair i v =>
      have h1 : ¬ 2 ≤ count i h := by have := hc i; rw [count_snoc_pair] at this; simp at this; omega
      simp only [IState.next, σOf, h1, ite_false, Option.toList_some]
      refine Prod.ext ?_ rfl
      ext j
      · simp only [bump, count_snoc_pair]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · dsimp only
        show decide (j.lsn ∈ h) = decide (j.lsn ∈ h ++ [.pair i v])
        rw [decide_eq_decide]; simp only [List.mem_append, List.mem_singleton]
        cases j <;> simp [Ph.lsn]
      · dsimp only
        show decide (Lsn.E ∈ h) = decide (Lsn.E ∈ h ++ [.pair i v])
        rw [decide_eq_decide]; simp
    | E =>
      have hnE : Lsn.E ∉ h := by
        intro hm; rw [count_snoc_self] at hE; have := List.count_pos_iff.2 hm; omega
      have h2 : ∀ i, 2 ≤ count i h := a1 h [] rfl
      have hn : (σOf h).next .E = (⟨(σOf h).cnt, Function.update (σOf h).done .E true, true⟩, some .E) := by
        simp [IState.next, σOf, hnE, h2, Ph.lsn]
      rw [hn]
      refine Prod.ext ?_ rfl
      ext j
      · simp only [σOf]; rw [count_append]; simp [count]
      · simp only [σOf]
        by_cases hj : j = .E
        · subst hj; simp [Ph.lsn]
        · rw [Function.update_of_ne hj]
          show decide (j.lsn ∈ h) = decide (j.lsn ∈ h ++ [.E])
          rw [decide_eq_decide]; simp only [List.mem_append, List.mem_singleton]
          cases j <;> simp_all [Ph.lsn]
      · simp [σOf]
    | R => exact lineByLine_RF true hR (a2 h [] rfl) hc hE
    | F => exact lineByLine_RF false hF (a3 h [] rfl) hc hE
where
  lineByLine_RF {h : List (Lsn n)} (t : Bool) (hc1 : (h ++ [(tph t).lsn]).count (tph t).lsn ≤ 1)
      (hEh : Lsn.E ∈ h) (_hc : ∀ i, count i (h ++ [(tph t).lsn]) ≤ 2)
      (_hE : (h ++ [(tph t).lsn]).count (Lsn.E : Lsn n) ≤ 1) :
      (((σOf h).next (tph t).lsn).1, h ++ ((σOf h).next (tph t).lsn).2.toList) =
        (σOf (h ++ [(tph t).lsn]), h ++ [(tph t).lsn]) := by
    have hn : (tph t).lsn ∉ h := by
      intro hm; rw [count_snoc_self] at hc1; have := List.count_pos_iff.2 hm; omega
    have hnext : (σOf h).next (tph t).lsn = (σOf h).nextRF t := by cases t <;> rfl
    have hd : (σOf h).done (tph t) = false := by simp [σOf, hn]
    have he : (σOf h).eff = true := by simp [σOf, hEh]
    rw [hnext]
    simp only [IState.nextRF, hd, he, Bool.false_eq_true, ite_false, ite_true, Option.toList_some]
    refine Prod.ext ?_ rfl
    ext j
    · simp only [σOf]; rw [count_snoc_ph j (tph t)]
    · simp only [σOf]
      by_cases hj : j = tph t
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        have : j.lsn ≠ ((tph t).lsn : Lsn n) := by
          cases j <;> cases t <;> simp_all [Ph.lsn, tph]
        show decide (j.lsn ∈ h) = decide (j.lsn ∈ h ++ [(tph t).lsn])
        rw [decide_eq_decide]; simp [this]
    · simp [σOf, hEh]

/-- **The interface accepts exactly the admissible histories of the honest shape**: a list of
curriculum lessons is the effective history of some history of line presentations iff it is
admissible and of the honest shape. -/
theorem effective_iff (h : List (Lsn n)) : (∃ H, effective H = h) ↔ AdmissibleH h := by
  constructor
  · rintro ⟨H, rfl⟩; exact effective_admissibleH H
  · intro adm; exact ⟨lineByLine h, by rw [effective, irun_lineByLine adm]⟩

/-! ## The input fixed by the first presentation of each pair -/

/-- The letter of the first single-line presentation of pair `i` (`false` if there is none). -/
def firstLetter : List (Lesson (Lsn n)) → Fin n → Bool
  | [], _ => false
  | L :: t, i =>
    if L = {.pair i true} then true else if L = {.pair i false} then false else firstLetter t i

theorem next_out_pair {σ : IState n} {x : Lsn n} {i : Fin n} {v : Bool}
    (h : (σ.next x).2 = some (.pair i v)) : x = .pair i v := by
  cases x with
  | pair j w =>
    simp only [IState.next] at h; split_ifs at h
    simp only [Option.some.injEq, Lsn.pair.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | E => simp only [IState.next] at h; split_ifs at h; simp at h
  | R => simp only [next_R, IState.nextRF] at h; split_ifs at h; simp [Ph.lsn] at h
  | F => simp only [next_F, IState.nextRF] at h; split_ifs at h; simp [Ph.lsn] at h

theorem count_toList_of_ne {o : Option (Lsn n)} {i : Fin n}
    (h : ∀ v, o ≠ some (.pair i v)) : count i o.toList = 0 := by
  cases o with
  | none => rfl
  | some l =>
    cases l with
    | pair j w =>
      have : j ≠ i := fun e => h w (by rw [e])
      simp [count, this]
    | _ => rfl

theorem xOf_of_count_zero {h : List (Lsn n)} {i : Fin n} (h0 : count i h = 0) : xOf h i = false := by
  induction h with
  | nil => rfl
  | cons l t ih =>
    cases l with
    | pair j w =>
      have hj : j ≠ i := by intro e; subst e; simp [count] at h0
      simp only [count, hj, ite_false, zero_add] at h0
      simp [xOf, hj, ih h0]
    | E => exact ih h0
    | R => exact ih h0
    | F => exact ih h0

theorem xOf_irun_from (H : List (Lesson (Lsn n))) (s : IState n × List (Lsn n)) (hs : RunInv s)
    (i : Fin n) :
    (1 ≤ count i s.2 → xOf (H.foldl irunStep s).2 i = xOf s.2 i) ∧
      (count i s.2 = 0 → xOf (H.foldl irunStep s).2 i = firstLetter H i) := by
  induction H generalizing s with
  | nil => exact ⟨fun _ => rfl, fun h0 => xOf_of_count_zero h0⟩
  | cons L t ih =>
    obtain ⟨ih1, ih2⟩ := ih (irunStep s L) (runInv_step hs L)
    have e : (irunStep s L).2 = s.2 ++ (s.1.stepL L).2.toList := rfl
    rw [e] at ih1 ih2
    rw [List.foldl_cons]
    refine ⟨fun h1 => ?_, fun h0 => ?_⟩
    · rw [ih1 (by rw [count_append]; omega), xOf_append_of h1]
    · have hc0 : s.1.cnt i = 0 := by rw [← hs.1 i]; exact h0
      by_cases hL : ∃ v, L = {.pair i v}
      · obtain ⟨v, rfl⟩ := hL
        have hn : (s.1.stepL {.pair i v}).2 = some (.pair i v) := by
          rw [IState.stepL_single]; simp [IState.next, hc0]
        rw [hn] at ih1
        simp only [Option.toList_some] at ih1
        rw [ih1 (by rw [count_append]; simp [count]), xOf_append]
        have : ¬ 1 ≤ count i s.2 := by omega
        cases v <;> simp [xOf, firstLetter, this]
      · have hne : ∀ v, (s.1.stepL L).2 ≠ some (.pair i v) := by
          intro v hv
          by_cases h1' : ∃ x, L = {x}
          · obtain ⟨x, rfl⟩ := h1'
            rw [IState.stepL_single] at hv
            exact hL ⟨v, by rw [next_out_pair hv]⟩
          · rw [IState.stepL_not _ h1'] at hv; simp at hv
        rw [ih2 (by rw [count_append, count_toList_of_ne hne]; omega)]
        have h2 : ∀ v, L ≠ {.pair i v} := fun v e => hL ⟨v, e⟩
        simp [firstLetter, h2]

/-- **The input fixed by a history of line presentations is the letter of the first single-line
presentation of each pair.** -/
theorem xI_eq_first (H : List (Lesson (Lsn n))) : xI H = firstLetter H := by
  funext i
  exact (xOf_irun_from H (IState.init, []) runInv_init i).2 rfl

/-! ## The main statements -/

/-- **Every history of line presentations ends either at the final state of an honest key, or
fails the public check.** The gadget state after `H` is `post (f x)` with `x = xI H` (the letters
of the first single-line presentation of each pair), which is the final state of the honest key
`honest x`; or it is not of the public form `post y` for any `y`. -/
theorem iface_post_or_fail (H : List (Lesson (Lsn n))) :
    Net.gdPart (crun P S H) = final P S (honest (xI H)) ∨
      ∀ y, Net.gdPart (crun P S H) ≠ post y := by
  rw [iface_gadget]
  by_cases h : ∃ y, final P S (effective H) = post y
  · obtain ⟨y, hy⟩ := h
    left
    have hf := admissible_post (effective_admissibleH H).1 hy
    rw [hy, ← hf, (realisable (P := P) (S := S) (xI H)).2.2.2.2]
    rfl
  · exact Or.inr fun y hy => h ⟨y, hy⟩

/-- **The public check certifies the output.** If the gadget ends at `post y`, then `y = f x`
for the input `x = xI H` fixed by the first presentations. -/
theorem iface_check (H : List (Lesson (Lsn n))) {y : Fin m → Bool}
    (h : Net.gdPart (crun P S H) = post y) : GoldLocal.f P S (xI H) = y := by
  rw [iface_gadget] at h
  exact admissible_post (effective_admissibleH H).1 h

/-- The honest key presented line by line. -/
def honestI (x : Fin n → Bool) : List (Lesson (Lsn n)) := lineByLine (honest x)

/-- The front-end state after any honest key: every pair twice, every once-lesson done, `E`
passed. It does not depend on the key. -/
def σDone : IState n := ⟨fun _ => 2, fun _ => true, true⟩

theorem σOf_honest (x : Fin n → Bool) : σOf (honest x) = (σDone : IState n) := by
  ext i
  · exact count_honest x i
  · cases i <;> simp [σOf, σDone, honest, Ph.lsn]
  · simp [σOf, σDone, honest]

/-- **Honest keys through the interface.** The honest key of `x`, presented line by line, ends in
the composite state `cstate σDone (post (f x))`: the whole public state, front end included,
depends on `x` only through `f x`. -/
theorem iface_honest (x : Fin n → Bool) :
    crun P S (honestI x) = cstate σDone (post (GoldLocal.f P S x)) ∧ xI (honestI x) = x := by
  have hr := irun_lineByLine (honest_admissibleH x)
  have he : effective (honestI x) = honest x := by rw [effective, honestI, hr]
  refine ⟨?_, ?_⟩
  · rw [iface_run, he, (realisable (P := P) (S := S) x).2.2.2.2]
    unfold honestI; rw [hr, σOf_honest]
  · rw [xI, he]; exact (realisable (m := 0) (P := fun j => j.elim0) (S := fun j => j.elim0) x).2.2.2.1

/-- **The key equivalence through the interface.** `x` is the input fixed by some history of line
presentations that ends at `post y` iff `f x = y`. No condition on the history: any set of lines,
in any order, any number of times. -/
theorem iface_keys_iff_preimage (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ H : List (Lesson (Lsn n)), Net.gdPart (crun P S H) = post y ∧ xI H = x) ↔
      GoldLocal.f P S x = y := by
  constructor
  · rintro ⟨H, hp, rfl⟩; exact iface_check H hp
  · rintro rfl
    obtain ⟨hc, hx⟩ := iface_honest (P := P) (S := S) x
    exact ⟨honestI x, by rw [hc]; rfl, hx⟩

/-- **Forging through the interface is the same CSP.** Some history of line presentations ends at
`post y` iff `HardHalf.goldCSP P S y` is satisfiable. -/
theorem iface_forge_iff_sat (y : Fin m → Bool) :
    (∃ H : List (Lesson (Lsn n)), Net.gdPart (crun P S H) = post y) ↔
      ∃ x : Fin n → Bool, ∀ j, (HardHalf.goldCSP P S y).con j x = true := by
  constructor
  · rintro ⟨H, hp⟩
    exact ⟨xI H, fun j => by
      simp only [HardHalf.goldCSP, decide_eq_true_eq]; rw [← iface_check H hp]; rfl⟩
  · rintro ⟨x, hx⟩
    have : GoldLocal.f P S x = y := funext fun j => by
      have := hx j; simp only [HardHalf.goldCSP, decide_eq_true_eq] at this; exact this
    obtain ⟨H, hp, -⟩ := (iface_keys_iff_preimage y x).2 this
    exact ⟨H, hp⟩

end NativeGold
end OrderNecessity

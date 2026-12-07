import NativeCells
import HardHalf
import Universal
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-! # M3: a fan-in-3, `θ ≤ 1` gadget for every 5-local function (hence Goldreich, every circuit)

The gadget `GoldLocal.net` of `OrderGoldreichL` uses `θ = 5` minterm cells with five ports and
`θ = 0` merges with up to `32` ports. M2 shows that a native cell matches a one-cell `Net` only
for `θ = 1`, cap `1` or `θ = 0`, and native cells have at most three ports. This file builds,
for every per-output predicate `P : Fin m → (Fin 5 → Bool) → Bool` and wiring
`S : Fin m → Fin 5 → Fin n` (no condition on `S`), a network `net P S` inside that fragment
(`nativeCells`) that has exactly the key/preimage correspondence of the old gadget.

## The idea: AND by inhibition of a write

With `θ ≤ 1` a cell fires iff some pulsed port is (at least) at its threshold: firing is an OR
of lines. The only non-monotone operation is the *write*: a pulsed port of a **silent** cell gains
a dose. So a port `dP` fed by an active line, in a cell `D` whose other port `dQ` (already at `1`)
is fed by the OR `U` of the literals "`x_k ≠ y_k`", is written iff `U` is silent, i.e. iff the
minterm `y` matches. Reading that gain needs a later lesson; erasing it needs the same lesson.

## Cells (all `cap = 1`)

```
 lines a_i b_i c_i  w            race R(i,v)  θ=1  ports rL←lit(i,v), rC←c_i, rW←w
                                 U'(j,y)      θ=0  ports ←R(S j 2..4, ¬y_k)          (3)
                                 U (j,y)      θ=0  ports ←R(S j 0, ¬y_0), ←R(S j 1, ¬y_1), ←U'
 line d ─────────► dP ┐
                      D(j,y)     θ=1  (dQ is trained to 1 before E: inhibitor)
 U(j,y) ─────────► dQ ┘
 D(j,y) ──► zM ──► T(j, P(y), leaf)  binary OR tree, θ=0, 31 nodes per (j,v), 2 ports each
 T(j,v,root) ──► oZ(j,v) ┐
 line e ───────► oE(j)   ┴ O(j)  θ=1 readout (oE is a guard, trained by the first lesson)
```

## Lessons and the interface

* `pair i v = {lit i v, c_i, e}` (the race, as before; `e` keeps the readout quiet);
* `E = {a_i, b_i, d, e, w}`: detection. Race `R(i,v)` fires iff `x_i = v`; `U(j,y)` fires iff
  `y ≠ x∘S_j`; so exactly `dP(j, x∘S_j)` is written. Losing race ports are filled.
* `R = {d}`: readout and erasure. `D(j,y)` fires iff `dP` holds a dose, i.e. iff `y = x∘S_j`; the
  tree sends it to `O(j)` on the side `P_j(x∘S_j)`, whose port is written; every other `dP` is
  written (erased).
* `F = {w, e}`: fills the winning `rW` ports (erases `x` from the race cells).

`Admissible h`: `E` only after two presentations of every pair; `R` and `F` only after an `E`.
A key for `post y` is an admissible history containing `R` and `F` that ends at `post y`.

## Main results

* `nativeCells`: the gadget is in the native fragment (`≤ 3` ports, `θ ∈ {0,1}`, cap `1`).
* `soundness`, `realisable`, `key_gives_preimage`, `preimage_gives_key`, `key_iff_sat`.
* `size`: `2n + 159m` cells (old gadget: `2n + 35m`); `honest_length`: keys of length `2n + 3`.
* Circuits: `circuit_keygen`, `circuit_key_inverts`, `circuit_transfer`, `converse_transfer`,
  `goldEmbedding` (a `Universal.Embedding` of every circuit). -/

namespace OrderNecessity
namespace NativeGold

open Finset Net

set_option linter.unusedSectionVars false

/-! ## Encoding of minterms -/

/-- `0` or `1`. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

/-- Minterm `y : Fin 32` read as a 5-bit word. -/
def dec (y : Fin 32) (k : Fin 5) : Bool := y.val.testBit k.val

theorem dec_surj : ∀ z : Fin 5 → Bool, ∃ y : Fin 32, dec y = z := by decide

/-! ## Cells, lines, ports -/

/-- Cell kinds. -/
inductive Kind (n m : ℕ) where
  | r (i : Fin n) (v : Bool)
  | ua (j : Fin m) (y : Fin 32)
  | ub (j : Fin m) (y : Fin 32)
  | d (j : Fin m) (y : Fin 32)
  | t (j : Fin m) (v : Bool) (i : Fin 31)
  | o (j : Fin m)
  deriving DecidableEq

/-- Number of cells: `2n` race cells; per output `32 + 32` OR cells for the `U`s, `32` minterm
detectors, `62` tree nodes, `1` readout. -/
def size (n m : ℕ) : ℕ := 2 * n + 159 * m

variable {n m : ℕ}

/-- Topological index. -/
def Kind.idx : Kind n m → Fin (size n m)
  | .r i v => ⟨2 * i.val + bit v, by have := i.isLt; have := bit_le v; unfold size; omega⟩
  | .ua j y => ⟨2 * n + 32 * j.val + y.val, by have := j.isLt; have := y.isLt; unfold size; omega⟩
  | .ub j y => ⟨2 * n + 32 * m + 32 * j.val + y.val, by
      have := j.isLt; have := y.isLt; unfold size; omega⟩
  | .d j y => ⟨2 * n + 64 * m + 32 * j.val + y.val, by
      have := j.isLt; have := y.isLt; unfold size; omega⟩
  | .t j v i => ⟨2 * n + 96 * m + 62 * j.val + 31 * bit v + (30 - i.val), by
      have := j.isLt; have := i.isLt; have := bit_le v; unfold size; omega⟩
  | .o j => ⟨2 * n + 158 * m + j.val, by have := j.isLt; unfold size; omega⟩

theorem Kind.idx_inj {a b : Kind n m} (e : a.idx = b.idx) : a = b := by
  rcases a with ⟨i, v⟩ | ⟨j, y⟩ | ⟨j, y⟩ | ⟨j, y⟩ | ⟨j, v, i⟩ | j <;>
    rcases b with ⟨i', v'⟩ | ⟨j', y'⟩ | ⟨j', y'⟩ | ⟨j', y'⟩ | ⟨j', v', i'⟩ | j' <;>
    simp only [Kind.idx, Fin.mk.injEq, Kind.r.injEq, Kind.ua.injEq, Kind.ub.injEq, Kind.d.injEq,
      Kind.t.injEq, Kind.o.injEq, reduceCtorEq] at e ⊢
  all_goals
    try have := bit_le v
    try have := bit_le v'
    try have := y.isLt
    try have := y'.isLt
    try have := i.isLt
    try have := i'.isLt
    try have := j.isLt
    try have := j'.isLt
  all_goals first
    | omega
    | exact ⟨Fin.ext (by omega), bit_inj (by omega)⟩
    | exact ⟨Fin.ext (by omega), bit_inj (by omega), Fin.ext (by omega)⟩

theorem Kind.idx_eq_iff {a b : Kind n m} : a.idx = b.idx ↔ a = b :=
  ⟨Kind.idx_inj, fun h => h ▸ rfl⟩

/-- External lines. -/
inductive Line (n : ℕ) where
  | a (i : Fin n)
  | b (i : Fin n)
  | c (i : Fin n)
  | d
  | e
  | w
  deriving DecidableEq, Fintype

/-- The literal line of race cell `R i v`. -/
def lit (i : Fin n) : Bool → Line n
  | true => .a i
  | false => .b i

/-- Tree helpers: node `i < 15` has children `2i+1`, `2i+2`; leaf `y` hangs under `(30+y)/2`. -/
def up (i : Fin 15) : Fin 31 := ⟨i.val, by omega⟩
def child (i : Fin 15) (b : Bool) : Fin 31 := ⟨2 * i.val + 1 + bit b, by have := bit_le b; omega⟩
def leafPar (y : Fin 32) : Fin 31 := ⟨(30 + y.val) / 2, by omega⟩
/-- Positions `0, 1` (read by `U`) and `2, 3, 4` (read by `U'`). -/
def pos0 (k : Fin 2) : Fin 5 := ⟨k.val, by omega⟩
def pos2 (k : Fin 3) : Fin 5 := ⟨k.val + 2, by omega⟩

/-- Ports. -/
inductive Port (n m : ℕ) where
  | rL (i : Fin n) (v : Bool)
  | rC (i : Fin n) (v : Bool)
  | rW (i : Fin n) (v : Bool)
  | uaP (j : Fin m) (y : Fin 32) (k : Fin 3)
  | ubP (j : Fin m) (y : Fin 32) (k : Fin 2)
  | ubU (j : Fin m) (y : Fin 32)
  | dP (j : Fin m) (y : Fin 32)
  | dQ (j : Fin m) (y : Fin 32)
  | tC (j : Fin m) (v : Bool) (i : Fin 15) (b : Bool)
  | zM (j : Fin m) (y : Fin 32)
  | oZ (j : Fin m) (v : Bool)
  | oE (j : Fin m)
  deriving DecidableEq, Fintype

variable (P : Fin m → (Fin 5 → Bool) → Bool) (S : Fin m → Fin 5 → Fin n)

def Port.kind : Port n m → Kind n m
  | .rL i v => .r i v
  | .rC i v => .r i v
  | .rW i v => .r i v
  | .uaP j y _ => .ua j y
  | .ubP j y _ => .ub j y
  | .ubU j y => .ub j y
  | .dP j y => .d j y
  | .dQ j y => .d j y
  | .tC j v i _ => .t j v (up i)
  | .zM j y => .t j (P j (dec y)) (leafPar y)
  | .oZ j _ => .o j
  | .oE j => .o j

def Port.src : Port n m → Source (size n m) (Line n)
  | .rL i v => .line (lit i v)
  | .rC i _ => .line (.c i)
  | .rW _ _ => .line .w
  | .uaP j y k => .cell (Kind.r (S j (pos2 k)) (!dec y (pos2 k))).idx
  | .ubP j y k => .cell (Kind.r (S j (pos0 k)) (!dec y (pos0 k))).idx
  | .ubU j y => .cell (Kind.ua j y).idx
  | .dP _ _ => .line .d
  | .dQ j y => .cell (Kind.ub j y).idx
  | .tC j v i b => .cell (Kind.t j v (child i b)).idx
  | .zM j y => .cell (Kind.d j y).idx
  | .oZ j v => .cell (Kind.t j v 0).idx
  | .oE _ => .line .e

/-- Thresholds: `1` on race cells, `0` on `U'`, `U`, `1` on detectors, `0` on tree nodes, `1` on
readouts. -/
def thr (n m : ℕ) (c : Fin (size n m)) : ℕ :=
  if c.val < 2 * n then 1 else if c.val < 2 * n + 64 * m then 0
  else if c.val < 2 * n + 96 * m then 1 else if c.val < 2 * n + 158 * m then 0 else 1

/-- The threshold of each kind. -/
def Kind.θ : Kind n m → ℕ
  | .r _ _ => 1
  | .ua _ _ => 0
  | .ub _ _ => 0
  | .d _ _ => 1
  | .t _ _ _ => 0
  | .o _ => 1

theorem thr_idx (k : Kind n m) : thr n m k.idx = k.θ := by
  unfold thr
  rcases k with ⟨i, v⟩ | ⟨j, y⟩ | ⟨j, y⟩ | ⟨j, y⟩ | ⟨j, v, i⟩ | j
  · have := bit_le v; have := i.isLt
    show (if 2 * i.val + bit v < 2 * n then 1 else _) = 1
    simp only [show 2 * i.val + bit v < 2 * n by omega, ite_true]
  · have := y.isLt; have := j.isLt
    show (if 2 * n + 32 * j.val + y.val < 2 * n then 1
      else if 2 * n + 32 * j.val + y.val < 2 * n + 64 * m then 0 else _) = 0
    simp only [show ¬ 2 * n + 32 * j.val + y.val < 2 * n by omega,
      show 2 * n + 32 * j.val + y.val < 2 * n + 64 * m by omega, ite_true, ite_false]
  · have := y.isLt; have := j.isLt
    show (if 2 * n + 32 * m + 32 * j.val + y.val < 2 * n then 1
      else if 2 * n + 32 * m + 32 * j.val + y.val < 2 * n + 64 * m then 0 else _) = 0
    simp only [show ¬ 2 * n + 32 * m + 32 * j.val + y.val < 2 * n by omega,
      show 2 * n + 32 * m + 32 * j.val + y.val < 2 * n + 64 * m by omega, ite_true, ite_false]
  · have := y.isLt; have := j.isLt
    show (if 2 * n + 64 * m + 32 * j.val + y.val < 2 * n then 1
      else if 2 * n + 64 * m + 32 * j.val + y.val < 2 * n + 64 * m then 0
      else if 2 * n + 64 * m + 32 * j.val + y.val < 2 * n + 96 * m then 1 else _) = 1
    simp only [show ¬ 2 * n + 64 * m + 32 * j.val + y.val < 2 * n by omega,
      show ¬ 2 * n + 64 * m + 32 * j.val + y.val < 2 * n + 64 * m by omega,
      show 2 * n + 64 * m + 32 * j.val + y.val < 2 * n + 96 * m by omega, ite_true, ite_false]
  · have := bit_le v; have := i.isLt; have := j.isLt
    show (if 2 * n + 96 * m + 62 * j.val + 31 * bit v + (30 - i.val) < 2 * n then 1
      else if 2 * n + 96 * m + 62 * j.val + 31 * bit v + (30 - i.val) < 2 * n + 64 * m then 0
      else if 2 * n + 96 * m + 62 * j.val + 31 * bit v + (30 - i.val) < 2 * n + 96 * m then 1
      else if 2 * n + 96 * m + 62 * j.val + 31 * bit v + (30 - i.val) < 2 * n + 158 * m then 0
      else 1) = 0
    simp only [show ¬ 2 * n + 96 * m + 62 * j.val + 31 * bit v + (30 - i.val) < 2 * n by omega,
      show ¬ 2 * n + 96 * m + 62 * j.val + 31 * bit v + (30 - i.val) < 2 * n + 64 * m by omega,
      show ¬ 2 * n + 96 * m + 62 * j.val + 31 * bit v + (30 - i.val) < 2 * n + 96 * m by omega,
      show 2 * n + 96 * m + 62 * j.val + 31 * bit v + (30 - i.val) < 2 * n + 158 * m by omega,
      ite_true, ite_false]
  · have := j.isLt
    show (if 2 * n + 158 * m + j.val < 2 * n then 1
      else if 2 * n + 158 * m + j.val < 2 * n + 64 * m then 0
      else if 2 * n + 158 * m + j.val < 2 * n + 96 * m then 1
      else if 2 * n + 158 * m + j.val < 2 * n + 158 * m then 0 else 1) = 1
    simp only [show ¬ 2 * n + 158 * m + j.val < 2 * n by omega,
      show ¬ 2 * n + 158 * m + j.val < 2 * n + 64 * m by omega,
      show ¬ 2 * n + 158 * m + j.val < 2 * n + 96 * m by omega,
      show ¬ 2 * n + 158 * m + j.val < 2 * n + 158 * m by omega, ite_false]

/-- **The gadget.** -/
def net : Net (size n m) (Port n m) (Line n) where
  owner p := (p.kind P).idx
  src := Port.src S
  acyclic := by
    intro p u e
    cases p <;> simp only [Port.src, Source.cell.injEq, reduceCtorEq] at e <;> subst e <;>
      simp only [Port.kind, Kind.idx, Fin.mk_lt_mk, up, child, leafPar]
    case uaP j y k => have := (S j (pos2 k)).isLt; have := bit_le (!dec y (pos2 k)); omega
    case ubP j y k => have := (S j (pos0 k)).isLt; have := bit_le (!dec y (pos0 k)); omega
    case ubU j y => have := j.isLt; omega
    case dQ j y => have := j.isLt; omega
    case tC j v i b => have := i.isLt; have := bit_le b; omega
    case zM j y => have := j.isLt; have := y.isLt; omega
    case oZ j v => have := j.isLt; have := bit_le v; simp only [Fin.val_zero]; omega
  threshold := thr n m
  cap := 1


/-! ## Lessons -/

/-- `pair i v = {lit i v, c_i, e}`. -/
def pairL (i : Fin n) (v : Bool) : Lesson (Line n) := {lit i v, .c i, .e}

/-- `E`: every line except the `c` lines (literals, `d`, `e`, `w`). -/
def lessonE : Lesson (Line n) := univ.image Line.a ∪ univ.image Line.b ∪ {.d, .e, .w}

/-- `R = {d}`: readout and erasure of the detectors. -/
def lessonR : Lesson (Line n) := {.d}

/-- `F = {w, e}`: erasure of the winning race ports. -/
def lessonF : Lesson (Line n) := {.w, .e}

@[simp] theorem lit_mem_pair {i i0 : Fin n} {v v0 : Bool} :
    lit i v ∈ pairL i0 v0 ↔ i = i0 ∧ v = v0 := by
  cases v <;> cases v0 <;> simp [pairL, lit]
@[simp] theorem c_mem_pair {i i0 : Fin n} {v0 : Bool} : Line.c i ∈ pairL i0 v0 ↔ i = i0 := by
  cases v0 <;> simp [pairL, lit]
@[simp] theorem d_mem_pair {i0 : Fin n} {v0 : Bool} : Line.d ∉ pairL i0 v0 := by
  cases v0 <;> simp [pairL, lit]
@[simp] theorem e_mem_pair {i0 : Fin n} {v0 : Bool} : Line.e ∈ pairL i0 v0 := by
  cases v0 <;> simp [pairL, lit]
@[simp] theorem w_mem_pair {i0 : Fin n} {v0 : Bool} : Line.w ∉ pairL i0 v0 := by
  cases v0 <;> simp [pairL, lit]
@[simp] theorem lit_mem_E (i : Fin n) (v : Bool) : lit i v ∈ lessonE := by
  cases v <;> simp [lessonE, lit]
@[simp] theorem c_mem_E (i : Fin n) : Line.c i ∉ lessonE := by simp [lessonE]
@[simp] theorem d_mem_E : (Line.d : Line n) ∈ lessonE := by simp [lessonE]
@[simp] theorem e_mem_E : (Line.e : Line n) ∈ lessonE := by simp [lessonE]
@[simp] theorem w_mem_E : (Line.w : Line n) ∈ lessonE := by simp [lessonE]
@[simp] theorem lit_mem_R (i : Fin n) (v : Bool) : lit i v ∉ lessonR := by
  cases v <;> simp [lessonR, lit]
@[simp] theorem c_mem_R (i : Fin n) : Line.c i ∉ lessonR := by simp [lessonR]
@[simp] theorem d_mem_R : (Line.d : Line n) ∈ lessonR := by simp [lessonR]
@[simp] theorem e_mem_R : (Line.e : Line n) ∉ lessonR := by simp [lessonR]
@[simp] theorem w_mem_R : (Line.w : Line n) ∉ lessonR := by simp [lessonR]
@[simp] theorem lit_mem_F (i : Fin n) (v : Bool) : lit i v ∉ lessonF := by
  cases v <;> simp [lessonF, lit]
@[simp] theorem c_mem_F (i : Fin n) : Line.c i ∉ lessonF := by simp [lessonF]
@[simp] theorem d_mem_F : (Line.d : Line n) ∉ lessonF := by simp [lessonF]
@[simp] theorem e_mem_F : (Line.e : Line n) ∈ lessonF := by simp [lessonF]
@[simp] theorem w_mem_F : (Line.w : Line n) ∈ lessonF := by simp [lessonF]

/-! ## Unfolding the model on the gadget -/

variable {P S}

theorem step_eq (g : State (Port n m)) (L : Lesson (Line n)) (p : Port n m) :
    (net P S).step g L p =
      if srcActive ((net P S).fires g L) L (p.src S) = true ∧
          (net P S).fires g L (p.kind P).idx = false ∧ g p < 1 then g p + 1 else g p := by
  unfold Net.step
  have own : (net P S).owner p = (p.kind P).idx := rfl
  simp only [Net.mem_pulsed, own, true_and]
  rfl

theorem fires_r (g : State (Port n m)) (L : Lesson (Line n)) (i : Fin n) (v : Bool) :
    (net P S).fires g L (Kind.r i v).idx = true ↔
      (lit i v ∈ L ∧ 0 < g (.rL i v)) ∨ (Line.c i ∈ L ∧ 0 < g (.rC i v)) ∨
        (Line.w ∈ L ∧ 0 < g (.rW i v)) := by
  rw [fires_thr1 (thr_idx (Kind.r i v))]
  constructor
  · rintro ⟨p, hk, act, pos⟩
    have hk := Kind.idx_inj hk
    cases p <;> simp only [Port.kind, Kind.r.injEq, reduceCtorEq] at hk <;>
      obtain ⟨rfl, rfl⟩ := hk <;> simp_all [net, Port.src, srcActive]
  · rintro (⟨hl, pos⟩ | ⟨hl, pos⟩ | ⟨hl, pos⟩)
    · exact ⟨.rL i v, rfl, by simp [net, Port.src, srcActive, hl], pos⟩
    · exact ⟨.rC i v, rfl, by simp [net, Port.src, srcActive, hl], pos⟩
    · exact ⟨.rW i v, rfl, by simp [net, Port.src, srcActive, hl], pos⟩

theorem fires_ua (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    (net P S).fires g L (Kind.ua j y).idx = true ↔
      ∃ k : Fin 3, (net P S).fires g L (Kind.r (S j (pos2 k)) (!dec y (pos2 k))).idx = true := by
  rw [fires_thr0 (thr_idx (Kind.ua j y))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := Kind.idx_inj hk
    cases p <;> simp only [Port.kind, Kind.ua.injEq, reduceCtorEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rename_i k
    exact ⟨k, by simpa [net, Port.src, srcActive] using act⟩
  · rintro ⟨k, hk⟩
    exact ⟨.uaP j y k, rfl, by simpa [net, Port.src, srcActive] using hk⟩

theorem fires_ub (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    (net P S).fires g L (Kind.ub j y).idx = true ↔
      (∃ k : Fin 2, (net P S).fires g L (Kind.r (S j (pos0 k)) (!dec y (pos0 k))).idx = true) ∨
        (net P S).fires g L (Kind.ua j y).idx = true := by
  rw [fires_thr0 (thr_idx (Kind.ub j y))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := Kind.idx_inj hk
    cases p <;> simp only [Port.kind, Kind.ub.injEq, reduceCtorEq] at hk <;>
      obtain ⟨rfl, rfl⟩ := hk
    · rename_i k
      exact Or.inl ⟨k, by simpa [net, Port.src, srcActive] using act⟩
    · exact Or.inr (by simpa [net, Port.src, srcActive] using act)
  · rintro (⟨k, hk⟩ | hk)
    · exact ⟨.ubP j y k, rfl, by simpa [net, Port.src, srcActive] using hk⟩
    · exact ⟨.ubU j y, rfl, by simpa [net, Port.src, srcActive] using hk⟩

/-- `U(j,y)` is the OR of the five race literals "`x_{S j k} ≠ y_k`". -/
theorem fires_U (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    (net P S).fires g L (Kind.ub j y).idx = true ↔
      ∃ k : Fin 5, (net P S).fires g L (Kind.r (S j k) (!dec y k)).idx = true := by
  rw [fires_ub, fires_ua]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨_, hk⟩
    · exact ⟨_, hk⟩
  · rintro ⟨k, hk⟩
    by_cases h : k.val < 2
    · left
      refine ⟨⟨k.val, h⟩, ?_⟩
      have e : pos0 ⟨k.val, h⟩ = k := Fin.ext rfl
      rw [e]; exact hk
    · right
      refine ⟨⟨k.val - 2, by omega⟩, ?_⟩
      have e : pos2 ⟨k.val - 2, by omega⟩ = k := Fin.ext (by simp [pos2]; omega)
      rw [e]; exact hk

theorem fires_d (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 32) :
    (net P S).fires g L (Kind.d j y).idx = true ↔
      (Line.d ∈ L ∧ 0 < g (.dP j y)) ∨
        ((net P S).fires g L (Kind.ub j y).idx = true ∧ 0 < g (.dQ j y)) := by
  rw [fires_thr1 (thr_idx (Kind.d j y))]
  constructor
  · rintro ⟨p, hk, act, pos⟩
    have hk := Kind.idx_inj hk
    cases p <;> simp only [Port.kind, Kind.d.injEq, reduceCtorEq] at hk <;>
      obtain ⟨rfl, rfl⟩ := hk <;> simp_all [net, Port.src, srcActive]
  · rintro (⟨hl, pos⟩ | ⟨hl, pos⟩)
    · exact ⟨.dP j y, rfl, by simp [net, Port.src, srcActive, hl], pos⟩
    · exact ⟨.dQ j y, rfl, by simpa [net, Port.src, srcActive] using hl, pos⟩

theorem fires_t (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (v : Bool)
    (i : Fin 31) :
    (net P S).fires g L (Kind.t j v i).idx = true ↔
      (∃ (i' : Fin 15) (b : Bool), up i' = i ∧
        (net P S).fires g L (Kind.t j v (child i' b)).idx = true) ∨
      (∃ y, P j (dec y) = v ∧ leafPar y = i ∧ (net P S).fires g L (Kind.d j y).idx = true) := by
  rw [fires_thr0 (thr_idx (Kind.t j v i))]
  constructor
  · rintro ⟨p, hk, act⟩
    have hk := Kind.idx_inj hk
    cases p <;> simp only [Port.kind, Kind.t.injEq, reduceCtorEq] at hk
    · obtain ⟨rfl, rfl, rfl⟩ := hk
      rename_i i' b
      exact Or.inl ⟨i', b, rfl, by simpa [net, Port.src, srcActive] using act⟩
    · obtain ⟨rfl, rfl, rfl⟩ := hk
      rename_i y
      exact Or.inr ⟨y, rfl, rfl, by simpa [net, Port.src, srcActive] using act⟩
  · rintro (⟨i', b, rfl, hk⟩ | ⟨y, rfl, rfl, hk⟩)
    · exact ⟨.tC j v i' b, rfl, by simpa [net, Port.src, srcActive] using hk⟩
    · exact ⟨.zM j y, rfl, by simpa [net, Port.src, srcActive] using hk⟩

theorem fires_o (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) :
    (net P S).fires g L (Kind.o j).idx = true ↔
      (∃ v, (net P S).fires g L (Kind.t j v 0).idx = true ∧ 0 < g (.oZ j v)) ∨
        (Line.e ∈ L ∧ 0 < g (.oE j)) := by
  rw [fires_thr1 (thr_idx (Kind.o j))]
  constructor
  · rintro ⟨p, hk, act, pos⟩
    have hk := Kind.idx_inj hk
    cases p <;> simp only [Port.kind, Kind.o.injEq, reduceCtorEq] at hk <;> subst hk
    · rename_i v
      exact Or.inl ⟨v, by simpa [net, Port.src, srcActive] using act, pos⟩
    · exact Or.inr ⟨by simpa [net, Port.src, srcActive] using act, pos⟩
  · rintro (⟨v, hl, pos⟩ | ⟨hl, pos⟩)
    · exact ⟨.oZ j v, rfl, by simpa [net, Port.src, srcActive] using hl, pos⟩
    · exact ⟨.oE j, rfl, by simp [net, Port.src, srcActive, hl], pos⟩

/-! ## The OR tree -/

/-- Leaf `y` lies under node `i` (heap numbering, root `0`). -/
def Under (i : Fin 31) (y : Fin 32) : Prop :=
  (32 + y.val) / 2 = i.val + 1 ∨ (32 + y.val) / 4 = i.val + 1 ∨ (32 + y.val) / 8 = i.val + 1 ∨
    (32 + y.val) / 16 = i.val + 1 ∨ (32 + y.val) / 32 = i.val + 1

theorem under_leaf {i : Fin 31} {y : Fin 32} (h : leafPar y = i) : Under i y := by
  have := congrArg Fin.val h; simp only [leafPar] at this
  unfold Under; omega

theorem under_child {i' : Fin 15} {b : Bool} {y : Fin 32} (h : Under (child i' b) y) :
    Under (up i') y := by
  have := i'.isLt; have := y.isLt
  cases b <;> simp only [Under, child, up, bit, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

theorem under_cases {i : Fin 31} {y : Fin 32} (h : Under i y) :
    leafPar y = i ∨ ∃ (i' : Fin 15) (b : Bool), up i' = i ∧ Under (child i' b) y := by
  have := i.isLt; have := y.isLt
  by_cases hl : (30 + y.val) / 2 = i.val
  · exact Or.inl (Fin.ext hl)
  · right
    have hi : i.val < 15 := by unfold Under at h; omega
    by_cases hb : Under (child ⟨i.val, hi⟩ false) y
    · exact ⟨⟨i.val, hi⟩, false, rfl, hb⟩
    · refine ⟨⟨i.val, hi⟩, true, rfl, ?_⟩
      simp only [Under, child, bit, Bool.false_eq_true, ↓reduceIte] at hb h ⊢
      omega

theorem under_root (y : Fin 32) : Under 0 y := by
  have := y.isLt; simp only [Under, Fin.val_zero]; omega

/-- **The tree is an OR.** Node `i` of tree `(j, v)` fires iff some detector `D(j,y)` with `y`
under `i` and `P_j(y) = v` fires. -/
theorem fires_tree (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (v : Bool) :
    ∀ i : Fin 31, (net P S).fires g L (Kind.t j v i).idx = true ↔
      ∃ y, Under i y ∧ P j (dec y) = v ∧ (net P S).fires g L (Kind.d j y).idx = true := by
  intro i
  obtain ⟨k, hk⟩ : ∃ k, 30 - i.val = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
  rw [fires_t]
  constructor
  · rintro (⟨i', b, rfl, hc⟩ | ⟨y, hy, hl, hd⟩)
    · have lt : 30 - (child i' b).val < k := by
        have := bit_le b; have := i'.isLt; simp only [child, up] at hk ⊢; omega
      obtain ⟨y, hu, hy, hd⟩ := (ih _ lt (child i' b) rfl).1 hc
      exact ⟨y, under_child hu, hy, hd⟩
    · exact ⟨y, under_leaf hl, hy, hd⟩
  · rintro ⟨y, hu, hy, hd⟩
    rcases under_cases hu with hl | ⟨i', b, rfl, hc⟩
    · exact Or.inr ⟨y, hy, hl, hd⟩
    · have lt : 30 - (child i' b).val < k := by
        have := bit_le b; have := i'.isLt; simp only [child, up] at hk ⊢; omega
      exact Or.inl ⟨i', b, rfl, (ih _ lt (child i' b) rfl).2 ⟨y, hc, hy, hd⟩⟩

/-- The root of tree `(j, v)` fires iff some detector with `P_j(y) = v` fires. -/
theorem fires_root (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (v : Bool) :
    (net P S).fires g L (Kind.t j v 0).idx = true ↔
      ∃ y, P j (dec y) = v ∧ (net P S).fires g L (Kind.d j y).idx = true := by
  rw [fires_tree]
  exact ⟨fun ⟨y, _, h⟩ => ⟨y, h⟩, fun ⟨y, h⟩ => ⟨y, under_root y, h⟩⟩


/-! ## The states of an admissible run -/

variable (S) in
/-- Before `E`: pair `i` has had `cnt i` presentations, the first one with letter `x i`. -/
def pre (cnt : Fin n → ℕ) (x : Fin n → Bool) : State (Port n m)
  | .rL i v => if 1 ≤ cnt i ∧ x i = v then 1 else 0
  | .rC i _ => if 1 ≤ cnt i then 1 else 0
  | .dQ j _ => if ∃ k, 2 ≤ cnt (S j k) then 1 else 0
  | .oE _ => if ∃ i, 1 ≤ cnt i then 1 else 0
  | _ => 0

/-- After `E`, before `R`: `z j` is the detected minterm of output `j`; `ω` records which `rW`
ports are filled. -/
def mid (ω : Fin n → Bool → Bool) (z : Fin m → Fin 5 → Bool) : State (Port n m)
  | .rL _ _ => 1
  | .rC _ _ => 1
  | .rW i v => if ω i v then 1 else 0
  | .dP j y => if dec y = z j then 1 else 0
  | .dQ _ _ => 1
  | .oE _ => 1
  | _ => 0

/-- After `R`, with output word `y`; `ω` records which `rW` ports are filled. -/
def out (ω : Fin n → Bool → Bool) (y : Fin m → Bool) : State (Port n m)
  | .rL _ _ => 1
  | .rC _ _ => 1
  | .rW i v => if ω i v then 1 else 0
  | .dP _ _ => 1
  | .dQ _ _ => 1
  | .oZ j v => if y j = v then 1 else 0
  | .oE _ => 1
  | _ => 0

/-- **The public state** of output word `y`: every learning port at `1` except the losing readout
port of each output. -/
def post (y : Fin m → Bool) : State (Port n m) := out (fun _ _ => true) y

theorem pre_zero (x : Fin n → Bool) : pre S (fun _ => 0) x = fun _ => 0 := by
  funext p; cases p <;> simp [pre]

theorem pre_congr {cnt : Fin n → ℕ} {x x' : Fin n → Bool} (h : ∀ i, 1 ≤ cnt i → x i = x' i) :
    pre S cnt x = pre S cnt x' := by
  funext p
  cases p with
  | rL i v =>
    simp only [pre]
    by_cases hc : 1 ≤ cnt i
    · rw [h i hc]
    · simp [hc]
  | _ => rfl

theorem post_inj {y y' : Fin m → Bool} (h : (post y : State (Port n m)) = post y') : y = y' := by
  funext j
  have := congrFun h (.oZ j true)
  cases hy : y j <;> cases hy' : y' j <;> simp_all [post, out]

/-- `cnt` after one more presentation of pair `i0`. -/
def bump (cnt : Fin n → ℕ) (i0 : Fin n) : Fin n → ℕ := fun i => if i = i0 then cnt i + 1 else cnt i

/-! ### Phase (a)/(b): pair lessons before `E` -/

section Pair

variable (cnt : Fin n → ℕ) (x : Fin n → Bool) (i0 : Fin n) (v0 : Bool)

theorem fires_r_pre (i : Fin n) (v : Bool) :
    (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.r i v).idx = decide (i = i0 ∧ 1 ≤ cnt i) := by
  rw [Bool.eq_iff_iff, fires_r, decide_eq_true_iff, lit_mem_pair, c_mem_pair]
  simp only [pre, w_mem_pair, false_and, or_false]
  constructor
  · rintro (⟨⟨rfl, -⟩, h⟩ | ⟨rfl, h⟩) <;> split_ifs at h with hc <;> simp_all
  · rintro ⟨rfl, hc⟩; right; simp [hc]

theorem fires_U_pre (j : Fin m) (y : Fin 32) :
    (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.ub j y).idx =
      decide ((∃ k, S j k = i0) ∧ 1 ≤ cnt i0) := by
  rw [Bool.eq_iff_iff, fires_U, decide_eq_true_iff]
  simp only [fires_r_pre, decide_eq_true_eq]
  constructor
  · rintro ⟨k, rfl, h⟩; exact ⟨⟨k, rfl⟩, h⟩
  · rintro ⟨⟨k, hk⟩, h⟩; exact ⟨k, hk, hk ▸ h⟩

theorem fires_d_pre (j : Fin m) (y : Fin 32) :
    (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.d j y).idx =
      decide (((∃ k, S j k = i0) ∧ 1 ≤ cnt i0) ∧ ∃ k, 2 ≤ cnt (S j k)) := by
  rw [Bool.eq_iff_iff, fires_d, decide_eq_true_iff, fires_U_pre]
  simp only [d_mem_pair, false_and, false_or, decide_eq_true_eq, pre]
  split_ifs with h <;> simp [h]

theorem fires_o_pre (j : Fin m) :
    (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.o j).idx = decide (∃ i, 1 ≤ cnt i) := by
  rw [Bool.eq_iff_iff, fires_o, decide_eq_true_iff]
  simp only [pre, lt_self_iff_false, and_false, exists_false, e_mem_pair, true_and, false_or]
  split_ifs with h <;> simp [h]

theorem bump_two (j : Fin m) :
    (∃ k, 2 ≤ bump cnt i0 (S j k)) ↔ (∃ k, 2 ≤ cnt (S j k)) ∨ ((∃ k, S j k = i0) ∧ 1 ≤ cnt i0) := by
  simp only [bump]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with h
    · by_cases h2 : 2 ≤ cnt (S j k)
      · exact Or.inl ⟨k, h2⟩
      · exact Or.inr ⟨⟨k, h⟩, by rw [← h]; omega⟩
    · exact Or.inl ⟨k, hk⟩
  · rintro (⟨k, hk⟩ | ⟨⟨k, hk⟩, h⟩)
    · exact ⟨k, by split_ifs <;> omega⟩
    · exact ⟨k, by simp only [hk, ite_true]; omega⟩

/-- **Phases (a), (b).** One pair lesson before `E`: the race as in `OrderGoldreichL`; the
inhibitor `dQ(j,y)` is filled the first time `U(j,y)` fires (second presentation of a bit of
`S j`); the guard `oE` is filled by the very first lesson. Nothing else moves. -/
theorem step_pre :
    (net P S).step (pre S cnt x) (pairL i0 v0) =
      pre S (bump cnt i0) (fun i => if i = i0 ∧ cnt i0 = 0 then v0 else x i) := by
  funext p
  cases p with
  | rL i v =>
    rw [step_eq]
    simp only [Port.src, Port.kind, srcActive, fires_r_pre, lit_mem_pair, pre, bump,
      decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases hi : i = i0
    · subst hi
      by_cases hc : cnt i = 0
      · by_cases hv : v = v0
        · subst hv; simp [hc]
        · simp [hc, hv, Ne.symm hv]
      · have hc' : 1 ≤ cnt i := by omega
        simp [hc, hc']
    · simp [hi]
  | rC i v =>
    rw [step_eq]
    simp only [Port.src, Port.kind, srcActive, fires_r_pre, c_mem_pair, pre, bump,
      decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases hi : i = i0
    · subst hi
      by_cases hc : cnt i = 0
      · simp [hc]
      · have hc' : 1 ≤ cnt i := by omega
        simp [hc']
    · simp [hi]
  | rW i v => rw [Net.step_inactive (by simp [net, Port.src, srcActive])]; rfl
  | uaP j y k => rw [Net.step_thr0 (thr_idx (Kind.ua j y))]; rfl
  | ubP j y k => rw [Net.step_thr0 (thr_idx (Kind.ub j y))]; rfl
  | ubU j y => rw [Net.step_thr0 (thr_idx (Kind.ub j y))]; rfl
  | tC j v i b => rw [Net.step_thr0 (thr_idx (Kind.t j v (up i)))]; rfl
  | zM j y => rw [Net.step_thr0 (thr_idx (Kind.t j (P j (dec y)) (leafPar y)))]; rfl
  | dP j y => rw [Net.step_inactive (by simp [net, Port.src, srcActive])]; rfl
  | dQ j y =>
    rw [step_eq]
    simp only [Port.src, Port.kind, srcActive, fires_U_pre, fires_d_pre, pre,
      decide_eq_true_eq, decide_eq_false_iff_not]
    simp only [bump_two]
    by_cases hq : ∃ k, 2 ≤ cnt (S j k)
    · simp [hq]
    · by_cases hu : (∃ k, S j k = i0) ∧ 1 ≤ cnt i0
      · simp [hq, hu]
      · simp [hq, hu]
  | oZ j v =>
    by_cases hs : ∃ i, 1 ≤ cnt i
    · rw [Net.step_fires (show (net P S).fires _ _ (Kind.o j).idx = true by
        rw [fires_o_pre]; simpa using hs)]
      rfl
    · rw [Net.step_inactive]
      · rfl
      · show (net P S).fires _ _ (Kind.t j v 0).idx = false
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨y, -, hd⟩ := (fires_root _ _ j v).1 h
        rw [fires_d_pre] at hd
        simp only [decide_eq_true_eq] at hd
        exact hs ⟨i0, hd.1.2⟩
  | oE j =>
    by_cases hs : ∃ i, 1 ≤ cnt i
    · rw [Net.step_full (by simp only [net, pre, hs, ite_true]; exact le_refl 1)]
      have hs' : ∃ i, 1 ≤ bump cnt i0 i := by
        obtain ⟨i, hi⟩ := hs; exact ⟨i, by simp only [bump]; split_ifs <;> omega⟩
      simp [pre, hs, hs']
    · rw [Net.step_write (by simp [net, Port.src, srcActive])
        (show (net P S).fires _ _ (Kind.o j).idx = false by rw [fires_o_pre]; simpa using hs)
        (by simp [net, pre, hs])]
      have hs' : ∃ i, 1 ≤ bump cnt i0 i := ⟨i0, by simp [bump]⟩
      simp [pre, hs, hs']

end Pair


/-! ### Phase (c): `E` detects the minterms -/

section PhaseE

variable (cnt : Fin n → ℕ) (x : Fin n → Bool) (h2 : ∀ i, 2 ≤ cnt i)
include h2

theorem fires_r_E (i : Fin n) (v : Bool) :
    (net P S).fires (pre S cnt x) lessonE (Kind.r i v).idx = decide (x i = v) := by
  rw [Bool.eq_iff_iff, fires_r, decide_eq_true_iff]
  have := h2 i
  simp only [lit_mem_E, c_mem_E, w_mem_E, true_and, false_and, false_or, pre]
  have h1 : 1 ≤ cnt i := by omega
  by_cases hv : x i = v <;> simp [hv, h1]

theorem fires_U_E (j : Fin m) (y : Fin 32) :
    (net P S).fires (pre S cnt x) lessonE (Kind.ub j y).idx =
      decide (dec y ≠ fun k => x (S j k)) := by
  rw [Bool.eq_iff_iff, fires_U, decide_eq_true_iff]
  simp only [fires_r_E cnt x h2, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩ e
    have := congrFun e k
    rw [this] at hk
    cases h : x (S j k) <;> simp [h] at hk
  · intro ne
    by_contra H
    push Not at H
    apply ne
    funext k
    have := H k
    cases h : x (S j k) <;> cases h' : dec y k <;> simp_all

theorem fires_d_E (j : Fin m) (y : Fin 32) :
    (net P S).fires (pre S cnt x) lessonE (Kind.d j y).idx =
      decide (dec y ≠ fun k => x (S j k)) := by
  rw [Bool.eq_iff_iff, fires_d, decide_eq_true_iff, fires_U_E cnt x h2]
  have hq : ∃ k, 2 ≤ cnt (S j k) := ⟨0, h2 _⟩
  simp [pre, hq]

theorem fires_o_E (j : Fin m) :
    (net P S).fires (pre S cnt x) lessonE (Kind.o j).idx = true := by
  rw [fires_o]
  have hs : ∃ i, 1 ≤ cnt i := ⟨S j 0, by have := h2 (S j 0); omega⟩
  right; simp [pre, hs]

/-- **Phase (c).** Once every pair has had two presentations, `E` writes exactly the detector port
`dP(j, x∘S_j)` of each output (its inhibitor `U` is the only silent one), fills the losing literal
and `rW` ports of every race, and writes nothing else (the guard keeps every readout quiet). -/
theorem step_E :
    (net P S).step (pre S cnt x) lessonE =
      mid (fun i v => decide (x i ≠ v)) (fun j k => x (S j k)) := by
  funext p
  cases p with
  | rL i v =>
    rw [step_eq]
    have := h2 i
    simp only [Port.src, Port.kind, srcActive, fires_r_E cnt x h2, lit_mem_E, pre, mid,
      decide_true, true_and, decide_eq_false_iff_not]
    by_cases hv : x i = v
    · simp [hv]; omega
    · simp [hv]
  | rC i v =>
    rw [Net.step_inactive (by simp [net, Port.src, srcActive])]
    have := h2 i
    simp [pre, mid, show 1 ≤ cnt i by omega]
  | rW i v =>
    rw [step_eq]
    simp only [Port.src, Port.kind, srcActive, fires_r_E cnt x h2, w_mem_E, pre, mid,
      decide_true, true_and, decide_eq_false_iff_not]
    by_cases hv : x i = v <;> simp [hv]
  | uaP j y k => rw [Net.step_thr0 (thr_idx (Kind.ua j y))]; rfl
  | ubP j y k => rw [Net.step_thr0 (thr_idx (Kind.ub j y))]; rfl
  | ubU j y => rw [Net.step_thr0 (thr_idx (Kind.ub j y))]; rfl
  | tC j v i b => rw [Net.step_thr0 (thr_idx (Kind.t j v (up i)))]; rfl
  | zM j y => rw [Net.step_thr0 (thr_idx (Kind.t j (P j (dec y)) (leafPar y)))]; rfl
  | dP j y =>
    rw [step_eq]
    simp only [Port.src, Port.kind, srcActive, fires_d_E cnt x h2, d_mem_E, pre, mid,
      decide_true, true_and, decide_eq_false_iff_not]
    by_cases hv : dec y = fun k => x (S j k) <;> simp [hv]
  | dQ j y =>
    have hq : ∃ k, 2 ≤ cnt (S j k) := ⟨0, h2 _⟩
    rw [Net.step_full (by simp [net, pre, hq])]
    simp [pre, mid, hq]
  | oZ j v =>
    rw [Net.step_fires (show (net P S).fires _ _ (Kind.o j).idx = true from fires_o_E cnt x h2 j)]
    rfl
  | oE j =>
    have hs : ∃ i, 1 ≤ cnt i := ⟨S j 0, by have := h2 (S j 0); omega⟩
    rw [Net.step_full (by simp [net, pre, hs])]
    simp [pre, mid, hs]

end PhaseE

/-! ### Phases (d)–(f): after `E` -/

/-- Lessons on named lessons. -/
inductive Lsn (n : ℕ) where
  | pair (i : Fin n) (v : Bool)
  | E
  | R
  | F
  deriving DecidableEq, Fintype

def Lsn.lesson : Lsn n → Lesson (Line n)
  | .pair i v => pairL i v
  | .E => lessonE
  | .R => lessonR
  | .F => lessonF

theorem fires_r_R (g : State (Port n m)) (i : Fin n) (v : Bool) :
    (net P S).fires g lessonR (Kind.r i v).idx = false := by
  rw [Bool.eq_false_iff]; intro h
  rw [fires_r] at h
  simp at h

theorem fires_U_R (g : State (Port n m)) (j : Fin m) (y : Fin 32) :
    (net P S).fires g lessonR (Kind.ub j y).idx = false := by
  rw [Bool.eq_false_iff]; intro h
  obtain ⟨k, hk⟩ := (fires_U _ _ j y).1 h
  rw [fires_r_R] at hk; exact Bool.false_ne_true hk

/-- The race cells are full in `mid` and `out`; firing of a race cell under `E`. -/
theorem fires_r_E_full {g : State (Port n m)} (hg : ∀ i v, g (.rL i v) = 1) (i : Fin n) (v : Bool) :
    (net P S).fires g lessonE (Kind.r i v).idx = true := by
  rw [fires_r]; left; simp [hg]

theorem fires_d_E_full {g : State (Port n m)} (hg : ∀ i v, g (.rL i v) = 1)
    (hq : ∀ j y, g (.dQ j y) = 1) (j : Fin m) (y : Fin 32) :
    (net P S).fires g lessonE (Kind.d j y).idx = true := by
  rw [fires_d]; right
  exact ⟨(fires_U _ _ j y).2 ⟨0, fires_r_E_full hg _ _⟩, by simp [hq]⟩

theorem fires_o_guard {g : State (Port n m)} {L : Lesson (Line n)} (hL : Line.e ∈ L)
    (hg : ∀ j, g (.oE j) = 1) (j : Fin m) : (net P S).fires g L (Kind.o j).idx = true := by
  rw [fires_o]; right; simp [hg, hL]

/-- The `rW` port under `F`: it is filled. -/
theorem step_rW_F {g : State (Port n m)} (hg : g (.rW i v) ≤ 1) :
    (net P S).step g lessonF (.rW i v) = 1 := by
  rcases Nat.lt_or_ge (g (.rW i v)) 1 with h | h
  · rw [Net.step_write (by simp [net, Port.src, srcActive])]
    · omega
    · show (net P S).fires _ _ (Kind.r i v).idx = false
      rw [Bool.eq_false_iff]; intro hf
      rw [fires_r] at hf
      simp only [lit_mem_F, c_mem_F, w_mem_F, false_and, true_and, false_or] at hf
      omega
    · exact h
  · rw [Net.step_full h]; omega

/-- `mid` is fixed by pair lessons and by `E`; `R` sends it to `out`; `F` fills `rW`. -/
theorem step_mid (ω : Fin n → Bool → Bool) (z : Fin m → Fin 5 → Bool) (l : Lsn n) :
    (net P S).step (mid ω z) l.lesson =
      match l with
      | .R => out ω (fun j => P j (z j))
      | .F => mid (fun _ _ => true) z
      | _ => mid ω z := by
  have hL : ∀ i v, (mid ω z : State (Port n m)) (.rL i v) = 1 := fun _ _ => rfl
  have hQ : ∀ j y, (mid ω z : State (Port n m)) (.dQ j y) = 1 := fun _ _ => rfl
  have hE : ∀ j, (mid ω z : State (Port n m)) (.oE j) = 1 := fun _ => rfl
  funext p
  cases p with
  | rL i v => rw [Net.step_full (by simp [net, mid])]; cases l <;> rfl
  | rC i v => rw [Net.step_full (by simp [net, mid])]; cases l <;> rfl
  | dQ j y => rw [Net.step_full (by simp [net, mid])]; cases l <;> rfl
  | oE j => rw [Net.step_full (by simp [net, mid])]; cases l <;> rfl
  | uaP j y k => rw [Net.step_thr0 (thr_idx (Kind.ua j y))]; cases l <;> rfl
  | ubP j y k => rw [Net.step_thr0 (thr_idx (Kind.ub j y))]; cases l <;> rfl
  | ubU j y => rw [Net.step_thr0 (thr_idx (Kind.ub j y))]; cases l <;> rfl
  | tC j v i b => rw [Net.step_thr0 (thr_idx (Kind.t j v (up i)))]; cases l <;> rfl
  | zM j y => rw [Net.step_thr0 (thr_idx (Kind.t j (P j (dec y)) (leafPar y)))]; cases l <;> rfl
  | rW i v =>
    cases l with
    | pair i0 v0 => rw [Net.step_inactive (by simp [net, Port.src, srcActive, Lsn.lesson])]
    | E =>
      rw [Net.step_fires (show (net P S).fires _ _ (Kind.r i v).idx = true from
        fires_r_E_full hL i v)]
    | R => rw [Net.step_inactive (by simp [net, Port.src, srcActive, Lsn.lesson])]; rfl
    | F =>
      show (net P S).step _ lessonF _ = _
      rw [step_rW_F (by simp only [mid]; split_ifs <;> omega)]; rfl
  | dP j y =>
    cases l with
    | pair i0 v0 => rw [Net.step_inactive (by simp [net, Port.src, srcActive, Lsn.lesson])]
    | E =>
      rw [Net.step_fires (show (net P S).fires _ _ (Kind.d j y).idx = true from
        fires_d_E_full hL hQ j y)]
    | R =>
      show (net P S).step _ lessonR _ = _
      by_cases hv : dec y = z j
      · rw [Net.step_full (by simp [net, mid, hv])]; simp [mid, out, hv]
      · rw [Net.step_write (by simp [net, Port.src, srcActive])]
        · simp [mid, out, hv]
        · show (net P S).fires _ _ (Kind.d j y).idx = false
          rw [Bool.eq_false_iff]; intro hf
          rw [fires_d, fires_U_R] at hf
          simp [mid, hv] at hf
        · simp [net, mid, hv]
    | F => rw [Net.step_inactive (by simp [net, Port.src, srcActive, Lsn.lesson])]; rfl
  | oZ j v =>
    cases l with
    | pair i0 v0 =>
      rw [Net.step_fires (show (net P S).fires _ _ (Kind.o j).idx = true from
        fires_o_guard (by simp [Lsn.lesson]) hE j)]
    | E =>
      rw [Net.step_fires (show (net P S).fires _ _ (Kind.o j).idx = true from
        fires_o_guard (by simp [Lsn.lesson]) hE j)]
    | F =>
      rw [Net.step_fires (show (net P S).fires _ _ (Kind.o j).idx = true from
        fires_o_guard (by simp [Lsn.lesson]) hE j)]
      rfl
    | R =>
      show (net P S).step _ lessonR _ = _
      have hd : ∀ y, (net P S).fires (mid ω z) lessonR (Kind.d j y).idx = decide (dec y = z j) := by
        intro y
        rw [Bool.eq_iff_iff, fires_d, fires_U_R, decide_eq_true_iff]
        by_cases hv : dec y = z j <;> simp [mid, hv]
      have ht : (net P S).fires (mid ω z) lessonR (Kind.t j v 0).idx = decide (P j (z j) = v) := by
        rw [Bool.eq_iff_iff, fires_root, decide_eq_true_iff]
        simp only [hd, decide_eq_true_eq]
        constructor
        · rintro ⟨y, rfl, e⟩; rw [e]
        · rintro rfl
          obtain ⟨y, hy⟩ := dec_surj (z j)
          exact ⟨y, by rw [hy], hy⟩
      have ho : (net P S).fires (mid ω z) lessonR (Kind.o j).idx = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [fires_o] at h
        simp [mid] at h
      rw [step_eq]
      simp only [Port.src, Port.kind, srcActive, ht, ho, mid, out, decide_eq_true_eq]
      by_cases hv : P j (z j) = v <;> simp [hv]

/-- `out ω y` is fixed by pairs, `E` and `R` (when every `y j` is a value of `P j`); `F` fills
`rW`. -/
theorem step_out (ω : Fin n → Bool → Bool) {y : Fin m → Bool} (hy : ∀ j, ∃ w, P j w = y j)
    (l : Lsn n) :
    (net P S).step (out ω y) l.lesson =
      match l with
      | .F => out (fun _ _ => true) y
      | _ => out ω y := by
  have hL : ∀ i v, (out ω y : State (Port n m)) (.rL i v) = 1 := fun _ _ => rfl
  have hE : ∀ j, (out ω y : State (Port n m)) (.oE j) = 1 := fun _ => rfl
  funext p
  cases p with
  | rL i v => rw [Net.step_full (by simp [net, out])]; cases l <;> rfl
  | rC i v => rw [Net.step_full (by simp [net, out])]; cases l <;> rfl
  | dP j y => rw [Net.step_full (by simp [net, out])]; cases l <;> rfl
  | dQ j y => rw [Net.step_full (by simp [net, out])]; cases l <;> rfl
  | oE j => rw [Net.step_full (by simp [net, out])]; cases l <;> rfl
  | uaP j y k => rw [Net.step_thr0 (thr_idx (Kind.ua j y))]; cases l <;> rfl
  | ubP j y k => rw [Net.step_thr0 (thr_idx (Kind.ub j y))]; cases l <;> rfl
  | ubU j y => rw [Net.step_thr0 (thr_idx (Kind.ub j y))]; cases l <;> rfl
  | tC j v i b => rw [Net.step_thr0 (thr_idx (Kind.t j v (up i)))]; cases l <;> rfl
  | zM j y => rw [Net.step_thr0 (thr_idx (Kind.t j (P j (dec y)) (leafPar y)))]; cases l <;> rfl
  | rW i v =>
    cases l with
    | pair i0 v0 => rw [Net.step_inactive (by simp [net, Port.src, srcActive, Lsn.lesson])]
    | E =>
      rw [Net.step_fires (show (net P S).fires _ _ (Kind.r i v).idx = true from
        fires_r_E_full hL i v)]
    | R => rw [Net.step_inactive (by simp [net, Port.src, srcActive, Lsn.lesson])]
    | F =>
      show (net P S).step _ lessonF _ = _
      rw [step_rW_F (by simp only [out]; split_ifs <;> omega)]; rfl
  | oZ j v =>
    have key : (net P S).fires (out ω y) l.lesson (Kind.o j).idx = true := by
      cases l with
      | R =>
        rw [fires_o]; left
        refine ⟨y j, (fires_root _ _ j (y j)).2 ?_, by simp [out]⟩
        obtain ⟨w, hw⟩ := hy j
        obtain ⟨y', hy'⟩ := dec_surj w
        refine ⟨y', by rw [hy', hw], ?_⟩
        rw [fires_d]; left; simp [out, Lsn.lesson]
      | _ => exact fires_o_guard (by simp [Lsn.lesson]) hE j
    rw [Net.step_fires key]; cases l <;> rfl


/-! ## Histories -/

/-- Presentations of pair `i`. -/
def count (i : Fin n) : List (Lsn n) → ℕ
  | [] => 0
  | .pair i' _ :: t => (if i' = i then 1 else 0) + count i t
  | .E :: t => count i t
  | .R :: t => count i t
  | .F :: t => count i t

/-- The race-determined input: `x i = true` iff the first lesson of pair `i` is `A_i`. -/
def xOf (h : List (Lsn n)) (i : Fin n) : Bool :=
  match h with
  | [] => false
  | .pair i' v :: t => if i' = i then v else xOf t i
  | .E :: t => xOf t i
  | .R :: t => xOf t i
  | .F :: t => xOf t i

variable (P S) in
/-- The state reached by a history, from all gains `0`. -/
def final (h : List (Lsn n)) : State (Port n m) :=
  h.foldl (fun g l => (net P S).step g l.lesson) fun _ => 0

/-- **Interface.** `E` only after two presentations of every pair; `R` and `F` only after an
`E`. -/
def Admissible (h : List (Lsn n)) : Prop :=
  (∀ u w, h = u ++ Lsn.E :: w → ∀ i, 2 ≤ count i u) ∧
  (∀ u w, h = u ++ Lsn.R :: w → Lsn.E ∈ u) ∧
  (∀ u w, h = u ++ Lsn.F :: w → Lsn.E ∈ u)

theorem count_append (i : Fin n) (u v : List (Lsn n)) :
    count i (u ++ v) = count i u + count i v := by
  induction u with
  | nil => simp [count]
  | cons l t ih => cases l <;> simp [count, ih, Nat.add_assoc]

theorem xOf_append (i : Fin n) (u v : List (Lsn n)) :
    xOf (u ++ v) i = if 1 ≤ count i u then xOf u i else xOf v i := by
  induction u with
  | nil => simp [count]
  | cons l t ih =>
    cases l with
    | pair i' v' =>
      by_cases h : i' = i
      · simp [xOf, count, h]
      · simp [xOf, count, h, ih]
    | E => simp only [List.cons_append, xOf, count]; exact ih
    | R => simp only [List.cons_append, xOf, count]; exact ih
    | F => simp only [List.cons_append, xOf, count]; exact ih

theorem xOf_append_of {i : Fin n} {u : List (Lsn n)} (h : 1 ≤ count i u) (v : List (Lsn n)) :
    xOf (u ++ v) i = xOf u i := by
  rw [xOf_append]; simp [h]

theorem split_first (a : Lsn n) {h : List (Lsn n)} (ha : a ∈ h) :
    ∃ u w, h = u ++ a :: w ∧ a ∉ u := by
  induction h with
  | nil => simp at ha
  | cons l t ih =>
    by_cases hl : l = a
    · exact ⟨[], t, by simp [hl], by simp⟩
    · have : a ∈ t := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd h.symm hl
        · exact h
      obtain ⟨u, w, rfl, hu⟩ := ih this
      refine ⟨l :: u, w, rfl, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hl h.symm, hu⟩

/-- Before the first `E`, the run is in `pre`. -/
theorem final_pre (u : List (Lsn n)) (hE : Lsn.E ∉ u) (hR : Lsn.R ∉ u) (hF : Lsn.F ∉ u) :
    final P S u = pre S (fun i => count i u) (xOf u) := by
  induction u using List.reverseRecOn with
  | nil => exact (pre_zero _).symm
  | append_singleton t l ih =>
    have hE' : Lsn.E ∉ t := fun h => hE (List.mem_append_left _ h)
    have hR' : Lsn.R ∉ t := fun h => hR (List.mem_append_left _ h)
    have hF' : Lsn.F ∉ t := fun h => hF (List.mem_append_left _ h)
    have hl : ∀ a, a ∈ [l] → a ∈ t ++ [l] := fun a h => List.mem_append_right _ h
    cases l with
    | pair i0 v0 =>
      unfold final at ih ⊢
      rw [List.foldl_append, ih hE' hR' hF']
      simp only [List.foldl_cons, List.foldl_nil, Lsn.lesson]
      rw [step_pre]
      have hc : bump (fun i => count i t) i0 = fun i => count i (t ++ [Lsn.pair i0 v0]) := by
        funext i; simp only [bump, count_append, count]
        by_cases h : i = i0
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hc]
      apply pre_congr
      intro i hi
      rw [xOf_append]
      rw [count_append] at hi
      by_cases h1 : 1 ≤ count i t
      · simp only [h1, ite_true]
        by_cases h : i = i0
        · subst h; simp; omega
        · simp [h]
      · simp only [h1, ite_false]
        have : i0 = i := by
          by_contra h; simp [count, h] at hi; omega
        subst this
        simp [xOf]; omega
    | E => exact absurd (hl _ (List.mem_singleton_self _)) hE
    | R => exact absurd (hl _ (List.mem_singleton_self _)) hR
    | F => exact absurd (hl _ (List.mem_singleton_self _)) hF

/-- After `R`: any further lessons only fill `rW` (under `F`). -/
theorem run_out {y : Fin m → Bool} (hy : ∀ j, ∃ w, P j w = y j) :
    ∀ (w : List (Lsn n)) (ω : Fin n → Bool → Bool),
      w.foldl (fun g l => (net P S).step g l.lesson) (out ω y) =
        out (if Lsn.F ∈ w then fun _ _ => true else ω) y
  | [], ω => by simp
  | l :: t, ω => by
    rw [List.foldl_cons, step_out ω hy l]
    cases l <;> simp only [] <;> rw [run_out hy t] <;> simp

/-- After `E`: the run stays in `mid` until `R`, then in `out`. -/
theorem run_mid :
    ∀ (w : List (Lsn n)) (ω : Fin n → Bool → Bool) (z : Fin m → Fin 5 → Bool),
      w.foldl (fun g l => (net P S).step g l.lesson) (mid ω z) =
        if Lsn.R ∈ w then out (if Lsn.F ∈ w then fun _ _ => true else ω) (fun j => P j (z j))
        else mid (if Lsn.F ∈ w then fun _ _ => true else ω) z
  | [], ω, z => by simp
  | l :: t, ω, z => by
    rw [List.foldl_cons, step_mid ω z l]
    cases l with
    | R =>
      simp only []
      rw [run_out (fun j => ⟨z j, rfl⟩) t]
      simp
    | _ => simp only []; rw [run_mid t]; simp

/-- **Soundness.** Every admissible history containing `R` and `F` ends at `post (f x)`, where `x`
is the input fixed by the races. -/
theorem soundness (h : List (Lsn n)) (adm : Admissible h) (hR : Lsn.R ∈ h) (hF : Lsn.F ∈ h) :
    final P S h = post (GoldLocal.f P S (xOf h)) := by
  have hE : Lsn.E ∈ h := by
    obtain ⟨u1, w1, rfl, -⟩ := split_first Lsn.R hR
    exact List.mem_append_left _ (adm.2.1 u1 w1 rfl)
  obtain ⟨u, w, rfl, hu⟩ := split_first Lsn.E hE
  have h2 := adm.1 u w rfl
  have hRu : Lsn.R ∉ u := by
    intro hm
    obtain ⟨u', w', rfl, -⟩ := split_first Lsn.R hm
    exact hu (List.mem_append_left _ (adm.2.1 u' (w' ++ Lsn.E :: w) (by simp)))
  have hFu : Lsn.F ∉ u := by
    intro hm
    obtain ⟨u', w', rfl, -⟩ := split_first Lsn.F hm
    exact hu (List.mem_append_left _ (adm.2.2 u' (w' ++ Lsn.E :: w) (by simp)))
  have hRw : Lsn.R ∈ w := by
    rcases List.mem_append.1 hR with h | h
    · exact absurd h hRu
    · simpa using h
  have hFw : Lsn.F ∈ w := by
    rcases List.mem_append.1 hF with h | h
    · exact absurd h hFu
    · simpa using h
  have hx : xOf (u ++ Lsn.E :: w) = xOf u := by
    funext i; exact xOf_append_of (i := i) (by have := h2 i; omega) _
  rw [hx]
  have e1 := final_pre (P := P) (S := S) u hu hRu hFu
  unfold final at e1 ⊢
  rw [List.foldl_append, e1, List.foldl_cons]
  change List.foldl (fun g l => (net P S).step g l.lesson)
    ((net P S).step (pre S (fun i => count i u) (xOf u)) lessonE) w = _
  rw [step_E _ _ h2, run_mid]
  simp only [hRw, hFw, ite_true]
  rfl

/-- **Hiding.** Two such histories end at the same state iff their race inputs have the same
image under `f`. -/
theorem final_hiding {h h' : List (Lsn n)} (adm : Admissible h) (hR : Lsn.R ∈ h)
    (hF : Lsn.F ∈ h) (adm' : Admissible h') (hR' : Lsn.R ∈ h') (hF' : Lsn.F ∈ h') :
    final P S h = final P S h' ↔ GoldLocal.f P S (xOf h) = GoldLocal.f P S (xOf h') := by
  rw [soundness h adm hR hF, soundness h' adm' hR' hF']
  exact ⟨post_inj, fun e => by rw [e]⟩

/-! ## Every input is realised -/

theorem admissible_of {u : List (Lsn n)} (hE : Lsn.E ∉ u) (hR : Lsn.R ∉ u) (hF : Lsn.F ∉ u)
    (h2 : ∀ i, 2 ≤ count i u) : Admissible (u ++ [Lsn.E, Lsn.R, Lsn.F]) := by
  refine ⟨fun u' w' e i => ?_, fun u' w' e => ?_, fun u' w' e => ?_⟩
  · rcases List.append_eq_append_iff.1 e with ⟨a, rfl, -⟩ | ⟨c, rfl, hc⟩
    · rw [count_append]; have := h2 i; omega
    · cases c with
      | nil => simpa using h2 i
      | cons l t =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        exact absurd (by simp) hE
  · rcases List.append_eq_append_iff.1 e with ⟨a, rfl, ha⟩ | ⟨c, rfl, hc⟩
    · cases a with
      | nil => simp at ha
      | cons l t =>
        simp only [List.cons_append, List.cons.injEq] at ha
        obtain ⟨rfl, -⟩ := ha
        simp
    · cases c with
      | nil => simp at hc
      | cons l t =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        exact absurd (by simp) hR
  · rcases List.append_eq_append_iff.1 e with ⟨a, rfl, ha⟩ | ⟨c, rfl, hc⟩
    · cases a with
      | nil => simp at ha
      | cons l t =>
        simp only [List.cons_append, List.cons.injEq] at ha
        obtain ⟨rfl, -⟩ := ha
        simp
    · cases c with
      | nil => simp at hc
      | cons l t =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        exact absurd (by simp) hF

/-- **Key generation.** Present every pair twice with letter `x i`, then `E`, `R`, `F`. -/
def honest (x : Fin n → Bool) : List (Lsn n) :=
  (List.finRange n).flatMap (fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]) ++
    [Lsn.E, Lsn.R, Lsn.F]

theorem count_flat (x : Fin n → Bool) (i : Fin n) (l : List (Fin n)) :
    count i (l.flatMap fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]) = 2 * l.count i := by
  induction l with
  | nil => simp [count]
  | cons a t ih =>
    rw [List.flatMap_cons, count_append, ih, List.count_cons]
    by_cases h : a = i
    · subst h; simp [count]; omega
    · simp [count, h]

theorem xOf_flat (x : Fin n → Bool) (i : Fin n) (l : List (Fin n)) (hi : i ∈ l) :
    xOf (l.flatMap fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]) i = x i := by
  induction l with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.flatMap_cons, xOf_append]
    by_cases h : a = i
    · subst h; simp [count, xOf]
    · have : i ∈ t := by
        rcases List.mem_cons.1 hi with h' | h'
        · exact absurd h'.symm h
        · exact h'
      simp [count, h, ih this]

/-- **Realisability.** Every input `x` is the race input of an admissible history containing `R`
and `F`, which ends at `post (f x)`. -/
theorem realisable (x : Fin n → Bool) :
    Admissible (honest x) ∧ Lsn.R ∈ honest x ∧ Lsn.F ∈ honest x ∧ xOf (honest x) = x ∧
      final P S (honest x) = post (GoldLocal.f P S x) := by
  have hE : Lsn.E ∉ (List.finRange n).flatMap
      (fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]) := by simp
  have hR : Lsn.R ∉ (List.finRange n).flatMap
      (fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]) := by simp
  have hF : Lsn.F ∉ (List.finRange n).flatMap
      (fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]) := by simp
  have h2 : ∀ i, 2 ≤ count i ((List.finRange n).flatMap
      (fun i => [Lsn.pair i (x i), Lsn.pair i (x i)])) := by
    intro i; rw [count_flat, List.count_eq_one_of_mem (List.nodup_finRange n)
      (List.mem_finRange i)]
  have adm : Admissible (honest x) := admissible_of hE hR hF h2
  have hRm : Lsn.R ∈ honest x := by simp [honest]
  have hFm : Lsn.F ∈ honest x := by simp [honest]
  have hx : xOf (honest x) = x := by
    funext i
    unfold honest
    rw [xOf_append_of (i := i) (by have := h2 i; omega)]
    exact xOf_flat x i _ (List.mem_finRange i)
  refine ⟨adm, hRm, hFm, hx, ?_⟩
  rw [soundness _ adm hRm hFm, hx]

theorem honest_length (x : Fin n → Bool) : (honest x).length = 2 * n + 3 := by
  simp [honest, List.length_flatMap, List.length_finRange]
  omega

/-! ## The key equivalence -/

variable (P S) in
/-- `h` is a secret key for the public state `post y`: an admissible lived history containing
`R` and `F` that ends at `post y`. -/
def IsKey (y : Fin m → Bool) (h : List (Lsn n)) : Prop :=
  Admissible h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧ final P S h = post y

/-- Keys give preimages (the extractor is `xOf`, linear time). -/
theorem key_gives_preimage {y : Fin m → Bool} {h : List (Lsn n)} (hk : IsKey P S y h) :
    GoldLocal.f P S (xOf h) = y := by
  obtain ⟨adm, hR, hF, hf⟩ := hk
  rw [soundness h adm hR hF] at hf
  exact post_inj hf

/-- Preimages give keys (the encoder is `honest`, length `2n + 3`). -/
theorem preimage_gives_key {y : Fin m → Bool} {x : Fin n → Bool} (hx : GoldLocal.f P S x = y) :
    IsKey P S y (honest x) := by
  obtain ⟨adm, hR, hF, -, hf⟩ := realisable (P := P) (S := S) x
  exact ⟨adm, hR, hF, by rw [hf, hx]⟩

/-- **Exact correspondence.** `x` is the extracted input of a key for `post y` iff `f x = y`. -/
theorem keys_iff_preimage (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h, IsKey P S y h ∧ xOf h = x) ↔ GoldLocal.f P S x = y := by
  constructor
  · rintro ⟨h, hk, rfl⟩; exact key_gives_preimage hk
  · intro hx; exact ⟨honest x, preimage_gives_key hx, (realisable (P := P) (S := S) x).2.2.2.1⟩

/-- **The forgery question is the same CSP as for the old gadget** (`HardHalf.key_iff_sat`):
`post y` has a key iff `HardHalf.goldCSP P S y` is satisfiable. No condition on the wiring `S`. -/
theorem key_iff_sat (y : Fin m → Bool) :
    (∃ h, IsKey P S y h) ↔ ∃ x : Fin n → Bool, ∀ j, (HardHalf.goldCSP P S y).con j x = true := by
  constructor
  · rintro ⟨h, hk⟩
    exact ⟨xOf h, fun j => by
      simp only [HardHalf.goldCSP, decide_eq_true_eq]; rw [← key_gives_preimage hk]; rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨honest x, preimage_gives_key (funext fun j => ?_)⟩
    have := hx j; simp only [HardHalf.goldCSP, decide_eq_true_eq] at this; exact this

/-- **Goldreich's function** (`xorAnd` on every output): forging a native public state is
satisfying the Goldreich CSP; so every width lower bound of `HardHalf.gold_width_lower_bound`
applies verbatim to certificates of native unforgeability. -/
theorem gold_key_iff_sat (S : Fin m → Fin 5 → Fin n) (y : Fin m → Bool) :
    (∃ h, IsKey (fun _ => HardHalf.xorAnd) S y h) ↔
      ∃ x : Fin n → Bool, ∀ j, (HardHalf.goldCSP (fun _ => HardHalf.xorAnd) S y).con j x = true :=
  key_iff_sat y

/-- Same public states as the old gadget's semantics: two keys agree iff their outputs agree, and
the public state determines `y`. -/
theorem public_key_inj {y y' : Fin m → Bool} :
    (post y : State (Port n m)) = post y' ↔ y = y' := ⟨post_inj, fun h => h ▸ rfl⟩


/-! ## The gadget is in the native fragment -/

theorem card_kind (k : Kind n m) : (univ.filter fun q : Port n m => q.kind P = k).card ≤ 3 := by
  cases k with
  | r i v =>
    refine (card_le_card (t := {Port.rL i v, Port.rC i v, Port.rW i v}) ?_).trans card_le_three
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    cases q <;> simp_all [Port.kind]
  | ua j y =>
    refine (card_le_card (t := {Port.uaP j y 0, Port.uaP j y 1, Port.uaP j y 2}) ?_).trans
      card_le_three
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    cases q <;> simp only [Port.kind, Kind.ua.injEq, reduceCtorEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    rename_i k
    fin_cases k <;> simp
  | ub j y =>
    refine (card_le_card (t := {Port.ubP j y 0, Port.ubP j y 1, Port.ubU j y}) ?_).trans
      card_le_three
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    cases q <;> simp only [Port.kind, Kind.ub.injEq, reduceCtorEq] at hq <;>
      obtain ⟨rfl, rfl⟩ := hq
    · rename_i k
      fin_cases k <;> simp
    · simp
  | d j y =>
    refine (card_le_card (t := {Port.dP j y, Port.dQ j y}) ?_).trans (card_le_two.trans (by omega))
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    cases q <;> simp_all [Port.kind]
  | t j v i =>
    by_cases h : i.val < 15
    · refine (card_le_card (t := {Port.tC j v ⟨i.val, h⟩ false, Port.tC j v ⟨i.val, h⟩ true})
        ?_).trans (card_le_two.trans (by omega))
      intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      cases q <;> simp only [Port.kind, Kind.t.injEq, reduceCtorEq] at hq
      · obtain ⟨rfl, rfl, hi⟩ := hq
        rename_i i' b
        have : i' = ⟨i.val, h⟩ := Fin.ext (by have := congrArg Fin.val hi; simpa [up] using this)
        subst this; cases b <;> simp
      · obtain ⟨rfl, -, hi⟩ := hq
        have := congrArg Fin.val hi; simp [leafPar] at this; omega
    · have hi31 := i.isLt
      refine (card_le_card (t := {Port.zM j ⟨2 * i.val - 30, by omega⟩,
          Port.zM j ⟨2 * i.val - 29, by omega⟩}) ?_).trans (card_le_two.trans (by omega))
      intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      cases q <;> simp only [Port.kind, Kind.t.injEq, reduceCtorEq] at hq
      · obtain ⟨rfl, rfl, hi⟩ := hq
        rename_i i' b
        have := congrArg Fin.val hi; simp [up] at this; have := i'.isLt; omega
      · obtain ⟨rfl, -, hi⟩ := hq
        rename_i y
        have := congrArg Fin.val hi; simp only [leafPar] at this
        have := y.isLt
        by_cases hy : y.val = 2 * i.val - 30
        · have : y = ⟨2 * i.val - 30, by omega⟩ := Fin.ext hy
          rw [this]; simp
        · have : y = ⟨2 * i.val - 29, by omega⟩ := Fin.ext (show y.val = 2 * i.val - 29 by omega)
          rw [this]; simp
  | o j =>
    refine (card_le_card (t := {Port.oZ j true, Port.oZ j false, Port.oE j}) ?_).trans
      card_le_three
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    cases q <;> simp only [Port.kind, Kind.o.injEq, reduceCtorEq] at hq <;> subst hq
    · rename_i v; cases v <;> simp
    · simp

/-- **The gadget lies in the native fragment**: every cell has at most three ports, and is a
`θ = 0` cell or a `θ = 1` cell with cap `1`. -/
theorem nativeCells : (net P S).NativeCells := by
  intro c
  refine ⟨?_, ?_⟩
  · by_cases hc : ∃ p, (net P S).owner p = c
    · obtain ⟨p0, rfl⟩ := hc
      have : (net P S).portsOf ((net P S).owner p0) =
          univ.filter fun q : Port n m => q.kind P = p0.kind P := by
        ext q; simp [Net.portsOf, net, Kind.idx_eq_iff]
      rw [this]; exact card_kind (P := P) (p0.kind P)
    · have : (net P S).portsOf c = ∅ := by
        ext q; simp only [Net.portsOf, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun h => hc ⟨q, h⟩
      simp [this]
  · show thr n m c = 0 ∨ (thr n m c = 1 ∧ (1 : ℕ) = 1)
    unfold thr
    split_ifs <;> simp

/-- **Size.** `2n + 159m` cells (the old gadget: `2n + 35m`), at most `3` ports each; every cell
has `θ ∈ {0, 1}`. Keys have length `2n + 3` (old: `2n + 1`). -/
theorem size_bound (P : Fin m → (Fin 5 → Bool) → Bool) (S : Fin m → Fin 5 → Fin n) :
    size n m = 2 * n + 159 * m ∧
    Fintype.card (Port n m) ≤ 3 * (2 * n + 159 * m) :=
  ⟨rfl, Net.card_port_le (net P S) nativeCells⟩

/-! ## Circuits: the native compiler -/

section Circuits

open HardHalf

variable {n G m : ℕ} (C : Circuit n G m)

/-- The public state of the circuit's native learner on output `y`. -/
def pub (y : Fin m → Bool) : State (Port (n + G) (G + m)) := post (pattern (G := G) y)

/-- Key generation: the honest life of the wire values of `x`. -/
theorem circuit_keygen (h2 : 2 ≤ n + G) (x : Fin n → Bool) :
    IsKey C.chkP (C.chkS h2) (pattern (C.eval x)) (honest (C.wire x)) :=
  preimage_gives_key (C.chk_honest h2 x)

/-- **Breaking a native key inverts the circuit.** -/
theorem circuit_key_inverts (h2 : 2 ≤ n + G) {x : Fin n → Bool} {h : List (Lsn (n + G))}
    (hk : IsKey C.chkP (C.chkS h2) (pattern (C.eval x)) h) :
    C.eval (inputs (xOf h)) = C.eval x :=
  C.chk_inverts h2 (key_gives_preimage hk)

open Classical in
/-- **Average-case transfer (uniform inputs)**, as `HardHalf.Circuit.circuit_transfer`. -/
theorem circuit_transfer (h2 : 2 ≤ n + G)
    (A : State (Port (n + G) (G + m)) → List (Lsn (n + G))) :
    (univ.filter fun x : Fin n → Bool =>
        IsKey C.chkP (C.chkS h2) (pattern (C.eval x)) (A (pub (C.eval x)))).card ≤
      (univ.filter fun x : Fin n → Bool =>
        C.eval (inputs (xOf (A (pub (C.eval x))))) = C.eval x).card := by
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact circuit_key_inverts C h2 hx

end Circuits

open Classical in
/-- **Converse transfer**, as `HardHalf.converse_transfer`: for every sampler `D`, an inverter of
the public map `r ↦ post (f (D r))` breaks native keys at least as often as it inverts. -/
theorem converse_transfer {R : Type*} [Fintype R] [DecidableEq R] (D : R → Fin n → Bool)
    (I : State (Port n m) → R) :
    (univ.filter fun r : R => (post (GoldLocal.f P S (D (I (post (GoldLocal.f P S (D r)))))) :
        State (Port n m)) = post (GoldLocal.f P S (D r))).card ≤
      (univ.filter fun r : R => IsKey P S (GoldLocal.f P S (D r))
        (honest (D (I (post (GoldLocal.f P S (D r))))))).card := by
  apply card_le_card
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  exact preimage_gives_key (post_inj hr)

variable (P S) in
/-- The native gadget as a system on named lessons. -/
def natSys : General.System (State (Port n m)) (Lsn n) :=
  ⟨fun g l => (net P S).step g l.lesson, fun _ => 0⟩

theorem natSys_run (h : List (Lsn n)) : (natSys P S).run h = final P S h := rfl

/-- **The native compiler is a `Universal.Embedding`** (the analogue of `Universal.goldEmbedding`):
public state `post (pattern y)`, encoder `honest ∘ C.wire`, extractor `inputs ∘ xOf`, interface
admissibility with `R` and `F` presented. -/
def goldEmbedding {G : ℕ} (C : HardHalf.Circuit n G m) (h2 : 2 ≤ n + G) :
    Universal.Embedding (natSys C.chkP (C.chkS h2))
      (fun h => Admissible h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h) C where
  pub y := post (HardHalf.pattern (G := G) y)
  dec g o := decide (g (.oZ ⟨G + o.val, by omega⟩ true) = 1)
  enc x := honest (C.wire x)
  ex h := HardHalf.inputs (xOf h)
  dec_pub y := by
    funext o
    cases hy : y o <;> simp [post, out, HardHalf.pattern, hy]
  keygen x := by
    obtain ⟨adm, hR, hF, hf⟩ := circuit_keygen C h2 x
    exact ⟨⟨adm, hR, hF⟩, hf⟩
  enc_ex x := by
    rw [(realisable (P := C.chkP) (S := C.chkS h2) (C.wire x)).2.2.2.1]
    exact Universal.inputs_wire x
  sound h y hadm e :=
    Universal.chk_inverts' C h2
      (post_inj ((soundness h hadm.1 hadm.2.1 hadm.2.2).symm.trans e))

/-- Both transfer inequalities and the exact key/preimage correspondence for the native
compiler. -/
theorem goldEmbedding_props {G : ℕ} (C : HardHalf.Circuit n G m) (h2 : 2 ≤ n + G) :
    (goldEmbedding C h2).Transfers ∧
      ∀ y x, (∃ h, (goldEmbedding C h2).Key y h ∧ (goldEmbedding C h2).ex h = x) ↔ C.eval x = y :=
  ⟨(goldEmbedding C h2).transfers, (goldEmbedding C h2).paths_iff_preimage⟩

end NativeGold
end OrderNecessity

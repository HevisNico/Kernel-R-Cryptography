import OrderNecessity
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! # A learning-network gadget embedding Goldreich's local one-way function

**Per-output-predicate version** (copy of `OrderGoldreich` with `P : Fin m → (Fin 5 → Bool) → Bool`;
output `j` uses its own predicate `P j`, so the gadget embeds every 5-local function). Every proof
is unchanged apart from writing `P j` for `P`.

On the unchanged model `OrderNecessity.Net`, for every number of input bits `n`, of outputs `m`,
every choice of index tuples `S : Fin m → Fin 5 → Fin n` (no tuple constant) and every predicate
`P : (Fin 5 → Bool) → Bool`, we build the network `net P S` (cap `1`).

Lines `a i`, `b i`, `c i`. Cells in topological order:
* race cells `R i v` (`θ = 1`): port `rL i v` on line `a i` (`v = true`) or `b i` (`v = false`),
  port `rC i v` on line `c i`;
* minterm cells `M j y` (`θ = 5`) for every `y : Fin 5 → Bool`: port `mP j y k` fed by
  `R (S j k) (y k)`;
* merge cells `Z j v` (`θ = 0`): port `zM j y` fed by `M j y`, owned by `Z j (P y)`;
* readout `O j` (`θ = 1`): ports `oZ j v` fed by `Z j v`.

Lessons: `pairL i true = {a i, c i}` (`A_i`), `pairL i false = {b i, c i}` (`B_i`),
`lessonE = {a i, b i | i}` (`E`).

Main results:
* `step_pre`  (phases (a), (b)): before `E`, the state is `pre cnt x` (`cnt i` presentations of
  pair `i`, `x i` its first letter); one more pair lesson moves it to the next such state.
  No minterm fires before `E` (`mt_silent`).
* `step_E`    (phase (c)): once every pair has had two presentations, `E` sends the state to
  `post (f x)`.
* `step_post` (phase (d)): `post y` is fixed by every lesson, when every `y j` is a value of `P`.
* `soundness`: every admissible history containing `E` ends at `post (f (xOf h))`.
* `hiding`: two such histories end at the same state iff they have the same `f (xOf h)`.
* `realisable`: every input `x` is the race-determined input of some admissible history. -/
namespace OrderNecessity
namespace GoldLocal

open Finset Net

/-- `0` or `1`. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

/-- Binary code of a 5-bit word. -/
def enc (y : Fin 5 → Bool) : ℕ :=
  bit (y 0) + 2 * bit (y 1) + 4 * bit (y 2) + 8 * bit (y 3) + 16 * bit (y 4)

theorem enc_lt (y : Fin 5 → Bool) : enc y < 32 := by
  unfold enc
  have := bit_le (y 0); have := bit_le (y 1); have := bit_le (y 2); have := bit_le (y 3)
  have := bit_le (y 4); omega

theorem enc_inj {y y' : Fin 5 → Bool} (h : enc y = enc y') : y = y' := by
  unfold enc at h
  have := bit_le (y 0); have := bit_le (y 1); have := bit_le (y 2); have := bit_le (y 3)
  have := bit_le (y 4)
  have := bit_le (y' 0); have := bit_le (y' 1); have := bit_le (y' 2); have := bit_le (y' 3)
  have := bit_le (y' 4)
  have e0 : y 0 = y' 0 := bit_inj (by omega)
  have e1 : y 1 = y' 1 := bit_inj (by omega)
  have e2 : y 2 = y' 2 := bit_inj (by omega)
  have e3 : y 3 = y' 3 := bit_inj (by omega)
  have e4 : y 4 = y' 4 := bit_inj (by omega)
  funext k
  match k with
  | 0 => exact e0
  | 1 => exact e1
  | 2 => exact e2
  | 3 => exact e3
  | 4 => exact e4

/-- Cell kinds. -/
inductive Kind (n m : ℕ) where
  | r (i : Fin n) (v : Bool)
  | mt (j : Fin m) (y : Fin 5 → Bool)
  | z (j : Fin m) (v : Bool)
  | o (j : Fin m)

/-- Number of cells: `2n` race cells, `32m` minterms, `2m` merges, `m` readouts. -/
def size (n m : ℕ) : ℕ := 2 * n + 35 * m

variable {n m : ℕ}

/-- Topological index. -/
def Kind.idx : Kind n m → Fin (size n m)
  | .r i v => ⟨2 * i.val + bit v, by have := i.isLt; have := bit_le v; unfold size; omega⟩
  | .mt j y => ⟨2 * n + 32 * j.val + enc y, by
      have := j.isLt; have := enc_lt y; unfold size; omega⟩
  | .z j v => ⟨2 * n + 32 * m + 2 * j.val + bit v, by
      have := j.isLt; have := bit_le v; unfold size; omega⟩
  | .o j => ⟨2 * n + 34 * m + j.val, by have := j.isLt; unfold size; omega⟩

theorem Kind.idx_inj {a b : Kind n m} (e : a.idx = b.idx) : a = b := by
  rcases a with ⟨i, v⟩ | ⟨j, y⟩ | ⟨j, v⟩ | j <;>
    rcases b with ⟨i', v'⟩ | ⟨j', y'⟩ | ⟨j', v'⟩ | j' <;>
    simp only [Kind.idx, Fin.mk.injEq, Kind.r.injEq, Kind.mt.injEq, Kind.z.injEq,
      Kind.o.injEq, reduceCtorEq] at e ⊢
  all_goals
    try have := bit_le v
    try have := bit_le v'
    try have := enc_lt y
    try have := enc_lt y'
    try have := i.isLt
    try have := i'.isLt
    try have := j.isLt
    try have := j'.isLt
  all_goals first
    | omega
    | exact ⟨Fin.ext (by omega), bit_inj (by omega)⟩
    | exact ⟨Fin.ext (by omega), enc_inj (by omega)⟩

/-- External lines. -/
inductive Line (n : ℕ) where
  | a (i : Fin n)
  | b (i : Fin n)
  | c (i : Fin n)
  deriving DecidableEq, Fintype

/-- The literal line of race cell `R i v`. -/
def lit (i : Fin n) : Bool → Line n
  | true => .a i
  | false => .b i

theorem lit_eq_lit {i i' : Fin n} {v v' : Bool} : lit i v = lit i' v' ↔ i = i' ∧ v = v' := by
  cases v <;> cases v' <;> simp [lit]

/-- Ports. -/
inductive Port (n m : ℕ) where
  | rL (i : Fin n) (v : Bool)
  | rC (i : Fin n) (v : Bool)
  | mP (j : Fin m) (y : Fin 5 → Bool) (k : Fin 5)
  | zM (j : Fin m) (y : Fin 5 → Bool)
  | oZ (j : Fin m) (v : Bool)
  deriving DecidableEq, Fintype

variable (P : Fin m → (Fin 5 → Bool) → Bool) (S : Fin m → Fin 5 → Fin n)

def Port.kind : Port n m → Kind n m
  | .rL i v => .r i v
  | .rC i v => .r i v
  | .mP j y _ => .mt j y
  | .zM j y => .z j (P j y)
  | .oZ j _ => .o j

def Port.src : Port n m → Source (size n m) (Line n)
  | .rL i v => .line (lit i v)
  | .rC i _ => .line (.c i)
  | .mP j y k => .cell (Kind.r (S j k) (y k)).idx
  | .zM j y => .cell (Kind.mt j y).idx
  | .oZ j v => .cell (Kind.z j v).idx

/-- Thresholds: `1` on race cells, `5` on minterms, `0` on merges, `1` on readouts. -/
def thr (n m : ℕ) (c : Fin (size n m)) : ℕ :=
  if c.val < 2 * n then 1 else if c.val < 2 * n + 32 * m then 5
  else if c.val < 2 * n + 34 * m then 0 else 1

theorem thr_r (i : Fin n) (v : Bool) : thr n m (Kind.r i v : Kind n m).idx = 1 := by
  have := i.isLt; have := bit_le v
  show (if 2 * i.val + bit v < 2 * n then 1 else _) = 1
  simp only [show 2 * i.val + bit v < 2 * n by omega, ite_true]

theorem thr_mt (j : Fin m) (y : Fin 5 → Bool) : thr n m (Kind.mt j y : Kind n m).idx = 5 := by
  have := j.isLt; have := enc_lt y
  show (if 2 * n + 32 * j.val + enc y < 2 * n then 1
    else if 2 * n + 32 * j.val + enc y < 2 * n + 32 * m then 5 else _) = 5
  simp only [show ¬ 2 * n + 32 * j.val + enc y < 2 * n by omega,
    show 2 * n + 32 * j.val + enc y < 2 * n + 32 * m by omega, ite_true, ite_false]

theorem thr_z (j : Fin m) (v : Bool) : thr n m (Kind.z j v : Kind n m).idx = 0 := by
  have := j.isLt; have := bit_le v
  show (if 2 * n + 32 * m + 2 * j.val + bit v < 2 * n then 1
    else if 2 * n + 32 * m + 2 * j.val + bit v < 2 * n + 32 * m then 5
    else if 2 * n + 32 * m + 2 * j.val + bit v < 2 * n + 34 * m then 0 else 1) = 0
  simp only [show ¬ 2 * n + 32 * m + 2 * j.val + bit v < 2 * n by omega,
    show ¬ 2 * n + 32 * m + 2 * j.val + bit v < 2 * n + 32 * m by omega,
    show 2 * n + 32 * m + 2 * j.val + bit v < 2 * n + 34 * m by omega, ite_true, ite_false]

theorem thr_o (j : Fin m) : thr n m (Kind.o j : Kind n m).idx = 1 := by
  have := j.isLt
  show (if 2 * n + 34 * m + j.val < 2 * n then 1
    else if 2 * n + 34 * m + j.val < 2 * n + 32 * m then 5
    else if 2 * n + 34 * m + j.val < 2 * n + 34 * m then 0 else 1) = 1
  simp only [show ¬ 2 * n + 34 * m + j.val < 2 * n by omega,
    show ¬ 2 * n + 34 * m + j.val < 2 * n + 32 * m by omega,
    show ¬ 2 * n + 34 * m + j.val < 2 * n + 34 * m by omega, ite_false]

/-- The gadget. -/
def net : Net (size n m) (Port n m) (Line n) where
  owner p := (p.kind P).idx
  src := Port.src S
  acyclic := by
    intro p u e
    cases p with
    | rL i v => simp [Port.src] at e
    | rC i v => simp [Port.src] at e
    | mP j y k =>
      simp only [Port.src, Source.cell.injEq] at e; subst e
      simp only [Port.kind, Kind.idx, Fin.mk_lt_mk]
      have := (S j k).isLt; have := bit_le (y k); omega
    | zM j y =>
      simp only [Port.src, Source.cell.injEq] at e; subst e
      simp only [Port.kind, Kind.idx, Fin.mk_lt_mk]
      have := j.isLt; have := enc_lt y; omega
    | oZ j v =>
      simp only [Port.src, Source.cell.injEq] at e; subst e
      simp only [Port.kind, Kind.idx, Fin.mk_lt_mk]
      have := j.isLt; have := bit_le v; omega
  threshold := thr n m
  cap := 1

/-! ## Lessons -/

/-- `A_i = pairL i true`, `B_i = pairL i false`. -/
def pairL (i : Fin n) (v : Bool) : Lesson (Line n) := {lit i v, .c i}

def isLit : Line n → Bool
  | .a _ => true
  | .b _ => true
  | .c _ => false

/-- `E`: every literal line. -/
def lessonE : Lesson (Line n) := univ.image Line.a ∪ univ.image Line.b

theorem lit_mem_pair {i i0 : Fin n} {v v0 : Bool} :
    lit i v ∈ pairL i0 v0 ↔ i = i0 ∧ v = v0 := by
  cases v <;> cases v0 <;> simp [pairL, lit]

theorem c_mem_pair {i i0 : Fin n} {v0 : Bool} : Line.c i ∈ pairL i0 v0 ↔ i = i0 := by
  cases v0 <;> simp [pairL, lit]

theorem lit_mem_E (i : Fin n) (v : Bool) : lit i v ∈ lessonE := by
  cases v <;> simp [lessonE, lit]

theorem c_not_mem_E (i : Fin n) : Line.c i ∉ lessonE := by
  simp [lessonE]

/-! ## Unfolding the model on the gadget -/

variable {P S}

theorem mem_pulsed_iff {g : State (Port n m)} {L : Lesson (Line n)} {c : Fin (size n m)}
    {p : Port n m} :
    p ∈ (net P S).pulsed g L c ↔
      (p.kind P).idx = c ∧ srcActive ((net P S).fires g L) L (p.src S) = true :=
  (net P S).mem_pulsed

theorem step_eq (g : State (Port n m)) (L : Lesson (Line n)) (p : Port n m) :
    (net P S).step g L p =
      if srcActive ((net P S).fires g L) L (p.src S) = true ∧
          (net P S).fires g L (p.kind P).idx = false ∧ g p < 1 then g p + 1 else g p := by
  show (if p ∈ (net P S).pulsed g L (p.kind P).idx ∧ _ ∧ _ then _ else _) = _
  simp only [mem_pulsed_iff, true_and]
  rfl

theorem fires_one_iff {g : State (Port n m)} {L : Lesson (Line n)} {c : Fin (size n m)}
    (hθ : (net P S).threshold c = 1) :
    (net P S).fires g L c = true ↔ ∃ p, p ∈ (net P S).pulsed g L c ∧ 0 < g p := by
  rw [fires_iff, hθ]
  constructor
  · rintro ⟨-, hs⟩
    by_contra H
    push Not at H
    have : ∑ p ∈ (net P S).pulsed g L c, g p = 0 :=
      Finset.sum_eq_zero fun p hp => by have := H p hp; omega
    omega
  · rintro ⟨p, hp, pos⟩
    exact ⟨⟨p, hp⟩, le_trans pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)⟩

/-- A race cell fires iff a pulsed port of it holds a dose. -/
theorem fires_r (g : State (Port n m)) (L : Lesson (Line n)) (i : Fin n) (v : Bool) :
    (net P S).fires g L (Kind.r i v).idx = true ↔
      (lit i v ∈ L ∧ 0 < g (.rL i v)) ∨ (Line.c i ∈ L ∧ 0 < g (.rC i v)) := by
  rw [fires_one_iff (thr_r i v)]
  constructor
  · rintro ⟨p, hp, pos⟩
    obtain ⟨hk, act⟩ := mem_pulsed_iff.1 hp
    have hk := Kind.idx_inj hk
    cases p with
    | rL i' v' =>
      simp only [Port.kind, Kind.r.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
      left; exact ⟨by simpa [Port.src, srcActive] using act, pos⟩
    | rC i' v' =>
      simp only [Port.kind, Kind.r.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
      right; exact ⟨by simpa [Port.src, srcActive] using act, pos⟩
    | _ => simp [Port.kind] at hk
  · rintro (⟨hl, pos⟩ | ⟨hl, pos⟩)
    · exact ⟨.rL i v, mem_pulsed_iff.2 ⟨rfl, by simp [Port.src, srcActive, hl]⟩, pos⟩
    · exact ⟨.rC i v, mem_pulsed_iff.2 ⟨rfl, by simp [Port.src, srcActive, hl]⟩, pos⟩

theorem pulsed_mt (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 5 → Bool) :
    (net P S).pulsed g L (Kind.mt j y).idx =
      (univ.filter fun k => (net P S).fires g L (Kind.r (S j k) (y k)).idx = true).image
        (Port.mP j y) := by
  ext p
  rw [mem_pulsed_iff]
  constructor
  · rintro ⟨hk, act⟩
    have hk := Kind.idx_inj hk
    cases p with
    | mP j' y' k =>
      simp only [Port.kind, Kind.mt.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
      simp only [Port.src, srcActive] at act
      exact Finset.mem_image.2 ⟨k, by simpa using act, rfl⟩
    | _ => simp [Port.kind] at hk
  · intro hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨rfl, by simpa [Port.src, srcActive] using hk⟩

theorem sum_pulsed_mt (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m)
    (y : Fin 5 → Bool) :
    ∑ p ∈ (net P S).pulsed g L (Kind.mt j y).idx, g p =
      ∑ k ∈ univ.filter (fun k => (net P S).fires g L (Kind.r (S j k) (y k)).idx = true),
        g (.mP j y k) := by
  rw [pulsed_mt, Finset.sum_image]
  intro a _ b _ e
  simpa using e

/-- A merge cell (`θ = 0`) fires iff some minterm feeding it fires. -/
theorem fires_z (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (v : Bool) :
    (net P S).fires g L (Kind.z j v).idx = true ↔
      ∃ y, P j y = v ∧ (net P S).fires g L (Kind.mt j y).idx = true := by
  rw [fires_iff]
  show _ ∧ thr n m _ ≤ _ ↔ _
  rw [thr_z]
  simp only [Nat.zero_le, and_true]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hk, act⟩ := mem_pulsed_iff.1 hp
    have hk := Kind.idx_inj hk
    cases p with
    | zM j' y =>
      simp only [Port.kind, Kind.z.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
      exact ⟨y, rfl, by simpa [Port.src, srcActive] using act⟩
    | _ => simp [Port.kind] at hk
  · rintro ⟨y, rfl, hf⟩
    exact ⟨.zM j y, mem_pulsed_iff.2 ⟨rfl, by simpa [Port.src, srcActive] using hf⟩⟩

theorem fires_o (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) :
    (net P S).fires g L (Kind.o j).idx = true ↔
      ∃ v, (net P S).fires g L (Kind.z j v).idx = true ∧ 0 < g (.oZ j v) := by
  rw [fires_one_iff (thr_o j)]
  constructor
  · rintro ⟨p, hp, pos⟩
    obtain ⟨hk, act⟩ := mem_pulsed_iff.1 hp
    have hk := Kind.idx_inj hk
    cases p with
    | oZ j' v =>
      simp only [Port.kind, Kind.o.injEq] at hk; subst hk
      exact ⟨v, by simpa [Port.src, srcActive] using act, pos⟩
    | _ => simp [Port.kind] at hk
  · rintro ⟨v, hf, pos⟩
    exact ⟨.oZ j v, mem_pulsed_iff.2 ⟨rfl, by simpa [Port.src, srcActive] using hf⟩, pos⟩

/-- Merge ports are never written: a merge cell fires whenever it is pulsed. -/
theorem step_zM (g : State (Port n m)) (L : Lesson (Line n)) (j : Fin m) (y : Fin 5 → Bool) :
    (net P S).step g L (.zM j y) = g (.zM j y) := by
  rw [step_eq, ite_eq_right_iff]
  rintro ⟨act, sil, -⟩
  have hf : (net P S).fires g L (Kind.mt j y).idx = true := by
    simpa [Port.src, srcActive] using act
  have := (fires_z g L j (P j y)).2 ⟨y, rfl, hf⟩
  simp [Port.kind, this] at sil

/-- **No minterm fires on a pair lesson.** If only race cells of one bit `i0` fire, a minterm
whose index tuple is not constant sees at most four doses and stays below `θ = 5`. -/
theorem mt_silent {g : State (Port n m)} {L : Lesson (Line n)} {j : Fin m}
    {y : Fin 5 → Bool} {i0 : Fin n} (hS : ∃ k k', S j k ≠ S j k')
    (hg : ∀ k, g (.mP j y k) ≤ 1)
    (hr : ∀ i v, (net P S).fires g L (Kind.r i v).idx = true → i = i0) :
    (net P S).fires g L (Kind.mt j y).idx = false := by
  rw [Bool.eq_false_iff]
  intro hf
  rw [fires_iff] at hf
  obtain ⟨-, hθ⟩ := hf
  rw [sum_pulsed_mt] at hθ
  change thr n m _ ≤ _ at hθ
  rw [thr_mt] at hθ
  set F := univ.filter fun k => (net P S).fires g L (Kind.r (S j k) (y k)).idx = true
  have le1 : ∑ k ∈ F, g (.mP j y k) ≤ F.card := by
    calc ∑ k ∈ F, g (.mP j y k) ≤ ∑ _k ∈ F, 1 := Finset.sum_le_sum fun k _ => hg k
      _ = F.card := by simp
  have sub : F ⊆ univ.filter fun k => S j k = i0 := by
    intro k hk
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hr _ _ hk
  have ss : (univ.filter fun k => S j k = i0) ⊂ (univ : Finset (Fin 5)) := by
    rw [Finset.ssubset_univ_iff]
    obtain ⟨k, k', ne⟩ := hS
    intro h
    have hk : k ∈ univ.filter fun k => S j k = i0 := by rw [h]; exact Finset.mem_univ k
    have hk' : k' ∈ univ.filter fun k => S j k = i0 := by rw [h]; exact Finset.mem_univ k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    exact ne (hk.trans hk'.symm)
  have c1 := Finset.card_le_card sub
  have c2 := Finset.card_lt_card ss
  simp only [Finset.card_univ, Fintype.card_fin] at c2
  omega

/-- With all its ports at `1`, a minterm fires iff all five feeding race cells fire. -/
theorem mt_fires_full {g : State (Port n m)} {L : Lesson (Line n)} {j : Fin m}
    {y : Fin 5 → Bool} (hg : ∀ k, g (.mP j y k) = 1) :
    (net P S).fires g L (Kind.mt j y).idx = true ↔
      ∀ k, (net P S).fires g L (Kind.r (S j k) (y k)).idx = true := by
  rw [fires_iff, sum_pulsed_mt, pulsed_mt, Finset.image_nonempty]
  change _ ∧ thr n m _ ≤ _ ↔ _
  rw [thr_mt]
  set F := univ.filter fun k => (net P S).fires g L (Kind.r (S j k) (y k)).idx = true
  have sum : ∑ k ∈ F, g (.mP j y k) = F.card := by simp [hg]
  rw [sum]
  constructor
  · rintro ⟨-, h5⟩ k
    have : F = univ := Finset.eq_univ_of_card F (by
      have := Finset.card_le_univ F; simp only [Fintype.card_fin] at this ⊢; omega)
    have hk : k ∈ F := this ▸ Finset.mem_univ k
    simpa [F] using hk
  · intro h
    have : F = univ := Finset.eq_univ_of_forall fun k => by simp [F, h k]
    rw [this]
    simp

/-! ## The states of an admissible run -/

variable (S) in
/-- Before `E`: pair `i` has had `cnt i` presentations, the first one with letter `x i`. -/
def pre (cnt : Fin n → ℕ) (x : Fin n → Bool) : State (Port n m)
  | .rL i v => if 1 ≤ cnt i ∧ x i = v then 1 else 0
  | .rC i _ => if 1 ≤ cnt i then 1 else 0
  | .mP j _ k => if 2 ≤ cnt (S j k) then 1 else 0
  | .zM _ _ => 0
  | .oZ _ _ => 0

/-- After `E`, with output word `y`. -/
def post (y : Fin m → Bool) : State (Port n m)
  | .rL _ _ => 1
  | .rC _ _ => 1
  | .mP _ _ _ => 1
  | .zM _ _ => 0
  | .oZ j v => if y j = v then 1 else 0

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
  cases hy : y j <;> cases hy' : y' j <;> simp_all [post]

/-- `cnt` after one more presentation of pair `i0`. -/
def bump (cnt : Fin n → ℕ) (i0 : Fin n) : Fin n → ℕ := fun i => if i = i0 then cnt i + 1 else cnt i

theorem fires_r_pre (cnt : Fin n → ℕ) (x : Fin n → Bool) (i0 : Fin n) (v0 : Bool) (i : Fin n)
    (v : Bool) :
    (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.r i v).idx = decide (i = i0 ∧ 1 ≤ cnt i) := by
  rw [Bool.eq_iff_iff, fires_r, decide_eq_true_iff, lit_mem_pair, c_mem_pair]
  simp only [pre]
  constructor
  · rintro (⟨⟨rfl, -⟩, h⟩ | ⟨rfl, h⟩) <;> split_ifs at h with hc <;> simp_all
  · rintro ⟨rfl, hc⟩; right; simp [hc]

/-- **Phases (a), (b).** One pair lesson before `E`. The first presentation of pair `i0` writes
the literal port of `R i0 v0` and both `c` ports (the other literal port stays `0`); the second
writes exactly the minterm ports fed by bit `i0`; later ones write nothing. No minterm, merge
or readout cell fires. -/
theorem step_pre (hS : ∀ j, ∃ k k', S j k ≠ S j k') (cnt : Fin n → ℕ) (x : Fin n → Bool)
    (i0 : Fin n) (v0 : Bool) :
    (net P S).step (pre S cnt x) (pairL i0 v0) =
      pre S (bump cnt i0) (fun i => if i = i0 ∧ cnt i0 = 0 then v0 else x i) := by
  have hr : ∀ i v, (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.r i v).idx = true →
      i = i0 := by
    intro i v h; rw [fires_r_pre] at h; simp at h; exact h.1
  have hm : ∀ j y, (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.mt j y).idx = false :=
    fun j y => mt_silent (hS j) (fun k => by simp only [pre]; split_ifs <;> omega) hr
  have hz : ∀ j v, (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.z j v).idx = false := by
    intro j v; rw [Bool.eq_false_iff]; intro h
    obtain ⟨y, -, hf⟩ := (fires_z _ _ j v).1 h
    simp [hm] at hf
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
  | mP j y k =>
    rw [step_eq]
    simp only [Port.src, Port.kind, srcActive, fires_r_pre, hm, pre, bump, decide_eq_true_eq]
    by_cases hi : S j k = i0
    · simp only [hi, true_and]; split_ifs <;> omega
    · simp [hi]
  | zM j y => rw [step_zM]; rfl
  | oZ j v =>
    rw [step_eq]
    simp [Port.src, srcActive, hz, pre]

theorem fires_r_full (cnt : Fin n → ℕ) (x : Fin n → Bool) (h2 : ∀ i, 2 ≤ cnt i) (i : Fin n)
    (v : Bool) :
    (net P S).fires (pre S cnt x) lessonE (Kind.r i v).idx = decide (x i = v) := by
  rw [Bool.eq_iff_iff, fires_r, decide_eq_true_iff]
  have := h2 i
  simp only [lit_mem_E, c_not_mem_E, true_and, false_and, or_false, pre]
  have h1 : 1 ≤ cnt i := by omega
  by_cases hv : x i = v <;> simp [hv, h1]

variable (P S) in
/-- Goldreich's function: `f(x)_j = P(x restricted to S j)`. -/
def f (x : Fin n → Bool) : Fin m → Bool := fun j => P j fun k => x (S j k)

/-- **Phase (c).** Once every pair has had two presentations, `E` fires exactly the minterm
`M j (x ∘ S j)` of each output, hence exactly `Z j (f x j)`, and writes exactly the matching
readout port `oZ j (f x j)`; it also fills the losing literal port of every race. -/
theorem step_E (cnt : Fin n → ℕ) (x : Fin n → Bool) (h2 : ∀ i, 2 ≤ cnt i) :
    (net P S).step (pre S cnt x) lessonE = post (f P S x) := by
  have hm : ∀ j y, (net P S).fires (pre S cnt x) lessonE (Kind.mt j y).idx = true ↔
      ∀ k, x (S j k) = y k := by
    intro j y
    rw [mt_fires_full (fun k => by have := h2 (S j k); simp [pre, this])]
    simp only [fires_r_full cnt x h2, decide_eq_true_eq]
  have hz : ∀ j v, (net P S).fires (pre S cnt x) lessonE (Kind.z j v).idx =
      decide (f P S x j = v) := by
    intro j v
    rw [Bool.eq_iff_iff, fires_z, decide_eq_true_iff]
    constructor
    · rintro ⟨y, rfl, hy⟩
      have : (fun k => x (S j k)) = y := funext ((hm j y).1 hy)
      simp [f, this]
    · rintro rfl
      exact ⟨fun k => x (S j k), rfl, (hm j _).2 fun k => rfl⟩
  have ho : ∀ j, (net P S).fires (pre S cnt x) lessonE (Kind.o j).idx = false := by
    intro j; rw [Bool.eq_false_iff]; intro h
    obtain ⟨v, -, pos⟩ := (fires_o _ _ j).1 h
    simp [pre] at pos
  funext p
  cases p with
  | rL i v =>
    rw [step_eq]
    have := h2 i
    simp only [Port.src, Port.kind, srcActive, fires_r_full cnt x h2, lit_mem_E, pre, post,
      decide_true, true_and, decide_eq_false_iff_not]
    by_cases hv : x i = v
    · simp [hv]; omega
    · simp [hv]
  | rC i v =>
    rw [step_eq]
    have := h2 i
    simp [Port.src, srcActive, c_not_mem_E, pre, post, show 1 ≤ cnt i by omega]
  | mP j y k =>
    rw [step_eq]
    have := h2 (S j k)
    simp [pre, post, this]
  | zM j y => rw [step_zM]; rfl
  | oZ j v =>
    rw [step_eq]
    simp only [Port.src, Port.kind, srcActive, hz, ho, pre, post]
    by_cases hv : f P S x j = v <;> simp [hv]

/-- **Phase (d).** `post y` is a fixed point of every lesson, provided every `y j` is a value
of `P` (true of `y = f x`). -/
theorem step_post (hS : ∀ j, ∃ k k', S j k ≠ S j k') {y : Fin m → Bool}
    (hy : ∀ j, ∃ w, P j w = y j) (L : Lesson (Line n))
    (hL : (∃ i0 v0, L = pairL i0 v0) ∨ L = lessonE) :
    (net P S).step (post y) L = post y := by
  -- a merge cell firing forces its readout to fire
  have key : ∀ j v, (net P S).fires (post y) L (Kind.z j v).idx = true →
      (net P S).fires (post y) L (Kind.o j).idx = true := by
    intro j v hz
    rcases hL with ⟨i0, v0, rfl⟩ | rfl
    · exfalso
      obtain ⟨w, -, hf⟩ := (fires_z _ _ j v).1 hz
      have hr : ∀ i v, (net P S).fires (post y) (pairL i0 v0) (Kind.r i v).idx = true →
          i = i0 := by
        intro i v h
        rw [fires_r, lit_mem_pair, c_mem_pair] at h
        rcases h with ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩ <;> exact h
      rw [mt_silent (hS j) (fun k => by simp [post]) hr] at hf
      exact absurd hf (by decide)
    · obtain ⟨w, hw⟩ := hy j
      have hzy : (net P S).fires (post y) lessonE (Kind.z j (y j)).idx = true := by
        rw [fires_z]
        refine ⟨w, hw, (mt_fires_full (fun k => rfl)).2 fun k => ?_⟩
        rw [fires_r]; left; exact ⟨lit_mem_E _ _, by simp [post]⟩
      exact (fires_o _ _ j).2 ⟨y j, hzy, by simp [post]⟩
  funext p
  cases p with
  | rL i v => rw [step_eq]; simp [post]
  | rC i v => rw [step_eq]; simp [post]
  | mP j w k => rw [step_eq]; simp [post]
  | zM j w => exact step_zM _ _ j w
  | oZ j v =>
    rw [step_eq, ite_eq_right_iff]
    rintro ⟨act, sil, below⟩
    have hz : (net P S).fires (post y) L (Kind.z j v).idx = true := by
      simpa [Port.src, srcActive] using act
    have := key j v hz
    simp [Port.kind, this] at sil

/-! ## Histories -/

/-- Lesson names: `pair i true = A_i`, `pair i false = B_i`, `E`. -/
inductive Lsn (n : ℕ) where
  | pair (i : Fin n) (v : Bool)
  | E
  deriving DecidableEq

def Lsn.lesson : Lsn n → Lesson (Line n)
  | .pair i v => pairL i v
  | .E => lessonE

/-- Presentations of pair `i`. -/
def count (i : Fin n) : List (Lsn n) → ℕ
  | [] => 0
  | .pair i' _ :: t => (if i' = i then 1 else 0) + count i t
  | .E :: t => count i t

/-- The race-determined input: `x i = true` iff the first lesson of pair `i` is `A_i`. -/
def xOf (h : List (Lsn n)) (i : Fin n) : Bool :=
  match h with
  | [] => false
  | .pair i' v :: t => if i' = i then v else xOf t i
  | .E :: t => xOf t i

variable (P S) in
/-- The state reached by a history, from all gains `0`. -/
def final (h : List (Lsn n)) : State (Port n m) :=
  h.foldl (fun g l => (net P S).step g l.lesson) fun _ => 0

/-- Interface `I`: `E` is presented only after every pair has had two presentations. -/
def Admissible (h : List (Lsn n)) : Prop :=
  ∀ u w, h = u ++ Lsn.E :: w → ∀ i, 2 ≤ count i u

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

theorem xOf_append_of {i : Fin n} {u : List (Lsn n)} (h : 1 ≤ count i u) (v : List (Lsn n)) :
    xOf (u ++ v) i = xOf u i := by
  rw [xOf_append]; simp [h]

theorem split_first_E {h : List (Lsn n)} (hE : Lsn.E ∈ h) :
    ∃ u w, h = u ++ Lsn.E :: w ∧ Lsn.E ∉ u := by
  induction h with
  | nil => simp at hE
  | cons l t ih =>
    by_cases hl : l = Lsn.E
    · exact ⟨[], t, by simp [hl], by simp⟩
    · have : Lsn.E ∈ t := by
        rcases List.mem_cons.1 hE with h | h
        · exact absurd h.symm hl
        · exact h
      obtain ⟨u, w, rfl, hu⟩ := ih this
      refine ⟨l :: u, w, rfl, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hl h.symm, hu⟩

/-- Before the first `E`, the run is in `pre`. -/
theorem final_pre (hS : ∀ j, ∃ k k', S j k ≠ S j k') (u : List (Lsn n)) (hu : Lsn.E ∉ u) :
    final P S u = pre S (fun i => count i u) (xOf u) := by
  induction u using List.reverseRecOn with
  | nil => exact (pre_zero _).symm
  | append_singleton t l ih =>
    have ht : Lsn.E ∉ t := fun h => hu (List.mem_append_left _ h)
    have hl : l ≠ Lsn.E := fun h => hu (h ▸ List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨i0, v0⟩ | _ := l
    · unfold final at ih ⊢
      rw [List.foldl_append, ih ht]
      simp only [List.foldl_cons, List.foldl_nil, Lsn.lesson]
      rw [step_pre hS]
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
    · exact absurd rfl hl

theorem final_post (hS : ∀ j, ∃ k k', S j k ≠ S j k') {y : Fin m → Bool}
    (hy : ∀ j, ∃ w, P j w = y j) (g : List (Lsn n)) :
    g.foldl (fun g l => (net P S).step g l.lesson) (post y) = post y := by
  induction g with
  | nil => rfl
  | cons l t ih =>
    rw [List.foldl_cons]
    have : (net P S).step (post y) l.lesson = post y := by
      apply step_post hS hy
      cases l with
      | pair i v => exact Or.inl ⟨i, v, rfl⟩
      | E => exact Or.inr rfl
    rw [this, ih]

/-- **Soundness.** Every admissible history containing `E` ends at `post (f x)`, where `x` is
the input fixed by the races: `x i = true` iff the first lesson of pair `i` is `A_i`. -/
theorem soundness (hS : ∀ j, ∃ k k', S j k ≠ S j k') (h : List (Lsn n))
    (adm : Admissible h) (hE : Lsn.E ∈ h) :
    final P S h = post (f P S (xOf h)) := by
  obtain ⟨u, w, rfl, hu⟩ := split_first_E hE
  have h2 := adm u w rfl
  have hx : xOf (u ++ Lsn.E :: w) = xOf u := by
    funext i; exact xOf_append_of (i := i) (by have := h2 i; omega) _
  rw [hx]
  have e1 := final_pre (P := P) hS u hu
  unfold final at e1 ⊢
  rw [List.foldl_append, e1, List.foldl_cons]
  simp only [Lsn.lesson]
  rw [step_E _ _ h2]
  exact final_post hS (fun j => ⟨_, rfl⟩) w

/-- **Hiding.** Two admissible histories containing `E` end at the same state iff their
race-determined inputs have the same image under `f`. -/
theorem final_hiding (hS : ∀ j, ∃ k k', S j k ≠ S j k') {h h' : List (Lsn n)}
    (adm : Admissible h) (hE : Lsn.E ∈ h) (adm' : Admissible h') (hE' : Lsn.E ∈ h') :
    final P S h = final P S h' ↔ f P S (xOf h) = f P S (xOf h') := by
  rw [soundness hS h adm hE, soundness hS h' adm' hE']
  exact ⟨post_inj, fun e => by rw [e]⟩

/-! ## Every input is realised -/

theorem admissible_of {u w : List (Lsn n)} (hu : Lsn.E ∉ u) (h2 : ∀ i, 2 ≤ count i u) :
    Admissible (u ++ Lsn.E :: w) := by
  intro u' w' e i
  rcases List.append_eq_append_iff.1 e with ⟨a, rfl, -⟩ | ⟨c, rfl, hc⟩
  · rw [count_append]; have := h2 i; omega
  · cases c with
    | nil => simpa using h2 i
    | cons l t =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      exact absurd (by simp) hu

/-- Present every pair twice with letter `x i`, then `E`. -/
def honest (x : Fin n → Bool) : List (Lsn n) :=
  (List.finRange n).flatMap (fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]) ++ [Lsn.E]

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

/-- **Realisability.** Every input `x` is the race-determined input of an admissible history
containing `E`; that history ends at `post (f x)`. -/
theorem realisable (hS : ∀ j, ∃ k k', S j k ≠ S j k') (x : Fin n → Bool) :
    Admissible (honest x) ∧ Lsn.E ∈ honest x ∧ xOf (honest x) = x ∧
      final P S (honest x) = post (f P S x) := by
  have hu : Lsn.E ∉ (List.finRange n).flatMap
      (fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]) := by simp
  have h2 : ∀ i, 2 ≤ count i ((List.finRange n).flatMap
      (fun i => [Lsn.pair i (x i), Lsn.pair i (x i)])) := by
    intro i; rw [count_flat, List.count_eq_one_of_mem (List.nodup_finRange n)
      (List.mem_finRange i)]
  have adm : Admissible (honest x) := admissible_of (w := []) hu h2
  have hE : Lsn.E ∈ honest x := by simp [honest]
  have hx : xOf (honest x) = x := by
    funext i
    unfold honest
    rw [xOf_append_of (i := i) (by have := h2 i; omega)]
    exact xOf_flat x i _ (List.mem_finRange i)
  refine ⟨adm, hE, hx, ?_⟩
  rw [soundness hS _ adm hE, hx]

end GoldLocal
end OrderNecessity

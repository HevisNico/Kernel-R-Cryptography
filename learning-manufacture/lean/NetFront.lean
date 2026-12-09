import NativeCells
import Mathlib.Data.Fintype.Sum

/-! # A network behind a front end, with garble ports

Generic composition used by the interface of the native gadget (`NativeInterface.lean`).

* A **front end** `F : Net k FP X` reads the external lines `X`.
* The **back end** `N : Net n Port Line` has its own lines `Line`; in the composite each line `l`
  of `N` is the firing of a front-end cell `drive l`, and each cell of `N` gets one extra
  **garble port** fed by a front-end cell `gb`.
* `front F N drive gb : Net (k + n) (CPort FP Port n) X`; cells `0 … k-1` are the front end,
  cells `k …` the back end, so the composite is again acyclic.

Proved here:

* `front_fires_fr`, `front_step_fr`: the front end runs exactly as `F` (it reads nothing of `N`);
* `front_fires_gd`, `front_step_gd`: when `gb` is silent, the back end runs exactly as `N`
  presented with the set of lines whose drivers fire (`drivenSet`);
* `front_step_gd_garble`: when `gb` fires and every garble port holds at least the threshold of
  its cell, every back-end cell fires, so nothing of `N` is written;
* `front_step_gb`: the garble ports are never written;
* `step_empty`: in any network, the empty lesson writes nothing;
* `fires_union`, `no_pair_detector`: with every threshold at most `1` (the native fragment),
  firing is an OR of the presented lines, so no cell fires on two lines at once while silent on
  each alone. -/

namespace OrderNecessity

open Finset

set_option linter.unusedSectionVars false

namespace Net

/-! ## The empty lesson -/

section Empty

variable {n : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]
variable (N : Net n Port Line)

theorem fires_empty (g : State Port) : ∀ c, N.fires g ∅ c = false := by
  intro c
  obtain ⟨k, hc⟩ : ∃ k, c.val = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing c
  rename_i k ih
  rw [fires_eq, decide_eq_false_iff_not]
  rintro ⟨⟨p, hp⟩, -⟩
  obtain ⟨own, act⟩ := (N.mem_pulsed).1 hp
  cases hs : N.src p with
  | line l => simp [srcActive, hs] at act
  | cell u =>
    have lt : u < c := own ▸ N.acyclic p u hs
    have := ih u.val (hc ▸ lt) u rfl
    simp [srcActive, hs, this] at act

/-- **The empty lesson writes nothing.** -/
theorem step_empty (g : State Port) : N.step g ∅ = g := by
  funext p
  unfold step
  rw [ite_eq_right_iff]
  rintro ⟨hp, -, -⟩
  exfalso
  obtain ⟨-, act⟩ := (N.mem_pulsed).1 hp
  cases hs : N.src p with
  | line l => simp [srcActive, hs] at act
  | cell u => simp [srcActive, hs, fires_empty] at act

end Empty

/-! ## With thresholds at most 1, firing is an OR of the presented lines -/

section Union

variable {n : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]
variable {N : Net n Port Line}

/-- **With every threshold at most `1`, firing is additive in the lesson**: a cell fires on
`L₁ ∪ L₂` iff it fires on `L₁` or on `L₂`. So a cell of such a network cannot fire on "two lines
at once" without firing on one of them alone (`no_pair_detector`). -/
theorem fires_union (hθ : ∀ c, N.threshold c ≤ 1) (g : State Port) (L₁ L₂ : Lesson Line) :
    ∀ c, N.fires g (L₁ ∪ L₂) c = (N.fires g L₁ c || N.fires g L₂ c) := by
  intro c
  obtain ⟨k, hc⟩ : ∃ k, c.val = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing c
  rename_i k ih
  have hp : N.pulsed g (L₁ ∪ L₂) c = N.pulsed g L₁ c ∪ N.pulsed g L₂ c := by
    ext p
    rw [Finset.mem_union, mem_pulsed, mem_pulsed, mem_pulsed]
    cases hs : N.src p with
    | line l => simp [srcActive, Finset.mem_union, and_or_left]
    | cell u =>
      constructor
      · rintro ⟨own, act⟩
        have lt : u < c := own ▸ N.acyclic p u hs
        simp only [srcActive, ih u.val (hc ▸ lt) u rfl, Bool.or_eq_true] at act
        rcases act with a | a
        · exact Or.inl ⟨own, a⟩
        · exact Or.inr ⟨own, a⟩
      · rintro (⟨own, act⟩ | ⟨own, act⟩) <;>
        · have lt : u < c := own ▸ N.acyclic p u hs
          refine ⟨own, ?_⟩
          simp only [srcActive, ih u.val (hc ▸ lt) u rfl, Bool.or_eq_true] at act ⊢
          simp [act]
  have key : ∀ L, N.fires g L c = true ↔
      ∃ p ∈ N.pulsed g L c, N.threshold c ≤ g p := by
    intro L
    rw [fires_iff]
    constructor
    · rintro ⟨⟨p, hp⟩, hs⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hθ c) with h0 | h1
      · exact ⟨p, hp, by omega⟩
      · by_contra H
        push Not at H
        have : ∑ q ∈ N.pulsed g L c, g q = 0 :=
          Finset.sum_eq_zero fun q hq => by have := H q hq; omega
        omega
    · rintro ⟨p, hp, h⟩
      exact ⟨⟨p, hp⟩, le_trans h (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)⟩
  rw [Bool.eq_iff_iff, Bool.or_eq_true, key, key, key, hp]
  constructor
  · rintro ⟨p, hp, h⟩
    rcases Finset.mem_union.1 hp with hp | hp
    · exact Or.inl ⟨p, hp, h⟩
    · exact Or.inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, Finset.mem_union_left _ hp, h⟩
    · exact ⟨p, Finset.mem_union_right _ hp, h⟩

/-- **No two-line detector with thresholds at most `1`.** In such a network, no cell fires on a
two-line lesson `{a, b}` while staying silent on `{a}` and on `{b}`, in any state. In particular
the native fragment (`NativeCells`) cannot build the detector of `NativeInterface.lean`. -/
theorem no_pair_detector (hθ : ∀ c, N.threshold c ≤ 1) (g : State Port) (a b : Line) (c : Fin n)
    (ha : N.fires g {a} c = false) (hb : N.fires g {b} c = false) : N.fires g {a, b} c = false := by
  have : ({a, b} : Lesson Line) = {a} ∪ {b} := by ext; simp
  rw [this, fires_union hθ, ha, hb]; rfl

theorem nativeCells_threshold_le (h : N.NativeCells) (c : Fin n) : N.threshold c ≤ 1 := by
  rcases (h c).2 with h0 | ⟨h1, -⟩ <;> omega

end Union

/-! ## The composite -/

/-- Ports of the composite: front-end ports, back-end ports, one garble port per back-end cell. -/
inductive CPort (FP Port : Type) (n : ℕ) where
  | fr (q : FP)
  | gd (p : Port)
  | gb (c : Fin n)
  deriving DecidableEq

section Compose

variable {k n : ℕ} {FP Port X Line : Type}

instance [Fintype FP] [Fintype Port] : Fintype (CPort FP Port n) :=
  Fintype.ofEquiv (FP ⊕ Port ⊕ Fin n)
    { toFun := fun | .inl q => .fr q | .inr (.inl p) => .gd p | .inr (.inr c) => .gb c
      invFun := fun | .fr q => .inl q | .gd p => .inr (.inl p) | .gb c => .inr (.inr c)
      left_inv := by rintro (q | p | c) <;> rfl
      right_inv := by rintro (q | p | c) <;> rfl }

/-- Sources of front-end ports, in the composite. -/
def frSrc : Source k X → Source (k + n) X
  | .line x => .line x
  | .cell u => .cell (Fin.castAdd n u)

/-- Sources of back-end ports, in the composite: a line is its driver. -/
def gdSrc (drive : Line → Fin k) : Source n Line → Source (k + n) X
  | .line l => .cell (Fin.castAdd n (drive l))
  | .cell u => .cell (Fin.natAdd k u)

theorem castAdd_ne_natAdd (a : Fin k) (b : Fin n) : Fin.castAdd n a ≠ Fin.natAdd k b := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- **The composite network.** -/
def front (F : Net k FP X) (N : Net n Port Line) (drive : Line → Fin k) (gb : Fin k) :
    Net (k + n) (CPort FP Port n) X where
  owner
    | .fr q => Fin.castAdd n (F.owner q)
    | .gd p => Fin.natAdd k (N.owner p)
    | .gb c => Fin.natAdd k c
  src
    | .fr q => frSrc (F.src q)
    | .gd p => gdSrc drive (N.src p)
    | .gb _ => .cell (Fin.castAdd n gb)
  acyclic := by
    intro p u h
    cases p with
    | fr q =>
      cases hs : F.src q with
      | line x => simp [hs, frSrc] at h
      | cell u' =>
        simp only [hs, frSrc, Source.cell.injEq] at h
        subst h
        have := F.acyclic q u' hs
        simp only [Fin.lt_def, Fin.val_castAdd] at this ⊢; exact this
    | gd p =>
      cases hs : N.src p with
      | line l =>
        simp only [hs, gdSrc, Source.cell.injEq] at h
        subst h
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
      | cell u' =>
        simp only [hs, gdSrc, Source.cell.injEq] at h
        subst h
        have := N.acyclic p u' hs
        simp only [Fin.lt_def, Fin.val_natAdd] at this ⊢; omega
    | gb c =>
      simp only [Source.cell.injEq] at h
      subst h
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  threshold := Fin.addCases F.threshold N.threshold
  cap := N.cap

variable [Fintype FP] [DecidableEq FP] [Fintype Port] [DecidableEq Port] [DecidableEq X]
  [Fintype Line] [DecidableEq Line]
variable {F : Net k FP X} {N : Net n Port Line} {drive : Line → Fin k} {gb : Fin k}

/-- The front-end part of a composite state. -/
def frPart (g : State (CPort FP Port n)) : State FP := fun q => g (.fr q)
/-- The back-end part of a composite state. -/
def gdPart (g : State (CPort FP Port n)) : State Port := fun p => g (.gd p)

variable (F drive) in
/-- The lines of the back end that the front end drives in lesson `L`. -/
def drivenSet (g : State (CPort FP Port n)) (L : Lesson X) : Lesson Line :=
  univ.filter fun l => F.fires (frPart g) L (drive l) = true

theorem front_owner_fr (q : FP) :
    (front F N drive gb).owner (.fr q) = Fin.castAdd n (F.owner q) := rfl

theorem front_src_fr (q : FP) :
    (front F N drive gb).src (.fr q) = frSrc (F.src q) := rfl
theorem front_src_gd (p : Port) :
    (front F N drive gb).src (.gd p) = gdSrc drive (N.src p) := rfl
theorem front_src_gb (c : Fin n) :
    (front F N drive gb).src (.gb c) = .cell (Fin.castAdd n gb) := rfl
theorem front_owner_gd (p : Port) :
    (front F N drive gb).owner (.gd p) = Fin.natAdd k (N.owner p) := rfl
theorem front_owner_gb (c : Fin n) :
    (front F N drive gb).owner (.gb c) = Fin.natAdd k c := rfl

theorem front_threshold_castAdd (c : Fin k) :
    (front F N drive gb).threshold (Fin.castAdd n c) = F.threshold c := by
  simp [front]

theorem front_threshold_natAdd (c : Fin n) :
    (front F N drive gb).threshold (Fin.natAdd k c) = N.threshold c := by
  simp [front]

/-- The embedding of front-end ports. -/
def frEmb : FP ↪ CPort FP Port n := ⟨CPort.fr, fun _ _ h => by cases h; rfl⟩
/-- The embedding of back-end ports. -/
def gdEmb : Port ↪ CPort FP Port n := ⟨CPort.gd, fun _ _ h => by cases h; rfl⟩

private theorem pulsed_fr_of (g : State (CPort FP Port n)) (L : Lesson X) (c : Fin k)
    (ih : ∀ u : Fin k, u < c →
      (front F N drive gb).fires g L (Fin.castAdd n u) = F.fires (frPart g) L u) :
    (front F N drive gb).pulsed g L (Fin.castAdd n c) =
      (F.pulsed (frPart g) L c).map frEmb := by
  ext p
  cases p with
  | fr q =>
    rw [mem_pulsed]
    refine Iff.trans ?_ (Finset.mem_map' frEmb).symm
    rw [mem_pulsed]
    show Fin.castAdd n (F.owner q) = Fin.castAdd n c ∧ _ ↔ _
    rw [Fin.castAdd_inj]
    constructor
    · rintro ⟨own, act⟩
      refine ⟨own, ?_⟩
      cases hs : F.src q with
      | line x => simpa [frEmb, Function.Embedding.coeFn_mk, front_src_fr, hs, frSrc, srcActive] using act
      | cell u =>
        have lt : u < c := own ▸ F.acyclic q u hs
        simpa [frEmb, Function.Embedding.coeFn_mk, front_src_fr, hs, frSrc, srcActive, ih u lt] using act
    · rintro ⟨own, act⟩
      refine ⟨own, ?_⟩
      cases hs : F.src q with
      | line x => simpa [frEmb, Function.Embedding.coeFn_mk, front_src_fr, hs, frSrc, srcActive] using act
      | cell u =>
        have lt : u < c := own ▸ F.acyclic q u hs
        simpa [frEmb, Function.Embedding.coeFn_mk, front_src_fr, hs, frSrc, srcActive, ih u lt] using act
  | gd p =>
    rw [mem_pulsed, Finset.mem_map]
    simp only [frEmb, reduceCtorEq, and_false, exists_false, iff_false, not_and]
    intro h; exact absurd h.symm (castAdd_ne_natAdd _ _)
  | gb c' =>
    rw [mem_pulsed, Finset.mem_map]
    simp only [frEmb, reduceCtorEq, and_false, exists_false, iff_false, not_and]
    intro h; exact absurd h.symm (castAdd_ne_natAdd _ _)

/-- **The front end runs as `F`.** -/
theorem front_fires_fr (g : State (CPort FP Port n)) (L : Lesson X) :
    ∀ c : Fin k, (front F N drive gb).fires g L (Fin.castAdd n c) = F.fires (frPart g) L c := by
  intro c
  obtain ⟨j, hc⟩ : ∃ j, c.val = j := ⟨_, rfl⟩
  induction j using Nat.strong_induction_on generalizing c
  rename_i j ih
  have hp := pulsed_fr_of (F := F) (N := N) (drive := drive) (gb := gb) g L c
    (fun u lt => ih u.val (hc ▸ lt) u rfl)
  rw [Bool.eq_iff_iff, fires_iff, fires_iff, hp, front_threshold_castAdd, Finset.sum_map,
    Finset.map_nonempty]
  rfl

theorem front_pulsed_fr (g : State (CPort FP Port n)) (L : Lesson X) (c : Fin k) :
    (front F N drive gb).pulsed g L (Fin.castAdd n c) = (F.pulsed (frPart g) L c).map frEmb :=
  pulsed_fr_of g L c fun u _ => front_fires_fr g L u

theorem front_step_fr (hcap : F.cap = N.cap) (g : State (CPort FP Port n)) (L : Lesson X)
    (q : FP) : (front F N drive gb).step g L (.fr q) = F.step (frPart g) L q := by
  unfold step
  rw [front_owner_fr, front_pulsed_fr, front_fires_fr]
  have : (CPort.fr q : CPort FP Port n) ∈ (F.pulsed (frPart g) L (F.owner q)).map frEmb ↔
      q ∈ F.pulsed (frPart g) L (F.owner q) := Finset.mem_map' frEmb
  simp only [this]
  rw [hcap]
  rfl

private theorem pulsed_gd_of (g : State (CPort FP Port n)) (L : Lesson X)
    (hg : F.fires (frPart g) L gb = false) (c : Fin n)
    (ih : ∀ u : Fin n, u < c →
      (front F N drive gb).fires g L (Fin.natAdd k u) =
        N.fires (gdPart g) (drivenSet F drive g L) u) :
    (front F N drive gb).pulsed g L (Fin.natAdd k c) =
      (N.pulsed (gdPart g) (drivenSet F drive g L) c).map gdEmb := by
  ext p
  cases p with
  | fr q =>
    rw [mem_pulsed, Finset.mem_map]
    simp only [gdEmb, reduceCtorEq, and_false, exists_false, iff_false, not_and]
    intro h; exact absurd h (castAdd_ne_natAdd _ _)
  | gd p =>
    rw [mem_pulsed]
    refine Iff.trans ?_ (Finset.mem_map' gdEmb).symm
    rw [mem_pulsed]
    show Fin.natAdd k (N.owner p) = Fin.natAdd k c ∧ _ ↔ _
    rw [Fin.natAdd_inj]
    constructor
    · rintro ⟨own, act⟩
      refine ⟨own, ?_⟩
      cases hs : N.src p with
      | line l =>
        simpa [gdEmb, Function.Embedding.coeFn_mk, front_src_gd, hs, gdSrc, srcActive, front_fires_fr, drivenSet] using act
      | cell u =>
        have lt : u < c := own ▸ N.acyclic p u hs
        simpa [gdEmb, Function.Embedding.coeFn_mk, front_src_gd, hs, gdSrc, srcActive, ih u lt] using act
    · rintro ⟨own, act⟩
      refine ⟨own, ?_⟩
      cases hs : N.src p with
      | line l =>
        simpa [gdEmb, Function.Embedding.coeFn_mk, front_src_gd, hs, gdSrc, srcActive, front_fires_fr, drivenSet] using act
      | cell u =>
        have lt : u < c := own ▸ N.acyclic p u hs
        simpa [gdEmb, Function.Embedding.coeFn_mk, front_src_gd, hs, gdSrc, srcActive, ih u lt] using act
  | gb c' =>
    rw [mem_pulsed, Finset.mem_map]
    simp only [gdEmb, reduceCtorEq, and_false, exists_false, iff_false, not_and]
    intro _ act
    simp [front_src_gb, srcActive, front_fires_fr, hg] at act

/-- **When the garble cell is silent, the back end runs as `N`** on the driven lines. -/
theorem front_fires_gd (g : State (CPort FP Port n)) (L : Lesson X)
    (hg : F.fires (frPart g) L gb = false) :
    ∀ c : Fin n, (front F N drive gb).fires g L (Fin.natAdd k c) =
      N.fires (gdPart g) (drivenSet F drive g L) c := by
  intro c
  obtain ⟨j, hc⟩ : ∃ j, c.val = j := ⟨_, rfl⟩
  induction j using Nat.strong_induction_on generalizing c
  rename_i j ih
  have hp := pulsed_gd_of (F := F) (N := N) (drive := drive) (gb := gb) g L hg c
    (fun u lt => ih u.val (hc ▸ lt) u rfl)
  rw [Bool.eq_iff_iff, fires_iff, fires_iff, hp, front_threshold_natAdd, Finset.sum_map,
    Finset.map_nonempty]
  rfl

theorem front_step_gd (g : State (CPort FP Port n)) (L : Lesson X)
    (hg : F.fires (frPart g) L gb = false) (p : Port) :
    (front F N drive gb).step g L (.gd p) = N.step (gdPart g) (drivenSet F drive g L) p := by
  have hp := pulsed_gd_of (F := F) (N := N) (drive := drive) (gb := gb) g L hg (N.owner p)
    (fun u _ => front_fires_gd g L hg u)
  unfold step
  show (if CPort.gd p ∈ (front F N drive gb).pulsed g L (Fin.natAdd k (N.owner p)) ∧
      (front F N drive gb).fires g L (Fin.natAdd k (N.owner p)) = false ∧ g (.gd p) < N.cap
    then _ else _) = _
  rw [hp, front_fires_gd g L hg]
  have : (CPort.gd p : CPort FP Port n) ∈
      (N.pulsed (gdPart g) (drivenSet F drive g L) (N.owner p)).map gdEmb ↔
      p ∈ N.pulsed (gdPart g) (drivenSet F drive g L) (N.owner p) := Finset.mem_map' gdEmb
  simp only [this]
  rfl

/-- **When the garble cell fires, every back-end cell fires**, provided each garble port holds
at least the threshold of its cell. -/
theorem front_fires_gd_garble (g : State (CPort FP Port n)) (L : Lesson X)
    (hg : F.fires (frPart g) L gb = true) (hth : ∀ c, N.threshold c ≤ g (.gb c)) (c : Fin n) :
    (front F N drive gb).fires g L (Fin.natAdd k c) = true := by
  have mem : (CPort.gb c : CPort FP Port n) ∈ (front F N drive gb).pulsed g L (Fin.natAdd k c) := by
    rw [mem_pulsed]
    refine ⟨rfl, ?_⟩
    simp [front_src_gb, srcActive, front_fires_fr, hg]
  rw [fires_iff, front_threshold_natAdd]
  exact ⟨⟨_, mem⟩, le_trans (hth c) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) mem)⟩

theorem front_step_gd_garble (g : State (CPort FP Port n)) (L : Lesson X)
    (hg : F.fires (frPart g) L gb = true) (hth : ∀ c, N.threshold c ≤ g (.gb c)) (p : Port) :
    (front F N drive gb).step g L (.gd p) = g (.gd p) :=
  step_fires (front_fires_gd_garble g L hg hth (N.owner p))

/-- **Garble ports are never written.** -/
theorem front_step_gb (g : State (CPort FP Port n)) (L : Lesson X)
    (hth : ∀ c, N.threshold c ≤ g (.gb c)) (c : Fin n) :
    (front F N drive gb).step g L (.gb c) = g (.gb c) := by
  cases hg : F.fires (frPart g) L gb with
  | true => exact step_fires (front_fires_gd_garble g L hg hth c)
  | false =>
    apply step_inactive
    simp [front_src_gb, srcActive, front_fires_fr, hg]

end Compose

end Net

end OrderNecessity

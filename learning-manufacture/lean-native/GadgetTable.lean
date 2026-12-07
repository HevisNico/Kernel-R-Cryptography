import NativeGadgetScaffold

/-! # The per-cell table of the native gadget (formalised)

`NativeGadget.lean` analyses the runs of `NativeGold.net P S` along **admissible** histories
(`final_pre`, `step_E`, `run_mid`, `run_out`). This file turns that analysis into the per-cell
table of (local state, pulsed set) pairs that occur, which `M3/results.md` §4 worked out by hand.

* `AdmPair P S g L`: `g` is the state after an admissible prefix `u` and `L` is the lesson that
  comes next (`u ++ [l]` admissible). These are the only pairs at which the native gadget is
  ever presented a lesson by an admissible history.
* `phase`: every such pair is in one of three phases: `pre S cnt x` followed by a pair lesson, or
  by `E` once every pair has been presented twice; `mid ω z` or `out ω (P∘z)` followed by any
  lesson of the curriculum.
* The table, per cell type (`θ = 0` cells need none: they match for every state and lesson):
  - `race_table`: the pulsed set of the race cell `R(i,v)` (ports `rL, rC, rW`) is `{rL,rC}`,
    `{rC}`, `{rL,rW}`, `{rW}` or empty, for **every** lesson of the curriculum (any state);
  - `det_table`: at the detector `D(j,y)` (ports `dP, dQ`), `dQ = 1`, or `dP = 0` and `dP` is not
    pulsed (the pulsed set is `∅` or `{dQ}` at `dP = 0`);
  - `read_table`: at the readout `O(j)` (ports `oZ(j,true), oZ(j,false), oE`), a pulsed guard `oE`
    at `0` comes with no `oZ` pulsed and both `oZ` at `0`; and both `oZ` pulsed without the
    guard comes with one `oZ` at `1`;
  - `final_le_one`: all counts are `≤ 1`.
* `slot`, `slot_inj`: the relabelling of each cell's ports into M2's `Port = Fin 3`.

The excluded pairs are exactly those at which a native cell with `e^dose < 2` cannot follow the
`Net`: `{dP, dQ}` at `(0,0)` (detector) and `{oE, oZ…}` at `oE = 0` or `{oZT, oZF}` at `(0,0)`
(readout). `M2CellMatch` over **all** `Net.Reach` states includes `{dP,dQ}` at `(0,0)` (after one
pair lesson and `E`, a non-admissible order), which is why the bridge (`NativeGadgetM2.lean`)
works on `AdmPair`. -/

namespace OrderNecessity
namespace NativeGold

open Finset Net

set_option linter.unusedSectionVars false

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-! ## Admissible pairs and phases -/

theorem admissible_prefix {u v : List (Lsn n)} (h : Admissible (u ++ v)) : Admissible u :=
  ⟨fun u' w e i => h.1 u' (w ++ v) (by rw [e]; simp) i,
    fun u' w e => h.2.1 u' (w ++ v) (by rw [e]; simp),
    fun u' w e => h.2.2 u' (w ++ v) (by rw [e]; simp)⟩

variable (P S) in
/-- `(g, L)` is presented by an admissible history: `g` is reached by an admissible prefix `u`,
and `L` is the next lesson. -/
def AdmPair (g : State (Port n m)) (L : Lesson (Line n)) : Prop :=
  ∃ u l, Admissible (u ++ [l]) ∧ g = final P S u ∧ L = Lsn.lesson l

variable (P S) in
/-- The three phases of an admissible run, with the lessons that may follow. -/
def PhaseOK (g : State (Port n m)) (L : Lesson (Line n)) : Prop :=
  (∃ cnt x, g = pre S cnt x ∧ ((∃ i v, L = pairL i v) ∨ (L = lessonE ∧ ∀ i, 2 ≤ cnt i))) ∨
  (∃ ω z, g = mid ω z ∧ ∃ l : Lsn n, L = l.lesson) ∨
  (∃ ω, ∃ z : Fin m → Fin 5 → Bool, g = out ω (fun j => P j (z j)) ∧ ∃ l : Lsn n, L = l.lesson)

/-- **Every admissible pair is in a phase.** -/
theorem phase {g : State (Port n m)} {L : Lesson (Line n)} (h : AdmPair P S g L) :
    PhaseOK P S g L := by
  obtain ⟨u, l, adm, rfl, rfl⟩ := h
  by_cases hE : Lsn.E ∈ u
  · obtain ⟨u1, w, rfl, hu1⟩ := split_first Lsn.E hE
    have adm' : Admissible (u1 ++ Lsn.E :: (w ++ [l])) := by simpa using adm
    have h2 := adm'.1 u1 _ rfl
    have hR1 : Lsn.R ∉ u1 := by
      intro hm
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.R hm
      exact hu1 (List.mem_append_left _ (adm'.2.1 u' (w' ++ Lsn.E :: (w ++ [l])) (by simp)))
    have hF1 : Lsn.F ∉ u1 := by
      intro hm
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.F hm
      exact hu1 (List.mem_append_left _ (adm'.2.2 u' (w' ++ Lsn.E :: (w ++ [l])) (by simp)))
    have e1 := final_pre (P := P) (S := S) u1 hu1 hR1 hF1
    have e2 : final P S (u1 ++ Lsn.E :: w) =
        w.foldl (fun g l => (net P S).step g l.lesson)
          (mid (fun i v => decide (xOf u1 i ≠ v)) (fun j k => xOf u1 (S j k))) := by
      unfold final at e1 ⊢
      rw [List.foldl_append, e1, List.foldl_cons]
      change List.foldl (fun g l => (net P S).step g l.lesson)
        ((net P S).step (pre S (fun i => count i u1) (xOf u1)) lessonE) w = _
      rw [step_E _ _ h2]
    rw [e2, run_mid]
    right
    by_cases hRw : Lsn.R ∈ w
    · simp only [hRw, ↓reduceIte]; exact Or.inr ⟨_, _, rfl, l, rfl⟩
    · simp only [hRw, ↓reduceIte]; exact Or.inl ⟨_, _, rfl, l, rfl⟩
  · have hR : Lsn.R ∉ u := fun hm => by
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.R hm
      exact hE (List.mem_append_left _ (adm.2.1 u' (w' ++ [l]) (by simp)))
    have hF : Lsn.F ∉ u := fun hm => by
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.F hm
      exact hE (List.mem_append_left _ (adm.2.2 u' (w' ++ [l]) (by simp)))
    left
    refine ⟨_, _, final_pre u hE hR hF, ?_⟩
    cases l with
    | pair i v => exact Or.inl ⟨i, v, rfl⟩
    | E => exact Or.inr ⟨rfl, adm.1 u [] rfl⟩
    | R => exact absurd (adm.2.1 u [] rfl) hE
    | F => exact absurd (adm.2.2 u [] rfl) hE

/-- Every lesson of an admissible pair is in the curriculum. -/
theorem admPair_lesson {g : State (Port n m)} {L : Lesson (Line n)} (h : AdmPair P S g L) :
    L ∈ curriculum n := by
  obtain ⟨u, l, -, -, rfl⟩ := h
  exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩

/-- The state of an admissible pair is `Net`-reachable over the curriculum. -/
theorem reach_final (u : List (Lsn n)) : (net P S).Reach (curriculum n) (final P S u) := by
  unfold final
  suffices ∀ (u : List (Lsn n)) g, (net P S).Reach (curriculum n) g →
      (net P S).Reach (curriculum n) (u.foldl (fun g l => (net P S).step g l.lesson) g) from
    this u _ .zero
  intro u
  induction u with
  | nil => exact fun _ h => h
  | cons l t ih =>
    intro g hg
    exact ih _ (.step hg (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))

/-- All counts stay `≤ 1` (the uniform cap). -/
theorem final_le_one (u : List (Lsn n)) (p : Port n m) : final P S u p ≤ 1 := by
  unfold final
  suffices ∀ (u : List (Lsn n)) (g : State (Port n m)), (∀ p, g p ≤ 1) →
      ∀ p, u.foldl (fun g l => (net P S).step g l.lesson) g p ≤ 1 from
    this u _ (fun _ => Nat.zero_le _) p
  intro u
  induction u with
  | nil => exact fun _ h => h
  | cons l t ih =>
    intro g hg
    exact ih _ (Net.step_le_cap (N := net P S) hg l.lesson)

theorem admPair_le_one {g : State (Port n m)} {L : Lesson (Line n)} (h : AdmPair P S g L)
    (p : Port n m) : g p ≤ 1 := by
  obtain ⟨u, -, -, rfl, -⟩ := h
  exact final_le_one u p

/-! ## The table -/

/-- **Race cell `R(i,v)`.** For every lesson of the curriculum (at every state), the pulsed set
`(rL, rC, rW)` is `{rL,rC}`, `{rC}`, `{rL,rW}`, `{rW}` or empty. -/
theorem race_table (l : Lsn n) (i : Fin n) (v : Bool) :
    (lit i v ∈ l.lesson ∧ Line.c i ∈ l.lesson ∧ Line.w ∉ l.lesson) ∨
    (lit i v ∉ l.lesson ∧ Line.c i ∈ l.lesson ∧ Line.w ∉ l.lesson) ∨
    (lit i v ∈ l.lesson ∧ Line.c i ∉ l.lesson ∧ Line.w ∈ l.lesson) ∨
    (lit i v ∉ l.lesson ∧ Line.c i ∉ l.lesson ∧ Line.w ∈ l.lesson) ∨
    (lit i v ∉ l.lesson ∧ Line.c i ∉ l.lesson ∧ Line.w ∉ l.lesson) := by
  cases l with
  | pair i0 v0 =>
    by_cases hi : i = i0 <;> by_cases hv : v = v0 <;> simp [Lsn.lesson, hi, hv]
  | E => simp [Lsn.lesson]
  | R => simp [Lsn.lesson]
  | F => simp [Lsn.lesson]

/-- **Detector `D(j,y)`.** At every admissible pair: `dQ = 1`, or `dP = 0` and `dP` is not
pulsed (`d ∉ L`). -/
theorem det_table {g : State (Port n m)} {L : Lesson (Line n)} (h : AdmPair P S g L)
    (j : Fin m) (y : Fin 32) :
    g (.dQ j y) = 1 ∨ (g (.dP j y) = 0 ∧ Line.d ∉ L) := by
  rcases phase h with ⟨cnt, x, rfl, ⟨i, v, rfl⟩ | ⟨rfl, h2⟩⟩ | ⟨ω, z, rfl, -⟩ | ⟨ω, z, rfl, -⟩
  · exact Or.inr ⟨rfl, d_mem_pair⟩
  · have hq : ∃ k, 2 ≤ cnt (S j k) := ⟨0, h2 _⟩
    left; simp [pre, hq]
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- In `pre`, with a pair lesson and the guard of `O(j)` at `0`, no tree root of output `j`
fires. -/
theorem fires_root_pre_off (cnt : Fin n → ℕ) (x : Fin n → Bool) (i0 : Fin n) (v0 : Bool)
    (j : Fin m) (v : Bool) (h0 : (pre S cnt x : State (Port n m)) (.oE j) = 0) :
    (net P S).fires (pre S cnt x) (pairL i0 v0) (Kind.t j v 0).idx = false := by
  rw [Bool.eq_false_iff]
  intro hf
  obtain ⟨y, -, hd⟩ := (fires_root _ _ j v).1 hf
  rw [fires_d_pre] at hd
  simp only [decide_eq_true_eq] at hd
  have hs : ∃ i, 1 ≤ cnt i := ⟨i0, hd.1.2⟩
  simp [pre, hs] at h0

/-- In `mid` under `R`, the root of tree `(j, v)` fires iff `v = P_j(z_j)`. -/
theorem fires_root_mid_R (ω : Fin n → Bool → Bool) (z : Fin m → Fin 5 → Bool) (j : Fin m)
    (v : Bool) :
    (net P S).fires (mid ω z) lessonR (Kind.t j v 0).idx = decide (P j (z j) = v) := by
  have hd : ∀ y, (net P S).fires (mid ω z) lessonR (Kind.d j y).idx = decide (dec y = z j) := by
    intro y
    rw [Bool.eq_iff_iff, fires_d, fires_U_R, decide_eq_true_iff]
    by_cases hv : dec y = z j <;> simp [mid, hv]
  rw [Bool.eq_iff_iff, fires_root, decide_eq_true_iff]
  simp only [hd, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl, e⟩; rw [e]
  · rintro rfl
    obtain ⟨y, hy⟩ := dec_surj (z j)
    exact ⟨y, by rw [hy], hy⟩

/-- **Readout `O(j)`.** At every admissible pair: (A) a pulsed guard at `0` comes with no `oZ`
pulsed and both `oZ` at `0`; (B) both `oZ` pulsed without the guard comes with one `oZ` at
`1`. -/
theorem read_table {g : State (Port n m)} {L : Lesson (Line n)} (h : AdmPair P S g L)
    (j : Fin m) :
    (Line.e ∈ L → g (.oE j) = 0 →
      (net P S).fires g L (Kind.t j true 0).idx = false ∧
      (net P S).fires g L (Kind.t j false 0).idx = false ∧
      g (.oZ j true) = 0 ∧ g (.oZ j false) = 0) ∧
    ((net P S).fires g L (Kind.t j true 0).idx = true →
      (net P S).fires g L (Kind.t j false 0).idx = true → Line.e ∉ L →
      g (.oZ j true) = 1 ∨ g (.oZ j false) = 1) := by
  rcases phase h with ⟨cnt, x, rfl, ⟨i, v, rfl⟩ | ⟨rfl, h2⟩⟩ | ⟨ω, z, rfl, l, rfl⟩ |
      ⟨ω, z, rfl, l, rfl⟩
  · exact ⟨fun _ h0 => ⟨fires_root_pre_off cnt x i v j true h0,
      fires_root_pre_off cnt x i v j false h0, rfl, rfl⟩, fun _ _ he => absurd e_mem_pair he⟩
  · refine ⟨fun _ h0 => ?_, fun _ _ he => absurd e_mem_E he⟩
    have hs : ∃ i, 1 ≤ cnt i := ⟨S j 0, by have := h2 (S j 0); omega⟩
    simp [pre, hs] at h0
  · refine ⟨fun _ h0 => absurd h0 (by simp [mid]), fun ht hf he => ?_⟩
    cases l with
    | pair i v => exact absurd e_mem_pair he
    | E => exact absurd e_mem_E he
    | F => exact absurd e_mem_F he
    | R =>
      change (net P S).fires (mid ω z) lessonR _ = true at ht hf
      rw [fires_root_mid_R] at ht hf
      simp only [decide_eq_true_eq] at ht hf
      rw [ht] at hf; exact absurd hf (by decide)
  · refine ⟨fun _ h0 => absurd h0 (by simp [out]), fun _ _ _ => ?_⟩
    cases hp : P j (z j)
    · right; simp [out, hp]
    · left; simp [out, hp]

/-! ## Relabelling each cell's ports into `Fin 3` -/

/-- The native port slot of each gadget port. Race `rL, rC, rW ↦ 0, 1, 2`; `U'` ports `k`;
`U` ports `0, 1` and `ubU ↦ 2`; detector `dP, dQ ↦ 0, 1`; tree `tC b ↦ bit b`,
`zM y ↦ y mod 2`; readout `oZ true, oZ false, oE ↦ 0, 1, 2`. -/
def slot : Port n m → Fin 3
  | .rL _ _ => 0
  | .rC _ _ => 1
  | .rW _ _ => 2
  | .uaP _ _ k => ⟨k.val, by omega⟩
  | .ubP _ _ k => ⟨k.val, by omega⟩
  | .ubU _ _ => 2
  | .dP _ _ => 0
  | .dQ _ _ => 1
  | .tC _ _ _ b => ⟨bit b, by have := bit_le b; omega⟩
  | .zM _ y => ⟨y.val % 2, by omega⟩
  | .oZ _ v => if v then 0 else 1
  | .oE _ => 2

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **Slots are injective on every cell.** -/
theorem slot_inj {p q : Port n m} (ho : p.kind P = q.kind P) (hs : slot p = slot q) : p = q := by
  rcases p with ⟨i, v⟩ | ⟨i, v⟩ | ⟨i, v⟩ | ⟨j, y, k⟩ | ⟨j, y, k⟩ | ⟨j, y⟩ | ⟨j, y⟩ | ⟨j, y⟩ |
    ⟨j, v, i, b⟩ | ⟨j, y⟩ | ⟨j, v⟩ | j <;>
  rcases q with ⟨i', v'⟩ | ⟨i', v'⟩ | ⟨i', v'⟩ | ⟨j', y', k'⟩ | ⟨j', y', k'⟩ | ⟨j', y'⟩ |
    ⟨j', y'⟩ | ⟨j', y'⟩ | ⟨j', v', i', b'⟩ | ⟨j', y'⟩ | ⟨j', v'⟩ | j' <;>
  simp_all [Port.kind, slot, Fin.ext_iff]
  all_goals
    try have := k.isLt
    try have := k'.isLt
    try have := i.isLt
    try have := i'.isLt
    try have := y.isLt
    try have := y'.isLt
  all_goals first
    | omega
    | exact ⟨by simpa [up] using ho.2, by cases b <;> cases b' <;> simp_all [bit]⟩
    | (cases v <;> cases v' <;> simp_all <;> done)
    | (cases b <;> cases b' <;> simp_all [bit, up] <;> omega)
    | (cases b <;> simp_all [bit, up, leafPar] <;> omega)
    | (cases b' <;> simp_all [bit, up, leafPar] <;> omega)
    | (simp_all [leafPar] <;> omega)
    | (cases v <;> simp_all)
    | (cases v' <;> simp_all)

end NativeGold
end OrderNecessity

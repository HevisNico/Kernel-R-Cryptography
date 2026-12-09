import OrderDegeneracy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Guarded learning laws on one cell: parameter reductions and the order-free cells

A *law* on one cell has a threshold `t`, a cap `C`, a dose `d` and a guard. A state is
`g : α → ℕ`; a lesson is a `Finset α`; one pass presents every lesson of the curriculum once, in
some order. A lesson `T` writes iff its guard holds:

* `sum`  : `∑_{p ∈ T} g p < t` and some port of `T` is below `C` (the rule of `OrderDegeneracy`);
* `max`  : every port of `T` is below `t`, and some port of `T` is below `C` (per-port guard);
* `veto` : `T` is nonempty and every port of `T` has `g p + d ≤ C` (all-or-none);
* `none` : some port of `T` is below `C` (unguarded).

A write adds `d` to every port of `T`, capped at `C`. `Finals L c` is the set of final states over
all orders of the curriculum `c`; recovering a past means deciding membership in it.

Main results
1. `finals_sum_dvd`      : for `d ∣ C`, the law `(t, C, d)` is the law `(⌈t/d⌉, C/d, 1)` scaled by `d`.
2. `finals_sum_dose_ge`  : for `d ≥ C ≥ 1`, the law `(t, C, d)` is the law `(⌈t/C⌉, 1, 1)` scaled
                           by `C`.
3. `finals_max_eq_veto`  : the max guard with `t ≤ C` (dose 1) is the veto guard at cap `t`.
4. `finals_max_eq_none`  : the max guard with `t > C` is no guard; `finals_veto_one` : the veto
                           guard at cap 1 is the sum guard at `t = C = 1` (exact cover).
5. `finals_none`, `finals_sum_large`, `finals_singletons` : the order-free cells. Without a
   guard, or with the sum guard and `t ≥ kC` (lessons of at most `k` ports), or with lessons of
   at most one port (any law), the final state is unique and is a closed formula of the counts.
6. `finals_sum_one_eq_lived` : the sum guard at dose 1 is the model of `OrderDegeneracy`, so
   `D1.lived_iff` describes its lived set for `t ≤ C`.
7. `thresholdOne_lived_iff` : at `t = 1` (any cap `C ≥ 1`), a state is lived iff it is the
   indicator of a set `W` that every nonempty lesson meets and that the curriculum covers exactly.
   With lessons of at most two ports this is exact cover by edges and singletons, which reduces
   to perfect matching (Edmonds); the matching algorithm is cited, not formalised.
-/

namespace LawDichotomy

open Finset

/-- The guard of a law. -/
inductive Guard where
  | sum
  | max
  | veto
  | none
  deriving DecidableEq

/-- A law on one cell: threshold, cap, dose, guard. -/
structure Law where
  t : ℕ
  C : ℕ
  d : ℕ
  guard : Guard

variable {α : Type*} [DecidableEq α]

/-- The guard condition. -/
def GuardHolds : Guard → ℕ → ℕ → ℕ → (α → ℕ) → Finset α → Prop
  | .sum, t, C, _, g, T => ∑ p ∈ T, g p < t ∧ ∃ p ∈ T, g p < C
  | .max, t, C, _, g, T => (∀ p ∈ T, g p < t) ∧ ∃ p ∈ T, g p < C
  | .veto, _, C, d, g, T => T.Nonempty ∧ ∀ p ∈ T, g p + d ≤ C
  | .none, _, C, _, g, T => ∃ p ∈ T, g p < C

instance instDecGuard (gd : Guard) (t C d : ℕ) (g : α → ℕ) (T : Finset α) :
    Decidable (GuardHolds gd t C d g T) := by
  cases gd <;> unfold GuardHolds <;> infer_instance

/-- Lesson `T` writes at state `g` under law `L`. -/
def Passes (L : Law) (g : α → ℕ) (T : Finset α) : Prop := GuardHolds L.guard L.t L.C L.d g T

instance (L : Law) (g : α → ℕ) (T : Finset α) : Decidable (Passes L g T) :=
  instDecGuard _ _ _ _ _ _

/-- A write: `d` more on every port of `T`, capped at `C`. -/
def write (L : Law) (g : α → ℕ) (T : Finset α) : α → ℕ :=
  fun p => if p ∈ T then min L.C (g p + L.d) else g p

/-- One presentation of lesson `T`. -/
def step (L : Law) (g : α → ℕ) (T : Finset α) : α → ℕ :=
  if Passes L g T then write L g T else g

/-- Present the lessons of `h` in order. -/
def run (L : Law) (g : α → ℕ) (h : List (Finset α)) : α → ℕ := h.foldl (step L) g

/-- The final states over all orders of the curriculum `c`, from the empty state. -/
def Finals (L : Law) (c : Multiset (Finset α)) : Set (α → ℕ) :=
  {g | ∃ h : List (Finset α), (h : Multiset (Finset α)) = c ∧ run L 0 h = g}

theorem run_cons (L : Law) (g : α → ℕ) (T : Finset α) (h : List (Finset α)) :
    run L g (T :: h) = run L (step L g T) h := rfl

theorem step_of_not_mem (L : Law) (g : α → ℕ) (T : Finset α) {p : α} (hp : p ∉ T) :
    step L g T p = g p := by
  unfold step write; split_ifs <;> simp [hp]

/-! ## Simulation -/

/-- A step-by-step simulation of law `L₂` by law `L₁` through `φ`, on an invariant `I` of states
and a class `Q` of lessons. -/
theorem run_sim {L₁ L₂ : Law} (φ : (α → ℕ) → (α → ℕ)) (I : (α → ℕ) → Prop)
    (Q : Finset α → Prop) (hI : ∀ g T, I g → Q T → I (step L₂ g T))
    (hφ : ∀ g T, I g → Q T → step L₁ (φ g) T = φ (step L₂ g T)) :
    ∀ (h : List (Finset α)) (g : α → ℕ), I g → (∀ T ∈ h, Q T) →
      run L₁ (φ g) h = φ (run L₂ g h)
  | [], _, _, _ => rfl
  | T :: h, g, hg, hQ => by
    have hT : Q T := hQ T (List.mem_cons_self ..)
    rw [run_cons, run_cons, hφ g T hg hT]
    exact run_sim φ I Q hI hφ h _ (hI g T hg hT) fun U hU => hQ U (List.mem_cons_of_mem _ hU)

/-- The final states of `L₁` are the images under `φ` of those of `L₂`. -/
theorem finals_sim {L₁ L₂ : Law} (φ : (α → ℕ) → (α → ℕ)) (I : (α → ℕ) → Prop)
    (Q : Finset α → Prop) (hI : ∀ g T, I g → Q T → I (step L₂ g T))
    (hφ : ∀ g T, I g → Q T → step L₁ (φ g) T = φ (step L₂ g T)) (h0 : φ 0 = 0) (hI0 : I 0)
    (c : Multiset (Finset α)) (hc : ∀ T ∈ c, Q T) : Finals L₁ c = φ '' Finals L₂ c := by
  have key : ∀ h : List (Finset α), (h : Multiset (Finset α)) = c → run L₁ 0 h = φ (run L₂ 0 h) :=
    fun h hh => by
      have := run_sim φ I Q hI hφ h 0 hI0 fun T hT => hc T (by rw [← hh]; exact Multiset.mem_coe.2 hT)
      rwa [h0] at this
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨run L₂ 0 h, ⟨h, hh, rfl⟩, (key h hh).symm⟩
  · rintro ⟨g', ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h, hh, key h hh⟩

/-- Two laws with the same step on an invariant have the same final states. -/
theorem finals_congr {L₁ L₂ : Law} (I : (α → ℕ) → Prop) (Q : Finset α → Prop)
    (hI : ∀ g T, I g → Q T → I (step L₂ g T)) (hstep : ∀ g T, I g → Q T → step L₁ g T = step L₂ g T)
    (hI0 : I 0) (c : Multiset (Finset α)) (hc : ∀ T ∈ c, Q T) : Finals L₁ c = Finals L₂ c := by
  rw [finals_sim id I Q hI hstep rfl hI0 c hc, Set.image_id]

/-- States bounded by the cap are an invariant of every law. -/
theorem step_le_cap (L : Law) (g : α → ℕ) (T : Finset α) (hg : ∀ p, g p ≤ L.C) (p : α) :
    step L g T p ≤ L.C := by
  unfold step
  split_ifs
  · unfold write; split_ifs <;> simp_all
  · exact hg p

/-! ## Dose reductions -/

/-- `⌈t/d⌉` as a natural number. -/
def ceilDiv (t d : ℕ) : ℕ := (t + d - 1) / d

theorem lt_ceilDiv {d s t : ℕ} (hd : 0 < d) : s < ceilDiv t d ↔ d * s < t := by
  unfold ceilDiv
  rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hd, add_mul, one_mul, mul_comm]
  generalize d * s = m
  omega

/-- **Dose dividing the cap.** For `0 < d ∣ C`, the law `(t, C, d)` is the law
`(⌈t/d⌉, C/d, 1)` with every state multiplied by `d`. -/
theorem finals_sum_dvd {t C d : ℕ} (hd : 0 < d) (hdC : d ∣ C) (c : Multiset (Finset α)) :
    Finals ⟨t, C, d, .sum⟩ c = (fun g p => d * g p) '' Finals ⟨ceilDiv t d, C / d, 1, .sum⟩ c := by
  obtain ⟨q, rfl⟩ := hdC
  have hq : d * q / d = q := Nat.mul_div_cancel_left q hd
  refine finals_sim _ (fun _ => True) (fun _ => True) (fun _ _ _ _ => trivial) ?_ ?_ trivial c
    (fun _ _ => trivial)
  · intro g T _ _
    have hP : Passes ⟨t, d * q, d, .sum⟩ (fun p => d * g p) T ↔
        Passes ⟨ceilDiv t d, d * q / d, 1, .sum⟩ g T := by
      simp only [Passes, GuardHolds, hq]
      rw [← Finset.mul_sum, lt_ceilDiv hd]
      exact and_congr Iff.rfl (exists_congr fun p => and_congr Iff.rfl
        (Nat.mul_lt_mul_left hd))
    unfold step
    by_cases h : Passes ⟨ceilDiv t d, d * q / d, 1, .sum⟩ g T
    · rw [ite_eq_left (hP.2 h), ite_eq_left h]
      funext p
      unfold write
      simp only [hq]
      split_ifs
      · rw [← Nat.mul_min_mul_left, mul_add, mul_one]
      · rfl
    · rw [ite_eq_right (fun h' => h (hP.1 h')), ite_eq_right h]
  · funext p; simp

/-- With a dose at least the cap, every write saturates: the dose can be lowered to the cap. -/
theorem finals_dose_cap {t C d : ℕ} (hdC : C ≤ d) (gd : Guard) (hgd : gd ≠ .veto)
    (c : Multiset (Finset α)) : Finals ⟨t, C, d, gd⟩ c = Finals ⟨t, C, C, gd⟩ c := by
  refine finals_congr (fun _ => True) (fun _ => True) (fun _ _ _ _ => trivial) ?_ trivial c
    (fun _ _ => trivial)
  intro g T _ _
  have hP : Passes ⟨t, C, d, gd⟩ g T ↔ Passes ⟨t, C, C, gd⟩ g T := by
    cases gd <;> simp_all [Passes, GuardHolds]
  unfold step
  by_cases h : Passes ⟨t, C, C, gd⟩ g T
  · rw [ite_eq_left (hP.2 h), ite_eq_left h]
    funext p; unfold write
    split_ifs
    · simp only; omega
    · rfl
  · rw [ite_eq_right (fun h' => h (hP.1 h')), ite_eq_right h]

/-- **Dose at least the cap.** For `d ≥ C ≥ 1`, the law `(t, C, d)` is the law `(⌈t/C⌉, 1, 1)`
with every state multiplied by `C`. -/
theorem finals_sum_dose_ge {t C d : ℕ} (hC : 0 < C) (hdC : C ≤ d) (c : Multiset (Finset α)) :
    Finals ⟨t, C, d, .sum⟩ c = (fun g p => C * g p) '' Finals ⟨ceilDiv t C, 1, 1, .sum⟩ c := by
  rw [finals_dose_cap hdC .sum (by decide), finals_sum_dvd hC dvd_rfl, Nat.div_self hC]

/-! ## The max guard -/

/-- **Max guard below the cap is a veto.** For `t ≤ C` at dose 1, the max guard is the veto
guard at cap `t` (the threshold of the veto law is irrelevant). -/
theorem finals_max_eq_veto {t C : ℕ} (htC : t ≤ C) (t' : ℕ) (c : Multiset (Finset α)) :
    Finals ⟨t, C, 1, .max⟩ c = Finals ⟨t', t, 1, .veto⟩ c := by
  refine finals_congr (fun _ => True) (fun _ => True) (fun _ _ _ _ => trivial) ?_ trivial c
    (fun _ _ => trivial)
  intro g T _ _
  have hP : Passes ⟨t, C, 1, .max⟩ g T ↔ Passes ⟨t', t, 1, .veto⟩ g T := by
    simp only [Passes, GuardHolds]
    constructor
    · rintro ⟨h1, p, hp, _⟩
      exact ⟨⟨p, hp⟩, fun q hq => h1 q hq⟩
    · rintro ⟨⟨p, hp⟩, h1⟩
      exact ⟨fun q hq => h1 q hq, p, hp, by have := h1 p hp; omega⟩
  unfold step
  by_cases h : Passes ⟨t', t, 1, .veto⟩ g T
  · rw [ite_eq_left (hP.2 h), ite_eq_left h]
    funext p; unfold write
    split_ifs with hp
    · have : g p + 1 ≤ t := h.2 p hp
      show min C (g p + 1) = min t (g p + 1)
      omega
    · rfl
  · rw [ite_eq_right (fun h' => h (hP.1 h')), ite_eq_right h]

/-- **Max guard above the cap is no guard.** For `t > C` (any dose), the max guard never blocks
a lesson that has a port below the cap. -/
theorem finals_max_eq_none {t C d : ℕ} (hCt : C < t) (t' : ℕ) (c : Multiset (Finset α)) :
    Finals ⟨t, C, d, .max⟩ c = Finals ⟨t', C, d, .none⟩ c := by
  refine finals_congr (fun g => ∀ p, g p ≤ C) (fun _ => True)
    (fun g T hg _ => step_le_cap _ g T hg) ?_ (fun _ => Nat.zero_le _) c (fun _ _ => trivial)
  intro g T hg _
  have hP : Passes ⟨t, C, d, .max⟩ g T ↔ Passes ⟨t', C, d, .none⟩ g T := by
    simp only [Passes, GuardHolds]
    exact ⟨fun h => h.2, fun h => ⟨fun q _ => lt_of_le_of_lt (hg q) hCt, h⟩⟩
  unfold step
  rw [if_congr hP rfl rfl]
  rfl

/-- **The veto guard at cap 1 is threshold 1 at cap 1.** A lesson writes iff all its ports are
unset, in both laws; so at cap 1 the veto guard is exact cover (`thresholdOne_lived_iff`). -/
theorem finals_veto_one (t' : ℕ) (c : Multiset (Finset α)) :
    Finals ⟨t', 1, 1, .veto⟩ c = Finals ⟨1, 1, 1, .sum⟩ c := by
  refine finals_congr (fun _ => True) (fun _ => True) (fun _ _ _ _ => trivial) ?_ trivial c
    (fun _ _ => trivial)
  intro g T _ _
  have hP : Passes ⟨t', 1, 1, .veto⟩ g T ↔ Passes ⟨1, 1, 1, .sum⟩ g T := by
    simp only [Passes, GuardHolds]
    constructor
    · rintro ⟨⟨p, hp⟩, h⟩
      refine ⟨?_, p, hp, by have := h p hp; omega⟩
      have : ∑ q ∈ T, g q = 0 := Finset.sum_eq_zero fun q hq => by have := h q hq; omega
      omega
    · rintro ⟨h, p, hp, _⟩
      refine ⟨⟨p, hp⟩, fun q hq => ?_⟩
      have := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hq
      omega
  unfold step write
  rw [if_congr hP rfl rfl]

/-! ## Order-free cells -/

/-- Without a guard, on states below the cap, every presentation is a write (a skipped lesson
has all its ports at the cap, where a write changes nothing). -/
theorem step_none {t C d : ℕ} (g : α → ℕ) (T : Finset α) (hg : ∀ p, g p ≤ C) :
    step ⟨t, C, d, .none⟩ g T = write ⟨t, C, d, .none⟩ g T := by
  unfold step
  split_ifs with h
  · rfl
  · funext p
    unfold write
    split_ifs with hp
    · simp only [Passes, GuardHolds, not_exists, not_and, not_lt] at h
      have h1 := h p hp; have h2 := hg p
      simp only; omega
    · rfl

/-- The closed formula of the unguarded law: `min C (g p + d · #lessons through p)`. -/
theorem run_none {t C d : ℕ} :
    ∀ (h : List (Finset α)) (g : α → ℕ), (∀ p, g p ≤ C) →
      run ⟨t, C, d, .none⟩ g h = fun p => min C (g p + d * D1.cnt (h : Multiset (Finset α)) p)
  | [], g, hg => by
    funext p; simp [run, D1.cnt_zero, Nat.min_eq_right (hg p)]
  | T :: h, g, hg => by
    rw [run_cons, step_none g T hg,
      run_none h _ (fun p => step_none (t := t) g T hg ▸ step_le_cap _ g T hg p)]
    funext p
    rw [← Multiset.cons_coe, D1.cnt_cons]
    unfold write
    simp only
    split_ifs with hp
    · rw [mul_add, mul_one]
      generalize d * D1.cnt (h : Multiset (Finset α)) p = m
      omega
    · simp

/-- **No guard: one final state.** -/
theorem finals_none {t C d : ℕ} (c : Multiset (Finset α)) :
    Finals ⟨t, C, d, .none⟩ c = {fun p => min C (d * D1.cnt c p)} := by
  ext g
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, rfl, rfl⟩
    rw [run_none h 0 (fun _ => Nat.zero_le _)]
    simp
  · rintro rfl
    refine ⟨c.toList, Multiset.coe_toList c, ?_⟩
    rw [run_none _ 0 (fun _ => Nat.zero_le _), Multiset.coe_toList]
    simp

/-- **Large threshold: the sum guard is no guard.** If every lesson has at most `k` ports and
`k C ≤ t`, the sum guard never blocks a lesson that has a port below the cap. -/
theorem finals_sum_large {t C d k : ℕ} (hk : k * C ≤ t) (t' : ℕ) (c : Multiset (Finset α))
    (hc : ∀ T ∈ c, T.card ≤ k) : Finals ⟨t, C, d, .sum⟩ c = Finals ⟨t', C, d, .none⟩ c := by
  refine finals_congr (fun g => ∀ p, g p ≤ C) (fun T => T.card ≤ k)
    (fun g T hg _ => step_le_cap _ g T hg) ?_ (fun _ => Nat.zero_le _) c hc
  intro g T hg hT
  have hP : Passes ⟨t, C, d, .sum⟩ g T ↔ Passes ⟨t', C, d, .none⟩ g T := by
    simp only [Passes, GuardHolds]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨p, hp, hpC⟩ := h
    have : ∑ q ∈ T, g q < ∑ _q ∈ T, C :=
      Finset.sum_lt_sum (fun q _ => hg q) ⟨p, hp, hpC⟩
    rw [Finset.sum_const_nat (fun _ _ => rfl)] at this
    have h2 : T.card * C ≤ k * C := Nat.mul_le_mul_right C hT
    omega
  unfold step
  rw [if_congr hP rfl rfl]
  rfl

/-- **Large threshold: one final state.** -/
theorem finals_sum_large_unique {t C d k : ℕ} (hk : k * C ≤ t) (c : Multiset (Finset α))
    (hc : ∀ T ∈ c, T.card ≤ k) : Finals ⟨t, C, d, .sum⟩ c = {fun p => min C (d * D1.cnt c p)} := by
  rw [finals_sum_large hk 0 c hc, finals_none]

omit [DecidableEq α] in
/-- On a singleton, every guard reads only the state of its port. -/
theorem passes_singleton (L : Law) (g : α → ℕ) (p : α) :
    Passes L g {p} ↔ Passes L (fun _ => g p) {p} := by
  rcases L with ⟨t, C, d, gd⟩
  cases gd <;> simp [Passes, GuardHolds]

/-- The update of a port under its own singleton lesson. -/
def sigma (L : Law) (p : α) (x : ℕ) : ℕ :=
  if Passes L (fun _ => x) {p} then min L.C (x + L.d) else x

theorem step_singleton (L : Law) (g : α → ℕ) (p : α) : step L g {p} p = sigma L p (g p) := by
  unfold step sigma write
  rw [if_congr (passes_singleton L g p) rfl rfl]
  split_ifs <;> simp

/-- With lessons of at most one port, each port evolves alone: its final value is the update of
its singleton iterated once per copy. -/
theorem run_singletons (L : Law) :
    ∀ (h : List (Finset α)) (g : α → ℕ), (∀ T ∈ h, T.card ≤ 1) → ∀ p,
      run L g h p = (sigma L p)^[D1.cnt (h : Multiset (Finset α)) p] (g p)
  | [], g, _, p => by simp [run, D1.cnt_zero]
  | T :: h, g, hT, p => by
    rw [run_cons, run_singletons L h _ (fun U hU => hT U (List.mem_cons_of_mem _ hU)) p,
      ← Multiset.cons_coe, D1.cnt_cons]
    by_cases hp : p ∈ T
    · have hTp : T = {p} := by
        have h1 := hT T (List.mem_cons_self ..)
        exact Finset.eq_singleton_iff_unique_mem.2
          ⟨hp, fun x hx => Finset.card_le_one.1 h1 x hx p hp⟩
      subst hTp
      rw [ite_eq_left (Finset.mem_singleton_self p), Function.iterate_succ_apply, step_singleton]
    · rw [ite_eq_right hp, add_zero, step_of_not_mem L g T hp]

/-- **Lessons of one port: one final state**, for every law. -/
theorem finals_singletons (L : Law) (c : Multiset (Finset α)) (hc : ∀ T ∈ c, T.card ≤ 1) :
    Finals L c = {fun p => (sigma L p)^[D1.cnt c p] 0} := by
  ext g
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, rfl, rfl⟩
    funext p
    exact run_singletons L h 0 (fun T hT => hc T (Multiset.mem_coe.2 hT)) p
  · rintro rfl
    refine ⟨c.toList, Multiset.coe_toList c, ?_⟩
    funext p
    rw [run_singletons L _ 0 (fun T hT => hc T (Multiset.mem_toList.1 hT)) p,
      Multiset.coe_toList]
    rfl

/-- **The order-free cells.** With the sum guard, if every lesson has at most `k` ports and
`t ≥ kC` or `k ≤ 1`, the final state does not depend on the order. -/
theorem orderFree_unique {t C d k : ℕ} (c : Multiset (Finset α)) (hc : ∀ T ∈ c, T.card ≤ k)
    (hk : k * C ≤ t ∨ k ≤ 1) : ∃ F, Finals ⟨t, C, d, .sum⟩ c = {F} := by
  rcases hk with hk | hk
  · exact ⟨_, finals_sum_large_unique hk c hc⟩
  · exact ⟨_, finals_singletons _ c fun T hT => (hc T hT).trans hk⟩

/-! ## Link with `OrderDegeneracy` -/

theorem run_eq_D1 (t C : ℕ) :
    ∀ (h : List (Finset α)) (g : α → ℕ), run ⟨t, C, 1, .sum⟩ g h = (D1.run t C g h).1
  | [], _ => rfl
  | T :: h, g => by
    rw [run_cons, D1.run]
    have hP : Passes ⟨t, C, 1, .sum⟩ g T ↔ D1.Passes t C g T := Iff.rfl
    unfold step
    by_cases h' : D1.Passes t C g T
    · rw [ite_eq_left (hP.2 h'), ite_eq_left h']
      exact run_eq_D1 t C h _
    · rw [ite_eq_right (fun x => h' (hP.1 x)), ite_eq_right h']
      exact run_eq_D1 t C h g

/-- The sum guard at dose 1 is the model of `OrderDegeneracy`: its final states are the lived
states of `D1`, described by `D1.lived_iff` for `t ≤ C`. -/
theorem finals_sum_one_eq_lived (t C : ℕ) (c : Multiset (Finset α)) :
    Finals ⟨t, C, 1, .sum⟩ c = {g | ∃ S, D1.Lived t C c g S} := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨(D1.run t C 0 h).2, h, hh, by rw [run_eq_D1]⟩
  · rintro ⟨S, h, hh, hr⟩
    exact ⟨h, hh, by rw [run_eq_D1, hr]⟩

/-! ## Threshold one: exact cover -/

/-- The indicator state of a set of ports. -/
def ind (W : Finset α) : α → ℕ := fun p => if p ∈ W then 1 else 0

/-- At `t = 1`, every lived state is `0/1`-valued. -/
theorem thresholdOne_le_one {C : ℕ} (hC : 1 ≤ C) {c : Multiset (Finset α)} {g : α → ℕ}
    {S : Multiset (Finset α)} (h : D1.Lived 1 C c g S) (p : α) : g p ≤ 1 := by
  obtain ⟨-, -, rfl, -, hD⟩ := (D1.lived_iff hC c g S).1 h
  exact (D1.degenerate_one_iff S).1 hD p

/-- **Threshold one is exact cover.** At `t = 1` and any cap `C ≥ 1`, the indicator of `W` is a
lived state iff every nonempty lesson of the curriculum meets `W` and some sub-family of nonempty
lessons covers every port of `W` exactly once and nothing else. -/
theorem thresholdOne_lived_iff {C : ℕ} (hC : 1 ≤ C) (c : Multiset (Finset α)) (W : Finset α) :
    (∃ S, D1.Lived 1 C c (ind W) S) ↔
      (∀ T ∈ c, T.Nonempty → (T ∩ W).Nonempty) ∧
        ∃ S ≤ c, (∀ T ∈ S, T.Nonempty) ∧ D1.cnt S = ind W := by
  constructor
  · rintro ⟨S, hL⟩
    obtain ⟨hSc, hne, hg, hb, hD⟩ := (D1.lived_iff hC c _ S).1 hL
    refine ⟨fun T hT hTne => ?_, S, hSc, hne, hg.symm⟩
    by_contra hdis
    rw [Finset.not_nonempty_iff_eq_empty] at hdis
    have hz : ∀ p ∈ T, ind W p = 0 := by
      intro p hp
      have : p ∉ W := fun hw => by
        have : p ∈ T ∩ W := Finset.mem_inter.2 ⟨hp, hw⟩
        rw [hdis] at this; simp at this
      simp [ind, this]
    have hpass : D1.Passes 1 C (ind W) T := by
      obtain ⟨p, hp⟩ := hTne
      refine ⟨?_, p, hp, by rw [hz p hp]; omega⟩
      unfold D1.load; rw [Finset.sum_eq_zero hz]; omega
    by_cases hTS : T ∈ S
    · -- a writer lies inside `W`, so it meets `W`
      obtain ⟨p, hp⟩ := hTne
      have : D1.cnt S p ≥ 1 := by
        unfold D1.cnt
        exact Multiset.card_pos_iff_exists_mem.2 ⟨T, Multiset.mem_filter.2 ⟨hTS, hp⟩⟩
      rw [hg] at hz
      have := hz p hp
      omega
    · exact hb T (by
        rw [Multiset.mem_sub, Multiset.count_eq_zero.2 hTS]
        exact Multiset.count_pos.2 hT) hpass
  · rintro ⟨hmeet, S, hSc, hne, hcnt⟩
    refine ⟨S, (D1.lived_iff hC c _ S).2 ⟨hSc, hne, hcnt.symm, ?_, ?_⟩⟩
    · intro T hT hP
      have hTc : T ∈ c := Multiset.mem_of_le (Multiset.sub_le_self _ _) hT
      obtain ⟨p, hp, -⟩ := hP.2
      obtain ⟨q, hq⟩ := hmeet T hTc ⟨p, hp⟩
      have h1 := hP.1
      have h2 := D1.le_load (g := ind W) (Finset.mem_inter.1 hq).1
      simp [ind, (Finset.mem_inter.1 hq).2] at h2
      omega
    · rw [D1.degenerate_one_iff]
      intro p; rw [hcnt]; unfold ind; split_ifs <;> omega

end LawDichotomy

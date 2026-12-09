import OwnerCheck
import HingeSGD
import ForgerySIS

/-! # The zero-port check: split counters, completeness, single pass

**1. Split counters for signed learners.** Hinge SGD and the perceptron with labels `±1` and
binary features add a fixed update vector `±η·1_x` per update. Their weights `w = η (P − N)` can
fall back to 0, so a zero weight proves nothing. Keeping the two counters
`P` (sum of the positive-label updates) and `N` (sum of the negative-label updates) restores
irreversibility: both counters never decrease.
* `crun_mono`, `crun_writer_ports`: in a run of minibatches with **any** guard (any function of the
  counters, hence of the weights), mixed with direct writes that only raise counters, both
  counters never decrease, and an example that updated leaves every one of its features at 1 or
  more in the counter of its label.
* `counter_zero_port`: if some feature of `x` reads 0 in the counter of `x`'s label, `x` never
  updated, for every order, every batching and every continuation.
* `hrun_counters`, `prun_counters`: hinge SGD (batch size 1, any learning rate) and the perceptron
  (any threshold) are exactly `w = η (P − N)` and `w = P − N` of such a counter run.
* `hinge_weight_zero_unsound`, `perceptron_weight_zero_unsound`: the same zero test on `w` is
  unsound: with one feature, a positive then a negative example both update and leave `w = 0`.

**2. Completeness for the position that reads only the ports of `T`** (model of
`OrderDegeneracy.lean`, threshold `t`, cap `C ≥ 1`, every curriculum that contains `T` possible).
* `run_le_threshold`: a port never exceeds `t` (nor `C`, `run_le_cap`).
* `zero_port_complete`: if every port of `T` reads a value in `[1, min t C]`, some history that
  contains `T` writes `T` and produces exactly these readings on the ports of `T`.
* `zero_port_exact`: hence, for readings that can occur, "`T` certainly not written" holds iff some
  port of `T` reads 0. The zero-port check is complete for this position, not only sound.

**3. Single pass over a committed order.** If each example is presented at most once, it updates
0 or 1 times, whatever the guard (`single_pass_nodup`, `run_single_pass_nodup`); the final weights
are the initial weights plus the sum of the update vectors over a **set** of examples
(`single_pass_weights`); and a forgery under a committed order is a 0/1 subset relation
`∑_{i ∈ S} u i = ∑_{i ∈ S'} u i` with the forgotten example in `S` and not in `S'`
(`committed_forgery_subset`).
-/

namespace D1

/-! ## 1. Split counters -/

section Counters

variable {α : Type*} [DecidableEq α]

/-- Split counters: `c true p` is `P_p`, the number of positive-label updates through feature `p`;
`c false p` is `N_p`, the same for negative labels. -/
abbrev Counters (α : Type*) := Bool → α → ℕ

/-- The examples of a batch selected by the guard at the counters `c`. -/
def csel (guard : Counters α → Finset α × Bool → Bool) (c : Counters α)
    (B : Multiset (Finset α × Bool)) : Multiset (Finset α × Bool) :=
  B.filter fun e => guard c e = true

/-- Every selected example adds one to each of its features, in the counter of its label. -/
def cbump (c : Counters α) (S : Multiset (Finset α × Bool)) : Counters α :=
  fun y p => c y p + (S.filter fun e => e.2 = y ∧ p ∈ e.1).card

/-- A step of a life: a minibatch through the learning rule, or a direct write that adds `δ`
to the counters (it can only raise them). -/
inductive CStep (α : Type*)
  | learn : Multiset (Finset α × Bool) → CStep α
  | raise : Counters α → CStep α

/-- Run a life: final counters and the multiset of updates. -/
def crun (guard : Counters α → Finset α × Bool → Bool) :
    Counters α → List (CStep α) → Counters α × Multiset (Finset α × Bool)
  | c, [] => (c, 0)
  | c, CStep.learn B :: h =>
    ((crun guard (cbump c (csel guard c B)) h).1,
      csel guard c B + (crun guard (cbump c (csel guard c B)) h).2)
  | c, CStep.raise δ :: h => crun guard (fun y p => c y p + δ y p) h

/-- **Both counters never decrease.** -/
theorem crun_mono (guard : Counters α → Finset α × Bool → Bool) :
    ∀ (c : Counters α) (h : List (CStep α)) (y : Bool) (p : α), c y p ≤ (crun guard c h).1 y p
  | c, [], y, p => le_rfl
  | c, CStep.learn B :: h, y, p => by
    rw [crun]
    exact le_trans (Nat.le_add_right (c y p) _) (crun_mono guard (cbump c (csel guard c B)) h y p)
  | c, CStep.raise δ :: h, y, p => by
    rw [crun]
    exact le_trans (Nat.le_add_right (c y p) _) (crun_mono guard (fun y p => c y p + δ y p) h y p)

/-- **An update leaves its mark** on each of its features, in the counter of its label. -/
theorem crun_writer_ports (guard : Counters α → Finset α × Bool → Bool) :
    ∀ (c : Counters α) (h : List (CStep α)) (x : Finset α × Bool), x ∈ (crun guard c h).2 →
      ∀ p ∈ x.1, 1 ≤ (crun guard c h).1 x.2 p
  | c, [], x, hx, p, hp => by simp [crun] at hx
  | c, CStep.learn B :: h, x, hx, p, hp => by
    rw [crun] at hx ⊢
    rcases Multiset.mem_add.1 hx with hx | hx
    · refine le_trans ?_ (crun_mono guard _ h x.2 p)
      unfold cbump
      have : 0 < ((csel guard c B).filter fun e => e.2 = x.2 ∧ p ∈ e.1).card :=
        Multiset.card_pos_iff_exists_mem.2 ⟨x, Multiset.mem_filter.2 ⟨hx, rfl, hp⟩⟩
      omega
    · exact crun_writer_ports guard _ h x hx p hp
  | c, CStep.raise δ :: h, x, hx, p, hp => by
    rw [crun] at hx ⊢
    exact crun_writer_ports guard _ h x hx p hp

/-- **The zero-port check for split counters.** If a feature of `x` reads 0 in the counter of
`x`'s label at the end of a life from zero counters, `x` never updated: whatever the guard, the
order, the batching, the other examples, the direct upward writes or the continuation. -/
theorem counter_zero_port (guard : Counters α → Finset α × Bool → Bool) (h : List (CStep α))
    {x : Finset α × Bool} {p : α} (hp : p ∈ x.1) (h0 : (crun guard 0 h).1 x.2 p = 0) :
    x ∉ (crun guard 0 h).2 := by
  intro hx
  have := crun_writer_ports guard 0 h x hx p hp
  omega

/-- A zero read after a longer life is a zero read after any prefix, so the check also excludes
updates in every earlier part of the life. -/
theorem counter_zero_port_prefix (guard : Counters α → Finset α × Bool → Bool)
    (h h' : List (CStep α)) {x : Finset α × Bool} {p : α} (hp : p ∈ x.1)
    (h0 : (crun guard (crun guard 0 h).1 h').1 x.2 p = 0) : x ∉ (crun guard 0 h).2 :=
  counter_zero_port guard h hp (Nat.eq_zero_of_le_zero
    (h0 ▸ crun_mono guard (crun guard 0 h).1 h' x.2 p))

/-! ### The signed weights are the difference of the counters -/

/-- The sign of a label. -/
def sgn (y : Bool) : ℚ := if y then 1 else -1

/-- Hinge-SGD weights read from split counters: `w = η (P − N)`. -/
def sweights (η : ℚ) (c : Counters α) : α → ℚ := fun p => η * ((c true p : ℚ) - (c false p : ℚ))

/-- The hinge-loss guard at the counters: the margin `y⟨w, x⟩` is below 1. -/
def hguard (η : ℚ) (c : Counters α) (e : Finset α × Bool) : Bool :=
  decide ((if e.2 then (1 : ℚ) else -1) * ∑ i ∈ e.1, sweights η c i < 1)

theorem cbump_single (c : Counters α) (e : Finset α × Bool) (y : Bool) (p : α) :
    cbump c {e} y p = c y p + if e.2 = y ∧ p ∈ e.1 then 1 else 0 := by
  unfold cbump
  rw [Multiset.filter_singleton]
  split_ifs <;> simp

/-- One hinge step on the weights `η (P − N)` is one counter step. -/
theorem hstep_counters (η : ℚ) (c : Counters α) (e : Finset α × Bool) :
    hstep η (sweights η c) e = sweights η (cbump c (csel (hguard η) c {e})) := by
  unfold hstep csel
  rw [Multiset.filter_singleton]
  by_cases hm : (if e.2 then (1 : ℚ) else -1) * ∑ i ∈ e.1, sweights η c i < 1
  · have hg : hguard η c e = true := decide_eq_true hm
    rw [ite_eq_left hm, ite_eq_left hg]
    funext i
    simp only [sweights, cbump_single]
    obtain ⟨x, b⟩ := e
    by_cases hi : i ∈ x <;> cases b <;> simp [hi] <;> ring
  · have hg : ¬ hguard η c e = true := by rw [hguard, decide_eq_true_eq]; exact hm
    rw [ite_eq_right hm, ite_eq_right hg]
    funext i
    simp [sweights, cbump]

/-- **Hinge SGD is the difference of split counters.** For every learning rate and every list of
examples (batch size 1), the weights of hinge SGD from `η (P − N)` are `η (P' − N')`, where
`(P', N')` are the counters of the run with the hinge guard. -/
theorem hrun_counters (η : ℚ) :
    ∀ (c : Counters α) (h : List (Finset α × Bool)),
      hrun η (sweights η c) h =
        sweights η (crun (hguard η) c (h.map fun e => CStep.learn {e})).1
  | c, [] => rfl
  | c, e :: h => by
    rw [hrun, hstep_counters, List.map_cons, crun]
    exact hrun_counters η _ h

/-- Perceptron weights read from split counters: `w = P − N`. -/
def zweights (c : Counters α) : α → ℤ := fun p => (c true p : ℤ) - (c false p : ℤ)

/-- The perceptron's guard at the counters: a mistake. -/
def pguard (θ : ℤ) (c : Counters α) (e : Finset α × Bool) : Bool :=
  decide ((e.2 = true ∧ ∑ i ∈ e.1, zweights c i < θ) ∨ (e.2 = false ∧ θ ≤ ∑ i ∈ e.1, zweights c i))

/-- One perceptron step on the weights `P − N` is one counter step. -/
theorem pstep_counters (θ : ℤ) (c : Counters α) (e : Finset α × Bool) :
    pstep θ (zweights c) e = zweights (cbump c (csel (pguard θ) c {e})) := by
  unfold pstep csel
  rw [Multiset.filter_singleton]
  obtain ⟨x, b⟩ := e
  cases b
  · by_cases hm : θ ≤ ∑ i ∈ x, zweights c i
    · have hg : pguard θ c (x, false) = true := decide_eq_true (Or.inr ⟨rfl, hm⟩)
      rw [ite_eq_left hg]
      simp only [Bool.false_eq_true, false_and, ite_false, true_and, ite_eq_left hm]
      funext i
      simp only [zweights, cbump_single]
      by_cases hi : i ∈ x
      · simp [hi]; ring
      · simp [hi]
    · have hg : ¬ pguard θ c (x, false) = true := by
        rw [pguard, decide_eq_true_eq]; rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact Bool.noConfusion h1; exact hm h2
      rw [ite_eq_right hg]
      simp only [Bool.false_eq_true, false_and, ite_false, true_and, ite_eq_right hm]
      funext i
      simp [zweights, cbump]
  · by_cases hm : ∑ i ∈ x, zweights c i < θ
    · have hg : pguard θ c (x, true) = true := decide_eq_true (Or.inl ⟨rfl, hm⟩)
      rw [ite_eq_left hg]
      simp only [true_and, ite_eq_left hm]
      funext i
      simp only [zweights, cbump_single]
      by_cases hi : i ∈ x
      · simp [hi]; ring
      · simp [hi]
    · have hg : ¬ pguard θ c (x, true) = true := by
        rw [pguard, decide_eq_true_eq]; rintro (⟨_, h1⟩ | ⟨h2, _⟩); exact hm h1; exact Bool.noConfusion h2
      rw [ite_eq_right hg]
      simp only [true_and, ite_eq_right hm, Bool.true_eq_false, false_and, ite_false]
      funext i
      simp [zweights, cbump]

/-- **The perceptron is the difference of split counters**, for every threshold. -/
theorem prun_counters (θ : ℤ) :
    ∀ (c : Counters α) (h : List (Finset α × Bool)),
      prun θ (zweights c) h = zweights (crun (pguard θ) c (h.map fun e => CStep.learn {e})).1
  | c, [] => rfl
  | c, e :: h => by
    rw [prun, pstep_counters, List.map_cons, crun]
    exact prun_counters θ _ h

end Counters

/-! ### The same zero test on the weights is unsound -/

/-- A positive and a negative example on the single feature `()`. -/
def exPos : Finset Unit × Bool := ({()}, true)
def exNeg : Finset Unit × Bool := ({()}, false)

/-- Two single-example steps that both update. -/
theorem crun_two {α : Type*} [DecidableEq α] (guard : Counters α → Finset α × Bool → Bool)
    (c : Counters α) (a b : Finset α × Bool) (ga : guard c a = true)
    (gb : guard (cbump c {a}) b = true) :
    crun guard c [CStep.learn {a}, CStep.learn {b}] = (cbump (cbump c {a}) {b}, {a} + ({b} + 0)) := by
  rw [crun, csel, Multiset.filter_singleton, ite_eq_left ga, crun, csel, Multiset.filter_singleton,
    ite_eq_left gb, crun]

theorem sweights_zero (η : ℚ) : sweights η (0 : Counters Unit) = 0 := by
  funext p; simp [sweights]

/-- **The zero test on hinge-SGD weights is unsound.** With `η = 1`, the history
`[positive, negative]` on one feature updates on both examples (the counters read `P = N = 1`),
and the weight of the feature reads 0. -/
theorem hinge_weight_zero_unsound :
    hrun 1 0 [exPos, exNeg] () = 0 ∧
      exPos ∈ (crun (hguard 1) 0 ([exPos, exNeg].map fun e => CStep.learn {e})).2 ∧
      exNeg ∈ (crun (hguard 1) 0 ([exPos, exNeg].map fun e => CStep.learn {e})).2 := by
  have hw := hrun_counters (1 : ℚ) (0 : Counters Unit) [exPos, exNeg]
  rw [sweights_zero] at hw
  have ga : hguard 1 (0 : Counters Unit) exPos = true :=
    decide_eq_true (by simp [sweights, exPos])
  have gb : hguard 1 (cbump (0 : Counters Unit) {exPos}) exNeg = true :=
    decide_eq_true (by simp [sweights, cbump_single, exPos, exNeg])
  rw [hw, List.map_cons, List.map_cons, List.map_nil, crun_two _ _ _ _ ga gb]
  simp [sweights, cbump_single, exPos, exNeg]

/-- **The zero test on perceptron weights is unsound** (threshold 1): the same two examples both
update, and the weight reads 0. -/
theorem perceptron_weight_zero_unsound :
    prun 1 0 [exPos, exNeg] () = 0 ∧
      exPos ∈ (crun (pguard 1) 0 ([exPos, exNeg].map fun e => CStep.learn {e})).2 ∧
      exNeg ∈ (crun (pguard 1) 0 ([exPos, exNeg].map fun e => CStep.learn {e})).2 := by
  have h0 : zweights (0 : Counters Unit) = 0 := by funext p; simp [zweights]
  have hw := prun_counters (1 : ℤ) (0 : Counters Unit) [exPos, exNeg]
  rw [h0] at hw
  have ga : pguard 1 (0 : Counters Unit) exPos = true :=
    decide_eq_true (Or.inl ⟨rfl, by simp [zweights, exPos]⟩)
  have gb : pguard 1 (cbump (0 : Counters Unit) {exPos}) exNeg = true :=
    decide_eq_true (Or.inr ⟨rfl, by simp [zweights, cbump_single, exPos, exNeg]⟩)
  rw [hw, List.map_cons, List.map_cons, List.map_nil, crun_two _ _ _ _ ga gb]
  simp [zweights, cbump_single, exPos, exNeg]

/-! ## 2. Completeness for the position that reads only the ports of `T` -/

section Complete

variable {α : Type*} [DecidableEq α]

/-- A port never exceeds the threshold. -/
theorem run_le_threshold (t C : ℕ) :
    ∀ (g : α → ℕ) (h : List (Finset α)), (∀ p, g p ≤ t) → ∀ p, (run t C g h).1 p ≤ t
  | g, [], hg, p => hg p
  | g, T :: h, hg, p => by
    rw [run]
    split_ifs with hP
    · refine run_le_threshold t C _ h (fun q => ?_) p
      unfold write
      by_cases hq : q ∈ T
      · rw [ite_eq_left hq]
        have := le_load (g := g) hq
        have := hP.1
        omega
      · rw [ite_eq_right hq]; exact hg q
    · exact run_le_threshold t C g h hg p

theorem run_append_fst (t C : ℕ) :
    ∀ (g : α → ℕ) (a b : List (Finset α)), (run t C g (a ++ b)).1 = (run t C (run t C g a).1 b).1
  | g, [], b => rfl
  | g, T :: a, b => by
    rw [List.cons_append, run, run]
    split_ifs with hP
    · exact run_append_fst t C _ a b
    · exact run_append_fst t C g a b

/-- `k` copies of the singleton `{p}` raise port `p` by `k` and nothing else, as long as
`p` stays within the threshold and the cap. -/
theorem run_replicate (t C : ℕ) (p : α) :
    ∀ (k : ℕ) (g : α → ℕ), g p + k ≤ t → g p + k ≤ C →
      (run t C g (List.replicate k {p})).1 = Function.update g p (g p + k)
  | 0, g, _, _ => by simp [run]
  | k + 1, g, ht, hC => by
    rw [List.replicate_succ, run]
    have hP : Passes t C g {p} := ⟨by simp [load]; omega, p, by simp, by omega⟩
    rw [ite_eq_left hP]
    have hw : write C g {p} = Function.update g p (g p + 1) := by
      funext q
      unfold write
      by_cases hq : q = p
      · subst hq; simp; omega
      · simp [hq]
    rw [hw, run_replicate t C p k _ (by simp; omega) (by simp; omega)]
    funext q
    by_cases hq : q = p
    · subst hq; simp; omega
    · simp [hq]

/-- Raising each port `q` of a duplicate-free list `l` by `d q` with singletons. -/
theorem run_flatMap (t C : ℕ) (d : α → ℕ) :
    ∀ (l : List α) (g : α → ℕ), l.Nodup → (∀ q ∈ l, g q + d q ≤ t ∧ g q + d q ≤ C) →
      (run t C g (l.flatMap fun q => List.replicate (d q) ({q} : Finset α))).1 =
        fun q => if q ∈ l then g q + d q else g q
  | [], g, _, _ => by funext q; simp [run]
  | p :: l, g, hnd, hb => by
    rw [List.flatMap_cons, run_append_fst,
      run_replicate t C p (d p) g (hb p (List.mem_cons_self ..)).1 (hb p (List.mem_cons_self ..)).2]
    have hpl : p ∉ l := (List.nodup_cons.1 hnd).1
    have hupd : ∀ q ∈ l, Function.update g p (g p + d p) q = g q := fun q hq => by
      rw [Function.update_of_ne]; rintro rfl; exact hpl hq
    rw [run_flatMap t C d l _ (List.nodup_cons.1 hnd).2 (fun q hq => by
      rw [hupd q hq]; exact hb q (List.mem_cons_of_mem _ hq))]
    funext q
    by_cases hq : q ∈ l
    · have hqp : q ≠ p := fun h => hpl (h ▸ hq)
      simp [hq, hupd q hq]
    · by_cases hqp : q = p
      · subst hqp; simp [hq]
      · simp [hq, hqp]

/-- **Completeness of the zero-port check.** If every port of a nonempty lesson `T` reads a value
in `[1, min t C]`, then some history that contains `T` (first `T`, then singletons on its ports)
writes `T` and leaves exactly these values on the ports of `T`. -/
theorem zero_port_complete {t C : ℕ} (hC : 1 ≤ C) {T : Finset α} (hT : T.Nonempty) {r : α → ℕ}
    (hr : ∀ p ∈ T, 1 ≤ r p ∧ r p ≤ t ∧ r p ≤ C) :
    ∃ h : List (Finset α), T ∈ h ∧ T ∈ (run t C 0 h).2 ∧ ∀ p ∈ T, (run t C 0 h).1 p = r p := by
  obtain ⟨p0, hp0⟩ := hT
  have ht : 1 ≤ t := ((hr p0 hp0).1).trans (hr p0 hp0).2.1
  have hP : Passes t C 0 T := ⟨by simp [load]; omega, p0, hp0, by simp; omega⟩
  let rest := T.toList.flatMap fun q => List.replicate (r q - 1) ({q} : Finset α)
  refine ⟨T :: rest, List.mem_cons_self .., ?_, fun p hp => ?_⟩
  · rw [run, ite_eq_left hP]; exact Multiset.mem_cons_self _ _
  · rw [run, ite_eq_left hP]
    have hw : ∀ q ∈ T, write C 0 T q = 1 := fun q hq => by
      unfold write; rw [ite_eq_left hq]; simp; omega
    have := run_flatMap t C (fun q => r q - 1) T.toList (write C 0 T) (Finset.nodup_toList T)
      (fun q hq => by
        rw [Finset.mem_toList] at hq
        rw [hw q hq]; have := hr q hq; omega)
    show (run t C (write C 0 T) rest).1 p = r p
    rw [this]
    simp only [Finset.mem_toList, ite_eq_left hp, hw p hp]
    have := hr p hp
    omega

/-- **The zero-port check is exact for its position.** Read only the ports of a nonempty lesson
`T`, with every history that contains `T` possible. For readings that can occur (each at most
`min t C`), `T` is certainly not written iff some port of `T` reads 0. -/
theorem zero_port_exact {t C : ℕ} (hC : 1 ≤ C) {T : Finset α} (hT : T.Nonempty) {r : α → ℕ}
    (hr : ∀ p ∈ T, r p ≤ t ∧ r p ≤ C) :
    (∀ h : List (Finset α), T ∈ h → (∀ p ∈ T, (run t C 0 h).1 p = r p) →
        T ∉ (run t C 0 h).2) ↔ ∃ p ∈ T, r p = 0 := by
  constructor
  · intro hcert
    by_contra hz
    push Not at hz
    obtain ⟨h, hTh, hTw, hread⟩ := zero_port_complete hC hT (r := r)
      (fun p hp => ⟨Nat.one_le_iff_ne_zero.2 (hz p hp), hr p hp⟩)
    exact hcert h hTh hread hTw
  · rintro ⟨p, hp, h0⟩ h _ hread
    exact not_written_of_zero hC h hp (by rw [hread p hp, h0])

end Complete

/-! ## 3. Single pass over a committed order -/

section SinglePass

variable {α : Type*} [DecidableEq α]

/-- The writers of a run are a sub-multiset of the history. -/
theorem run_writers_le (t C : ℕ) :
    ∀ (g : α → ℕ) (h : List (Finset α)), (run t C g h).2 ≤ (h : Multiset (Finset α))
  | g, [] => by simp [run]
  | g, T :: h => by
    rw [run, ← Multiset.cons_coe]
    split_ifs with hP
    · exact Multiset.cons_le_cons T (run_writers_le t C _ h)
    · exact (run_writers_le t C g h).trans (Multiset.le_cons_self _ T)

/-- **Guarded learner, one epoch.** In a history that presents each lesson once, each lesson is
written 0 or 1 times. -/
theorem run_single_pass_nodup (t C : ℕ) (g : α → ℕ) {h : List (Finset α)} (hh : h.Nodup) :
    (run t C g h).2.Nodup :=
  Multiset.nodup_of_le (run_writers_le t C g h) hh

variable {ι R : Type*} [CommRing R]

omit [DecidableEq α] in
/-- The updates of an additive run are a sub-multiset of the presented examples. -/
theorem gall_le (u : ι → α → R) (guard : (α → R) → ι → Bool) :
    ∀ (w : α → R) (bs : List (Multiset ι)), gall u guard w bs ≤ bs.sum
  | w, [] => by simp [gall]
  | w, B :: bs => by
    rw [gall, List.sum_cons]
    exact add_le_add (Multiset.filter_le _ _) (gall_le u guard _ bs)

omit [DecidableEq α] in
/-- **One epoch, any guard.** If each example is presented at most once (the batches together
have no repetition), each example updates 0 or 1 times. -/
theorem single_pass_nodup (u : ι → α → R) (guard : (α → R) → ι → Bool) (w : α → R)
    {bs : List (Multiset ι)} (hbs : bs.sum.Nodup) : (gall u guard w bs).Nodup :=
  Multiset.nodup_of_le (gall_le u guard w bs) hbs

omit [DecidableEq α] in
/-- **One epoch: the weights are a subset sum.** The final weights are the initial weights plus
the sum of the update vectors over the set of examples that updated, a subset of the presented
examples. -/
theorem single_pass_weights (u : ι → α → R) (guard : (α → R) → ι → Bool) (w : α → R)
    {bs : List (Multiset ι)} (hbs : bs.sum.Nodup) :
    ∃ S : Finset ι, (∀ i ∈ S, i ∈ bs.sum) ∧ S.val = gall u guard w bs ∧
      grun u guard w bs = w + ∑ i ∈ S, u i := by
  refine ⟨⟨gall u guard w bs, single_pass_nodup u guard w hbs⟩,
    fun i hi => Multiset.mem_of_le (gall_le u guard w bs) hi, rfl, ?_⟩
  rw [brunG_eq, Finset.sum_eq_multiset_sum]

omit [DecidableEq α] in
/-- **A forgery under a committed order is a 0/1 subset relation.** If an honest epoch in which
`e` updates and a forged epoch that never presents `e`, each presenting every example at most
once, end at the same weights from zero, then two sets of examples `S ∋ e` and `S' ∌ e` have the
same sum of update vectors. -/
theorem committed_forgery_subset (u : ι → α → R) (guard : (α → R) → ι → Bool)
    {bs bs' : List (Multiset ι)} (hbs : bs.sum.Nodup) (hbs' : bs'.sum.Nodup) {e : ι}
    (he : e ∈ gall u guard 0 bs) (hnot : ∀ B ∈ bs', e ∉ B)
    (hsame : grun u guard 0 bs = grun u guard 0 bs') :
    ∃ S S' : Finset ι, e ∈ S ∧ e ∉ S' ∧ (∀ i ∈ S, i ∈ bs.sum) ∧ (∀ i ∈ S', i ∈ bs'.sum) ∧
      ∑ i ∈ S, u i = ∑ i ∈ S', u i := by
  obtain ⟨S, hS, hSv, hw⟩ := single_pass_weights u guard 0 hbs
  obtain ⟨S', hS', hSv', hw'⟩ := single_pass_weights u guard 0 hbs'
  refine ⟨S, S', ?_, fun he' => ?_, hS, hS', ?_⟩
  · rw [← Finset.mem_val, hSv]; exact he
  · rw [← Finset.mem_val, hSv'] at he'
    obtain ⟨B, hB, hi⟩ := mem_of_mem_gall u guard 0 bs' e he'
    exact hnot B hB hi
  · rw [hw, hw', zero_add, zero_add] at hsame
    exact hsame

end SinglePass

end D1

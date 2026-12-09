import HingeSGD

/-! # C2′: minibatch SGD on the hinge loss — exact feasibility is NP-complete for every batch size

**Model.** A linear model trained by minibatch SGD on the hinge loss `max(0, 1 − y⟨w, x⟩)`, mean
reduction, learning rate `η > 0`, batch size `b ≥ 1`, no bias, no regularisation, subgradient 0 at
the kink. An example is a set of active features `T` with value `a > 0` (so `x = a·1_T`) and a
label `y = ±1`. One step on a batch `B` (a multiset of examples, all read at the same weights):

  `w ← w + (η/b) · ∑_{(T, y) ∈ B, y⟨w, x⟩ < 1} y·a·1_T`.

**Feasibility** (Thudi et al., exact, ε = 0): weights are feasible from a dataset when some sequence
of batches of size `b`, each a sub-multiset of the dataset (so batches may repeat across steps, as
in Baluta et al.'s sampling), produces them from zero.

**Main results.**
* `hbrun_positive`: on positive examples the weights are `(η/b)·a` times the state of a guarded
  learner that reads each batch at one state, with threshold `t = ⌈b/(η a²)⌉`.
* `cover_of_brun`: for every threshold, if the batch learner ends at "one dose on `W`", its
  writers form an exact cover of `W` taken from the dataset.
* `hinge_minibatch_pads_iff_exactCover`: if the dataset holds `b − 1` examples with no active
  feature (they never change the weights), the weights `(η/b)·a·1_W` are feasible iff the dataset
  contains an exact cover of `W`. `hinge_minibatch_witness`: with the example `W` added, they are
  reached honestly in one step. So deciding whether these weights could have been trained without
  `W` is NP-complete, **for every learning rate, every batch size and every feature value**.
* `hinge_minibatch_uniform_iff_exactCover`: without such examples, the same equivalence holds when
  all examples have `s` active features and `b·s` divides `|W|` (X3C with `3b ∣ |W|` stays
  NP-complete).
-/

namespace D1

variable {α : Type*} [DecidableEq α]

/-! ## The guarded learner with batches -/

/-- Writers of a batch at state `g`: the members whose summed state is below `t`. -/
def bwriters (t : ℕ) (g : α → ℕ) (B : Multiset (Finset α)) : Multiset (Finset α) :=
  B.filter fun T => load g T < t

/-- One batch step: every writer adds one dose on each of its ports. -/
def bstep (t : ℕ) (g : α → ℕ) (B : Multiset (Finset α)) : α → ℕ :=
  fun p => g p + cnt (bwriters t g B) p

/-- A run over a list of batches. -/
def brun (t : ℕ) : (α → ℕ) → List (Multiset (Finset α)) → (α → ℕ)
  | g, [] => g
  | g, B :: bs => brun t (bstep t g B) bs

/-- All writers of a run. -/
def bwrit (t : ℕ) : (α → ℕ) → List (Multiset (Finset α)) → Multiset (Finset α)
  | _, [] => 0
  | g, B :: bs => bwriters t g B + bwrit t (bstep t g B) bs

theorem cnt_add (A B : Multiset (Finset α)) (p : α) : cnt (A + B) p = cnt A p + cnt B p := by
  simp [cnt, Multiset.filter_add]

theorem brun_eq (t : ℕ) : ∀ (g : α → ℕ) (bs : List (Multiset (Finset α))),
    brun t g bs = fun p => g p + cnt (bwrit t g bs) p
  | g, [] => by funext p; simp [brun, bwrit, cnt]
  | g, B :: bs => by
    rw [brun, bwrit, brun_eq t (bstep t g B) bs]
    funext p; simp only [bstep, cnt_add]; omega

theorem mem_of_mem_bwrit (t : ℕ) : ∀ (g : α → ℕ) (bs : List (Multiset (Finset α))) (T : Finset α),
    T ∈ bwrit t g bs → ∃ B ∈ bs, T ∈ B
  | _, [], T, h => by simp [bwrit] at h
  | g, B :: bs, T, h => by
    rw [bwrit, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨B, List.mem_cons_self .., Multiset.mem_of_mem_filter h⟩
    · obtain ⟨B', hB', hT⟩ := mem_of_mem_bwrit t _ bs T h
      exact ⟨B', List.mem_cons_of_mem _ hB', hT⟩

/-- **Any run that ends at one dose on `W` is an exact cover**, whatever the threshold: its
nonempty writers are distinct examples of the dataset whose ports partition `W`. -/
theorem cover_of_brun (t : ℕ) {c0 : Multiset (Finset α)} {W : Finset α}
    (bs : List (Multiset (Finset α))) (hbs : ∀ B ∈ bs, B ≤ c0) (hr : brun t 0 bs = ind W) :
    ∃ S ≤ c0, cnt S = ind W := by
  rw [brun_eq] at hr
  set Wr := bwrit t 0 bs
  have hc : cnt Wr = ind W := by funext p; have := congrFun hr p; simpa using this
  set S := Wr.filter fun T => T.Nonempty
  have hcS : cnt S = ind W := by
    rw [← hc]; funext p; unfold cnt
    rw [Multiset.filter_filter]
    congr 1
    exact Multiset.filter_congr fun T _ => ⟨fun h => h.1, fun h => ⟨h, ⟨p, h⟩⟩⟩
  have hnd : S.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro T
    by_cases hT : T ∈ S
    · obtain ⟨p, hp⟩ := (Multiset.mem_filter.1 hT).2
      have h1 := count_le_cnt (S := S) hp
      have h2 : cnt S p ≤ 1 := by rw [hcS]; unfold ind; split_ifs <;> omega
      omega
    · rw [Multiset.count_eq_zero.2 hT]; exact Nat.zero_le _
  refine ⟨S, (Multiset.le_iff_subset hnd).2 fun T hT => ?_, hcS⟩
  obtain ⟨B, hB, hTB⟩ := mem_of_mem_bwrit t 0 bs T (Multiset.mem_of_mem_filter hT)
  exact Multiset.mem_of_le (hbs B hB) hTB

/-- Batches whose examples, all together, put at most one dose on each port: every example writes
when its batch comes, and the run ends at the count of all examples. -/
theorem brun_of_batches {t : ℕ} (ht : 1 ≤ t) : ∀ (bs : List (Multiset (Finset α)))
    (A : Multiset (Finset α)), (∀ p, cnt (A + bs.sum) p ≤ 1) →
      brun t (cnt A) bs = cnt (A + bs.sum)
  | [], A, _ => by simp [brun]
  | B :: bs, A, h => by
    have hw : bwriters t (cnt A) B = B := by
      unfold bwriters
      rw [Multiset.filter_eq_self]
      intro T hT
      have : load (cnt A) T = 0 := by
        unfold load
        refine Finset.sum_eq_zero fun p hp => ?_
        have h1 := h p
        have h2 : 1 ≤ cnt B p := by
          have := count_le_cnt (S := B) hp
          have := Multiset.count_pos.2 hT
          omega
        rw [List.sum_cons, ← add_assoc, cnt_add, cnt_add] at h1
        omega
      omega
    have hs : bstep t (cnt A) B = cnt (A + B) := by
      funext p; simp only [bstep, hw, cnt_add]
    rw [brun, hs, brun_of_batches ht bs (A + B) (by
      intro p; have := h p; rwa [List.sum_cons, ← add_assoc] at this)]
    rw [List.sum_cons, add_assoc]

/-! ## Constructions of batches -/

/-- A batch made of one example and `b − 1` examples with no active feature. -/
def padded (b : ℕ) (T : Finset α) : Multiset (Finset α) := T ::ₘ Multiset.replicate (b - 1) ∅

theorem cnt_replicate_empty (n : ℕ) (p : α) : cnt (Multiset.replicate n (∅ : Finset α)) p = 0 := by
  unfold cnt
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro T hT; rw [Multiset.eq_of_mem_replicate hT]; simp

theorem cnt_padded_sum (b : ℕ) : ∀ (l : List (Finset α)) (p : α),
    cnt (l.map (padded b)).sum p = cnt (l : Multiset (Finset α)) p
  | [], p => by simp [cnt]
  | T :: l, p => by
    rw [List.map_cons, List.sum_cons, cnt_add, cnt_padded_sum b l p, padded, cnt_cons,
      cnt_replicate_empty, ← Multiset.cons_coe, cnt_cons]
    omega

theorem padded_le {b : ℕ} {c0 : Multiset (Finset α)} {T : Finset α} (hT : T ∈ c0)
    (hne : T.Nonempty) (hpad : b - 1 ≤ c0.count ∅) : padded b T ≤ c0 := by
  rw [Multiset.le_iff_count]
  intro x
  unfold padded
  have hT0 : T ≠ ∅ := Finset.nonempty_iff_ne_empty.1 hne
  by_cases hx : x = T
  · subst hx
    have h0 : ¬ ((∅ : Finset α) = x) := fun h => hT0 h.symm
    rw [Multiset.count_cons_self, Multiset.count_replicate]
    simp only [h0, ite_false, zero_add]
    exact Multiset.count_pos.2 hT
  · rw [Multiset.count_cons_of_ne hx, Multiset.count_replicate]
    split_ifs with h0
    · subst h0; exact hpad
    · exact Nat.zero_le _

/-- Cut a list whose length is a multiple of `b` into batches of size `b`. -/
theorem exists_chunks {β : Type*} {b : ℕ} : ∀ (k : ℕ) (l : List β), l.length = k * b →
    ∃ bs : List (Multiset β), (∀ B ∈ bs, Multiset.card B = b ∧ B ≤ (l : Multiset β)) ∧
      bs.sum = (l : Multiset β)
  | 0, l, h => ⟨[], by simp, by simp at h; simp [List.length_eq_zero_iff.1 (by simpa using h)]⟩
  | k + 1, l, h => by
    obtain ⟨bs, hbs, hsum⟩ := exists_chunks (b := b) k (l.drop b)
      (by rw [List.length_drop, h, Nat.succ_mul, Nat.add_sub_cancel])
    refine ⟨((l.take b : List β) : Multiset β) :: bs, ?_, ?_⟩
    · intro B hB
      rcases List.mem_cons.1 hB with rfl | hB
      · refine ⟨by rw [Multiset.coe_card, List.length_take, h, Nat.succ_mul]; omega, ?_⟩
        exact Multiset.coe_le.2 (List.take_sublist b l).subperm
      · obtain ⟨h1, h2⟩ := hbs B hB
        exact ⟨h1, h2.trans (Multiset.coe_le.2 (List.drop_sublist b l).subperm)⟩
    · rw [List.sum_cons, hsum, Multiset.coe_add, List.take_append_drop]

/-! ## The batch learner: feasibility is exact cover -/

/-- **With padding examples.** If the dataset holds `b − 1` examples with no active feature, some
sequence of batches of size `b` drawn from it reaches one dose on `W` iff it contains an exact cover
of `W`, for every threshold `t ≥ 1`. -/
theorem brun_pads_iff {t b : ℕ} (ht : 1 ≤ t) (hb : 1 ≤ b) {c0 : Multiset (Finset α)}
    {W : Finset α} (hpad : b - 1 ≤ c0.count ∅) :
    (∃ bs : List (Multiset (Finset α)), (∀ B ∈ bs, B ≤ c0 ∧ Multiset.card B = b) ∧
      brun t 0 bs = ind W) ↔ ∃ S ≤ c0, cnt S = ind W := by
  constructor
  · rintro ⟨bs, hbs, hr⟩; exact cover_of_brun t bs (fun B hB => (hbs B hB).1) hr
  · rintro ⟨S, hSc, hS⟩
    set S' := S.filter fun T => T.Nonempty
    have hS' : cnt S' = ind W := by
      rw [← hS]; funext p; unfold cnt
      rw [Multiset.filter_filter]
      congr 1
      exact Multiset.filter_congr fun T _ => ⟨fun h => h.1, fun h => ⟨h, ⟨p, h⟩⟩⟩
    refine ⟨S'.toList.map (padded b), fun B hB => ?_, ?_⟩
    · obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hB
      have hT' := Multiset.mem_toList.1 hT
      refine ⟨padded_le (Multiset.mem_of_le hSc (Multiset.mem_of_mem_filter hT'))
        (Multiset.mem_filter.1 hT').2 hpad, ?_⟩
      unfold padded; rw [Multiset.card_cons, Multiset.card_replicate]; omega
    · have hsum : cnt (S'.toList.map (padded b)).sum = cnt S' := by
        funext p; rw [cnt_padded_sum, Multiset.coe_toList]
      have := brun_of_batches ht (S'.toList.map (padded b)) 0 (by
        intro p; rw [zero_add, hsum, hS']; unfold ind; split_ifs <;> omega)
      rw [cnt_zero, zero_add, hsum, hS'] at this
      exact this

/-- **Without padding.** If every example has `s ≥ 1` active features and `b·s` divides `|W|`, the
same equivalence holds with batches of examples taken from the dataset only. -/
theorem brun_uniform_iff {t b s : ℕ} (ht : 1 ≤ t) (hs1 : 1 ≤ s)
    {c0 : Multiset (Finset α)} {W : Finset α} (hs : ∀ T ∈ c0, T.card = s) (hdiv : b * s ∣ W.card) :
    (∃ bs : List (Multiset (Finset α)), (∀ B ∈ bs, B ≤ c0 ∧ Multiset.card B = b) ∧
      brun t 0 bs = ind W) ↔ ∃ S ≤ c0, cnt S = ind W := by
  constructor
  · rintro ⟨bs, hbs, hr⟩; exact cover_of_brun t bs (fun B hB => (hbs B hB).1) hr
  · rintro ⟨S, hSc, hS⟩
    -- |W| = s · |S|, so b divides |S|
    have hsub : ∀ U ∈ S, U ⊆ W := by
      intro U hU p hp
      have h1 := count_le_cnt (S := S) hp
      have h2 := Multiset.count_pos.2 hU
      by_contra hpW
      have h3 : ind W p = 0 := by unfold ind; simp [hpW]
      rw [hS, h3] at h1
      omega
    have hcard : W.card = Multiset.card S * s := by
      have h1 := load_cnt_eq W S
      rw [hS] at h1
      have h2 : load (ind W) W = W.card := by
        unfold load ind; rw [Finset.sum_ite_mem, Finset.inter_self]; simp
      have h3 : (S.map fun U => (W ∩ U).card) = S.map fun _ => s := by
        apply Multiset.map_congr rfl
        intro U hU
        rw [Finset.inter_eq_right.2 (hsub U hU), hs U (Multiset.mem_of_le hSc hU)]
      have h4 : ∀ M : Multiset (Finset α), (M.map fun _ => s).sum = Multiset.card M * s := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons U M ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons]; ring
      rw [h2, h3, h4] at h1
      exact h1
    have hbS : b ∣ Multiset.card S := by
      rw [hcard] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_right (by omega) hdiv
    obtain ⟨k, hk⟩ := hbS
    obtain ⟨bs, hbs, hsum⟩ := exists_chunks k S.toList (by
      rw [Multiset.length_toList, hk, mul_comm])
    rw [Multiset.coe_toList] at hbs hsum
    refine ⟨bs, fun B hB => ⟨(hbs B hB).2.trans hSc, (hbs B hB).1⟩, ?_⟩
    have := brun_of_batches ht bs 0 (by
      intro p; rw [zero_add, hsum, hS]; unfold ind; split_ifs <;> omega)
    rw [cnt_zero, zero_add, hsum, hS] at this
    exact this

/-! ## Minibatch SGD on the hinge loss -/

/-- One minibatch step of SGD on the hinge loss: learning rate `η`, batch size `b` (mean),
feature value `a`, labels `true` = +1. -/
def hbstep (η a : ℚ) (b : ℕ) (w : α → ℚ) (B : Multiset (Finset α × Bool)) : α → ℚ :=
  fun p => w p + (η / b) *
    ((B.filter fun e => (if e.2 then (1 : ℚ) else -1) * (a * ∑ i ∈ e.1, w i) < 1).map
      fun e => if p ∈ e.1 then (if e.2 then a else -a) else 0).sum

/-- Minibatch SGD over a list of batches. -/
def hbrun (η a : ℚ) (b : ℕ) : (α → ℚ) → List (Multiset (Finset α × Bool)) → (α → ℚ)
  | w, [] => w
  | w, B :: bs => hbrun η a b (hbstep η a b w B) bs

/-- A batch of positive examples. -/
def posB (B : Multiset (Finset α)) : Multiset (Finset α × Bool) := B.map fun T => (T, true)

theorem sum_map_ite_mem (a : ℚ) (p : α) :
    ∀ (s : Multiset (Finset α)),
      (s.map fun T => if p ∈ T then a else 0).sum = a * ((s.filter fun T => p ∈ T).card : ℚ) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons T s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases hp : p ∈ T
    · simp [hp]; ring
    · simp [hp]

/-- **The bridge.** On positive batches, minibatch SGD weights are `(η/b)·a` times the batch
learner's state, with threshold `t = ⌈1/((η/b)·a²)⌉`. -/
theorem hbrun_positive {η a : ℚ} {b : ℕ} (hη : 0 < η) (ha : 0 < a) (hb : 1 ≤ b) :
    ∀ (g : α → ℕ) (bs : List (Multiset (Finset α))),
      hbrun η a b (fun p => (η / b * a) * (g p : ℚ)) (bs.map posB) =
        fun p => (η / b * a) * ((brun ⌈1 / (η / b * a * a)⌉₊ g bs) p : ℚ)
  | g, [] => rfl
  | g, B :: bs => by
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    have hδ : 0 < η / b * a * a := by positivity
    rw [List.map_cons, hbrun, brun]
    have hstep : hbstep η a b (fun p => (η / b * a) * (g p : ℚ)) (posB B) =
        fun p => (η / b * a) * ((bstep ⌈1 / (η / b * a * a)⌉₊ g B) p : ℚ) := by
      funext p
      unfold hbstep posB bstep bwriters
      rw [Multiset.filter_map, Multiset.map_map]
      have hf : (B.filter ((fun e : Finset α × Bool =>
            (if e.2 then (1 : ℚ) else -1) * (a * ∑ i ∈ e.1, (η / b * a) * (g i : ℚ)) < 1) ∘
            fun T => (T, true))) = B.filter fun T => load g T < ⌈1 / (η / b * a * a)⌉₊ := by
        apply Multiset.filter_congr
        intro T _
        simp only [Function.comp, ite_true, one_mul]
        rw [scaled_sum, ← margin_iff hδ]
        constructor <;> intro h <;> nlinarith [h]
      rw [hf]
      simp only [Function.comp, ite_true]
      rw [sum_map_ite_mem a p]
      unfold cnt
      push_cast
      ring
    rw [hstep]
    exact hbrun_positive hη ha hb _ bs

theorem hbrun_positive_zero {η a : ℚ} {b : ℕ} (hη : 0 < η) (ha : 0 < a) (hb : 1 ≤ b)
    (bs : List (Multiset (Finset α))) :
    hbrun η a b 0 (bs.map posB) =
      fun p => (η / b * a) * ((brun ⌈1 / (η / b * a * a)⌉₊ 0 bs) p : ℚ) := by
  have := hbrun_positive hη ha hb 0 bs
  have h0 : (fun p => (η / b * a) * (((0 : α → ℕ) p : ℕ) : ℚ)) = 0 := by funext p; simp
  rw [h0] at this
  exact this

theorem one_le_threshold {δ : ℚ} (hδ : 0 < δ) : 1 ≤ ⌈1 / δ⌉₊ := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]; positivity

/-- SGD weights `(η/b)·a·g` are reached iff the batch learner reaches `g`. -/
theorem hinge_minibatch_reach_iff {η a : ℚ} {b : ℕ} (hη : 0 < η) (ha : 0 < a) (hb : 1 ≤ b)
    (bs : List (Multiset (Finset α))) (g : α → ℕ) :
    hbrun η a b 0 (bs.map posB) = (fun p => (η / b * a) * (g p : ℚ)) ↔
      brun ⌈1 / (η / b * a * a)⌉₊ 0 bs = g := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  rw [hbrun_positive_zero hη ha hb]
  constructor
  · intro h; exact state_of_weights (by positivity) h
  · intro h; rw [h]

/-- **Honest history.** With the example `W` and `b − 1` featureless examples, one step of
minibatch SGD reaches the weights `(η/b)·a·1_W`. -/
theorem hinge_minibatch_witness {η a : ℚ} {b : ℕ} (hη : 0 < η) (ha : 0 < a) (hb : 1 ≤ b)
    {c0 : Multiset (Finset α)} {W : Finset α} (hW : W.Nonempty) (hpad : b - 1 ≤ c0.count ∅) :
    padded b W ≤ W ::ₘ c0 ∧ Multiset.card (padded b W) = b ∧
      hbrun η a b 0 ([padded b W].map posB) = fun p => (η / b * a) * ((ind W p : ℕ) : ℚ) := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  refine ⟨padded_le (Multiset.mem_cons_self _ _) hW (by
      rw [Multiset.count_cons_of_ne (Finset.nonempty_iff_ne_empty.1 hW).symm]; exact hpad), by
      unfold padded; rw [Multiset.card_cons, Multiset.card_replicate]; omega, ?_⟩
  rw [hinge_minibatch_reach_iff hη ha hb]
  have := brun_of_batches (one_le_threshold (by positivity : (0 : ℚ) < η / b * a * a))
    [padded b W] 0 (by
      intro p; rw [zero_add, List.sum_singleton, padded, cnt_cons, cnt_replicate_empty]
      split_ifs <;> omega)
  rw [cnt_zero, zero_add, List.sum_singleton] at this
  rw [this]
  funext p
  rw [padded, cnt_cons, cnt_replicate_empty]
  unfold ind; split_ifs <;> simp

/-- **Main theorem (padding examples).** For every learning rate, batch size and feature value,
the weights `(η/b)·a·1_W` are feasible from the dataset `c0` by minibatch SGD with batches of size
`b` iff `c0` contains an exact cover of `W`. -/
theorem hinge_minibatch_pads_iff_exactCover {η a : ℚ} {b : ℕ} (hη : 0 < η) (ha : 0 < a)
    (hb : 1 ≤ b) {c0 : Multiset (Finset α)} {W : Finset α} (hpad : b - 1 ≤ c0.count ∅) :
    (∃ bs : List (Multiset (Finset α)), (∀ B ∈ bs, B ≤ c0 ∧ Multiset.card B = b) ∧
      hbrun η a b 0 (bs.map posB) = fun p => (η / b * a) * ((ind W p : ℕ) : ℚ)) ↔
      ∃ S ≤ c0, cnt S = ind W := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  rw [← brun_pads_iff (one_le_threshold (by positivity : (0 : ℚ) < η / b * a * a)) hb hpad]
  simp only [hinge_minibatch_reach_iff hη ha hb]

/-- **Main theorem (no padding).** If every example has `s ≥ 1` active features and `b·s` divides
`|W|`, the same equivalence holds for every learning rate, batch size and feature value. -/
theorem hinge_minibatch_uniform_iff_exactCover {η a : ℚ} {b s : ℕ} (hη : 0 < η) (ha : 0 < a)
    (hb : 1 ≤ b) (hs1 : 1 ≤ s) {c0 : Multiset (Finset α)} {W : Finset α}
    (hs : ∀ T ∈ c0, T.card = s) (hdiv : b * s ∣ W.card) :
    (∃ bs : List (Multiset (Finset α)), (∀ B ∈ bs, B ≤ c0 ∧ Multiset.card B = b) ∧
      hbrun η a b 0 (bs.map posB) = fun p => (η / b * a) * ((ind W p : ℕ) : ℚ)) ↔
      ∃ S ≤ c0, cnt S = ind W := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  rw [← brun_uniform_iff (one_le_threshold (by positivity : (0 : ℚ) < η / b * a * a)) hs1 hs hdiv]
  simp only [hinge_minibatch_reach_iff hη ha hb]

end D1

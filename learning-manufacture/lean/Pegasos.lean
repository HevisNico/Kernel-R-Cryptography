import MinibatchSGD

/-! # C2b (1): Pegasos — minibatch SGD for the L2-regularised SVM

Pegasos (Shalev-Shwartz, Singer, Srebro, Cotter) minimises `(λ/2)‖w‖² + mean hinge loss` by
minibatch SGD with learning rate `η_t = 1/(λ t)`. Step `t ≥ 1` on a batch `B` of size `b`, all
examples read at the same weights, without the optional projection:

  `w ← (1 − 1/t)·w + (1/(λ t b)) · ∑_{(T, y) ∈ B, y⟨w, x⟩ < 1} y·x`,  with `w = 0` before step 1.

The weight-decay factor `1 − η_t λ = 1 − 1/t` makes the weights an order-free average:
after `T` steps, `T·w = (1/(λ b))·∑ (all updates)` (`pegasos_invariant`). So the counting argument of
`MinibatchSGD.lean` applies verbatim, with weight decay.

**Feasibility.** The number of steps `T` is part of the algorithm (it fixes the schedule `η_t` and
is logged), so weights are feasible when some `T` batches of size `b` from the dataset produce them.

**Main results** (positive examples, features of value `a`; every `λ > 0`, `b ≥ 1`, `a > 0`):
* `pegasos_pads_iff_exactCover`: if the dataset holds `b` featureless examples and `T ≥ |W|`, the
  weights `(a/(λ b T))·1_W` are feasible in `T` steps iff the dataset contains an exact cover of `W`;
* `pegasos_witness`: with the example `W` added, an honest run of `T` steps reaches them;
* `pegasos_uniform_iff_exactCover`: without featureless examples, the same holds when every example
  has `s` active features and `b·s·T = |W|`.
So deciding whether Pegasos weights could have been trained without a given example is
NP-complete, with weight decay, for every regularisation strength and batch size.
-/

namespace D1

variable {α : Type*} [DecidableEq α]

/-- One Pegasos step `t` (labels `true` = +1; `lam` is λ). -/
def pegstep (lam a : ℚ) (b t : ℕ) (w : α → ℚ) (B : Multiset (Finset α × Bool)) : α → ℚ :=
  fun p => (1 - 1 / (t : ℚ)) * w p + (1 / (lam * t * b)) *
    ((B.filter fun e => (if e.2 then (1 : ℚ) else -1) * (a * ∑ i ∈ e.1, w i) < 1).map
      fun e => if p ∈ e.1 then (if e.2 then a else -a) else 0).sum

/-- Pegasos from step `t` on. -/
def pegrun (lam a : ℚ) (b : ℕ) : ℕ → (α → ℚ) → List (Multiset (Finset α × Bool)) → (α → ℚ)
  | _, w, [] => w
  | t, w, B :: bs => pegrun lam a b (t + 1) (pegstep lam a b t w B) bs

/-- Violators of a positive batch at weights `w`. -/
def pviol (a : ℚ) (w : α → ℚ) (B : Multiset (Finset α)) : Multiset (Finset α) :=
  B.filter fun T => a * ∑ i ∈ T, w i < 1

/-- All violators of a Pegasos run on positive batches. -/
def pegwrit (lam a : ℚ) (b : ℕ) : ℕ → (α → ℚ) → List (Multiset (Finset α)) → Multiset (Finset α)
  | _, _, [] => 0
  | t, w, B :: bs => pviol a w B + pegwrit lam a b (t + 1) (pegstep lam a b t w (posB B)) bs

theorem pegstep_pos (lam a : ℚ) (b t : ℕ) (w : α → ℚ) (B : Multiset (Finset α)) (p : α) :
    pegstep lam a b t w (posB B) p =
      (1 - 1 / (t : ℚ)) * w p + (1 / (lam * t * b)) * (a * (cnt (pviol a w B) p : ℚ)) := by
  unfold pegstep posB pviol
  rw [Multiset.filter_map, Multiset.map_map]
  have hf : B.filter ((fun e : Finset α × Bool =>
      (if e.2 then (1 : ℚ) else -1) * (a * ∑ i ∈ e.1, w i) < 1) ∘ fun T => (T, true)) =
      B.filter fun T => a * ∑ i ∈ T, w i < 1 := by
    apply Multiset.filter_congr; intro T _; simp
  rw [hf]
  simp only [Function.comp, ite_true]
  rw [sum_map_ite_mem a p]
  rfl

theorem mem_of_mem_pegwrit (lam a : ℚ) (b : ℕ) : ∀ (t : ℕ) (w : α → ℚ)
    (bs : List (Multiset (Finset α))) (T : Finset α), T ∈ pegwrit lam a b t w bs → ∃ B ∈ bs, T ∈ B
  | _, _, [], T, h => by simp [pegwrit] at h
  | t, w, B :: bs, T, h => by
    rw [pegwrit, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨B, List.mem_cons_self .., Multiset.mem_of_mem_filter h⟩
    · obtain ⟨B', hB', hT⟩ := mem_of_mem_pegwrit lam a b _ _ bs T h
      exact ⟨B', List.mem_cons_of_mem _ hB', hT⟩

/-- **Order-free average.** Along any Pegasos run on positive batches, `k·w = (a/(λ b))·cnt(updates)`
after `k` steps, and a port that no update touched has weight 0. -/
theorem pegasos_invariant {lam a : ℚ} {b : ℕ} (hlam : 0 < lam) (hb : 1 ≤ b) :
    ∀ (bs : List (Multiset (Finset α))) (k : ℕ) (w : α → ℚ) (Wr : Multiset (Finset α)),
      (∀ p, (k : ℚ) * w p = a / (lam * b) * (cnt Wr p : ℚ)) → (∀ p, cnt Wr p = 0 → w p = 0) →
      (∀ p, ((k + bs.length : ℕ) : ℚ) * pegrun lam a b (k + 1) w (bs.map posB) p =
          a / (lam * b) * (cnt (Wr + pegwrit lam a b (k + 1) w bs) p : ℚ)) ∧
      (∀ p, cnt (Wr + pegwrit lam a b (k + 1) w bs) p = 0 →
          pegrun lam a b (k + 1) w (bs.map posB) p = 0)
  | [], k, w, Wr, h1, h2 => by
    simp only [List.length_nil, add_zero, List.map_nil, pegrun, pegwrit]
    exact ⟨h1, h2⟩
  | B :: bs, k, w, Wr, h1, h2 => by
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    set w1 := pegstep lam a b (k + 1) w (posB B) with hw1
    have hstep : ∀ p, w1 p = (1 - 1 / ((k + 1 : ℕ) : ℚ)) * w p +
        (1 / (lam * ((k + 1 : ℕ) : ℚ) * b)) * (a * (cnt (pviol a w B) p : ℚ)) :=
      fun p => pegstep_pos lam a b (k + 1) w B p
    have h1' : ∀ p, ((k + 1 : ℕ) : ℚ) * w1 p = a / (lam * b) * (cnt (Wr + pviol a w B) p : ℚ) := by
      intro p
      rw [hstep p, cnt_add]
      have hk : (k : ℚ) + 1 ≠ 0 := by positivity
      have hl : lam * (b : ℚ) ≠ 0 := by positivity
      have h' : (k : ℚ) * w p * lam * b = a * (cnt Wr p : ℚ) := by
        calc (k : ℚ) * w p * lam * b = (k * w p) * (lam * b) := by ring
          _ = a / (lam * b) * (cnt Wr p : ℚ) * (lam * b) := by rw [h1 p]
          _ = a * (cnt Wr p : ℚ) := by field_simp
      push_cast
      field_simp
      have e : ((k : ℚ) + 1 - 1) * w p * lam * b = k * w p * lam * b := by ring
      rw [e, h']; ring
    have h2' : ∀ p, cnt (Wr + pviol a w B) p = 0 → w1 p = 0 := by
      intro p hp
      rw [cnt_add] at hp
      rw [hstep p, h2 p (by omega)]
      have : cnt (pviol a w B) p = 0 := by omega
      rw [this]; simp
    obtain ⟨r1, r2⟩ := pegasos_invariant hlam hb bs (k + 1) w1 (Wr + pviol a w B) h1' h2'
    simp only [List.map_cons, pegrun, pegwrit, List.length_cons]
    rw [← hw1, show k + (bs.length + 1) = k + 1 + bs.length by omega, ← add_assoc Wr]
    exact ⟨r1, r2⟩

/-- Batches whose examples together put at most one dose on each port all update, in order. -/
theorem pegwrit_of_batches {lam a : ℚ} {b : ℕ} (ha : 0 < a) :
    ∀ (bs : List (Multiset (Finset α))) (t : ℕ) (w : α → ℚ) (Wr : Multiset (Finset α)),
      (∀ p, cnt Wr p = 0 → w p = 0) → (∀ p, cnt (Wr + bs.sum) p ≤ 1) →
      pegwrit lam a b t w bs = bs.sum
  | [], _, _, _, _, _ => rfl
  | B :: bs, t, w, Wr, h0, h => by
    have hv : pviol a w B = B := by
      unfold pviol
      rw [Multiset.filter_eq_self]
      intro T hT
      have : ∑ i ∈ T, w i = 0 := by
        refine Finset.sum_eq_zero fun p hp => h0 p ?_
        have h1 := h p
        have h2 : 1 ≤ cnt B p := by
          have := count_le_cnt (S := B) hp
          have := Multiset.count_pos.2 hT
          omega
        rw [List.sum_cons, ← add_assoc, cnt_add, cnt_add] at h1
        omega
      rw [this]; simp
    rw [pegwrit, hv, List.sum_cons]
    congr 1
    apply pegwrit_of_batches ha bs (t + 1) _ (Wr + B)
    · intro p hp
      rw [cnt_add] at hp
      rw [pegstep_pos, hv, h0 p (by omega)]
      have : cnt B p = 0 := by omega
      rw [this]; simp
    · intro p; have := h p; rwa [List.sum_cons, ← add_assoc] at this

/-- An exact cover from any multiset of updates taken from the dataset. -/
theorem cover_of_writers {c0 Wr : Multiset (Finset α)} {W : Finset α}
    (hmem : ∀ T ∈ Wr, T ∈ c0) (hc : cnt Wr = ind W) : ∃ S ≤ c0, cnt S = ind W := by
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
  exact ⟨S, (Multiset.le_iff_subset hnd).2 fun T hT => hmem T (Multiset.mem_of_mem_filter hT), hcS⟩

/-- The final weights of a run of `T = bs.length ≥ 1` steps from zero. -/
theorem pegasos_final {lam a : ℚ} {b : ℕ} (hlam : 0 < lam) (hb : 1 ≤ b)
    (bs : List (Multiset (Finset α))) (p : α) :
    (bs.length : ℚ) * pegrun lam a b 1 0 (bs.map posB) p =
      a / (lam * b) * (cnt (pegwrit lam a b 1 0 bs) p : ℚ) := by
  have := (pegasos_invariant (a := a) hlam hb bs 0 0 0 (fun p => by simp [cnt])
    (fun p _ => rfl)).1 p
  simpa using this

theorem pegasos_target_iff {lam a : ℚ} {b : ℕ} (hlam : 0 < lam) (ha : 0 < a) (hb : 1 ≤ b)
    (bs : List (Multiset (Finset α))) (hT : 1 ≤ bs.length) (W : Finset α) :
    pegrun lam a b 1 0 (bs.map posB) = (fun p => a / (lam * b * bs.length) * ((ind W p : ℕ) : ℚ))
      ↔ cnt (pegwrit lam a b 1 0 bs) = ind W := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hTq : (0 : ℚ) < bs.length := by exact_mod_cast hT
  have hne : a / (lam * b) ≠ 0 := by positivity
  constructor
  · intro h
    funext p
    have h1 := pegasos_final (a := a) hlam hb bs p
    rw [congrFun h p] at h1
    have h3 : (bs.length : ℚ) * (a / (lam * b * bs.length) * ((ind W p : ℕ) : ℚ)) =
        a / (lam * b) * ((ind W p : ℕ) : ℚ) := by field_simp
    rw [h3] at h1
    have := mul_left_cancel₀ hne h1
    exact_mod_cast this.symm
  · intro h
    funext p
    have h1 := pegasos_final (a := a) hlam hb bs p
    rw [h] at h1
    have hT' : (bs.length : ℚ) ≠ 0 := ne_of_gt hTq
    calc pegrun lam a b 1 0 (bs.map posB) p
        = ((bs.length : ℚ) * pegrun lam a b 1 0 (bs.map posB) p) / bs.length := by field_simp
      _ = (a / (lam * b) * ((ind W p : ℕ) : ℚ)) / bs.length := by rw [h1]
      _ = a / (lam * b * bs.length) * ((ind W p : ℕ) : ℚ) := by field_simp

omit [DecidableEq α] in
theorem card_le_sum_card {S : Multiset (Finset α)} (hne : ∀ U ∈ S, U.Nonempty) :
    Multiset.card S ≤ (S.map fun U => U.card).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons U S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := Finset.card_pos.2 (hne U (Multiset.mem_cons_self _ _))
    have h2 := ih fun V hV => hne V (Multiset.mem_cons_of_mem hV)
    omega

/-- An exact cover of `W` by nonempty sets has at most `|W|` sets, and exactly `|W|/s` if all have
`s` elements. -/
theorem cover_card {S : Multiset (Finset α)} {W : Finset α} (hS : cnt S = ind W) :
    (S.map fun U => U.card).sum = W.card := by
  have hsub : ∀ U ∈ S, U ⊆ W := by
    intro U hU p hp
    have h1 := count_le_cnt (S := S) hp
    have h2 := Multiset.count_pos.2 hU
    by_contra hpW
    have h3 : ind W p = 0 := by unfold ind; simp [hpW]
    rw [hS, h3] at h1
    omega
  have h1 := load_cnt_eq W S
  rw [hS] at h1
  have h2 : load (ind W) W = W.card := by
    unfold load ind; rw [Finset.sum_ite_mem, Finset.inter_self]; simp
  rw [h2, Multiset.map_congr rfl fun U hU => by rw [Finset.inter_eq_right.2 (hsub U hU)]] at h1
  exact h1.symm

/-- **Main theorem (featureless examples).** For every `λ > 0`, `b ≥ 1`, `a > 0` and `T ≥ |W|`,
`T ≥ 1`: the weights `(a/(λ b T))·1_W` are produced by `T` Pegasos steps on batches of size `b` from
`c0` iff `c0` contains an exact cover of `W` (given `b` featureless examples in `c0`). -/
theorem pegasos_pads_iff_exactCover {lam a : ℚ} {b : ℕ} (hlam : 0 < lam) (ha : 0 < a)
    (hb : 1 ≤ b) {c0 : Multiset (Finset α)} {W : Finset α} (hpad : b ≤ c0.count ∅) {T : ℕ}
    (hT1 : 1 ≤ T) (hT : W.card ≤ T) :
    (∃ bs : List (Multiset (Finset α)), bs.length = T ∧
        (∀ B ∈ bs, B ≤ c0 ∧ Multiset.card B = b) ∧
        pegrun lam a b 1 0 (bs.map posB) = fun p => a / (lam * b * T) * ((ind W p : ℕ) : ℚ)) ↔
      ∃ S ≤ c0, cnt S = ind W := by
  constructor
  · rintro ⟨bs, hlen, hbs, hr⟩
    subst hlen
    rw [pegasos_target_iff hlam ha hb bs hT1] at hr
    refine cover_of_writers (fun T hT => ?_) hr
    obtain ⟨B, hB, hTB⟩ := mem_of_mem_pegwrit lam a b 1 0 bs T hT
    exact Multiset.mem_of_le (hbs B hB).1 hTB
  · rintro ⟨S, hSc, hS⟩
    set S' := S.filter fun T => T.Nonempty
    have hS' : cnt S' = ind W := by
      rw [← hS]; funext p; unfold cnt
      rw [Multiset.filter_filter]
      congr 1
      exact Multiset.filter_congr fun T _ => ⟨fun h => h.1, fun h => ⟨h, ⟨p, h⟩⟩⟩
    have hq : Multiset.card S' ≤ T := by
      have h1 := card_le_sum_card (S := S') fun U hU => (Multiset.mem_filter.1 hU).2
      rw [cover_card hS'] at h1
      omega
    set bs := S'.toList.map (padded b) ++
      List.replicate (T - Multiset.card S') (Multiset.replicate b (∅ : Finset α)) with hbs
    have hlen : bs.length = T := by
      rw [hbs, List.length_append, List.length_map, Multiset.length_toList, List.length_replicate]
      omega
    have hsum : cnt bs.sum = cnt S' := by
      funext p
      rw [hbs, List.sum_append, cnt_add, cnt_padded_sum, Multiset.coe_toList]
      have : cnt (List.replicate (T - Multiset.card S')
          (Multiset.replicate b (∅ : Finset α))).sum p = 0 := by
        induction (T - Multiset.card S') with
        | zero => simp [cnt]
        | succ n ih => rw [List.replicate_succ, List.sum_cons, cnt_add, ih, cnt_replicate_empty]
      omega
    refine ⟨bs, hlen, fun B hB => ?_, ?_⟩
    · rw [hbs, List.mem_append] at hB
      rcases hB with hB | hB
      · obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hB
        have hU' := Multiset.mem_toList.1 hU
        refine ⟨padded_le (Multiset.mem_of_le hSc (Multiset.mem_of_mem_filter hU'))
          (Multiset.mem_filter.1 hU').2 (by omega), ?_⟩
        unfold padded; rw [Multiset.card_cons, Multiset.card_replicate]; omega
      · rw [List.eq_of_mem_replicate hB]
        refine ⟨?_, Multiset.card_replicate _ _⟩
        rw [Multiset.le_iff_count]; intro x
        rw [Multiset.count_replicate]
        split_ifs with h0
        · subst h0; exact hpad
        · exact Nat.zero_le _
    · rw [← hlen, pegasos_target_iff hlam ha hb bs (by omega)]
      rw [pegwrit_of_batches ha bs 1 0 0 (fun _ _ => rfl) (by
        intro p; rw [zero_add, hsum, hS']; unfold ind; split_ifs <;> omega), hsum, hS']

/-- **Honest history.** With the example `W` and `b` featureless examples, the honest run (`W` in
the first batch, then featureless batches) reaches the weights `(a/(λ b T))·1_W` in `T` steps. -/
theorem pegasos_witness {lam a : ℚ} {b : ℕ} (hlam : 0 < lam) (ha : 0 < a) (hb : 1 ≤ b)
    {c0 : Multiset (Finset α)} {W : Finset α} (hW : W.Nonempty) (hpad : b ≤ c0.count ∅) {T : ℕ}
    (hT1 : 1 ≤ T) :
    ∃ bs : List (Multiset (Finset α)), bs.length = T ∧
      (∀ B ∈ bs, B ≤ W ::ₘ c0 ∧ Multiset.card B = b) ∧
      pegrun lam a b 1 0 (bs.map posB) = fun p => a / (lam * b * T) * ((ind W p : ℕ) : ℚ) := by
  have hpad' : b ≤ (W ::ₘ c0).count ∅ := by
    rw [Multiset.count_cons_of_ne (Finset.nonempty_iff_ne_empty.1 hW).symm]; exact hpad
  -- the honest run: W with padding first, then featureless batches
  set bs := [padded b W] ++
    List.replicate (T - 1) (Multiset.replicate b (∅ : Finset α)) with hbs
  have hlen : bs.length = T := by
    rw [hbs, List.length_append, List.length_singleton, List.length_replicate]; omega
  have hsum : cnt bs.sum = ind W := by
    funext p
    rw [hbs, List.sum_append, List.sum_singleton, cnt_add, padded, cnt_cons, cnt_replicate_empty]
    have : cnt (List.replicate (T - 1) (Multiset.replicate b (∅ : Finset α))).sum p = 0 := by
      induction (T - 1) with
      | zero => simp [cnt]
      | succ n ih => rw [List.replicate_succ, List.sum_cons, cnt_add, ih, cnt_replicate_empty]
    rw [this]; unfold ind; split_ifs <;> simp
  refine ⟨bs, hlen, fun B hB => ?_, ?_⟩
  · rw [hbs, List.mem_append] at hB
    rcases hB with hB | hB
    · rw [List.mem_singleton] at hB; subst hB
      refine ⟨padded_le (Multiset.mem_cons_self _ _) hW (by omega), ?_⟩
      unfold padded; rw [Multiset.card_cons, Multiset.card_replicate]; omega
    · rw [List.eq_of_mem_replicate hB]
      refine ⟨?_, Multiset.card_replicate _ _⟩
      rw [Multiset.le_iff_count]; intro x
      rw [Multiset.count_replicate]
      split_ifs with h0
      · subst h0; exact hpad'
      · exact Nat.zero_le _
  · rw [← hlen, pegasos_target_iff hlam ha hb bs (by omega)]
    rw [pegwrit_of_batches ha bs 1 0 0 (fun _ _ => rfl) (by
      intro p; rw [zero_add, hsum]; unfold ind; split_ifs <;> omega), hsum]

/-- **Main theorem (no featureless examples).** If every example has `s ≥ 1` active features and
`b·s·T = |W|`, the weights `(a/(λ b T))·1_W` are produced by `T` Pegasos steps on batches of size
`b` from `c0` iff `c0` contains an exact cover of `W`. -/
theorem pegasos_uniform_iff_exactCover {lam a : ℚ} {b s : ℕ} (hlam : 0 < lam) (ha : 0 < a)
    (hb : 1 ≤ b) (hs1 : 1 ≤ s) {c0 : Multiset (Finset α)} {W : Finset α}
    (hs : ∀ T ∈ c0, T.card = s) {T : ℕ} (hT1 : 1 ≤ T) (hTW : b * s * T = W.card) :
    (∃ bs : List (Multiset (Finset α)), bs.length = T ∧
        (∀ B ∈ bs, B ≤ c0 ∧ Multiset.card B = b) ∧
        pegrun lam a b 1 0 (bs.map posB) = fun p => a / (lam * b * T) * ((ind W p : ℕ) : ℚ)) ↔
      ∃ S ≤ c0, cnt S = ind W := by
  constructor
  · rintro ⟨bs, hlen, hbs, hr⟩
    subst hlen
    rw [pegasos_target_iff hlam ha hb bs hT1] at hr
    refine cover_of_writers (fun U hU => ?_) hr
    obtain ⟨B, hB, hUB⟩ := mem_of_mem_pegwrit lam a b 1 0 bs U hU
    exact Multiset.mem_of_le (hbs B hB).1 hUB
  · rintro ⟨S, hSc, hS⟩
    have hcard : Multiset.card S * s = W.card := by
      rw [← cover_card hS]
      have h4 : ∀ M : Multiset (Finset α), (∀ U ∈ M, U.card = s) →
          (M.map fun U => U.card).sum = Multiset.card M * s := by
        intro M hM
        induction M using Multiset.induction_on with
        | empty => simp
        | cons U M ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih fun V hV => hM V (Multiset.mem_cons_of_mem hV),
            hM U (Multiset.mem_cons_self _ _), Multiset.card_cons]
          ring
      exact (h4 S fun U hU => hs U (Multiset.mem_of_le hSc hU)).symm
    have hST : Multiset.card S = T * b := by
      have : Multiset.card S * s = (T * b) * s := by rw [hcard, ← hTW]; ring
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    obtain ⟨bs, hbs, hsum⟩ := exists_chunks (b := b) T S.toList (by rw [Multiset.length_toList, hST])
    rw [Multiset.coe_toList] at hbs hsum
    have hlen : bs.length = T := by
      have hc : ∀ L : List (Multiset (Finset α)), Multiset.card L.sum = (L.map Multiset.card).sum := by
        intro L
        induction L with
        | nil => simp
        | cons B L ih => simp [ih]
      have hcb : ∀ L : List (Multiset (Finset α)), (∀ B ∈ L, Multiset.card B = b) →
          (L.map Multiset.card).sum = L.length * b := by
        intro L hL
        induction L with
        | nil => simp
        | cons B L ih =>
          rw [List.map_cons, List.sum_cons, ih fun B' hB' => hL B' (List.mem_cons_of_mem _ hB'),
            hL B (List.mem_cons_self ..), List.length_cons]
          ring
      have h1 : (bs.map Multiset.card).sum = Multiset.card S := by rw [← hc, hsum]
      rw [hcb bs fun B hB => (hbs B hB).1, hST] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega) h1
    refine ⟨bs, hlen, fun B hB => ⟨(hbs B hB).2.trans hSc, (hbs B hB).1⟩, ?_⟩
    rw [← hlen, pegasos_target_iff hlam ha hb bs (by omega)]
    rw [pegwrit_of_batches ha bs 1 0 0 (fun _ _ => rfl) (by
      intro p; rw [zero_add, hsum, hS]; unfold ind; split_ifs <;> omega), hsum, hS]

end D1

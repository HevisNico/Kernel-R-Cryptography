import TreeResLin

/-! # Tree-like Res(⊕) lower bound for 3-forcing predicates on expanding wirings

**The method.** A Delayer keeps a linear system in reduced echelon form (pivot set `X`, one
equation per pivot), a set `O` of fixed variables with values `val`, and a set `J` of *closed*
outputs. Invariants:
* closed outputs are satisfied by the fixed values alone (whatever the other variables are);
* every variable read by a closed output is a pivot or fixed: `N(J) ⊆ X ∪ O`, and `|O| ≤ 3|J|`;
* **Hall slack**: every set `B` of open outputs (with `|B| + |J| ≤ s`) has at least `3|B| + 1`
  free variables (neither pivot nor fixed) among the inputs it reads.

On a query `c`, the Delayer reduces `c` modulo the system and the fixed values. If nothing free
remains the answer is forced. Otherwise it takes a free variable `w` of the reduced form as a new
pivot (both answers stay consistent: one point), and restores Hall slack by closing a maximal
*tight* set `T*` (exactly `3|T*|` free inputs): Hall's theorem gives every output of `T*` three
private free inputs, which are fixed to a pattern forcing that output (`Forcing3`). Expansion
`|N(J)| > 15|J|/4` with `N(J) ⊆ X ∪ O`, `|O| ≤ 3|J|` gives `|J| < 4|X|/3`, so the invariants
survive `K` points whenever `4K ≤ 3s`, and no leaf can be reached before.

**Main theorem** `pdt_lower_bound`: for a `Forcing3` predicate and a wiring with `Expands S s`,
every PDT (hence every tree-like Res(⊕) refutation) of any clause set whose clauses each follow
from one output constraint has at least `2^K` leaves for every `K` with `4K ≤ 3s`.
-/

namespace HardHalf

open Finset

/-- `P` is 3-forcing: for any three positions and any output bit, the three positions can be set
so that `P` takes that value whatever the other two inputs are. -/
def Forcing3 (P : (Fin 5 → Bool) → Bool) : Prop :=
  ∀ A : Finset (Fin 5), A.card = 3 → ∀ b : Bool, ∃ z : Fin 5 → Bool,
    ∀ x : Fin 5 → Bool, (∀ k ∈ A, x k = z k) → P x = b

section Delayer

variable {n m : ℕ}

/-- Output `j` holds at `x`. -/
def con (S : Wiring n m) (P : (Fin 5 → Bool) → Bool) (y : Fin m → Bool) (j : Fin m)
    (x : Fin n → Bool) : Prop :=
  P (fun k => x (S j k)) = y j

/-- Delayer state. -/
structure DState (n m : ℕ) where
  X : Finset (Fin n)
  eqn : Fin n → Fin n → ZMod 2
  rhs : Fin n → ZMod 2
  O : Finset (Fin n)
  val : Fin n → Bool
  J : Finset (Fin m)

namespace DState

/-- The region of a state: fixed values and pivot equations. -/
def reg (σ : DState n m) (x : Fin n → Bool) : Prop :=
  (∀ v ∈ σ.O, x v = σ.val v) ∧ ∀ p ∈ σ.X, lin (σ.eqn p) x = σ.rhs p

/-- Reduced echelon form. -/
def Piv (σ : DState n m) : Prop :=
  ∀ p ∈ σ.X, σ.eqn p p = 1 ∧ ∀ q ∈ σ.X, q ≠ p → σ.eqn p q = 0

/-- The point of the region that agrees with `z` on the free variables. -/
def ext (σ : DState n m) (z : Fin n → Bool) (v : Fin n) : Bool :=
  if v ∈ σ.X then
    ofZ (σ.rhs v - ∑ w ∈ univ.filter (· ∉ σ.X), σ.eqn v w * bv (if w ∈ σ.O then σ.val w else z w))
  else if v ∈ σ.O then σ.val v else z v

theorem ext_free (σ : DState n m) (z : Fin n → Bool) {v : Fin n} (hX : v ∉ σ.X) (hO : v ∉ σ.O) :
    σ.ext z v = z v := by
  simp [ext, hX, hO]

theorem ext_reg {σ : DState n m} (hd : Disjoint σ.O σ.X) (hp : σ.Piv) (z : Fin n → Bool) :
    σ.reg (σ.ext z) := by
  refine ⟨fun v hv => ?_, fun p hp' => ?_⟩
  · have : v ∉ σ.X := disjoint_left.1 hd hv
    simp [ext, this, hv]
  · obtain ⟨h1, h0⟩ := hp p hp'
    unfold lin
    rw [← sum_filter_add_sum_filter_not univ (· ∈ σ.X)]
    have hX : (univ.filter (· ∈ σ.X)) = σ.X := by ext v; simp
    rw [hX, sum_eq_single p (fun q hq hqp => by rw [h0 q hq hqp, zero_mul])
      (fun h => absurd hp' h)]
    have e2 : ∀ w ∈ univ.filter (· ∉ σ.X), σ.eqn p w * bv (σ.ext z w) =
        σ.eqn p w * bv (if w ∈ σ.O then σ.val w else z w) := by
      intro w hw
      have hw' : w ∉ σ.X := (mem_filter.1 hw).2
      simp [ext, hw']
    rw [sum_congr rfl e2, h1, one_mul]
    simp only [ext, hp', ↓reduceIte, bv_ofZ]
    ring

end DState

/-- Neighbourhood of a singleton. -/
theorem nbhd_singleton (S : Wiring n m) (j : Fin m) : nbhd S {j} = univ.image (S j) := by
  simp [nbhd]

theorem nbhd_union (S : Wiring n m) (A B : Finset (Fin m)) :
    nbhd S (A ∪ B) = nbhd S A ∪ nbhd S B := by
  simp only [nbhd]; exact union_biUnion

theorem nbhd_mono (S : Wiring n m) {A B : Finset (Fin m)} (h : A ⊆ B) : nbhd S A ⊆ nbhd S B :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- An open output with at least three free inputs can be satisfied inside the region. -/
theorem exists_reg_con {S : Wiring n m} {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    (y : Fin m → Bool) {σ : DState n m} (hd : Disjoint σ.O σ.X) (hp : σ.Piv) (j : Fin m)
    (h3 : 3 ≤ (nbhd S {j} \ (σ.X ∪ σ.O)).card) : ∃ x, σ.reg x ∧ con S P y j x := by
  classical
  set Fr := univ.filter fun k : Fin 5 => S j k ∉ σ.X ∪ σ.O
  have himg : nbhd S {j} \ (σ.X ∪ σ.O) = Fr.image (S j) := by
    ext v; simp only [nbhd_singleton, mem_sdiff, mem_image, mem_univ, true_and, mem_filter, Fr]
    constructor
    · rintro ⟨⟨k, rfl⟩, h⟩; exact ⟨k, h, rfl⟩
    · rintro ⟨k, h, rfl⟩; exact ⟨⟨k, rfl⟩, h⟩
  have hFr : 3 ≤ Fr.card := by
    rw [himg, card_image_of_injective _ (S j).injective] at h3; exact h3
  obtain ⟨A, hA, hA3⟩ := exists_subset_card_eq hFr
  obtain ⟨z, hz⟩ := hP A hA3 (y j)
  let w : Fin n → Bool := fun v => if h : ∃ k, S j k = v then z h.choose else false
  refine ⟨σ.ext w, DState.ext_reg hd hp w, hz _ fun k hk => ?_⟩
  have hk' := (mem_filter.1 (hA hk)).2
  rw [mem_union, not_or] at hk'
  rw [DState.ext_free σ w hk'.1 hk'.2]
  have h : ∃ k', S j k' = S j k := ⟨k, rfl⟩
  simp only [w, h, ↓reduceDIte]
  rw [(S j).injective h.choose_spec]

/-- Removing one more variable loses at most one. -/
theorem card_sdiff_insert_ge (A Z : Finset (Fin n)) (w : Fin n) :
    (A \ Z).card ≤ (A \ insert w Z).card + 1 := by
  calc (A \ Z).card ≤ (insert w (A \ insert w Z)).card := card_le_card (by
        intro v hv
        rw [mem_sdiff] at hv
        by_cases h : v = w
        · simp [h]
        · exact mem_insert_of_mem (mem_sdiff.2 ⟨hv.1, by simp [h, hv.2]⟩))
    _ ≤ _ := card_insert_le _ _

/-- **Closure step.** From non-strict Hall slack, close a maximal tight set of open outputs (each
gets three private free inputs by Hall's theorem, fixed to a forcing pattern) and get strict
Hall slack back, keeping all other invariants. -/
theorem closure_step {S : Wiring n m} {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    {y : Fin m → Bool} {s : ℕ} (X O : Finset (Fin n)) (val : Fin n → Bool) (J : Finset (Fin m))
    (hd : Disjoint O X) (hJ : ∀ j ∈ J, ∀ x, (∀ v ∈ O, x v = val v) → con S P y j x)
    (hN : nbhd S J ⊆ X ∪ O) (hO : O.card ≤ 3 * J.card) (hJs : J.card ≤ s)
    (hH : ∀ B, Disjoint B J → 1 ≤ B.card → B.card + J.card ≤ s →
      3 * B.card ≤ (nbhd S B \ (X ∪ O)).card) :
    ∃ (O' : Finset (Fin n)) (val' : Fin n → Bool) (J' : Finset (Fin m)),
      O ⊆ O' ∧ (∀ v ∈ O, val' v = val v) ∧ Disjoint O' X ∧
      (∀ j ∈ J', ∀ x, (∀ v ∈ O', x v = val' v) → con S P y j x) ∧
      nbhd S J' ⊆ X ∪ O' ∧ O'.card ≤ 3 * J'.card ∧ J'.card ≤ s ∧
      (∀ B, Disjoint B J' → 1 ≤ B.card → B.card + J'.card ≤ s →
        3 * B.card + 1 ≤ (nbhd S B \ (X ∪ O')).card) := by
  classical
  set tight := (univ : Finset (Finset (Fin m))).filter fun T => Disjoint T J ∧ 1 ≤ T.card ∧
    T.card + J.card ≤ s ∧ (nbhd S T \ (X ∪ O)).card = 3 * T.card with htight
  by_cases hne : tight.Nonempty
  swap
  · refine ⟨O, val, J, subset_rfl, fun _ _ => rfl, hd, hJ, hN, hO, hJs, fun B hB h1 h2 => ?_⟩
    have h3 := hH B hB h1 h2
    have hnot : B ∉ tight := fun hm => hne ⟨B, hm⟩
    simp only [htight, mem_filter, mem_univ, true_and, not_and] at hnot
    have := hnot hB h1 h2
    omega
  obtain ⟨T, hT, hmax⟩ := exists_max_image tight card hne
  simp only [htight, mem_filter, mem_univ, true_and] at hT
  obtain ⟨hTJ, hT1, hTs, hTa⟩ := hT
  set A := nbhd S T \ (X ∪ O) with hA
  -- Hall's theorem: three private free inputs for every output of `T`
  let t : {p : Fin m × Fin 3 // p.1 ∈ T} → Finset (Fin n) := fun p => univ.image (S p.1.1) ∩ A
  have hall : ∀ s' : Finset {p : Fin m × Fin 3 // p.1 ∈ T}, s'.card ≤ (s'.biUnion t).card := by
    intro s'
    set T' := s'.image fun p => p.1.1
    have hT'T : T' ⊆ T := by
      intro j hj; obtain ⟨p, -, rfl⟩ := mem_image.1 hj; exact p.2
    have c1 : s'.card ≤ 3 * T'.card := by
      have : s'.card ≤ (T' ×ˢ (univ : Finset (Fin 3))).card :=
        card_le_card_of_injOn (fun p => p.1)
          (fun p hp => mem_product.2 ⟨mem_image.2 ⟨p, hp, rfl⟩, mem_univ _⟩)
          (fun p _ q _ h => Subtype.ext h)
      simpa [card_product, mul_comm] using this
    have c2 : nbhd S T' \ (X ∪ O) ⊆ s'.biUnion t := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
      obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 hv1
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
      exact mem_biUnion.2 ⟨p, hp, mem_inter.2 ⟨hvj, mem_sdiff.2 ⟨nbhd_mono S hT'T hv1, hv2⟩⟩⟩
    rcases Nat.eq_zero_or_pos T'.card with h0 | hpos
    · rw [h0] at c1; omega
    · have := hH T' (disjoint_of_subset_left hT'T hTJ) hpos (by have := card_le_card hT'T; omega)
      have := card_le_card c2
      omega
  obtain ⟨f, hfi, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hfA : ∀ p, f p ∈ A := fun p => (mem_inter.1 (hft p)).2
  have hfS : ∀ p, ∃ k, S p.1.1 k = f p := fun p => by
    obtain ⟨k, -, hk⟩ := mem_image.1 (mem_inter.1 (hft p)).1; exact ⟨k, hk⟩
  choose κ hκ using hfS
  let κ' : Fin m → Fin 3 → Fin 5 := fun j i => if h : j ∈ T then κ ⟨(j, i), h⟩ else 0
  have hκ' : ∀ j (hj : j ∈ T) i, κ' j i = κ ⟨(j, i), hj⟩ := by
    intro j hj i; simp only [κ', hj, ↓reduceDIte]
  let Aj : Fin m → Finset (Fin 5) := fun j => univ.image (κ' j)
  have hAj : ∀ j ∈ T, (Aj j).card = 3 := by
    intro j hj
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro i i' h
    rw [hκ' j hj, hκ' j hj] at h
    have e : f ⟨(j, i), hj⟩ = f ⟨(j, i'), hj⟩ := by
      rw [← hκ ⟨(j, i), hj⟩, ← hκ ⟨(j, i'), hj⟩, h]
    have := hfi e
    simpa using congrArg (fun p : {p : Fin m × Fin 3 // p.1 ∈ T} => p.1.2) this
  have hz : ∀ j, ∃ zj : Fin 5 → Bool, j ∈ T →
      ∀ x : Fin 5 → Bool, (∀ k ∈ Aj j, x k = zj k) → P x = y j := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨zj, hzj⟩ := hP (Aj j) (hAj j hj) (y j); exact ⟨zj, fun _ => hzj⟩
    · exact ⟨fun _ => false, fun h => absurd h hj⟩
  choose zz hzz using hz
  let val' : Fin n → Bool := fun v =>
    if h : ∃ p, f p = v then zz h.choose.1.1 (κ h.choose) else val v
  have hval'O : ∀ v ∈ O, val' v = val v := by
    intro v hv
    have : ¬ ∃ p, f p = v := by
      rintro ⟨p, rfl⟩; exact (mem_sdiff.1 (hfA p)).2 (mem_union_right _ hv)
    simp only [val', this, ↓reduceDIte]
  refine ⟨O ∪ A, val', J ∪ T, subset_union_left, hval'O, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_union_left]
    exact ⟨hd, disjoint_left.2 fun v hv hvX => (mem_sdiff.1 hv).2 (mem_union_left _ hvX)⟩
  · intro j hj x hx
    rcases mem_union.1 hj with hj | hj
    · exact hJ j hj x fun v hv => (hx v (mem_union_left _ hv)).trans (hval'O v hv)
    · apply hzz j hj
      intro k hk
      obtain ⟨i, -, rfl⟩ := mem_image.1 hk
      rw [hκ' j hj i, hκ ⟨(j, i), hj⟩, hx _ (mem_union_right _ (hfA _))]
      have hex : ∃ q, f q = f ⟨(j, i), hj⟩ := ⟨_, rfl⟩
      have hc : hex.choose = ⟨(j, i), hj⟩ := hfi hex.choose_spec
      simp only [val', hex, ↓reduceDIte, hc]
  · rw [nbhd_union]
    refine union_subset (hN.trans (union_subset_union subset_rfl subset_union_left)) ?_
    intro v hv
    by_cases h : v ∈ X ∪ O
    · rcases mem_union.1 h with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_union_left _ h)
    · exact mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨hv, h⟩))
  · rw [card_union_of_disjoint hTJ.symm]
    have := card_union_le O A
    omega
  · rw [card_union_of_disjoint hTJ.symm]; omega
  · intro B hB h1 h2
    have hBJ : Disjoint B J := disjoint_of_subset_right subset_union_left hB
    have hBT : Disjoint B T := disjoint_of_subset_right subset_union_right hB
    rw [card_union_of_disjoint hTJ.symm] at h2
    have hU : Disjoint (B ∪ T) J := disjoint_union_left.2 ⟨hBJ, hTJ⟩
    have hUc : (B ∪ T).card = B.card + T.card := card_union_of_disjoint hBT
    have hUa := hH (B ∪ T) hU (by omega) (by omega)
    have hne' : (nbhd S (B ∪ T) \ (X ∪ O)).card ≠ 3 * (B ∪ T).card := by
      intro heq
      have hm : B ∪ T ∈ tight := by
        simp only [htight, mem_filter, mem_univ, true_and]
        exact ⟨hU, by omega, by omega, heq⟩
      have := hmax _ hm
      omega
    have split : nbhd S (B ∪ T) \ (X ∪ O) = (nbhd S B \ (X ∪ (O ∪ A))) ∪ A := by
      ext v; simp only [nbhd_union, hA, mem_sdiff, mem_union]; tauto
    have hdisj : Disjoint (nbhd S B \ (X ∪ (O ∪ A))) A := disjoint_left.2 fun v hv hvA =>
      (mem_sdiff.1 hv).2 (mem_union_right _ (mem_union_right _ hvA))
    have e : (nbhd S (B ∪ T) \ (X ∪ O)).card = (nbhd S B \ (X ∪ (O ∪ A))).card + A.card := by
      rw [split, card_union_of_disjoint hdisj]
    omega

/-- The Delayer invariant. -/
structure Inv (S : Wiring n m) (P : (Fin 5 → Bool) → Bool) (y : Fin m → Bool) (s : ℕ)
    (σ : DState n m) : Prop where
  disj : Disjoint σ.O σ.X
  piv : σ.Piv
  closed : ∀ j ∈ σ.J, ∀ x, (∀ v ∈ σ.O, x v = σ.val v) → con S P y j x
  nb : nbhd S σ.J ⊆ σ.X ∪ σ.O
  cardO : σ.O.card ≤ 3 * σ.J.card
  cardJ : σ.J.card ≤ s
  hall : ∀ B, Disjoint B σ.J → 1 ≤ B.card → B.card + σ.J.card ≤ s →
    3 * B.card + 1 ≤ (nbhd S B \ (σ.X ∪ σ.O)).card

/-- Expansion bounds the closed set by the number of pivots: `3|J| < 4|X|` unless `J = ∅`. -/
theorem Inv.J_small {S : Wiring n m} {P : (Fin 5 → Bool) → Bool} {y : Fin m → Bool} {s : ℕ}
    {σ : DState n m} (h : Inv S P y s σ) (hS : Expands S s) :
    σ.J.card = 0 ∨ 3 * σ.J.card < 4 * σ.X.card := by
  rcases Nat.eq_zero_or_pos σ.J.card with h0 | hpos
  · exact Or.inl h0
  · right
    have e := hS σ.J hpos h.cardJ
    have c1 := card_le_card h.nb
    have c2 := card_union_le σ.X σ.O
    have := h.cardO
    omega

/-- No leaf is reachable while the score is below `K`, `4K ≤ 3s`. -/
theorem Inv.noleaf {S : Wiring n m} {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    {y : Fin m → Bool} {s K : ℕ} {σ : DState n m} (h : Inv S P y s σ) (hS : Expands S s)
    (hK : 4 * K ≤ 3 * s) (hX : σ.X.card < K) {Ax : Set (Clause (Fin n))}
    (hAx : ∀ C ∈ Ax, (goldCSP (fun _ => P) (fun j k => S j k) y).Imp C 1)
    (C : Clause (Fin n)) : ∃ x, σ.reg x ∧ ¬ badCl Ax C x := by
  classical
  have hJ1 : σ.J.card + 1 ≤ s := by rcases h.J_small hS with h0 | h1 <;> omega
  have H : ∀ j, ∃ x, σ.reg x ∧ con S P y j x := by
    intro j
    by_cases hj : j ∈ σ.J
    · exact ⟨σ.ext fun _ => false, DState.ext_reg h.disj h.piv _,
        h.closed j hj _ (DState.ext_reg h.disj h.piv _).1⟩
    · refine exists_reg_con hP y h.disj h.piv j ?_
      have := h.hall {j} (disjoint_singleton_left.2 hj) (by simp) (by simp; omega)
      simp only [card_singleton] at this
      omega
  by_cases hC : C ∈ Ax
  · obtain ⟨T, hT1, hTi⟩ := hAx C hC
    by_cases hTn : T.Nonempty
    · obtain ⟨j, hj⟩ := hTn
      obtain ⟨x, hx, hc⟩ := H j
      refine ⟨x, hx, fun hb => hb.2 (hTi x fun i hi => ?_)⟩
      have : i = j := card_le_one.1 hT1 i hi j hj
      subst this
      simpa [goldCSP, con] using hc
    · refine ⟨σ.ext fun _ => false, DState.ext_reg h.disj h.piv _, fun hb => hb.2 (hTi _ ?_)⟩
      intro i hi; exact absurd ⟨i, hi⟩ hTn
  · exact ⟨σ.ext fun _ => false, DState.ext_reg h.disj h.piv _, fun hb => hC hb.1⟩

/-- **The Delayer's move.** Every query is answered forced (same state) or free (two states with
one more pivot), keeping the invariant. -/
theorem Inv.step {S : Wiring n m} {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    {y : Fin m → Bool} {s : ℕ} {σ : DState n m} (h : Inv S P y s σ) (c : Fin n → ZMod 2) :
    (∃ a σ', Inv S P y s σ' ∧ σ'.X.card ≤ σ.X.card ∧ ∀ x, σ'.reg x → σ.reg x ∧ lin c x = a) ∨
    (∃ σ₀ σ₁, Inv S P y s σ₀ ∧ Inv S P y s σ₁ ∧ σ₀.X.card ≤ σ.X.card + 1 ∧
      σ₁.X.card ≤ σ.X.card + 1 ∧ (∀ x, σ₀.reg x → σ.reg x ∧ lin c x = 0) ∧
      (∀ x, σ₁.reg x → σ.reg x ∧ lin c x = 1)) := by
  classical
  -- reduce the query modulo the pivot equations and the fixed values
  set c' : Fin n → ZMod 2 := c - ∑ p ∈ σ.X, c p • σ.eqn p with hc'
  set g : Fin n → ZMod 2 := fun v => if v ∈ σ.O then 0 else c' v with hg
  set κ : ZMod 2 := (∑ p ∈ σ.X, c p * σ.rhs p) + ∑ v ∈ σ.O, c' v * bv (σ.val v) with hκ
  have c'X : ∀ q ∈ σ.X, c' q = 0 := by
    intro q hq
    simp only [hc', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single q (fun p hp hpq => by rw [(h.piv p hp).2 q hq (Ne.symm hpq), mul_zero])
      (fun hq' => absurd hq hq'), (h.piv q hq).1, mul_one, sub_self]
  have gX : ∀ q ∈ σ.X, g q = 0 := by
    intro q hq; simp only [hg]; split_ifs <;> simp [c'X q hq]
  have key : ∀ x, σ.reg x → lin c x = lin g x + κ := by
    intro x hx
    have e1 : lin c x = lin c' x + ∑ p ∈ σ.X, c p * σ.rhs p := by
      have : c = c' + ∑ p ∈ σ.X, c p • σ.eqn p := by rw [hc', sub_add_cancel]
      conv_lhs => rw [this]
      rw [lin_add, lin_sum]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      rw [lin_smul, hx.2 p hp]
    have e2 : lin c' x - lin g x = ∑ v ∈ σ.O, c' v * bv (σ.val v) := by
      rw [← lin_sub]
      unfold lin
      have : ∀ v, (c' - g) v * bv (x v) = if v ∈ σ.O then c' v * bv (σ.val v) else 0 := by
        intro v
        by_cases hv : v ∈ σ.O
        · simp [hg, hv, hx.1 v hv]
        · simp [hg, hv]
      rw [sum_congr rfl fun v _ => this v, ← sum_filter]
      congr 1; ext v; simp
    rw [e1, hκ]
    have : lin c' x = lin g x + ∑ v ∈ σ.O, c' v * bv (σ.val v) := by rw [← e2]; ring
    rw [this]; ring
  by_cases hg0 : ∀ v, g v = 0
  · -- forced
    left
    refine ⟨κ, σ, h, le_rfl, fun x hx => ⟨hx, ?_⟩⟩
    have : g = 0 := funext hg0
    rw [key x hx, this, lin_zero, zero_add]
  · -- free: a new pivot `w`
    right
    push Not at hg0
    obtain ⟨w, hw⟩ := hg0
    have hwO : w ∉ σ.O := fun hO => hw (by simp [hg, hO])
    have hwX : w ∉ σ.X := fun hX => hw (gX w hX)
    have hw1 : g w = 1 := (zmod2_cases _).resolve_left hw
    -- the state after the pivot step with answer `a`, before closure
    let eqA : Fin n → Fin n → ZMod 2 := fun p => if p = w then g else σ.eqn p - σ.eqn p w • g
    let rhsA : ZMod 2 → Fin n → ZMod 2 := fun a p =>
      if p = w then a - κ else σ.rhs p - σ.eqn p w * (a - κ)
    have pivA : ∀ p ∈ insert w σ.X, eqA p p = 1 ∧ ∀ q ∈ insert w σ.X, q ≠ p → eqA p q = 0 := by
      intro p hp
      rcases mem_insert.1 hp with rfl | hp
      · refine ⟨by simp [eqA, hw1], fun q hq hqp => ?_⟩
        rcases mem_insert.1 hq with rfl | hq
        · exact absurd rfl hqp
        · simp [eqA, gX q hq]
      · have hpw : p ≠ w := fun e => hwX (e ▸ hp)
        refine ⟨by simp [eqA, hpw, gX p hp, (h.piv p hp).1], fun q hq hqp => ?_⟩
        rcases mem_insert.1 hq with rfl | hq
        · simp [eqA, hpw, hw1]
        · simp [eqA, hpw, gX q hq, (h.piv p hp).2 q hq hqp]
    have hH' : ∀ B, Disjoint B σ.J → 1 ≤ B.card → B.card + σ.J.card ≤ s →
        3 * B.card ≤ (nbhd S B \ (insert w σ.X ∪ σ.O)).card := by
      intro B hB h1 h2
      have := h.hall B hB h1 h2
      have := card_sdiff_insert_ge (nbhd S B) (σ.X ∪ σ.O) w
      rw [insert_union]
      omega
    obtain ⟨O', val', J', hOO', hval, hd', hcl', hnb', hcO', hcJ', hall'⟩ :=
      closure_step hP (y := y) (insert w σ.X) σ.O σ.val σ.J
        (disjoint_insert_right.2 ⟨hwO, h.disj⟩) h.closed
        (h.nb.trans (union_subset_union (subset_insert _ _) subset_rfl)) h.cardO h.cardJ hH'
    let σA : ZMod 2 → DState n m := fun a => ⟨insert w σ.X, eqA, rhsA a, O', val', J'⟩
    have invA : ∀ a, Inv S P y s (σA a) := fun a =>
      ⟨hd', pivA, hcl', hnb', hcO', hcJ', hall'⟩
    have regA : ∀ a x, (σA a).reg x → σ.reg x ∧ lin c x = a := by
      intro a x hx
      obtain ⟨hxO, hxE⟩ := hx
      have hgx : lin g x = a - κ := by
        have := hxE w (mem_insert_self _ _)
        simpa [σA, eqA, rhsA] using this
      have hreg : σ.reg x := by
        refine ⟨fun v hv => (hxO v (hOO' hv)).trans (hval v hv), fun p hp => ?_⟩
        have hpw : p ≠ w := fun e => hwX (e ▸ hp)
        have := hxE p (mem_insert_of_mem hp)
        simp only [σA, eqA, rhsA, hpw, ↓reduceIte, lin_sub, lin_smul, hgx] at this
        exact sub_left_inj.1 this
      refine ⟨hreg, ?_⟩
      rw [key x hreg, hgx, sub_add_cancel]
    have hcard : (insert w σ.X).card = σ.X.card + 1 := card_insert_of_notMem hwX
    exact ⟨σA 0, σA 1, invA 0, invA 1, hcard.le, hcard.le, regA 0, regA 1⟩

/-- **Lower bound for a 3-forcing predicate on an expanding wiring.** If `P` is `Forcing3` and the
wiring satisfies `Expands S s`, then for every target `y`, every clause set `Ax` whose clauses
each follow from one output constraint, every PDT refutation of `Ax` has at least `2^K` leaves,
for every `K` with `4K ≤ 3s`. -/
theorem pdt_lower_bound {S : Wiring n m} {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    {s K : ℕ} (hS : Expands S s) (hK : 4 * K ≤ 3 * s) (y : Fin m → Bool)
    {Ax : Set (Clause (Fin n))}
    (hAx : ∀ C ∈ Ax, (goldCSP (fun _ => P) (fun j k => S j k) y).Imp C 1)
    {t : PDT n (Clause (Fin n))} (ht : t.Refutes Ax) : 2 ^ K ≤ t.size := by
  classical
  let σ₀ : DState n m := ⟨∅, fun _ _ => 0, fun _ => 0, ∅, fun _ => false, ∅⟩
  have inv₀ : Inv S P y s σ₀ := by
    refine ⟨by simp [σ₀], fun p hp => by simp [σ₀] at hp, fun j hj => by simp [σ₀] at hj,
      by simp [σ₀, nbhd], by simp [σ₀], by simp [σ₀], fun B _ h1 h2 => ?_⟩
    have := hS B h1 (by simpa [σ₀] using h2)
    simp only [σ₀, union_empty, sdiff_empty]
    omega
  have := pdt_delayer (badCl Ax) DState.reg (fun σ => σ.X.card) (Inv S P y s) K
    (fun σ hσ hk C => hσ.noleaf hP hS hK hk hAx C)
    (fun σ hσ _ c => hσ.step hP c) t σ₀ inv₀ (ht.mono fun _ _ => trivial)
  simpa [σ₀] using this

end Delayer

end HardHalf

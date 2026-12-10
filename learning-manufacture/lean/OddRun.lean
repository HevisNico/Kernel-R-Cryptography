import LessonSwitch
import CircuitTransfer

/-! # The odd cycle: the odd-run separator, in depth-2 AC⁰

This file works in the model of `ArrowPair.lean` (namespace `M2`) on the odd cycle of
`LessonSwitch.lean`: `cycleCurriculum k` has the ports `Fin (2k+1)` and the lessons the edges
`{i, i + 1}` (indices mod `2k+1`), `arrowA c` is the set of packing unions and `arrowB c` the set
of their complements. `LessonSwitch.parity_isSeparator` separates this pair by the parity of the
state, a single GF(2) linear form. This file gives a second separator, local and of depth 2.

Setting. The port `j` steps after `i` is `i + Fin.ofNat (2k+1) j` (mod `2k+1`). A state `w` has an
odd run (`HasOddRun w`) if `w = univ` (the full state counts as one run, of the odd length
`2k+1`), or if for some port `i` and some odd `ℓ` the port `i` is off, the `ℓ` ports
`i + 1, …, i + ℓ` are on and the port `i + ℓ + 1` is off: a maximal cyclic run of ports on, of
odd length. The definition means what it says: `run_length_add_two_le` (`ℓ + 2 ≤ 2k+1`, so the
two bounding ports are distinct) and `card_runSet` (the run `runSet i ℓ` has `ℓ` distinct ports,
`mem_runSet_iff`). Orientation, as in `LessonSwitch.IsSeparator` ("lived past = in `S`"): the
separator is the set of states with no odd run; the Boolean separator is `true` on `arrowA`.

Main results
1. `not_hasOddRun_of_mem_arrowA` : for `k ≥ 1`, no packing union has an odd run. The full state
   has odd cardinality (`even_card_of_mem_arrowA`). A packing union `w` with a run bounded by the
   ports `i`, `i + ℓ + 1` (off) is a packing union of the residual curriculum of these two ports
   (`mem_arrowA_residual`); each residual edge lies inside the run or outside it, so the GF(2)
   indicator of the run sums to zero on it (`sum_edge_runSet`), hence on `w`
   (`linear_on_arrowA`), and `ℓ` is even.
2. `mem_arrowA_of_not_hasOddRun` : every state with no odd run is a packing union (every `k`).
   With `r p` the number of ports on immediately before `p` (`IsBefore`, `IsBefore.succ`), the
   edges `{p, p + 1}` with `p ∈ w` and `r p` even are pairwise disjoint and cover `w`
   (`IsBefore.mem_succ`), so `w` is their union, a packing union (`biUnion_mem_arrowA`).
   Hence `mem_arrowA_iff`, `arrowA_eq` : for `k ≥ 1` the packing
   unions are exactly the states with no odd run; `mem_arrowB_iff` : the elements of `arrowB` are
   the states whose complement has none.
3. `hasOddRun_of_mem_arrowB` : for `k ≥ 1`, every element of `arrowB` has an odd run (by 2 and the
   parities `even_card_of_mem_arrowA`, `odd_card_of_mem_arrowB`). `oddRun_isSeparator`,
   `oddRun_isBoolSeparator` : the states with no odd run separate the pair, set form and Boolean
   form `w ↦ decide (¬ HasOddRun w)`; `no_exactCover` : the odd cycle has no exact cover.
4. Not the parity separator. `hasOddRun_even_card` : on the cycle of length 5 the state `{0, 2}`
   has an odd run and even cardinality, so the two tests disagree on it (it lies in neither
   `arrowA` nor `arrowB`); `oddRun_ne_parity` : the two separators are different sets.
5. Depth-2 AC⁰ (model of `ACCircuit.lean`). `oddRunTerms k` : the full term and the `(2k+1) k` run
   terms "`i` off, `i + 1, …, i + ℓ` on, `i + ℓ + 1` off" (`ℓ = 2m + 1`, `m < k`), each of at most
   `2k+1` literals (`length_oddRunTerms`, `length_le_of_mem_oddRunTerms`). `oddRunBits k` is
   their OR (a DNF on port bits), `evenRunsBits k` the dual CNF (`evenRunsBits_eq` : its
   negation). `oddRunBits_bitsOf`, `evenRunsBits_bitsOf` : on the port bits `bitsOf w`
   (`CircuitTransfer.lean`) the DNF computes `HasOddRun w` and the CNF its negation.
   `oddRunBits_hasAC`, `evenRunsBits_hasAC` : both are `HasAC ∅ _ ((2k+1)³ + 2) 2`, through
   `hasAC_any` (the OR twin of `ACCircuit.HasAC.all`), `hasAC_dnf` and `hasAC_cnf` (a DNF or CNF
   with `t` terms of at most `m` literals has at most `t (m + 1) + 1` entries and depth 2).
   `evenRunsBits_separates` : for `k ≥ 1` the CNF separates the pair in the orientation of
   `CircuitTransfer.SeparatesStates` (`true` on the port bits of `arrowA`), with that program;
   `oddRunBits_separates` : the DNF, in the reverse orientation; `evenRunsBits_isBoolSeparator` :
   the CNF read on port bits is a Boolean separator in the sense of `LessonSwitch`.

Reading. The pair of the odd cycle has no exact cover, satisfies every lesson-switching identity
(3 and 4 of `LessonSwitch.lean` hold for every separator, in particular for this one), and is
separated in AC⁰ depth 2, with at most `(2k+1)³ + 2` entries: on the odd cycle the packing unions
are exactly the states whose cyclic runs of ports on are all even, a local property that one OR
of ANDs of literals checks. So these properties alone cannot give a lower bound beyond what this
separator costs: none above `(2k+1)³ + 2` entries for the programs of `ACCircuit.lean`, for any
gate set and any depth `≥ 2` (`ACCircuit.HasAC.mono_gates`, `ACCircuit.HasAC.mono`), and none
above the formula size of the odd-run test (see below). The parity witness of
`LessonSwitch.lean` overstates the cost of the pair: parity is not in AC⁰ (Håstad, recalled as
`ACCircuit.HastadBound`, a definition never used here), while the pair is separated in depth 2.

Not formalised: the De Morgan formula for the odd-run test with `O(N log N)` leaves (`N = 2k+1`;
a chain recursion on the parities of the prefix and suffix runs, R8; FR first gave
`O(N log² N)`), for want of a formula model in the repository; the lower bound `N` for the
formula size of the pair (every port is essential: `∅ ∈ arrowA` and `{v} ∈ arrowB` differ at `v`
only); the classical fact that parity is not in AC⁰; any lower bound for the pair.

Credit: the odd-run separator and its depth-2 form are FR's; R8 refereed them (with an own proof,
checked exhaustively for `N ≤ 21`) and gave the `O(N log N)` formula.
-/

namespace OddRun

open Finset M2 LessonSwitch ACCircuit CircuitTransfer

variable {k : ℕ}

/-! ## Steps on the cycle -/

/-- Steps add up on the cycle. -/
theorem ofNat_add' (a b : ℕ) :
    Fin.ofNat (2 * k + 1) (a + b) = Fin.ofNat (2 * k + 1) a + Fin.ofNat (2 * k + 1) b := by
  ext
  simp [Fin.val_add, Nat.add_mod]

/-- One more step. -/
theorem ofNat_succ' (a : ℕ) : Fin.ofNat (2 * k + 1) (a + 1) = Fin.ofNat (2 * k + 1) a + 1 :=
  ofNat_add' a 1

/-- The offset of `p` from `i` is `m < 2k+1` iff `p` is `m` steps after `i`. -/
theorem sub_val_eq_iff {p i : Fin (2 * k + 1)} {m : ℕ} (hm : m < 2 * k + 1) :
    (p - i).val = m ↔ p = i + Fin.ofNat (2 * k + 1) m := by
  constructor
  · intro h
    have h' : p - i = Fin.ofNat (2 * k + 1) m := Fin.ext (by simp [h, Nat.mod_eq_of_lt hm])
    rw [← h']
    abel
  · rintro rfl
    rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt hm]

/-! ## Odd runs -/

/-- **The odd-run test.** A state `w` of the cycle `Fin (2k+1)` has an odd run if it is the full
state, or if some port `i` is off, the `ℓ` ports `i + 1, …, i + ℓ` after it are on and the port
`i + ℓ + 1` is off, with `ℓ` odd: a maximal cyclic run of ports on, of odd length. -/
def HasOddRun (w : Finset (Fin (2 * k + 1))) : Prop :=
  w = univ ∨ ∃ (i : Fin (2 * k + 1)) (ℓ : ℕ), Odd ℓ ∧ i ∉ w ∧
    (∀ j, 1 ≤ j → j ≤ ℓ → i + Fin.ofNat (2 * k + 1) j ∈ w) ∧
    i + Fin.ofNat (2 * k + 1) (ℓ + 1) ∉ w

/-- A run after a port that is off is shorter than the cycle. -/
theorem run_length_lt {w : Finset (Fin (2 * k + 1))} {i : Fin (2 * k + 1)} {ℓ : ℕ} (hi : i ∉ w)
    (hrun : ∀ j, 1 ≤ j → j ≤ ℓ → i + Fin.ofNat (2 * k + 1) j ∈ w) : ℓ < 2 * k + 1 := by
  by_contra h
  have h' := hrun (2 * k + 1) (by omega) (by omega)
  rw [Fin.ofNat_self, add_zero] at h'
  exact hi h'

/-- An odd run has length at most `2k - 1`: the two ports off that bound it, `i` and
`i + ℓ + 1`, are distinct. -/
theorem run_length_add_two_le {w : Finset (Fin (2 * k + 1))} {i : Fin (2 * k + 1)} {ℓ : ℕ}
    (hℓ : Odd ℓ) (hi : i ∉ w)
    (hrun : ∀ j, 1 ≤ j → j ≤ ℓ → i + Fin.ofNat (2 * k + 1) j ∈ w) : ℓ + 2 ≤ 2 * k + 1 := by
  have := run_length_lt hi hrun
  obtain ⟨m, rfl⟩ := hℓ
  omega

/-- The ports `i + 1, …, i + ℓ`, as the ports whose offset from `i` lies in `[1, ℓ]`. -/
def runSet (i : Fin (2 * k + 1)) (ℓ : ℕ) : Finset (Fin (2 * k + 1)) :=
  univ.filter fun p => 1 ≤ (p - i).val ∧ (p - i).val ≤ ℓ

/-- The run `runSet i ℓ` (`ℓ < 2k+1`) consists of the ports `i + j`, `1 ≤ j ≤ ℓ`. -/
theorem mem_runSet_iff {i p : Fin (2 * k + 1)} {ℓ : ℕ} (hℓ : ℓ < 2 * k + 1) :
    p ∈ runSet i ℓ ↔ ∃ j, 1 ≤ j ∧ j ≤ ℓ ∧ p = i + Fin.ofNat (2 * k + 1) j := by
  simp only [runSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2, (sub_val_eq_iff (Fin.is_lt _)).1 rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩
    rw [(sub_val_eq_iff (k := k) (p := i + Fin.ofNat (2 * k + 1) j) (i := i) (by omega)).2 rfl]
    exact ⟨h1, h2⟩

/-- **A run of length `ℓ < 2k+1` has `ℓ` distinct ports.** -/
theorem card_runSet (i : Fin (2 * k + 1)) {ℓ : ℕ} (hℓ : ℓ < 2 * k + 1) :
    (runSet i ℓ).card = ℓ := by
  have h : (runSet i ℓ).card = (Finset.Icc 1 ℓ).card := by
    refine Finset.card_nbij' (fun p => (p - i).val) (fun j => i + Fin.ofNat (2 * k + 1) j)
      ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_coe.1 hp
      simp only [runSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      simpa using hp'
    · intro j hj
      have hj' := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
      exact Finset.mem_coe.2 ((mem_runSet_iff hℓ).2 ⟨j, hj'.1, hj'.2, rfl⟩)
    · intro p _
      exact ((sub_val_eq_iff (Fin.is_lt _)).1 rfl).symm
    · intro j hj
      have hj' := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
      exact (sub_val_eq_iff (by omega)).2 rfl
  rw [h, Nat.card_Icc]
  omega

/-! ## States with no odd run are packing unions -/

/-- `r p` counts the ports on immediately before `p`: the ports `p - 1, …, p - r p` are on and
`p - (r p + 1)` is off. -/
structure IsBefore (w : Finset (Fin (2 * k + 1))) (r : Fin (2 * k + 1) → ℕ) : Prop where
  /-- The port `r p + 1` steps before `p` is off. -/
  off : ∀ p, p - Fin.ofNat (2 * k + 1) (r p + 1) ∉ w
  /-- The ports `1, …, r p` steps before `p` are on. -/
  on : ∀ p t, t < r p → p - Fin.ofNat (2 * k + 1) (t + 1) ∈ w

/-- In a state with a port off, the count of the ports on before each port exists. -/
theorem exists_isBefore {w : Finset (Fin (2 * k + 1))} {z : Fin (2 * k + 1)} (hz : z ∉ w) :
    ∃ r, IsBefore w r := by
  have ex : ∀ p : Fin (2 * k + 1), ∃ t : ℕ, p - Fin.ofNat (2 * k + 1) (t + 1) ∉ w := by
    intro p
    refine ⟨(p - z - 1).val, ?_⟩
    rw [ofNat_succ', Fin.ofNat_val_eq_self, show p - (p - z - 1 + 1) = z by abel]
    exact hz
  exact ⟨fun p => Nat.find (ex p), ⟨fun p => Nat.find_spec (ex p),
    fun p t ht => not_not.1 (Nat.find_min (ex p) ht)⟩⟩

/-- Going one step forward past a port on adds one to the count. -/
theorem IsBefore.succ {w : Finset (Fin (2 * k + 1))} {r : Fin (2 * k + 1) → ℕ}
    (hr : IsBefore w r) {p : Fin (2 * k + 1)} (hp : p ∈ w) : r (p + 1) = r p + 1 := by
  have key : ∀ t : ℕ, p + 1 - Fin.ofNat (2 * k + 1) (t + 1 + 1) =
      p - Fin.ofNat (2 * k + 1) (t + 1) := fun t => by
    rw [ofNat_succ' (t + 1)]
    abel
  rcases Nat.lt_trichotomy (r (p + 1)) (r p + 1) with h | h | h
  · exfalso
    have hoff := hr.off (p + 1)
    cases hrp : r (p + 1) with
    | zero =>
      rw [hrp, Nat.zero_add, ofNat_succ', Fin.ofNat_zero, zero_add, add_sub_cancel_right] at hoff
      exact hoff hp
    | succ s =>
      rw [hrp, key s] at hoff
      exact hoff (hr.on p s (by omega))
  · exact h
  · exfalso
    have hon := hr.on (p + 1) (r p + 1) h
    rw [key] at hon
    exact hr.off p hon

/-- With no odd run, a port on whose count is even is followed by a port on: otherwise the run
ending at it would have the odd length `r p + 1`. -/
theorem IsBefore.mem_succ {w : Finset (Fin (2 * k + 1))} {r : Fin (2 * k + 1) → ℕ}
    (hr : IsBefore w r) (hw : ¬ HasOddRun w) {p : Fin (2 * k + 1)} (hp : p ∈ w)
    (he : Even (r p)) : p + 1 ∈ w := by
  by_contra hp1
  refine hw (Or.inr ⟨p - Fin.ofNat (2 * k + 1) (r p + 1), r p + 1, he.add_one, hr.off p,
    fun j hj1 hj2 => ?_, ?_⟩)
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj2
    have he' : p - (Fin.ofNat (2 * k + 1) j + Fin.ofNat (2 * k + 1) t) +
        Fin.ofNat (2 * k + 1) j = p - Fin.ofNat (2 * k + 1) t := by abel
    rw [ht, ofNat_add', he']
    cases t with
    | zero => rw [Fin.ofNat_zero, sub_zero]; exact hp
    | succ t => exact hr.on p t (by omega)
  · rw [ofNat_succ' (r p + 1), show p - Fin.ofNat (2 * k + 1) (r p + 1) +
      (Fin.ofNat (2 * k + 1) (r p + 1) + 1) = p + 1 by abel]
    exact hp1

/-- **States with no odd run are packing unions.** If `w` has no odd run, the edges
`{p, p + 1}` with `p ∈ w` and an even number of ports on immediately before `p` are pairwise
disjoint and cover `w`. -/
theorem mem_arrowA_of_not_hasOddRun {w : Finset (Fin (2 * k + 1))} (hw : ¬ HasOddRun w) :
    w ∈ arrowA (cycleCurriculum k) := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ w := by
    by_contra h
    exact hw (Or.inl (Finset.eq_univ_of_forall fun p => by_contra fun hp => h ⟨p, hp⟩))
  obtain ⟨r, hr⟩ := exists_isBefore hz
  set F : Finset (Finset (Fin (2 * k + 1))) :=
    (w.filter fun p => Even (r p)).image fun p => ({p, p + 1} : Finset (Fin (2 * k + 1)))
    with hF
  have hFc : ∀ L ∈ F, L ∈ cycleCurriculum k := by
    intro L hL
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hL
    exact List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩
  have hpd : (F : Set (Finset (Fin (2 * k + 1)))).PairwiseDisjoint id := by
    intro L hL L' hL' hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hL)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hL')
    obtain ⟨hpw, hpe⟩ := Finset.mem_filter.1 hp
    obtain ⟨hqw, hqe⟩ := Finset.mem_filter.1 hq
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact hne (by rw [h])
    · rw [h, hr.succ hqw] at hpe
      exact (Nat.not_even_iff_odd.2 hqe.add_one) hpe
    · rw [← h, hr.succ hpw] at hqe
      exact (Nat.not_even_iff_odd.2 hpe.add_one) hqe
    · exact hne (by rw [add_right_cancel h])
  have hU : F.biUnion id = w := by
    ext x
    simp only [Finset.mem_biUnion, id, hF, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨L, ⟨p, ⟨hpw, hpe⟩, rfl⟩, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hpw
      · exact hr.mem_succ hw hpw hpe
    · intro hx
      by_cases he : Even (r x)
      · exact ⟨_, ⟨x, ⟨hx, he⟩, rfl⟩, Finset.mem_insert_self _ _⟩
      · have hpos : 0 < r x := Nat.pos_of_ne_zero fun h0 => he (h0 ▸ ⟨0, rfl⟩)
        have hx1 : x - 1 ∈ w := by
          have := hr.on x 0 hpos
          rwa [Nat.zero_add, ofNat_succ', Fin.ofNat_zero, zero_add] at this
        have hsucc := hr.succ hx1
        rw [sub_add_cancel] at hsucc
        refine ⟨_, ⟨x - 1, ⟨hx1, ?_⟩, rfl⟩, ?_⟩
        · rw [hsucc, Nat.even_add_one] at he
          exact not_not.1 he
        · simp
  rw [← hU]
  exact biUnion_mem_arrowA hFc hpd

/-! ## Packing unions have no odd run -/

/-- A packing union disjoint from `B` is a packing union of the residual curriculum of `B`. -/
theorem mem_arrowA_residual {α : Type*} [DecidableEq α] {c : List (Finset α)} {w B : Finset α}
    (hw : w ∈ arrowA c) (hwB : Disjoint w B) : w ∈ arrowA (residual c B) := by
  obtain ⟨P, hP, hdP, rfl⟩ := hw
  refine ⟨P, ?_, hdP, rfl⟩
  have hfil : P.filter (fun M => decide (Disjoint M B)) = P :=
    List.filter_eq_self.2 fun M hM => decide_eq_true (hwB.mono_left (subset_bigU hM))
  rw [← hfil]
  exact hP.filter _

/-- The GF(2) indicator of the run `i + 1, …, i + ℓ` sums to zero over every edge that avoids
the two bounding ports `i` and `i + ℓ + 1`: such an edge lies inside the run or outside it. -/
theorem sum_edge_runSet (hk : 0 < k) {i a : Fin (2 * k + 1)} {ℓ : ℕ} (hℓ : ℓ + 2 ≤ 2 * k + 1)
    (hB : Disjoint ({a, a + 1} : Finset (Fin (2 * k + 1)))
      {i, i + Fin.ofNat (2 * k + 1) (ℓ + 1)}) :
    ∑ p ∈ ({a, a + 1} : Finset (Fin (2 * k + 1))),
      (if p ∈ runSet i ℓ then (1 : ZMod 2) else 0) = 0 := by
  have hne : a ≠ a + 1 := by
    intro h
    have h2 := card_edge hk a
    rw [← h, Finset.insert_eq_of_mem (Finset.mem_singleton_self a), Finset.card_singleton] at h2
    omega
  have hnot : ∀ x ∈ ({a, a + 1} : Finset (Fin (2 * k + 1))),
      x ∉ ({i, i + Fin.ofNat (2 * k + 1) (ℓ + 1)} : Finset (Fin (2 * k + 1))) :=
    fun x hx => Finset.disjoint_left.1 hB hx
  have ha := hnot a (Finset.mem_insert_self _ _)
  have ha1 := hnot (a + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha ha1
  have hd := Fin.is_lt (a - i)
  have h1 : (a + 1 - i).val = ((a - i).val + 1) % (2 * k + 1) := by
    rw [show a + 1 - i = (a - i) + 1 by abel, Fin.val_add, Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)]
  have hd0 : (a - i).val ≠ 0 := fun h => ha.1 (by
    rw [(sub_val_eq_iff (by omega)).1 h, Fin.ofNat_zero, add_zero])
  have hd1 : (a - i).val + 1 < 2 * k + 1 := by
    by_contra hc
    have h0 : (a + 1 - i).val = 0 := by
      rw [h1, show (a - i).val + 1 = 2 * k + 1 by omega, Nat.mod_self]
    exact ha1.1 (by rw [(sub_val_eq_iff (by omega)).1 h0, Fin.ofNat_zero, add_zero])
  have hdl1 : (a - i).val ≠ ℓ + 1 := fun h => ha.2 ((sub_val_eq_iff (by omega)).1 h)
  have hdl : (a - i).val ≠ ℓ := fun h => ha1.2 ((sub_val_eq_iff (by omega)).1
    (by rw [h1, h, Nat.mod_eq_of_lt (by omega)]))
  have hiff : a ∈ runSet i ℓ ↔ a + 1 ∈ runSet i ℓ := by
    simp only [runSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, Nat.mod_eq_of_lt hd1]
    omega
  rw [Finset.sum_pair hne]
  by_cases hm : a ∈ runSet i ℓ
  · rw [ite_eq_left hm, ite_eq_left (hiff.1 hm)]
    decide
  · rw [ite_eq_right hm, ite_eq_right (mt hiff.2 hm), add_zero]

/-- **Packing unions have no odd run** (for `k ≥ 1`). The full state is not a packing union
(`2k+1` is odd, `even_card_of_mem_arrowA`). A packing union `w` with a run `i + 1, …, i + ℓ`
bounded by the ports `i`, `i + ℓ + 1` (off) is a packing union of the residual curriculum of
these two ports, whose edges lie inside the run or outside it; the GF(2) indicator of the run
then sums to zero over `w` (`linear_on_arrowA`), so `ℓ` is even. -/
theorem not_hasOddRun_of_mem_arrowA (hk : 0 < k) {w : Finset (Fin (2 * k + 1))}
    (hw : w ∈ arrowA (cycleCurriculum k)) : ¬ HasOddRun w := by
  rintro (rfl | ⟨i, ℓ, hℓ, hi, hrun, hend⟩)
  · have h := even_card_of_mem_arrowA hk hw
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact Nat.not_even_iff_odd.2 (odd_two_mul_add_one k) h
  · have hlt := run_length_lt hi hrun
    have hℓ2 := run_length_add_two_le hℓ hi hrun
    set B : Finset (Fin (2 * k + 1)) := {i, i + Fin.ofNat (2 * k + 1) (ℓ + 1)} with hB
    have hwB : Disjoint w B := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [hB, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [hi, hend]
    have hL : ∀ L ∈ residual (cycleCurriculum k) B,
        ∑ p ∈ L, (if p ∈ runSet i ℓ then (1 : ZMod 2) else 0) = 0 := by
      intro L hL
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hL).1
      exact sum_edge_runSet hk hℓ2 (disjoint_of_mem_residual hL)
    have hsum := linear_on_arrowA hL (mem_arrowA_residual hw hwB)
    have hsub : runSet i ℓ ⊆ w := by
      intro p hp
      obtain ⟨j, h1, h2, rfl⟩ := (mem_runSet_iff hlt).1 hp
      exact hrun j h1 h2
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub,
      card_runSet i hlt, ZMod.natCast_eq_zero_iff_even] at hsum
    exact Nat.not_even_iff_odd.2 hℓ hsum

/-! ## The odd-run separator -/

/-- **Every element of `arrowB` has an odd run** (for `k ≥ 1`). Otherwise it would be a packing
union (`mem_arrowA_of_not_hasOddRun`), of even cardinality, while the elements of `arrowB` have
odd cardinality (`odd_card_of_mem_arrowB`). -/
theorem hasOddRun_of_mem_arrowB (hk : 0 < k) {w : Finset (Fin (2 * k + 1))}
    (hw : w ∈ arrowB (cycleCurriculum k)) : HasOddRun w := by
  by_contra h
  exact Nat.not_even_iff_odd.2 (odd_card_of_mem_arrowB hk hw)
    (even_card_of_mem_arrowA hk (mem_arrowA_of_not_hasOddRun h))

/-- **The packing unions are exactly the states with no odd run** (for `k ≥ 1`). -/
theorem mem_arrowA_iff (hk : 0 < k) {w : Finset (Fin (2 * k + 1))} :
    w ∈ arrowA (cycleCurriculum k) ↔ ¬ HasOddRun w :=
  ⟨not_hasOddRun_of_mem_arrowA hk, mem_arrowA_of_not_hasOddRun⟩

/-- **The elements of `arrowB` are the states whose complement has no odd run.** -/
theorem mem_arrowB_iff (hk : 0 < k) {w : Finset (Fin (2 * k + 1))} :
    w ∈ arrowB (cycleCurriculum k) ↔ ¬ HasOddRun (univ \ w) :=
  mem_arrowA_iff hk

/-- **The odd-run separator**, orientation of `LessonSwitch.IsSeparator` ("lived past = in
`S`"): the set of states with no odd run contains every packing union and no element of
`arrowB`, for every `k ≥ 1`. -/
theorem oddRun_isSeparator (hk : 0 < k) :
    IsSeparator (cycleCurriculum k) {w | ¬ HasOddRun w} :=
  ⟨fun _ hw => not_hasOddRun_of_mem_arrowA hk hw,
    Set.eq_empty_iff_forall_notMem.2 fun _ ⟨h, hw⟩ => h (hasOddRun_of_mem_arrowB hk hw)⟩

/-- The odd-run separator is `arrowA` itself. -/
theorem arrowA_eq (hk : 0 < k) :
    arrowA (cycleCurriculum k) = {w | ¬ HasOddRun w} :=
  Set.ext fun _ => mem_arrowA_iff hk

/-- The odd cycle has no exact cover of all ports (for `k ≥ 1`): the pair is disjoint. -/
theorem no_exactCover (hk : 0 < k) : ¬ ∃ P, ExactCover (cycleCurriculum k) univ P :=
  (arrow_disjoint_iff _).1 (Set.disjoint_left.2 fun _ hA hB =>
    not_hasOddRun_of_mem_arrowA hk hA (hasOddRun_of_mem_arrowB hk hB))

/-! ## The odd-run separator is not the parity separator -/

/-- On the cycle of length 5, the state `{0, 2}` has two runs of length 1 and even cardinality:
the odd-run test and the parity test disagree on it. It lies in neither `arrowA` nor `arrowB`. -/
theorem hasOddRun_even_card :
    HasOddRun ({0, 2} : Finset (Fin (2 * 2 + 1))) ∧
      Even ({0, 2} : Finset (Fin (2 * 2 + 1))).card ∧
      ({0, 2} : Finset (Fin (2 * 2 + 1))) ∉ arrowA (cycleCurriculum 2) ∧
      ({0, 2} : Finset (Fin (2 * 2 + 1))) ∉ arrowB (cycleCurriculum 2) := by
  have hrun : HasOddRun ({0, 2} : Finset (Fin (2 * 2 + 1))) := by
    refine Or.inr ⟨1, 1, odd_one, by decide, fun j hj1 hj2 => ?_, by decide⟩
    obtain rfl : j = 1 := by omega
    decide
  have hcard : ({0, 2} : Finset (Fin (2 * 2 + 1))).card = 2 := by decide
  refine ⟨hrun, ⟨1, by rw [hcard]⟩, fun h => not_hasOddRun_of_mem_arrowA (by norm_num) h hrun,
    fun h => ?_⟩
  have h' := odd_card_of_mem_arrowB (by norm_num) h
  rw [hcard] at h'
  exact Nat.not_odd_iff_even.2 even_two h'

/-- **The odd-run separator differs from the parity separator** (`parity_isSeparator`), already
on the cycle of length 5. -/
theorem oddRun_ne_parity :
    {w : Finset (Fin (2 * 2 + 1)) | ¬ HasOddRun w} ≠ {w | Even w.card} := by
  intro h
  have h' : ({0, 2} : Finset (Fin (2 * 2 + 1))) ∈ {w : Finset (Fin (2 * 2 + 1)) | Even w.card} :=
    hasOddRun_even_card.2.1
  rw [← h] at h'
  exact h' hasOddRun_even_card.1

/-! ## DNFs and CNFs as programs of `ACCircuit.lean` -/

section Circuits

variable {X : Type}

/-- **The OR of `r` functions** of size `≤ s` and depth `≤ h` has size `≤ r s + 1` and depth
`≤ h + 1` (the OR twin of `ACCircuit.HasAC.all`). -/
theorem hasAC_any {Q : Finset ℕ} {Fs : List ((X → Bool) → Bool)} {s h : ℕ}
    (hF : ∀ F ∈ Fs, HasAC Q F s h) :
    HasAC Q (fun x => Fs.any fun F => F x) (Fs.length * s + 1) (h + 1) := by
  obtain ⟨L, S, hL, hlen, rfl, hmem⟩ := exists_join Fs hF
  refine ⟨_ :: L, hL.or S fun g hg => (hmem g hg).1,
    ⟨gateDepth S, gateDepth_le fun g hg => (hmem g hg).2, ?_⟩, ?_⟩
  · have : (fun x => (S.map Prod.fst).any fun F => F x) = fun x => S.any fun g => g.1 x := by
      funext x; rw [List.any_map]; rfl
    rw [this]; exact List.mem_cons_self
  · rw [List.length_cons]
    omega

/-- A term, the AND of the literals `x v == b` of a list: size `≤ |t| + 1`, depth `≤ 1`. -/
theorem hasAC_term (Q : Finset ℕ) (t : List (X × Bool)) :
    HasAC Q (fun x => t.all fun lb => x lb.1 == lb.2) (t.length + 1) 1 := by
  have h := HasAC.all (Q := Q) (Fs := t.map fun lb (x : X → Bool) => x lb.1 == lb.2) (s := 1)
    (h := 0) fun F hF => by
      obtain ⟨lb, -, rfl⟩ := List.mem_map.1 hF
      exact HasAC.lit Q lb.1 lb.2
  rw [List.length_map, Nat.mul_one] at h
  have he : (fun x => (t.map fun lb (x : X → Bool) => x lb.1 == lb.2).all fun F => F x) =
      fun x => t.all fun lb => x lb.1 == lb.2 := by
    funext x; rw [List.all_map]; rfl
  rwa [he] at h

/-- A clause, the OR of the negated literals `x v == !b` of a list: size `≤ |t| + 1`, depth
`≤ 1`. -/
theorem hasAC_clause (Q : Finset ℕ) (t : List (X × Bool)) :
    HasAC Q (fun x => t.any fun lb => x lb.1 == !lb.2) (t.length + 1) 1 := by
  have h := hasAC_any (Q := Q) (Fs := t.map fun lb (x : X → Bool) => x lb.1 == !lb.2) (s := 1)
    (h := 0) fun F hF => by
      obtain ⟨lb, -, rfl⟩ := List.mem_map.1 hF
      exact HasAC.lit Q lb.1 (!lb.2)
  rw [List.length_map, Nat.mul_one] at h
  have he : (fun x => (t.map fun lb (x : X → Bool) => x lb.1 == !lb.2).any fun F => F x) =
      fun x => t.any fun lb => x lb.1 == !lb.2 := by
    funext x; rw [List.any_map]; rfl
  rwa [he] at h

/-- **A DNF** with `|T|` terms of at most `m` literals each: size `≤ |T| (m + 1) + 1`, depth
`≤ 2`. -/
theorem hasAC_dnf (Q : Finset ℕ) (T : List (List (X × Bool))) {m : ℕ}
    (hT : ∀ t ∈ T, t.length ≤ m) :
    HasAC Q (fun x => T.any fun t => t.all fun lb => x lb.1 == lb.2)
      (T.length * (m + 1) + 1) 2 := by
  have h := hasAC_any (Q := Q)
    (Fs := T.map fun t (x : X → Bool) => t.all fun lb => x lb.1 == lb.2) (s := m + 1) (h := 1)
    fun F hF => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hF
      exact (hasAC_term Q t).mono (by have := hT t ht; omega) le_rfl
  rw [List.length_map] at h
  have he : (fun x => (T.map fun t (x : X → Bool) => t.all fun lb => x lb.1 == lb.2).any
      fun F => F x) = fun x => T.any fun t => t.all fun lb => x lb.1 == lb.2 := by
    funext x; rw [List.any_map]; rfl
  rwa [he] at h

/-- **The dual CNF** (every literal negated): size `≤ |T| (m + 1) + 1`, depth `≤ 2`. -/
theorem hasAC_cnf (Q : Finset ℕ) (T : List (List (X × Bool))) {m : ℕ}
    (hT : ∀ t ∈ T, t.length ≤ m) :
    HasAC Q (fun x => T.all fun t => t.any fun lb => x lb.1 == !lb.2)
      (T.length * (m + 1) + 1) 2 := by
  have h := HasAC.all (Q := Q)
    (Fs := T.map fun t (x : X → Bool) => t.any fun lb => x lb.1 == !lb.2) (s := m + 1) (h := 1)
    fun F hF => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hF
      exact (hasAC_clause Q t).mono (by have := hT t ht; omega) le_rfl
  rw [List.length_map] at h
  have he : (fun x => (T.map fun t (x : X → Bool) => t.any fun lb => x lb.1 == !lb.2).all
      fun F => F x) = fun x => T.all fun t => t.any fun lb => x lb.1 == !lb.2 := by
    funext x; rw [List.all_map]; rfl
  rwa [he] at h

end Circuits

/-! ## The odd-run DNF and its dual CNF -/

/-- The literals of the term "`i` off, `i + 1, …, i + ℓ` on, `i + ℓ + 1` off". -/
def runTerm (i : Fin (2 * k + 1)) (ℓ : ℕ) : List (Fin (2 * k + 1) × Bool) :=
  (i, false) :: (i + Fin.ofNat (2 * k + 1) (ℓ + 1), false) ::
    (List.range ℓ).map fun j => (i + Fin.ofNat (2 * k + 1) (j + 1), true)

/-- The literals of the term "every port on". -/
def fullTerm (k : ℕ) : List (Fin (2 * k + 1) × Bool) :=
  (List.finRange (2 * k + 1)).map fun p => (p, true)

/-- The terms of the odd-run DNF: the full term, and one run term for every start `i` and every
odd length `2m + 1` with `m < k`. -/
def oddRunTerms (k : ℕ) : List (List (Fin (2 * k + 1) × Bool)) :=
  fullTerm k :: (List.finRange (2 * k + 1)).flatMap fun i =>
    (List.range k).map fun m => runTerm i (2 * m + 1)

/-- **The odd-run test on port bits**, as a DNF over the terms `oddRunTerms k`. -/
def oddRunBits (k : ℕ) (x : Fin (2 * k + 1) → Bool) : Bool :=
  (oddRunTerms k).any fun t => t.all fun lb => x lb.1 == lb.2

/-- **The negated odd-run test on port bits**, as the dual CNF. -/
def evenRunsBits (k : ℕ) (x : Fin (2 * k + 1) → Bool) : Bool :=
  (oddRunTerms k).all fun t => t.any fun lb => x lb.1 == !lb.2

/-- The CNF is the negation of the DNF. -/
theorem evenRunsBits_eq (x : Fin (2 * k + 1) → Bool) : evenRunsBits k x = !oddRunBits k x := by
  rw [evenRunsBits, oddRunBits, List.not_any_eq_all_not]
  congr 1
  funext t
  rw [List.not_all_eq_any_not]
  congr 1
  funext lb
  cases x lb.1 <;> cases lb.2 <;> rfl

/-- `(2k+1) k + 1` terms. -/
theorem length_oddRunTerms : (oddRunTerms k).length = (2 * k + 1) * k + 1 := by
  simp [oddRunTerms, List.length_flatMap]

/-- Every term has at most `2k+1` literals. -/
theorem length_le_of_mem_oddRunTerms {t : List (Fin (2 * k + 1) × Bool)}
    (ht : t ∈ oddRunTerms k) : t.length ≤ 2 * k + 1 := by
  rcases List.mem_cons.1 ht with rfl | ht
  · rw [fullTerm, List.length_map, List.length_finRange]
  · obtain ⟨i, -, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
    rw [runTerm, List.length_cons, List.length_cons, List.length_map, List.length_range]
    have := List.mem_range.1 hm
    omega

/-- **The DNF computes the odd-run test**: on the port bits of `w` it is `true` iff `w` has an
odd run. -/
theorem oddRunBits_bitsOf (w : Finset (Fin (2 * k + 1))) :
    oddRunBits k (bitsOf w) = true ↔ HasOddRun w := by
  have hon : ∀ p, (bitsOf w p == true) = true ↔ p ∈ w := fun p => by simp [bitsOf]
  have hoff : ∀ p, (bitsOf w p == false) = true ↔ p ∉ w := fun p => by simp [bitsOf]
  rw [oddRunBits, List.any_eq_true]
  constructor
  · rintro ⟨t, ht, hall⟩
    rw [List.all_eq_true] at hall
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Or.inl (Finset.eq_univ_of_forall fun p =>
        (hon p).1 (hall (p, true) (List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩)))
    · obtain ⟨i, -, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 ht
      refine Or.inr ⟨i, 2 * m + 1, odd_two_mul_add_one m,
        (hoff i).1 (hall _ List.mem_cons_self), fun j hj1 hj2 => ?_,
        (hoff _).1 (hall _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
      exact (hon _).1 (hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨j', List.mem_range.2 (by omega), rfl⟩))))
  · rintro (rfl | ⟨i, ℓ, hℓ, hi, hrun, hend⟩)
    · refine ⟨fullTerm k, List.mem_cons_self, List.all_eq_true.2 fun lb hlb => ?_⟩
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hlb
      exact (hon p).2 (Finset.mem_univ p)
    · have hℓ2 := run_length_add_two_le hℓ hi hrun
      obtain ⟨m, rfl⟩ := hℓ
      refine ⟨runTerm i (2 * m + 1), List.mem_cons_of_mem _ (List.mem_flatMap.2
        ⟨i, List.mem_finRange i, List.mem_map.2 ⟨m, List.mem_range.2 (by omega), rfl⟩⟩),
        List.all_eq_true.2 fun lb hlb => ?_⟩
      rcases List.mem_cons.1 hlb with rfl | hlb
      · exact (hoff i).2 hi
      rcases List.mem_cons.1 hlb with rfl | hlb
      · exact (hoff _).2 hend
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hlb
      exact (hon _).2 (hrun (j + 1) (by omega) (by have := List.mem_range.1 hj; omega))

/-- The size bound: `((2k+1) k + 1)(2k+2) + 1 ≤ (2k+1)³ + 2`. -/
theorem size_le : ((2 * k + 1) * k + 1) * (2 * k + 1 + 1) + 1 ≤ (2 * k + 1) ^ 3 + 2 := by
  nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2), Nat.zero_le k]

/-! ## The odd-run separator in depth-2 AC⁰ -/

/-- **The odd-run DNF is in depth-2 AC⁰**, with at most `(2k+1)³ + 2` entries: an OR of
`(2k+1) k + 1` terms of at most `2k+1` literals each. -/
theorem oddRunBits_hasAC : HasAC ∅ (oddRunBits k) ((2 * k + 1) ^ 3 + 2) 2 := by
  have h := hasAC_dnf ∅ (oddRunTerms k) (m := 2 * k + 1)
    fun _ ht => length_le_of_mem_oddRunTerms ht
  rw [length_oddRunTerms] at h
  exact h.mono size_le le_rfl

/-- **The dual CNF is in depth-2 AC⁰**, with the same bound. -/
theorem evenRunsBits_hasAC : HasAC ∅ (evenRunsBits k) ((2 * k + 1) ^ 3 + 2) 2 := by
  have h := hasAC_cnf ∅ (oddRunTerms k) (m := 2 * k + 1)
    fun _ ht => length_le_of_mem_oddRunTerms ht
  rw [length_oddRunTerms] at h
  exact h.mono size_le le_rfl

/-- **The CNF computes the negated odd-run test.** -/
theorem evenRunsBits_bitsOf (w : Finset (Fin (2 * k + 1))) :
    evenRunsBits k (bitsOf w) = true ↔ ¬ HasOddRun w := by
  rw [evenRunsBits_eq, ← oddRunBits_bitsOf]
  cases oddRunBits k (bitsOf w) <;> simp

/-- The odd-run test is decidable, through its DNF. -/
instance : DecidablePred (HasOddRun (k := k)) := fun w =>
  decidable_of_iff _ (oddRunBits_bitsOf w)

/-- **The odd-run separator, Boolean form** (orientation of `LessonSwitch.IsBoolSeparator`:
`true` on `arrowA`, `false` on `arrowB`), for every `k ≥ 1`. -/
theorem oddRun_isBoolSeparator (hk : 0 < k) :
    IsBoolSeparator (cycleCurriculum k) fun w => decide (¬ HasOddRun w) :=
  ⟨fun _ hw => decide_eq_true (not_hasOddRun_of_mem_arrowA hk hw),
    fun _ hw => decide_eq_false (not_not.2 (hasOddRun_of_mem_arrowB hk hw))⟩

/-- **The odd-run separator, as the CNF on port bits** (same orientation). -/
theorem evenRunsBits_isBoolSeparator (hk : 0 < k) :
    IsBoolSeparator (cycleCurriculum k) fun w => evenRunsBits k (bitsOf w) :=
  ⟨fun w hw => (evenRunsBits_bitsOf w).2 (not_hasOddRun_of_mem_arrowA hk hw),
    fun w hw => by
      show evenRunsBits k (bitsOf w) = false
      rw [evenRunsBits_eq, (oddRunBits_bitsOf w).2 (hasOddRun_of_mem_arrowB hk hw)]
      rfl⟩

/-- The port bits of the state written in `x` are `x`. -/
theorem bitsOf_stateOf (x : Fin (2 * k + 1) → Bool) : bitsOf (stateOf x) = x := by
  funext p
  simp [bitsOf, stateOf]

/-- **The odd-run separator in depth-2 AC⁰** (orientation of `CircuitTransfer.SeparatesStates`
and of `LessonSwitch.IsSeparator`: `true` on the port bits of `arrowA`, `false` on those of
`arrowB`), for every `k ≥ 1`: the CNF `evenRunsBits k` separates the pair of the odd cycle and
has an AC⁰ program with at most `(2k+1)³ + 2` entries and depth 2. -/
theorem evenRunsBits_separates (hk : 0 < k) :
    SeparatesStates (arrowA (cycleCurriculum k)) (arrowB (cycleCurriculum k)) (evenRunsBits k) ∧
      HasAC ∅ (evenRunsBits k) ((2 * k + 1) ^ 3 + 2) 2 := by
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, evenRunsBits_hasAC⟩
  · have h : evenRunsBits k (bitsOf (stateOf x)) = true :=
      (evenRunsBits_isBoolSeparator hk).1 _ hx
    rwa [bitsOf_stateOf] at h
  · have h : evenRunsBits k (bitsOf (stateOf x)) = false :=
      (evenRunsBits_isBoolSeparator hk).2 _ hx
    rwa [bitsOf_stateOf] at h

/-- **The same in the reverse orientation**: the DNF `oddRunBits k` is `true` on the port bits
of `arrowB` and `false` on those of `arrowA`, with the same size and depth. -/
theorem oddRunBits_separates (hk : 0 < k) :
    SeparatesStates (arrowB (cycleCurriculum k)) (arrowA (cycleCurriculum k)) (oddRunBits k) ∧
      HasAC ∅ (oddRunBits k) ((2 * k + 1) ^ 3 + 2) 2 := by
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, oddRunBits_hasAC⟩
  · rw [← bitsOf_stateOf x]
    exact (oddRunBits_bitsOf _).2 (hasOddRun_of_mem_arrowB hk hx)
  · have h := (evenRunsBits_separates hk).1.1 x hx
    rw [evenRunsBits_eq] at h
    simpa using h

end OddRun

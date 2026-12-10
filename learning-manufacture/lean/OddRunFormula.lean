import DeMorgan
import OddRun

/-! # The odd cycle: R8's De Morgan formula for the odd-run test, with `O(N log N)` leaves

Formalises §6.2 (R8's chain formula, at most `2 N log₂ N + O(N)` leaves) and §6.3 (every
separator has at least `N` leaves) of `last-gate/FORMULA-RUNGS.md`, in the formula model of
`DeMorgan.lean`, on the odd cycle of `LessonSwitch.lean` and `OddRun.lean` (LO). It changes no
existing file.

Setting. `cycleCurriculum k` has the ports `Fin (2k+1)` and the lessons the edges `{i, i + 1}`;
`N = 2k+1`, `A = arrowA` (the matching unions) and `B = arrowB` (their complements).
`OddRun.HasOddRun w` is the odd-run test (`w` is the full state, or has a maximal cyclic run of
ports on of odd length); for `k ≥ 1` the states without odd run are exactly `A`
(`OddRun.arrowA_eq`). The cycle is cut at the port `0` and unrolled: the position `j : ℕ` is the
port `cyc k j = j mod N`. On a segment `[a, a + n)` of positions, with bits `y : ℕ → Bool`:
`FullOn y a n` (all ones), `IsSuf y a n s` (the suffix run has length `s` and is bounded by a zero
of the segment, so the segment is not all ones), `IsPre y a n p` (the same for the prefix run),
`OddIn y a n` (a run of odd length bounded by two zeros of the segment). R8's formulas, for a port
map `e : ℕ → α`: `fullF e a n` (`Full`); `sufF e a n`, the pair `(So, Se)` of chains
`So(X′x) = x ∧ Se(X′)`, `Se(X′x) = ¬x ∨ So(X′)`, both `0` on the empty segment; `preF e a n`, the
pair `(Po, Pe)` built from the left; `oddF e a n`, the recursion
`Odd(X₁X₂) = Odd(X₁) ∨ Odd(X₂) ∨ (So(X₁) ∧ Pe(X₂)) ∨ (Se(X₁) ∧ Po(X₂))`, `X₁` the first `⌊n/2⌋`
positions; and `oddRunF k = Full ∨ Odd ∨ (So ∧ Pe) ∨ (Se ∧ Po)` on the `N` positions.

Main results
1. The chains. `eval_fullF`, `eval_so`, `eval_se`, `eval_po`, `eval_pe` (from `isSuf_succ`,
   `isPre_succ`); `oddIn_add` : R8's splitting rule for `Odd`; `eval_oddF` : `oddF` computes
   `OddIn` on every segment.
2. Correctness. `hasOddRun_iff_of_line` : the odd-run test is `Full ∨ Odd ∨ (So ∧ Pe) ∨ (Se ∧ Po)`
   on the cycle cut at `0` (the last two terms are the run that wraps around); `eval_oddRunF` : on
   the port bits of every state `w`, `oddRunF k` is true iff `HasOddRun w`; `oddRunF_separates` :
   for `k ≥ 1` it separates the pair (`false` on `A`, `true` on `B`, the paper's orientation).
3. Size. `leaves_fullF`, `leaves_sufF`, `leaves_preF` : `n` leaves each; `leaves_oddF` : at most
   `2 n d` leaves if `n ≤ 2^d`; `leaves_oddRunF_le` : at most `2 N d + 5 N` if `N ≤ 2^d`;
   `leaves_oddRunF_le_clog` : `L(OddRun) ≤ 2 N ⌈log₂ N⌉ + 5 N`; `leaves_oddRunF_le_log` :
   `L(OddRun) ≤ 2 N ⌊log₂ N⌋ + 7 N`.
4. The pair. `exists_formula_separator` : for `k ≥ 1` the pair has a constant-free formula
   separator (`true` on `A`, the orientation of `CircuitTransfer.SeparatesStates`) with at most
   `2 N ⌈log₂ N⌉ + 5 N` leaves. `singleton_mem_arrowB` : `{v} ∈ B`; `eq_univ_of_separates` : every
   separator, in either orientation, depends on every port; `le_leaves_of_separates` : every
   formula separator has at least `N` leaves; `formula_cost_bounds` : both bounds.

Comparison with the paper. R8's bound `2 N log₂ N + O(N)` holds with explicit constants,
`2 N ⌈log₂ N⌉ + 5 N` and `2 N ⌊log₂ N⌋ + 7 N`. The formula is §6.2's, with one change: the chains
start from the empty segment, so `So(x) = x ∧ 0` and `Se(x) = ¬x ∨ 0` cost one leaf each (R8:
`So(x) = 0`, `Se(x) = ¬x`), and constants are not propagated. Its exact counts are therefore above
R8's: 293 leaves at `N = 21` and 118,817 at `N = 4,097` (by evaluation, outside this file),
against R8's 230 and 106,526, which are those of §6.2's formula with its constants propagated
(`So(x) = 0` removes the term `So(X₁) ∧ Pe(X₂)` when `|X₁| = 1`). The lower bound is §6.3's:
`∅ ∈ A` and `{v} ∈ B` (`[N] ∖ {v}` is a path with an even number of ports) differ only at `v`.

Not formalised: FR's `O(N log² N)` formula; the exact leaf counts of §6.2 and §9; the Khrapchenko
numbers of §6.3; whether the pair costs `Θ(N)` (open); the threshold-degree remark of §4.3.

Credits: the odd-run separator is FR's, its Lean form LO's; the chain formula and its bound are
R8's; formalised by LF.
-/

namespace OddRunFormula

open Finset M2 LessonSwitch CircuitTransfer DeMorgan OddRun

/-! ## Runs on a segment of a line -/

section Line

variable (y : ℕ → Bool)

/-- The segment `[a, a + n)` is all ones. -/
def FullOn (a n : ℕ) : Prop := ∀ t < n, y (a + t) = true

/-- The suffix run of the segment `[a, a + n)` has length `s` and is bounded by a zero of the
segment: `y i = false` at `i = a + n - 1 - s ≥ a`, and `y = true` on `i + 1, …, i + s`. -/
def IsSuf (a n s : ℕ) : Prop :=
  ∃ i, a ≤ i ∧ i + s + 1 = a + n ∧ y i = false ∧ ∀ t, 1 ≤ t → t ≤ s → y (i + t) = true

/-- The prefix run of the segment `[a, a + n)` has length `p` and is bounded by a zero of the
segment: `y = true` on `a, …, a + p - 1` and `y (a + p) = false`, with `p < n`. -/
def IsPre (a n p : ℕ) : Prop :=
  p < n ∧ y (a + p) = false ∧ ∀ t < p, y (a + t) = true

/-- The segment `[a, a + n)` has a run of ones of odd length bounded by two zeros of the
segment. -/
def OddIn (a n : ℕ) : Prop :=
  ∃ i ℓ, Odd ℓ ∧ a ≤ i ∧ i + ℓ + 1 < a + n ∧ y i = false ∧
    (∀ t, 1 ≤ t → t ≤ ℓ → y (i + t) = true) ∧ y (i + ℓ + 1) = false

/-- One more port at the right end. -/
theorem isSuf_succ {a n s : ℕ} : IsSuf y a (n + 1) s ↔
    (s = 0 ∧ y (a + n) = false) ∨ ∃ s', s = s' + 1 ∧ y (a + n) = true ∧ IsSuf y a n s' := by
  constructor
  · rintro ⟨i, hai, he, hi, hones⟩
    rcases s with _ | s'
    · refine Or.inl ⟨rfl, ?_⟩
      rwa [show a + n = i by omega]
    · refine Or.inr ⟨s', rfl, ?_, i, hai, by omega, hi, fun t h1 h2 => hones t h1 (by omega)⟩
      have h := hones (s' + 1) (by omega) le_rfl
      rwa [show i + (s' + 1) = a + n by omega] at h
  · rintro (⟨rfl, h⟩ | ⟨s', rfl, h, i, hai, he, hi, hones⟩)
    · exact ⟨a + n, by omega, by omega, h, fun t h1 h2 => by omega⟩
    · refine ⟨i, hai, by omega, hi, fun t h1 h2 => ?_⟩
      rcases Nat.lt_or_ge t (s' + 1) with ht | ht
      · exact hones t h1 (by omega)
      · rwa [show i + t = a + n by omega]

/-- One more port at the left end. -/
theorem isPre_succ {a n p : ℕ} : IsPre y a (n + 1) p ↔
    (p = 0 ∧ y a = false) ∨ ∃ p', p = p' + 1 ∧ y a = true ∧ IsPre y (a + 1) n p' := by
  constructor
  · rintro ⟨hpn, hp, hones⟩
    rcases p with _ | p'
    · exact Or.inl ⟨rfl, by simpa using hp⟩
    · refine Or.inr ⟨p', rfl, by simpa using hones 0 (by omega), by omega, ?_, fun t ht => ?_⟩
      · rwa [show a + 1 + p' = a + (p' + 1) by omega]
      · rw [show a + 1 + t = a + (t + 1) by omega]
        exact hones (t + 1) (by omega)
  · rintro (⟨rfl, h⟩ | ⟨p', rfl, h, hpn, hp, hones⟩)
    · exact ⟨by omega, by simpa using h, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
    · refine ⟨by omega, by rwa [show a + (p' + 1) = a + 1 + p' by omega], fun t ht => ?_⟩
      rcases t with _ | t
      · simpa using h
      · rw [show a + (t + 1) = a + 1 + t by omega]
        exact hones t (by omega)

/-- A segment of at most one port has no odd run bounded by zeros. -/
theorem not_oddIn_of_le_one {a n : ℕ} (hn : n ≤ 1) : ¬ OddIn y a n := by
  rintro ⟨i, ℓ, ⟨m, rfl⟩, hai, hend, -⟩
  omega

/-- A run that crosses the cut between `[a, a + h)` and `[a + h, a + h + r)`. -/
theorem oddIn_of_cross {a h r s p : ℕ} (hsp : Odd (s + p)) (hsuf : IsSuf y a h s)
    (hpre : IsPre y (a + h) r p) : OddIn y a (h + r) := by
  obtain ⟨i, hai, he, hi, hones⟩ := hsuf
  obtain ⟨hpn, hpz, hpones⟩ := hpre
  refine ⟨i, s + p, hsp, hai, by omega, hi, fun t h1 h2 => ?_, ?_⟩
  · rcases Nat.lt_or_ge s t with hst | hst
    · rw [show i + t = a + h + (t - s - 1) by omega]
      exact hpones _ (by omega)
    · exact hones t h1 hst
  · rwa [show i + (s + p) + 1 = a + h + p by omega]

/-- **R8's splitting rule.** `X₁ X₂` has an odd run bounded by its zeros iff `X₁` has one, or
`X₂` has one, or the suffix run of `X₁` and the prefix run of `X₂` (both bounded by zeros) have
lengths of different parities. -/
theorem oddIn_add {a h r : ℕ} : OddIn y a (h + r) ↔ OddIn y a h ∨ OddIn y (a + h) r ∨
    ((∃ s, Odd s ∧ IsSuf y a h s) ∧ ∃ p, Even p ∧ IsPre y (a + h) r p) ∨
    ((∃ s, Even s ∧ IsSuf y a h s) ∧ ∃ p, Odd p ∧ IsPre y (a + h) r p) := by
  constructor
  · rintro ⟨i, ℓ, hℓ, hai, hend, hi, hones, hE⟩
    by_cases h1 : i + ℓ + 1 < a + h
    · exact Or.inl ⟨i, ℓ, hℓ, hai, h1, hi, hones, hE⟩
    by_cases h2 : a + h ≤ i
    · exact Or.inr (Or.inl ⟨i, ℓ, hℓ, h2, by omega, hi, hones, hE⟩)
    have hsuf : IsSuf y a h (a + h - 1 - i) :=
      ⟨i, hai, by omega, hi, fun t h1' h2' => hones t h1' (by omega)⟩
    have hpre : IsPre y (a + h) r (i + ℓ + 1 - (a + h)) := by
      refine ⟨by omega, ?_, fun t ht => ?_⟩
      · rwa [show a + h + (i + ℓ + 1 - (a + h)) = i + ℓ + 1 by omega]
      · rw [show a + h + t = i + (a + h - i + t) by omega]
        exact hones _ (by omega) (by omega)
    have hsum : (a + h - 1 - i) + (i + ℓ + 1 - (a + h)) = ℓ := by omega
    rw [← hsum] at hℓ
    rcases Nat.even_or_odd (a + h - 1 - i) with hs | hs
    · exact Or.inr (Or.inr (Or.inr ⟨⟨_, hs, hsuf⟩, _, (Nat.odd_add'.1 hℓ).2 hs, hpre⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨⟨_, hs, hsuf⟩, _, (Nat.odd_add.1 hℓ).1 hs, hpre⟩))
  · rintro (⟨i, ℓ, hℓ, hai, hend, hi, hones, hE⟩ | ⟨i, ℓ, hℓ, hai, hend, hi, hones, hE⟩ |
      ⟨⟨s, hs, hsuf⟩, p, hp, hpre⟩ | ⟨⟨s, hs, hsuf⟩, p, hp, hpre⟩)
    · exact ⟨i, ℓ, hℓ, hai, by omega, hi, hones, hE⟩
    · exact ⟨i, ℓ, hℓ, by omega, by omega, hi, hones, hE⟩
    · exact oddIn_of_cross y (hs.add_even hp) hsuf hpre
    · exact oddIn_of_cross y (hs.add_odd hp) hsuf hpre

end Line

/-! ## R8's formulas on a segment -/

section Formulas

variable {α : Type} (e : ℕ → α)

/-- `Full` on the segment `[a, a + n)` of ports `e a, …, e (a + n - 1)`: the AND of the positive
literals (`n` leaves). -/
def fullF (a : ℕ) : ℕ → Formula α
  | 0 => .const true
  | n + 1 => .and (fullF a n) (.lit (e (a + n)) true)

/-- R8's chain for the suffix run of `[a, a + n)`: the pair `(So, Se)`, "not all ones and the
suffix run is odd", resp. "even". `So(X′x) = x ∧ Se(X′)`, `Se(X′x) = ¬x ∨ So(X′)`, and both are
`0` on the empty segment. -/
def sufF (a : ℕ) : ℕ → Formula α × Formula α
  | 0 => (.const false, .const false)
  | n + 1 => (.and (.lit (e (a + n)) true) (sufF a n).2,
      .or (.lit (e (a + n)) false) (sufF a n).1)

/-- The same chain from the left, for the prefix run: the pair `(Po, Pe)`. -/
def preF : ℕ → ℕ → Formula α × Formula α
  | _, 0 => (.const false, .const false)
  | a, n + 1 => (.and (.lit (e a) true) (preF (a + 1) n).2,
      .or (.lit (e a) false) (preF (a + 1) n).1)

/-- R8's divide-and-conquer formula for `Odd` on `[a, a + n)`: split at `h = ⌊n/2⌋` and use
`Odd(X₁X₂) = Odd(X₁) ∨ Odd(X₂) ∨ (So(X₁) ∧ Pe(X₂)) ∨ (Se(X₁) ∧ Po(X₂))`; `0` if `n ≤ 1`. -/
def oddF (a n : ℕ) : Formula α :=
  if h : n ≤ 1 then .const false else
    .or (.or (oddF a (n / 2)) (oddF (a + n / 2) (n - n / 2)))
      (.or (.and (sufF e a (n / 2)).1 (preF e (a + n / 2) (n - n / 2)).2)
        (.and (sufF e a (n / 2)).2 (preF e (a + n / 2) (n - n / 2)).1))
termination_by n
decreasing_by all_goals omega

variable (x : α → Bool)

/-- `Full` computes "all ones" on the segment. -/
theorem eval_fullF (a : ℕ) : ∀ n, (fullF e a n).eval x = true ↔ FullOn (fun j => x (e j)) a n
  | 0 => by simp [fullF, Formula.eval, FullOn]
  | n + 1 => by
    rw [fullF, Formula.eval, Bool.and_eq_true, eval_fullF a n]
    simp only [Formula.eval, beq_iff_eq, FullOn]
    constructor
    · rintro ⟨h, h'⟩ t ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      exacts [h t ht, h']
    · intro h
      exact ⟨fun t ht => h t (by omega), h n (by omega)⟩

/-- The suffix chain computes `(So, Se)`: "not all ones, suffix run odd", resp. "even". -/
theorem eval_sufF (a : ℕ) : ∀ n,
    ((sufF e a n).1.eval x = true ↔ ∃ s, Odd s ∧ IsSuf (fun j => x (e j)) a n s) ∧
      ((sufF e a n).2.eval x = true ↔ ∃ s, Even s ∧ IsSuf (fun j => x (e j)) a n s)
  | 0 => by
    refine ⟨⟨fun h => absurd h (by simp [sufF, Formula.eval]), ?_⟩,
      ⟨fun h => absurd h (by simp [sufF, Formula.eval]), ?_⟩⟩ <;>
    · rintro ⟨s, -, i, hai, he, -⟩
      omega
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := eval_sufF a n
    simp only [sufF, Formula.eval, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ih1, ih2,
      isSuf_succ]
    constructor
    · constructor
      · rintro ⟨hy, s, hs, hsuf⟩
        exact ⟨s + 1, hs.add_one, Or.inr ⟨s, rfl, hy, hsuf⟩⟩
      · rintro ⟨s, hs, ⟨rfl, -⟩ | ⟨s', rfl, hy, hsuf⟩⟩
        · exact absurd hs (by decide)
        · exact ⟨hy, s', Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hs), hsuf⟩
    · constructor
      · rintro (hy | ⟨s, hs, hsuf⟩)
        · exact ⟨0, ⟨0, rfl⟩, Or.inl ⟨rfl, hy⟩⟩
        · cases hy : x (e (a + n))
          · exact ⟨0, ⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨s + 1, hs.add_one, Or.inr ⟨s, rfl, rfl, hsuf⟩⟩
      · rintro ⟨s, hs, ⟨rfl, hy⟩ | ⟨s', rfl, hy, hsuf⟩⟩
        · exact Or.inl hy
        · exact Or.inr ⟨s', Nat.not_even_iff_odd.1 (Nat.even_add_one.1 hs), hsuf⟩

/-- The prefix chain computes `(Po, Pe)`: "not all ones, prefix run odd", resp. "even". -/
theorem eval_preF : ∀ n a,
    ((preF e a n).1.eval x = true ↔ ∃ p, Odd p ∧ IsPre (fun j => x (e j)) a n p) ∧
      ((preF e a n).2.eval x = true ↔ ∃ p, Even p ∧ IsPre (fun j => x (e j)) a n p)
  | 0, a => by
    refine ⟨⟨fun h => absurd h (by simp [preF, Formula.eval]), ?_⟩,
      ⟨fun h => absurd h (by simp [preF, Formula.eval]), ?_⟩⟩ <;>
    · rintro ⟨p, -, hp, -⟩
      exact absurd hp (Nat.not_lt_zero p)
  | n + 1, a => by
    obtain ⟨ih1, ih2⟩ := eval_preF n (a + 1)
    simp only [preF, Formula.eval, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ih1, ih2,
      isPre_succ]
    constructor
    · constructor
      · rintro ⟨hy, p, hp, hpre⟩
        exact ⟨p + 1, hp.add_one, Or.inr ⟨p, rfl, hy, hpre⟩⟩
      · rintro ⟨p, hp, ⟨rfl, -⟩ | ⟨p', rfl, hy, hpre⟩⟩
        · exact absurd hp (by decide)
        · exact ⟨hy, p', Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hp), hpre⟩
    · constructor
      · rintro (hy | ⟨p, hp, hpre⟩)
        · exact ⟨0, ⟨0, rfl⟩, Or.inl ⟨rfl, hy⟩⟩
        · cases hy : x (e a)
          · exact ⟨0, ⟨0, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨p + 1, hp.add_one, Or.inr ⟨p, rfl, rfl, hpre⟩⟩
      · rintro ⟨p, hp, ⟨rfl, hy⟩ | ⟨p', rfl, hy, hpre⟩⟩
        · exact Or.inl hy
        · exact Or.inr ⟨p', Nat.not_even_iff_odd.1 (Nat.even_add_one.1 hp), hpre⟩

/-- `So` computes "not all ones, suffix run odd". -/
theorem eval_so (a n : ℕ) :
    (sufF e a n).1.eval x = true ↔ ∃ s, Odd s ∧ IsSuf (fun j => x (e j)) a n s :=
  (eval_sufF e x a n).1

/-- `Se` computes "not all ones, suffix run even". -/
theorem eval_se (a n : ℕ) :
    (sufF e a n).2.eval x = true ↔ ∃ s, Even s ∧ IsSuf (fun j => x (e j)) a n s :=
  (eval_sufF e x a n).2

/-- `Po` computes "not all ones, prefix run odd". -/
theorem eval_po (a n : ℕ) :
    (preF e a n).1.eval x = true ↔ ∃ p, Odd p ∧ IsPre (fun j => x (e j)) a n p :=
  (eval_preF e x n a).1

/-- `Pe` computes "not all ones, prefix run even". -/
theorem eval_pe (a n : ℕ) :
    (preF e a n).2.eval x = true ↔ ∃ p, Even p ∧ IsPre (fun j => x (e j)) a n p :=
  (eval_preF e x n a).2

/-- **`oddF` computes `Odd`** on every segment. -/
theorem eval_oddF (n : ℕ) : ∀ a, (oddF e a n).eval x = true ↔ OddIn (fun j => x (e j)) a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    rw [oddF]
    split_ifs with hn
    · simp only [Formula.eval]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_oddIn_of_le_one _ hn)⟩
    · have hsplit := oddIn_add (fun j => x (e j)) (a := a) (h := n / 2) (r := n - n / 2)
      rw [show n / 2 + (n - n / 2) = n by omega] at hsplit
      rw [hsplit]
      simp only [Formula.eval, Bool.or_eq_true, Bool.and_eq_true, ih _ (by omega : n / 2 < n),
        ih _ (by omega : n - n / 2 < n), eval_so, eval_se, eval_po, eval_pe, or_assoc]

/-- `Full` has `n` leaves. -/
theorem leaves_fullF (a : ℕ) : ∀ n, (fullF e a n).leaves = n
  | 0 => rfl
  | n + 1 => by rw [fullF, Formula.leaves, leaves_fullF a n]; rfl

/-- `So` and `Se` have `n` leaves each. -/
theorem leaves_sufF (a : ℕ) : ∀ n, (sufF e a n).1.leaves = n ∧ (sufF e a n).2.leaves = n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := leaves_sufF a n
    simp only [sufF, Formula.leaves, h1, h2]
    omega

/-- `Po` and `Pe` have `n` leaves each. -/
theorem leaves_preF : ∀ n a, (preF e a n).1.leaves = n ∧ (preF e a n).2.leaves = n
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, a => by
    obtain ⟨h1, h2⟩ := leaves_preF n (a + 1)
    simp only [preF, Formula.leaves, h1, h2]
    omega

/-- **`oddF` has at most `2 n d` leaves on a segment of `n ≤ 2^d` ports**: each level of the
recursion adds `2n` leaves (the four chains). -/
theorem leaves_oddF (d : ℕ) : ∀ a n, n ≤ 2 ^ d → (oddF e a n).leaves ≤ 2 * n * d := by
  induction d with
  | zero =>
    intro a n hn
    rw [oddF]
    split_ifs with h1
    · exact Nat.zero_le _
    · rw [pow_zero] at hn
      omega
  | succ d ih =>
    intro a n hn
    rw [oddF]
    split_ifs with h1
    · exact Nat.zero_le _
    · rw [pow_succ] at hn
      have hA := ih a (n / 2) (by omega)
      have hB := ih (a + n / 2) (n - n / 2) (by omega)
      have hs := leaves_sufF e a (n / 2)
      have hp := leaves_preF e (n - n / 2) (a + n / 2)
      simp only [Formula.leaves, hs.1, hs.2, hp.1, hp.2]
      have hn' : n / 2 + (n - n / 2) = n := by omega
      nlinarith

end Formulas

/-! ## The odd cycle -/

section Cycle

variable {k : ℕ}

/-- The port at position `j` of the cycle `Fin (2k+1)` unrolled from the port `0`. -/
def cyc (k j : ℕ) : Fin (2 * k + 1) := Fin.ofNat (2 * k + 1) j

/-- The position `i + j` is the port `j` steps after `i`. -/
theorem cyc_add_val (i : Fin (2 * k + 1)) (j : ℕ) :
    cyc k (i.val + j) = i + Fin.ofNat (2 * k + 1) j := by
  rw [cyc, ofNat_add', Fin.ofNat_val_eq_self]

/-- The unrolled cycle has period `2k+1`. -/
theorem cyc_add_period (t : ℕ) : cyc k (t + (2 * k + 1)) = cyc k t := by
  rw [cyc, cyc, ofNat_add', Fin.ofNat_self, add_zero]

/-- **R8's formula for the odd-run test** on the cycle cut at the port `0` (`N = 2k+1`):
`OddRun = Full ∨ Odd ∨ (So ∧ Pe) ∨ (Se ∧ Po)` on the segment of all `N` ports; the last two terms
are the run that wraps around. -/
def oddRunF (k : ℕ) : Formula (Fin (2 * k + 1)) :=
  .or (.or (fullF (cyc k) 0 (2 * k + 1)) (oddF (cyc k) 0 (2 * k + 1)))
    (.or (.and (sufF (cyc k) 0 (2 * k + 1)).1 (preF (cyc k) 0 (2 * k + 1)).2)
      (.and (sufF (cyc k) 0 (2 * k + 1)).2 (preF (cyc k) 0 (2 * k + 1)).1))

/-- The odd-run test read on the cycle cut at `0`, for bits `y` of period `2k+1`. -/
theorem hasOddRun_iff_of_line {w : Finset (Fin (2 * k + 1))} {y : ℕ → Bool}
    (hmem : ∀ (i : Fin (2 * k + 1)) (j : ℕ),
      i + Fin.ofNat (2 * k + 1) j ∈ w ↔ y (i.val + j) = true)
    (hper : ∀ t, y (t + (2 * k + 1)) = y t) :
    HasOddRun w ↔ (FullOn y 0 (2 * k + 1) ∨ OddIn y 0 (2 * k + 1)) ∨
      ((∃ s, Odd s ∧ IsSuf y 0 (2 * k + 1) s) ∧ ∃ p, Even p ∧ IsPre y 0 (2 * k + 1) p) ∨
      ((∃ s, Even s ∧ IsSuf y 0 (2 * k + 1) s) ∧ ∃ p, Odd p ∧ IsPre y 0 (2 * k + 1) p) := by
  have hmem0 : ∀ i : Fin (2 * k + 1), i ∈ w ↔ y i.val = true := fun i => by
    simpa using hmem i 0
  constructor
  · rintro (hfull | ⟨i, ℓ, hℓ, hi, hrun, hend⟩)
    · refine Or.inl (Or.inl fun t ht => ?_)
      rw [zero_add]
      exact (hmem0 ⟨t, ht⟩).1 (hfull ▸ Finset.mem_univ _)
    · have hlt := run_length_lt hi hrun
      have hI := i.isLt
      have hi' : y i.val = false := by
        rw [← Bool.not_eq_true]
        exact fun h => hi ((hmem0 i).2 h)
      have hrun' : ∀ t, 1 ≤ t → t ≤ ℓ → y (i.val + t) = true := fun t h1 h2 =>
        (hmem i t).1 (hrun t h1 h2)
      have hend' : y (i.val + ℓ + 1) = false := by
        rw [← Bool.not_eq_true]
        exact fun h => hend ((hmem i (ℓ + 1)).2 h)
      by_cases hE : i.val + ℓ + 1 < 2 * k + 1
      · exact Or.inl (Or.inr ⟨i.val, ℓ, hℓ, Nat.zero_le _, by omega, hi', hrun', hend'⟩)
      have hsuf : IsSuf y 0 (2 * k + 1) (2 * k - i.val) :=
        ⟨i.val, Nat.zero_le _, by omega, hi', fun t h1 h2 => hrun' t h1 (by omega)⟩
      have hpre : IsPre y 0 (2 * k + 1) (i.val + ℓ + 1 - (2 * k + 1)) := by
        refine ⟨by omega, ?_, fun t ht => ?_⟩
        · rw [zero_add, ← hper,
            show i.val + ℓ + 1 - (2 * k + 1) + (2 * k + 1) = i.val + ℓ + 1 by omega]
          exact hend'
        · rw [zero_add, ← hper, show t + (2 * k + 1) = i.val + (t + (2 * k + 1) - i.val) by omega]
          exact hrun' _ (by omega) (by omega)
      have hsum : (2 * k - i.val) + (i.val + ℓ + 1 - (2 * k + 1)) = ℓ := by omega
      rw [← hsum] at hℓ
      rcases Nat.even_or_odd (2 * k - i.val) with hs | hs
      · exact Or.inr (Or.inr ⟨⟨_, hs, hsuf⟩, _, (Nat.odd_add'.1 hℓ).2 hs, hpre⟩)
      · exact Or.inr (Or.inl ⟨⟨_, hs, hsuf⟩, _, (Nat.odd_add.1 hℓ).1 hs, hpre⟩)
  · have wrap : ∀ s p, Odd (s + p) → IsSuf y 0 (2 * k + 1) s → IsPre y 0 (2 * k + 1) p →
        HasOddRun w := by
      rintro s p hsp ⟨i, -, he, hi, hones⟩ ⟨hpn, hpz, hpones⟩
      rw [zero_add] at hpz
      have hiN : i < 2 * k + 1 := by omega
      refine Or.inr ⟨⟨i, hiN⟩, s + p, hsp, fun h => ?_, fun j h1 h2 => ?_, fun h => ?_⟩
      · have h' := (hmem0 ⟨i, hiN⟩).1 h
        change y i = true at h'
        rw [hi] at h'
        exact Bool.noConfusion h'
      · refine (hmem ⟨i, hiN⟩ j).2 ?_
        change y (i + j) = true
        rcases Nat.lt_or_ge s j with hsj | hsj
        · have h' := hpones (j - s - 1) (by omega)
          rwa [zero_add, ← hper, show j - s - 1 + (2 * k + 1) = i + j by omega] at h'
        · exact hones j h1 hsj
      · have h' := (hmem ⟨i, hiN⟩ (s + p + 1)).1 h
        change y (i + (s + p + 1)) = true at h'
        rw [show i + (s + p + 1) = p + (2 * k + 1) by omega, hper, hpz] at h'
        exact Bool.noConfusion h'
    rintro ((hfull | ⟨i, ℓ, hℓ, -, hE, hi, hones, hend⟩) | ⟨⟨s, hs, hsuf⟩, p, hp, hpre⟩ |
      ⟨⟨s, hs, hsuf⟩, p, hp, hpre⟩)
    · refine Or.inl (Finset.eq_univ_of_forall fun q => (hmem0 q).2 ?_)
      have h := hfull q.val q.isLt
      rwa [zero_add] at h
    · have hiN : i < 2 * k + 1 := by omega
      refine Or.inr ⟨⟨i, hiN⟩, ℓ, hℓ, fun h => ?_, fun j h1 h2 => (hmem ⟨i, hiN⟩ j).2
        (hones j h1 h2), fun h => ?_⟩
      · have h' := (hmem0 ⟨i, hiN⟩).1 h
        change y i = true at h'
        rw [hi] at h'
        exact Bool.noConfusion h'
      · have h' := (hmem ⟨i, hiN⟩ (ℓ + 1)).1 h
        change y (i + (ℓ + 1)) = true at h'
        rw [← add_assoc, hend] at h'
        exact Bool.noConfusion h'
    · exact wrap s p (hs.add_even hp) hsuf hpre
    · exact wrap s p (hs.add_odd hp) hsuf hpre

/-- **R8's formula computes the odd-run test**: on the port bits of every state `w` of the cycle
`Fin (2k+1)`, `oddRunF k` is true iff `w` has an odd run (`OddRun.HasOddRun`). -/
theorem eval_oddRunF (w : Finset (Fin (2 * k + 1))) :
    (oddRunF k).eval (bitsOf w) = true ↔ HasOddRun w := by
  rw [hasOddRun_iff_of_line (y := fun j => bitsOf w (cyc k j)) (fun i j => ?_) (fun t => ?_)]
  · simp only [oddRunF, Formula.eval, Bool.or_eq_true, Bool.and_eq_true, eval_fullF, eval_oddF,
      eval_so, eval_se, eval_po, eval_pe]
  · simp only [bitsOf, cyc_add_val, decide_eq_true_eq]
  · simp only [cyc_add_period]

/-- **The size of R8's formula**: if `N = 2k+1 ≤ 2^d`, it has at most `2 N d + 5 N` leaves
(`N` for `Full`, `2 N d` for `Odd`, `4 N` for the four chains of the wrap-around run). -/
theorem leaves_oddRunF_le {d : ℕ} (hd : 2 * k + 1 ≤ 2 ^ d) :
    (oddRunF k).leaves ≤ 2 * (2 * k + 1) * d + 5 * (2 * k + 1) := by
  have h := leaves_oddF (cyc k) d 0 (2 * k + 1) hd
  have hs := leaves_sufF (cyc k) 0 (2 * k + 1)
  have hp := leaves_preF (cyc k) (2 * k + 1) 0
  simp only [oddRunF, Formula.leaves, leaves_fullF, hs.1, hs.2, hp.1, hp.2]
  omega

/-- **`L(OddRun) ≤ 2 N ⌈log₂ N⌉ + 5 N`**, `N = 2k+1`. -/
theorem leaves_oddRunF_le_clog :
    (oddRunF k).leaves ≤ 2 * (2 * k + 1) * Nat.clog 2 (2 * k + 1) + 5 * (2 * k + 1) :=
  leaves_oddRunF_le (Nat.le_pow_clog (by norm_num) _)

/-- **`L(OddRun) ≤ 2 N ⌊log₂ N⌋ + 7 N`**, `N = 2k+1`: R8's `2 N log₂ N + O(N)`. -/
theorem leaves_oddRunF_le_log :
    (oddRunF k).leaves ≤ 2 * (2 * k + 1) * Nat.log 2 (2 * k + 1) + 7 * (2 * k + 1) := by
  have h := leaves_oddRunF_le (k := k) (d := Nat.log 2 (2 * k + 1) + 1)
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  nlinarith

/-! ## Separation and the two bounds -/

/-- **R8's formula separates the pair of the odd cycle**, for every `k ≥ 1`, in the orientation
of FORMULA-RUNGS (`false` on the port bits of `A`, `true` on those of `B`), i.e.
`SeparatesStates B A`. -/
theorem oddRunF_separates (hk : 0 < k) :
    SeparatesStates (arrowB (cycleCurriculum k)) (arrowA (cycleCurriculum k))
      (oddRunF k).eval := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← bitsOf_stateOf x, eval_oddRunF]
    exact hasOddRun_of_mem_arrowB hk hx
  · rw [← bitsOf_stateOf x]
    cases h : (oddRunF k).eval (bitsOf (stateOf x))
    · rfl
    · exact absurd ((eval_oddRunF _).1 h) (not_hasOddRun_of_mem_arrowA hk hx)

/-- **The odd-cycle pair has a constant-free formula separator with at most
`2 N ⌈log₂ N⌉ + 5 N` leaves** (`N = 2k+1`, `k ≥ 1`), in the orientation of
`CircuitTransfer.SeparatesStates` (`true` on `A`): the De Morgan dual of `oddRunF k`, with its
constants removed. -/
theorem exists_formula_separator (hk : 0 < k) :
    ∃ F : Formula (Fin (2 * k + 1)), F.ConstFree ∧
      SeparatesStates (arrowA (cycleCurriculum k)) (arrowB (cycleCurriculum k)) F.eval ∧
        F.leaves ≤ 2 * (2 * k + 1) * Nat.clog 2 (2 * k + 1) + 5 * (2 * k + 1) := by
  have hsep : SeparatesStates (arrowA (cycleCurriculum k)) (arrowB (cycleCurriculum k))
      (oddRunF k).neg.eval := by
    have he : (oddRunF k).neg.eval = fun x => !(oddRunF k).eval x :=
      funext fun x => Formula.eval_neg _ x
    rw [he]
    exact separatesStates_not (oddRunF_separates hk)
  obtain ⟨F, hFe, hFl, -, hF⟩ := Formula.exists_constFree (oddRunF k).neg
  have hsepF : SeparatesStates (arrowA (cycleCurriculum k)) (arrowB (cycleCurriculum k))
      F.eval := by
    rw [hFe]
    exact hsep
  refine ⟨F, ?_, hsepF, hFl.trans ((Formula.leaves_neg _).le.trans leaves_oddRunF_le_clog)⟩
  rcases hF with ⟨c, rfl⟩ | hF
  · exact (SeparatesEither.ne (Or.inl hsepF) (empty_mem_arrowA _) (univ_mem_arrowB _)) rfl
  · exact hF

/-- On the odd cycle, `[N] ∖ {v}` (a path with an even number of ports) is a packing union. -/
theorem compl_singleton_mem_arrowA (hk : 0 < k) (v : Fin (2 * k + 1)) :
    univ \ {v} ∈ arrowA (cycleCurriculum k) := by
  rw [OddRun.mem_arrowA_iff hk]
  rintro (h | ⟨i, ℓ, hℓ, hi, hrun, hend⟩)
  · have hv : v ∈ univ \ {v} := by rw [h]; exact Finset.mem_univ v
    simp at hv
  · have hlt := run_length_lt hi hrun
    have hi' : i = v := by simpa using hi
    have he : i + Fin.ofNat (2 * k + 1) (ℓ + 1) = i := by
      have h' : i + Fin.ofNat (2 * k + 1) (ℓ + 1) = v := by simpa using hend
      rw [h', hi']
    have h0 : (ℓ + 1) % (2 * k + 1) = 0 := by
      have h' := congrArg Fin.val (add_eq_left.1 he)
      simpa [Fin.val_ofNat] using h'
    obtain ⟨m, rfl⟩ := hℓ
    by_cases hlt' : 2 * m + 1 + 1 < 2 * k + 1
    · rw [Nat.mod_eq_of_lt hlt'] at h0
      omega
    · omega

/-- On the odd cycle, every singleton `{v}` lies in `B`. -/
theorem singleton_mem_arrowB (hk : 0 < k) (v : Fin (2 * k + 1)) :
    {v} ∈ arrowB (cycleCurriculum k) :=
  compl_singleton_mem_arrowA hk v

/-- **Every separator of the odd-cycle pair reads every port** (`k ≥ 1`, either orientation, any
function): `∅ ∈ A` and `{v} ∈ B` differ only at `v`. -/
theorem eq_univ_of_separates (hk : 0 < k) {f : (Fin (2 * k + 1) → Bool) → Bool}
    (hf : SeparatesEither (arrowA (cycleCurriculum k)) (arrowB (cycleCurriculum k)) f)
    {S : Finset (Fin (2 * k + 1))} (hS : DependsOn f (S : Set (Fin (2 * k + 1)))) :
    S = univ := by
  refine Finset.eq_univ_of_forall fun v => ?_
  obtain ⟨p, hp, hne⟩ := hf.exists_ne hS (empty_mem_arrowA _) (singleton_mem_arrowB hk v)
  have hpv : p = v := by simpa using hne
  exact hpv ▸ hp

/-- **Every formula separator of the odd-cycle pair has at least `N = 2k+1` leaves.** -/
theorem le_leaves_of_separates (hk : 0 < k) {F : Formula (Fin (2 * k + 1))}
    (hF : SeparatesEither (arrowA (cycleCurriculum k)) (arrowB (cycleCurriculum k)) F.eval) :
    2 * k + 1 ≤ F.leaves := by
  have h := eq_univ_of_separates hk hF F.dependsOn_eval
  have h' := F.card_vars_le_leaves
  rwa [h, Finset.card_univ, Fintype.card_fin] at h'

/-- **The formula cost of the odd-cycle pair lies between `N` and `2 N ⌈log₂ N⌉ + 5 N`**
(`N = 2k+1`, `k ≥ 1`; FORMULA-RUNGS §6.2–6.3). -/
theorem formula_cost_bounds (hk : 0 < k) :
    (∃ F : Formula (Fin (2 * k + 1)), F.ConstFree ∧
      SeparatesStates (arrowA (cycleCurriculum k)) (arrowB (cycleCurriculum k)) F.eval ∧
        F.leaves ≤ 2 * (2 * k + 1) * Nat.clog 2 (2 * k + 1) + 5 * (2 * k + 1)) ∧
    ∀ F : Formula (Fin (2 * k + 1)),
      SeparatesEither (arrowA (cycleCurriculum k)) (arrowB (cycleCurriculum k)) F.eval →
        2 * k + 1 ≤ F.leaves :=
  ⟨exists_formula_separator hk, fun _ hF => le_leaves_of_separates hk hF⟩

end Cycle

end OddRunFormula

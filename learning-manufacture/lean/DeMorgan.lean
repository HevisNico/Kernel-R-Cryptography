import CircuitTransfer
import PinnedSplit
import RankBounds
import Mathlib.Logic.Function.DependsOn

/-! # De Morgan formulas and the linear bound for the instance curriculum `C_b`

Formalises the formula model of §1.1 of `last-gate/FORMULA-RUNGS.md` and its linear bound (§2):
Proposition 4.1 (every separator reads an unsatisfiable set of blocks), its tightness as a block
count (§2.2, R8) and Proposition 4.2 (no essential port), with KB's Lemma H′ (§1.2) in block form.
It changes no existing file.

Setting. A De Morgan formula over the ports `α` (`Formula α`) has at its leaves the literals `x_p`
(`lit p true`) and `¬x_p` (`lit p false`) or constants, and binary AND and OR gates inside.
`F.eval x` is its value on the port bits `x : α → Bool`, `F.leaves` its number of literal leaves
(the formula size `L`; a constant leaf counts `0`), and `F.vars` the set of ports that label a
literal leaf. A function `f` of the port bits depends only on the ports of `S` when
`DependsOn f S` (Mathlib). The pair is that of `ArrowPair.lean`, `A_C = arrowA c` (the packing
unions, lived states) and `B_C = arrowB c` (their complements), for the instance curriculum
`C_b = curriculum W b` of `GadgetCurriculum.lean` (ports `Port m G`, blocks `blocks T`,
`touched S` the set of constraints whose block meets `S`, satisfiability `SatisfiableOn W b T`).
A function read on port bits separates the pair if `CircuitTransfer.SeparatesStates A_C B_C f`
(`true` on the port bits of `A_C`, `false` on those of `B_C`) or `SeparatesStates B_C A_C f` (the
orientation of FORMULA-RUNGS): `SeparatesEither`. `MinDel` is `PinnedSplit.minDel W b`, the least
number of constraints whose deletion makes `b` satisfiable.

Main results
1. The model. `Formula.eval_congr`, `Formula.dependsOn_eval` : the value depends only on the ports
   read; `Formula.card_vars_le_leaves` : `|vars F| ≤ leaves F`; `Formula.neg`, the De Morgan dual
   (`eval_neg`, `leaves_neg`, `vars_neg`); `Formula.exists_constFree` : every formula is equivalent
   to a constant or to a constant-free formula (`ConstFree`) with no more leaves and no more ports,
   so `leaves` is the usual size on non-constant functions; `Formula.exists_eval_eq` : a function
   that depends only on the ports of `S` is computed by a formula reading only ports of `S`
   (Shannon expansion, size not bounded).
2. Separators. `SeparatesEither.ne`, `SeparatesEither.exists_ne` : a separator that depends only on
   the ports of `S` sees, in `S`, a port where `a ∈ 𝒜` and `w ∈ ℬ` differ; `separatesStates_not`.
3. Proposition 4.1. `not_satisfiableOn_touched` : if `f` separates `(A_C, B_C)` and depends only on
   the ports of `S`, then `touched S` is unsatisfiable. `not_satisfiableOn_touched_vars` : for a
   formula separator `F`, the set `R = touched F.vars` of the constraints whose block contains a
   port read by `F` is unsatisfiable. `succ_le_card_touched` : if every set of at most `s`
   constraints is satisfiable, `F` reads ports of at least `s + 1` distinct blocks;
   `succ_le_leaves` : `s + 1 ≤ leaves F`, i.e. `L_sep ≥ s_sat + 1`.
4. Tightness as a block count (§2.2, R8). `exists_separator_subset_blocks` : for unsatisfiable `T`,
   the junta `I_T` (Step 7 of LINEAR-INVARIANTS, `invariant_junta_blocks` of `RankBounds.lean`) is
   a formula separator reading only ports of `blocks(T)`. `exists_separator_card_touched` : if `b`
   is unsatisfiable, with satisfiability width `s`, some formula separator reads ports of exactly
   `s + 1` blocks.
5. Lemma H′ and Proposition 4.2. `satisfiableOn_of_agree` : if `a ∈ A_C` and `w ∈ B_C` agree on
   `blocks(T)`, then `T` is satisfiable (Lemma 1(a), `satisfiableOn_of_traceCover`).
   `minDel_le_of_agree` : Proposition 4.2, if they agree outside `blocks(T)`, then `MinDel ≤ |T|`.
   `minDel_le_card_touched_symmDiff` : Lemma H′ in block form, the ports of `a ∆ w` meet at least
   `MinDel` blocks, so `|a ∆ w| ≥ MinDel`. `exists_separator_disjoint_blocks` : for `|T| < MinDel`
   some formula separator reads no port of `blocks(T)`. `exists_separator_not_mem` : if
   `MinDel ≥ 2`, every port is ignored by some formula separator.

Comparison with the paper
- The paper fixes `|G| ≥ 3` and an unsatisfiable `b`; no result here needs either (if `b` is
  satisfiable, the pair meets and has no separator). Proposition 4.1 is proved for separators in
  either orientation and for every function (`DependsOn`), and the width enters as "every set of
  at most `s` constraints is satisfiable", for any such `s` (`s_sat` is the largest).
- Lemma H′ is stated in CIRCUIT-RUNGS §5.5 with "needs `|G| ≥ 3`" (two `Var` lessons of one
  variable overlap). Its block form, hence Proposition 4.2, holds for every finite group: Lemma
  1(a) applies to the traces of a packing of `a` and of a packing of `[N] ∖ w`, as it does for
  `MinDel ≤ D₀` in `PinnedSplit.lean`.
- The separators of §2.2 and of Proposition 4.2 are the paper's (`I_T`; "the restriction to the
  ports outside `blocks(T)` lies in the projection of `A_C`"), in the orientation `true` on `A_C`
  (the paper's `¬I_T` and its projection of `B_C`). Both are written as formulas by Shannon
  expansion, whose size is not bounded, as in the paper.
- `leaves` counts literal leaves only; constants are free, and `exists_constFree` removes them
  without adding a leaf.

Not formalised: the circuit form of Proposition 4.1 (a fan-in-2 circuit separator has at least
`s_sat` gates, by pruning; there is no fan-in-2 gate count here); the constants of §2.1
(`s_sat ≥ n/3600` w.h.p., `L_sep ≥ N/873,600` for `A₅`); the formula size of `I_T`; the
sensitivity remarks after Proposition 4.2; §§3–5 and 7–8 of FORMULA-RUNGS.

Credits: the theory is FR's, the tightness as a block count R8's; formalised by LF.
-/

namespace DeMorgan

open Finset M2 GadgetCurriculum CircuitTransfer
open scoped symmDiff

/-! ## De Morgan formulas -/

/-- A **De Morgan formula** over the ports `α`: the leaves are literals, `x_p` (`lit p true`) or
`¬x_p` (`lit p false`), or constants; the inner gates are binary ANDs and ORs. -/
inductive Formula (α : Type*)
  /-- The literal `x_p` (`b = true`) or `¬x_p` (`b = false`). -/
  | lit (p : α) (b : Bool)
  /-- A constant leaf. -/
  | const (b : Bool)
  /-- A binary AND gate. -/
  | and (F G : Formula α)
  /-- A binary OR gate. -/
  | or (F G : Formula α)

namespace Formula

variable {α : Type*}

/-- The value of a formula on the port bits `x`: the literal `lit p b` is true iff `x p = b`. -/
def eval : Formula α → (α → Bool) → Bool
  | lit p b, x => x p == b
  | const b, _ => b
  | and F G, x => F.eval x && G.eval x
  | or F G, x => F.eval x || G.eval x

/-- **The size of a formula**: its number of literal leaves. Constant leaves count `0`
(`exists_constFree`: they can be removed without adding a leaf). -/
def leaves : Formula α → ℕ
  | lit _ _ => 1
  | const _ => 0
  | and F G => F.leaves + G.leaves
  | or F G => F.leaves + G.leaves

/-- The ports read by a formula: those that label a literal leaf. -/
def vars [DecidableEq α] : Formula α → Finset α
  | lit p _ => {p}
  | const _ => ∅
  | and F G => F.vars ∪ G.vars
  | or F G => F.vars ∪ G.vars

/-- A formula is constant-free if none of its leaves is a constant. -/
def ConstFree : Formula α → Prop
  | lit _ _ => True
  | const _ => False
  | and F G => F.ConstFree ∧ G.ConstFree
  | or F G => F.ConstFree ∧ G.ConstFree

/-- The De Morgan dual: AND and OR exchanged, every literal and constant negated. -/
def neg : Formula α → Formula α
  | lit p b => lit p (!b)
  | const b => const (!b)
  | and F G => or F.neg G.neg
  | or F G => and F.neg G.neg

section Basic

variable [DecidableEq α]

/-- **The value depends only on the ports read.** -/
theorem eval_congr : ∀ (F : Formula α) {x y : α → Bool}, (∀ p ∈ F.vars, x p = y p) →
    F.eval x = F.eval y
  | lit p b, x, y, h => by rw [eval, eval, h p (Finset.mem_singleton_self p)]
  | const _, _, _, _ => rfl
  | and F G, x, y, h => by
    rw [eval, eval, eval_congr F fun p hp => h p (Finset.mem_union_left _ hp),
      eval_congr G fun p hp => h p (Finset.mem_union_right _ hp)]
  | or F G, x, y, h => by
    rw [eval, eval, eval_congr F fun p hp => h p (Finset.mem_union_left _ hp),
      eval_congr G fun p hp => h p (Finset.mem_union_right _ hp)]

/-- The same, in the form of Mathlib's `DependsOn`. -/
theorem dependsOn_eval (F : Formula α) : DependsOn F.eval (F.vars : Set α) :=
  fun _ _ h => F.eval_congr fun p hp => h p hp

/-- **A formula reads at most as many ports as it has leaves.** -/
theorem card_vars_le_leaves : ∀ F : Formula α, F.vars.card ≤ F.leaves
  | lit p b => by rw [vars, leaves, Finset.card_singleton]
  | const _ => by rw [vars, leaves, Finset.card_empty]
  | and F G => (Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_vars_le_leaves F) (card_vars_le_leaves G))
  | or F G => (Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_vars_le_leaves F) (card_vars_le_leaves G))

end Basic

/-- The dual computes the negation. -/
theorem eval_neg : ∀ (F : Formula α) (x : α → Bool), F.neg.eval x = !F.eval x
  | lit p b, x => by simp only [neg, eval]; cases x p <;> cases b <;> rfl
  | const _, _ => rfl
  | and F G, x => by rw [neg, eval, eval, eval_neg F, eval_neg G, Bool.not_and]
  | or F G, x => by rw [neg, eval, eval, eval_neg F, eval_neg G, Bool.not_or]

/-- The dual has the same leaves. -/
theorem leaves_neg : ∀ F : Formula α, F.neg.leaves = F.leaves
  | lit _ _ => rfl
  | const _ => rfl
  | and F G => by rw [neg, leaves, leaves, leaves_neg F, leaves_neg G]
  | or F G => by rw [neg, leaves, leaves, leaves_neg F, leaves_neg G]

/-- The dual reads the same ports. -/
theorem vars_neg [DecidableEq α] : ∀ F : Formula α, F.neg.vars = F.vars
  | lit _ _ => rfl
  | const _ => rfl
  | and F G => by rw [neg, vars, vars, vars_neg F, vars_neg G]
  | or F G => by rw [neg, vars, vars, vars_neg F, vars_neg G]

/-- The dual of a constant-free formula is constant-free. -/
theorem ConstFree.neg : ∀ {F : Formula α}, F.ConstFree → F.neg.ConstFree
  | lit _ _, _ => trivial
  | const _, h => h
  | and _ _, h => ⟨ConstFree.neg h.1, ConstFree.neg h.2⟩
  | or _ _, h => ⟨ConstFree.neg h.1, ConstFree.neg h.2⟩

/-- **Constants can be removed.** Every formula is equivalent to a constant or to a constant-free
formula with no more leaves and no more ports read. So `leaves` is the usual formula size `L`
(the least number of leaves of a formula with literals at the leaves) on every non-constant
function. -/
theorem exists_constFree [DecidableEq α] : ∀ F : Formula α, ∃ F' : Formula α,
    F'.eval = F.eval ∧ F'.leaves ≤ F.leaves ∧ F'.vars ⊆ F.vars ∧
      ((∃ b, F' = const b) ∨ F'.ConstFree)
  | lit p b => ⟨lit p b, rfl, le_rfl, subset_rfl, Or.inr trivial⟩
  | const b => ⟨const b, rfl, le_rfl, subset_rfl, Or.inl ⟨b, rfl⟩⟩
  | and F G => by
    obtain ⟨F', hFe, hFl, hFv, hF'⟩ := exists_constFree F
    obtain ⟨G', hGe, hGl, hGv, hG'⟩ := exists_constFree G
    have hl : F'.leaves + G'.leaves ≤ (and F G).leaves := Nat.add_le_add hFl hGl
    have hv : F'.vars ∪ G'.vars ⊆ (and F G).vars := Finset.union_subset_union hFv hGv
    rcases hF' with ⟨c, rfl⟩ | hF'
    · cases c
      · refine ⟨const false, ?_, Nat.zero_le _, Finset.empty_subset _, Or.inl ⟨false, rfl⟩⟩
        funext x; rw [eval, eval, ← hFe]; rfl
      · refine ⟨G', ?_, le_trans (by rw [leaves, Nat.zero_add]) hl,
          Finset.subset_union_right.trans hv, hG'⟩
        funext x; rw [eval, ← hFe, ← hGe]; rfl
    rcases hG' with ⟨c, rfl⟩ | hG'
    · cases c
      · refine ⟨const false, ?_, Nat.zero_le _, Finset.empty_subset _, Or.inl ⟨false, rfl⟩⟩
        funext x; rw [eval, eval, ← hGe, eval, Bool.and_false]
      · refine ⟨F', ?_, le_trans (by rw [leaves, Nat.add_zero]) hl,
          Finset.subset_union_left.trans hv, Or.inr hF'⟩
        funext x; rw [eval, ← hFe, ← hGe, eval, Bool.and_true]
    · refine ⟨and F' G', ?_, hl, hv, Or.inr ⟨hF', hG'⟩⟩
      funext x; rw [eval, eval, hFe, hGe]
  | or F G => by
    obtain ⟨F', hFe, hFl, hFv, hF'⟩ := exists_constFree F
    obtain ⟨G', hGe, hGl, hGv, hG'⟩ := exists_constFree G
    have hl : F'.leaves + G'.leaves ≤ (or F G).leaves := Nat.add_le_add hFl hGl
    have hv : F'.vars ∪ G'.vars ⊆ (or F G).vars := Finset.union_subset_union hFv hGv
    rcases hF' with ⟨c, rfl⟩ | hF'
    · cases c
      · refine ⟨G', ?_, le_trans (by rw [leaves, Nat.zero_add]) hl,
          Finset.subset_union_right.trans hv, hG'⟩
        funext x; rw [eval, ← hFe, ← hGe]; rfl
      · refine ⟨const true, ?_, Nat.zero_le _, Finset.empty_subset _, Or.inl ⟨true, rfl⟩⟩
        funext x; rw [eval, eval, ← hFe]; rfl
    rcases hG' with ⟨c, rfl⟩ | hG'
    · cases c
      · refine ⟨F', ?_, le_trans (by rw [leaves, Nat.add_zero]) hl,
          Finset.subset_union_left.trans hv, Or.inr hF'⟩
        funext x; rw [eval, ← hFe, ← hGe, eval, Bool.or_false]
      · refine ⟨const true, ?_, Nat.zero_le _, Finset.empty_subset _, Or.inl ⟨true, rfl⟩⟩
        funext x; rw [eval, eval, ← hGe, eval, Bool.or_true]
    · refine ⟨or F' G', ?_, hl, hv, Or.inr ⟨hF', hG'⟩⟩
      funext x; rw [eval, eval, hFe, hGe]

/-- **Every function of the ports of `S` is computed by a formula that reads only ports of `S`**
(Shannon expansion; its size is not bounded here). -/
theorem exists_eval_eq [DecidableEq α] (S : Finset α) :
    ∀ f : (α → Bool) → Bool, DependsOn f (S : Set α) →
      ∃ F : Formula α, F.eval = f ∧ F.vars ⊆ S := by
  induction S using Finset.induction_on with
  | empty =>
    intro f hf
    refine ⟨const (f fun _ => false), funext fun x => ?_, Finset.empty_subset _⟩
    exact hf fun p hp => absurd hp (Finset.notMem_empty p)
  | insert p S hpS ih =>
    intro f hf
    have hdep : ∀ c : Bool, DependsOn (fun x => f (Function.update x p c)) (S : Set α) := by
      intro c x y hxy
      refine hf fun q hq => ?_
      by_cases hqp : q = p
      · subst hqp; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hqp, Function.update_of_ne hqp]
        exact hxy q ((Finset.mem_coe.1 hq) |> Finset.mem_insert.1 |>.resolve_left hqp)
    obtain ⟨F₁, hF₁, hv₁⟩ := ih _ (hdep true)
    obtain ⟨F₀, hF₀, hv₀⟩ := ih _ (hdep false)
    refine ⟨or (and (lit p true) F₁) (and (lit p false) F₀), funext fun x => ?_, ?_⟩
    · have hx : ∀ c : Bool, x p = c → f (Function.update x p c) = f x := by
        rintro c rfl
        rw [Function.update_eq_self]
      simp only [eval, hF₁, hF₀]
      cases hc : x p
      · simp [hx false hc]
      · simp [hx true hc]
    · intro q hq
      simp only [vars, Finset.mem_union, Finset.mem_singleton] at hq
      rcases hq with (rfl | hq) | (rfl | hq)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hv₁ hq)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hv₀ hq)

end Formula

open Formula

/-! ## Separators read on port bits -/

section Separators

variable {α : Type} [Fintype α] [DecidableEq α]

/-- `f`, read on port bits, separates `𝒜` from `ℬ` in one orientation or the other:
`CircuitTransfer.SeparatesStates 𝒜 ℬ f` (`true` on `𝒜`, `false` on `ℬ`) or
`SeparatesStates ℬ 𝒜 f` (the orientation of FORMULA-RUNGS and CIRCUIT-RUNGS). -/
def SeparatesEither (𝒜 ℬ : Set (Finset α)) (f : (α → Bool) → Bool) : Prop :=
  SeparatesStates 𝒜 ℬ f ∨ SeparatesStates ℬ 𝒜 f

/-- A separator takes different values on the port bits of a state of `𝒜` and of a state of
`ℬ`. -/
theorem SeparatesEither.ne {𝒜 ℬ : Set (Finset α)} {f : (α → Bool) → Bool}
    (hf : SeparatesEither 𝒜 ℬ f) {a w : Finset α} (ha : a ∈ 𝒜) (hw : w ∈ ℬ) :
    f (bitsOf a) ≠ f (bitsOf w) := by
  have ha' : stateOf (bitsOf a) ∈ 𝒜 := by rw [stateOf_bitsOf]; exact ha
  have hw' : stateOf (bitsOf w) ∈ ℬ := by rw [stateOf_bitsOf]; exact hw
  rcases hf with h | h
  · rw [h.1 _ ha', h.2 _ hw']; exact fun h => Bool.noConfusion h
  · rw [h.2 _ ha', h.1 _ hw']; exact fun h => Bool.noConfusion h

/-- **A separator reads a port where the two states differ.** If `f` separates `𝒜` from `ℬ`
and depends only on the ports of `S`, then every `a ∈ 𝒜` and `w ∈ ℬ` differ at some port of
`S`. -/
theorem SeparatesEither.exists_ne {𝒜 ℬ : Set (Finset α)} {f : (α → Bool) → Bool}
    (hf : SeparatesEither 𝒜 ℬ f) {S : Finset α} (hS : DependsOn f (S : Set α)) {a w : Finset α}
    (ha : a ∈ 𝒜) (hw : w ∈ ℬ) : ∃ p ∈ S, ¬ (p ∈ a ↔ p ∈ w) := by
  by_contra h
  refine hf.ne ha hw (hS fun p hp => ?_)
  have hp' : p ∈ a ↔ p ∈ w := by
    by_contra hne
    exact h ⟨p, hp, hne⟩
  simp only [bitsOf, hp']

omit [DecidableEq α] in
/-- The negation of a separator separates in the other orientation. -/
theorem separatesStates_not {𝒜 ℬ : Set (Finset α)} {f : (α → Bool) → Bool}
    (hf : SeparatesStates 𝒜 ℬ f) : SeparatesStates ℬ 𝒜 fun x => !f x :=
  ⟨fun x hx => by show (!f x) = true; rw [hf.2 x hx]; rfl,
    fun x hx => by show (!f x) = false; rw [hf.1 x hx]; rfl⟩

end Separators

/-! ## The instance curriculum: Proposition 4.1 -/

section Curriculum

variable {n m : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- **Proposition 4.1, for any function.** If `f`, read on port bits, separates the pair
`(A_C, B_C)` of `C_b` and depends only on the ports of `S`, then the set `touched S` of the
constraints whose block contains a port of `S` is unsatisfiable. If `x` satisfied it, the lived
state `a = ∪π_x` (`packUnion`) would contain `blocks(touched S) ⊇ S` (Lemma 1(b)) and agree with
the full state `[N] ∈ B_C` on every port of `S`. -/
theorem not_satisfiableOn_touched {f : (Port m G → Bool) → Bool}
    (hf : SeparatesEither (arrowA (curriculum W b)) (arrowB (curriculum W b)) f)
    {S : Finset (Port m G)} (hS : DependsOn f (S : Set (Port m G))) :
    ¬ SatisfiableOn W b (touched S) := by
  rintro ⟨x, hx⟩
  obtain ⟨p, hp, hne⟩ := hf.exists_ne hS (packUnion_mem_arrowA hx) (univ_mem_arrowB _)
  exact hne (iff_of_true ((subset_blocks_touched S).trans (blocks_subset_packUnion _ x) hp)
    (Finset.mem_univ p))

/-- **Proposition 4.1.** If a De Morgan formula `F` separates the pair `(A_C, B_C)` of `C_b`
(either orientation), the set `R = touched F.vars` of the constraints whose block contains a port
read by `F` is unsatisfiable. -/
theorem not_satisfiableOn_touched_vars {F : Formula (Port m G)}
    (hF : SeparatesEither (arrowA (curriculum W b)) (arrowB (curriculum W b)) F.eval) :
    ¬ SatisfiableOn W b (touched F.vars) :=
  not_satisfiableOn_touched hF F.dependsOn_eval

/-- **Proposition 4.1, block count.** If every set of at most `s` constraints is satisfiable,
every formula separator of `(A_C, B_C)` reads ports of at least `s + 1` distinct blocks. -/
theorem succ_le_card_touched {s : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T) {F : Formula (Port m G)}
    (hF : SeparatesEither (arrowA (curriculum W b)) (arrowB (curriculum W b)) F.eval) :
    s + 1 ≤ (touched F.vars).card := by
  by_contra h
  exact not_satisfiableOn_touched_vars hF (hs _ (by omega))

/-- **Proposition 4.1, `L_sep ≥ s_sat + 1`.** If every set of at most `s` constraints is
satisfiable, every formula separator of `(A_C, B_C)` has at least `s + 1` leaves. -/
theorem succ_le_leaves {s : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T) {F : Formula (Port m G)}
    (hF : SeparatesEither (arrowA (curriculum W b)) (arrowB (curriculum W b)) F.eval) :
    s + 1 ≤ F.leaves :=
  (succ_le_card_touched hs hF).trans ((card_touched_le _).trans F.card_vars_le_leaves)

/-! ## Tightness as a block count (§2.2) -/

/-- **The junta `I_T` as a formula separator.** If `T` is unsatisfiable, some formula separator
of `(A_C, B_C)` (`true` on `A_C`) reads only ports of `blocks(T)`: the test "the trace on
`blocks(T)` is a disjoint union of traces of lessons" (`junta`, an invariant by Step 7,
`invariant_junta_blocks`), written as a formula. -/
theorem exists_separator_subset_blocks {T : Finset (Fin m)} (hT : ¬ SatisfiableOn W b T) :
    ∃ F : Formula (Port m G),
      SeparatesStates (arrowA (curriculum W b)) (arrowB (curriculum W b)) F.eval ∧
        F.vars ⊆ blocks T := by
  classical
  obtain ⟨hA, hB⟩ := ArrowInvariant.invariant_separates (invariant_junta_blocks hT)
  let f : (Port m G → Bool) → Bool := fun x =>
    decide (stateOf x ∈ junta (curriculum W b) (blocks T))
  have hf : DependsOn f ((blocks T : Finset (Port m G)) : Set (Port m G)) := by
    intro x y hxy
    refine decide_eq_decide.2 (mem_junta_congr ?_)
    ext q
    simp only [Finset.mem_inter, stateOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hq⟩; exact ⟨(hxy q hq) ▸ h, hq⟩
    · rintro ⟨h, hq⟩; exact ⟨(hxy q hq).symm ▸ h, hq⟩
  obtain ⟨F, hFf, hFv⟩ := exists_eval_eq _ f hf
  refine ⟨F, ⟨fun x hx => ?_, fun x hx => ?_⟩, hFv⟩
  · rw [hFf]; exact decide_eq_true (hA hx)
  · rw [hFf]; exact decide_eq_false fun h => Set.disjoint_left.1 hB h hx

/-- **Proposition 4.1 is tight as a block count** (R8, from Step 7 of LINEAR-INVARIANTS). If `b`
is unsatisfiable, with satisfiability width `s` (every `s` constraints are satisfiable), some
formula separator of `(A_C, B_C)` reads ports of exactly `s + 1` blocks. -/
theorem exists_separator_card_touched (h : ¬ Satisfiable W b) :
    ∃ s : ℕ, (∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T) ∧
      ∃ F : Formula (Port m G),
        SeparatesStates (arrowA (curriculum W b)) (arrowB (curriculum W b)) F.eval ∧
          (touched F.vars).card = s + 1 := by
  obtain ⟨s, T, hs, hTs, hT⟩ := exists_core h
  obtain ⟨F, hF, hFv⟩ := exists_separator_subset_blocks hT
  refine ⟨s, hs, F, hF, le_antisymm ?_ (succ_le_card_touched hs (Or.inl hF))⟩
  rw [← hTs]
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj
  exact mem_blocks.1 (hFv hq)

/-! ## Lemma H′ and Proposition 4.2 -/

/-- **Two sides that agree on `blocks(T)` make `T` satisfiable.** If `a ∈ A_C` and `w ∈ B_C`
agree on every port of `blocks(T)`, the lessons of a packing of `a` and of a packing of
`[N] ∖ w` have disjoint traces on `blocks(T)` covering it, so `T` is satisfiable (Lemma 1(a),
`satisfiableOn_of_traceCover`). No hypothesis on `G`. -/
theorem satisfiableOn_of_agree {a w : Finset (Port m G)} (ha : a ∈ arrowA (curriculum W b))
    (hw : w ∈ arrowB (curriculum W b)) {T : Finset (Fin m)}
    (h : ∀ q ∈ blocks T, (q ∈ a ↔ q ∈ w)) : SatisfiableOn W b T := by
  obtain ⟨P, hP, hdP, rfl⟩ := ha
  obtain ⟨Q, hQ, hdQ, hQU⟩ := hw
  refine satisfiableOn_of_traceCover (P := P ++ Q) ⟨fun L hL => ?_, ?_, fun q hq => ?_⟩
  · rcases List.mem_append.1 hL with hL | hL
    exacts [hP.subset hL, hQ.subset hL]
  · refine List.pairwise_append.2 ⟨hdP.imp fun hd => ?_, hdQ.imp fun hd => ?_,
      fun L hL L' hL' => ?_⟩
    · exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hd)
    · exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hd)
    · rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨hqL, hqB⟩ := Finset.mem_inter.1 hq
      have hqw : q ∈ w := (h q hqB).1 (subset_bigU hL hqL)
      have hq'' : q ∈ univ \ w := hQU ▸ subset_bigU hL' (Finset.mem_inter.1 hq').1
      exact (Finset.mem_sdiff.1 hq'').2 hqw
  · by_cases hqa : q ∈ bigU P
    · obtain ⟨L, hL, hqL⟩ := mem_bigU.1 hqa
      exact mem_bigU.2 ⟨L, List.mem_append_left _ hL, hqL⟩
    · have hq' : q ∈ bigU Q := by
        rw [hQU]
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ q, fun hqw => hqa ((h q hq).2 hqw)⟩
      obtain ⟨L, hL, hqL⟩ := mem_bigU.1 hq'
      exact mem_bigU.2 ⟨L, List.mem_append_right _ hL, hqL⟩

/-- **Proposition 4.2.** If `a ∈ A_C` and `w ∈ B_C` agree outside `blocks(T)`, then
`MinDel ≤ |T|`: the constraints outside `T` are satisfiable (`satisfiableOn_of_agree`). -/
theorem minDel_le_of_agree {a w : Finset (Port m G)} (ha : a ∈ arrowA (curriculum W b))
    (hw : w ∈ arrowB (curriculum W b)) {T : Finset (Fin m)}
    (h : ∀ q, q ∉ blocks T → (q ∈ a ↔ q ∈ w)) : PinnedSplit.minDel W b ≤ T.card := by
  refine Nat.sInf_le ⟨T, rfl, satisfiableOn_of_agree ha hw fun q hq => h q fun hqT => ?_⟩
  exact Finset.mem_compl.1 (mem_blocks.1 hq) (mem_blocks.1 hqT)

/-- **Lemma H′, block form, for every `G`.** For `a ∈ A_C` and `w ∈ B_C`, the ports of `a ∆ w`
meet at least `MinDel` blocks; in particular `|a ∆ w| ≥ MinDel`. -/
theorem minDel_le_card_touched_symmDiff {a w : Finset (Port m G)}
    (ha : a ∈ arrowA (curriculum W b)) (hw : w ∈ arrowB (curriculum W b)) :
    PinnedSplit.minDel W b ≤ (touched (a ∆ w)).card ∧ PinnedSplit.minDel W b ≤ (a ∆ w).card := by
  have h := minDel_le_of_agree ha hw (T := touched (a ∆ w)) fun q hq => by
    by_contra hne
    refine hq (subset_blocks_touched _ ?_)
    rw [Finset.mem_symmDiff]
    tauto
  exact ⟨h, h.trans (card_touched_le _)⟩

/-- **Proposition 4.2, the separator.** If `|T| < MinDel`, some formula separator of
`(A_C, B_C)` (`true` on `A_C`) reads no port of `blocks(T)`: "the state agrees outside `blocks(T)`
with some state of `A_C`", written as a formula. -/
theorem exists_separator_disjoint_blocks {T : Finset (Fin m)}
    (hT : T.card < PinnedSplit.minDel W b) :
    ∃ F : Formula (Port m G),
      SeparatesStates (arrowA (curriculum W b)) (arrowB (curriculum W b)) F.eval ∧
        Disjoint F.vars (blocks T) := by
  classical
  let f : (Port m G → Bool) → Bool := fun x =>
    decide (∃ a ∈ arrowA (curriculum W b), ∀ q, q ∉ blocks T → (q ∈ a ↔ x q = true))
  have hf : DependsOn f ((blocks T)ᶜ : Finset (Port m G)) := by
    intro x y hxy
    refine decide_eq_decide.2 (exists_congr fun a => and_congr_right fun _ =>
      forall_congr' fun q => imp_congr_right fun hq => ?_)
    rw [hxy q (by simpa using hq)]
  obtain ⟨F, hFf, hFv⟩ := exists_eval_eq _ f hf
  refine ⟨F, ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · rw [hFf]
    exact decide_eq_true ⟨_, hx, fun q _ => by simp [stateOf]⟩
  · rw [hFf]
    refine decide_eq_false ?_
    rintro ⟨a, ha, hax⟩
    refine absurd (minDel_le_of_agree ha hx fun q hq => ?_) (not_le.2 hT)
    rw [hax q hq]
    simp [stateOf]
  · rw [Finset.disjoint_left]
    intro q hq hqT
    exact Finset.mem_compl.1 (hFv hq) hqT

/-- **No essential port** (consequence of Proposition 4.2). If `MinDel ≥ 2`, every port is
ignored by some formula separator of `(A_C, B_C)`. -/
theorem exists_separator_not_mem (h2 : 2 ≤ PinnedSplit.minDel W b) (p : Port m G) :
    ∃ F : Formula (Port m G),
      SeparatesStates (arrowA (curriculum W b)) (arrowB (curriculum W b)) F.eval ∧ p ∉ F.vars := by
  obtain ⟨F, hF, hd⟩ := exists_separator_disjoint_blocks (W := W) (b := b) (T := {p.constraint})
    (by rw [Finset.card_singleton]; omega)
  exact ⟨F, hF, fun hp => Finset.disjoint_left.1 hd hp (mem_blocks.2 (Finset.mem_singleton_self _))⟩

end Curriculum

end DeMorgan

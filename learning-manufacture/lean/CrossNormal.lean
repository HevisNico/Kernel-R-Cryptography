import WordGauge
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Cross normalisation: the outer motif reads the letter, the `A₅` count, propagation

Formalises the deterministic and finite parts of the note on cross normalisation and inversion
of the witness. A pivot constraint `p` is normalised by changing only the letter of one of its
variables, so that `F_p = 1`. At an outer motif (§3) the letter `w` is first in `p` and last in
`q`: `u = F_p(z) = w A`, `v = F_q(z) = B w`; normalising `p` gives `v_p⁰ = B A⁻¹`, normalising
`q` gives `u_q⁰ = B⁻¹ A`, hence `v⁻¹ v_p⁰ = w⁻¹ u⁻¹ w` and `u_q⁰ u⁻¹ = w v⁻¹ w⁻¹`, and the
candidates `x` satisfying these two equations form `(C(u) ∩ C(w v w⁻¹)) w`: the letter is read
exactly iff the two centralisers meet trivially. At a middle motif (§1) `u = a w b`,
`v = c w d`, `E = c a⁻¹`, `R = b⁻¹ d`: `v = E u R`, `v⁰ = E R`, `u⁰ = E⁻¹ R⁻¹`, and the
candidates for `E` form `E (C(u) ∩ E⁻¹ C(v) E)`. In `A₅` (§2) exactly `3300` of the `3600`
ordered pairs have centralisers meeting trivially, so the letter is read with probability
`11/12`. Then the deterministic steps of the inversion (§4), the deviation lemma (§5) and the
reading of the normalised symbols by an exact decider for `Im F_H` (§6).

Setting.
- `G` is a group and `F_H = hostMap W` the host map of `HostMap.lean`, `W : Fin m → Fin 3 →
  Fin n`, `F_H(z)_j = z_{W j 0} z_{W j 1} z_{W j 2}`. `pivotVal W z p i` is the letter at the
  position `i` of `p` that brings `p` to `1`, the two other letters being those of `z`;
  `normalise W z p i` replaces the letter of `W p i` by it and changes nothing else. `C(g)` is
  `Subgroup.centralizer {g}`.
- `OuterEqs u v vp uq x` is `v⁻¹ vp = x⁻¹ u⁻¹ x ∧ uq u⁻¹ = x v⁻¹ x⁻¹`, and
  `MiddleEqs u v v0 u0 X` is `v0 v⁻¹ = X u⁻¹ X⁻¹ ∧ u0 u⁻¹ = X⁻¹ v⁻¹ X`.
- `A₅` is `WordGauge.A5 = alternatingGroup (Fin 5)`, with the product of `Equiv.Perm`,
  `(σ τ)(i) = σ(τ(i))`. A permutation is encoded by `code σ = Σ σ(i) 5^i`, with the product
  `mulC` on codes; `codeList` lists the `60` codes in increasing order, `idx g` is the index of
  the code of `g` (a bijection `eIdx : A₅ ≃ Fin 60`, with `idx 1 = 59`), and `cl i` lists the
  indices of the elements that commute with the element of index `i`. `trivB i j` tests that
  `cl i` and `cl j` meet only in `59`, `sameB i j` that they have the same elements.
- §4. A pattern of positions is `f : Fin 4 → Fin 3` (`0` first, `1` middle, `2` last).
  `hits W U j` is the number of positions of `j` whose variable lies in `U`, and `U` is a
  stopping set (`IsStopping W U`) if no constraint has `hits W U j = 1`. A propagation state is
  a pair `(U, val)` of an unknown set and current values; `Step W y` solves a constraint that
  meets `U` exactly once, with `solveAt` (the latin property of the product), and removes its
  variable from `U`; `Correct z s` says that the values off `U` are those of `z`. `primal W`
  is the primal graph (two distinct variables are adjacent if a constraint contains both),
  `occ W v` the set of the occurrences of `v`, `Indep W S` says that no constraint contains two
  distinct variables of `S`, and `normaliseAll W z S piv pos` normalises every `v ∈ S` at its
  pivot `piv v`, where it sits at position `pos v`, all at once.
- §5. `Gr` is a finite simple graph, `closedNbhd Gr v = {v} ∪ N(v)`; a rule
  `f : (V → S) → V → S` is local (`IsLocalRule Gr f`) if `f x v` depends only on `x` on
  `closedNbhd Gr v`; `diffSet x x'` is the set where two states differ and `run f R x` applies
  the rules `f 0, …, f (R - 1)`.
- §6. `proposal y p Q g` is the word `y` with the output `p` set to `1` and the outputs
  `Q 0, Q 1, Q 2` set to the guesses `g 0, g 1, g 2`. `NoQuasiCollision W y₀ r`: every word of
  `Im F_H` that differs from `y₀` in at most `r` outputs is `y₀`.

Main results
1. Normalisation. `normalise_self`, `normalise_of_ne`; **`hostMap_normalise_self`**: the pivot
   is `1` after its normalisation when its three variables are distinct;
   `hostMap_normalise_of_ne`: the constraints without the normalised variable are unchanged.
2. The outer motif (§3), in every group. `pivot_first_iff`, `pivot_last_iff`: `w_p = A⁻¹`,
   `w_q = B⁻¹`; **`outer_identities`**: `v⁻¹ v_p⁰ = w⁻¹ u⁻¹ w` and `u_q⁰ u⁻¹ = w v⁻¹ w⁻¹`;
   `conj_inv_eq_iff`, `conj_inv_eq_iff'`, `setOf_mul_inv_mem`, `forall_mul_inv_mem_iff`,
   `outerEqs_iff`; **`setOf_outerEqs`**: the solution set is `(C(u) ∩ C(w v w⁻¹)) w`;
   **`outer_unique_iff`**: `x = w` is the only solution iff `C(u) ∩ C(w v w⁻¹) = 1`;
   `conj_last`: `w v w⁻¹ = w B`. On the host map: **`outer_host`** (`u = w A`, `v = B w`,
   `v_p⁰ = B A⁻¹`, `u_q⁰ = B⁻¹ A`, each normalisation changing only `w`), `setOf_outer_host`,
   **`outer_host_unique_iff`**.
3. The middle motif (§1). **`middle_identities`**: `v = E u R`, `v⁰ = E R`, `u⁰ = E⁻¹ R⁻¹`,
   `R = u⁻¹ E⁻¹ v`; **`middle_quotients`**: `v⁰ v⁻¹ = E u⁻¹ E⁻¹`, `u⁰ u⁻¹ = E⁻¹ v⁻¹ E`;
   `conj_eq_iff_left`, `conj_eq_iff_right`, `mem_centralizer_conj_iff`
   (`C(E⁻¹ v E) = E⁻¹ C(v) E`), `setOf_inv_mul_mem`, `forall_inv_mul_mem_iff`,
   `middleEqs_iff`; **`setOf_middleEqs`**: the solution set is `E (C(u) ∩ E⁻¹ C(v) E)`;
   `middle_unique_iff`. On the host map: `middle_host`, `setOf_middle_host`.
4. The count in `A₅` (§2). Codes: `ev`, `code`, `mulC`, `ev_code`, `code_injective`,
   `code_mul`, `codeA`, `codeA_injective`, `codeA_mul`, `codeA_one`, `codeA_mem`, `idx`, `cd`,
   `cd_idx`, `idx_injective`, `card_A5`, `idx_bijective`, `eIdx`, `idx_one`, `idx_eq_iff`,
   `exists_idx`. The table: `clList`, `cl`, **`cl_spec`** (the table is the commutation
   relation of the codes), `cl_lt`, `mem_centralizer_iff_cl`, `trivB_iff`, `sameB_iff`,
   `inf_eq_bot_iff`, `centralizer_eq_iff`, `count_trivB`, `count_sameB`, `count_one`,
   `trivB_false_iff`, `card_filter_cl`, `count_lengths`. In the group:
   **`card_trivial_pairs`**: `3300` ordered pairs `(u, v)` have `C(u) ∩ C(v) = 1`;
   `card_pairs_one`: `119` pairs contain `1`; **`card_same_centralizer`**: `181` pairs of
   nontrivial elements have the same centraliser; **`inf_ne_bot_iff`**: for `u, v ≠ 1`,
   `C(u) ∩ C(v) ≠ 1` iff `C(u) = C(v)`, so `3600 = 3300 + 119 + 181` is the partition of the
   note; `card_centralizer`, `card_by_centralizer`: `15`, `20` and `24` elements have
   centralisers of orders `4`, `3` and `5`; `card_A5_sq`, `prob_trivial_pairs` (`11/12`).
   Recovery: **`card_outer_unique`**, **`prob_outer_unique`**: for every `w`, exactly `3300`
   of the `3600` pairs `(A, B)` give `w` as the only solution, probability `11/12`;
   `card_middle_unique`: the same for `E` over the pairs `(b, d)`, for all `a, c, w`.
5. Inversion (§4). (a) **`card_first_last`**: `50` of the `81` patterns of four positions have
   a first and a last occurrence; `prob_first_last`: `50/81 = 1 - 2 (2/3)⁴ + (1/3)⁴`;
   `seed_density`: `(50/81)(11/12) = 275/486`. (b) `hits`, `IsStopping`, `solveAt`,
   `solveAt_eq`, `Step`, `Correct`, `notMem_of_hits`; **`Step.correct`**: a step keeps the
   known values correct; `Step.subset`, `Step.card_lt`; **`isStopping_of_terminal`**: when no
   step applies the unknown set is a stopping set; `reach_correct`, `reach_subset`,
   `exists_terminal` (termination), `propagation_terminal`; **`propagation_recovers`**: if no
   nonempty stopping set has at most `t` variables and at most `t` variables are unknown at the
   start, every terminal state has no unknown and the values of `z`;
   `exists_propagation_recovers`. (c) `exists_proper_on`, **`colorable_of_degree_le`**
   (greedy colouring: degree `≤ d` gives `d + 1` colours); `primal`, `occ`,
   `degree_primal_le` (degree `≤ 2 ·` occurrences), **`colorable_primal`** (`9` colours when
   every variable has at most four occurrences), `card_indicators_le` (a letter enters at most
   nine success indicators); `Indep`, `indep_colourClass`, `normaliseAll`;
   **`hostMap_normaliseAll`**: normalising an independent set at once gives, at every
   constraint containing `v`, the symbol of the normalisation of `v` alone;
   `hostMap_normaliseAll_pivot`, **`hostMap_normaliseAll_colour`** (one experiment per colour
   and per kind of pivot, `18` in all). (d) **`union_bound`**: no event `B i` occurs with
   probability at least `1 - ∑ ε i`; `union_bound_two_n`: at least `1 - 2 n ε` for `2n` answers.
6. The deviation lemma (§5). `closedNbhd`, `IsLocalRule`, `diffSet`, `run`,
   `mem_closedNbhd_comm`, `card_closedNbhd_le`; `card_diffSet_rule_le`: one round multiplies
   the differences by at most `d + 1`; **`card_diffSet_run_le`**: at most `(d + 1)^R k`
   differences after `R` rounds; `card_diffSet_run_le_nine`: `9^R k` in degree `8`.
7. The decider (§6). `proposal`, `NoQuasiCollision`, `proposal_Q`, `proposal_of_ne`;
   **`proposal_true`**: the true guesses give the normalised word `F_H(z⁰)`;
   **`decider_reading`**: the guesses accepted by an exact decider are exactly the normalised
   symbols; `decider_witness`; `card_guesses`: `60³ = 216000` guesses;
   **`card_normalise_mem_le`**: at most `|Bad| |G|` witnesses have their normalisation in
   `Bad`.

Comparison with the note
- §3. The identities, the solution set and its uniqueness criterion hold in every group and use
  only that the scopes of `p` and `q` have three distinct variables, so that each
  normalisation changes only `w`. The distinctness of the four neighbours is what makes `A` and
  `B` independent and uniform; the probability is stated for `(A, B)` uniform on `A₅ × A₅`
  (`card_outer_unique`), through the bijection `(A, B) ↦ (u, w v w⁻¹) = (w A, w B)`.
- §1. `E⁻¹ C(v) E` appears as `C(E⁻¹ v E)` (`mem_centralizer_conj_iff`). "Conditioning on
  `a, c` fixes bijections" is `card_middle_unique`: for fixed `a, c, w`,
  `(b, d) ↦ (u, E⁻¹ v E)` is a bijection.
- §2. The note's argument through the types of the centralisers (`V₄`, `C₃`, `C₅`) is replaced
  by a check: the `60` centraliser lists form a table checked against the product of codes
  (`cl_spec`), and the counts run on indices. Only Mathlib's composition convention is used;
  commuting does not depend on the convention, so the counts are those of the note. The
  numbers of subgroups of each type (`5`, `10`, `6`) are not counted; `181` is counted
  directly rather than as `5 · 3² + 10 · 2² + 6 · 4²`.
- §4. "No nonempty stopping set of size `≤ 0.45 n`" is the explicit hypothesis of
  `propagation_recovers`, with a parameter `t`; the correct seeds are any correct values with
  at most `t` unknowns. The propagation is a relation, so every order of the steps is covered.
  The degree bound `8` is derived from at most four occurrences per variable. A simultaneous
  normalisation needs only an independent set and one pivot per variable; its pivots are `1`
  when their three variables are distinct. The union bound holds for any probability measure.
- §5. The lemma holds for any rules that are local in the closed neighbourhood, possibly
  changing from round to round, on any graph of degree `≤ d`; `9^R` is the case `d = 8`.
- §6. "No quasi-partner with `1` to `3` differing outputs" is `NoQuasiCollision W y⁰ 3` at the
  normalised word `y⁰`, and the constraints containing the variable are `p` and the three `Q k`
  (hypothesis `hinc`). The uniformity of the normalised witness given `F_p = 1` enters through
  `card_normalise_mem_le`, which is the factor `60` of `60 η₃`.

Not formalised
- Random hosts and every probabilistic statement beyond the exact counts above: the
  `(50/81 - o(1)) n` favourable variables, bounded differences, Berge cycles, the stopping-set
  and expansion results of the host map note (they enter as the hypothesis of
  `propagation_recovers`), the robust variant of §5 (its expansion condition, the repair
  radius, the removal of `η |D| / 4` unknowns per round, Markov's inequality), the exceptional
  measure `η₃` of Proposition P and the union over sites of §6.
- Running times and circuit sizes (the queue, `O(n s + poly(n))`) and the discussion of §7.
- The whole inverter as one statement; its parts are `outer_host_unique_iff`,
  `hostMap_normaliseAll_colour`, `propagation_recovers` and `union_bound_two_n`.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The stopping-set, quasi-collision, decider and locality conditions are explicit hypotheses of
the theorems. The finite checks are by `decide +kernel`, on natural numbers: `codeA_mem` (the
only evaluation of Mathlib permutations, `60` elements), `cl_spec` (`3600` pairs of codes),
`cl_lt`, `count_trivB`, `count_sameB`, `count_one` and `trivB_false_iff` (`3600` pairs of
indices each), `card_filter_cl` (`60 · 60`), `count_lengths` and `card_first_last` (`81`
patterns).
-/

namespace CrossNormal

open Finset HostMap WordGauge Equiv Subgroup

/-! ## Part 1. Normalising a pivot on the host map -/

section Normalise

variable {G : Type*} [Group G] {m n : ℕ}

/-- The letter at position `i` of the constraint `p` that brings `p` to `1`, the two other
letters being read in `z`: `(z₁ z₂)⁻¹`, `z₀⁻¹ z₂⁻¹` or `(z₀ z₁)⁻¹`. -/
def pivotVal (W : Fin m → Fin 3 → Fin n) (z : Fin n → G) (p : Fin m) (i : Fin 3) : G :=
  ![(z (W p 1) * z (W p 2))⁻¹, (z (W p 0))⁻¹ * (z (W p 2))⁻¹, (z (W p 0) * z (W p 1))⁻¹] i

/-- **The normalisation of the pivot `p` at position `i`**: only the letter of the variable
`W p i` changes, to `pivotVal W z p i`. -/
def normalise (W : Fin m → Fin 3 → Fin n) (z : Fin n → G) (p : Fin m) (i : Fin 3) :
    Fin n → G :=
  Function.update z (W p i) (pivotVal W z p i)

variable {W : Fin m → Fin 3 → Fin n}

/-- The new letter of the normalised variable. -/
theorem normalise_self (z : Fin n → G) (p : Fin m) (i : Fin 3) :
    normalise W z p i (W p i) = pivotVal W z p i :=
  Function.update_self _ _ _

/-- The other letters are unchanged. -/
theorem normalise_of_ne {z : Fin n → G} {p : Fin m} {i : Fin 3} {v : Fin n}
    (h : v ≠ W p i) : normalise W z p i v = z v :=
  Function.update_of_ne h _ _

/-- **Normalisation brings the pivot to `1`** when its three variables are distinct. -/
theorem hostMap_normalise_self {p : Fin m} (hp : Function.Injective (W p)) (z : Fin n → G)
    (i : Fin 3) : hostMap W (normalise W z p i) p = 1 := by
  have h01 : W p 0 ≠ W p 1 := hp.ne (by decide)
  have h02 : W p 0 ≠ W p 2 := hp.ne (by decide)
  have h12 : W p 1 ≠ W p 2 := hp.ne (by decide)
  fin_cases i <;>
    simp [hostMap_apply, normalise, pivotVal, h01, h02, h12, h01.symm, h02.symm, h12.symm]

/-- A constraint that does not contain the normalised variable keeps its output. -/
theorem hostMap_normalise_of_ne {p q : Fin m} {i : Fin 3} (h : ∀ k, W q k ≠ W p i)
    (z : Fin n → G) : hostMap W (normalise W z p i) q = hostMap W z q := by
  simp only [hostMap_apply, normalise_of_ne (h _)]

end Normalise

/-! ## Part 2. The outer motif (§3) -/

section Outer

variable {G : Type*} [Group G]

/-- The two equations of the outer motif for a candidate `x` of the letter `w`:
`v⁻¹ v_p⁰ = x⁻¹ u⁻¹ x` and `u_q⁰ u⁻¹ = x v⁻¹ x⁻¹`. -/
def OuterEqs (u v vp uq x : G) : Prop :=
  v⁻¹ * vp = x⁻¹ * u⁻¹ * x ∧ uq * u⁻¹ = x * v⁻¹ * x⁻¹

/-- Normalising `u = w A` changes `w` to `w_p = A⁻¹`, the only letter with `w_p A = 1`. -/
theorem pivot_first_iff (w' A : G) : w' * A = 1 ↔ w' = A⁻¹ :=
  mul_eq_one_iff_eq_inv

/-- Normalising `v = B w` changes `w` to `w_q = B⁻¹`, the only letter with `B w_q = 1`. -/
theorem pivot_last_iff (B w' : G) : B * w' = 1 ↔ w' = B⁻¹ :=
  mul_eq_one_iff_inv_eq.trans eq_comm

/-- **The two identities of the outer motif**: with `u = w A`, `v = B w`, `v_p⁰ = B A⁻¹` and
`u_q⁰ = B⁻¹ A`, `v⁻¹ v_p⁰ = w⁻¹ u⁻¹ w` and `u_q⁰ u⁻¹ = w v⁻¹ w⁻¹`. -/
theorem outer_identities (w A B : G) :
    (B * w)⁻¹ * (B * A⁻¹) = w⁻¹ * (w * A)⁻¹ * w ∧
      B⁻¹ * A * (w * A)⁻¹ = w * (B * w)⁻¹ * w⁻¹ := by
  constructor <;> group

/-- `w⁻¹ a⁻¹ w = x⁻¹ a⁻¹ x` iff `x w⁻¹` centralises `a`. -/
theorem conj_inv_eq_iff (a w x : G) :
    w⁻¹ * a⁻¹ * w = x⁻¹ * a⁻¹ * x ↔ x * w⁻¹ ∈ centralizer {a} := by
  rw [mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc x * w⁻¹ * a = x * (w⁻¹ * a⁻¹ * w)⁻¹ * w⁻¹ := by group
      _ = x * (x⁻¹ * a⁻¹ * x)⁻¹ * w⁻¹ := by rw [h]
      _ = a * (x * w⁻¹) := by group
  · intro h
    calc w⁻¹ * a⁻¹ * w = (x⁻¹ * (x * w⁻¹ * a) * w)⁻¹ := by group
      _ = (x⁻¹ * (a * (x * w⁻¹)) * w)⁻¹ := by rw [h]
      _ = x⁻¹ * a⁻¹ * x := by group

/-- `w b⁻¹ w⁻¹ = x b⁻¹ x⁻¹` iff `x w⁻¹` centralises `w b w⁻¹`. -/
theorem conj_inv_eq_iff' (b w x : G) :
    w * b⁻¹ * w⁻¹ = x * b⁻¹ * x⁻¹ ↔ x * w⁻¹ ∈ centralizer {w * b * w⁻¹} := by
  rw [mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc x * w⁻¹ * (w * b * w⁻¹) = (x * b⁻¹ * x⁻¹)⁻¹ * (x * w⁻¹) := by group
      _ = (w * b⁻¹ * w⁻¹)⁻¹ * (x * w⁻¹) := by rw [h]
      _ = w * b * w⁻¹ * (x * w⁻¹) := by group
  · intro h
    calc w * b⁻¹ * w⁻¹ = (w * b * w⁻¹ * (x * w⁻¹) * w * x⁻¹)⁻¹ := by group
      _ = (x * w⁻¹ * (w * b * w⁻¹) * w * x⁻¹)⁻¹ := by rw [← h]
      _ = x * b⁻¹ * x⁻¹ := by group

/-- The right coset: `{x | x w⁻¹ ∈ H} = H w`. -/
theorem setOf_mul_inv_mem (H : Subgroup G) (w : G) :
    {x | x * w⁻¹ ∈ H} = (· * w) '' (H : Set G) := by
  ext x
  constructor
  · intro hx
    exact ⟨x * w⁻¹, hx, inv_mul_cancel_right x w⟩
  · rintro ⟨t, ht, rfl⟩
    simpa using ht

/-- `w` is the only `x` with `x w⁻¹ ∈ H` iff `H` is trivial. -/
theorem forall_mul_inv_mem_iff (H : Subgroup G) (w : G) :
    (∀ x, x * w⁻¹ ∈ H ↔ x = w) ↔ H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  constructor
  · intro h t ht
    exact mul_eq_right.1 ((h (t * w)).1 (by simpa using ht))
  · intro h x
    constructor
    · intro hx
      exact mul_inv_eq_one.1 (h _ hx)
    · rintro rfl
      simp

/-- The solutions of the outer equations, as a membership. -/
theorem outerEqs_iff (w A B x : G) :
    OuterEqs (w * A) (B * w) (B * A⁻¹) (B⁻¹ * A) x ↔
      x * w⁻¹ ∈ centralizer {w * A} ⊓ centralizer {w * (B * w) * w⁻¹} := by
  obtain ⟨h₁, h₂⟩ := outer_identities w A B
  rw [OuterEqs, h₁, h₂, Subgroup.mem_inf, conj_inv_eq_iff, conj_inv_eq_iff']

/-- **The solution set of the outer motif** is `(C(u) ∩ C(w v w⁻¹)) w`, for `u = w A`,
`v = B w`, in every group. -/
theorem setOf_outerEqs (w A B : G) :
    {x | OuterEqs (w * A) (B * w) (B * A⁻¹) (B⁻¹ * A) x} =
      (· * w) '' ((centralizer {w * A} ⊓ centralizer {w * (B * w) * w⁻¹} : Subgroup G) :
        Set G) := by
  rw [← setOf_mul_inv_mem]
  ext x
  exact outerEqs_iff w A B x

/-- **The letter is read exactly iff the two centralisers meet trivially**: `x = w` is the
only solution iff `C(u) ∩ C(w v w⁻¹) = 1`. -/
theorem outer_unique_iff (w A B : G) :
    (∀ x, OuterEqs (w * A) (B * w) (B * A⁻¹) (B⁻¹ * A) x ↔ x = w) ↔
      centralizer {w * A} ⊓ centralizer {w * (B * w) * w⁻¹} = ⊥ := by
  rw [← forall_mul_inv_mem_iff]
  exact forall_congr' fun x => by rw [outerEqs_iff]

/-- `w v w⁻¹ = w B` for `v = B w`. -/
theorem conj_last (w B : G) : w * (B * w) * w⁻¹ = w * B := by
  group

end Outer

section OuterHost

variable {G : Type*} [Group G] {m n : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **The outer motif on the host map**: `w = z x₀` is first in `p` and last in `q`, whose
scopes have three distinct variables. Then `u = F_p(z) = w A`, `v = F_q(z) = B w`, and the
normalisation of `p` (resp. `q`), which only changes `w`, gives `v_p⁰ = B A⁻¹` (resp.
`u_q⁰ = B⁻¹ A`), with `A = z_{p,1} z_{p,2}` and `B = z_{q,0} z_{q,1}`. -/
theorem outer_host {p q : Fin m} {x₀ : Fin n} (hp : Function.Injective (W p))
    (hq : Function.Injective (W q)) (hp0 : W p 0 = x₀) (hq2 : W q 2 = x₀) (z : Fin n → G) :
    hostMap W z p = z x₀ * (z (W p 1) * z (W p 2)) ∧
      hostMap W z q = z (W q 0) * z (W q 1) * z x₀ ∧
      hostMap W (normalise W z p 0) q = z (W q 0) * z (W q 1) * (z (W p 1) * z (W p 2))⁻¹ ∧
      hostMap W (normalise W z q 2) p = (z (W q 0) * z (W q 1))⁻¹ * (z (W p 1) * z (W p 2)) := by
  subst hp0
  have hp1 : W p 1 ≠ W q 2 := hq2 ▸ hp.ne (by decide)
  have hp2 : W p 2 ≠ W q 2 := hq2 ▸ hp.ne (by decide)
  have hq0 : W q 0 ≠ W p 0 := hq2 ▸ hq.ne (by decide)
  have hq1 : W q 1 ≠ W p 0 := hq2 ▸ hq.ne (by decide)
  refine ⟨by rw [hostMap_apply, mul_assoc], by rw [hostMap_apply, hq2], ?_, ?_⟩
  · rw [hostMap_apply, hq2, normalise_self, normalise_of_ne hq0, normalise_of_ne hq1]
    rfl
  · rw [hostMap_apply, ← hq2, normalise_self, normalise_of_ne hp1, normalise_of_ne hp2,
      mul_assoc]
    rfl

/-- **The solution set on the host map**: the `x` satisfying the two outer equations, read from
`u = F_p(z)`, `v = F_q(z)` and the two normalised symbols, form `(C(u) ∩ C(w v w⁻¹)) w`. -/
theorem setOf_outer_host {p q : Fin m} {x₀ : Fin n} (hp : Function.Injective (W p))
    (hq : Function.Injective (W q)) (hp0 : W p 0 = x₀) (hq2 : W q 2 = x₀) (z : Fin n → G) :
    {x | OuterEqs (hostMap W z p) (hostMap W z q) (hostMap W (normalise W z p 0) q)
        (hostMap W (normalise W z q 2) p) x} =
      (· * z x₀) '' ((centralizer {hostMap W z p} ⊓
        centralizer {z x₀ * hostMap W z q * (z x₀)⁻¹} : Subgroup G) : Set G) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := outer_host hp hq hp0 hq2 z
  rw [h₁, h₂, h₃, h₄]
  exact setOf_outerEqs _ _ _

/-- On the host map, `z x₀` is the only solution iff `C(u) ∩ C(w v w⁻¹) = 1`. -/
theorem outer_host_unique_iff {p q : Fin m} {x₀ : Fin n} (hp : Function.Injective (W p))
    (hq : Function.Injective (W q)) (hp0 : W p 0 = x₀) (hq2 : W q 2 = x₀) (z : Fin n → G) :
    (∀ x, OuterEqs (hostMap W z p) (hostMap W z q) (hostMap W (normalise W z p 0) q)
        (hostMap W (normalise W z q 2) p) x ↔ x = z x₀) ↔
      centralizer {hostMap W z p} ⊓ centralizer {z x₀ * hostMap W z q * (z x₀)⁻¹} = ⊥ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := outer_host hp hq hp0 hq2 z
  rw [h₁, h₂, h₃, h₄]
  exact outer_unique_iff _ _ _

end OuterHost

/-! ## Part 3. The middle motif (§1) -/

section Middle

variable {G : Type*} [Group G]

/-- The two equations of the middle motif for a candidate `X` of `E`:
`v⁰ v⁻¹ = X u⁻¹ X⁻¹` and `u⁰ u⁻¹ = X⁻¹ v⁻¹ X`. -/
def MiddleEqs (u v v0 u0 X : G) : Prop :=
  v0 * v⁻¹ = X * u⁻¹ * X⁻¹ ∧ u0 * u⁻¹ = X⁻¹ * v⁻¹ * X

/-- **The middle motif**: with `u = a w b`, `v = c w d`, `E = c a⁻¹` and `R = b⁻¹ d`,
`v = E u R`; the normalisations (`w ↦ a⁻¹ b⁻¹`, resp. `w ↦ c⁻¹ d⁻¹`) give `v⁰ = E R` and
`u⁰ = E⁻¹ R⁻¹`; and `R = u⁻¹ E⁻¹ v`. -/
theorem middle_identities (a w b c d : G) :
    c * w * d = c * a⁻¹ * (a * w * b) * (b⁻¹ * d) ∧
      c * (a⁻¹ * b⁻¹) * d = c * a⁻¹ * (b⁻¹ * d) ∧
      a * (c⁻¹ * d⁻¹) * b = (c * a⁻¹)⁻¹ * (b⁻¹ * d)⁻¹ ∧
      b⁻¹ * d = (a * w * b)⁻¹ * (c * a⁻¹)⁻¹ * (c * w * d) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> group

/-- **The two quotients of the middle motif**: for `v = E u R`, `(E R) v⁻¹ = E u⁻¹ E⁻¹` and
`(E⁻¹ R⁻¹) u⁻¹ = E⁻¹ v⁻¹ E`. -/
theorem middle_quotients (u E R : G) :
    E * R * (E * u * R)⁻¹ = E * u⁻¹ * E⁻¹ ∧ E⁻¹ * R⁻¹ * u⁻¹ = E⁻¹ * (E * u * R)⁻¹ * E := by
  constructor <;> group

/-- `E u⁻¹ E⁻¹ = X u⁻¹ X⁻¹` iff `E⁻¹ X` centralises `u`. -/
theorem conj_eq_iff_left (u E X : G) :
    E * u⁻¹ * E⁻¹ = X * u⁻¹ * X⁻¹ ↔ E⁻¹ * X ∈ centralizer {u} := by
  rw [mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc E⁻¹ * X * u = E⁻¹ * (X * u⁻¹ * X⁻¹)⁻¹ * X := by group
      _ = E⁻¹ * (E * u⁻¹ * E⁻¹)⁻¹ * X := by rw [← h]
      _ = u * (E⁻¹ * X) := by group
  · intro h
    calc E * u⁻¹ * E⁻¹ = (E * (u * (E⁻¹ * X)) * X⁻¹)⁻¹ := by group
      _ = (E * (E⁻¹ * X * u) * X⁻¹)⁻¹ := by rw [← h]
      _ = X * u⁻¹ * X⁻¹ := by group

/-- `E⁻¹ v⁻¹ E = X⁻¹ v⁻¹ X` iff `E⁻¹ X` centralises `E⁻¹ v E`. -/
theorem conj_eq_iff_right (v E X : G) :
    E⁻¹ * v⁻¹ * E = X⁻¹ * v⁻¹ * X ↔ E⁻¹ * X ∈ centralizer {E⁻¹ * v * E} := by
  rw [mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc E⁻¹ * X * (E⁻¹ * v * E) = E⁻¹ * X * (E⁻¹ * v⁻¹ * E)⁻¹ := by group
      _ = E⁻¹ * X * (X⁻¹ * v⁻¹ * X)⁻¹ := by rw [h]
      _ = E⁻¹ * v * E * (E⁻¹ * X) := by group
  · intro h
    calc E⁻¹ * v⁻¹ * E = (X⁻¹ * E * (E⁻¹ * X * (E⁻¹ * v * E)))⁻¹ := by group
      _ = (X⁻¹ * E * (E⁻¹ * v * E * (E⁻¹ * X)))⁻¹ := by rw [h]
      _ = X⁻¹ * v⁻¹ * X := by group

/-- `C(E⁻¹ v E) = E⁻¹ C(v) E`, as a membership. -/
theorem mem_centralizer_conj_iff (v E t : G) :
    t ∈ centralizer {E⁻¹ * v * E} ↔ E * t * E⁻¹ ∈ centralizer {v} := by
  rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc E * t * E⁻¹ * v = E * (t * (E⁻¹ * v * E)) * E⁻¹ := by group
      _ = E * (E⁻¹ * v * E * t) * E⁻¹ := by rw [h]
      _ = v * (E * t * E⁻¹) := by group
  · intro h
    calc t * (E⁻¹ * v * E) = E⁻¹ * (E * t * E⁻¹ * v) * E := by group
      _ = E⁻¹ * (v * (E * t * E⁻¹)) * E := by rw [h]
      _ = E⁻¹ * v * E * t := by group

/-- The left coset: `{X | E⁻¹ X ∈ H} = E H`. -/
theorem setOf_inv_mul_mem (H : Subgroup G) (E : G) :
    {X | E⁻¹ * X ∈ H} = (E * ·) '' (H : Set G) := by
  ext X
  constructor
  · intro hX
    exact ⟨E⁻¹ * X, hX, mul_inv_cancel_left E X⟩
  · rintro ⟨t, ht, rfl⟩
    simpa using ht

/-- `E` is the only `X` with `E⁻¹ X ∈ H` iff `H` is trivial. -/
theorem forall_inv_mul_mem_iff (H : Subgroup G) (E : G) :
    (∀ X, E⁻¹ * X ∈ H ↔ X = E) ↔ H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  constructor
  · intro h t ht
    exact mul_eq_left.1 ((h (E * t)).1 (by simpa using ht))
  · intro h X
    constructor
    · intro hX
      exact inv_mul_eq_one.1 (h _ hX) |>.symm
    · rintro rfl
      simp

/-- The solutions of the middle equations, as a membership. -/
theorem middleEqs_iff (u E R X : G) :
    MiddleEqs u (E * u * R) (E * R) (E⁻¹ * R⁻¹) X ↔
      E⁻¹ * X ∈ centralizer {u} ⊓ centralizer {E⁻¹ * (E * u * R) * E} := by
  obtain ⟨h₁, h₂⟩ := middle_quotients u E R
  rw [MiddleEqs, h₁, h₂, Subgroup.mem_inf, conj_eq_iff_left, conj_eq_iff_right]

/-- **The solution set of the middle motif** is `E (C(u) ∩ E⁻¹ C(v) E)`, for `v = E u R`
(`C(E⁻¹ v E) = E⁻¹ C(v) E` is `mem_centralizer_conj_iff`). -/
theorem setOf_middleEqs (u E R : G) :
    {X | MiddleEqs u (E * u * R) (E * R) (E⁻¹ * R⁻¹) X} =
      (E * ·) '' ((centralizer {u} ⊓ centralizer {E⁻¹ * (E * u * R) * E} : Subgroup G) :
        Set G) := by
  rw [← setOf_inv_mul_mem]
  ext X
  exact middleEqs_iff u E R X

/-- `E` is the only solution of the middle equations iff `C(u) ∩ E⁻¹ C(v) E = 1`. -/
theorem middle_unique_iff (u E R : G) :
    (∀ X, MiddleEqs u (E * u * R) (E * R) (E⁻¹ * R⁻¹) X ↔ X = E) ↔
      centralizer {u} ⊓ centralizer {E⁻¹ * (E * u * R) * E} = ⊥ := by
  rw [← forall_inv_mul_mem_iff]
  exact forall_congr' fun X => by rw [middleEqs_iff]

end Middle

section MiddleHost

variable {G : Type*} [Group G] {m n : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **The middle motif on the host map**: `w = z x₀` is in the middle of `p` and of `q`, whose
scopes have three distinct variables. Then `u = a w b`, `v = c w d`, and the two
normalisations, which only change `w`, give `v⁰ = c (a⁻¹ b⁻¹) d` and `u⁰ = a (c⁻¹ d⁻¹) b`. -/
theorem middle_host {p q : Fin m} {x₀ : Fin n} (hp : Function.Injective (W p))
    (hq : Function.Injective (W q)) (hp1 : W p 1 = x₀) (hq1 : W q 1 = x₀) (z : Fin n → G) :
    hostMap W z p = z (W p 0) * z x₀ * z (W p 2) ∧
      hostMap W z q = z (W q 0) * z x₀ * z (W q 2) ∧
      hostMap W (normalise W z p 1) q =
        z (W q 0) * ((z (W p 0))⁻¹ * (z (W p 2))⁻¹) * z (W q 2) ∧
      hostMap W (normalise W z q 1) p =
        z (W p 0) * ((z (W q 0))⁻¹ * (z (W q 2))⁻¹) * z (W p 2) := by
  subst hp1
  have hp0 : W p 0 ≠ W q 1 := hq1 ▸ hp.ne (by decide)
  have hp2 : W p 2 ≠ W q 1 := hq1 ▸ hp.ne (by decide)
  have hq0 : W q 0 ≠ W p 1 := hq1 ▸ hq.ne (by decide)
  have hq2 : W q 2 ≠ W p 1 := hq1 ▸ hq.ne (by decide)
  refine ⟨by rw [hostMap_apply], by rw [hostMap_apply, hq1], ?_, ?_⟩
  · rw [hostMap_apply, hq1, normalise_self, normalise_of_ne hq0, normalise_of_ne hq2]
    rfl
  · rw [hostMap_apply, ← hq1, normalise_self, normalise_of_ne hp0, normalise_of_ne hp2]
    rfl

/-- **The solution set of the middle motif on the host map**: the `X` satisfying the two
middle equations form `E (C(u) ∩ C(E⁻¹ v E))`, `E = c a⁻¹`. -/
theorem setOf_middle_host {p q : Fin m} {x₀ : Fin n} (hp : Function.Injective (W p))
    (hq : Function.Injective (W q)) (hp1 : W p 1 = x₀) (hq1 : W q 1 = x₀) (z : Fin n → G) :
    {X | MiddleEqs (hostMap W z p) (hostMap W z q) (hostMap W (normalise W z p 1) q)
        (hostMap W (normalise W z q 1) p) X} =
      (z (W q 0) * (z (W p 0))⁻¹ * ·) '' ((centralizer {hostMap W z p} ⊓
        centralizer {(z (W q 0) * (z (W p 0))⁻¹)⁻¹ * hostMap W z q *
          (z (W q 0) * (z (W p 0))⁻¹)} : Subgroup G) : Set G) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := middle_host hp hq hp1 hq1 z
  obtain ⟨e₁, e₂, e₃, -⟩ := middle_identities (z (W p 0)) (z x₀) (z (W p 2)) (z (W q 0))
    (z (W q 2))
  rw [h₁, h₂, h₃, h₄, e₁, e₂, e₃]
  exact setOf_middleEqs _ _ _

end MiddleHost

/-! ## Part 4. The finite count in `A₅` (§2) -/

section Codes

/-- The base-`5` digit `i` of `n`. -/
def ev (n i : ℕ) : ℕ :=
  n / 5 ^ i % 5

/-- The code `σ(0) + 5 σ(1) + 25 σ(2) + 125 σ(3) + 625 σ(4)` of a permutation of `Fin 5`. -/
def code (σ : Perm (Fin 5)) : ℕ :=
  (σ 0 : ℕ) + 5 * (σ 1 : ℕ) + 25 * (σ 2 : ℕ) + 125 * (σ 3 : ℕ) + 625 * (σ 4 : ℕ)

/-- The product on codes: `(a b)(i) = a(b(i))`. -/
def mulC (a b : ℕ) : ℕ :=
  ev a (ev b 0) + 5 * ev a (ev b 1) + 25 * ev a (ev b 2) + 125 * ev a (ev b 3) +
    625 * ev a (ev b 4)

/-- The digits of a code are the images. -/
theorem ev_code (σ : Perm (Fin 5)) (i : Fin 5) : ev (code σ) i = σ i := by
  have h₀ := (σ 0).is_lt
  have h₁ := (σ 1).is_lt
  have h₂ := (σ 2).is_lt
  have h₃ := (σ 3).is_lt
  have h₄ := (σ 4).is_lt
  fin_cases i <;> simp only [ev, code] <;> norm_num <;> omega

/-- A permutation is determined by its code. -/
theorem code_injective : Function.Injective code := fun σ τ h => by
  ext i
  have h' := congrArg (fun n => ev n i) h
  simp only [ev_code] at h'
  exact h'

/-- The code of a product. -/
theorem code_mul (σ τ : Perm (Fin 5)) : code (σ * τ) = mulC (code σ) (code τ) := by
  have e : ∀ i : Fin 5, ev (code σ) (ev (code τ) i) = ((σ * τ) i : ℕ) := fun i => by
    rw [ev_code, ev_code, Perm.mul_apply]
  have e₀ : ev (code σ) (ev (code τ) 0) = ((σ * τ) 0 : ℕ) := e 0
  have e₁ : ev (code σ) (ev (code τ) 1) = ((σ * τ) 1 : ℕ) := e 1
  have e₂ : ev (code σ) (ev (code τ) 2) = ((σ * τ) 2 : ℕ) := e 2
  have e₃ : ev (code σ) (ev (code τ) 3) = ((σ * τ) 3 : ℕ) := e 3
  have e₄ : ev (code σ) (ev (code τ) 4) = ((σ * τ) 4 : ℕ) := e 4
  rw [mulC, e₀, e₁, e₂, e₃, e₄, code]

/-- The code of an element of `A₅`. -/
def codeA (g : A5) : ℕ :=
  code (g : Perm (Fin 5))

/-- `codeA` is injective. -/
theorem codeA_injective : Function.Injective codeA := fun _ _ h =>
  Subtype.ext (code_injective h)

/-- The code of a product in `A₅`. -/
theorem codeA_mul (g h : A5) : codeA (g * h) = mulC (codeA g) (codeA h) :=
  code_mul _ _

/-- The code of `1`. -/
theorem codeA_one : codeA 1 = 2930 := rfl

/-- The `60` codes of `A₅`, in increasing order; `2930`, the code of `1`, is the last. -/
def codeList : List ℕ :=
  [194, 222, 238, 298, 334, 366, 414, 446, 482, 542, 558, 586, 698, 714, 742, 894, 970, 978, 1022,
   1054, 1110, 1138, 1190, 1202, 1294, 1346, 1358, 1398, 1454, 1490, 1634, 1670, 1726, 1766, 1778,
   1830, 1922, 1934, 1986, 2014, 2070, 2102, 2146, 2154, 2230, 2382, 2410, 2426, 2538, 2566, 2582,
   2642, 2678, 2710, 2758, 2790, 2826, 2886, 2902, 2930]

/-- `codeList` has `60` entries. -/
theorem length_codeList : codeList.length = 60 := rfl

/-- Every element of `A₅` has its code in the list (`60` evaluations). -/
theorem codeA_mem : ∀ g : A5, codeA g ∈ codeList := by
  decide +kernel

/-- The index of `g` in `codeList`. -/
def idx (g : A5) : Fin 60 :=
  ⟨codeList.idxOf (codeA g), length_codeList ▸ List.idxOf_lt_length_iff.2 (codeA_mem g)⟩

/-- The code at index `i`. -/
def cd (i : Fin 60) : ℕ :=
  codeList.getD i 0

/-- The code at the index of `g` is the code of `g`. -/
theorem cd_idx (g : A5) : cd (idx g) = codeA g := by
  rw [cd, idx, List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 (codeA_mem g)),
    List.getElem_idxOf]

/-- `idx` is injective. -/
theorem idx_injective : Function.Injective idx := fun g h e =>
  codeA_injective (by rw [← cd_idx, e, cd_idx])

/-- `|A₅| = 60`. -/
theorem card_A5 : Fintype.card A5 = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  rfl

/-- `idx` is a bijection `A₅ → Fin 60`. -/
theorem idx_bijective : Function.Bijective idx :=
  (Fintype.bijective_iff_injective_and_card idx).2
    ⟨idx_injective, by rw [card_A5, Fintype.card_fin]⟩

/-- The bijection `A₅ ≃ Fin 60`. -/
noncomputable def eIdx : A5 ≃ Fin 60 :=
  Equiv.ofBijective idx idx_bijective

/-- The index of `1` is `59`. -/
theorem idx_one : idx 1 = 59 :=
  rfl

/-- `idx g = 59` iff `g = 1`. -/
theorem idx_eq_iff (g : A5) : idx g = 59 ↔ g = 1 := by
  rw [← idx_one, idx_injective.eq_iff]

/-- Every index is the index of some element. -/
theorem exists_idx (i : Fin 60) : ∃ t, idx t = i :=
  idx_bijective.2 i

/-- The centraliser lists: `cl i` lists the indices of the elements commuting with the element
of index `i`. -/
def clList : List (List ℕ) :=
  [[0, 12, 47, 59], [1, 15, 34, 38, 59], [2, 23, 24, 42, 59], [3, 13, 33, 41, 59], [4, 26, 45, 59],
   [5, 21, 28, 36, 59], [6, 18, 32, 59], [7, 19, 59], [8, 30, 59], [9, 17, 25, 39, 59],
   [10, 37, 59], [11, 14, 27, 43, 59], [0, 12, 47, 59], [3, 13, 33, 41, 59], [11, 14, 27, 43, 59],
   [1, 15, 34, 38, 59], [16, 29, 46, 59], [9, 17, 25, 39, 59], [6, 18, 32, 59], [7, 19, 59],
   [20, 31, 59], [5, 21, 28, 36, 59], [22, 40, 59], [2, 23, 24, 42, 59], [2, 23, 24, 42, 59],
   [9, 17, 25, 39, 59], [4, 26, 45, 59], [11, 14, 27, 43, 59], [5, 21, 28, 36, 59],
   [16, 29, 46, 59], [8, 30, 59], [20, 31, 59], [6, 18, 32, 59], [3, 13, 33, 41, 59],
   [1, 15, 34, 38, 59], [35, 44, 59], [5, 21, 28, 36, 59], [10, 37, 59], [1, 15, 34, 38, 59],
   [9, 17, 25, 39, 59], [22, 40, 59], [3, 13, 33, 41, 59], [2, 23, 24, 42, 59],
   [11, 14, 27, 43, 59], [35, 44, 59], [4, 26, 45, 59], [16, 29, 46, 59], [0, 12, 47, 59],
   [48, 51, 56, 59], [49, 52, 59], [50, 54, 59], [48, 51, 56, 59], [49, 52, 59], [53, 55, 59],
   [50, 54, 59], [53, 55, 59], [48, 51, 56, 59], [57, 58, 59], [57, 58, 59]] ++ [List.range 60]

/-- The centraliser list of the index `i`. -/
def cl (i : Fin 60) : List ℕ :=
  clList.getD i []

/-- **The centraliser table is correct** (`3600` pairs of codes): `j ∈ cl i` iff the codes of
index `i` and `j` commute. -/
theorem cl_spec : ∀ i j : Fin 60, (j.val ∈ cl i ↔ mulC (cd j) (cd i) = mulC (cd i) (cd j)) := by
  decide +kernel

/-- The entries of the centraliser lists are indices. -/
theorem cl_lt : ∀ i : Fin 60, ∀ k ∈ cl i, k < 60 := by
  decide +kernel

/-- `t` centralises `g` iff the index of `t` is in the centraliser list of `g`. -/
theorem mem_centralizer_iff_cl (t g : A5) : t ∈ centralizer {g} ↔ (idx t).val ∈ cl (idx g) := by
  rw [mem_centralizer_singleton_iff, cl_spec, cd_idx, cd_idx, ← codeA_mul, ← codeA_mul]
  exact codeA_injective.eq_iff.symm

/-- The trivial-intersection test on indices. -/
def trivB (i j : Fin 60) : Bool :=
  (cl i).all fun k => !((cl j).contains k) || k == 59

/-- The equal-centraliser test on indices. -/
def sameB (i j : Fin 60) : Bool :=
  (cl i).all (fun k => (cl j).contains k) && (cl j).all fun k => (cl i).contains k

/-- `trivB` as a proposition. -/
theorem trivB_iff (i j : Fin 60) : trivB i j = true ↔ ∀ k ∈ cl i, k ∈ cl j → k = 59 := by
  simp only [trivB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, beq_iff_eq]
  exact forall₂_congr fun _ _ => or_iff_not_imp_left.trans (by simp only [not_not])

/-- `sameB` as a proposition. -/
theorem sameB_iff (i j : Fin 60) :
    sameB i j = true ↔ (∀ k ∈ cl i, k ∈ cl j) ∧ ∀ k ∈ cl j, k ∈ cl i := by
  simp only [sameB, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]

/-- **Trivial intersection on `A₅` is read on indices.** -/
theorem inf_eq_bot_iff (u v : A5) :
    centralizer {u} ⊓ centralizer {v} = ⊥ ↔ trivB (idx u) (idx v) = true := by
  rw [Subgroup.eq_bot_iff_forall, trivB_iff]
  constructor
  · intro h k hk hk'
    obtain ⟨t, ht⟩ := exists_idx ⟨k, cl_lt _ k hk⟩
    have h1 : (idx t).val = k := by rw [ht]
    have ht1 := h t (Subgroup.mem_inf.2 ⟨(mem_centralizer_iff_cl t u).2 (by rw [h1]; exact hk),
      (mem_centralizer_iff_cl t v).2 (by rw [h1]; exact hk')⟩)
    rw [← h1, ht1, idx_one]
    rfl
  · intro h t ht
    rw [Subgroup.mem_inf, mem_centralizer_iff_cl, mem_centralizer_iff_cl] at ht
    exact (idx_eq_iff t).1 (Fin.ext (h _ ht.1 ht.2))

/-- **Equal centralisers on `A₅` are read on indices.** -/
theorem centralizer_eq_iff (u v : A5) :
    centralizer {u} = centralizer {v} ↔ sameB (idx u) (idx v) = true := by
  rw [SetLike.ext_iff, sameB_iff]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨t, ht⟩ := exists_idx ⟨k, cl_lt _ k hk⟩
      have h1 : (idx t).val = k := by rw [ht]
      rw [← h1, ← mem_centralizer_iff_cl, ← h, mem_centralizer_iff_cl, h1]
      exact hk
    · obtain ⟨t, ht⟩ := exists_idx ⟨k, cl_lt _ k hk⟩
      have h1 : (idx t).val = k := by rw [ht]
      rw [← h1, ← mem_centralizer_iff_cl, h, mem_centralizer_iff_cl, h1]
      exact hk
  · rintro ⟨h1, h2⟩ t
    rw [mem_centralizer_iff_cl, mem_centralizer_iff_cl]
    exact ⟨h1 _, h2 _⟩

/-- The count of trivial intersections on indices (`3600` pairs). -/
theorem count_trivB :
    (univ.filter fun p : Fin 60 × Fin 60 => trivB p.1 p.2 = true).card = 3300 := by
  decide +kernel

/-- The count of the pairs of nontrivial elements with equal centralisers, on indices. -/
theorem count_sameB :
    (univ.filter fun p : Fin 60 × Fin 60 => p.1 ≠ 59 ∧ p.2 ≠ 59 ∧ sameB p.1 p.2 = true).card =
      181 := by
  decide +kernel

/-- The count of the pairs containing the identity, on indices. -/
theorem count_one : (univ.filter fun p : Fin 60 × Fin 60 => p.1 = 59 ∨ p.2 = 59).card = 119 := by
  decide +kernel

/-- For nontrivial indices, a nontrivial intersection means equal centralisers. -/
theorem trivB_false_iff : ∀ i j : Fin 60, i ≠ 59 → j ≠ 59 →
    (trivB i j = false ↔ sameB i j = true) := by
  decide +kernel

/-- The centraliser lists have no repetition: their lengths are the centraliser orders. -/
theorem card_filter_cl : ∀ i : Fin 60,
    (univ.filter fun k : Fin 60 => k.val ∈ cl i).card = (cl i).length := by
  decide +kernel

/-- The number of indices with each centraliser order. -/
theorem count_lengths :
    (univ.filter fun i : Fin 60 => (cl i).length = 4).card = 15 ∧
      (univ.filter fun i : Fin 60 => (cl i).length = 3).card = 20 ∧
      (univ.filter fun i : Fin 60 => (cl i).length = 5).card = 24 ∧
      (univ.filter fun i : Fin 60 => (cl i).length = 60).card = 1 := by
  decide +kernel

end Codes

section Count

/-- `|A₅ × A₅| = 3600`. -/
theorem card_A5_sq : Nat.card (A5 × A5) = 3600 := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card, card_A5]

/-- **Exactly `3300` of the `3600` ordered pairs of `A₅` have `C(u) ∩ C(v) = 1`.** -/
theorem card_trivial_pairs :
    Nat.card {p : A5 × A5 // centralizer {p.1} ⊓ centralizer {p.2} = ⊥} = 3300 := by
  rw [Nat.card_congr ((eIdx.prodCongr eIdx).subtypeEquiv
      (q := fun p : Fin 60 × Fin 60 => trivB p.1 p.2 = true) fun p => inf_eq_bot_iff p.1 p.2),
    Nat.card_eq_fintype_card, Fintype.card_subtype, count_trivB]

/-- `119` pairs contain the identity. -/
theorem card_pairs_one : Nat.card {p : A5 × A5 // p.1 = 1 ∨ p.2 = 1} = 119 := by
  rw [Nat.card_congr ((eIdx.prodCongr eIdx).subtypeEquiv
      (q := fun p : Fin 60 × Fin 60 => p.1 = 59 ∨ p.2 = 59) fun p => by
        rw [← idx_eq_iff, ← idx_eq_iff]; rfl),
    Nat.card_eq_fintype_card, Fintype.card_subtype, count_one]

/-- **`181` pairs of nontrivial elements share their centraliser.** -/
theorem card_same_centralizer :
    Nat.card {p : A5 × A5 // p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ centralizer {p.1} = centralizer {p.2}} =
      181 := by
  rw [Nat.card_congr ((eIdx.prodCongr eIdx).subtypeEquiv
      (q := fun p : Fin 60 × Fin 60 => p.1 ≠ 59 ∧ p.2 ≠ 59 ∧ sameB p.1 p.2 = true) fun p => by
        simp only [ne_eq]
        rw [← idx_eq_iff p.1, ← idx_eq_iff p.2, centralizer_eq_iff]
        rfl),
    Nat.card_eq_fintype_card, Fintype.card_subtype, count_sameB]

/-- **Two distinct centralisers of nontrivial elements meet trivially**: for `u, v ≠ 1`,
`C(u) ∩ C(v) ≠ 1` iff `C(u) = C(v)`. So the `300` pairs counted by `card_pairs_one` and
`card_same_centralizer` are exactly those with a nontrivial intersection. -/
theorem inf_ne_bot_iff {u v : A5} (hu : u ≠ 1) (hv : v ≠ 1) :
    centralizer {u} ⊓ centralizer {v} ≠ ⊥ ↔ centralizer {u} = centralizer {v} := by
  rw [ne_eq, inf_eq_bot_iff, centralizer_eq_iff, Bool.not_eq_true]
  exact trivB_false_iff _ _ (fun h => hu ((idx_eq_iff u).1 h)) fun h => hv ((idx_eq_iff v).1 h)

/-- The order of a centraliser is the length of its list. -/
theorem card_centralizer (g : A5) : Nat.card (centralizer {g}) = (cl (idx g)).length := by
  rw [← card_filter_cl, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (eIdx.subtypeEquiv fun t => mem_centralizer_iff_cl t g)

/-- The centralisers of `A₅`: `15` elements have a centraliser of order `4`, `20` of order `3`,
`24` of order `5`, and only `1` has the whole group. -/
theorem card_by_centralizer :
    Nat.card {g : A5 // Nat.card (centralizer {g}) = 4} = 15 ∧
      Nat.card {g : A5 // Nat.card (centralizer {g}) = 3} = 20 ∧
      Nat.card {g : A5 // Nat.card (centralizer {g}) = 5} = 24 ∧
      Nat.card {g : A5 // Nat.card (centralizer {g}) = 60} = 1 := by
  have key : ∀ r : ℕ, Nat.card {g : A5 // Nat.card (centralizer {g}) = r} =
      (univ.filter fun i : Fin 60 => (cl i).length = r).card := fun r => by
    rw [Nat.card_congr (eIdx.subtypeEquiv (q := fun i : Fin 60 => (cl i).length = r) fun g => by
        rw [card_centralizer]; rfl),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [key, key, key, key]
  exact count_lengths

/-- The probability `3300 / 3600 = 11 / 12`. -/
theorem prob_trivial_pairs :
    (Nat.card {p : A5 × A5 // centralizer {p.1} ⊓ centralizer {p.2} = ⊥} : ℚ) /
      Nat.card (A5 × A5) = 11 / 12 := by
  rw [card_trivial_pairs, card_A5_sq]
  norm_num

/-- **The letter of the outer motif is read exactly for `3300` of the `3600` pairs `(A, B)`**,
for every `w ∈ A₅`: `(A, B) ↦ (w A, w B) = (u, w v w⁻¹)` is a bijection. -/
theorem card_outer_unique (w : A5) :
    Nat.card {AB : A5 × A5 // ∀ x, OuterEqs (w * AB.1) (AB.2 * w) (AB.2 * AB.1⁻¹)
      (AB.2⁻¹ * AB.1) x ↔ x = w} = 3300 := by
  rw [← card_trivial_pairs]
  refine Nat.card_congr (((Equiv.mulLeft w).prodCongr (Equiv.mulLeft w)).subtypeEquiv
    fun AB => ?_)
  rw [outer_unique_iff, conj_last]
  rfl

/-- **Unique recovery of the letter has probability exactly `11/12`** over uniform independent
`A, B`, for every `w`. -/
theorem prob_outer_unique (w : A5) :
    (Nat.card {AB : A5 × A5 // ∀ x, OuterEqs (w * AB.1) (AB.2 * w) (AB.2 * AB.1⁻¹)
      (AB.2⁻¹ * AB.1) x ↔ x = w} : ℚ) / Nat.card (A5 × A5) = 11 / 12 := by
  rw [card_outer_unique, card_A5_sq]
  norm_num

/-- **The middle motif: `E = c a⁻¹` is read exactly for `3300` of the `3600` pairs `(b, d)`**,
for all `a, c, w`: `(b, d) ↦ (u, E⁻¹ v E) = (a w b, a w d E)` is a bijection. -/
theorem card_middle_unique (a c w : A5) :
    Nat.card {bd : A5 × A5 // ∀ X, MiddleEqs (a * w * bd.1) (c * w * bd.2)
      (c * (a⁻¹ * bd.1⁻¹) * bd.2) (a * (c⁻¹ * bd.2⁻¹) * bd.1) X ↔ X = c * a⁻¹} = 3300 := by
  rw [← card_trivial_pairs]
  refine Nat.card_congr (((Equiv.mulLeft (a * w)).prodCongr
    ((Equiv.mulLeft (a * w)).trans (Equiv.mulRight (c * a⁻¹)))).subtypeEquiv fun bd => ?_)
  obtain ⟨e₁, e₂, e₃, -⟩ := middle_identities a w bd.1 c bd.2
  have e₄ : (c * a⁻¹)⁻¹ * (c * a⁻¹ * (a * w * bd.1) * (bd.1⁻¹ * bd.2)) * (c * a⁻¹) =
      a * w * bd.2 * (c * a⁻¹) := by group
  rw [e₁, e₂, e₃, middle_unique_iff, e₄]
  rfl

end Count

/-! ## Part 5. Inversion from the normalised symbols (§4) -/

section Positions

/-- **A first and a last occurrence**: among the `81` assignments of first (`0`), middle (`1`)
or last (`2`) to the four occurrences of a variable, `50` have a first and a last one. -/
theorem card_first_last :
    (univ.filter fun f : Fin 4 → Fin 3 => (∃ i, f i = 0) ∧ ∃ i, f i = 2).card = 50 := by
  decide +kernel

/-- The probability `50/81 = 1 - 2 (2/3)⁴ + (1/3)⁴` for four independent uniform positions. -/
theorem prob_first_last :
    ((univ.filter fun f : Fin 4 → Fin 3 => (∃ i, f i = 0) ∧ ∃ i, f i = 2).card : ℚ) /
        Fintype.card (Fin 4 → Fin 3) = 50 / 81 ∧
      (50 / 81 : ℚ) = 1 - 2 * (2 / 3) ^ 4 + (1 / 3) ^ 4 := by
  rw [card_first_last, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- **The density of uniquely determined seeds**: `(50/81)(11/12) = 275/486`. -/
theorem seed_density : (50 / 81 : ℚ) * (11 / 12) = 275 / 486 := by
  norm_num

end Positions

section Propagation

variable {G : Type*} [Group G] {m n : ℕ} (W : Fin m → Fin 3 → Fin n)

/-- The number of positions of the constraint `j` whose variable lies in `U`. -/
def hits (U : Finset (Fin n)) (j : Fin m) : ℕ :=
  (univ.filter fun i : Fin 3 => W j i ∈ U).card

/-- **A stopping set**: no constraint meets `U` exactly once. -/
def IsStopping (U : Finset (Fin n)) : Prop :=
  ∀ j, hits W U j ≠ 1

/-- The letter at position `i` of a constraint with output `y`, solved from the two other
letters of `l` (the latin property of the group law). -/
def solveAt (y : G) (l : Fin 3 → G) (i : Fin 3) : G :=
  ![y * (l 1 * l 2)⁻¹, (l 0)⁻¹ * y * (l 2)⁻¹, (l 0 * l 1)⁻¹ * y] i

/-- The solved letter is the true one when the two other letters are. -/
theorem solveAt_eq {y : G} {l l' : Fin 3 → G} {i : Fin 3} (hl : l 0 * l 1 * l 2 = y)
    (h : ∀ k, k ≠ i → l' k = l k) : solveAt y l' i = l i := by
  subst hl
  fin_cases i
  · simp only [solveAt, Fin.zero_eta, Matrix.cons_val_zero]
    rw [h 1 (by decide), h 2 (by decide)]
    group
  · simp only [solveAt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h 0 (by decide), h 2 (by decide)]
    group
  · simp only [solveAt, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [h 0 (by decide), h 1 (by decide)]
    group

/-- **One propagation step**: a constraint `j` meets the unknown set `U` exactly once, at the
position `i`; the letter of `W j i` is solved from the output `y j` and the two known letters,
and `W j i` becomes known. A state is a pair (unknown set, current values). -/
inductive Step (y : Fin m → G) :
    Finset (Fin n) × (Fin n → G) → Finset (Fin n) × (Fin n → G) → Prop
  | solve (U : Finset (Fin n)) (val : Fin n → G) (j : Fin m) (i : Fin 3) (hj : hits W U j = 1)
      (hi : W j i ∈ U) :
      Step y (U, val)
        (U.erase (W j i), Function.update val (W j i) (solveAt (y j) (fun k => val (W j k)) i))

/-- The values off the unknown set are those of `z`. -/
def Correct (z : Fin n → G) (s : Finset (Fin n) × (Fin n → G)) : Prop :=
  ∀ v, v ∉ s.1 → s.2 v = z v

variable {W}

/-- In a constraint meeting `U` exactly once, at `i`, the other positions are known. -/
theorem notMem_of_hits {U : Finset (Fin n)} {j : Fin m} {i k : Fin 3} (hj : hits W U j = 1)
    (hi : W j i ∈ U) (hk : k ≠ i) : W j k ∉ U := by
  intro hk'
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hj
  have h1 : i ∈ univ.filter fun i => W j i ∈ U := by simp [hi]
  have h2 : k ∈ univ.filter fun i => W j i ∈ U := by simp [hk']
  rw [ha, mem_singleton] at h1 h2
  exact hk (h2.trans h1.symm)

/-- **A step keeps every known value correct** when `y = F_H(z)`. -/
theorem Step.correct {y : Fin m → G} {z : Fin n → G} (hy : y = hostMap W z)
    {s s' : Finset (Fin n) × (Fin n → G)} (h : Step W y s s') (hs : Correct z s) :
    Correct z s' := by
  subst hy
  cases h with
  | solve U val j i hj hi =>
    have hsolve : solveAt (hostMap W z j) (fun k => val (W j k)) i = z (W j i) :=
      solveAt_eq (l := fun k => z (W j k)) rfl fun k hk => hs _ (notMem_of_hits hj hi hk)
    intro v hv
    dsimp only
    by_cases hvj : v = W j i
    · rw [hvj, Function.update_self, hsolve]
    · rw [Function.update_of_ne hvj]
      exact hs v fun hU => hv (mem_erase.2 ⟨hvj, hU⟩)

/-- A step only shrinks the unknown set. -/
theorem Step.subset {y : Fin m → G} {s s' : Finset (Fin n) × (Fin n → G)}
    (h : Step W y s s') : s'.1 ⊆ s.1 := by
  cases h
  exact erase_subset _ _

/-- A step removes one unknown. -/
theorem Step.card_lt {y : Fin m → G} {s s' : Finset (Fin n) × (Fin n → G)}
    (h : Step W y s s') : s'.1.card < s.1.card := by
  cases h with
  | solve U val j i hj hi => exact card_erase_lt_of_mem hi

/-- **A terminal state has a stopping set of unknowns.** -/
theorem isStopping_of_terminal {y : Fin m → G} {s : Finset (Fin n) × (Fin n → G)}
    (h : ∀ s', ¬ Step W y s s') : IsStopping W s.1 := by
  intro j hj
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hj
  have hmem : i ∈ univ.filter fun i => W j i ∈ s.1 := by
    rw [hi]
    exact mem_singleton_self i
  exact h _ (Step.solve s.1 s.2 j i hj (mem_filter.1 hmem).2)

/-- Runs keep the known values correct. -/
theorem reach_correct {y : Fin m → G} {z : Fin n → G} (hy : y = hostMap W z)
    {s s' : Finset (Fin n) × (Fin n → G)} (h : Relation.ReflTransGen (Step W y) s s')
    (hs : Correct z s) : Correct z s' := by
  induction h with
  | refl => exact hs
  | tail _ hst ih => exact hst.correct hy ih

/-- Runs only shrink the unknown set. -/
theorem reach_subset {y : Fin m → G} {s s' : Finset (Fin n) × (Fin n → G)}
    (h : Relation.ReflTransGen (Step W y) s s') : s'.1 ⊆ s.1 := by
  induction h with
  | refl => exact Subset.refl _
  | tail _ hst ih => exact hst.subset.trans ih

/-- Propagation terminates: from every state some terminal state is reached. -/
theorem exists_terminal (y : Fin m → G) (s : Finset (Fin n) × (Fin n → G)) :
    ∃ s', Relation.ReflTransGen (Step W y) s s' ∧ ∀ s'', ¬ Step W y s' s'' := by
  induction h : s.1.card using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    by_cases hs : ∃ s', Step W y s s'
    · obtain ⟨s', hs'⟩ := hs
      obtain ⟨t, ht, hterm⟩ := ih _ (h ▸ hs'.card_lt) s' rfl
      exact ⟨t, Relation.ReflTransGen.head hs' ht, hterm⟩
    · exact ⟨s, Relation.ReflTransGen.refl, fun s' h => hs ⟨s', h⟩⟩

/-- **The end of a propagation**: its unknown set is a stopping set inside the initial one, and
every value found is correct. -/
theorem propagation_terminal {y : Fin m → G} {z : Fin n → G} (hy : y = hostMap W z)
    {s₀ s : Finset (Fin n) × (Fin n → G)} (hc : Correct z s₀)
    (hr : Relation.ReflTransGen (Step W y) s₀ s) (hterm : ∀ s', ¬ Step W y s s') :
    IsStopping W s.1 ∧ s.1 ⊆ s₀.1 ∧ Correct z s :=
  ⟨isStopping_of_terminal hterm, reach_subset hr, reach_correct hy hr hc⟩

/-- **Propagation recovers the witness**: if no nonempty stopping set has at most `t`
variables, at most `t` variables are initially unknown and the known values are correct, every
terminal state of the propagation has no unknown and the values of `z`. -/
theorem propagation_recovers {t : ℕ} {y : Fin m → G} {z : Fin n → G} (hy : y = hostMap W z)
    (hstop : ∀ U : Finset (Fin n), U.Nonempty → U.card ≤ t → ¬ IsStopping W U)
    {s₀ s : Finset (Fin n) × (Fin n → G)} (h₀ : s₀.1.card ≤ t) (hc : Correct z s₀)
    (hr : Relation.ReflTransGen (Step W y) s₀ s) (hterm : ∀ s', ¬ Step W y s s') :
    s.1 = ∅ ∧ s.2 = z := by
  obtain ⟨hS, hsub, hcs⟩ := propagation_terminal hy hc hr hterm
  have he : s.1 = ∅ := by
    by_contra hne
    exact hstop s.1 (nonempty_iff_ne_empty.2 hne) ((card_le_card hsub).trans h₀) hS
  refine ⟨he, funext fun v => hcs v ?_⟩
  rw [he]
  exact notMem_empty v

/-- Some propagation run recovers the witness, under the same hypotheses. -/
theorem exists_propagation_recovers {t : ℕ} {y : Fin m → G} {z : Fin n → G}
    (hy : y = hostMap W z)
    (hstop : ∀ U : Finset (Fin n), U.Nonempty → U.card ≤ t → ¬ IsStopping W U)
    {s₀ : Finset (Fin n) × (Fin n → G)} (h₀ : s₀.1.card ≤ t) (hc : Correct z s₀) :
    ∃ s, Relation.ReflTransGen (Step W y) s₀ s ∧ s.1 = ∅ ∧ s.2 = z := by
  obtain ⟨s, hr, hterm⟩ := exists_terminal y s₀
  exact ⟨s, hr, propagation_recovers hy hstop h₀ hc hr hterm⟩

end Propagation

section Colouring

/-- **Greedy colouring, on a finite set**: in a graph of maximum degree at most `d`, any finite
set of vertices has a proper colouring with `d + 1` colours. -/
theorem exists_proper_on {V : Type*} [Fintype V] [DecidableEq V] (Gr : SimpleGraph V)
    [DecidableRel Gr.Adj] {d : ℕ} (hd : ∀ v, Gr.degree v ≤ d) (s : Finset V) :
    ∃ c : V → Fin (d + 1), ∀ u ∈ s, ∀ v ∈ s, Gr.Adj u v → c u ≠ c v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    have hlt : ((Gr.neighborFinset a).image c).card < (univ : Finset (Fin (d + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (hd a))
    obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hfree : ∀ v, Gr.Adj a v → k ≠ c v := fun v hv h =>
      hk (h ▸ mem_image_of_mem c ((Gr.mem_neighborFinset a v).2 hv))
    refine ⟨Function.update c a k, ?_⟩
    intro u hu v hv huv
    rw [mem_insert] at hu hv
    by_cases hua : u = a
    · subst hua
      rw [Function.update_self, Function.update_of_ne (Gr.ne_of_adj huv).symm]
      exact hfree v huv
    · by_cases hva : v = a
      · subst hva
        rw [Function.update_self, Function.update_of_ne hua]
        exact (hfree u huv.symm).symm
      · rw [Function.update_of_ne hua, Function.update_of_ne hva]
        exact hc u (hu.resolve_left hua) v (hv.resolve_left hva) huv

/-- **Greedy colouring**: a finite graph of maximum degree at most `d` is
`(d + 1)`-colourable. -/
theorem colorable_of_degree_le {V : Type*} [Fintype V] [DecidableEq V] (Gr : SimpleGraph V)
    [DecidableRel Gr.Adj] {d : ℕ} (hd : ∀ v, Gr.degree v ≤ d) : Gr.Colorable (d + 1) := by
  obtain ⟨c, hc⟩ := exists_proper_on Gr hd univ
  exact ⟨SimpleGraph.Coloring.mk c fun {u v} h => hc u (mem_univ u) v (mem_univ v) h⟩

variable {m n : ℕ}

/-- **The primal graph** of the host: two distinct variables are adjacent when some constraint
contains both. -/
def primal (W : Fin m → Fin 3 → Fin n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ j i k, W j i = u ∧ W j k = v
  symm := ⟨fun _ _ ⟨hne, j, i, k, hi, hk⟩ => ⟨hne.symm, j, k, i, hk, hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in the primal graph is decidable. -/
instance (W : Fin m → Fin 3 → Fin n) : DecidableRel (primal W).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ j i k, W j i = u ∧ W j k = v))

/-- The occurrences `(j, i)` of the variable `v`. -/
def occ (W : Fin m → Fin 3 → Fin n) (v : Fin n) : Finset (Fin m × Fin 3) :=
  univ.filter fun ji => W ji.1 ji.2 = v

variable (W : Fin m → Fin 3 → Fin n)

/-- Each occurrence of `v` brings at most two neighbours. -/
theorem degree_primal_le (v : Fin n) : (primal W).degree v ≤ 2 * (occ W v).card := by
  have hsub : (primal W).neighborFinset v ⊆
      (occ W v).biUnion fun ji => (univ.erase ji.2).image (W ji.1) := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    obtain ⟨hne, j, i, k, hi, hk⟩ := hu
    refine mem_biUnion.2 ⟨(j, i), by simp [occ, hi], mem_image.2 ⟨k, mem_erase.2 ⟨?_,
      mem_univ _⟩, hk⟩⟩
    rintro rfl
    exact hne (hi.symm.trans hk)
  calc (primal W).degree v = ((primal W).neighborFinset v).card := rfl
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ ji ∈ occ W v, ((univ.erase ji.2).image (W ji.1)).card := card_biUnion_le
    _ ≤ ∑ _ji ∈ occ W v, 2 := sum_le_sum fun ji _ => card_image_le.trans (by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    _ = 2 * (occ W v).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Nine colours**: if every variable has at most four occurrences, the primal graph has
degree at most `8` and is `9`-colourable. -/
theorem colorable_primal (h4 : ∀ v, (occ W v).card ≤ 4) : (primal W).Colorable 9 :=
  colorable_of_degree_le (primal W) (d := 8) fun v =>
    (degree_primal_le W v).trans (by have := h4 v; omega)

/-- **A letter enters at most nine success indicators**: if the indicator of `w` reads the
letters of two constraints `piv w` and `piv' w` containing `w`, and every variable has at most
four occurrences, the letter of `x` enters at most `9` indicators (`x` and its neighbours). -/
theorem card_indicators_le (h4 : ∀ v, (occ W v).card ≤ 4) (piv piv' : Fin n → Fin m)
    (hpiv : ∀ w, ∃ i, W (piv w) i = w) (hpiv' : ∀ w, ∃ i, W (piv' w) i = w) (x : Fin n) :
    (univ.filter fun w => ∃ k, W (piv w) k = x ∨ W (piv' w) k = x).card ≤ 9 := by
  have hsub : (univ.filter fun w => ∃ k, W (piv w) k = x ∨ W (piv' w) k = x) ⊆
      insert x ((primal W).neighborFinset x) := by
    intro w hw
    rw [mem_filter] at hw
    obtain ⟨k, hk⟩ := hw.2
    rw [mem_insert, SimpleGraph.mem_neighborFinset]
    by_cases hwx : x = w
    · exact Or.inl hwx.symm
    · right
      refine ⟨hwx, ?_⟩
      rcases hk with hk | hk
      · obtain ⟨i, hi⟩ := hpiv w
        exact ⟨piv w, k, i, hk, hi⟩
      · obtain ⟨i, hi⟩ := hpiv' w
        exact ⟨piv' w, k, i, hk, hi⟩
  calc _ ≤ (insert x ((primal W).neighborFinset x)).card := card_le_card hsub
    _ ≤ ((primal W).neighborFinset x).card + 1 := card_insert_le _ _
    _ ≤ 9 := by
      have := (degree_primal_le W x).trans (Nat.mul_le_mul_left 2 (h4 x))
      exact Nat.succ_le_succ (by simpa using this)

/-- `S` is independent for the host: no constraint contains two distinct variables of `S`. -/
def Indep (S : Finset (Fin n)) : Prop :=
  ∀ j i k, W j i ∈ S → W j k ∈ S → W j i = W j k

/-- **The colour classes of a proper colouring of the primal graph are independent.** -/
theorem indep_colourClass {α : Type*} [DecidableEq α] (c : (primal W).Coloring α) (a : α) :
    Indep W (univ.filter fun v => c v = a) := by
  intro j i k hi hk
  by_contra hne
  rw [mem_filter] at hi hk
  exact c.valid ⟨hne, j, i, k, rfl, rfl⟩ (hi.2.trans hk.2.symm)

variable {G : Type*} [Group G]

/-- **Simultaneous normalisation** of the variables of `S`: each `v ∈ S` gets the letter that
brings its pivot `piv v`, where it sits at position `pos v`, to `1`. -/
def normaliseAll (z : Fin n → G) (S : Finset (Fin n)) (piv : Fin n → Fin m)
    (pos : Fin n → Fin 3) : Fin n → G :=
  fun v => if v ∈ S then pivotVal W z (piv v) (pos v) else z v

/-- **Simultaneous normalisations give the individual symbols**: for an independent `S`, every
constraint containing `v ∈ S` has, after the simultaneous normalisation of `S`, the output it
has after the normalisation of `v` alone. -/
theorem hostMap_normaliseAll {z : Fin n → G} {S : Finset (Fin n)} {piv : Fin n → Fin m}
    {pos : Fin n → Fin 3} (hS : Indep W S) (hpiv : ∀ v ∈ S, W (piv v) (pos v) = v) {v : Fin n}
    (hv : v ∈ S) {q : Fin m} {k : Fin 3} (hq : W q k = v) :
    hostMap W (normaliseAll W z S piv pos) q = hostMap W (normalise W z (piv v) (pos v)) q := by
  have key : ∀ i, normaliseAll W z S piv pos (W q i) = normalise W z (piv v) (pos v) (W q i) := by
    intro i
    by_cases hi : W q i = v
    · rw [hi, normaliseAll, ite_eq_left hv, normalise, hpiv v hv, Function.update_self]
    · have hnot : W q i ∉ S := fun h => hi ((hS q i k h (hq ▸ hv)).trans hq)
      rw [normaliseAll, ite_eq_right hnot, normalise,
        Function.update_of_ne (by rw [hpiv v hv]; exact hi)]
  simp only [hostMap_apply, key]

/-- The simultaneous normalisation brings every pivot of `S` to `1`. -/
theorem hostMap_normaliseAll_pivot {z : Fin n → G} {S : Finset (Fin n)} {piv : Fin n → Fin m}
    {pos : Fin n → Fin 3} (hS : Indep W S) (hpiv : ∀ v ∈ S, W (piv v) (pos v) = v) {v : Fin n}
    (hv : v ∈ S) (hinj : Function.Injective (W (piv v))) :
    hostMap W (normaliseAll W z S piv pos) (piv v) = 1 := by
  rw [hostMap_normaliseAll W hS hpiv hv (hpiv v hv), hostMap_normalise_self hinj]

/-- **Eighteen experiments suffice**: for a proper colouring `c` of the primal graph, the
normalisation of the colour class of `v` gives at every constraint containing `v` the symbol of
the individual normalisation of `v`. With `9` colours and two pivots per variable (first, then
last), `18` simultaneous normalisations give all the symbols. -/
theorem hostMap_normaliseAll_colour {α : Type*} [DecidableEq α] (c : (primal W).Coloring α)
    {z : Fin n → G} {piv : Fin n → Fin m} {pos : Fin n → Fin 3}
    (hpiv : ∀ v, W (piv v) (pos v) = v) (v : Fin n) {q : Fin m} {k : Fin 3} (hq : W q k = v) :
    hostMap W (normaliseAll W z (univ.filter fun u => c u = c v) piv pos) q =
      hostMap W (normalise W z (piv v) (pos v)) q :=
  hostMap_normaliseAll W (indep_colourClass W c (c v)) (fun u _ => hpiv u)
    (mem_filter.2 ⟨mem_univ v, rfl⟩) hq

end Colouring

section UnionBound

open MeasureTheory

/-- **The union bound**: if each event `B i` has probability at most `ε i`, none of them occurs
with probability at least `1 - ∑ ε i`. -/
theorem union_bound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype ι] (B : ι → Set Ω) (ε : ι → ENNReal) (h : ∀ i, μ (B i) ≤ ε i) :
    1 - ∑ i, ε i ≤ μ {ω | ∀ i, ω ∉ B i} := by
  have hU : μ (⋃ i, B i) ≤ ∑ i, ε i :=
    (measure_iUnion_fintype_le μ B).trans (sum_le_sum fun i _ => h i)
  have hc : {ω | ∀ i, ω ∉ B i} = (⋃ i, B i)ᶜ := by
    ext ω
    simp
  have h1 : (1 : ENNReal) ≤ μ (⋃ i, B i) + μ (⋃ i, B i)ᶜ := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ ((⋃ i, B i) ∪ (⋃ i, B i)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measure_union_le _ _
  rw [hc]
  calc 1 - ∑ i, ε i ≤ 1 - μ (⋃ i, B i) := tsub_le_tsub_left hU 1
    _ ≤ μ (⋃ i, B i)ᶜ := tsub_le_iff_left.2 h1

/-- **All `2n` normalised answers are right with probability at least `1 - 2 n ε`** when each
is wrong with probability at most `ε`. -/
theorem union_bound_two_n {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (B : Fin n × Fin 2 → Set Ω) (ε : ENNReal)
    (h : ∀ i, μ (B i) ≤ ε) : 1 - 2 * n * ε ≤ μ {ω | ∀ i, ω ∉ B i} := by
  have hs : ∑ _i : Fin n × Fin 2, ε = 2 * n * ε := by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [← hs]
  exact union_bound μ B (fun _ => ε) h

end UnionBound

/-! ## Part 6. The deviation lemma (§5) -/

section Deviation

variable {V S : Type*} [Fintype V] [DecidableEq V] [DecidableEq S] (Gr : SimpleGraph V)
  [DecidableRel Gr.Adj]

/-- The closed neighbourhood `{v} ∪ N(v)`. -/
def closedNbhd (v : V) : Finset V :=
  insert v (Gr.neighborFinset v)

/-- A synchronous rule is local: the new state of `v` depends only on the states on the closed
neighbourhood of `v`. -/
def IsLocalRule (f : (V → S) → V → S) : Prop :=
  ∀ x x' v, (∀ u ∈ closedNbhd Gr v, x u = x' u) → f x v = f x' v

/-- The set of the vertices where two states differ. -/
def diffSet (x x' : V → S) : Finset V :=
  univ.filter fun v => x v ≠ x' v

/-- `u ∈ {v} ∪ N(v)` iff `v ∈ {u} ∪ N(u)`. -/
theorem mem_closedNbhd_comm {u v : V} : u ∈ closedNbhd Gr v ↔ v ∈ closedNbhd Gr u := by
  simp only [closedNbhd, mem_insert, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- `|{v} ∪ N(v)| ≤ d + 1`. -/
theorem card_closedNbhd_le {d : ℕ} (hd : ∀ v, Gr.degree v ≤ d) (v : V) :
    (closedNbhd Gr v).card ≤ d + 1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (hd v))

/-- **One round**: a local rule multiplies the number of differences by at most `d + 1`. -/
theorem card_diffSet_rule_le {f : (V → S) → V → S} (hf : IsLocalRule Gr f) {d : ℕ}
    (hd : ∀ v, Gr.degree v ≤ d) (x x' : V → S) :
    (diffSet (f x) (f x')).card ≤ (d + 1) * (diffSet x x').card := by
  have hsub : diffSet (f x) (f x') ⊆ (diffSet x x').biUnion (closedNbhd Gr) := by
    intro v hv
    simp only [diffSet, mem_filter, mem_univ, true_and] at hv
    by_contra hcon
    apply hv
    apply hf
    intro u hu
    by_contra hne
    exact hcon (mem_biUnion.2 ⟨u, by simp [diffSet, hne], (mem_closedNbhd_comm Gr).1 hu⟩)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ u ∈ diffSet x x', (closedNbhd Gr u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ diffSet x x', (d + 1) := sum_le_sum fun u _ => card_closedNbhd_le Gr hd u
    _ = (d + 1) * (diffSet x x').card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The run of the rules `f 0, f 1, …` for `R` rounds. -/
def run (f : ℕ → (V → S) → V → S) : ℕ → (V → S) → V → S
  | 0, x => x
  | R + 1, x => f R (run f R x)

/-- **The deviation lemma**: two runs of local rules on a graph of degree at most `d` whose
initial states differ on `k` vertices differ on at most `(d + 1)^R k` vertices after `R`
rounds. -/
theorem card_diffSet_run_le {f : ℕ → (V → S) → V → S} (hf : ∀ r, IsLocalRule Gr (f r))
    {d : ℕ} (hd : ∀ v, Gr.degree v ≤ d) (x x' : V → S) (R : ℕ) :
    (diffSet (run f R x) (run f R x')).card ≤ (d + 1) ^ R * (diffSet x x').card := by
  induction R with
  | zero => simp [run]
  | succ R ih =>
    calc (diffSet (run f (R + 1) x) (run f (R + 1) x')).card
        ≤ (d + 1) * (diffSet (run f R x) (run f R x')).card :=
          card_diffSet_rule_le Gr (hf R) hd _ _
      _ ≤ (d + 1) * ((d + 1) ^ R * (diffSet x x').card) := Nat.mul_le_mul_left _ ih
      _ = (d + 1) ^ (R + 1) * (diffSet x x').card := by ring

/-- **The deviation lemma for degree `8`**: at most `9^R k` differences after `R` rounds. -/
theorem card_diffSet_run_le_nine {f : ℕ → (V → S) → V → S} (hf : ∀ r, IsLocalRule Gr (f r))
    (hd : ∀ v, Gr.degree v ≤ 8) (x x' : V → S) (R : ℕ) :
    (diffSet (run f R x) (run f R x')).card ≤ 9 ^ R * (diffSet x x').card :=
  card_diffSet_run_le Gr hf hd x x' R

end Deviation

/-! ## Part 7. From an exact decider on the same host (§6) -/

section Decider

variable {G : Type*} [Group G] {m n : ℕ} (W : Fin m → Fin 3 → Fin n)

/-- **The proposal word**: the output `p` set to `1`, the outputs `Q 0, Q 1, Q 2` set to the
guesses `g 0, g 1, g 2`, the other outputs those of `y`. -/
def proposal (y : Fin m → G) (p : Fin m) (Q : Fin 3 → Fin m) (g : Fin 3 → G) : Fin m → G :=
  fun j => if j = p then 1 else if j = Q 0 then g 0 else if j = Q 1 then g 1 else
    if j = Q 2 then g 2 else y j

/-- **No quasi-collision** at `y₀` up to `r` outputs: every word of `Im F_H` that differs from
`y₀` in at most `r` outputs is `y₀`. -/
def NoQuasiCollision [DecidableEq G] (y₀ : Fin m → G) (r : ℕ) : Prop :=
  ∀ z' : Fin n → G, (univ.filter fun j => hostMap W z' j ≠ y₀ j).card ≤ r → hostMap W z' = y₀

variable {W}

/-- The proposal at `Q k` is the guess `g k`. -/
theorem proposal_Q {y : Fin m → G} {p : Fin m} {Q : Fin 3 → Fin m} (hQ : Function.Injective Q)
    (hQp : ∀ k, Q k ≠ p) (g : Fin 3 → G) (k : Fin 3) : proposal y p Q g (Q k) = g k := by
  have h01 : Q 0 ≠ Q 1 := hQ.ne (by decide)
  have h02 : Q 0 ≠ Q 2 := hQ.ne (by decide)
  have h12 : Q 1 ≠ Q 2 := hQ.ne (by decide)
  fin_cases k <;> simp [proposal, hQp, h01.symm, h02.symm, h12.symm]

/-- Off `Q`, the proposals do not depend on the guesses. -/
theorem proposal_of_ne {y : Fin m → G} {p : Fin m} {Q : Fin 3 → Fin m} {j : Fin m}
    (hj : ∀ k, j ≠ Q k) (g g' : Fin 3 → G) : proposal y p Q g j = proposal y p Q g' j := by
  simp [proposal, hj]

/-- **The true proposal is the normalised word**: with the guesses `y⁰(Q k)`, the proposal is
`y⁰ = F_H(z⁰)`, `z⁰` the normalisation of `p` at `i`, when the constraints containing the
variable `W p i` are `p` and the `Q k`. -/
theorem proposal_true {p : Fin m} {i : Fin 3} (hp : Function.Injective (W p))
    {Q : Fin 3 → Fin m} (hinc : ∀ j k, W j k = W p i → j = p ∨ ∃ k', Q k' = j)
    (z : Fin n → G) :
    proposal (hostMap W z) p Q (fun k => hostMap W (normalise W z p i) (Q k)) =
      hostMap W (normalise W z p i) := by
  funext j
  unfold proposal
  split_ifs with h0 h1 h2 h3
  · rw [h0, hostMap_normalise_self hp]
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · refine (hostMap_normalise_of_ne (fun k hk => ?_) z).symm
    rcases hinc j k hk with h | ⟨k', hk'⟩
    · exact h0 h
    · fin_cases k'
      · exact h1 hk'.symm
      · exact h2 hk'.symm
      · exact h3 hk'.symm

/-- **The decider reads the normalised symbols**: given an exact decider `D` for `Im F_H`, the
normalisation `z⁰` of `p` at `i`, the three other constraints `Q k` containing `W p i`, and no
quasi-collision at `y⁰ = F_H(z⁰)` up to `3` outputs, the guesses `g ∈ G³` accepted by `D` on the
proposal word are exactly the normalised symbols `y⁰(Q k)`. -/
theorem decider_reading [DecidableEq G] {D : (Fin m → G) → Bool}
    (hD : ∀ y', D y' = true ↔ y' ∈ Set.range (hostMap W)) {p : Fin m} {i : Fin 3}
    (hp : Function.Injective (W p)) {Q : Fin 3 → Fin m} (hQ : Function.Injective Q)
    (hQp : ∀ k, Q k ≠ p) (hinc : ∀ j k, W j k = W p i → j = p ∨ ∃ k', Q k' = j)
    (z : Fin n → G) (hnear : NoQuasiCollision W (hostMap W (normalise W z p i)) 3) :
    {g : Fin 3 → G | D (proposal (hostMap W z) p Q g) = true} =
      {fun k => hostMap W (normalise W z p i) (Q k)} := by
  have htrue := proposal_true hp hinc z
  ext g
  rw [Set.mem_singleton_iff]
  constructor
  · intro hg
    obtain ⟨z', hz'⟩ := (hD _).1 hg
    have hsub : (univ.filter fun j => hostMap W z' j ≠ hostMap W (normalise W z p i) j) ⊆
        univ.image Q := by
      intro j hj
      rw [mem_filter] at hj
      rw [mem_image]
      by_contra hne
      apply hj.2
      rw [hz', ← htrue]
      exact proposal_of_ne (fun k h => hne ⟨k, mem_univ k, h.symm⟩) _ _
    have hcard := (card_le_card hsub).trans card_image_le
    rw [card_univ, Fintype.card_fin] at hcard
    have heq := hnear z' hcard
    funext k
    rw [← proposal_Q hQ hQp g k, ← hz', heq]
  · rintro rfl
    show D _ = true
    rw [htrue, hD]
    exact ⟨_, rfl⟩

/-- **The accepted word has the normalised witness as its only witness** when `F_H` is injective
at `z⁰`. -/
theorem decider_witness {p : Fin m} {i : Fin 3} (hp : Function.Injective (W p))
    {Q : Fin 3 → Fin m} (hinc : ∀ j k, W j k = W p i → j = p ∨ ∃ k', Q k' = j) (z : Fin n → G)
    (huniq : ∀ z', hostMap W z' = hostMap W (normalise W z p i) → z' = normalise W z p i)
    (z' : Fin n → G)
    (hz' : hostMap W z' = proposal (hostMap W z) p Q
      (fun k => hostMap W (normalise W z p i) (Q k))) :
    z' = normalise W z p i :=
  huniq z' (hz'.trans (proposal_true hp hinc z))

/-- There are `60³ = 216000` guesses at a site. -/
theorem card_guesses : Fintype.card (Fin 3 → A5) = 216000 := by
  rw [Fintype.card_fun, card_A5, Fintype.card_fin]
  norm_num

/-- **Conditional uniformity, as a count**: the witnesses `z` whose normalisation falls in a set
`Bad` number at most `|G| |Bad|`. Under the uniform witness, the normalised witness lies in
`Bad` with probability at most `|G|` times the probability of `Bad` (the note's `60 η₃`). -/
theorem card_normalise_mem_le [Fintype G] [DecidableEq G] (p : Fin m) (i : Fin 3)
    (Bad : Finset (Fin n → G)) :
    (univ.filter fun z => normalise W z p i ∈ Bad).card ≤ Bad.card * Fintype.card G := by
  let s : Finset (Fin n → G) := univ.filter fun z => normalise W z p i ∈ Bad
  let f : (Fin n → G) → (Fin n → G) × G := fun z => (normalise W z p i, z (W p i))
  have hmaps : Set.MapsTo f (s : Set (Fin n → G))
      ((Bad ×ˢ (univ : Finset G) : Finset ((Fin n → G) × G)) : Set ((Fin n → G) × G)) := by
    intro z hz
    rw [mem_coe, mem_filter] at hz
    rw [mem_coe, mem_product]
    exact ⟨hz.2, mem_univ _⟩
  have hinj : Set.InjOn f (s : Set (Fin n → G)) := by
    intro z₁ _ z₂ _ h
    simp only [f, Prod.mk.injEq] at h
    have e₁ : z₁ = Function.update (normalise W z₁ p i) (W p i) (z₁ (W p i)) := by
      rw [normalise, Function.update_idem, Function.update_eq_self]
    have e₂ : z₂ = Function.update (normalise W z₂ p i) (W p i) (z₂ (W p i)) := by
      rw [normalise, Function.update_idem, Function.update_eq_self]
    rw [e₁, e₂, h.1, h.2]
  have := card_le_card_of_injOn f hmaps hinj
  rwa [card_product, card_univ] at this

end Decider

end CrossNormal

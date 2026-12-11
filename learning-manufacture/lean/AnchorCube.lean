import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Anchor cube: hybrids, a giant component and edge isoperimetry in the seed cube

Formalises the combinatorial core of the anchor connectivity lemma. In the paper the seeds of a
letter `g` form a cube `C_g ≅ G^{n-1}` (the free coordinates are the variables other than one
vertex `c` of the erased line `j`, so `q = 60` and `N = n - 1`). A seed is good if the erased
letter has a unique completion and ambiguous otherwise, `β` is the ambiguous fraction, and two
good seeds are adjacent if they differ in one free coordinate. The lemma: if the graph of good
seeds is not connected, some good seed has ambiguous neighbours in at least `log_q (1 / (N β))`
directions. Its proof has three steps (hybrids, a giant component, edge isoperimetry in
`K_q^N`), all combinatorial once the cube and the set of ambiguous seeds are given. Here they
are formalised abstractly, with no host map: the set of ambiguous seeds is an arbitrary finset.

Setting. `α` is a finite alphabet with decidable equality and `q = |α| ≥ 2` (`[Nontrivial α]`
where needed); the cube is `Fin N → α`. `Bad` is a finset of seeds (the ambiguous ones), `Badᶜ`
is the set of good seeds and `β = |Bad| / q^N`. `goodGraph Bad` is the simple graph on the cube
with `x ~ y` iff `x, y ∉ Bad`, `x ≠ y` and `x`, `y` agree off one coordinate. Bad seeds are
isolated, so the components through good seeds are those of the graph induced on `Badᶜ`;
`comp Bad x` is the component of `x`, as a finset. For a finset `S` of seeds, `line S x i` is
the set of letters `a` with `update x i a ∈ S`, and `edgeBoundary S` is the number of triples
`(x, i, a)` with `x ∈ S` and `update x i a ∉ S`, the cube edges leaving `S` (`a = x i` never
counts). `hybrid k x y` is `y` on the coordinates `i < k` and `x` on the others: the `N + 1`
hybrids `k = 0, …, N` run from `x` to `y`. `ambDirs Bad x` is the set of directions `i` such
that `update x i a ∈ Bad` for some `a`; for a good `x`, the directions in which `x` has an
ambiguous neighbour. `subcube J c` is the set of seeds equal to `c` on `J`.

Main results
1. Subadditivity, in counting form. `sum_mul_card_le`, **`sum_log_card_le`** : if
   `x ↦ (f x, g x)` is injective on `P` and `r(x)`, `c(x)` count the points of `P` with the same
   `f`, resp. the same `g`, then `∑_{x ∈ P} (log r(x) + log c(x)) ≤ |P| log |P|`. This is
   `H(f) + H(g) ≥ H(f, g)` for the uniform law on `P`, proved through `log t ≤ t - 1`.
2. Han's inequality. **`han`** : `∑_{x ∈ S} ∑_i log |line S x i| ≤ |S| log |S|`, by induction on
   `N`, slicing the first coordinate (`slice`, `sum_eq_sum_slice`, `card_slice`,
   `card_line_zero`, `line_cons_succ`); each step is item 1 for the pairs (first letter, rest).
3. Edge isoperimetry in `K_q^N`, sharp. `sub_one_mul_log_le` : `(k - 1) log q ≤ (q - 1) log k`
   on `[1, q]` (concavity of `log`); **`isoperimetry`** : for nonempty `S`,
   `(q - 1) |S| log_q (q^N / |S|) ≤ edgeBoundary S`. Sharpness: `mem_subcube`, `card_subcube`,
   `edgeBoundary_subcube`, **`isoperimetry_subcube`** : every subcube attains equality.
4. The good graph. `reachable_update`, `not_mem_of_reachable`, `mem_comp`,
   `comp_eq_of_reachable`, `comp_subset_compl`; `sum_card_comp_eq` :
   `∑_{x good} |comp x| = ∑_C |C|²`, the sum over the components `C` of the good graph.
5. Hybrids. `hybrid_zero`, `hybrid_last`, `hybrid_succ` (consecutive hybrids differ in at most
   one coordinate), `hybrid_hybrid` (`(x, y) ↦ (h_k(x, y), h_k(y, x))` is an involution);
   `card_hybrid_mem` : each hybrid map `(x, y) ↦ h_k(x, y)` is `q^N`-to-one onto the cube, so
   exactly `|Bad| q^N` pairs have their `k`-th hybrid in `Bad`; `card_badPairs_le` : at most
   `(N + 1) |Bad| q^N` pairs have some hybrid in `Bad`; `reachable_of_hybrids` : if no hybrid
   of `(x, y)` is bad, `x` and `y` lie in one component; **`hybrid_bound`**,
   `hybrid_bound_sq` : `q^{2N} ≤ ∑_C |C|² + (N + 1) |Bad| q^N`, i.e.
   `∑_C μ(C)² ≥ 1 - (N + 1) β`.
6. Giant component. `exists_giant_of_sum_sq` (abstract form) : masses `c_i ≥ 0` of total at
   most `Q > 0` with `∑ c_i² ≥ (1 - ε) Q²`, `ε < 1`, have some `c_j ≥ (1 - ε) Q`, and the others
   sum to at most `ε Q`. **`exists_giant`** (in the cube, exact constants) : if some seed is
   good, some good `x₀` has `|comp x₀| ≥ q^N - (N + 1) |Bad|`, and at most `N |Bad|` good seeds
   lie outside its component (density at most `N β`).
7. Anchor lemma. `update_mem_of_not_mem_comp` : every cube edge leaving a component ends in
   `Bad`; `edgeBoundary_comp_le` : the boundary of a component is therefore at most `q - 1` per
   ambiguous direction of each of its seeds; `exists_ambDirs_of_comp` : a component of at most
   `M` seeds contains a seed with at least `log_q (q^N / M)` ambiguous directions;
   **`anchor`** : if two good seeds are not joined by a path of good seeds, some good seed lies
   in a component of at most `N |Bad|` seeds and has at least
   `log_q (q^N / (N |Bad|)) = log_q (1 / (N β))` ambiguous directions.
8. Contrapositive. **`reachable_of_ambDirs_le`** : if every good seed has at most `D` ambiguous
   directions and `D < log_q (q^N / (N |Bad|))`, any two good seeds are joined by a path of good
   seeds; `div_eq_one_div_beta`, `reachable_of_ambDirs_le_beta` : the same with the threshold
   written `log_q (1 / (N β))`.

Comparison with the paper
- Hybrids. The paper writes `∑_C μ(C)² = Pr[x, x' good and joined] ≥ 1 - nβ` with `n = N + 1`
  hybrids, each uniform. Uniformity is the count `card_hybrid_mem`, proved with the involution
  that swaps the coordinates below `k`, and the bound is stated as a count of pairs.
- Giant component. The paper bounds the other components by
  `((n - 2) β + β²) / (1 - β) ≤ (n - 1) β` when `nβ ≤ 1`. Here `∑_C |C|² ≤ |C_max| q^N` and
  `|Badᶜ| = q^N - |Bad|` give at most `N |Bad|` seeds, i.e. `(n - 1) β`, with no condition on
  `nβ`.
- Isoperimetry. The paper's proof (`X` uniform on `S`, Han's inequality
  `∑_i H(X_i | X_{-i}) ≤ H(X) = log |S|`, `H(X_i | X_{-i}) = E log |fibre_i|`, and
  `k - 1 ≤ (q - 1) log_q k` on `[1, q]`) is followed with entropies replaced by counts: `han` is
  Han's inequality multiplied by `|S|`, proved from subadditivity alone. The constant `q - 1` is
  sharp (`isoperimetry_subcube`). The boundary form `|∂S| ≥ (q - 1) |S| log_q (q^N / |S|)` is
  the paper's `2 e(S) ≤ (q - 1) |S| log_q |S|`, since every seed has `N (q - 1)` neighbours.
- Anchor. The threshold is `log_q (1 / (N β))`, the repaired `log₆₀ (1 / ((n - 1) β_g))`. No
  hypothesis `Nβ < 1` is needed: when `Nβ ≥ 1` the bound is at most `0`. The anchor lies in a
  component other than the giant one, and `exists_ambDirs_of_comp` gives the bound
  `log_q (q^N / |C|)` in every component `C`.
- The host enters only through `Bad`. The directions `a`, `b` of the erased line, which also
  move `z_c` in the paper, are ordinary coordinates of the cube here.
- Relation to `RepairBound.lean` (not imported). Under `StarBound G W K`, `card_directions_le`
  bounds by `(|G| - 1) K` the variables `i` such that, for a seed `x` whose visible outputs have
  the single completion `F_H(x)_j`, some `update x i a` has visible outputs with another
  completion. Changing a free coordinate `i ∉ {a, b}` of `C_g` changes the single variable `i`,
  so a good seed has at most `(|G| - 1) K + 2` ambiguous directions, and
  `reachable_of_ambDirs_le` with `D = (|G| - 1) K + 2` gives connectivity once
  `(|G| - 1) K + 2 < log_q (1 / (N β))`. This translation stays on paper.

Not formalised
- Everything specific to the host: the parametrisation of `C_g` by `G^{V ∖ {c}}`, the bound
  `β_g ≤ 60 δ_H(j)` and the exponential bound on `δ_H(j)`, the wiring count (factors `59` and
  `9`), the bridging lemma, the separated-replica lemma, and the consequence for predictors that
  are exact on one anchor per letter.
- The quantitative version without connectivity (at least
  `(q - 1) q^N (e log_q (1/e) - N β)` flip edges for an error mass `e`), the language of
  probability (densities appear as counts), and the extremal sets of the edge-isoperimetric
  problem for sizes that are not powers of `q` (initial segments of the lexicographic order).

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only. The
only hypotheses are a finite alphabet with `q ≥ 2` letters; the set `Bad` is arbitrary.
-/

namespace AnchorCube

open Finset

/-! ## Part A. Subadditivity of entropy, in counting form -/

section Subadd

variable {γ A B : Type*} [DecidableEq A] [DecidableEq B]

/-- The counting core of subadditivity: if `x ↦ (f x, g x)` is injective on `P`, then
`∑_{x ∈ P} r(x) c(x) ≤ |P|²`, with `r(x)` the number of points of `P` with the same `f` and
`c(x)` the number with the same `g`. -/
theorem sum_mul_card_le (P : Finset γ) (f : γ → A) (g : γ → B)
    (hinj : ∀ x ∈ P, ∀ y ∈ P, f x = f y → g x = g y → x = y) :
    ∑ x ∈ P, #(P.filter (f · = f x)) * #(P.filter (g · = g x)) ≤ #P * #P := by
  have h1 : ∀ x, #(P.filter (f · = f x)) * #(P.filter (g · = g x)) =
      ∑ y ∈ P, ∑ z ∈ P, if f y = f x ∧ g z = g x then 1 else 0 := by
    intro x
    rw [card_filter, card_filter, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases hy : f y = f x <;> by_cases hz : g z = g x <;> simp [hy, hz]
  rw [sum_congr rfl fun x _ => h1 x, sum_comm]
  calc ∑ y ∈ P, ∑ x ∈ P, ∑ z ∈ P, (if f y = f x ∧ g z = g x then 1 else 0)
      = ∑ y ∈ P, ∑ z ∈ P, ∑ x ∈ P, (if f y = f x ∧ g z = g x then 1 else 0) :=
        sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _y ∈ P, ∑ _z ∈ P, 1 := by
        refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
        rw [← card_filter, card_le_one]
        intro a ha b hb
        simp only [mem_filter] at ha hb
        exact hinj a ha.1 b hb.1 (ha.2.1.symm.trans hb.2.1) (ha.2.2.symm.trans hb.2.2)
    _ = #P * #P := by simp

/-- Subadditivity of entropy for the uniform law on `P`, in counting form: if
`x ↦ (f x, g x)` is injective on `P`, then `∑_{x ∈ P} (log r(x) + log c(x)) ≤ |P| log |P|`. -/
theorem sum_log_card_le (P : Finset γ) (f : γ → A) (g : γ → B)
    (hinj : ∀ x ∈ P, ∀ y ∈ P, f x = f y → g x = g y → x = y) :
    ∑ x ∈ P, (Real.log #(P.filter (f · = f x)) + Real.log #(P.filter (g · = g x)))
      ≤ #P * Real.log #P := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  have hs : (0 : ℝ) < #P := by exact_mod_cast hP.card_pos
  have key : ∀ x ∈ P, Real.log #(P.filter (f · = f x)) + Real.log #(P.filter (g · = g x))
      ≤ Real.log #P +
        ((#(P.filter (f · = f x)) * #(P.filter (g · = g x)) : ℕ) : ℝ) / #P - 1 := by
    intro x hx
    have hr0 : 0 < #(P.filter (f · = f x)) := card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
    have hc0 : 0 < #(P.filter (g · = g x)) := card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
    have hr : (0 : ℝ) < #(P.filter (f · = f x)) := by exact_mod_cast hr0
    have hc : (0 : ℝ) < #(P.filter (g · = g x)) := by exact_mod_cast hc0
    have h := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos hr hc) hs)
    rw [Real.log_div (mul_pos hr hc).ne' hs.ne', Real.log_mul hr.ne' hc.ne'] at h
    push_cast
    linarith
  have hsum := sum_mul_card_le P f g hinj
  have hsum' : (∑ x ∈ P, ((#(P.filter (f · = f x)) * #(P.filter (g · = g x)) : ℕ) : ℝ))
      ≤ #P * #P := by exact_mod_cast hsum
  calc ∑ x ∈ P, (Real.log #(P.filter (f · = f x)) + Real.log #(P.filter (g · = g x)))
      ≤ ∑ x ∈ P, (Real.log #P +
          ((#(P.filter (f · = f x)) * #(P.filter (g · = g x)) : ℕ) : ℝ) / #P - 1) :=
        sum_le_sum key
    _ = #P * Real.log #P +
          (∑ x ∈ P, ((#(P.filter (f · = f x)) * #(P.filter (g · = g x)) : ℕ) : ℝ)) / #P
          - #P := by
        rw [sum_sub_distrib, sum_add_distrib, ← sum_div]
        simp
    _ ≤ #P * Real.log #P + (#P * #P : ℝ) / #P - #P := by gcongr
    _ = #P * Real.log #P := by field_simp; ring

end Subadd

/-! ## Part B. Lines, slices and Han's inequality in the cube -/

section Cube

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The line of `S` through `x` in direction `i`: the letters `a` with `update x i a ∈ S`. -/
def line {N : ℕ} (S : Finset (Fin N → α)) (x : Fin N → α) (i : Fin N) : Finset α :=
  univ.filter fun a => Function.update x i a ∈ S

/-- A point of `S` lies on each of its lines, at its own letter. -/
theorem self_mem_line {N : ℕ} {S : Finset (Fin N → α)} {x : Fin N → α} (hx : x ∈ S)
    (i : Fin N) : x i ∈ line S x i := by
  simp [line, hx]

/-- The slice of `S` at first letter `a`, as a set of the cube of dimension `N`. -/
def slice {N : ℕ} (S : Finset (Fin (N + 1) → α)) (a : α) : Finset (Fin N → α) :=
  univ.filter fun y => (Fin.cons a y : Fin (N + 1) → α) ∈ S

/-- A sum over `S` is the sum, over the first letter, of the sums over the slices. -/
theorem sum_eq_sum_slice {N : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Finset (Fin (N + 1) → α)) (G : (Fin (N + 1) → α) → M) :
    ∑ x ∈ S, G x = ∑ a, ∑ y ∈ slice S a, G (Fin.cons a y) := by
  have h1 : ∑ x ∈ S, G x = ∑ x, if x ∈ S then G x else 0 := by
    rw [sum_ite_mem, univ_inter]
  have h2 : (∑ p : α × (Fin N → α),
      if (Fin.cons p.1 p.2 : Fin (N + 1) → α) ∈ S then G (Fin.cons p.1 p.2) else 0)
      = ∑ x, if x ∈ S then G x else 0 :=
    Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun _ => rfl
  rw [h1, ← h2, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [slice, sum_filter]

/-- The slice at `a` has as many points as the points of `S` with first letter `a`. -/
theorem card_slice {N : ℕ} (S : Finset (Fin (N + 1) → α)) (a : α) :
    #(slice S a) = #(S.filter fun z => z 0 = a) := by
  refine card_nbij' (fun y => Fin.cons a y) Fin.tail ?_ ?_ ?_ ?_
  · intro y hy
    simp only [slice, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
    simp [hy]
  · intro z hz
    simp only [coe_filter, Set.mem_ofPred_eq] at hz
    simp only [slice, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← hz.2, Fin.cons_self_tail]
    exact hz.1
  · intro y _
    simp
  · intro z hz
    simp only [coe_filter, Set.mem_ofPred_eq] at hz
    simp only
    rw [← hz.2, Fin.cons_self_tail]

omit [Fintype α] [DecidableEq α] in
/-- A seed that agrees with `x` off the first coordinate is `update x 0` of its first letter. -/
theorem update_zero_eq {N : ℕ} (x z : Fin (N + 1) → α) (h : Fin.tail z = Fin.tail x) :
    Function.update x 0 (z 0) = z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    exact (congrFun h j).symm

/-- The line through `x` in the first direction is in bijection with the points of `S` that
agree with `x` off the first coordinate. -/
theorem card_line_zero {N : ℕ} (S : Finset (Fin (N + 1) → α)) (x : Fin (N + 1) → α) :
    #(line S x 0) = #(S.filter fun z => Fin.tail z = Fin.tail x) := by
  refine card_nbij' (fun b => Function.update x 0 b) (fun z => z 0) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [line, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨hb, Fin.tail_update_zero x b⟩
  · intro z hz
    simp only [coe_filter, Set.mem_ofPred_eq] at hz
    simp only [line, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [update_zero_eq x z hz.2]
    exact hz.1
  · intro b _
    simp
  · intro z hz
    simp only [coe_filter, Set.mem_ofPred_eq] at hz
    exact update_zero_eq x z hz.2

/-- The line through `cons a y` in direction `i.succ` is the line of the slice through `y` in
direction `i`. -/
theorem line_cons_succ {N : ℕ} (S : Finset (Fin (N + 1) → α)) (a : α) (y : Fin N → α)
    (i : Fin N) : line S (Fin.cons a y) i.succ = line (slice S a) y i := by
  ext b
  simp [line, slice, ← Fin.cons_update]

/-- **Han's inequality** for the uniform law on `S`, in counting form:
`∑_{x ∈ S} ∑_i log |line_i(x)| ≤ |S| log |S|`. With `X` uniform on `S`, the left side is
`|S| ∑_i H(X_i | X_{-i})` and the right side is `|S| H(X)`. -/
theorem han {N : ℕ} (S : Finset (Fin N → α)) :
    ∑ x ∈ S, ∑ i, Real.log #(line S x i) ≤ #S * Real.log #S := by
  induction N with
  | zero =>
    simp only [univ_eq_empty, sum_empty, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  | succ N ih =>
    have hinj : ∀ x ∈ S, ∀ y ∈ S, (fun z : Fin (N + 1) → α => z 0) x = (fun z => z 0) y →
        Fin.tail x = Fin.tail y → x = y := by
      intro x _ y _ h0 ht
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y]
      simp only at h0
      rw [h0, ht]
    have hsub := sum_log_card_le S (fun z : Fin (N + 1) → α => z 0) Fin.tail hinj
    have hrows : ∑ x ∈ S, Real.log #(S.filter fun z => z 0 = x 0)
        = ∑ a, (#(slice S a) : ℝ) * Real.log #(slice S a) := by
      rw [sum_eq_sum_slice S (fun x => Real.log #(S.filter fun z => z 0 = x 0))]
      refine sum_congr rfl fun a _ => ?_
      simp only [Fin.cons_zero, sum_const, nsmul_eq_mul, card_slice]
    have hcols : ∀ x ∈ S, Real.log #(line S x 0)
        = Real.log #(S.filter fun z => Fin.tail z = Fin.tail x) := by
      intro x _
      rw [card_line_zero]
    have hrest : ∑ x ∈ S, ∑ i : Fin N, Real.log #(line S x i.succ)
        ≤ ∑ a, (#(slice S a) : ℝ) * Real.log #(slice S a) := by
      rw [sum_eq_sum_slice S (fun x => ∑ i : Fin N, Real.log #(line S x i.succ))]
      refine sum_le_sum fun a _ => ?_
      simp only [line_cons_succ]
      exact ih (slice S a)
    calc ∑ x ∈ S, ∑ i, Real.log #(line S x i)
        = ∑ x ∈ S, Real.log #(line S x 0)
            + ∑ x ∈ S, ∑ i : Fin N, Real.log #(line S x i.succ) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun x _ => Fin.sum_univ_succ _
      _ ≤ ∑ x ∈ S, Real.log #(S.filter fun z => Fin.tail z = Fin.tail x)
          + ∑ x ∈ S, Real.log #(S.filter fun z => z 0 = x 0) := by
          rw [sum_congr rfl hcols, hrows]
          exact add_le_add le_rfl hrest
      _ ≤ #S * Real.log #S := by
          rw [add_comm, ← sum_add_distrib]
          exact hsub

end Cube

/-! ## Part C. Edge isoperimetry in the Hamming graph -/

/-- Concavity of `log` on `[1, q]`: `(k - 1) log q ≤ (q - 1) log k` for `1 ≤ k ≤ q`, that is
`k - 1 ≤ (q - 1) log_q k`, with equality at `k = 1` and `k = q`. -/
theorem sub_one_mul_log_le {k q : ℝ} (hk : 1 ≤ k) (hkq : k ≤ q) :
    (k - 1) * Real.log q ≤ (q - 1) * Real.log k := by
  rcases eq_or_lt_of_le (hk.trans hkq) with hq | hq
  · have hk1 : k = 1 := le_antisymm (hq ▸ hkq) hk
    simp [← hq, hk1]
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have ha : 0 ≤ (q - k) / (q - 1) := div_nonneg (sub_nonneg.2 hkq) hq1.le
  have hb : 0 ≤ (k - 1) / (q - 1) := div_nonneg (sub_nonneg.2 hk) hq1.le
  have hab : (q - k) / (q - 1) + (k - 1) / (q - 1) = 1 := by
    field_simp
    ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (x := 1) (y := q)
    (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (one_pos.trans hq)) ha hb hab
  have hcomb : ((q - k) / (q - 1)) • (1 : ℝ) + ((k - 1) / (q - 1)) • q = k := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hcomb, Real.log_one, smul_zero, zero_add, smul_eq_mul] at h
  have h2 := mul_le_mul_of_nonneg_left h hq1.le
  rw [← mul_assoc, mul_div_cancel₀ _ hq1.ne'] at h2
  linarith

section Iso

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The edge boundary of `S` in the Hamming graph on `α^N`: the number of triples `(x, i, a)`
with `x ∈ S` and `update x i a ∉ S`. The letter `a = x i` never counts, since
`update x i (x i) = x ∈ S`, so these are the cube edges from `S` to its complement. -/
def edgeBoundary {N : ℕ} (S : Finset (Fin N → α)) : ℕ :=
  ∑ x ∈ S, ∑ i, #(univ.filter fun a => Function.update x i a ∉ S)

/-- In each direction, the `q` letters split into the line of `S` and the exits from `S`. -/
theorem card_out_add_card_line {N : ℕ} (S : Finset (Fin N → α)) (x : Fin N → α) (i : Fin N) :
    #(univ.filter fun a => Function.update x i a ∉ S) + #(line S x i) = Fintype.card α := by
  rw [add_comm, line, card_filter_add_card_filter_not, card_univ]

/-- A line has at most `q` points. -/
theorem card_line_le {N : ℕ} (S : Finset (Fin N → α)) (x : Fin N → α) (i : Fin N) :
    #(line S x i) ≤ Fintype.card α :=
  card_le_univ _

/-- **Edge isoperimetry in `K_q^N`** (sharp constant): for nonempty `S ⊆ α^N` with
`|α| = q ≥ 2`, `(q - 1) |S| log_q (q^N / |S|) ≤ |∂S|`. Equivalently, the edges inside `S`
number at most `(q - 1) |S| log_q |S| / 2`. Subcubes attain equality. -/
theorem isoperimetry [Nontrivial α] {N : ℕ} {S : Finset (Fin N → α)} (hS : S.Nonempty) :
    ((Fintype.card α : ℝ) - 1) * #S * Real.logb (Fintype.card α) ((Fintype.card α : ℝ) ^ N / #S)
      ≤ edgeBoundary S := by
  set q : ℝ := (Fintype.card α : ℝ) with hqdef
  have hq : 1 < q := by rw [hqdef]; exact_mod_cast Fintype.one_lt_card (α := α)
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hs : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  -- the boundary in terms of the lines
  have hbd : (edgeBoundary S : ℝ) = ∑ x ∈ S, ∑ i : Fin N, (q - #(line S x i)) := by
    rw [edgeBoundary]
    push_cast
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    have := card_out_add_card_line S x i
    rw [hqdef]
    rw [← this]
    push_cast
    ring
  set T : ℝ := ∑ x ∈ S, ∑ i : Fin N, ((#(line S x i) : ℝ) - 1) with hT
  have hbd' : (edgeBoundary S : ℝ) = #S * N * (q - 1) - T := by
    rw [hbd, hT]
    have hin : ∀ x ∈ S, ∑ i : Fin N, (q - #(line S x i))
        = N * (q - 1) - ∑ i : Fin N, ((#(line S x i) : ℝ) - 1) := by
      intro x _
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [sum_congr rfl hin, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  -- Han and concavity bound the inner edges
  have hTle : T * Real.log q ≤ (q - 1) * (#S * Real.log #S) := by
    rw [hT, sum_mul]
    calc ∑ x ∈ S, (∑ i : Fin N, ((#(line S x i) : ℝ) - 1)) * Real.log q
        ≤ ∑ x ∈ S, (q - 1) * ∑ i : Fin N, Real.log #(line S x i) := by
          refine sum_le_sum fun x hx => ?_
          rw [sum_mul, mul_sum]
          refine sum_le_sum fun i _ => ?_
          have h1 : (1 : ℝ) ≤ #(line S x i) := by
            exact_mod_cast card_pos.2 ⟨x i, self_mem_line hx i⟩
          have h2 : (#(line S x i) : ℝ) ≤ q := by
            rw [hqdef]; exact_mod_cast card_line_le S x i
          exact sub_one_mul_log_le h1 h2
      _ = (q - 1) * ∑ x ∈ S, ∑ i : Fin N, Real.log #(line S x i) := by rw [mul_sum]
      _ ≤ (q - 1) * (#S * Real.log #S) :=
          mul_le_mul_of_nonneg_left (han S) (by linarith)
  have hlogb : Real.logb q (q ^ N / #S) = N - Real.log #S / Real.log q := by
    rw [Real.logb, Real.log_div (pow_pos (by linarith) N).ne' hs.ne', Real.log_pow,
      sub_div, mul_div_cancel_right₀ _ hlogq.ne']
  rw [hlogb, hbd']
  have hT' : T ≤ (q - 1) * (#S * Real.log #S) / Real.log q := by
    rw [le_div_iff₀ hlogq]; exact hTle
  calc (q - 1) * #S * (N - Real.log #S / Real.log q)
      = #S * N * (q - 1) - (q - 1) * (#S * Real.log #S) / Real.log q := by ring
    _ ≤ #S * N * (q - 1) - T := by linarith

/-! ### Sharpness: subcubes attain equality -/

/-- The subcube of the seeds that agree with `c` on the coordinates of `J`. -/
def subcube {N : ℕ} (J : Finset (Fin N)) (c : Fin N → α) : Finset (Fin N → α) :=
  Fintype.piFinset fun i => if i ∈ J then {c i} else univ

omit [DecidableEq α] in
/-- Membership in a subcube. -/
theorem mem_subcube {N : ℕ} {J : Finset (Fin N)} {c x : Fin N → α} :
    x ∈ subcube J c ↔ ∀ i ∈ J, x i = c i := by
  rw [subcube, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ J <;> simp [hi]

omit [DecidableEq α] in
/-- A subcube with `|J|` pinned coordinates has `q^(N - |J|)` seeds. -/
theorem card_subcube {N : ℕ} (J : Finset (Fin N)) (c : Fin N → α) :
    #(subcube J c) = Fintype.card α ^ (N - #J) := by
  rw [subcube, Fintype.card_piFinset]
  have h : ∀ i, #(if i ∈ J then ({c i} : Finset α) else univ)
      = if i ∈ J then 1 else Fintype.card α := by
    intro i
    by_cases hi : i ∈ J <;> simp [hi]
  simp only [h, prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ J),
    card_univ, Fintype.card_fin]

/-- The edge boundary of a subcube with `|J|` pinned coordinates is `(q - 1) |J| |S|`. -/
theorem edgeBoundary_subcube {N : ℕ} (J : Finset (Fin N)) (c : Fin N → α) :
    edgeBoundary (subcube J c) = #(subcube J c) * (#J * (Fintype.card α - 1)) := by
  rw [edgeBoundary, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_subcube.1 hx
  have hline : ∀ i, #(univ.filter fun a => Function.update x i a ∉ subcube J c)
      = if i ∈ J then Fintype.card α - 1 else 0 := by
    intro i
    have hiff : ∀ a, Function.update x i a ∈ subcube J c ↔ (i ∈ J → a = c i) := by
      intro a
      rw [mem_subcube]
      constructor
      · intro h hi
        simpa using h i hi
      · intro h j hj
        by_cases hji : j = i
        · subst hji
          simpa using h hj
        · rw [Function.update_of_ne hji]
          exact hx' j hj
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi]
      have : (univ.filter fun a => Function.update x i a ∉ subcube J c)
          = univ.filter fun a => a ≠ c i := by
        ext a
        simp [hiff, hi]
      rw [this, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
    · rw [ite_eq_right hi]
      refine card_eq_zero.2 (eq_empty_of_forall_notMem fun a ha => ?_)
      exact (mem_filter.1 ha).2 ((hiff a).2 fun h => absurd h hi)
  rw [sum_congr rfl fun i _ => hline i, sum_ite, sum_const_zero, add_zero, sum_const,
    smul_eq_mul, filter_mem_eq_inter, univ_inter]

/-- **Sharpness** of `isoperimetry`: every subcube attains equality. -/
theorem isoperimetry_subcube [Nontrivial α] {N : ℕ} (J : Finset (Fin N)) (c : Fin N → α) :
    ((Fintype.card α : ℝ) - 1) * #(subcube J c)
        * Real.logb (Fintype.card α) ((Fintype.card α : ℝ) ^ N / #(subcube J c))
      = edgeBoundary (subcube J c) := by
  have hq : (1 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.one_lt_card (α := α)
  have hJ : #J ≤ N := (card_le_univ J).trans_eq (Fintype.card_fin N)
  have hpow : (Fintype.card α : ℝ) ^ N / #(subcube J c) = (Fintype.card α : ℝ) ^ #J := by
    rw [card_subcube, Nat.cast_pow]
    rw [div_eq_iff (pow_ne_zero _ (by linarith)), ← pow_add, Nat.add_sub_cancel' hJ]
  rw [hpow, Real.logb_pow, Real.logb_self_eq_one hq, edgeBoundary_subcube]
  push_cast [Nat.cast_sub (Fintype.card_pos (α := α))]
  ring

end Iso

/-! ## Part D. The graph of good seeds and its components -/

section Graph

variable {α : Type*} {N : ℕ}

/-- The graph of good seeds on the cube `α^N`: `x ~ y` iff `x` and `y` are both outside `Bad`,
distinct, and equal off one coordinate. Bad seeds are isolated vertices, so the components
that meet `Badᶜ` are those of the graph induced on the good seeds. -/
def goodGraph (Bad : Finset (Fin N → α)) : SimpleGraph (Fin N → α) where
  Adj x y := x ∉ Bad ∧ y ∉ Bad ∧ x ≠ y ∧ ∃ i, ∀ j, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨hx, hy, hne, i, hi⟩ => ⟨hy, hx, hne.symm, i, fun j hj => (hi j hj).symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

variable {Bad : Finset (Fin N → α)}

/-- Changing one coordinate of a good seed into a good seed stays in its component. -/
theorem reachable_update {x : Fin N → α} {i : Fin N} {a : α} (hx : x ∉ Bad)
    (hy : Function.update x i a ∉ Bad) : (goodGraph Bad).Reachable x (Function.update x i a) := by
  by_cases h : Function.update x i a = x
  · rw [h]
  · exact SimpleGraph.Adj.reachable
      ⟨hx, hy, Ne.symm h, i, fun j hj => (Function.update_of_ne hj a x).symm⟩

/-- A seed reachable from a good seed is good. -/
theorem not_mem_of_reachable {x y : Fin N → α} (h : (goodGraph Bad).Reachable x y)
    (hx : x ∉ Bad) : y ∉ Bad := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih hadj.2.1

variable [Fintype α]

open Classical in
/-- The component of `x` in the good graph, as a finset. -/
noncomputable def comp (Bad : Finset (Fin N → α)) (x : Fin N → α) : Finset (Fin N → α) :=
  univ.filter fun y => (goodGraph Bad).Reachable x y

/-- Membership in a component is reachability. -/
@[simp] theorem mem_comp {x y : Fin N → α} : y ∈ comp Bad x ↔ (goodGraph Bad).Reachable x y := by
  simp [comp]

/-- Every seed lies in its own component. -/
theorem self_mem_comp (x : Fin N → α) : x ∈ comp Bad x :=
  mem_comp.2 (SimpleGraph.Reachable.refl x)

/-- Seeds joined by a path have the same component. -/
theorem comp_eq_of_reachable {x y : Fin N → α} (h : (goodGraph Bad).Reachable x y) :
    comp Bad x = comp Bad y := by
  ext z
  simp only [mem_comp]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

variable [DecidableEq α]

/-- The component of a good seed consists of good seeds. -/
theorem comp_subset_compl {x : Fin N → α} (hx : x ∉ Bad) : comp Bad x ⊆ Badᶜ :=
  fun _ hy => mem_compl.2 (not_mem_of_reachable (mem_comp.1 hy) hx)

/-- `∑_{x good} |comp x| = ∑_C |C|²`, the sum over the components `C` of the good graph. -/
theorem sum_card_comp_eq :
    ∑ x ∈ Badᶜ, #(comp Bad x) = ∑ C ∈ (Badᶜ).image (comp Bad), #C ^ 2 := by
  rw [sum_comp (fun C => #C) (comp Bad)]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hC
  have : (Badᶜ).filter (fun x => comp Bad x = comp Bad x₀) = comp Bad x₀ := by
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨_, hz⟩
      rw [← hz]
      exact self_mem_comp z
    · intro hz
      exact ⟨comp_subset_compl (mem_compl.1 hx₀) hz, (comp_eq_of_reachable (mem_comp.1 hz)).symm⟩
  rw [this, smul_eq_mul, sq]

end Graph

/-! ## Part E. Hybrids -/

section Hybrid

variable {α : Type*} {N : ℕ}

/-- The `k`-th hybrid of `x` and `y`: `y` on the coordinates `i < k`, `x` on the others. The
hybrids `k = 0, …, N` run from `x` to `y`, one coordinate at a time. -/
def hybrid (k : ℕ) (x y : Fin N → α) : Fin N → α :=
  fun i => if (i : ℕ) < k then y i else x i

/-- The hybrid `h_0(x, y)` is `x`. -/
@[simp] theorem hybrid_zero (x y : Fin N → α) : hybrid 0 x y = x := by
  funext i
  simp [hybrid]

/-- The hybrid `h_N(x, y)` is `y`. -/
@[simp] theorem hybrid_last (x y : Fin N → α) : hybrid N x y = y := by
  funext i
  simp [hybrid, i.isLt]

/-- Consecutive hybrids differ in coordinate `k` at most. -/
theorem hybrid_succ {k : ℕ} (hk : k < N) (x y : Fin N → α) :
    hybrid (k + 1) x y = Function.update (hybrid k x y) ⟨k, hk⟩ (y ⟨k, hk⟩) := by
  funext i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi
    simp [hybrid]
  · rw [Function.update_of_ne hi]
    have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    simp only [hybrid]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Swapping the coordinates below `k` is an involution of the pairs of seeds. -/
theorem hybrid_hybrid (k : ℕ) (x y : Fin N → α) :
    hybrid k (hybrid k x y) (hybrid k y x) = x := by
  funext i
  simp only [hybrid]
  split_ifs <;> rfl

/-- The second half of the involution in `hybrid_hybrid`. -/
theorem hybrid_hybrid' (k : ℕ) (x y : Fin N → α) :
    hybrid k (hybrid k y x) (hybrid k x y) = y :=
  hybrid_hybrid k y x

variable [Fintype α] [DecidableEq α]

/-- Each hybrid map `(x, y) ↦ h_k(x, y)` is `q^N`-to-one onto the cube: the pairs whose `k`-th
hybrid lies in `Bad` number `|Bad| q^N`. -/
theorem card_hybrid_mem (Bad : Finset (Fin N → α)) (k : ℕ) :
    #(univ.filter fun p : (Fin N → α) × (Fin N → α) => hybrid k p.1 p.2 ∈ Bad)
      = #Bad * Fintype.card α ^ N := by
  have h : #(univ.filter fun p : (Fin N → α) × (Fin N → α) => hybrid k p.1 p.2 ∈ Bad)
      = #(Bad ×ˢ (univ : Finset (Fin N → α))) := by
    refine card_nbij' (fun p => (hybrid k p.1 p.2, hybrid k p.2 p.1))
      (fun p => (hybrid k p.1 p.2, hybrid k p.2 p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      simp [hp]
    · intro p hp
      simp only [coe_product, coe_univ, Set.mem_prod, mem_coe, Set.mem_univ, and_true] at hp
      simp [hybrid_hybrid, hp]
    · intro p _
      simp [hybrid_hybrid]
    · intro p _
      simp [hybrid_hybrid]
  rw [h, card_product, card_univ, Fintype.card_fun, Fintype.card_fin]

/-- **Hybrid count.** The pairs `(x, y)` with some hybrid `h_k(x, y)`, `k ≤ N`, in `Bad`
number at most `(N + 1) |Bad| q^N`. -/
theorem card_badPairs_le (Bad : Finset (Fin N → α)) :
    #(univ.filter fun p : (Fin N → α) × (Fin N → α) =>
        ∃ k : Fin (N + 1), hybrid k p.1 p.2 ∈ Bad)
      ≤ (N + 1) * #Bad * Fintype.card α ^ N := by
  have hsub : (univ.filter fun p : (Fin N → α) × (Fin N → α) =>
        ∃ k : Fin (N + 1), hybrid k p.1 p.2 ∈ Bad)
      ⊆ (univ : Finset (Fin (N + 1))).biUnion fun k =>
          univ.filter fun p : (Fin N → α) × (Fin N → α) => hybrid k p.1 p.2 ∈ Bad := by
    intro p hp
    obtain ⟨k, hb⟩ := (mem_filter.1 hp).2
    exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨mem_univ _, hb⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ k : Fin (N + 1),
          #(univ.filter fun p : (Fin N → α) × (Fin N → α) => hybrid k p.1 p.2 ∈ Bad) :=
        card_biUnion_le
    _ = (N + 1) * #Bad * Fintype.card α ^ N := by
        simp only [card_hybrid_mem, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring

omit [Fintype α] [DecidableEq α] in
/-- If every hybrid of `(x, y)` is good, then `x` and `y` lie in one component. -/
theorem reachable_of_hybrids {Bad : Finset (Fin N → α)} {x y : Fin N → α}
    (h : ∀ k : Fin (N + 1), hybrid k x y ∉ Bad) : (goodGraph Bad).Reachable x y := by
  have h' : ∀ k, k ≤ N → hybrid k x y ∉ Bad := fun k hk => h ⟨k, by omega⟩
  have key : ∀ k, k ≤ N → (goodGraph Bad).Reachable x (hybrid k x y) := by
    intro k
    induction k with
    | zero => intro _; rw [hybrid_zero]
    | succ k ih =>
      intro hk
      have hk' : k < N := hk
      refine (ih hk'.le).trans ?_
      rw [hybrid_succ hk']
      refine reachable_update (h' k hk'.le) ?_
      rw [← hybrid_succ hk']
      exact h' (k + 1) hk
  simpa using key N le_rfl

/-- Counting pairs row by row. -/
theorem card_filter_prod {X : Type*} [Fintype X] (P : X × X → Prop) [DecidablePred P] :
    #(univ.filter P) = ∑ x, #(univ.filter fun y => P (x, y)) := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [card_filter]

omit [DecidableEq α] in
/-- The cube `α^N` has `q^N` seeds. -/
theorem card_cube : #(univ : Finset (Fin N → α)) = Fintype.card α ^ N := by
  rw [card_univ, Fintype.card_fun, Fintype.card_fin]

/-- **Hybrids.** `q^{2N} ≤ ∑_{x good} |comp x| + (N + 1) |Bad| q^N`. By `sum_card_comp_eq`
the sum is `∑_C |C|²` over the components of the good graph: with `β = |Bad| / q^N`,
`∑_C μ(C)² ≥ 1 - (N + 1) β`. -/
theorem hybrid_bound (Bad : Finset (Fin N → α)) :
    Fintype.card α ^ N * Fintype.card α ^ N
      ≤ ∑ x ∈ Badᶜ, #(comp Bad x) + (N + 1) * #Bad * Fintype.card α ^ N := by
  set B : (Fin N → α) → Finset (Fin N → α) := fun x =>
    univ.filter fun y => ∃ k : Fin (N + 1), hybrid k x y ∈ Bad with hBdef
  have hgood : ∀ x ∈ Badᶜ, Fintype.card α ^ N ≤ #(comp Bad x) + #(B x) := by
    intro x _
    rw [← card_cube]
    refine (card_le_card fun y _ => ?_).trans (card_union_le _ _)
    by_cases hy : ∃ k : Fin (N + 1), hybrid k x y ∈ Bad
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hy⟩)
    · simp only [not_exists] at hy
      exact mem_union_left _ (mem_comp.2 (reachable_of_hybrids hy))
  have hbad : ∀ x ∈ Bad, Fintype.card α ^ N ≤ #(B x) := by
    intro x hx
    rw [← card_cube]
    refine card_le_card fun y _ => mem_filter.2 ⟨mem_univ _, 0, ?_⟩
    rw [Fin.val_zero, hybrid_zero]
    exact hx
  have hB : ∑ x, #(B x) ≤ (N + 1) * #Bad * Fintype.card α ^ N := by
    rw [hBdef]
    refine le_of_eq_of_le ?_ (card_badPairs_le Bad)
    rw [card_filter_prod]
  calc Fintype.card α ^ N * Fintype.card α ^ N
      = ∑ _x : Fin N → α, Fintype.card α ^ N := by
        rw [sum_const, card_cube, smul_eq_mul]
    _ = ∑ x ∈ Bad, Fintype.card α ^ N + ∑ x ∈ Badᶜ, Fintype.card α ^ N :=
        (sum_add_sum_compl Bad _).symm
    _ ≤ ∑ x ∈ Bad, #(B x) + ∑ x ∈ Badᶜ, (#(comp Bad x) + #(B x)) :=
        add_le_add (sum_le_sum hbad) (sum_le_sum hgood)
    _ = ∑ x ∈ Badᶜ, #(comp Bad x) + ∑ x, #(B x) := by
        rw [sum_add_distrib, ← sum_add_sum_compl Bad (fun x => #(B x))]
        ring
    _ ≤ ∑ x ∈ Badᶜ, #(comp Bad x) + (N + 1) * #Bad * Fintype.card α ^ N :=
        add_le_add le_rfl hB

/-- **Hybrids**, component form: `q^{2N} ≤ ∑_C |C|² + (N + 1) |Bad| q^N`, the sum over the
components `C` of the good graph. -/
theorem hybrid_bound_sq (Bad : Finset (Fin N → α)) :
    Fintype.card α ^ N * Fintype.card α ^ N
      ≤ ∑ C ∈ (Badᶜ).image (comp Bad), #C ^ 2 + (N + 1) * #Bad * Fintype.card α ^ N := by
  rw [← sum_card_comp_eq]
  exact hybrid_bound Bad

end Hybrid

/-! ## Part F. The giant component -/

/-- **Giant component**, abstract form. Let `c i ≥ 0` be masses with total at most `Q > 0` and
`∑ c i² ≥ (1 - ε) Q²`, `ε < 1`. Then some `c j ≥ (1 - ε) Q`, and the other masses sum to at
most `ε Q`. -/
theorem exists_giant_of_sum_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ)
    {Q ε : ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (hQ : 0 < Q) (hε : ε < 1)
    (hsum : ∑ i ∈ s, c i ≤ Q) (hsq : (1 - ε) * Q ^ 2 ≤ ∑ i ∈ s, c i ^ 2) :
    ∃ j ∈ s, (1 - ε) * Q ≤ c j ∧ ∑ i ∈ s.erase j, c i ≤ ε * Q := by
  have hpos : 0 < (1 - ε) * Q ^ 2 := mul_pos (by linarith) (by positivity)
  have hne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp at hsq; linarith
    · exact h
  obtain ⟨j, hj, hmax⟩ := exists_max_image s c hne
  have hcj : 0 ≤ c j := hc j hj
  have hsq' : ∑ i ∈ s, c i ^ 2 ≤ c j * Q :=
    calc ∑ i ∈ s, c i ^ 2 ≤ ∑ i ∈ s, c j * c i :=
          sum_le_sum fun i hi => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hmax i hi) (hc i hi)
      _ = c j * ∑ i ∈ s, c i := by rw [mul_sum]
      _ ≤ c j * Q := mul_le_mul_of_nonneg_left hsum hcj
  have hbig : (1 - ε) * Q ≤ c j := by
    have h1 : (1 - ε) * Q * Q ≤ c j * Q := by nlinarith
    exact le_of_mul_le_mul_right h1 hQ
  refine ⟨j, hj, hbig, ?_⟩
  have := add_sum_erase s c hj
  linarith

section Giant

variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}

/-- **Giant component** in the cube, with the exact constants of the hybrid count. If some
seed is good, some good `x₀` has `|comp x₀| ≥ q^N - (N + 1) |Bad|`, and the good seeds outside
its component number at most `N |Bad|`: in density, at most `N β`. -/
theorem exists_giant (Bad : Finset (Fin N → α)) (hne : (Badᶜ).Nonempty) :
    ∃ x₀ ∉ Bad, Fintype.card α ^ N ≤ #(comp Bad x₀) + (N + 1) * #Bad ∧
      #(Badᶜ \ comp Bad x₀) ≤ N * #Bad := by
  obtain ⟨x₀, hx₀, hmax⟩ := exists_max_image (Badᶜ) (fun x => #(comp Bad x)) hne
  have hx₀' : x₀ ∉ Bad := mem_compl.1 hx₀
  have hcard : Fintype.card (Fin N → α) = Fintype.card α ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hQpos : 0 < Fintype.card α ^ N := by
    rw [← hcard]; exact Fintype.card_pos_iff.2 ⟨x₀⟩
  have h1 : ∑ x ∈ Badᶜ, #(comp Bad x) ≤ Fintype.card α ^ N * #(comp Bad x₀) := by
    refine (sum_le_card_nsmul _ _ _ hmax).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hcard ▸ card_le_univ _)
  have h2 := hybrid_bound Bad
  have h3 : Fintype.card α ^ N * Fintype.card α ^ N
      ≤ Fintype.card α ^ N * (#(comp Bad x₀) + (N + 1) * #Bad) := by
    rw [mul_add]
    calc _ ≤ _ := h2
      _ ≤ _ := add_le_add h1 (le_of_eq (by ring))
  have h4 := Nat.le_of_mul_le_mul_left h3 hQpos
  refine ⟨x₀, hx₀', h4, ?_⟩
  rw [card_sdiff_of_subset (comp_subset_compl hx₀'), card_compl, hcard]
  have h5 : #Bad ≤ Fintype.card α ^ N := hcard ▸ card_le_univ _
  rw [add_mul, one_mul] at h4
  omega

end Giant

/-! ## Part G. The anchor lemma and its contrapositive -/

section Anchor

variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} {Bad : Finset (Fin N → α)}

/-- The ambiguous directions of `x`: the coordinates `i` such that `update x i a ∈ Bad` for
some letter `a`. -/
def ambDirs (Bad : Finset (Fin N → α)) (x : Fin N → α) : Finset (Fin N) :=
  univ.filter fun i => ∃ a, Function.update x i a ∈ Bad

/-- Every cube edge that leaves a component of the good graph ends in `Bad`. -/
theorem update_mem_of_not_mem_comp {x₁ x : Fin N → α} (hx₁ : x₁ ∉ Bad) (hx : x ∈ comp Bad x₁)
    {i : Fin N} {a : α} (h : Function.update x i a ∉ comp Bad x₁) :
    Function.update x i a ∈ Bad := by
  by_contra hb
  have hxr := mem_comp.1 hx
  exact h (mem_comp.2 (hxr.trans (reachable_update (not_mem_of_reachable hxr hx₁) hb)))

/-- The edge boundary of a component is at most `(q - 1)` per ambiguous direction of each of
its seeds. -/
theorem edgeBoundary_comp_le {x₁ : Fin N → α} (hx₁ : x₁ ∉ Bad) :
    edgeBoundary (comp Bad x₁)
      ≤ ∑ x ∈ comp Bad x₁, #(ambDirs Bad x) * (Fintype.card α - 1) := by
  refine sum_le_sum fun x hx => ?_
  rw [← sum_filter_add_sum_filter_not univ (fun i => ∃ a, Function.update x i a ∈ Bad)]
  have hzero : ∑ i ∈ univ.filter (fun i => ¬ ∃ a, Function.update x i a ∈ Bad),
      #(univ.filter fun a => Function.update x i a ∉ comp Bad x₁) = 0 := by
    refine sum_eq_zero fun i hi => card_eq_zero.2 (eq_empty_of_forall_notMem fun a ha => ?_)
    exact (mem_filter.1 hi).2 ⟨a, update_mem_of_not_mem_comp hx₁ hx (mem_filter.1 ha).2⟩
  rw [hzero, add_zero, ambDirs, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ => ?_
  have hsub : (univ.filter fun a => Function.update x i a ∉ comp Bad x₁)
      ⊆ (univ : Finset α).erase (x i) := by
    intro a ha
    refine mem_erase.2 ⟨fun hax => (mem_filter.1 ha).2 ?_, mem_univ _⟩
    rw [hax, Function.update_eq_self]
    exact hx
  calc _ ≤ _ := card_le_card hsub
    _ = Fintype.card α - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ]

/-- **Every component has an anchor.** If the component of a good seed `x₁` has at most `M`
seeds, then some seed of it has ambiguous neighbours in at least `log_q (q^N / M)`
directions. -/
theorem exists_ambDirs_of_comp [Nontrivial α] {x₁ : Fin N → α} (hx₁ : x₁ ∉ Bad) {M : ℝ}
    (hM : (#(comp Bad x₁) : ℝ) ≤ M) :
    ∃ x ∈ comp Bad x₁, Real.logb (Fintype.card α) ((Fintype.card α : ℝ) ^ N / M)
      ≤ #(ambDirs Bad x) := by
  set q : ℝ := (Fintype.card α : ℝ) with hqdef
  have hq : 1 < q := by rw [hqdef]; exact_mod_cast Fintype.one_lt_card (α := α)
  have hq1 : 0 < q - 1 := by linarith
  have hC : (comp Bad x₁).Nonempty := ⟨x₁, self_mem_comp x₁⟩
  have hCpos : (0 : ℝ) < #(comp Bad x₁) := by exact_mod_cast hC.card_pos
  have hMpos : 0 < M := hCpos.trans_le hM
  have hqN : 0 < q ^ N := pow_pos (by linarith) N
  have hiso := isoperimetry hC
  have hbd : (edgeBoundary (comp Bad x₁) : ℝ)
      ≤ ∑ x ∈ comp Bad x₁, (q - 1) * #(ambDirs Bad x) := by
    have h := edgeBoundary_comp_le hx₁ (Bad := Bad)
    have h' : (edgeBoundary (comp Bad x₁) : ℝ)
        ≤ ∑ x ∈ comp Bad x₁, ((#(ambDirs Bad x) * (Fintype.card α - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    refine h'.trans_eq (sum_congr rfl fun x _ => ?_)
    rw [Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one, mul_comm]
  have hmono : Real.logb q (q ^ N / M) ≤ Real.logb q (q ^ N / #(comp Bad x₁)) :=
    Real.logb_le_logb_of_le hq (div_pos hqN hMpos)
      (div_le_div_of_nonneg_left hqN.le hCpos hM)
  have hsum : ∑ x ∈ comp Bad x₁, (q - 1) * Real.logb q (q ^ N / M)
      ≤ ∑ x ∈ comp Bad x₁, (q - 1) * #(ambDirs Bad x) := by
    rw [sum_const, nsmul_eq_mul]
    refine le_trans ?_ (hiso.trans hbd)
    rw [← mul_assoc, mul_comm (#(comp Bad x₁) : ℝ) (q - 1)]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  obtain ⟨x, hx, hle⟩ := exists_le_of_sum_le hC hsum
  exact ⟨x, hx, le_of_mul_le_mul_left hle hq1⟩

/-- **Anchor lemma.** If the good graph is not connected, some good seed `x` lies in a
component of at most `N |Bad|` seeds (not the giant one) and has ambiguous neighbours in at
least `log_q (q^N / (N |Bad|)) = log_q (1 / (N β))` directions, `β = |Bad| / q^N`. -/
theorem anchor [Nontrivial α]
    (hnc : ∃ x ∉ Bad, ∃ y ∉ Bad, ¬ (goodGraph Bad).Reachable x y) :
    ∃ x ∉ Bad, #(comp Bad x) ≤ N * #Bad ∧
      Real.logb (Fintype.card α) ((Fintype.card α : ℝ) ^ N / (N * #Bad))
        ≤ #(ambDirs Bad x) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc
  obtain ⟨x₀, hx₀, -, hsmall⟩ := exists_giant Bad ⟨x, mem_compl.2 hx⟩
  -- a good seed outside the giant component
  obtain ⟨x₁, hx₁, hx₀₁⟩ : ∃ x₁ ∉ Bad, ¬ (goodGraph Bad).Reachable x₀ x₁ := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hxy ((h x hx).symm.trans (h y hy))
  have hsub : comp Bad x₁ ⊆ Badᶜ \ comp Bad x₀ := by
    intro z hz
    refine mem_sdiff.2 ⟨comp_subset_compl hx₁ hz, fun hz₀ => hx₀₁ ?_⟩
    exact (mem_comp.1 hz₀).trans (mem_comp.1 hz).symm
  have hC : #(comp Bad x₁) ≤ N * #Bad := (card_le_card hsub).trans hsmall
  obtain ⟨z, hz, hle⟩ := exists_ambDirs_of_comp hx₁ (M := (N * #Bad : ℕ)) (by exact_mod_cast hC)
  refine ⟨z, not_mem_of_reachable (mem_comp.1 hz) hx₁, ?_, ?_⟩
  · rw [← comp_eq_of_reachable (mem_comp.1 hz)]
    exact hC
  · simpa using hle

/-- **Connectivity** (the contrapositive used downstream). If every good seed has at most `D`
ambiguous directions and `D < log_q (q^N / (N |Bad|))`, then any two good seeds are joined by a
path of good seeds. -/
theorem reachable_of_ambDirs_le [Nontrivial α] {D : ℕ}
    (hD : ∀ x ∉ Bad, #(ambDirs Bad x) ≤ D)
    (hlt : (D : ℝ) < Real.logb (Fintype.card α) ((Fintype.card α : ℝ) ^ N / (N * #Bad)))
    {x y : Fin N → α} (hx : x ∉ Bad) (hy : y ∉ Bad) : (goodGraph Bad).Reachable x y := by
  by_contra h
  obtain ⟨z, hz, -, hle⟩ := anchor ⟨x, hx, y, hy, h⟩
  have : (#(ambDirs Bad z) : ℝ) ≤ D := by exact_mod_cast hD z hz
  linarith

omit [DecidableEq α] in
/-- The threshold in density form: `q^N / (N |Bad|) = 1 / (N β)` with `β = |Bad| / q^N`. -/
theorem div_eq_one_div_beta (Bad : Finset (Fin N → α)) :
    (Fintype.card α : ℝ) ^ N / (N * #Bad)
      = 1 / (N * ((#Bad : ℝ) / (Fintype.card α : ℝ) ^ N)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp
    · simp [h, zero_pow hN.ne']
  · have : (Fintype.card α : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast h.ne')
    rw [mul_div_assoc', one_div_div]

/-- `reachable_of_ambDirs_le` in density form: if every good seed has at most `D` ambiguous
directions and `D < log_q (1 / (N β))`, the good graph connects all good seeds. -/
theorem reachable_of_ambDirs_le_beta [Nontrivial α] {D : ℕ}
    (hD : ∀ x ∉ Bad, #(ambDirs Bad x) ≤ D)
    (hlt : (D : ℝ) < Real.logb (Fintype.card α)
      (1 / (N * ((#Bad : ℝ) / (Fintype.card α : ℝ) ^ N))))
    {x y : Fin N → α} (hx : x ∉ Bad) (hy : y ∉ Bad) : (goodGraph Bad).Reachable x y :=
  reachable_of_ambDirs_le hD (by rwa [div_eq_one_div_beta]) hx hy

end Anchor

end AnchorCube

import WordGauge
import Mathlib.GroupTheory.GroupAction.CardCommute

/-! # Normalising an orbit: public pivots, the normalised symbol and the cost of reads

Formalises the deterministic and finite parts of the note on normalising an orbit and the cost
of reads. §3: two lines through the same leaf `w`, the pivot `u = a w b` and a second line
`v = c w d`; bringing the pivot to `1` turns the leaf into `w⁰ = a⁻¹ b⁻¹` and the second line
into `v⁰ = c a⁻¹ b⁻¹ d = E u⁻¹ E⁻¹ v`, `E = c a⁻¹`. Given `(u, v)` the pair `(a, c)` stays
uniform, so `v⁰` is uniform on `Cl(u⁻¹) v` and is guessed with probability exactly `1/|Cl(u)|`,
on average `k(G)/|G|`: `1/12` on `A₅`, `1/3` on `A₄`, `1` on abelian groups. §2: on a ball of
ordered triples labelled by oriented intervals, the canonical masks exist and are unique, the
transformations `T_q(z)_w = λ_w q_i⁻¹ q_j ρ_w` keep every internal symbol, compose as
`T_s T_q = T_{s q}` and act freely, and the pivots at the leaves parametrise each orbit
bijectively, with a unique representative whose pivots are all `1`. §4: one crown read
recovers one unknown side, and the optimal success of a deterministic adaptive strategy with at
most `D` reads, on all `s` normalised symbols, is the maximum over the sets `F` of at most
`⌊D/2⌋` motifs of `∏_{i ∉ F} 1/|Cl(u_i)|`, which is the note's `∏_{j ≤ s - h} 1/c_(j)`.

Setting.
- §3. `G` is a group, finite where things are counted. `normLeaf a b = a⁻¹ b⁻¹` is `w⁰` and
  `normSymbol a b c d = c w⁰ d` is `v⁰`. A line `L w R` through the leaf has `L = 1` if the leaf
  comes first and `R = 1` if it comes last (`L`, `R` are products of outer letters). For fixed
  `w, u, v`, `solutions w u v` is the set of the outer quadruples `x = (a, b, c, d)` with
  `a w b = u` and `c w d = v`, `symb x` its `v⁰`, and `solAC w u v (a, c)` the solution with
  given `(a, c)`. `centCard x = #{g | g x = x g} = |C_G(x)|`,
  `classCard x = #{y | IsConj x y} = |Cl(x)|`, and `k(G) = Nat.card (ConjClasses G)`.
  `A5 = WordGauge.A5 = alternatingGroup (Fin 5)`, `A4 = alternatingGroup (Fin 4)`.
- §2. A ball `Bl : Ball V ι B` has active variables `V`, a root, ordered internal triples
  `tri t : Fin 3 → V` (`t : ι`), the position `par t` of the parent in each, and an oriented
  interval `lab v = (i, j)`, `0 ≤ i, j ≤ B`, on each variable. `Chain`: read in its own order,
  each triple is a closed oriented triangle, `(lab (tri t m)).2 = (lab (tri t (m + 1))).1`.
  `Rule`: the note's labelling; if the parent carries `(i, j)`, the two children, in the cyclic
  order of the triple from the parent, carry `(j, k)` and `(k, i)`, `k = mid i j = ⌊(i+j)/2⌋`.
  `IsTree up rk`: `up v` is the unique triple and position at which `v` is a child (`none`
  exactly at the root) and the rank `rk` increases from parent to children; `Tree` is
  `∃ up rk, IsTree up rk`. `LeavesUnit`: a variable that is the parent of no triple carries an
  interval of length at most `1`; `Covers`: every `(k, k + 1)`, `k < B`, is carried by some
  variable in one direction. `Good`: `Tree`, `Chain` and `(lab root).1 = 0`. Letters are
  `z : V → G`; the outer variables, which the action does not move, are not in `V` and enter
  only through pivot lines. `IsCanon z l r`: `z_w = λ_w ρ_w`, `λ_root = 1` and
  `ρ_a λ_b = ρ_b λ_c = 1` on each triple `(a, b, c)`; `lamT` transports `λ` from the root.
  Parameters are `q : Fin (B + 1) → G`, normalised by `q 0 = 1`, with the coordinatewise
  product. `act q l r w = λ_w q_i⁻¹ q_j ρ_w`; `canon z` are canonical masks of `z` (chosen; unique
  on a tree) and `T q z = act q (canon z)`; `tprod z t = z_a z_b z_c` is the internal symbol.
  `steps q k = q_k⁻¹ q_{k+1}` is the note's `x_{k+1}`. A pivot choice `P : Bl.Pivots G` gives,
  for each `k < B`, a leaf carrying `(k, k + 1)` or `(k + 1, k)` and a boundary line through it
  with value `left k · z_leaf · right k`; `P.val y` is the vector of pivot values,
  `orbit z = {T q z | q 0 = 1}`, and `P.normRep z` the representative with all pivots `1`.
  `depthOne p` is the depth-one ball with the parent at position `p`.
- §4. `s` motifs with pivots `u i` and second lines `v i`; the hidden pairs are
  `X i = (a_i, c_i)` (given `u_i, v_i, w_i`, the letters `b_i, d_i` follow); `symP u v (a, c)` is
  `E u⁻¹ E⁻¹ v` with `E = c a⁻¹`, and `motifSymb u v X i` the normalised symbol of motif `i`. A
  crown probe reads one side, `side X (i, false) = a_i` or `side X (i, true) = c_i`. A branch
  that has read the sides `K` with values `y` is `cyl K y`; `phi u K` is
  `∏_{i not fully read} 1/|Cl(u_i)|`. A `Strategy` is a deterministic adaptive decision tree
  (read a side and branch on its value, or guess all `s` symbols), `run` its output and
  `Reads S D` says that every branch reads at most `D` sides. `value u F = ∏_{i ∉ F} 1/|Cl(u_i)|`
  and `best u D` is the maximum of `value u F` over `2 |F| ≤ D`.

Main results
1. The normalised symbol (§3). `normLeaf_spec`, `eq_normLeaf`; **`normSymbol_eq`**:
   `v⁰ = E u⁻¹ E⁻¹ v` with `E = c a⁻¹`. Positions, with the leaf revealed:
   **`normSymbol_first_first`** (`v⁰ = u⁻¹ v`), **`normSymbol_last_last`** (`v⁰ = v u⁻¹`),
   **`normSymbol_first_last`** (`v⁰ = v w⁻¹ u⁻¹ w`), **`normSymbol_last_first`**
   (`v⁰ = w u⁻¹ w⁻¹ v`) are deterministic; `normLeaf_first`, `normLeaf_last`.
2. The exact law (§3). `card_conjugators`, `classCard_mul_centCard` (`|Cl(x)| |C_G(x)| = |G|`),
   `centCard_inv`, `classCard_inv`, `centCard_pos`, `classCard_pos`; `solAC_mem`,
   `card_solutions_filter`, `card_solutions` (`|G|²`), **`card_solutions_ac`** (each `(a, c)`
   is completed by exactly one solution: `(a, c)` is uniform given `(u, v)`), `symb_solAC`;
   **`card_symb`**: `#{x | v⁰ = t} = |G| |C_G(u)|` if `t ∈ Cl(u⁻¹) v` and `0` otherwise;
   `card_support` (`|Cl(u⁻¹) v| = |Cl(u)|`); `card_conj_symbol`, **`card_symbol_a`**,
   **`card_symbol_c`**: with one side known and the other free, `v⁰` has the same law (the
   positions with the leaf in the middle of a line); `card_symb_mul_le`, `card_symb_inv_mul`,
   **`prob_symb_le`**, **`prob_symb_inv_mul`**: the best guess is right with probability exactly
   `1/|Cl(u)|`; `sum_centCard`, `card_commuting`, **`sum_inv_classCard`**
   (`∑_u 1/|Cl(u)| = k(G)`), `avg_inv_classCard`; `card_guess_eq`, `sum_card_mul_centCard`,
   `card_quad`, **`card_guess_le`**, `card_guess_inv_mul`, **`prob_guess_le`**,
   `prob_guess_inv_mul`: over the uniform witness, every guesser `f (u, v)` succeeds with
   probability at most `k(G)/|G|`, attained by `u⁻¹ v`.
3. Instances. `card_A5`, `card_commuting_A5` (`300`), **`card_conjClasses_A5`** (`5`),
   **`avg_A5`** (`1/12`), `centCard_A5_le`, **`classCard_A5_ge`** (`|Cl(u)| ≥ 12` for `u ≠ 1`),
   **`card_center_A5`** (`|Z(A₅)| = 1`), `card_noncentral_A5` (`59`); `card_A4`,
   `card_commuting_A4`, `card_conjClasses_A4`, **`avg_A4`** (`1/3`); `classCard_comm`,
   **`avg_comm`** (`1`).
4. The orbit action (§2). **`chain_of_rule`**; `covers_below`, **`covers_of_rule`** (rule, root
   `(0, B)` and unit leaves give `Covers`). Masks: `pre`, `lamT`, `lamT_root`, `lamT_tri`,
   **`isCanon_lamT`**, `exists_isCanon` (existence); `tri_mask_eq` (one position of a triple
   determines the others), **`isCanon_unique`** (uniqueness). With given masks:
   **`tprod_act`** (closed triangle), **`isCanon_act`** (new masks `λ_w q_i⁻¹`, `q_j ρ_w`),
   `act_act`, `q_eq_of_act`, `eq_one_of_steps`, `act_eq_self`. As a function: `canon`, `T`,
   `isCanon_canon`, `canon_eq`, **`canon_T`**, **`tprod_T`**, `T_one`, **`T_T`**
   (`T_s (T_q z) = T_{s q} z`), **`T_eq_self`** (free), `T_injective`. Depth one, each parent
   position: `depthOne_isTree`, `depthOne_rule`, `depthOne_good`, `depthOne_covers`,
   **`depthOne_action`**.
5. Pivots (§2). `steps_partialProd`, `partialProd_steps`, **`stepsEquiv`** (prefix products:
   `q ↦ x` is a bijection onto `G^B`); `orient`, `orient_orient`; `pivot_up`, `pivot_down`;
   `Pivots.covers`, `Pivots.dir`, **`Pivots.val_act`** (`L_k x_k^{±1} R_k` on an anchored
   orbit), `Pivots.param`, `param_zero`, `val_T_param`, `eq_param`, **`existsUnique_param`**;
   `orbit`, `mem_orbit_self`, `orbit_eq`; `eq_of_val`, **`Pivots.orbitEquiv`** (the pivot
   vector is a bijection from the orbit onto `G^B`), `card_orbit` (`|G|^B`), `normRep`,
   `normRep_mem`, `val_normRep`, **`existsUnique_normal`**, `normRep_eq`,
   **`Pivots.decompose`** (`G^V ≃ {normal representatives} × G^B`, `z ↦ (z⁰, pivots of z)`),
   `card_decompose`.
6. Reads (§4). **`probe_recover`**, `probe_injective` (latin property), **`side_iff`**,
   `side_iff'` (knowing `b` is knowing `a`), **`card_E_a`**, `card_E_c` (`E` uniform while a side
   is unknown). The product law on a branch: `mem_sideSet`, **`cyl_eq_piFinset`**,
   `card_filter_cyl`, `card_filter_univ_product`, `card_filter_product_univ`,
   `card_motif_mul_le`, `card_motif_inv_mul`, `sideSet_of_not_full`, **`card_cyl_le`** (any
   guess on a branch), **`card_cyl_optGuess`** (attained). Adaptive reads: `cyl_empty`,
   `filter_cyl_side`, `sum_card_cyl_insert`, `filter_run_read`, `Reads.mono`, `reach`,
   `phi_le_reach`, `reach_mono`, `reach_insert`, **`card_run_le`**, `fullSet`,
   `two_mul_card_fullSet_le`, `phi_eq_value`, `reach_empty_le`, **`card_run_le_best`** (upper
   bound for every strategy with at most `D` reads); `optStrat`, `optStrat_cons`,
   `optStrat_reads`, `card_optStrat`, `fullSet_product`, **`exists_strategy_eq_best`**
   (attained); `restProd`, `value_eq`, `restProd_pos`, `restProd_le`, **`best_eq_value`** (the
   sorted formula); `best_zero`, `sum_prod_inv_classCard`, **`avg_best_zero_A5`** (`12^{-s}`
   without reads).

Comparison with the note
- §3. The identity holds in every group, the outer parts of the lines being products of outer
  letters. "Even after revealing `w` and every letter outside `a, b, c, d`": `w` is a fixed
  parameter, `v⁰` depends only on `a, b, c, d`, and the guesser `f` of `card_guess_le` may
  depend on `w` and on the other letters through its choice; the four distinct outer neighbours
  are four independent coordinates. "Uniform on `Cl(u⁻¹) v`" is `card_symb` with
  `card_support`; the best guessing probability is stated as an exact ratio, conditionally
  (`prob_symb_le`, `prob_symb_inv_mul`) and averaged (`prob_guess_le`, `prob_guess_inv_mul`).
  `k(A₅) = 5` and `k(A₄) = 4` come from the commuting pairs (`300 = 5 · 60`, `48 = 4 · 12`)
  through Mathlib's `card_comm_eq_card_conjClasses_mul_card`.
- Positions. The note's remark is completed: with the leaf revealed, the four pairs of extreme
  positions (first or last in each line) give a deterministic `v⁰`, an explicit word in
  `u, v, w` (item 1); every pair involving a middle position is the identity
  `normSymbol_eq` with `E = c a⁻¹` where the free side is uniform (`card_symbol_a` when the
  pivot has the leaf in the middle, `card_symbol_c` when the second line has it), so its best
  success is again `1/|Cl(u)|`.
- §2. The ball is abstract: any index set of triples, several triples may hang from one
  variable (so an interval may sit on several branches), and the outer variables are left out
  of `V`. The action only uses `Chain` (any choice of `k` gives it, `chain_of_rule`); the
  midpoint and `B = 2^b` are only used to reach unit leaves (`covers_of_rule` needs no power of
  two). Existence of the canonical masks is by transport along `up`, uniqueness by induction on
  `rk`. The note's normalisation `q_0 = 1` is the hypothesis `q 0 = 1`; `T_q z` is defined from
  the chosen canonical masks, which are the only ones on a tree. Freeness needs only that the
  leaves cover the unit intervals, which a pivot choice provides. One ball is treated; on
  disjoint balls the action is the product. The parametrisation by pivots (`eq_param`,
  `existsUnique_param`, `orbitEquiv`) does not need the tree; the independence from the anchor
  (`orbit_eq`, `normRep_eq`, `decompose`) does. "Uniform and independent of the orbit index
  under uniform `Z`" is the bijection `decompose`. The note's finite check at depth one is
  replaced by the general proof, specialised in `depthOne_action` for every group.
- §4. The model: given the pivots, second lines and revealed letters, the hidden pairs are
  uniform on `(G × G)^s` (`card_solutions_ac` per motif, independent motifs), and, by the
  crown hypothesis (a crown line meets at most one hidden letter), a probe reads one side
  through a bijection (`probe_recover`, `side_iff`); this reduction is the model, not a host
  statement. The success is counted over the hidden pairs. `best u D` is the maximum over `F`
  with `|F| ≤ ⌊D/2⌋`; `best_eq_value` identifies it with the product over the `s - h` smallest
  classes, `h = min(s, ⌊D/2⌋)`, for any `F` made of `h` largest classes. The upper bound holds
  for every deterministic adaptive strategy (`card_run_le_best`), by induction on the decision
  tree with the product law on each branch (`card_cyl_le`); the optimum is attained by a
  non-adaptive strategy (`exists_strategy_eq_best`).

Not formalised
- Hosts: tree-like balls with separated borders on a fixed host, several balls and
  `K = ∑ B`, the count `|G|^{n-K}` of orbits on the whole host (here `card_decompose` for one
  ball), the boundary lines meeting a single active variable (entered as `Pivots`), the `O(n)`
  conversions and the equivalence with inversion on the unique-witness promise.
- §4 beyond the model: the crown criterion on a host, the safety level of the balls, the
  outer-oracle realisation with two probes per motif, the binomial law `Bin(s, 59/60)` and its
  concentration, the threshold `(59/30 - o(1)) s`, the zero-error strategy with variable
  budget, and randomised strategies.
- §1 (the quantifiers over cubes) and §5 (the discussion of `P/poly`).

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The finite checks are by `decide` and `decide +kernel`: `card_A5`, `card_commuting_A5`
(`3600` pairs), `centCard_A5_le` (`3600` pairs), `card_noncentral_A5`, `card_A4`,
`card_commuting_A4` (`144` pairs), and the depth-one ball (`depthOne_isTree`, `depthOne_rule`,
`depthOne_good`, `depthOne_covers`, over the three parent positions).
-/

namespace OrbitPivots

open Finset

section Symbol

variable {G : Type*} [Group G]

/-- The normalised leaf `w⁰ = a⁻¹ b⁻¹`: the value of the leaf that brings the pivot `a w b`
to `1`. -/
def normLeaf (a b : G) : G := a⁻¹ * b⁻¹

/-- `a w⁰ b = 1`. -/
theorem normLeaf_spec (a b : G) : a * normLeaf a b * b = 1 := by
  simp [normLeaf]

/-- `w⁰` is the only leaf value with `a w⁰ b = 1`. -/
theorem eq_normLeaf {a b w : G} (h : a * w * b = 1) : w = normLeaf a b := by
  calc w = a⁻¹ * (a * w * b) * b⁻¹ := by group
    _ = normLeaf a b := by rw [h, normLeaf, mul_one]

/-- The normalised symbol `v⁰ = c w⁰ d = c a⁻¹ b⁻¹ d` of the second line `v = c w d`. -/
def normSymbol (a b c d : G) : G := c * normLeaf a b * d

/-- **The conjugation identity**: with `u = a w b`, `v = c w d` and `E = c a⁻¹`,
`v⁰ = E u⁻¹ E⁻¹ v`. -/
theorem normSymbol_eq (a b c d w : G) :
    normSymbol a b c d = c * a⁻¹ * (a * w * b)⁻¹ * (c * a⁻¹)⁻¹ * (c * w * d) := by
  simp only [normSymbol, normLeaf]
  group

/-- **Positions (first, first)**: with `u = w b` and `v = w d` (the pivot `a w b` with `a = 1`,
the second line with `c = 1`), `v⁰ = u⁻¹ v`. -/
theorem normSymbol_first_first (w b d : G) : normSymbol 1 b 1 d = (w * b)⁻¹ * (w * d) := by
  simp only [normSymbol, normLeaf]
  group

/-- **Positions (last, last)**: with `u = a w` and `v = c w`, `v⁰ = v u⁻¹`. -/
theorem normSymbol_last_last (w a c : G) : normSymbol a 1 c 1 = c * w * (a * w)⁻¹ := by
  simp only [normSymbol, normLeaf]
  group

/-- **Positions (first, last)**: with `u = w b` and `v = c w`, `v⁰ = v w⁻¹ u⁻¹ w`. -/
theorem normSymbol_first_last (w b c : G) :
    normSymbol 1 b c 1 = c * w * w⁻¹ * (w * b)⁻¹ * w := by
  simp only [normSymbol, normLeaf]
  group

/-- **Positions (last, first)**: with `u = a w` and `v = w d`, `v⁰ = w u⁻¹ w⁻¹ v`. -/
theorem normSymbol_last_first (w a d : G) :
    normSymbol a 1 1 d = w * (a * w)⁻¹ * w⁻¹ * (w * d) := by
  simp only [normSymbol, normLeaf]
  group

/-- The leaf normalised by a pivot `w b` (leaf first) is `b⁻¹`. -/
theorem normLeaf_first (b : G) : normLeaf 1 b = b⁻¹ := by
  simp [normLeaf]

/-- The leaf normalised by a pivot `a w` (leaf last) is `a⁻¹`. -/
theorem normLeaf_last (a : G) : normLeaf a 1 = a⁻¹ := by
  simp [normLeaf]

/-- The normalised symbol `v⁰ = c a⁻¹ b⁻¹ d` of the outer letters `x = (a, b, c, d)`. -/
def symb (x : G × G × G × G) : G := normSymbol x.1 x.2.1 x.2.2.1 x.2.2.2

/-- The solution with prescribed `(a, c)`: `b = w⁻¹ a⁻¹ u` and `d = w⁻¹ c⁻¹ v`. -/
def solAC (w u v : G) (p : G × G) : G × G × G × G :=
  (p.1, w⁻¹ * p.1⁻¹ * u, p.2, w⁻¹ * p.2⁻¹ * v)

/-- The normalised symbol of a solution is `E u⁻¹ E⁻¹ v` with `E = c a⁻¹`. -/
theorem symb_solAC (w u v : G) (p : G × G) :
    symb (solAC w u v p) = p.2 * p.1⁻¹ * u⁻¹ * (p.2 * p.1⁻¹)⁻¹ * v := by
  simp only [symb, solAC, normSymbol, normLeaf]
  group

end Symbol

section Count

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The centraliser size `|C_G(x)| = #{g | g x = x g}`. -/
def centCard (x : G) : ℕ := #{g : G | g * x = x * g}

/-- The class size `|Cl(x)| = #{y | y conjugate to x}`. -/
def classCard (x : G) : ℕ := #{y : G | IsConj x y}

/-- The conjugators of `x` onto `y`: `#{E | E x E⁻¹ = y}` is `|C_G(x)|` if `y ∈ Cl(x)` and `0`
otherwise. -/
theorem card_conjugators (x y : G) :
    #{E : G | E * x * E⁻¹ = y} = if IsConj x y then centCard x else 0 := by
  split_ifs with h
  · obtain ⟨g, hg⟩ := isConj_iff.mp h
    refine card_nbij' (fun E => g⁻¹ * E) (fun E => g * E) ?_ ?_ ?_ ?_
    · intro E hE
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hE ⊢
      rw [← hg] at hE
      calc g⁻¹ * E * x = g⁻¹ * (E * x * E⁻¹) * E := by group
        _ = x * (g⁻¹ * E) := by rw [hE]; group
    · intro E hE
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hE ⊢
      rw [← hg]
      calc g * E * x * (g * E)⁻¹ = g * (E * x) * E⁻¹ * g⁻¹ := by group
        _ = g * x * g⁻¹ := by rw [hE]; group
    · intro E _
      simp
    · intro E _
      simp
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro E _ hE
    exact h (isConj_iff.mpr ⟨E, hE⟩)

/-- Orbit–stabiliser for conjugation: `|Cl(x)| · |C_G(x)| = |G|`. -/
theorem classCard_mul_centCard (x : G) : classCard x * centCard x = Fintype.card G := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := (univ : Finset G))
    (f := fun E => E * x * E⁻¹) (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [card_univ] at h
  rw [h]
  simp_rw [card_conjugators, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  rfl

theorem centCard_pos (x : G) : 0 < centCard x :=
  card_pos.mpr ⟨1, by simp⟩

theorem classCard_pos (x : G) : 0 < classCard x :=
  card_pos.mpr ⟨x, by simpa using IsConj.refl x⟩

/-- `|C_G(x⁻¹)| = |C_G(x)|`. -/
theorem centCard_inv (x : G) : centCard x⁻¹ = centCard x := by
  unfold centCard
  congr 1
  ext g
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    calc g * x = x * (x⁻¹ * g) * x := by group
      _ = x * (g * x⁻¹) * x := by rw [h]
      _ = x * g := by group
  · intro h
    calc g * x⁻¹ = x⁻¹ * (x * g) * x⁻¹ := by group
      _ = x⁻¹ * (g * x) * x⁻¹ := by rw [h]
      _ = x⁻¹ * g := by group

/-- `|Cl(x⁻¹)| = |Cl(x)|`. -/
theorem classCard_inv (x : G) : classCard x⁻¹ = classCard x := by
  have h₁ := classCard_mul_centCard x
  have h₂ := classCard_mul_centCard x⁻¹
  rw [centCard_inv] at h₂
  exact Nat.eq_of_mul_eq_mul_right (centCard_pos x) (h₂.trans h₁.symm)


/-- The outer letters `x = (a, b, c, d)` of the two lines with `a w b = u` and `c w d = v`. -/
def solutions (w u v : G) : Finset (G × G × G × G) :=
  {x | x.1 * w * x.2.1 = u ∧ x.2.2.1 * w * x.2.2.2 = v}


theorem solAC_mem (w u v : G) (p : G × G) : solAC w u v p ∈ solutions w u v := by
  simp [solutions, solAC, mul_assoc]

/-- Each choice of `(a, c)` fixes exactly `b` and `d`: counting the solutions with a property is
counting the pairs `(a, c)`. -/
theorem card_solutions_filter (w u v : G) (P : G × G × G × G → Prop) [DecidablePred P] :
    #{x ∈ solutions w u v | P x} = #{p : G × G | P (solAC w u v p)} := by
  refine card_nbij' (fun x => (x.1, x.2.2.1)) (solAC w u v) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [solutions, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨⟨hu, hv⟩, hP⟩ := hx
    convert hP using 1
    simp only [solAC, ← hu, ← hv]
    ext <;> simp [mul_assoc]
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨solAC_mem w u v p, hp⟩
  · intro x hx
    simp only [solutions, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hx
    obtain ⟨⟨hu, hv⟩, -⟩ := hx
    simp only [solAC, ← hu, ← hv]
    ext <;> simp [mul_assoc]
  · intro p _
    rfl

/-- There are `|G|²` solutions. -/
theorem card_solutions (w u v : G) : #(solutions w u v) = Fintype.card G ^ 2 := by
  have h := card_solutions_filter w u v (fun _ => True)
  simp only [filter_true, card_univ, Fintype.card_prod] at h
  rw [h, sq]

/-- **Conditioning on `(u, v)` leaves `(a, c)` uniform**: each pair `(a, c)` is completed by
exactly one solution. -/
theorem card_solutions_ac (w u v a c : G) :
    #{x ∈ solutions w u v | x.1 = a ∧ x.2.2.1 = c} = 1 := by
  rw [card_solutions_filter]
  change #{p : G × G | p.1 = a ∧ p.2 = c} = 1
  rw [card_eq_one]
  exact ⟨(a, c), by ext p; simp [Prod.ext_iff]⟩


/-- **The exact law of `v⁰`**: among the `|G|²` solutions, `v⁰ = t` for exactly
`|G| · |C_G(u)|` of them if `t ∈ Cl(u⁻¹) v`, and for none otherwise. -/
theorem card_symb (w u v t : G) :
    #{x ∈ solutions w u v | symb x = t} =
      if IsConj u⁻¹ (t * v⁻¹) then Fintype.card G * centCard u else 0 := by
  rw [card_solutions_filter]
  simp only [symb_solAC]
  have h : #{p : G × G | p.2 * p.1⁻¹ * u⁻¹ * (p.2 * p.1⁻¹)⁻¹ * v = t} =
      #((univ : Finset G) ×ˢ (univ.filter fun E : G => E * u⁻¹ * E⁻¹ = t * v⁻¹)) := by
    refine card_nbij' (fun p => (p.1, p.2 * p.1⁻¹)) (fun p => (p.1, p.2 * p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_product, coe_univ,
        Set.mem_prod, Set.mem_univ] at hp ⊢
      rw [eq_mul_inv_iff_mul_eq, ← hp]
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_product, coe_univ,
        Set.mem_prod, Set.mem_univ] at hp ⊢
      rw [mul_inv_cancel_right, hp, inv_mul_cancel_right]
    · intro p _
      simp
    · intro p _
      simp
  rw [h, card_product, card_univ, card_conjugators, centCard_inv]
  split_ifs <;> simp

/-- The law of `E u⁻¹ E⁻¹ v` for `E` uniform: `#{E | E u⁻¹ E⁻¹ v = t}` is `|C_G(u)|` on
`Cl(u⁻¹) v` and `0` elsewhere. -/
theorem card_conj_symbol (u v t : G) :
    #{E : G | E * u⁻¹ * E⁻¹ * v = t} =
      if IsConj u⁻¹ (t * v⁻¹) then centCard u else 0 := by
  rw [← centCard_inv, ← card_conjugators]
  congr 1
  ext E
  simp only [mem_filter, mem_univ, true_and]
  exact eq_mul_inv_iff_mul_eq.symm

/-- **One side known, the other uniform (`a` free)**: for fixed `c`, as `a` ranges over `G`,
`E = c a⁻¹` is uniform and `v⁰ = E u⁻¹ E⁻¹ v` has the law of `card_conj_symbol`. This covers the
pivot in middle position (the second line's `c` is `1`, `v w⁻¹` or free). -/
theorem card_symbol_a (c u v t : G) :
    #{a : G | c * a⁻¹ * u⁻¹ * (c * a⁻¹)⁻¹ * v = t} =
      if IsConj u⁻¹ (t * v⁻¹) then centCard u else 0 := by
  rw [← card_conj_symbol]
  refine card_nbij' (fun a => c * a⁻¹) (fun E => E⁻¹ * c) ?_ ?_ ?_ ?_
  · intro a ha
    simpa using ha
  · intro E hE
    simpa using hE
  · intro a _
    simp
  · intro E _
    simp

/-- **One side known, the other uniform (`c` free)**: for fixed `a`, as `c` ranges over `G`,
`v⁰` has the same law. This covers the second line in middle position. -/
theorem card_symbol_c (a u v t : G) :
    #{c : G | c * a⁻¹ * u⁻¹ * (c * a⁻¹)⁻¹ * v = t} =
      if IsConj u⁻¹ (t * v⁻¹) then centCard u else 0 := by
  rw [← card_conj_symbol]
  refine card_nbij' (fun c => c * a⁻¹) (fun E => E * a) ?_ ?_ ?_ ?_
  · intro c hc
    simpa using hc
  · intro E hE
    simpa using hE
  · intro c _
    simp
  · intro E _
    simp

/-- The support `Cl(u⁻¹) v` of `v⁰` has `|Cl(u)|` elements. -/
theorem card_support (u v : G) : #{t : G | IsConj u⁻¹ (t * v⁻¹)} = classCard u := by
  rw [← classCard_inv, classCard]
  refine card_nbij' (fun t => t * v⁻¹) (fun y => y * v) ?_ ?_ ?_ ?_
  · intro t ht
    simpa using ht
  · intro y hy
    simpa using hy
  · intro t _
    simp
  · intro y _
    simp

/-- **Best guess, upper bound**: every guess `t` of `v⁰` is right on at most a fraction
`1/|Cl(u)|` of the solutions. -/
theorem card_symb_mul_le (w u v t : G) :
    #{x ∈ solutions w u v | symb x = t} * classCard u ≤ #(solutions w u v) := by
  rw [card_symb, card_solutions]
  split_ifs
  · rw [mul_assoc, mul_comm (centCard u), classCard_mul_centCard, sq]
  · simp

/-- **Best guess, attained**: the guess `u⁻¹ v ∈ Cl(u⁻¹) v` is right on exactly a fraction
`1/|Cl(u)|` of the solutions. -/
theorem card_symb_inv_mul (w u v : G) :
    #{x ∈ solutions w u v | symb x = u⁻¹ * v} * classCard u = #(solutions w u v) := by
  rw [card_symb, card_solutions]
  split_ifs with h
  · rw [mul_assoc, mul_comm (centCard u), classCard_mul_centCard, sq]
  · exact absurd (by simpa using IsConj.refl u⁻¹) h

/-- **The best guessing probability is `1/|Cl(u)|`** (upper bound). -/
theorem prob_symb_le (w u v t : G) :
    (#{x ∈ solutions w u v | symb x = t} : ℚ) / #(solutions w u v) ≤ 1 / classCard u := by
  have hs : (0 : ℚ) < #(solutions w u v) := by
    rw [card_solutions]; exact_mod_cast pow_pos Fintype.card_pos 2
  have hc : (0 : ℚ) < classCard u := by exact_mod_cast classCard_pos u
  rw [div_le_div_iff₀ hs hc, one_mul]
  exact_mod_cast card_symb_mul_le w u v t

/-- **The best guessing probability is `1/|Cl(u)|`** (attained by `u⁻¹ v`). -/
theorem prob_symb_inv_mul (w u v : G) :
    (#{x ∈ solutions w u v | symb x = u⁻¹ * v} : ℚ) / #(solutions w u v) =
      1 / classCard u := by
  have hs : (0 : ℚ) < #(solutions w u v) := by
    rw [card_solutions]; exact_mod_cast pow_pos Fintype.card_pos 2
  have hc : (0 : ℚ) < classCard u := by exact_mod_cast classCard_pos u
  rw [div_eq_div_iff hs.ne' hc.ne', one_mul]
  exact_mod_cast card_symb_inv_mul w u v

/-- The commuting pairs: `∑_u |C_G(u)| = k(G) |G|`. -/
theorem sum_centCard : ∑ u : G, centCard u = Nat.card (ConjClasses G) * Fintype.card G := by
  classical
  rw [← Nat.card_eq_fintype_card, ← card_comm_eq_card_conjClasses_mul_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun p : G × G => p.1) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun u _ => ?_
  refine card_nbij' (fun g => (u, g)) (fun p => p.2) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    exact ⟨(commute_iff_eq _ _).mpr hg.symm, trivial⟩
  · intro p hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    rw [← hp.2]
    exact hp.1.eq.symm
  · intro g _
    rfl
  · intro p hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp [← hp.2]

/-- **The average of `1/|Cl(u)|`**: `∑_u 1/|Cl(u)| = k(G)`, the number of conjugacy
classes. -/
theorem sum_inv_classCard : ∑ u : G, (1 : ℚ) / classCard u = Nat.card (ConjClasses G) := by
  have hG : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h : ∀ u : G, (1 : ℚ) / classCard u = centCard u / Fintype.card G := fun u => by
    have hc : (0 : ℚ) < classCard u := by exact_mod_cast classCard_pos u
    rw [div_eq_div_iff hc.ne' hG.ne', one_mul, mul_comm]
    exact_mod_cast (classCard_mul_centCard u).symm
  simp_rw [h, ← sum_div]
  rw [div_eq_iff hG.ne']
  exact_mod_cast sum_centCard

/-- **The average best guessing probability over `u` uniform is `k(G)/|G|`**. -/
theorem avg_inv_classCard :
    (∑ u : G, (1 : ℚ) / classCard u) / Fintype.card G =
      Nat.card (ConjClasses G) / Fintype.card G := by
  rw [sum_inv_classCard]

/-- The success count of a guesser `f (u, v)` of `v⁰`, split along the values of `(u, v)`. -/
theorem card_guess_eq (w : G) (f : G → G → G) :
    #{x : G × G × G × G | symb x = f (x.1 * w * x.2.1) (x.2.2.1 * w * x.2.2.2)} =
      ∑ p : G × G, #{x ∈ solutions w p.1 p.2 | symb x = f p.1 p.2} := by
  rw [card_eq_sum_card_fiberwise (f := fun x : G × G × G × G =>
      (x.1 * w * x.2.1, x.2.2.1 * w * x.2.2.2)) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  ext x
  simp only [solutions, mem_filter, mem_univ, true_and, Prod.ext_iff]
  constructor
  · rintro ⟨h, h₁, h₂⟩
    exact ⟨⟨h₁, h₂⟩, h₁ ▸ h₂ ▸ h⟩
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    exact ⟨h₁ ▸ h₂ ▸ h, h₁, h₂⟩

theorem sum_card_mul_centCard :
    ∑ p : G × G, Fintype.card G * centCard p.1 =
      Fintype.card G ^ 3 * Nat.card (ConjClasses G) := by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, smul_eq_mul]
  rw [← mul_sum, ← mul_sum, sum_centCard]
  ring

/-- **Averaged over the uniform witness, with any guesser `f (u, v)`** (which may also depend on
`w` and on the letters outside `a, b, c, d`, all fixed here): the guess of `v⁰` is right on at
most `|G|³ k(G)` of the `|G|⁴` outer quadruples. -/
theorem card_guess_le (w : G) (f : G → G → G) :
    #{x : G × G × G × G | symb x = f (x.1 * w * x.2.1) (x.2.2.1 * w * x.2.2.2)} ≤
      Fintype.card G ^ 3 * Nat.card (ConjClasses G) := by
  rw [card_guess_eq, ← sum_card_mul_centCard]
  refine sum_le_sum fun p _ => ?_
  rw [card_symb]
  split_ifs <;> simp

/-- The guesser `u⁻¹ v` attains `|G|³ k(G)`. -/
theorem card_guess_inv_mul (w : G) :
    #{x : G × G × G × G |
        symb x = (x.1 * w * x.2.1)⁻¹ * (x.2.2.1 * w * x.2.2.2)} =
      Fintype.card G ^ 3 * Nat.card (ConjClasses G) := by
  rw [card_guess_eq (f := fun u v => u⁻¹ * v), ← sum_card_mul_centCard]
  refine sum_congr rfl fun p _ => ?_
  rw [card_symb]
  split_ifs with h
  · rfl
  · exact absurd (by simpa using IsConj.refl p.1⁻¹) h

omit [Group G] [DecidableEq G] in
theorem card_quad : Fintype.card (G × G × G × G) = Fintype.card G ^ 4 := by
  simp only [Fintype.card_prod]
  ring

/-- **The optimal average success is `k(G)/|G|`** (upper bound, any guesser). -/
theorem prob_guess_le (w : G) (f : G → G → G) :
    (#{x : G × G × G × G | symb x = f (x.1 * w * x.2.1) (x.2.2.1 * w * x.2.2.2)} : ℚ) /
        Fintype.card (G × G × G × G) ≤ Nat.card (ConjClasses G) / Fintype.card G := by
  have hG : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [card_quad, Nat.cast_pow, div_le_div_iff₀ (pow_pos hG 4) hG]
  have h := card_guess_le w f
  have h' : (#{x : G × G × G × G | symb x = f (x.1 * w * x.2.1) (x.2.2.1 * w * x.2.2.2)} : ℚ)
      ≤ (Fintype.card G : ℚ) ^ 3 * Nat.card (ConjClasses G) := by exact_mod_cast h
  calc _ ≤ (Fintype.card G : ℚ) ^ 3 * Nat.card (ConjClasses G) * Fintype.card G := by
        gcongr
    _ = _ := by ring

/-- **The optimal average success is `k(G)/|G|`** (attained by `u⁻¹ v`). -/
theorem prob_guess_inv_mul (w : G) :
    (#{x : G × G × G × G |
        symb x = (x.1 * w * x.2.1)⁻¹ * (x.2.2.1 * w * x.2.2.2)} : ℚ) /
        Fintype.card (G × G × G × G) = Nat.card (ConjClasses G) / Fintype.card G := by
  have hG : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [card_quad, card_guess_inv_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    div_eq_div_iff (pow_pos hG 4).ne' hG.ne']
  ring

/-- The commuting pairs: `#{(g, h) | g h = h g} = k(G) |G|`. -/
theorem card_commuting :
    #{p : G × G | p.1 * p.2 = p.2 * p.1} = Nat.card (ConjClasses G) * Fintype.card G := by
  classical
  rw [← Nat.card_eq_fintype_card, ← card_comm_eq_card_conjClasses_mul_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext p
  simp [commute_iff_eq]

end Count

section Instances

open WordGauge

/-- `|A₅| = 60`. -/
theorem card_A5 : Fintype.card A5 = 60 := by
  decide +kernel

/-- `300` commuting pairs in `A₅`. -/
theorem card_commuting_A5 : #{p : A5 × A5 | p.1 * p.2 = p.2 * p.1} = 300 := by
  decide +kernel

/-- **`A₅` has `5` conjugacy classes.** -/
theorem card_conjClasses_A5 : Nat.card (ConjClasses A5) = 5 := by
  have h := card_commuting (G := A5)
  rw [card_commuting_A5, card_A5] at h
  omega

/-- **For `A₅` the average best guessing probability is `1/12`.** -/
theorem avg_A5 : (∑ u : A5, (1 : ℚ) / classCard u) / Fintype.card A5 = 1 / 12 := by
  rw [avg_inv_classCard, card_conjClasses_A5, card_A5]
  norm_num

/-- Every `u ≠ 1` of `A₅` commutes with at most `5` elements. -/
theorem centCard_A5_le : ∀ u : A5, u ≠ 1 → centCard u ≤ 5 := by
  decide +kernel

/-- **Every non-central `u ∈ A₅` has `|Cl(u)| ≥ 12`.** -/
theorem classCard_A5_ge {u : A5} (hu : u ≠ 1) : 12 ≤ classCard u := by
  have h := classCard_mul_centCard u
  have h' := centCard_A5_le u hu
  rw [card_A5] at h
  nlinarith

/-- **The centre of `A₅` is trivial.** -/
theorem card_center_A5 : Nat.card (Subgroup.center A5) = 1 := by
  rw [Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  intro u hu
  by_contra hne
  have h : centCard u = 60 := by
    rw [centCard, filter_true_of_mem fun g _ => Subgroup.mem_center_iff.mp hu g, card_univ,
      card_A5]
  have := centCard_A5_le u hne
  omega

/-- `59` elements of `A₅` are not central. -/
theorem card_noncentral_A5 : #{u : A5 | u ≠ 1} = 59 := by
  decide +kernel

/-- `A₄`, the even permutations of `{0, 1, 2, 3}`. -/
abbrev A4 := alternatingGroup (Fin 4)

/-- `|A₄| = 12`. -/
theorem card_A4 : Fintype.card A4 = 12 := by
  decide +kernel

/-- `48` commuting pairs in `A₄`. -/
theorem card_commuting_A4 : #{p : A4 × A4 | p.1 * p.2 = p.2 * p.1} = 48 := by
  decide +kernel

/-- `A₄` has `4` conjugacy classes. -/
theorem card_conjClasses_A4 : Nat.card (ConjClasses A4) = 4 := by
  have h := card_commuting (G := A4)
  rw [card_commuting_A4, card_A4] at h
  omega

/-- **For `A₄` the average best guessing probability is `1/3`.** -/
theorem avg_A4 : (∑ u : A4, (1 : ℚ) / classCard u) / Fintype.card A4 = 1 / 3 := by
  rw [avg_inv_classCard, card_conjClasses_A4, card_A4]
  norm_num

/-- In an abelian group every class is a singleton. -/
theorem classCard_comm {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] (x : H) :
    classCard x = 1 := by
  rw [classCard, card_eq_one]
  exact ⟨x, by ext y; simp [isConj_iff_eq, eq_comm]⟩

/-- **For an abelian group the average best guessing probability is `1`.** -/
theorem avg_comm {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] :
    (∑ u : H, (1 : ℚ) / classCard u) / Fintype.card H = 1 := by
  have hH : (0 : ℚ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  simp only [classCard_comm, Nat.cast_one, div_one, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  exact div_self hH.ne'

end Instances

section Orbit

variable {G : Type*} [Group G] {V ι : Type*} {B : ℕ}

/-- A ball: active variables `V`, a root, ordered internal triples indexed by `ι` with the
position of the parent in each, and an oriented interval `(i, j)`, `0 ≤ i, j ≤ B`, on each
variable. -/
structure Ball (V ι : Type*) (B : ℕ) where
  /-- The root (the centre of the ball). -/
  root : V
  /-- The internal triples, as ordered triples `(a, b, c)`. -/
  tri : ι → Fin 3 → V
  /-- The position of the parent in each triple. -/
  par : ι → Fin 3
  /-- The oriented interval carried by each variable. -/
  lab : V → Fin (B + 1) × Fin (B + 1)


/-- The step `x_k = q_k⁻¹ q_{k+1}` of a parameter on the unit interval `(k, k + 1)` (the note's
`x_i = q_{i-1}⁻¹ q_i` with `i = k + 1`). -/
def steps (q : Fin (B + 1) → G) (k : Fin B) : G :=
  (q k.castSucc)⁻¹ * q k.succ

theorem steps_partialProd (x : Fin B → G) : steps (Fin.partialProd x) = x :=
  funext (Fin.partialProd_right_inv x)

theorem partialProd_steps {q : Fin (B + 1) → G} (hq : q 0 = 1) :
    Fin.partialProd (steps q) = q := by
  have h := Fin.partialProd_left_inv q
  rwa [hq, one_smul] at h

/-- **The steps are free coordinates**: `q ↦ (x_k)_k` is a bijection from the parameters with
`q_0 = 1` onto `G^B`, inverted by the prefix products. -/
def stepsEquiv : {q : Fin (B + 1) → G // q 0 = 1} ≃ (Fin B → G) where
  toFun q := steps q.1
  invFun x := ⟨Fin.partialProd x, Fin.partialProd_zero x⟩
  left_inv q := Subtype.ext (partialProd_steps q.2)
  right_inv x := steps_partialProd x

/-- `orient b x` is `x` if `b` and `x⁻¹` otherwise. -/
def orient (b : Bool) (x : G) : G :=
  if b then x else x⁻¹

theorem orient_orient (b : Bool) (x : G) : orient b (orient b x) = x := by
  cases b <;> simp [orient]

namespace Ball

variable (Bl : Ball V ι B)

/-- Each triple is a closed oriented triangle: read in the order of the triple, each interval
ends where the next one starts. -/
def Chain : Prop :=
  ∀ t (m : Fin 3), (Bl.lab (Bl.tri t m)).2 = (Bl.lab (Bl.tri t (m + 1))).1

/-- The midpoint `⌊(i + j)/2⌋`. -/
def mid (i j : Fin (B + 1)) : Fin (B + 1) :=
  ⟨(i.val + j.val) / 2, by omega⟩

/-- The labelling rule: if the parent of a triple carries `(i, j)`, the two children, in the
cyclic order of the triple from the parent, carry `(j, k)` and `(k, i)`, `k` the midpoint. -/
def Rule : Prop :=
  ∀ t, Bl.lab (Bl.tri t (Bl.par t + 1)) =
      ((Bl.lab (Bl.tri t (Bl.par t))).2,
        mid (Bl.lab (Bl.tri t (Bl.par t))).1 (Bl.lab (Bl.tri t (Bl.par t))).2) ∧
    Bl.lab (Bl.tri t (Bl.par t + 2)) =
      (mid (Bl.lab (Bl.tri t (Bl.par t))).1 (Bl.lab (Bl.tri t (Bl.par t))).2,
        (Bl.lab (Bl.tri t (Bl.par t))).1)

/-- **The rule gives closed oriented triangles**, whatever the parent's position. -/
theorem chain_of_rule (h : Bl.Rule) : Bl.Chain := by
  intro t m
  obtain ⟨h₁, h₂⟩ := h t
  generalize Bl.par t = p at h₁ h₂
  fin_cases p <;> fin_cases m <;> simp_all


/-- Every unit interval `(k, k + 1)`, `k < B`, is carried by some variable, in either
direction. -/
def Covers : Prop :=
  ∀ k : Fin B, ∃ v, Bl.lab v = (k.castSucc, k.succ) ∨ Bl.lab v = (k.succ, k.castSucc)

/-- `v` is the parent of some triple. -/
def IsParent (v : V) : Prop := ∃ t, Bl.tri t (Bl.par t) = v

/-- The leaves (the variables that are the parent of no triple) carry intervals of length at
most `1`. -/
def LeavesUnit : Prop :=
  ∀ v, ¬ Bl.IsParent v → (Bl.lab v).1.val ≤ (Bl.lab v).2.val + 1 ∧
    (Bl.lab v).2.val ≤ (Bl.lab v).1.val + 1

/-- Under the rule, every unit interval inside the interval of `v` is carried by a variable
(induction on the length). -/
theorem covers_below (hr : Bl.Rule) (hl : Bl.LeavesUnit) :
    ∀ n, ∀ v, max (Bl.lab v).1.val (Bl.lab v).2.val - min (Bl.lab v).1.val (Bl.lab v).2.val
      ≤ n → ∀ k : Fin B, min (Bl.lab v).1.val (Bl.lab v).2.val ≤ k.val →
        k.val + 1 ≤ max (Bl.lab v).1.val (Bl.lab v).2.val →
        ∃ w, Bl.lab w = (k.castSucc, k.succ) ∨ Bl.lab w = (k.succ, k.castSucc) := by
  intro n
  induction n with
  | zero =>
    intro v hv k h₁ h₂
    omega
  | succ n ih =>
    intro v hv k h₁ h₂
    by_cases hp : Bl.IsParent v
    · obtain ⟨t, rfl⟩ := hp
      obtain ⟨e₁, e₂⟩ := hr t
      have hM : (mid (Bl.lab (Bl.tri t (Bl.par t))).1 (Bl.lab (Bl.tri t (Bl.par t))).2).val =
          ((Bl.lab (Bl.tri t (Bl.par t))).1.val + (Bl.lab (Bl.tri t (Bl.par t))).2.val) / 2 :=
        rfl
      by_cases hshort : max (Bl.lab (Bl.tri t (Bl.par t))).1.val
          (Bl.lab (Bl.tri t (Bl.par t))).2.val - min (Bl.lab (Bl.tri t (Bl.par t))).1.val
          (Bl.lab (Bl.tri t (Bl.par t))).2.val ≤ 1
      · refine ⟨Bl.tri t (Bl.par t), ?_⟩
        rw [Prod.ext_iff, Prod.ext_iff]
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        omega
      · by_cases hk : min (Bl.lab (Bl.tri t (Bl.par t))).1.val
            (mid (Bl.lab (Bl.tri t (Bl.par t))).1 (Bl.lab (Bl.tri t (Bl.par t))).2).val ≤ k.val ∧
          k.val + 1 ≤ max (Bl.lab (Bl.tri t (Bl.par t))).1.val
            (mid (Bl.lab (Bl.tri t (Bl.par t))).1 (Bl.lab (Bl.tri t (Bl.par t))).2).val
        · refine ih (Bl.tri t (Bl.par t + 2)) ?_ k ?_ ?_ <;> rw [e₂] <;> dsimp only <;> omega
        · refine ih (Bl.tri t (Bl.par t + 1)) ?_ k ?_ ?_ <;> rw [e₁] <;> dsimp only <;> omega
    · obtain ⟨h₃, h₄⟩ := hl v hp
      refine ⟨v, ?_⟩
      rw [Prod.ext_iff, Prod.ext_iff]
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega

/-- **The leaves cover every unit interval**: under the rule, with the root carrying `(0, B)`
and leaves of length at most `1`. -/
theorem covers_of_rule (hr : Bl.Rule) (hroot : Bl.lab Bl.root = (0, Fin.last B))
    (hl : Bl.LeavesUnit) : Bl.Covers := by
  intro k
  refine Bl.covers_below hr hl _ Bl.root le_rfl k ?_ ?_ <;> rw [hroot] <;> simp


/-- `(λ, ρ)` are canonical masks of the letters `z`: `z_w = λ_w ρ_w` on every variable,
`λ_root = 1`, and `ρ_a λ_b = ρ_b λ_c = 1` on every ordered triple `(a, b, c)`. -/
def IsCanon (z l r : V → G) : Prop :=
  (∀ v, l v * r v = z v) ∧ l Bl.root = 1 ∧
    ∀ t, r (Bl.tri t 0) * l (Bl.tri t 1) = 1 ∧ r (Bl.tri t 1) * l (Bl.tri t 2) = 1

/-- The public symbol `z_a z_b z_c` of the triple `t = (a, b, c)`. -/
def tprod (z : V → G) (t : ι) : G :=
  z (Bl.tri t 0) * z (Bl.tri t 1) * z (Bl.tri t 2)

/-- The ball hangs from its root as a tree: `up v` is the triple and position at which `v` is a
child (`none` exactly at the root), each non-root variable is a child exactly once, and the rank
`rk` increases from each parent to its two children. -/
structure IsTree (up : V → Option (ι × Fin 3)) (rk : V → ℕ) : Prop where
  up_eq_none : ∀ v, up v = none ↔ v = Bl.root
  up_eq_some : ∀ v t m, up v = some (t, m) ↔ Bl.tri t m = v ∧ m ≠ Bl.par t
  rk_lt : ∀ t m, m ≠ Bl.par t → rk (Bl.tri t (Bl.par t)) < rk (Bl.tri t m)

/-- The ball is a tree (for some `up` and `rk`). -/
def Tree : Prop := ∃ up rk, Bl.IsTree up rk

/-- The prefix products `1, z_a, z_a z_b` of the triple `t`. -/
def pre (z : V → G) (t : ι) : Fin 3 → G :=
  ![1, z (Bl.tri t 0), z (Bl.tri t 0) * z (Bl.tri t 1)]

/-- The left masks by transport from the root: on a child `w` of the triple `t`,
`λ_w = (pre w)⁻¹ (pre parent) λ_parent`, that is `λ_b = z_a⁻¹ λ_a` and `λ_c = z_b⁻¹ λ_b`. -/
def lamT {up : V → Option (ι × Fin 3)} {rk : V → ℕ} (hT : Bl.IsTree up rk) (z : V → G)
    (v : V) : G :=
  match _h : up v with
  | none => 1
  | some (t, m) => (Bl.pre z t m)⁻¹ * Bl.pre z t (Bl.par t) * lamT hT z (Bl.tri t (Bl.par t))
termination_by rk v
decreasing_by
  obtain ⟨h₁, h₂⟩ := (hT.up_eq_some v t m).mp _h
  rw [← h₁]
  exact hT.rk_lt t m h₂

theorem pre_zero (z : V → G) (t : ι) : Bl.pre z t 0 = 1 := rfl

theorem pre_one (z : V → G) (t : ι) : Bl.pre z t 1 = z (Bl.tri t 0) := rfl

theorem pre_two (z : V → G) (t : ι) : Bl.pre z t 2 = z (Bl.tri t 0) * z (Bl.tri t 1) := rfl

variable {Bl}
variable {up : V → Option (ι × Fin 3)} {rk : V → ℕ}

theorem lamT_root (hT : Bl.IsTree up rk) (z : V → G) : Bl.lamT hT z Bl.root = 1 := by
  have h := (hT.up_eq_none Bl.root).mpr rfl
  rw [lamT]
  split
  · rfl
  · next t m hm => rw [h] at hm; cases hm

theorem lamT_tri (hT : Bl.IsTree up rk) (z : V → G) (t : ι) (m : Fin 3) :
    Bl.lamT hT z (Bl.tri t m) =
      (Bl.pre z t m)⁻¹ * Bl.pre z t (Bl.par t) * Bl.lamT hT z (Bl.tri t (Bl.par t)) := by
  by_cases hm : m = Bl.par t
  · rw [hm, inv_mul_cancel, one_mul]
  · have h := (hT.up_eq_some _ t m).mpr ⟨rfl, hm⟩
    rw [lamT]
    split
    · next hn => rw [h] at hn; cases hn
    · next t' m' hs =>
      rw [h] at hs
      cases hs
      rfl

/-- **Existence of canonical masks** on a tree. -/
theorem isCanon_lamT (hT : Bl.IsTree up rk) (z : V → G) :
    Bl.IsCanon z (Bl.lamT hT z) (fun v => (Bl.lamT hT z v)⁻¹ * z v) := by
  refine ⟨fun v => mul_inv_cancel_left _ _, lamT_root hT z, fun t => ⟨?_, ?_⟩⟩ <;> beta_reduce
  · rw [lamT_tri hT z t 0, lamT_tri hT z t 1]
    rw [pre_zero, pre_one]
    group
  · rw [lamT_tri hT z t 1, lamT_tri hT z t 2]
    rw [pre_one, pre_two]
    group

theorem exists_isCanon (hT : Bl.Tree) (z : V → G) : ∃ l r, Bl.IsCanon z l r := by
  obtain ⟨up, rk, hT⟩ := hT
  exact ⟨_, _, isCanon_lamT hT z⟩

/-- On one triple, the masks at one position determine the masks at the other two
(`λ_b = z_a⁻¹ λ_a`, `λ_c = z_b⁻¹ λ_b`, read in either direction). -/
theorem tri_mask_eq {Z L R L' R' : Fin 3 → G} (h : ∀ k, L k * R k = Z k)
    (h' : ∀ k, L' k * R' k = Z k) (h₀ : R 0 * L 1 = 1) (h₁ : R 1 * L 2 = 1)
    (h₀' : R' 0 * L' 1 = 1) (h₁' : R' 1 * L' 2 = 1) {p : Fin 3} (hp : L p = L' p)
    (k : Fin 3) : L k = L' k := by
  have e₁ : L 1 = (Z 0)⁻¹ * L 0 := by
    rw [eq_inv_of_mul_eq_one_right h₀, eq_inv_mul_of_mul_eq (h 0)]
    group
  have e₂ : L 2 = (Z 1)⁻¹ * L 1 := by
    rw [eq_inv_of_mul_eq_one_right h₁, eq_inv_mul_of_mul_eq (h 1)]
    group
  have e₁' : L' 1 = (Z 0)⁻¹ * L' 0 := by
    rw [eq_inv_of_mul_eq_one_right h₀', eq_inv_mul_of_mul_eq (h' 0)]
    group
  have e₂' : L' 2 = (Z 1)⁻¹ * L' 1 := by
    rw [eq_inv_of_mul_eq_one_right h₁', eq_inv_mul_of_mul_eq (h' 1)]
    group
  have h0 : L 0 = L' 0 := by
    fin_cases p
    · exact hp
    · exact mul_left_cancel (e₁.symm.trans (hp.trans e₁'))
    · have h1 : L 1 = L' 1 := mul_left_cancel (e₂.symm.trans (hp.trans e₂'))
      exact mul_left_cancel (e₁.symm.trans (h1.trans e₁'))
  fin_cases k
  · exact h0
  · show L 1 = L' 1
    rw [e₁, e₁', h0]
  · show L 2 = L' 2
    rw [e₂, e₂', e₁, e₁', h0]

/-- **Uniqueness of canonical masks** on a tree. -/
theorem isCanon_unique (hT : Bl.IsTree up rk) {z l r l' r' : V → G} (h : Bl.IsCanon z l r)
    (h' : Bl.IsCanon z l' r') : l = l' ∧ r = r' := by
  have key : ∀ n, ∀ v, rk v = n → l v = l' v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      cases hu : up v with
      | none => rw [(hT.up_eq_none v).mp hu, h.2.1, h'.2.1]
      | some tm =>
        obtain ⟨t, m⟩ := tm
        obtain ⟨rfl, hm⟩ := (hT.up_eq_some v t m).mp hu
        have hp : l (Bl.tri t (Bl.par t)) = l' (Bl.tri t (Bl.par t)) :=
          ih _ (hv ▸ hT.rk_lt t m hm) _ rfl
        exact tri_mask_eq (Z := fun k => z (Bl.tri t k)) (L := fun k => l (Bl.tri t k))
          (R := fun k => r (Bl.tri t k)) (L' := fun k => l' (Bl.tri t k))
          (R' := fun k => r' (Bl.tri t k)) (fun k => h.1 _) (fun k => h'.1 _) (h.2.2 t).1
          (h.2.2 t).2 (h'.2.2 t).1 (h'.2.2 t).2 hp m
  have hl : l = l' := funext fun v => key _ v rfl
  refine ⟨hl, funext fun v => ?_⟩
  rw [eq_inv_mul_of_mul_eq (h.1 v), eq_inv_mul_of_mul_eq (h'.1 v), hl]


variable (Bl) in
/-- The action with given masks: `T_q(z)_w = λ_w q_i⁻¹ q_j ρ_w` at `w` carrying `(i, j)`. -/
def act (q : Fin (B + 1) → G) (l r : V → G) (v : V) : G :=
  l v * (q (Bl.lab v).1)⁻¹ * q (Bl.lab v).2 * r v

theorem chain_zero (hc : Bl.Chain) (t : ι) :
    (Bl.lab (Bl.tri t 0)).2 = (Bl.lab (Bl.tri t 1)).1 :=
  hc t 0

theorem chain_one (hc : Bl.Chain) (t : ι) :
    (Bl.lab (Bl.tri t 1)).2 = (Bl.lab (Bl.tri t 2)).1 :=
  hc t 1

theorem chain_two (hc : Bl.Chain) (t : ι) :
    (Bl.lab (Bl.tri t 2)).2 = (Bl.lab (Bl.tri t 0)).1 :=
  hc t 2

/-- **Each internal public symbol is unchanged** (closed oriented triangle). -/
theorem tprod_act (hc : Bl.Chain) {z l r : V → G} (h : Bl.IsCanon z l r)
    (q : Fin (B + 1) → G) (t : ι) : Bl.tprod (Bl.act q l r) t = Bl.tprod z t := by
  obtain ⟨hz, -, ht⟩ := h
  obtain ⟨h₀, h₁⟩ := ht t
  simp only [tprod, act]
  rw [← hz (Bl.tri t 0), ← hz (Bl.tri t 1), ← hz (Bl.tri t 2), chain_zero hc, chain_one hc,
    chain_two hc,
    eq_inv_of_mul_eq_one_left h₀, eq_inv_of_mul_eq_one_left h₁]
  group

/-- **The new canonical masks** are `λ_w q_i⁻¹` and `q_j ρ_w`. -/
theorem isCanon_act (hc : Bl.Chain) (hroot : (Bl.lab Bl.root).1 = 0) {q : Fin (B + 1) → G}
    (hq : q 0 = 1) {z l r : V → G} (h : Bl.IsCanon z l r) :
    Bl.IsCanon (Bl.act q l r) (fun v => l v * (q (Bl.lab v).1)⁻¹)
      (fun v => q (Bl.lab v).2 * r v) := by
  obtain ⟨-, hl, ht⟩ := h
  refine ⟨fun v => by simp only [act, mul_assoc], by simp [hroot, hq, hl], fun t => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [chain_zero hc]
    calc q (Bl.lab (Bl.tri t 1)).1 * r (Bl.tri t 0) * (l (Bl.tri t 1) *
        (q (Bl.lab (Bl.tri t 1)).1)⁻¹) = q (Bl.lab (Bl.tri t 1)).1 *
          (r (Bl.tri t 0) * l (Bl.tri t 1)) * (q (Bl.lab (Bl.tri t 1)).1)⁻¹ := by group
      _ = 1 := by rw [(ht t).1]; group
  · beta_reduce
    rw [chain_one hc]
    calc q (Bl.lab (Bl.tri t 2)).1 * r (Bl.tri t 1) * (l (Bl.tri t 2) *
        (q (Bl.lab (Bl.tri t 2)).1)⁻¹) = q (Bl.lab (Bl.tri t 2)).1 *
          (r (Bl.tri t 1) * l (Bl.tri t 2)) * (q (Bl.lab (Bl.tri t 2)).1)⁻¹ := by group
      _ = 1 := by rw [(ht t).2]; group

/-- **Composition with given masks**: if `(λ', ρ')` are canonical masks of `T_q z`, then
`T_s (T_q z) = T_{s q} z`. -/
theorem act_act (hT : Bl.IsTree up rk) (hc : Bl.Chain) (hroot : (Bl.lab Bl.root).1 = 0)
    {q : Fin (B + 1) → G} (hq : q 0 = 1) {z l r l' r' : V → G} (h : Bl.IsCanon z l r)
    (h' : Bl.IsCanon (Bl.act q l r) l' r') (s : Fin (B + 1) → G) :
    Bl.act s l' r' = Bl.act (s * q) l r := by
  obtain ⟨rfl, rfl⟩ := isCanon_unique hT h' (isCanon_act hc hroot hq h)
  funext v
  simp only [act, Pi.mul_apply]
  group

/-- A fixed point of `T_q` forces `q_i = q_j` at every variable carrying `(i, j)`. -/
theorem q_eq_of_act {q : Fin (B + 1) → G} {l r : V → G} {v : V}
    (h : Bl.act q l r v = l v * r v) : q (Bl.lab v).1 = q (Bl.lab v).2 := by
  have e : (q (Bl.lab v).1)⁻¹ * q (Bl.lab v).2 = 1 :=
    calc (q (Bl.lab v).1)⁻¹ * q (Bl.lab v).2 = (l v)⁻¹ * Bl.act q l r v * (r v)⁻¹ := by
          simp only [act]; group
      _ = 1 := by rw [h]; group
  exact (inv_mul_eq_one.mp e)

/-- A parameter with `q_k = q_{k+1}` for every `k < B` and `q_0 = 1` is trivial. -/
theorem eq_one_of_steps {q : Fin (B + 1) → G} (hq : q 0 = 1)
    (h : ∀ k : Fin B, q k.castSucc = q k.succ) : q = 1 := by
  funext k
  induction k using Fin.induction with
  | zero => exact hq
  | succ k ih => exact (h k).symm.trans ih

/-- **The action is free**: if the leaves cover every unit interval, `T_q z = z` and `q_0 = 1`
force `q = 1`. -/
theorem act_eq_self (hcov : Bl.Covers) {q : Fin (B + 1) → G} (hq : q 0 = 1) {l r : V → G}
    (h : Bl.act q l r = fun v => l v * r v) : q = 1 := by
  refine eq_one_of_steps hq fun k => ?_
  obtain ⟨v, hv | hv⟩ := hcov k
  · have := q_eq_of_act (congrFun h v)
    rwa [hv] at this
  · have := q_eq_of_act (congrFun h v)
    rw [hv] at this
    exact this.symm

variable (Bl) in
open Classical in
/-- The canonical masks of `z` (unique on a tree; `(1, z)` if there are none). -/
noncomputable def canon (z : V → G) : (V → G) × (V → G) :=
  if h : ∃ p : (V → G) × (V → G), Bl.IsCanon z p.1 p.2 then h.choose else (1, z)

theorem isCanon_canon (hT : Bl.Tree) (z : V → G) :
    Bl.IsCanon z (Bl.canon z).1 (Bl.canon z).2 := by
  have h : ∃ p : (V → G) × (V → G), Bl.IsCanon z p.1 p.2 := by
    obtain ⟨l, r, h⟩ := exists_isCanon hT z
    exact ⟨(l, r), h⟩
  unfold canon
  split_ifs
  exact h.choose_spec

variable (Bl) in
/-- **The orbit action** `T_q(z)_w = λ_w q_i⁻¹ q_j ρ_w`, with the canonical masks of `z`. -/
noncomputable def T (q : Fin (B + 1) → G) (z : V → G) : V → G :=
  Bl.act q (Bl.canon z).1 (Bl.canon z).2

theorem canon_eq (hT : Bl.Tree) {z l r : V → G} (h : Bl.IsCanon z l r) :
    Bl.canon z = (l, r) := by
  obtain ⟨up, rk, hT'⟩ := hT
  obtain ⟨h₁, h₂⟩ := isCanon_unique hT' (isCanon_canon ⟨up, rk, hT'⟩ z) h
  exact Prod.ext h₁ h₂

/-- The canonical masks of `T_q z`. -/
theorem canon_T (hT : Bl.Tree) (hc : Bl.Chain) (hroot : (Bl.lab Bl.root).1 = 0)
    {q : Fin (B + 1) → G} (hq : q 0 = 1) (z : V → G) :
    Bl.canon (Bl.T q z) = (fun v => (Bl.canon z).1 v * (q (Bl.lab v).1)⁻¹,
      fun v => q (Bl.lab v).2 * (Bl.canon z).2 v) :=
  canon_eq hT (isCanon_act hc hroot hq (isCanon_canon hT z))

/-- **Internal public symbols are invariant** under `T_q`. -/
theorem tprod_T (hT : Bl.Tree) (hc : Bl.Chain) (q : Fin (B + 1) → G) (z : V → G) (t : ι) :
    Bl.tprod (Bl.T q z) t = Bl.tprod z t :=
  tprod_act hc (isCanon_canon hT z) q t

/-- `T_1 z = z`. -/
theorem T_one (hT : Bl.Tree) (z : V → G) : Bl.T 1 z = z := by
  funext v
  simp only [T, act, Pi.one_apply, inv_one, mul_one]
  exact (isCanon_canon hT z).1 v

/-- **`T_s (T_q z) = T_{s q} z`**, with the coordinatewise product `(s q)_i = s_i q_i`. -/
theorem T_T (hT : Bl.Tree) (hc : Bl.Chain) (hroot : (Bl.lab Bl.root).1 = 0)
    {q : Fin (B + 1) → G} (hq : q 0 = 1) (s : Fin (B + 1) → G) (z : V → G) :
    Bl.T s (Bl.T q z) = Bl.T (s * q) z := by
  rw [T, canon_T hT hc hroot hq z]
  funext v
  simp only [T, act, Pi.mul_apply]
  group

/-- **The action is free**: `T_q z = z` with `q_0 = 1` forces `q = 1`. -/
theorem T_eq_self (hT : Bl.Tree) (hcov : Bl.Covers) {q : Fin (B + 1) → G} (hq : q 0 = 1)
    {z : V → G} (h : Bl.T q z = z) : q = 1 := by
  refine act_eq_self hcov hq (h.trans ?_)
  funext v
  exact ((isCanon_canon hT z).1 v).symm

/-- `q ↦ T_q z` is injective on the parameters with `q_0 = 1`. -/
theorem T_injective (hT : Bl.Tree) (hc : Bl.Chain) (hroot : (Bl.lab Bl.root).1 = 0)
    (hcov : Bl.Covers) {q q' : Fin (B + 1) → G} (hq : q 0 = 1) (hq' : q' 0 = 1) {z : V → G}
    (h : Bl.T q z = Bl.T q' z) : q = q' := by
  have e : Bl.T (q'⁻¹ * q) z = z := by
    rw [← T_T hT hc hroot hq, h, T_T hT hc hroot hq', inv_mul_cancel, T_one hT]
  have := T_eq_self hT hcov (by simp [hq, hq']) e
  exact (inv_mul_eq_one.mp this).symm


/-- The standing hypotheses on the ball: a tree, closed oriented triangles, and the root
interval starting at `0`. -/
structure Good : Prop where
  tree : Bl.Tree
  chain : Bl.Chain
  root_lab : (Bl.lab Bl.root).1 = 0

/-- The pivot at a leaf carrying `(k, k + 1)`: a line `L z_w R` with fixed outer parts takes the
value `L λ_w x_k ρ_w R` on the orbit. -/
theorem pivot_up {w : V} {k : Fin B} (hw : Bl.lab w = (k.castSucc, k.succ))
    (q : Fin (B + 1) → G) (l r : V → G) (L R : G) :
    L * Bl.act q l r w * R = L * l w * steps q k * (r w * R) := by
  simp only [act, hw, steps]
  group

/-- The pivot at a leaf carrying `(k + 1, k)`: the value is `L λ_w x_k⁻¹ ρ_w R`. -/
theorem pivot_down {w : V} {k : Fin B} (hw : Bl.lab w = (k.succ, k.castSucc))
    (q : Fin (B + 1) → G) (l r : V → G) (L R : G) :
    L * Bl.act q l r w * R = L * l w * (steps q k)⁻¹ * (r w * R) := by
  simp only [act, hw, steps]
  group

variable (Bl) in
/-- A choice of pivots: for each unit interval `k`, a leaf `leaf k` carrying it in either
direction, and a boundary line through that leaf, meeting no other active variable, whose value
is `left k · z_(leaf k) · right k`; `left k` and `right k` are products of outer letters, which
the action does not move. -/
structure Pivots (G : Type*) where
  /-- The leaf chosen for the unit interval `k`. -/
  leaf : Fin B → V
  /-- The product of the outer letters before the leaf on the pivot line. -/
  left : Fin B → G
  /-- The product of the outer letters after the leaf on the pivot line. -/
  right : Fin B → G
  leaf_lab : ∀ k, Bl.lab (leaf k) = (k.castSucc, k.succ) ∨ Bl.lab (leaf k) = (k.succ, k.castSucc)

namespace Pivots

variable (P : Bl.Pivots G)

/-- The pivot values `left k · y_(leaf k) · right k` of the letters `y`. -/
def val (y : V → G) (k : Fin B) : G :=
  P.left k * y (P.leaf k) * P.right k

omit [Group G] in
/-- The leaves of a pivot choice cover every unit interval. -/
theorem covers (P : Bl.Pivots G) : Bl.Covers :=
  fun k => ⟨P.leaf k, P.leaf_lab k⟩

/-- Whether the leaf of `k` carries `(k, k + 1)` (otherwise `(k + 1, k)`). -/
def dir (k : Fin B) : Bool :=
  decide (Bl.lab (P.leaf k) = (k.castSucc, k.succ))

/-- **The pivot on an anchored orbit**: `val (T_q z)_k = L_k x_k^{±1} R_k` with
`L_k = left k · λ_(leaf k)` and `R_k = ρ_(leaf k) · right k` fixed by the anchor. -/
theorem val_act (q : Fin (B + 1) → G) (l r : V → G) (k : Fin B) :
    P.val (Bl.act q l r) k =
      P.left k * l (P.leaf k) * orient (P.dir k) (steps q k) * (r (P.leaf k) * P.right k) := by
  rcases P.leaf_lab k with hw | hw
  · have hd : P.dir k = true := by simp [dir, hw]
    rw [val, pivot_up hw, hd]
    rfl
  · have hne : (k.succ, k.castSucc) ≠ (k.castSucc, k.succ) := by
      simp [Prod.ext_iff, Fin.ext_iff]
    have hd : P.dir k = false := by simp [dir, hw, hne]
    rw [val, pivot_down hw, hd, orient]
    rfl

/-- The parameter for which the pivots of `T_q z` take the values `p`: the prefix products of
`x_k = (L_k⁻¹ p_k R_k⁻¹)^{±1}`. -/
noncomputable def param (z : V → G) (p : Fin B → G) : Fin (B + 1) → G :=
  Fin.partialProd fun k => orient (P.dir k)
    ((P.left k * (Bl.canon z).1 (P.leaf k))⁻¹ * p k * ((Bl.canon z).2 (P.leaf k) * P.right k)⁻¹)

theorem param_zero (z : V → G) (p : Fin B → G) : P.param z p 0 = 1 :=
  Fin.partialProd_zero _

theorem val_T_param (z : V → G) (p : Fin B → G) : P.val (Bl.T (P.param z p) z) = p := by
  funext k
  rw [T, val_act, param, steps_partialProd, orient_orient]
  group

theorem eq_param {z : V → G} {p : Fin B → G} {q : Fin (B + 1) → G} (hq : q 0 = 1)
    (h : P.val (Bl.T q z) = p) : q = P.param z p := by
  rw [← partialProd_steps hq, param]
  congr 1
  funext k
  have e := congrFun h k
  rw [T, val_act] at e
  rw [← e]
  have h' : ∀ a c x : G, a⁻¹ * (a * x * c) * c⁻¹ = x := fun a c x => by group
  rw [h', orient_orient]

/-- **The pivots parametrise the orbit**: for every target vector `p` there is exactly one
normalised parameter `q` with pivots `p` on `T_q z`. -/
theorem existsUnique_param (z : V → G) (p : Fin B → G) :
    ∃! q : Fin (B + 1) → G, q 0 = 1 ∧ P.val (Bl.T q z) = p :=
  ⟨P.param z p, ⟨P.param_zero z p, P.val_T_param z p⟩, fun _ hq => P.eq_param hq.1 hq.2⟩

end Pivots

variable (Bl) in
/-- The orbit of `z`: the `T_q z` with `q_0 = 1`. -/
def orbit (z : V → G) : Set (V → G) :=
  {y | ∃ q : Fin (B + 1) → G, q 0 = 1 ∧ Bl.T q z = y}

theorem mem_orbit_self (hT : Bl.Tree) (z : V → G) : z ∈ Bl.orbit z :=
  ⟨1, rfl, T_one hT z⟩

/-- The orbit does not depend on the anchor. -/
theorem orbit_eq (hG : Bl.Good) {y z : V → G} (hy : y ∈ Bl.orbit z) :
    Bl.orbit y = Bl.orbit z := by
  obtain ⟨s, hs, rfl⟩ := hy
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q * s, by simp [hq, hs], (T_T hG.tree hG.chain hG.root_lab hs q z).symm⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q * s⁻¹, by simp [hq, hs], ?_⟩
    rw [T_T hG.tree hG.chain hG.root_lab hs, inv_mul_cancel_right]

namespace Pivots

variable (P : Bl.Pivots G)

/-- Two letters of one orbit with the same pivots are equal. -/
theorem eq_of_val {z y y' : V → G} (hy : y ∈ Bl.orbit z)
    (hy' : y' ∈ Bl.orbit z) (h : P.val y = P.val y') : y = y' := by
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨q', hq', rfl⟩ := hy'
  rw [P.eq_param hq rfl, P.eq_param hq' h.symm]

/-- **The pivot vector is a bijection from the orbit onto `G^B`.** -/
noncomputable def orbitEquiv (P : Bl.Pivots G) (z : V → G) :
    Bl.orbit z ≃ (Fin B → G) where
  toFun y := P.val y.1
  invFun p := ⟨Bl.T (P.param z p) z, P.param z p, P.param_zero z p, rfl⟩
  left_inv y := Subtype.ext (P.eq_of_val ⟨_, P.param_zero z _, rfl⟩ y.2
    (P.val_T_param z _))
  right_inv p := P.val_T_param z p

/-- **Each orbit has `|G|^B` elements.** -/
theorem card_orbit (P : Bl.Pivots G) (z : V → G) :
    Nat.card (Bl.orbit z) = Nat.card G ^ B := by
  rw [Nat.card_congr (P.orbitEquiv z), Nat.card_fun, Nat.card_eq_fintype_card (α := Fin B),
    Fintype.card_fin]

/-- The normal representative `z⁰`: the element of the orbit with all pivots equal to `1`. -/
noncomputable def normRep (z : V → G) : V → G :=
  Bl.T (P.param z 1) z

theorem normRep_mem (z : V → G) : P.normRep z ∈ Bl.orbit z :=
  ⟨_, P.param_zero z 1, rfl⟩

theorem val_normRep (z : V → G) : P.val (P.normRep z) = 1 :=
  P.val_T_param z 1

/-- **Exactly one representative of each orbit has all its pivots equal to `1`.** -/
theorem existsUnique_normal (z : V → G) :
    ∃! y, y ∈ Bl.orbit z ∧ P.val y = 1 :=
  ⟨P.normRep z, ⟨P.normRep_mem z, P.val_normRep z⟩,
    fun _ hy => P.eq_of_val hy.1 (P.normRep_mem z) (hy.2.trans (P.val_normRep z).symm)⟩

/-- The normal representative depends only on the orbit. -/
theorem normRep_eq (hG : Bl.Good) {y z : V → G} (hy : y ∈ Bl.orbit z) :
    P.normRep y = P.normRep z := by
  refine P.eq_of_val (z := z) ?_ (P.normRep_mem z) ((P.val_normRep y).trans
    (P.val_normRep z).symm)
  rw [← orbit_eq hG hy]
  exact P.normRep_mem y

/-- **The orbit decomposition**: `z ↦ (z⁰, pivots of z)` is a bijection from all letter vectors
onto the normal representatives times `G^B`; under uniform letters, the pivot vector is uniform
and independent of the orbit. -/
noncomputable def decompose (hG : Bl.Good) :
    (V → G) ≃ {y : V → G // P.val y = 1} × (Fin B → G) where
  toFun z := (⟨P.normRep z, P.val_normRep z⟩, P.val z)
  invFun yp := Bl.T (P.param yp.1.1 yp.2) yp.1.1
  left_inv z := by
    have hz : z ∈ Bl.orbit (P.normRep z) := by
      rw [orbit_eq hG (P.normRep_mem z)]
      exact mem_orbit_self hG.tree z
    exact P.eq_of_val ⟨_, P.param_zero _ _, rfl⟩ hz (P.val_T_param _ _)
  right_inv yp := by
    obtain ⟨⟨y, hy⟩, p⟩ := yp
    have hm : Bl.T (P.param y p) y ∈ Bl.orbit y := ⟨_, P.param_zero y p, rfl⟩
    refine Prod.ext (Subtype.ext ?_) (P.val_T_param y p)
    exact P.eq_of_val (z := y) (by rw [← orbit_eq hG hm]; exact P.normRep_mem _)
      (mem_orbit_self hG.tree y) ((P.val_normRep _).trans hy.symm)

/-- **Counting**: `|G|^|V| = (number of orbits) · |G|^B`. -/
theorem card_decompose (hG : Bl.Good) :
    Nat.card (V → G) = Nat.card {y : V → G // P.val y = 1} * Nat.card G ^ B := by
  rw [Nat.card_congr (P.decompose hG), Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card
    (α := Fin B), Fintype.card_fin]

end Pivots

end Ball


section DepthOne

/-- The depth-one ball with the parent at position `p`: variables `Fin 3`, the single triple
`(0, 1, 2)`, root `p`, `B = 2`; the root carries `(0, 2)` and the two children, in the cyclic
order of the triple from the parent, carry `(2, 1)` and `(1, 0)`. -/
def depthOne (p : Fin 3) : Ball (Fin 3) Unit 2 where
  root := p
  tri _ := id
  par _ := p
  lab v := if v = p then (0, 2) else if v = p + 1 then (2, 1) else (1, 0)

/-- The parent triple of a child of the depth-one ball. -/
def upOne (p v : Fin 3) : Option (Unit × Fin 3) :=
  if v = p then none else some ((), v)

/-- The rank in the depth-one ball. -/
def rkOne (p v : Fin 3) : ℕ :=
  if v = p then 0 else 1

theorem depthOne_isTree (p : Fin 3) : (depthOne p).IsTree (upOne p) (rkOne p) where
  up_eq_none := by revert p; decide
  up_eq_some := by revert p; decide
  rk_lt := by revert p; decide

/-- The depth-one ball follows the labelling rule, for each of the three parent positions. -/
theorem depthOne_rule (p : Fin 3) : (depthOne p).Rule := by
  revert p
  unfold Ball.Rule
  decide

theorem depthOne_good (p : Fin 3) : (depthOne p).Good :=
  ⟨⟨_, _, depthOne_isTree p⟩, (depthOne p).chain_of_rule (depthOne_rule p), by revert p; decide⟩

theorem depthOne_covers (p : Fin 3) : (depthOne p).Covers :=
  (depthOne p).covers_of_rule (depthOne_rule p) (by revert p; decide)
    (by revert p; unfold Ball.LeavesUnit Ball.IsParent; decide)

variable {G : Type*} [Group G]

/-- **Depth one, any parent position**: the two internal raccords and the closed triangle give
`T_s (T_q z) = T_{s q} z`, the internal symbol is invariant, and the action is free. -/
theorem depthOne_action (p : Fin 3) {q : Fin 3 → G} (hq : q 0 = 1) (s : Fin 3 → G)
    (z : Fin 3 → G) :
    (depthOne p).T s ((depthOne p).T q z) = (depthOne p).T (s * q) z ∧
      (depthOne p).tprod ((depthOne p).T q z) () = (depthOne p).tprod z () ∧
      ((depthOne p).T q z = z → q = 1) := by
  have hG := depthOne_good p
  exact ⟨Ball.T_T hG.tree hG.chain hG.root_lab hq s z,
    Ball.tprod_T hG.tree hG.chain q z (),
    Ball.T_eq_self hG.tree (depthOne_covers p) hq⟩

end DepthOne

end Orbit

section Reads

variable {G : Type*} [Group G]

/-- **The latin property**: a crown line `P x Q` with a single unknown letter `x` (the other
letters known) determines it. -/
theorem probe_recover {P Q x y : G} (h : P * x * Q = y) : x = P⁻¹ * y * Q⁻¹ := by
  rw [← h]
  group

theorem probe_injective (P Q : G) : Function.Injective fun x : G => P * x * Q :=
  fun x x' h => by simpa using h

/-- **Knowing `b` is knowing `a`** on the pivot `u = a w b`, `w` known (and likewise `d`, `c` on
the second line). -/
theorem side_iff {w u a b : G} : a * w * b = u ↔ b = w⁻¹ * a⁻¹ * u := by
  constructor
  · rintro rfl
    group
  · rintro rfl
    group

theorem side_iff' {w u a b : G} : a * w * b = u ↔ a = u * b⁻¹ * w⁻¹ := by
  constructor
  · rintro rfl
    group
  · rintro rfl
    group

/-- **While `a` is unknown, `E = c a⁻¹` is uniform**: each value is taken by exactly one `a`. -/
theorem card_E_a [Fintype G] [DecidableEq G] (c E : G) : #{a : G | c * a⁻¹ = E} = 1 := by
  rw [card_eq_one]
  refine ⟨E⁻¹ * c, ?_⟩
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro rfl
    group
  · rintro rfl
    group

/-- **While `c` is unknown, `E = c a⁻¹` is uniform**. -/
theorem card_E_c [Fintype G] [DecidableEq G] (a E : G) : #{c : G | c * a⁻¹ = E} = 1 := by
  rw [card_eq_one]
  refine ⟨E * a, ?_⟩
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro rfl
    group
  · rintro rfl
    group

variable [Fintype G] [DecidableEq G] {s : ℕ}

/-- The normalised symbol `E u⁻¹ E⁻¹ v`, `E = c a⁻¹`, of the hidden pair `p = (a, c)`. -/
def symP (u v : G) (p : G × G) : G :=
  p.2 * p.1⁻¹ * u⁻¹ * (p.2 * p.1⁻¹)⁻¹ * v

/-- The normalised symbol of motif `i`, with hidden pairs `X i = (a_i, c_i)`. -/
def motifSymb (u v : Fin s → G) (X : Fin s → G × G) (i : Fin s) : G :=
  symP (u i) (v i) (X i)

/-- The sides: `(i, false) ↦ a_i` and `(i, true) ↦ c_i`. A crown probe reads one side (a read of
`b_i` or `d_i` is a read of `a_i` or `c_i`, by `side_iff`). -/
def side (X : Fin s → G × G) (q : Fin s × Bool) : G :=
  if q.2 then (X q.1).2 else (X q.1).1

/-- The hidden pairs consistent with the values `y` read on the sides `K`. -/
def cyl (K : Finset (Fin s × Bool)) (y : Fin s × Bool → G) : Finset (Fin s → G × G) :=
  {X | ∀ q ∈ K, side X q = y q}

/-- The factor of a branch that has read `K`: `∏_{i not fully read} 1/|Cl(u_i)|`. -/
def phi (u : Fin s → G) (K : Finset (Fin s × Bool)) : ℚ :=
  ∏ i, if (i, false) ∈ K ∧ (i, true) ∈ K then 1 else 1 / classCard (u i)

/-- The values allowed on one side: the value read, or all of `G`. -/
def sideSet (K : Finset (Fin s × Bool)) (y : Fin s × Bool → G) (q : Fin s × Bool) : Finset G :=
  if q ∈ K then {y q} else univ

omit [Group G] [DecidableEq G] in
theorem mem_sideSet {K : Finset (Fin s × Bool)} {y : Fin s × Bool → G} {q : Fin s × Bool}
    {g : G} : g ∈ sideSet K y q ↔ (q ∈ K → g = y q) := by
  unfold sideSet
  split_ifs with h <;> simp [h]

omit [Group G] in
/-- **The product law on a branch**: the consistent hidden pairs form a product over the motifs,
each factor the product of its two side sets. -/
theorem cyl_eq_piFinset (K : Finset (Fin s × Bool)) (y : Fin s × Bool → G) :
    cyl K y = Fintype.piFinset fun i => sideSet K y (i, false) ×ˢ sideSet K y (i, true) := by
  ext X
  simp only [cyl, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_product,
    mem_sideSet]
  constructor
  · intro h i
    exact ⟨fun hq => h _ hq, fun hq => h _ hq⟩
  · rintro h ⟨i, b⟩ hq
    cases b
    · exact (h i).1 hq
    · exact (h i).2 hq

omit [Group G] [DecidableEq G] in
theorem card_filter_univ_product (C : Finset G) (P : G × G → Prop) [DecidablePred P] :
    #{p ∈ (univ : Finset G) ×ˢ C | P p} = ∑ c ∈ C, #{a : G | P (a, c)} := by
  rw [card_filter, sum_product_right]
  refine sum_congr rfl fun c _ => ?_
  rw [card_filter]

omit [Group G] [DecidableEq G] in
theorem card_filter_product_univ (A : Finset G) (P : G × G → Prop) [DecidablePred P] :
    #{p ∈ A ×ˢ (univ : Finset G) | P p} = ∑ a ∈ A, #{c : G | P (a, c)} := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [card_filter]

/-- **One motif with an unread side**: a guess `t` of its symbol is right on at most a fraction
`1/|Cl(u)|` of the consistent pairs. -/
theorem card_motif_mul_le (u v t : G) {A C : Finset G} (h : A = univ ∨ C = univ) :
    #{p ∈ A ×ˢ C | symP u v p = t} * classCard u ≤ #(A ×ˢ C) := by
  have hle : (if IsConj u⁻¹ (t * v⁻¹) then centCard u else 0) ≤ centCard u := by
    split_ifs <;> simp
  rcases h with rfl | rfl
  · have key : ∀ c, #{a : G | symP u v (a, c) = t} ≤ centCard u := fun c => by
      have e : #{a : G | symP u v (a, c) = t} =
          #{a : G | c * a⁻¹ * u⁻¹ * (c * a⁻¹)⁻¹ * v = t} := rfl
      rw [e, card_symbol_a]
      exact hle
    calc #{p ∈ (univ : Finset G) ×ˢ C | symP u v p = t} * classCard u
        ≤ #C * centCard u * classCard u := by
          refine Nat.mul_le_mul_right _ ?_
          rw [card_filter_univ_product]
          calc _ ≤ ∑ _c ∈ C, centCard u := sum_le_sum fun c _ => key c
            _ = #C * centCard u := by rw [sum_const, smul_eq_mul]
      _ = #((univ : Finset G) ×ˢ C) := by
          rw [card_product, card_univ, mul_assoc, mul_comm (centCard u),
            classCard_mul_centCard, mul_comm]
  · have key : ∀ a, #{c : G | symP u v (a, c) = t} ≤ centCard u := fun a => by
      have e : #{c : G | symP u v (a, c) = t} =
          #{c : G | c * a⁻¹ * u⁻¹ * (c * a⁻¹)⁻¹ * v = t} := rfl
      rw [e, card_symbol_c]
      exact hle
    calc #{p ∈ A ×ˢ (univ : Finset G) | symP u v p = t} * classCard u
        ≤ #A * centCard u * classCard u := by
          refine Nat.mul_le_mul_right _ ?_
          rw [card_filter_product_univ]
          calc _ ≤ ∑ _a ∈ A, centCard u := sum_le_sum fun a _ => key a
            _ = #A * centCard u := by rw [sum_const, smul_eq_mul]
      _ = #(A ×ˢ (univ : Finset G)) := by
          rw [card_product, card_univ, mul_assoc, mul_comm (centCard u),
            classCard_mul_centCard]

/-- The guess `u⁻¹ v` attains the bound on one motif with an unread side. -/
theorem card_motif_inv_mul (u v : G) {A C : Finset G} (h : A = univ ∨ C = univ) :
    #{p ∈ A ×ˢ C | symP u v p = u⁻¹ * v} * classCard u = #(A ×ˢ C) := by
  have hc : (if IsConj u⁻¹ (u⁻¹ * v * v⁻¹) then centCard u else 0) = centCard u := by
    split_ifs with h
    · rfl
    · exact absurd (by simpa using IsConj.refl u⁻¹) h
  rcases h with rfl | rfl
  · have key : ∀ c, #{a : G | symP u v (a, c) = u⁻¹ * v} = centCard u := fun c => by
      have e : #{a : G | symP u v (a, c) = u⁻¹ * v} =
          #{a : G | c * a⁻¹ * u⁻¹ * (c * a⁻¹)⁻¹ * v = u⁻¹ * v} := rfl
      rw [e, card_symbol_a]
      exact hc
    rw [card_filter_univ_product, sum_congr rfl fun c _ => key c, sum_const, smul_eq_mul,
      card_product, card_univ, mul_assoc, mul_comm (centCard u), classCard_mul_centCard,
      mul_comm]
  · have key : ∀ a, #{c : G | symP u v (a, c) = u⁻¹ * v} = centCard u := fun a => by
      have e : #{c : G | symP u v (a, c) = u⁻¹ * v} =
          #{c : G | c * a⁻¹ * u⁻¹ * (c * a⁻¹)⁻¹ * v = u⁻¹ * v} := rfl
      rw [e, card_symbol_c]
      exact hc
    rw [card_filter_product_univ, sum_congr rfl fun a _ => key a, sum_const, smul_eq_mul,
      card_product, card_univ, mul_assoc, mul_comm (centCard u), classCard_mul_centCard]

/-- The success count of a guess `g` on a branch is a product over the motifs. -/
theorem card_filter_cyl (u v : Fin s → G) (K : Finset (Fin s × Bool)) (y : Fin s × Bool → G)
    (g : Fin s → G) :
    #{X ∈ cyl K y | ∀ i, motifSymb u v X i = g i} =
      ∏ i, #{p ∈ sideSet K y (i, false) ×ˢ sideSet K y (i, true) | symP (u i) (v i) p = g i} := by
  have e : {X ∈ cyl K y | ∀ i, motifSymb u v X i = g i} = Fintype.piFinset fun i =>
      {p ∈ sideSet K y (i, false) ×ˢ sideSet K y (i, true) | symP (u i) (v i) p = g i} := by
    ext X
    rw [mem_filter, cyl_eq_piFinset, Fintype.mem_piFinset, Fintype.mem_piFinset]
    simp only [mem_filter, motifSymb]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [e, Fintype.card_piFinset]

omit [Group G] [DecidableEq G] in
theorem sideSet_of_not_full {K : Finset (Fin s × Bool)} (y : Fin s × Bool → G) {i : Fin s}
    (h : ¬ ((i, false) ∈ K ∧ (i, true) ∈ K)) :
    sideSet K y (i, false) = univ ∨ sideSet K y (i, true) = univ := by
  unfold sideSet
  by_cases h₁ : (i, false) ∈ K
  · have h₂ : (i, true) ∉ K := fun h₂ => h ⟨h₁, h₂⟩
    right
    simp [h₂]
  · left
    simp [h₁]

/-- **The leaf bound**: on a branch that has read `K` with values `y`, any guess `g` of all the
normalised symbols is right on at most `|cyl K y| · ∏_{i not fully read} 1/|Cl(u_i)|` of the
consistent hidden pairs. -/
theorem card_cyl_le (u v : Fin s → G) (K : Finset (Fin s × Bool)) (y : Fin s × Bool → G)
    (g : Fin s → G) :
    (#{X ∈ cyl K y | ∀ i, motifSymb u v X i = g i} : ℚ) ≤ #(cyl K y) * phi u K := by
  rw [card_filter_cyl, cyl_eq_piFinset, Fintype.card_piFinset, phi, Nat.cast_prod,
    Nat.cast_prod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
  split_ifs with hfull
  · rw [mul_one]
    exact_mod_cast card_filter_le _ _
  · have hc : (0 : ℚ) < classCard (u i) := by exact_mod_cast classCard_pos _
    rw [mul_one_div, le_div_iff₀ hc]
    exact_mod_cast card_motif_mul_le (u i) (v i) (g i) (sideSet_of_not_full y hfull)

/-- The optimal guess on a branch: the exact symbol of each fully read motif, `u_i⁻¹ v_i` on the
others. -/
def optGuess (u v : Fin s → G) (K : Finset (Fin s × Bool)) (y : Fin s × Bool → G)
    (i : Fin s) : G :=
  if (i, false) ∈ K ∧ (i, true) ∈ K then symP (u i) (v i) (y (i, false), y (i, true))
  else (u i)⁻¹ * v i

/-- **The leaf bound is attained** by `optGuess`. -/
theorem card_cyl_optGuess (u v : Fin s → G) (K : Finset (Fin s × Bool))
    (y : Fin s × Bool → G) :
    (#{X ∈ cyl K y | ∀ i, motifSymb u v X i = optGuess u v K y i} : ℚ) =
      #(cyl K y) * phi u K := by
  rw [card_filter_cyl, cyl_eq_piFinset, Fintype.card_piFinset, phi, Nat.cast_prod,
    Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [optGuess]
  split_ifs with hfull
  · rw [mul_one]
    congr 2
    simp only [sideSet, hfull.1, hfull.2, ↓reduceIte]
    rw [singleton_product_singleton]
    ext p
    simp only [mem_filter, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · have hc : (0 : ℚ) < classCard (u i) := by exact_mod_cast classCard_pos _
    rw [mul_one_div, eq_div_iff hc.ne']
    exact_mod_cast card_motif_inv_mul (u i) (v i) (sideSet_of_not_full y hfull)

omit [Group G] in
theorem cyl_empty (y : Fin s × Bool → G) : cyl ∅ y = univ := by
  ext X
  simp [cyl]

omit [Group G] in
/-- Reading a new side `q` with value `g` restricts the branch to `cyl (K ∪ {q}) (y[q ↦ g])`. -/
theorem filter_cyl_side {K : Finset (Fin s × Bool)} {q : Fin s × Bool} (hq : q ∉ K)
    (y : Fin s × Bool → G) (g : G) :
    {X ∈ cyl K y | side X q = g} = cyl (insert q K) (Function.update y q g) := by
  ext X
  simp only [cyl, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp,
    Function.update_self]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨rfl, fun p hp => ?_⟩
    rw [Function.update_of_ne (fun e : p = q => hq (e ▸ hp))]
    exact h p hp
  · rintro ⟨rfl, h⟩
    refine ⟨fun p hp => ?_, rfl⟩
    have := h p hp
    rwa [Function.update_of_ne (fun e : p = q => hq (e ▸ hp))] at this

omit [Group G] in
/-- The branches of a read of `q` partition the current branch. -/
theorem sum_card_cyl_insert {K : Finset (Fin s × Bool)} {q : Fin s × Bool} (hq : q ∉ K)
    (y : Fin s × Bool → G) :
    ∑ g : G, #(cyl (insert q K) (Function.update y q g)) = #(cyl K y) := by
  rw [card_eq_sum_card_fiberwise (f := fun X => side X q) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun g _ => ?_
  rw [filter_cyl_side hq]

/-- A deterministic adaptive strategy: either stop and guess all the normalised symbols, or read
one side and continue according to its value. -/
inductive Strategy (s : ℕ) (G : Type*)
  | guess (g : Fin s → G)
  | read (q : Fin s × Bool) (next : G → Strategy s G)

namespace Strategy

/-- The output of a strategy on the hidden pairs `X`. -/
def run : Strategy s G → (Fin s → G × G) → Fin s → G
  | guess g, _ => g
  | read q next, X => (next (side X q)).run X

/-- Every branch of the strategy reads at most `D` sides. -/
inductive Reads : Strategy s G → ℕ → Prop
  | guess (g : Fin s → G) (D : ℕ) : Reads (guess g) D
  | read (q : Fin s × Bool) (next : G → Strategy s G) (D : ℕ) :
      (∀ a, Reads (next a) D) → Reads (read q next) (D + 1)

omit [Group G] [Fintype G] [DecidableEq G] in
theorem Reads.mono {S : Strategy s G} {d : ℕ} (h : S.Reads d) {D : ℕ} (hD : d ≤ D) :
    S.Reads D := by
  induction h generalizing D with
  | guess g _ => exact Reads.guess g D
  | read q next d _ ih =>
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    exact Reads.read q next D' fun a => ih a (by omega)

end Strategy

/-- The best factor reachable from `K` with `d` more reads: the maximum of `phi u K'` over the
read sets `K' ⊇ K` with `|K'| ≤ |K| + d`. -/
def reach (u : Fin s → G) (K : Finset (Fin s × Bool)) (d : ℕ) : ℚ :=
  ((univ : Finset (Finset (Fin s × Bool))).filter fun K' => K ⊆ K' ∧ #K' ≤ #K + d).sup'
    ⟨K, by simp⟩ (phi u)

theorem phi_le_reach (u : Fin s → G) (K : Finset (Fin s × Bool)) (d : ℕ) :
    phi u K ≤ reach u K d :=
  le_sup' (phi u) (by simp)

theorem reach_mono (u : Fin s → G) (K : Finset (Fin s × Bool)) {d d' : ℕ} (h : d ≤ d') :
    reach u K d ≤ reach u K d' := by
  refine sup'_le _ _ fun K' hK' => le_sup' (phi u) ?_
  simp only [mem_filter, mem_univ, true_and] at hK' ⊢
  exact ⟨hK'.1, by omega⟩

theorem reach_insert (u : Fin s → G) {K : Finset (Fin s × Bool)} {q : Fin s × Bool}
    (hq : q ∉ K) (d : ℕ) : reach u (insert q K) d ≤ reach u K (d + 1) := by
  refine sup'_le _ _ fun K' hK' => le_sup' (phi u) ?_
  simp only [mem_filter, mem_univ, true_and, card_insert_of_notMem hq] at hK' ⊢
  exact ⟨(subset_insert q K).trans hK'.1, by omega⟩

/-- The sub-branch of a read of the new side `q` with answer `g`. -/
theorem filter_run_read (u v : Fin s → G) {K : Finset (Fin s × Bool)} {q : Fin s × Bool}
    (hq : q ∉ K) (y : Fin s × Bool → G) (next : G → Strategy s G) (g : G) :
    {X ∈ {X ∈ cyl K y | ∀ i, motifSymb u v X i = (Strategy.read q next).run X i} |
        side X q = g} =
      {X ∈ cyl (insert q K) (Function.update y q g) |
        ∀ i, motifSymb u v X i = (next g).run X i} := by
  rw [← filter_cyl_side hq, filter_filter, filter_filter]
  refine filter_congr fun X _ => ?_
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, rfl⟩

/-- **The adaptive bound on a branch**: a strategy with at most `d` reads, started on the branch
`(K, y)`, is right on at most `|cyl K y| · reach u K d` of its hidden pairs. -/
theorem card_run_le (u v : Fin s → G) {S : Strategy s G} {d : ℕ} (hS : S.Reads d) :
    ∀ (K : Finset (Fin s × Bool)) (y : Fin s × Bool → G),
      (#{X ∈ cyl K y | ∀ i, motifSymb u v X i = S.run X i} : ℚ) ≤
        #(cyl K y) * reach u K d := by
  induction hS with
  | guess g d =>
    intro K y
    exact (card_cyl_le u v K y g).trans
      (mul_le_mul_of_nonneg_left (phi_le_reach u K d) (Nat.cast_nonneg _))
  | read q next d _ ih =>
    intro K y
    by_cases hq : q ∈ K
    · have e : {X ∈ cyl K y | ∀ i, motifSymb u v X i = (Strategy.read q next).run X i} =
          {X ∈ cyl K y | ∀ i, motifSymb u v X i = (next (y q)).run X i} := by
        refine filter_congr fun X hX => ?_
        simp only [cyl, mem_filter, mem_univ, true_and] at hX
        simp only [Strategy.run, hX q hq]
      rw [e]
      exact (ih (y q) K y).trans
        (mul_le_mul_of_nonneg_left (reach_mono u K (Nat.le_succ d)) (Nat.cast_nonneg _))
    · rw [card_eq_sum_card_fiberwise (f := fun X => side X q) (t := univ)
        (fun _ _ => mem_coe.mpr (mem_univ _)), Nat.cast_sum]
      simp_rw [filter_run_read u v hq y next]
      calc ∑ g : G, (#{X ∈ cyl (insert q K) (Function.update y q g) |
              ∀ i, motifSymb u v X i = (next g).run X i} : ℚ)
          ≤ ∑ g : G, (#(cyl (insert q K) (Function.update y q g)) : ℚ) * reach u K (d + 1) :=
            sum_le_sum fun g _ => (ih g _ _).trans (mul_le_mul_of_nonneg_left
              (reach_insert u hq d) (Nat.cast_nonneg _))
        _ = #(cyl K y) * reach u K (d + 1) := by
            rw [← sum_mul, ← Nat.cast_sum, sum_card_cyl_insert hq]

/-- The motifs fully read in `K`. -/
def fullSet (K : Finset (Fin s × Bool)) : Finset (Fin s) :=
  {i | (i, false) ∈ K ∧ (i, true) ∈ K}

omit [Group G] [Fintype G] [DecidableEq G] in
/-- A full motif costs two reads: `2 |fullSet K| ≤ |K|`. -/
theorem two_mul_card_fullSet_le (K : Finset (Fin s × Bool)) : 2 * #(fullSet K) ≤ #K := by
  have h : fullSet K ×ˢ (univ : Finset Bool) ⊆ K := by
    rintro ⟨i, b⟩ h
    simp only [fullSet, mem_product, mem_filter, mem_univ, true_and, and_true] at h
    cases b
    · exact h.1
    · exact h.2
  have := card_le_card h
  rw [card_product, card_univ, Fintype.card_bool] at this
  omega

/-- The value of reading both sides of exactly the motifs of `F`: `∏_{i ∉ F} 1/|Cl(u_i)|`. -/
def value (u : Fin s → G) (F : Finset (Fin s)) : ℚ :=
  ∏ i, if i ∈ F then 1 else 1 / classCard (u i)

/-- **The optimal success with `D` reads**: the maximum of `∏_{i ∉ F} 1/|Cl(u_i)|` over the sets
`F` of at most `⌊D/2⌋` motifs (the note's `∏_{j ≤ s - h} 1/c_(j)`: the `h` largest classes are
read). -/
def best (u : Fin s → G) (D : ℕ) : ℚ :=
  ((univ : Finset (Finset (Fin s))).filter fun F => 2 * #F ≤ D).sup' ⟨∅, by simp⟩ (value u)

theorem phi_eq_value (u : Fin s → G) (K : Finset (Fin s × Bool)) :
    phi u K = value u (fullSet K) := by
  simp [phi, value, fullSet]

theorem reach_empty_le (u : Fin s → G) (D : ℕ) : reach u ∅ D ≤ best u D := by
  refine sup'_le _ _ fun K hK => ?_
  simp only [mem_filter, mem_univ, true_and, card_empty, zero_add] at hK
  rw [phi_eq_value]
  exact le_sup' (value u) (by
    simpa using (two_mul_card_fullSet_le K).trans hK.2)

/-- **The cost of reads, upper bound**: every deterministic adaptive strategy with at most `D`
reads is right on all `s` normalised symbols for at most a fraction `best u D` of the hidden
pairs. -/
theorem card_run_le_best (u v : Fin s → G) {S : Strategy s G} {D : ℕ} (hS : S.Reads D) :
    (#{X : Fin s → G × G | ∀ i, motifSymb u v X i = S.run X i} : ℚ) ≤
      Fintype.card (Fin s → G × G) * best u D := by
  have h := card_run_le u v hS ∅ (fun _ => 1)
  rw [cyl_empty, card_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_left (reach_empty_le u D) (Nat.cast_nonneg _))

/-- The strategy that reads the sides of the list `l` in order, then guesses with `optGuess`. -/
def optStrat (u v : Fin s → G) :
    List (Fin s × Bool) → Finset (Fin s × Bool) → (Fin s × Bool → G) → Strategy s G
  | [], K, y => .guess (optGuess u v K y)
  | q :: l, K, y => .read q fun g => optStrat u v l (insert q K) (Function.update y q g)

omit [Fintype G] [DecidableEq G] in
theorem optStrat_cons (u v : Fin s → G) (q : Fin s × Bool) (l : List (Fin s × Bool))
    (K : Finset (Fin s × Bool)) (y : Fin s × Bool → G) :
    optStrat u v (q :: l) K y =
      .read q fun g => optStrat u v l (insert q K) (Function.update y q g) :=
  rfl

omit [Fintype G] [DecidableEq G] in
theorem optStrat_reads (u v : Fin s → G) :
    ∀ (l : List (Fin s × Bool)) K y, (optStrat u v l K y).Reads l.length
  | [], _, _ => Strategy.Reads.guess _ _
  | _ :: l, _, _ => Strategy.Reads.read _ _ _ fun _ => optStrat_reads u v l _ _

/-- The exact success count of `optStrat` on a branch, for new distinct sides. -/
theorem card_optStrat (u v : Fin s → G) :
    ∀ (l : List (Fin s × Bool)) (K : Finset (Fin s × Bool)) (y : Fin s × Bool → G),
      l.Nodup → (∀ q ∈ l, q ∉ K) →
      (#{X ∈ cyl K y | ∀ i, motifSymb u v X i = (optStrat u v l K y).run X i} : ℚ) =
        #(cyl K y) * phi u (K ∪ l.toFinset)
  | [], K, y, _, _ => by
    simpa [optStrat, Strategy.run] using card_cyl_optGuess u v K y
  | q :: l, K, y, hnd, hdisj => by
    have hq : q ∉ K := hdisj q List.mem_cons_self
    have ih : ∀ g : G, (#{X ∈ cyl (insert q K) (Function.update y q g) |
        ∀ i, motifSymb u v X i = (optStrat u v l (insert q K) (Function.update y q g)).run X i}
          : ℚ) = #(cyl (insert q K) (Function.update y q g)) * phi u (insert q K ∪ l.toFinset) :=
      fun g => card_optStrat u v l (insert q K) _ (List.nodup_cons.mp hnd).2 fun p hp => by
        rw [mem_insert, not_or]
        exact ⟨fun e => (List.nodup_cons.mp hnd).1 (e ▸ hp),
          hdisj p (List.mem_cons_of_mem q hp)⟩
    rw [optStrat_cons, card_eq_sum_card_fiberwise (f := fun X => side X q) (t := univ)
      (fun _ _ => mem_coe.mpr (mem_univ _)), Nat.cast_sum]
    simp_rw [filter_run_read u v hq y]
    rw [sum_congr rfl fun g _ => ih g, ← sum_mul, ← Nat.cast_sum, sum_card_cyl_insert hq]
    congr 2
    ext p
    simp only [mem_union, mem_insert, List.mem_toFinset, List.mem_cons]
    tauto

omit [Group G] [Fintype G] [DecidableEq G] in
theorem fullSet_product (F : Finset (Fin s)) : fullSet (F ×ˢ (univ : Finset Bool)) = F := by
  ext i
  simp [fullSet]

/-- **The cost of reads, attained**: some strategy with at most `D` reads (non-adaptive: it reads
both sides of the motifs of an optimal `F`) is right on exactly a fraction `best u D`. -/
theorem exists_strategy_eq_best (u v : Fin s → G) (D : ℕ) :
    ∃ S : Strategy s G, S.Reads D ∧
      (#{X : Fin s → G × G | ∀ i, motifSymb u v X i = S.run X i} : ℚ) =
        Fintype.card (Fin s → G × G) * best u D := by
  obtain ⟨F, hF, hbest⟩ := exists_mem_eq_sup'
    (s := (univ : Finset (Finset (Fin s))).filter fun F => 2 * #F ≤ D) ⟨∅, by simp⟩ (value u)
  simp only [mem_filter, mem_univ, true_and] at hF
  refine ⟨optStrat u v (F ×ˢ (univ : Finset Bool)).toList ∅ (fun _ => 1),
    (optStrat_reads u v _ _ _).mono ?_, ?_⟩
  · rw [length_toList, card_product, card_univ, Fintype.card_bool]
    omega
  · have h := card_optStrat u v (F ×ˢ (univ : Finset Bool)).toList ∅ (fun _ => 1)
      (nodup_toList _) (by simp)
    rw [cyl_empty, card_univ, empty_union, toList_toFinset, phi_eq_value, fullSet_product] at h
    rw [h, best, hbest]

/-- With no read, the optimal success is `∏_i 1/|Cl(u_i)|`. -/
theorem best_zero (u : Fin s → G) : best u 0 = ∏ i, (1 : ℚ) / classCard (u i) := by
  have hv : value u ∅ = ∏ i, (1 : ℚ) / classCard (u i) := by simp [value]
  refine le_antisymm (sup'_le _ _ fun F hF => ?_) (hv ▸ le_sup' (value u) (by simp))
  simp only [mem_filter, mem_univ, true_and, nonpos_iff_eq_zero, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, card_eq_zero] at hF
  rw [hF, hv]

/-- The product `∏_{i ∉ F} |Cl(u_i)|` of the classes left unread by `F`. -/
def restProd (u : Fin s → G) (F : Finset (Fin s)) : ℕ :=
  ∏ i ∈ univ.filter (· ∉ F), classCard (u i)

theorem value_eq (u : Fin s → G) (F : Finset (Fin s)) :
    value u F = 1 / (restProd u F : ℚ) := by
  rw [value, prod_ite, prod_const_one, one_mul, restProd, Nat.cast_prod, prod_div_distrib,
    prod_const_one]

theorem restProd_pos (u : Fin s → G) (F : Finset (Fin s)) : 0 < restProd u F :=
  prod_pos fun _ _ => classCard_pos _

/-- Exchange: if `F` holds largest classes, every `F'` with `|F'| ≤ |F|` leaves a larger product
unread. -/
theorem restProd_le (u : Fin s → G) {F F' : Finset (Fin s)}
    (hmax : ∀ i ∈ F, ∀ j ∉ F, classCard (u j) ≤ classCard (u i)) (hc : #F' ≤ #F) :
    restProd u F ≤ restProd u F' := by
  obtain ⟨F'', hF'F'', hcard⟩ :=
    exists_subsuperset_card_eq (subset_univ F') hc (card_le_univ F)
  have h₁ : restProd u F'' ≤ restProd u F' := by
    refine prod_le_prod_of_subset_of_one_le ?_ fun i _ _ => classCard_pos _
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun h => hi (hF'F'' h)
  refine le_trans ?_ h₁
  have split : ∀ E E' : Finset (Fin s), restProd u E =
      (∏ i ∈ univ.filter (fun i => i ∉ E ∧ i ∉ E'), classCard (u i)) *
        ∏ i ∈ E' \ E, classCard (u i) := fun E E' => by
    rw [restProd, ← prod_filter_mul_prod_filter_not (univ.filter (· ∉ E)) (· ∉ E'),
      filter_filter]
    congr 1
    refine prod_congr ?_ fun _ _ => rfl
    ext i
    simp [and_comm]
  rw [split F F'', split F'' F]
  have hcomm : univ.filter (fun i => i ∉ F ∧ i ∉ F'') = univ.filter (fun i => i ∉ F'' ∧ i ∉ F) :=
    filter_congr fun _ _ => and_comm
  rw [hcomm]
  refine Nat.mul_le_mul_left _ ?_
  have hsd : #(F'' \ F) = #(F \ F'') := by
    rw [card_sdiff, card_sdiff, inter_comm, hcard.2]
  rcases (F \ F'').eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, card_eq_zero] at hsd
    rw [hsd, he]
  · obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image (F \ F'') (fun i => classCard (u i)) hne
    have hi₀F : i₀ ∈ F := (mem_sdiff.mp hi₀).1
    calc ∏ i ∈ F'' \ F, classCard (u i) ≤ classCard (u i₀) ^ #(F'' \ F) :=
          prod_le_pow_card _ _ _ fun j hj => hmax i₀ hi₀F j (mem_sdiff.mp hj).2
      _ = classCard (u i₀) ^ #(F \ F'') := by rw [hsd]
      _ ≤ ∏ i ∈ F \ F'', classCard (u i) := pow_card_le_prod _ _ _ hmin

/-- **The note's sorted formula**: if `F` consists of `h = min(s, ⌊D/2⌋)` motifs with largest
classes, `best u D = ∏_{i ∉ F} 1/|Cl(u_i)|`, the product over the `s - h` smallest classes,
`∏_{j ≤ s - h} 1/c_(j)`. -/
theorem best_eq_value (u : Fin s → G) (D : ℕ) {F : Finset (Fin s)} (hF : #F = min s (D / 2))
    (hmax : ∀ i ∈ F, ∀ j ∉ F, classCard (u j) ≤ classCard (u i)) : best u D = value u F := by
  have hpos : ∀ E : Finset (Fin s), (0 : ℚ) < restProd u E := fun E => by
    exact_mod_cast restProd_pos u E
  refine le_antisymm (sup'_le _ _ fun F' hF' => ?_) (le_sup' (value u) ?_)
  · simp only [mem_filter, mem_univ, true_and] at hF'
    have hc : #F' ≤ #F := by
      have := card_le_univ F'
      rw [Fintype.card_fin] at this
      omega
    rw [value_eq, value_eq]
    exact one_div_le_one_div_of_le (hpos F) (by exact_mod_cast restProd_le u hmax hc)
  · simp only [mem_filter, mem_univ, true_and]
    omega

/-- Averaged over uniform pivots, `∑_u ∏_i 1/|Cl(u_i)| = k(G)^s`. -/
theorem sum_prod_inv_classCard (s : ℕ) :
    ∑ u : Fin s → G, ∏ i, (1 : ℚ) / classCard (u i) = (Nat.card (ConjClasses G) : ℚ) ^ s := by
  rw [← sum_inv_classCard, Fintype.sum_pow]

end Reads

section ReadsA5

open WordGauge

/-- **Without reads, the average optimal success over uniform pivots in `A₅` is `12^{-s}`.** -/
theorem avg_best_zero_A5 (s : ℕ) :
    (∑ u : Fin s → A5, best u 0) / (Fintype.card A5 : ℚ) ^ s = (1 / 12) ^ s := by
  simp_rw [best_zero]
  rw [sum_prod_inv_classCard, card_conjClasses_A5, card_A5, ← div_pow]
  norm_num

end ReadsA5

end OrbitPivots

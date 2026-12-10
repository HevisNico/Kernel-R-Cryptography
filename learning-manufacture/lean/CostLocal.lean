import KUniform

/-! # The local form of the closing costs: `c`, `cost` and `L_S` below `6`

Context. `CIRCUIT-RUNGS.md` §5.5 defines the closing costs `c(v, j)` of a side `S` as the greatest
fixed point of a closing operator, `cost(j) = Σ_{v ∈ j} c(v, j)` and `L_S = min_{j ∈ S} cost(j)`
(`KUniform.lean`, §5 of its docstring: `closeOp`, `closeCost`, `cost`, `Lside`). The local form
of §5.5 (paper, refereed) reads off the small values of `c`, `cost` and `L_S` from the numbers of
free variables of the constraints of `S`. This file formalises it. It reuses the definitions and
fixed-point lemmas of `KUniform.lean` (`closeCost_eq`, `closeCost_boundary`, `le_closeCost`,
`closeCost_le_sideSum`, `cost_eq_add`) and its closing trees (`Closes`, `glue`, `treeCost`).

Setting. The host has scopes `W : Fin m → Fin 3 → Fin n`, injective on the side `S`
(`hW : ∀ j ∈ S, Function.Injective (W j)`); `∂S = vars(S) ∩ vars(Sᶜ)` (`boundary`) and
`F_S = vars(S) ∖ ∂S` (`freeVars`). `freeOf W S j` is the set of free variables of `j`, its
variables in `F_S` (for `j ∈ S`, its variables off `∂S`: `mem_freeOf_of_mem`), and `j ∈ S` is an
*f0, f1, f2* or *f3* constraint according as `freeOf W S j` has `0, 1, 2` or `3` elements: "`j` is
an f1 with free variable `v`" is `freeOf W S j = {v}`, and "`j` is an f2 with free variables
`v ≠ w`" is `freeOf W S j = {v, w}`. `F1Var W S w` : `w` is an *f1-variable*, the free variable
of some f1 constraint of `S`. At a free variable `v`, `closeOp` takes the minimum over the
constraints `j' ∈ S`, `j' ≠ j`, containing `v`; every constraint containing a free variable lies
in `S` (`KUniform.mem_of_mem_freeVars`), so this is the paper's minimum over `j' ∋ v`, `j' ≠ j`.

Main statements
1. Lower bounds. `one_le_closeCost` : `c(v, j) ≥ 1` for every `(v, j)` (the constant `1` is a
   post-fixed point of `closeOp`); `two_le_closeCost` : `c(v, j) ≥ 2` at a free variable;
   `three_le_cost`, `three_le_Lside` : `cost(j) ≥ 3` and `L_S ≥ 3`.
2. The value `2`. **`closeCost_eq_two_iff`** (and `closeCost_le_two_iff`) : at a free variable
   `v`, `c(v, j) = 2` iff some `j' ∈ S`, `j' ≠ j`, is an f1 with free variable `v`.
3. The value `3`. **`closeCost_le_three_iff`** : at a free variable `v`, `c(v, j) ≤ 3` iff some
   `j' ∈ S`, `j' ≠ j`, containing `v` is an f1 with free variable `v`, or an f2 whose other free
   variable is an f1-variable; **`closeCost_eq_three_iff`** : `c(v, j) = 3` iff `c(v, j) ≠ 2`
   and the second case holds (the f1 constraint of the other free variable is automatically
   `≠ j'`).
4. Costs, for `j ∈ S`. **`cost_eq_three_iff`** : `cost(j) = 3` iff `j` is an f0;
   **`cost_eq_four_iff`** : `cost(j) = 4` iff `j` is an f1 whose free variable is also the free
   variable of another f1 constraint `j' ≠ j` of `S`; `cost_le_four_iff`;
   **`cost_le_five_iff`** : `cost(j) ≤ 5` iff `j` is an f0, or an f1 whose free variable is the
   free variable of another f1 constraint of `S`, or an f1 whose free variable lies in an f2
   constraint of `S` whose other free variable is an f1-variable, or an f2 both of whose free
   variables are f1-variables. Tools: `local_view` (the two other variables of a constraint),
   `sideSum_eq_two`, `three_le_sideSum`, `sideSum_le_three`, `four_le_sideSum`.
5. The side constant. **`four_le_Lside_iff`** : `L_S ≥ 4` iff (i) `S` has no f0 constraint;
   **`five_le_Lside_iff`** : `L_S ≥ 5` iff (i) and (ii) no variable is the free variable of two
   distinct f1 constraints of `S`; **`six_le_Lside_iff`** : `L_S ≥ 6` iff (i), (ii) and (iii) no
   f2 constraint of `S` has both of its free variables f1-variables. `exists_f1_f2_iff` : the
   third case of `cost_le_five_iff` (an f1 with free variable `v`, and an f2 with free variables
   `v, w`, `w` an f1-variable) is the configuration of (iii), seen from the f1 constraint.
   Exact values: `Lside_eq_three_iff`, `Lside_eq_four_iff`, `Lside_eq_five_iff`.
   `Lside_empty` : `L_S = ⊤` on the empty side.
6. Stuck trees. `card_add_one_le_of_closes` : a closing tree of cost `c` uses at most `c − 1`
   host constraints; `exists_stuck_card_of_cost_le` : if `cost(j) ≤ C`, the stuck set `I ∋ j` of
   Lemma 1 (`P(I) ⊆ ∂S`, `|P(I)| ≤ C`) has at most `C − 2` constraints.
7. Non-vacuity. `Lside_hostFive` : a host with `4` constraints on `5` variables and a side with
   `L_S = 5`; `Lside_hostSix` : a host with `5` constraints on `6` variables and a side with
   `L_S = 6`. The combinatorial conditions are checked by `decide`.

Comparison with the paper. The statements of the local form hold as stated, with these precisions.
- Injective scopes are assumed on `S` only. They are needed: a constraint `(v, v, v)` of `S`
  gives `s(v, j') = 0`, hence `c(v, j) = 0` at every other constraint `j ∋ v`.
- The constraints `j'` in statements 2–4 range over `S`; asking `j' ∈ S` changes nothing, since a
  constraint with a free variable lies in `S`. In `cost_le_five_iff` the conditions `j' ≠ j` are
  automatic (an f1 and an f2 constraint differ) and are not stated. In statement 3,
  "`c(v, j) ≠ 2`" can be replaced by "no `j' ∈ S`, `j' ≠ j`, is an f1 with free variable `v`"
  (`closeCost_eq_two_iff`).
- (ii) is stated as: two f1 constraints of `S` with the same free variable are equal.
- On the empty side `L_S = ⊤` and (i)–(iii) hold vacuously, so the characterisations need no
  nonemptiness hypothesis.
- Stuck trees. The cover stuck tree of a constraint of cost `c` has exactly `c − 2` constraint
  nodes (a count in a tree whose free variables have two constraints and whose leaves have one);
  `Closes` does not record nodes, so what is proved is the bound `c − 2` on the number of host
  constraints of its projection. In the configurations of `cost_le_five_iff` the `c − 2`
  constraints (`j`, and one or two f1 or f2 constraints) are pairwise distinct, since their sets
  of free variables differ.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace CostLocal

open Finset GadgetCurriculum KUniform

/-! ## Arithmetic in `ℕ∞` -/

section Arith

/-- For finite `t`: `x ≤ t` fails iff `t + 1 ≤ x`. -/
theorem enat_not_le_iff {x : ℕ∞} {t : ℕ} : ¬ x ≤ t ↔ ((t + 1 : ℕ) : ℕ∞) ≤ x := by
  induction x using ENat.recTopCoe with
  | top => simp
  | coe x =>
    rw [ENat.natCast_le_natCast, ENat.natCast_le_natCast]
    omega

/-- A value of `ℕ∞` below a finite bound is finite. -/
theorem enat_exists_eq {x : ℕ∞} {t : ℕ} (h : x ≤ t) : ∃ k : ℕ, x = k :=
  ⟨x.toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top t) h)).symm⟩

/-- For finite `a, t`: `x + y ≤ t` and `a ≤ y` give `x ≤ t − a`. -/
theorem enat_le_of_add_le {x y : ℕ∞} {a t : ℕ} (hy : (a : ℕ∞) ≤ y) (h : x + y ≤ t) :
    x ≤ ((t - a : ℕ) : ℕ∞) := by
  induction x using ENat.recTopCoe with
  | top => simp at h
  | coe x =>
    induction y using ENat.recTopCoe with
    | top => simp at h
    | coe y =>
      rw [← ENat.natCast_add, ENat.natCast_le_natCast] at h
      rw [ENat.natCast_le_natCast] at hy ⊢
      omega

/-- For finite `t ≤ x`: `x = t` iff `t + 1 ≤ x` fails. -/
theorem enat_eq_iff {x : ℕ∞} {t : ℕ} (h : (t : ℕ∞) ≤ x) :
    x = t ↔ ¬ ((t + 1 : ℕ) : ℕ∞) ≤ x := by
  rw [← enat_not_le_iff, not_not]
  exact ⟨fun h' => h'.le, fun h' => le_antisymm h' h⟩

end Arith

/-! ## Free variables and types of constraints -/

section Local

variable {n m : ℕ} (W : Fin m → Fin 3 → Fin n) (S : Finset (Fin m))

/-- The free variables of the constraint `j`: its variables in `F_S = vars(S) ∖ ∂S`. For
`j ∈ S` these are the variables of `j` off `∂S`, and `j` is an *f0, f1, f2* or *f3* constraint
according as it has `0, 1, 2` or `3` of them. -/
def freeOf (j : Fin m) : Finset (Fin n) :=
  (freeVars W S).filter fun v => ∃ r, W j r = v

/-- `w` is an *f1-variable* of `S`: the free variable of some f1 constraint of `S`. -/
def F1Var (w : Fin n) : Prop :=
  ∃ j ∈ S, freeOf W S j = {w}

/-- Being an f1-variable is decidable. -/
instance : DecidablePred (F1Var W S) := fun _ => by
  unfold F1Var; infer_instance

variable {W S}

/-- Membership in `freeOf`. -/
theorem mem_freeOf {j : Fin m} {v : Fin n} :
    v ∈ freeOf W S j ↔ v ∈ freeVars W S ∧ ∃ r, W j r = v := by
  simp [freeOf]

/-- For `j ∈ S`, the free variables of `j` are its variables off `∂S`. -/
theorem mem_freeOf_of_mem {j : Fin m} (hj : j ∈ S) {v : Fin n} :
    v ∈ freeOf W S j ↔ (∃ r, W j r = v) ∧ v ∉ boundary W S := by
  rw [mem_freeOf, mem_freeVars]
  constructor
  · rintro ⟨⟨-, hv⟩, h⟩
    exact ⟨h, hv⟩
  · rintro ⟨⟨r, hr⟩, hv⟩
    exact ⟨⟨mem_vars.2 ⟨j, hj, r, hr⟩, hv⟩, r, hr⟩

/-- A free variable of `j` lies in `j`. -/
theorem exists_of_mem_freeOf {j : Fin m} {v : Fin n} (h : v ∈ freeOf W S j) :
    ∃ r, W j r = v :=
  (mem_freeOf.1 h).2

/-- A free variable of `j` is off `∂S`. -/
theorem notMem_boundary_of_mem_freeOf {j : Fin m} {v : Fin n} (h : v ∈ freeOf W S j) :
    v ∉ boundary W S :=
  (mem_freeVars.1 (mem_freeOf.1 h).1).2

/-- `{v, a} ≠ {v}` when `a ≠ v`. -/
theorem pair_ne_singleton {v a : Fin n} (h : a ≠ v) : ({v, a} : Finset (Fin n)) ≠ {v} :=
  fun h' => h (mem_singleton.1 (h' ▸ mem_insert_of_mem (mem_singleton_self a)))

/-- **Local view of a constraint.** For `j ∈ S` with injective scope and a variable `v` of `j`,
let `a, b` be the variables at the two other positions: `v, a, b` are distinct,
`s(v, j) = x(a, j) + x(b, j)` (for every `x`), `cost(j) = c(v, j) + c(a, j) + c(b, j)`, and the
free variables of `j` are those of `{v, a, b}` off `∂S`. -/
theorem local_view {j : Fin m} (hj : j ∈ S) (hinj : Function.Injective (W j)) {v : Fin n}
    (hv : ∃ r, W j r = v) :
    ∃ a b : Fin n, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧
      (∀ x : Fin n → Fin m → ℕ∞, sideSum W x v j = x a j + x b j) ∧
      cost W S j = closeCost W S v j + (closeCost W S a j + closeCost W S b j) ∧
      freeOf W S j = ({v, a, b} : Finset (Fin n)).filter (· ∉ boundary W S) := by
  obtain ⟨r₀, rfl⟩ := hv
  obtain ⟨r₁, r₂, h₁, h₂, h₁₂⟩ : ∃ r₁ r₂ : Fin 3, r₁ ≠ r₀ ∧ r₂ ≠ r₀ ∧ r₁ ≠ r₂ := by
    fin_cases r₀
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hcov : ∀ r, r = r₀ ∨ r = r₁ ∨ r = r₂ := fun r => by omega
  have hs : ∀ x : Fin n → Fin m → ℕ∞,
      sideSum W x (W j r₀) j = x (W j r₁) j + x (W j r₂) j := by
    intro x
    have hR : (univ.filter fun r => W j r ≠ W j r₀) = {r₁, r₂} := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hinj.ne_iff]
      constructor
      · intro hr
        rcases hcov r with h | h | h
        · exact absurd h hr
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl) <;> assumption
    rw [sideSum, hR, sum_pair h₁₂]
  refine ⟨W j r₁, W j r₂, hinj.ne h₁₂, hinj.ne h₁, hinj.ne h₂, hs, ?_, ?_⟩
  · rw [cost_eq_add hinj r₀, hs]
  · ext u
    rw [mem_freeOf_of_mem hj, mem_filter]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨r, rfl⟩, hu⟩
      refine ⟨?_, hu⟩
      rcases hcov r with rfl | rfl | rfl <;> simp
    · rintro ⟨h, hu⟩
      refine ⟨?_, hu⟩
      rcases h with rfl | rfl | rfl
      exacts [⟨r₀, rfl⟩, ⟨r₁, rfl⟩, ⟨r₂, rfl⟩]

end Local

/-! ## Closing costs at one variable -/

section Closing

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {S : Finset (Fin m)}

/-- **`c ≥ 1` everywhere.** With injective scopes on `S`, the constant `1` is a post-fixed point
of the closing operator, hence below its greatest fixed point. -/
theorem one_le_closeCost (hW : ∀ j ∈ S, Function.Injective (W j)) (v : Fin n) (j : Fin m) :
    1 ≤ closeCost W S v j := by
  have h : (1 : Fin n → Fin m → ℕ∞) ≤ closeOp W S 1 := by
    intro v j
    change (1 : ℕ∞) ≤ if v ∈ boundary W S then 1 else _
    split_ifs
    · exact le_rfl
    · refine le_iInf₂ fun j' hj' => ?_
      obtain ⟨hj'S, -, hvj'⟩ := mem_filter.1 hj'
      obtain ⟨a, b, -, -, -, hs, -⟩ := local_view hj'S (hW j' hj'S) hvj'
      rw [hs]
      exact le_add_right le_rfl
  exact OrderHom.le_gfp _ h v j

/-- `s(v, j) ≥ 2` for a variable `v` of `j ∈ S`. -/
theorem two_le_sideSum (hW : ∀ j ∈ S, Function.Injective (W j)) {v : Fin n} {j : Fin m}
    (hj : j ∈ S) (hv : ∃ r, W j r = v) : 2 ≤ sideSum W (closeCost W S) v j := by
  obtain ⟨a, b, -, -, -, hs, -⟩ := local_view hj (hW j hj) hv
  rw [hs]
  calc (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ _ := add_le_add (one_le_closeCost hW a j) (one_le_closeCost hW b j)

/-- **`c ≥ 2` at a free variable.** -/
theorem two_le_closeCost (hW : ∀ j ∈ S, Function.Injective (W j)) {v : Fin n}
    (hv : v ∉ boundary W S) (j : Fin m) : 2 ≤ closeCost W S v j :=
  le_closeCost hv fun _ hj' _ hvj' => two_le_sideSum hW hj' hvj'

/-- If `j ∈ S` is an f1 constraint with free variable `v`, then `s(v, j) = 2`. -/
theorem sideSum_eq_two (hW : ∀ j ∈ S, Function.Injective (W j)) {v : Fin n} {j : Fin m}
    (hj : j ∈ S) (h : freeOf W S j = {v}) : sideSum W (closeCost W S) v j = 2 := by
  have hv : ∃ r, W j r = v := exists_of_mem_freeOf (h ▸ mem_singleton_self v)
  obtain ⟨a, b, -, hav, hbv, hs, -, hF⟩ := local_view hj (hW j hj) hv
  have hbd : ∀ u ∈ ({v, a, b} : Finset (Fin n)), u ≠ v → u ∈ boundary W S := by
    intro u hu huv
    by_contra hb
    have : u ∈ freeOf W S j := hF ▸ mem_filter.2 ⟨hu, hb⟩
    rw [h, mem_singleton] at this
    exact huv this
  rw [hs, closeCost_boundary (hbd a (by simp) hav), closeCost_boundary (hbd b (by simp) hbv)]
  norm_num

/-- If `v` is a free variable of `j ∈ S` and `j` is not an f1 with free variable `v`, then
`s(v, j) ≥ 3`. -/
theorem three_le_sideSum (hW : ∀ j ∈ S, Function.Injective (W j)) {v : Fin n} {j : Fin m}
    (hj : j ∈ S) (hv : ∃ r, W j r = v) (hvb : v ∉ boundary W S) (h : freeOf W S j ≠ {v}) :
    3 ≤ sideSum W (closeCost W S) v j := by
  obtain ⟨a, b, -, -, -, hs, -, hF⟩ := local_view hj (hW j hj) hv
  rw [hs]
  by_cases ha : a ∈ boundary W S
  · by_cases hb : b ∈ boundary W S
    · exact absurd (by rw [hF]; simp [filter_insert, filter_singleton, hvb, ha, hb]) h
    · calc (3 : ℕ∞) = 1 + 2 := by norm_num
        _ ≤ _ := add_le_add (one_le_closeCost hW a j) (two_le_closeCost hW hb j)
  · calc (3 : ℕ∞) = 2 + 1 := by norm_num
      _ ≤ _ := add_le_add (two_le_closeCost hW ha j) (one_le_closeCost hW b j)

/-- **`c(v, j) ≤ 2` at a free variable**: iff another constraint `j' ≠ j` of `S` is an f1 with
free variable `v`. -/
theorem closeCost_le_two_iff (hW : ∀ j ∈ S, Function.Injective (W j)) {v : Fin n}
    (hv : v ∉ boundary W S) {j : Fin m} :
    closeCost W S v j ≤ 2 ↔ ∃ j' ∈ S, j' ≠ j ∧ freeOf W S j' = {v} := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h3 : 3 ≤ closeCost W S v j := le_closeCost hv fun j' hj' hne' hvj' =>
      three_le_sideSum hW hj' hvj' hv (hne j' hj' hne')
    exact absurd (h3.trans h) (by norm_num)
  · rintro ⟨j', hj', hne, h⟩
    have hvj' : ∃ r, W j' r = v := exists_of_mem_freeOf (h ▸ mem_singleton_self v)
    exact (closeCost_le_sideSum hv hj' hne hvj').trans (sideSum_eq_two hW hj' h).le

/-- **`c(v, j) = 2` at a free variable** iff another constraint `j' ≠ j` of `S` is an f1 with
free variable `v`. -/
theorem closeCost_eq_two_iff (hW : ∀ j ∈ S, Function.Injective (W j)) {v : Fin n}
    (hv : v ∉ boundary W S) {j : Fin m} :
    closeCost W S v j = 2 ↔ ∃ j' ∈ S, j' ≠ j ∧ freeOf W S j' = {v} := by
  rw [← closeCost_le_two_iff hW hv]
  exact ⟨fun h => h.le, fun h => le_antisymm h (two_le_closeCost hW hv j)⟩

/-- An f1-variable `w` has `c(w, j) ≤ 2` at every constraint `j` that is not an f1 with free
variable `w`. -/
theorem closeCost_le_two_of_f1Var (hW : ∀ j ∈ S, Function.Injective (W j)) {w : Fin n}
    (hw : F1Var W S w) {j : Fin m} (hj : freeOf W S j ≠ {w}) : closeCost W S w j ≤ 2 := by
  obtain ⟨j'', hj'', h⟩ := hw
  have hwb : w ∉ boundary W S := notMem_boundary_of_mem_freeOf (h ▸ mem_singleton_self w)
  exact (closeCost_le_two_iff hW hwb).2 ⟨j'', hj'', fun he => hj (he ▸ h), h⟩

/-- A free variable with `c(w, j) ≤ 2` at some `j` is an f1-variable. -/
theorem f1Var_of_closeCost_le_two (hW : ∀ j ∈ S, Function.Injective (W j)) {w : Fin n}
    (hw : w ∉ boundary W S) {j : Fin m} (h : closeCost W S w j ≤ 2) : F1Var W S w := by
  obtain ⟨j', hj', -, h'⟩ := (closeCost_le_two_iff hW hw).1 h
  exact ⟨j', hj', h'⟩

/-- If `j ∈ S` is an f2 constraint with free variables `v, w` and `w` is an f1-variable, then
`s(v, j) ≤ 3`. -/
theorem sideSum_le_three (hW : ∀ j ∈ S, Function.Injective (W j)) {v w : Fin n} {j : Fin m}
    (hj : j ∈ S) (hwv : w ≠ v) (h : freeOf W S j = {v, w}) (hw : F1Var W S w) :
    sideSum W (closeCost W S) v j ≤ 3 := by
  have hv : ∃ r, W j r = v := exists_of_mem_freeOf (by rw [h]; simp)
  obtain ⟨a, b, hab, hav, hbv, hs, -, hF⟩ := local_view hj (hW j hj) hv
  have hw2 : closeCost W S w j ≤ 2 := closeCost_le_two_of_f1Var hW hw fun h' => by
    have : v ∈ ({w} : Finset (Fin n)) := by rw [← h', h]; simp
    exact hwv (mem_singleton.1 this).symm
  have hwm : w ∈ ({v, a, b} : Finset (Fin n)) := by
    have hwF : w ∈ freeOf W S j := by rw [h]; simp
    rw [hF] at hwF
    exact (mem_filter.1 hwF).1
  have hbd : ∀ u ∈ ({v, a, b} : Finset (Fin n)), u ≠ v → u ≠ w → u ∈ boundary W S := by
    intro u hu huv huw
    by_contra hb
    have : u ∈ freeOf W S j := hF ▸ mem_filter.2 ⟨hu, hb⟩
    rw [h, mem_insert, mem_singleton] at this
    tauto
  rw [hs]
  simp only [mem_insert, mem_singleton] at hwm
  rcases hwm with h1 | h1 | h1
  · exact absurd h1 hwv
  · rw [← h1, closeCost_boundary (hbd b (by simp) hbv (by rw [h1]; exact Ne.symm hab))]
    calc _ ≤ (2 : ℕ∞) + 1 := add_le_add hw2 le_rfl
      _ = 3 := by norm_num
  · rw [← h1, closeCost_boundary (hbd a (by simp) hav (by rw [h1]; exact hab))]
    calc _ ≤ (1 : ℕ∞) + 2 := add_le_add le_rfl hw2
      _ = 3 := by norm_num

/-- If `v` is a free variable of `j ∈ S`, `j` is not an f1 with free variable `v`, and `j` is
not an f2 whose other free variable is an f1-variable, then `s(v, j) ≥ 4`. -/
theorem four_le_sideSum (hW : ∀ j ∈ S, Function.Injective (W j)) {v : Fin n} {j : Fin m}
    (hj : j ∈ S) (hv : ∃ r, W j r = v) (hvb : v ∉ boundary W S) (h1 : freeOf W S j ≠ {v})
    (h2 : ∀ w, w ≠ v → freeOf W S j = {v, w} → ¬ F1Var W S w) :
    4 ≤ sideSum W (closeCost W S) v j := by
  obtain ⟨a, b, -, hav, hbv, hs, -, hF⟩ := local_view hj (hW j hj) hv
  rw [hs]
  by_cases ha : a ∈ boundary W S <;> by_cases hb : b ∈ boundary W S
  · exact absurd (by rw [hF]; simp [filter_insert, filter_singleton, hvb, ha, hb]) h1
  · have hF' : freeOf W S j = {v, b} := by
      rw [hF]; simp [filter_insert, filter_singleton, hvb, ha, hb]
    have h3 : ¬ closeCost W S b j ≤ 2 := fun hle =>
      h2 b hbv hF' (f1Var_of_closeCost_le_two hW hb hle)
    calc (4 : ℕ∞) = 1 + 3 := by norm_num
      _ ≤ _ := add_le_add (one_le_closeCost hW a j) (enat_not_le_iff.1 h3)
  · have hF' : freeOf W S j = {v, a} := by
      rw [hF]; simp [filter_insert, filter_singleton, hvb, ha, hb]
    have h3 : ¬ closeCost W S a j ≤ 2 := fun hle =>
      h2 a hav hF' (f1Var_of_closeCost_le_two hW ha hle)
    calc (4 : ℕ∞) = 3 + 1 := by norm_num
      _ ≤ _ := add_le_add (enat_not_le_iff.1 h3) (one_le_closeCost hW b j)
  · calc (4 : ℕ∞) = 2 + 2 := by norm_num
      _ ≤ _ := add_le_add (two_le_closeCost hW ha j) (two_le_closeCost hW hb j)

/-- **`c(v, j) ≤ 3` at a free variable**: iff another constraint `j' ≠ j` of `S` containing `v`
is an f1 with free variable `v`, or an f2 whose other free variable `w` is an f1-variable. -/
theorem closeCost_le_three_iff (hW : ∀ j ∈ S, Function.Injective (W j)) {v : Fin n}
    (hv : v ∉ boundary W S) {j : Fin m} :
    closeCost W S v j ≤ 3 ↔ (∃ j' ∈ S, j' ≠ j ∧ freeOf W S j' = {v}) ∨
      ∃ j' ∈ S, j' ≠ j ∧ ∃ w, w ≠ v ∧ freeOf W S j' = {v, w} ∧ F1Var W S w := by
  constructor
  · intro h
    by_contra hne
    simp only [not_or, not_exists, not_and] at hne
    obtain ⟨hne1, hne2⟩ := hne
    have h4 : 4 ≤ closeCost W S v j := le_closeCost hv fun j' hj' hne' hvj' =>
      four_le_sideSum hW hj' hvj' hv (hne1 j' hj' hne') (hne2 j' hj' hne')
    exact absurd (h4.trans h) (by norm_num)
  · rintro (h | ⟨j', hj', hne, w, hwv, h, hw⟩)
    · exact ((closeCost_le_two_iff hW hv).2 h).trans (by norm_num)
    · have hvj' : ∃ r, W j' r = v := exists_of_mem_freeOf (by rw [h]; simp)
      exact (closeCost_le_sideSum hv hj' hne hvj').trans (sideSum_le_three hW hj' hwv h hw)

/-- **`c(v, j) = 3` at a free variable**: iff `c(v, j) ≠ 2` and another constraint `j' ≠ j` of
`S` containing `v` is an f2 whose other free variable `w` is an f1-variable (the free variable of
an f1 constraint `j''`, necessarily `≠ j'`). -/
theorem closeCost_eq_three_iff (hW : ∀ j ∈ S, Function.Injective (W j)) {v : Fin n}
    (hv : v ∉ boundary W S) {j : Fin m} :
    closeCost W S v j = 3 ↔ closeCost W S v j ≠ 2 ∧
      ∃ j' ∈ S, j' ≠ j ∧ ∃ w, w ≠ v ∧ freeOf W S j' = {v, w} ∧ F1Var W S w := by
  constructor
  · intro h
    refine ⟨by rw [h]; decide, ?_⟩
    rcases (closeCost_le_three_iff hW hv).1 h.le with h' | h'
    · exact absurd ((closeCost_eq_two_iff hW hv).2 h') (by rw [h]; decide)
    · exact h'
  · rintro ⟨h2, h'⟩
    have h3 := (closeCost_le_three_iff hW hv).2 (Or.inr h')
    have h2' := two_le_closeCost hW hv j
    obtain ⟨k, hk⟩ := enat_exists_eq h3
    rw [hk] at h2 h3 h2' ⊢
    norm_cast at h2 h3 h2' ⊢
    omega

end Closing

/-! ## The cost of a constraint -/

section Cost

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {S : Finset (Fin m)}

/-- `cost(j) = c(v, j) + s(v, j)` for each variable `v` of `j ∈ S`. -/
theorem cost_eq_add_sideSum (hW : ∀ j ∈ S, Function.Injective (W j)) {j : Fin m} (hj : j ∈ S)
    {v : Fin n} (hv : ∃ r, W j r = v) :
    cost W S j = closeCost W S v j + sideSum W (closeCost W S) v j := by
  obtain ⟨r, rfl⟩ := hv
  exact cost_eq_add (hW j hj) r

/-- `cost(j) ≥ 3`. -/
theorem three_le_cost (hW : ∀ j ∈ S, Function.Injective (W j)) (j : Fin m) :
    3 ≤ cost W S j := by
  rw [cost, Fin.sum_univ_three]
  calc (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
    _ ≤ _ := add_le_add (add_le_add (one_le_closeCost hW _ _) (one_le_closeCost hW _ _))
      (one_le_closeCost hW _ _)

/-- `cost(j) ≤ 3` iff `j` is an f0 constraint. -/
theorem cost_le_three_iff (hW : ∀ j ∈ S, Function.Injective (W j)) {j : Fin m} (hj : j ∈ S) :
    cost W S j ≤ 3 ↔ freeOf W S j = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨hvj, hvb⟩ := (mem_freeOf_of_mem hj).1 hv
    have h4 : 4 ≤ cost W S j := by
      rw [cost_eq_add_sideSum hW hj hvj]
      calc (4 : ℕ∞) = 2 + 2 := by norm_num
        _ ≤ _ := add_le_add (two_le_closeCost hW hvb j) (two_le_sideSum hW hj hvj)
    exact absurd (h4.trans h) (by norm_num)
  · intro h
    have hb : ∀ r, W j r ∈ boundary W S := fun r => by
      by_contra hb
      have : W j r ∈ freeOf W S j := (mem_freeOf_of_mem hj).2 ⟨⟨r, rfl⟩, hb⟩
      rw [h] at this
      exact notMem_empty _ this
    rw [cost, Fin.sum_univ_three, closeCost_boundary (hb 0), closeCost_boundary (hb 1),
      closeCost_boundary (hb 2)]
    norm_num

/-- **`cost(j) = 3` iff `j` is an f0 constraint.** -/
theorem cost_eq_three_iff (hW : ∀ j ∈ S, Function.Injective (W j)) {j : Fin m} (hj : j ∈ S) :
    cost W S j = 3 ↔ freeOf W S j = ∅ := by
  rw [← cost_le_three_iff hW hj]
  exact ⟨fun h => h.le, fun h => le_antisymm h (three_le_cost hW j)⟩

/-- **`cost(j) = 4` iff `j` is an f1 constraint whose free variable `v` is also the free variable
of another f1 constraint `j' ≠ j` of `S`.** -/
theorem cost_eq_four_iff (hW : ∀ j ∈ S, Function.Injective (W j)) {j : Fin m} (hj : j ∈ S) :
    cost W S j = 4 ↔ ∃ v, freeOf W S j = {v} ∧ ∃ j' ∈ S, j' ≠ j ∧ freeOf W S j' = {v} := by
  constructor
  · intro h
    have hne : freeOf W S j ≠ ∅ := fun h0 => by
      have := (cost_le_three_iff hW hj).2 h0
      rw [h] at this
      exact absurd this (by decide)
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨hvj, hvb⟩ := (mem_freeOf_of_mem hj).1 hv
    have hc := cost_eq_add_sideSum hW hj hvj
    by_cases h1 : freeOf W S j = {v}
    · refine ⟨v, h1, (closeCost_le_two_iff hW hvb).1 ?_⟩
      rw [sideSum_eq_two hW hj h1, h] at hc
      exact enat_le_of_add_le (a := 2) (t := 4) le_rfl hc.symm.le
    · have h5 : 5 ≤ cost W S j := by
        rw [hc]
        calc (5 : ℕ∞) = 2 + 3 := by norm_num
          _ ≤ _ := add_le_add (two_le_closeCost hW hvb j) (three_le_sideSum hW hj hvj hvb h1)
      rw [h] at h5
      exact absurd h5 (by decide)
  · rintro ⟨v, h1, h⟩
    have hv : v ∈ freeOf W S j := by rw [h1]; exact mem_singleton_self v
    obtain ⟨hvj, hvb⟩ := (mem_freeOf_of_mem hj).1 hv
    rw [cost_eq_add_sideSum hW hj hvj, sideSum_eq_two hW hj h1,
      (closeCost_eq_two_iff hW hvb).2 h]
    norm_num

/-- `cost(j) ≤ 4` iff `j` is an f0, or an f1 whose free variable is the free variable of another
f1 constraint of `S`. -/
theorem cost_le_four_iff (hW : ∀ j ∈ S, Function.Injective (W j)) {j : Fin m} (hj : j ∈ S) :
    cost W S j ≤ 4 ↔ freeOf W S j = ∅ ∨
      ∃ v, freeOf W S j = {v} ∧ ∃ j' ∈ S, j' ≠ j ∧ freeOf W S j' = {v} := by
  rw [← cost_le_three_iff hW hj, ← cost_eq_four_iff hW hj]
  constructor
  · intro h
    by_cases h3 : cost W S j ≤ 3
    · exact Or.inl h3
    · obtain ⟨k, hk⟩ := enat_exists_eq h
      rw [hk] at h h3 ⊢
      norm_cast at h h3 ⊢
      omega
  · rintro (h | h)
    · exact h.trans (by norm_num)
    · exact h.le

/-- **`cost(j) ≤ 5`** iff `j` is an f0; or an f1 whose free variable `v` is the free variable of
another f1 constraint of `S`; or an f1 whose free variable `v` lies in an f2 constraint `j'` of
`S` whose other free variable is an f1-variable; or an f2 both of whose free variables are
f1-variables. -/
theorem cost_le_five_iff (hW : ∀ j ∈ S, Function.Injective (W j)) {j : Fin m} (hj : j ∈ S) :
    cost W S j ≤ 5 ↔ freeOf W S j = ∅ ∨
      (∃ v, freeOf W S j = {v} ∧ ((∃ j' ∈ S, j' ≠ j ∧ freeOf W S j' = {v}) ∨
        ∃ j' ∈ S, ∃ w, w ≠ v ∧ freeOf W S j' = {v, w} ∧ F1Var W S w)) ∨
      ∃ v w, v ≠ w ∧ freeOf W S j = {v, w} ∧ F1Var W S v ∧ F1Var W S w := by
  constructor
  · intro h
    by_cases h0 : freeOf W S j = ∅
    · exact Or.inl h0
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 h0
    obtain ⟨hvj, hvb⟩ := (mem_freeOf_of_mem hj).1 hv
    by_cases h1 : freeOf W S j = {v}
    · have hc := cost_eq_add_sideSum hW hj hvj
      rw [sideSum_eq_two hW hj h1] at hc
      have h3 : closeCost W S v j ≤ 3 :=
        enat_le_of_add_le (a := 2) (t := 5) le_rfl (hc ▸ h)
      refine Or.inr (Or.inl ⟨v, h1, ?_⟩)
      rcases (closeCost_le_three_iff hW hvb).1 h3 with h' | ⟨j', hj', -, w, hwv, h', hw⟩
      · exact Or.inl h'
      · exact Or.inr ⟨j', hj', w, hwv, h', hw⟩
    · obtain ⟨a, b, -, hav, hbv, -, hc, hF⟩ := local_view hj (hW j hj) hvj
      rw [hc] at h
      by_cases ha : a ∈ boundary W S <;> by_cases hb : b ∈ boundary W S
      · exact absurd (by rw [hF]; simp [filter_insert, filter_singleton, hvb, ha, hb]) h1
      · have hF' : freeOf W S j = {v, b} := by
          rw [hF]; simp [filter_insert, filter_singleton, hvb, ha, hb]
        rw [closeCost_boundary ha] at h
        have h2v : closeCost W S v j ≤ 2 := enat_le_of_add_le (a := 3) (t := 5)
          (by calc (3 : ℕ∞) = 1 + 2 := by norm_num
                _ ≤ _ := add_le_add le_rfl (two_le_closeCost hW hb j)) h
        have h2b : closeCost W S b j ≤ 2 := enat_le_of_add_le (a := 3) (t := 5)
          (by calc (3 : ℕ∞) = 1 + 2 := by norm_num
                _ ≤ _ := add_le_add le_rfl (two_le_closeCost hW hvb j))
          ((le_of_eq (by ring)).trans h)
        exact Or.inr (Or.inr ⟨v, b, hbv.symm, hF', f1Var_of_closeCost_le_two hW hvb h2v,
          f1Var_of_closeCost_le_two hW hb h2b⟩)
      · have hF' : freeOf W S j = {v, a} := by
          rw [hF]; simp [filter_insert, filter_singleton, hvb, ha, hb]
        rw [closeCost_boundary hb] at h
        have h2v : closeCost W S v j ≤ 2 := enat_le_of_add_le (a := 3) (t := 5)
          (by calc (3 : ℕ∞) = 2 + 1 := by norm_num
                _ ≤ _ := add_le_add (two_le_closeCost hW ha j) le_rfl) h
        have h2a : closeCost W S a j ≤ 2 := enat_le_of_add_le (a := 3) (t := 5)
          (by calc (3 : ℕ∞) = 2 + 1 := by norm_num
                _ ≤ _ := add_le_add (two_le_closeCost hW hvb j) le_rfl)
          ((le_of_eq (by ring)).trans h)
        exact Or.inr (Or.inr ⟨v, a, hav.symm, hF', f1Var_of_closeCost_le_two hW hvb h2v,
          f1Var_of_closeCost_le_two hW ha h2a⟩)
      · have h6 : 6 ≤ closeCost W S v j + (closeCost W S a j + closeCost W S b j) := by
          calc (6 : ℕ∞) = 2 + (2 + 2) := by norm_num
            _ ≤ _ := add_le_add (two_le_closeCost hW hvb j)
              (add_le_add (two_le_closeCost hW ha j) (two_le_closeCost hW hb j))
        exact absurd (h6.trans h) (by decide)
  · rintro (h | ⟨v, h1, h | ⟨j', hj', w, hwv, h', hw⟩⟩ | ⟨v, w, hvw, h, hv, hw⟩)
    · exact ((cost_le_three_iff hW hj).2 h).trans (by norm_num)
    · exact ((cost_eq_four_iff hW hj).2 ⟨v, h1, h⟩).le.trans (by norm_num)
    · have hvm : v ∈ freeOf W S j := by rw [h1]; exact mem_singleton_self v
      obtain ⟨hvj, hvb⟩ := (mem_freeOf_of_mem hj).1 hvm
      have hne : j' ≠ j := by
        rintro rfl
        exact pair_ne_singleton hwv (h'.symm.trans h1)
      have h3 := (closeCost_le_three_iff hW hvb).2 (Or.inr ⟨j', hj', hne, w, hwv, h', hw⟩)
      rw [cost_eq_add_sideSum hW hj hvj, sideSum_eq_two hW hj h1]
      calc _ ≤ (3 : ℕ∞) + 2 := add_le_add h3 le_rfl
        _ = 5 := by norm_num
    · have hvj : ∃ r, W j r = v := exists_of_mem_freeOf (by rw [h]; simp)
      have h2 : closeCost W S v j ≤ 2 := closeCost_le_two_of_f1Var hW hv
        (by rw [h]; exact pair_ne_singleton hvw.symm)
      rw [cost_eq_add_sideSum hW hj hvj]
      calc _ ≤ (2 : ℕ∞) + 3 := add_le_add h2 (sideSum_le_three hW hj hvw.symm h hw)
        _ = 5 := by norm_num

end Cost

/-! ## The side constant `L_S` -/

section Lside

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {S : Finset (Fin m)}

/-- `L_S = ⊤` on the empty side. -/
theorem Lside_empty : Lside W (∅ : Finset (Fin m)) = ⊤ := by
  simp [Lside]

/-- `t ≤ L_S` iff `t ≤ cost(j)` for every `j ∈ S`. -/
theorem le_Lside_iff {t : ℕ∞} : t ≤ Lside W S ↔ ∀ j ∈ S, t ≤ cost W S j :=
  le_iInf₂_iff

/-- `L_S ≥ 3`. -/
theorem three_le_Lside (hW : ∀ j ∈ S, Function.Injective (W j)) : 3 ≤ Lside W S :=
  le_Lside_iff.2 fun j _ => three_le_cost hW j

/-- The configuration "an f1 constraint `j` with free variable `v`, and an f2 constraint `j'` of
`S` with free variables `v, w`, `w` an f1-variable" is the configuration "an f2 constraint of `S`
both of whose free variables are f1-variables", seen from `j` instead of `j'`. -/
theorem exists_f1_f2_iff :
    (∃ j ∈ S, ∃ v, freeOf W S j = {v} ∧
      ∃ j' ∈ S, ∃ w, w ≠ v ∧ freeOf W S j' = {v, w} ∧ F1Var W S w) ↔
    ∃ j' ∈ S, ∃ v w, v ≠ w ∧ freeOf W S j' = {v, w} ∧ F1Var W S v ∧ F1Var W S w := by
  constructor
  · rintro ⟨j, hj, v, h1, j', hj', w, hwv, h2, hw⟩
    exact ⟨j', hj', v, w, hwv.symm, h2, ⟨j, hj, h1⟩, hw⟩
  · rintro ⟨j', hj', v, w, hvw, h2, ⟨j, hj, h1⟩, hw⟩
    exact ⟨j, hj, v, h1, j', hj', w, hvw.symm, h2, hw⟩

/-- **`L_S ≥ 4` iff `S` has no f0 constraint.** -/
theorem four_le_Lside_iff (hW : ∀ j ∈ S, Function.Injective (W j)) :
    4 ≤ Lside W S ↔ ∀ j ∈ S, freeOf W S j ≠ ∅ := by
  rw [le_Lside_iff]
  refine forall₂_congr fun j hj => ?_
  rw [ne_eq, ← cost_le_three_iff hW hj]
  exact (enat_not_le_iff (t := 3)).symm

/-- **`L_S ≥ 5`** iff (i) `S` has no f0 constraint and (ii) no variable is the free variable of
two distinct f1 constraints of `S`. -/
theorem five_le_Lside_iff (hW : ∀ j ∈ S, Function.Injective (W j)) :
    5 ≤ Lside W S ↔ (∀ j ∈ S, freeOf W S j ≠ ∅) ∧
      ∀ j₁ ∈ S, ∀ j₂ ∈ S, ∀ v, freeOf W S j₁ = {v} → freeOf W S j₂ = {v} → j₁ = j₂ := by
  rw [le_Lside_iff]
  constructor
  · intro h
    refine ⟨fun j hj h0 => ?_, fun j₁ hj₁ j₂ hj₂ v h₁ h₂ => ?_⟩
    · exact absurd ((h j hj).trans ((cost_le_three_iff hW hj).2 h0)) (by decide)
    · by_contra hne
      have := (cost_eq_four_iff hW hj₁).2 ⟨v, h₁, j₂, hj₂, Ne.symm hne, h₂⟩
      exact absurd ((h j₁ hj₁).trans this.le) (by decide)
  · rintro ⟨h0, h1⟩ j hj
    refine (enat_not_le_iff (t := 4)).1 fun h => ?_
    rcases (cost_le_four_iff hW hj).1 h with h' | ⟨v, h₁, j', hj', hne, h₂⟩
    · exact h0 j hj h'
    · exact hne (h1 j' hj' j hj v h₂ h₁)

/-- **`L_S ≥ 6`** iff (i) `S` has no f0 constraint, (ii) no variable is the free variable of two
distinct f1 constraints of `S`, and (iii) no f2 constraint of `S` has both of its free variables
f1-variables. -/
theorem six_le_Lside_iff (hW : ∀ j ∈ S, Function.Injective (W j)) :
    6 ≤ Lside W S ↔ (∀ j ∈ S, freeOf W S j ≠ ∅) ∧
      (∀ j₁ ∈ S, ∀ j₂ ∈ S, ∀ v, freeOf W S j₁ = {v} → freeOf W S j₂ = {v} → j₁ = j₂) ∧
      ∀ j ∈ S, ∀ v w, v ≠ w → freeOf W S j = {v, w} → ¬ (F1Var W S v ∧ F1Var W S w) := by
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := (five_le_Lside_iff hW).1 (le_trans (by decide) h)
    refine ⟨h0, h1, fun j hj v w hvw hF ⟨hv, hw⟩ => ?_⟩
    have := (cost_le_five_iff hW hj).2 (Or.inr (Or.inr ⟨v, w, hvw, hF, hv, hw⟩))
    exact absurd ((le_Lside_iff.1 h j hj).trans this) (by decide)
  · rintro ⟨h0, h1, h2⟩
    refine le_Lside_iff.2 fun j hj => (enat_not_le_iff (t := 5)).1 fun h => ?_
    rcases (cost_le_five_iff hW hj).1 h with
      h' | ⟨v, h₁, ⟨j', hj', hne, h₂⟩ | ⟨j', hj', w, hwv, h₂, hw⟩⟩ | ⟨v, w, hvw, hF, hv, hw⟩
    · exact h0 j hj h'
    · exact hne (h1 j' hj' j hj v h₂ h₁)
    · exact h2 j' hj' v w hwv.symm h₂ ⟨⟨j, hj, h₁⟩, hw⟩
    · exact h2 j hj v w hvw hF ⟨hv, hw⟩

/-- `L_S = 3` iff `S` has an f0 constraint. -/
theorem Lside_eq_three_iff (hW : ∀ j ∈ S, Function.Injective (W j)) :
    Lside W S = 3 ↔ ∃ j ∈ S, freeOf W S j = ∅ := by
  refine (enat_eq_iff (t := 3) (three_le_Lside hW)).trans ?_
  change ¬ 4 ≤ Lside W S ↔ _
  rw [four_le_Lside_iff hW]
  push Not
  exact Iff.rfl

/-- `L_S = 4` iff `S` has no f0 constraint and two distinct f1 constraints of `S` share their
free variable. -/
theorem Lside_eq_four_iff (hW : ∀ j ∈ S, Function.Injective (W j)) :
    Lside W S = 4 ↔ (∀ j ∈ S, freeOf W S j ≠ ∅) ∧
      ∃ j₁ ∈ S, ∃ j₂ ∈ S, ∃ v, j₁ ≠ j₂ ∧ freeOf W S j₁ = {v} ∧ freeOf W S j₂ = {v} := by
  constructor
  · intro h
    have h4 : 4 ≤ Lside W S := h.ge
    refine ⟨(four_le_Lside_iff hW).1 h4, ?_⟩
    by_contra hne
    push Not at hne
    have h5 := (five_le_Lside_iff hW).2 ⟨(four_le_Lside_iff hW).1 h4,
      fun j₁ hj₁ j₂ hj₂ v h₁ h₂ => by_contra fun h' => hne j₁ hj₁ j₂ hj₂ v h' h₁ h₂⟩
    rw [h] at h5
    exact absurd h5 (by decide)
  · rintro ⟨h0, j₁, hj₁, j₂, hj₂, v, hne, h₁, h₂⟩
    refine (enat_eq_iff (t := 4) ((four_le_Lside_iff hW).2 h0)).2 fun h5 => ?_
    exact hne (((five_le_Lside_iff hW).1 h5).2 j₁ hj₁ j₂ hj₂ v h₁ h₂)

/-- `L_S = 5` iff (i) `S` has no f0 constraint, (ii) no variable is the free variable of two
distinct f1 constraints of `S`, and some f2 constraint of `S` has both of its free variables
f1-variables. -/
theorem Lside_eq_five_iff (hW : ∀ j ∈ S, Function.Injective (W j)) :
    Lside W S = 5 ↔ (∀ j ∈ S, freeOf W S j ≠ ∅) ∧
      (∀ j₁ ∈ S, ∀ j₂ ∈ S, ∀ v, freeOf W S j₁ = {v} → freeOf W S j₂ = {v} → j₁ = j₂) ∧
      ∃ j ∈ S, ∃ v w, v ≠ w ∧ freeOf W S j = {v, w} ∧ F1Var W S v ∧ F1Var W S w := by
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := (five_le_Lside_iff hW).1 h.ge
    refine ⟨h0, h1, ?_⟩
    by_contra hne
    push Not at hne
    have h6 := (six_le_Lside_iff hW).2 ⟨h0, h1, fun j hj v w hvw hF ⟨hv, hw⟩ =>
      hne j hj v w hvw hF hv hw⟩
    rw [h] at h6
    exact absurd h6 (by decide)
  · rintro ⟨h0, h1, j, hj, v, w, hvw, hF, hv, hw⟩
    refine (enat_eq_iff (t := 5) ((five_le_Lside_iff hW).2 ⟨h0, h1⟩)).2 fun h6 => ?_
    exact ((six_le_Lside_iff hW).1 h6).2.2 j hj v w hvw hF ⟨hv, hw⟩

end Lside

/-! ## Stuck trees: at most `C − 2` constraints -/

section Trees

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {S : Finset (Fin m)}

/-- A closing tree of cost `c` uses at most `c − 1` host constraints (its cover tree, a binary
tree with `c` leaves, has exactly `c − 1` constraint nodes). -/
theorem card_add_one_le_of_closes (hW : ∀ j ∈ S, Function.Injective (W j)) {v : Fin n}
    {j : Fin m} {I : Finset (Fin m)} {P : Finset (Fin n)} {c : ℕ}
    (hD : Closes W S v j I P c) : I.card + 1 ≤ c := by
  induction hD with
  | leaf _ => simp
  | @node v j j' I P c hv hj' hne hvj' h ih =>
    obtain ⟨r₀, rfl⟩ := hvj'
    have hR : (univ.filter fun r => W j' r ≠ W j' r₀) = univ.erase r₀ := by
      ext r
      simp [(hW j' hj').ne_iff]
    rw [hR]
    have ih' : ∀ r ∈ univ.erase r₀, (I r).card + 1 ≤ c r := fun r hr =>
      ih r ((hW j' hj').ne (ne_of_mem_erase hr))
    have h1 := card_insert_le j' ((univ.erase r₀).biUnion I)
    have h2 := card_biUnion_le (s := univ.erase r₀) (t := I)
    have h3 : ∑ r ∈ univ.erase r₀, ((I r).card + 1) = ∑ r ∈ univ.erase r₀, (I r).card + 2 := by
      rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _)]
      simp
    have h4 := sum_le_sum ih'
    omega

/-- **Projection of a cover stuck tree, with its size.** Closing trees of the three variables of
`j ∈ S`, of total cost `C`, project to a set `I ⊆ S` containing `j` with `P(I) ⊆ ∂S`,
`|P(I)| ≤ C` and at most `C − 2` constraints. -/
theorem exists_stuck_card_of_closes (hW : ∀ j ∈ S, Function.Injective (W j)) {j : Fin m}
    (hj : j ∈ S) {I : Fin 3 → Finset (Fin m)} {P : Fin 3 → Finset (Fin n)} {c : Fin 3 → ℕ}
    (h : ∀ r, Closes W S (W j r) j (I r) (P r) (c r)) :
    ∃ I' ⊆ S, j ∈ I' ∧ privates W I' ⊆ boundary W S ∧ (privates W I').card ≤ ∑ r, c r ∧
      I'.card + 2 ≤ ∑ r, c r := by
  refine ⟨insert j (univ.biUnion I), insert_subset hj (biUnion_subset.2 fun r _ => (h r).inv.1),
    mem_insert_self _ _, ?_⟩
  have hP : privates W (insert j (univ.biUnion I)) ⊆ univ.biUnion P := by
    intro u hu
    rcases glue (fun r _ => (h r).inv.2.2.2.1) (fun r _ => (h r).inv.2.2.2.2)
      (mem_vars_of_mem_privates hu) with h' | h' | ⟨r, hr, -⟩
    · exact h'
    · exact absurd hu (not_mem_privates_of_twice h')
    · exact absurd (mem_univ r) hr
  refine ⟨hP.trans (biUnion_subset.2 fun r _ => (h r).inv.2.1), (card_le_card hP).trans ?_, ?_⟩
  · exact card_biUnion_le.trans (sum_le_sum fun r _ => (h r).inv.2.2.1)
  · have h1 := card_insert_le j (univ.biUnion I)
    have h2 := card_biUnion_le (s := univ) (t := I)
    have h3 : ∑ r, ((I r).card + 1) = ∑ r, (I r).card + 3 := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
      simp
    have h4 := sum_le_sum fun r (_ : r ∈ univ) => card_add_one_le_of_closes hW (h r)
    omega

/-- **Lemma 1 with the size of the stuck set.** If `cost(j) ≤ C` for some `j ∈ S`, there is
`I ⊆ S` containing `j` with `P(I) ⊆ ∂S`, `|P(I)| ≤ C` and `|I| ≤ C − 2`. -/
theorem exists_stuck_card_of_cost_le (hW : ∀ j ∈ S, Function.Injective (W j)) {j : Fin m}
    (hj : j ∈ S) {C : ℕ} (h : cost W S j ≤ C) :
    ∃ I ⊆ S, j ∈ I ∧ privates W I ⊆ boundary W S ∧ (privates W I).card ≤ C ∧ I.card + 2 ≤ C := by
  have hle : ∑ r, treeCost W S (W j r) j ≤ C :=
    (sum_le_sum fun r _ => treeCost_le_closeCost (W j r) j).trans h
  have hfin : ∀ r, treeCost W S (W j r) j ≠ ⊤ := fun r htop => by
    have : ∑ r, treeCost W S (W j r) j = ⊤ := ENat.sum_eq_top.2 ⟨r, mem_univ _, htop⟩
    rw [this] at hle
    exact ENat.natCast_ne_top C (top_le_iff.1 hle)
  choose I P hIP hc using fun r => exists_closes_of_treeCost_ne_top (hfin r)
  obtain ⟨I', hI'S, hjI', hP, hcard, hsize⟩ := exists_stuck_card_of_closes hW hj hIP
  have hsum : ∑ r, (treeCost W S (W j r) j).toNat ≤ C := by
    have : ((∑ r, (treeCost W S (W j r) j).toNat : ℕ) : ℕ∞) ≤ C := by
      rw [Nat.cast_sum]
      exact (le_of_eq (sum_congr rfl fun r _ => (hc r).symm)).trans hle
    exact ENat.natCast_le_natCast.1 this
  exact ⟨I', hI'S, hjI', hP, hcard.trans hsum, hsize.trans hsum⟩

end Trees

/-! ## Non-vacuity: a side with `L_S = 5` and a side with `L_S = 6` -/

section Examples

/-- A host on the variables `v, w, a, b, c` (`0, …, 4`): `j₀ = (v, a, b)`, `j₁ = (w, a, b)`,
`j₂ = (v, w, a)` and `j₃ = (a, b, c)`. -/
def hostFive : Fin 4 → Fin 3 → Fin 5 :=
  ![![0, 2, 3], ![1, 2, 3], ![0, 1, 2], ![2, 3, 4]]

/-- The side `{j₀, j₁, j₂}`: `∂S = {a, b}`, two f1 constraints `j₀, j₁` (free variables `v`, `w`)
and one f2 constraint `j₂` whose free variables `v, w` are both f1-variables. -/
def sideFive : Finset (Fin 4) := {0, 1, 2}

/-- **A side with `L_S = 5`.** -/
theorem Lside_hostFive : Lside hostFive sideFive = 5 :=
  (Lside_eq_five_iff (by decide)).2 (by decide)

/-- A host on the variables `v, w, x, a, b, c` (`0, …, 5`): `j₀ = (v, a, b)`, `j₁ = (v, w, a)`,
`j₂ = (w, x, a)`, `j₃ = (x, a, b)` and `j₄ = (a, b, c)`. -/
def hostSix : Fin 5 → Fin 3 → Fin 6 :=
  ![![0, 3, 4], ![0, 1, 3], ![1, 2, 3], ![2, 3, 4], ![3, 4, 5]]

/-- The side `{j₀, j₁, j₂, j₃}`: `∂S = {a, b}`, two f1 constraints `j₀, j₃` (free variables `v`,
`x`) and two f2 constraints `j₁, j₂` (free variables `v, w` and `w, x`); `w` is not an
f1-variable. -/
def sideSix : Finset (Fin 5) := {0, 1, 2, 3}

/-- **A side with `L_S = 6`**: `L_S ≥ 6` by `six_le_Lside_iff`, and
`cost(j₁) = c(v, j₁) + c(w, j₁) + c(a, j₁) ≤ 2 + 3 + 1`. -/
theorem Lside_hostSix : Lside hostSix sideSix = 6 := by
  have hW : ∀ j ∈ sideSix, Function.Injective (hostSix j) := by decide
  refine le_antisymm ?_ ((six_le_Lside_iff hW).2 ⟨by decide, by decide, by decide⟩)
  have h0 : closeCost hostSix sideSix 0 1 ≤ 2 :=
    (closeCost_le_two_iff hW (by decide)).2 ⟨0, by decide, by decide, by decide⟩
  have h1 : closeCost hostSix sideSix 1 1 ≤ 3 :=
    (closeCost_le_three_iff hW (by decide)).2
      (Or.inr ⟨2, by decide, by decide, 2, by decide, by decide, by decide⟩)
  have h3 : closeCost hostSix sideSix 3 1 = 1 := closeCost_boundary (by decide) 1
  calc Lside hostSix sideSix ≤ cost hostSix sideSix 1 := iInf₂_le 1 (by decide)
    _ = closeCost hostSix sideSix 0 1 + closeCost hostSix sideSix 1 1 +
        closeCost hostSix sideSix 3 1 := by
      rw [cost, Fin.sum_univ_three]
      rfl
    _ ≤ 2 + 3 + 1 := by rw [h3]; exact add_le_add (add_le_add h0 h1) le_rfl
    _ = 6 := by norm_num

end Examples

end CostLocal

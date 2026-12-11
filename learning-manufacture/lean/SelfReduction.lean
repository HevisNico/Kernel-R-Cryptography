import WordGauge

/-! # Search to decision for the erased bit: forced decisions and the reading gadget on `A₅`

Formalises the finite core of a search-to-decision argument for the erased bit on designed `A₅`
hosts. Part 1 is the adaptive self-reduction: for any predicate `φ` on `n` bits, an oracle that
is exact only on the forced decisions (those where exactly one of the two branches can still be
completed to a satisfying assignment) is enough to build a satisfying assignment greedily, so
satisfiability is decided by `n` oracle calls and one evaluation of `φ`. No uniqueness of the
satisfying assignment is assumed: at a non-forced prefix the oracle may answer anything. Part 2
is the reading gadget over `A₅`: with `y = (0 1 2)` and `z ∈ {1, (2 3 4)}`, the equation
`x y z = 1` has the unique solution `x = z⁻¹ y⁻¹`, the read letter is `x z y = z⁻¹ y⁻¹ z y`, and
the planted bit `bitA5` of `WordGauge.lean` reads `z` off that letter; the letter and its bit
are computed in both conventions for the product of permutations. Part 3 is the four-copy
padding of a system of three-variable product equations, which forces the four copies of a
chosen variable to agree and preserves its completions.

Setting. Part 1: `φ : (Fin n → Bool) → Bool`. A prefix is a list `p : List Bool`, the values of
the first `|p|` variables; `x` extends `p` if `p` is a prefix of `List.ofFn x = [x 0, …, x (n-1)]`.
`Ext φ p`: some `x` extending `p` has `φ x = true`. The decision at `p` (with `|p| < n`) is
forced, `Forced φ p`, if exactly one of `Ext φ (p ++ [false])` and `Ext φ (p ++ [true])` holds
(`Xor`). An oracle `O : List Bool → Bool` is exact on forced decisions, `ExactOnForced φ O`, if
`Ext φ (p ++ [O p])` whenever `|p| < n` and the decision at `p` is forced. `greedyPrefix O k` is
the prefix `a₀ … a_{k-1}` with `a_k = O (a₀ … a_{k-1})`, and `greedy O n i = a_i`.
`forcedAnswer φ p` is the partial specification: `some b` if exactly the branch `b` extends,
`none` otherwise.
Part 2: `G` is a group; `readX y z = z⁻¹ y⁻¹` and `readLetter y z = readX y z · z · y`. On `A₅`
(`A5 = alternatingGroup (Fin 5)`, 0-based points) the product is that of `Equiv.Perm`:
`(σ τ)(i) = σ(τ(i))`, `τ` applied first. A cycle `(a b c)` is the permutation `a ↦ b ↦ c ↦ a`
(Mathlib's `c[a, b, c]`), in both conventions. `yRead = (0 1 2)`, `zRead = (2 3 4)`,
`c124 = (1 2 4)`, `c123 = (1 2 3)`, `c032 = (0 3 2)`, `c042 = (0 4 2)`. The opposite convention,
`(σ ⋆ τ)(i) = τ(σ(i))`, `σ` applied first, is the group `A5ᵐᵒᵖ`: `op σ * op τ = op (τ σ)`, so an
element of `A5ᵐᵒᵖ` is read through `unop` as the same function. `rankA5 g` is the index of the
one-line notation `[g 0, …, g 4]` in `evenLex` (`WordGauge.lean`).
Part 3: an equation `e : Eqn V G` is `s(a) s(b) s(c) = g` with scope `(a, b, c)` and target `g`;
a system is `S : ι → Eqn V G`. `pad S w` lives on `PadVar V`: four copies `copy k v`
(`k : Fin 4`) of every variable and two fresh variables `freshA`, `freshB`; its equations are the
four copies of every equation of `S` and the four lines `w_k · A · B = 1`. `padExt s w` copies
`s` into the four copies and sets `A = 1`, `B = s(w)⁻¹`.

Main results
1. The invariant. `ext_iff_or`: for `|p| < n`, `Ext φ p ↔ Ext φ (p ++ [false]) ∨
   Ext φ (p ++ [true])`; **`ext_append_oracle`**: if `Ext φ p`, `|p| < n` and `O` is exact on
   forced decisions, then `Ext φ (p ++ [O p])` (both branches extend: any answer; exactly one:
   `O` is right; neither: contradicts `Ext φ p`).
2. The greedy assignment. `length_greedyPrefix`, `greedyPrefix_prefix`, `ofFn_greedy`;
   `greedy_apply`: `a_i = O (a₀ … a_{i-1})`; `ext_greedyPrefix`: under exactness, if `φ` is
   satisfiable every greedy prefix extends; **`greedy_iff`**: if `O` is exact on forced decisions,
   `φ (greedy O n) = true ↔ ∃ x, φ x = true`.
3. Arbitrary answers off the forced decisions. `exactOnForced_iff`: `O` is exact on forced
   decisions iff it agrees with `forcedAnswer φ` wherever that is defined;
   **`greedy_iff_of_agree`**: every oracle agreeing with the partial specification decides
   satisfiability through the greedy assignment.
4. The reading equation, in every group. `readX_mul_mul`, `mul_mul_eq_one_iff`:
   `x y z = 1 ↔ x = z⁻¹ y⁻¹`; `existsUnique_mul_mul_eq_one`; `readLetter_eq`:
   `x z y = z⁻¹ y⁻¹ z y`; `readLetter_of_mul_mul_eq_one`; `readLetter_one`: the letter is `1` for
   `z = 1`; `unop_readLetter_op`: in the opposite group the letter is `y z y⁻¹ z⁻¹`.
5. The letters on `A₅`. `coe_yRead`, `coe_zRead`, `coe_c124`, … (cycle notation) and
   `ofFn_letters` (one-line notation); `readX_yRead_one`: `x = y⁻¹` for `z = 1`;
   `readX_yRead_zRead`: `x = α⁻¹` for `z = (2 3 4)`; **`readLetter_zRead`**: in Lean's
   convention the letter for `z = (2 3 4)` is `(1 2 4)`; `readLetter_zRead_inv`: for `z⁻¹` it is
   `(1 2 3)`; **`readLetter_op_zRead`**: in the opposite convention it is `(0 3 2)`;
   `readLetter_op_zRead_inv`: for `z⁻¹` it is `(0 4 2)`.
6. The bits. `bitA5_eq_getD`: `bitA5 g` is the table entry at `rankA5 g`; `rankA5_letters`: the
   ranks of `1`, `(1 2 4)`, `(1 2 3)`, `(0 3 2)`, `(0 4 2)` are `0`, `5`, `4`, `39`, `51`;
   `evenLex_letters`, `tableBits_letters`; `bitA5_letters`: their bits are `0`, `1`, `1`, `0`, `1`;
   **`bitA5_readLetter`**: in Lean's convention, for `z ∈ {1, (2 3 4)}`,
   `b(x z y) = [z = (2 3 4)]`, with `x` the unique solution of `x y z = 1`;
   **`bitA5_readLetter_op`**: in the opposite convention the letter for `z = (2 3 4)` has bit `0`,
   the bit of `1`, so the gadget does not read `z` there; `bitA5_readLetter_op_inv`: with `z⁻¹` in
   place of `z` it reads it (`b = 1`).
7. The four-copy padding. **`pad_forces`**: every solution of `pad S w` has
   `w₀ = w₁ = w₂ = w₃`; **`solves_restrict`**: every copy of a solution of `pad S w` solves `S`;
   **`solves_padExt`**: every solution of `S` extends; `padExt_restrict`: the extension restricts
   back to `s`; `padExt_injective`; **`exists_pad_iff`**: `S` has a solution with `s(w) = g` iff
   `pad S w` has one with `w₀ = g`.

Remarks
- **The submitted claim holds in Lean's convention.** With `(σ τ)(i) = σ(τ(i))`, `x z y` is `1`
  for `z = 1` and `(1 2 4)` for `z = (2 3 4)`, one-line `[0, 2, 4, 3, 1]`, at indices `0` and `5`
  of `evenLex`, with bits `0` and `1`. In the opposite convention, `σ` applied first, the letter
  for `z = (2 3 4)` is `(0 3 2)`, one-line `[3, 1, 0, 2, 4]`, at index `39` with bit `0`: the
  claim fails there. Replacing `z` by `z⁻¹ = (2 4 3)` restores it in the opposite convention: the
  letter is `(0 4 2)`, one-line `[4, 1, 0, 3, 2]`, index `51`, bit `1`; in Lean's convention the
  letter for `z⁻¹` is `(1 2 3)`, one-line `[0, 2, 3, 1, 4]`, index `4`, bit `1`, so both choices
  read `z` there.
- **Exactness only where it matters.** `ExactOnForced` constrains the oracle only at forced
  decisions. If both branches extend, either answer keeps a completion; if neither extends, the
  current prefix has no completion, which the invariant excludes along the greedy run. Hence a
  unique satisfying assignment is not needed; under uniqueness every decision along the solution
  is forced, and `ExactOnForced` is then a condition on `n` prefixes only.
- **The cost.** The greedy run asks the oracle at the `n` prefixes `greedyPrefix O k`, `k < n`,
  adaptively (`greedy_apply`), then evaluates `φ` once.
- The padding is stated for abstract systems of three-variable product equations with
  constants; the hosts carrying it (`hostMap`, `HostMap.lean`) are not built here.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only; the
finite checks on `A₅` are by `decide` and `decide +kernel`. Not formalised: the oracle itself
(an exact membership or bit predictor on designed hosts), the encoding of the erased bit as a
predicate `φ`, and the probabilistic statements.
-/

namespace SelfReduction

open Equiv MulOpposite WordGauge

/-! ## Part 1. Adaptive self-reduction with an oracle exact on forced decisions -/

section Search

variable {n : ℕ} (φ : (Fin n → Bool) → Bool)

/-- `Ext φ p`: some assignment extending the prefix `p` satisfies `φ`. -/
def Ext (p : List Bool) : Prop := ∃ x : Fin n → Bool, p <+: List.ofFn x ∧ φ x = true

/-- The decision at `p` is forced: exactly one of the two branches extends. -/
def Forced (p : List Bool) : Prop := Xor (Ext φ (p ++ [false])) (Ext φ (p ++ [true]))

/-- The oracle `O` is exact on forced decisions: at every forced decision of a prefix of length
`< n`, its answer extends. -/
def ExactOnForced (O : List Bool → Bool) : Prop :=
  ∀ p : List Bool, p.length < n → Forced φ p → Ext φ (p ++ [O p])

/-- The greedy prefix `a₀ … a_{k-1}`, `a_k = O (a₀ … a_{k-1})`. -/
def greedyPrefix (O : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => greedyPrefix O k ++ [O (greedyPrefix O k)]

/-- The greedy assignment `i ↦ a_i`. -/
def greedy (O : List Bool → Bool) (n : ℕ) : Fin n → Bool :=
  fun i => (greedyPrefix O n).getD i false

open Classical in
/-- The partial specification of the forced answers: `some b` if exactly the branch `b`
extends, `none` otherwise. -/
noncomputable def forcedAnswer (p : List Bool) : Option Bool :=
  if Ext φ (p ++ [false]) ∧ ¬ Ext φ (p ++ [true]) then some false
  else if Ext φ (p ++ [true]) ∧ ¬ Ext φ (p ++ [false]) then some true else none

variable {φ}

/-- The empty prefix extends iff `φ` is satisfiable. -/
theorem ext_nil : Ext φ [] ↔ ∃ x, φ x = true :=
  ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, List.nil_prefix, hx⟩⟩

/-- An extending prefix has length at most `n`. -/
theorem length_le_of_ext {p : List Bool} (h : Ext φ p) : p.length ≤ n := by
  obtain ⟨x, hx, -⟩ := h
  simpa using hx.length_le

/-- If `p ++ q` extends, so does `p`. -/
theorem ext_of_ext_append {p q : List Bool} (h : Ext φ (p ++ q)) : Ext φ p := by
  obtain ⟨x, hx, hφ⟩ := h
  exact ⟨x, (List.prefix_append p q).trans hx, hφ⟩

/-- A prefix of `l` shorter than `l`, followed by the next entry of `l`, is a prefix of `l`. -/
theorem append_getElem_prefix {α : Type*} {p l : List α} (hp : p <+: l)
    (h : p.length < l.length) : p ++ [l[p.length]] <+: l := by
  rw [List.prefix_iff_eq_take] at hp ⊢
  rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem h, ← hp]

/-- For `|p| < n`, `p` extends iff one of its two branches does. -/
theorem ext_iff_or {p : List Bool} (hp : p.length < n) :
    Ext φ p ↔ Ext φ (p ++ [false]) ∨ Ext φ (p ++ [true]) := by
  refine ⟨fun ⟨x, hx, hφ⟩ => ?_, fun h => h.elim ext_of_ext_append ext_of_ext_append⟩
  have hl : p.length < (List.ofFn x).length := by rwa [List.length_ofFn]
  have hb := append_getElem_prefix hx hl
  cases hc : (List.ofFn x)[p.length]
  · rw [hc] at hb
    exact Or.inl ⟨x, hb, hφ⟩
  · rw [hc] at hb
    exact Or.inr ⟨x, hb, hφ⟩

/-- **The invariant.** If `p` extends, `|p| < n` and `O` is exact on forced decisions, then
`p ++ [O p]` extends: if both branches extend any answer works, if exactly one does the decision
is forced and `O` is right, and if neither does `p` would not extend. -/
theorem ext_append_oracle {O : List Bool → Bool} (hO : ExactOnForced φ O) {p : List Bool}
    (hp : Ext φ p) (hl : p.length < n) : Ext φ (p ++ [O p]) := by
  by_cases h0 : Ext φ (p ++ [false]) <;> by_cases h1 : Ext φ (p ++ [true])
  · cases O p
    · exact h0
    · exact h1
  · exact hO p hl (Or.inl ⟨h0, h1⟩)
  · exact hO p hl (Or.inr ⟨h1, h0⟩)
  · exact absurd ((ext_iff_or hl).mp hp) (by simp only [h0, h1, or_self, not_false_eq_true])

/-- A full extending prefix is a satisfying assignment. -/
theorem apply_of_ext_length {p : List Bool} (hp : Ext φ p) (hl : p.length = n) :
    φ (fun i => p.getD i false) = true := by
  obtain ⟨x, hx, hφ⟩ := hp
  obtain rfl : p = List.ofFn x := hx.eq_of_length (by rw [hl, List.length_ofFn])
  convert hφ using 2
  funext i
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]

variable (O : List Bool → Bool)

/-- The greedy prefix `greedyPrefix O k` has length `k`. -/
@[simp] theorem length_greedyPrefix (k : ℕ) : (greedyPrefix O k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [greedyPrefix, List.length_append, ih, List.length_singleton]

/-- The greedy prefixes increase. -/
theorem greedyPrefix_prefix {k m : ℕ} (h : k ≤ m) : greedyPrefix O k <+: greedyPrefix O m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => exact ih.trans (List.prefix_append _ _)

/-- The greedy assignment, as a list, is the greedy prefix of length `n`. -/
theorem ofFn_greedy (n : ℕ) : List.ofFn (greedy O n) = greedyPrefix O n := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn, greedy, List.getD_eq_getElem _ _ h₂]

/-- **The greedy rule**: `a_i = O (a₀ … a_{i-1})`. -/
theorem greedy_apply {n : ℕ} (i : Fin n) :
    greedy O n i = O ((List.ofFn (greedy O n)).take i) := by
  have hp := greedyPrefix_prefix O (Nat.succ_le_of_lt i.2)
  have hi : (i : ℕ) < (greedyPrefix O (i + 1)).length := by simp
  have ht : (greedyPrefix O n).take i = greedyPrefix O i := by
    have := (List.prefix_iff_eq_take.mp ((greedyPrefix_prefix O i.2.le))).symm
    rwa [length_greedyPrefix] at this
  rw [ofFn_greedy, ht, greedy, List.getD_eq_getElem _ _ (by simp), ← hp.getElem hi]
  simp [greedyPrefix]

variable {O}

/-- Under exactness, if `φ` is satisfiable, every greedy prefix of length `≤ n` extends. -/
theorem ext_greedyPrefix (hO : ExactOnForced φ O) (hφ : ∃ x, φ x = true) :
    ∀ k ≤ n, Ext φ (greedyPrefix O k)
  | 0, _ => ext_nil.mpr hφ
  | k + 1, hk => ext_append_oracle hO (ext_greedyPrefix hO hφ k (by omega))
      (by rw [length_greedyPrefix]; omega)

/-- **Search to decision with an oracle exact on forced decisions.** If `O` is exact on forced
decisions, the greedy assignment satisfies `φ` iff `φ` is satisfiable: `n` adaptive oracle calls
and one evaluation of `φ` decide satisfiability. No uniqueness is assumed. -/
theorem greedy_iff (hO : ExactOnForced φ O) : φ (greedy O n) = true ↔ ∃ x, φ x = true :=
  ⟨fun h => ⟨_, h⟩, fun h =>
    apply_of_ext_length (ext_greedyPrefix hO h n le_rfl) (length_greedyPrefix O n)⟩

/-- The oracles exact on forced decisions are exactly those agreeing with the partial
specification `forcedAnswer φ` on the prefixes of length `< n`. -/
theorem exactOnForced_iff : ExactOnForced φ O ↔
    ∀ p b, p.length < n → forcedAnswer φ p = some b → O p = b := by
  constructor
  · intro hO p b hl hb
    unfold forcedAnswer at hb
    split_ifs at hb with h0 h1 <;> cases hb
    · cases hc : O p
      · rfl
      · have := hO p hl (Or.inl h0)
        rw [hc] at this
        exact absurd this h0.2
    · cases hc : O p
      · have := hO p hl (Or.inr h1)
        rw [hc] at this
        exact absurd this h1.2
      · rfl
  · intro hO p hl hf
    rcases hf with hf | hf
    · have : forcedAnswer φ p = some false := by simp [forcedAnswer, hf]
      rw [hO p false hl this]
      exact hf.1
    · have : forcedAnswer φ p = some true := by simp [forcedAnswer, hf]
      rw [hO p true hl this]
      exact hf.1

/-- **Arbitrary answers off the forced decisions.** Every oracle that agrees with the forced
answers wherever they are defined, and answers anything elsewhere, decides satisfiability
through the greedy assignment. -/
theorem greedy_iff_of_agree :
    ∀ O : List Bool → Bool, (∀ p b, p.length < n → forcedAnswer φ p = some b → O p = b) →
      (φ (greedy O n) = true ↔ ∃ x, φ x = true) :=
  fun _ hO => greedy_iff (exactOnForced_iff.mpr hO)

end Search

/-! ## Part 2. The reading gadget -/

section Reading

variable {G : Type*} [Group G]

/-- The solution `x = z⁻¹ y⁻¹` of `x y z = 1`. -/
def readX (y z : G) : G := z⁻¹ * y⁻¹

/-- The read letter `x z y`, `x = z⁻¹ y⁻¹`. -/
def readLetter (y z : G) : G := readX y z * z * y

/-- `x = z⁻¹ y⁻¹` solves `x y z = 1`. -/
theorem readX_mul_mul (y z : G) : readX y z * y * z = 1 := by
  rw [readX]
  group

/-- `x y z = 1 ↔ x = z⁻¹ y⁻¹`. -/
theorem mul_mul_eq_one_iff (x y z : G) : x * y * z = 1 ↔ x = readX y z := by
  constructor
  · intro h
    calc x = x * y * z * (z⁻¹ * y⁻¹) := by group
      _ = readX y z := by rw [h, one_mul, readX]
  · rintro rfl
    exact readX_mul_mul y z

/-- `x y z = 1` has a unique solution. -/
theorem existsUnique_mul_mul_eq_one (y z : G) : ∃! x : G, x * y * z = 1 :=
  ⟨readX y z, readX_mul_mul y z, fun x hx => (mul_mul_eq_one_iff x y z).mp hx⟩

/-- `x z y = z⁻¹ y⁻¹ z y`. -/
theorem readLetter_eq (y z : G) : readLetter y z = z⁻¹ * y⁻¹ * z * y := rfl

/-- For every solution `x` of `x y z = 1`, `x z y = z⁻¹ y⁻¹ z y`. -/
theorem readLetter_of_mul_mul_eq_one {x y z : G} (h : x * y * z = 1) :
    x * z * y = z⁻¹ * y⁻¹ * z * y := by
  rw [(mul_mul_eq_one_iff x y z).mp h]
  rfl

/-- For `z = 1` the letter is `1`. -/
theorem readLetter_one (y : G) : readLetter y 1 = 1 := by
  rw [readLetter_eq]
  group

/-- In the opposite group, `op σ * op τ = op (τ σ)`, the letter is `y z y⁻¹ z⁻¹`. -/
theorem unop_readLetter_op (y z : G) : unop (readLetter (op y) (op z)) = y * z * y⁻¹ * z⁻¹ := by
  simp only [readLetter_eq, unop_mul, unop_inv, unop_op, mul_assoc]

end Reading

section A5

/-- `y = (0 1 2)`. -/
def yRead : A5 := ⟨c[0, 1, 2], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- `z = (2 3 4)`. -/
def zRead : A5 := ⟨c[2, 3, 4], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The `3`-cycle `(1 2 4)`. -/
def c124 : A5 := ⟨c[1, 2, 4], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The `3`-cycle `(1 2 3)`. -/
def c123 : A5 := ⟨c[1, 2, 3], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The `3`-cycle `(0 3 2)`. -/
def c032 : A5 := ⟨c[0, 3, 2], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The `3`-cycle `(0 4 2)`. -/
def c042 : A5 := ⟨c[0, 4, 2], Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The rank of `g` in `evenLex`: the index of its one-line notation. -/
def rankA5 (g : A5) : ℕ := evenLex.idxOf (List.ofFn (g : Perm (Fin 5)))

theorem coe_yRead : (yRead : Perm (Fin 5)) = c[0, 1, 2] := rfl

theorem coe_zRead : (zRead : Perm (Fin 5)) = c[2, 3, 4] := rfl

theorem coe_c124 : (c124 : Perm (Fin 5)) = c[1, 2, 4] := rfl

theorem coe_c123 : (c123 : Perm (Fin 5)) = c[1, 2, 3] := rfl

theorem coe_c032 : (c032 : Perm (Fin 5)) = c[0, 3, 2] := rfl

theorem coe_c042 : (c042 : Perm (Fin 5)) = c[0, 4, 2] := rfl

/-- The one-line notations `[g 0, …, g 4]`. -/
theorem ofFn_letters :
    List.ofFn (yRead : Perm (Fin 5)) = [1, 2, 0, 3, 4] ∧
    List.ofFn (zRead : Perm (Fin 5)) = [0, 1, 3, 4, 2] ∧
    List.ofFn (c124 : Perm (Fin 5)) = [0, 2, 4, 3, 1] ∧
    List.ofFn (c123 : Perm (Fin 5)) = [0, 2, 3, 1, 4] ∧
    List.ofFn (c032 : Perm (Fin 5)) = [3, 1, 0, 2, 4] ∧
    List.ofFn (c042 : Perm (Fin 5)) = [4, 1, 0, 3, 2] := by
  decide

/-- For `z = 1` the solution of `x y z = 1` is `x = y⁻¹`. -/
theorem readX_yRead_one : readX yRead 1 = yRead⁻¹ := by
  rw [readX, inv_one, one_mul]

/-- For `z = (2 3 4)` the solution of `x y z = 1` is `x = α⁻¹`, `α = (0 1 2 3 4)`. -/
theorem readX_yRead_zRead : readX yRead zRead = alpha5⁻¹ := by
  decide

/-- **The letter in Lean's convention**: for `z = (2 3 4)`, `x z y = (1 2 4)`. -/
theorem readLetter_zRead : readLetter yRead zRead = c124 := by
  decide

/-- In Lean's convention, for `z⁻¹ = (2 4 3)`, `x z⁻¹ y = (1 2 3)`. -/
theorem readLetter_zRead_inv : readLetter yRead zRead⁻¹ = c123 := by
  decide

/-- **The letter in the opposite convention**: for `z = (2 3 4)`, `x ⋆ z ⋆ y = (0 3 2)`. -/
theorem readLetter_op_zRead : unop (readLetter (op yRead) (op zRead)) = c032 := by
  rw [unop_readLetter_op]
  decide

/-- In the opposite convention, for `z⁻¹ = (2 4 3)`, `x ⋆ z⁻¹ ⋆ y = (0 4 2)`. -/
theorem readLetter_op_zRead_inv : unop (readLetter (op yRead) (op zRead)⁻¹) = c042 := by
  rw [← op_inv, unop_readLetter_op]
  decide

/-- `bitA5 g` is the entry of the table at the rank of `g` in `evenLex`. -/
theorem bitA5_eq_getD : ∀ g : A5, bitA5 g = tableBits.getD (rankA5 g) false := by
  decide +kernel

/-- The ranks of the letters in `evenLex`. -/
theorem rankA5_letters : rankA5 1 = 0 ∧ rankA5 c124 = 5 ∧ rankA5 c123 = 4 ∧
    rankA5 c032 = 39 ∧ rankA5 c042 = 51 := by
  decide +kernel

/-- The entries of `evenLex` at those ranks. -/
theorem evenLex_letters : evenLex[0]? = some [0, 1, 2, 3, 4] ∧
    evenLex[5]? = some [0, 2, 4, 3, 1] ∧ evenLex[4]? = some [0, 2, 3, 1, 4] ∧
    evenLex[39]? = some [3, 1, 0, 2, 4] ∧ evenLex[51]? = some [4, 1, 0, 3, 2] := by
  decide +kernel

/-- The entries of the table at those ranks. -/
theorem tableBits_letters : tableBits[0]? = some false ∧ tableBits[5]? = some true ∧
    tableBits[4]? = some true ∧ tableBits[39]? = some false ∧ tableBits[51]? = some true := by
  decide +kernel

/-- The bits of the letters: `b(1) = 0`, `b((1 2 4)) = 1`, `b((1 2 3)) = 1`, `b((0 3 2)) = 0`,
`b((0 4 2)) = 1`. -/
theorem bitA5_letters : bitA5 1 = false ∧ bitA5 c124 = true ∧ bitA5 c123 = true ∧
    bitA5 c032 = false ∧ bitA5 c042 = true := by
  decide +kernel

/-- **The reading gadget in Lean's convention.** For `y = (0 1 2)` and `z ∈ {1, (2 3 4)}`, the
unique solution `x` of `x y z = 1` gives `b(x z y) = [z = (2 3 4)]`. -/
theorem bitA5_readLetter {z : A5} (hz : z = 1 ∨ z = zRead) {x : A5} (hx : x * yRead * z = 1) :
    bitA5 (x * z * yRead) = decide (z = zRead) := by
  rw [(mul_mul_eq_one_iff x yRead z).mp hx]
  change bitA5 (readLetter yRead z) = _
  rcases hz with rfl | rfl
  · rw [readLetter_one, bitA5_letters.1]
    decide
  · rw [readLetter_zRead, bitA5_letters.2.1, decide_eq_true rfl]

/-- **The opposite convention does not read `z`**: there the letter for `z = (2 3 4)` is
`(0 3 2)`, of bit `0`, the bit of the letter `1` for `z = 1`. -/
theorem bitA5_readLetter_op : bitA5 (unop (readLetter (op yRead) (op zRead))) = false ∧
    bitA5 (unop (readLetter (op yRead) (op (1 : A5)))) = false := by
  rw [readLetter_op_zRead, op_one, readLetter_one, unop_one]
  exact ⟨bitA5_letters.2.2.2.1, bitA5_letters.1⟩

/-- In the opposite convention, `z⁻¹` in place of `z` reads it: the letter `(0 4 2)` has bit
`1`. -/
theorem bitA5_readLetter_op_inv : bitA5 (unop (readLetter (op yRead) (op zRead)⁻¹)) = true := by
  rw [readLetter_op_zRead_inv]
  exact bitA5_letters.2.2.2.2

end A5

/-! ## Part 3. The four-copy padding -/

section Padding

/-- A product equation `s(a) s(b) s(c) = g` on three variables. -/
structure Eqn (V G : Type*) where
  /-- The variables `(a, b, c)`. -/
  scope : Fin 3 → V
  /-- The constant `g`. -/
  target : G

variable {V G ι : Type*} [Group G]

/-- `s` satisfies the equation `e`. -/
def Eqn.Holds (e : Eqn V G) (s : V → G) : Prop :=
  s (e.scope 0) * s (e.scope 1) * s (e.scope 2) = e.target

/-- `s` solves the system `S`. -/
def Solves (S : ι → Eqn V G) (s : V → G) : Prop := ∀ i, (S i).Holds s

/-- The variables of the padded system: four copies of every variable and two fresh ones. -/
inductive PadVar (V : Type*)
  | copy : Fin 4 → V → PadVar V
  | freshA : PadVar V
  | freshB : PadVar V

/-- The padded system: the four copies of every equation of `S`, and the four lines
`w_k · A · B = 1`. -/
def pad (S : ι → Eqn V G) (w : V) : Fin 4 × ι ⊕ Fin 4 → Eqn (PadVar V) G
  | .inl ki => ⟨fun t => .copy ki.1 ((S ki.2).scope t), (S ki.2).target⟩
  | .inr k => ⟨![.copy k w, .freshA, .freshB], 1⟩

/-- The extension of `s`: the same values on the four copies, `A = 1`, `B = s(w)⁻¹`. -/
def padExt (s : V → G) (w : V) : PadVar V → G
  | .copy _ v => s v
  | .freshA => 1
  | .freshB => (s w)⁻¹

variable {S : ι → Eqn V G} {w : V}

/-- **The padding forces the copies of `w` to agree**: `w_k = (A B)⁻¹` for every `k`. -/
theorem pad_forces {t : PadVar V → G} (ht : Solves (pad S w) t) (k : Fin 4) :
    t (.copy k w) = t (.copy 0 w) := by
  have h : ∀ k, t (.copy k w) = (t .freshA * t .freshB)⁻¹ := fun k => by
    have hk := ht (.inr k)
    simp only [Eqn.Holds, pad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hk
    rw [mul_assoc] at hk
    exact eq_inv_of_mul_eq_one_left hk
  rw [h k, h 0]

/-- **Every solution restricts**: each copy of a solution of `pad S w` solves `S`. -/
theorem solves_restrict {t : PadVar V → G} (ht : Solves (pad S w) t) (k : Fin 4) :
    Solves S fun v => t (.copy k v) :=
  fun i => ht (.inl (k, i))

/-- **Every solution extends**: copy the values, `A = 1`, `B = s(w)⁻¹`. -/
theorem solves_padExt {s : V → G} (hs : Solves S s) : Solves (pad S w) (padExt s w) := by
  rintro (⟨k, i⟩ | k)
  · exact hs i
  · simp only [Eqn.Holds, pad, padExt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_inv_cancel]

/-- The extension restricts back to `s` on every copy. -/
theorem padExt_restrict (s : V → G) (k : Fin 4) : (fun v => padExt s w (.copy k v)) = s := rfl

/-- The extension is injective. -/
theorem padExt_injective : Function.Injective fun s : V → G => padExt s w :=
  fun _ _ h => funext fun v => congrFun h (.copy 0 v)

/-- **The padding preserves the completions of `w`**: `S` has a solution with `s(w) = g` iff
`pad S w` has one with `w₀ = g` (and then `w₀ = w₁ = w₂ = w₃`, `pad_forces`). -/
theorem exists_pad_iff (g : G) :
    (∃ t, Solves (pad S w) t ∧ t (.copy 0 w) = g) ↔ ∃ s, Solves S s ∧ s w = g :=
  ⟨fun ⟨_, ht, htg⟩ => ⟨_, solves_restrict ht 0, htg⟩,
    fun ⟨s, hs, hsg⟩ => ⟨padExt s w, solves_padExt hs, hsg⟩⟩

end Padding

end SelfReduction

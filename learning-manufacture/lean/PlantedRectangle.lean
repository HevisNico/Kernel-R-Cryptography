import WordGauge

/-! # The planted inner-product rectangle on `A₅`

Formalises the deterministic core of the inner-product rectangle planted in the erased bit. The
inner product `⟨x, y⟩ mod 2` of `x, y ∈ {0, 1}^k` is computed by the word program
`∏_i [s^{x_i}, t^{y_i}]` over any group in which the commutator `c = [s, t]` is an involution: each
factor is `c` if `x_i = y_i = 1` and `1` otherwise, so the product is `c^{⟨x, y⟩}`, which is `c` or
`1` according to the parity. On `A₅`, with `s = (0 1 2)` and `t = (0 1)(2 3)`, the commutator is
`c = (0 2)(1 3)`; the zeros and ones of the planted bit `b` of `WordGauge.lean` are perfectly
matched along the class of `c`, and the root word `g u P u⁻¹` of the fixed-root word gauge of
`WordGauge.lean`, with `α` replaced by `c`, plants the inner product: for every input `(x, y)`,
`b(F_H(z)_j) = b(g) ⊕ ⟨x, y⟩`, the point `z` is exactly uniform on `A₅^n`, and at fixed `(g, s)`
every other output is a function of `x` alone or of `y` alone. It reuses `Letter`, `Word`,
`Word.eval` and `modWord`, `eval_modWord` (`WordRung.lean`), `ones` (`ACCircuit.lean`),
`DependsOnOne` (`InversionRung.lean`), and `A5`, `bitA5`, `toA5`, `ofLine`, `conjWord`, `leftMul`,
`eval_conjWord`, `eval_leftMul`, `zMask`, `hostMap_zMask_root`, `card_filter_zMask` and
`dependsOnOne_zMask` (`WordGauge.lean`).

Setting. `G : Type` is a group; the commutator convention is `[s, t] = s t s⁻¹ t⁻¹`. The inputs
`x, y : Fin k → Bool` are concatenated into `Fin.append x y : Fin (k + k) → Bool`, so that `x_i` is
the bit `Fin.castAdd k i` and `y_i` the bit `Fin.natAdd k i`. `innerProduct x y` is the parity of
the number of `i` with `x_i = y_i = 1` (`ones` of `x ∧ y`). `commBlock s t i` is the word of four
letters `s^{x_i} t^{y_i} s^{-x_i} t^{-y_i}` and `ipWord s t k` the concatenation of the blocks for
`i = 0, …, k − 1`, a word of length `4k` each of whose letters reads one bit of `(x, y)`. On `A₅`
the product is that of `Equiv.Perm` (apply the right factor first), `sA5 = (0 1 2)`,
`tA5 = (0 1)(2 3)`, `cA5 = (0 2)(1 3)`. `matchTau` is the matching of the zeros and ones of
`bitA5` given by the `30` pairs `tauPairs`, `tauConj g` a conjugator `u` with
`u c u⁻¹ = g⁻¹ τ(g)`; `tauWord P g` is the root word `g u P u⁻¹` and
`zTau T P g s x = zMask T (tauWord P g) s x` the planted point of `WordGauge.lean` with `α`
replaced by `c`; `zRect T k g s x y = zTau T (ipWord sA5 tA5 k) g s (Fin.append x y)`.

Main results
1. The commutator word (I). `eval_commBlock`: the block evaluates to `[s^{x_i}, t^{y_i}]`;
   `eval_ipWord`: the word evaluates to `∏_i [s^{x_i}, t^{y_i}]`; `prod_comm_eq_pow`: if
   `[s, t] = c`, this product is `c^{#{i | x_i ∧ y_i}}`; `pow_eq_ite`: for `c² = 1`, `c^n` is `c` or
   `1` by the parity of `n`; `eval_ipWord_eq`: `ipWord(x, y) = c` if `⟨x, y⟩ = 1`, else `1`;
   `length_ipWord`: `|ipWord| = 4k`.
2. The elements of `A₅` (II). `commA5_check` (`decide`): `[s, t] = c`, `c² = 1`, `c ≠ 1`;
   `eval_ipA5`.
3. The involution matching (III). `matchTau_check` (`decide +kernel`): `τ` is an involution,
   `b(τ(g)) = ¬ b(g)` and `g⁻¹ τ(g) = u c u⁻¹` for some `u ∈ A₅`; `exists_tauMatching`: a bijection
   `b⁻¹(0) ≃ b⁻¹(1)`, `s ↦ t`, with `s⁻¹ t` conjugate to `c`; `bitA5_plantedTau`: for
   `y ∈ {1, c}`, `b(g u y u⁻¹) = b(g) ⊕ [y = c]`.
4. The planted gauge along `c` (IV). `hostMap_zTau_root`: `F_H(z)_j = g u P(x) u⁻¹`;
   `bitA5_zTau_root`: `b(F_H(z)_j) = b(g) ⊕ [P(x) = c]` when `P(x) ∈ {1, c}`; `card_filter_zTau`:
   then every point of `A₅^n` is `z(g, s, x)` for exactly one pair `(g, s)`; `dependsOnOne_zTau`.
5. The planted rectangle (V). `eval_ipA5_mem`: the word takes the values `1` and `c`. For `k ≥ 1`
   and every `(x, y)`: `bitA5_zRect_root` (a): `b(F_H(z)_j) = b(g) ⊕ ⟨x, y⟩`; `card_filter_zRect`
   (b): every point of `A₅^n` is reached by exactly one pair `(g, s)`; for `4k ≤ 3 · 2^d`,
   `dependsOnOne_zRect` (c): at fixed `(g, s)`, every output other than `j` is constant or depends
   on one bit of `(x, y)`; `cut_of_dependsOnOne`, `cut_zRect`: so it is a function of `x` alone or
   of `y` alone; `plantedRectangle`: the three.

Comparison with the paper
- The commutator is taken in the convention `[s, t] = s t s⁻¹ t⁻¹`, and the word puts the four
  letters of each factor consecutively; `x` and `y` are concatenated, so a letter reading `x_i`
  reads the bit `i` and a letter reading `y_i` the bit `k + i` of the input of `Word`.
- `A₅` has a single class of involutions, the `15` double transpositions, so the class of `c` is
  forced; the `30` pairs of the matching, found by a computer search, are given as data and checked
  by `decide +kernel` in the convention of `WordGauge.lean`.
- `zPlant` of `WordGauge.lean` is hard-wired to the `5`-cycle `α` and its matching; `zTau` is the
  same construction (`leftMul`, `conjWord`, `zMask`) for `c` and `τ`, and its proofs follow those of
  `bitA5_zPlant_root`, `card_filter_zPlant` and `dependsOnOne_zPlant`. The root word needs `P`
  nonempty, hence `k ≥ 1`; the capacity `|ipWord| = 4k ≤ 3 · 2^d` enters only in (c).

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only; the
finite checks on `A₅` are kernel reductions (`decide`, `decide +kernel`). The host enters only
through the hypothesis `TernaryTree` (the tree and its margin). Not formalised: the existence of
tree balls on random hosts, the distributional statement for a predictor and the communication
lower bound for the inner product that the rectangle is meant to feed.
-/

namespace PlantedRectangle

open Finset HostMap ImageRung InversionRung WordRung WordGauge ACCircuit

/-! ## (I) The commutator word -/

section Commutator

variable {G : Type} [Group G] {k : ℕ}

/-- **The inner product mod 2**: the parity of the number of `i` with `x_i = y_i = 1`. -/
def innerProduct (x y : Fin k → Bool) : Bool := decide (ones (fun i => x i && y i) % 2 = 1)

/-- The four letters `s^{x_i} t^{y_i} s^{-x_i} t^{-y_i}`, reading the bits `i` and `k + i` of the
concatenated input. -/
def commBlock (s t : G) (i : Fin k) : Word G (k + k) :=
  [⟨Fin.castAdd k i, 1, s⟩, ⟨Fin.natAdd k i, 1, t⟩, ⟨Fin.castAdd k i, 1, s⁻¹⟩,
    ⟨Fin.natAdd k i, 1, t⁻¹⟩]

/-- **The inner-product word** `∏_i [s^{x_i}, t^{y_i}]`, on the concatenated input `(x, y)`. -/
def ipWord (s t : G) (k : ℕ) : Word G (k + k) :=
  (List.ofFn fun i : Fin k => commBlock s t i).flatten

/-- The block evaluates to the commutator `[s^{x_i}, t^{y_i}]`. -/
theorem eval_commBlock (s t : G) (i : Fin k) (x y : Fin k → Bool) :
    Word.eval (commBlock s t i) (Fin.append x y) =
      s ^ (x i).toNat * t ^ (y i).toNat * (s ^ (x i).toNat)⁻¹ * (t ^ (y i).toNat)⁻¹ := by
  simp only [Word.eval, commBlock, Letter.eval, Fin.append_left, Fin.append_right, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  cases x i <;> cases y i <;> simp [mul_assoc]

/-- The word evaluates to `∏_i [s^{x_i}, t^{y_i}]`. -/
theorem eval_ipWord (s t : G) (x y : Fin k → Bool) :
    Word.eval (ipWord s t k) (Fin.append x y) = (List.ofFn fun i =>
      s ^ (x i).toNat * t ^ (y i).toNat * (s ^ (x i).toNat)⁻¹ * (t ^ (y i).toNat)⁻¹).prod := by
  rw [Word.eval, ipWord, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  congr 1
  exact congrArg List.ofFn (funext fun i => eval_commBlock s t i x y)

/-- **The commutator product**: if `[s, t] = c`, then
`∏_i [s^{x_i}, t^{y_i}] = c^{#{i | x_i ∧ y_i}}` (each factor is `c` if `x_i = y_i = 1` and `1`
otherwise). -/
theorem prod_comm_eq_pow {s t c : G} (hst : s * t * s⁻¹ * t⁻¹ = c) (x y : Fin k → Bool) :
    (List.ofFn fun i =>
      s ^ (x i).toNat * t ^ (y i).toNat * (s ^ (x i).toNat)⁻¹ * (t ^ (y i).toNat)⁻¹).prod =
      c ^ ones (fun i => x i && y i) := by
  rw [← eval_modWord, Word.eval, modWord, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [Function.comp_apply, Letter.eval]
  cases x i <;> cases y i <;> simp [hst]

/-- For an involution `c`, `c^n` is `c` if `n` is odd and `1` if `n` is even. -/
theorem pow_eq_ite {c : G} (hc : c * c = 1) (n : ℕ) : c ^ n = if n % 2 = 1 then c else 1 := by
  have h : c ^ n = c ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, sq, hc, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h, h2]

/-- **The inner-product word computes the inner product**: if `[s, t] = c` and `c² = 1`, then
`ipWord(x, y) = c` if `⟨x, y⟩ = 1` and `1` otherwise. -/
theorem eval_ipWord_eq {s t c : G} (hst : s * t * s⁻¹ * t⁻¹ = c) (hc : c * c = 1)
    (x y : Fin k → Bool) :
    Word.eval (ipWord s t k) (Fin.append x y) = if innerProduct x y then c else 1 := by
  rw [eval_ipWord, prod_comm_eq_pow hst, pow_eq_ite hc, innerProduct]
  simp only [decide_eq_true_eq]

/-- `|ipWord| = 4k`. -/
@[simp] theorem length_ipWord (s t : G) : (ipWord s t k).length = 4 * k := by
  simp [ipWord, commBlock, List.length_flatten, List.sum_ofFn, mul_comm]

/-- The inner-product word is nonempty for `k ≥ 1`. -/
theorem ipWord_ne_nil (s t : G) (hk : 0 < k) : ipWord s t k ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [length_ipWord, List.length_nil] at this
  omega

end Commutator

/-! ## (II) The elements of `A₅` -/

section Elements

open Equiv

/-- `s = (0 1 2)`. -/
def sA5 : A5 := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide)⟩

/-- `t = (0 1)(2 3)`. -/
def tA5 : A5 := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩

/-- `c = (0 2)(1 3)`. -/
def cA5 : A5 := ⟨swap 0 2 * swap 1 3, Perm.mem_alternatingGroup.2 (by decide)⟩

/-- **The commutator is an involution**: `[s, t] = c`, `c² = 1` and `c ≠ 1`. -/
theorem commA5_check : sA5 * tA5 * sA5⁻¹ * tA5⁻¹ = cA5 ∧ cA5 * cA5 = 1 ∧ cA5 ≠ 1 := by
  decide

/-- **The inner-product word on `A₅`**: `ipWord(x, y) = c` if `⟨x, y⟩ = 1` and `1` otherwise. -/
theorem eval_ipA5 {k : ℕ} (x y : Fin k → Bool) :
    Word.eval (ipWord sA5 tA5 k) (Fin.append x y) = if innerProduct x y then cA5 else 1 :=
  eval_ipWord_eq commA5_check.1 commA5_check.2.1 x y

end Elements

/-! ## (III) The matching along the involution -/

section Matching

/-- The `30` matched pairs `(s, t)`, `b(s) = 0`, `b(t) = 1`, in one-line notation. -/
def tauPairs : List (List (Fin 5) × List (Fin 5)) :=
  [([0,1,2,3,4], [3,4,2,0,1]), ([0,1,4,2,3], [0,4,1,3,2]), ([0,3,1,2,4], [1,2,0,3,4]),
   ([1,0,2,4,3], [4,0,3,1,2]), ([1,0,3,2,4], [4,0,2,3,1]), ([1,0,4,3,2], [2,3,4,0,1]),
   ([1,2,3,4,0], [2,1,3,0,4]), ([1,3,2,0,4], [0,4,2,1,3]), ([1,3,4,2,0], [1,4,3,0,2]),
   ([2,0,1,3,4], [1,4,2,3,0]), ([2,0,3,4,1], [0,2,4,3,1]), ([2,0,4,1,3], [0,2,1,4,3]),
   ([2,1,0,4,3], [3,1,4,0,2]), ([2,1,4,3,0], [1,2,4,0,3]), ([2,3,0,1,4], [3,2,0,4,1]),
   ([2,4,0,3,1], [1,3,0,4,2]), ([2,4,3,1,0], [0,3,4,1,2]), ([3,0,1,4,2], [4,1,0,3,2]),
   ([3,0,4,2,1], [4,2,3,0,1]), ([3,1,0,2,4], [3,2,4,1,0]), ([3,2,1,0,4], [2,3,1,4,0]),
   ([3,4,0,1,2], [2,4,1,0,3]), ([4,0,1,2,3], [0,4,3,2,1]), ([4,1,2,0,3], [0,1,3,4,2]),
   ([4,1,3,2,0], [1,4,0,2,3]), ([4,2,0,1,3], [3,0,2,1,4]), ([4,2,1,3,0], [3,1,2,4,0]),
   ([4,3,0,2,1], [3,4,1,2,0]), ([4,3,1,0,2], [0,3,2,4,1]), ([4,3,2,1,0], [0,2,3,1,4])]

/-- The partner of a one-line notation in `tauPairs`. -/
def tauLine (l : List (Fin 5)) : List (Fin 5) :=
  match tauPairs.lookup l with
  | some t => t
  | none => ((tauPairs.map Prod.swap).lookup l).getD l

/-- **The matching** `τ : A₅ → A₅` along the class of `c`: the partner of `g` in `tauPairs`. -/
def matchTau (g : A5) : A5 := toA5 (ofLine (tauLine (List.ofFn (g : Equiv.Perm (Fin 5)))))

/-- **The perfect matching along `c`, checked by `decide`**: `τ` is an involution exchanging
`b⁻¹(0)` and `b⁻¹(1)`, and `g⁻¹ τ(g)` is conjugate to `c` in `A₅`, for every `g ∈ A₅`. -/
theorem matchTau_check : ∀ g : A5, matchTau (matchTau g) = g ∧ bitA5 (matchTau g) = !bitA5 g ∧
    ∃ u : A5, u * cA5 * u⁻¹ = g⁻¹ * matchTau g := by
  decide +kernel

/-- The perfect matching along `c`, with `IsConj`. -/
theorem matchTau_spec (g : A5) : matchTau (matchTau g) = g ∧ bitA5 (matchTau g) = !bitA5 g ∧
    IsConj cA5 (g⁻¹ * matchTau g) :=
  ⟨(matchTau_check g).1, (matchTau_check g).2.1, isConj_iff.2 (matchTau_check g).2.2⟩

/-- **`b⁻¹(0)` and `b⁻¹(1)` are perfectly matched along the class of `c`**: a bijection
`s ↦ t` from `b⁻¹(0)` onto `b⁻¹(1)` with `s⁻¹ t` conjugate to `c` in `A₅`. -/
theorem exists_tauMatching : ∃ e : {g : A5 // bitA5 g = false} ≃ {g : A5 // bitA5 g = true},
    ∀ s, IsConj cA5 (s.1⁻¹ * (e s).1) := by
  have h1 : ∀ s : {g : A5 // bitA5 g = false}, bitA5 (matchTau s.1) = true := fun s => by
    rw [(matchTau_spec s.1).2.1, s.2, Bool.not_false]
  have h2 : ∀ t : {g : A5 // bitA5 g = true}, bitA5 (matchTau t.1) = false := fun t => by
    rw [(matchTau_spec t.1).2.1, t.2, Bool.not_true]
  refine ⟨⟨fun s => ⟨matchTau s.1, h1 s⟩, fun t => ⟨matchTau t.1, h2 t⟩, fun s => ?_,
    fun t => ?_⟩, fun s => ?_⟩
  · apply Subtype.ext
    dsimp only
    exact (matchTau_spec s.1).1
  · apply Subtype.ext
    dsimp only
    exact (matchTau_spec t.1).1
  · dsimp only [Equiv.coe_fn_mk]
    exact (matchTau_spec s.1).2.2

/-- `τ(g) = y` iff `g = τ(y)`. -/
theorem matchTau_eq_iff {g y : A5} : matchTau g = y ↔ g = matchTau y :=
  ⟨fun h => by rw [← h, (matchTau_spec g).1], fun h => by rw [h, (matchTau_spec y).1]⟩

/-- A conjugator `u` of the matched pair `(g, τ(g))`: `u c u⁻¹ = g⁻¹ τ(g)`. -/
noncomputable def tauConj (g : A5) : A5 := (isConj_iff.1 (matchTau_spec g).2.2).choose

/-- `u c u⁻¹ = g⁻¹ τ(g)`. -/
theorem tauConj_spec (g : A5) : tauConj g * cA5 * (tauConj g)⁻¹ = g⁻¹ * matchTau g :=
  (isConj_iff.1 (matchTau_spec g).2.2).choose_spec

/-- **The per-input identity along `c`**: for the oriented pair `(g, τ(g))`, a conjugator `u`
with `u c u⁻¹ = g⁻¹ τ(g)` and `y ∈ {1, c}`, `b(g u y u⁻¹) = b(g) ⊕ [y = c]`; indeed `g u y u⁻¹`
is `g` for `y = 1` and `τ(g)` for `y = c`. -/
theorem bitA5_plantedTau (g : A5) {u : A5} (hu : u * cA5 * u⁻¹ = g⁻¹ * matchTau g) {y : A5}
    (hy : y = 1 ∨ y = cA5) :
    bitA5 (g * u * y * u⁻¹) = xor (bitA5 g) (decide (y = cA5)) := by
  rcases hy with rfl | rfl
  · rw [mul_one, mul_inv_cancel_right, decide_eq_false (Ne.symm commA5_check.2.2),
      Bool.xor_false]
  · rw [show g * u * cA5 * u⁻¹ = g * (u * cA5 * u⁻¹) by group, hu, mul_inv_cancel_left,
      (matchTau_spec g).2.1, decide_eq_true rfl, Bool.xor_true]

end Matching

/-! ## (IV) The planted gauge along the involution -/

section Planted

variable {N n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*} {d : ℕ}

/-- **The planted root word along `c`**: `Y = g u P u⁻¹` for the oriented pair `(g, τ(g))`, `u`
its conjugator. -/
noncomputable def tauWord (P : Word A5 N) (g : A5) : Word A5 N :=
  leftMul g (conjWord (tauConj g) P)

/-- **The planted point along `c`**: the fixed-root word gauge of `Y = g u P u⁻¹`, for the first
element `g` of the oriented pair and the seed `s`. -/
noncomputable def zTau (T : TernaryTree W j κ d) (P : Word A5 N) (g : A5)
    (s : {v : Fin n // v ≠ W j 2} → A5) (x : Fin N → Bool) : Fin n → A5 :=
  zMask T (tauWord P g) s x

variable (T : TernaryTree W j κ d) {P : Word A5 N} {x : Fin N → Bool}

/-- `Y(x) = g u P(x) u⁻¹` for a nonempty `P`. -/
theorem eval_tauWord (hP : P ≠ []) (g : A5) :
    Word.eval (tauWord P g) x = g * tauConj g * Word.eval P x * (tauConj g)⁻¹ := by
  rw [tauWord, eval_leftMul g (by simpa [conjWord] using hP), eval_conjWord]
  group

/-- **The root of the planted point**: `F_H(z)_j = g u P(x) u⁻¹`. -/
theorem hostMap_zTau_root (hP : P ≠ []) (g : A5) (s : {v : Fin n // v ≠ W j 2} → A5) :
    hostMap W (zTau T P g s x) j = g * tauConj g * Word.eval P x * (tauConj g)⁻¹ := by
  rw [zTau, hostMap_zMask_root, eval_tauWord hP]

/-- **The planted bit is `b(g) ⊕ [P(x) = c]`**: for a nonempty program with `P(x) ∈ {1, c}`,
every `g` and every seed. -/
theorem bitA5_zTau_root (hP : P ≠ []) (hx : Word.eval P x = 1 ∨ Word.eval P x = cA5)
    (g : A5) (s : {v : Fin n // v ≠ W j 2} → A5) :
    bitA5 (hostMap W (zTau T P g s x) j) = xor (bitA5 g) (decide (Word.eval P x = cA5)) := by
  rw [hostMap_zTau_root T hP]
  exact bitA5_plantedTau g (tauConj_spec g) hx

/-- **The planted point is exactly uniform**: for a nonempty program with `P(x) ∈ {1, c}`, every
point of `A₅^n` is the planted point of exactly one pair `(g, s)`. -/
theorem card_filter_zTau (hP : P ≠ []) (hx : Word.eval P x = 1 ∨ Word.eval P x = cA5)
    (z : Fin n → A5) :
    (univ.filter fun gs : A5 × ({v : Fin n // v ≠ W j 2} → A5) =>
      zTau T P gs.1 gs.2 x = z).card = 1 := by
  rw [card_filter, Fintype.sum_prod_type]
  have h1 : ∀ g : A5, (∑ s : {v : Fin n // v ≠ W j 2} → A5,
      if zTau T P g s x = z then 1 else 0) =
        if hostMap W z j = g * tauConj g * Word.eval P x * (tauConj g)⁻¹ then 1 else 0 := by
    intro g
    rw [← card_filter, ← eval_tauWord hP]
    exact card_filter_zMask T (tauWord P g) x z
  rw [sum_congr rfl fun g _ => h1 g]
  rcases hx with hx | hx
  · simp only [hx, mul_one, mul_inv_cancel_right, sum_ite_eq, mem_univ, ↓reduceIte]
  · have h2 : ∀ g : A5, g * tauConj g * Word.eval P x * (tauConj g)⁻¹ = matchTau g :=
      fun g => by
        rw [hx, show g * tauConj g * cA5 * (tauConj g)⁻¹ =
          g * (tauConj g * cA5 * (tauConj g)⁻¹) by group, tauConj_spec, mul_inv_cancel_left]
    simp only [h2, eq_comm (a := hostMap W z j), matchTau_eq_iff, sum_ite_eq', mem_univ,
      ↓reduceIte]

/-- **Each output other than the root is constant or depends on one bit**, for fixed `(g, s)`
and `|P| ≤ 3 · 2^d`. -/
theorem dependsOnOne_zTau (hP : P.length ≤ 3 * 2 ^ d) (g : A5)
    (s : {v : Fin n // v ≠ W j 2} → A5) {c : Fin m} (hcj : c ≠ j) :
    DependsOnOne fun x => hostMap W (zTau T P g s x) c :=
  dependsOnOne_zMask T (P := tauWord P g) (by simpa [tauWord] using hP) s hcj

end Planted

/-! ## (V) The planted rectangle -/

section Rectangle

variable {k : ℕ}

/-- **The cut**: a function of the concatenated input `(x, y)` that is constant or depends on one
bit is a function of `x` alone or of `y` alone. -/
theorem cut_of_dependsOnOne {β : Type*} {F : (Fin (k + k) → Bool) → β} (hF : DependsOnOne F) :
    (∃ f : (Fin k → Bool) → β, ∀ x y, F (Fin.append x y) = f x) ∨
      ∃ f : (Fin k → Bool) → β, ∀ x y, F (Fin.append x y) = f y := by
  rcases hF with hc | ⟨σ, hσ⟩
  · exact Or.inl ⟨fun x => F (Fin.append x fun _ => false), fun x y => hc _ _⟩
  · induction σ using Fin.addCases with
    | left i =>
      refine Or.inl ⟨fun x => F (Fin.append x fun _ => false), fun x y => hσ _ _ ?_⟩
      simp only [Fin.append_left]
    | right i =>
      refine Or.inr ⟨fun y => F (Fin.append (fun _ => false) y), fun x y => hσ _ _ ?_⟩
      simp only [Fin.append_right]

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*} {d : ℕ}

/-- **The planted rectangle**: the planted point along `c` of the inner-product word, at the
input `(x, y)`. -/
noncomputable def zRect (T : TernaryTree W j κ d) (k : ℕ) (g : A5)
    (s : {v : Fin n // v ≠ W j 2} → A5) (x y : Fin k → Bool) : Fin n → A5 :=
  zTau T (ipWord sA5 tA5 k) g s (Fin.append x y)

variable (T : TernaryTree W j κ d)

/-- The inner-product word on `A₅` takes the values `1` and `c`. -/
theorem eval_ipA5_mem (x y : Fin k → Bool) :
    Word.eval (ipWord sA5 tA5 k) (Fin.append x y) = 1 ∨
      Word.eval (ipWord sA5 tA5 k) (Fin.append x y) = cA5 := by
  rw [eval_ipA5]
  cases innerProduct x y
  exacts [Or.inl rfl, Or.inr rfl]

/-- **(a) The planted bit is `b(g) ⊕ ⟨x, y⟩`**, for `k ≥ 1`, every `(x, y)`, every `g` and every
seed. -/
theorem bitA5_zRect_root (hk : 0 < k) (g : A5) (s : {v : Fin n // v ≠ W j 2} → A5)
    (x y : Fin k → Bool) :
    bitA5 (hostMap W (zRect T k g s x y) j) = xor (bitA5 g) (innerProduct x y) := by
  rw [zRect, bitA5_zTau_root T (ipWord_ne_nil sA5 tA5 hk) (eval_ipA5_mem x y), eval_ipA5]
  cases innerProduct x y
  · simp [Ne.symm commA5_check.2.2]
  · simp

/-- **(b) The planted point is exactly uniform**: for `k ≥ 1` and every `(x, y)`, every point of
`A₅^n` is reached by exactly one pair `(g, s)`. -/
theorem card_filter_zRect (hk : 0 < k) (x y : Fin k → Bool) (z : Fin n → A5) :
    (univ.filter fun gs : A5 × ({v : Fin n // v ≠ W j 2} → A5) =>
      zRect T k gs.1 gs.2 x y = z).card = 1 :=
  card_filter_zTau T (ipWord_ne_nil sA5 tA5 hk) (eval_ipA5_mem x y) z

/-- **(c) Each output other than the root depends on at most one input bit**, for fixed `(g, s)`
and `4k ≤ 3 · 2^d`. -/
theorem dependsOnOne_zRect (hk : 4 * k ≤ 3 * 2 ^ d) (g : A5)
    (s : {v : Fin n // v ≠ W j 2} → A5) {c : Fin m} (hcj : c ≠ j) :
    DependsOnOne fun xy : Fin (k + k) → Bool => hostMap W (zTau T (ipWord sA5 tA5 k) g s xy) c :=
  dependsOnOne_zTau T (by rwa [length_ipWord]) g s hcj

/-- **(c) The cut**: for fixed `(g, s)` and `4k ≤ 3 · 2^d`, every output other than the root is a
function of `x` alone or of `y` alone. -/
theorem cut_zRect (hk : 4 * k ≤ 3 * 2 ^ d) (g : A5) (s : {v : Fin n // v ≠ W j 2} → A5)
    {c : Fin m} (hcj : c ≠ j) :
    (∃ f : (Fin k → Bool) → A5, ∀ x y, hostMap W (zRect T k g s x y) c = f x) ∨
      ∃ f : (Fin k → Bool) → A5, ∀ x y, hostMap W (zRect T k g s x y) c = f y :=
  cut_of_dependsOnOne (dependsOnOne_zRect T hk g s hcj)

/-- **The planted inner-product rectangle** (main statement). On a ternary tree of depth `d + 1`
at `j` with `1 ≤ k` and `4k ≤ 3 · 2^d`, the inner-product word `∏_i [s^{x_i}, t^{y_i}]` over `A₅`
planted along `c = [s, t]`, for every input `(x, y)`:
(a) `b(F_H(z)_j) = b(g) ⊕ ⟨x, y⟩` for every `g` and every seed;
(b) every point of `A₅^n` is `z(g, s, x, y)` for exactly one pair `(g, s)`;
(c) at fixed `(g, s)`, every output other than `j` is a function of `x` alone or of `y` alone. -/
theorem plantedRectangle (hk0 : 0 < k) (hk : 4 * k ≤ 3 * 2 ^ d) :
    (∀ g s x y, bitA5 (hostMap W (zRect T k g s x y) j) = xor (bitA5 g) (innerProduct x y)) ∧
    (∀ x y z, (univ.filter fun gs : A5 × ({v : Fin n // v ≠ W j 2} → A5) =>
      zRect T k gs.1 gs.2 x y = z).card = 1) ∧
    (∀ g s c, c ≠ j →
      (∃ f : (Fin k → Bool) → A5, ∀ x y, hostMap W (zRect T k g s x y) c = f x) ∨
        ∃ f : (Fin k → Bool) → A5, ∀ x y, hostMap W (zRect T k g s x y) c = f y) :=
  ⟨bitA5_zRect_root T hk0, card_filter_zRect T hk0, fun g s _ hcj => cut_zRect T hk g s hcj⟩

end Rectangle

end PlantedRectangle

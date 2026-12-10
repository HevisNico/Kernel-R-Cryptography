import WordRung

/-! # The word gauge with fixed root masks: Proposition U and the planted bit on `A₅`

Formalises the deterministic core of the masked word gauge behind the planted one-bit projection
of word programs (the gauge of §3.3″ of `last-gate/HOST-MAP.md` carried by the word gadgets of
§3.3‴, with the cyclic split and fixed root masks). On a host carrying a ternary tree of depth
`d + 1` at a constraint `j`, a word program `P` over a group `G` of length `≤ 3 · 2^d` is cut into
three pieces carried by the three roots and split down the tree cyclically; every tree variable
`v` carrying the word `U_v` gets the value `λ_v U_v(x) ρ_v`, with the block parameters of
`InversionRung.lean` and the root masks fixed, `λ_{u₁} = ρ_{u₃} = 1`. For every `x`, the root value
is exactly `P(x)`, the seeds are in bijection with the fibre of the root product (Proposition U),
the internal blocks are constant and every other output is constant or depends on one bit. On
`A₅`, the planted bit `b` of HOST-MAP §1.13 is defined from its table, a perfect matching of
`b⁻¹(0)` with `b⁻¹(1)` along the class of a `5`-cycle `α` is checked by `decide`, and the root word
`g u P u⁻¹` gives `b(F_H(z)_j) = b(g) ⊕ [P(x) = α]` with `z` exactly uniform on `A₅^n` for every
`x`. It reuses `hostMap` (`HostMap.lean`), `TernaryTree` (`ImageRung.lean`), `DependsOnOne`,
`blockParam`, `blockParam_gauge`, `blockParam_congr`, `blockParam_inj`, `param`, `varParam`,
`varParam_root`, `varParam_internal`, `pos`, `pos_eq` and `gaugeZ` (`InversionRung.lean`), and
`Letter`, `Word`, `Word.eval`, `Word.inverse`, `Word.half`, `Word.child`, `first`, `pt`,
`treeLift`, `IsTreeVar`, `InRegion`, `rotProd`, `proposal` and their lemmas (`WordRung.lean`).

Setting. `G : Type` is a group (finite, with decidable equality, for the counts); the host has
`m` constraints over `n` variables with scopes `W : Fin m → Fin 3 → Fin n` and `F_H = hostMap W`;
`T : TernaryTree W j κ d` is the tree of `ImageRung.lean`, with roots `u_i = var i [] = W j i`,
tree variables `var i p` (`|p| ≤ d`) and child constraints `con i p k`; `pt T i p k` is the
position of `var i p` in `con i p k`. Words are those of `WordRung.lean`. `gaugeSplit U true = P`
and `gaugeSplit U false = Q` with `U⁻¹ = P · Q`, `|P| = ⌈|U|/2⌉`, for every `U`; `gaugeWord T U i p`
is the word carried by `var i p` from the root words `U : Fin 3 → Word G N`: the child of
`var i p` at the position `pt + 1` of `con i p k` receives `P`, the other one `Q`, as in `wordAt`.
`rootSplit c P` cuts `P` into `P.take c`, `(P.drop c).take c`, `(P.drop c).drop c`, and
`rootVal U x = U₀(x) U₁(x) U₂(x)`. `maskPt T w e μ` is the point `z_v = λ_v μ_v ρ_v`, with the
parameters `(λ_v, ρ_v) = varParam T w e v` of `InversionRung.lean` (`λ_{u₁} = e`, the fresh values
read from `w`, `(w_v, 1)` off the tree); `wordMid T U x` puts the word values on the tree and `1`
off it; `wordZ T U w x = maskPt T w 1 (wordMid T U x)`. A seed is `s : {v // v ≠ W j 2} → G`,
extended by `1` at `u₃ = W j 2` (`seedExt`); `zW T U s x = wordZ T U (seedExt (W j 2) s) x`, so
that `λ_{u₁} = ρ_{u₃} = 1`, and `zMask T P s x = zW T (rootSplit (2^d) P) s x`. On `A₅`
(`A5 = alternatingGroup (Fin 5)`), the product is that of `Equiv.Perm`: `(σ τ)(i) = σ(τ(i))`, `τ`
applied first. `evenLex` lists the even permutations of `{0, …, 4}` in lexicographic order of
their one-line notation; `bitA5 g` is the entry of the table
`010111011111000101100111000010011010010011101011011100001000` at the rank of `g` in `evenLex`;
`alpha5 = (0 1 2 3 4)` (`finRotate 5`); `matchA5` is the matching, `matchConj g` a conjugator
`u` with `u α u⁻¹ = g⁻¹ μ(g)`; `plantWord P g` is the word `g u P u⁻¹` (`conjWord`, `leftMul`) and
`zPlant T P g s x = zMask T (plantWord P g) s x`.

Main results
1. Words (I). `eval_gaugeSplit_mul`: `P(x) Q(x) = U(x)⁻¹` for every `U`; `child_eq_gaugeSplit`:
   for `|U| ≥ 2` the split is that of `Word.child`; `length_gaugeSplit`, `dependsOnOne_eval`;
   `rootVal_rootSplit`: the three pieces multiply to `P(x)`; `length_rootSplit`.
2. Masked points (II). `gaugeZ_eq_maskPt`: the abelian gauge is the masked point with middle
   factors `g^{s_v(x)}`; `mask_mul`, `hostMap_maskPt`: a block whose parameters follow the table
   has value `λ_a (μ_a μ_b μ_c) ρ_c`; `maskPt_injective`: for every `e` and every middle `μ`,
   `w ↦ z` is injective.
3. The word gauge (III). `length_gaugeWord`; `hostMap_wordZ_root`:
   `F_H(z)_j = U₀(x) U₁(x) U₂(x) · w_{u₃}`; `prod_wordMid_internal` (repair R1): on an internal
   block the cyclic product from the parent is `U(x) P(x) Q(x) = 1`; `hostMap_wordZ_internal`:
   internal blocks are `λ_0 ρ_2`, independent of `x` and of the words; `dependsOnOne_wordZ_leaf`;
   `hostMap_wordZ_of_not_inRegion`; `dependsOnOne_wordZ`.
4. Proposition U (IV). `hostMap_zW_root`: `F_H(z(s, x))_j = U₀(x) U₁(x) U₂(x)`; `zW_of_not`: off
   the tree `z(s, x)` is the seed; `zW_injective`; `range_zW`: the image of `s ↦ z(s, x)` is the
   fibre `{z | F_H(z)_j = U₀(x) U₁(x) U₂(x)}`; `card_filter_zW`: every point of the fibre has
   exactly one seed, every other point none; `card_seed_eq_card_fibre`.
5. The word gauge of a program (V). `hostMap_zMask_root` (i): `F_H(z(s, x))_j = P(x)`;
   `zMask_injective`, `range_zMask`, `card_filter_zMask` (ii); `hostMap_zMask_internal`,
   `dependsOnOne_zMask_leaf`, `hostMap_zMask_of_not_inRegion`, `dependsOnOne_zMask` (iii);
   `wordGauge`: the three together.
6. The planted bit (VI). `evenLex_spec`, `ofFn_mem_evenLex`: `evenLex` has `60` entries, strictly
   increasing, and contains every element of `A₅`; `card_bitA5`: `30` ones; `matchA5_check`
   (`decide`): `μ` is an involution, `b(μ(g)) = ¬ b(g)` and `g⁻¹ μ(g) = u α u⁻¹` for some `u ∈ A₅`;
   `exists_matching`: a bijection `b⁻¹(0) ≃ b⁻¹(1)`, `s ↦ t`, with `s⁻¹ t` conjugate to `α`;
   `bitA5_planted`: for `y ∈ {1, α}`, `b(g u y u⁻¹) = b(g) ⊕ [y = α]`.
7. The planted gauge (VII). `eval_plantWord`, `hostMap_zPlant_root`: `F_H(z)_j = g u P(x) u⁻¹`;
   `bitA5_zPlant_root`: `b(F_H(z)_j) = b(g) ⊕ [P(x) = α]` when `P(x) ∈ {1, α}`;
   `card_filter_zPlant`: then every point of `A₅^n` is `z(g, s, x)` for exactly one pair
   `(g, s)`; `dependsOnOne_zPlant`.

Comparison with the paper
- The split is the cyclic one of repair R1: the children of `v`, at the positions `π + 1` and
  `π + 2` of a child constraint where `v` sits at `π`, carry `P`, `Q` with `P Q = U_v⁻¹`, so that
  the block value `λ_a (W_a W_b W_c) ρ_c` is `λ_a ρ_c` (the cyclic product from `v` is conjugate to
  the product in the order of the positions). Unlike `Word.child` of `WordRung.lean`, which leaves
  a word of length `1` unsplit (its gadget value is the letter), `gaugeSplit` also splits it, as
  `U⁻¹ = U⁻¹ · []`: letters reach the leaves and every internal block is constant.
- The block parameters are those of `InversionRung.lean` (the table of §3.3″, with `λ_c = ρ_b⁻¹`
  at position `1`), with the root row `λ_{u₁} = 1`, `λ_{u₂} = ρ_{u₁}⁻¹`, `λ_{u₃} = ρ_{u₂}⁻¹` and
  `ρ_{u₃} = 1` (repair R3): no outer masks at `j`. The masks are the values of the seed at the
  tree variables other than `u₃` (`ρ_{u₁}`, `ρ_{u₂}`, and the two fresh parameters of each internal
  block, `2 + 2 · #internal = |tree| − 1`); the values of the seed off the tree are those of `z`.
- Proposition U is stated on the whole point `z(s, x) ∈ G^n`; since `z(s, x)` is the seed off the
  tree (`zW_of_not`), this is the statement on the tree coordinates. Injectivity is proved by
  induction down the tree as `gaugeZ_injective`, for any middle factors (the triangular system,
  `λ_b` before `λ_a` at position `3`, is `blockParam_inj`); the image by counting: with `ρ_{u₃}`
  free the map is a bijection of `G^n`, and on the fibre the root equation forces `ρ_{u₃} = 1`.
- The margin (repair R2) is the hypothesis `TernaryTree`: distinct tree variables, distinct tree
  constraints with injective scopes and different from `j`, and each tree variable only in its
  parent and child constraints, so that a leaf block meets the tree in one variable; the paper's
  tree ball of radius `2h` gives these. The capacity is `3 · 2^d`, the paper's `3 · 2^{h − 1}` with
  `h = d + 1`; `rootSplit` uses the pieces `2^d`, `2^d` and the rest instead of near-equal thirds.
- On `A₅` the table is the binary numeral of the string, `evenLex` is generated (lexicographic
  enumeration filtered by the parity of inversions) and checked against Mathlib's
  `alternatingGroup`. The `30` pairs of the matching, found by a computer search, are given as
  data and checked by `decide +kernel` in the convention above. Drawing `g` uniform on `A₅` and
  taking `(g, μ(g))` is the uniform oriented pair; the root word `Y = g u P u⁻¹` absorbs the
  constants into the letters (`P` nonempty), and `card_filter_zPlant` is the exact uniformity of
  `z` for every `x`: the deterministic core of the planted-law statement.
- The planted outputs other than `j` are literals for a fixed pair and seed
  (`dependsOnOne_zPlant`); the passage to `D ∘ π_r ⊕ c_r` and the error `ε_j(D)` is not done here.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only; the
finite checks on `A₅` are kernel reductions (`decide +kernel`). The host enters only through the
hypothesis `TernaryTree` (the tree and its margin). Not formalised: the existence of tree balls on
random hosts and its failure probability, Barrington's theorem (programs with output `1` or `α`),
the distributional statement for a predictor `D` and the error identity, and the corollaries
(exact computation, TC⁰, AC⁰[p] with amplification, the barriers).
-/

namespace WordGauge

open Finset HostMap ImageRung InversionRung WordRung

/-! ## (I) Words: the cyclic split for every length and the root words -/

section Split

variable {G : Type} [Group G] {N : ℕ}

/-- **The cyclic split of the gauge**: `U⁻¹ = P · Q` with `|P| = ⌈|U|/2⌉`, for every word `U`;
`gaugeSplit U true = P`, `gaugeSplit U false = Q`. -/
def gaugeSplit (U : Word G N) (b : Bool) : Word G N :=
  if b then (Word.inverse U).take (Word.half U) else (Word.inverse U).drop (Word.half U)

/-- `P(x) Q(x) = U(x)⁻¹`, for every word `U`. -/
theorem eval_gaugeSplit_mul (U : Word G N) (x : Fin N → Bool) :
    Word.eval (gaugeSplit U true) x * Word.eval (gaugeSplit U false) x = (Word.eval U x)⁻¹ := by
  simp only [gaugeSplit, ↓reduceIte, Bool.false_eq_true]
  rw [← Word.eval_append, List.take_append_drop, Word.eval_inverse]

/-- For `|U| ≥ 2`, the split is that of `Word.child`. -/
theorem child_eq_gaugeSplit {U : Word G N} (h : 2 ≤ U.length) (b : Bool) :
    Word.child U b = gaugeSplit U b := by
  simp [Word.child, gaugeSplit, h]

/-- If `|U| ≤ 2^{e + 1}`, then both halves have length `≤ 2^e`. -/
theorem length_gaugeSplit {U : Word G N} {e : ℕ} (h : U.length ≤ 2 ^ (e + 1)) (b : Bool) :
    (gaugeSplit U b).length ≤ 2 ^ e := by
  rw [pow_succ] at h
  unfold gaugeSplit Word.half
  split_ifs
  · simp only [List.length_take, Word.length_inverse]
    omega
  · simp only [List.length_drop, Word.length_inverse]
    omega

/-- A word of length `≤ 1` depends on at most one bit. -/
theorem dependsOnOne_eval {U : Word G N} (h : U.length ≤ 1) :
    DependsOnOne fun x => Word.eval U x := by
  rcases U with _ | ⟨ℓ, _ | ⟨ℓ', U⟩⟩
  · exact Or.inl fun x x' => rfl
  · refine Or.inr ⟨ℓ.bit, fun x x' hx => ?_⟩
    simp [Word.eval, Letter.eval, hx]
  · exact absurd h (by simp)

/-- **The root words**: `P` cut into three consecutive pieces, the first two of length `c`. -/
def rootSplit (c : ℕ) (P : Word G N) : Fin 3 → Word G N :=
  ![P.take c, (P.drop c).take c, (P.drop c).drop c]

/-- The product `U₀(x) U₁(x) U₂(x)` of three root words. -/
def rootVal (U : Fin 3 → Word G N) (x : Fin N → Bool) : G :=
  Word.eval (U 0) x * Word.eval (U 1) x * Word.eval (U 2) x

/-- The three pieces multiply to `P(x)`. -/
theorem rootVal_rootSplit (c : ℕ) (P : Word G N) (x : Fin N → Bool) :
    rootVal (rootSplit c P) x = Word.eval P x := by
  simp only [rootVal, rootSplit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [mul_assoc, ← Word.eval_append, List.take_append_drop, ← Word.eval_append,
    List.take_append_drop]

omit [Group G] in
/-- For `|P| ≤ 3c`, the three pieces have length `≤ c`. -/
theorem length_rootSplit {c : ℕ} {P : Word G N} (hP : P.length ≤ 3 * c) (i : Fin 3) :
    (rootSplit c P i).length ≤ c := by
  fin_cases i
  · simp [rootSplit]
  · simp [rootSplit]
  · simp [rootSplit]
    omega

end Split

/-! ## (II) Masked points -/

section Mask

variable {G : Type} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*}
  {d : ℕ}

/-- **The masked point** with middle factors `μ`: `z_v = λ_v μ_v ρ_v`, with the parameters
`(λ_v, ρ_v)` of `varParam` for the fresh values `w` and `λ_{W j 0} = e`. -/
noncomputable def maskPt (T : TernaryTree W j κ d) (w : Fin n → G) (e : G) (μ : Fin n → G) :
    Fin n → G :=
  fun v => (varParam T w e v).1 * μ v * (varParam T w e v).2

variable (T : TernaryTree W j κ d)

/-- The gauged point of `InversionRung.lean` is the masked point with middle factors
`g^{s_v(x)}`. -/
theorem gaugeZ_eq_maskPt {q : ℕ} (ι : Multiplicative (ZMod q) →* G) (se : (Fin n → G) × G)
    (x : Fin (3 * 2 ^ d) → Bool) :
    gaugeZ T ι se x = maskPt T se.1 se.2 fun v => ι (Multiplicative.ofAdd (expo T q x v)) :=
  rfl

/-- **The gauge identity with arbitrary middle factors**: if `ρ_a λ_b = ρ_b λ_c = 1`, then
`(λ_a u_a ρ_a)(λ_b u_b ρ_b)(λ_c u_c ρ_c) = λ_a (u_a u_b u_c) ρ_c`. -/
theorem mask_mul (P₀ P₁ P₂ : G × G) (u₀ u₁ u₂ : G) (h₀₁ : P₀.2 * P₁.1 = 1)
    (h₁₂ : P₁.2 * P₂.1 = 1) :
    P₀.1 * u₀ * P₀.2 * (P₁.1 * u₁ * P₁.2) * (P₂.1 * u₂ * P₂.2) =
      P₀.1 * (u₀ * u₁ * u₂) * P₂.2 := by
  obtain ⟨l₀, r₀⟩ := P₀
  obtain ⟨l₁, r₁⟩ := P₁
  obtain ⟨l₂, r₂⟩ := P₂
  simp only at h₀₁ h₁₂ ⊢
  rw [eq_inv_of_mul_eq_one_right h₀₁, eq_inv_of_mul_eq_one_right h₁₂]
  group

/-- **A masked block.** If the parameters at the positions of `c` follow the table from the
position `r₀`, then `F_H(z)_c = λ_0 (μ_0 μ_1 μ_2) ρ_2`. -/
theorem hostMap_maskPt (w : Fin n → G) (e : G) (μ : Fin n → G) {c : Fin m} {r₀ : Fin 3}
    {P : G × G} (hP : ∀ r, varParam T w e (W c r) = blockParam r₀ P (w ∘ W c) r) :
    hostMap W (maskPt T w e μ) c = (blockParam r₀ P (w ∘ W c) 0).1 *
      (μ (W c 0) * μ (W c 1) * μ (W c 2)) * (blockParam r₀ P (w ∘ W c) 2).2 := by
  rw [hostMap_apply]
  simp only [maskPt, hP]
  exact mask_mul _ _ _ _ _ _ (blockParam_gauge r₀ P _).1 (blockParam_gauge r₀ P _).2

/-- One step of the injectivity proof: if two seeds `w`, `w'` give the same masked point and the
parameters on the scope of `c` follow the table from the same `P` at `r₀`, then `w` and `w'` agree
at the two other positions of `c`. -/
theorem mask_step {w w' : Fin n → G} {e : G} {μ : Fin n → G}
    (H : ∀ v, maskPt T w e μ v = maskPt T w' e μ v) {c : Fin m} {r₀ : Fin 3} {P : G × G}
    (hP : ∀ r, varParam T w e (W c r) = blockParam r₀ P (w ∘ W c) r)
    (hP' : ∀ r, varParam T w' e (W c r) = blockParam r₀ P (w' ∘ W c) r) :
    ∀ r, r ≠ r₀ → w (W c r) = w' (W c r) :=
  blockParam_inj (a := w ∘ W c) (a' := w' ∘ W c) (u := fun r => μ (W c r)) fun r _ => by
    have := H (W c r)
    simp only [maskPt] at this
    rw [hP, hP'] at this
    exact this

/-- **Injectivity of the masks**: for every `e` and every middle `μ`, `w ↦ z` is injective (by
induction down the tree, every fresh value is recovered from `z` and the parameters above it). -/
theorem maskPt_injective (e : G) (μ : Fin n → G) : Function.Injective fun w => maskPt T w e μ := by
  intro w w' hww
  have H : ∀ v, maskPt T w e μ v = maskPt T w' e μ v := fun v => congrFun hww v
  have hroot0 : w (W j 0) = w' (W j 0) := by
    have := H (W j 0)
    simp only [maskPt, varParam_root, blockParam_self] at this
    exact mul_left_cancel this
  have hroot : ∀ r, r ≠ 0 → w (W j r) = w' (W j r) :=
    mask_step T H (varParam_root T w e) fun r => by rw [varParam_root, hroot0]
  have key : ∀ p : List (κ × Bool), p.length ≤ d → ∀ i,
      param T w e i p = param T w' e i p ∧ w (T.var i p) = w' (T.var i p) := by
    intro p
    induction p with
    | nil =>
      intro _ i
      refine ⟨?_, ?_⟩
      · simp only [param]
        rw [blockParam_congr (a := w ∘ W j) (a' := w' ∘ W j) hroot, hroot0]
      · rw [T.var_nil]
        by_cases hi : i = 0
        · subst hi
          exact hroot0
        · exact hroot i hi
    | cons kb p ih =>
      obtain ⟨k, b⟩ := kb
      intro hl i
      have hp : p.length < d := by simp at hl; omega
      have hP := (ih hp.le i).1
      have hstep := mask_step T H (varParam_internal T w e hp k)
        fun r => by rw [varParam_internal T w' e hp k, ← hP]
      refine ⟨?_, ?_⟩
      · simp only [param]
        rw [blockParam_congr (a := w ∘ W (T.con i p k)) (a' := w' ∘ W (T.con i p k)) hstep, hP]
      · obtain ⟨rb, hrb⟩ := T.mem_child i p k b hp
        obtain ⟨rp, hrp⟩ := T.mem_con i p k hp.le
        rw [← hrb]
        refine hstep rb fun h => ?_
        rw [← hrp, pos_eq (T.inj i p k hp.le)] at h
        rw [h, hrp] at hrb
        have := congrArg List.length (T.var_inj _ _ _ _ hp.le hl hrb).2
        simp at this
  funext v
  by_cases hv : ∃ i p, p.length ≤ d ∧ T.var i p = v
  · obtain ⟨i, p, hp, rfl⟩ := hv
    exact (key p hp i).2
  · push Not at hv
    have := H v
    simp only [maskPt, varParam_of_not T _ _ hv, mul_one] at this
    exact mul_right_cancel this

end Mask

/-! ## (III) The word gauge -/

section Design

variable {G : Type} [Group G] {N n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*}
  {d : ℕ}

/-- **The words on the tree**: the word carried by the tree variable `var i p`, from the root
words `U`, by the cyclic split: the child of `var i p` at the position `pt + 1` of `con i p k`
receives `P`, the other one `Q`, with `U⁻¹ = P · Q`. -/
noncomputable def gaugeWord (T : TernaryTree W j κ d) (U : Fin 3 → Word G N) (i : Fin 3) :
    List (κ × Bool) → Word G N
  | [] => U i
  | (k, b) :: p => gaugeSplit (gaugeWord T U i p) (first T i p k b)

/-- The middle factors: the word values on the tree, `1` off the tree. -/
noncomputable def wordMid (T : TernaryTree W j κ d) (U : Fin 3 → Word G N) (x : Fin N → Bool) :
    Fin n → G :=
  treeLift T fun i p => Word.eval (gaugeWord T U i p) x

/-- **The word gauge** `z(w, x)`: `z_v = λ_v U_v(x) ρ_v` on the tree, with `λ_{W j 0} = 1`,
and `z_v = w_v` off the tree. -/
noncomputable def wordZ (T : TernaryTree W j κ d) (U : Fin 3 → Word G N) (w : Fin n → G)
    (x : Fin N → Bool) : Fin n → G :=
  maskPt T w 1 (wordMid T U x)

variable (T : TernaryTree W j κ d)

/-- `|A(var i p)| ≤ 2^{d − |p|}` when the root words have length `≤ 2^d`. -/
theorem length_gaugeWord {U : Fin 3 → Word G N} (hU : ∀ i, (U i).length ≤ 2 ^ d) (i : Fin 3)
    {p : List (κ × Bool)} (hp : p.length ≤ d) :
    (gaugeWord T U i p).length ≤ 2 ^ (d - p.length) := by
  induction p with
  | nil => simpa [gaugeWord] using hU i
  | cons kb p ih =>
    obtain ⟨k, b⟩ := kb
    have hp' : p.length < d := by simpa using hp
    have ih := ih hp'.le
    rw [show d - p.length = d - (p.length + 1) + 1 by omega] at ih
    simpa [gaugeWord] using length_gaugeSplit ih (first T i p k b)

variable {U : Fin 3 → Word G N} {w : Fin n → G} {x : Fin N → Bool}

/-- The middle factor at a tree variable is its word value. -/
theorem wordMid_var {i : Fin 3} {p : List (κ × Bool)} (hp : p.length ≤ d) :
    wordMid T U x (T.var i p) = Word.eval (gaugeWord T U i p) x :=
  treeLift_var T _ hp

/-- The middle factor off the tree is `1`. -/
theorem wordMid_of_not {v : Fin n} (hv : ¬ IsTreeVar T v) : wordMid T U x v = 1 :=
  treeLift_of_not T _ hv

/-- `z(w, x)` at a tree variable. -/
theorem wordZ_var {i : Fin 3} {p : List (κ × Bool)} (hp : p.length ≤ d) :
    wordZ T U w x (T.var i p) =
      (param T w 1 i p).1 * Word.eval (gaugeWord T U i p) x * (param T w 1 i p).2 := by
  simp only [wordZ, maskPt, varParam_var T w 1 hp, wordMid_var T hp]

/-- `z(w, x)` off the tree is the seed. -/
theorem wordZ_of_not {v : Fin n} (hv : ¬ IsTreeVar T v) : wordZ T U w x v = w v := by
  have h : ∀ i p, p.length ≤ d → T.var i p ≠ v := fun i p hp h => hv ⟨(i, p), hp, h⟩
  simp only [wordZ, maskPt, varParam_of_not T w 1 h, wordMid_of_not T hv, mul_one]

/-- **The root block**: `F_H(z(w, x))_j = U₀(x) U₁(x) U₂(x) · w_{W j 2}`. -/
theorem hostMap_wordZ_root : hostMap W (wordZ T U w x) j = rootVal U x * w (W j 2) := by
  have hμ : ∀ r, wordMid T U x (W j r) = Word.eval (U r) x := fun r => by
    rw [← T.var_nil, wordMid_var T (Nat.zero_le _)]
    rfl
  rw [wordZ, hostMap_maskPt T w 1 _ (varParam_root T w 1), blockParam_self, hμ, hμ, hμ]
  simp only [one_mul]
  rfl

/-- **The daughters cancel the parent**: on an internal block, the middle factors multiply to
`1` (the cyclic product from the parent is `U(x) P(x) Q(x) = 1`). -/
theorem prod_wordMid_internal {i : Fin 3} {p : List (κ × Bool)} (hp : p.length < d) (k : κ) :
    wordMid T U x (W (T.con i p k) 0) * wordMid T U x (W (T.con i p k) 1) *
      wordMid T U x (W (T.con i p k) 2) = 1 := by
  have e := prod_eq_rotProd (fun r => wordMid T U x (W (T.con i p k) r)) (pt T i p k)
  beta_reduce at e
  rw [e, W_pt T hp.le]
  obtain ⟨h1, h2, h21⟩ := W_pt_add_ne T (k := k) hp.le
  obtain ⟨b₁, hb₁⟩ := exists_child T hp h1
  obtain ⟨b₂, hb₂⟩ := exists_child T hp h2
  have hf₁ : first T i p k b₁ = true := decide_eq_true hb₁.symm
  have hf₂ : first T i p k b₂ = false := decide_eq_false (by rw [← hb₂]; exact h21)
  have hl : ∀ b, ((k, b) :: p).length ≤ d := fun b => by simp; omega
  rw [hb₁, hb₂, wordMid_var T hp.le, wordMid_var T (hl _), wordMid_var T (hl _)]
  simp only [gaugeWord, hf₁, hf₂]
  rw [rotProd_eq_iff, proposal_one, eval_gaugeSplit_mul, inv_inv]

/-- **Internal blocks are constant**: on an internal block, `F_H(z(w, x))` is `λ_0 ρ_2`, which
depends neither on `x` nor on the words. -/
theorem hostMap_wordZ_internal {i : Fin 3} {p : List (κ × Bool)} (hp : p.length < d) (k : κ) :
    hostMap W (wordZ T U w x) (T.con i p k) =
      (blockParam (pos W (T.con i p k) (T.var i p)) (param T w 1 i p)
        (w ∘ W (T.con i p k)) 0).1 *
      (blockParam (pos W (T.con i p k) (T.var i p)) (param T w 1 i p)
        (w ∘ W (T.con i p k)) 2).2 := by
  rw [wordZ, hostMap_maskPt T w 1 _ (varParam_internal T w 1 hp k),
    prod_wordMid_internal T hp k, mul_one]

/-- **Leaf blocks depend on at most one bit** when the root words have length `≤ 2^d`. -/
theorem dependsOnOne_wordZ_leaf (hU : ∀ i, (U i).length ≤ 2 ^ d) (w : Fin n → G) {i : Fin 3}
    {p : List (κ × Bool)} (hp : p.length = d) (k : κ) :
    DependsOnOne fun x => hostMap W (wordZ T U w x) (T.con i p k) := by
  obtain ⟨h1, h2, -⟩ := W_pt_add_ne T (i := i) (k := k) hp.le
  have hlen : (gaugeWord T U i p).length ≤ 1 := by
    have := length_gaugeWord T hU i hp.le
    rwa [hp, Nat.sub_self, pow_zero] at this
  have e : (fun x => hostMap W (wordZ T U w x) (T.con i p k)) = fun x =>
      rotProd (pt T i p k)
        ((param T w 1 i p).1 * Word.eval (gaugeWord T U i p) x * (param T w 1 i p).2)
        (w (W (T.con i p k) (pt T i p k + 1))) (w (W (T.con i p k) (pt T i p k + 2))) :=
    funext fun x => by
      rw [hostMap_con T _ hp.le, wordZ_var T hp.le, wordZ_of_not T (not_isTreeVar_leaf T hp h1),
        wordZ_of_not T (not_isTreeVar_leaf T hp h2)]
  rw [e]
  exact (dependsOnOne_eval hlen).comp fun g => rotProd (pt T i p k)
    ((param T w 1 i p).1 * g * (param T w 1 i p).2)
    (w (W (T.con i p k) (pt T i p k + 1))) (w (W (T.con i p k) (pt T i p k + 2)))

/-- **Outside the region**, `F_H(z(w, x))_c` is the product of the seeds on the scope of `c`. -/
theorem hostMap_wordZ_of_not_inRegion {c : Fin m} (hc : ¬ InRegion T c) :
    hostMap W (wordZ T U w x) c = w (W c 0) * w (W c 1) * w (W c 2) := by
  simp only [hostMap_apply, wordZ_of_not T (not_isTreeVar_of_not_inRegion T hc _)]

/-- **Every output other than the root is constant or depends on one bit.** -/
theorem dependsOnOne_wordZ (hU : ∀ i, (U i).length ≤ 2 ^ d) (w : Fin n → G) {c : Fin m}
    (hcj : c ≠ j) : DependsOnOne fun x => hostMap W (wordZ T U w x) c := by
  by_cases hB : ∃ i p k, p.length ≤ d ∧ T.con i p k = c
  · obtain ⟨i, p, k, hp, rfl⟩ := hB
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact Or.inl fun x x' => by
        beta_reduce
        rw [hostMap_wordZ_internal T hlt k, hostMap_wordZ_internal T hlt k]
    · exact dependsOnOne_wordZ_leaf T hU w heq k
  · have hc : ¬ InRegion T c := by
      rintro (h | h)
      exacts [hcj h, hB h]
    exact Or.inl fun x x' => by
      beta_reduce
      rw [hostMap_wordZ_of_not_inRegion T hc, hostMap_wordZ_of_not_inRegion T hc]

end Design

/-! ## (IV) Seeds and Proposition U -/

section Seeds

variable {G : Type} [Group G] {N n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*}
  {d : ℕ}

/-- A seed (one group element at every variable other than `u`) extended by `1` at `u`. -/
def seedExt (u : Fin n) (s : {v : Fin n // v ≠ u} → G) : Fin n → G := fun v =>
  if h : v = u then 1 else s ⟨v, h⟩

/-- The extended seed is `1` at `u`. -/
theorem seedExt_self (u : Fin n) (s : {v : Fin n // v ≠ u} → G) : seedExt u s u = 1 := by
  simp [seedExt]

/-- The extended seed reads the seed away from `u`. -/
theorem seedExt_of_ne {u v : Fin n} (s : {v : Fin n // v ≠ u} → G) (h : v ≠ u) :
    seedExt u s v = s ⟨v, h⟩ := by
  simp [seedExt, h]

/-- Extending seeds is injective. -/
theorem seedExt_injective (u : Fin n) : Function.Injective (seedExt (G := G) u) := by
  intro s s' h
  funext v
  have := congrFun h v.1
  rwa [seedExt_of_ne s v.2, seedExt_of_ne s' v.2] at this

/-- **The masked point with fixed root masks** `z(s, x)`, for a seed `s` (one group element at
every variable other than the third root `W j 2`): the word gauge with `λ_{W j 0} = 1` and
`ρ_{W j 2} = 1`. The masks are the values of `s` at the tree variables (`|tree| − 1` of them);
the values of `s` off the tree are the values of `z(s, x)` there. -/
noncomputable def zW (T : TernaryTree W j κ d) (U : Fin 3 → Word G N)
    (s : {v : Fin n // v ≠ W j 2} → G) (x : Fin N → Bool) : Fin n → G :=
  wordZ T U (seedExt (W j 2) s) x

variable (T : TernaryTree W j κ d) (U : Fin 3 → Word G N) (x : Fin N → Bool)

/-- **(i) The root value is the word value**: `F_H(z(s, x))_j = U₀(x) U₁(x) U₂(x)`. -/
theorem hostMap_zW_root (s : {v : Fin n // v ≠ W j 2} → G) :
    hostMap W (zW T U s x) j = rootVal U x := by
  rw [zW, hostMap_wordZ_root, seedExt_self, mul_one]

/-- Off the tree, `z(s, x)` is the seed. -/
theorem zW_of_not (s : {v : Fin n // v ≠ W j 2} → G) {v : Fin n} (hv : ¬ IsTreeVar T v)
    (hv' : v ≠ W j 2) : zW T U s x v = s ⟨v, hv'⟩ := by
  rw [zW, wordZ_of_not T hv, seedExt_of_ne s hv']

/-- **Proposition U, injectivity**: for every `x`, `s ↦ z(s, x)` is injective. -/
theorem zW_injective : Function.Injective fun s => zW T U s x :=
  (maskPt_injective T 1 (wordMid T U x)).comp (seedExt_injective (W j 2))

/-- **Proposition U, the image**: for every `x`, the image of `s ↦ z(s, x)` is exactly the fibre
`{z | z_{W j 0} z_{W j 1} z_{W j 2} = U₀(x) U₁(x) U₂(x)}`. -/
theorem range_zW [Finite G] :
    Set.range (fun s => zW T U s x) = {z | hostMap W z j = rootVal U x} := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact hostMap_zW_root T U x s
  · intro hz
    obtain ⟨w, hw⟩ := Finite.surjective_of_injective (maskPt_injective T 1 (wordMid T U x)) z
    beta_reduce at hw
    have h1 : w (W j 2) = 1 := by
      have h := hostMap_wordZ_root T (U := U) (w := w) (x := x)
      rw [wordZ, hw, show hostMap W z j = rootVal U x from hz] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    have hext : seedExt (W j 2) (fun v => w v.1) = w := by
      funext v
      by_cases h : v = W j 2
      · subst h
        rw [seedExt_self, h1]
      · rw [seedExt_of_ne _ h]
    refine ⟨fun v => w v.1, ?_⟩
    show wordZ T U (seedExt (W j 2) fun v => w v.1) x = z
    rw [hext]
    exact hw

/-- **Proposition U, counted**: for every `x`, every point of the fibre is `z(s, x)` for exactly
one seed, every other point for none. -/
theorem card_filter_zW [Fintype G] [DecidableEq G] (z : Fin n → G) :
    (univ.filter fun s => zW T U s x = z).card = if hostMap W z j = rootVal U x then 1 else 0 := by
  split_ifs with hz
  · obtain ⟨s₀, hs₀⟩ := (Set.ext_iff.1 (range_zW T U x) z).2 hz
    rw [card_eq_one]
    refine ⟨s₀, ?_⟩
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => zW_injective T U x (h.trans hs₀.symm), fun h => h ▸ hs₀⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro s - rfl
    exact hz (hostMap_zW_root T U x s)

include T in
/-- **Proposition U, the count of seeds**: there are as many seeds as points in the fibre. -/
theorem card_seed_eq_card_fibre [Fintype G] [DecidableEq G] :
    Fintype.card ({v : Fin n // v ≠ W j 2} → G) =
      (univ.filter fun z : Fin n → G => hostMap W z j = rootVal U x).card := by
  rw [← card_univ, ← card_image_of_injective univ (zW_injective T U x)]
  congr 1
  ext z
  simp only [mem_image, mem_univ, true_and, mem_filter]
  exact Set.ext_iff.1 (range_zW T U x) z

end Seeds

/-! ## (V) The word gauge of a word program -/

section Program

variable {G : Type} [Group G] {N n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*}
  {d : ℕ}

/-- **The fixed-root word gauge of a word program** `P`: the masked point `z(s, x)` with the root
words `rootSplit (2^d) P` (`P` cut into three pieces, carried by the three roots). -/
noncomputable def zMask (T : TernaryTree W j κ d) (P : Word G N)
    (s : {v : Fin n // v ≠ W j 2} → G) (x : Fin N → Bool) : Fin n → G :=
  zW T (rootSplit (2 ^ d) P) s x

variable (T : TernaryTree W j κ d) (P : Word G N) (x : Fin N → Bool)

/-- **(i) The root value is exactly the word value**: `F_H(z(s, x))_j = P(x)`. -/
theorem hostMap_zMask_root (s : {v : Fin n // v ≠ W j 2} → G) :
    hostMap W (zMask T P s x) j = Word.eval P x := by
  rw [zMask, hostMap_zW_root, rootVal_rootSplit]

/-- **(ii) Proposition U, injectivity**: for every `x`, `s ↦ z(s, x)` is injective. -/
theorem zMask_injective : Function.Injective fun s => zMask T P s x :=
  zW_injective T _ x

/-- **(ii) Proposition U, the image**: for every `x`, the image of `s ↦ z(s, x)` is exactly the
fibre `{z | z_{W j 0} z_{W j 1} z_{W j 2} = P(x)}`. -/
theorem range_zMask [Finite G] :
    Set.range (fun s => zMask T P s x) = {z | hostMap W z j = Word.eval P x} := by
  rw [← rootVal_rootSplit (2 ^ d) P x]
  exact range_zW T _ x

/-- **(ii) Proposition U, counted**: for every `x`, every point of the fibre `F_H(z)_j = P(x)` is
`z(s, x)` for exactly one seed `s`, every other point for none; so for a uniform seed, `z(s, x)`
is uniform on the fibre. -/
theorem card_filter_zMask [Fintype G] [DecidableEq G] (z : Fin n → G) :
    (univ.filter fun s => zMask T P s x = z).card =
      if hostMap W z j = Word.eval P x then 1 else 0 := by
  rw [← rootVal_rootSplit (2 ^ d) P x]
  exact card_filter_zW T _ x z

/-- **(iii) Internal blocks are constant**: `F_H(z(s, x))` does not depend on `x` at the internal
tree constraints. -/
theorem hostMap_zMask_internal (s : {v : Fin n // v ≠ W j 2} → G) {i : Fin 3}
    {p : List (κ × Bool)} (hp : p.length < d) (k : κ) (x' : Fin N → Bool) :
    hostMap W (zMask T P s x) (T.con i p k) = hostMap W (zMask T P s x') (T.con i p k) := by
  simp only [zMask, zW]
  rw [hostMap_wordZ_internal T hp k, hostMap_wordZ_internal T hp k]

/-- **(iii) Leaf blocks depend on at most one bit**, for `|P| ≤ 3 · 2^d`. -/
theorem dependsOnOne_zMask_leaf {P : Word G N} (hP : P.length ≤ 3 * 2 ^ d)
    (s : {v : Fin n // v ≠ W j 2} → G) {i : Fin 3} {p : List (κ × Bool)} (hp : p.length = d)
    (k : κ) : DependsOnOne fun x => hostMap W (zMask T P s x) (T.con i p k) :=
  dependsOnOne_wordZ_leaf T (length_rootSplit hP) _ hp k

/-- **(iii) Outside the region, the outputs are constant**: the product of the seeds. -/
theorem hostMap_zMask_of_not_inRegion (s : {v : Fin n // v ≠ W j 2} → G) {c : Fin m}
    (hc : ¬ InRegion T c) (x' : Fin N → Bool) :
    hostMap W (zMask T P s x) c = hostMap W (zMask T P s x') c := by
  simp only [zMask, zW]
  rw [hostMap_wordZ_of_not_inRegion T hc, hostMap_wordZ_of_not_inRegion T hc]

/-- **(iii) Every output other than the root is constant or depends on one bit**, for
`|P| ≤ 3 · 2^d`. -/
theorem dependsOnOne_zMask {P : Word G N} (hP : P.length ≤ 3 * 2 ^ d)
    (s : {v : Fin n // v ≠ W j 2} → G) {c : Fin m} (hcj : c ≠ j) :
    DependsOnOne fun x => hostMap W (zMask T P s x) c :=
  dependsOnOne_wordZ T (length_rootSplit hP) _ hcj

/-- **The word gauge with fixed root masks** (main statement). Let `P` be a word program over a
finite group `G`, placed on a ternary tree of depth `d + 1` at `j` by the cyclic split, with the
root masks `λ_{W j 0} = ρ_{W j 2} = 1`. For every `x`:
(i) `F_H(z(s, x))_j = P(x)` for every seed `s`;
(ii) (Proposition U) `s ↦ z(s, x)` is injective, and every point `z` with `F_H(z)_j = P(x)` has
exactly one seed, every other point none;
(iii) for `|P| ≤ 3 · 2^d` and every seed, the internal tree constraints do not depend on `x`, and
every output other than `j` is constant or depends on a single bit. -/
theorem wordGauge [Fintype G] [DecidableEq G] :
    (∀ s, hostMap W (zMask T P s x) j = Word.eval P x) ∧
    Function.Injective (fun s => zMask T P s x) ∧
    (∀ z, (univ.filter fun s => zMask T P s x = z).card =
      if hostMap W z j = Word.eval P x then 1 else 0) ∧
    (∀ s i p k x', p.length < d →
      hostMap W (zMask T P s x) (T.con i p k) = hostMap W (zMask T P s x') (T.con i p k)) ∧
    (P.length ≤ 3 * 2 ^ d → ∀ s c, c ≠ j → DependsOnOne fun x => hostMap W (zMask T P s x) c) :=
  ⟨hostMap_zMask_root T P x, zMask_injective T P x, card_filter_zMask T P x,
    fun s _ _ k x' hp => hostMap_zMask_internal T P x s hp k x',
    fun hP s _ hcj => dependsOnOne_zMask T hP s hcj⟩

end Program

/-! ## (VI) The planted bit on `A₅` and its perfect matching -/

section A5

/-- `A₅`, the even permutations of `{0, …, 4}`, with the product of `Equiv.Perm`:
`(σ τ)(i) = σ(τ(i))` (apply `τ` first). -/
abbrev A5 := alternatingGroup (Fin 5)

/-- The permutations of the list `l`, as one-line notations, in lexicographic order when `l` is
increasing (`k = |l|`). -/
def lexPerms : ℕ → List (Fin 5) → List (List (Fin 5))
  | 0, _ => [[]]
  | k + 1, l => l.flatMap fun a => (lexPerms k (l.erase a)).map (a :: ·)

/-- The number of inversions of a one-line notation. -/
def inversions : List (Fin 5) → ℕ
  | [] => 0
  | a :: l => (l.filter (· < a)).length + inversions l

/-- The even permutations of `{0, …, 4}`, in lexicographic order of their one-line notation. -/
def evenLex : List (List (Fin 5)) :=
  (lexPerms 5 (List.finRange 5)).filter fun l => inversions l % 2 == 0

/-- The table of the planted bit, as the binary numeral of the string
`010111011111000101100111000010011010010011101011011100001000`. -/
def tableNat : ℕ := 0b010111011111000101100111000010011010010011101011011100001000

/-- The `60` entries of the table, from left to right. -/
def tableBits : List Bool := (List.range 60).map fun i => tableNat.testBit (59 - i)

/-- The bit of a one-line notation: the entry of the table at its rank in `evenLex`. -/
def bitLine (l : List (Fin 5)) : Bool := ((evenLex.zip tableBits).lookup l).getD false

/-- **The planted bit** `b : A₅ → {0, 1}`: the table entry at the rank of the one-line notation
of `g` among the even permutations in lexicographic order. -/
def bitA5 (g : A5) : Bool := bitLine (List.ofFn (g : Equiv.Perm (Fin 5)))

/-- `evenLex` has `60` entries, strictly increasing in the lexicographic order. -/
theorem evenLex_spec : evenLex.length = 60 ∧ evenLex.Pairwise (· < ·) := by
  decide +kernel

/-- Every element of `A₅` (Mathlib's `alternatingGroup`) has its one-line notation in `evenLex`,
so `evenLex` lists exactly the elements of `A₅`. -/
theorem ofFn_mem_evenLex : ∀ g : A5, List.ofFn (g : Equiv.Perm (Fin 5)) ∈ evenLex := by
  decide +kernel

/-- The table has `30` ones on `A₅`. -/
theorem card_bitA5 : (univ.filter fun g : A5 => bitA5 g = true).card = 30 := by
  decide +kernel

/-- The `5`-cycle `α = (0 1 2 3 4)`, `α(i) = i + 1`. -/
def alpha5 : A5 :=
  ⟨finRotate 5, by rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]; decide⟩

/-- `α ≠ 1`. -/
theorem alpha5_ne_one : alpha5 ≠ 1 := by
  decide +kernel

/-- The function of a one-line notation. -/
def lineFun (l : List (Fin 5)) (i : Fin 5) : Fin 5 := l.getD i 0

/-- The inverse function of a one-line notation. -/
def lineInv (l : List (Fin 5)) (i : Fin 5) : Fin 5 :=
  ((List.finRange 5).find? fun k : Fin 5 => l.getD k.1 0 = i).getD 0

/-- The permutation of a one-line notation (`1` if it is not one). -/
def ofLine (l : List (Fin 5)) : Equiv.Perm (Fin 5) :=
  if h : (∀ i, lineInv l (lineFun l i) = i) ∧ ∀ i, lineFun l (lineInv l i) = i then
    ⟨lineFun l, lineInv l, h.1, h.2⟩ else 1

/-- An even permutation as an element of `A₅` (`1` for an odd one). -/
def toA5 (σ : Equiv.Perm (Fin 5)) : A5 :=
  if h : Equiv.Perm.sign σ = 1 then ⟨σ, Equiv.Perm.mem_alternatingGroup.2 h⟩ else 1

/-- The `30` matched pairs `(s, t)`, `b(s) = 0`, `b(t) = 1`, in one-line notation. -/
def matchPairs : List (List (Fin 5) × List (Fin 5)) :=
  [([0,1,2,3,4], [1,4,3,0,2]), ([0,1,4,2,3], [1,4,2,3,0]), ([0,3,1,2,4], [4,2,3,0,1]),
   ([1,0,2,4,3], [3,4,1,2,0]), ([1,0,3,2,4], [2,3,1,4,0]), ([1,0,4,3,2], [0,4,3,2,1]),
   ([1,2,3,4,0], [2,4,1,0,3]), ([1,3,2,0,4], [4,0,3,1,2]), ([1,3,4,2,0], [4,0,2,3,1]),
   ([2,0,1,3,4], [1,4,0,2,3]), ([2,0,3,4,1], [3,1,4,0,2]), ([2,0,4,1,3], [0,4,1,3,2]),
   ([2,1,0,4,3], [0,2,3,1,4]), ([2,1,4,3,0], [3,4,2,0,1]), ([2,3,0,1,4], [3,1,2,4,0]),
   ([2,4,0,3,1], [0,2,1,4,3]), ([2,4,3,1,0], [3,2,0,4,1]), ([3,0,1,4,2], [0,2,4,3,1]),
   ([3,0,4,2,1], [4,1,0,3,2]), ([3,1,0,2,4], [2,3,4,0,1]), ([3,2,1,0,4], [0,3,4,1,2]),
   ([3,4,0,1,2], [2,1,3,0,4]), ([4,0,1,2,3], [3,2,4,1,0]), ([4,1,2,0,3], [1,3,0,4,2]),
   ([4,1,3,2,0], [3,0,2,1,4]), ([4,2,0,1,3], [0,3,2,4,1]), ([4,2,1,3,0], [0,4,2,1,3]),
   ([4,3,0,2,1], [1,2,4,0,3]), ([4,3,1,0,2], [1,2,0,3,4]), ([4,3,2,1,0], [0,1,3,4,2])]

/-- The partner of a one-line notation in `matchPairs`. -/
def matchLine (l : List (Fin 5)) : List (Fin 5) :=
  match matchPairs.lookup l with
  | some t => t
  | none => ((matchPairs.map Prod.swap).lookup l).getD l

/-- **The matching** `μ : A₅ → A₅`: the partner of `g` in `matchPairs`. -/
def matchA5 (g : A5) : A5 := toA5 (ofLine (matchLine (List.ofFn (g : Equiv.Perm (Fin 5)))))

/-- **The perfect matching, checked by `decide`**: `μ` is an involution exchanging `b⁻¹(0)` and
`b⁻¹(1)`, and `g⁻¹ μ(g)` is conjugate to `α` in `A₅`, for every `g ∈ A₅`. -/
theorem matchA5_check : ∀ g : A5, matchA5 (matchA5 g) = g ∧ bitA5 (matchA5 g) = !bitA5 g ∧
    ∃ u : A5, u * alpha5 * u⁻¹ = g⁻¹ * matchA5 g := by
  decide +kernel

/-- The perfect matching, with `IsConj`. -/
theorem matchA5_spec (g : A5) : matchA5 (matchA5 g) = g ∧ bitA5 (matchA5 g) = !bitA5 g ∧
    IsConj alpha5 (g⁻¹ * matchA5 g) :=
  ⟨(matchA5_check g).1, (matchA5_check g).2.1, isConj_iff.2 (matchA5_check g).2.2⟩

/-- **`b⁻¹(0)` and `b⁻¹(1)` are perfectly matched along the class of `α`**: a bijection
`s ↦ t` from `b⁻¹(0)` onto `b⁻¹(1)` with `s⁻¹ t` conjugate to `α` in `A₅`. -/
theorem exists_matching : ∃ e : {g : A5 // bitA5 g = false} ≃ {g : A5 // bitA5 g = true},
    ∀ s, IsConj alpha5 (s.1⁻¹ * (e s).1) := by
  have h1 : ∀ s : {g : A5 // bitA5 g = false}, bitA5 (matchA5 s.1) = true := fun s => by
    rw [(matchA5_spec s.1).2.1, s.2, Bool.not_false]
  have h2 : ∀ t : {g : A5 // bitA5 g = true}, bitA5 (matchA5 t.1) = false := fun t => by
    rw [(matchA5_spec t.1).2.1, t.2, Bool.not_true]
  refine ⟨⟨fun s => ⟨matchA5 s.1, h1 s⟩, fun t => ⟨matchA5 t.1, h2 t⟩, fun s => ?_, fun t => ?_⟩,
    fun s => ?_⟩
  · apply Subtype.ext
    dsimp only
    exact (matchA5_spec s.1).1
  · apply Subtype.ext
    dsimp only
    exact (matchA5_spec t.1).1
  · dsimp only [Equiv.coe_fn_mk]
    exact (matchA5_spec s.1).2.2

/-- `μ(g) = y` iff `g = μ(y)`. -/
theorem matchA5_eq_iff {g y : A5} : matchA5 g = y ↔ g = matchA5 y :=
  ⟨fun h => by rw [← h, (matchA5_spec g).1], fun h => by rw [h, (matchA5_spec y).1]⟩

/-- A conjugator `u` of the matched pair `(g, μ(g))`: `u α u⁻¹ = g⁻¹ μ(g)`. -/
noncomputable def matchConj (g : A5) : A5 := (isConj_iff.1 (matchA5_spec g).2.2).choose

/-- `u α u⁻¹ = g⁻¹ μ(g)`. -/
theorem matchConj_spec (g : A5) : matchConj g * alpha5 * (matchConj g)⁻¹ = g⁻¹ * matchA5 g :=
  (isConj_iff.1 (matchA5_spec g).2.2).choose_spec

/-- **The per-input identity**: for the oriented pair `(g, μ(g))`, `c = b(g)`, a conjugator `u`
with `u α u⁻¹ = g⁻¹ μ(g)` and `y ∈ {1, α}`, `b(g u y u⁻¹) = c ⊕ [y = α]`; indeed `g u y u⁻¹` is
`g` for `y = 1` and `μ(g)` for `y = α`. -/
theorem bitA5_planted (g : A5) {u : A5} (hu : u * alpha5 * u⁻¹ = g⁻¹ * matchA5 g) {y : A5}
    (hy : y = 1 ∨ y = alpha5) :
    bitA5 (g * u * y * u⁻¹) = xor (bitA5 g) (decide (y = alpha5)) := by
  rcases hy with rfl | rfl
  · rw [mul_one, mul_inv_cancel_right, decide_eq_false (Ne.symm alpha5_ne_one), Bool.xor_false]
  · rw [show g * u * alpha5 * u⁻¹ = g * (u * alpha5 * u⁻¹) by group, hu, mul_inv_cancel_left,
      (matchA5_spec g).2.1, decide_eq_true rfl, Bool.xor_true]

end A5

/-! ## (VII) The planted word gauge on `A₅` -/

section Planted

variable {G : Type} [Group G] {N : ℕ}

/-- The word `u P u⁻¹`: every letter conjugated by `u`. -/
def conjWord (u : G) (P : Word G N) : Word G N :=
  P.map fun ℓ => ⟨ℓ.bit, u * ℓ.val0 * u⁻¹, u * ℓ.val1 * u⁻¹⟩

/-- The word `g P`: `g` multiplied into the first letter. -/
def leftMul (g : G) : Word G N → Word G N
  | [] => []
  | ℓ :: P => ⟨ℓ.bit, g * ℓ.val0, g * ℓ.val1⟩ :: P

/-- `(u P u⁻¹)(x) = u P(x) u⁻¹`. -/
theorem eval_conjWord (u : G) (P : Word G N) (x : Fin N → Bool) :
    Word.eval (conjWord u P) x = u * Word.eval P x * u⁻¹ := by
  induction P with
  | nil => simp [conjWord, Word.eval]
  | cons ℓ P ih =>
    simp only [conjWord, Word.eval, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    unfold Letter.eval
    split_ifs <;> group

/-- `(g P)(x) = g P(x)` for a nonempty word `P`. -/
theorem eval_leftMul (g : G) {P : Word G N} (hP : P ≠ []) (x : Fin N → Bool) :
    Word.eval (leftMul g P) x = g * Word.eval P x := by
  obtain ⟨ℓ, P, rfl⟩ := List.exists_cons_of_ne_nil hP
  simp only [leftMul, Word.eval, List.map_cons, List.prod_cons, Letter.eval]
  split_ifs <;> group

/-- `|u P u⁻¹| = |P|`. -/
@[simp] theorem length_conjWord (u : G) (P : Word G N) : (conjWord u P).length = P.length :=
  List.length_map _

/-- `|g P| = |P|`. -/
@[simp] theorem length_leftMul (g : G) (P : Word G N) : (leftMul g P).length = P.length := by
  cases P <;> rfl

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*} {d : ℕ}

/-- **The planted root word** `Y = g u P u⁻¹` of the oriented pair `(g, μ(g))`, `u` its
conjugator. -/
noncomputable def plantWord (P : Word A5 N) (g : A5) : Word A5 N :=
  leftMul g (conjWord (matchConj g) P)

/-- **The planted point**: the fixed-root word gauge of `Y = g u P u⁻¹`, for the first element
`g` of the oriented pair and the seed `s`. -/
noncomputable def zPlant (T : TernaryTree W j κ d) (P : Word A5 N) (g : A5)
    (s : {v : Fin n // v ≠ W j 2} → A5) (x : Fin N → Bool) : Fin n → A5 :=
  zMask T (plantWord P g) s x

variable (T : TernaryTree W j κ d) {P : Word A5 N} {x : Fin N → Bool}

/-- `Y(x) = g u P(x) u⁻¹` for a nonempty `P`. -/
theorem eval_plantWord (hP : P ≠ []) (g : A5) :
    Word.eval (plantWord P g) x = g * matchConj g * Word.eval P x * (matchConj g)⁻¹ := by
  rw [plantWord, eval_leftMul g (by simpa [conjWord] using hP), eval_conjWord]
  group

/-- **The root of the planted point**: `F_H(z)_j = g u P(x) u⁻¹`. -/
theorem hostMap_zPlant_root (hP : P ≠ []) (g : A5) (s : {v : Fin n // v ≠ W j 2} → A5) :
    hostMap W (zPlant T P g s x) j = g * matchConj g * Word.eval P x * (matchConj g)⁻¹ := by
  rw [zPlant, hostMap_zMask_root, eval_plantWord hP]

/-- **The planted bit is `c ⊕ f(x)`**: for a nonempty program with `P(x) ∈ {1, α}`, every `g`
and every seed, `b(F_H(z)_j) = b(g) ⊕ [P(x) = α]`. -/
theorem bitA5_zPlant_root (hP : P ≠ []) (hx : Word.eval P x = 1 ∨ Word.eval P x = alpha5)
    (g : A5) (s : {v : Fin n // v ≠ W j 2} → A5) :
    bitA5 (hostMap W (zPlant T P g s x) j) = xor (bitA5 g) (decide (Word.eval P x = alpha5)) := by
  rw [hostMap_zPlant_root T hP]
  exact bitA5_planted g (matchConj_spec g) hx

/-- **The planted point is exactly uniform**: for a nonempty program with `P(x) ∈ {1, α}`, every
point of `A₅^n` is the planted point of exactly one pair `(g, s)`. -/
theorem card_filter_zPlant (hP : P ≠ []) (hx : Word.eval P x = 1 ∨ Word.eval P x = alpha5)
    (z : Fin n → A5) :
    (univ.filter fun gs : A5 × ({v : Fin n // v ≠ W j 2} → A5) =>
      zPlant T P gs.1 gs.2 x = z).card = 1 := by
  rw [card_filter, Fintype.sum_prod_type]
  have h1 : ∀ g : A5, (∑ s : {v : Fin n // v ≠ W j 2} → A5,
      if zPlant T P g s x = z then 1 else 0) =
        if hostMap W z j = g * matchConj g * Word.eval P x * (matchConj g)⁻¹ then 1 else 0 := by
    intro g
    rw [← card_filter, ← eval_plantWord hP]
    exact card_filter_zMask T (plantWord P g) x z
  rw [sum_congr rfl fun g _ => h1 g]
  rcases hx with hx | hx
  · simp only [hx, mul_one, mul_inv_cancel_right, sum_ite_eq, mem_univ, ↓reduceIte]
  · have h2 : ∀ g : A5, g * matchConj g * Word.eval P x * (matchConj g)⁻¹ = matchA5 g :=
      fun g => by
        rw [hx, show g * matchConj g * alpha5 * (matchConj g)⁻¹ =
          g * (matchConj g * alpha5 * (matchConj g)⁻¹) by group, matchConj_spec,
          mul_inv_cancel_left]
    simp only [h2, eq_comm (a := hostMap W z j), matchA5_eq_iff, sum_ite_eq', mem_univ,
      ↓reduceIte]

/-- **Each output other than the root is constant or depends on one bit**, for fixed `(g, s)`
and `|P| ≤ 3 · 2^d`. -/
theorem dependsOnOne_zPlant (hP : P.length ≤ 3 * 2 ^ d) (g : A5)
    (s : {v : Fin n // v ≠ W j 2} → A5) {c : Fin m} (hcj : c ≠ j) :
    DependsOnOne fun x => hostMap W (zPlant T P g s x) c :=
  dependsOnOne_zMask T (P := plantWord P g) (by simpa [plantWord] using hP) s hcj

end Planted

end WordGauge

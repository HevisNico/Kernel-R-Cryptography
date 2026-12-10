import ImageBridge

/-! # Two worlds behind one visible tuple, and the two-value promise rung

Formalises two elementary facts about predicting the root output of the host map
`F_H = hostMap W` (`HostMap.lean`) from the other outputs, and the promise version of membership
in `Im F_H` that they lead to, with its place below the image bridge of `ImageBridge.lean`.

Part 1 (any group, then `A₅`). The root constraint `j` has scope `(a, b, c)`, three distinct
variables, and in every other constraint `a` occurs only at position `0` and `b` only at
position `2`. The draw `z_q` puts `g q` at `a`, `q g⁻¹` at `b` and `q` at every other variable.
If `q³ = 1`, every output off the root is `1`, `g`, `g⁻¹` or `1`, according to which of `a`, `b`
the constraint contains, whatever `q` is; the root output is `g q q g⁻¹ q`. Over `A₅` the choices
`q = g` and `q = h` give the same visible tuple and the root outputs `1` and `s ≠ 1`: one visible
tuple has two honest completions. Hence every predictor of the root output from the visible
tuple, of any complexity, errs on one of the two draws, an event of probability at least
`1/|G|^n` under the uniform law on `G^n`.

Part 2. For a root `j` and two values `e₀ ≠ s₀`, the two-value problem asks, on a visible tuple
`u` such that exactly one of the completions `(u, e₀)`, `(u, s₀)` lies in `Im F_H`, whether it is
`(u, e₀)`. A circuit that decides membership in `Im F_H` on one-hot inputs, with the one-hot bits
of the root fixed to the encoding of `e₀`, solves it at the same size. So a two-value lower bound
for a family of hosts implies the image lower bound `ImageLowerBoundHost`, and over `A₅` it
refutes `NativeInPpoly` through `spine_image_a5`.

Setting. `G` is a group; the host has `m` constraints over `n` variables with scopes
`W : Fin m → Fin 3 → Fin n`, and `j : Fin m` is the root. The visible tuple of `z : Fin n → G` is
`visible W j z : {i // i ≠ j} → G`, the outputs `F_H(z)_i` for `i ≠ j`; for
`u : {i // i ≠ j} → G` and `x : G`, `extRoot j u x : Fin m → G` is the completion of `u` by `x`
at the root, and `x` is an honest completion of `u` if `extRoot j u x ∈ Im F_H`.
`Frame W j a b c` collects the hypotheses of Part 1 and `draw a b g q` is the draw `z_q`. On `A₅`
(`alternatingGroup (Fin 5)`, points `0, …, 4`), `gA = (0 1 2)`, `hA = (0 3 1)` and
`sA = (0 1)(2 3)`, that is `(1 2 3)`, `(1 4 2)` and `(1 2)(3 4)` on the points `1, …, 5`; the
product is that of `Equiv.Perm`, `(σ τ)(i) = σ(τ(i))`. In Part 2, `promiseSet W j e₀ s₀` is the
promise set `PES` of the visible tuples `u` with exactly one of `extRoot j u e₀`,
`extRoot j u s₀` in `Im F_H` (`Xor`); `visHot u : {i // i ≠ j} × G → Bool` is the one-hot
encoding `X_{i,h} = [u_i = h]` of the visible coordinates; `SolvesTwoValue W j e₀ s₀ F` says that
`F (visHot u) = [extRoot j u e₀ ∈ Im F_H]` for every `u ∈ PES`; `pinSubst j e₀` keeps the visible
bits and fixes the bit `(j, h)` to the constant `[e₀ = h]`. The circuit model is that of
`ImageBridge.lean`: `CircuitSizeLE` (straight-line programs over AND, OR, NOT, `SpineProof.lean`).

Main results
1. Visible tuples. `extRoot_visible` : every output tuple is the completion of its visible tuple
   by its root output; `extRoot_mem_range` : that completion is honest. `Frame.onlyFirst` : under
   the frame, `a ∈ P1`.
2. The visible outputs (Part 1, any group). `hostMap_draw_of_ne` : for `q³ = 1` and `i ≠ j`,
   `F_H(z_q)_i = [W i 0 = a] g · [W i 2 = b] g⁻¹`; **`hostMap_draw_off`** : the four cases, `1`,
   `g`, `g⁻¹`, `1` (neither, only `a`, only `b`, both); **`visible_draw_eq`** : for
   `q³ = q'³ = 1`, the draws `z_q` and `z_{q'}` have the same visible tuple.
3. The root output. **`hostMap_draw_root`** : `F_H(z_q)_j = g q q g⁻¹ q` (no outer conjugation);
   `Frame.hostMap_draw_root`.
4. The floor, any group. **`predictor_floor`** : if moreover the two root outputs differ, every
   `P : ({i // i ≠ j} → G) → G` misses the root output on `z_q` or on `z_{q'}`;
   `one_le_card_err` : the set of draws on which `P` errs has at least one element;
   `err_prob_ge` : its probability under the uniform law is at least `1/|G|^n`.
5. `A₅`. `oneLine_gA`, `oneLine_hA`, `oneLine_sA` (the permutations, in one-line notation);
   `gA_pow_three`, `hA_pow_three`, `sA_ne_one`; `root_word_gA` : `g g g g⁻¹ g = 1`;
   `root_word_hA` : `g h h g⁻¹ h = s`, and `root_word_hA_rev` : `h g⁻¹ h h g = s` (the word read
   in the opposite order, i.e. the other product convention); `visible_gA_hA`,
   `hostMap_draw_gA`, `hostMap_draw_hA`; **`two_completions`** : the visible tuple of `z_g` is
   completed honestly both by `1` and by `s`; **`predictor_floor_a5`**, `one_le_card_err_a5`,
   `card_A₅`, `err_prob_ge_a5` (at least `1/60^n`).
6. The two-value problem (Part 2). `promiseSet_self` : for `e₀ = s₀` the promise set is empty;
   `pinSubst_apply` : on the one-hot encoding of `u`, the pinned input is the one-hot encoding of
   `extRoot j u e₀`, so `f ∘ (pinSubst j e₀).apply` is literally `f` on the inputs with value `e₀`
   at the root (`comp_pinSubst_visHot`); **`twoValue_of_membership`** : a circuit of size `s`
   correct for membership on all one-hot inputs gives a circuit of size `s` on the visible
   coordinates that solves the two-value problem; `exists_twoValue_circuit` (non-vacuity);
   `visible_not_mem_promiseSet` : over `A₅` the two-world tuple of Part 1 lies outside the promise
   set for `(e₀, s₀) = (1, s)`.
7. Families. `TwoValueLowerBoundHost G n m W j e₀ s₀` : for every degree `e`, some member has no
   circuit of size `(n i + m i + 2)^e` on its visible coordinates that solves its two-value
   problem; **`TwoValueLowerBoundHost.toImageLowerBoundHost`**, `spine_twoValue_host`.
   `TwoValueMissingLowerBound` : some family of `A₅` hosts, with `e₀ i ≠ s₀ i`, satisfies
   `TwoValueLowerBoundHost`; `TwoValueMissingLowerBound.toImageMissingLowerBound`,
   **`spine_twoValue_a5`** : it refutes `NativeInPpoly`.

Remarks
- The hypothesis on `a` says that `a` lies in `P1` (`HostMap.OnlyFirst W a`, `Frame.onlyFirst`),
  since `a` also sits at position `0` of the root; `b` sits at position `1` of the root, so the
  hypothesis on `b` is stated for `i ≠ j` only. The variable `c` enters only through
  distinctness.
- The visible outputs depend on `g` and on the positions of `a`, `b`, never on `q`: the factor
  `q q q = 1` is absorbed in every constraint off the root, while at the root the order
  `a, b, c` leaves the word `g q q g⁻¹ q`, which does depend on `q`.
- The `A₅` facts do not depend on the product convention for permutations: `g³ = 1` and
  `h³ = 1` hold in both, and the root word for `q = h` gives `s` in both (`root_word_hA`,
  `root_word_hA_rev`). With `q = g` the root word is `g³ = 1`.
- The floor is information-theoretic: `P` is an arbitrary function, and the bound `1/|G|^n` is
  the mass of one point of `G^n`, so it is a statement of non-zero error, not of large error.
- **Sufficient, not equivalent.** A two-value lower bound is sufficient for the membership lower
  bound `ImageLowerBoundHost` (a membership circuit, pinned at the root, solves the two-value
  problem at the same size). It is not equivalent to it: the converse is neither proved nor
  claimed, since a two-value circuit is constrained only on the promise set and no reduction from
  membership to the two-value problem is known. The two-value lower bound remains open.
- The promise excludes the two-world tuples: a visible tuple with both `e₀` and `s₀` as honest
  completions is not in `PES` (nor is one with neither), and on such a tuple no predictor is right
  in both worlds (`predictor_floor`). `visible_not_mem_promiseSet` is the instance of Part 1, for
  `(e₀, s₀) = (1, s)`.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only; the
finite checks on `A₅` are kernel reductions (`decide`). The lower bounds
`TwoValueLowerBoundHost` and `TwoValueMissingLowerBound` are hypotheses (definitions of
propositions, never postulated) and are open; `TwoValueMissingLowerBound` implies
`ImageMissingLowerBound`, hence `¬ NativeInPpoly`, so it faces the known barriers.
-/

namespace TwoWorlds

open Finset Equiv HostMap ImageBridge SpineProof

/-! ## Visible tuples and their completions -/

section Visible

variable {G : Type*} {n m : ℕ}

/-- The visible tuple of `z`: the outputs `F_H(z)_i` off the root, `i ≠ j`. -/
def visible [Group G] (W : Fin m → Fin 3 → Fin n) (j : Fin m) (z : Fin n → G) : {i // i ≠ j} → G :=
  fun i => hostMap W z i

/-- The completion of a visible tuple `u` by the value `x` at the root `j`. -/
def extRoot (j : Fin m) (u : {i // i ≠ j} → G) (x : G) : Fin m → G :=
  fun i => if h : i = j then x else u ⟨i, h⟩

@[simp] theorem extRoot_root (j : Fin m) (u : {i // i ≠ j} → G) (x : G) :
    extRoot j u x j = x := by
  simp [extRoot]

theorem extRoot_of_ne {j i : Fin m} (u : {i // i ≠ j} → G) (x : G) (h : i ≠ j) :
    extRoot j u x i = u ⟨i, h⟩ := by
  simp [extRoot, h]

/-- Every output tuple is the completion of its visible tuple by its root output. -/
theorem extRoot_visible [Group G] (W : Fin m → Fin 3 → Fin n) (j : Fin m) (z : Fin n → G) :
    extRoot j (visible W j z) (hostMap W z j) = hostMap W z := by
  funext i
  by_cases h : i = j
  · subst h
    exact extRoot_root _ _ _
  · rw [extRoot_of_ne _ _ h]
    rfl

/-- The root output of `z` is an honest completion of the visible tuple of `z`. -/
theorem extRoot_mem_range [Group G] (W : Fin m → Fin 3 → Fin n) (j : Fin m) (z : Fin n → G) :
    extRoot j (visible W j z) (hostMap W z j) ∈ Set.range (hostMap W) :=
  ⟨z, (extRoot_visible W j z).symm⟩

end Visible

/-! ## Part 1. Two honest completions of one visible tuple -/

section Draw

variable {G : Type*} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m}
  {a b c : Fin n}

/-- **The frame of Part 1.** The root `j` has scope `(a, b, c)`, three distinct variables, and in
every other constraint `a` occurs only at position `0` and `b` only at position `2`. -/
structure Frame (W : Fin m → Fin 3 → Fin n) (j : Fin m) (a b c : Fin n) : Prop where
  /-- The scope of the root. -/
  root : W j = ![a, b, c]
  ne_ab : a ≠ b
  ne_ac : a ≠ c
  ne_bc : b ≠ c
  /-- Off the root, `a` occurs only at position `0`. -/
  only_a : ∀ i, i ≠ j → ∀ k, W i k = a → k = 0
  /-- Off the root, `b` occurs only at position `2`. -/
  only_b : ∀ i, i ≠ j → ∀ k, W i k = b → k = 2

/-- Under the frame, `a` lies in `P1`: it occurs only at position `0`, the root included. -/
theorem Frame.onlyFirst (hF : Frame W j a b c) : OnlyFirst W a := by
  intro i k hk
  by_cases hi : i = j
  · subst hi
    rw [hF.root] at hk
    fin_cases k
    · rfl
    · exact (hF.ne_ab.symm (by simpa using hk)).elim
    · exact (hF.ne_ac.symm (by simpa using hk)).elim
  · exact hF.only_a i hi k hk

/-- **The draw** `z_q`: `g q` at `a`, `q g⁻¹` at `b` and `q` at every other variable. -/
def draw (a b : Fin n) (g q : G) : Fin n → G :=
  fun v => if v = a then g * q else if v = b then q * g⁻¹ else q

/-- Off the root, for `q³ = 1`: `F_H(z_q)_i = [W i 0 = a] g · [W i 2 = b] g⁻¹`. -/
theorem hostMap_draw_of_ne (hF : Frame W j a b c) {g q : G} (hq : q ^ 3 = 1) {i : Fin m}
    (hi : i ≠ j) :
    hostMap W (draw a b g q) i =
      (if W i 0 = a then g else 1) * (if W i 2 = b then g⁻¹ else 1) := by
  have h1a : W i 1 ≠ a := fun h => absurd (hF.only_a i hi 1 h) (by decide)
  have h1b : W i 1 ≠ b := fun h => absurd (hF.only_b i hi 1 h) (by decide)
  have h0b : W i 0 ≠ b := fun h => absurd (hF.only_b i hi 0 h) (by decide)
  have h2a : W i 2 ≠ a := fun h => absurd (hF.only_a i hi 2 h) (by decide)
  have h3 : q * (q * q) = 1 := by rw [← pow_three, hq]
  have h3x : ∀ x : G, q * (q * (q * x)) = x := fun x => by
    calc q * (q * (q * x)) = q * (q * q) * x := by simp only [mul_assoc]
      _ = x := by rw [h3, one_mul]
  simp only [hostMap_apply, draw, h1a, h1b, h0b, h2a, ↓reduceIte]
  split_ifs <;> simp only [mul_assoc, h3, h3x, mul_one, one_mul, mul_inv_cancel]

/-- **The visible outputs of `z_q`** (`q³ = 1`, `i ≠ j`): `1` if constraint `i` contains neither
`a` nor `b`, `g` if it contains `a` only, `g⁻¹` if it contains `b` only, and `1` if it contains
both. They do not depend on `q`. -/
theorem hostMap_draw_off (hF : Frame W j a b c) {g q : G} (hq : q ^ 3 = 1) {i : Fin m}
    (hi : i ≠ j) :
    hostMap W (draw a b g q) i =
      if ∃ k, W i k = a then (if ∃ k, W i k = b then 1 else g)
      else if ∃ k, W i k = b then g⁻¹ else 1 := by
  have hA : (∃ k, W i k = a) ↔ W i 0 = a := by
    refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨0, h⟩⟩
    obtain rfl := hF.only_a i hi k hk
    exact hk
  have hB : (∃ k, W i k = b) ↔ W i 2 = b := by
    refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨2, h⟩⟩
    obtain rfl := hF.only_b i hi k hk
    exact hk
  rw [hostMap_draw_of_ne hF hq hi]
  simp only [hA, hB]
  split_ifs <;> simp

/-- **Same visible tuple.** For `q³ = q'³ = 1`, the draws `z_q` and `z_{q'}` have the same
outputs at every `i ≠ j`. -/
theorem visible_draw_eq (hF : Frame W j a b c) {g q q' : G} (hq : q ^ 3 = 1)
    (hq' : q' ^ 3 = 1) :
    visible W j (draw a b g q) = visible W j (draw a b g q') :=
  funext fun i => by
    simp only [visible, hostMap_draw_of_ne hF hq i.2, hostMap_draw_of_ne hF hq' i.2]

/-- **The root output** of `z_q`: `F_H(z_q)_j = (g q)(q g⁻¹) q = g q q g⁻¹ q`. The draw has no
outer conjugation. -/
theorem hostMap_draw_root (hW : W j = ![a, b, c]) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g q : G) :
    hostMap W (draw a b g q) j = g * q * q * g⁻¹ * q := by
  rw [hostMap_apply, hW]
  simp [draw, hab.symm, hac.symm, hbc.symm, mul_assoc]

/-- The root output under the frame of Part 1. -/
theorem Frame.hostMap_draw_root (hF : Frame W j a b c) (g q : G) :
    hostMap W (draw a b g q) j = g * q * q * g⁻¹ * q :=
  TwoWorlds.hostMap_draw_root hF.root hF.ne_ab hF.ne_ac hF.ne_bc g q

/-- **Floor for every predictor**, any group. If `q³ = q'³ = 1` and the root outputs of `z_q` and
`z_{q'}` differ, then every function `P` of the visible tuple, of any complexity, misses the root
output on one of the two draws. -/
theorem predictor_floor (hF : Frame W j a b c) {g q q' : G} (hq : q ^ 3 = 1) (hq' : q' ^ 3 = 1)
    (hne : hostMap W (draw a b g q) j ≠ hostMap W (draw a b g q') j)
    (P : ({i // i ≠ j} → G) → G) :
    P (visible W j (draw a b g q)) ≠ hostMap W (draw a b g q) j ∨
      P (visible W j (draw a b g q')) ≠ hostMap W (draw a b g q') j := by
  by_contra h
  rw [not_or, not_not, not_not, visible_draw_eq hF hq hq'] at h
  exact hne (h.1.symm.trans h.2)

/-- The set of draws on which a predictor `P` errs has at least one element. -/
theorem one_le_card_err [Fintype G] [DecidableEq G] (hF : Frame W j a b c) {g q q' : G}
    (hq : q ^ 3 = 1) (hq' : q' ^ 3 = 1)
    (hne : hostMap W (draw a b g q) j ≠ hostMap W (draw a b g q') j)
    (P : ({i // i ≠ j} → G) → G) :
    1 ≤ (univ.filter fun z : Fin n → G => P (visible W j z) ≠ hostMap W z j).card := by
  refine card_pos.mpr ?_
  rcases predictor_floor hF hq hq' hne P with h | h
  · exact ⟨_, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  · exact ⟨_, mem_filter.mpr ⟨mem_univ _, h⟩⟩

/-- **The error probability** of every predictor, under the uniform law on `G^n`, is at least
`1/|G|^n`. -/
theorem err_prob_ge [Fintype G] [DecidableEq G] (hF : Frame W j a b c) {g q q' : G}
    (hq : q ^ 3 = 1) (hq' : q' ^ 3 = 1)
    (hne : hostMap W (draw a b g q) j ≠ hostMap W (draw a b g q') j)
    (P : ({i // i ≠ j} → G) → G) :
    (1 : ℚ) / (Fintype.card G : ℚ) ^ n ≤
      ((univ.filter fun z : Fin n → G => P (visible W j z) ≠ hostMap W z j).card : ℚ) /
        (Fintype.card (Fin n → G) : ℚ) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast one_le_card_err hF hq hq' hne P)
    (by positivity)

end Draw

/-! ## Part 1 over `A₅` -/

section A5

/-- The alternating group `A₅`. -/
abbrev A₅ := alternatingGroup (Fin 5)

/-- `g = (0 1 2)`, the cycle `(1 2 3)` on the points `1, …, 5`. -/
def gA : A₅ := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- `h = (0 3 1)`, the cycle `(1 4 2)` on the points `1, …, 5`. -/
def hA : A₅ := ⟨swap 0 3 * swap 3 1, Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- `s = (0 1)(2 3)`, the involution `(1 2)(3 4)` on the points `1, …, 5`. -/
def sA : A₅ := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- `g = (0 1 2)` in one-line notation. -/
theorem oneLine_gA : List.ofFn (fun i => (gA : Perm (Fin 5)) i) = [1, 2, 0, 3, 4] := by decide

/-- `h = (0 3 1)` in one-line notation. -/
theorem oneLine_hA : List.ofFn (fun i => (hA : Perm (Fin 5)) i) = [3, 0, 2, 1, 4] := by decide

/-- `s = (0 1)(2 3)` in one-line notation. -/
theorem oneLine_sA : List.ofFn (fun i => (sA : Perm (Fin 5)) i) = [1, 0, 3, 2, 4] := by decide

/-- `g³ = 1`. -/
theorem gA_pow_three : gA ^ 3 = 1 := by decide

/-- `h³ = 1`. -/
theorem hA_pow_three : hA ^ 3 = 1 := by decide

/-- `s ≠ 1`. -/
theorem sA_ne_one : sA ≠ 1 := by decide

/-- The root word at `q = g`: `g g g g⁻¹ g = g³ = 1`. -/
theorem root_word_gA : gA * gA * gA * gA⁻¹ * gA = 1 := by decide

/-- The root word at `q = h`: `g h h g⁻¹ h = s`. -/
theorem root_word_hA : gA * hA * hA * gA⁻¹ * hA = sA := by decide

/-- The root word at `q = h` read in the opposite order, `h g⁻¹ h h g = s`: with the other
product convention for permutations the root output is again `s`. -/
theorem root_word_hA_rev : hA * gA⁻¹ * hA * hA * gA = sA := by decide

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {a b c : Fin n}

/-- The draws `z_g` and `z_h` have the same visible tuple. -/
theorem visible_gA_hA (hF : Frame W j a b c) :
    visible W j (draw a b gA gA) = visible W j (draw a b gA hA) :=
  visible_draw_eq hF gA_pow_three hA_pow_three

/-- The root output of `z_g` is `1`. -/
theorem hostMap_draw_gA (hF : Frame W j a b c) : hostMap W (draw a b gA gA) j = 1 := by
  rw [hF.hostMap_draw_root]
  exact root_word_gA

/-- The root output of `z_h` is `s`. -/
theorem hostMap_draw_hA (hF : Frame W j a b c) : hostMap W (draw a b gA hA) j = sA := by
  rw [hF.hostMap_draw_root]
  exact root_word_hA

/-- **Two honest completions of one visible tuple** (`A₅`). The visible tuple of `z_g` (equal to
that of `z_h`) is completed honestly both by `1` (the root output of `z_g`) and by `s ≠ 1` (the
root output of `z_h`). -/
theorem two_completions (hF : Frame W j a b c) :
    extRoot j (visible W j (draw a b gA gA)) 1 ∈ Set.range (hostMap W) ∧
      extRoot j (visible W j (draw a b gA gA)) sA ∈ Set.range (hostMap W) := by
  refine ⟨?_, ?_⟩
  · rw [← hostMap_draw_gA hF]
    exact extRoot_mem_range W j _
  · rw [visible_gA_hA hF, ← hostMap_draw_hA hF]
    exact extRoot_mem_range W j _

/-- **Floor for every predictor** (`A₅`). Every function `P` of the visible tuple, even an
unbounded one, misses the root output on `z_g` or on `z_h`. -/
theorem predictor_floor_a5 (hF : Frame W j a b c) (P : ({i // i ≠ j} → A₅) → A₅) :
    P (visible W j (draw a b gA gA)) ≠ hostMap W (draw a b gA gA) j ∨
      P (visible W j (draw a b gA hA)) ≠ hostMap W (draw a b gA hA) j :=
  predictor_floor hF gA_pow_three hA_pow_three
    (by rw [hostMap_draw_gA hF, hostMap_draw_hA hF]; exact sA_ne_one.symm) P

/-- The set of draws on which `P` errs has at least one element (`A₅`). -/
theorem one_le_card_err_a5 (hF : Frame W j a b c) (P : ({i // i ≠ j} → A₅) → A₅) :
    1 ≤ (univ.filter fun z : Fin n → A₅ => P (visible W j z) ≠ hostMap W z j).card :=
  one_le_card_err hF gA_pow_three hA_pow_three
    (by rw [hostMap_draw_gA hF, hostMap_draw_hA hF]; exact sA_ne_one.symm) P

/-- `|A₅| = 60`. -/
theorem card_A₅ : Fintype.card A₅ = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  rfl

/-- **The error probability** of every predictor, under the uniform law on `A₅^n`, is at least
`1/60^n`. -/
theorem err_prob_ge_a5 (hF : Frame W j a b c) (P : ({i // i ≠ j} → A₅) → A₅) :
    (1 : ℚ) / 60 ^ n ≤
      ((univ.filter fun z : Fin n → A₅ => P (visible W j z) ≠ hostMap W z j).card : ℚ) /
        (Fintype.card (Fin n → A₅) : ℚ) := by
  have h := err_prob_ge hF gA_pow_three hA_pow_three
    (by rw [hostMap_draw_gA hF, hostMap_draw_hA hF]; exact sA_ne_one.symm) P
  rwa [card_A₅, Nat.cast_ofNat] at h

end A5

/-! ## Part 2. The two-value promise rung -/

section Promise

variable {G : Type} [Group G] [DecidableEq G] {n m : ℕ}

/-- **The promise set** `PES`: the visible tuples `u` such that exactly one of the completions
`(u, e₀)`, `(u, s₀)` lies in `Im F_H`. -/
def promiseSet (W : Fin m → Fin 3 → Fin n) (j : Fin m) (e₀ s₀ : G) : Set ({i // i ≠ j} → G) :=
  {u | Xor (extRoot j u e₀ ∈ Set.range (hostMap W)) (extRoot j u s₀ ∈ Set.range (hostMap W))}

omit [DecidableEq G] in
/-- For `e₀ = s₀` the promise set is empty (so the two values are taken distinct). -/
theorem promiseSet_self (W : Fin m → Fin 3 → Fin n) (j : Fin m) (e : G) :
    promiseSet W j e e = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hu => by rcases hu with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact h' h

/-- The one-hot encoding of a visible tuple: `X_{i,h} = [u_i = h]` for `i ≠ j`. -/
def visHot {j : Fin m} (u : {i // i ≠ j} → G) : {i // i ≠ j} × G → Bool :=
  fun p => decide (u p.1 = p.2)

/-- **The two-value problem.** `F`, a function of the one-hot encoding of the visible
coordinates, solves it if on every `u ∈ PES` it says whether `(u, e₀)` is the honest completion.
Deciding membership in `Im F_H` implies solving it at the same size (`twoValue_of_membership`);
the converse is not claimed. -/
def SolvesTwoValue (W : Fin m → Fin 3 → Fin n) (j : Fin m) (e₀ s₀ : G)
    (F : ({i // i ≠ j} × G → Bool) → Bool) : Prop :=
  ∀ u ∈ promiseSet W j e₀ s₀,
    F (visHot u) = @decide (extRoot j u e₀ ∈ Set.range (hostMap W)) (Classical.propDecidable _)

/-- **The pinning substitution.** The bit `(i, h)` of a visible coordinate `i ≠ j` stays a
variable; the bit `(j, h)` of the root becomes the constant `[e₀ = h]`. -/
def pinSubst (j : Fin m) (e₀ : G) : MonoCircuit.Subst (Fin m × G) ({i // i ≠ j} × G) :=
  fun p => if h : p.1 = j then .inr (decide (e₀ = p.2)) else .inl (⟨p.1, h⟩, p.2)

omit [Group G] in
/-- On the one-hot encoding of `u`, the pinned input is the one-hot encoding of the completion
`(u, e₀)`. -/
theorem pinSubst_apply (j : Fin m) (e₀ : G) (u : {i // i ≠ j} → G) :
    (pinSubst j e₀).apply (visHot u) = oneHot (extRoot j u e₀) := by
  funext ⟨i, h⟩
  rw [apply_eq_elim]
  by_cases hi : i = j
  · subst hi
    simp [pinSubst, oneHot, extRoot]
  · simp [pinSubst, oneHot, extRoot, visHot, hi]

omit [Group G] in
/-- The pinned function is literally `f` on the inputs with value `e₀` at the root. -/
theorem comp_pinSubst_visHot (f : (Fin m × G → Bool) → Bool) (j : Fin m) (e₀ : G)
    (u : {i // i ≠ j} → G) :
    (f ∘ (pinSubst j e₀).apply) (visHot u) = f (oneHot (extRoot j u e₀)) := by
  rw [Function.comp_apply, pinSubst_apply]

/-- **A membership circuit is a two-value circuit of the same size.** If `f` has a circuit of
size `s` and decides membership in `Im F_H` on every one-hot input (as in
`ImageLowerBoundHost`), then `f` with the root bits fixed to the encoding of `e₀` has a circuit
of size `s` whose inputs are the visible coordinates only, and it solves the two-value problem
(on every visible tuple, not only on `PES`). -/
theorem twoValue_of_membership {W : Fin m → Fin 3 → Fin n} {j : Fin m} {e₀ s₀ : G}
    {f : (Fin m × G → Bool) → Bool} {s : ℕ} (hf : CircuitSizeLE f s)
    (hcor : ∀ b, f (oneHot b) =
      @decide (b ∈ Set.range (hostMap W)) (Classical.propDecidable _)) :
    CircuitSizeLE (f ∘ (pinSubst j e₀).apply) s ∧
      SolvesTwoValue W j e₀ s₀ (f ∘ (pinSubst j e₀).apply) :=
  ⟨hf.subst _, fun u _ => by rw [comp_pinSubst_visHot, hcor]⟩

/-- **Non-vacuity.** Every host has a solver of its two-value problem with a circuit of some
finite size, so a bound "no solver of size `s`" restricts size only. -/
theorem exists_twoValue_circuit [Fintype G] (W : Fin m → Fin 3 → Fin n) (j : Fin m)
    (e₀ s₀ : G) :
    ∃ (F : ({i // i ≠ j} × G → Bool) → Bool) (s : ℕ),
      CircuitSizeLE F s ∧ SolvesTwoValue W j e₀ s₀ F := by
  obtain ⟨f, s, hf, hfb⟩ := exists_image_circuit (G := G) W
  exact ⟨_, s, twoValue_of_membership hf hfb⟩

end Promise

/-- **The two-world tuple is outside the promise.** Over `A₅`, the visible tuple of `z_g` has the
two honest completions `1` and `s` (`two_completions`), so it is not in the promise set for
`(e₀, s₀) = (1, s)`. -/
theorem visible_not_mem_promiseSet {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m}
    {a b c : Fin n} (hF : Frame W j a b c) :
    visible W j (draw a b gA gA) ∉ promiseSet W j 1 sA := by
  obtain ⟨h1, hs⟩ := two_completions hF
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact h hs
  · exact h h1

/-! ## Families of hosts -/

/-- **Two-value lower bound, host measure.** For every degree `e`, some host `W i` of the family
has no circuit of size `(n i + m i + 2)^e`, on the one-hot encoding of its visible coordinates,
that solves its two-value problem at the root `j i` with the values `e₀ i`, `s₀ i` (for
`e₀ i = s₀ i` the promise set is empty, `promiseSet_self`, and every function solves it). It
implies `ImageLowerBoundHost` (`toImageLowerBoundHost`): it is sufficient for, not equivalent
to, the membership lower bound (the converse is not claimed), and it remains open. -/
def TwoValueLowerBoundHost (G : Type) [Group G] [DecidableEq G] (n m : ℕ → ℕ)
    (W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)) (j : (i : ℕ) → Fin (m i))
    (e₀ s₀ : ℕ → G) : Prop :=
  ∀ e : ℕ, ∃ i, ∀ F : ({k // k ≠ j i} × G → Bool) → Bool,
    SolvesTwoValue (W i) (j i) (e₀ i) (s₀ i) F → ¬ CircuitSizeLE F ((n i + m i + 2) ^ e)

section Families

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- **A two-value lower bound implies the image lower bound.** A member with a membership
circuit of size `(n i + m i + 2)^e` would have, pinned at the root, a two-value solver of the same
size (`twoValue_of_membership`). The converse is not claimed. -/
theorem TwoValueLowerBoundHost.toImageLowerBoundHost {n m : ℕ → ℕ}
    {W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)} {j : (i : ℕ) → Fin (m i)} {e₀ s₀ : ℕ → G}
    (h : TwoValueLowerBoundHost G n m W j e₀ s₀) : ImageLowerBoundHost G n m W := by
  intro e
  obtain ⟨i, hi⟩ := h e
  refine ⟨i, fun f hf hc => ?_⟩
  obtain ⟨hc', hs⟩ := twoValue_of_membership (j := j i) (e₀ := e₀ i) (s₀ := s₀ i) hc hf
  exact hi _ hs hc'

/-- **Spine, two-value form, host measure.** -/
theorem spine_twoValue_host {n m : ℕ → ℕ} {W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)}
    {j : (i : ℕ) → Fin (m i)} {e₀ s₀ : ℕ → G} (h : TwoValueLowerBoundHost G n m W j e₀ s₀) :
    ¬ NativeInPpoly :=
  spine_image_host h.toImageLowerBoundHost

end Families

/-- **The two-value lower bound over `A₅`** [open]: some family of hosts over `A₅`, with roots
`j i` and values `e₀ i ≠ s₀ i`, has two-value problems with no solver of size polynomial in the
host size. It implies `ImageMissingLowerBound`: it is sufficient for, not equivalent to, that
membership lower bound, and it remains open. -/
def TwoValueMissingLowerBound : Prop :=
  ∃ (n m : ℕ → ℕ) (W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)) (j : (i : ℕ) → Fin (m i))
    (e₀ s₀ : ℕ → A₅), (∀ i, e₀ i ≠ s₀ i) ∧ TwoValueLowerBoundHost A₅ n m W j e₀ s₀

/-- The two-value lower bound over `A₅` gives the image lower bound over `A₅`. -/
theorem TwoValueMissingLowerBound.toImageMissingLowerBound (h : TwoValueMissingLowerBound) :
    ImageMissingLowerBound := by
  obtain ⟨n, m, W, j, e₀, s₀, -, hW⟩ := h
  exact ⟨n, m, W, hW.toImageLowerBoundHost⟩

/-- **Spine, two-value form over `A₅`** (through `spine_image_a5`). -/
theorem spine_twoValue_a5 (h : TwoValueMissingLowerBound) : ¬ NativeInPpoly :=
  spine_image_a5 h.toImageMissingLowerBound

end TwoWorlds

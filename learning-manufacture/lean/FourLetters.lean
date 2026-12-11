import HostMap
import ClauseGadget
import AndFourier
import Mathlib.Analysis.Fourier.ZMod

/-! # One bit on four letters, and the cost of a vote of modular tests

Formalises the finite and deterministic parts of the note "Un bit sur quatre lettres et le coût
d'un vote de tests modulaires". §1 is an explicit test chosen before any host: at the erased port
the completion is promised to lie in `X ∪ Y`, `X = {a}`, `Y = {a⁻¹, b, b⁻¹}`, `a = (2 3 4)`,
`b = (1 2 3)`, and the answer is `1` on `X`, `0` on `Y`; a circuit for this bit, queried on the
conjugated visible outputs, reads the hidden value at the terminal node of the reconstruction.
Here: the finite check that makes every wrong candidate meet an opposite query (the note's
script), the algebra of the candidate letters, and the abstract hypothesis test. §2 bounds a
threshold of modular tests; here: the conversion lemma from small bias to size, the count of
`N q + 1` characters for a vote of `q` tests, and the local step modulo `60`. §3: the
inner-product example.

Setting. `A5 = alternatingGroup (Fin 5)` (`WordGauge.A5`) with the product of `Equiv.Perm`,
`(σ τ)(i) = σ(τ(i))`, so that permutations compose from right to left as in the note; cycles are
written on `0, …, 4` as in the note (`c[2, 3, 4]` is `(234)`), and `mk5` is that of
`ClauseGadget.lean`. `letA = (2 3 4)` (`letA_eq_zRead`), `letB = (1 2 3)`,
`setX = {a}`, `setY = {a⁻¹, b, b⁻¹}`, `setT = {b, a, a⁻¹}`. `conjA π : MulAut A5` is conjugation
by `π ∈ S₅ = Perm (Fin 5)` (`MulAut.conjNormal`). `Edge u v` says `(u, v) ∈ E`, the set of the
pairs `(π x π⁻¹, π y π⁻¹)` with `π ∈ S₅`, `x ∈ X`, `y ∈ Y`, and of their reverses; `EdgeT u v`
says `(u, v) ∈ E′`, the conjugates of the pairs of distinct elements of `T`; `Near u v` says that
`u ≠ v` both have order `3` and `(u v)⁶ = 1`. `LeftOK t`: for every `d` some `k` has
`Near k (d t⁻¹ d⁻¹ k t)`; `RightOK t`: the same with `t k d⁻¹ t⁻¹ d`. The letter at probe `h`
for the hidden value `x` is `leftLetter d x h = d x⁻¹ h x` or `rightLetter d x h = x h x⁻¹ d`,
`d` public; the letter of a candidate `s` is the same with `s` for `x`. The test: a reading
`L : A5 → A5 → A5` (value, probe ↦ letter), an oracle `O : A5 → Perm (Fin 5) → Bool` that
answers the query `(h, π)`; `promise = X ∪ Y`, `colour u = decide (u ∈ X)`. `Correct L x O`:
`O h π` is the colour of `π L(x, h) π⁻¹` whenever that letter lies in the promise;
`Accepts L O s`: the same for the letters of the candidate `s`; `Opposite L s x`: some query
puts both conjugated letters, of `s` and of `x`, in the promise with opposite colours.
§2. `Ω` is finite with weights `μ ≥ 0` of total mass `1`, `ex μ f = ∑ ω, μ ω f ω`,
`B : Ω → {±1}`, characters `χ i` (`i ∈ S`, `s = |S|`) of modulus `1`, `P = ∑ c i χ i` real,
`L = ∑ |c i|`, and `err μ B P` is the weight of `{B P ≤ 0}` (`P = 0` counts as an error).
`charZ α x = e(α ⬝ x)` is the character of `α : V → ZMod N`, `e(j) = exp(2πij/N)`
(`ZMod.stdAddChar`), and `vote w₀ w F a b x = w₀ + ∑_k w_k F_k(a_k ⬝ x + b_k)` is a vote of `q`
tests, each an arbitrary real function of one affine form modulo `N`. §3. On `F₂^r × F₂^r` with
the uniform weights `unif r`, `ipSign (x, y) = (−1)^{x ⬝ y}` and
`walsh (α, β) (x, y) = (−1)^{α ⬝ x + β ⬝ y}` (`AndFourier.sgn`).

Main results
1. Conjugation. `conjA : Perm (Fin 5) →* MulAut A5`, `coe_conjA`, `conjA_mul_apply`;
   `hostMap_map`, **`hostMap_conjA`**: the host map commutes with conjugation by `S₅`;
   `hostMap_conjA_eq_iff` (fibres), `closure_conjA_eq_top` (generation).
2. The edge set. `near_map` (invariance under automorphisms), `Near.symm`, `near_letA`,
   `near_setT`, `exists_conjA_letA`, `exists_conjA_pair` (`decide`); **`edge_iff_near`**: `E` is
   the set of pairs of distinct elements of order `3` whose product has order dividing `6`;
   **`edgeT_iff_edge`**: `E′ = E`; `card_near_letA` (`13` partners), `card_order_three` (`20`),
   `card_near`; **`card_edge`**, `card_edgeT`: `|E| = |E′| = 260`.
3. The finite check. `LeftOK.map`, `leftOK_of_pow`; `check_yRead_left`, `check_gPres_left`,
   `check_alpha5_left` (`decide +kernel`, at `t = (0 1 2)`, `(0 1)(2 3)`, `(0 1 2 3 4)`);
   `exists_rep`, `leftOK`; `Near.inv`, `rightOK_of_leftOK`, `rightOK`; **`left_check`**: for all
   `d` and `t ≠ 1` in `A₅` some `k` has `(k, d t⁻¹ d⁻¹ k t) ∈ E`; **`right_check`**: some `k` has
   `(k, t k d⁻¹ t⁻¹ d) ∈ E`; `left_check_T`, `right_check_T`: the same with `E′`.
4. Candidate letters. **`leftLetter_eq`**: with `t = s⁻¹ x`, `d x⁻¹ h x = d t⁻¹ d⁻¹ k t` for
   the candidate letter `k = d s⁻¹ h s`; **`rightLetter_eq`**: with `t = x s⁻¹`,
   `x h x⁻¹ d = t k d⁻¹ t⁻¹ d` for `k = s h s⁻¹ d`; `inv_mul_ne_one`, `mul_inv_ne_one`
   (`t ≠ 1` when `s ≠ x`); `leftLetter_bijective`, `rightLetter_bijective`: `h ↦ k` is a
   bijection of the group.
5. The test. `accepts_of_correct`: the true hypothesis is accepted; `not_accepts_of_opposite`: a
   hypothesis with a forced opposite query is rejected, whatever the other answers;
   `exists_conj_opposite`: an edge of `E` gives such a query; `opposite_left`, `opposite_right`;
   **`accepted_left`**, **`accepted_right`**: for every `d`, every hidden `x` and every oracle
   correct for `x` on the promise, the set of accepted candidates is `{x}`.
6. The conversion lemma. `abs_le_sum_norm` (`|P| ≤ L`); `expect_abs_le`:
   `E|P| ≤ (ε + 2δ) L` if `|E[B χ_i]| ≤ ε`; `norm_coeff_le`: `|c_i| ≤ E|P| + ε′ L` if
   `|E[χ_i conj χ_j]| ≤ ε′` for `i ≠ j`; **`sum_norm_le`**: `L ≤ s (ε + ε′ + 2δ) L`;
   `one_le_card_mul`, **`one_le_card_mul_two`**: `s (2ε + 2δ) ≥ 1` when `L > 0`.
7. Modular tests. `norm_charZ`, `charZ_zero`; `eq_sum_stdAddChar` (Fourier inversion on
   `ZMod N`, from `ZMod.dft`); **`test_repr`**: `F(a ⬝ x + b)` is a combination of the `N`
   characters `j • a`; `exists_repr_image` (merging equal characters); **`vote_repr`**: a vote
   of `q` tests and a constant is a combination of at most `N q + 1` characters;
   **`vote_bound`**, `vote_bound_sixty`: under the two `ε`-hypotheses on all characters,
   `(60 q + 1)(2ε + 2δ) ≥ 1`; `err_ge_sixty`: `δ ≥ 1 / (2 (60 q + 1)) − ε`.
8. The local step modulo `60`. `noHom_eq_zero` (any abelian target); **`const_of_alt`**: under
   `NoHom G K`, if the alternating difference of order three of `ψ(xyw)` vanishes, `ψ` is
   constant; `alt_eq_zero_of_split`, `const_of_split`: the case
   `ψ(xyw) = f(x, y) + g(y, w) + h(x, w)`; `noHom_a5_zmod60`, `hom_a5_zmod60_eq_zero`: every
   homomorphism `A₅ → ZMod 60` is zero; **`const_of_alt_a5`**, `const_of_split_a5`.
9. Inner product. `sum_ipSign_mul`, `sum_walsh_mul`; **`walsh_coeff_ip`**: the Walsh
   coefficient of `(−1)^{IP}` at `(α, β)` is `2^{−r} (−1)^{α ⬝ β}`; `norm_walsh_coeff_ip`
   (modulus `2^{−r}`), `walsh_orth`; **`two_pow_le_card`**: a real sum of `s` Walsh characters
   with the sign of `(−1)^{IP}` everywhere has `s ≥ 2^r`.

Comparison with the paper
- The finite check. The note's script runs over the `60 × 59` pairs `(d, t)` and the `60`
  letters `k`, for each orientation. Here it is reduced by symmetry: `E` is invariant under every
  automorphism of `A₅` (`edge_iff_near`, `near_map`), so `t` may be replaced by `(0 1 2)`,
  `(0 1)(2 3)` or `(0 1 2 3 4)` (`ClauseGadget.exists_conj_rep`, and the odd conjugator
  `(1 2 4 3)` for the class of `(0 2 4 1 3)`); the left condition depends on `d` only through
  `c = d t⁻¹ d⁻¹`, which has the order of `t`; and the right orientation at `t` is the left one
  at `t⁻¹` and `d⁻¹`, after inversion (`Near.inv`). Three `decide +kernel` checks over `c` and
  `k` remain.
- The description of `E` by `Near` is not in the note: `E` consists of the pairs of distinct
  `3`-cycles whose product has order `1`, `2` or `3` (on paper: whose supports share at least
  two points), the reverses add nothing, and `E′ = E`, so the triple variant follows from the
  bit.
- The note does not fix `t` in the second orientation. With the candidate letter
  `k = s h s⁻¹ d`, the identity `x h x⁻¹ d = t k d⁻¹ t⁻¹ d` holds with `t = x s⁻¹`, not `s⁻¹ x`;
  again `t ≠ 1` iff `s ≠ x`.
- The test. Queries are pairs `(h, π)` and the oracle is any function of them, so a circuit
  evaluated at the conjugated visible outputs is a special case; it is constrained only where
  the conjugated true letter lies in the promise. The reading `L` is abstract: only the form
  `d x⁻¹ h x` or `x h x⁻¹ d` of the letter is used, not the host, the visible words, the
  generation promise or the uniqueness of the completion, which the note takes from the
  reconstruction.
- The conversion lemma is stated with separate bounds `ε` (bias) and `ε′` (correlation) on any
  finite weighted space; with `ε′ = ε` it is the note's `s ≥ 1 / (2ε + 2δ)`. "Distinct
  characters" enters only through the correlation hypothesis, and `L > 0` is needed; for a vote
  the case `L = 0` is covered (then `δ = 1`). The vote is a function of the recoded outputs
  `V → ZMod N`, and `μ` is any law on them (the image of the promised law).
- The local step: `noHom_of_coprime` does not apply modulo `60`, and perfection is used
  directly, as in the note. `HostMap.alt8` and `HostMap.degOne_const` need a field; here the
  same argument runs in any abelian group, through `B(x, y) = ψ(xy) − ψ(x) − ψ(y) + ψ(1)`.
- §3: "the same sign as `f`" is taken strictly (`f P > 0` everywhere, so `δ = 0`), and `2^r`
  comes from the conversion lemma with `ε = 2^{−r}`, `ε′ = 0`, the route of the note.
  `AndFourier.lean` has the ℓ₁ bound and the AND-gate count, not this coefficient.

Not formalised
- Random hosts, `k_H`, Proposition P and the exponential lower bound itself, the extraction of
  distant lines, the small-bias bound `η` and its constant `ρ < 1`, the restriction to promised
  words (`μ_a`, the quasi-collision bound, non-generating words).
- The reconstruction around the test (good sites, branches, exceptional sites, final check of
  the seeds) and the circuit-size accounting of the Lemma, in both directions; the circuit model
  of §2 (recoding bijections, gates).
- The three-answer test for the triple (only its edge set and its finite check are stated), and
  the parity-bit version of §3 on the alphabet of size `60`.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only; the
finite checks on `A₅` are by `decide` and `decide +kernel`.
-/

namespace FourLetters

open Equiv Finset WordGauge ClauseGadget HostMap
open SelfReduction (yRead)

/-! ## Part 1. Conjugation by `S₅` -/

section Conj

/-- Conjugation by a permutation `π` of `Fin 5`, as an automorphism of `A₅` (`A₅` is normal in
`S₅`). -/
def conjA : Perm (Fin 5) →* MulAut A5 := MulAut.conjNormal

/-- `conjA π x = π x π⁻¹`. -/
@[simp] theorem coe_conjA (π : Perm (Fin 5)) (x : A5) :
    ((conjA π x : A5) : Perm (Fin 5)) = π * x * π⁻¹ := rfl

/-- `conjA π (conjA π⁻¹ v) = v`. -/
@[simp] theorem conjA_conjA_inv (π : Perm (Fin 5)) (v : A5) : conjA π (conjA π⁻¹ v) = v := by
  ext1; simp only [coe_conjA]; group

/-- `conjA π⁻¹ (conjA π v) = v`. -/
@[simp] theorem conjA_inv_conjA (π : Perm (Fin 5)) (v : A5) : conjA π⁻¹ (conjA π v) = v := by
  ext1; simp only [coe_conjA]; group

/-- `conjA (π σ) = conjA π ∘ conjA σ`. -/
theorem conjA_mul_apply (π σ : Perm (Fin 5)) (v : A5) :
    conjA (π * σ) v = conjA π (conjA σ v) := by
  rw [map_mul, MulAut.mul_apply]

variable {n m : ℕ}

/-- The host map commutes with every group homomorphism applied coordinatewise. -/
theorem hostMap_map {G H : Type*} [Group G] [Group H] (f : G →* H)
    (W : Fin m → Fin 3 → Fin n) (z : Fin n → G) :
    hostMap W (fun v => f (z v)) = fun j => f (hostMap W z j) := by
  funext j
  simp only [hostMap_apply, map_mul]

/-- **The host map commutes with conjugation by `S₅`.** -/
theorem hostMap_conjA (π : Perm (Fin 5)) (W : Fin m → Fin 3 → Fin n) (z : Fin n → A5) :
    hostMap W (fun v => conjA π (z v)) = fun j => conjA π (hostMap W z j) :=
  hostMap_map (conjA π : A5 ≃* A5).toMonoidHom W z

/-- Conjugation preserves the fibres of the host map. -/
theorem hostMap_conjA_eq_iff (π : Perm (Fin 5)) (W : Fin m → Fin 3 → Fin n) (z : Fin n → A5)
    (y : Fin m → A5) :
    hostMap W (fun v => conjA π (z v)) = (fun j => conjA π (y j)) ↔ hostMap W z = y := by
  rw [hostMap_conjA]
  constructor
  · intro h
    funext j
    exact (conjA π).injective (congrFun h j)
  · rintro rfl
    rfl

/-- Conjugation preserves generation: if `S` generates `A₅`, so does its conjugate. -/
theorem closure_conjA_eq_top (π : Perm (Fin 5)) {S : Set A5}
    (h : Subgroup.closure S = ⊤) : Subgroup.closure (conjA π '' S) = ⊤ := by
  have hs : Function.Surjective (conjA π : A5 ≃* A5).toMonoidHom := (conjA π).surjective
  have e := MonoidHom.map_closure (conjA π : A5 ≃* A5).toMonoidHom S
  rw [h, Subgroup.map_top_of_surjective _ hs] at e
  exact e.symm

end Conj

/-! ## Part 2. The four letters and the edge set -/

section Edges

/-- `a = (2 3 4)`. -/
def letA : A5 := mk5 c[2, 3, 4]

/-- `b = (1 2 3)`. -/
def letB : A5 := mk5 c[1, 2, 3]

/-- `a` is the letter `zRead` of `SelfReduction.lean`. -/
theorem letA_eq_zRead : letA = SelfReduction.zRead := rfl

/-- `X = {a}`, the letters of colour `1`. -/
def setX : Finset A5 := {letA}

/-- `Y = {a⁻¹, b, b⁻¹} = {(2 4 3), (1 2 3), (1 3 2)}`, the letters of colour `0`. -/
def setY : Finset A5 := {letA⁻¹, letB, letB⁻¹}

/-- The triple `T = {(1 2 3), (2 3 4), (2 4 3)}` of the three-answer variant. -/
def setT : Finset A5 := {letB, letA, letA⁻¹}

/-- The edge set `E`: the pairs `(π x π⁻¹, π y π⁻¹)`, `π ∈ S₅`, `x ∈ X`, `y ∈ Y`, and their
reverses. -/
def Edge (u v : A5) : Prop :=
  ∃ π : Perm (Fin 5), ∃ x ∈ setX, ∃ y ∈ setY,
    (conjA π x = u ∧ conjA π y = v) ∨ (conjA π x = v ∧ conjA π y = u)

/-- The edge set `E′` of the triple: the conjugates of the pairs of distinct elements of `T`. -/
def EdgeT (u v : A5) : Prop :=
  ∃ π : Perm (Fin 5), ∃ x ∈ setT, ∃ y ∈ setT, x ≠ y ∧ conjA π x = u ∧ conjA π y = v

/-- The intrinsic form of `E`: two distinct elements of order `3` whose product has order
dividing `6`. -/
def Near (u v : A5) : Prop :=
  u ^ 3 = 1 ∧ u ≠ 1 ∧ v ^ 3 = 1 ∧ v ≠ 1 ∧ u ≠ v ∧ (u * v) ^ 6 = 1

/-- `Near` is decidable. -/
instance (u v : A5) : Decidable (Near u v) := by unfold Near; infer_instance

/-- `Near` is invariant under every automorphism of `A₅`. -/
theorem near_map (f : A5 ≃* A5) {u v : A5} : Near (f u) (f v) ↔ Near u v := by
  simp only [Near, ← map_pow, ← map_mul, MulEquiv.map_eq_one_iff, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]

/-- `Near` is symmetric: `v u = u⁻¹ (u v) u`. -/
theorem Near.symm {u v : A5} (h : Near u v) : Near v u := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h3, h4, h1, h2, Ne.symm h5, ?_⟩
  have e : v * u = u⁻¹ * (u * v) * u⁻¹⁻¹ := by group
  rw [e, conj_pow, h6]
  group

/-- The base pairs: `a` is near each letter of `Y`. -/
theorem near_letA : ∀ y ∈ setY, Near letA y := by
  decide +kernel

/-- The base pairs of the triple. -/
theorem near_setT : ∀ x ∈ setT, ∀ y ∈ setT, x ≠ y → Near x y := by
  decide +kernel

/-- Every element of order `3` is conjugate to `a` in `S₅`. -/
theorem exists_conjA_letA : ∀ u : A5, u ^ 3 = 1 → u ≠ 1 → ∃ π : Perm (Fin 5), conjA π letA = u := by
  decide +kernel

/-- The thirteen partners of `a`: each is `σ y σ⁻¹` for some `y ∈ Y` and some `σ` that fixes `a`. -/
theorem exists_conjA_pair : ∀ v : A5, Near letA v → ∃ σ : Perm (Fin 5), conjA σ letA = letA ∧
    (conjA σ letA⁻¹ = v ∨ conjA σ letB = v ∨ conjA σ letB⁻¹ = v) := by
  decide +kernel

/-- `E ⊆ Near`. -/
theorem near_of_edge {u v : A5} (h : Edge u v) : Near u v := by
  obtain ⟨π, x, hx, y, hy, h⟩ := h
  rw [setX, mem_singleton] at hx
  subst hx
  have hn : Near (conjA π letA) (conjA π y) := (near_map (conjA π)).2 (near_letA y hy)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hn
  · exact hn.symm

/-- `Near ⊆ E`, with the first entry the conjugate of `a`. -/
theorem edge_of_near {u v : A5} (h : Near u v) : ∃ π : Perm (Fin 5), ∃ y ∈ setY,
    conjA π letA = u ∧ conjA π y = v := by
  obtain ⟨π, hπ⟩ := exists_conjA_letA u h.1 h.2.1
  have h' : Near letA (conjA π⁻¹ v) := by
    rw [← near_map (conjA π), hπ, conjA_conjA_inv]
    exact h
  obtain ⟨σ, hσ, hy⟩ := exists_conjA_pair _ h'
  have key : ∀ y, conjA σ y = conjA π⁻¹ v → conjA (π * σ) y = v := fun y hy => by
    rw [conjA_mul_apply, hy, conjA_conjA_inv]
  refine ⟨π * σ, ?_⟩
  have ha : conjA (π * σ) letA = u := by rw [conjA_mul_apply, hσ, hπ]
  rcases hy with hy | hy | hy
  · exact ⟨_, by simp [setY], ha, key _ hy⟩
  · exact ⟨_, by simp [setY], ha, key _ hy⟩
  · exact ⟨_, by simp [setY], ha, key _ hy⟩

/-- **The edge set is intrinsic**: `(u, v) ∈ E` iff `u`, `v` are distinct elements of order `3`
whose product has order dividing `6`. -/
theorem edge_iff_near (u v : A5) : Edge u v ↔ Near u v := by
  refine ⟨near_of_edge, fun h => ?_⟩
  obtain ⟨π, y, hy, h1, h2⟩ := edge_of_near h
  exact ⟨π, letA, by simp [setX], y, hy, Or.inl ⟨h1, h2⟩⟩

/-- **The triple gives the same edge set**: `E′ = E`. -/
theorem edgeT_iff_edge (u v : A5) : EdgeT u v ↔ Edge u v := by
  rw [edge_iff_near]
  constructor
  · rintro ⟨π, x, hx, y, hy, hxy, rfl, rfl⟩
    exact (near_map (conjA π)).2 (near_setT x hx y hy hxy)
  · intro h
    obtain ⟨π, y, hy, h1, h2⟩ := edge_of_near h
    simp only [setY, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨π, letA, by simp [setT], letA⁻¹, by simp [setT], by decide, h1, h2⟩
    · exact ⟨π, letA, by simp [setT], letB, by simp [setT], by decide, h1, h2⟩
    · -- `(a, b⁻¹)` is the conjugate of `(a⁻¹, b)` by `(2 3)`
      refine ⟨π * c[2, 3], letA⁻¹, by simp [setT], letB, by simp [setT], by decide, ?_, ?_⟩
      · rw [conjA_mul_apply, ← h1]
        congr 1
        decide
      · rw [conjA_mul_apply, ← h2]
        congr 1
        decide

/-- `E` is decidable, through `Near`. -/
instance : DecidableRel Edge := fun u v => decidable_of_iff _ (edge_iff_near u v).symm

/-- The partners of `a` in `E`: thirteen. -/
theorem card_near_letA : (univ.filter (Near letA)).card = 13 := by
  decide +kernel

/-- `A₅` has twenty elements of order `3`. -/
theorem card_order_three : (univ.filter fun u : A5 => u ^ 3 = 1 ∧ u ≠ 1).card = 20 := by
  decide +kernel

/-- Conjugation preserves the number of partners. -/
theorem card_near_conjA (π : Perm (Fin 5)) (u : A5) :
    (univ.filter (Near (conjA π u))).card = (univ.filter (Near u)).card :=
  Finset.card_equiv (conjA π⁻¹ : A5 ≃* A5).toEquiv fun v => by
    simp only [mem_filter, mem_univ, true_and, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [← near_map (conjA π⁻¹), conjA_inv_conjA]

/-- Every element of order `3` has thirteen partners, the others none. -/
theorem card_near (u : A5) :
    (univ.filter (Near u)).card = if u ^ 3 = 1 ∧ u ≠ 1 then 13 else 0 := by
  split_ifs with h
  · obtain ⟨π, rfl⟩ := exists_conjA_letA u h.1 h.2
    rw [card_near_conjA, card_near_letA]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hv
    exact h ⟨hv.1, hv.2.1⟩

/-- **`|E| = 260`**: twenty elements of order `3`, thirteen partners each. -/
theorem card_edge : (univ.filter fun p : A5 × A5 => Edge p.1 p.2).card = 260 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ u : A5, (∑ v : A5, if Edge u v then 1 else 0) =
      if u ^ 3 = 1 ∧ u ≠ 1 then 13 else 0 := fun u => by
    rw [← card_near u, Finset.card_filter]
    simp only [edge_iff_near]
  simp only [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_order_three]
  rfl

/-- `E′` is decidable, through `Near`. -/
instance : DecidableRel EdgeT := fun u v => decidable_of_iff _ (edgeT_iff_edge u v).symm

/-- `|E′| = 260`. -/
theorem card_edgeT : (univ.filter fun p : A5 × A5 => EdgeT p.1 p.2).card = 260 := by
  rw [Finset.filter_congr fun p _ => edgeT_iff_edge p.1 p.2]
  exact card_edge

end Edges

/-! ## Part 3. The finite check -/

section Check

/-- The left orientation holds at `t`: for every `d` some `k` has `(k, d t⁻¹ d⁻¹ k t)` near. -/
def LeftOK (t : A5) : Prop := ∀ d : A5, ∃ k : A5, Near k (d * t⁻¹ * d⁻¹ * k * t)

/-- The right orientation holds at `t`: for every `d` some `k` has `(k, t k d⁻¹ t⁻¹ d)` near. -/
def RightOK (t : A5) : Prop := ∀ d : A5, ∃ k : A5, Near k (t * k * d⁻¹ * t⁻¹ * d)

/-- The left orientation is invariant under automorphisms. -/
theorem LeftOK.map (f : A5 ≃* A5) {t : A5} (h : LeftOK t) : LeftOK (f t) := by
  intro d
  obtain ⟨k, hk⟩ := h (f.symm d)
  refine ⟨f k, ?_⟩
  rw [← near_map f] at hk
  simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using hk

/-- Reduction to the conjugates `c = d t⁻¹ d⁻¹` of `t⁻¹`, all of order `n` when `t` is. -/
theorem leftOK_of_pow {t : A5} {n : ℕ} (ht : t ^ n = 1) (ht1 : t ≠ 1)
    (h : ∀ c : A5, c ^ n = 1 → c ≠ 1 → ∃ k : A5, Near k (c * k * t)) : LeftOK t := by
  intro d
  have hc : (d * t⁻¹ * d⁻¹) ^ n = 1 := by rw [conj_pow, inv_pow, ht]; group
  have hc1 : d * t⁻¹ * d⁻¹ ≠ 1 := by
    rw [Ne, conj_eq_one_iff, inv_eq_one]
    exact ht1
  exact h _ hc hc1

/-- The finite check at `t = (0 1 2)`, left. -/
theorem check_yRead_left :
    ∀ c : A5, c ^ 3 = 1 → c ≠ 1 → ∃ k : A5, Near k (c * k * yRead) := by
  decide +kernel

/-- The finite check at `t = (0 1)(2 3)`, left. -/
theorem check_gPres_left :
    ∀ c : A5, c ^ 2 = 1 → c ≠ 1 → ∃ k : A5, Near k (c * k * gPres) := by
  decide +kernel

/-- The finite check at `t = (0 1 2 3 4)`, left. -/
theorem check_alpha5_left :
    ∀ c : A5, c ^ 5 = 1 → c ≠ 1 → ∃ k : A5, Near k (c * k * alpha5) := by
  decide +kernel

/-- The orders of the representatives. -/
theorem reps_pow : yRead ^ 3 = 1 ∧ yRead ≠ 1 ∧ gPres ^ 2 = 1 ∧ gPres ≠ 1 ∧
    alpha5 ^ 5 = 1 ∧ alpha5 ≠ 1 := by
  decide

/-- `α² = π α π⁻¹` for `π = (1 2 4 3)`. -/
theorem conjA_alpha5 : conjA c[1, 2, 4, 3] alpha5 = alpha5 * alpha5 := by
  decide

/-- Every non-trivial element is a representative up to an automorphism. -/
theorem exists_rep {t : A5} (ht : t ≠ 1) : ∃ f : A5 ≃* A5,
    f t = yRead ∨ f t = gPres ∨ f t = alpha5 := by
  obtain ⟨u, hu⟩ := exists_conj_rep t
  rcases hu with h | h | h | h | h
  · exact absurd (conj_eq_one_iff.1 h) ht
  · exact ⟨MulAut.conj u, Or.inr (Or.inl h)⟩
  · exact ⟨MulAut.conj u, Or.inl h⟩
  · exact ⟨MulAut.conj u, Or.inr (Or.inr h)⟩
  · refine ⟨(MulAut.conj u).trans (conjA c[1, 2, 4, 3]).symm, Or.inr (Or.inr ?_)⟩
    rw [MulEquiv.trans_apply, MulAut.conj_apply, h, ← conjA_alpha5]
    exact MulEquiv.symm_apply_apply _ _

/-- The left orientation holds at every `t ≠ 1`. -/
theorem leftOK (t : A5) (ht : t ≠ 1) : LeftOK t := by
  obtain ⟨f, hf⟩ := exists_rep ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := reps_pow
  have h : LeftOK (f t) := by
    rcases hf with hf | hf | hf <;> rw [hf]
    exacts [leftOK_of_pow h1 h2 check_yRead_left, leftOK_of_pow h3 h4 check_gPres_left,
      leftOK_of_pow h5 h6 check_alpha5_left]
  simpa only [MulEquiv.symm_apply_apply] using h.map f.symm

/-- `Near` is preserved by inversion. -/
theorem Near.inv {u v : A5} (h : Near u v) : Near u⁻¹ v⁻¹ := by
  have h6 := h.symm.2.2.2.2.2
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  refine ⟨by rw [inv_pow, h1, inv_one], inv_ne_one.2 h2, by rw [inv_pow, h3, inv_one],
    inv_ne_one.2 h4, inv_injective.ne h5, ?_⟩
  rw [← mul_inv_rev, inv_pow, h6, inv_one]

/-- **The right orientation from the left one, by inversion**: `RightOK t` follows from
`LeftOK t⁻¹` at `d⁻¹`, since `(d⁻¹ t d k t⁻¹)⁻¹ = t k⁻¹ d⁻¹ t⁻¹ d`. -/
theorem rightOK_of_leftOK {t : A5} (h : LeftOK t⁻¹) : RightOK t := by
  intro d
  obtain ⟨k, hk⟩ := h d⁻¹
  refine ⟨k⁻¹, ?_⟩
  have e : t * k⁻¹ * d⁻¹ * t⁻¹ * d = (d⁻¹ * t⁻¹⁻¹ * d⁻¹⁻¹ * k * t⁻¹)⁻¹ := by group
  rw [e]
  exact hk.inv

/-- The right orientation holds at every `t ≠ 1`. -/
theorem rightOK (t : A5) (ht : t ≠ 1) : RightOK t :=
  rightOK_of_leftOK (leftOK t⁻¹ (inv_ne_one.2 ht))

/-- **The finite check, left orientation** (§1): for every `d` and every `t ≠ 1` in `A₅`, some
`k ∈ A₅` has `(k, d t⁻¹ d⁻¹ k t) ∈ E`. -/
theorem left_check (d t : A5) (ht : t ≠ 1) : ∃ k : A5, Edge k (d * t⁻¹ * d⁻¹ * k * t) := by
  obtain ⟨k, hk⟩ := leftOK t ht d
  exact ⟨k, (edge_iff_near _ _).2 hk⟩

/-- **The finite check, right orientation** (§1): for every `d` and every `t ≠ 1` in `A₅`, some
`k ∈ A₅` has `(k, t k d⁻¹ t⁻¹ d) ∈ E`. -/
theorem right_check (d t : A5) (ht : t ≠ 1) : ∃ k : A5, Edge k (t * k * d⁻¹ * t⁻¹ * d) := by
  obtain ⟨k, hk⟩ := rightOK t ht d
  exact ⟨k, (edge_iff_near _ _).2 hk⟩

/-- The finite check for the triple, left orientation. -/
theorem left_check_T (d t : A5) (ht : t ≠ 1) : ∃ k : A5, EdgeT k (d * t⁻¹ * d⁻¹ * k * t) := by
  obtain ⟨k, hk⟩ := left_check d t ht
  exact ⟨k, (edgeT_iff_edge _ _).2 hk⟩

/-- The finite check for the triple, right orientation. -/
theorem right_check_T (d t : A5) (ht : t ≠ 1) : ∃ k : A5, EdgeT k (t * k * d⁻¹ * t⁻¹ * d) := by
  obtain ⟨k, hk⟩ := right_check d t ht
  exact ⟨k, (edgeT_iff_edge _ _).2 hk⟩

end Check

/-! ## Part 4. The letters of a candidate -/

section Letters

variable {G : Type*} [Group G]

/-- The letter at probe `h` for the hidden value `x`, first orientation: `d x⁻¹ h x`. -/
def leftLetter (d x h : G) : G := d * x⁻¹ * h * x

/-- The letter at probe `h` for the hidden value `x`, second orientation: `x h x⁻¹ d`. -/
def rightLetter (d x h : G) : G := x * h * x⁻¹ * d

/-- **The true letter from the candidate letter, first orientation**: with `t = s⁻¹ x`, the true
letter `d x⁻¹ h x` is `d t⁻¹ d⁻¹ k t`, where `k = d s⁻¹ h s` is the letter of the candidate
`s`. -/
theorem leftLetter_eq (d s x h : G) :
    leftLetter d x h = d * (s⁻¹ * x)⁻¹ * d⁻¹ * leftLetter d s h * (s⁻¹ * x) := by
  simp only [leftLetter]
  group

/-- **The true letter from the candidate letter, second orientation**: with `t = x s⁻¹`, the
true letter `x h x⁻¹ d` is `t k d⁻¹ t⁻¹ d`, where `k = s h s⁻¹ d` is the letter of the
candidate `s`. -/
theorem rightLetter_eq (d s x h : G) :
    rightLetter d x h = x * s⁻¹ * rightLetter d s h * d⁻¹ * (x * s⁻¹)⁻¹ * d := by
  simp only [rightLetter]
  group

/-- For a wrong candidate, `t = s⁻¹ x ≠ 1`. -/
theorem inv_mul_ne_one {s x : G} (h : s ≠ x) : s⁻¹ * x ≠ 1 := by
  rwa [Ne, inv_mul_eq_one]

/-- For a wrong candidate, `t = x s⁻¹ ≠ 1`. -/
theorem mul_inv_ne_one {s x : G} (h : s ≠ x) : x * s⁻¹ ≠ 1 := by
  rw [Ne, mul_inv_eq_one]
  exact Ne.symm h

/-- **The probe parametrises the candidate letter**: `h ↦ d s⁻¹ h s` is a bijection. -/
theorem leftLetter_bijective (d s : G) : Function.Bijective (leftLetter d s) := by
  refine ⟨fun h h' e => ?_, fun k => ⟨s * d⁻¹ * k * s⁻¹, ?_⟩⟩
  · simpa only [leftLetter, mul_left_inj, mul_right_inj] using e
  · simp only [leftLetter]
    group

/-- `h ↦ s h s⁻¹ d` is a bijection. -/
theorem rightLetter_bijective (d s : G) : Function.Bijective (rightLetter d s) := by
  refine ⟨fun h h' e => ?_, fun k => ⟨s⁻¹ * k * d⁻¹ * s, ?_⟩⟩
  · simpa only [rightLetter, mul_left_inj, mul_right_inj] using e
  · simp only [rightLetter]
    group

end Letters

/-! ## Part 5. The hypothesis test -/

section Test

/-- The promise set `X ∪ Y = {a, a⁻¹, b, b⁻¹}`. -/
def promise : Finset A5 := setX ∪ setY

/-- The colour: `true` (the answer `1`) on `X`, `false` (the answer `0`) elsewhere, in
particular on `Y`. -/
def colour (u : A5) : Bool := decide (u ∈ setX)

/-- `X` and `Y` are disjoint. -/
theorem disjoint_XY : Disjoint setX setY := by
  decide +kernel

/-- **The oracle is correct for the hidden value `x`** under the reading `L` (hidden value,
probe ↦ letter): at every query `(h, π)` whose conjugated true letter `π L(x, h) π⁻¹` lies in the
promise, the oracle answers its colour. It is free on the other queries. -/
def Correct (L : A5 → A5 → A5) (x : A5) (O : A5 → Perm (Fin 5) → Bool) : Prop :=
  ∀ h π, conjA π (L x h) ∈ promise → O h π = colour (conjA π (L x h))

/-- **The candidate `s` is accepted**: every query whose conjugated candidate letter lies in the
promise is answered with the colour of that letter. -/
def Accepts (L : A5 → A5 → A5) (O : A5 → Perm (Fin 5) → Bool) (s : A5) : Prop :=
  ∀ h π, conjA π (L s h) ∈ promise → O h π = colour (conjA π (L s h))

/-- A forced opposite query: both conjugated letters, of the candidate `s` and of the hidden
value `x`, lie in the promise, with opposite colours. -/
def Opposite (L : A5 → A5 → A5) (s x : A5) : Prop :=
  ∃ h π, conjA π (L s h) ∈ promise ∧ conjA π (L x h) ∈ promise ∧
    colour (conjA π (L s h)) ≠ colour (conjA π (L x h))

/-- **The true hypothesis is accepted**: its queries under the promise are exactly the ones the
oracle must answer correctly. -/
theorem accepts_of_correct {L : A5 → A5 → A5} {x : A5} {O : A5 → Perm (Fin 5) → Bool}
    (hO : Correct L x O) : Accepts L O x := hO

/-- **A hypothesis with a forced opposite query is rejected**, whatever the other answers. -/
theorem not_accepts_of_opposite {L : A5 → A5 → A5} {s x : A5} {O : A5 → Perm (Fin 5) → Bool}
    (hO : Correct L x O) (h : Opposite L s x) : ¬ Accepts L O s := by
  intro hs
  obtain ⟨h, π, h1, h2, h3⟩ := h
  exact h3 ((hs h π h1).symm.trans (hO h π h2))

/-- An edge gives opposite colours: if `(k, w) ∈ E`, one conjugation sends `k` and `w` into the
promise, with opposite colours. -/
theorem exists_conj_opposite {k w : A5} (h : Edge k w) : ∃ π : Perm (Fin 5),
    conjA π k ∈ promise ∧ conjA π w ∈ promise ∧ colour (conjA π k) ≠ colour (conjA π w) := by
  obtain ⟨π, x, hx, y, hy, h⟩ := h
  have hxP : x ∈ promise := mem_union_left _ hx
  have hyP : y ∈ promise := mem_union_right _ hy
  have hcx : colour x = true := decide_eq_true hx
  have hcy : colour y = false := decide_eq_false (disjoint_right.1 disjoint_XY hy)
  refine ⟨π⁻¹, ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [conjA_inv_conjA]
  · exact ⟨hxP, hyP, by rw [hcx, hcy]; decide⟩
  · exact ⟨hyP, hxP, by rw [hcx, hcy]; decide⟩

/-- Every wrong candidate has a forced opposite query, first orientation. -/
theorem opposite_left (d : A5) {s x : A5} (hsx : s ≠ x) : Opposite (leftLetter d) s x := by
  obtain ⟨k, hk⟩ := left_check d (s⁻¹ * x) (inv_mul_ne_one hsx)
  obtain ⟨π, h1, h2, h3⟩ := exists_conj_opposite hk
  obtain ⟨h, rfl⟩ := (leftLetter_bijective d s).2 k
  exact ⟨h, π, h1, by rwa [leftLetter_eq d s x h], by rwa [leftLetter_eq d s x h]⟩

/-- Every wrong candidate has a forced opposite query, second orientation. -/
theorem opposite_right (d : A5) {s x : A5} (hsx : s ≠ x) : Opposite (rightLetter d) s x := by
  obtain ⟨k, hk⟩ := right_check d (x * s⁻¹) (mul_inv_ne_one hsx)
  obtain ⟨π, h1, h2, h3⟩ := exists_conj_opposite hk
  obtain ⟨h, rfl⟩ := (rightLetter_bijective d s).2 k
  exact ⟨h, π, h1, by rwa [rightLetter_eq d s x h], by rwa [rightLetter_eq d s x h]⟩

/-- **The test reads the hidden value, first orientation**: for every public `d`, hidden `x` and
oracle correct for `x` on the promise, the accepted candidates are exactly `{x}`. -/
theorem accepted_left (d x : A5) {O : A5 → Perm (Fin 5) → Bool}
    (hO : Correct (leftLetter d) x O) : {s | Accepts (leftLetter d) O s} = {x} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hs => ?_, fun hs => hs ▸ accepts_of_correct hO⟩
  by_contra hsx
  exact not_accepts_of_opposite hO (opposite_left d hsx) hs

/-- **The test reads the hidden value, second orientation.** -/
theorem accepted_right (d x : A5) {O : A5 → Perm (Fin 5) → Bool}
    (hO : Correct (rightLetter d) x O) : {s | Accepts (rightLetter d) O s} = {x} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hs => ?_, fun hs => hs ▸ accepts_of_correct hO⟩
  by_contra hsx
  exact not_accepts_of_opposite hO (opposite_right d hsx) hs

end Test

/-! ## Part 6. The conversion lemma (§2) -/

section Spectral

open ComplexConjugate

variable {Ω ι : Type*} [Fintype Ω]

/-- The expectation `E_μ[f] = ∑ ω, μ ω f ω` of a complex function under the weights `μ`. -/
def ex (μ : Ω → ℝ) (f : Ω → ℂ) : ℂ := ∑ ω, (μ ω : ℂ) * f ω

/-- The error of the sign of `P` against `B`. -/
noncomputable def err (μ : Ω → ℝ) (B P : Ω → ℝ) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => B ω * P ω ≤ 0), μ ω

variable {μ : Ω → ℝ} {B P : Ω → ℝ} {S : Finset ι} {χ : ι → Ω → ℂ} {c : ι → ℂ}

theorem err_nonneg (hμ0 : ∀ ω, 0 ≤ μ ω) : 0 ≤ err μ B P :=
  sum_nonneg fun ω _ => hμ0 ω

omit [Fintype Ω] in
/-- A sum of characters is bounded by the `ℓ₁` norm of its coefficients. -/
theorem abs_le_sum_norm (hχ : ∀ i ∈ S, ∀ ω, ‖χ i ω‖ = 1)
    (hP : ∀ ω, (P ω : ℂ) = ∑ i ∈ S, c i * χ i ω) (ω : Ω) : |P ω| ≤ ∑ i ∈ S, ‖c i‖ := by
  have h : ‖(P ω : ℂ)‖ = |P ω| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← h, hP]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i hi => ?_))
  rw [norm_mul, hχ i hi, mul_one]

/-- **Step 1** : `E|P| ≤ (ε + 2δ) L`. -/
theorem expect_abs_le (hμ0 : ∀ ω, 0 ≤ μ ω) (hB : ∀ ω, B ω = 1 ∨ B ω = -1)
    (hχ : ∀ i ∈ S, ∀ ω, ‖χ i ω‖ = 1) {ε : ℝ}
    (hbias : ∀ i ∈ S, ‖ex μ (fun ω => B ω * χ i ω)‖ ≤ ε)
    (hP : ∀ ω, (P ω : ℂ) = ∑ i ∈ S, c i * χ i ω) :
    ∑ ω, μ ω * |P ω| ≤ (ε + 2 * err μ B P) * ∑ i ∈ S, ‖c i‖ := by
  set L := ∑ i ∈ S, ‖c i‖
  -- pointwise
  have hpt : ∀ ω, μ ω * |P ω| ≤
      μ ω * (B ω * P ω) + 2 * L * (if B ω * P ω ≤ 0 then μ ω else 0) := by
    intro ω
    have hL := abs_le_sum_norm hχ hP ω
    have hBP : |B ω * P ω| = |P ω| := by
      rcases hB ω with h | h <;> simp [h]
    split_ifs with h
    · have : -(B ω * P ω) ≤ |P ω| := by rw [← hBP]; exact neg_le_abs _
      nlinarith [hμ0 ω, abs_nonneg (P ω)]
    · rw [← hBP, abs_of_pos (not_le.1 h)]
      linarith
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
  rw [sum_add_distrib, ← mul_sum, ← sum_filter] at hsum
  -- the bias term
  have hcast : ((∑ ω, μ ω * (B ω * P ω) : ℝ) : ℂ) =
      ∑ i ∈ S, c i * ex μ (fun ω => B ω * χ i ω) := by
    push_cast
    simp only [hP, ex, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
    ring
  have hbound : ∑ ω, μ ω * (B ω * P ω) ≤ ε * L := by
    calc ∑ ω, μ ω * (B ω * P ω) ≤ |∑ ω, μ ω * (B ω * P ω)| := le_abs_self _
      _ = ‖((∑ ω, μ ω * (B ω * P ω) : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ S, ‖c i‖ * ε := by
        rw [hcast]
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbias i hi) (norm_nonneg _)
      _ = ε * L := by rw [← sum_mul, mul_comm]
  unfold err
  linarith

/-- **Step 2** : `|c_i| ≤ E|P| + ε' L`. -/
theorem norm_coeff_le (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (hχ : ∀ i ∈ S, ∀ ω, ‖χ i ω‖ = 1) {ε' : ℝ} (hε' : 0 ≤ ε')
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖ex μ (fun ω => χ i ω * conj (χ j ω))‖ ≤ ε')
    (hP : ∀ ω, (P ω : ℂ) = ∑ i ∈ S, c i * χ i ω) {i : ι} (hi : i ∈ S) :
    ‖c i‖ ≤ ∑ ω, μ ω * |P ω| + ε' * ∑ j ∈ S, ‖c j‖ := by
  classical
  have hself : ex μ (fun ω => χ i ω * conj (χ i ω)) = 1 := by
    have : ∀ ω, χ i ω * conj (χ i ω) = 1 := fun ω => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ i hi ω]; norm_num
    simp only [ex, this, mul_one]
    exact_mod_cast hμ1
  have hexp : ex μ (fun ω => P ω * conj (χ i ω)) =
      c i + ∑ j ∈ S.erase i, c j * ex μ (fun ω => χ j ω * conj (χ i ω)) := by
    have : ex μ (fun ω => P ω * conj (χ i ω)) =
        ∑ j ∈ S, c j * ex μ (fun ω => χ j ω * conj (χ i ω)) := by
      simp only [ex, hP, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun ω _ => ?_
      ring
    rw [this, ← add_sum_erase _ _ hi, hself, mul_one]
  have hP1 : ‖ex μ (fun ω => P ω * conj (χ i ω))‖ ≤ ∑ ω, μ ω * |P ω| := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj, hχ i hi, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hμ0 ω), mul_one]
  have hrest : ‖∑ j ∈ S.erase i, c j * ex μ (fun ω => χ j ω * conj (χ i ω))‖ ≤
      ε' * ∑ j ∈ S, ‖c j‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ S.erase i, ‖c j * ex μ (fun ω => χ j ω * conj (χ i ω))‖
        ≤ ∑ j ∈ S.erase i, ‖c j‖ * ε' := by
          refine sum_le_sum fun j hj => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (horth j (mem_of_mem_erase hj) i hi (ne_of_mem_erase hj)) (norm_nonneg _)
      _ = ε' * ∑ j ∈ S.erase i, ‖c j‖ := by rw [← sum_mul, mul_comm]
      _ ≤ ε' * ∑ j ∈ S, ‖c j‖ :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => norm_nonneg _) hε'
  have : c i = ex μ (fun ω => P ω * conj (χ i ω)) -
      ∑ j ∈ S.erase i, c j * ex μ (fun ω => χ j ω * conj (χ i ω)) := by
    rw [hexp]; ring
  rw [this]
  exact (norm_sub_le _ _).trans (add_le_add hP1 hrest)

/-- **The conversion lemma** (§2). -/
theorem sum_norm_le (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (hB : ∀ ω, B ω = 1 ∨ B ω = -1)
    (hχ : ∀ i ∈ S, ∀ ω, ‖χ i ω‖ = 1) {ε ε' : ℝ} (hε' : 0 ≤ ε')
    (hbias : ∀ i ∈ S, ‖ex μ (fun ω => B ω * χ i ω)‖ ≤ ε)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖ex μ (fun ω => χ i ω * conj (χ j ω))‖ ≤ ε')
    (hP : ∀ ω, (P ω : ℂ) = ∑ i ∈ S, c i * χ i ω) :
    ∑ i ∈ S, ‖c i‖ ≤ S.card * (ε + ε' + 2 * err μ B P) * ∑ i ∈ S, ‖c i‖ := by
  have h1 := expect_abs_le hμ0 hB hχ hbias hP
  calc ∑ i ∈ S, ‖c i‖ ≤ ∑ _i ∈ S, (∑ ω, μ ω * |P ω| + ε' * ∑ j ∈ S, ‖c j‖) :=
        sum_le_sum fun i hi => norm_coeff_le hμ0 hμ1 hχ hε' horth hP hi
    _ = S.card * (∑ ω, μ ω * |P ω| + ε' * ∑ j ∈ S, ‖c j‖) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ S.card * ((ε + 2 * err μ B P) * ∑ i ∈ S, ‖c i‖ + ε' * ∑ j ∈ S, ‖c j‖) := by
        gcongr
    _ = S.card * (ε + ε' + 2 * err μ B P) * ∑ i ∈ S, ‖c i‖ := by ring

/-- **`s (ε + ε' + 2δ) ≥ 1`.** -/
theorem one_le_card_mul (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (hB : ∀ ω, B ω = 1 ∨ B ω = -1)
    (hχ : ∀ i ∈ S, ∀ ω, ‖χ i ω‖ = 1) {ε ε' : ℝ} (hε' : 0 ≤ ε')
    (hbias : ∀ i ∈ S, ‖ex μ (fun ω => B ω * χ i ω)‖ ≤ ε)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖ex μ (fun ω => χ i ω * conj (χ j ω))‖ ≤ ε')
    (hP : ∀ ω, (P ω : ℂ) = ∑ i ∈ S, c i * χ i ω) (hL : 0 < ∑ i ∈ S, ‖c i‖) :
    1 ≤ S.card * (ε + ε' + 2 * err μ B P) := by
  have h := sum_norm_le hμ0 hμ1 hB hχ hε' hbias horth hP
  by_contra hlt
  nlinarith [not_le.1 hlt]

/-- **The conversion lemma, as in the note**: `s (2ε + 2δ) ≥ 1`. -/
theorem one_le_card_mul_two (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (hB : ∀ ω, B ω = 1 ∨ B ω = -1)
    (hχ : ∀ i ∈ S, ∀ ω, ‖χ i ω‖ = 1) {ε : ℝ}
    (hbias : ∀ i ∈ S, ‖ex μ (fun ω => B ω * χ i ω)‖ ≤ ε)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖ex μ (fun ω => χ i ω * conj (χ j ω))‖ ≤ ε)
    (hP : ∀ ω, (P ω : ℂ) = ∑ i ∈ S, c i * χ i ω) (hL : 0 < ∑ i ∈ S, ‖c i‖) :
    1 ≤ S.card * (2 * ε + 2 * err μ B P) := by
  obtain ⟨i, hi⟩ : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hL
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hbias i hi)
  have := one_le_card_mul hμ0 hμ1 hB hχ hε hbias horth hP hL
  linarith

end Spectral

/-! ## Part 7. Modular tests are short sums of characters (§2) -/

section Modular

open ComplexConjugate

open ZMod

variable {N : ℕ} [NeZero N] {V : Type*} [Fintype V]

/-- The character of `α : V → ZMod N`: `x ↦ e(α ⬝ x)`, with `e(j) = exp(2πi j/N)`. -/
noncomputable def charZ (α x : V → ZMod N) : ℂ := stdAddChar (α ⬝ᵥ x)

/-- Characters have modulus `1`. -/
theorem norm_charZ (α x : V → ZMod N) : ‖charZ α x‖ = 1 := by
  simp [charZ, stdAddChar_apply]

/-- The trivial character. -/
theorem charZ_zero (x : V → ZMod N) : charZ (0 : V → ZMod N) x = 1 := by
  simp [charZ]

/-- **Fourier inversion on `ZMod N`**: every `F : ZMod N → ℂ` is a combination of the `N`
characters `y ↦ e(j y)`. -/
theorem eq_sum_stdAddChar (F : ZMod N → ℂ) (y : ZMod N) :
    F y = ∑ j : ZMod N, ((N : ℂ)⁻¹ * 𝓕 F j) * stdAddChar (j * y) := by
  have h := congrFun ((dft (N := N) (E := ℂ)).symm_apply_apply F) y
  rw [invDFT_apply, smul_eq_mul, mul_sum] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  ring

/-- **A test on one affine form uses at most `N` characters**: `F(a ⬝ x + b)` is a combination of
the characters `j • a`, `j ∈ ZMod N`. -/
theorem test_repr (F : ZMod N → ℂ) (a : V → ZMod N) (b : ZMod N) :
    ∃ c : ZMod N → ℂ, ∀ x, F (a ⬝ᵥ x + b) = ∑ j : ZMod N, c j * charZ (j • a) x := by
  refine ⟨fun j => (N : ℂ)⁻¹ * 𝓕 F j * stdAddChar (j * b), fun x => ?_⟩
  rw [eq_sum_stdAddChar F]
  refine sum_congr rfl fun j _ => ?_
  rw [charZ, smul_dotProduct, smul_eq_mul, mul_add, AddChar.map_add_eq_mul]
  ring

/-- Merging equal characters: a combination indexed by `M` is a combination of the characters
in the image of `g`, with one coefficient each. -/
theorem exists_repr_image {κ A X : Type*} [DecidableEq A] (M : Finset κ) (g : κ → A)
    (u : κ → ℂ) (χ : A → X → ℂ) {f : X → ℂ} (hf : ∀ x, f x = ∑ m ∈ M, u m * χ (g m) x) :
    ∃ c : A → ℂ, ∀ x, f x = ∑ α ∈ M.image g, c α * χ α x := by
  refine ⟨fun α => ∑ m ∈ M with g m = α, u m, fun x => ?_⟩
  rw [hf, ← sum_fiberwise_of_maps_to (t := M.image g) (fun m hm => mem_image_of_mem g hm)]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [(mem_filter.1 hm).2]

/-- The vote `w₀ + ∑_k w_k F_k(a_k ⬝ x + b_k)` of `q` modular tests. -/
def vote {q : ℕ} (w₀ : ℝ) (w : Fin q → ℝ) (F : Fin q → ZMod N → ℝ) (a : Fin q → V → ZMod N)
    (b : Fin q → ZMod N) (x : V → ZMod N) : ℝ :=
  w₀ + ∑ k, w k * F k (a k ⬝ᵥ x + b k)

/-- **A vote of `q` modular tests and a constant uses at most `N q + 1` characters.** -/
theorem vote_repr [DecidableEq V] {q : ℕ} (w₀ : ℝ) (w : Fin q → ℝ) (F : Fin q → ZMod N → ℝ)
    (a : Fin q → V → ZMod N) (b : Fin q → ZMod N) :
    ∃ S : Finset (V → ZMod N), S.card ≤ N * q + 1 ∧ ∃ c : (V → ZMod N) → ℂ, ∀ x,
      (vote w₀ w F a b x : ℂ) = ∑ α ∈ S, c α * charZ α x := by
  have h := fun k : Fin q => test_repr (fun y => (F k y : ℂ)) (a k) (b k)
  choose cf hcf using h
  let g : Option (Fin q × ZMod N) → V → ZMod N := fun m => m.elim 0 fun kj => kj.2 • a kj.1
  let u : Option (Fin q × ZMod N) → ℂ := fun m => m.elim (w₀ : ℂ) fun kj => w kj.1 * cf kj.1 kj.2
  have hf : ∀ x, (vote w₀ w F a b x : ℂ) = ∑ m, u m * charZ (g m) x := by
    intro x
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [vote, Option.elim, u, g, charZ_zero, mul_one]
    push_cast
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hcf k x, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  obtain ⟨c, hc⟩ := exists_repr_image univ g u charZ hf
  refine ⟨univ.image g, ?_, c, hc⟩
  calc (univ.image g).card ≤ (univ : Finset (Option (Fin q × ZMod N))).card := card_image_le
    _ = N * q + 1 := by simp [mul_comm]

/-- **A vote of `q` modular tests is a large sum of characters** (§2, conversion in size): under
the weights `μ`, if every character has bias at most `ε` against `B` and any two distinct
characters have correlation at most `ε`, a vote of `q` tests whose sign errs with probability
`δ` has `(N q + 1)(2ε + 2δ) ≥ 1`. -/
theorem vote_bound [DecidableEq V] {μ : (V → ZMod N) → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) {B : (V → ZMod N) → ℝ} (hB : ∀ x, B x = 1 ∨ B x = -1) {ε : ℝ}
    (hbias : ∀ α, ‖ex μ (fun x => B x * charZ α x)‖ ≤ ε)
    (horth : ∀ α β, α ≠ β → ‖ex μ (fun x => charZ α x * conj (charZ β x))‖ ≤ ε)
    {q : ℕ} (w₀ : ℝ) (w : Fin q → ℝ) (F : Fin q → ZMod N → ℝ) (a : Fin q → V → ZMod N)
    (b : Fin q → ZMod N) :
    1 ≤ ((N * q + 1 : ℕ) : ℝ) * (2 * ε + 2 * err μ B (vote w₀ w F a b)) := by
  obtain ⟨S, hS, c, hc⟩ := vote_repr w₀ w F a b
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hbias 0)
  have hδ : 0 ≤ err μ B (vote w₀ w F a b) := err_nonneg hμ0
  have hS' : ((S.card : ℕ) : ℝ) ≤ ((N * q + 1 : ℕ) : ℝ) := by exact_mod_cast hS
  have h1 : (1 : ℝ) ≤ ((N * q + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 (N * q)
  by_cases hL : 0 < ∑ α ∈ S, ‖c α‖
  · have := one_le_card_mul_two hμ0 hμ1 hB (fun α _ x => norm_charZ α x)
      (fun α _ => hbias α) (fun α _ β _ h => horth α β h) hc hL
    nlinarith
  · -- all coefficients vanish, so the vote is `0` and always errs
    have h0 : ∀ α ∈ S, c α = 0 := fun α hα => by
      have := (sum_eq_zero_iff_of_nonneg fun β _ => norm_nonneg (c β)).1
        (le_antisymm (not_lt.1 hL) (sum_nonneg fun β _ => norm_nonneg _)) α hα
      exact norm_eq_zero.1 this
    have hv : ∀ x, vote w₀ w F a b x = 0 := fun x => by
      have := hc x
      rw [sum_eq_zero fun α hα => by rw [h0 α hα, zero_mul]] at this
      exact_mod_cast this
    have he : err μ B (vote w₀ w F a b) = 1 := by
      rw [err, filter_true_of_mem fun x _ => by rw [hv x, mul_zero], hμ1]
    rw [he]
    nlinarith

/-- **The case `N = 60`**: `(60 q + 1)(2ε + 2δ) ≥ 1`. -/
theorem vote_bound_sixty [DecidableEq V] {μ : (V → ZMod 60) → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) {B : (V → ZMod 60) → ℝ} (hB : ∀ x, B x = 1 ∨ B x = -1) {ε : ℝ}
    (hbias : ∀ α, ‖ex μ (fun x => B x * charZ α x)‖ ≤ ε)
    (horth : ∀ α β, α ≠ β → ‖ex μ (fun x => charZ α x * conj (charZ β x))‖ ≤ ε)
    {q : ℕ} (w₀ : ℝ) (w : Fin q → ℝ) (F : Fin q → ZMod 60 → ℝ) (a : Fin q → V → ZMod 60)
    (b : Fin q → ZMod 60) :
    1 ≤ (60 * q + 1 : ℝ) * (2 * ε + 2 * err μ B (vote w₀ w F a b)) := by
  have := vote_bound hμ0 hμ1 hB hbias horth w₀ w F a b
  push_cast at this
  exact this

/-- **The error of a vote of `q` tests** (§2): `δ ≥ 1 / (2 (60 q + 1)) − ε`, so a vote of
polynomially many tests errs with probability at least inverse polynomial once `ε` is
smaller. -/
theorem err_ge_sixty [DecidableEq V] {μ : (V → ZMod 60) → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) {B : (V → ZMod 60) → ℝ} (hB : ∀ x, B x = 1 ∨ B x = -1) {ε : ℝ}
    (hbias : ∀ α, ‖ex μ (fun x => B x * charZ α x)‖ ≤ ε)
    (horth : ∀ α β, α ≠ β → ‖ex μ (fun x => charZ α x * conj (charZ β x))‖ ≤ ε)
    {q : ℕ} (w₀ : ℝ) (w : Fin q → ℝ) (F : Fin q → ZMod 60 → ℝ) (a : Fin q → V → ZMod 60)
    (b : Fin q → ZMod 60) :
    1 / (2 * (60 * q + 1)) - ε ≤ err μ B (vote w₀ w F a b) := by
  have h := vote_bound_sixty hμ0 hμ1 hB hbias horth w₀ w F a b
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

end Modular

/-! ## Part 8. The local step modulo `60` (§2) -/

section Perfect

open GadgetCurriculum

variable {G K : Type*} [Group G] [AddCommGroup K]

/-- Under `NoHom G K`, every additive map `χ : G → K` vanishes (any abelian `K`). -/
theorem noHom_eq_zero (hG : NoHom G K) {χ : G → K} (hχ : ∀ x y, χ (x * y) = χ x + χ y)
    (g : G) : χ g = 0 := by
  have h := congrArg (fun f : G →* Multiplicative K => Multiplicative.toAdd (f g))
    (hG (MonoidHom.mk' (fun g => Multiplicative.ofAdd (χ g)) (fun x y => by rw [hχ]; rfl)))
  simpa using h

/-- **Vanishing alternating difference of order three gives a constant** (§2, local step): if
`ψ(xyw) − ψ(xy) − ψ(xw) − ψ(yw) + ψ(x) + ψ(y) + ψ(w) − ψ(1) = 0` for all `x, y, w` and
`Hom(G, K) = 0`, then `ψ` is constant. -/
theorem const_of_alt (hG : NoHom G K) {ψ : G → K}
    (h : ∀ x y w, ψ (x * y * w) - ψ (x * y) - ψ (x * w) - ψ (y * w) + ψ x + ψ y + ψ w - ψ 1 = 0)
    (g : G) : ψ g = ψ 1 := by
  -- `B(x, y) = ψ(xy) − ψ(x) − ψ(y) + ψ(1)` is additive in `y`, hence `0`
  have hB : ∀ x y, ψ (x * y) = ψ x + ψ y - ψ 1 := fun x y => by
    have := noHom_eq_zero hG (χ := fun y => ψ (x * y) - ψ x - ψ y + ψ 1) (fun y w => by
      rw [← sub_eq_zero, ← h x y w, mul_assoc]
      abel) y
    rw [← sub_eq_zero, ← this]
    abel
  -- so `ψ − ψ(1)` is additive, hence `0`
  have := noHom_eq_zero hG (χ := fun g => ψ g - ψ 1) (fun x y => by rw [hB]; abel) g
  rwa [sub_eq_zero] at this

/-- The alternating difference vanishes when `ψ(xyw) = f(x, y) + g(y, w) + h(x, w)`. -/
theorem alt_eq_zero_of_split {ψ : G → K} {f g h : G → G → K}
    (hs : ∀ x y w, ψ (x * y * w) = f x y + g y w + h x w) (x y w : G) :
    ψ (x * y * w) - ψ (x * y) - ψ (x * w) - ψ (y * w) + ψ x + ψ y + ψ w - ψ 1 = 0 := by
  have e1 := hs x y 1
  have e2 := hs x 1 w
  have e3 := hs 1 y w
  have e4 := hs x 1 1
  have e5 := hs 1 y 1
  have e6 := hs 1 1 w
  have e7 := hs 1 1 1
  simp only [mul_one, one_mul] at e1 e2 e3 e4 e5 e6 e7
  rw [hs x y w, e1, e2, e3, e4, e5, e6, e7]
  abel

/-- **A phase of the form `f(x, y) + g(y, w) + h(x, w)` is constant** when `Hom(G, K) = 0`. -/
theorem const_of_split (hG : NoHom G K) {ψ : G → K} {f g h : G → G → K}
    (hs : ∀ x y w, ψ (x * y * w) = f x y + g y w + h x w) (z : G) : ψ z = ψ 1 :=
  const_of_alt hG (alt_eq_zero_of_split hs) z

end Perfect

section A5Mod

open GadgetCurriculum

/-- **`A₅` has no non-trivial homomorphism to `ZMod 60`** (it is perfect). -/
theorem noHom_a5_zmod60 : NoHom (alternatingGroup (Fin 5)) (ZMod 60) :=
  noHom_of_perfect (commutator_alternatingGroup_eq_top (by simp))

/-- Every homomorphism `A₅ → ZMod 60` is zero. -/
theorem hom_a5_zmod60_eq_zero (χ : alternatingGroup (Fin 5) →* Multiplicative (ZMod 60)) :
    χ = 1 :=
  noHom_a5_zmod60 χ

/-- **The local step over `A₅` and `ZMod 60`**: a phase `ψ : A₅ → ZMod 60` whose alternating
difference of order three vanishes is constant. -/
theorem const_of_alt_a5 {ψ : alternatingGroup (Fin 5) → ZMod 60}
    (h : ∀ x y w, ψ (x * y * w) - ψ (x * y) - ψ (x * w) - ψ (y * w) + ψ x + ψ y + ψ w - ψ 1 = 0)
    (g : alternatingGroup (Fin 5)) : ψ g = ψ 1 :=
  const_of_alt noHom_a5_zmod60 h g

/-- **The same, split form**: if `ψ(xyw) = f(x, y) + g(y, w) + h(x, w)` on `A₅` with values in
`ZMod 60`, then `ψ` is constant. -/
theorem const_of_split_a5 {ψ : alternatingGroup (Fin 5) → ZMod 60}
    {f g h : alternatingGroup (Fin 5) → alternatingGroup (Fin 5) → ZMod 60}
    (hs : ∀ x y w, ψ (x * y * w) = f x y + g y w + h x w) (z : alternatingGroup (Fin 5)) :
    ψ z = ψ 1 :=
  const_of_split noHom_a5_zmod60 hs z

end A5Mod

/-! ## Part 9. The inner-product example (§3) -/

section InnerProduct

open ComplexConjugate

open AndFourier

variable {r : ℕ}

/-- The uniform weights on `F₂^r × F₂^r`. -/
noncomputable def unif (r : ℕ) (_p : (Fin r → ZMod 2) × (Fin r → ZMod 2)) : ℝ :=
  ((2 : ℝ) ^ r * 2 ^ r)⁻¹

/-- The sign `(−1)^{x ⬝ y}` of the inner product on `r` pairs of bits. -/
def ipSign (p : (Fin r → ZMod 2) × (Fin r → ZMod 2)) : ℝ := sgn (p.1 ⬝ᵥ p.2)

/-- The Walsh character of `γ = (α, β)`: `(x, y) ↦ (−1)^{α ⬝ x + β ⬝ y}`, as a complex number. -/
def walsh (γ p : (Fin r → ZMod 2) × (Fin r → ZMod 2)) : ℂ :=
  (sgn (γ.1 ⬝ᵥ p.1 + γ.2 ⬝ᵥ p.2) : ℝ)

/-- A sign is `±1`. -/
theorem sgn_eq_one_or (a : ZMod 2) : sgn a = 1 ∨ sgn a = -1 := by
  unfold sgn; split_ifs <;> simp

/-- The uniform weights have total mass `1`. -/
theorem sum_unif : ∑ p, unif r p = 1 := by
  simp only [unif, sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- The real character sum behind the Walsh coefficients of `(−1)^{IP}`. -/
theorem sum_ipSign_mul (γ : (Fin r → ZMod 2) × (Fin r → ZMod 2)) :
    ∑ p : (Fin r → ZMod 2) × (Fin r → ZMod 2),
      sgn (p.1 ⬝ᵥ p.2) * sgn (γ.1 ⬝ᵥ p.1 + γ.2 ⬝ᵥ p.2) = 2 ^ r * sgn (γ.1 ⬝ᵥ γ.2) := by
  rw [Fintype.sum_prod_type]
  have h : ∀ x : Fin r → ZMod 2, ∑ y : Fin r → ZMod 2,
      sgn (x ⬝ᵥ y) * sgn (γ.1 ⬝ᵥ x + γ.2 ⬝ᵥ y) =
      sgn (γ.1 ⬝ᵥ x) * if x = γ.2 then 2 ^ r else 0 := fun x => by
    have e : ∀ y : Fin r → ZMod 2, sgn (x ⬝ᵥ y) * sgn (γ.1 ⬝ᵥ x + γ.2 ⬝ᵥ y) =
        sgn (γ.1 ⬝ᵥ x) * sgn ((x + γ.2) ⬝ᵥ y) := fun y => by
      rw [sgn_add, add_dotProduct, sgn_add]
      ring
    simp only [e, ← mul_sum, sum_sgn_dot, vec_add_eq_zero_iff, Fintype.card_fin]
  simp only [h, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [dotProduct_comm, mul_comm]

/-- Orthogonality of the Walsh characters on `F₂^r × F₂^r`. -/
theorem sum_walsh_mul (γ γ' : (Fin r → ZMod 2) × (Fin r → ZMod 2)) :
    ∑ p : (Fin r → ZMod 2) × (Fin r → ZMod 2),
      sgn (γ.1 ⬝ᵥ p.1 + γ.2 ⬝ᵥ p.2) * sgn (γ'.1 ⬝ᵥ p.1 + γ'.2 ⬝ᵥ p.2) =
      if γ = γ' then 2 ^ r * 2 ^ r else 0 := by
  have e : ∀ p : (Fin r → ZMod 2) × (Fin r → ZMod 2),
      sgn (γ.1 ⬝ᵥ p.1 + γ.2 ⬝ᵥ p.2) * sgn (γ'.1 ⬝ᵥ p.1 + γ'.2 ⬝ᵥ p.2) =
      sgn ((γ.1 + γ'.1) ⬝ᵥ p.1) * sgn ((γ.2 + γ'.2) ⬝ᵥ p.2) := fun p => by
    simp only [sgn_add, add_dotProduct]
    ring
  simp only [e]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, sum_sgn_dot, vec_add_eq_zero_iff, Fintype.card_fin,
    Prod.ext_iff]
  split_ifs <;> simp_all

/-- **Every Walsh coefficient of `(−1)^{IP}` has modulus `2^{−r}`** (§3): it is
`2^{−r} (−1)^{α ⬝ β}`. -/
theorem walsh_coeff_ip (γ : (Fin r → ZMod 2) × (Fin r → ZMod 2)) :
    ex (unif r) (fun p => ipSign p * walsh γ p) = (((2 : ℝ) ^ r)⁻¹ * sgn (γ.1 ⬝ᵥ γ.2) : ℝ) := by
  have : ex (unif r) (fun p => ipSign p * walsh γ p) =
      ((∑ p, unif r p * (sgn (p.1 ⬝ᵥ p.2) * sgn (γ.1 ⬝ᵥ p.1 + γ.2 ⬝ᵥ p.2)) : ℝ) : ℂ) := by
    simp only [ex, ipSign, walsh]
    push_cast
    rfl
  rw [this]
  congr 1
  simp only [unif, ← mul_sum, sum_ipSign_mul]
  field_simp

/-- The modulus: `|(−1)^{IP}^(α, β)| = 2^{−r}`. -/
theorem norm_walsh_coeff_ip (γ : (Fin r → ZMod 2) × (Fin r → ZMod 2)) :
    ‖ex (unif r) (fun p => ipSign p * walsh γ p)‖ = ((2 : ℝ) ^ r)⁻¹ := by
  rw [walsh_coeff_ip, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sgn, mul_one,
    abs_of_pos (by positivity)]

/-- Distinct Walsh characters are orthogonal under the uniform weights. -/
theorem walsh_orth {γ γ' : (Fin r → ZMod 2) × (Fin r → ZMod 2)} (h : γ ≠ γ') :
    ex (unif r) (fun p => walsh γ p * conj (walsh γ' p)) = 0 := by
  have : ex (unif r) (fun p => walsh γ p * conj (walsh γ' p)) =
      ((∑ p, unif r p * (sgn (γ.1 ⬝ᵥ p.1 + γ.2 ⬝ᵥ p.2) *
        sgn (γ'.1 ⬝ᵥ p.1 + γ'.2 ⬝ᵥ p.2)) : ℝ) : ℂ) := by
    simp only [ex, walsh, Complex.conj_ofReal]
    push_cast
    rfl
  rw [this]
  simp only [unif, ← mul_sum, sum_walsh_mul, h, ↓reduceIte, mul_zero, Complex.ofReal_zero]

/-- **A same-sign sum of Walsh characters for `(−1)^{IP}` has at least `2^r` terms** (§3): if
`P = ∑_{γ ∈ S} c_γ χ_γ` is real and `(−1)^{x ⬝ y} P(x, y) > 0` everywhere, then
`|S| ≥ 2^r`. -/
theorem two_pow_le_card {S : Finset ((Fin r → ZMod 2) × (Fin r → ZMod 2))}
    {c : (Fin r → ZMod 2) × (Fin r → ZMod 2) → ℂ} {P : (Fin r → ZMod 2) × (Fin r → ZMod 2) → ℝ}
    (hP : ∀ p, (P p : ℂ) = ∑ γ ∈ S, c γ * walsh γ p) (hsign : ∀ p, 0 < ipSign p * P p) :
    2 ^ r ≤ S.card := by
  have herr : err (unif r) ipSign P = 0 := by
    rw [err, filter_false_of_mem fun p _ => not_le.2 (hsign p), sum_empty]
  have hL : 0 < ∑ γ ∈ S, ‖c γ‖ := by
    by_contra h
    have h0 : ∀ γ ∈ S, c γ = 0 := fun γ hγ => norm_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun β _ => norm_nonneg (c β)).1
        (le_antisymm (not_lt.1 h) (sum_nonneg fun β _ => norm_nonneg _)) γ hγ)
    have := hP 0
    rw [sum_eq_zero fun γ hγ => by rw [h0 γ hγ, zero_mul]] at this
    have hP0 : P 0 = 0 := by exact_mod_cast this
    have := hsign 0
    rw [hP0, mul_zero] at this
    exact lt_irrefl _ this
  have key := one_le_card_mul (μ := unif r) (B := ipSign) (fun _ => by unfold unif; positivity)
    sum_unif (fun p => sgn_eq_one_or _)
    (fun γ _ p => by rw [walsh, Complex.norm_real, Real.norm_eq_abs, abs_sgn]) le_rfl
    (fun γ _ => (norm_walsh_coeff_ip γ).le)
    (fun γ _ γ' _ h => by rw [walsh_orth h, norm_zero]) hP hL
  rw [herr, mul_zero, add_zero, add_zero] at key
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  have : ((2 ^ r : ℕ) : ℝ) ≤ S.card := by
    push_cast
    have := mul_le_mul_of_nonneg_left key h2.le
    rwa [mul_one, mul_comm (S.card : ℝ), ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul] at this
  exact_mod_cast this

end InnerProduct


end FourLetters

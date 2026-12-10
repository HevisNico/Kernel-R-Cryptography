import HostMap

/-! # The local lemmas of AI_p(2): tensor alternating sums and the stuck 4-set

Context. Theorem 3.2″ of HOST-MAP §3.2″ (degree 2, exactly: AI_p(2)) says that if
`Hom(G, F_p) = 0`, `H` is simple, `k_H ≥ 4` and `|E| ≤ k_H`, then no non-zero function of degree
`≤ 2` vanishes on `Im F_H`. Its proof rests on local facts about functions of one or two group
variables: a function of degree `≤ 2` has a unique anchored form (step 0), and the tensor
alternating sums `D₃⊗D₃` (step 1) and `D₂⊗D₂` (step 2) are injective on anchored functions of two
variables; a remark (KD, "the stuck 4-set must be excluded") exhibits, for every group, a stuck
set of four constraints carrying a non-zero degree-2 annihilator. This file, by collaborator LD,
formalises these local facts. It reuses `GadgetCurriculum.NoHom`,
`GadgetCurriculum.noHom_of_perfect` and the host map `HostMap.hostMap`.

Setting. `G` is a group and `K` an abelian group (the paper's `F_p`); `NoHom G K` says that every
homomorphism `G → (K, +)` is trivial. For `f : G → K`, `D2 f x y = f(xy) − f(x) − f(y) + f(1)`
is `D₂ f` and `D3 f x y w` is `D₃ f`, the 8-term alternating sum of `f(xyw)` over resetting
variables to `1`. For `h : G → G → K`, `D3D3 h x` (`x : Fin 6 → G`) is `(D₃⊗D₃) h`, the 64-term
alternating sum of `h(x₀x₁x₂, x₃x₄x₅)` over the sets of variables reset to `1`, with sign
`(−1)^{#reset}`, and `D2D2 h x` (`x : Fin 4 → G`) is `(D₂⊗D₂) h`, the 16-term alternating sum of
`h(x₀x₁, x₂x₃)`. Both are sums over reset patterns `s : Fin n → Bool` (`s i = false` : the
variable `i` is reset, `reset s x`), with sign `sgn s = ∏ᵢ (±1)`, which is `(−1)^{#reset}`
(`sgn_eq`). `Separable h` : `h u v = α u + β v` for some `α, β`; `Anchored h` : `h 1 v = 0` and
`h u 1 = 0` for all `u, v`. Indices are `0, 1, …` (the paper's `1, 2, …`).

Main statements
1. Tensor structure. `D3D3_eq` : `D3D3 h x = D3 (u ↦ D3 (h u) x₃ x₄ x₅) x₀ x₁ x₂` (`D₃` in the
   first argument of `D₃` in the second argument); `D3D3_eq'` : the other order; `D2D2_eq`,
   `D2D2_eq'` : the same for `D₂`. `D3D3_sub`, `D2D2_sub` : linearity.
2. Degree 1. `const_of_D2`, `const_of_D3` : under `NoHom G K`, `D₂ f ≡ 0` or `D₃ f ≡ 0` forces `f`
   to be constant (`ker D₂ = ker D₃ = constants`); `eq_zero_of_noHom` : a map `χ` with
   `χ(xy) = χ(x) + χ(y)` vanishes.
3. Step 0, the anchored form. `exists_decomp`, `decomp_eq`, **`existsUnique_decomp`** : every
   `h : G → G → K` is `h u v = c + α u + β v + h₀ u v` with `α 1 = β 1 = 0` and `h₀` anchored, in
   exactly one way: `c = h 1 1`, `α u = h u 1 − h 1 1`, `β v = h 1 v − h 1 1`, `h₀ = anchor h`.
   `D3D3_anchor`, `D2D2_anchor` : the tensor sums only see the anchored part.
4. Step 1. `eq_of_D3D3` : under `NoHom G K`, `D3D3 h ≡ 0` gives `h u v = h u 1 + h 1 v − h 1 1`;
   **`sep_of_D3D3`** : `h` is separable; `D3D3_eq_zero_iff` : `D3D3 h ≡ 0 ↔ Separable h` (the
   converse needs no hypothesis); **`anchored_eq_zero_of_D3D3`** : an anchored `h` with
   `D3D3 h ≡ 0` is zero; `D3D3_injective` : `D₃⊗D₃` is injective on anchored functions.
5. Step 2. The same for `D₂⊗D₂`: `eq_of_D2D2`, **`sep_of_D2D2`**, `D2D2_eq_zero_iff`,
   **`anchored_eq_zero_of_D2D2`**, `D2D2_injective`.
6. The stuck 4-set (KD's remark: it must be excluded). `stuckHost` : the host `j = (x₀, x₁, x₂)`,
   `ℓ = (x₃, x₄, x₅)`, `i = (x₀, x₁, x₃)`, `κ = (x₂, x₄, x₅)` (outputs `0, 1, 2, 3`).
   `simple_stuckHost` : it is simple; `stuckHost_card` : every variable lies in exactly two
   constraints, so the four constraints form a stuck set (no private variable) and `k_H ≤ 3`;
   `stuckHost_inter` : `j, i` share `x₀, x₁` and `ℓ, κ` share `x₄, x₅` (two 2-cycles).
   `isConj_stuck` : `y_i⁻¹ y_j = x₃⁻¹ x₂` is conjugate to `y_κ y_ℓ⁻¹ = x₂ x₃⁻¹`;
   **`stuck_identity`** : for every class function `κ̂` (`IsClassFn`),
   `κ̂(y_i⁻¹ y_j) − κ̂(y_κ y_ℓ⁻¹) = 0` for every `x : Fin 6 → G`; `stuckPoly_hostMap` : the
   function `stuckPoly κ̂ y = κ̂(y₂⁻¹ y₀) − κ̂(y₃ y₁⁻¹)` of degree `≤ 2` on `G⁴` vanishes on
   `Im F_H`. Non-triviality: `stuckPoly_ne_zero` : it is not the zero function when `κ̂` is not
   constant; `stuckPoly_not_degOne` : under `NoHom G K` it is not even of degree `≤ 1`;
   `exists_classFn` : `[x = 1] • a` is a non-constant class function when `G` is non-trivial and
   `a ≠ 0`; **`exists_stuck_annihilator`** : for every non-trivial group `G` and every abelian
   group `K ≠ 0`, the stuck host has a non-zero annihilator of degree `≤ 2`.
7. `A₅`. `alternatingGroup_five_noHom` : `NoHom A₅ K` for every abelian group `K`
   (`HostMap.noHom_alternatingGroup_five` is the case of a field).
   `anchored_eq_zero_of_D3D3_alternatingGroup_five`,
   `anchored_eq_zero_of_D2D2_alternatingGroup_five` : steps 1 and 2 over `A₅` for every `K`, in
   particular `ZMod p` for every `p`.
   `stuck_alternatingGroup_five` : over `A₅` and every `K ≠ 0`, the stuck host has an annihilator
   of degree `≤ 2` that is not of degree `≤ 1`; `stuck_alternatingGroup_five_zmod` : for every
   prime `p`, over `F_p` the stuck host has no non-trivial degree-1 annihilator
   (`HostMap.degOne_const_alternatingGroup_five`) but has one of degree 2.

Comparison with the paper. These are the local lemmas of AI_p(2) in HOST-MAP §3.2″ (the project
owner's proof, refereed by KD): step 0 (the anchored form), step 1 (`D₃⊗D₃` is injective on
anchored functions, used in part (1) of the proof of Theorem 3.2″), step 2 (`D₂⊗D₂`, part (2)),
and KD's stuck-4-set annihilator (the remark "the stuck 4-set must be excluded").
- `ker D₃ = constants` is proved as in Lemma 3.2(a) (`HostMap.degOne_const`): `D₃ f(x, y, w) =
  D₂ f(x, yw) − D₂ f(x, y) − D₂ f(x, w)`, so `D₂ f(x, ·)` is additive, hence zero, and then
  `f − f(1)` is additive, hence zero. It is stated for every abelian group `K`, not only `F_p`.
- Steps 1 and 2 follow the paper's route: `D₃⊗D₃` is `D₃` in the first argument applied to
  `u ↦ D₃(h(u, ·))` (`D3D3_eq`); the degree-1 lemma in the first argument makes this function
  constant, so `D₃(h(u, ·) − h(1, ·)) ≡ 0`, and the degree-1 lemma in the second argument gives
  `h(u, v) − h(1, v) = h(u, 1) − h(1, 1)`. The paper's "injective on anchored functions" is
  `D3D3_injective` (and `anchored_eq_zero_of_D3D3`, its kernel form); separability
  (`sep_of_D3D3`) is the same statement without anchoring.
- The anchored form is stated for one function of two variables (the building block
  `h_{jℓ}(y_j, y_ℓ)`, with its unary parts and constant), not for a whole function of degree `≤ 2`
  on `G^m`.
- The stuck 4-set is the paper's configuration (`x₁, …, x₆` are `x 0, …, x 5`). The annihilator
  is written as a function on `G⁴` evaluated at `F_H(x)` for the four-constraint host. The paper
  says "non-zero"; besides `stuckPoly_ne_zero`, `stuckPoly_not_degOne` shows that under
  `Hom(G, K) = 0` it is genuinely of degree 2. Existence of a non-constant class function is
  shown for every non-trivial `G` and `K ≠ 0` (`exists_classFn`), so the remark holds "for every
  `G` and every `p`".
- Remark (not a formal statement about `E`, which is not defined here). In this configuration
  `(j, i)` and `(ℓ, κ)` share two variables (`stuckHost_inter`), so in the paper's terms they are
  2-cycles, hence exceptional pairs, and the four outputs lie in `E`. A host containing the
  configuration therefore has `k_H ≤ 3 < 4 ≤ |E|`: it also violates `|E| ≤ k_H`. What the remark
  shows is that the stuck 4-set carries a degree-2 annihilator and must be excluded; it does not
  by itself separate the hypothesis `k_H ≥ 4` from `|E| ≤ k_H` in Theorem 3.2″.
- Not formalised: the host-level argument of Theorem 3.2″ (components of `Q ∘ F_H`, the competing
  configurations, exceptional pairs, the residue step through Lemma 2.1), random hosts, the
  planted instances and KD's computations.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace DegreeTwoLocal

open GadgetCurriculum

/-! ## The alternating sums -/

section Operators

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- `D₂ f (x, y) = f(xy) − f(x) − f(y) + f(1)`. -/
def D2 (f : G → K) (x y : G) : K := f (x * y) - f x - f y + f 1

/-- `D₃ f (x, y, w)` : the 8-term alternating sum of `f(xyw)` over resetting variables to `1`. -/
def D3 (f : G → K) (x y w : G) : K :=
  f (x * y * w) - f (x * y) - f (x * w) - f (y * w) + f x + f y + f w - f 1

/-- The sign `(−1)^{#reset}` of a reset pattern `s` (`s i = false` : the variable `i` is
reset). -/
def sgn {n : ℕ} (s : Fin n → Bool) : ℤ := ∏ i, if s i then 1 else -1

/-- `sgn s = (−1)^{#reset}`. -/
theorem sgn_eq {n : ℕ} (s : Fin n → Bool) :
    sgn s = (-1) ^ (Finset.univ.filter fun i => s i = false).card := by
  simp [sgn, Finset.prod_ite]

/-- The variables `x`, with each `i` such that `s i = false` reset to `1`. -/
def reset {n : ℕ} (s : Fin n → Bool) (x : Fin n → G) : Fin n → G :=
  fun i => if s i then x i else 1

/-- `(D₂⊗D₂) h (x₀, x₁, x₂, x₃)` : the 16-term alternating sum of `h(x₀x₁, x₂x₃)` over the sets
of variables reset to `1`. -/
def D2D2 (h : G → G → K) (x : Fin 4 → G) : K :=
  ∑ s : Fin 4 → Bool, sgn s • h (reset s x 0 * reset s x 1) (reset s x 2 * reset s x 3)

/-- `(D₃⊗D₃) h (x₀, …, x₅)` : the 64-term alternating sum of `h(x₀x₁x₂, x₃x₄x₅)` over the sets
of variables reset to `1`. -/
def D3D3 (h : G → G → K) (x : Fin 6 → G) : K :=
  ∑ s : Fin 6 → Bool, sgn s •
    h (reset s x 0 * reset s x 1 * reset s x 2) (reset s x 3 * reset s x 4 * reset s x 5)

/-- `h` is separable: `h u v = α u + β v`. -/
def Separable (h : G → G → K) : Prop := ∃ α β : G → K, ∀ u v, h u v = α u + β v

/-- `h` is anchored: `h(1, ·) = 0` and `h(·, 1) = 0`. -/
def Anchored (h : G → G → K) : Prop := (∀ v, h 1 v = 0) ∧ ∀ u, h u 1 = 0

/-- A sum over reset patterns of `n + 1` variables, split on the first variable. -/
theorem sum_pi_bool {n : ℕ} (F : (Fin (n + 1) → Bool) → K) :
    ∑ s, F s = ∑ s : Fin n → Bool, (F (Matrix.vecCons true s) + F (Matrix.vecCons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  rfl

/-- The only reset pattern of no variable. -/
theorem sum_pi_bool_zero (F : (Fin 0 → Bool) → K) : ∑ s, F s = F ![] := by
  rw [Fintype.sum_unique]
  congr 1

/-- `D₂⊗D₂` is `D₂` in the first argument of `D₂` in the second argument. -/
theorem D2D2_eq (h : G → G → K) (x : Fin 4 → G) :
    D2D2 h x = D2 (fun u => D2 (h u) (x 2) (x 3)) (x 0) (x 1) := by
  simp only [D2D2, sum_pi_bool, sum_pi_bool_zero, Finset.sum_add_distrib]
  simp [sgn, reset, Fin.prod_univ_succ, D2]
  abel

/-- `D₃⊗D₃` is `D₃` in the first argument of `D₃` in the second argument. -/
theorem D3D3_eq (h : G → G → K) (x : Fin 6 → G) :
    D3D3 h x = D3 (fun u => D3 (h u) (x 3) (x 4) (x 5)) (x 0) (x 1) (x 2) := by
  simp only [D3D3, sum_pi_bool, sum_pi_bool_zero, Finset.sum_add_distrib]
  simp [sgn, reset, Fin.prod_univ_succ, D3]
  abel

/-- `D₂⊗D₂` is also `D₂` in the second argument of `D₂` in the first argument. -/
theorem D2D2_eq' (h : G → G → K) (x : Fin 4 → G) :
    D2D2 h x = D2 (fun v => D2 (fun u => h u v) (x 0) (x 1)) (x 2) (x 3) := by
  simp only [D2D2, sum_pi_bool, sum_pi_bool_zero, Finset.sum_add_distrib]
  simp [sgn, reset, Fin.prod_univ_succ, D2]
  abel

/-- `D₃⊗D₃` is also `D₃` in the second argument of `D₃` in the first argument. -/
theorem D3D3_eq' (h : G → G → K) (x : Fin 6 → G) :
    D3D3 h x = D3 (fun v => D3 (fun u => h u v) (x 0) (x 1) (x 2)) (x 3) (x 4) (x 5) := by
  simp only [D3D3, sum_pi_bool, sum_pi_bool_zero, Finset.sum_add_distrib]
  simp [sgn, reset, Fin.prod_univ_succ, D3]
  abel

/-- `D₂` is additive in `f`. -/
theorem D2_sub (f g : G → K) (x y : G) :
    D2 (fun v => f v - g v) x y = D2 f x y - D2 g x y := by
  simp only [D2]
  abel

/-- `D₃` is additive in `f`. -/
theorem D3_sub (f g : G → K) (x y w : G) :
    D3 (fun v => f v - g v) x y w = D3 f x y w - D3 g x y w := by
  simp only [D3]
  abel

/-- `D₂⊗D₂` is additive in `h`. -/
theorem D2D2_sub (h h' : G → G → K) (x : Fin 4 → G) :
    D2D2 (fun u v => h u v - h' u v) x = D2D2 h x - D2D2 h' x := by
  simp only [D2D2, smul_sub, Finset.sum_sub_distrib]

/-- `D₃⊗D₃` is additive in `h`. -/
theorem D3D3_sub (h h' : G → G → K) (x : Fin 6 → G) :
    D3D3 (fun u v => h u v - h' u v) x = D3D3 h x - D3D3 h' x := by
  simp only [D3D3, smul_sub, Finset.sum_sub_distrib]

end Operators

/-! ## Degree 1: `ker D₂ = ker D₃ = constants` -/

section DegreeOne

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- Under `NoHom G K`, every map `χ : G → K` with `χ (x * y) = χ x + χ y` vanishes, for every
abelian group `K` (`GadgetCurriculum.NoHom.eq_zero` is the case of a field). -/
theorem eq_zero_of_noHom (hG : NoHom G K) {χ : G → K} (hχ : ∀ x y, χ (x * y) = χ x + χ y)
    (g : G) : χ g = 0 := by
  have h := congrArg (fun f : G →* Multiplicative K => Multiplicative.toAdd (f g))
    (hG (MonoidHom.mk' (fun g => Multiplicative.ofAdd (χ g)) (fun x y => by rw [hχ]; rfl)))
  simpa using h

/-- **`ker D₂ = constants`.** Under `NoHom G K`, `D₂ f ≡ 0` forces `f` to be constant
(`f − f(1)` is additive). -/
theorem const_of_D2 (hG : NoHom G K) {f : G → K} (hf : ∀ x y, D2 f x y = 0) (g : G) :
    f g = f 1 := by
  have := eq_zero_of_noHom hG (χ := fun g => f g - f 1) (fun x y => by
    have e := hf x y
    simp only [D2] at e
    linear_combination (norm := abel) e) g
  exact sub_eq_zero.1 this

/-- `D₃ f (x, y, w) = D₂ f (x, yw) − D₂ f (x, y) − D₂ f (x, w)`. -/
theorem D3_eq_D2 (f : G → K) (x y w : G) :
    D3 f x y w = D2 f x (y * w) - D2 f x y - D2 f x w := by
  simp only [D3, D2, mul_assoc]
  abel

/-- **`ker D₃ = constants`** (Lemma 3.2(a)). Under `NoHom G K`, `D₃ f ≡ 0` forces `f` to be
constant: `D₂ f (x, ·)` is additive, hence zero, so `D₂ f ≡ 0`. -/
theorem const_of_D3 (hG : NoHom G K) {f : G → K} (hf : ∀ x y w, D3 f x y w = 0) (g : G) :
    f g = f 1 := by
  refine const_of_D2 hG (fun x y => eq_zero_of_noHom hG (χ := D2 f x) (fun y w => ?_) y) g
  have e := hf x y w
  rw [D3_eq_D2] at e
  linear_combination (norm := abel) e

end DegreeOne

/-! ## Step 0: the anchored form -/

section Anchor

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- The anchored part `h(u, v) − h(u, 1) − h(1, v) + h(1, 1)` of `h`. -/
def anchor (h : G → G → K) (u v : G) : K := h u v - h u 1 - h 1 v + h 1 1

/-- `anchor h` is anchored. -/
theorem anchored_anchor (h : G → G → K) : Anchored (anchor h) := by
  refine ⟨fun v => ?_, fun u => ?_⟩ <;>
  · simp only [anchor]
    abel

/-- **Step 0, existence.** `h(u, v) = c + α(u) + β(v) + h₀(u, v)` with `α(1) = β(1) = 0` and `h₀`
anchored. -/
theorem exists_decomp (h : G → G → K) :
    ∃ (c : K) (α β : G → K) (h₀ : G → G → K), α 1 = 0 ∧ β 1 = 0 ∧ Anchored h₀ ∧
      ∀ u v, h u v = c + α u + β v + h₀ u v :=
  ⟨h 1 1, fun u => h u 1 - h 1 1, fun v => h 1 v - h 1 1, anchor h, sub_self _, sub_self _,
    anchored_anchor h, fun u v => by simp only [anchor]; abel⟩

/-- **Step 0, the components.** In every decomposition `h(u, v) = c + α(u) + β(v) + h₀(u, v)`
with `α(1) = β(1) = 0` and `h₀` anchored, `c = h(1, 1)`, `α(u) = h(u, 1) − h(1, 1)`,
`β(v) = h(1, v) − h(1, 1)` and `h₀ = anchor h`. -/
theorem decomp_eq {h : G → G → K} {c : K} {α β : G → K} {h₀ : G → G → K} (hα : α 1 = 0)
    (hβ : β 1 = 0) (ha : Anchored h₀) (hh : ∀ u v, h u v = c + α u + β v + h₀ u v) :
    c = h 1 1 ∧ (∀ u, α u = h u 1 - h 1 1) ∧ (∀ v, β v = h 1 v - h 1 1) ∧ h₀ = anchor h := by
  have ec : c = h 1 1 := by
    linear_combination (norm := abel) -hh 1 1 - hα - hβ - ha.1 1
  have eα : ∀ u, α u = h u 1 - h 1 1 := fun u => by
    linear_combination (norm := abel) -hh u 1 - hβ - ha.2 u - ec
  have eβ : ∀ v, β v = h 1 v - h 1 1 := fun v => by
    linear_combination (norm := abel) -hh 1 v - hα - ha.1 v - ec
  refine ⟨ec, eα, eβ, funext fun u => funext fun v => ?_⟩
  show h₀ u v = h u v - h u 1 - h 1 v + h 1 1
  linear_combination (norm := abel) -hh u v - eα u - eβ v - ec

/-- **Step 0** (anchored form). Every `h : G → G → K` decomposes uniquely as
`h(u, v) = c + α(u) + β(v) + h₀(u, v)` with `α(1) = β(1) = 0` and `h₀` anchored. -/
theorem existsUnique_decomp (h : G → G → K) :
    ∃! p : K × (G → K) × (G → K) × (G → G → K), p.2.1 1 = 0 ∧ p.2.2.1 1 = 0 ∧
      Anchored p.2.2.2 ∧ ∀ u v, h u v = p.1 + p.2.1 u + p.2.2.1 v + p.2.2.2 u v := by
  obtain ⟨c, α, β, h₀, hα, hβ, ha, hh⟩ := exists_decomp h
  refine ⟨(c, α, β, h₀), ⟨hα, hβ, ha, hh⟩, ?_⟩
  rintro ⟨c', α', β', h₀'⟩ ⟨hα', hβ', ha', hh'⟩
  obtain ⟨e1, e2, e3, e4⟩ := decomp_eq hα hβ ha hh
  obtain ⟨e1', e2', e3', e4'⟩ := decomp_eq hα' hβ' ha' hh'
  simp only [Prod.mk.injEq]
  exact ⟨e1'.trans e1.symm, funext fun u => (e2' u).trans (e2 u).symm,
    funext fun v => (e3' v).trans (e3 v).symm, e4'.trans e4.symm⟩

/-- Separable functions are killed by `D₃⊗D₃`. -/
theorem D3D3_of_sep {h : G → G → K} (hs : Separable h) (x : Fin 6 → G) : D3D3 h x = 0 := by
  obtain ⟨α, β, hs⟩ := hs
  rw [D3D3_eq]
  simp only [D3, hs]
  abel

/-- Separable functions are killed by `D₂⊗D₂`. -/
theorem D2D2_of_sep {h : G → G → K} (hs : Separable h) (x : Fin 4 → G) : D2D2 h x = 0 := by
  obtain ⟨α, β, hs⟩ := hs
  rw [D2D2_eq]
  simp only [D2, hs]
  abel

/-- `h − anchor h` is separable. -/
theorem anchor_eq (h : G → G → K) :
    anchor h = fun u v => h u v - (h u 1 + (h 1 v - h 1 1)) := by
  funext u v
  simp only [anchor]
  abel

/-- `D₃⊗D₃` only sees the anchored part. -/
theorem D3D3_anchor (h : G → G → K) (x : Fin 6 → G) : D3D3 (anchor h) x = D3D3 h x := by
  rw [anchor_eq, D3D3_sub, D3D3_of_sep ⟨fun u => h u 1, fun v => h 1 v - h 1 1, fun _ _ => rfl⟩,
    sub_zero]

/-- `D₂⊗D₂` only sees the anchored part. -/
theorem D2D2_anchor (h : G → G → K) (x : Fin 4 → G) : D2D2 (anchor h) x = D2D2 h x := by
  rw [anchor_eq, D2D2_sub, D2D2_of_sep ⟨fun u => h u 1, fun v => h 1 v - h 1 1, fun _ _ => rfl⟩,
    sub_zero]

end Anchor

/-! ## Steps 1 and 2: `D₃⊗D₃` and `D₂⊗D₂` on anchored functions -/

section DegreeTwo

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- Under `NoHom G K`, `(D₃⊗D₃) h ≡ 0` gives `h(u, v) = h(u, 1) + h(1, v) − h(1, 1)`. -/
theorem eq_of_D3D3 (hG : NoHom G K) {h : G → G → K} (hD : ∀ x, D3D3 h x = 0) (u v : G) :
    h u v = h u 1 + h 1 v - h 1 1 := by
  -- `u ↦ D₃(h(u, ·))(a, b, c)` has `D₃ ≡ 0`, hence is constant
  have h1 : ∀ a b c u, D3 (h u) a b c = D3 (h 1) a b c := fun a b c =>
    const_of_D3 hG (f := fun u => D3 (h u) a b c) fun x y w => by
      simpa [D3D3_eq] using hD ![x, y, w, a, b, c]
  -- so `v ↦ h(u, v) − h(1, v)` has `D₃ ≡ 0`, hence is constant
  have h2 := const_of_D3 hG (f := fun v => h u v - h 1 v) fun a b c => by
    have e := D3_sub (h u) (h 1) a b c
    rw [h1 a b c u, sub_self] at e
    exact e
  have e : h u v - h 1 v = h u 1 - h 1 1 := h2 v
  linear_combination (norm := abel) e

/-- **Step 1** (separable form). Under `NoHom G K`, `(D₃⊗D₃) h ≡ 0` implies that `h` is
separable. -/
theorem sep_of_D3D3 (hG : NoHom G K) {h : G → G → K} (hD : ∀ x, D3D3 h x = 0) :
    Separable h := by
  refine ⟨fun u => h u 1 - h 1 1, h 1, fun u v => ?_⟩
  show h u v = h u 1 - h 1 1 + h 1 v
  linear_combination (norm := abel) eq_of_D3D3 hG hD u v

/-- Under `NoHom G K`, `(D₃⊗D₃) h ≡ 0` iff `h` is separable. -/
theorem D3D3_eq_zero_iff (hG : NoHom G K) {h : G → G → K} :
    (∀ x, D3D3 h x = 0) ↔ Separable h :=
  ⟨sep_of_D3D3 hG, fun hs => D3D3_of_sep hs⟩

/-- **Step 1** (anchored form). Under `NoHom G K`, an anchored `h` with `(D₃⊗D₃) h ≡ 0` is
zero. -/
theorem anchored_eq_zero_of_D3D3 (hG : NoHom G K) {h : G → G → K} (ha : Anchored h)
    (hD : ∀ x, D3D3 h x = 0) : h = 0 := by
  funext u v
  rw [Pi.zero_apply, Pi.zero_apply, eq_of_D3D3 hG hD u v, ha.1, ha.2, ha.1]
  abel

/-- **Step 1.** Under `NoHom G K`, `D₃⊗D₃` is injective on anchored functions. -/
theorem D3D3_injective (hG : NoHom G K) {h h' : G → G → K} (ha : Anchored h)
    (ha' : Anchored h') (hD : ∀ x, D3D3 h x = D3D3 h' x) : h = h' := by
  have h0 := anchored_eq_zero_of_D3D3 hG (h := fun u v => h u v - h' u v)
    ⟨fun v => by simp only [ha.1, ha'.1, sub_zero], fun u => by simp only [ha.2, ha'.2, sub_zero]⟩
    (fun x => by rw [D3D3_sub, hD, sub_self])
  funext u v
  exact sub_eq_zero.1 (congrFun (congrFun h0 u) v)

/-- Under `NoHom G K`, `(D₂⊗D₂) h ≡ 0` gives `h(u, v) = h(u, 1) + h(1, v) − h(1, 1)`. -/
theorem eq_of_D2D2 (hG : NoHom G K) {h : G → G → K} (hD : ∀ x, D2D2 h x = 0) (u v : G) :
    h u v = h u 1 + h 1 v - h 1 1 := by
  -- `u ↦ D₂(h(u, ·))(a, b)` has `D₂ ≡ 0`, hence is constant
  have h1 : ∀ a b u, D2 (h u) a b = D2 (h 1) a b := fun a b =>
    const_of_D2 hG (f := fun u => D2 (h u) a b) fun x y => by
      simpa [D2D2_eq] using hD ![x, y, a, b]
  -- so `v ↦ h(u, v) − h(1, v)` has `D₂ ≡ 0`, hence is constant
  have h2 := const_of_D2 hG (f := fun v => h u v - h 1 v) fun a b => by
    have e := D2_sub (h u) (h 1) a b
    rw [h1 a b u, sub_self] at e
    exact e
  have e : h u v - h 1 v = h u 1 - h 1 1 := h2 v
  linear_combination (norm := abel) e

/-- **Step 2** (separable form). Under `NoHom G K`, `(D₂⊗D₂) h ≡ 0` implies that `h` is
separable. -/
theorem sep_of_D2D2 (hG : NoHom G K) {h : G → G → K} (hD : ∀ x, D2D2 h x = 0) :
    Separable h := by
  refine ⟨fun u => h u 1 - h 1 1, h 1, fun u v => ?_⟩
  show h u v = h u 1 - h 1 1 + h 1 v
  linear_combination (norm := abel) eq_of_D2D2 hG hD u v

/-- Under `NoHom G K`, `(D₂⊗D₂) h ≡ 0` iff `h` is separable. -/
theorem D2D2_eq_zero_iff (hG : NoHom G K) {h : G → G → K} :
    (∀ x, D2D2 h x = 0) ↔ Separable h :=
  ⟨sep_of_D2D2 hG, fun hs => D2D2_of_sep hs⟩

/-- **Step 2** (anchored form). Under `NoHom G K`, an anchored `h` with `(D₂⊗D₂) h ≡ 0` is
zero. -/
theorem anchored_eq_zero_of_D2D2 (hG : NoHom G K) {h : G → G → K} (ha : Anchored h)
    (hD : ∀ x, D2D2 h x = 0) : h = 0 := by
  funext u v
  rw [Pi.zero_apply, Pi.zero_apply, eq_of_D2D2 hG hD u v, ha.1, ha.2, ha.1]
  abel

/-- **Step 2.** Under `NoHom G K`, `D₂⊗D₂` is injective on anchored functions. -/
theorem D2D2_injective (hG : NoHom G K) {h h' : G → G → K} (ha : Anchored h)
    (ha' : Anchored h') (hD : ∀ x, D2D2 h x = D2D2 h' x) : h = h' := by
  have h0 := anchored_eq_zero_of_D2D2 hG (h := fun u v => h u v - h' u v)
    ⟨fun v => by simp only [ha.1, ha'.1, sub_zero], fun u => by simp only [ha.2, ha'.2, sub_zero]⟩
    (fun x => by rw [D2D2_sub, hD, sub_self])
  funext u v
  exact sub_eq_zero.1 (congrFun (congrFun h0 u) v)

end DegreeTwo

/-! ## The stuck 4-set (KD's remark: it must be excluded) -/

section Stuck

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- `κ` is a class function: `κ(g x g⁻¹) = κ(x)`. -/
def IsClassFn (κ : G → K) : Prop := ∀ g x, κ (g * x * g⁻¹) = κ x

/-- The stuck 4-set as a host on six variables: `j = (x₀, x₁, x₂)`, `ℓ = (x₃, x₄, x₅)`,
`i = (x₀, x₁, x₃)`, `κ = (x₂, x₄, x₅)` (outputs `0, 1, 2, 3`). -/
def stuckHost : Fin 4 → Fin 3 → Fin 6 := ![![0, 1, 2], ![3, 4, 5], ![0, 1, 3], ![2, 4, 5]]

/-- The stuck host is simple. -/
theorem simple_stuckHost : HostMap.Simple stuckHost := by
  refine ⟨by decide, fun j j' h => ?_⟩
  have key : ∀ j j' : Fin 4,
      (∀ v : Fin 6, (∃ r, stuckHost j r = v) ↔ ∃ r, stuckHost j' r = v) → j = j' := by
    decide
  exact key j j' fun v => Set.ext_iff.1 h v

/-- Every variable lies in exactly two constraints of the stuck host: no variable is private, so
the four constraints form a stuck set and `k_H ≤ 3`. -/
theorem stuckHost_card (v : Fin 6) :
    (Finset.univ.filter fun j : Fin 4 => ∃ r, stuckHost j r = v).card = 2 := by
  revert v
  decide

/-- `j, i` share `x₀, x₁` and `ℓ, κ` share `x₄, x₅`: the stuck 4-set contains two 2-cycles. -/
theorem stuckHost_inter :
    Finset.univ.image (stuckHost 0) ∩ Finset.univ.image (stuckHost 2) = {0, 1} ∧
      Finset.univ.image (stuckHost 1) ∩ Finset.univ.image (stuckHost 3) = {4, 5} := by
  decide

/-- The four outputs of the stuck host. -/
theorem hostMap_stuckHost (x : Fin 6 → G) :
    HostMap.hostMap stuckHost x =
      ![x 0 * x 1 * x 2, x 3 * x 4 * x 5, x 0 * x 1 * x 3, x 2 * x 4 * x 5] := by
  funext j
  fin_cases j <;> rfl

/-- `y_i⁻¹ y_j = x₃⁻¹ x₂` and `y_κ y_ℓ⁻¹ = x₂ x₃⁻¹` are conjugate (by `x₃`). -/
theorem isConj_stuck (x : Fin 6 → G) :
    IsConj ((x 0 * x 1 * x 3)⁻¹ * (x 0 * x 1 * x 2)) (x 2 * x 4 * x 5 * (x 3 * x 4 * x 5)⁻¹) :=
  isConj_iff.2 ⟨x 3, by group⟩

/-- **The stuck identity** (KD). For every class function `κ̂` and every `x : Fin 6 → G`,
`κ̂(y_i⁻¹ y_j) − κ̂(y_κ y_ℓ⁻¹) = 0`, where `y_j = x₀x₁x₂`, `y_ℓ = x₃x₄x₅`, `y_i = x₀x₁x₃` and
`y_κ = x₂x₄x₅`. -/
theorem stuck_identity {κ : G → K} (hκ : IsClassFn κ) (x : Fin 6 → G) :
    κ ((x 0 * x 1 * x 3)⁻¹ * (x 0 * x 1 * x 2)) - κ (x 2 * x 4 * x 5 * (x 3 * x 4 * x 5)⁻¹) =
      0 := by
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_stuck x)
  rw [← hc, hκ, sub_self]

/-- The annihilator `κ̂(y_i⁻¹ y_j) − κ̂(y_κ y_ℓ⁻¹)` as a function of degree `≤ 2` on `G⁴`
(`y = (y_j, y_ℓ, y_i, y_κ)`). -/
def stuckPoly (κ : G → K) (y : Fin 4 → G) : K := κ ((y 2)⁻¹ * y 0) - κ (y 3 * (y 1)⁻¹)

/-- **`stuckPoly κ̂` vanishes on `Im F_H`** for the stuck host, for every class function `κ̂`. -/
theorem stuckPoly_hostMap {κ : G → K} (hκ : IsClassFn κ) (x : Fin 6 → G) :
    stuckPoly κ (HostMap.hostMap stuckHost x) = 0 := by
  rw [hostMap_stuckHost]
  exact stuck_identity hκ x

/-- If `κ̂` is not constant, `stuckPoly κ̂` is not the zero function. -/
theorem stuckPoly_ne_zero {κ : G → K} (hκ : ∃ g, κ g ≠ κ 1) : ∃ y, stuckPoly κ y ≠ 0 := by
  obtain ⟨g, hg⟩ := hκ
  refine ⟨![g, 1, 1, 1], ?_⟩
  simpa [stuckPoly, sub_eq_zero] using hg

/-- Under `NoHom G K`, if `κ̂` is not constant, `stuckPoly κ̂` is not of degree `≤ 1`: it is not
of the form `c + ∑_r φ_r(y_r)`. -/
theorem stuckPoly_not_degOne (hG : NoHom G K) {κ : G → K} (hκ : ∃ g, κ g ≠ κ 1) :
    ¬ ∃ (c : K) (φ : Fin 4 → G → K), ∀ y, stuckPoly κ y = c + ∑ r, φ r (y r) := by
  rintro ⟨c, φ, hφ⟩
  obtain ⟨g, hg⟩ := hκ
  -- on `y = (a, 1, b, 1)`: `κ̂(b⁻¹ a) − κ̂(1) = c + φ₀(a) + φ₁(1) + φ₂(b) + φ₃(1)`
  have E : ∀ a b, κ (b⁻¹ * a) - κ 1 = c + φ 0 a + φ 1 1 + φ 2 b + φ 3 1 := fun a b => by
    have e := hφ ![a, 1, b, 1]
    simp only [stuckPoly, Fin.sum_univ_four] at e
    simpa [add_assoc] using e
  -- so `κ̂ − κ̂(1)` is additive, hence zero
  apply hg
  have := eq_zero_of_noHom hG (χ := fun g => κ g - κ 1) (fun x y => by
    have e1 := E y x⁻¹
    have e2 := E y 1
    have e3 := E 1 x⁻¹
    have e4 := E 1 1
    simp only [inv_inv, inv_one, one_mul, mul_one, sub_self] at e1 e2 e3 e4
    linear_combination (norm := abel) e1 - e2 - e3 + e4) g
  exact sub_eq_zero.1 this

/-- On a non-trivial group, `x ↦ [x = 1] • a` is a non-constant class function for `a ≠ 0`. -/
theorem exists_classFn [Nontrivial G] {a : K} (ha : a ≠ 0) :
    ∃ κ : G → K, IsClassFn κ ∧ ∃ g, κ g ≠ κ 1 := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine ⟨fun x => if x = 1 then a else 0, fun g x => ?_, g, ?_⟩
  · simp only [conj_eq_one_iff]
  · simp [hg, ha.symm]

/-- **The stuck 4-set, for every group** (KD's remark: it must be excluded). For every non-trivial
group `G` and every abelian group `K ≠ 0`, some class function `κ̂` makes `stuckPoly κ̂`, a
non-zero function of degree `≤ 2`, vanish on `Im F_H` for the (simple) stuck host. -/
theorem exists_stuck_annihilator [Nontrivial G] {a : K} (ha : a ≠ 0) :
    ∃ κ : G → K, IsClassFn κ ∧ (∀ x, stuckPoly κ (HostMap.hostMap stuckHost x) = 0) ∧
      ∃ y, stuckPoly κ y ≠ 0 := by
  obtain ⟨κ, hκ, hne⟩ := exists_classFn (G := G) ha
  exact ⟨κ, hκ, stuckPoly_hostMap hκ, stuckPoly_ne_zero hne⟩

end Stuck

/-! ## `A₅` -/

section A5

variable {K : Type*} [AddCommGroup K]

/-- `A₅` is perfect, so `NoHom A₅ K` for every abelian group `K`. -/
theorem alternatingGroup_five_noHom : NoHom (alternatingGroup (Fin 5)) K :=
  noHom_of_perfect (commutator_alternatingGroup_eq_top (by simp))

/-- **Step 1 over `A₅`**, for every abelian group `K` (in particular `ZMod p` for every `p`). -/
theorem anchored_eq_zero_of_D3D3_alternatingGroup_five
    {h : alternatingGroup (Fin 5) → alternatingGroup (Fin 5) → K} (ha : Anchored h)
    (hD : ∀ x, D3D3 h x = 0) : h = 0 :=
  anchored_eq_zero_of_D3D3 alternatingGroup_five_noHom ha hD

/-- **Step 2 over `A₅`**, for every abelian group `K` (in particular `ZMod p` for every `p`). -/
theorem anchored_eq_zero_of_D2D2_alternatingGroup_five
    {h : alternatingGroup (Fin 5) → alternatingGroup (Fin 5) → K} (ha : Anchored h)
    (hD : ∀ x, D2D2 h x = 0) : h = 0 :=
  anchored_eq_zero_of_D2D2 alternatingGroup_five_noHom ha hD

/-- **The stuck 4-set over `A₅`.** For every abelian group `K ≠ 0`, some class function `κ̂`
makes `stuckPoly κ̂` vanish on `Im F_H` for the stuck host, and `stuckPoly κ̂` is not of
degree `≤ 1`. -/
theorem stuck_alternatingGroup_five {a : K} (ha : a ≠ 0) :
    ∃ κ : alternatingGroup (Fin 5) → K, IsClassFn κ ∧
      (∀ x, stuckPoly κ (HostMap.hostMap stuckHost x) = 0) ∧
      ¬ ∃ (c : K) (φ : Fin 4 → alternatingGroup (Fin 5) → K),
        ∀ y, stuckPoly κ y = c + ∑ r, φ r (y r) := by
  obtain ⟨κ, hκ, hne⟩ := exists_classFn (G := alternatingGroup (Fin 5)) ha
  exact ⟨κ, hκ, stuckPoly_hostMap hκ, stuckPoly_not_degOne alternatingGroup_five_noHom hne⟩

/-- **The stuck 4-set over `A₅` and `F_p`.** For every prime `p`, every degree-1 polynomial
`c + ∑_j φ_j(y_j)` vanishing on `Im F_H` for the stuck host has all `φ_j` constant, but some
function of degree `≤ 2` that is not of degree `≤ 1` vanishes on `Im F_H`. -/
theorem stuck_alternatingGroup_five_zmod (p : ℕ) [Fact p.Prime] :
    (∀ (c : ZMod p) (φ : Fin 4 → alternatingGroup (Fin 5) → ZMod p),
      (∀ x, c + ∑ j, φ j (HostMap.hostMap stuckHost x j) = 0) → ∀ j g, φ j g = φ j 1) ∧
    ∃ κ : alternatingGroup (Fin 5) → ZMod p, IsClassFn κ ∧
      (∀ x, stuckPoly κ (HostMap.hostMap stuckHost x) = 0) ∧
      ¬ ∃ (c : ZMod p) (φ : Fin 4 → alternatingGroup (Fin 5) → ZMod p),
        ∀ y, stuckPoly κ y = c + ∑ r, φ r (y r) :=
  ⟨fun _ _ hP j g => HostMap.degOne_const_alternatingGroup_five simple_stuckHost hP j g,
    stuck_alternatingGroup_five one_ne_zero⟩

end A5

end DegreeTwoLocal

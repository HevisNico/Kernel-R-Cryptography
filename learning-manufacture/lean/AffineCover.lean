import HostMap
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Order.Chebyshev

/-! # Affine covers of `Im F_H`: the Fourier step, covering and compression

Context. HOST-MAP §3.2′ (the refereed degree-1 small-bias result, referee R12) bounds the bias of
the host map `F_H = hostMap W : G^n → G^m` of `HostMap.lean` against degree-1 characters: for
every `g : Fin m → G → F_p`, the character `χ_g(y) = ω^{∑_j g_j(y_j)}`, `ω = exp(2πi/p)`,
satisfies `|E_μ χ_g − E_ν χ_g| ≤ η`, where `μ` is the law of `F_H(z)` for `z` uniform on `G^n`
and `ν` is uniform on `G^m`. This file, by collaborator LB, formalises what the paper derives
from that bound: Lemma 3.2′(d) (every system is fooled), Corollary 3.2′(ii) (covering) and
Corollary 3.2′(iv) (compression). The bias bound is a hypothesis throughout (`hbias` for general
weights, `CharFooled` for `F_H`); it is never proved or postulated here.

Setting. Weights are functions `μ : Y → ℝ` on a finite type `Y`; `E μ f = ∑_y μ(y) f(y)` for
`f : Y → ℂ`, and `mass μ T = ∑_{y ∈ T} μ(y)` for `T : Set Y`. `law F` is the law of `F(z)` for
`z` uniform on a finite `Ω` (`law F y = |F⁻¹(y)| / |Ω|`) and `unif Y` the uniform weights.
`omega p = exp(2πi/p)` and `chi g y = ω^{(∑_j g_j(y_j)).val}`. A system is
`system h a = {y | ∀ i < t, ∑_j h_{i,j}(y_j) = a_i}` with `h : Fin t → Fin m → G → ZMod p`
(an affine subspace in one-hot form), and `IsSystem p S` says that `S` is a system for some `t`.
`forms h b y = (∑_j h_{i,j}(y_j) + b_i)_{i < r}` are one-hot affine forms, and
`fourier g c = p^{−r} ∑_x g(x) ω^{−⟨c, x⟩}` is the Fourier coefficient of `g : (ZMod p)^r → ℂ`.

Main statements
1. Fourier step (Lemma 3.2′(d)). `indicator_system` :
   `1_T(y) = p^{−t} ∑_{c ∈ F_p^t} ω^{∑_i c_i (L_i(y) − a_i)}`, `L_i(y) = ∑_j h_{i,j}(y_j)`;
   `omega_pow_term` : each term is `ω^{−⟨c, a⟩} χ_{g_c}(y)` with `g_{c,j} = ∑_i c_i h_{i,j}`, and
   `norm_omega_pow` : the constant has modulus `1` (total absolute weight `p^{−t} p^t = 1`).
   **`abs_mass_system_sub_le`** : if `‖E_μ χ_g − E_ν χ_g‖ ≤ η` for every `g`, then
   `|μ(T) − ν(T)| ≤ η` for every system `T` (`IsSystem.abs_mass_sub_le`).
2. Covering, abstractly (Corollary 3.2′(ii)). For weights on a finite type and sets
   `T_1, …, T_q` with `|μ(T_ℓ) − ν(T_ℓ)| ≤ η`:
   - `one_sub_le_mul_of_cover` : if `μ ≥ 0`, `μ(⋃ T_ℓ) ≥ 1 − ε` and every `ν(T_ℓ) ≤ δ`, then
     `1 − ε ≤ q (δ + η)`;
   - `mass_iUnion_le_of_null` : if `ν ≥ 0` and every `μ(T_ℓ) = 0`, then `ν(⋃ T_ℓ) ≤ q η`;
   - `abs_mass_iUnion_sub_le` : if the `η`-fooled family `F` is closed under pairwise
     intersection and every `T_ℓ ∈ F`, then `|μ(⋃ T_ℓ) − ν(⋃ T_ℓ)| ≤ (2^q − 1) η`
     (`abs_mass_biUnion_sub_le`, by induction: `e(q) ≤ 2 e(q − 1) + η`).
   Systems are closed under intersection (`system_inter_system`, `IsSystem.inter`), hence
   `abs_mass_iUnion_system_sub_le` : every union of `q` systems is `(2^q − 1) η`-fooled.
3. Covering the image of a map. For `F : Ω → G^m`, `μ = law F`, `ν = unif`:
   `one_le_mul_of_cover_range` : `q` systems contained in `Im F` and covering it satisfy
   `1 ≤ q (|Ω| / |G|^m + η)` (each has `ν`-mass `≤ |Im F| / |G|^m ≤ |Ω| / |G|^m`,
   `mass_unif_le`); `one_sub_le_mul_of_cover_compl` : `q` systems disjoint from `Im F` and
   covering its complement satisfy `1 − |Ω| / |G|^m ≤ q η`.
4. Compression (Corollary 3.2′(iv)). `fourier_inversion`; `sum_norm_fourier_sq` (Parseval);
   `sum_norm_fourier_le` : `∑_c ‖ĝ(c)‖ ≤ p^{r/2}` if `‖g‖ ≤ 1` (Cauchy–Schwarz).
   `norm_E_comp_sub_le` : if `∑ μ = ∑ ν`, then `‖E_μ g(L) − E_ν g(L)‖ ≤ η ∑_{c ≠ 0} ‖ĝ(c)‖`;
   `norm_E_comp_sub_le_sqrt` : `≤ η p^{r/2}` if `‖g‖ ≤ 1`; `abs_sum_comp_sub_le` : the same for
   real `g` with `|g| ≤ 1`.
5. The host map. `CharFooled G p W η` : every character is `η`-fooled by `F_H`, written with the
   averages over `G^n` and `G^m` (`CharFooled.law` : the same with `law (hostMap W)` and `unif`).
   Under it: **`one_le_mul_of_host_cover`** : `q` systems, each contained in `Im F_H` and
   together covering it, satisfy `1 ≤ q (|G|^n / |G|^m + η)`, i.e. `le_card_of_host_cover` :
   `q ≥ 1 / (|G|^n / |G|^m + η)`; `one_sub_le_mul_of_host_cover_compl` (complement of `Im F_H`:
   `1 − |G|^n / |G|^m ≤ q η`); `abs_mass_host_system_sub_le` (one system, `η`);
   `abs_mass_host_iUnion_sub_le` (`q` systems, `(2^q − 1) η`); `abs_host_comp_sub_le` :
   `|E_z g(L(F_H(z))) − E_y g(L(y))| ≤ η p^{r/2}`.
6. Non-vacuity. `charFooled_two` : `CharFooled G p W 2` always holds, so the hypothesis is
   consistent (its content is a small `η`). `isSystem_singleton` : for `p ≥ 2` every point is a
   system; `exists_host_cover` : `Im F_H` is covered by `|G|^n` systems contained in it, so the
   hypotheses of `one_le_mul_of_host_cover` can be met.

Comparison with the paper
- These are Lemma 3.2′(d) and Corollary 3.2′(ii) and (iv) of HOST-MAP §3.2′, the refereed
  degree-1 small-bias result (referee R12). The bias bound itself (the small-bias lemma and the
  value of `η`) is a hypothesis here.
- `p` is any positive integer (`NeZero p`), not necessarily prime: orthogonality
  `∑_{c ∈ (ZMod p)^t} ω^{⟨c, k⟩} = p^t [k = 0]` (`sum_stdAddChar_dot`) holds for every `p`, via
  Mathlib's primitive character `ZMod.stdAddChar`, identified with `k ↦ ω^{k.val}` by
  `omega_pow_val`. Only `isSystem_singleton` and `exists_host_cover` need `p ≥ 2`.
- Weights need not be probability weights: (d) and the two-sided bound hold for all real weights,
  the first covering bound uses only `μ ≥ 0`, the second only `ν ≥ 0`, and compression only
  `∑ μ = ∑ ν` (it kills the term `c = 0`).
- In the application the systems are required to be contained in `Im F_H` and to cover it (a
  union equal to `Im F_H` is the special case). `|G|^{n−m}` is written `|G|^n / |G|^m`, a real
  quotient, so `n > m` is allowed. The complement bound is the second part of (ii) applied to
  `F_H` (a system disjoint from `Im F_H` has `μ`-mass `0`); the paper does not state it in this
  form.
- Compression: `g` is complex with `‖g‖ ≤ 1` (real `g` with `|g| ≤ 1` in `abs_sum_comp_sub_le`
  and `abs_host_comp_sub_le`), the forms are affine (`∑_j h_{i,j}(y_j) + b_i`), and `p^{r/2}` is
  written `√(p^r)`.
- A system is a conjunction of one-hot affine equations. That these are exactly the affine
  subspaces of `F_p^{m × G}` met with the one-hot vectors (a linear form of the one-hot encoding
  is `∑_j h_j(y_j)`) is not formalised.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only. The
small-bias bound is a hypothesis (`hbias`, `CharFooled`), never postulated.
-/

namespace AffineCover

open Finset HostMap ComplexConjugate
open scoped Real

/-! ## Part A. Weights, expectations and masses -/

section Weights

variable {Y : Type*} [Fintype Y]

/-- Expectation `E_μ f = ∑_y μ(y) f(y)` of `f : Y → ℂ` under a weight function `μ : Y → ℝ`. -/
noncomputable def E (μ : Y → ℝ) (f : Y → ℂ) : ℂ := ∑ y, (μ y : ℂ) * f y

/-- Mass `μ(T) = ∑_{y ∈ T} μ(y)` of a set `T ⊆ Y` under a weight function `μ`. -/
noncomputable def mass (μ : Y → ℝ) (T : Set Y) : ℝ := ∑ y, T.indicator μ y

theorem mass_empty (μ : Y → ℝ) : mass μ ∅ = 0 := by simp [mass]

theorem mass_univ (μ : Y → ℝ) : mass μ Set.univ = ∑ y, μ y := by simp [mass]

/-- `μ(T) = E_μ 1_T`. -/
theorem ofReal_mass (μ : Y → ℝ) (T : Set Y) : (mass μ T : ℂ) = E μ (T.indicator 1) := by
  rw [mass, E]
  push_cast
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ T
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

/-- Inclusion–exclusion for two sets: `μ(S ∪ T) + μ(S ∩ T) = μ(S) + μ(T)`. -/
theorem mass_union_add_inter (μ : Y → ℝ) (S T : Set Y) :
    mass μ (S ∪ T) + mass μ (S ∩ T) = mass μ S + mass μ T := by
  simp only [mass, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => congrFun (Set.indicator_union_add_inter μ S T) y

theorem mass_add_compl (μ : Y → ℝ) (T : Set Y) : mass μ T + mass μ Tᶜ = ∑ y, μ y := by
  simp only [mass, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => congrFun (Set.indicator_self_add_compl T μ) y

theorem mass_nonneg {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (T : Set Y) : 0 ≤ mass μ T :=
  sum_nonneg fun y _ => Set.indicator_nonneg (fun y _ => hμ y) y

theorem mass_mono {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) {S T : Set Y} (h : S ⊆ T) :
    mass μ S ≤ mass μ T :=
  sum_le_sum fun y _ => Set.indicator_le_indicator_of_subset h (fun y => hμ y) y

/-- Linearity of `E_μ` on a combination `K ∑_c k_c f_c`. -/
theorem E_mul_sum {ι : Type*} (μ : Y → ℝ) (K : ℂ) (s : Finset ι) (k : ι → ℂ)
    (f : ι → Y → ℂ) :
    E μ (fun y => K * ∑ c ∈ s, k c * f c y) = K * ∑ c ∈ s, k c * E μ (f c) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun y _ => ?_
  ring

theorem abs_eq_norm_ofReal (x : ℝ) : |x| = ‖(x : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs]

end Weights

/-! ## Part B. The law of a map and the uniform weights -/

section Law

variable {Ω Y : Type*} [Fintype Ω] [Fintype Y] [DecidableEq Y]

/-- The law of `F(z)` for `z` uniform on `Ω`: `law F y = |F⁻¹(y)| / |Ω|`. -/
noncomputable def law (F : Ω → Y) (y : Y) : ℝ :=
  ((univ.filter fun z => F z = y).card : ℝ) / Fintype.card Ω

omit [Fintype Y] in
theorem law_nonneg (F : Ω → Y) (y : Y) : 0 ≤ law F y := by
  unfold law; positivity

omit [DecidableEq Y] in
/-- Summing over the fibres of `F`. -/
theorem sum_card_fiber_mul {R : Type*} [Semiring R] [DecidableEq Y] (F : Ω → Y) (f : Y → R) :
    ∑ y, ((univ.filter fun z => F z = y).card : R) * f y = ∑ z, f (F z) := by
  rw [← sum_fiberwise' univ F f]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_const, nsmul_eq_mul]

/-- `E_{law F} f = |Ω|⁻¹ ∑_z f(F z)`. -/
theorem E_law (F : Ω → Y) (f : Y → ℂ) :
    E (law F) f = (Fintype.card Ω : ℂ)⁻¹ * ∑ z, f (F z) := by
  rw [← sum_card_fiber_mul, E, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [law]
  push_cast
  ring

/-- `(law F)(T) = |Ω|⁻¹ |{z | F z ∈ T}|`. -/
theorem mass_law (F : Ω → Y) (T : Set Y) :
    mass (law F) T = (Fintype.card Ω : ℝ)⁻¹ * ∑ z, T.indicator 1 (F z) := by
  rw [← sum_card_fiber_mul, mass, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ T
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, law, Pi.one_apply]
    ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    ring

/-- A set containing the image of `F` has full `law F`-mass. -/
theorem mass_law_eq_one [Nonempty Ω] (F : Ω → Y) {S : Set Y} (hS : Set.range F ⊆ S) :
    mass (law F) S = 1 := by
  rw [mass_law]
  have h : ∀ z, S.indicator (1 : Y → ℝ) (F z) = 1 := fun z => by
    rw [Set.indicator_of_mem (hS (Set.mem_range_self z)), Pi.one_apply]
  simp_rw [h]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- A set disjoint from the image of `F` has `law F`-mass `0`. -/
theorem mass_law_eq_zero (F : Ω → Y) {S : Set Y} (hS : S ⊆ (Set.range F)ᶜ) :
    mass (law F) S = 0 := by
  rw [mass_law]
  have h : ∀ z, S.indicator (1 : Y → ℝ) (F z) = 0 := fun z =>
    Set.indicator_of_notMem (fun hz => hS hz (Set.mem_range_self z)) _
  simp [h]

theorem sum_law [Nonempty Ω] (F : Ω → Y) : ∑ y, law F y = 1 := by
  rw [← mass_univ, mass_law_eq_one F (Set.subset_univ _)]

/-- `∑_y (law F)(y) f(y) = |Ω|⁻¹ ∑_z f(F z)`. -/
theorem sum_law_mul (F : Ω → Y) (f : Y → ℝ) :
    ∑ y, law F y * f y = (Fintype.card Ω : ℝ)⁻¹ * ∑ z, f (F z) := by
  rw [← sum_card_fiber_mul, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [law]
  ring

end Law

section Unif

variable {Y : Type*} [Fintype Y]

/-- The uniform weights on `Y`. -/
noncomputable def unif (Y : Type*) [Fintype Y] (_ : Y) : ℝ := (Fintype.card Y : ℝ)⁻¹

theorem unif_nonneg (y : Y) : 0 ≤ unif Y y := by
  unfold unif; positivity

/-- `E_ν f = |Y|⁻¹ ∑_y f(y)`. -/
theorem E_unif (f : Y → ℂ) : E (unif Y) f = (Fintype.card Y : ℂ)⁻¹ * ∑ y, f y := by
  simp [E, unif, mul_sum]

theorem sum_unif [Nonempty Y] : ∑ y, unif Y y = 1 := by
  simp [unif]

theorem sum_unif_mul (f : Y → ℝ) : ∑ y, unif Y y * f y = (Fintype.card Y : ℝ)⁻¹ * ∑ y, f y := by
  simp [unif, mul_sum]

/-- A subset of the image of `F : Ω → Y` has uniform mass at most `|Ω| / |Y|`. -/
theorem mass_unif_le {Ω : Type*} [Fintype Ω] (F : Ω → Y) {T : Set Y} (hT : T ⊆ Set.range F) :
    mass (unif Y) T ≤ Fintype.card Ω / Fintype.card Y := by
  classical
  refine (mass_mono unif_nonneg hT).trans ?_
  calc mass (unif Y) (Set.range F)
      ≤ ∑ y, ((univ.filter fun z => F z = y).card : ℝ) * (Fintype.card Y : ℝ)⁻¹ := by
        refine sum_le_sum fun y _ => ?_
        by_cases hy : y ∈ Set.range F
        · obtain ⟨z, rfl⟩ := hy
          rw [Set.indicator_of_mem (Set.mem_range_self z), unif]
          have h1 : (1 : ℝ) ≤ ((univ.filter fun z' => F z' = F z).card : ℝ) := by
            exact_mod_cast card_pos.2 ⟨z, by simp⟩
          have h2 : (0 : ℝ) ≤ (Fintype.card Y : ℝ)⁻¹ := by positivity
          nlinarith
        · rw [Set.indicator_of_notMem hy]
          positivity
    _ = Fintype.card Ω / Fintype.card Y := by
        rw [sum_card_fiber_mul F fun _ => (Fintype.card Y : ℝ)⁻¹, sum_const, card_univ,
          nsmul_eq_mul, div_eq_mul_inv]

end Unif

/-! ## Part C. Characters, systems and the Fourier step (Lemma 3.2′(d)) -/

section Fourier

variable {p : ℕ} [NeZero p]

/-- `ω = exp(2πi/p)`. -/
noncomputable def omega (p : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / p)

/-- `ω^{k.val}` is Mathlib's standard additive character of `ZMod p` at `k`. -/
theorem omega_pow_val (k : ZMod p) : omega p ^ k.val = ZMod.stdAddChar k := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, omega, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem norm_omega_pow (k : ZMod p) : ‖omega p ^ k.val‖ = 1 := by
  rw [omega_pow_val]
  exact AddChar.norm_apply _ _

theorem stdAddChar_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Orthogonality on `(ZMod p)^t`: `∑_c ψ(∑_i c_i k_i) = p^t [k = 0]`. -/
theorem sum_stdAddChar_dot {t : ℕ} (k : Fin t → ZMod p) :
    ∑ c : Fin t → ZMod p, ZMod.stdAddChar (∑ i, c i * k i) =
      if k = 0 then (p : ℂ) ^ t else 0 := by
  simp_rw [stdAddChar_sum]
  rw [← Fintype.prod_sum (fun i x => ZMod.stdAddChar (x * k i))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite,
    Nat.cast_zero]
  rw [prod_ite_zero, prod_const, card_univ, Fintype.card_fin]
  simp [funext_iff]

variable {G : Type*} {m t : ℕ}

/-- The character `χ_g(y) = ω^{∑_j g_j(y_j)}` of `G^m`, for `g : Fin m → G → ZMod p`. -/
noncomputable def chi (g : Fin m → G → ZMod p) (y : Fin m → G) : ℂ :=
  omega p ^ (∑ j, g j (y j)).val

/-- The system `T = {y | ∀ i < t, ∑_j h_{i,j}(y_j) = a_i}`. -/
def system (h : Fin t → Fin m → G → ZMod p) (a : Fin t → ZMod p) : Set (Fin m → G) :=
  {y | ∀ i, ∑ j, h i j (y j) = a i}

/-- `S` is a system over `ZMod p`, with some number of equations. -/
def IsSystem (p : ℕ) (S : Set (Fin m → G)) : Prop :=
  ∃ (t : ℕ) (h : Fin t → Fin m → G → ZMod p) (a : Fin t → ZMod p), S = system h a

/-- **Fourier expansion of a system** (Lemma 3.2′(d), first part):
`1_T(y) = p^{−t} ∑_{c ∈ F_p^t} ω^{∑_i c_i (L_i(y) − a_i)}`, `L_i(y) = ∑_j h_{i,j}(y_j)`. -/
theorem indicator_system (h : Fin t → Fin m → G → ZMod p) (a : Fin t → ZMod p)
    (y : Fin m → G) :
    (system h a).indicator 1 y =
      ((p : ℂ) ^ t)⁻¹ * ∑ c : Fin t → ZMod p,
        omega p ^ (∑ i, c i * (∑ j, h i j (y j) - a i)).val := by
  simp_rw [omega_pow_val]
  rw [sum_stdAddChar_dot fun i => ∑ j, h i j (y j) - a i]
  have hp : ((p : ℂ) ^ t) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  by_cases hy : y ∈ system h a
  · have hk : (fun i => ∑ j, h i j (y j) - a i) = 0 := funext fun i => by simp [hy i]
    rw [Set.indicator_of_mem hy, ite_eq_left hk, inv_mul_cancel₀ hp, Pi.one_apply]
  · have hk : (fun i => ∑ j, h i j (y j) - a i) ≠ 0 := fun hk =>
      hy fun i => sub_eq_zero.1 (congrFun hk i)
    rw [Set.indicator_of_notMem hy, ite_eq_right hk, mul_zero]

/-- Each term of the expansion is a constant of modulus `1` (`norm_omega_pow`) times the
character `χ_g` with `g_j = ∑_i c_i h_{i,j}`. -/
theorem omega_pow_term (h : Fin t → Fin m → G → ZMod p) (a : Fin t → ZMod p)
    (c : Fin t → ZMod p) (y : Fin m → G) :
    omega p ^ (∑ i, c i * (∑ j, h i j (y j) - a i)).val =
      omega p ^ (-∑ i, c i * a i).val * chi (fun j x => ∑ i, c i * h i j x) y := by
  rw [chi, omega_pow_val, omega_pow_val, omega_pow_val, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm]
  ring

omit [NeZero p] in
/-- The intersection of two systems is a system (concatenate the equations). -/
theorem system_inter_system {t' : ℕ} (h : Fin t → Fin m → G → ZMod p) (a : Fin t → ZMod p)
    (h' : Fin t' → Fin m → G → ZMod p) (a' : Fin t' → ZMod p) :
    system h a ∩ system h' a' = system (Fin.append h h') (Fin.append a a') := by
  ext y
  simp [system, Fin.forall_fin_add]

omit [NeZero p] in
theorem IsSystem.inter {S S' : Set (Fin m → G)} (hS : IsSystem p S) (hS' : IsSystem p S') :
    IsSystem p (S ∩ S') := by
  obtain ⟨t, h, a, rfl⟩ := hS
  obtain ⟨t', h', a', rfl⟩ := hS'
  exact ⟨t + t', _, _, system_inter_system h a h' a'⟩

end Fourier

section Fooled

variable {p : ℕ} [NeZero p] {G : Type*} [Fintype G] {m : ℕ}

/-- **Lemma 3.2′(d).** If every character `χ_g` of `G^m` is `η`-fooled by the weights `μ, ν`
(`‖E_μ χ_g − E_ν χ_g‖ ≤ η`), then so is every system: `|μ(T) − ν(T)| ≤ η`. -/
theorem abs_mass_system_sub_le {μ ν : (Fin m → G) → ℝ} {η : ℝ}
    (hbias : ∀ g : Fin m → G → ZMod p, ‖E μ (chi g) - E ν (chi g)‖ ≤ η)
    {t : ℕ} (h : Fin t → Fin m → G → ZMod p) (a : Fin t → ZMod p) :
    |mass μ (system h a) - mass ν (system h a)| ≤ η := by
  have hind : (system h a).indicator 1 = fun y => ((p : ℂ) ^ t)⁻¹ *
      ∑ c : Fin t → ZMod p, omega p ^ (-∑ i, c i * a i).val *
        chi (fun j x => ∑ i, c i * h i j x) y := by
    funext y
    rw [indicator_system]
    simp_rw [omega_pow_term]
  rw [abs_eq_norm_ofReal]
  push_cast
  rw [ofReal_mass, ofReal_mass, hind, E_mul_sum, E_mul_sum, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  have hp : (0 : ℝ) < (p : ℝ) ^ t :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))) _
  calc ‖((p : ℂ) ^ t)⁻¹ * ∑ c : Fin t → ZMod p, omega p ^ (-∑ i, c i * a i).val *
        (E μ (chi fun j x => ∑ i, c i * h i j x) - E ν (chi fun j x => ∑ i, c i * h i j x))‖
      ≤ ((p : ℝ) ^ t)⁻¹ * ∑ _c : Fin t → ZMod p, η := by
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_))
          (inv_nonneg.2 hp.le)
        rw [norm_mul, norm_omega_pow, one_mul]
        exact hbias _
    _ = η := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp

/-- Lemma 3.2′(d) for a set given as a system. -/
theorem IsSystem.abs_mass_sub_le {μ ν : (Fin m → G) → ℝ} {η : ℝ}
    (hbias : ∀ g : Fin m → G → ZMod p, ‖E μ (chi g) - E ν (chi g)‖ ≤ η)
    {S : Set (Fin m → G)} (hS : IsSystem p S) : |mass μ S - mass ν S| ≤ η := by
  obtain ⟨t, h, a, rfl⟩ := hS
  exact abs_mass_system_sub_le hbias h a

end Fooled

/-! ## Part D. Covering (Corollary 3.2′(ii)), abstractly -/

section Cover

variable {Y : Type*} [Fintype Y]

/-- Union bound: `μ(⋃_{ℓ ∈ s} T_ℓ) ≤ ∑_{ℓ ∈ s} μ(T_ℓ)` for nonnegative weights. -/
theorem mass_biUnion_le {ι : Type*} {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (s : Finset ι)
    (T : ι → Set Y) : mass μ (⋃ ℓ ∈ s, T ℓ) ≤ ∑ ℓ ∈ s, mass μ (T ℓ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_empty]
  | insert a s ha ih =>
    rw [sum_insert ha, Finset.set_biUnion_insert]
    have h := mass_union_add_inter μ (T a) (⋃ ℓ ∈ s, T ℓ)
    have h0 := mass_nonneg hμ (T a ∩ ⋃ ℓ ∈ s, T ℓ)
    linarith

theorem mass_iUnion_le {q : ℕ} {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (T : Fin q → Set Y) :
    mass μ (⋃ ℓ, T ℓ) ≤ ∑ ℓ, mass μ (T ℓ) := by
  simpa using mass_biUnion_le hμ univ T

/-- **Covering, lower bound** (Corollary 3.2′(ii), first part). If each `T_ℓ` is `η`-fooled,
`μ(⋃_ℓ T_ℓ) ≥ 1 − ε` and every `ν(T_ℓ) ≤ δ`, then `1 − ε ≤ q (δ + η)`. -/
theorem one_sub_le_mul_of_cover {q : ℕ} {μ ν : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) {η ε δ : ℝ}
    (T : Fin q → Set Y) (hT : ∀ ℓ, |mass μ (T ℓ) - mass ν (T ℓ)| ≤ η)
    (hcov : 1 - ε ≤ mass μ (⋃ ℓ, T ℓ)) (hν : ∀ ℓ, mass ν (T ℓ) ≤ δ) :
    1 - ε ≤ q * (δ + η) := by
  refine hcov.trans ((mass_iUnion_le hμ T).trans ?_)
  calc ∑ ℓ, mass μ (T ℓ) ≤ ∑ _ℓ : Fin q, (δ + η) := sum_le_sum fun ℓ _ => by
        have := (abs_le.1 (hT ℓ)).2
        linarith [hν ℓ]
    _ = q * (δ + η) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Covering a `μ`-null region** (Corollary 3.2′(ii), second part). If each `T_ℓ` is
`η`-fooled and `μ(T_ℓ) = 0`, then `ν(⋃_ℓ T_ℓ) ≤ q η`. -/
theorem mass_iUnion_le_of_null {q : ℕ} {μ ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y) {η : ℝ}
    (T : Fin q → Set Y) (hT : ∀ ℓ, |mass μ (T ℓ) - mass ν (T ℓ)| ≤ η)
    (hμ : ∀ ℓ, mass μ (T ℓ) = 0) : mass ν (⋃ ℓ, T ℓ) ≤ q * η := by
  refine (mass_iUnion_le hν T).trans ?_
  calc ∑ ℓ, mass ν (T ℓ) ≤ ∑ _ℓ : Fin q, η := sum_le_sum fun ℓ _ => by
        have := (abs_le.1 (hT ℓ)).1
        linarith [hμ ℓ]
    _ = q * η := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Two-sided covering bound over a finite index set, by induction on `s`. -/
theorem abs_mass_biUnion_sub_le {ι : Type*} {μ ν : Y → ℝ} {η : ℝ} {F : Set (Set Y)}
    (hF : ∀ S ∈ F, |mass μ S - mass ν S| ≤ η) (hinter : ∀ S ∈ F, ∀ S' ∈ F, S ∩ S' ∈ F)
    (s : Finset ι) (T : ι → Set Y) (hT : ∀ ℓ ∈ s, T ℓ ∈ F) :
    |mass μ (⋃ ℓ ∈ s, T ℓ) - mass ν (⋃ ℓ ∈ s, T ℓ)| ≤ (2 ^ s.card - 1) * η := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => simp [mass_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, card_insert_of_notMem ha, pow_succ]
    have hA := ih T fun ℓ hℓ => hT ℓ (mem_insert_of_mem hℓ)
    -- `T_a ∩ ⋃_{ℓ ∈ s} T_ℓ = ⋃_{ℓ ∈ s} (T_a ∩ T_ℓ)`, a union of `|s|` members of `F`
    have hI := ih (fun ℓ => T a ∩ T ℓ) fun ℓ hℓ =>
      hinter _ (hT a (mem_insert_self a s)) _ (hT ℓ (mem_insert_of_mem hℓ))
    have ha' := hF _ (hT a (mem_insert_self a s))
    rw [← Set.inter_iUnion₂] at hI
    have hμ := mass_union_add_inter μ (T a) (⋃ ℓ ∈ s, T ℓ)
    have hν := mass_union_add_inter ν (T a) (⋃ ℓ ∈ s, T ℓ)
    rw [abs_le] at hA hI ha' ⊢
    constructor <;> nlinarith [hA, hI, ha']

/-- **Covering, two-sided** (Corollary 3.2′(ii), third part). If every member of a family `F`
closed under pairwise intersection is `η`-fooled, then for `T_1, …, T_q ∈ F`,
`|μ(⋃_ℓ T_ℓ) − ν(⋃_ℓ T_ℓ)| ≤ (2^q − 1) η`. -/
theorem abs_mass_iUnion_sub_le {q : ℕ} {μ ν : Y → ℝ} {η : ℝ} {F : Set (Set Y)}
    (hF : ∀ S ∈ F, |mass μ S - mass ν S| ≤ η) (hinter : ∀ S ∈ F, ∀ S' ∈ F, S ∩ S' ∈ F)
    (T : Fin q → Set Y) (hT : ∀ ℓ, T ℓ ∈ F) :
    |mass μ (⋃ ℓ, T ℓ) - mass ν (⋃ ℓ, T ℓ)| ≤ (2 ^ q - 1) * η := by
  simpa using abs_mass_biUnion_sub_le hF hinter univ T fun ℓ _ => hT ℓ

end Cover

/-! ## Part E. Unions of systems, and covering the image of a map -/

section Systems

variable {p : ℕ} [NeZero p] {G : Type*} [Fintype G] {m : ℕ}

/-- **Unions of systems, two-sided.** If every character is `η`-fooled, every union of `q`
systems is `(2^q − 1) η`-fooled. -/
theorem abs_mass_iUnion_system_sub_le {μ ν : (Fin m → G) → ℝ} {η : ℝ}
    (hbias : ∀ g : Fin m → G → ZMod p, ‖E μ (chi g) - E ν (chi g)‖ ≤ η)
    {q : ℕ} (T : Fin q → Set (Fin m → G)) (hT : ∀ ℓ, IsSystem p (T ℓ)) :
    |mass μ (⋃ ℓ, T ℓ) - mass ν (⋃ ℓ, T ℓ)| ≤ (2 ^ q - 1) * η :=
  abs_mass_iUnion_sub_le (F := {S | IsSystem p S}) (fun _ hS => hS.abs_mass_sub_le hbias)
    (fun _ hS _ hS' => hS.inter hS') T hT

variable [DecidableEq G]

/-- **Covering the image of a map by systems.** Let `F : Ω → G^m`, `μ` the law of `F(z)` for
`z` uniform on `Ω`, `ν` uniform on `G^m`. If every character is `η`-fooled and `q` systems,
each contained in `Im F`, cover `Im F`, then `1 ≤ q (|Ω| / |G|^m + η)`. -/
theorem one_le_mul_of_cover_range {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (F : Ω → Fin m → G) {η : ℝ}
    (hbias : ∀ g : Fin m → G → ZMod p,
      ‖E (law F) (chi g) - E (unif (Fin m → G)) (chi g)‖ ≤ η)
    {q : ℕ} (T : Fin q → Set (Fin m → G)) (hsys : ∀ ℓ, IsSystem p (T ℓ))
    (hsub : ∀ ℓ, T ℓ ⊆ Set.range F) (hcov : Set.range F ⊆ ⋃ ℓ, T ℓ) :
    1 ≤ q * ((Fintype.card Ω : ℝ) / (Fintype.card G : ℝ) ^ m + η) := by
  have h := one_sub_le_mul_of_cover (ε := 0) (law_nonneg F) T
    (fun ℓ => (hsys ℓ).abs_mass_sub_le hbias) (by rw [sub_zero, mass_law_eq_one F hcov])
    (fun ℓ => mass_unif_le F (hsub ℓ))
  simpa [Fintype.card_fun] using h

/-- **Covering the complement of the image by systems.** In the same setting, if `q` systems,
each disjoint from `Im F`, cover the complement of `Im F`, then `1 − |Ω| / |G|^m ≤ q η`. -/
theorem one_sub_le_mul_of_cover_compl [Nonempty G] {Ω : Type*} [Fintype Ω] (F : Ω → Fin m → G)
    {η : ℝ}
    (hbias : ∀ g : Fin m → G → ZMod p,
      ‖E (law F) (chi g) - E (unif (Fin m → G)) (chi g)‖ ≤ η)
    {q : ℕ} (T : Fin q → Set (Fin m → G)) (hsys : ∀ ℓ, IsSystem p (T ℓ))
    (hsub : ∀ ℓ, T ℓ ⊆ (Set.range F)ᶜ) (hcov : (Set.range F)ᶜ ⊆ ⋃ ℓ, T ℓ) :
    1 - (Fintype.card Ω : ℝ) / (Fintype.card G : ℝ) ^ m ≤ q * η := by
  have h := mass_iUnion_le_of_null unif_nonneg T (fun ℓ => (hsys ℓ).abs_mass_sub_le hbias)
    (fun ℓ => mass_law_eq_zero F (hsub ℓ))
  have hc := mass_add_compl (unif (Fin m → G)) (Set.range F)
  have hr := mass_unif_le F (subset_refl (Set.range F))
  have hm := mass_mono unif_nonneg hcov
  rw [sum_unif] at hc
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hr
  linarith

end Systems

/-! ## Part F. Compression (Corollary 3.2′(iv)) -/

section Compression

variable {p : ℕ} [NeZero p] {r : ℕ}

/-- The Fourier coefficient `ĝ(c) = p^{−r} ∑_x g(x) ω^{−⟨c, x⟩}` of `g : (ZMod p)^r → ℂ`. -/
noncomputable def fourier (g : (Fin r → ZMod p) → ℂ) (c : Fin r → ZMod p) : ℂ :=
  ((p : ℂ) ^ r)⁻¹ * ∑ x, g x * omega p ^ (-∑ i, c i * x i).val

/-- `ψ(−⟨c, x'⟩) ψ(⟨c, x⟩) = ψ(⟨c, x − x'⟩)` for `ψ = ZMod.stdAddChar`. -/
theorem stdAddChar_neg_dot_mul (c x x' : Fin r → ZMod p) :
    ZMod.stdAddChar (-∑ i, c i * x' i) * ZMod.stdAddChar (∑ i, c i * x i) =
      ZMod.stdAddChar (∑ i, c i * (x - x') i) := by
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
  ring

/-- Orthogonality, in the form used for inversion: `∑_c ψ(⟨c, x − x'⟩) = p^r [x' = x]`. -/
theorem sum_stdAddChar_sub (x x' : Fin r → ZMod p) :
    ∑ c : Fin r → ZMod p, ZMod.stdAddChar (∑ i, c i * (x - x') i) =
      if x' = x then (p : ℂ) ^ r else 0 := by
  rw [sum_stdAddChar_dot]
  exact if_congr (by rw [sub_eq_zero, eq_comm]) rfl rfl

/-- **Fourier inversion** on `(ZMod p)^r`: `g(x) = ∑_c ĝ(c) ω^{⟨c, x⟩}`. -/
theorem fourier_inversion (g : (Fin r → ZMod p) → ℂ) (x : Fin r → ZMod p) :
    ∑ c, fourier g c * omega p ^ (∑ i, c i * x i).val = g x := by
  simp_rw [fourier, omega_pow_val, mul_assoc, sum_mul, mul_assoc, stdAddChar_neg_dot_mul,
    ← mul_sum]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_stdAddChar_sub, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have hp : ((p : ℂ) ^ r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  field_simp

/-- `conj ĝ(c) = p^{−r} ∑_x conj g(x) ω^{⟨c, x⟩}`. -/
theorem conj_fourier (g : (Fin r → ZMod p) → ℂ) (c : Fin r → ZMod p) :
    conj (fourier g c) = ((p : ℂ) ^ r)⁻¹ * ∑ x, conj (g x) * omega p ^ (∑ i, c i * x i).val := by
  simp_rw [fourier, map_mul, map_sum, map_mul, omega_pow_val, map_inv₀, map_pow,
    Complex.conj_natCast, ← AddChar.map_neg_eq_conj, neg_neg]

/-- **Parseval** on `(ZMod p)^r`: `∑_c ‖ĝ(c)‖² = p^{−r} ∑_x ‖g(x)‖²`. -/
theorem sum_norm_fourier_sq (g : (Fin r → ZMod p) → ℂ) :
    ∑ c, ‖fourier g c‖ ^ 2 = ((p : ℝ) ^ r)⁻¹ * ∑ x, ‖g x‖ ^ 2 := by
  have key : ∀ c, fourier g c * conj (fourier g c) = ((p : ℂ) ^ r)⁻¹ * ((p : ℂ) ^ r)⁻¹ *
      ∑ x, ∑ x', g x * conj (g x') * ZMod.stdAddChar (∑ i, c i * (x' - x) i) := by
    intro c
    rw [conj_fourier, fourier]
    simp only [omega_pow_val, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    rw [← stdAddChar_neg_dot_mul]
    ring
  have hp : ((p : ℂ) ^ r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  have hC : ∑ c, fourier g c * conj (fourier g c) =
      ((p : ℂ) ^ r)⁻¹ * ∑ x, g x * conj (g x) := by
    calc ∑ c, fourier g c * conj (fourier g c)
        = ((p : ℂ) ^ r)⁻¹ * ((p : ℂ) ^ r)⁻¹ * ∑ x, ∑ x', g x * conj (g x') *
            ∑ c : Fin r → ZMod p, ZMod.stdAddChar (∑ i, c i * (x' - x) i) := by
          rw [sum_congr rfl fun c _ => key c, ← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          simp only [mul_sum]
      _ = ((p : ℂ) ^ r)⁻¹ * ((p : ℂ) ^ r)⁻¹ * ∑ x, g x * conj (g x) * (p : ℂ) ^ r := by
          simp only [sum_stdAddChar_sub, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      _ = ((p : ℂ) ^ r)⁻¹ * ∑ x, g x * conj (g x) := by
          rw [← sum_mul]
          field_simp
  simp only [Complex.mul_conj'] at hC
  exact Complex.ofReal_injective (by push_cast; exact hC)

/-- `∑_c ‖ĝ(c)‖ ≤ p^{r/2}` when `‖g‖ ≤ 1` (Cauchy–Schwarz and Parseval). -/
theorem sum_norm_fourier_le (g : (Fin r → ZMod p) → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∑ c, ‖fourier g c‖ ≤ √((p : ℝ) ^ r) := by
  have hcard : ((univ : Finset (Fin r → ZMod p)).card : ℝ) = (p : ℝ) ^ r := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hp : (0 : ℝ) < (p : ℝ) ^ r :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))) _
  have hsq : (∑ c, ‖fourier g c‖) ^ 2 ≤ (p : ℝ) ^ r := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [hcard, sum_norm_fourier_sq, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    calc ∑ x, ‖g x‖ ^ 2 ≤ ∑ _x : Fin r → ZMod p, (1 : ℝ) :=
          sum_le_sum fun x _ => pow_le_one₀ (norm_nonneg _) (hg x)
      _ = (p : ℝ) ^ r := by rw [sum_const, nsmul_eq_mul, mul_one, hcard]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

variable {G : Type*} {m : ℕ}

/-- The one-hot affine forms `L_i(y) = ∑_j h_{i,j}(y_j) + b_i`, `i < r`. -/
def forms (h : Fin r → Fin m → G → ZMod p) (b : Fin r → ZMod p) (y : Fin m → G) :
    Fin r → ZMod p :=
  fun i => ∑ j, h i j (y j) + b i

/-- `g(L(y)) = ∑_c ĝ(c) ω^{⟨c, b⟩} χ_{g_c}(y)` with `g_c,j = ∑_i c_i h_{i,j}`. -/
theorem comp_forms_eq (g : (Fin r → ZMod p) → ℂ) (h : Fin r → Fin m → G → ZMod p)
    (b : Fin r → ZMod p) (y : Fin m → G) :
    g (forms h b y) = ∑ c, fourier g c * omega p ^ (∑ i, c i * b i).val *
      chi (fun j x => ∑ i, c i * h i j x) y := by
  rw [← fourier_inversion g (forms h b y)]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_assoc, chi, omega_pow_val, omega_pow_val, omega_pow_val, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [forms, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  ring

variable [Fintype G]

/-- **Compression** (Corollary 3.2′(iv), first bound). If every character is `η`-fooled and
`μ, ν` have the same total weight, then for one-hot affine forms `L` and any `g`,
`‖E_μ g(L) − E_ν g(L)‖ ≤ η ∑_{c ≠ 0} ‖ĝ(c)‖`. -/
theorem norm_E_comp_sub_le {μ ν : (Fin m → G) → ℝ} {η : ℝ}
    (hbias : ∀ g : Fin m → G → ZMod p, ‖E μ (chi g) - E ν (chi g)‖ ≤ η)
    (hsum : ∑ y, μ y = ∑ y, ν y) (h : Fin r → Fin m → G → ZMod p) (b : Fin r → ZMod p)
    (g : (Fin r → ZMod p) → ℂ) :
    ‖E μ (fun y => g (forms h b y)) - E ν (fun y => g (forms h b y))‖ ≤
      η * ∑ c ∈ univ.filter (· ≠ 0), ‖fourier g c‖ := by
  have hexp : (fun y => g (forms h b y)) = fun y => 1 * ∑ c, (fourier g c *
      omega p ^ (∑ i, c i * b i).val) * chi (fun j x => ∑ i, c i * h i j x) y := by
    funext y
    rw [comp_forms_eq g h b y, one_mul]
  rw [hexp, E_mul_sum, E_mul_sum, one_mul, one_mul, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  have h0 : (chi fun j x => ∑ i, (0 : Fin r → ZMod p) i * h i j x) = fun _ => 1 := by
    funext y
    simp [chi]
  rw [← sum_filter_of_ne (p := (· ≠ 0)) fun c _ hc => ?_]
  · refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun c _ => ?_
    rw [norm_mul, norm_mul, norm_omega_pow, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbias _) (norm_nonneg _)
  · rintro rfl
    apply hc
    rw [h0]
    simp only [E, mul_one]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, hsum, sub_self, mul_zero]

/-- **Compression** (Corollary 3.2′(iv)). If every character is `η`-fooled, `μ, ν` have the
same total weight and `‖g‖ ≤ 1`, then `‖E_μ g(L) − E_ν g(L)‖ ≤ η p^{r/2}`. -/
theorem norm_E_comp_sub_le_sqrt {μ ν : (Fin m → G) → ℝ} {η : ℝ}
    (hbias : ∀ g : Fin m → G → ZMod p, ‖E μ (chi g) - E ν (chi g)‖ ≤ η)
    (hsum : ∑ y, μ y = ∑ y, ν y) (h : Fin r → Fin m → G → ZMod p) (b : Fin r → ZMod p)
    (g : (Fin r → ZMod p) → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖E μ (fun y => g (forms h b y)) - E ν (fun y => g (forms h b y))‖ ≤
      η * √((p : ℝ) ^ r) := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hbias 0)
  refine (norm_E_comp_sub_le hbias hsum h b g).trans (mul_le_mul_of_nonneg_left ?_ hη)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => norm_nonneg _).trans ?_
  exact sum_norm_fourier_le g hg

/-- Real-valued form of `norm_E_comp_sub_le_sqrt`: for `g : (ZMod p)^r → ℝ` with `|g| ≤ 1`,
`|∑_y μ(y) g(L(y)) − ∑_y ν(y) g(L(y))| ≤ η p^{r/2}`. -/
theorem abs_sum_comp_sub_le {μ ν : (Fin m → G) → ℝ} {η : ℝ}
    (hbias : ∀ g : Fin m → G → ZMod p, ‖E μ (chi g) - E ν (chi g)‖ ≤ η)
    (hsum : ∑ y, μ y = ∑ y, ν y) (h : Fin r → Fin m → G → ZMod p) (b : Fin r → ZMod p)
    (g : (Fin r → ZMod p) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    |∑ y, μ y * g (forms h b y) - ∑ y, ν y * g (forms h b y)| ≤ η * √((p : ℝ) ^ r) := by
  have := norm_E_comp_sub_le_sqrt hbias hsum h b (fun x => (g x : ℂ))
    (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg x)
  rw [abs_eq_norm_ofReal]
  push_cast
  simpa only [E] using this

end Compression

/-! ## Part G. The host map `F_H`, and non-vacuity -/

section Points

variable {p : ℕ} [Fact (1 < p)] {G : Type*} {m : ℕ}

/-- Every point is a system (`m` one-hot equations `[y_j = b_j] = 1`), when `p ≥ 2`. -/
theorem isSystem_singleton (b : Fin m → G) : IsSystem p ({b} : Set (Fin m → G)) := by
  classical
  refine ⟨m, fun i j x => if j = i then (if x = b i then 1 else 0) else 0, fun _ => 1, ?_⟩
  have hs : ∀ (y : Fin m → G) (i : Fin m),
      (∑ j, if j = i then (if y j = b i then (1 : ZMod p) else 0) else 0) =
        if y i = b i then 1 else 0 := fun y i => by
    rw [sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
  ext y
  simp only [Set.mem_singleton_iff, system, Set.mem_ofPred_eq, hs, funext_iff]
  refine forall_congr' fun i => ?_
  by_cases hy : y i = b i
  · simp [hy]
  · simp [hy]

end Points

section Host

variable {p : ℕ} {G : Type*} [Group G] [Fintype G] {n m : ℕ}

variable (G) in
/-- The hypothesis supplied by the small-bias lemma: every character `χ_g` of `G^m` is
`η`-fooled by `F_H`, i.e. `‖E_z χ_g(F_H(z)) − E_y χ_g(y)‖ ≤ η` for `z` uniform on `G^n` and
`y` uniform on `G^m`. It is a hypothesis here, never proved or postulated. -/
def CharFooled (p : ℕ) (W : Fin m → Fin 3 → Fin n) (η : ℝ) : Prop :=
  ∀ g : Fin m → G → ZMod p,
    ‖((Fintype.card G : ℂ) ^ n)⁻¹ * ∑ z : Fin n → G, chi g (hostMap W z) -
      ((Fintype.card G : ℂ) ^ m)⁻¹ * ∑ y : Fin m → G, chi g y‖ ≤ η

/-- `CharFooled` in terms of the law of `F_H` and the uniform weights on `G^m`. -/
theorem CharFooled.law [DecidableEq G] {W : Fin m → Fin 3 → Fin n} {η : ℝ}
    (h : CharFooled G p W η) (g : Fin m → G → ZMod p) :
    ‖E (law (hostMap W)) (chi g) - E (unif (Fin m → G)) (chi g)‖ ≤ η := by
  rw [E_law, E_unif]
  simpa [Fintype.card_fun] using h g

omit [Group G] [Fintype G] in
/-- An average of a character has modulus at most `1`. -/
theorem norm_avg_chi_le {k : ℕ} {Ω : Type*} [Fintype Ω] (F : Ω → Fin k → G)
    (g : Fin k → G → ZMod p) :
    ‖(Fintype.card Ω : ℂ)⁻¹ * ∑ z, chi g (F z)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hc : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  rw [inv_mul_le_iff₀ hc, mul_one]
  calc ‖∑ z, chi g (F z)‖ ≤ ∑ _z : Ω, (1 : ℝ) := (norm_sum_le _ _).trans
        (sum_le_sum fun z _ => by
          rw [chi, norm_pow]
          refine pow_le_one₀ (norm_nonneg _) (le_of_eq ?_)
          rw [omega, Complex.norm_exp]
          simp)
    _ = Fintype.card Ω := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- The hypothesis `CharFooled` is consistent: it holds with `η = 2` (each average of a
character has modulus at most `1`). The content of the small-bias lemma is a small `η`. -/
theorem charFooled_two (W : Fin m → Fin 3 → Fin n) : CharFooled G p W 2 := by
  intro g
  have h1 := norm_avg_chi_le (hostMap W) g
  have h2 := norm_avg_chi_le (fun y : Fin m → G => y) g
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h1 h2
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **Lemma 3.2′(d) for `F_H`.** If every character is `η`-fooled by `F_H`, then for every
system `T`, `|P_z(F_H(z) ∈ T) − P_y(y ∈ T)| ≤ η`. -/
theorem abs_mass_host_system_sub_le [NeZero p] [DecidableEq G] {W : Fin m → Fin 3 → Fin n}
    {η : ℝ} (hbias : CharFooled G p W η) {t : ℕ} (h : Fin t → Fin m → G → ZMod p)
    (a : Fin t → ZMod p) :
    |mass (law (hostMap W)) (system h a) - mass (unif (Fin m → G)) (system h a)| ≤ η :=
  abs_mass_system_sub_le hbias.law h a

/-- **Unions of systems under `F_H`, two-sided** (Corollary 3.2′(ii), third part). If every
character is `η`-fooled by `F_H`, then for any `q` systems `T_ℓ`,
`|P_z(F_H(z) ∈ ⋃ T_ℓ) − P_y(y ∈ ⋃ T_ℓ)| ≤ (2^q − 1) η`. -/
theorem abs_mass_host_iUnion_sub_le [NeZero p] [DecidableEq G] {W : Fin m → Fin 3 → Fin n}
    {η : ℝ} (hbias : CharFooled G p W η) {q : ℕ} (T : Fin q → Set (Fin m → G))
    (hsys : ∀ ℓ, IsSystem p (T ℓ)) :
    |mass (law (hostMap W)) (⋃ ℓ, T ℓ) - mass (unif (Fin m → G)) (⋃ ℓ, T ℓ)| ≤
      (2 ^ q - 1) * η :=
  abs_mass_iUnion_system_sub_le hbias.law T hsys

/-- **Covering `Im F_H` by systems** (Corollary 3.2′(ii), application). If every character of
`G^m` is `η`-fooled by `F_H` and `q` systems over `ZMod p`, each contained in `Im F_H`, cover
`Im F_H`, then `q (|G|^n / |G|^m + η) ≥ 1`. -/
theorem one_le_mul_of_host_cover [NeZero p] {W : Fin m → Fin 3 → Fin n} {η : ℝ}
    (hbias : CharFooled G p W η) {q : ℕ} (T : Fin q → Set (Fin m → G))
    (hsys : ∀ ℓ, IsSystem p (T ℓ)) (hsub : ∀ ℓ, T ℓ ⊆ Set.range (hostMap W))
    (hcov : Set.range (hostMap W) ⊆ ⋃ ℓ, T ℓ) :
    1 ≤ q * ((Fintype.card G : ℝ) ^ n / (Fintype.card G : ℝ) ^ m + η) := by
  classical
  simpa [Fintype.card_fun] using one_le_mul_of_cover_range (hostMap W) hbias.law T hsys hsub hcov

/-- The same bound, solved for `q`: `q ≥ 1 / (|G|^n / |G|^m + η)`. -/
theorem le_card_of_host_cover [NeZero p] {W : Fin m → Fin 3 → Fin n} {η : ℝ}
    (hbias : CharFooled G p W η) {q : ℕ} (T : Fin q → Set (Fin m → G))
    (hsys : ∀ ℓ, IsSystem p (T ℓ)) (hsub : ∀ ℓ, T ℓ ⊆ Set.range (hostMap W))
    (hcov : Set.range (hostMap W) ⊆ ⋃ ℓ, T ℓ) :
    1 / ((Fintype.card G : ℝ) ^ n / (Fintype.card G : ℝ) ^ m + η) ≤ q := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hbias 0)
  have hpos : 0 < (Fintype.card G : ℝ) ^ n / (Fintype.card G : ℝ) ^ m + η := by
    have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
    positivity
  rw [div_le_iff₀ hpos]
  exact one_le_mul_of_host_cover hbias T hsys hsub hcov

/-- **Covering the complement of `Im F_H` by systems** (Corollary 3.2′(ii), second part, for
`F_H`). If every character is `η`-fooled by `F_H` and `q` systems, each disjoint from `Im F_H`,
cover its complement, then `1 − |G|^n / |G|^m ≤ q η`. -/
theorem one_sub_le_mul_of_host_cover_compl [NeZero p] {W : Fin m → Fin 3 → Fin n} {η : ℝ}
    (hbias : CharFooled G p W η) {q : ℕ} (T : Fin q → Set (Fin m → G))
    (hsys : ∀ ℓ, IsSystem p (T ℓ)) (hsub : ∀ ℓ, T ℓ ⊆ (Set.range (hostMap W))ᶜ)
    (hcov : (Set.range (hostMap W))ᶜ ⊆ ⋃ ℓ, T ℓ) :
    1 - (Fintype.card G : ℝ) ^ n / (Fintype.card G : ℝ) ^ m ≤ q * η := by
  classical
  simpa [Fintype.card_fun] using
    one_sub_le_mul_of_cover_compl (hostMap W) hbias.law T hsys hsub hcov

/-- **Compression for `F_H`** (Corollary 3.2′(iv)). If every character is `η`-fooled by `F_H`,
then for one-hot affine forms `L_1, …, L_r` and `g : (ZMod p)^r → ℝ` with `|g| ≤ 1`,
`|E_z g(L(F_H(z))) − E_y g(L(y))| ≤ η p^{r/2}`. -/
theorem abs_host_comp_sub_le [NeZero p] {W : Fin m → Fin 3 → Fin n} {η : ℝ}
    (hbias : CharFooled G p W η) {r : ℕ} (h : Fin r → Fin m → G → ZMod p)
    (b : Fin r → ZMod p) (g : (Fin r → ZMod p) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    |((Fintype.card G : ℝ) ^ n)⁻¹ * ∑ z : Fin n → G, g (forms h b (hostMap W z)) -
      ((Fintype.card G : ℝ) ^ m)⁻¹ * ∑ y : Fin m → G, g (forms h b y)| ≤
        η * √((p : ℝ) ^ r) := by
  classical
  have H := abs_sum_comp_sub_le hbias.law (by rw [sum_law, sum_unif]) h b g hg
  rw [sum_law_mul, sum_unif_mul] at H
  simpa [Fintype.card_fun] using H

/-- Non-vacuity: for `p ≥ 2`, `Im F_H` is covered by `|G|^n` systems contained in it (the
points `F_H(z)`), so the hypotheses of `one_le_mul_of_host_cover` can be met. -/
theorem exists_host_cover [Fact (1 < p)] (W : Fin m → Fin 3 → Fin n) :
    ∃ T : Fin (Fintype.card G ^ n) → Set (Fin m → G), (∀ ℓ, IsSystem p (T ℓ)) ∧
      (∀ ℓ, T ℓ ⊆ Set.range (hostMap W)) ∧ Set.range (hostMap W) ⊆ ⋃ ℓ, T ℓ := by
  classical
  let e : (Fin n → G) ≃ Fin (Fintype.card G ^ n) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun ℓ => {hostMap W (e.symm ℓ)}, fun ℓ => isSystem_singleton _, fun ℓ => ?_, ?_⟩
  · simp
  · rintro _ ⟨z, rfl⟩
    exact Set.mem_iUnion.2 ⟨e z, by simp⟩

end Host

end AffineCover

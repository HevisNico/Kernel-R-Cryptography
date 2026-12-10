import HostMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The local lemma (L) of Lemma 3.2′: small bias of `h(xyw) + a(x, y) + b(x, w) + c(y, w)`

Context. Lemma 3.2′ of HOST-MAP §3.2′ (degree 1, robustly) bounds the bias of degree-1
characters on `Im F_H`. Its local lemma (L) says: if `Hom(G, Z_p) = 0`, `h : G → F_p` is
non-constant and `a, b, c : G² → F_p` are arbitrary, then
`Z(x, y, w) = h(xyw) + a(x, y) + b(x, w) + c(y, w)` is not constant on `G³` and
`|E ω^Z| ≤ ρ_p := |N³ − 1 + ω|/N³`; and for every non-constant `h : G → F_p`,
`|E_g ω^{h(g)}| ≤ ζ_p := |N − 1 + ω|/N` (`N = |G|`, `ω = e^{2πi/p}`). This file, by collaborator
LA, formalises (L). It reuses `GadgetCurriculum.NoHom` and `HostMap.noHom_alternatingGroup_five`.

Setting. `G` is a group and `NoHom G K` (from `GadgetCurriculum.lean`) says that every
homomorphism `G → (K, +)` is trivial; for `K = ZMod p` this is `Hom(G, Z_p) = 0`. The bias is
written with `ω = Complex.exp (2 * π * Complex.I / p)` and the exponent `(Z a).val ∈ [0, p)`, the
standard representative of `Z a ∈ ZMod p`; sums are unnormalised (`∑` instead of `E`), except in
`zeta_bound_avg` and `rho_bound_avg`. The norm bound is stated for every `p ≠ 0`
(`[NeZero p]`), in particular for every prime `p`; the `A₅` statements take `[Fact p.Prime]`.

Main statements
1. Non-constancy. `alt_eq_zero` : if `Z` is constant, the 8-term alternating sum of `h(xyw)`
   vanishes (the terms in `a`, `b`, `c` cancel). **`local_const`** : over any abelian group `K`,
   if `NoHom G K` and `Z` is constant, then `h` is constant; **`local_nonconst`** : if `NoHom G K`
   and `h` is non-constant, then `Z` differs from `Z(1, 1, 1)` somewhere. `eq_zero_of_noHom` is
   `GadgetCurriculum.NoHom.eq_zero` for an abelian group `K` instead of a field.
2. The norm bound. **`norm_sum_le`** : for a non-constant `Z : α → ZMod p` on a finite type `α`
   with `M` elements, `‖∑ₐ ω^{Z a}‖ ≤ ‖(M − 1) + ω‖`. `norm_sum_le_two` : for `p = 2`,
   `‖∑ₐ (−1)^{Z a}‖ ≤ M − 2`. `norm_sq_natCast_sub_one_add` :
   `‖(M − 1) + ω‖² = (M − 1)² + 2(M − 1) cos(2π/p) + 1`. Non-vacuity:
   `norm_natCast_sub_one_add_lt` : for `p ≥ 2` and `M ≥ 2`, `‖(M − 1) + ω‖ < M`, so `ζ_p < 1`
   and `ρ_p < 1` as soon as `N ≥ 2`.
3. The bounds. **`zeta_bound`** : `‖∑_g ω^{h(g)}‖ ≤ ‖(N − 1) + ω‖` for every non-constant `h` on
   a finite type (no group structure is used). **`rho_bound`** : for a finite group `G` with
   `NoHom G (ZMod p)`, a non-constant `h` and arbitrary `a, b, c`,
   `‖∑_{x,y,w} ω^{h(xyw) + a(x,y) + b(x,w) + c(y,w)}‖ ≤ ‖(N³ − 1) + ω‖`. `zeta_bound_avg`,
   `rho_bound_avg` : the normalised forms `|E_g ω^{h(g)}| ≤ ζ_p` and `|E ω^Z| ≤ ρ_p`.
4. `A₅`. `card_alternatingGroup_five` : `|A₅| = 60`. `zeta_bound_alternatingGroup_five`,
   **`rho_bound_alternatingGroup_five`** : the two bounds over `A₅` (with `N = 60`), for every
   prime `p`, through `HostMap.noHom_alternatingGroup_five`.

Comparison with the paper. This is the local lemma (L) of Lemma 3.2′ in HOST-MAP §3.2′, the
degree-1 small-bias lemma (paper, refereed by R12).
- Non-constancy follows the paper: the 8-term identity is the one of `HostMap.degOne_const`
  (Lemma 3.2(a)), and `ψ = h − h(1)` is killed by `Hom(G, K) = 0` in two steps (first
  `B(x, ·) = ψ(x ·) − ψ(x) − ψ(·)`, then `ψ`). It is stated for every abelian group `K`, not only
  `F_p`; "`Z` not constant" is stated as "`Z` takes a value other than `Z(1, 1, 1)`".
- The norm bound uses the paper's pair expansion `|S|² = ∑_{a,b} cos(2π(Z a − Z b)/p)` and the
  paper's estimate `cos(2πd/p) ≤ cos(2π/p)` for `d ≢ 0`. Instead of `∑_s n_s² ≤ (M − 1)² + 1`,
  the pairs with distinct values are counted through the class of one point: if `k` points share
  the value of `a₀`, then `1 ≤ k ≤ M − 1`, at least `2k(M − k) ≥ 2(M − 1)` ordered pairs have
  distinct values, and `|S|² ≤ M² − 2(1 − cos(2π/p))(M − 1) = |M − 1 + ω|²`. The conclusion is
  the paper's.
- The selection and conditioning step (b), the factorisation of the conditional expectation,
  Lemma 2.1 (step (a)), the estimates (c) and (d), and R12's numerical bounds on `ρ_p` for `A₅`
  (`ρ_p ≤ 0.98687, …`) are not in this file.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace AffineLocal

open GadgetCurriculum
open scoped Real

/-! ## Non-constancy of `h(xyw) + a(x, y) + b(x, w) + c(y, w)` -/

section Local

variable {G : Type*} [Group G] {K : Type*} [AddCommGroup K]

/-- Under `NoHom G K`, every map `χ : G → K` with `χ (x * y) = χ x + χ y` vanishes, for every
abelian group `K` (`GadgetCurriculum.NoHom.eq_zero` is the case of a field). -/
theorem eq_zero_of_noHom (hG : NoHom G K) {χ : G → K} (hχ : ∀ x y, χ (x * y) = χ x + χ y)
    (g : G) : χ g = 0 := by
  have h := congrArg (fun f : G →* Multiplicative K => Multiplicative.toAdd (f g))
    (hG (MonoidHom.mk' (fun g => Multiplicative.ofAdd (χ g)) (fun x y => by rw [hχ]; rfl)))
  simpa using h

/-- The 8-term alternating sum of `Z(x, y, w) = h(xyw) + a(x, y) + b(x, w) + c(y, w)`: if `Z` is
constant, the terms in `a`, `b`, `c` cancel and `h` satisfies the identity below. -/
theorem alt_eq_zero {h : G → K} {a b c : G → G → K}
    (hZ : ∀ x y w, h (x * y * w) + a x y + b x w + c y w = h 1 + a 1 1 + b 1 1 + c 1 1)
    (x y w : G) :
    h (x * y * w) - h (x * y) - h (x * w) - h (y * w) + h x + h y + h w - h 1 = 0 := by
  have E2 := hZ x y 1
  have E3 := hZ x 1 w
  have E4 := hZ 1 y w
  have E5 := hZ x 1 1
  have E6 := hZ 1 y 1
  have E7 := hZ 1 1 w
  simp only [mul_one, one_mul] at E2 E3 E4 E5 E6 E7
  linear_combination (norm := abel) hZ x y w - E2 - E3 - E4 + E5 + E6 + E7

/-- **Local lemma (L), non-constancy, constant form.** If `Hom(G, K) = 0` and
`h(xyw) + a(x, y) + b(x, w) + c(y, w)` is constant on `G³`, then `h` is constant. -/
theorem local_const (hG : NoHom G K) (h : G → K) (a b c : G → G → K)
    (hZ : ∀ x y w, h (x * y * w) + a x y + b x w + c y w = h 1 + a 1 1 + b 1 1 + c 1 1) :
    ∀ g, h g = h 1 := by
  have H := alt_eq_zero hZ
  -- `B(x, ·) = ψ(x ·) − ψ(x) − ψ(·)` is additive, hence zero
  have hB : ∀ x y, h (x * y) = h x + h y - h 1 := fun x y => by
    have := eq_zero_of_noHom hG (χ := fun y => h (x * y) - h x - h y + h 1)
      (fun y w => by
        simp only [← mul_assoc]
        linear_combination (norm := abel) H x y w) y
    linear_combination (norm := abel) this
  -- so `ψ = h − h(1)` is additive, hence zero
  intro g
  have := eq_zero_of_noHom hG (χ := fun g => h g - h 1)
    (fun x y => by simp only [hB]; abel) g
  linear_combination (norm := abel) this

/-- **Local lemma (L), non-constancy.** If `Hom(G, K) = 0` and `h` is not constant, then for
all `a, b, c`, the function `h(xyw) + a(x, y) + b(x, w) + c(y, w)` is not constant on `G³`: it
differs somewhere from its value at `(1, 1, 1)`. -/
theorem local_nonconst (hG : NoHom G K) {h : G → K} (hh : ∃ g g', h g ≠ h g')
    (a b c : G → G → K) :
    ∃ x y w, h (x * y * w) + a x y + b x w + c y w ≠ h 1 + a 1 1 + b 1 1 + c 1 1 := by
  by_contra H
  simp only [not_exists, ne_eq, not_not] at H
  obtain ⟨g, g', hne⟩ := hh
  have hc := local_const hG h a b c H
  exact hne (by rw [hc g, hc g'])

end Local

/-! ## The norm bound -/

section Norm

variable {p : ℕ}

/-- `ω ^ n = exp(i · 2πn/p)` for `ω = exp(2πi/p)`. -/
theorem exp_two_pi_div_pow (n : ℕ) :
    Complex.exp (2 * π * Complex.I / p) ^ n = Complex.exp ((2 * π * n / p : ℝ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `‖∑ₐ exp(i tₐ)‖² = ∑ₐ ∑_b cos(tₐ − t_b)`. -/
theorem norm_sq_sum_exp {α : Type*} [Fintype α] (t : α → ℝ) :
    ‖∑ a, Complex.exp (t a * Complex.I)‖ ^ 2 = ∑ a, ∑ b, Real.cos (t a - t b) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]

/-- `‖(M − 1) + ω‖² = (M − 1)² + 2(M − 1) cos(2π/p) + 1`. -/
theorem norm_sq_natCast_sub_one_add (M : ℕ) :
    ‖((M : ℂ) - 1) + Complex.exp (2 * π * Complex.I / p)‖ ^ 2 =
      ((M : ℝ) - 1) ^ 2 + 2 * ((M : ℝ) - 1) * Real.cos (2 * π / p) + 1 := by
  have hω := exp_two_pi_div_pow (p := p) 1
  rw [pow_one, Nat.cast_one, mul_one] at hω
  rw [hω, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
    Complex.exp_ofReal_mul_I_re, Complex.add_im, Complex.sub_im, Complex.natCast_im,
    Complex.one_im, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq (2 * π / p)]

/-- Non-vacuity: for `p ≥ 2` and `M ≥ 2`, `‖(M − 1) + ω‖ < M`. With `M = N` and `M = N³` this
gives `ζ_p < 1` and `ρ_p < 1` for every group of order `N ≥ 2`. -/
theorem norm_natCast_sub_one_add_lt (hp : 2 ≤ p) {M : ℕ} (hM : 2 ≤ M) :
    ‖((M : ℂ) - 1) + Complex.exp (2 * π * Complex.I / p)‖ < M := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hθ0 : 0 < 2 * π / p := by positivity
  have hθ : 2 * π / p < 2 * π := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hcos : Real.cos (2 * π / p) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hθ] at h
    linarith
  rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_sq_natCast_sub_one_add]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < M - 1) (by linarith : 0 < 1 - Real.cos (2 * π / p))]

/-- `cos(2πd/p) ≤ cos(2π/p)` for `1 ≤ d < p`. -/
theorem cos_le_cos_two_pi_div {d : ℕ} (hd : 1 ≤ d) (hdp : d < p) :
    Real.cos (2 * π * d / p) ≤ Real.cos (2 * π / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have key : ∀ e : ℕ, 1 ≤ e → 2 * e ≤ p →
      Real.cos (2 * π * e / p) ≤ Real.cos (2 * π / p) := by
    intro e he1 he2
    have he1' : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have he2' : (2 * e : ℝ) ≤ p := by exact_mod_cast he2
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ hp]
      nlinarith [Real.pi_pos]
    · apply div_le_div_of_nonneg_right _ hp.le
      nlinarith [Real.pi_pos]
  by_cases h2 : 2 * d ≤ p
  · exact key d hd h2
  · -- `cos(2πd/p) = cos(2π(p − d)/p)` and `2(p − d) < p`
    have e : Real.cos (2 * π * d / p) = Real.cos (2 * π * ((p - d : ℕ) : ℝ) / p) := by
      rw [Nat.cast_sub hdp.le, ← Real.cos_two_pi_sub]
      congr 1
      field_simp
    rw [e]
    exact key _ (by omega) (by omega)

variable [NeZero p]

/-- For distinct `u, v ∈ ZMod p`, `cos(2π u/p − 2π v/p) ≤ cos(2π/p)` (representatives in
`[0, p)`). -/
theorem cos_sub_le {u v : ZMod p} (huv : u ≠ v) :
    Real.cos (2 * π * u.val / p - 2 * π * v.val / p) ≤ Real.cos (2 * π / p) := by
  have hne : u.val ≠ v.val := fun h => huv (ZMod.val_injective p h)
  have hu := ZMod.val_lt u
  have hv := ZMod.val_lt v
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← Real.cos_neg, neg_sub]
    convert cos_le_cos_two_pi_div (p := p) (d := v.val - u.val) (by omega) (by omega) using 2
    rw [Nat.cast_sub h.le]
    ring
  · convert cos_le_cos_two_pi_div (p := p) (d := u.val - v.val) (by omega) (by omega) using 2
    rw [Nat.cast_sub h.le]
    ring

/-- **Norm bound.** For a non-constant `Z : α → ZMod p` on a finite type with `M` elements and
`ω = exp(2πi/p)`, `‖∑ₐ ω^{Z a}‖ ≤ ‖(M − 1) + ω‖`. -/
theorem norm_sum_le {α : Type*} [Fintype α] {Z : α → ZMod p} (hZ : ∃ a b, Z a ≠ Z b) :
    ‖∑ a, Complex.exp (2 * π * Complex.I / p) ^ (Z a).val‖ ≤
      ‖((Fintype.card α : ℂ) - 1) + Complex.exp (2 * π * Complex.I / p)‖ := by
  obtain ⟨a₀, a₁, h01⟩ := hZ
  set θ : ℝ := 2 * π / p with hθ
  set M : ℝ := (Fintype.card α : ℝ) with hM
  -- the indicator of the class of `a₀`, and its size `k`
  set χ : α → ℝ := fun a => if Z a = Z a₀ then 1 else 0 with hχ
  set k : ℝ := ∑ a, χ a with hk
  -- pointwise: a pair with distinct values contributes at most `cos θ`
  have hpt : ∀ a b, Real.cos (2 * π * (Z a).val / p - 2 * π * (Z b).val / p) ≤
      1 - (1 - Real.cos θ) * (χ a + χ b - 2 * χ a * χ b) := by
    intro a b
    have h1 := Real.cos_le_one (2 * π * (Z a).val / p - 2 * π * (Z b).val / p)
    simp only [hχ]
    split_ifs with ha hb hb
    · linarith
    · have := cos_sub_le (p := p) (u := Z a) (v := Z b) (by rw [ha]; exact Ne.symm hb)
      linarith
    · have := cos_sub_le (p := p) (u := Z a) (v := Z b) (by rw [hb]; exact ha)
      linarith
    · linarith
  have hsum : ∑ a, ∑ b, (1 - (1 - Real.cos θ) * (χ a + χ b - 2 * χ a * χ b)) =
      M ^ 2 - 2 * (1 - Real.cos θ) * (k * M - k ^ 2) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hk, ← hM]
    ring
  have hχ0 : ∀ a, 0 ≤ χ a := fun a => by simp only [hχ]; split_ifs <;> norm_num
  have hχ1 : ∀ a, 0 ≤ 1 - χ a := fun a => by simp only [hχ]; split_ifs <;> norm_num
  -- `1 ≤ k ≤ M − 1`
  have hk1 : 1 ≤ k := by
    have := Finset.single_le_sum (fun a _ => hχ0 a) (Finset.mem_univ a₀)
    have h0 : χ a₀ = 1 := by simp [hχ]
    rw [hk]
    linarith
  have hk2 : 1 ≤ M - k := by
    have := Finset.single_le_sum (fun a _ => hχ1 a) (Finset.mem_univ a₁)
    have h0 : χ a₁ = 0 := by simp [hχ, Ne.symm h01]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      at this
    rw [hk, hM]
    linarith
  have hc : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [exp_two_pi_div_pow]
  rw [norm_sq_sum_exp, norm_sq_natCast_sub_one_add, ← hθ, ← hM]
  calc ∑ a, ∑ b, Real.cos (2 * π * (Z a).val / p - 2 * π * (Z b).val / p)
      ≤ ∑ a, ∑ b, (1 - (1 - Real.cos θ) * (χ a + χ b - 2 * χ a * χ b)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
    _ = M ^ 2 - 2 * (1 - Real.cos θ) * (k * M - k ^ 2) := hsum
    _ ≤ (M - 1) ^ 2 + 2 * (M - 1) * Real.cos θ + 1 := by
        nlinarith [mul_nonneg (mul_nonneg hc (sub_nonneg.2 hk1)) (sub_nonneg.2 hk2)]

/-- **Norm bound, `p = 2`.** For a non-constant `Z : α → ZMod 2`, `ω = −1` and
`‖∑ₐ (−1)^{Z a}‖ ≤ M − 2`. -/
theorem norm_sum_le_two {α : Type*} [Fintype α] {Z : α → ZMod 2} (hZ : ∃ a b, Z a ≠ Z b) :
    ‖∑ a, (-1 : ℂ) ^ (Z a).val‖ ≤ (Fintype.card α : ℝ) - 2 := by
  have hω : Complex.exp (2 * π * Complex.I / (2 : ℕ)) = -1 := by
    rw [← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have h := norm_sum_le hZ
  rw [hω] at h
  have h2 : (2 : ℝ) ≤ Fintype.card α := by
    obtain ⟨a, b, hab⟩ := hZ
    exact_mod_cast Fintype.one_lt_card_iff.2 ⟨a, b, fun e => hab (e ▸ rfl)⟩
  have e : ((Fintype.card α : ℂ) - 1) + -1 = (((Fintype.card α : ℝ) - 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rwa [e, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h

end Norm

/-! ## The bounds `ζ_p` and `ρ_p` -/

section Bounds

variable {p : ℕ} [NeZero p]

/-- **`ζ_p` bound.** For a finite type `G` and a non-constant `h : G → ZMod p`,
`‖∑_g ω^{h(g)}‖ ≤ ‖(|G| − 1) + ω‖`. -/
theorem zeta_bound {G : Type*} [Fintype G] {h : G → ZMod p} (hh : ∃ g g', h g ≠ h g') :
    ‖∑ g, Complex.exp (2 * π * Complex.I / p) ^ (h g).val‖ ≤
      ‖((Fintype.card G : ℂ) - 1) + Complex.exp (2 * π * Complex.I / p)‖ :=
  norm_sum_le hh

/-- **`ρ_p` bound (local lemma (L)).** For a finite group `G` with `Hom(G, Z_p) = 0`, a
non-constant `h : G → ZMod p` and arbitrary `a, b, c : G → G → ZMod p`,
`‖∑_{x,y,w} ω^{h(xyw) + a(x,y) + b(x,w) + c(y,w)}‖ ≤ ‖(|G|³ − 1) + ω‖`. -/
theorem rho_bound {G : Type*} [Group G] [Fintype G] (hG : NoHom G (ZMod p)) {h : G → ZMod p}
    (hh : ∃ g g', h g ≠ h g') (a b c : G → G → ZMod p) :
    ‖∑ x, ∑ y, ∑ w,
        Complex.exp (2 * π * Complex.I / p) ^ (h (x * y * w) + a x y + b x w + c y w).val‖ ≤
      ‖((Fintype.card G : ℂ) ^ 3 - 1) + Complex.exp (2 * π * Complex.I / p)‖ := by
  obtain ⟨x, y, w, hne⟩ := local_nonconst hG hh a b c
  have H := norm_sum_le (α := G × G × G)
    (Z := fun q => h (q.1 * q.2.1 * q.2.2) + a q.1 q.2.1 + b q.1 q.2.2 + c q.2.1 q.2.2)
    ⟨(x, y, w), (1, 1, 1), by simpa using hne⟩
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] at H
  convert H using 4
  ring

/-- **`ζ_p` bound, normalised:** `|E_g ω^{h(g)}| ≤ ζ_p = ‖(N − 1) + ω‖ / N`. -/
theorem zeta_bound_avg {G : Type*} [Fintype G] {h : G → ZMod p} (hh : ∃ g g', h g ≠ h g') :
    ‖(∑ g, Complex.exp (2 * π * Complex.I / p) ^ (h g).val) / Fintype.card G‖ ≤
      ‖((Fintype.card G : ℂ) - 1) + Complex.exp (2 * π * Complex.I / p)‖ / Fintype.card G := by
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (zeta_bound hh) (Nat.cast_nonneg _)

/-- **`ρ_p` bound, normalised:** `|E ω^Z| ≤ ρ_p = ‖(N³ − 1) + ω‖ / N³`. -/
theorem rho_bound_avg {G : Type*} [Group G] [Fintype G] (hG : NoHom G (ZMod p))
    {h : G → ZMod p} (hh : ∃ g g', h g ≠ h g') (a b c : G → G → ZMod p) :
    ‖(∑ x, ∑ y, ∑ w,
        Complex.exp (2 * π * Complex.I / p) ^ (h (x * y * w) + a x y + b x w + c y w).val) /
        (Fintype.card G : ℂ) ^ 3‖ ≤
      ‖((Fintype.card G : ℂ) ^ 3 - 1) + Complex.exp (2 * π * Complex.I / p)‖ /
        (Fintype.card G : ℝ) ^ 3 := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (rho_bound hG hh a b c) (by positivity)

end Bounds

/-! ## `A₅` -/

section Alternating

variable {p : ℕ} [Fact p.Prime]

/-- `|A₅| = 60`. -/
theorem card_alternatingGroup_five : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  rfl

/-- **`ζ_p` over `A₅`.** For non-constant `h : A₅ → ZMod p`, `‖∑_g ω^{h(g)}‖ ≤ ‖(60 − 1) + ω‖`. -/
theorem zeta_bound_alternatingGroup_five {h : alternatingGroup (Fin 5) → ZMod p}
    (hh : ∃ g g', h g ≠ h g') :
    ‖∑ g, Complex.exp (2 * π * Complex.I / p) ^ (h g).val‖ ≤
      ‖((60 : ℂ) - 1) + Complex.exp (2 * π * Complex.I / p)‖ := by
  have H := zeta_bound hh
  rwa [card_alternatingGroup_five, Nat.cast_ofNat] at H

/-- **`ρ_p` over `A₅`** (local lemma (L) for `G = A₅`, `p` prime). For non-constant
`h : A₅ → ZMod p` and arbitrary `a, b, c : A₅ → A₅ → ZMod p`,
`‖∑_{x,y,w} ω^{h(xyw) + a(x,y) + b(x,w) + c(y,w)}‖ ≤ ‖(60³ − 1) + ω‖`. -/
theorem rho_bound_alternatingGroup_five {h : alternatingGroup (Fin 5) → ZMod p}
    (hh : ∃ g g', h g ≠ h g')
    (a b c : alternatingGroup (Fin 5) → alternatingGroup (Fin 5) → ZMod p) :
    ‖∑ x, ∑ y, ∑ w,
        Complex.exp (2 * π * Complex.I / p) ^ (h (x * y * w) + a x y + b x w + c y w).val‖ ≤
      ‖((60 : ℂ) ^ 3 - 1) + Complex.exp (2 * π * Complex.I / p)‖ := by
  have H := rho_bound HostMap.noHom_alternatingGroup_five hh a b c
  rwa [card_alternatingGroup_five, Nat.cast_ofNat] at H

end Alternating

end AffineLocal

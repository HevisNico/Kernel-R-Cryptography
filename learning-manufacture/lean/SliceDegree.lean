import KUniform
import HostMap
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Function.DependsOn

/-! # The slice degree bound: dual distance, restriction injectivity and transfer to the slice

Formalises the algebraic and combinatorial core of the degree bound for the image of the host
map, HOST-MAP §3 (the slice degree bound). If every small set of constraints has a private
variable, the incidence code of the host has large dual distance; on a code of dual distance
`> 2d`, a function of degree `≤ d` that vanishes on the code vanishes everywhere; and on inputs
from a cyclic subgroup `ι(ZMod q) ≤ G` the host map is the incidence map over `ZMod q`. Together:
a function of one-hot degree `≤ d` on `G^m` that vanishes on `Im F_H` vanishes on the whole slice
`ι(ZMod q)^m`, so the indicator of `Im F_H` has one-hot degree `> d` as soon as the slice is not
contained in `Im F_H`, which a propagation count guarantees. A non-vanishing bound for one-hot
degree and the pull-back along the incidence map give, in the same setting, a lower bound on the
density of non-vanishing of `P ∘ M`. It reuses `hostMap` and `incidence` from `HostMap.lean`
(namespace `HostMap`) and `privates` from `KUniform.lean` (namespace `KUniform`).

Setting. `G` is a group, the host has `m` constraints over `n` variables with scopes
`W : Fin m → Fin 3 → Fin n`, and `F_H = hostMap W`, `F_H(z)_j = z (W j 0) * z (W j 1) * z (W j 2)`.
`privates W I` is `P(I)`, the variables of `I`-degree `1`. `incR R W` is the incidence matrix `M`
over any semiring `R` (`M_{j,v}` = number of positions of `v` in the scope of `j`;
`incR_eq_incidence` : over a field it is `incidence K W`), and `supp a = {i | a_i ≠ 0}`. For the
characters, `q ≥ 1` (`NeZero q`), `F` is a field and `ω ∈ F` a primitive `q`-th root of unity
(`IsPrimitiveRoot ω q`); `chr q ω a` is the character `χ_a(w) = ω^{a·w}` of `(ZMod q)^κ`, with
`a·w = a ⬝ᵥ w = ∑_i a_i w_i ∈ ZMod q` (the exponent is read through `ZMod.val`).
`juntaDeg F X κ d` is one-hot degree `≤ d`: the span of the functions `(κ → X) → F` that depend
only on the coordinates in some `T ⊆ κ` with `|T| ≤ d` (Mathlib's `DependsOn`).
`fourierDeg q ω κ d` is Fourier degree `≤ d`: the span of the `χ_a` with `|supp a| ≤ d`.
`code q W` is the code `C = Im M ≤ (ZMod q)^m`, `M = incR (ZMod q) W`. `ι` is a homomorphism
`Multiplicative (ZMod q) →* G`; the slice is the set of `y : G^m` with every `y_j ∈ ι(ZMod q)`.
`Reached W R` (inductive) is propagation from a set `R` of variables: a variable is reached if it
lies in `R` or sits at a position of a constraint whose two other positions are reached;
`stage W R t` are the stages of propagation.

Main results
1. Dual distance from private variables (B). `eq_zero_of_vecMul_eq_zero` : if every scope is
   injective and every nonempty set `I` of at most `k` constraints has a private variable, every
   `λ` with `λ M = 0` over any semiring and `|supp λ| ≤ k` is zero;
   `eq_zero_of_vecMul_incidence` : the same for `incidence K W` over a field;
   `lt_card_supp_of_orthogonal` : over `ZMod q`, every nonzero `a` with `a·c = 0` for all
   `c ∈ code q W` has `|supp a| > k`.
2. Restriction injectivity (A). `chr_injective`, `linearIndependent_chr`, `span_chr_eq_top` : the
   `q^{|κ|}` characters of `(ZMod q)^κ` are distinct, linearly independent and span all functions
   `(ZMod q)^κ → F`; `juntaDeg_le_fourierDeg` : one-hot degree `≤ d` implies Fourier degree
   `≤ d`; `eq_zero_of_mem_fourierDeg` : for a subgroup `C ≤ (ZMod q)^κ` such that every nonzero
   `a` with `a·c = 0` on `C` has `|supp a| > 2d`, a function of Fourier degree `≤ d` vanishing on
   `C` is zero; `eq_zero_of_mem_juntaDeg` : the same for one-hot degree `≤ d`.
3. Transfer to the slice (C). `hostMap_comp_hom` : `F_H(ι ∘ z) = ι ∘ (M z)` for
   `z : Fin n → ZMod q`; `image_range_incR_subset` : `ι(Im M) ⊆ Im F_H` (coordinatewise).
4. The slice degree bound (D). `eq_zero_on_slice` : with injective scopes, private variables for
   all nonempty sets of at most `k` constraints and `2d ≤ k`, every `Q : G^m → F` of one-hot
   degree `≤ d` vanishing on `Im F_H` vanishes on the slice; `ne_indicator_range` : if moreover
   some point of the slice is not in `Im F_H`, no function of one-hot degree `≤ d` equals the
   indicator of `Im F_H`.
5. The counting bound (E). `ncard_slice_range_le` : if every variable is reached from `R`, at most
   `|G|^{|R|} q^{n − |R|}` points of the slice lie in `Im F_H` (`exists_mem_stage`,
   `exists_entry`, and the latin cancellation `eq_of_hostMap_eq`);
   `ne_indicator_range_of_card` : for injective `ι`, if `|G|^{|R|} q^{n − |R|} < q^m`, the
   indicator of `Im F_H` has one-hot degree `> d` under the hypotheses of (D).
6. Non-vanishing bound for one-hot degree (F). `card_pow_le_ncard_mul` : for a finite nonempty `X`
   and any field `F`, a nonzero `f : X^n → F` of one-hot degree `≤ D` satisfies
   `|X|^n ≤ |{x | f x ≠ 0}| · |X|^D`. By induction on `n`: `fixFirst_mem_juntaDeg` (fixing the
   first coordinate keeps one-hot degree `≤ D`), `fixFirst_sub_mem_juntaDeg` (the difference of
   two fixings has one-hot degree `≤ D − 1`), `eq_of_mem_juntaDeg_zero` (degree `0` is constant).
7. Pull-back along the incidence map (G). `comp_mulVec_mem_juntaDeg` : if `P` has one-hot degree
   `≤ d` on `(ZMod q)^m`, then `x ↦ P(M x)` has one-hot degree `≤ 3d` on `(ZMod q)^n`;
   `card_pow_le_ncard_comp_mulVec` : under the hypotheses of (D), a nonzero `P` of one-hot degree
   `≤ d` on `(ZMod q)^m` satisfies `q^n ≤ |{x | P(M x) ≠ 0}| · q^{3d}`, so `P ∘ M` is nonzero on
   a fraction `≥ q^{−3d}` of `(ZMod q)^n`.

Comparison with the paper
- (B) holds over every semiring: at a private variable `v` of `supp λ`, lying in the constraint
  `j` only, `(λ M)_v = λ_j` exactly, so no hypothesis on zero divisors is needed.
- (A) holds for every `q ≥ 1` and every field containing a primitive `q`-th root of unity. The
  inclusion of juntas in Fourier degree is proved by a dimension count instead of the explicit
  inversion formula: the `q^{|T|}` characters of `(ZMod q)^T` are linearly independent
  (linear independence of characters, `linearIndependent_monoidHom`), so they span the
  `q^{|T|}`-dimensional space of functions. The same lemma, applied to the characters of the
  group `C`, gives the independence of the restrictions to `C`.
- (D) does not use the injectivity of `ι`, nor does the count (E); injectivity is used only in
  `ne_indicator_range_of_card`, to give the slice `q^m` points.
- (F) needs no root of unity: it holds over every field and every finite nonempty alphabet. It
  is proved by induction on `n`, splitting on whether the two fixings of the first coordinate
  differ, instead of through the anchored decomposition.
- (G) is stated for `incR (ZMod q) W`, which is `incidence (ZMod q) W` when `ZMod q` is a field
  (`incR_eq_incidence`); `incidence` itself is only defined over a field.
- The private-variable hypothesis and the propagation hypothesis are assumptions here; their
  verification on concrete or random hosts is not formalised.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace SliceDegree

open Finset Matrix HostMap KUniform

/-! ## Supports -/

section Support

variable {κ R : Type*} [Fintype κ]

/-- The support `supp a = {i | a_i ≠ 0}` of a vector. -/
def supp [Zero R] [DecidableEq R] (a : κ → R) : Finset κ :=
  univ.filter fun i => a i ≠ 0

@[simp] theorem mem_supp [Zero R] [DecidableEq R] {a : κ → R} {i : κ} :
    i ∈ supp a ↔ a i ≠ 0 := by
  simp [supp]

theorem supp_eq_empty [Zero R] [DecidableEq R] {a : κ → R} : supp a = ∅ ↔ a = 0 := by
  simp [supp, Finset.filter_eq_empty_iff, funext_iff]

/-- `|supp (a − b)| ≤ |supp a| + |supp b|`. -/
theorem card_supp_sub_le [DecidableEq κ] [AddGroup R] [DecidableEq R] (a b : κ → R) :
    (supp (a - b)).card ≤ (supp a).card + (supp b).card := by
  refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
  simp only [mem_supp, Pi.sub_apply, Finset.mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (by rw [h.1, h.2, sub_zero])

end Support

/-! ## The incidence matrix over a semiring -/

section Incidence

variable {n m : ℕ}

/-- The incidence matrix `M` of the host over a semiring `R`: `M_{j,v}` is the number of
positions of `v` in the scope of `j` (the matrix `incidence K W` of `HostMap.lean`, for every
`R`). -/
def incR (R : Type*) [Semiring R] (W : Fin m → Fin 3 → Fin n) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun j v => ∑ r : Fin 3, if W j r = v then 1 else 0

/-- Over a field, `incR` is `HostMap.incidence`. -/
theorem incR_eq_incidence (K : Type*) [Field K] (W : Fin m → Fin 3 → Fin n) :
    incR K W = incidence K W := rfl

variable {R : Type*} [Semiring R] {W : Fin m → Fin 3 → Fin n}

/-- `M_{j,v} = 1` if `v` lies in the injective scope of `j`. -/
theorem incR_apply_of_mem {j : Fin m} {v : Fin n} (hj : Function.Injective (W j))
    (hv : ∃ r, W j r = v) : incR R W j v = 1 := by
  obtain ⟨r₀, rfl⟩ := hv
  simp only [incR, Matrix.of_apply, hj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `M_{j,v} = 0` if `v` is not in the scope of `j`. -/
theorem incR_apply_of_not_mem {j : Fin m} {v : Fin n} (hv : ¬ ∃ r, W j r = v) :
    incR R W j v = 0 := by
  simp only [not_exists] at hv
  simp [incR, hv]

/-- `(M t)_j = t_{W(j,0)} + t_{W(j,1)} + t_{W(j,2)}`. -/
theorem incR_mulVec (W : Fin m → Fin 3 → Fin n) (t : Fin n → R) (j : Fin m) :
    (incR R W *ᵥ t) j = t (W j 0) + t (W j 1) + t (W j 2) := by
  simp only [incR, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Fin.sum_univ_three]

end Incidence

/-! ## (B) Dual distance from private variables -/

section DualDistance

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **Dual distance from private variables** (B). If every scope is injective and every
nonempty set of at most `k` constraints has a private variable, then every `λ` with `λ M = 0`
over a semiring and `|supp λ| ≤ k` is zero. -/
theorem eq_zero_of_vecMul_eq_zero {R : Type*} [Semiring R] [DecidableEq R]
    (hW : ∀ j, Function.Injective (W j)) {k : ℕ}
    (hpriv : ∀ I : Finset (Fin m), I.Nonempty → I.card ≤ k → (privates W I).Nonempty)
    {lam : Fin m → R} (hlam : lam ᵥ* incR R W = 0) (hk : (supp lam).card ≤ k) : lam = 0 := by
  by_contra hne
  have hS : (supp lam).Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hne (supp_eq_empty.1 h)
  obtain ⟨v, hv⟩ := hpriv _ hS hk
  rw [mem_privates, degIn, Finset.card_eq_one] at hv
  obtain ⟨j₀, hj₀⟩ := hv
  have hmem : ∀ j, (j ∈ supp lam ∧ ∃ r, W j r = v) ↔ j = j₀ := fun j => by
    rw [← Finset.mem_singleton, ← hj₀, Finset.mem_filter]
  have h₀ := (hmem j₀).2 rfl
  have key : (lam ᵥ* incR R W) v = lam j₀ := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single j₀]
    · rw [incR_apply_of_mem (hW j₀) h₀.2, mul_one]
    · intro j _ hj
      by_cases hl : lam j = 0
      · rw [hl, zero_mul]
      · rw [incR_apply_of_not_mem fun h => hj ((hmem j).1 ⟨mem_supp.2 hl, h⟩), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  rw [hlam, Pi.zero_apply] at key
  exact mem_supp.1 h₀.1 key.symm

/-- **Dual distance from private variables** (B), for the incidence matrix `incidence K W` of
`HostMap.lean` over a field `K`. -/
theorem eq_zero_of_vecMul_incidence {K : Type*} [Field K] [DecidableEq K]
    (hW : ∀ j, Function.Injective (W j)) {k : ℕ}
    (hpriv : ∀ I : Finset (Fin m), I.Nonempty → I.card ≤ k → (privates W I).Nonempty)
    {lam : Fin m → K} (hlam : lam ᵥ* incidence K W = 0) (hk : (supp lam).card ≤ k) :
    lam = 0 :=
  eq_zero_of_vecMul_eq_zero hW hpriv hlam hk

end DualDistance

/-! ## Characters of `(ZMod q)^κ` -/

section Characters

variable {F : Type*} [Field F]

/-- The character `χ_a(w) = ω^{a·w}` of `(ZMod q)^κ`, with `a·w = ∑_i a_i w_i ∈ ZMod q`. -/
def chr {κ : Type*} [Fintype κ] (q : ℕ) (ω : F) (a w : κ → ZMod q) : F :=
  ω ^ (a ⬝ᵥ w).val

variable {q : ℕ} {ω : F} {κ : Type*} [Fintype κ]

theorem chr_zero (a : κ → ZMod q) : chr q ω a 0 = 1 := by
  simp [chr]

variable [NeZero q]

/-- `χ_a(w + w') = χ_a(w) χ_a(w')`. -/
theorem chr_add (hω : IsPrimitiveRoot ω q) (a w w' : κ → ZMod q) :
    chr q ω a (w + w') = chr q ω a w * chr q ω a w' := by
  have e : ∀ x, chr q ω a x = AddChar.zmodChar q hω.pow_eq_one (a ⬝ᵥ x) := fun _ => rfl
  rw [e, e, e, dotProduct_add, AddChar.map_add_eq_mul]

/-- `x ↦ ω^x` is injective on `ZMod q`. -/
theorem pow_val_injective (hω : IsPrimitiveRoot ω q) :
    Function.Injective fun x : ZMod q => ω ^ x.val := fun x y h =>
  ZMod.val_injective q (hω.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) h)

/-- The character `χ_a` as a monoid hom on `Multiplicative ((ZMod q)^κ)`. -/
def chrHom (hω : IsPrimitiveRoot ω q) (a : κ → ZMod q) : Multiplicative (κ → ZMod q) →* F where
  toFun w := chr q ω a (Multiplicative.toAdd w)
  map_one' := chr_zero a
  map_mul' _ _ := chr_add hω a _ _

variable [DecidableEq κ]

/-- Distinct characters of `(ZMod q)^κ` are distinct functions. -/
theorem chr_injective (hω : IsPrimitiveRoot ω q) :
    Function.Injective (chr (κ := κ) q ω) := by
  intro a b h
  funext i
  have := congrFun h (Pi.single i 1)
  simp only [chr, dotProduct_single, mul_one] at this
  exact pow_val_injective hω this

/-- The characters of `(ZMod q)^κ` are linearly independent. -/
theorem linearIndependent_chr (hω : IsPrimitiveRoot ω q) :
    LinearIndependent F (chr (κ := κ) q ω) := by
  have hφ : Function.Injective (chrHom (κ := κ) hω) := fun a b h =>
    chr_injective hω (funext fun w => DFunLike.congr_fun h (Multiplicative.ofAdd w))
  exact (linearIndependent_monoidHom (Multiplicative (κ → ZMod q)) F).comp _ hφ

/-- The characters of `(ZMod q)^κ` span all functions `(ZMod q)^κ → F`. -/
theorem span_chr_eq_top (hω : IsPrimitiveRoot ω q) :
    Submodule.span F (Set.range (chr (κ := κ) q ω)) = ⊤ :=
  (linearIndependent_chr hω).span_eq_top_of_card_eq_finrank'
    (Module.finrank_fintype_fun_eq_card F).symm

end Characters

/-! ## One-hot degree and Fourier degree -/

section Degree

/-- **One-hot degree `≤ d`.** The span of the functions `(κ → X) → F` that depend only on the
coordinates in some `T ⊆ κ` with `|T| ≤ d`. -/
def juntaDeg (F : Type*) [Field F] (X κ : Type*) (d : ℕ) : Submodule F ((κ → X) → F) :=
  Submodule.span F {f | ∃ T : Finset κ, T.card ≤ d ∧ DependsOn f (T : Set κ)}

variable {F : Type*} [Field F]

/-- **Fourier degree `≤ d`.** The span of the characters `χ_a` with `|supp a| ≤ d`. -/
def fourierDeg (q : ℕ) (ω : F) (κ : Type*) [Fintype κ] (d : ℕ) :
    Submodule F ((κ → ZMod q) → F) :=
  Submodule.span F (Set.range fun a : {a : κ → ZMod q // (supp a).card ≤ d} => chr q ω a.1)

variable {q : ℕ} {ω : F} {κ : Type*} [DecidableEq κ]

/-- Extension by `0` of a vector on `T ⊆ κ`. -/
def ext0 (T : Finset κ) (s : T → ZMod q) : κ → ZMod q :=
  fun i => if h : i ∈ T then s ⟨i, h⟩ else 0

@[simp] theorem ext0_coe (T : Finset κ) (s : T → ZMod q) (i : T) : ext0 T s i = s i := by
  simp [ext0]

theorem ext0_of_not_mem {T : Finset κ} (s : T → ZMod q) {i : κ} (h : i ∉ T) :
    ext0 T s i = 0 := by
  simp [ext0, h]

variable [Fintype κ]

/-- `(ext0 s)·w = s·(w|_T)`. -/
theorem ext0_dotProduct (T : Finset κ) (s : T → ZMod q) (w : κ → ZMod q) :
    ext0 T s ⬝ᵥ w = s ⬝ᵥ fun i : T => w i := by
  simp only [dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ T) fun i _ hi => by
    rw [ext0_of_not_mem s hi, zero_mul], ← Finset.sum_coe_sort T]
  simp

theorem supp_ext0_subset (T : Finset κ) (s : T → ZMod q) : supp (ext0 T s) ⊆ T := by
  intro i hi
  by_contra h
  simp [ext0, h] at hi

variable [NeZero q]

/-- **Juntas have Fourier degree `≤ d`.** A function depending only on the coordinates in `T`,
`|T| ≤ d`, is a combination of characters `χ_a` with `supp a ⊆ T`. -/
theorem juntaDeg_le_fourierDeg (hω : IsPrimitiveRoot ω q) (d : ℕ) :
    juntaDeg F (ZMod q) κ d ≤ fourierDeg q ω κ d := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨T, hT, hf⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1
    ((span_chr_eq_top (κ := T) hω).symm ▸ Submodule.mem_top (x := fun u => f (ext0 T u)))
  have hfe : f = ∑ s, c s • chr q ω (ext0 T s) := by
    funext w
    have h1 : f w = f (ext0 T fun i : T => w i) :=
      hf fun i hi => by simp [ext0, Finset.mem_coe.1 hi]
    rw [h1, show f (ext0 T fun i : T => w i) = (fun u => f (ext0 T u)) (fun i : T => w i)
      from rfl, ← hc]
    simp [Finset.sum_apply, chr, ext0_dotProduct]
  rw [hfe]
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨ext0 T s, (Finset.card_le_card (supp_ext0_subset T s)).trans hT⟩, rfl⟩

end Degree

/-! ## (A) Restriction injectivity -/

section Restriction

variable {F : Type*} [Field F] {q : ℕ} [NeZero q] {ω : F} {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **Restriction injectivity** (A). Let `C ≤ (ZMod q)^κ` be a subgroup such that every nonzero
`a` with `a·c = 0` for all `c ∈ C` has `|supp a| > 2d`. A function of Fourier degree `≤ d` that
vanishes on `C` vanishes everywhere. -/
theorem eq_zero_of_mem_fourierDeg (hω : IsPrimitiveRoot ω q) (C : AddSubgroup (κ → ZMod q))
    {d : ℕ} (hC : ∀ a : κ → ZMod q, a ≠ 0 → (∀ c ∈ C, a ⬝ᵥ c = 0) → 2 * d < (supp a).card)
    {f : (κ → ZMod q) → F} (hf : f ∈ fourierDeg q ω κ d) (h0 : ∀ c ∈ C, f c = 0) : f = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hf
  let ψ : {a : κ → ZMod q // (supp a).card ≤ d} → (Multiplicative C →* F) :=
    fun a => (chrHom hω a.1).comp (AddMonoidHom.toMultiplicative C.subtype)
  have hψ : Function.Injective ψ := by
    intro a b h
    have hab : ∀ x ∈ C, (a.1 - b.1) ⬝ᵥ x = 0 := fun x hx => by
      have := DFunLike.congr_fun h (Multiplicative.ofAdd ⟨x, hx⟩)
      rw [sub_dotProduct, sub_eq_zero]
      exact pow_val_injective hω this
    by_contra hne
    have hne' : a.1 - b.1 ≠ 0 := fun h' => hne (Subtype.ext (sub_eq_zero.1 h'))
    have := hC _ hne' hab
    have := card_supp_sub_le a.1 b.1
    have := a.2
    have := b.2
    omega
  have hli := (linearIndependent_monoidHom (Multiplicative C) F).comp ψ hψ
  have hzero := Fintype.linearIndependent_iff.1 hli c (funext fun x => by
    have := h0 _ (Multiplicative.toAdd x).2
    simpa [Finset.sum_apply, ψ, chrHom] using this)
  simp [hzero]

/-- **Restriction injectivity for juntas** (A). Under the hypothesis of
`eq_zero_of_mem_fourierDeg`, a function of one-hot degree `≤ d` vanishing on `C` is zero. -/
theorem eq_zero_of_mem_juntaDeg (hω : IsPrimitiveRoot ω q) (C : AddSubgroup (κ → ZMod q))
    {d : ℕ} (hC : ∀ a : κ → ZMod q, a ≠ 0 → (∀ c ∈ C, a ⬝ᵥ c = 0) → 2 * d < (supp a).card)
    {f : (κ → ZMod q) → F} (hf : f ∈ juntaDeg F (ZMod q) κ d) (h0 : ∀ c ∈ C, f c = 0) :
    f = 0 :=
  eq_zero_of_mem_fourierDeg hω C hC (juntaDeg_le_fourierDeg hω d hf) h0

end Restriction

/-! ## (C) Transfer to the slice -/

section Slice

variable {n m q : ℕ} {G : Type*} [Group G]

/-- **Transfer to the slice** (C). On inputs `ι ∘ z` with `z : Fin n → ZMod q`, the host map is
the incidence map over `ZMod q`: `F_H(ι ∘ z) = ι ∘ (M z)`. -/
theorem hostMap_comp_hom (ι : Multiplicative (ZMod q) →* G) (W : Fin m → Fin 3 → Fin n)
    (z : Fin n → ZMod q) :
    hostMap W (fun v => ι (Multiplicative.ofAdd (z v))) =
      fun j => ι (Multiplicative.ofAdd ((incR (ZMod q) W *ᵥ z) j)) := by
  funext j
  simp only [hostMap_apply, incR_mulVec, ofAdd_add, map_mul]

/-- The image of `M` over `ZMod q`, mapped by `ι` coordinatewise, lies in `Im F_H`. -/
theorem image_range_incR_subset (ι : Multiplicative (ZMod q) →* G)
    (W : Fin m → Fin 3 → Fin n) :
    (fun c j => ι (Multiplicative.ofAdd (c j))) '' Set.range (incR (ZMod q) W *ᵥ ·) ⊆
      Set.range (hostMap W) := by
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨_, hostMap_comp_hom ι W z⟩

/-- The code `C = Im M ≤ (ZMod q)^m`, the image of the incidence matrix over `ZMod q`. -/
def code (q : ℕ) (W : Fin m → Fin 3 → Fin n) : AddSubgroup (Fin m → ZMod q) :=
  (LinearMap.range (incR (ZMod q) W).mulVecLin).toAddSubgroup

theorem mem_code {W : Fin m → Fin 3 → Fin n} {c : Fin m → ZMod q} :
    c ∈ code q W ↔ ∃ z, incR (ZMod q) W *ᵥ z = c := by
  simp [code]

/-- **The dual distance of `C`** (B over `ZMod q`). Under the private-variable hypothesis, every
nonzero `a` orthogonal to `C = Im M` has `|supp a| > k`. -/
theorem lt_card_supp_of_orthogonal {W : Fin m → Fin 3 → Fin n}
    (hW : ∀ j, Function.Injective (W j)) {k : ℕ}
    (hpriv : ∀ I : Finset (Fin m), I.Nonempty → I.card ≤ k → (privates W I).Nonempty)
    {a : Fin m → ZMod q} (ha : a ≠ 0) (hC : ∀ c ∈ code q W, a ⬝ᵥ c = 0) :
    k < (supp a).card := by
  have hlam : a ᵥ* incR (ZMod q) W = 0 := by
    funext v
    have := hC _ (mem_code.2 ⟨Pi.single v 1, rfl⟩)
    rwa [dotProduct_mulVec, dotProduct_single, mul_one] at this
  by_contra h
  exact ha (eq_zero_of_vecMul_eq_zero hW hpriv hlam (not_lt.1 h))

end Slice

/-! ## (D) The slice degree bound -/

section Conclusion

variable {n m q : ℕ} {G : Type*} [Group G] {F : Type*} [Field F]

/-- One-hot degree is preserved by the coordinatewise substitution `w ↦ g ∘ w`. -/
theorem comp_mem_juntaDeg {X Y κ : Type*} (g : X → Y) {d : ℕ} {Q : (κ → Y) → F}
    (hQ : Q ∈ juntaDeg F Y κ d) : (fun w => Q fun i => g (w i)) ∈ juntaDeg F X κ d := by
  have hle : juntaDeg F Y κ d ≤
      (juntaDeg F X κ d).comap (LinearMap.funLeft F F fun (w : κ → X) i => g (w i)) := by
    refine Submodule.span_le.2 ?_
    rintro f ⟨T, hT, hf⟩
    refine Submodule.subset_span ⟨T, hT, fun w w' h => hf fun i hi => ?_⟩
    simp [h i hi]
  exact hle hQ

/-- Constants have one-hot degree `0`. -/
theorem const_mem_juntaDeg {X κ : Type*} (d : ℕ) (b : F) :
    (fun _ => b : (κ → X) → F) ∈ juntaDeg F X κ d :=
  Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩

variable [NeZero q] {ω : F}

/-- **The slice degree bound** (D). Host with injective scopes in which every nonempty set of
at most `k` constraints has a private variable, `2d ≤ k`, `ω ∈ F` a primitive `q`-th root of
unity and `ι : ZMod q → G` a homomorphism. A function `Q : G^m → F` of one-hot degree `≤ d` that
vanishes on `Im F_H` vanishes at every `y` with all `y_j ∈ ι(ZMod q)`. -/
theorem eq_zero_on_slice (hω : IsPrimitiveRoot ω q) (ι : Multiplicative (ZMod q) →* G)
    {W : Fin m → Fin 3 → Fin n} (hW : ∀ j, Function.Injective (W j)) {k d : ℕ}
    (hpriv : ∀ I : Finset (Fin m), I.Nonempty → I.card ≤ k → (privates W I).Nonempty)
    (hdk : 2 * d ≤ k) {Q : (Fin m → G) → F} (hQ : Q ∈ juntaDeg F G (Fin m) d)
    (hQ0 : ∀ y ∈ Set.range (hostMap W), Q y = 0) {y : Fin m → G}
    (hy : ∀ j, y j ∈ Set.range ι) : Q y = 0 := by
  have hf := comp_mem_juntaDeg (fun x : ZMod q => ι (Multiplicative.ofAdd x)) hQ
  have h0 := eq_zero_of_mem_juntaDeg hω (code q W)
    (fun a ha hC => lt_of_lt_of_le' (lt_card_supp_of_orthogonal hW hpriv ha hC) hdk) hf
    (fun c hc => by
      obtain ⟨z, rfl⟩ := mem_code.1 hc
      exact hQ0 _ ⟨_, hostMap_comp_hom ι W z⟩)
  have hy' : y = fun j => ι (Multiplicative.ofAdd (Multiplicative.toAdd (hy j).choose)) :=
    funext fun j => by simpa using (hy j).choose_spec.symm
  rw [hy']
  exact congrFun h0 _

/-- **The indicator of `Im F_H` has one-hot degree `> d`** (D). Under the hypotheses of
`eq_zero_on_slice`, if some `y` with all `y_j ∈ ι(ZMod q)` is not in `Im F_H`, then no function
of one-hot degree `≤ d` equals the indicator of `Im F_H`. -/
theorem ne_indicator_range (hω : IsPrimitiveRoot ω q) (ι : Multiplicative (ZMod q) →* G)
    {W : Fin m → Fin 3 → Fin n} (hW : ∀ j, Function.Injective (W j)) {k d : ℕ}
    (hpriv : ∀ I : Finset (Fin m), I.Nonempty → I.card ≤ k → (privates W I).Nonempty)
    (hdk : 2 * d ≤ k) {y : Fin m → G} (hy : ∀ j, y j ∈ Set.range ι)
    (hny : y ∉ Set.range (hostMap W)) :
    ∀ Q ∈ juntaDeg F G (Fin m) d, Q ≠ (Set.range (hostMap W)).indicator 1 := by
  rintro Q hQ rfl
  have h1 := Submodule.sub_mem _ (const_mem_juntaDeg d 1) hQ
  have := eq_zero_on_slice hω ι hW hpriv hdk h1 (fun x hx => by
    simp [Set.indicator_of_mem hx]) hy
  simp [Set.indicator_of_notMem hny] at this

end Conclusion

/-! ## (E) Propagation and the counting bound -/

section Counting

variable {n m : ℕ}

/-- **Propagation from `R`.** A variable is reached if it lies in `R`, or if it is the variable
at some position `r` of a constraint `j` whose variables at the two other positions are
reached. -/
inductive Reached (W : Fin m → Fin 3 → Fin n) (R : Finset (Fin n)) : Fin n → Prop
  /-- The variables of `R` are reached. -/
  | base {v : Fin n} : v ∈ R → Reached W R v
  /-- `v = W j r` is reached once the variables at the positions `r' ≠ r` of `j` are. -/
  | step {v : Fin n} (j : Fin m) (r : Fin 3) : W j r = v →
      (∀ r', r' ≠ r → Reached W R (W j r')) → Reached W R v

/-- The stages of propagation: `stage 0 = R`, and `stage (t + 1)` adds every variable at a
position of a constraint whose two other positions are in `stage t`. -/
def stage (W : Fin m → Fin 3 → Fin n) (R : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => R
  | t + 1 => stage W R t ∪
      univ.filter fun v => ∃ j r, W j r = v ∧ ∀ r', r' ≠ r → W j r' ∈ stage W R t

variable {W : Fin m → Fin 3 → Fin n} {R : Finset (Fin n)}

theorem stage_mono {s t : ℕ} (h : s ≤ t) : stage W R s ⊆ stage W R t :=
  monotone_nat_of_le_succ (fun _ => Finset.subset_union_left) h

/-- Every reached variable appears at some stage. -/
theorem exists_mem_stage {v : Fin n} (h : Reached W R v) : ∃ t, v ∈ stage W R t := by
  induction h with
  | base h => exact ⟨0, h⟩
  | @step v j r hv _ ih =>
    have hex : ∀ r', ∃ t, r' ≠ r → W j r' ∈ stage W R t := fun r' => by
      by_cases h : r' = r
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨t, ht⟩ := ih r' h
        exact ⟨t, fun _ => ht⟩
    choose f hf using hex
    refine ⟨(∑ r', f r') + 1, Finset.mem_union_right _ (Finset.mem_filter.2
      ⟨mem_univ _, j, r, hv, fun r' hr' => stage_mono ?_ (hf r' hr')⟩)⟩
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r')

/-- A variable outside `R` that appears at some stage enters through a constraint whose two
other positions are in a stage `t` not containing it. -/
theorem exists_entry {v : Fin n} (hvR : v ∉ R) {T : ℕ} (hT : v ∈ stage W R T) :
    ∃ t j r, v ∉ stage W R t ∧ W j r = v ∧ ∀ r', r' ≠ r → W j r' ∈ stage W R t := by
  induction T with
  | zero => exact absurd hT hvR
  | succ T ih =>
    by_cases h : v ∈ stage W R T
    · exact ih h
    · rcases Finset.mem_union.1 hT with h' | h'
      · exact absurd h' h
      · obtain ⟨-, j, r, hjr, hr⟩ := Finset.mem_filter.1 h'
        exact ⟨T, j, r, h, hjr, hr⟩

/-- **Latin cancellation.** If `F_H(z)_j = F_H(z')_j` and `z, z'` agree at the positions
`r' ≠ r` of `j`, they agree at position `r`. -/
theorem eq_of_hostMap_eq {G : Type*} [Group G] {z z' : Fin n → G} {j : Fin m} {r : Fin 3}
    (h : hostMap W z j = hostMap W z' j) (hr : ∀ r', r' ≠ r → z (W j r') = z' (W j r')) :
    z (W j r) = z' (W j r) := by
  simp only [hostMap_apply] at h
  fin_cases r
  · rw [hr 1 (by decide), hr 2 (by decide)] at h
    exact mul_right_cancel (mul_right_cancel h)
  · rw [hr 0 (by decide), hr 2 (by decide)] at h
    exact mul_left_cancel (mul_right_cancel h)
  · rw [hr 0 (by decide), hr 1 (by decide)] at h
    exact mul_left_cancel h

/-- **The counting bound** (E). If every variable is reached from `R`, at most
`|G|^{|R|} q^{n − |R|}` points `y` with all `y_j ∈ ι(ZMod q)` lie in `Im F_H`. -/
theorem ncard_slice_range_le {G : Type*} [Group G] [Fintype G] {q : ℕ} [NeZero q]
    (ι : Multiplicative (ZMod q) →* G) (hR : ∀ v, Reached W R v) :
    {y : Fin m → G | (∀ j, y j ∈ Set.range ι) ∧ y ∈ Set.range (hostMap W)}.ncard ≤
      Fintype.card G ^ R.card * q ^ (n - R.card) := by
  classical
  set S := {y : Fin m → G | (∀ j, y j ∈ Set.range ι) ∧ y ∈ Set.range (hostMap W)}
  have hwit : ∀ v : (Rᶜ : Finset (Fin n)), ∃ t j r, v.1 ∉ stage W R t ∧ W j r = v.1 ∧
      ∀ r', r' ≠ r → W j r' ∈ stage W R t := fun v =>
    exists_entry (Finset.mem_compl.1 v.2) (exists_mem_stage (hR v)).choose_spec
  choose t j r hvt hjr hr using hwit
  let data : S → (R → G) × ((Rᶜ : Finset (Fin n)) → Multiplicative (ZMod q)) :=
    fun y => (fun v => y.2.2.choose v.1, fun v => (y.2.1 (j v)).choose)
  have hinj : Function.Injective data := by
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ hdata
    simp only [data, Prod.mk.injEq, funext_iff] at hdata
    obtain ⟨hR', hJ⟩ := hdata
    have hz : hostMap W hy.2.choose = y := hy.2.choose_spec
    have hz' : hostMap W hy'.2.choose = y' := hy'.2.choose_spec
    have hyJ : ∀ v, y (j v) = y' (j v) := fun v => by
      rw [← (hy.1 (j v)).choose_spec, ← (hy'.1 (j v)).choose_spec, hJ v]
    have key : ∀ T, ∀ v ∈ stage W R T, hy.2.choose v = hy'.2.choose v := by
      intro T
      induction T with
      | zero => exact fun v hv => hR' ⟨v, hv⟩
      | succ T ih =>
        intro v hv
        by_cases hvT : v ∈ stage W R T
        · exact ih v hvT
        have hvR : v ∈ (Rᶜ : Finset (Fin n)) :=
          Finset.mem_compl.2 fun h => hvT (stage_mono (Nat.zero_le T) h)
        set w : (Rᶜ : Finset (Fin n)) := ⟨v, hvR⟩
        have htT : t w ≤ T := by
          by_contra hlt
          exact hvt w (stage_mono (Nat.succ_le_of_lt (not_le.1 hlt)) hv)
        have := eq_of_hostMap_eq (W := W) (j := j w) (r := r w) (by rw [hz, hz', hyJ w])
          fun r' hr' => ih _ (stage_mono htT (hr w r' hr'))
        rwa [hjr w] at this
    have hzz : hy.2.choose = hy'.2.choose := funext fun v =>
      key _ v (exists_mem_stage (hR v)).choose_spec
    exact Subtype.ext (hz.symm.trans (hzz ▸ hz'))
  calc S.ncard = Nat.card S := (Nat.card_coe_set_eq S).symm
    _ ≤ Nat.card ((R → G) × ((Rᶜ : Finset (Fin n)) → Multiplicative (ZMod q))) :=
      Nat.card_le_card_of_injective data hinj
    _ = Fintype.card G ^ R.card * q ^ (n - R.card) := by
      simp [Nat.card_eq_fintype_card, Fintype.card_prod]

/-- **Counting forces degree** (D + E). For injective `ι`, under the hypotheses of
`eq_zero_on_slice`, if every variable is reached from `R` and `|G|^{|R|} q^{n − |R|} < q^m`, no
function of one-hot degree `≤ d` equals the indicator of `Im F_H`. -/
theorem ne_indicator_range_of_card {G : Type*} [Group G] [Fintype G] {F : Type*} [Field F]
    {q : ℕ} [NeZero q] {ω : F} (hω : IsPrimitiveRoot ω q) (ι : Multiplicative (ZMod q) →* G)
    (hι : Function.Injective ι) (hW : ∀ j, Function.Injective (W j)) {k d : ℕ}
    (hpriv : ∀ I : Finset (Fin m), I.Nonempty → I.card ≤ k → (privates W I).Nonempty)
    (hdk : 2 * d ≤ k) (hR : ∀ v, Reached W R v)
    (hcard : Fintype.card G ^ R.card * q ^ (n - R.card) < q ^ m) :
    ∀ Q ∈ juntaDeg F G (Fin m) d, Q ≠ (Set.range (hostMap W)).indicator 1 := by
  have hex : ∃ y : Fin m → G, (∀ j, y j ∈ Set.range ι) ∧ y ∉ Set.range (hostMap W) := by
    by_contra hne
    push Not at hne
    let φ : (Fin m → ZMod q) → Fin m → G := fun w j => ι (Multiplicative.ofAdd (w j))
    have hφ : Function.Injective φ := fun w w' h =>
      funext fun j => Multiplicative.ofAdd.injective (hι (congrFun h j))
    have hsub : Set.range φ ⊆
        {y : Fin m → G | (∀ j, y j ∈ Set.range ι) ∧ y ∈ Set.range (hostMap W)} := by
      rintro _ ⟨w, rfl⟩
      exact ⟨fun j => ⟨_, rfl⟩, hne _ fun j => ⟨_, rfl⟩⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective hφ] at h1
    have h2 := ncard_slice_range_le ι hR (W := W)
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
    omega
  obtain ⟨y, hy, hny⟩ := hex
  exact ne_indicator_range hω ι hW hpriv hdk hy hny

end Counting

/-! ## (F) The non-vanishing bound for one-hot degree -/

section NonVanishing

variable {F : Type*} [Field F] {X : Type*}

/-- One-hot degree `0` consists of constant functions. -/
theorem eq_of_mem_juntaDeg_zero {κ : Type*} {f : (κ → X) → F} (hf : f ∈ juntaDeg F X κ 0)
    (x y : κ → X) : f x = f y := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, hg⟩ := hg
    have hT0 : T = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hT)
    exact hg fun i hi => by simp [hT0] at hi
  | zero => rfl
  | add g g' _ _ h h' => simp [h, h']
  | smul c g _ h => simp [h]

variable {n : ℕ}

/-- The coordinates `i` with `succ i ∈ T`. -/
def tailSet (T : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun i => i.succ ∈ T

theorem card_tailSet_le (T : Finset (Fin (n + 1))) : (tailSet T).card ≤ T.card :=
  Finset.card_le_card_of_injOn Fin.succ (fun _ hi => (Finset.mem_filter.1 hi).2)
    (Fin.succ_injective _).injOn

theorem card_tailSet_le_sub (T : Finset (Fin (n + 1))) (h0 : 0 ∈ T) :
    (tailSet T).card ≤ T.card - 1 := by
  rw [← Finset.card_erase_of_mem h0]
  refine Finset.card_le_card_of_injOn Fin.succ (fun i hi => ?_) (Fin.succ_injective _).injOn
  exact Finset.mem_erase.2 ⟨Fin.succ_ne_zero i, (Finset.mem_filter.1 hi).2⟩

/-- Fixing the first coordinate to `a`: `f ↦ f (a, ·)`. -/
def fixFirst (a : X) : ((Fin (n + 1) → X) → F) →ₗ[F] ((Fin n → X) → F) :=
  LinearMap.funLeft F F fun x => Fin.cons (α := fun _ => X) a x

@[simp] theorem fixFirst_apply (a : X) (f : (Fin (n + 1) → X) → F) (x : Fin n → X) :
    fixFirst a f x = f (Fin.cons (α := fun _ => X) a x) := rfl

theorem dependsOn_fixFirst (a : X) {g : (Fin (n + 1) → X) → F} {T : Finset (Fin (n + 1))}
    (hg : DependsOn g (T : Set (Fin (n + 1)))) :
    DependsOn (fixFirst a g) (tailSet T : Set (Fin n)) := by
  intro x y h
  refine hg fun i hi => ?_
  refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i hi
  simpa using h j (by simpa [tailSet] using hj)

/-- Fixing a coordinate keeps one-hot degree `≤ D`. -/
theorem fixFirst_mem_juntaDeg (a : X) {D : ℕ} {f : (Fin (n + 1) → X) → F}
    (hf : f ∈ juntaDeg F X (Fin (n + 1)) D) : fixFirst a f ∈ juntaDeg F X (Fin n) D := by
  have hle : juntaDeg F X (Fin (n + 1)) D ≤ (juntaDeg F X (Fin n) D).comap (fixFirst a) := by
    refine Submodule.span_le.2 ?_
    rintro g ⟨T, hT, hg⟩
    exact Submodule.subset_span ⟨tailSet T, (card_tailSet_le T).trans hT,
      dependsOn_fixFirst a hg⟩
  exact hle hf

/-- The difference of two fixings of the first coordinate has one-hot degree `≤ D − 1`. -/
theorem fixFirst_sub_mem_juntaDeg (a b : X) {D : ℕ} {f : (Fin (n + 1) → X) → F}
    (hf : f ∈ juntaDeg F X (Fin (n + 1)) D) :
    fixFirst a f - fixFirst b f ∈ juntaDeg F X (Fin n) (D - 1) := by
  have hle : juntaDeg F X (Fin (n + 1)) D ≤
      (juntaDeg F X (Fin n) (D - 1)).comap (fixFirst a - fixFirst b) := by
    refine Submodule.span_le.2 ?_
    rintro g ⟨T, hT, hg⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply]
    by_cases h0 : (0 : Fin (n + 1)) ∈ T
    · have hc := (card_tailSet_le_sub T h0).trans (Nat.sub_le_sub_right hT 1)
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨tailSet T, hc, dependsOn_fixFirst a hg⟩)
        (Submodule.subset_span ⟨tailSet T, hc, dependsOn_fixFirst b hg⟩)
    · have : fixFirst a g = fixFirst b g := funext fun x => hg fun i hi => by
        refine Fin.cases (fun hi => absurd hi h0) (fun i _ => ?_) i (Finset.mem_coe.1 hi)
        simp
      rw [this, sub_self]
      exact Submodule.zero_mem _
  exact hle hf

variable [Fintype X] [Nonempty X]

/-- **Non-vanishing bound for one-hot degree** (F). A nonzero function `f : X^n → F` of one-hot
degree `≤ D` is nonzero on at least `|X|^{n − D}` points: `|X|^n ≤ |{f ≠ 0}| · |X|^D`. -/
theorem card_pow_le_ncard_mul {n D : ℕ} {f : (Fin n → X) → F}
    (hf : f ∈ juntaDeg F X (Fin n) D) (hf0 : f ≠ 0) :
    Fintype.card X ^ n ≤ {x | f x ≠ 0}.ncard * Fintype.card X ^ D := by
  induction n generalizing D with
  | zero =>
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hf0
    have h1 : 1 ≤ {x | f x ≠ 0}.ncard :=
      Nat.one_le_iff_ne_zero.2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨x, hx⟩).ne'
    calc Fintype.card X ^ 0 = 1 := pow_zero _
      _ ≤ {x | f x ≠ 0}.ncard * 1 := by rw [mul_one]; exact h1
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ Fintype.card_pos)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hf0
      have hall : {x | f x ≠ 0} = Set.univ := Set.eq_univ_of_forall fun x => by
        simp only [Set.mem_ofPred_eq]
        rw [eq_of_mem_juntaDeg_zero hf x x₀]
        exact hx₀
      rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        pow_zero, mul_one]
    by_cases hconst : ∀ a b : X, fixFirst a f = fixFirst b f
    · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hf0
      have hne : fixFirst (x₀ 0) f ≠ 0 := fun h => hx₀ (by
        simpa [Fin.cons_self_tail] using congrFun h (Fin.tail x₀))
      have ih' := ih (fixFirst_mem_juntaDeg (x₀ 0) hf) hne
      have hle : Fintype.card X * {x | fixFirst (x₀ 0) f x ≠ 0}.ncard ≤
          {x | f x ≠ 0}.ncard := by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Set.ncard_prod]
        refine Set.ncard_le_ncard_of_injOn (fun p => Fin.cons (α := fun _ => X) p.1 p.2)
          ?_ ?_ (Set.toFinite _)
        · rintro ⟨a, x⟩ ⟨-, hx⟩
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [hconst (x₀ 0) a] at hx
          exact hx
        · rintro ⟨a, x⟩ - ⟨b, y⟩ - h
          obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 h
          rfl
      calc Fintype.card X ^ (n + 1) = Fintype.card X * Fintype.card X ^ n := pow_succ' _ _
        _ ≤ Fintype.card X * ({x | fixFirst (x₀ 0) f x ≠ 0}.ncard * Fintype.card X ^ D) :=
          Nat.mul_le_mul_left _ ih'
        _ = (Fintype.card X * {x | fixFirst (x₀ 0) f x ≠ 0}.ncard) * Fintype.card X ^ D := by
          ring
        _ ≤ _ := Nat.mul_le_mul_right _ hle
    · push Not at hconst
      obtain ⟨a, b, hab⟩ := hconst
      have ih' := ih (fixFirst_sub_mem_juntaDeg a b hf) (sub_ne_zero.2 hab)
      have hle : {x | (fixFirst a f - fixFirst b f) x ≠ 0}.ncard ≤ {x | f x ≠ 0}.ncard := by
        classical
        refine Set.ncard_le_ncard_of_injOn (fun x => if f (Fin.cons a x) ≠ 0 then
          Fin.cons (α := fun _ => X) a x else Fin.cons (α := fun _ => X) b x) ?_ ?_
          (Set.toFinite _)
        · intro x hx
          simp only [Set.mem_ofPred_eq, Pi.sub_apply, fixFirst_apply, sub_ne_zero] at hx ⊢
          by_cases h : f (Fin.cons a x) = 0
          · rw [h] at hx
            simpa [h] using hx.symm
          · simp [h]
        · intro x _ y _ h
          have := congrArg Fin.tail h
          dsimp only at this
          split_ifs at this <;> simpa using this
      calc Fintype.card X ^ (n + 1) = Fintype.card X * Fintype.card X ^ n := pow_succ' _ _
        _ ≤ Fintype.card X * ({x | (fixFirst a f - fixFirst b f) x ≠ 0}.ncard *
            Fintype.card X ^ (D - 1)) := Nat.mul_le_mul_left _ ih'
        _ ≤ Fintype.card X * ({x | f x ≠ 0}.ncard * Fintype.card X ^ (D - 1)) := by gcongr
        _ = {x | f x ≠ 0}.ncard * Fintype.card X ^ D := by
          conv_rhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hD.ne'), pow_succ]
          ring

end NonVanishing

/-! ## (G) Pull-back along the incidence map -/

section PullBack

variable {n m q : ℕ} {F : Type*} [Field F]

/-- **Pull-back along `M`** (G). If `P` has one-hot degree `≤ d` on `(ZMod q)^m`, then
`x ↦ P(M x)` has one-hot degree `≤ 3d` on `(ZMod q)^n`. -/
theorem comp_mulVec_mem_juntaDeg (W : Fin m → Fin 3 → Fin n) {d : ℕ}
    {P : (Fin m → ZMod q) → F} (hP : P ∈ juntaDeg F (ZMod q) (Fin m) d) :
    (fun x => P (incR (ZMod q) W *ᵥ x)) ∈ juntaDeg F (ZMod q) (Fin n) (3 * d) := by
  have hle : juntaDeg F (ZMod q) (Fin m) d ≤ (juntaDeg F (ZMod q) (Fin n) (3 * d)).comap
      (LinearMap.funLeft F F (incR (ZMod q) W *ᵥ ·)) := by
    refine Submodule.span_le.2 ?_
    rintro g ⟨T, hT, hg⟩
    refine Submodule.subset_span ⟨T.biUnion fun j => univ.image (W j), ?_,
      fun x y h => hg fun j hj => ?_⟩
    · calc (T.biUnion fun j => univ.image (W j)).card
          ≤ ∑ j ∈ T, (univ.image (W j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ T, 3 := Finset.sum_le_sum fun j _ => Finset.card_image_le.trans (by simp)
        _ = 3 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 3 * d := Nat.mul_le_mul_left 3 hT
    · have hv : ∀ r, x (W j r) = y (W j r) := fun r => h _ (Finset.mem_coe.2
        (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩⟩))
      simp only [incR_mulVec, hv]
  exact hle hP

variable [NeZero q] {ω : F}

/-- **Non-vanishing density on the incidence image** (G, with (A), (B) and (F)). Under the
private-variable hypothesis with `2d ≤ k`, a nonzero `P` of one-hot degree `≤ d` on
`(ZMod q)^m` satisfies `P(M x) ≠ 0` for at least `q^{n − 3d}` points `x ∈ (ZMod q)^n`:
`q^n ≤ |{x | P(M x) ≠ 0}| · q^{3d}`. -/
theorem card_pow_le_ncard_comp_mulVec (hω : IsPrimitiveRoot ω q)
    {W : Fin m → Fin 3 → Fin n} (hW : ∀ j, Function.Injective (W j)) {k d : ℕ}
    (hpriv : ∀ I : Finset (Fin m), I.Nonempty → I.card ≤ k → (privates W I).Nonempty)
    (hdk : 2 * d ≤ k) {P : (Fin m → ZMod q) → F} (hP : P ∈ juntaDeg F (ZMod q) (Fin m) d)
    (hP0 : P ≠ 0) :
    q ^ n ≤ {x : Fin n → ZMod q | P (incR (ZMod q) W *ᵥ x) ≠ 0}.ncard * q ^ (3 * d) := by
  have hne : (fun x => P (incR (ZMod q) W *ᵥ x)) ≠ 0 := by
    intro h
    refine hP0 (eq_zero_of_mem_juntaDeg hω (code q W) (fun a ha hC =>
      lt_of_lt_of_le' (lt_card_supp_of_orthogonal hW hpriv ha hC) hdk) hP fun c hc => ?_)
    obtain ⟨z, rfl⟩ := mem_code.1 hc
    exact congrFun h z
  simpa [ZMod.card] using card_pow_le_ncard_mul (comp_mulVec_mem_juntaDeg W hP) hne

end PullBack

end SliceDegree

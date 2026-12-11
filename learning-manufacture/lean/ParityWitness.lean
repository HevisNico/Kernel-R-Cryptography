import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde

/-! # Parity witnesses against circuits with free XOR

Formalises two finite linear-algebra facts about parity witnesses: one polynomial preprocessing
of the rows defeats every small witness, and a witness against the last AND gate of a circuit
with free XOR can be chosen after its left operand.

Setting. Rows form a finite set `R` (in the application, the honest visible lines `y_{-j}` on
the promise). A signal is a function `R → ZMod 2`, and `t : R → ZMod 2` is a fixed target.
`IsParityWitness F t S`: every signal `f ∈ F` has `∑ r ∈ S, f r = 0` while
`∑ r ∈ S, t r = 1`. A dual witness against a subspace `W` is `l : R → ZMod 2` with
`∑ r, l r * t r = 1` and `∑ r, l r * f r = 0` for all `f ∈ W`; a set `S` corresponds to its
indicator. In Part A, `K` is a field with a basis `b` over `ZMod 2` (e.g. `GaloisField 2 L`, of
dimension `L`), `enc : R → K` reads the rows as field elements, and the power signal
`powSignal b enc k i` is `r ↦ b.repr (enc r ^ k) i`. In Part B, `W` is the span of the signals
available before the last AND gate (XOR included), `u` is its left operand, and
`uW = W.map (LinearMap.mulLeft (ZMod 2) u)` is the pointwise product of `u` with `W`.

Main results
1. Power sums, any field. `exists_sum_pow_ne_zero_fin`: for injective `x : Fin n → K` and
   `0 < n`, some `k < n` has `∑ i, x i ^ k ≠ 0` (the Vandermonde matrix would send the all-ones
   vector to zero); `exists_sum_pow_ne_zero` for any finite index type;
   `exists_sum_pow_ne_zero_finset`: for `S` nonempty and `enc` injective on `S`, some
   `k < #S` has `∑ r ∈ S, enc r ^ k ≠ 0`.
2. Coordinates. `sum_powSignal`: `∑ r ∈ S, b.repr (enc r ^ k) i = b.repr (∑ r ∈ S, enc r ^ k) i`;
   `forall_sum_powSignal_eq_zero_iff`: all power signals of exponent `k` are even on `S` iff
   `∑ r ∈ S, enc r ^ k = 0`.
3. **Small witnesses die.** `IsParityWitness.nonempty`: a witness is nonempty;
   `lt_card_of_isParityWitness`: if `F` contains the power signals for `k < w` (and anything
   else), every parity witness against `F`, for any target, has more than `w` rows.
4. Cost of the preprocessing. `repr_mul`: every coordinate of `x * y` is the bilinear form
   `∑ a, ∑ c, b.repr x a * b.repr y c * b.repr (b a * b c) i`; `repr_pow_succ`: the coordinates
   of `x ^ (k + 1)` are XORs of the `L²` AND gates `gateVal b x (k, a, c)`, with wiring that does
   not depend on `x`; `card_andGates`: the gates `andGates w` of levels `k < w - 1` number
   `(w - 1) * L ^ 2`; `repr_pow_eq_sum_andGates`: for `0 < n < w`, every coordinate of `x ^ n`
   is a XOR of gates of `andGates w`; `gateVal_eq_sum_andGates`: the left input of a gate of
   level `k > 0` is a XOR of gates of level `k - 1` and its right input is a coordinate of `x`
   (`gateVal_zero`: at level `0` the left input is a constant). So `1, x, …, x^{w-1}` cost at
   most `(w - 1) L²` AND gates with free XOR.
5. Outputs of the last AND gate. `gateOutputs_eq`: `{u * v + w | v ∈ W, w ∈ W} = W ⊔ uW`.
6. **Duality.** `notMem_iff_exists_dual`, any field: `t ∉ V` iff some `l` has
   `∑ r, l r * t r = 1` and is orthogonal to `V`; `notMem_sup_iff`: `t ∉ W ⊔ uW` iff some `l`
   has `∑ r, l r * t r = 1`, is orthogonal to `W`, and has `∑ r, l r * u r * f r = 0` for all
   `f ∈ W`; `forall_ne_iff_exists_dual`: the same with `t ∉ W ⊔ uW` read as "no right operand
   `v ∈ W` and no output XOR `w ∈ W` give `u * v + w = t`".
7. **Two slices.** `slice u l e` is `l` on the rows with `u r = e` and `0` elsewhere.
   `slice_add_slice`: `slice u l 0 + slice u l 1 = l`; `sum_slice_add_sum_slice`: their inner
   products with `t` add up to that of `l`; `orth_iff_slices`: the two orthogonality conditions
   of item 6 hold iff both slices are orthogonal to `W`; `exists_slice_witness`: one slice is a
   dual witness against `W` alone; `notMem_sup_iff_exists_fiber`: `t ∉ W ⊔ uW` iff some dual
   witness against `W` is supported on one fiber `{u = e}`.
8. Combination. `lt_card_support_of_dual`: if `W` contains the power signals for `k < w`, every
   dual witness against `W` (in particular every `l` of item 6) has more than `w` rows in its
   support; `exists_fiber_witness_large`: if moreover `t ∉ W ⊔ uW`, some dual witness against
   `W` lives on one fiber `{u = e}`, has more than `w` rows, and that fiber has more than `w`
   rows.

Not formalised: a circuit model with AND and XOR gates (no such type exists in this folder; the
`ACSeq` model of `ACCircuit.lean` counts every gate and has no free XOR), so the cost in item 4
is stated through the gate values and the identities that wire them.
-/

namespace ParityWitness

open Finset

/-! ### Power sums of distinct field elements -/

section Vandermonde

variable {K : Type*} [Field K]

/-- Distinct elements `x 0, …, x (n - 1)` of a field, `n ≥ 1`, have a nonzero power sum
`∑ i, x i ^ k` for some `k < n`: otherwise the all-ones vector would lie in the left kernel of
the invertible Vandermonde matrix. -/
theorem exists_sum_pow_ne_zero_fin {n : ℕ} (x : Fin n → K) (hx : Function.Injective x)
    (hn : 0 < n) : ∃ k < n, ∑ i, x i ^ k ≠ 0 := by
  by_contra h
  push Not at h
  apply Matrix.det_vandermonde_ne_zero_iff.mpr hx
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun _ => 1, fun h1 => ?_, ?_⟩
  · simpa using congrFun h1 ⟨0, hn⟩
  · funext j
    simp [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, h j j.2]

/-- The power-sum fact for any nonempty finite index type. -/
theorem exists_sum_pow_ne_zero {ι : Type*} [Fintype ι] (x : ι → K) (hx : Function.Injective x)
    (hn : 0 < Fintype.card ι) : ∃ k < Fintype.card ι, ∑ i, x i ^ k ≠ 0 := by
  obtain ⟨k, hk, hs⟩ := exists_sum_pow_ne_zero_fin (x ∘ (Fintype.equivFin ι).symm)
    (hx.comp (Fintype.equivFin ι).symm.injective) hn
  refine ⟨k, hk, ?_⟩
  rwa [← (Fintype.equivFin ι).symm.sum_comp (fun i => x i ^ k)]

/-- The power-sum fact for a nonempty `Finset` of rows on which the encoding is injective:
some `k < #S` has `∑ r ∈ S, enc r ^ k ≠ 0`. -/
theorem exists_sum_pow_ne_zero_finset {R : Type*} (enc : R → K) {S : Finset R}
    (hS : S.Nonempty) (henc : Set.InjOn enc S) : ∃ k < #S, ∑ r ∈ S, enc r ^ k ≠ 0 := by
  obtain ⟨k, hk, hs⟩ := exists_sum_pow_ne_zero (fun r : S => enc r)
    (fun a b h => Subtype.ext (henc a.2 b.2 h)) (by simpa using hS.card_pos)
  refine ⟨k, by simpa using hk, ?_⟩
  simpa only [Finset.sum_coe_sort S (fun r => enc r ^ k)] using hs

end Vandermonde

/-! ### Parity witnesses against power signals -/

section Witness

variable {R K ι : Type*}

/-- `S` is a parity witness against the signals `F` for the target `t`: every signal has even
sum over `S`, the target has odd sum. -/
def IsParityWitness (F : Set (R → ZMod 2)) (t : R → ZMod 2) (S : Finset R) : Prop :=
  (∀ f ∈ F, ∑ r ∈ S, f r = 0) ∧ ∑ r ∈ S, t r = 1

/-- The odd sum of the target forces a parity witness to be nonempty. -/
theorem IsParityWitness.nonempty {F : Set (R → ZMod 2)} {t : R → ZMod 2} {S : Finset R}
    (hS : IsParityWitness F t S) : S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have h := hS.2
  rw [sum_empty] at h
  exact zero_ne_one h

variable [Field K] [Algebra (ZMod 2) K]

/-- The power signal of exponent `k` and coordinate `i`: `r ↦ b.repr (enc r ^ k) i`. -/
def powSignal (b : Module.Basis ι (ZMod 2) K) (enc : R → K) (k : ℕ) (i : ι) : R → ZMod 2 :=
  fun r => b.repr (enc r ^ k) i

/-- Summing a power signal over `S` is reading one coordinate of the power sum. -/
theorem sum_powSignal (b : Module.Basis ι (ZMod 2) K) (enc : R → K) (S : Finset R) (k : ℕ)
    (i : ι) : ∑ r ∈ S, powSignal b enc k i r = b.repr (∑ r ∈ S, enc r ^ k) i := by
  simp [powSignal, map_sum, Finsupp.finsetSum_apply]

/-- All power signals of exponent `k` have even sum over `S` iff the power sum vanishes. -/
theorem forall_sum_powSignal_eq_zero_iff (b : Module.Basis ι (ZMod 2) K) (enc : R → K)
    (S : Finset R) (k : ℕ) :
    (∀ i, ∑ r ∈ S, powSignal b enc k i r = 0) ↔ ∑ r ∈ S, enc r ^ k = 0 := by
  simp only [sum_powSignal]
  rw [b.ext_elem_iff (y := 0)]
  simp

/-- **Small witnesses die.** If the signals `F` contain every power signal of exponent `k < w`,
then every parity witness against `F` has more than `w` rows, whatever the target `t` and
whatever further signals `F` contains. -/
theorem lt_card_of_isParityWitness (b : Module.Basis ι (ZMod 2) K) {enc : R → K}
    (henc : Function.Injective enc) {w : ℕ} {F : Set (R → ZMod 2)}
    (hF : ∀ k < w, ∀ i, powSignal b enc k i ∈ F) {t : R → ZMod 2} {S : Finset R}
    (hS : IsParityWitness F t S) : w < #S := by
  by_contra hw
  push Not at hw
  obtain ⟨k, hk, hs⟩ := exists_sum_pow_ne_zero_finset enc hS.nonempty henc.injOn
  exact hs ((forall_sum_powSignal_eq_zero_iff b enc S k).mp
    fun i => hS.1 _ (hF k (lt_of_lt_of_le hk hw) i))

end Witness

/-! ### Cost of the preprocessing -/

section Cost

variable {F K ι : Type*} [CommSemiring F] [Semiring K] [Algebra F K] [Fintype ι]
  (b : Module.Basis ι F K)

/-- Each coordinate of a product is a bilinear form in the coordinates of the factors, with
coefficients `b.repr (b a * b c) i` fixed by the basis. -/
theorem repr_mul (x y : K) (i : ι) :
    b.repr (x * y) i = ∑ a, ∑ c, b.repr x a * b.repr y c * b.repr (b a * b c) i := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- The AND gate `(k, a, c)`: coordinate `a` of `x ^ k` times coordinate `c` of `x`. -/
def gateVal (x : K) (g : ℕ × ι × ι) : F := b.repr (x ^ g.1) g.2.1 * b.repr x g.2.2

/-- The AND gates used for `1, x, …, x ^ (w - 1)`: levels `k < w - 1`, all pairs `(a, c)`. -/
def andGates (w : ℕ) : Finset (ℕ × ι × ι) := range (w - 1) ×ˢ univ

/-- There are `(w - 1) L²` AND gates, `L` the dimension. -/
theorem card_andGates (w : ℕ) : #(andGates (ι := ι) w) = (w - 1) * Fintype.card ι ^ 2 := by
  simp [andGates, card_product, sq]

/-- One multiplication by `x`: every coordinate of `x ^ (k + 1)` is a XOR (an `F`-linear
combination) of the `L²` gates of level `k`, with coefficients independent of `x`. -/
theorem repr_pow_succ (x : K) (k : ℕ) (i : ι) :
    b.repr (x ^ (k + 1)) i = ∑ a, ∑ c, gateVal b x (k, a, c) * b.repr (b a * b c) i := by
  rw [pow_succ, repr_mul]
  rfl

/-- For `0 < n < w`, every coordinate of `x ^ n` is a XOR of the gates of `andGates w` of level
`n - 1`. Together with `card_andGates`: `1, x, …, x ^ (w - 1)` cost at most `(w - 1) L²` AND
gates with free XOR. -/
theorem repr_pow_eq_sum_andGates (x : K) {w n : ℕ} (hn : 0 < n) (hnw : n < w) (i : ι) :
    b.repr (x ^ n) i =
      ∑ g ∈ andGates w with g.1 = n - 1, gateVal b x g * b.repr (b g.2.1 * b g.2.2) i := by
  have hfil : {g ∈ andGates (ι := ι) w | g.1 = n - 1} = {n - 1} ×ˢ univ := by
    ext ⟨k, a, c⟩
    simp only [andGates, mem_filter, mem_product, mem_range, mem_univ, and_true,
      mem_singleton]
    omega
  rw [hfil, sum_product, sum_singleton, Fintype.sum_prod_type]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [repr_pow_succ]
  rfl

omit [Fintype ι] in
/-- A gate of level `0` multiplies a constant (a coordinate of `1`) by a coordinate of `x`. -/
theorem gateVal_zero (x : K) (a c : ι) :
    gateVal b x (0, a, c) = b.repr 1 a * b.repr x c := by
  simp [gateVal]

/-- The gates form a circuit: the left input of a gate of `andGates w` of level `k > 0` is a XOR
of the gates of level `k - 1`, and its right input is a coordinate of `x`. -/
theorem gateVal_eq_sum_andGates (x : K) {w : ℕ} {g : ℕ × ι × ι} (hg : g ∈ andGates w)
    (h0 : 0 < g.1) :
    gateVal b x g = (∑ g' ∈ andGates w with g'.1 = g.1 - 1,
      gateVal b x g' * b.repr (b g'.2.1 * b g'.2.2) g.2.1) * b.repr x g.2.2 := by
  have hlt : g.1 < w := by
    simp only [andGates, mem_product, mem_range] at hg
    omega
  rw [← repr_pow_eq_sum_andGates b x h0 hlt]
  rfl

end Cost

/-! ### Duality over a finite field of scalars -/

section Duality

variable {F R : Type*} [Field F] [Fintype R]

/-- Finite-dimensional duality for the standard dot product: `t ∉ V` iff some `l` has inner
product `1` with `t` and `0` with every element of `V`. -/
theorem notMem_iff_exists_dual (V : Submodule F (R → F)) (t : R → F) :
    t ∉ V ↔ ∃ l : R → F, ∑ r, l r * t r = 1 ∧ ∀ f ∈ V, ∑ r, l r * f r = 0 := by
  classical
  constructor
  · intro ht
    obtain ⟨φ, hφt, hφV⟩ := V.exists_dual_map_eq_bot_of_notMem ht inferInstance
    set l : R → F := fun r => (φ t)⁻¹ * φ (fun j => if r = j then 1 else 0) with hl
    have key : ∀ f, ∑ r, l r * f r = (φ t)⁻¹ * φ f := by
      intro f
      rw [φ.pi_apply_eq_sum_univ f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hl, smul_eq_mul]
      ring
    refine ⟨l, by rw [key, inv_mul_cancel₀ hφt], fun f hf => ?_⟩
    have hφf : φ f = 0 := by
      have := Submodule.mem_map_of_mem (f := φ) hf
      rw [hφV] at this
      simpa using this
    rw [key, hφf, mul_zero]
  · rintro ⟨l, hlt, hlV⟩ ht
    rw [hlV t ht] at hlt
    exact zero_ne_one hlt

end Duality

/-! ### The last AND gate -/

section LastGate

variable {R : Type*}

/-- The outputs of the last AND gate with left operand `u`, followed by a free XOR:
`u * v + w` for a right operand `v ∈ W` and an XOR term `w ∈ W`. -/
def gateOutputs (W : Submodule (ZMod 2) (R → ZMod 2)) (u : R → ZMod 2) : Set (R → ZMod 2) :=
  {g | ∃ v ∈ W, ∃ w ∈ W, g = u * v + w}

/-- The outputs of the last AND gate form the subspace `W ⊔ uW`. -/
theorem gateOutputs_eq (W : Submodule (ZMod 2) (R → ZMod 2)) (u : R → ZMod 2) :
    gateOutputs W u = ↑(W ⊔ W.map (LinearMap.mulLeft (ZMod 2) u)) := by
  ext g
  simp only [gateOutputs, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_sup,
    Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨v, hv, w, hw, rfl⟩
    exact ⟨w, hw, u * v, ⟨v, hv, rfl⟩, add_comm _ _⟩
  · rintro ⟨w, hw, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, w, hw, add_comm _ _⟩

variable [Fintype R]

/-- **Duality for the last AND gate.** `t ∉ W ⊔ uW` iff one `l` has odd inner product with `t`
and is orthogonal to both `W` and `uW`. -/
theorem notMem_sup_iff (W : Submodule (ZMod 2) (R → ZMod 2)) (u t : R → ZMod 2) :
    t ∉ W ⊔ W.map (LinearMap.mulLeft (ZMod 2) u) ↔
      ∃ l : R → ZMod 2, ∑ r, l r * t r = 1 ∧ (∀ f ∈ W, ∑ r, l r * f r = 0) ∧
        ∀ f ∈ W, ∑ r, l r * u r * f r = 0 := by
  refine (notMem_iff_exists_dual _ t).trans ?_
  refine exists_congr fun l => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · refine ⟨fun f hf => h f (Submodule.mem_sup_left hf), fun f hf => ?_⟩
    have := h (u * f) (Submodule.mem_sup_right ⟨f, hf, rfl⟩)
    simpa [mul_assoc] using this
  · rintro ⟨h1, h2⟩ g hg
    obtain ⟨a, ha, _, ⟨f, hf, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hg
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, LinearMap.mulLeft_apply,
      Pi.mul_apply, h1 a ha, zero_add]
    simpa [mul_assoc] using h2 f hf

/-- **One quantifier gained.** No right operand `v ∈ W` and no output XOR `w ∈ W` give
`u * v + w = t` iff a single `l`, chosen after `u`, defeats them all at once. -/
theorem forall_ne_iff_exists_dual (W : Submodule (ZMod 2) (R → ZMod 2)) (u t : R → ZMod 2) :
    (∀ v ∈ W, ∀ w ∈ W, u * v + w ≠ t) ↔
      ∃ l : R → ZMod 2, ∑ r, l r * t r = 1 ∧ (∀ f ∈ W, ∑ r, l r * f r = 0) ∧
        ∀ f ∈ W, ∑ r, l r * u r * f r = 0 := by
  rw [← notMem_sup_iff, ← SetLike.mem_coe, ← gateOutputs_eq]
  simp only [gateOutputs, Set.mem_ofPred_eq, not_exists, not_and]
  exact forall₂_congr fun v _ => forall₂_congr fun w _ => ne_comm

end LastGate

/-! ### Two slices -/

section Slices

variable {R : Type*}

/-- The slice of `l` on the fiber `{u = e}`: `l r` where `u r = e`, `0` elsewhere. -/
def slice (u l : R → ZMod 2) (e : ZMod 2) : R → ZMod 2 := fun r => if u r = e then l r else 0

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
  decide

/-- Characteristic two. -/
theorem zmod_two_add_self : ∀ x : ZMod 2, x + x = 0 := by
  decide

/-- The slice on `{u = 1}` is the pointwise product `l * u`. -/
theorem slice_one_apply (u l : R → ZMod 2) (r : R) : slice u l 1 r = l r * u r := by
  rcases zmod_two_cases (u r) with h | h <;> simp [slice, h]

/-- The slice on `{u = 0}` is `l + l * u`. -/
theorem slice_zero_apply (u l : R → ZMod 2) (r : R) :
    slice u l 0 r = l r + l r * u r := by
  rcases zmod_two_cases (u r) with h | h <;> simp [slice, h, zmod_two_add_self]

/-- The two slices add up to `l`. -/
theorem slice_add_slice (u l : R → ZMod 2) : slice u l 0 + slice u l 1 = l := by
  funext r
  rcases zmod_two_cases (u r) with h | h <;> simp [slice, h]

variable [Fintype R]

/-- The inner products of the two slices with `t` add up to that of `l`. -/
theorem sum_slice_add_sum_slice (u l t : R → ZMod 2) :
    ∑ r, slice u l 0 r * t r + ∑ r, slice u l 1 r * t r = ∑ r, l r * t r := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← add_mul, ← Pi.add_apply (slice u l 0), slice_add_slice]

/-- **Two slices.** `l` is orthogonal to `W` and to `uW` iff both slices `l · [u = 0]` and
`l · [u = 1]` are orthogonal to `W`. -/
theorem orth_iff_slices (W : Submodule (ZMod 2) (R → ZMod 2)) (u l : R → ZMod 2) :
    ((∀ f ∈ W, ∑ r, l r * f r = 0) ∧ ∀ f ∈ W, ∑ r, l r * u r * f r = 0) ↔
      (∀ f ∈ W, ∑ r, slice u l 0 r * f r = 0) ∧ ∀ f ∈ W, ∑ r, slice u l 1 r * f r = 0 := by
  have h0 : ∀ f : R → ZMod 2,
      ∑ r, slice u l 0 r * f r = ∑ r, l r * f r + ∑ r, l r * u r * f r := by
    intro f
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [slice_zero_apply]; ring
  have h1 : ∀ f : R → ZMod 2, ∑ r, slice u l 1 r * f r = ∑ r, l r * u r * f r := by
    intro f
    exact Finset.sum_congr rfl fun r _ => by rw [slice_one_apply]
  simp only [h0, h1]
  constructor
  · rintro ⟨hA, hB⟩
    exact ⟨fun f hf => by rw [hA f hf, hB f hf, add_zero], hB⟩
  · rintro ⟨hA, hB⟩
    exact ⟨fun f hf => by simpa [hB f hf] using hA f hf, hB⟩

/-- One of the two slices of a witness against the last AND gate is a dual witness against `W`
alone: it is orthogonal to `W` and keeps an odd inner product with `t`. -/
theorem exists_slice_witness (W : Submodule (ZMod 2) (R → ZMod 2)) {u l t : R → ZMod 2}
    (hlt : ∑ r, l r * t r = 1) (hW : ∀ f ∈ W, ∑ r, l r * f r = 0)
    (huW : ∀ f ∈ W, ∑ r, l r * u r * f r = 0) :
    ∃ e, (∀ f ∈ W, ∑ r, slice u l e r * f r = 0) ∧ ∑ r, slice u l e r * t r = 1 := by
  have hs := (orth_iff_slices W u l).mp ⟨hW, huW⟩
  have hsum := sum_slice_add_sum_slice u l t
  rw [hlt] at hsum
  rcases zmod_two_cases (∑ r, slice u l 0 r * t r) with h | h
  · refine ⟨1, hs.2, ?_⟩
    rwa [h, zero_add] at hsum
  · exact ⟨0, hs.1, h⟩

/-- `t ∉ W ⊔ uW` iff some dual witness against `W` alone is supported on a single fiber
`{u = e}` of the left operand. -/
theorem notMem_sup_iff_exists_fiber (W : Submodule (ZMod 2) (R → ZMod 2)) (u t : R → ZMod 2) :
    t ∉ W ⊔ W.map (LinearMap.mulLeft (ZMod 2) u) ↔
      ∃ e : ZMod 2, ∃ l : R → ZMod 2, (∀ r, u r ≠ e → l r = 0) ∧ ∑ r, l r * t r = 1 ∧
        ∀ f ∈ W, ∑ r, l r * f r = 0 := by
  rw [notMem_sup_iff]
  constructor
  · rintro ⟨l, hlt, hW, huW⟩
    obtain ⟨e, hse, hst⟩ := exists_slice_witness W hlt hW huW
    exact ⟨e, slice u l e, fun r hr => by simp [slice, hr], hst, hse⟩
  · rintro ⟨e, l, hsupp, hlt, hW⟩
    refine ⟨l, hlt, hW, fun f hf => ?_⟩
    have hlu : ∀ r, l r * u r = e * l r := by
      intro r
      by_cases hr : u r = e
      · rw [hr, mul_comm]
      · rw [hsupp r hr, zero_mul, mul_zero]
    simp only [hlu, mul_assoc, ← Finset.mul_sum, hW f hf, mul_zero]

end Slices

/-! ### Combination: witnesses against the last AND gate after preprocessing -/

section Combined

variable {R K ι : Type*} [Fintype R] [Field K] [Algebra (ZMod 2) K]

/-- If `W` contains the power signals for `k < w`, every dual witness `l` against `W` has more
than `w` rows in its support. This applies to every `l` of `notMem_sup_iff`. -/
theorem lt_card_support_of_dual (b : Module.Basis ι (ZMod 2) K) {enc : R → K}
    (henc : Function.Injective enc) {w : ℕ} {W : Submodule (ZMod 2) (R → ZMod 2)}
    (hW : ∀ k < w, ∀ i, powSignal b enc k i ∈ W) {t l : R → ZMod 2}
    (hlt : ∑ r, l r * t r = 1) (hl : ∀ f ∈ W, ∑ r, l r * f r = 0) :
    w < #{r | l r ≠ 0} := by
  have key : ∀ f : R → ZMod 2, ∑ r, l r * f r = ∑ r ∈ {r | l r ≠ 0}, f r := by
    intro f
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases zmod_two_cases (l r) with h | h <;> simp [h]
  refine lt_card_of_isParityWitness b henc (F := W) hW (t := t) ⟨fun f hf => ?_, ?_⟩
  · rw [← key]
    exact hl f hf
  · rw [← key]
    exact hlt

/-- If `W` contains the power signals for `k < w` and `t ∉ W ⊔ uW`, some dual witness against
`W` lives on one fiber `{u = e}` and has more than `w` rows; in particular that fiber has more
than `w` rows. -/
theorem exists_fiber_witness_large (b : Module.Basis ι (ZMod 2) K) {enc : R → K}
    (henc : Function.Injective enc) {w : ℕ} {W : Submodule (ZMod 2) (R → ZMod 2)}
    (hW : ∀ k < w, ∀ i, powSignal b enc k i ∈ W) {u t : R → ZMod 2}
    (ht : t ∉ W ⊔ W.map (LinearMap.mulLeft (ZMod 2) u)) :
    ∃ e : ZMod 2, ∃ l : R → ZMod 2, (∀ r, u r ≠ e → l r = 0) ∧ ∑ r, l r * t r = 1 ∧
      (∀ f ∈ W, ∑ r, l r * f r = 0) ∧ w < #{r | l r ≠ 0} ∧ w < #{r | u r = e} := by
  obtain ⟨e, l, hsupp, hlt, hl⟩ := (notMem_sup_iff_exists_fiber W u t).mp ht
  have hlarge := lt_card_support_of_dual b henc hW hlt hl
  refine ⟨e, l, hsupp, hlt, hl, hlarge, lt_of_lt_of_le hlarge (card_le_card ?_)⟩
  intro r
  simp only [mem_filter, mem_univ, true_and]
  exact fun hr => by_contra fun hue => hr (hsupp r hue)

end Combined

end ParityWitness

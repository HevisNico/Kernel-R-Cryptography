import HostMap
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # Dihedral twins: the layer linearisation of the host map over `DihedralGroup k`

Formalises the layer linearisation of the host map over the dihedral groups, HOST-MAP §1.11
(solvable twins). Over `G = DihedralGroup k` (`S₃ = D₃` for `k = 3`, `D₅` for `k = 5`) the host
map `F_H` splits into a sign layer, linear over `F₂ = ZMod 2`, and an index layer, linear over
`ZMod k` with coefficients fixed by the sign layer. Membership in `Im F_H` is therefore a linear
system over `F₂` followed by a linear system over `ZMod k`. It reuses `hostMap`, `hostMap_apply`,
`incidence` and `incidence_mulVec` from `HostMap.lean` (namespace `HostMap`).

Setting. Mathlib's `DihedralGroup k` has the rotations `r i` and the reflections `sr i`,
`i : ZMod k`, with `r i * r j = r (i + j)`, `r i * sr j = sr (j - i)`, `sr i * r j = sr (i + j)`
and `sr i * sr j = r (j - i)`. An element `g` is encoded by its sign `sgn g : ZMod 2` (`0` on
`r i`, `1` on `sr i`) and its index `idx g : ZMod k` (the `i` of `r i` or `sr i`); `mk s t` is
the element of sign `s` and index `t`. The sign character is `eps : ZMod 2 → ZMod k`
(`ε 0 = 1`, `ε 1 = -1`). The host has `m` constraints over `n` variables with scopes
`W : Fin m → Fin 3 → Fin n` (no simplicity or regularity hypothesis), and
`F_H(z)_j = z (W j 0) * z (W j 1) * z (W j 2)`. For a sign vector `s : Fin n → ZMod 2` and a
constraint `j` with scope `(a, b, c)`, `coef (s ∘ W j)` is the coefficient vector
`(ε(s_b + s_c), ε(s_c), 1)`, `twistForm W s t j = ε(s_b + s_c) t_a + ε(s_c) t_b + t_c` is the
twisted linear form of `j`, and `twistMatrix W s : Matrix (Fin m) (Fin n) (ZMod k)` is the matrix
`M_s` of these forms. The sign system of `y` is the incidence system over `F₂`,
`s_a + s_b + s_c = sgn (y j)` for every constraint `j`.

Main results
1. Two-layer multiplication. `sgn_mul`, `idx_mul` : `sgn (x y) = sgn x + sgn y` and
   `idx (x y) = ε(sgn y) idx x + idx y`; `sgn_mul_mul`, `idx_mul_mul` : the same for three
   factors; `eq_iff_sgn_idx` : an element is determined by its sign and its index.
2. Layer formulas. `sgn_hostMap` : `sgn (F_H(z)_j) = s_a + s_b + s_c` in `ZMod 2`;
   `idx_hostMap` : `idx (F_H(z)_j) = twistForm W s t j` in `ZMod k`, with `s = sgn ∘ z`,
   `t = idx ∘ z`; `twistForm_apply` : the explicit form `ε(s_b + s_c) t_a + ε(s_c) t_b + t_c`;
   `hostMap_mk` : `F_H(mk s t)_j = mk (s_a + s_b + s_c) (twistForm W s t j)`;
   `twistMatrix_mulVec` : `M_s t = twistForm W s t`.
3. The image. `mem_range_iff` : for every host, `y ∈ Im F_H` iff some `s : Fin n → ZMod 2`
   solves the sign system and, at that `s`, some `t : Fin n → ZMod k` solves
   `twistForm W s t j = idx (y j)` for all `j`; `mem_range_iff_mulVec` : the same in matrix
   form, `M s = sgn ∘ y` over `F₂` (`M = incidence (ZMod 2) W`) and `M_s t = idx ∘ y` over
   `ZMod k`.
4. No branching. `sign_unique` : if the incidence system over `F₂` has trivial kernel, two sign
   vectors solving the sign system for the same `y` are equal; `sgn_eq_of_hostMap_eq` : then
   every preimage `z` of `y` has the sign vector `s`; `mem_range_iff_of_ker` : then, if `s`
   solves the sign system, `y ∈ Im F_H` iff the system `twistForm W s t = idx ∘ y` over `ZMod k`
   is solvable; `ker_incidence_iff` : the kernel hypothesis is
   `LinearMap.ker (incidence (ZMod 2) W).mulVecLin = ⊥`.
5. Instances. `mem_range_iff_S3` (`S₃ = D₃`, index layer over `ZMod 3`) and `mem_range_iff_D5`
   (index layer over `ZMod 5`).
6. The mirror encoding. `mk_zero_mul_r` : `g = τ^s c^t` with `c = r 1`, `τ = sr 0`,
   `s = sgn g`, `t = idx g` (Mathlib's encoding); `r_mul_mk_zero` : `g = c^t' τ^s` with
   `t' = idxMirror g = ε(s) t`; `idxMirror_mul_mul`, `idxMirror_hostMap` : in the encoding
   `g = c^t' τ^s` the coefficients are `(1, ε(s_a), ε(s_a + s_b))`.
7. Sanity check. On the one-variable host `hostCube` (`F_H(z) = z³`) over `D₃`:
   `notMem_range_hostCube_r_one` and `mem_range_hostCube_sr_one`, by `decide`, and
   `notMem_range_hostCube_r_one_of_layers`, the first one again from `mem_range_iff_of_ker`
   (sign layer `3 s = 0`, so `s = 0`; index layer `3 t = 1` in `ZMod 3`, unsolvable).

Conventions. Mathlib's encoding is `g = τ^s c^t`, the mirror of the encoding `g = c^t' τ^s`.
The two indices of an element of sign `s` differ by the factor `ε(s)` (`t' = ε(s) t`), and
this change of index exchanges the coefficients `(ε(s_b + s_c), ε(s_c), 1)` of the first
encoding and `(1, ε(s_a), ε(s_a + s_b))` of the second (statement 6). The layer statements
2–4 use Mathlib's encoding. In both encodings the coefficients depend only on the signs of the
scope.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace DihedralTwin

open HostMap DihedralGroup Matrix

/-! ## Signs, indices and the two-layer multiplication rule -/

section Layers

variable {k : ℕ}

/-- The sign `s(g) ∈ ZMod 2` of a dihedral element: `0` on rotations, `1` on reflections. -/
def sgn : DihedralGroup k → ZMod 2
  | r _ => 0
  | sr _ => 1

/-- The index `t(g) ∈ ZMod k` of a dihedral element: the `i` of `r i` or `sr i`. -/
def idx : DihedralGroup k → ZMod k
  | r i => i
  | sr i => i

/-- The dihedral element of sign `s` and index `t`: `r t` if `s = 0`, `sr t` otherwise. -/
def mk (s : ZMod 2) (t : ZMod k) : DihedralGroup k :=
  if s = 0 then r t else sr t

/-- The sign character `ε : ZMod 2 → ZMod k`, `ε 0 = 1`, `ε 1 = -1`. -/
def eps (s : ZMod 2) : ZMod k :=
  if s = 0 then 1 else -1

@[simp] theorem sgn_r (i : ZMod k) : sgn (r i) = 0 := rfl

@[simp] theorem sgn_sr (i : ZMod k) : sgn (sr i) = 1 := rfl

@[simp] theorem idx_r (i : ZMod k) : idx (r i) = i := rfl

@[simp] theorem idx_sr (i : ZMod k) : idx (sr i) = i := rfl

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  revert s
  decide

@[simp] theorem eps_zero : eps 0 = (1 : ZMod k) := rfl

@[simp] theorem eps_one : eps 1 = (-1 : ZMod k) := rfl

@[simp] theorem mk_zero (t : ZMod k) : mk 0 t = r t := rfl

@[simp] theorem mk_one (t : ZMod k) : mk 1 t = sr t := rfl

/-- `ε` is a character: `ε(a + b) = ε(a) ε(b)`. -/
theorem eps_add (a b : ZMod 2) : eps (a + b) = (eps a * eps b : ZMod k) := by
  have h : (1 + 1 : ZMod 2) = 0 := rfl
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [h]

/-- `ε(s)² = 1`. -/
theorem eps_mul_self (s : ZMod 2) : eps s * eps s = (1 : ZMod k) := by
  rcases zmod_two_cases s with rfl | rfl <;> simp

@[simp] theorem sgn_mk (s : ZMod 2) (t : ZMod k) : sgn (mk s t) = s := by
  rcases zmod_two_cases s with rfl | rfl <;> rfl

@[simp] theorem idx_mk (s : ZMod 2) (t : ZMod k) : idx (mk s t) = t := by
  rcases zmod_two_cases s with rfl | rfl <;> rfl

@[simp] theorem mk_sgn_idx (g : DihedralGroup k) : mk (sgn g) (idx g) = g := by
  cases g <;> rfl

/-- A dihedral element is determined by its sign and its index. -/
theorem eq_iff_sgn_idx {g h : DihedralGroup k} : g = h ↔ sgn g = sgn h ∧ idx g = idx h := by
  refine ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun ⟨hs, ht⟩ => ?_⟩
  rw [← mk_sgn_idx g, ← mk_sgn_idx h, hs, ht]

/-- **Sign layer.** The sign is a homomorphism to `ZMod 2`. -/
theorem sgn_mul (x y : DihedralGroup k) : sgn (x * y) = sgn x + sgn y := by
  rcases x with i | i <;> rcases y with j | j <;> rfl

/-- **Index layer.** `idx (x y) = ε(sgn y) idx x + idx y`. -/
theorem idx_mul (x y : DihedralGroup k) : idx (x * y) = eps (sgn y) * idx x + idx y := by
  rcases x with i | i <;> rcases y with j | j <;> simp <;> ring

/-- The sign of a product of three elements. -/
theorem sgn_mul_mul (a b c : DihedralGroup k) : sgn (a * b * c) = sgn a + sgn b + sgn c := by
  rw [sgn_mul, sgn_mul]

/-- The index of a product of three elements:
`idx (a b c) = ε(s_b + s_c) t_a + ε(s_c) t_b + t_c`. -/
theorem idx_mul_mul (a b c : DihedralGroup k) :
    idx (a * b * c) = eps (sgn b + sgn c) * idx a + eps (sgn c) * idx b + idx c := by
  rw [idx_mul, idx_mul, eps_add]
  ring

end Layers

/-! ## The layer linearisation of the host map -/

section Host

variable {k n m : ℕ}

/-- The coefficients of the twisted linear form of a constraint whose scope has the sign pattern
`σ = (s_a, s_b, s_c)`: `(ε(s_b + s_c), ε(s_c), 1)`. -/
def coef (σ : Fin 3 → ZMod 2) : Fin 3 → ZMod k :=
  ![eps (σ 1 + σ 2), eps (σ 2), 1]

/-- The twisted linear form of constraint `j` at the sign vector `s`, applied to `t`:
`∑_i coef (s ∘ W j) i * t (W j i)`. -/
def twistForm (W : Fin m → Fin 3 → Fin n) (s : Fin n → ZMod 2) (t : Fin n → ZMod k)
    (j : Fin m) : ZMod k :=
  ∑ i : Fin 3, coef (fun i => s (W j i)) i * t (W j i)

/-- The twisted linear form, explicitly: `ε(s_b + s_c) t_a + ε(s_c) t_b + t_c`. -/
theorem twistForm_apply (W : Fin m → Fin 3 → Fin n) (s : Fin n → ZMod 2)
    (t : Fin n → ZMod k) (j : Fin m) :
    twistForm W s t j = eps (s (W j 1) + s (W j 2)) * t (W j 0) +
      eps (s (W j 2)) * t (W j 1) + t (W j 2) := by
  simp [twistForm, coef, Fin.sum_univ_three]

/-- The matrix `M_s` over `ZMod k` of the twisted linear forms at the sign vector `s`:
`(M_s)_{j,v}` is the sum of the coefficients of the positions of `v` in the scope of `j`. -/
def twistMatrix (W : Fin m → Fin 3 → Fin n) (s : Fin n → ZMod 2) :
    Matrix (Fin m) (Fin n) (ZMod k) :=
  Matrix.of fun j v => ∑ i : Fin 3, if W j i = v then coef (fun i => s (W j i)) i else 0

/-- `M_s t` is the vector of the twisted linear forms. -/
theorem twistMatrix_mulVec (W : Fin m → Fin 3 → Fin n) (s : Fin n → ZMod 2)
    (t : Fin n → ZMod k) : twistMatrix W s *ᵥ t = twistForm W s t := by
  funext j
  simp only [twistMatrix, twistForm, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- **Sign layer of `F_H`.** `sgn (F_H(z)_j) = s_a + s_b + s_c` in `ZMod 2`. -/
theorem sgn_hostMap (W : Fin m → Fin 3 → Fin n) (z : Fin n → DihedralGroup k) (j : Fin m) :
    sgn (hostMap W z j) = sgn (z (W j 0)) + sgn (z (W j 1)) + sgn (z (W j 2)) :=
  sgn_mul_mul _ _ _

/-- **Index layer of `F_H`.** `idx (F_H(z)_j)` is the twisted linear form of `j` at the sign
vector of `z`, applied to the index vector of `z`. -/
theorem idx_hostMap (W : Fin m → Fin 3 → Fin n) (z : Fin n → DihedralGroup k) (j : Fin m) :
    idx (hostMap W z j) = twistForm W (fun v => sgn (z v)) (fun v => idx (z v)) j := by
  rw [twistForm_apply, hostMap_apply, idx_mul_mul]

/-- `F_H` in layer coordinates: `F_H(mk s t)_j = mk (s_a + s_b + s_c) (twistForm W s t j)`. -/
theorem hostMap_mk (W : Fin m → Fin 3 → Fin n) (s : Fin n → ZMod 2) (t : Fin n → ZMod k)
    (j : Fin m) :
    hostMap W (fun v => mk (s v) (t v)) j =
      mk (s (W j 0) + s (W j 1) + s (W j 2)) (twistForm W s t j) := by
  rw [eq_iff_sgn_idx, sgn_hostMap, idx_hostMap]
  simp

/-- **The image of `F_H`** (layer linearisation). On every host, `y ∈ Im F_H` iff the sign
system over `F₂` has a solution `s` at which the twisted system over `ZMod k` is solvable. -/
theorem mem_range_iff (W : Fin m → Fin 3 → Fin n) (y : Fin m → DihedralGroup k) :
    y ∈ Set.range (hostMap W) ↔
      ∃ s : Fin n → ZMod 2, (∀ j, s (W j 0) + s (W j 1) + s (W j 2) = sgn (y j)) ∧
        ∃ t : Fin n → ZMod k, ∀ j, twistForm W s t j = idx (y j) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨fun v => sgn (z v), fun j => (sgn_hostMap W z j).symm,
      fun v => idx (z v), fun j => (idx_hostMap W z j).symm⟩
  · rintro ⟨s, hs, t, ht⟩
    refine ⟨fun v => mk (s v) (t v), funext fun j => ?_⟩
    rw [hostMap_mk, hs j, ht j, mk_sgn_idx]

/-- **The image of `F_H`, matrix form.** `y ∈ Im F_H` iff `M s = sgn ∘ y` over `F₂` for some
`s`, with `M` the incidence matrix, and `M_s t = idx ∘ y` over `ZMod k` for some `t`. -/
theorem mem_range_iff_mulVec (W : Fin m → Fin 3 → Fin n) (y : Fin m → DihedralGroup k) :
    y ∈ Set.range (hostMap W) ↔
      ∃ s : Fin n → ZMod 2, incidence (ZMod 2) W *ᵥ s = (fun j => sgn (y j)) ∧
        ∃ t : Fin n → ZMod k, twistMatrix W s *ᵥ t = fun j => idx (y j) := by
  simp only [mem_range_iff, funext_iff, incidence_mulVec, twistMatrix_mulVec]

/-- **Uniqueness of the sign layer.** If the incidence system over `F₂` has trivial kernel, two
sign vectors solving the sign system for the same `y` are equal. -/
theorem sign_unique {W : Fin m → Fin 3 → Fin n}
    (hker : ∀ u : Fin n → ZMod 2, (∀ j, u (W j 0) + u (W j 1) + u (W j 2) = 0) → u = 0)
    {y : Fin m → DihedralGroup k} {s s' : Fin n → ZMod 2}
    (hs : ∀ j, s (W j 0) + s (W j 1) + s (W j 2) = sgn (y j))
    (hs' : ∀ j, s' (W j 0) + s' (W j 1) + s' (W j 2) = sgn (y j)) : s = s' :=
  sub_eq_zero.1 <| hker (s - s') fun j => by
    simp only [Pi.sub_apply]
    linear_combination hs j - hs' j

/-- Under the kernel hypothesis, every preimage of `y` has the sign vector `s`. -/
theorem sgn_eq_of_hostMap_eq {W : Fin m → Fin 3 → Fin n}
    (hker : ∀ u : Fin n → ZMod 2, (∀ j, u (W j 0) + u (W j 1) + u (W j 2) = 0) → u = 0)
    {y : Fin m → DihedralGroup k} {s : Fin n → ZMod 2}
    (hs : ∀ j, s (W j 0) + s (W j 1) + s (W j 2) = sgn (y j)) {z : Fin n → DihedralGroup k}
    (hz : hostMap W z = y) : (fun v => sgn (z v)) = s :=
  sign_unique hker (fun j => by rw [← sgn_hostMap, hz]) hs

/-- **No branching.** If the incidence system over `F₂` has trivial kernel and `s` solves the
sign system for `y`, then `y ∈ Im F_H` iff the twisted system at `s` is solvable over `ZMod k`. -/
theorem mem_range_iff_of_ker {W : Fin m → Fin 3 → Fin n}
    (hker : ∀ u : Fin n → ZMod 2, (∀ j, u (W j 0) + u (W j 1) + u (W j 2) = 0) → u = 0)
    {y : Fin m → DihedralGroup k} {s : Fin n → ZMod 2}
    (hs : ∀ j, s (W j 0) + s (W j 1) + s (W j 2) = sgn (y j)) :
    y ∈ Set.range (hostMap W) ↔ ∃ t : Fin n → ZMod k, ∀ j, twistForm W s t j = idx (y j) := by
  rw [mem_range_iff]
  constructor
  · rintro ⟨s', hs', ht⟩
    rwa [sign_unique hker hs' hs] at ht
  · exact fun ht => ⟨s, hs, ht⟩

/-- The kernel hypothesis is the triviality of the kernel of the incidence matrix over `F₂`. -/
theorem ker_incidence_iff (W : Fin m → Fin 3 → Fin n) :
    (∀ u : Fin n → ZMod 2, (∀ j, u (W j 0) + u (W j 1) + u (W j 2) = 0) → u = 0) ↔
      LinearMap.ker (incidence (ZMod 2) W).mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  simp only [Matrix.mulVecLin_apply, funext_iff, incidence_mulVec, Pi.zero_apply]

/-- **`S₃ = D₃`.** The image of `F_H` over `DihedralGroup 3`: a sign system over `F₂`, then a
twisted system over `ZMod 3`. -/
theorem mem_range_iff_S3 (W : Fin m → Fin 3 → Fin n) (y : Fin m → DihedralGroup 3) :
    y ∈ Set.range (hostMap W) ↔
      ∃ s : Fin n → ZMod 2, (∀ j, s (W j 0) + s (W j 1) + s (W j 2) = sgn (y j)) ∧
        ∃ t : Fin n → ZMod 3, ∀ j, twistForm W s t j = idx (y j) :=
  mem_range_iff W y

/-- **`D₅`.** The image of `F_H` over `DihedralGroup 5`: a sign system over `F₂`, then a
twisted system over `ZMod 5`. -/
theorem mem_range_iff_D5 (W : Fin m → Fin 3 → Fin n) (y : Fin m → DihedralGroup 5) :
    y ∈ Set.range (hostMap W) ↔
      ∃ s : Fin n → ZMod 2, (∀ j, s (W j 0) + s (W j 1) + s (W j 2) = sgn (y j)) ∧
        ∃ t : Fin n → ZMod 5, ∀ j, twistForm W s t j = idx (y j) :=
  mem_range_iff W y

end Host

/-! ## The mirror encoding -/

section Mirror

variable {k n m : ℕ}

/-- Mathlib's encoding: `g = τ^s c^t` with `τ = sr 0`, `c = r 1`, `s = sgn g`, `t = idx g`
(`mk s 0` is `1` or `τ`, and `r t = c^t`). -/
theorem mk_zero_mul_r (g : DihedralGroup k) : mk (sgn g) 0 * r (idx g) = g := by
  cases g <;> simp

/-- The index of `g` in the mirror encoding `g = c^t' τ^s`: `t' = ε(sgn g) idx g`. -/
def idxMirror (g : DihedralGroup k) : ZMod k :=
  eps (sgn g) * idx g

/-- The mirror encoding: `g = c^t' τ^s` with `t' = idxMirror g` and `s = sgn g`. -/
theorem r_mul_mk_zero (g : DihedralGroup k) : r (idxMirror g) * mk (sgn g) 0 = g := by
  cases g <;> simp [idxMirror]

/-- In the mirror encoding, the index of a product of three elements has the coefficients
`(1, ε(s_a), ε(s_a + s_b))`. -/
theorem idxMirror_mul_mul (a b c : DihedralGroup k) :
    idxMirror (a * b * c) =
      idxMirror a + eps (sgn a) * idxMirror b + eps (sgn a + sgn b) * idxMirror c := by
  simp only [idxMirror, sgn_mul_mul, idx_mul_mul, eps_add]
  linear_combination (eps (sgn a) * eps (sgn b) * idx b + eps (sgn a) * idx a) *
      eps_mul_self (k := k) (sgn c) +
    eps (sgn a) * idx a * eps (sgn c) ^ 2 * eps_mul_self (k := k) (sgn b)

/-- The index layer of `F_H` in the mirror encoding:
`t'(F_H(z)_j) = t'_a + ε(s_a) t'_b + ε(s_a + s_b) t'_c`. -/
theorem idxMirror_hostMap (W : Fin m → Fin 3 → Fin n) (z : Fin n → DihedralGroup k)
    (j : Fin m) :
    idxMirror (hostMap W z j) = idxMirror (z (W j 0)) +
      eps (sgn (z (W j 0))) * idxMirror (z (W j 1)) +
        eps (sgn (z (W j 0)) + sgn (z (W j 1))) * idxMirror (z (W j 2)) :=
  idxMirror_mul_mul _ _ _

end Mirror

/-! ## Sanity check: the cube map on `D₃` -/

section Cube

/-- The host with one constraint `(0, 0, 0)` on one variable: `F_H(z) = z³`. -/
def hostCube : Fin 1 → Fin 3 → Fin 1 := fun _ _ => 0

/-- `r 1` is not a cube in `D₃` (exhaustive check). -/
theorem notMem_range_hostCube_r_one :
    (fun _ => r 1 : Fin 1 → DihedralGroup 3) ∉ Set.range (hostMap hostCube) := by
  rw [Set.mem_range]
  decide

/-- `sr 1` is a cube in `D₃` (exhaustive check). -/
theorem mem_range_hostCube_sr_one :
    (fun _ => sr 1 : Fin 1 → DihedralGroup 3) ∈ Set.range (hostMap hostCube) := by
  rw [Set.mem_range]
  decide

/-- `r 1` is not a cube in `D₃`, from the layers: the sign system `3 s = 0` has trivial kernel
and the solution `s = 0`, at which the twisted system is `3 t = 1` in `ZMod 3`. -/
theorem notMem_range_hostCube_r_one_of_layers :
    (fun _ => r 1 : Fin 1 → DihedralGroup 3) ∉ Set.range (hostMap hostCube) := by
  have hker : ∀ u : Fin 1 → ZMod 2,
      (∀ j, u (hostCube j 0) + u (hostCube j 1) + u (hostCube j 2) = 0) → u = 0 := by
    decide
  rw [mem_range_iff_of_ker hker (s := 0) (fun _ => rfl)]
  rintro ⟨t, ht⟩
  have h := ht 0
  simp only [twistForm_apply, hostCube, Pi.zero_apply, add_zero, eps_zero, one_mul, idx_r] at h
  revert h
  generalize t 0 = a
  revert a
  decide

end Cube

end DihedralTwin

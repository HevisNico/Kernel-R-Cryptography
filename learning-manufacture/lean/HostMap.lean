import GadgetCurriculum
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-! # The host map `F_H`: twists, position freedom and degree-1 annihilators

Formalises the elementary part of KH's notes on the host map, as refereed by R6: the `Z₃`-twist
and the non-injectivity of `F_H` when `3 ∣ |G|`, the characterisation of host-independent twists,
the abelian-twist ↔ `ker M` equivalence (KH §1.1, §1.4; R6 §1.1), R6's position freedom (R6
§1.2), and KH's Lemma 3.2 on degree-1 annihilators (KH §3.2; R6 §3). It works in the instance
system of `GadgetCurriculum.lean` (namespace `GadgetCurriculum`) and reuses its `Sat`,
`Satisfiable` and `NoHom`.

Setting. `G` is a group, the host has `m` constraints over `n` variables with scopes
`W : Fin m → Fin 3 → Fin n`, and the host map is `hostMap W : G^n → G^m`,
`F_H(z)_j = z (W j 0) * z (W j 1) * z (W j 2)`. Positions are `0, 1, 2` (the paper's `1, 2, 3`):
`OnlyFirst W v` (R6's `P1`) says that `v` occurs only at position `0` of its constraints, and
`OnlyLast W v` (R6's `P3`) only at position `2`. A collision is a pair `z ≠ z'` with
`hostMap W z = hostMap W z'`; with pointwise products of `Fin n → G` it is written `z' = z * t`
(right form) or `z' = s * z` (left form). `Simple W` : injective scopes, and distinct constraints
have distinct variable sets. Over a field `K`, a degree-1 polynomial on `G^m` is
`y ↦ c + ∑_j φ_j(y_j)`; it annihilates `Im F_H` if `c + ∑_j φ_j(F_H(z)_j) = 0` for every `z`,
and it is trivial if every `φ_j` is constant (it is then the zero function on `G^m`).
`incidence K W` is the incidence matrix `M` over `K` (`M_{j,v}` = number of positions of `v` in
the scope of `j`).

Main results
1. `forall_sat_iff` : `(∀ j, Sat W b z j) ↔ hostMap W z = b`; `satisfiable_iff` :
   `Satisfiable W b ↔ b ∈ Set.range (hostMap W)`.
2. The `Z₃`-twist. `hostMap_mul_const` : if `t ^ 3 = 1` and every `z v` commutes with `t`, then
   `hostMap W (fun v => z v * t) = hostMap W z`, on every host; `hostMap_mul_const_of_mem_zpowers`
   is the case `z ∈ ⟨t⟩^n`. Position form (R6): `hostMap_mul_const_of_pos` needs the commutation
   only at positions `1` and `2` of each constraint, and `hostMap_const_mul_of_pos` (left twist
   `t * z`) only at positions `0` and `1`. `not_injective_of_pow_three` : for `n ≥ 1`,
   `t ^ 3 = 1` and `t ≠ 1`, `hostMap W` is not injective; `not_injective_of_orderOf_eq_three`,
   `not_injective_of_three_dvd_card` (Cauchy), and `not_injective_alternatingGroup_five` : never
   injective over `A₅` (`three_dvd_card_alternatingGroup_five`, from `|A₅| = 60`).
3. Host-independent twists. `twist_iff` : `φ a * φ b * φ c = a * b * c` for all `a, b, c` iff
   `φ x = x * s` for some central `s` with `s ^ 3 = 1`. `twist_of_hostMap` : if `φ` preserves
   `hostMap W` at every `z`, one constraint with injective scope already forces the identity.
   `forall_host_twist_iff` : for `n ≥ 3`, the coordinatewise map `z ↦ φ ∘ z` preserves
   `hostMap W` for every host with injective scopes and every `z` iff `φ x = x * s` with
   `s ∈ Subgroup.center G` and `s ^ 3 = 1`.
4. Position freedom (R6). `hostMap_update_mul_of_onlyFirst` : for `v ∈ P1`, if `t` twists `z`
   (`hostMap W (z * t) = hostMap W z`), it twists `Function.update z v g` for every `g`.
   `collision_update_of_onlyFirst` (R6's form) : for a collision `(z, z')` with `z' = z * t` and
   any `g`, `(update z v g, update z' v (g * t v))` is again a collision.
   `hostMap_mul_update_of_onlyLast`, `collision_update_of_onlyLast` : the same for `v ∈ P3` with
   `z' = s * z` and partner value `s v * g`. `hostMap_mul_const_of_onlyFirst`,
   `hostMap_const_mul_of_onlyLast` : the `Z₃`-twist with `z v` arbitrary at `v ∈ P1` (resp. `P3`)
   and the other coordinates commuting with `t`. `exists_collision_of_onlyFirst`,
   `exists_collision_of_onlyLast` : if `v ∈ P1` (resp. `P3`), `t ^ 3 = 1` and `t ≠ 1`, then for
   every `g` some collision `z ≠ z'` has `z v = g` and `z' v = g * t` (resp. `t * g`).
   `exists_collision_alternatingGroup_five` : over `A₅`, for `v ∈ P1 ∪ P3` and every `g` (for
   instance of order 5), some collision has `z v = g` and `z' v ≠ g`.
5. Degree-1 annihilators (Lemma 3.2). `degOne_const` : (a) on a simple host, if `NoHom G K`,
   every degree-1 annihilator is trivial. `annihilator_of_hom` : (b) for an additive
   `χ : G → K` and a left kernel vector `λ` of `M` (`λ ᵥ* M = 0`),
   `∑_j λ_j χ(F_H(z)_j) = 0` for every `z`. `degOne_iff` : on a simple host with `n < m`, a
   non-trivial degree-1 annihilator over `K` exists iff `¬ NoHom G K`.
   `noHom_alternatingGroup_five`, `degOne_const_alternatingGroup_five` : `A₅` is perfect
   (Mathlib's `commutator_alternatingGroup_eq_top`), so over every field every degree-1
   annihilator of `Im F_H` on a simple host is trivial.
6. Abelian twists, `G = Multiplicative K`. `hostMap_ofAdd` : `F_H` is `M` acting additively;
   `hostMap_eq_iff_mulVec` : `F_H(z) = F_H(z')` iff `M (z' − z) = 0`; `injective_iff_ker` :
   `F_H` is injective iff `ker M = 0`.

Comparison with the paper
- The twist identity needs only `t ^ 3 = 1` and commutation with `t` (KH: `z ∈ C_G(t)^n`, `t` of
  order 3); `t ≠ 1` is used only to make `z * t ≠ z`. The position form, where position `0` is
  free for right twists and position `2` for left twists, is R6's.
- `twist_iff` is R6's pointwise statement for uniform coordinatewise maps; for maps on `K^n`,
  `K ≤ G`, apply it to the group `K`. The host-level form needs `n ≥ 3`: for `n < 3` the only
  host with injective scopes has `m = 0`, so the left side holds for every `φ` and the
  equivalence is false (for `|G| ≥ 2`).
- Position freedom is stated for every collision, written in the right form (P1) or the left
  form (P3); every collision has both forms (`t = z⁻¹ z'`, `s = z' z⁻¹`). Its corollary refutes,
  at `v ∈ P1 ∪ P3`, KH's claim that values of order 5 avoid every known collision family (R6's
  verdict). Nothing is claimed for `v ∉ P1 ∪ P3`, where (NC_5′) is open.
- Lemma 3.2: the paper's condition `p ∣ |G^ab|` is replaced by `¬ NoHom G K`
  (`Hom(G, (K, +)) ≠ 0`); the equivalence of the two over `F_p` is not formalised. Part (a)
  uses the 8-term alternating sum over the scope of one constraint (the `U = vars(j)` component
  of the paper, evaluated with the other variables at `1`), and needs simplicity; part (b) needs
  no hypothesis on the host, and `n < m` is used only to produce `λ ≠ 0`.
- The abelian-twist equivalence is formalised for `K ≅ F_p` (and any field); for `F_p^r` it
  holds coordinatewise and is not stated.

Not formalised
- The counts (the fraction `(10·3^n − 9)/60^n`, the `A₄` family and the `S₃`/`D₅` kernel
  families, all heuristic), R6's converse that the variables allowed to leave `C(t)` in a
  `Z₃`-type twist are exactly `P1 ∪ P3`, the frequency `|P1 ∪ P3| ≈ 2n·3^{−Δ}` on random hosts
  and the failure of (INJ_gen), the rank of `M` over `F₂` on random hosts, stopping sets and
  collision supports, the first moments, unit propagation, the AC⁰ rung, Lemma 3.1 (it needs
  Razborov–Smolensky and a circuit model), the gluing lemma and Theorem 3.3 (Theorem A is in
  `DegreeDesign.lean`, but the gluing of signed measures and the passage to `M(d)` and
  `AI_q(d)` are not done here), and the doubled host `H_ext`.
-/

namespace HostMap

open GadgetCurriculum

/-! ## The host map -/

section Basic

variable {n m : ℕ} {G : Type*} [Group G]

/-- The host map `F_H : G^n → G^m`, `F_H(z)_j = z_{W(j,0)} z_{W(j,1)} z_{W(j,2)}`. -/
def hostMap (W : Fin m → Fin 3 → Fin n) (z : Fin n → G) : Fin m → G :=
  fun j => z (W j 0) * z (W j 1) * z (W j 2)

@[simp] theorem hostMap_apply (W : Fin m → Fin 3 → Fin n) (z : Fin n → G) (j : Fin m) :
    hostMap W z j = z (W j 0) * z (W j 1) * z (W j 2) := rfl

/-- Constraint `j` of `b` holds at `z` iff `F_H(z)_j = b_j`. -/
theorem sat_iff_hostMap {W : Fin m → Fin 3 → Fin n} {b : Fin m → G} {z : Fin n → G}
    {j : Fin m} : Sat W b z j ↔ hostMap W z j = b j := Iff.rfl

/-- `z` satisfies every constraint of `b` iff `F_H(z) = b`. -/
theorem forall_sat_iff {W : Fin m → Fin 3 → Fin n} {b : Fin m → G} {z : Fin n → G} :
    (∀ j, Sat W b z j) ↔ hostMap W z = b := funext_iff.symm

/-- `b` is satisfiable iff it lies in the image of `F_H`. -/
theorem satisfiable_iff {W : Fin m → Fin 3 → Fin n} {b : Fin m → G} :
    Satisfiable W b ↔ b ∈ Set.range (hostMap W) :=
  exists_congr fun _ => forall_sat_iff

/-- One constraint, right twist: `(a t)(b t)(c t) = abc` if `b, c` commute with `t` and
`t³ = 1`. -/
theorem mul_const_three {a b c t : G} (hb : Commute b t) (hc : Commute c t) (ht : t ^ 3 = 1) :
    a * t * (b * t) * (c * t) = a * b * c := by
  have h3 : t * (t * t) = 1 := by rw [← ht, pow_three]
  simp only [mul_assoc, hb.symm.left_comm, hc.symm.left_comm, h3, mul_one]

/-- One constraint, left twist: `(t a)(t b)(t c) = abc` if `a, b` commute with `t` and
`t³ = 1`. -/
theorem const_mul_three {a b c t : G} (ha : Commute a t) (hb : Commute b t) (ht : t ^ 3 = 1) :
    t * a * (t * b) * (t * c) = a * b * c := by
  have h3 : t * (t * (t * c)) = c := by
    rw [← mul_assoc, ← mul_assoc, ← pow_three', ht, one_mul]
  simp only [mul_assoc, ha.symm.left_comm, hb.symm.left_comm, h3]

/-- **Host-independent twists, pointwise form** (KH §1.4, R6 §1.1). A map `φ : G → G` satisfies
`φ(a) φ(b) φ(c) = abc` for all `a, b, c` iff `φ(x) = x s` for a central `s` with `s³ = 1`. -/
theorem twist_iff {φ : G → G} :
    (∀ a b c : G, φ a * φ b * φ c = a * b * c) ↔
      ∃ s ∈ Subgroup.center G, s ^ 3 = 1 ∧ ∀ x, φ x = x * s := by
  constructor
  · intro h
    have h1 : ∀ a, φ a * φ 1 * φ 1 = a := fun a => by simpa using h a 1 1
    have h3 : φ 1 * φ 1 * φ 1 = 1 := h1 1
    have hφ : ∀ x, φ x = x * φ 1 := fun x => by
      calc φ x = φ x * (φ 1 * φ 1 * φ 1) := by rw [h3, mul_one]
        _ = (φ x * φ 1 * φ 1) * φ 1 := by simp only [mul_assoc]
        _ = x * φ 1 := by rw [h1]
    refine ⟨φ 1, Subgroup.mem_center_iff.2 fun g => ?_, by rw [pow_three, ← mul_assoc, h3], hφ⟩
    have e : φ 1 * (g * φ 1) * φ 1 = g := by simpa [hφ g] using h 1 g 1
    calc g * φ 1 = φ 1 * (g * φ 1) * φ 1 * φ 1 := by rw [e]
      _ = φ 1 * g * (φ 1 * φ 1 * φ 1) := by simp only [mul_assoc]
      _ = φ 1 * g := by rw [h3, mul_one]
  · rintro ⟨s, hs, hs3, hφ⟩ a b c
    have hc : ∀ g, Commute g s := fun g => Subgroup.mem_center_iff.1 hs g
    rw [hφ, hφ, hφ]
    exact mul_const_three (hc b) (hc c) hs3

end Basic

/-! ## The `Z₃`-twist and non-injectivity -/

section Twist

variable {n m : ℕ} {G : Type*} [Group G]

/-- **`Z₃`-twist, position form** (R6 §1.2). If `t³ = 1` and, in every constraint, the values at
positions `1` and `2` commute with `t`, then `F_H(z t) = F_H(z)` (position `0` is free). -/
theorem hostMap_mul_const_of_pos {W : Fin m → Fin 3 → Fin n} {z : Fin n → G} {t : G}
    (ht : t ^ 3 = 1) (hz : ∀ j, Commute (z (W j 1)) t ∧ Commute (z (W j 2)) t) :
    hostMap W (fun v => z v * t) = hostMap W z :=
  funext fun j => mul_const_three (hz j).1 (hz j).2 ht

/-- **Left `Z₃`-twist, position form** (R6 §1.2). If `t³ = 1` and, in every constraint, the
values at positions `0` and `1` commute with `t`, then `F_H(t z) = F_H(z)` (position `2` is
free). -/
theorem hostMap_const_mul_of_pos {W : Fin m → Fin 3 → Fin n} {z : Fin n → G} {t : G}
    (ht : t ^ 3 = 1) (hz : ∀ j, Commute (z (W j 0)) t ∧ Commute (z (W j 1)) t) :
    hostMap W (fun v => t * z v) = hostMap W z :=
  funext fun j => const_mul_three (hz j).1 (hz j).2 ht

/-- **The `Z₃`-twist** (KH §1.4, R6 §1.1). If `t³ = 1` and every `z_v` commutes with `t`, then
`F_H(z t) = F_H(z)`, on every host. -/
theorem hostMap_mul_const (W : Fin m → Fin 3 → Fin n) {z : Fin n → G} {t : G}
    (ht : t ^ 3 = 1) (hz : ∀ v, Commute (z v) t) :
    hostMap W (fun v => z v * t) = hostMap W z :=
  hostMap_mul_const_of_pos ht fun _ => ⟨hz _, hz _⟩

/-- The `Z₃`-twist on `⟨t⟩^n`. -/
theorem hostMap_mul_const_of_mem_zpowers (W : Fin m → Fin 3 → Fin n) {z : Fin n → G} {t : G}
    (ht : t ^ 3 = 1) (hz : ∀ v, z v ∈ Subgroup.zpowers t) :
    hostMap W (fun v => z v * t) = hostMap W z :=
  hostMap_mul_const W ht fun v => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hz v)
    rw [← hk]
    exact (Commute.refl t).zpow_left k

/-- The twisted point differs from `z` as soon as `n ≥ 1` and `t ≠ 1`. -/
theorem mul_const_ne (hn : 0 < n) (z : Fin n → G) {t : G} (ht1 : t ≠ 1) :
    (fun v => z v * t) ≠ z := fun h =>
  ht1 (by simpa using congrFun h ⟨0, hn⟩)

/-- **`F_H` is never injective** when `G` has an element `t ≠ 1` with `t³ = 1` and `n ≥ 1`, for
every host. -/
theorem not_injective_of_pow_three (W : Fin m → Fin 3 → Fin n) (hn : 0 < n) {t : G}
    (ht : t ^ 3 = 1) (ht1 : t ≠ 1) :
    ¬ Function.Injective (hostMap W : (Fin n → G) → Fin m → G) := fun hinj =>
  mul_const_ne hn 1 ht1 (hinj (hostMap_mul_const W ht fun _ => Commute.one_left t))

/-- An element of order `3` gives `t³ = 1` and `t ≠ 1`. -/
theorem pow_three_of_orderOf {t : G} (ht : orderOf t = 3) : t ^ 3 = 1 ∧ t ≠ 1 := by
  refine ⟨ht ▸ pow_orderOf_eq_one t, fun h1 => ?_⟩
  rw [h1, orderOf_one] at ht
  exact absurd ht (by decide)

/-- `F_H` is not injective when `G` has an element of order `3` and `n ≥ 1`. -/
theorem not_injective_of_orderOf_eq_three (W : Fin m → Fin 3 → Fin n) (hn : 0 < n) {t : G}
    (ht : orderOf t = 3) : ¬ Function.Injective (hostMap W : (Fin n → G) → Fin m → G) :=
  not_injective_of_pow_three W hn (pow_three_of_orderOf ht).1 (pow_three_of_orderOf ht).2

/-- `F_H` is not injective when `3 ∣ |G|` and `n ≥ 1` (Cauchy's theorem). -/
theorem not_injective_of_three_dvd_card [Fintype G] (W : Fin m → Fin 3 → Fin n) (hn : 0 < n)
    (h3 : 3 ∣ Fintype.card G) :
    ¬ Function.Injective (hostMap W : (Fin n → G) → Fin m → G) := by
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 3 h3
  exact not_injective_of_orderOf_eq_three W hn ht

/-- `3` divides `|A₅| = 60`. -/
theorem three_dvd_card_alternatingGroup_five :
    3 ∣ Fintype.card (alternatingGroup (Fin 5)) := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

/-- **`F_H` is never injective over `A₅`**, for every host with `n ≥ 1`. -/
theorem not_injective_alternatingGroup_five (W : Fin m → Fin 3 → Fin n) (hn : 0 < n) :
    ¬ Function.Injective
      (hostMap W : (Fin n → alternatingGroup (Fin 5)) → Fin m → alternatingGroup (Fin 5)) :=
  not_injective_of_three_dvd_card W hn three_dvd_card_alternatingGroup_five

end Twist

/-! ## Host-independent twists -/

section HostIndependent

variable {n m : ℕ} {G : Type*} [Group G]

/-- If the coordinatewise map `z ↦ φ ∘ z` preserves `F_H` at every `z`, and some constraint has
an injective scope, then `φ(a) φ(b) φ(c) = abc` for all `a, b, c`. -/
theorem twist_of_hostMap {W : Fin m → Fin 3 → Fin n} {j₀ : Fin m}
    (hj : Function.Injective (W j₀)) {φ : G → G}
    (h : ∀ z : Fin n → G, hostMap W (φ ∘ z) = hostMap W z) :
    ∀ a b c : G, φ a * φ b * φ c = a * b * c := by
  intro a b c
  have h10 : W j₀ 1 ≠ W j₀ 0 := hj.ne (by decide)
  have h20 : W j₀ 2 ≠ W j₀ 0 := hj.ne (by decide)
  have h21 : W j₀ 2 ≠ W j₀ 1 := hj.ne (by decide)
  have := congrFun (h fun v => if v = W j₀ 0 then a else if v = W j₀ 1 then b else c) j₀
  simpa [h10, h20, h21] using this

/-- **Host-independent twists** (KH §1.4, R6 §1.1). For `n ≥ 3`, the coordinatewise map
`z ↦ φ ∘ z` preserves `F_H` on every host with injective scopes and at every `z` iff
`φ(x) = x s` for a central `s` with `s³ = 1`. -/
theorem forall_host_twist_iff (hn : 3 ≤ n) {φ : G → G} :
    (∀ (m : ℕ) (W : Fin m → Fin 3 → Fin n), (∀ j, Function.Injective (W j)) →
        ∀ z : Fin n → G, hostMap W (φ ∘ z) = hostMap W z) ↔
      ∃ s ∈ Subgroup.center G, s ^ 3 = 1 ∧ ∀ x, φ x = x * s := by
  rw [← twist_iff]
  constructor
  · intro h
    exact twist_of_hostMap (W := fun (_ : Fin 1) => Fin.castLE hn) (j₀ := 0)
      (Fin.castLE_injective hn) (h 1 _ fun _ => Fin.castLE_injective hn)
  · intro h m W _ z
    funext j
    exact h _ _ _

end HostIndependent

/-! ## Position freedom -/

section Position

variable {n m : ℕ} {G : Type*} [Group G]

/-- `v` occurs only at position `0` of its constraints (R6's `P1`; positions are 0-based). -/
def OnlyFirst (W : Fin m → Fin 3 → Fin n) (v : Fin n) : Prop := ∀ j r, W j r = v → r = 0

/-- `v` occurs only at position `2` of its constraints (R6's `P3`; positions are 0-based). -/
def OnlyLast (W : Fin m → Fin 3 → Fin n) (v : Fin n) : Prop := ∀ j r, W j r = v → r = 2

/-- **Position freedom, right form** (R6 §1.2). If `v ∈ P1` and `t` twists `z`
(`F_H(z t) = F_H(z)`, pointwise product), then `t` twists `z` with `z_v` replaced by any `g`. -/
theorem hostMap_update_mul_of_onlyFirst {W : Fin m → Fin 3 → Fin n} {v : Fin n}
    (hv : OnlyFirst W v) {z t : Fin n → G} (hc : hostMap W (z * t) = hostMap W z) (g : G) :
    hostMap W (Function.update z v g * t) = hostMap W (Function.update z v g) := by
  funext j
  have hcj := congrFun hc j
  simp only [hostMap_apply, Pi.mul_apply] at hcj ⊢
  have h1 : W j 1 ≠ v := fun h => absurd (hv j 1 h) (by decide)
  have h2 : W j 2 ≠ v := fun h => absurd (hv j 2 h) (by decide)
  rw [Function.update_of_ne h1, Function.update_of_ne h2]
  by_cases h0 : W j 0 = v
  · rw [h0] at hcj
    rw [h0, Function.update_self]
    have key : t v * (z (W j 1) * t (W j 1)) * (z (W j 2) * t (W j 2)) =
        z (W j 1) * z (W j 2) := by
      apply mul_left_cancel (a := z v)
      simpa only [mul_assoc] using hcj
    simp only [mul_assoc] at key ⊢
    rw [key]
  · rwa [Function.update_of_ne h0]

/-- **Position freedom, left form** (R6 §1.2). If `v ∈ P3` and `s` twists `z` on the left
(`F_H(s z) = F_H(z)`), then `s` twists `z` with `z_v` replaced by any `g`. -/
theorem hostMap_mul_update_of_onlyLast {W : Fin m → Fin 3 → Fin n} {v : Fin n}
    (hv : OnlyLast W v) {z s : Fin n → G} (hc : hostMap W (s * z) = hostMap W z) (g : G) :
    hostMap W (s * Function.update z v g) = hostMap W (Function.update z v g) := by
  funext j
  have hcj := congrFun hc j
  simp only [hostMap_apply, Pi.mul_apply] at hcj ⊢
  have h0 : W j 0 ≠ v := fun h => absurd (hv j 0 h) (by decide)
  have h1 : W j 1 ≠ v := fun h => absurd (hv j 1 h) (by decide)
  rw [Function.update_of_ne h0, Function.update_of_ne h1]
  by_cases h2 : W j 2 = v
  · rw [h2] at hcj
    rw [h2, Function.update_self]
    have key : s (W j 0) * z (W j 0) * (s (W j 1) * z (W j 1)) * s v =
        z (W j 0) * z (W j 1) := by
      apply mul_right_cancel (b := z v)
      simpa only [mul_assoc] using hcj
    rw [← mul_assoc, key]
  · rwa [Function.update_of_ne h2]

/-- Updating then twisting on the right is updating the twisted point. -/
theorem update_mul_right (z t : Fin n → G) (v : Fin n) (g : G) :
    Function.update z v g * t = Function.update (z * t) v (g * t v) := by
  rw [Function.update_mul, Function.update_eq_self]

/-- Updating then twisting on the left is updating the twisted point. -/
theorem mul_update_left (s z : Fin n → G) (v : Fin n) (g : G) :
    s * Function.update z v g = Function.update (s * z) v (s v * g) := by
  rw [Function.update_mul, Function.update_eq_self]

/-- **Position freedom for collisions, `P1`** (R6 §1.2). If `v ∈ P1` and `(z, z')` is a
collision with `z' = z t`, then for every `g`, `(z[v ↦ g], z'[v ↦ g t_v])` is again a collision:
the two points are distinct and have the same image. -/
theorem collision_update_of_onlyFirst {W : Fin m → Fin 3 → Fin n} {v : Fin n}
    (hv : OnlyFirst W v) {z z' t : Fin n → G} (hz' : z' = z * t) (hne : z ≠ z')
    (hc : hostMap W z = hostMap W z') (g : G) :
    Function.update z v g ≠ Function.update z' v (g * t v) ∧
      hostMap W (Function.update z v g) = hostMap W (Function.update z' v (g * t v)) := by
  subst hz'
  refine ⟨fun h => hne (funext fun u => ?_), ?_⟩
  · have hu := congrFun h u
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self, left_eq_mul] at hu
      simp [hu]
    · simpa [Function.update_of_ne huv] using hu
  · rw [← update_mul_right]
    exact (hostMap_update_mul_of_onlyFirst hv hc.symm g).symm

/-- **Position freedom for collisions, `P3`** (R6 §1.2). If `v ∈ P3` and `(z, z')` is a
collision with `z' = s z`, then for every `g`, `(z[v ↦ g], z'[v ↦ s_v g])` is again a collision:
the two points are distinct and have the same image. -/
theorem collision_update_of_onlyLast {W : Fin m → Fin 3 → Fin n} {v : Fin n}
    (hv : OnlyLast W v) {z z' s : Fin n → G} (hz' : z' = s * z) (hne : z ≠ z')
    (hc : hostMap W z = hostMap W z') (g : G) :
    Function.update z v g ≠ Function.update z' v (s v * g) ∧
      hostMap W (Function.update z v g) = hostMap W (Function.update z' v (s v * g)) := by
  subst hz'
  refine ⟨fun h => hne (funext fun u => ?_), ?_⟩
  · have hu := congrFun h u
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self, right_eq_mul] at hu
      simp [hu]
    · simpa [Function.update_of_ne huv] using hu
  · rw [← mul_update_left]
    exact (hostMap_mul_update_of_onlyLast hv hc.symm g).symm

/-- R6's twist at `v ∈ P1`: if `t³ = 1` and every `z_u`, `u ≠ v`, commutes with `t`, then
`F_H(z t) = F_H(z)`, whatever `z_v`. -/
theorem hostMap_mul_const_of_onlyFirst {W : Fin m → Fin 3 → Fin n} {v : Fin n}
    (hv : OnlyFirst W v) {z : Fin n → G} {t : G} (ht : t ^ 3 = 1)
    (hz : ∀ u, u ≠ v → Commute (z u) t) :
    hostMap W (fun u => z u * t) = hostMap W z :=
  hostMap_mul_const_of_pos ht fun j =>
    ⟨hz _ fun h => absurd (hv j 1 h) (by decide), hz _ fun h => absurd (hv j 2 h) (by decide)⟩

/-- R6's twist at `v ∈ P3`: if `t³ = 1` and every `z_u`, `u ≠ v`, commutes with `t`, then
`F_H(t z) = F_H(z)`, whatever `z_v`. -/
theorem hostMap_const_mul_of_onlyLast {W : Fin m → Fin 3 → Fin n} {v : Fin n}
    (hv : OnlyLast W v) {z : Fin n → G} {t : G} (ht : t ^ 3 = 1)
    (hz : ∀ u, u ≠ v → Commute (z u) t) :
    hostMap W (fun u => t * z u) = hostMap W z :=
  hostMap_const_mul_of_pos ht fun j =>
    ⟨hz _ fun h => absurd (hv j 0 h) (by decide), hz _ fun h => absurd (hv j 1 h) (by decide)⟩

/-- **Collisions with any value at `v ∈ P1`** (R6 §1.2). If `t³ = 1` and `t ≠ 1`, then for every
`g` there is a collision `z ≠ z'` with `z_v = g` and `z'_v = g t`. -/
theorem exists_collision_of_onlyFirst {W : Fin m → Fin 3 → Fin n} {v : Fin n}
    (hv : OnlyFirst W v) {t : G} (ht : t ^ 3 = 1) (ht1 : t ≠ 1) (g : G) :
    ∃ z z' : Fin n → G, z ≠ z' ∧ hostMap W z = hostMap W z' ∧ z v = g ∧ z' v = g * t := by
  refine ⟨Function.update (1 : Fin n → G) v g,
    fun u => Function.update (1 : Fin n → G) v g u * t, fun h => ht1 ?_,
    (hostMap_mul_const_of_onlyFirst hv ht fun u hu => ?_).symm, by simp, by simp⟩
  · simpa using congrFun h v
  · rw [Function.update_of_ne hu]
    exact Commute.one_left t

/-- **Collisions with any value at `v ∈ P3`** (R6 §1.2). If `t³ = 1` and `t ≠ 1`, then for every
`g` there is a collision `z ≠ z'` with `z_v = g` and `z'_v = t g`. -/
theorem exists_collision_of_onlyLast {W : Fin m → Fin 3 → Fin n} {v : Fin n}
    (hv : OnlyLast W v) {t : G} (ht : t ^ 3 = 1) (ht1 : t ≠ 1) (g : G) :
    ∃ z z' : Fin n → G, z ≠ z' ∧ hostMap W z = hostMap W z' ∧ z v = g ∧ z' v = t * g := by
  refine ⟨Function.update (1 : Fin n → G) v g,
    fun u => t * Function.update (1 : Fin n → G) v g u, fun h => ht1 ?_,
    (hostMap_const_mul_of_onlyLast hv ht fun u hu => ?_).symm, by simp, by simp⟩
  · simpa using congrFun h v
  · rw [Function.update_of_ne hu]
    exact Commute.one_left t

/-- **The bit `[z_v = g]` is not a function of `F_H(z)` at `v ∈ P1 ∪ P3`, over `A₅`** (R6 §1.2).
For every `g ∈ A₅` (for instance of order 5) some collision has `z_v = g` and `z'_v ≠ g`. -/
theorem exists_collision_alternatingGroup_five {W : Fin m → Fin 3 → Fin n} {v : Fin n}
    (hv : OnlyFirst W v ∨ OnlyLast W v) (g : alternatingGroup (Fin 5)) :
    ∃ z z' : Fin n → alternatingGroup (Fin 5),
      hostMap W z = hostMap W z' ∧ z v = g ∧ z' v ≠ g := by
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 3 three_dvd_card_alternatingGroup_five
  obtain ⟨ht3, ht1⟩ := pow_three_of_orderOf ht
  rcases hv with hv | hv
  · obtain ⟨z, z', -, hc, hz, hz'⟩ := exists_collision_of_onlyFirst hv ht3 ht1 g
    exact ⟨z, z', hc, hz, by rw [hz']; simpa using ht1⟩
  · obtain ⟨z, z', -, hc, hz, hz'⟩ := exists_collision_of_onlyLast hv ht3 ht1 g
    exact ⟨z, z', hc, hz, by rw [hz']; simpa using ht1⟩

end Position

/-! ## Degree-1 annihilators (Lemma 3.2) -/

section DegreeOne

open Matrix

variable {n m : ℕ} {G : Type*} [Group G] {K : Type*} [Field K]

/-- A simple host: injective scopes, and no two constraints on the same variable set. -/
def Simple (W : Fin m → Fin 3 → Fin n) : Prop :=
  (∀ j, Function.Injective (W j)) ∧ ∀ j j', Set.range (W j) = Set.range (W j') → j = j'

/-- On a simple host, every constraint `j ≠ j₀` misses one variable of the scope of `j₀`. -/
theorem Simple.exists_not_mem {W : Fin m → Fin 3 → Fin n} (hW : Simple W) {j j₀ : Fin m}
    (hj : j ≠ j₀) : ∃ r, ∀ r', W j r' ≠ W j₀ r := by
  by_contra h
  simp only [not_exists, not_forall, ne_eq, not_not] at h
  refine hj (hW.2 _ _ ?_)
  have hsub : Finset.univ.image (W j₀) ⊆ Finset.univ.image (W j) := by
    intro x hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨r', hr'⟩ := h r
    exact Finset.mem_image.2 ⟨r', Finset.mem_univ _, hr'⟩
  have hcard : (Finset.univ.image (W j)).card ≤ (Finset.univ.image (W j₀)).card := by
    rw [Finset.card_image_of_injective _ (hW.1 j), Finset.card_image_of_injective _ (hW.1 j₀)]
  have he := congrArg (fun s : Finset (Fin n) => (s : Set (Fin n)))
    (Finset.eq_of_subset_of_card_le hsub hcard)
  simpa [Finset.coe_image] using he.symm

/-- The 8-term alternating sum of a function of three group variables (inclusion–exclusion
over which of the three arguments are reset to `1`). -/
def alt8 (f : G → G → G → K) (x y w : G) : K :=
  f x y w - f x y 1 - f x 1 w - f 1 y w + f x 1 1 + f 1 y 1 + f 1 1 w - f 1 1 1

/-- The alternating sum kills every function that ignores one of its three arguments. -/
theorem alt8_eq_zero {f : G → G → G → K}
    (h : (∀ x y w, f x y w = f 1 y w) ∨ (∀ x y w, f x y w = f x 1 w) ∨
      (∀ x y w, f x y w = f x y 1)) (x y w : G) : alt8 f x y w = 0 := by
  unfold alt8
  rcases h with h | h | h
  · rw [h x y w, h x y 1, h x 1 w, h x 1 1]; ring
  · rw [h x y w, h x y 1, h 1 y w, h 1 y 1]; ring
  · rw [h x y w, h x 1 w, h 1 y w, h 1 1 w]; ring

/-- **Lemma 3.2(a)** (KH §3.2, R6 §3). On a simple host, if `Hom(G, (K, +)) = 0`, every
degree-1 polynomial `c + ∑_j φ_j(y_j)` vanishing on `Im F_H` has all `φ_j` constant. -/
theorem degOne_const {W : Fin m → Fin 3 → Fin n} (hW : Simple W) (hG : NoHom G K) {c : K}
    {φ : Fin m → G → K} (hP : ∀ z : Fin n → G, c + ∑ j, φ j (hostMap W z j) = 0)
    (j₀ : Fin m) (g : G) : φ j₀ g = φ j₀ 1 := by
  have hj := hW.1 j₀
  have h10 : W j₀ 1 ≠ W j₀ 0 := hj.ne (by decide)
  have h20 : W j₀ 2 ≠ W j₀ 0 := hj.ne (by decide)
  have h21 : W j₀ 2 ≠ W j₀ 1 := hj.ne (by decide)
  -- the assignment with values `x, y, w` on the scope of `j₀` and `1` elsewhere
  let zf : G → G → G → Fin n → G := fun x y w u =>
    if u = W j₀ 0 then x else if u = W j₀ 1 then y else if u = W j₀ 2 then w else 1
  have hsum : ∀ x y w, ∑ j, alt8 (fun x y w => φ j (hostMap W (zf x y w) j)) x y w = 0 := by
    intro x y w
    have E := fun x y w => hP (zf x y w)
    simp only [alt8, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linear_combination E x y w - E x y 1 - E x 1 w - E 1 y w + E x 1 1 + E 1 y 1 + E 1 1 w -
      E 1 1 1
  have hoff : ∀ j, j ≠ j₀ → ∀ x y w,
      alt8 (fun x y w => φ j (hostMap W (zf x y w) j)) x y w = 0 := by
    intro j hjj x y w
    obtain ⟨r, hr⟩ := hW.exists_not_mem hjj
    have hr' : (∀ r', W j r' ≠ W j₀ 0) ∨ (∀ r', W j r' ≠ W j₀ 1) ∨
        (∀ r', W j r' ≠ W j₀ 2) := by
      fin_cases r
      exacts [Or.inl hr, Or.inr (Or.inl hr), Or.inr (Or.inr hr)]
    apply alt8_eq_zero
    rcases hr' with h | h | h
    · refine Or.inl fun x y w => ?_
      have e : ∀ r', zf x y w (W j r') = zf 1 y w (W j r') := fun r' => by simp [zf, h r']
      simp only [hostMap_apply, e]
    · refine Or.inr (Or.inl fun x y w => ?_)
      have e : ∀ r', zf x y w (W j r') = zf x 1 w (W j r') := fun r' => by simp [zf, h r']
      simp only [hostMap_apply, e]
    · refine Or.inr (Or.inr fun x y w => ?_)
      have e : ∀ r', zf x y w (W j r') = zf x y 1 (W j r') := fun r' => by simp [zf, h r']
      simp only [hostMap_apply, e]
  have hon : ∀ x y w, φ j₀ (hostMap W (zf x y w) j₀) = φ j₀ (x * y * w) := fun x y w => by
    simp [zf, h10, h20, h21]
  have H : ∀ x y w, φ j₀ (x * y * w) - φ j₀ (x * y) - φ j₀ (x * w) - φ j₀ (y * w) + φ j₀ x +
      φ j₀ y + φ j₀ w - φ j₀ 1 = 0 := fun x y w => by
    have := hsum x y w
    rw [Finset.sum_eq_single j₀ (fun j _ hjj => hoff j hjj x y w) (by simp)] at this
    simpa only [alt8, hon, mul_one, one_mul] using this
  have hB : ∀ x y, φ j₀ (x * y) = φ j₀ x + φ j₀ y - φ j₀ 1 := fun x y => by
    have := hG.eq_zero (χ := fun y => φ j₀ (x * y) - φ j₀ x - φ j₀ y + φ j₀ 1)
      (fun y w => by simp only [← mul_assoc]; linear_combination H x y w) y
    linear_combination this
  have := hG.eq_zero (χ := fun g => φ j₀ g - φ j₀ 1) (fun x y => by simp only [hB]; ring) g
  linear_combination this

/-- The incidence matrix `M` of the host over `K`: `M_{j,v}` is the number of positions of `v`
in the scope of `j`. -/
def incidence (K : Type*) [Field K] (W : Fin m → Fin 3 → Fin n) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun j v => ∑ r : Fin 3, if W j r = v then 1 else 0

/-- `(M t)_j = t_{W(j,0)} + t_{W(j,1)} + t_{W(j,2)}`. -/
theorem incidence_mulVec (W : Fin m → Fin 3 → Fin n) (t : Fin n → K) (j : Fin m) :
    (incidence K W *ᵥ t) j = t (W j 0) + t (W j 1) + t (W j 2) := by
  simp only [incidence, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Fin.sum_univ_three]

/-- `∑_v f_v (λ M)_v = ∑_j λ_j (f_{W(j,0)} + f_{W(j,1)} + f_{W(j,2)})`. -/
theorem sum_mul_incidence (W : Fin m → Fin 3 → Fin n) (lam : Fin m → K) (f : Fin n → K) :
    ∑ v, f v * (lam ᵥ* incidence K W) v =
      ∑ j, lam j * (f (W j 0) + f (W j 1) + f (W j 2)) := by
  simp only [incidence, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.mul_sum, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [Fin.sum_univ_three, mul_add, mul_comm]

/-- **Lemma 3.2(b)** (KH §3.2, R6 §3). For an additive `χ : G → K` and a left kernel vector `λ`
of the incidence matrix (`λ M = 0`), `∑_j λ_j χ(y_j)` vanishes on `Im F_H`. -/
theorem annihilator_of_hom {W : Fin m → Fin 3 → Fin n} {χ : G → K}
    (hχ : ∀ x y, χ (x * y) = χ x + χ y) {lam : Fin m → K} (hlam : lam ᵥ* incidence K W = 0)
    (z : Fin n → G) : ∑ j, lam j * χ (hostMap W z j) = 0 := by
  have h := sum_mul_incidence W lam (fun v => χ (z v))
  simp only [hlam, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
  simp only [hostMap_apply, hχ]
  exact h.symm

/-- **Degree-1 annihilators** (KH §3.2, R6 §3). On a simple host with `n < m`, `Im F_H` has a
degree-1 annihilator `c + ∑_j φ_j(y_j)` with some `φ_j` non-constant iff
`Hom(G, (K, +)) ≠ 0`. -/
theorem degOne_iff {W : Fin m → Fin 3 → Fin n} (hW : Simple W) (hmn : n < m) :
    (∃ (c : K) (φ : Fin m → G → K), (∀ z : Fin n → G, c + ∑ j, φ j (hostMap W z j) = 0) ∧
      ∃ j g, φ j g ≠ φ j 1) ↔ ¬ NoHom G K := by
  constructor
  · rintro ⟨c, φ, hP, j, g, hne⟩ hG
    exact hne (degOne_const hW hG hP j g)
  · intro hG
    simp only [NoHom, not_forall] at hG
    obtain ⟨χ, hχ⟩ := hG
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hχ
    have hker : LinearMap.ker (incidence K W).vecMulLinear ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fin_fun] using hmn)
    obtain ⟨lam, hlam, hlam0⟩ := (Submodule.ne_bot_iff _).1 hker
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hlam0
    have hadd : ∀ x y, Multiplicative.toAdd (χ (x * y)) =
        Multiplicative.toAdd (χ x) + Multiplicative.toAdd (χ y) := fun x y => by
      rw [map_mul, toAdd_mul]
    refine ⟨0, fun j h => lam j * Multiplicative.toAdd (χ h), fun z => ?_, j, g, ?_⟩
    · rw [zero_add]
      exact annihilator_of_hom hadd hlam z
    · simp only [map_one, toAdd_one, mul_zero, ne_eq, mul_eq_zero, not_or]
      exact ⟨hj, fun h => hg (by simpa using congrArg Multiplicative.ofAdd h)⟩

/-- `A₅` is perfect, so it has no nontrivial homomorphism to `(K, +)`, for every field `K`. -/
theorem noHom_alternatingGroup_five : NoHom (alternatingGroup (Fin 5)) K :=
  noHom_of_perfect (commutator_alternatingGroup_eq_top (by simp))

/-- **No degree-1 annihilator over `A₅`** (KH §3.2, R6 §3). On a simple host, over every field,
every degree-1 polynomial vanishing on `Im F_H` has all `φ_j` constant. -/
theorem degOne_const_alternatingGroup_five {W : Fin m → Fin 3 → Fin n} (hW : Simple W)
    {c : K} {φ : Fin m → alternatingGroup (Fin 5) → K}
    (hP : ∀ z : Fin n → alternatingGroup (Fin 5), c + ∑ j, φ j (hostMap W z j) = 0)
    (j : Fin m) (g : alternatingGroup (Fin 5)) : φ j g = φ j 1 :=
  degOne_const hW noHom_alternatingGroup_five hP j g

end DegreeOne

/-! ## Abelian twists and the kernel of the incidence matrix -/

section Abelian

open Matrix

variable {n m : ℕ} {K : Type*} [Field K]

/-- Over `G = Multiplicative K`, `F_H` is the incidence matrix acting additively. -/
theorem hostMap_ofAdd (W : Fin m → Fin 3 → Fin n) (t : Fin n → K) :
    hostMap W (fun v => Multiplicative.ofAdd (t v)) =
      fun j => Multiplicative.ofAdd ((incidence K W *ᵥ t) j) := by
  funext j
  rw [incidence_mulVec]
  rfl

/-- **Abelian twists** (KH §1.4, R6 §1.1). Over `G = Multiplicative K`,
`F_H(z) = F_H(z')` iff `M (z' − z) = 0`. -/
theorem hostMap_eq_iff_mulVec {W : Fin m → Fin 3 → Fin n} {z z' : Fin n → Multiplicative K} :
    hostMap W z = hostMap W z' ↔
      incidence K W *ᵥ
        (fun v => Multiplicative.toAdd (z' v) - Multiplicative.toAdd (z v)) = 0 := by
  have hz := hostMap_ofAdd W (fun v => Multiplicative.toAdd (z v))
  have hz' := hostMap_ofAdd W (fun v => Multiplicative.toAdd (z' v))
  simp only [ofAdd_toAdd] at hz hz'
  rw [hz, hz', funext_iff, funext_iff]
  change _ ↔ ∀ j, (incidence K W *ᵥ ((fun v => Multiplicative.toAdd (z' v)) -
    fun v => Multiplicative.toAdd (z v))) j = 0
  simp only [mulVec_sub, Pi.sub_apply, sub_eq_zero, Multiplicative.ofAdd.apply_eq_iff_eq]
  exact forall_congr' fun _ => eq_comm

/-- Over `G = Multiplicative K`, `F_H` is injective iff the incidence matrix has trivial kernel
over `K`. -/
theorem injective_iff_ker (W : Fin m → Fin 3 → Fin n) :
    Function.Injective (hostMap W : (Fin n → Multiplicative K) → Fin m → Multiplicative K) ↔
      LinearMap.ker (incidence K W).mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  constructor
  · intro hinj t ht
    have h := hinj (a₁ := 1) (a₂ := fun v => Multiplicative.ofAdd (t v))
      (hostMap_eq_iff_mulVec.2 (by simpa using ht))
    funext v
    simpa using (congrFun h v).symm
  · intro hker z z' h
    have h0 := hker _ (hostMap_eq_iff_mulVec.1 h)
    funext v
    have hv := congrFun h0 v
    simp only [Pi.zero_apply, sub_eq_zero] at hv
    exact Multiplicative.toAdd.injective hv.symm

end Abelian

end HostMap

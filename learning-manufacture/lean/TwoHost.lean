import HostMap
import KUniform
import RegularRandom

/-! # The two-host theorem: the deterministic core

This file formalises the deterministic core of K2's two-host theorem (TWO-HOST UNSAT: two
independent random hosts have only constant collisions), as refereed by R9, who re-derived and
confirmed it: Lemma 6 (the structure of a collision), Corollary 7, the deterministic part of
Theorem 10, the deterministic part of Lemma 11 (two private variables, peeling relative to
`{v*}`, pinned uniformity), Lemma 1 (factorisation over the layers) in counting form, and the cube
fact for `A₅`. Formalised by L2H. It uses, as they stand, `hostMap` of `HostMap.lean`, the layer
model `Layers d q` and the bound `card_not_expands3_layerWiring_le` of `RegularRandom.lean`,
`Wiring3` and `Expands3` of `SwitchRandom.lean`, and `PeelsRel`, `peelsRel_of_forall` and the
peeling count `card_extensions_mul` of `KUniform.lean`.

Setting. `G` is a group. The two hosts are wirings `W W' : Fin m → Fin 3 → Fin n` on the same
index set `Fin m` (R9: the indices of the two hosts are identified block by block), with host
maps `F_W = hostMap W`, `F_W(z)_j = z(W j 0) z(W j 1) z(W j 2)`. A collision is a pair
`(z, z')` with `F_W(z) = F_{W'}(z')`. For any `h, h' ∈ G` (not only majority values),
`A = dev z h = {v | z v ≠ h}`, `A' = dev z' h' = {v | z' v ≠ h'}` and `t = |A| + |A'|`.
`touched W A` is `T_W(A) = {j | ∃ r, W j r ∈ A}`; `hits W A j = #{r | W j r ∈ A}` counts
positions, not variables; `posDeg W v = #{(j, r) | W j r = v}` is the positional degree.
`JE W W' Δ s` is joint expansion `JE(s)`: `2|T_W(A) ∪ T_{W'}(A')| > Δ(|A| + |A'|)` for all
`A, A'` with `1 ≤ |A| + |A'| ≤ s`. `NoFar G W W' s` (no far collision): every collision has
`|dev z h| + |dev z' h'| ≤ s` for some `h, h'`. A 3-port wiring `S : Wiring3 n m` has the host
`scopes S` (injective scopes); a layer tuple `σ : Layers d q` (`n = 3q`, `m = dq`, K2's model)
has the host `scopes (layerWiring σ)`, whose constraint `(k, i)` reads
`z(σ_k(3i)) z(σ_k(3i+1)) z(σ_k(3i+2))`. `P(I)` (`KUniform.privates`) is the set of private
variables of a set `I` of constraints, those lying in exactly one constraint of `I`.

Main results
1. Lemma 6. `hostMap_of_notMem_touched` : on an index untouched by `A`, `F_W(z)_j = h³`;
   `hostMap_ne_of_hits_eq_one` : if exactly one position of `j` lies in `A`, `F_W(z)_j ≠ h³`
   (left/right cancellation, no injective scope needed).
   (1) `cube_eq_of_notMem_touched` : an index lying in neither `T_W(A)` nor `T_{W'}(A')` forces
   `h³ = h'³`; `cube_eq_of_degree` : so do positional degrees `≤ Δ` with `Δt < m`.
   (3) `two_le_hits_add` : if `h³ = h'³`, every `j ∈ T_W(A) ∪ T_{W'}(A')` has
   `#{r | W j r ∈ A} + #{r | W' j r ∈ A'} ≥ 2`; `two_mul_card_touched_le` : so, with positional
   degrees `≤ Δ`, `2|T_W(A) ∪ T_{W'}(A')| ≤ Δt`; `card_add_card_ne_one` (injective scopes in
   which every variable occurs; general form `card_add_card_ne_one_of_hits`) : `t ≠ 1`.
   (2) `mem_dev_union_of_pins` : if `z v = g`, `z' v = g'`, `g³ ≠ g'³` and `h³ = h'³`, then
   `v ∈ A ∪ A'`; `mem_dev_union_of_collision`, `two_le_card_add_card_of_pins` : for a collision
   with positional degrees `≤ Δ` and `Δt < m`, `v ∈ A ∪ A'`, and `t ≥ 2` (injective scopes).
2. Corollary 7 and Theorem 10. `eq_const_of_near` : with positional degrees `≤ Δ`, `JE(s)` and
   `Δs < m`, every collision with `t ≤ s` (for some `h, h'`) is `(h·1, h'·1)` with `h³ = h'³`;
   `not_near_of_pins` (Corollary 7) : a collision with `z v = g`, `z' v = g'`, `g³ ≠ g'³` has
   `t > s` for all `h, h'`. `collisions_eq` (Theorem 10, deterministic core) : under
   `JE(s) ∧ NoFar(s)` the collisions are exactly the pairs `(h·1, h'·1)` with `h³ = h'³`; the
   inclusion `⊇` holds on every pair of hosts (`hostMap_const`, `hostMap_const_eq`).
   `no_pinned_collision` : on the same hypotheses, for every `v` and every `g, g'` with
   `g³ ≠ g'³`, no collision has `z v = g` and `z' v = g'`; `exists_pinned_collision_of_cube_eq`
   : with `g³ = g'³`, `(g·1, g'·1)` is such a collision on every pair of hosts.
   `posDeg_layerWiring` : every port of a layer host has positional degree exactly `d`;
   `collisions_eq_layers` : the core of Theorem 10 for two layer hosts (`d ≥ 1`, `s < q`).
3. Lemma 11. `two_mul_card_nbhd3_le` : `2|N(I)| ≤ 3|I| + |P(I)|` for every 3-port wiring;
   `card_lt_two_mul_card_privates` : under `Expands3 S s` (every set `T` of `1..s` lessons has
   `7|T| < 4|N(T)|`), every nonempty `I` with `|I| ≤ s` has `|I| < 2|P(I)|`;
   `two_le_card_privates` : hence `|P(I)| ≥ 2`. `peelsRel_of_expands3` : every `J` with
   `|J| ≤ s` peels relative to every `K` with `|K| ≤ 1`, in particular relative to `{v*}` for
   every `v*` at once; `card_extensions_pin` : the count `card_extensions_eq` relative to `{v*}`;
   `card_pinned_mul` : `#{z | z v = g, F(z)_j = b_j for j ∈ J} · |G|^{|J|} = |G|^{n−1}`, i.e.
   pinned `s`-wise uniformity of `F` for every `v`, `g` and every finite group `G`
   (`PinnedUniform`, `pinnedUniform_of_expands3`). `card_not_pinnedUniform_le` : for layer hosts
   with `d ≥ 3`, `K = Kc3 (d/3) = 2e³d/3`, `q ≥ 1` and `32K⁴s ≤ 3q`, at most a `64K⁴/(3q)`
   fraction of the layer tuples fail pinned `s`-wise uniformity.
4. Lemma 1, counting form. `hostMap_layer_eq_iff` : two layer hosts collide at `(z, z')` iff
   `Π(z ∘ σ_k) = Π(z' ∘ σ'_k)` in every layer `k` (`blockProd` is `Π`); `card_collide_layers` :
   the number of pairs of layer tuples on which `(z, z')` collides is `N^d`, where `N` counts the
   pairs of permutations `(τ, τ')` with `Π(z ∘ τ) = Π(z' ∘ τ')`.
5. The cube map. `eq_of_cube_eq` : in a group with no element of order 6 or 15, if `x ≠ 1`,
   `x² = 1` or `x⁵ = 1`, and `x³ = y³`, then `x = y`. `alternatingGroup_five_pow_six`,
   `perm_five_pow_fifteen` : `A₅` has no element of order 6 (cycle type `(2, 3)` is odd) and
   `S₅` none of order 15. `alternatingGroup_five_eq_of_cube_eq` : for `g ∈ A₅` of order 2 or 5,
   `g³ = g'³` forces `g = g'`, so every pin pair `(g, g')` with `g' ≠ g` has `g³ ≠ g'³`.

Comparison with the paper. Lemma 6 is stated for arbitrary `h, h'` (R9's advice) instead of the
majority values, so `a(z) < n/2` is not needed, and its hypothesis `t < q` becomes `Δt < m`
(equivalent for `m = Δq`); "every variable lies in exactly `Δ` constraints of each host" becomes
"at most `Δ` positions", which is all the proof uses. Item (3) counts positions, so items (1)–(3)
need no injective scopes; only `t ≠ 1` does (a variable occurring twice in one scope can hide a
single deviation), and K2's model has injective scopes (`Wiring3`) in which every port occurs.
`JE(s)` and the near region are stated at an arbitrary size `s` (K2: `s = θn`, `θ < 1/3`).
Theorem 10 is stated for every group (R9: every finite group; the deterministic core needs no
finiteness), with the far region as the hypothesis `NoFar(s)`. For Lemma 11, K2's direct first
moment (`Δ ≥ 2`, `c_Δ = 9/(32e⁶Δ²)`, failure probability `O(n^{−1/2})`) is replaced by
`Expands3`, which fails on at most a `64K⁴/n` fraction of the layer tuples whenever `32K⁴s ≤ n`
(for instance `s = ⌊n/M⌋`, `M = ⌈32K⁴⌉`), for `d ≥ 3`; so the two-private-variable property and
its probability bound are formalised, with different (also linear and tiny) constants. KH's
Lemma 2.1 (peeling relative to `{v*}` gives `k`-wise uniformity) is used in the counting form of
`KUniform.lean`: pinned uniformity is the count `card_pinned_mul`. Lemma 1 is formalised as the
factorisation over the layers only.

Not formalised. Lemma 8 (joint expansion `JE(θn)` holds w.h.p.); Prop. 4 with Lemmas 2–3 and
Prop. 5 (the far region: no far collision w.h.p., i.e. `NoFar(θn)` w.h.p.); Prop. 9; the
probability bounds of Theorem 10 (a) and (b), the first moment and the explicit constants; the
identification of the per-layer factor of Lemma 1 with `P₁(c(z), c(z'))` (`z ∘ σ` uniform on
`Arr(c(z))`); the count of the 480 constant pairs of `A₅`; Prop. 12 and the regime `Δ ≤ 6`; the
numerics; and the AC⁰ consequence (the doubled host `H_ext`, its `Θ(n)`-uniform cut and
Theorem 5.2 of CIRCUIT-RUNGS, which also rests on R6's arity extension).
-/

namespace TwoHost

open Finset HostMap

/-! ## Touched indices, positions and degrees -/

section Combinatorics

variable {n m : ℕ}

/-- `T_W(A)`: the indices `j` whose scope has a position in `A`. -/
def touched (W : Fin m → Fin 3 → Fin n) (A : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun j => ∃ r, W j r ∈ A

/-- The number of positions `r` of the scope of `j` with `W j r ∈ A` (positions, not variables:
a variable occurring twice in a scope is counted twice). -/
def hits (W : Fin m → Fin 3 → Fin n) (A : Finset (Fin n)) (j : Fin m) : ℕ :=
  (univ.filter fun r : Fin 3 => W j r ∈ A).card

/-- The positional degree of `v`: the number of positions `(j, r)` with `W j r = v`. -/
def posDeg (W : Fin m → Fin 3 → Fin n) (v : Fin n) : ℕ :=
  (univ.filter fun p : Fin m × Fin 3 => W p.1 p.2 = v).card

variable {W : Fin m → Fin 3 → Fin n} {A : Finset (Fin n)} {j : Fin m}

/-- Membership in `T_W(A)`. -/
theorem mem_touched : j ∈ touched W A ↔ ∃ r, W j r ∈ A := by
  simp [touched]

/-- An index is touched iff it has a position in `A`. -/
theorem mem_touched_iff_pos : j ∈ touched W A ↔ 0 < hits W A j := by
  rw [mem_touched, hits, card_pos, filter_nonempty_iff]
  simp

/-- An index is untouched iff it has no position in `A`. -/
theorem notMem_touched_iff : j ∉ touched W A ↔ hits W A j = 0 := by
  rw [mem_touched_iff_pos]
  omega

variable (W) in
/-- Double counting of positions: `∑_j #{r | W j r ∈ A} = ∑_{v ∈ A} posDeg W v`. -/
theorem sum_hits (A : Finset (Fin n)) : ∑ j, hits W A j = ∑ v ∈ A, posDeg W v := by
  have h1 : ∑ j, hits W A j = (univ.filter fun p : Fin m × Fin 3 => W p.1 p.2 ∈ A).card := by
    simp only [hits, card_filter]
    exact (Fintype.sum_prod_type' fun j r => if W j r ∈ A then 1 else 0).symm
  rw [h1, card_eq_sum_card_fiberwise (f := fun p : Fin m × Fin 3 => W p.1 p.2)
    (s := univ.filter fun p : Fin m × Fin 3 => W p.1 p.2 ∈ A) (t := A)
    fun p hp => (mem_filter.1 hp).2]
  refine sum_congr rfl fun v hv => ?_
  rw [posDeg, filter_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro e
  rw [e]
  exact hv

/-- With positional degrees at most `Δ`, `A` has at most `Δ|A|` positions. -/
theorem sum_hits_le {Δ : ℕ} (hdeg : ∀ v, posDeg W v ≤ Δ) (A : Finset (Fin n)) :
    ∑ j, hits W A j ≤ Δ * A.card := by
  rw [sum_hits]
  calc ∑ v ∈ A, posDeg W v ≤ ∑ _v ∈ A, Δ := sum_le_sum fun v _ => hdeg v
    _ = Δ * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

variable (W) in
/-- Every touched index carries at least one position of `A`. -/
theorem card_touched_le_sum_hits (A : Finset (Fin n)) :
    (touched W A).card ≤ ∑ j, hits W A j :=
  calc (touched W A).card = ∑ _j ∈ touched W A, 1 := card_eq_sum_ones _
    _ ≤ ∑ j ∈ touched W A, hits W A j := sum_le_sum fun _ hj => mem_touched_iff_pos.1 hj
    _ ≤ ∑ j, hits W A j := sum_le_sum_of_subset (subset_univ _)

/-- With positional degrees at most `Δ`, `|T_W(A)| ≤ Δ|A|`. -/
theorem card_touched_le {Δ : ℕ} (hdeg : ∀ v, posDeg W v ≤ Δ) (A : Finset (Fin n)) :
    (touched W A).card ≤ Δ * A.card :=
  (card_touched_le_sum_hits W A).trans (sum_hits_le hdeg A)

/-- An injective scope meets a singleton `{v}` with `v` in it at exactly one position. -/
theorem hits_singleton_of_injective (hW : Function.Injective (W j)) {r : Fin 3} {v : Fin n}
    (hr : W j r = v) : hits W {v} j = 1 := by
  rw [hits, card_eq_one]
  refine ⟨r, ?_⟩
  ext r'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rw [← hr]
  exact hW.eq_iff

end Combinatorics

/-! ## Lemma 6: the structure of a collision -/

section Deviation

variable {n : ℕ} {G : Type*} [DecidableEq G]

/-- The deviation set `{v | z v ≠ h}` of `z` from the value `h`. -/
def dev (z : Fin n → G) (h : G) : Finset (Fin n) :=
  univ.filter fun v => z v ≠ h

/-- Membership in the deviation set. -/
theorem mem_dev {z : Fin n → G} {h : G} {v : Fin n} : v ∈ dev z h ↔ z v ≠ h := by
  simp [dev]

/-- `z` has no deviation from `h` iff `z` is the constant `h`. -/
theorem dev_eq_empty {z : Fin n → G} {h : G} : dev z h = ∅ ↔ z = fun _ => h := by
  rw [eq_empty_iff_forall_notMem, funext_iff]
  simp [mem_dev]

end Deviation

section Structure

variable {n m : ℕ} {G : Type*} [Group G] [DecidableEq G]

variable {W W' : Fin m → Fin 3 → Fin n} {z z' : Fin n → G} {h h' : G} {j : Fin m}

/-- On an index with no position in the deviation set, `F_W(z)_j = h³`. -/
theorem hostMap_of_notMem_touched (hj : j ∉ touched W (dev z h)) : hostMap W z j = h ^ 3 := by
  have hr : ∀ r, z (W j r) = h := fun r => by
    by_contra hne
    exact hj (mem_touched.2 ⟨r, mem_dev.2 hne⟩)
  rw [hostMap_apply, hr, hr, hr, pow_three']

/-- **One deviation is visible.** If exactly one position of the scope of `j` deviates from `h`,
then `F_W(z)_j ≠ h³` (left/right cancellation; no injectivity of the scope is needed). -/
theorem hostMap_ne_of_hits_eq_one (hj : hits W (dev z h) j = 1) : hostMap W z j ≠ h ^ 3 := by
  obtain ⟨r, hr⟩ := card_eq_one.1 hj
  have key : ∀ r', z (W j r') ≠ h ↔ r' = r := fun r' => by
    simpa [mem_dev] using Finset.ext_iff.1 hr r'
  have off : ∀ r', r' ≠ r → z (W j r') = h := fun r' hr' => not_not.1 (mt (key r').1 hr')
  have on : z (W j r) ≠ h := (key r).2 rfl
  rw [hostMap_apply, pow_three']
  intro e
  fin_cases r
  · rw [off 1 (by decide), off 2 (by decide)] at e
    exact on (mul_right_cancel (mul_right_cancel e))
  · rw [off 0 (by decide), off 2 (by decide)] at e
    exact on (mul_left_cancel (mul_right_cancel e))
  · rw [off 0 (by decide), off 1 (by decide)] at e
    exact on (mul_left_cancel e)

/-- **Lemma 6 (1), index form.** If some index is touched neither by `A = dev z h` in `W` nor by
`A' = dev z' h'` in `W'`, a collision forces `h³ = h'³`. -/
theorem cube_eq_of_notMem_touched (hc : hostMap W z = hostMap W' z')
    (hj : j ∉ touched W (dev z h)) (hj' : j ∉ touched W' (dev z' h')) : h ^ 3 = h' ^ 3 := by
  rw [← hostMap_of_notMem_touched hj, ← hostMap_of_notMem_touched hj', hc]

/-- **Lemma 6 (1).** If every variable occurs in at most `Δ` positions of each wiring and
`Δ(|A| + |A'|) < m`, a collision forces `h³ = h'³`. -/
theorem cube_eq_of_degree {Δ : ℕ} (hdeg : ∀ v, posDeg W v ≤ Δ) (hdeg' : ∀ v, posDeg W' v ≤ Δ)
    (hc : hostMap W z = hostMap W' z')
    (ht : Δ * ((dev z h).card + (dev z' h').card) < m) : h ^ 3 = h' ^ 3 := by
  have hU : (touched W (dev z h) ∪ touched W' (dev z' h')).card < (univ : Finset (Fin m)).card := by
    rw [card_univ, Fintype.card_fin]
    calc _ ≤ (touched W (dev z h)).card + (touched W' (dev z' h')).card := card_union_le _ _
      _ ≤ Δ * (dev z h).card + Δ * (dev z' h').card :=
          add_le_add (card_touched_le hdeg _) (card_touched_le hdeg' _)
      _ < m := by rw [← mul_add]; exact ht
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card hU
  rw [mem_union, not_or] at hj
  exact cube_eq_of_notMem_touched hc hj.1 hj.2

/-- **Lemma 6 (3), local form.** If `h³ = h'³`, every index touched by `A = dev z h` (in `W`) or
by `A' = dev z' h'` (in `W'`) carries at least two deviating positions in all. -/
theorem two_le_hits_add (hc : hostMap W z = hostMap W' z') (hh : h ^ 3 = h' ^ 3)
    (hj : j ∈ touched W (dev z h) ∪ touched W' (dev z' h')) :
    2 ≤ hits W (dev z h) j + hits W' (dev z' h') j := by
  have hcj := congrFun hc j
  by_contra hlt
  rcases mem_union.1 hj with hj | hj
  · have h1 := mem_touched_iff_pos.1 hj
    have h1' : hits W (dev z h) j = 1 := by omega
    have h0 : hits W' (dev z' h') j = 0 := by omega
    exact hostMap_ne_of_hits_eq_one h1'
      (by rw [hcj, hostMap_of_notMem_touched (notMem_touched_iff.2 h0), hh])
  · have h1 := mem_touched_iff_pos.1 hj
    have h1' : hits W' (dev z' h') j = 1 := by omega
    have h0 : hits W (dev z h) j = 0 := by omega
    exact hostMap_ne_of_hits_eq_one h1'
      (by rw [← hcj, hostMap_of_notMem_touched (notMem_touched_iff.2 h0), hh])

/-- **Lemma 6 (3), counting form.** If every variable occurs in at most `Δ` positions of each
wiring and `h³ = h'³`, a collision has `2|T_W(A) ∪ T_{W'}(A')| ≤ Δ(|A| + |A'|)`. -/
theorem two_mul_card_touched_le {Δ : ℕ} (hdeg : ∀ v, posDeg W v ≤ Δ)
    (hdeg' : ∀ v, posDeg W' v ≤ Δ) (hc : hostMap W z = hostMap W' z') (hh : h ^ 3 = h' ^ 3) :
    2 * (touched W (dev z h) ∪ touched W' (dev z' h')).card ≤
      Δ * ((dev z h).card + (dev z' h').card) := by
  set U := touched W (dev z h) ∪ touched W' (dev z' h')
  calc 2 * U.card = ∑ _j ∈ U, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ U, (hits W (dev z h) j + hits W' (dev z' h') j) :=
        sum_le_sum fun _ hj => two_le_hits_add hc hh hj
    _ ≤ ∑ j, (hits W (dev z h) j + hits W' (dev z' h') j) := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ j, hits W (dev z h) j + ∑ j, hits W' (dev z' h') j := sum_add_distrib
    _ ≤ Δ * (dev z h).card + Δ * (dev z' h').card :=
        add_le_add (sum_hits_le hdeg _) (sum_hits_le hdeg' _)
    _ = Δ * ((dev z h).card + (dev z' h').card) := (mul_add _ _ _).symm

/-- **Lemma 6 (3), `t ≠ 1`, general form.** If every variable has, in each wiring, a constraint in
which it occupies exactly one position, and `h³ = h'³`, a collision has `|A| + |A'| ≠ 1`. -/
theorem card_add_card_ne_one_of_hits (hone : ∀ v, ∃ j, hits W {v} j = 1)
    (hone' : ∀ v, ∃ j, hits W' {v} j = 1) (hc : hostMap W z = hostMap W' z')
    (hh : h ^ 3 = h' ^ 3) : (dev z h).card + (dev z' h').card ≠ 1 := by
  intro h1
  rcases Nat.eq_zero_or_pos (dev z' h').card with h0 | h0
  · obtain ⟨v, hv⟩ := card_eq_one.1 (show (dev z h).card = 1 by omega)
    obtain ⟨j, hj⟩ := hone v
    have hA' : dev z' h' = ∅ := card_eq_zero.1 h0
    have hmem : j ∈ touched W (dev z h) ∪ touched W' (dev z' h') :=
      mem_union_left _ (mem_touched_iff_pos.2 (by rw [hv, hj]; omega))
    have := two_le_hits_add hc hh hmem
    rw [hv, hj, hA', (notMem_touched_iff (A := ∅)).1 (by simp [touched])] at this
    omega
  · obtain ⟨v, hv⟩ := card_eq_one.1 (show (dev z' h').card = 1 by omega)
    obtain ⟨j, hj⟩ := hone' v
    have hA : dev z h = ∅ := card_eq_zero.1 (by omega)
    have hmem : j ∈ touched W (dev z h) ∪ touched W' (dev z' h') :=
      mem_union_right _ (mem_touched_iff_pos.2 (by rw [hv, hj]; omega))
    have := two_le_hits_add hc hh hmem
    rw [hv, hj, hA, (notMem_touched_iff (A := ∅)).1 (by simp [touched])] at this
    omega

/-- **Lemma 6 (3), `t ≠ 1`.** With injective scopes in which every variable occurs, `h³ = h'³`
forces `|A| + |A'| ≠ 1` for a collision. -/
theorem card_add_card_ne_one (hW : ∀ j, Function.Injective (W j))
    (hW' : ∀ j, Function.Injective (W' j)) (hocc : ∀ v, ∃ j r, W j r = v)
    (hocc' : ∀ v, ∃ j r, W' j r = v) (hc : hostMap W z = hostMap W' z')
    (hh : h ^ 3 = h' ^ 3) : (dev z h).card + (dev z' h').card ≠ 1 := by
  refine card_add_card_ne_one_of_hits (fun v => ?_) (fun v => ?_) hc hh
  · obtain ⟨j, r, hr⟩ := hocc v
    exact ⟨j, hits_singleton_of_injective (hW j) hr⟩
  · obtain ⟨j, r, hr⟩ := hocc' v
    exact ⟨j, hits_singleton_of_injective (hW' j) hr⟩

/-- **Lemma 6 (2): the pins.** If `z v = g`, `z' v = g'`, `g³ ≠ g'³` and `h³ = h'³`, then `v`
deviates in `z` from `h` or in `z'` from `h'`. -/
theorem mem_dev_union_of_pins {v : Fin n} {g g' : G} (hz : z v = g) (hz' : z' v = g')
    (hg : g ^ 3 ≠ g' ^ 3) (hh : h ^ 3 = h' ^ 3) : v ∈ dev z h ∪ dev z' h' := by
  by_contra hv
  rw [mem_union, not_or, mem_dev, mem_dev, not_not, not_not] at hv
  exact hg (by rw [← hz, ← hz', hv.1, hv.2, hh])

/-- **Lemma 6 (2), for a collision.** With positional degrees at most `Δ` and
`Δ(|A| + |A'|) < m`, a collision with `z v = g`, `z' v = g'` and `g³ ≠ g'³` has `v ∈ A ∪ A'`
(`A = dev z h`, `A' = dev z' h'`); in particular `(A, A') ≠ (∅, ∅)`. -/
theorem mem_dev_union_of_collision {Δ : ℕ} (hdeg : ∀ v, posDeg W v ≤ Δ)
    (hdeg' : ∀ v, posDeg W' v ≤ Δ) (hc : hostMap W z = hostMap W' z')
    (ht : Δ * ((dev z h).card + (dev z' h').card) < m) {v : Fin n} {g g' : G} (hz : z v = g)
    (hz' : z' v = g') (hg : g ^ 3 ≠ g' ^ 3) : v ∈ dev z h ∪ dev z' h' :=
  mem_dev_union_of_pins hz hz' hg (cube_eq_of_degree hdeg hdeg' hc ht)

/-- **Lemma 6 (2) and (3) together: `t ≥ 2`.** With injective scopes in which every variable
occurs, positional degrees at most `Δ` and `Δ(|A| + |A'|) < m`, a collision with `z v = g`,
`z' v = g'` and `g³ ≠ g'³` has `|A| + |A'| ≥ 2`. -/
theorem two_le_card_add_card_of_pins (hW : ∀ j, Function.Injective (W j))
    (hW' : ∀ j, Function.Injective (W' j)) (hocc : ∀ v, ∃ j r, W j r = v)
    (hocc' : ∀ v, ∃ j r, W' j r = v) {Δ : ℕ} (hdeg : ∀ v, posDeg W v ≤ Δ)
    (hdeg' : ∀ v, posDeg W' v ≤ Δ) (hc : hostMap W z = hostMap W' z')
    (ht : Δ * ((dev z h).card + (dev z' h').card) < m) {v : Fin n} {g g' : G} (hz : z v = g)
    (hz' : z' v = g') (hg : g ^ 3 ≠ g' ^ 3) : 2 ≤ (dev z h).card + (dev z' h').card := by
  have hh := cube_eq_of_degree hdeg hdeg' hc ht
  have hv := mem_dev_union_of_pins hz hz' hg hh
  have h1 : 1 ≤ (dev z h ∪ dev z' h').card := card_pos.2 ⟨v, hv⟩
  have h2 := card_union_le (dev z h) (dev z' h')
  have h3 := card_add_card_ne_one hW hW' hocc hocc' hc hh
  omega

end Structure

/-! ## Corollary 7 and the deterministic core of Theorem 10 -/

section Theorem10

variable {n m : ℕ}

/-- **Joint expansion `JE(s)`** of the pair of wirings `(W, W')`, at degree parameter `Δ`: every
pair `A, A'` of variable sets with `1 ≤ |A| + |A'| ≤ s` has
`2|T_W(A) ∪ T_{W'}(A')| > Δ(|A| + |A'|)`. -/
def JE (W W' : Fin m → Fin 3 → Fin n) (Δ s : ℕ) : Prop :=
  ∀ A A' : Finset (Fin n), 1 ≤ A.card + A'.card → A.card + A'.card ≤ s →
    Δ * (A.card + A'.card) < 2 * (touched W A ∪ touched W' A').card

variable {G : Type*} [Group G]

/-- The host map of a constant is constant: `F_W(h·1) = h³·1`. -/
theorem hostMap_const (W : Fin m → Fin 3 → Fin n) (h : G) :
    hostMap W (fun _ => h) = fun _ => h ^ 3 := by
  funext j
  rw [hostMap_apply, pow_three']

/-- **Constant collisions** (every pair of wirings). If `h³ = h'³`, then `(h·1, h'·1)` collides:
`F_W(h·1) = F_{W'}(h'·1)`. -/
theorem hostMap_const_eq (W W' : Fin m → Fin 3 → Fin n) {h h' : G} (hh : h ^ 3 = h' ^ 3) :
    hostMap W (fun _ : Fin n => h) = hostMap W' (fun _ => h') := by
  rw [hostMap_const, hostMap_const, hh]

/-- The pins are sharp: if `g³ = g'³`, then `(g·1, g'·1)` is a collision with `z v = g` and
`z' v = g'`, for every pair of wirings and every `v`. -/
theorem exists_pinned_collision_of_cube_eq (W W' : Fin m → Fin 3 → Fin n) (v : Fin n)
    {g g' : G} (hg : g ^ 3 = g' ^ 3) :
    ∃ z z' : Fin n → G, hostMap W z = hostMap W' z' ∧ z v = g ∧ z' v = g' :=
  ⟨fun _ => g, fun _ => g', hostMap_const_eq W W' hg, rfl, rfl⟩

variable [DecidableEq G] {W W' : Fin m → Fin 3 → Fin n} {Δ s : ℕ}

/-- **Near collisions are constant** (Corollary 7, unpinned). With positional degrees at most `Δ`
in both wirings, `JE(s)` and `Δs < m`, every collision `(z, z')` with
`|dev z h| + |dev z' h'| ≤ s` for some `h, h'` is the constant pair `(h·1, h'·1)`, and
`h³ = h'³`. -/
theorem eq_const_of_near (hdeg : ∀ v, posDeg W v ≤ Δ) (hdeg' : ∀ v, posDeg W' v ≤ Δ)
    (hJE : JE W W' Δ s) (hs : Δ * s < m) {z z' : Fin n → G} (hc : hostMap W z = hostMap W' z')
    {h h' : G} (ht : (dev z h).card + (dev z' h').card ≤ s) :
    z = (fun _ => h) ∧ z' = (fun _ => h') ∧ h ^ 3 = h' ^ 3 := by
  have hh : h ^ 3 = h' ^ 3 :=
    cube_eq_of_degree hdeg hdeg' hc (lt_of_le_of_lt (Nat.mul_le_mul_left Δ ht) hs)
  have h0 : (dev z h).card + (dev z' h').card = 0 := by
    by_contra hne
    have h1 := hJE _ _ (by omega) ht
    have h2 := two_mul_card_touched_le hdeg hdeg' hc hh
    omega
  exact ⟨dev_eq_empty.1 (card_eq_zero.1 (by omega)), dev_eq_empty.1 (card_eq_zero.1 (by omega)),
    hh⟩

/-- **Corollary 7** (pinned form). With positional degrees at most `Δ`, `JE(s)` and `Δs < m`, no
collision `(z, z')` with `z v = g`, `z' v = g'` and `g³ ≠ g'³` has `|dev z h| + |dev z' h'| ≤ s`
for any `h, h'`. -/
theorem not_near_of_pins (hdeg : ∀ v, posDeg W v ≤ Δ) (hdeg' : ∀ v, posDeg W' v ≤ Δ)
    (hJE : JE W W' Δ s) (hs : Δ * s < m) {z z' : Fin n → G} (hc : hostMap W z = hostMap W' z')
    {v : Fin n} {g g' : G} (hz : z v = g) (hz' : z' v = g') (hg : g ^ 3 ≠ g' ^ 3) (h h' : G) :
    s < (dev z h).card + (dev z' h').card := by
  by_contra ht
  obtain ⟨rfl, rfl, hh⟩ := eq_const_of_near hdeg hdeg' hJE hs hc (not_lt.1 ht)
  exact hg (by rw [← hz, ← hz', hh])

variable (G) in
/-- **No far collision `NoFar(s)`**: every collision `(z, z')` of `(W, W')` over `G` is within
`s` deviations of some pair of constants: `|dev z h| + |dev z' h'| ≤ s` for some `h, h'`. -/
def NoFar (W W' : Fin m → Fin 3 → Fin n) (s : ℕ) : Prop :=
  ∀ z z' : Fin n → G, hostMap W z = hostMap W' z' →
    ∃ h h' : G, (dev z h).card + (dev z' h').card ≤ s

/-- **Theorem 10, deterministic core** (TWO-HOST UNSAT, all collisions). Let `G` be any group.
If every variable occurs in at most `Δ` positions of each of the wirings `W, W'` (on the same
index set `Fin m`), `Δs < m`, and `(W, W')` satisfies `JE(s)` and `NoFar(s)`, then the
collisions `F_W(z) = F_{W'}(z')` are exactly the constant pairs `(h·1, h'·1)` with
`h³ = h'³`. -/
theorem collisions_eq (hdeg : ∀ v, posDeg W v ≤ Δ) (hdeg' : ∀ v, posDeg W' v ≤ Δ)
    (hs : Δ * s < m) (hJE : JE W W' Δ s) (hfar : NoFar G W W' s) :
    {p : (Fin n → G) × (Fin n → G) | hostMap W p.1 = hostMap W' p.2} =
      {p | ∃ h h' : G, h ^ 3 = h' ^ 3 ∧ p = (fun _ => h, fun _ => h')} := by
  ext ⟨z, z'⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hc
    obtain ⟨h, h', ht⟩ := hfar z z' hc
    obtain ⟨rfl, rfl, hh⟩ := eq_const_of_near hdeg hdeg' hJE hs hc ht
    exact ⟨h, h', hh, rfl⟩
  · rintro ⟨h, h', hh, he⟩
    rw [Prod.mk.injEq] at he
    rw [he.1, he.2]
    exact hostMap_const_eq W W' hh

/-- **Theorem 10, pinned form** (all `v*` and all pins at once). Under the hypotheses of
`collisions_eq`, for every variable `v` and all `g, g'` with `g³ ≠ g'³`, no collision has
`z v = g` and `z' v = g'`. -/
theorem no_pinned_collision (hdeg : ∀ v, posDeg W v ≤ Δ) (hdeg' : ∀ v, posDeg W' v ≤ Δ)
    (hs : Δ * s < m) (hJE : JE W W' Δ s) (hfar : NoFar G W W' s) (v : Fin n) {g g' : G}
    (hg : g ^ 3 ≠ g' ^ 3) :
    ¬ ∃ z z' : Fin n → G, hostMap W z = hostMap W' z' ∧ z v = g ∧ z' v = g' := by
  rintro ⟨z, z', hc, hz, hz'⟩
  have hmem : (z, z') ∈ {p : (Fin n → G) × (Fin n → G) | hostMap W p.1 = hostMap W' p.2} := hc
  rw [collisions_eq hdeg hdeg' hs hJE hfar] at hmem
  obtain ⟨h, h', hh, he⟩ := hmem
  rw [Prod.mk.injEq] at he
  rw [he.1] at hz
  rw [he.2] at hz'
  exact hg (by rw [← hz, ← hz', hh])

end Theorem10

/-! ## Layer wirings -/

section Layers

variable {n m : ℕ}

/-- The scopes of a 3-port wiring (`SwitchRandom.lean`), as a host `Fin m → Fin 3 → Fin n`. -/
def scopes (S : M2.Wiring3 n m) : Fin m → Fin 3 → Fin n := fun j => S j

/-- The scopes of a 3-port wiring are injective. -/
theorem scopes_injective (S : M2.Wiring3 n m) (j : Fin m) : Function.Injective (scopes S j) :=
  (S j).injective

/-- **Every port of a layer wiring has positional degree `d`**: it occupies exactly one position
of one constraint in each of the `d` layers. -/
theorem posDeg_layerWiring {d q : ℕ} (σ : M2.Layers d q) (p : Fin (3 * q)) :
    posDeg (scopes (M2.layerWiring σ)) p = d := by
  let e : Fin (d * q) × Fin 3 ≃ Fin d × Fin (3 * q) :=
    (finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (M2.slotPos q)))
  rw [posDeg, card_filter,
    Fintype.sum_equiv e _ (fun y : Fin d × Fin (3 * q) => if σ y.1 y.2 = p then 1 else 0) ?_]
  · rw [Fintype.sum_prod_type]
    simp only [← Equiv.eq_symm_apply, sum_ite_eq', mem_univ, ite_true, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · rintro ⟨j, r⟩
    simp [e, scopes, M2.layerWiring_apply]

variable {G : Type*} [Group G] [DecidableEq G]

/-- **Theorem 10, deterministic core, for two layer hosts** (K2's model `Layers d q`, `n = 3q`,
both hosts on the index set `Fin (dq)`). If `d ≥ 1`, `s < q` and the pair satisfies `JE(s)` (at
`Δ = d`) and `NoFar(s)`, the collisions are exactly the constant pairs `(h·1, h'·1)` with
`h³ = h'³`. -/
theorem collisions_eq_layers {d q s : ℕ} (hd : 1 ≤ d) (hs : s < q) (σ σ' : M2.Layers d q)
    (hJE : JE (scopes (M2.layerWiring σ)) (scopes (M2.layerWiring σ')) d s)
    (hfar : NoFar G (scopes (M2.layerWiring σ)) (scopes (M2.layerWiring σ')) s) :
    {p : (Fin (3 * q) → G) × (Fin (3 * q) → G) |
        hostMap (scopes (M2.layerWiring σ)) p.1 = hostMap (scopes (M2.layerWiring σ')) p.2} =
      {p | ∃ h h' : G, h ^ 3 = h' ^ 3 ∧ p = (fun _ => h, fun _ => h')} :=
  collisions_eq (fun v => (posDeg_layerWiring σ v).le) (fun v => (posDeg_layerWiring σ' v).le)
    (Nat.mul_lt_mul_of_pos_left hs hd) hJE hfar

end Layers

/-! ## Lemma 11: two private variables, peeling relative to `{v*}`, pinned uniformity -/

section Peel

open GadgetCurriculum

variable {n m : ℕ} {S : M2.Wiring3 n m} {s : ℕ}

/-- A port lies in a lesson iff it occupies one of its positions. -/
theorem mem_lesson_iff {S : M2.Wiring3 n m} {j : Fin m} {v : Fin n} :
    v ∈ M2.lesson S j ↔ ∃ r, scopes S j r = v := by
  simp [M2.lesson, scopes]

/-- The neighbourhood of `I` in `SwitchRandom.lean` is `vars(I)` of `GadgetCurriculum.lean`. -/
theorem nbhd3_eq_vars (S : M2.Wiring3 n m) (I : Finset (Fin m)) :
    M2.nbhd3 S I = vars (scopes S) I := by
  ext v
  simp only [M2.nbhd3, mem_biUnion, mem_lesson_iff, mem_vars]

/-- Degree sum: `∑_{v ∈ N(I)} deg_I(v) = 3|I|` (the lessons have three distinct ports). -/
theorem sum_degIn (S : M2.Wiring3 n m) (I : Finset (Fin m)) :
    ∑ v ∈ M2.nbhd3 S I, KUniform.degIn (scopes S) I v = 3 * I.card := by
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun j v => v ∈ M2.lesson S j) (s := I) (t := M2.nbhd3 S I)
  have hl : ∀ j ∈ I, (bipartiteAbove (fun j v => v ∈ M2.lesson S j) (M2.nbhd3 S I) j).card = 3 := by
    intro j hj
    rw [bipartiteAbove, ← M2.card_lesson S j]
    congr 1
    ext v
    simp only [mem_filter, and_iff_right_iff_imp]
    intro hv
    exact mem_biUnion.2 ⟨j, hj, hv⟩
  rw [sum_congr rfl hl, sum_const, smul_eq_mul, mul_comm] at e
  rw [e]
  refine sum_congr rfl fun v _ => ?_
  rw [KUniform.degIn, bipartiteBelow]
  congr 1
  ext j
  simp only [mem_filter, mem_lesson_iff]

/-- **Private variables against the neighbourhood**, for every 3-port wiring:
`2|N(I)| ≤ 3|I| + |P(I)|` (each variable of `N(I)` has `I`-degree `≥ 1`, and `≥ 2` unless it is
private; the degrees sum to `3|I|`). -/
theorem two_mul_card_nbhd3_le (S : M2.Wiring3 n m) (I : Finset (Fin m)) :
    2 * (M2.nbhd3 S I).card ≤ 3 * I.card + (KUniform.privates (scopes S) I).card := by
  set N := M2.nbhd3 S I
  set deg := KUniform.degIn (scopes S) I with hdeg
  have hsum : ∑ v ∈ N, deg v = 3 * I.card := sum_degIn S I
  have hpos : ∀ v ∈ N, 1 ≤ deg v := by
    intro v hv
    obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 hv
    exact card_pos.2 ⟨j, mem_filter.2 ⟨hj, mem_lesson_iff.1 hvj⟩⟩
  have hP : KUniform.privates (scopes S) I = N.filter fun v => deg v = 1 := by
    ext v
    rw [KUniform.mem_privates, mem_filter]
    refine ⟨fun h1 => ⟨?_, h1⟩, fun h => h.2⟩
    obtain ⟨j, hj⟩ := card_eq_one.1 h1
    have hjI := mem_filter.1
      (hj ▸ mem_singleton_self j : j ∈ I.filter fun j => ∃ r, scopes S j r = v)
    exact mem_biUnion.2 ⟨j, hjI.1, mem_lesson_iff.2 hjI.2⟩
  rw [hP, card_filter, ← hsum, ← sum_add_distrib]
  calc 2 * N.card = ∑ _v ∈ N, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ N, (deg v + if deg v = 1 then 1 else 0) := by
        refine sum_le_sum fun v hv => ?_
        have := hpos v hv
        split_ifs <;> omega

/-- **More than `|I|/2` private variables.** If the 3-port wiring `S` satisfies `Expands3 S s`
(every set `T` of `1..s` lessons has `7|T| < 4|N(T)|`), every nonempty set `I` of at most `s`
constraints has `|I| < 2|P(I)|` (R9: `|P(I)| ≥ 2|N(I)| − 3|I| > |I|/2`). -/
theorem card_lt_two_mul_card_privates (hS : M2.Expands3 S s) {I : Finset (Fin m)}
    (hne : I.Nonempty) (hI : I.card ≤ s) : I.card < 2 * (KUniform.privates (scopes S) I).card := by
  have h1 := two_mul_card_nbhd3_le S I
  have h2 : 7 * I.card < 4 * (M2.nbhd3 S I).card := hS I (card_pos.2 hne) hI
  omega

/-- **Lemma 11, deterministic part.** If the 3-port wiring `S` satisfies `Expands3 S s`, every
nonempty set `I` of at most `s` constraints has at least two private variables (variables lying
in exactly one constraint of `I`): `|P(I)| > |I|/2` for `|I| ≥ 2`, and `|P(I)| = 3` for
`|I| = 1`. -/
theorem two_le_card_privates (hS : M2.Expands3 S s) {I : Finset (Fin m)} (hne : I.Nonempty)
    (hI : I.card ≤ s) : 2 ≤ (KUniform.privates (scopes S) I).card := by
  have hlow := two_mul_card_nbhd3_le S I
  have hlt := card_lt_two_mul_card_privates hS hne hI
  rcases (show I.card = 1 ∨ 2 ≤ I.card from by have := card_pos.2 hne; omega) with h1 | h2
  · obtain ⟨j, rfl⟩ := card_eq_one.1 h1
    rw [M2.nbhd3, singleton_biUnion, M2.card_lesson] at hlow
    rw [card_singleton] at hlow
    omega
  · omega

/-- **Peeling relative to a set of at most one variable.** Under `Expands3 S s`, every set `J`
of at most `s` constraints peels relative to every `K` with `|K| ≤ 1`; in particular relative to
`{v*}` for every `v*` simultaneously. -/
theorem peelsRel_of_expands3 (hS : M2.Expands3 S s) {K : Finset (Fin n)} (hK : K.card ≤ 1)
    {J : Finset (Fin m)} (hJ : J.card ≤ s) : KUniform.PeelsRel (scopes S) K J :=
  KUniform.peelsRel_of_forall fun I hI hne hsub => by
    have h1 := card_le_card hsub
    have h2 := two_le_card_privates hS hne ((card_le_card hI).trans hJ)
    omega

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Pinned extensions** (`card_extensions_eq` relative to `{v*}`). Under `Expands3 S s`, for
every set `J` of at most `s` constraints, every `v*`, every right-hand side `b` and every `x`,
the solutions of `J` that agree with `x` off `vars(J) ∖ {v*}` number
`|G|^{|vars(J) ∖ {v*}| − |J|}`. -/
theorem card_extensions_pin (hS : M2.Expands3 S s) {J : Finset (Fin m)} (hJ : J.card ≤ s)
    (v : Fin n) (b : Fin m → G) (x : Fin n → G) :
    (KUniform.extensions (scopes S) b J (vars (scopes S) J \ {v}) x).card =
      Fintype.card G ^ ((vars (scopes S) J \ {v}).card - J.card) :=
  KUniform.card_extensions_eq (fun j _ => scopes_injective S j)
    (peelsRel_of_expands3 hS (card_singleton v).le hJ) x

/-- **Lemma 11, pinned uniformity.** Under `Expands3 S s`, for every set `J` of at most `s`
constraints, every variable `v`, every value `g` and every right-hand side `b`,
`#{z | z v = g, F(z)_j = b_j for j ∈ J} · |G|^{|J|} = |G|^{n−1}`: with `z v = g` pinned and the
other coordinates uniform, any `s` coordinates of `F(z)` are uniform on `G^J`. -/
theorem card_pinned_mul (hS : M2.Expands3 S s) {J : Finset (Fin m)} (hJ : J.card ≤ s)
    (v : Fin n) (g : G) (b : Fin m → G) :
    (univ.filter fun z : Fin n → G => z v = g ∧ ∀ j ∈ J, hostMap (scopes S) z j = b j).card *
      Fintype.card G ^ J.card = Fintype.card G ^ (n - 1) := by
  have hF : vars (scopes S) J \ {v} ⊆ univ.erase v := fun u hu =>
    mem_erase.2 ⟨fun h => (mem_sdiff.1 hu).2 (mem_singleton.2 h), mem_univ u⟩
  have e := KUniform.card_extensions_mul (b := b) (fun j _ => scopes_injective S j)
    (peelsRel_of_expands3 hS (card_singleton v).le hJ) hF (fun _ => g)
  have hset : KUniform.extensions (scopes S) b J (univ.erase v) (fun _ => g) =
      univ.filter fun z : Fin n → G => z v = g ∧ ∀ j ∈ J, hostMap (scopes S) z j = b j := by
    ext y
    simp only [KUniform.mem_extensions, mem_filter, mem_univ, true_and, mem_erase, ne_eq,
      and_true, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1 v rfl, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun u hu => hu ▸ h1, h2⟩
  rw [hset, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at e
  exact e

variable (G) in
/-- **Pinned `s`-wise uniformity** of the host map `F_W` over `G`: for every set `J` of at most
`s` constraints, every `v`, `g` and `b`, `#{z | z v = g, F_W(z)|_J = b|_J} · |G|^{|J|} =
|G|^{n−1}`. -/
def PinnedUniform (W : Fin m → Fin 3 → Fin n) (s : ℕ) : Prop :=
  ∀ J : Finset (Fin m), J.card ≤ s → ∀ (v : Fin n) (g : G) (b : Fin m → G),
    (univ.filter fun z : Fin n → G => z v = g ∧ ∀ j ∈ J, hostMap W z j = b j).card *
      Fintype.card G ^ J.card = Fintype.card G ^ (n - 1)

/-- `Expands3 S s` gives pinned `s`-wise uniformity, for every finite group. -/
theorem pinnedUniform_of_expands3 (hS : M2.Expands3 S s) : PinnedUniform G (scopes S) s :=
  fun _ hJ v g b => card_pinned_mul hS hJ v g b

variable (G) in
open Classical in
/-- **Lemma 11 for layer hosts, counting form.** With `d ≥ 3`, `K = Kc3 (d/3) = 2e³d/3`,
`q ≥ 1` and `32K⁴s ≤ 3q`, at most a `64K⁴/(3q)` fraction of the layer tuples `σ` fail pinned
`s`-wise uniformity, for every finite group `G` (from `card_not_expands3_layerWiring_le`). -/
theorem card_not_pinnedUniform_le {d q : ℕ} (hd : 3 ≤ d) (hq : 1 ≤ q)
    (hs : 32 * M2.Kc3 ((d : ℝ) / 3) ^ 4 * s ≤ ((3 * q : ℕ) : ℝ)) :
    ((univ.filter fun σ : M2.Layers d q =>
        ¬ PinnedUniform G (scopes (M2.layerWiring σ)) s).card : ℝ) ≤
      64 * M2.Kc3 ((d : ℝ) / 3) ^ 4 / ((3 * q : ℕ) : ℝ) * Fintype.card (M2.Layers d q) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_))
    (M2.card_not_expands3_layerWiring_le hd hq hs)
  intro σ hσ
  simp only [mem_filter, mem_univ, true_and] at hσ ⊢
  exact fun h => hσ (pinnedUniform_of_expands3 h)

end Peel

/-! ## Lemma 1: the collision count of a fixed pair factorises over the layers -/

section Factorisation

variable {G : Type*} [Group G] {d q : ℕ}

/-- The block products of a word `w ∈ G^{3q}`: `Π(w)_i = w(3i) w(3i+1) w(3i+2)`. -/
def blockProd (w : Fin (3 * q) → G) : Fin q → G :=
  fun i => w (M2.slotPos q (i, 0)) * w (M2.slotPos q (i, 1)) * w (M2.slotPos q (i, 2))

/-- Block `k` of `F_H(z)` is `Π(z ∘ σ_k)`: constraint `(k, i)` reads
`z(σ_k(3i)) z(σ_k(3i+1)) z(σ_k(3i+2))`. -/
theorem hostMap_layerWiring (σ : M2.Layers d q) (z : Fin (3 * q) → G) (k : Fin d) (i : Fin q) :
    hostMap (scopes (M2.layerWiring σ)) z (finProdFinEquiv (k, i)) = blockProd (z ∘ σ k) i := by
  simp [hostMap_apply, scopes, M2.layerWiring_apply, blockProd]

/-- Two layer hosts collide at `(z, z')` iff they collide block by block:
`Π(z ∘ σ_k) = Π(z' ∘ σ'_k)` for every layer `k`. -/
theorem hostMap_layer_eq_iff (σ σ' : M2.Layers d q) (z z' : Fin (3 * q) → G) :
    hostMap (scopes (M2.layerWiring σ)) z = hostMap (scopes (M2.layerWiring σ')) z' ↔
      ∀ k, blockProd (z ∘ σ k) = blockProd (z' ∘ σ' k) := by
  constructor
  · intro h k
    funext i
    rw [← hostMap_layerWiring, ← hostMap_layerWiring, h]
  · intro h
    funext j
    obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [hostMap_layerWiring, hostMap_layerWiring, h k]

variable [DecidableEq G]

/-- **Lemma 1 (factorisation), counting form.** For fixed `z, z' ∈ G^{3q}`, the number of pairs
of layer hosts `(σ, σ')` with `F_σ(z) = F_{σ'}(z')` is `N^d`, where `N` is the number of pairs of
permutations `(τ, τ')` with `Π(z ∘ τ) = Π(z' ∘ τ')`. Dividing by `(n!)^{2d}`:
`Pr_{H,H'}[F_H(z) = F_{H'}(z')] = P₁^d`. -/
theorem card_collide_layers (z z' : Fin (3 * q) → G) :
    (univ.filter fun p : M2.Layers d q × M2.Layers d q =>
        hostMap (scopes (M2.layerWiring p.1)) z = hostMap (scopes (M2.layerWiring p.2)) z').card =
      (univ.filter fun p : Equiv.Perm (Fin (3 * q)) × Equiv.Perm (Fin (3 * q)) =>
        blockProd (z ∘ p.1) = blockProd (z' ∘ p.2)).card ^ d := by
  set P := univ.filter fun p : Equiv.Perm (Fin (3 * q)) × Equiv.Perm (Fin (3 * q)) =>
    blockProd (z ∘ p.1) = blockProd (z' ∘ p.2) with hP
  have hpi : (Fintype.piFinset fun _ : Fin d => P).card = P.card ^ d := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  rw [← hpi]
  refine card_equiv (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Equiv.Perm (Fin (3 * q)))
    (fun _ => Equiv.Perm (Fin (3 * q)))).symm fun p => ?_
  simp [Fintype.mem_piFinset, hostMap_layer_eq_iff, hP]

end Factorisation

/-! ## The cube map at elements of order 2 or 5 -/

section Cube

/-- **Cube injectivity at elements of order 2 or 5**, in any group with no element of order 6
or 15 (stated as: `y⁶ = 1` gives `y² = 1` or `y³ = 1`, and `y¹⁵ = 1` gives `y³ = 1` or
`y⁵ = 1`). If `x ≠ 1` and `x² = 1` or `x⁵ = 1`, then `x³ = y³` forces `x = y`. -/
theorem eq_of_cube_eq {G : Type*} [Group G] (h6 : ∀ y : G, y ^ 6 = 1 → y ^ 2 = 1 ∨ y ^ 3 = 1)
    (h15 : ∀ y : G, y ^ 15 = 1 → y ^ 3 = 1 ∨ y ^ 5 = 1) {x y : G} (hx1 : x ≠ 1)
    (hx : x ^ 2 = 1 ∨ x ^ 5 = 1) (hxy : x ^ 3 = y ^ 3) : x = y := by
  rcases hx with hx | hx
  · have hx3 : x ^ 3 = x := by rw [pow_succ, hx, one_mul]
    have hy6 : y ^ 6 = 1 := by
      rw [show 6 = 3 * 2 from rfl, pow_mul, ← hxy, hx3, hx]
    rcases h6 y hy6 with hy | hy
    · rw [← hx3, hxy, pow_succ, hy, one_mul]
    · exact absurd (hx3 ▸ hxy.trans hy) hx1
  · have hx6 : x ^ 6 = x := by rw [pow_succ, hx, one_mul]
    have hy15 : y ^ 15 = 1 := by
      rw [show 15 = 3 * 5 from rfl, pow_mul, ← hxy, ← pow_mul, show 3 * 5 = 5 * 3 from rfl,
        pow_mul, hx, one_pow]
    rcases h15 y hy15 with hy | hy
    · exact absurd (by rw [← hx6, show 6 = 3 * 2 from rfl, pow_mul, hxy, hy, one_pow]) hx1
    · have hy6 : y ^ 6 = y := by rw [pow_succ, hy, one_mul]
      rw [← hx6, ← hy6, show 6 = 3 * 2 from rfl, pow_mul, pow_mul, hxy]

open Equiv.Perm in
/-- A permutation all of whose cycle lengths divide `a` satisfies `σ^a = 1`. -/
theorem pow_eq_one_of_cycleType {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    {a : ℕ} (h : ∀ b ∈ σ.cycleType, b ∣ a) : σ ^ a = 1 :=
  orderOf_dvd_iff_pow_eq_one.1 (lcm_cycleType σ ▸ Multiset.lcm_dvd.2 h)

open Equiv.Perm in
/-- The cycle lengths of a permutation of `Fin 5` with `σ^k = 1`: they divide `k` and lie in
`[2, 5]`. -/
theorem mem_cycleType_five {σ : Equiv.Perm (Fin 5)} {k b : ℕ} (hk : σ ^ k = 1)
    (hb : b ∈ σ.cycleType) : b ∣ k ∧ 2 ≤ b ∧ b ≤ 5 := by
  refine ⟨(dvd_of_mem_cycleType hb).trans (orderOf_dvd_of_pow_eq_one hk),
    two_le_of_mem_cycleType hb, ?_⟩
  have h1 := le_card_support_of_mem_cycleType hb
  have h2 := card_le_univ σ.support
  rw [Fintype.card_fin] at h2
  omega

open Equiv.Perm in
/-- `A₅` has no element of order 6. -/
theorem alternatingGroup_five_pow_six {σ : Equiv.Perm (Fin 5)} (hσ : σ ∈ alternatingGroup (Fin 5))
    (h : σ ^ 6 = 1) : σ ^ 2 = 1 ∨ σ ^ 3 = 1 := by
  have hb : ∀ b ∈ σ.cycleType, b = 2 ∨ b = 3 := fun b hb' => by
    obtain ⟨hd, h2, h5⟩ := mem_cycleType_five h hb'
    interval_cases b <;> simp_all
  by_cases h2 : 2 ∈ σ.cycleType
  · by_cases h3 : 3 ∈ σ.cycleType
    · exfalso
      have h3' : 3 ∈ σ.cycleType.erase 2 := (Multiset.mem_erase_of_ne (by decide)).2 h3
      have e : σ.cycleType = 2 ::ₘ 3 ::ₘ ((σ.cycleType.erase 2).erase 3) := by
        rw [Multiset.cons_erase h3', Multiset.cons_erase h2]
      set r := (σ.cycleType.erase 2).erase 3
      have hsum := sum_cycleType_le σ
      rw [e, Fintype.card_fin, Multiset.sum_cons, Multiset.sum_cons] at hsum
      have hr : r = 0 := by
        refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
        have hxc : x ∈ σ.cycleType := by
          rw [e]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)
        have := two_le_of_mem_cycleType hxc
        have := Multiset.le_sum_of_mem hx
        omega
      have hsign := sign_of_cycleType σ
      rw [mem_alternatingGroup.1 hσ, e, hr] at hsign
      have hval := congrArg Units.val hsign
      norm_num at hval
    · left
      refine pow_eq_one_of_cycleType fun b hb' => ?_
      rcases hb b hb' with rfl | rfl
      · exact dvd_rfl
      · exact absurd hb' h3
  · right
    refine pow_eq_one_of_cycleType fun b hb' => ?_
    rcases hb b hb' with rfl | rfl
    · exact absurd hb' h2
    · exact dvd_rfl

open Equiv.Perm in
/-- `A₅` (indeed `S₅`) has no element of order 15. -/
theorem perm_five_pow_fifteen {σ : Equiv.Perm (Fin 5)} (h : σ ^ 15 = 1) :
    σ ^ 3 = 1 ∨ σ ^ 5 = 1 := by
  have hb : ∀ b ∈ σ.cycleType, b = 3 ∨ b = 5 := fun b hb' => by
    obtain ⟨hd, h2, h5⟩ := mem_cycleType_five h hb'
    interval_cases b <;> simp_all
  by_cases h3 : 3 ∈ σ.cycleType
  · by_cases h5 : 5 ∈ σ.cycleType
    · exfalso
      have h5' : 5 ∈ σ.cycleType.erase 3 := (Multiset.mem_erase_of_ne (by decide)).2 h5
      have e : σ.cycleType = 3 ::ₘ 5 ::ₘ ((σ.cycleType.erase 3).erase 5) := by
        rw [Multiset.cons_erase h5', Multiset.cons_erase h3]
      have hsum := sum_cycleType_le σ
      rw [e, Fintype.card_fin, Multiset.sum_cons, Multiset.sum_cons] at hsum
      omega
    · left
      refine pow_eq_one_of_cycleType fun b hb' => ?_
      rcases hb b hb' with rfl | rfl
      · exact dvd_rfl
      · exact absurd hb' h5
  · right
    refine pow_eq_one_of_cycleType fun b hb' => ?_
    rcases hb b hb' with rfl | rfl
    · exact absurd hb' h3
    · exact dvd_rfl

/-- **The `A₅` cube fact.** If `g ∈ A₅` has order 2 or 5, then `g³ = g'³` forces `g = g'`: the
pins `(g, g')` with `g` of order 2 or 5 and `g' ≠ g` all satisfy `g³ ≠ g'³`. -/
theorem alternatingGroup_five_eq_of_cube_eq {g g' : alternatingGroup (Fin 5)}
    (hg : orderOf g = 2 ∨ orderOf g = 5) (hgg : g ^ 3 = g' ^ 3) : g = g' := by
  refine eq_of_cube_eq (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ hgg
  · have hy' : (y : Equiv.Perm (Fin 5)) ^ 6 = 1 := by
      rw [← Subgroup.coe_pow, hy, Subgroup.coe_one]
    rcases alternatingGroup_five_pow_six y.2 hy' with h | h
    · left; exact Subtype.ext (by rw [Subgroup.coe_pow, h, Subgroup.coe_one])
    · right; exact Subtype.ext (by rw [Subgroup.coe_pow, h, Subgroup.coe_one])
  · have hy' : (y : Equiv.Perm (Fin 5)) ^ 15 = 1 := by
      rw [← Subgroup.coe_pow, hy, Subgroup.coe_one]
    rcases perm_five_pow_fifteen hy' with h | h
    · left; exact Subtype.ext (by rw [Subgroup.coe_pow, h, Subgroup.coe_one])
    · right; exact Subtype.ext (by rw [Subgroup.coe_pow, h, Subgroup.coe_one])
  · intro h1
    rw [h1, orderOf_one] at hg
    omega
  · rcases hg with hg | hg
    · left; have h := pow_orderOf_eq_one g; rwa [hg] at h
    · right; have h := pow_orderOf_eq_one g; rwa [hg] at h

end Cube

end TwoHost

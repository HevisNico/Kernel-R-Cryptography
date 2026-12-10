import ImageRung

/-! # Inverting the host map in AC⁰[p]: the inversion rung

Formalises the inversion rung (R2) for the host map `F_H`. An AC⁰[p] program that inverts `F_H`
on a fraction `β` of the uniform inputs, at a constraint `j` where quasi-collisions are rare
(Proposition P) and which carries a ternary tree, gives an AC⁰[p] program of polynomially related
size that computes the indicator `[X ≡ 0 mod q]` on `N = 3 · 2^d` bits except on a small fraction
of the inputs; under the robust approximation bound `SmolenskyApprox`, its size is at least
`exp(N^ε)`. Part I is the abstract rung: a gauge at `j` re-randomises a uniform point of `G^n`
along the `N` bits `x`, the `j`-th coordinate of its image is reset to its value at `X ≡ 0`, the
inverter is tested on the resulting point, `t` copies with independent seeds are ORed, and the
seeds are fixed by averaging. Part II constructs the gauge on a ternary tree at `j`, so that the
final rung needs only the tree, Proposition P at `j` and the inverter. It reuses `hostMap`
(`HostMap.lean`), `incR` (`SliceDegree.lean`), `bitsOf` (`CircuitTransfer.lean`), `HasAC`,
`exists_join`, `gateDepth_le`, `LitSubst`, `Literal`, `ones` and `modFn` (`ACCircuit.lean`), and
`oneHot`, `selSum`, `selSum_apply`, `incR_mulVec_eq_sum`, `Chosen` and `TernaryTree` with `z`,
`vec`, `index` and their lemmas (`ImageRung.lean`).

Setting. `G : Type` is a finite group with decidable equality, the host has `m` constraints over
`n` variables with scopes `W : Fin m → Fin 3 → Fin n` and `F_H = hostMap W : G^n → G^m`
(positions `0, 1, 2` are the paper's `1, 2, 3`). `ι : Multiplicative (ZMod q) →* G` is injective,
so that `g = ι(1)` has order `q`; `g^a` is written `ι a`. For `x : Fin N → Bool`, `X(x) = ones x`.
`DependsOnOne f`: `f` is constant or depends on a single bit. `quasiColl W j` is the set of the
`z : G^n` with a partner `z'` such that `F_H(z')` agrees with `F_H(z)` outside `j` and differs at
`j`, and `PropositionP G W j θ` is Proposition P at `j`: `|quasiColl W j| ≤ θ |G|^n`.
`Inverter p G n m s ℓ` is a map `inv : G^m → G^n` whose one-hot output bits `[inv(y)_v = h]` are
computed on the one-hot encodings `bitsOf (oneHot y)` by depth-`ℓ` programs over `{p}` with at
most `s` entries each; `Succeeds W I β`: `|{z | F_H(inv(F_H(z))) = F_H(z)}| ≥ β |G|^n`. A gauge
`Gauge ι W j N S` is a finite nonempty set of seeds `S` with maps `z : S → (Fin N → Bool) → G^n`
and `λ, ρ : S → G` such that, for every `x`, `s ↦ z s x` hits every point of `G^n` equally often;
for every seed, `F_H(z s x)_i` is constant or depends on a single bit for `i ≠ j`; and
`F_H(z s x)_j = λ(s) g^{−X(x)} ρ(s)`. `Gauge.point` is `y_s(x)`, that is `F_H(z s x)` with the
`j`-th coordinate replaced by `λ(s) ρ(s)`; `Gauge.test` is `[F_H(inv(y_s(x))) = y_s(x)]` and
`Gauge.orTest` its OR over seeds `s_1, …, s_t`; `testSize G m s = m (|G|^3 (4 s + 1) + 1) + 1`.
In Part II, `blockParam r P a r'` is the pair `(λ, ρ)` of the variable at position `r'` of a block
whose variable at position `r` carries `P` and whose fresh values are `a`; `param T w e i p` is the
pair of the tree variable `var i p`, by recursion on `p` from the root block, the fresh values
being `w : G^n` at the tree variables and `e : G` at the first root; `varParam` extends it by
`(w_v, 1)` off the tree; `expo T q x = ∑_{σ : x σ} z^σ` is the vector of the signed exponents
`s_v(x)`; `gaugeZ T ι (w, e) x` is `z_v = λ_v g^{s_v(x)} ρ_v`, and `treeGauge T ι` is the gauge,
with seeds `G^n × G`.

Main results
1. Programs (II, III). `hasAC_any`, `hasAC_all_map`, `hasAC_any_map`: the OR and the AND of a list
   of `r` functions of size `≤ s` and depth `≤ h` have size `≤ r s + 1` and depth `≤ h + 1`;
   `DependsOnOne.exists_literal`: a Boolean function that depends on at most one bit is a literal
   or a constant; `hasAC_test`: if `x ↦ bitsOf (oneHot (y x))` is a literal substitution, then
   `x ↦ [F_H(inv(y x)) = y x]` has a program over `{p}` with at most `testSize G m s` entries and
   depth `ℓ + 3`.
2. The projected point (IV). `Gauge.point_of_dvd`: if `q ∣ X(x)`, then `y_s(x) = F_H(z s x)`;
   `Gauge.point_of_not_dvd`: otherwise `y_s(x)` agrees with `F_H(z s x)` outside `j` and differs
   at `j`; `Gauge.z_mem_quasiColl`: then every preimage of `y_s(x)` makes `z s x` a
   quasi-collision point; `Gauge.exists_litSubst`: `x ↦ bitsOf (oneHot (y_s(x)))` is a literal
   substitution.
3. Averaging (V). `Gauge.card_filter_z`: `|{s | P(z s x)}| · |G|^n = |{w | P w}| · |S|`;
   `Gauge.le_card_test`: if `q ∣ X(x)`, at least `β |S|` seeds pass the test;
   `Gauge.card_test_le`: if `q ∤ X(x)`, at most `θ |S|` seeds pass it;
   `Gauge.card_orTest_false`, `Gauge.card_orTest_true`: at most `((1 − β) |S|)^t`, resp.
   `t θ |S|^t`, seed vectors make the OR err at `x`; `Gauge.sum_err_le`, `Gauge.exists_seeds`:
   some seed vector makes it err on at most `2^N ((1 − β)^t + t θ)` inputs;
   `Gauge.hasAC_orTest`: the OR has at most `t · testSize G m s + 1` entries and depth `ℓ + 4`.
4. The abstract rung (VI). `rung_inversion_of_gauge`: under `SmolenskyApprox`, for primes `p ≠ q`
   and every depth `ℓ` there are `ε > 0` and `N₀` such that, for every finite group `G`, every
   injective `ι : ZMod q → G`, every host `W` with a gauge at `j` on `N ≥ N₀` bits, every
   depth-`ℓ` AC⁰[p] inverter with `s`-entry output bits and success `β`, every `θ` with
   Proposition P at `j` and every `t` with `(1 − β)^t + t θ ≤ 1/(4q)`,
   `exp(N^ε) ≤ t (m (|G|^3 (4 s + 1) + 1) + 1) + 1`.
5. Block parameters (VII). `blockParam_gauge`: the gauge conditions `ρ_a λ_b = ρ_b λ_c = 1` of a
   block `(a, b, c)`; `gauge_mul`: they give `z_a z_b z_c = λ_a g^{s_a + s_b + s_c} ρ_c`;
   `blockParam_inj`: the values at the two other positions determine the fresh values there.
6. The gauge on a tree (VIII). `hostMap_gaugeZ_root`: `F_H(z(x))_j = e g^{−X(x)} w_{W j 2}`;
   `hostMap_gaugeZ_internal`: on an internal block, `F_H(z(x))` does not depend on `x`
   (`mulVec_expo_internal`: the exponents sum to `0`); `dependsOnOne_gaugeZ`: on every block
   `c ≠ j`, `F_H(z(x))_c` is constant or depends on one bit (`unique_of_not_internal`: a leaf
   block sees one index `σ`, any other block none); `gaugeZ_injective`: for every `e` and `x`,
   `w ↦ z(x)` is injective, hence a bijection of `G^n`; `card_gaugeZ`: every point of `G^n` has
   exactly `|G|` seeds; `treeGauge`: the gauge on a tree of depth `d + 1` at `j`, `N = 3 · 2^d`.
7. The rung on tree hosts (IX). `rung_inversion`: the bound of `rung_inversion_of_gauge` for
   every host with a ternary tree of depth `d + 1` at `j` and `3 · 2^d ≥ N₀`, with Proposition P
   at `j` and the inverter as the only other hypotheses.

Comparison with the paper
- One test suffices, at `r = 0`: the OR of the `t` copies errs on at most `(1 − β)^t` of the
  inputs with `X ≡ 0` and on at most `t θ` of the others. The passage from approximate programs
  to polynomials and the degree bound are both inside the hypothesis `SmolenskyApprox`, which is
  stated for programs and for the single indicator `[X ≡ 0 mod q]` (`modFn q N`).
- The paper's conditions `β ≥ e^{−c₂n/3}` and `t = ⌈ln 10 / β⌉` are replaced by the explicit
  condition `(1 − β)^t + t θ ≤ 1/(4q)`, and the bound is stated on the size, as a polynomial in
  `t`, `s`, `m` and `|G|`. Its reading as `log(S/β) ≥ n^{Ω(1/(ℓ + 4))}` on random hosts is not
  done here.
- Proposition P is the hypothesis `PropositionP` at the fixed constraint `j`. Neither `e_j ∉ C`
  nor the condition (N) is used, and `G` is any finite group with an element of prime order `q`
  (`ι` injective).
- The gauge follows the table of the paper with both conditions at position `1`
  (`λ_b = ρ_v⁻¹`, `λ_c = ρ_b⁻¹`), position `2` (`ρ_a = λ_v⁻¹`, `λ_c = ρ_v⁻¹`), position `3`
  (`ρ_b = λ_v⁻¹`, `ρ_a = λ_b⁻¹`) and the root block (`λ_{u₁}`, `ρ_{u₁}` fresh,
  `λ_{u₂} = ρ_{u₁}⁻¹`, `λ_{u₃} = ρ_{u₂}⁻¹`). The fresh parameters are the values `w_v` of a
  uniform `w ∈ G^n` at the tree variables (`ρ_{u₁}` at the first root, and the paper's `ζ_v` off
  the tree) plus `λ_{u₁} = e`. Uniformity is proved as injectivity of `w ↦ z(x)` for fixed `e`,
  by induction down the tree, rather than by counting parameters; every point has exactly `|G|`
  seeds, the fibres being indexed by `e`.
- The exponents live in `ZMod q` through `ι`; `s_v(x)` is `∑_{σ : x σ} z^σ_v` for the vectors
  `z^σ` of `ImageRung.lean` (sign `(−1)^{|p| + 1}` at the chosen variable `var i p`), and the
  block sums `s_a + s_b + s_c` are the coordinates of `M s(x)`, read off `M z^σ` there (`−1` at
  `j`, `0` at the internal blocks).
- The tree is that of `ImageRung.lean`: any number `|κ|` of child constraints per variable,
  `N = 3 · 2^d`. A leaf block holds one tree variable, chosen by a single `σ`, so it depends on
  the bit `x_σ` alone; the blocks outside the tree do not depend on `x`.
- Depth `ℓ + 4`, as in the paper: the AND of three output bits and of the literal
  `[y_i = a b c]` at `ℓ + 1`, the OR over `(a, b, c) ∈ G³` at `ℓ + 2`, the AND over the `m`
  constraints at `ℓ + 3`, the OR over the `t` copies at `ℓ + 4`. Subprograms are not shared, so
  the size is not optimised.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only. The
circuit lower bound enters only as the hypothesis `SmolenskyApprox`, and the host only through
Proposition P at `j` (`PropositionP`) and a ternary tree at `j` (in Part I, a gauge at `j`). Not
formalised: the classical bound itself, Proposition P and the existence of trees on random hosts,
and the asymptotic reading of the bound in terms of `n`.
-/

namespace InversionRung

open Finset Matrix HostMap SliceDegree ACCircuit CircuitTransfer ImageRung

/-! ## (I) The approximation hypothesis -/

/-- **Robust bound for `MOD_q` in AC⁰[p], approximation form, one test** (classical). For
distinct primes `p, q` and every depth `h` there are `ε > 0` and `N₀` such that, for `N ≥ N₀`,
every depth-`h` program over `{p}` on `N` bits that agrees with `modFn q N` (the indicator
`[X ≡ 0 mod q]`) outside a set of at most `2^N/(4q)` inputs has at least `exp(N^ε)` entries.

Why it is classical. By the approximation method for AC⁰[p], a program with `s` entries and depth
`h` agrees, outside a fraction `δ` of the inputs, with a polynomial over `F_p` of degree
`D ≤ ((p − 1) ⌈log₂(s/δ)⌉)^{O(h)}`: each OR gate is replaced by `⌈log₂(s/δ)⌉` random
`F_p`-combinations of its inputs, each `MOD_p` gate is exact in degree `p − 1`, and a union bound
runs over the gates; the conventions of `ACSeq` cost only polynomial size and linear depth (see
`SmolenskyBound`). Over an extension of `F_p` containing a primitive `q`-th root of unity `ω`,
a polynomial of degree `D` agrees with `ω^X` on at most `2^N (1/2 + (D + 1)/√N)` points
(`u_i = 1 + (ω − 1) x_i`, so that `∏ u_i = ω^X`, and every function on the agreement set is a
polynomial of degree `≤ N/2 + D`). Fixing a block of input bits of a polynomial for
`[X ≡ 0 mod q]` to strings of each weight modulo `q` gives polynomials of the same degree for the
`q` indicators `[X ≡ r]` on the remaining bits, which combine into `∑_r ω^r [X ≡ r] = ω^X`;
averaging over the fixed strings, the errors add up to about `q` times the original error
fraction. Hence a polynomial of degree `D` computing `[X ≡ 0 mod q]` errs on at least a fraction
`1/(2q) − O((D + 1)/(q √N))` of the inputs. With `δ = 1/(8q)`, an error `≤ 1/(4q)` for the
program forces `D ≥ c √N`, hence `s ≥ exp(N^ε)` for some `ε > 0` depending on `h`, `p` and `q`,
and `N` large. Only this single indicator is needed, neither the `q` residues as separate tests
nor the promise reduction. Not formalised: this whole argument; like `SmolenskyBound`, the
definition is only ever used as an explicit hypothesis. -/
def SmolenskyApprox : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ h : ℕ, ∃ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (f : (Fin N → Bool) → Bool) (s : ℕ), HasAC {p} f s h →
      4 * q * (univ.filter fun x => f x ≠ modFn q N x).card ≤ 2 ^ N →
        Real.exp ((N : ℝ) ^ ε) ≤ s

/-! ## (II) Programs: OR gates, lists, literals -/

section Programs

variable {X : Type}

/-- A program has at least one entry. -/
theorem hasAC_one_le {Q : Finset ℕ} {f : (X → Bool) → Bool} {s h : ℕ} (hf : HasAC Q f s h) :
    1 ≤ s := by
  obtain ⟨l, -, ⟨d, -, hd⟩, hls⟩ := hf
  exact (List.length_pos_of_mem hd).trans_le hls

/-- **The OR of `r` functions** of size `≤ s` and depth `≤ h` has size `≤ r s + 1` and depth
`≤ h + 1`. -/
theorem hasAC_any {Q : Finset ℕ} {Fs : List ((X → Bool) → Bool)} {s h : ℕ}
    (hF : ∀ F ∈ Fs, HasAC Q F s h) :
    HasAC Q (fun x => Fs.any fun F => F x) (Fs.length * s + 1) (h + 1) := by
  obtain ⟨L, S, hL, hlen, rfl, hmem⟩ := exists_join Fs hF
  refine ⟨_ :: L, hL.or S fun g hg => (hmem g hg).1,
    ⟨gateDepth S, gateDepth_le fun g hg => (hmem g hg).2, ?_⟩, ?_⟩
  · have : (fun x => (S.map Prod.fst).any fun F => F x) = fun x => S.any fun g => g.1 x := by
      funext x; rw [List.any_map]; rfl
    rw [this]; exact List.mem_cons_self
  · rw [List.length_cons]
    omega

/-- The AND over a list `l` of functions `F a` of size `≤ s` and depth `≤ h`. -/
theorem hasAC_all_map {Q : Finset ℕ} {α : Type*} (l : List α) {F : α → (X → Bool) → Bool}
    {s h : ℕ} (hF : ∀ a ∈ l, HasAC Q (F a) s h) :
    HasAC Q (fun x => l.all fun a => F a x) (l.length * s + 1) (h + 1) := by
  have h' := HasAC.all (Fs := l.map F) fun G hG => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hG
    exact hF a ha
  rw [List.length_map] at h'
  have he : (fun x => (l.map F).all fun G => G x) = fun x => l.all fun a => F a x := by
    funext x; rw [List.all_map]; rfl
  rwa [he] at h'

/-- The OR over a list `l` of functions `F a` of size `≤ s` and depth `≤ h`. -/
theorem hasAC_any_map {Q : Finset ℕ} {α : Type*} (l : List α) {F : α → (X → Bool) → Bool}
    {s h : ℕ} (hF : ∀ a ∈ l, HasAC Q (F a) s h) :
    HasAC Q (fun x => l.any fun a => F a x) (l.length * s + 1) (h + 1) := by
  have h' := hasAC_any (Fs := l.map F) fun G hG => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hG
    exact hF a ha
  rw [List.length_map] at h'
  have he : (fun x => (l.map F).any fun G => G x) = fun x => l.any fun a => F a x := by
    funext x; rw [List.any_map]; rfl
  rwa [he] at h'

end Programs

section Literal

variable {N : ℕ}

/-- `f` is **constant or depends on a single bit** of its input. -/
def DependsOnOne {β : Type*} (f : (Fin N → Bool) → β) : Prop :=
  (∀ x x', f x = f x') ∨ ∃ σ, ∀ x x', x σ = x' σ → f x = f x'

/-- Post-composition keeps the dependence on at most one bit. -/
theorem DependsOnOne.comp {β γ : Type*} {f : (Fin N → Bool) → β} (hf : DependsOnOne f)
    (φ : β → γ) : DependsOnOne fun x => φ (f x) := by
  rcases hf with hc | ⟨σ, hσ⟩
  · exact Or.inl fun x x' => congrArg φ (hc x x')
  · exact Or.inr ⟨σ, fun x x' h => congrArg φ (hσ x x' h)⟩

/-- A Boolean function that is constant or depends on a single bit is a literal or a
constant. -/
theorem DependsOnOne.exists_literal {f : (Fin N → Bool) → Bool} (hf : DependsOnOne f) :
    ∃ L : Literal (Fin N), ∀ x, L.eval x = f x := by
  rcases hf with hc | ⟨σ, hσ⟩
  · exact ⟨.const (f fun _ => false), fun x => hc _ _⟩
  · have hx : ∀ x, f x = f fun _ => x σ := fun x => hσ x _ rfl
    by_cases h : f (fun _ => true) = f (fun _ => false)
    · refine ⟨.const (f fun _ => true), fun x => ?_⟩
      rw [hx x]
      cases x σ
      exacts [h, rfl]
    · refine ⟨.var σ (f fun _ => true), fun x => ?_⟩
      rw [hx x, Literal.eval]
      cases hb : x σ <;> cases ht : f (fun _ => true) <;> cases hf : f (fun _ => false) <;>
        simp_all

end Literal

/-! ## (III) Host hypotheses, inverters and the test program -/

section Setting

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {n m : ℕ}

/-- The **quasi-collision points at `j`**: the `z` with a partner `z'` such that `F_H(z')`
agrees with `F_H(z)` outside `j` and differs from it at `j`. -/
def quasiColl (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Finset (Fin n → G) :=
  univ.filter fun z => ∃ z' : Fin n → G,
    (∀ i, i ≠ j → hostMap W z' i = hostMap W z i) ∧ hostMap W z' j ≠ hostMap W z j

/-- **Proposition P at the constraint `j`**, with fraction `θ`: at most `θ |G|^n` points `z` have
a quasi-collision partner at `j`. On random hosts the paper proves it with
`θ = e^{−c₂ n/2}`, uniformly in `j`, for groups whose centre has no element of order `3`; here it
is a hypothesis on the host. -/
def PropositionP (G : Type) [Group G] [Fintype G] [DecidableEq G] (W : Fin m → Fin 3 → Fin n)
    (j : Fin m) (θ : ℝ) : Prop :=
  ((quasiColl (G := G) W j).card : ℝ) ≤ θ * (Fintype.card G : ℝ) ^ n

/-- **An AC⁰[p] inverter** for `F_H : G^n → G^m`: a map `inv : G^m → G^n` whose one-hot output
bits `[inv(y)_v = h]` are computed, on the one-hot encodings of the inputs, by programs over
`{p}` with at most `s` entries and depth at most `ℓ`. -/
structure Inverter (p : ℕ) (G : Type) [Fintype G] [DecidableEq G] (n m s ℓ : ℕ) where
  /-- The inverse map. -/
  inv : (Fin m → G) → Fin n → G
  /-- The program for the output bit `[inv(y)_v = h]`, on the one-hot bits of `y`. -/
  bit : Fin n → G → (Fin m × G → Bool) → Bool
  /-- Every output bit has `s` entries and depth `ℓ`. -/
  hasAC : ∀ v h, HasAC {p} (bit v h) s ℓ
  /-- On one-hot inputs, `bit v h` computes `[inv(y)_v = h]`. -/
  bit_oneHot : ∀ y v h, bit v h (bitsOf (oneHot y)) = decide (inv y v = h)

/-- The inverter **succeeds with probability `β`** on uniform inputs:
`|{z | F_H(inv(F_H(z))) = F_H(z)}| ≥ β |G|^n`. -/
def Succeeds {p s ℓ : ℕ} (W : Fin m → Fin 3 → Fin n) (I : Inverter p G n m s ℓ) (β : ℝ) :
    Prop :=
  β * (Fintype.card G : ℝ) ^ n ≤
    ((univ.filter fun z => hostMap W (I.inv (hostMap W z)) = hostMap W z).card : ℝ)

/-- The size bound of one test: `m (|G|^3 (4 s + 1) + 1) + 1`. -/
def testSize (G : Type) [Fintype G] (m s : ℕ) : ℕ :=
  m * (Fintype.card G ^ 3 * (4 * s + 1) + 1) + 1

/-- **The test program.** If `x ↦ bitsOf (oneHot (y x))` is a literal substitution, then
`x ↦ [F_H(inv(y x)) = y x]` has a program over `{p}` with at most `testSize G m s` entries and
depth `ℓ + 3`: for each constraint `i`, the OR over `(a, b, c) ∈ G³` of the AND of the three
output bits `[inv(y)_{W i r} = ·]` and of the literal `[y_i = a b c]`, then the AND over `i`. -/
theorem hasAC_test {p s ℓ N : ℕ} (I : Inverter p G n m s ℓ) (W : Fin m → Fin 3 → Fin n)
    {y : (Fin N → Bool) → Fin m → G} (σ : LitSubst (Fin m × G) (Fin N))
    (hσ : ∀ x, σ.apply x = bitsOf (oneHot (y x))) :
    HasAC {p} (fun x => decide (hostMap W (I.inv (y x)) = y x)) (testSize G m s) (ℓ + 3) := by
  have hbit : ∀ v h, HasAC {p} (fun x => decide (I.inv (y x) v = h)) s ℓ := fun v h => by
    have := (I.hasAC v h).litSubst σ
    have he : I.bit v h ∘ σ.apply = fun x => decide (I.inv (y x) v = h) := by
      funext x
      rw [Function.comp_apply, hσ, I.bit_oneHot]
    rwa [he] at this
  have hlit : ∀ i e, HasAC {p} (fun x => decide (y x i = e)) 1 0 := fun i e => by
    have := (HasAC.var {p} (i, e)).litSubst σ
    have he : (fun b : Fin m × G → Bool => b (i, e)) ∘ σ.apply =
        fun x => decide (y x i = e) := by
      funext x
      simp [hσ, bitsOf]
    rwa [he] at this
  set L : List (G × G × G) := (univ : Finset (G × G × G)).toList with hL
  set inner : Fin m → G × G × G → List ((Fin N → Bool) → Bool) := fun i abc =>
    [fun x => decide (I.inv (y x) (W i 0) = abc.1),
      fun x => decide (I.inv (y x) (W i 1) = abc.2.1),
      fun x => decide (I.inv (y x) (W i 2) = abc.2.2),
      fun x => decide (y x i = abc.1 * abc.2.1 * abc.2.2)] with hinner
  have h4 : ∀ i abc, HasAC {p} (fun x => (inner i abc).all fun F => F x) (4 * s + 1)
      (ℓ + 1) := by
    intro i abc
    have hs : 1 ≤ s := hasAC_one_le (I.hasAC (W i 0) 1)
    have := HasAC.all (Fs := inner i abc) (s := s) (h := ℓ) fun F hF => by
      simp only [hinner, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl
      · exact hbit _ _
      · exact hbit _ _
      · exact hbit _ _
      · exact (hlit _ _).mono hs (Nat.zero_le _)
    simpa [hinner] using this
  have h3 : ∀ i, HasAC {p} (fun x => L.any fun abc => (inner i abc).all fun F => F x)
      (Fintype.card G ^ 3 * (4 * s + 1) + 1) (ℓ + 2) := by
    intro i
    have := hasAC_any_map L (F := fun abc x => (inner i abc).all fun F => F x) fun abc _ =>
      h4 i abc
    have hlen : L.length = Fintype.card G ^ 3 := by
      rw [hL, Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
      ring
    rwa [hlen] at this
  have h2 := hasAC_all_map (List.finRange m)
    (F := fun i x => L.any fun abc => (inner i abc).all fun F => F x) fun i _ => h3 i
  rw [List.length_finRange] at h2
  have he : (fun x => (List.finRange m).all fun i => L.any fun abc =>
      (inner i abc).all fun F => F x) = fun x => decide (hostMap W (I.inv (y x)) = y x) := by
    funext x
    rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true, funext_iff]
    simp only [List.mem_finRange, true_implies, List.any_eq_true, hL, Finset.mem_toList,
      Finset.mem_univ, true_and, hinner, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_iff, hostMap_apply, Prod.exists]
    refine forall_congr' fun i => ⟨?_, fun h => ⟨_, _, _, rfl, rfl, rfl, h.symm⟩⟩
    rintro ⟨a, b, c, ha, hb, hc, hy⟩
    rw [ha, hb, hc, hy]
  rw [he] at h2
  exact h2

end Setting

/-! ## (IV) Gauges and the projected point -/

section Gauge

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {n m q N : ℕ}

/-- **A gauge at the constraint `j`** on `N` bits, with seeds in the finite nonempty set `S`: for
every bit string `x`, the points `z s x ∈ G^n` hit every point of `G^n` equally often as `s`
ranges over `S`; for a fixed seed, every coordinate `i ≠ j` of `F_H(z s x)` is constant or
depends on a single bit of `x`; and `F_H(z s x)_j = λ(s) g^{−X(x)} ρ(s)` with `g^a = ι a` and
`X(x) = ones x`. -/
structure Gauge (ι : Multiplicative (ZMod q) →* G) (W : Fin m → Fin 3 → Fin n) (j : Fin m)
    (N : ℕ) (S : Type) [Fintype S] where
  /-- The re-randomised point. -/
  z : S → (Fin N → Bool) → Fin n → G
  /-- The left factor at `j`. -/
  lam : S → G
  /-- The right factor at `j`. -/
  rho : S → G
  /-- There is a seed. -/
  nonempty : Nonempty S
  /-- Uniformity: every point of `G^n` has as many seeds as any other. -/
  uniform : ∀ x w w', (univ.filter fun s => z s x = w).card =
    (univ.filter fun s => z s x = w').card
  /-- Outside `j`, every output is constant or depends on a single bit. -/
  off_root : ∀ s i, i ≠ j → DependsOnOne fun x => hostMap W (z s x) i
  /-- At `j`, the output is `λ g^{−X} ρ`. -/
  root : ∀ s x, hostMap W (z s x) j =
    lam s * ι (Multiplicative.ofAdd (-((ones x : ℕ) : ZMod q))) * rho s

namespace Gauge

variable {ι : Multiplicative (ZMod q) →* G} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {S : Type}
  [Fintype S] (Z : Gauge ι W j N S)

/-- The projected point `y_s(x)`: `F_H(z s x)` with the coordinate `j` replaced by
`λ(s) ρ(s)`, its value at `X ≡ 0`. -/
def point (s : S) (x : Fin N → Bool) : Fin m → G :=
  Function.update (hostMap W (Z.z s x)) j (Z.lam s * Z.rho s)

omit [Fintype G] in
/-- If `q ∣ X(x)`, the projected point is the image of `z s x`. -/
theorem point_of_dvd {s : S} {x : Fin N → Bool} (hx : q ∣ ones x) :
    Z.point s x = hostMap W (Z.z s x) := by
  funext i
  by_cases hi : i = j
  · subst hi
    rw [point, Function.update_self, Z.root, (ZMod.natCast_eq_zero_iff _ _).2 hx, neg_zero,
      ofAdd_zero, map_one, mul_one]
  · rw [point, Function.update_of_ne hi]

omit [Fintype G] in
/-- If `q ∤ X(x)` and `ι` is injective, the projected point agrees with the image of `z s x`
outside `j` and differs from it at `j`. -/
theorem point_of_not_dvd (hι : Function.Injective ι) {s : S} {x : Fin N → Bool}
    (hx : ¬ q ∣ ones x) : (∀ i, i ≠ j → Z.point s x i = hostMap W (Z.z s x) i) ∧
      Z.point s x j ≠ hostMap W (Z.z s x) j := by
  refine ⟨fun i hi => by rw [point, Function.update_of_ne hi], fun h => hx ?_⟩
  rw [point, Function.update_self, Z.root] at h
  have h1 : ι (Multiplicative.ofAdd (-((ones x : ℕ) : ZMod q))) = 1 := by
    have := congrArg (fun g => (Z.lam s)⁻¹ * g * (Z.rho s)⁻¹) h
    simpa [mul_assoc] using this.symm
  have h2 := hι (h1.trans (map_one ι).symm)
  rw [ofAdd_eq_one, neg_eq_zero] at h2
  exact (ZMod.natCast_eq_zero_iff _ _).1 h2

/-- **False acceptances are quasi-collisions.** If `q ∤ X(x)` and `F_H(z') = y_s(x)`, then
`z s x` is a quasi-collision point at `j`, with partner `z'`. -/
theorem z_mem_quasiColl (hι : Function.Injective ι) {s : S} {x : Fin N → Bool}
    (hx : ¬ q ∣ ones x) {z' : Fin n → G} (hz' : hostMap W z' = Z.point s x) :
    Z.z s x ∈ quasiColl W j := by
  obtain ⟨h1, h2⟩ := Z.point_of_not_dvd hι hx
  exact mem_filter.2 ⟨mem_univ _, z', fun i hi => (congrFun hz' i).trans (h1 i hi),
    fun h => h2 ((congrFun hz' j).symm.trans h)⟩

/-- **The projected point is a literal projection**: for a fixed seed, every one-hot bit of
`y_s(x)` is a literal of `x` or a constant. -/
theorem exists_litSubst (s : S) :
    ∃ σ : LitSubst (Fin m × G) (Fin N), ∀ x, σ.apply x = bitsOf (oneHot (Z.point s x)) := by
  have : ∀ a : Fin m × G, ∃ L : Literal (Fin N), ∀ x,
      L.eval x = bitsOf (oneHot (Z.point s x)) a := by
    rintro ⟨i, g⟩
    have hd : DependsOnOne fun x => Z.point s x i := by
      by_cases hi : i = j
      · subst hi
        exact Or.inl fun x x' => by simp [point]
      · have he : (fun x => Z.point s x i) = fun x => hostMap W (Z.z s x) i := by
          funext x
          rw [point, Function.update_of_ne hi]
        rw [he]
        exact Z.off_root s i hi
    obtain ⟨L, hL⟩ := (hd.comp fun g' => decide (g' = g)).exists_literal
    exact ⟨L, fun x => by rw [hL]; simp [bitsOf]⟩
  choose σ hσ using this
  exact ⟨σ, fun x => funext fun a => hσ a x⟩

variable {p s ℓ : ℕ}

/-- The test with seed `σ`: does the inverter invert the projected point? -/
def test (I : Inverter p G n m s ℓ) (σ : S) (x : Fin N → Bool) : Bool :=
  decide (hostMap W (I.inv (Z.point σ x)) = Z.point σ x)

/-- The OR of the tests with the seeds `ss 0, …, ss (t − 1)`. -/
def orTest (I : Inverter p G n m s ℓ) {t : ℕ} (ss : Fin t → S) (x : Fin N → Bool) : Bool :=
  (List.finRange t).any fun k => Z.test I (ss k) x

/-! ## (V) Averaging -/

/-- **Uniformity, counted**: `|{s | P(z s x)}| · |G|^n = |{w | P w}| · |S|`. -/
theorem card_filter_z (x : Fin N → Bool) (P : (Fin n → G) → Prop) [DecidablePred P] :
    ((univ.filter fun σ => P (Z.z σ x)).card : ℝ) * (Fintype.card G : ℝ) ^ n =
      ((univ.filter P).card : ℝ) * Fintype.card S := by
  set c := (univ.filter fun σ => Z.z σ x = fun _ => 1).card
  have hfib : ∀ w, (univ.filter fun σ => Z.z σ x = w).card = c := fun w => Z.uniform x w _
  have h1 : (univ.filter fun σ => P (Z.z σ x)).card = (univ.filter P).card * c := by
    rw [card_eq_sum_card_fiberwise (f := fun σ => Z.z σ x) (t := univ.filter P)
      fun σ hσ => by simpa using hσ]
    rw [sum_congr rfl fun w hw => ?_, sum_const, smul_eq_mul]
    rw [← hfib w, filter_filter]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact (mem_filter.1 hw).2
  have h2 : Fintype.card S = Fintype.card G ^ n * c := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun σ => Z.z σ x) (t := univ)
      fun _ _ => mem_univ _]
    rw [sum_congr rfl fun w _ => hfib w, sum_const, smul_eq_mul, card_univ, Fintype.card_fun,
      Fintype.card_fin]
  rw [h1, h2]
  push_cast
  ring

/-- **Success on `X ≡ 0`.** If `q ∣ X(x)`, at least `β |S|` seeds pass the test. -/
theorem le_card_test {I : Inverter p G n m s ℓ} {β : ℝ} (hβ : Succeeds W I β)
    {x : Fin N → Bool} (hx : q ∣ ones x) :
    β * Fintype.card S ≤ ((univ.filter fun σ => Z.test I σ x = true).card : ℝ) := by
  have he : (univ.filter fun σ => Z.test I σ x = true) =
      univ.filter fun σ => hostMap W (I.inv (hostMap W (Z.z σ x))) = hostMap W (Z.z σ x) := by
    ext σ
    simp [test, Z.point_of_dvd hx]
  have hc := Z.card_filter_z x fun w => hostMap W (I.inv (hostMap W w)) = hostMap W w
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) ^ n := by positivity
  rw [he]
  refine le_of_mul_le_mul_right ?_ hG
  rw [hc]
  calc β * Fintype.card S * (Fintype.card G : ℝ) ^ n
      = β * (Fintype.card G : ℝ) ^ n * Fintype.card S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _)

/-- **Rare false acceptances.** If `q ∤ X(x)`, under Proposition P at `j`, at most `θ |S|` seeds
pass the test. -/
theorem card_test_le (hι : Function.Injective ι) {I : Inverter p G n m s ℓ} {θ : ℝ}
    (hθ : PropositionP G W j θ) {x : Fin N → Bool} (hx : ¬ q ∣ ones x) :
    ((univ.filter fun σ => Z.test I σ x = true).card : ℝ) ≤ θ * Fintype.card S := by
  have hsub : (univ.filter fun σ => Z.test I σ x = true) ⊆
      univ.filter fun σ => Z.z σ x ∈ quasiColl W j := by
    intro σ hσ
    simp only [test, mem_filter, mem_univ, true_and, decide_eq_true_eq] at hσ ⊢
    exact Z.z_mem_quasiColl hι hx hσ
  have hc := Z.card_filter_z x fun w => w ∈ quasiColl W j
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) ^ n := by positivity
  refine (Nat.cast_le.2 (card_le_card hsub)).trans (le_of_mul_le_mul_right ?_ hG)
  have hq : (univ.filter fun w => w ∈ quasiColl W j) = quasiColl (G := G) W j := by
    ext w
    simp
  rw [hc, hq]
  calc ((quasiColl W j).card : ℝ) * Fintype.card S
      ≤ θ * (Fintype.card G : ℝ) ^ n * Fintype.card S :=
        mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)
    _ = _ := by ring

/-- If `q ∣ X(x)`, at most `((1 − β) |S|)^t` seed vectors make the OR of `t` tests fail. -/
theorem card_orTest_false {I : Inverter p G n m s ℓ} {β : ℝ} (hβ : Succeeds W I β)
    {x : Fin N → Bool} (hx : q ∣ ones x) (t : ℕ) :
    ((univ.filter fun ss : Fin t → S => Z.orTest I ss x = false).card : ℝ) ≤
      ((1 - β) * Fintype.card S) ^ t := by
  set A := univ.filter fun σ => Z.test I σ x = false with hAdef
  have he : (univ.filter fun ss : Fin t → S => Z.orTest I ss x = false) =
      Fintype.piFinset fun _ => A := by
    ext ss
    simp [orTest, hAdef, Fintype.mem_piFinset]
  have hA : (A.card : ℝ) ≤ (1 - β) * Fintype.card S := by
    have h := Z.le_card_test hβ hx
    have hsum := card_filter_add_card_filter_not (s := univ)
      (fun σ => Z.test I σ x = true)
    have hA' : (univ.filter fun σ => ¬ Z.test I σ x = true) = A := by
      ext σ
      simp [hAdef]
    rw [hA', card_univ] at hsum
    have : (A.card : ℝ) = Fintype.card S -
        ((univ.filter fun σ => Z.test I σ x = true).card : ℝ) := by
      rw [← hsum]
      push_cast
      ring
    rw [this]
    linarith
  rw [he, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hA t

/-- If `q ∤ X(x)`, under Proposition P at `j`, at most `t θ |S|^t` seed vectors make the OR of
`t` tests accept (union bound over the copies). -/
theorem card_orTest_true (hι : Function.Injective ι) {I : Inverter p G n m s ℓ} {θ : ℝ}
    (hθ : PropositionP G W j θ) {x : Fin N → Bool} (hx : ¬ q ∣ ones x) (t : ℕ) :
    ((univ.filter fun ss : Fin t → S => Z.orTest I ss x = true).card : ℝ) ≤
      t * θ * (Fintype.card S : ℝ) ^ t := by
  classical
  set A := univ.filter fun σ => Z.test I σ x = true with hAdef
  have hA : (A.card : ℝ) ≤ θ * Fintype.card S := Z.card_test_le hι hθ hx
  have hsub : (univ.filter fun ss : Fin t → S => Z.orTest I ss x = true) ⊆
      univ.biUnion fun k => Fintype.piFinset fun k' => if k' = k then A else univ := by
    intro ss hss
    simp only [orTest, mem_filter, mem_univ, true_and, List.any_eq_true, List.mem_finRange,
      true_and] at hss
    obtain ⟨k, hk⟩ := hss
    refine mem_biUnion.2 ⟨k, mem_univ _, Fintype.mem_piFinset.2 fun k' => ?_⟩
    split_ifs with h
    · subst h
      simp [hAdef, hk]
    · exact mem_univ _
  have hk : ∀ k : Fin t, (((Fintype.piFinset fun k' => if k' = k then A else univ).card : ℕ) :
      ℝ) ≤ θ * (Fintype.card S : ℝ) ^ t := by
    intro k
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc ∏ k', (((if k' = k then A else univ).card : ℕ) : ℝ)
        ≤ ∏ k' : Fin t, ((if k' = k then θ else 1) * (Fintype.card S : ℝ)) := by
          refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k' _ => ?_
          split_ifs with h
          · exact hA
          · simp
      _ = θ * (Fintype.card S : ℝ) ^ t := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
          simp
  calc ((univ.filter fun ss : Fin t → S => Z.orTest I ss x = true).card : ℝ)
      ≤ ((univ.biUnion fun k => Fintype.piFinset fun k' => if k' = k then A else univ).card :
        ℝ) := Nat.cast_le.2 (card_le_card hsub)
    _ ≤ ∑ k : Fin t, (((Fintype.piFinset fun k' => if k' = k then A else univ).card : ℕ) :
        ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _k : Fin t, θ * (Fintype.card S : ℝ) ^ t := sum_le_sum fun k _ => hk k
    _ = t * θ * (Fintype.card S : ℝ) ^ t := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- **Total error, summed over the seed vectors**: at most `2^N ((1 − β)^t + t θ) |S|^t`
pairs `(seed vector, x)` on which the OR of the tests differs from `[X ≡ 0 mod q]`. -/
theorem sum_err_le (hι : Function.Injective ι) {I : Inverter p G n m s ℓ} {β θ : ℝ}
    (hβ : Succeeds W I β) (hθ : PropositionP G W j θ) (t : ℕ) :
    ∑ ss : Fin t → S, ((univ.filter fun x => Z.orTest I ss x ≠ modFn q N x).card : ℝ) ≤
      2 ^ N * ((1 - β) ^ t + t * θ) * (Fintype.card S : ℝ) ^ t := by
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) ^ n := by positivity
  have hβ1 : β ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hG
    refine hβ.trans ?_
    have h1 := card_le_univ
      (univ.filter fun z : Fin n → G => hostMap W (I.inv (hostMap W z)) = hostMap W z)
    rw [Fintype.card_fun, Fintype.card_fin] at h1
    rw [one_mul]
    exact_mod_cast h1
  have hθ0 : 0 ≤ θ := by
    refine le_of_mul_le_mul_right ?_ hG
    rw [zero_mul]
    exact (Nat.cast_nonneg _).trans hθ
  have hS0 : (0 : ℝ) ≤ (Fintype.card S : ℝ) ^ t := by positivity
  have hx : ∀ x : Fin N → Bool,
      ((univ.filter fun ss : Fin t → S => Z.orTest I ss x ≠ modFn q N x).card : ℝ) ≤
        ((1 - β) ^ t + t * θ) * (Fintype.card S : ℝ) ^ t := by
    intro x
    by_cases hq : q ∣ ones x
    · have hm : modFn q N x = true := by
        rw [modFn_eq, decide_eq_true_iff]
        exact Nat.mod_eq_zero_of_dvd hq
      have he : (univ.filter fun ss : Fin t → S => Z.orTest I ss x ≠ modFn q N x) =
          univ.filter fun ss => Z.orTest I ss x = false := by
        ext ss
        simp [hm]
      rw [he]
      calc _ ≤ ((1 - β) * Fintype.card S) ^ t := Z.card_orTest_false hβ hq t
        _ = (1 - β) ^ t * (Fintype.card S : ℝ) ^ t := mul_pow _ _ _
        _ ≤ _ := by
          have : 0 ≤ (t : ℝ) * θ * (Fintype.card S : ℝ) ^ t := by positivity
          nlinarith
    · have hm : modFn q N x = false := by
        rw [modFn_eq, decide_eq_false_iff_not]
        exact fun h => hq (Nat.dvd_of_mod_eq_zero h)
      have he : (univ.filter fun ss : Fin t → S => Z.orTest I ss x ≠ modFn q N x) =
          univ.filter fun ss => Z.orTest I ss x = true := by
        ext ss
        simp [hm]
      rw [he]
      calc _ ≤ t * θ * (Fintype.card S : ℝ) ^ t := Z.card_orTest_true hι hθ hq t
        _ ≤ _ := by
          have : 0 ≤ (1 - β) ^ t * (Fintype.card S : ℝ) ^ t :=
            mul_nonneg (pow_nonneg (by linarith) _) hS0
          nlinarith
  have hswap : ∑ ss : Fin t → S,
      ((univ.filter fun x => Z.orTest I ss x ≠ modFn q N x).card : ℝ) =
      ∑ x : Fin N → Bool,
        ((univ.filter fun ss : Fin t → S => Z.orTest I ss x ≠ modFn q N x).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact sum_comm
  rw [hswap]
  calc _ ≤ ∑ _x : Fin N → Bool, ((1 - β) ^ t + t * θ) * (Fintype.card S : ℝ) ^ t :=
        sum_le_sum fun x _ => hx x
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

/-- **Fixing the seeds by averaging**: some seed vector makes the OR of `t` tests differ from
`[X ≡ 0 mod q]` on at most `2^N ((1 − β)^t + t θ)` inputs. -/
theorem exists_seeds (hι : Function.Injective ι) {I : Inverter p G n m s ℓ} {β θ : ℝ}
    (hβ : Succeeds W I β) (hθ : PropositionP G W j θ) (t : ℕ) :
    ∃ ss : Fin t → S, ((univ.filter fun x => Z.orTest I ss x ≠ modFn q N x).card : ℝ) ≤
      2 ^ N * ((1 - β) ^ t + t * θ) := by
  have := Z.nonempty
  obtain ⟨ss, -, hss⟩ := exists_le_of_sum_le (s := univ) univ_nonempty
    (f := fun ss : Fin t → S =>
      ((univ.filter fun x => Z.orTest I ss x ≠ modFn q N x).card : ℝ))
    (g := fun _ => 2 ^ N * ((1 - β) ^ t + t * θ)) (by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith [Z.sum_err_le hι hβ hθ t])
  exact ⟨ss, hss⟩

/-- **The OR program**: for fixed seeds, the OR of `t` tests has at most
`t · testSize G m s + 1` entries and depth `ℓ + 4`. -/
theorem hasAC_orTest (I : Inverter p G n m s ℓ) {t : ℕ} (ss : Fin t → S) :
    HasAC {p} (Z.orTest I ss) (t * testSize G m s + 1) (ℓ + 4) := by
  have h := hasAC_any_map (List.finRange t) (F := fun k => Z.test I (ss k)) fun k _ => by
    obtain ⟨σ, hσ⟩ := Z.exists_litSubst (ss k)
    exact hasAC_test I W σ hσ
  rwa [List.length_finRange] at h

end Gauge

/-! ## (VI) The abstract rung -/

/-- **Inversion rung AC⁰[p] through a gauge** (VI). Under `SmolenskyApprox`, for primes `p ≠ q`
and every depth `ℓ` there are `ε > 0` and `N₀` such that, for every finite group `G`, every
injective `ι : ZMod q → G`, every host `W` with a gauge at a constraint `j` on `N ≥ N₀` bits,
every AC⁰[p] inverter of `F_H` whose one-hot output bits have depth-`ℓ` programs with `s`
entries and which succeeds with probability `β`, every `θ` for which Proposition P holds at `j`,
and every `t` with `(1 − β)^t + t θ ≤ 1/(4q)`,
`exp(N^ε) ≤ t (m (|G|^3 (4 s + 1) + 1) + 1) + 1`. -/
theorem rung_inversion_of_gauge (hS : SmolenskyApprox) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ℓ : ℕ) :
    ∃ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G]
      (ι : Multiplicative (ZMod q) →* G), Function.Injective ι → ∀ {n m N : ℕ}
      (W : Fin m → Fin 3 → Fin n) (j : Fin m) {S : Type} [Fintype S], Gauge ι W j N S →
      N₀ ≤ N → ∀ {s : ℕ} (I : Inverter p G n m s ℓ) (β θ : ℝ) (t : ℕ), Succeeds W I β →
        PropositionP G W j θ → (1 - β) ^ t + t * θ ≤ 1 / (4 * q) →
          Real.exp ((N : ℝ) ^ ε) ≤ (t * testSize G m s + 1 : ℕ) := by
  obtain ⟨ε, hε, N₀, H⟩ := hS p q hp hq hpq (ℓ + 4)
  refine ⟨ε, hε, N₀, fun ι hι n m N W j S _ Z hN s I β θ t hβ hθ hc => ?_⟩
  obtain ⟨ss, hss⟩ := Z.exists_seeds hι hβ hθ t
  refine H N hN (Z.orTest I ss) _ (Z.hasAC_orTest I ss) ?_
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq.pos
  have h : (4 * q * (univ.filter fun x => Z.orTest I ss x ≠ modFn q N x).card : ℝ) ≤
      2 ^ N := by
    calc (4 * q * (univ.filter fun x => Z.orTest I ss x ≠ modFn q N x).card : ℝ)
        ≤ 4 * q * (2 ^ N * ((1 - β) ^ t + t * θ)) := by gcongr
      _ ≤ 4 * q * (2 ^ N * (1 / (4 * q))) := by gcongr
      _ = 2 ^ N := by field_simp
  exact_mod_cast h

end Gauge

/-! ## (VII) Block parameters -/

section Block

variable {G : Type} [Group G]

/-- **The gauge table.** The parameters `(λ, ρ)` of the variable at position `r'` of a block,
given the parameters `P` of the variable at position `r` (the parent) and the fresh values
`a r''` at the positions. Row `r = 0` (parent at position `1` of the paper): `λ_b = ρ_v⁻¹`,
`ρ_b = a 1`, `λ_c = ρ_b⁻¹`, `ρ_c = a 2`. Row `r = 1`: `λ_a = a 0`, `ρ_a = λ_v⁻¹`,
`λ_c = ρ_v⁻¹`, `ρ_c = a 2`. Row `r = 2`: `λ_b = a 1`, `ρ_b = λ_v⁻¹`, `λ_a = a 0`,
`ρ_a = λ_b⁻¹`. On the diagonal, `P`. -/
def blockParam (r : Fin 3) (P : G × G) (a : Fin 3 → G) (r' : Fin 3) : G × G :=
  ![![P, (P.2⁻¹, a 1), ((a 1)⁻¹, a 2)],
    ![(a 0, P.1⁻¹), P, (P.2⁻¹, a 2)],
    ![(a 0, (a 1)⁻¹), (a 1, P.1⁻¹), P]] r r'

/-- On the diagonal, the table returns the parent's parameters. -/
theorem blockParam_self (r : Fin 3) (P : G × G) (a : Fin 3 → G) :
    blockParam r P a r = P := by
  fin_cases r <;> rfl

/-- **The gauge conditions** of a block `(a, b, c)`: `ρ_a λ_b = 1` and `ρ_b λ_c = 1`. -/
theorem blockParam_gauge (r : Fin 3) (P : G × G) (a : Fin 3 → G) :
    (blockParam r P a 0).2 * (blockParam r P a 1).1 = 1 ∧
      (blockParam r P a 1).2 * (blockParam r P a 2).1 = 1 := by
  fin_cases r <;> simp [blockParam]

/-- The parameters of a block read the fresh values only at the two positions other than `r`. -/
theorem blockParam_congr {r : Fin 3} {P : G × G} {a a' : Fin 3 → G}
    (h : ∀ r', r' ≠ r → a r' = a' r') : blockParam r P a = blockParam r P a' := by
  funext r'
  fin_cases r
  · have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    fin_cases r' <;> simp [blockParam, h1, h2]
  · have h0 := h 0 (by decide)
    have h2 := h 2 (by decide)
    fin_cases r' <;> simp [blockParam, h0, h2]
  · have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    fin_cases r' <;> simp [blockParam, h0, h1]

/-- **The fresh values are recovered** from the values `λ u ρ` at the two positions other than
`r`, for any middle factors `u`. -/
theorem blockParam_inj {r : Fin 3} {P : G × G} {a a' u : Fin 3 → G}
    (h : ∀ r', r' ≠ r → (blockParam r P a r').1 * u r' * (blockParam r P a r').2 =
      (blockParam r P a' r').1 * u r' * (blockParam r P a' r').2) :
    ∀ r', r' ≠ r → a r' = a' r' := by
  fin_cases r
  · have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    simp [blockParam] at h1 h2
    rw [h1] at h2
    simp at h2
    intro r' hr'
    fin_cases r'
    · exact absurd rfl hr'
    · exact h1
    · exact h2
  · have h0 := h 0 (by decide)
    have h2 := h 2 (by decide)
    simp [blockParam] at h0 h2
    intro r' hr'
    fin_cases r'
    · exact h0
    · exact absurd rfl hr'
    · exact h2
  · have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    simp [blockParam] at h0 h1
    rw [h1] at h0
    simp at h0
    intro r' hr'
    fin_cases r'
    · exact h0
    · exact h1
    · exact absurd rfl hr'

/-- **The gauge identity**: if `ρ_a λ_b = ρ_b λ_c = 1`, then
`(λ_a g^{s_a} ρ_a)(λ_b g^{s_b} ρ_b)(λ_c g^{s_c} ρ_c) = λ_a g^{s_a + s_b + s_c} ρ_c`. -/
theorem gauge_mul {q : ℕ} (ι : Multiplicative (ZMod q) →* G) (P₀ P₁ P₂ : G × G)
    (u₀ u₁ u₂ : ZMod q) (h₀₁ : P₀.2 * P₁.1 = 1) (h₁₂ : P₁.2 * P₂.1 = 1) :
    P₀.1 * ι (Multiplicative.ofAdd u₀) * P₀.2 * (P₁.1 * ι (Multiplicative.ofAdd u₁) * P₁.2) *
      (P₂.1 * ι (Multiplicative.ofAdd u₂) * P₂.2) =
      P₀.1 * ι (Multiplicative.ofAdd (u₀ + u₁ + u₂)) * P₂.2 := by
  obtain ⟨l₀, r₀⟩ := P₀
  obtain ⟨l₁, r₁⟩ := P₁
  obtain ⟨l₂, r₂⟩ := P₂
  simp only at h₀₁ h₁₂ ⊢
  rw [eq_inv_of_mul_eq_one_right h₀₁, eq_inv_of_mul_eq_one_right h₁₂, ofAdd_add, ofAdd_add,
    map_mul, map_mul]
  group

end Block

/-! ## (VIII) The gauge on a ternary tree -/

section TreeGauge

variable {G : Type} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*}
  {d : ℕ}

/-- The position of `v` in the scope of `c` (`0` if `v` is not in it). -/
noncomputable def pos (W : Fin m → Fin 3 → Fin n) (c : Fin m) (v : Fin n) : Fin 3 :=
  if h : ∃ r, W c r = v then h.choose else 0

omit [Group G] in
/-- With an injective scope, `pos` finds the position of a variable. -/
theorem pos_eq {c : Fin m} (hinj : Function.Injective (W c)) (r : Fin 3) :
    pos W c (W c r) = r := by
  have h : ∃ r', W c r' = W c r := ⟨r, rfl⟩
  rw [pos, dite_eq_left h]
  exact hinj h.choose_spec

/-- **The parameters `(λ, ρ)` of the tree variable `var i p`**, from the fresh values `w` and
`e`, by recursion on the path: the root block `j` has `λ_{u₁} = e`, `ρ_{u₁} = w_{u₁}`,
`λ_{u₂} = ρ_{u₁}⁻¹`, `ρ_{u₂} = w_{u₂}`, `λ_{u₃} = ρ_{u₂}⁻¹`, `ρ_{u₃} = w_{u₃}`; a child takes
its parameters from the table `blockParam` of its parent's child block. -/
noncomputable def param (T : TernaryTree W j κ d) (w : Fin n → G) (e : G) (i : Fin 3) :
    List (κ × Bool) → G × G
  | [] => blockParam 0 (e, w (W j 0)) (w ∘ W j) i
  | (k, c) :: p => blockParam (pos W (T.con i p k) (T.var i p)) (param T w e i p)
      (w ∘ W (T.con i p k)) (pos W (T.con i p k) (T.var i ((k, c) :: p)))

open Classical in
/-- The parameters of any variable: those of `param` on the tree variables of level `≤ d + 1`,
`(w_v, 1)` elsewhere. -/
noncomputable def varParam (T : TernaryTree W j κ d) (w : Fin n → G) (e : G) (v : Fin n) :
    G × G :=
  if h : ∃ ip : Fin 3 × List (κ × Bool), ip.2.length ≤ d ∧ T.var ip.1 ip.2 = v then
    param T w e h.choose.1 h.choose.2 else (w v, 1)

/-- On a tree variable of level `≤ d + 1`, `varParam` is `param`. -/
theorem varParam_var (T : TernaryTree W j κ d) (w : Fin n → G) (e : G) {i : Fin 3}
    {p : List (κ × Bool)} (hp : p.length ≤ d) :
    varParam T w e (T.var i p) = param T w e i p := by
  have h : ∃ ip : Fin 3 × List (κ × Bool), ip.2.length ≤ d ∧ T.var ip.1 ip.2 = T.var i p :=
    ⟨(i, p), hp, rfl⟩
  rw [varParam, dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have h3 := T.var_inj _ _ _ _ h1 hp h2
  rw [show h.choose = (i, p) from Prod.ext h3.1 h3.2]

/-- Off the tree, `varParam` is `(w_v, 1)`. -/
theorem varParam_of_not (T : TernaryTree W j κ d) (w : Fin n → G) (e : G) {v : Fin n}
    (hv : ∀ i p, p.length ≤ d → T.var i p ≠ v) : varParam T w e v = (w v, 1) := by
  rw [varParam, dite_eq_right]
  rintro ⟨⟨i, p⟩, hp, h⟩
  exact hv i p hp h

/-- The signed exponents `s_v(x) = ∑_{σ : x σ} z^σ_v`: `(−1)^{|p| + 1}` times the number of
chosen indices `σ` with `x σ` at the tree variable `var i p`, `0` off the tree. -/
noncomputable def expo (T : TernaryTree W j κ d) (q : ℕ) (x : Fin (3 * 2 ^ d) → Bool) :
    Fin n → ZMod q :=
  selSum (fun σ => T.z q (TernaryTree.index d σ)) x

/-- **The gauged point** `z_v = λ_v g^{s_v(x)} ρ_v`, for the seed `(w, e)`. -/
noncomputable def gaugeZ (T : TernaryTree W j κ d) {q : ℕ} (ι : Multiplicative (ZMod q) →* G)
    (se : (Fin n → G) × G) (x : Fin (3 * 2 ^ d) → Bool) : Fin n → G := fun v =>
  (varParam T se.1 se.2 v).1 * ι (Multiplicative.ofAdd (expo T q x v)) *
    (varParam T se.1 se.2 v).2

variable (T : TernaryTree W j κ d) {q : ℕ}

omit [Group G] in
/-- The block sums of the exponents: `(M s(x))_c = ∑_{σ : x σ} (M z^σ)_c`. -/
theorem mulVec_expo (x : Fin (3 * 2 ^ d) → Bool) (c : Fin m) :
    (incR (ZMod q) W *ᵥ expo T q x) c =
      ∑ σ, if x σ then (incR (ZMod q) W *ᵥ T.z q (TernaryTree.index d σ)) c else 0 := by
  rw [incR_mulVec_eq_sum]
  simp only [expo, selSum_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [incR_mulVec_eq_sum]
  · simp

omit [Group G] in
/-- At the root block, the exponents sum to `−X(x)`. -/
theorem mulVec_expo_self (x : Fin (3 * 2 ^ d) → Bool) :
    (incR (ZMod q) W *ᵥ expo T q x) j = -((ones x : ℕ) : ZMod q) := by
  rw [mulVec_expo]
  simp only [T.mulVec_z_self]
  rw [ones, ← Finset.sum_boole, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

omit [Group G] in
/-- Off `j`, `M z^σ` and `a^σ = e_j + M z^σ` agree. -/
theorem mulVec_z_eq_vec {c : Fin m} (hcj : c ≠ j) (σ : Fin 3 × (Fin d → Bool)) :
    (incR (ZMod q) W *ᵥ T.z q σ) c = T.vec q σ c := by
  simp [TernaryTree.vec, hcj]

omit [Group G] in
/-- At an internal block, the exponents sum to `0`. -/
theorem mulVec_expo_internal (x : Fin (3 * 2 ^ d) → Bool) {i : Fin 3} {p : List (κ × Bool)}
    (hp : p.length < d) (k : κ) : (incR (ZMod q) W *ᵥ expo T q x) (T.con i p k) = 0 := by
  rw [mulVec_expo]
  refine sum_eq_zero fun σ _ => ?_
  split_ifs
  · rw [mulVec_z_eq_vec T (T.con_ne _ _ _ hp.le)]
    by_contra h
    obtain ⟨p', k', -, hl, he⟩ := T.exists_of_vec_ne_zero h
    obtain ⟨-, rfl, -⟩ := T.con_inj _ _ _ _ _ _ hp.le hl.le he
    omega
  · rfl

/-- **A gauged block.** If the parameters at the positions of `c` follow the table from the
position `r₀`, then `F_H(z(x))_c = λ_0 g^{(M s(x))_c} ρ_2`. -/
theorem hostMap_gaugeZ (ι : Multiplicative (ZMod q) →* G) (se : (Fin n → G) × G)
    (x : Fin (3 * 2 ^ d) → Bool) {c : Fin m} {r₀ : Fin 3} {P : G × G}
    (hP : ∀ r, varParam T se.1 se.2 (W c r) = blockParam r₀ P (se.1 ∘ W c) r) :
    hostMap W (gaugeZ T ι se x) c = (blockParam r₀ P (se.1 ∘ W c) 0).1 *
      ι (Multiplicative.ofAdd ((incR (ZMod q) W *ᵥ expo T q x) c)) *
        (blockParam r₀ P (se.1 ∘ W c) 2).2 := by
  rw [hostMap_apply, gaugeZ, gaugeZ, gaugeZ, hP, hP, hP, incR_mulVec_eq_sum, Fin.sum_univ_three]
  exact gauge_mul ι _ _ _ _ _ _ (blockParam_gauge r₀ P _).1 (blockParam_gauge r₀ P _).2

/-- On the root block, the parameters follow the table from position `0`. -/
theorem varParam_root (w : Fin n → G) (e : G) (r : Fin 3) :
    varParam T w e (W j r) = blockParam 0 (e, w (W j 0)) (w ∘ W j) r := by
  rw [← T.var_nil, varParam_var T w e (Nat.zero_le _)]
  rfl

/-- **The root block**: `F_H(z(x))_j = e g^{−X(x)} w_{W j 2}`. -/
theorem hostMap_gaugeZ_root (ι : Multiplicative (ZMod q) →* G) (se : (Fin n → G) × G)
    (x : Fin (3 * 2 ^ d) → Bool) : hostMap W (gaugeZ T ι se x) j =
      se.2 * ι (Multiplicative.ofAdd (-((ones x : ℕ) : ZMod q))) * se.1 (W j 2) := by
  rw [hostMap_gaugeZ T ι se x (varParam_root T se.1 se.2), mulVec_expo_self, blockParam_self]
  rfl

omit [Group G] in
/-- The variables of an internal block: the parent and its two children. -/
theorem internal_pos {i : Fin 3} {p : List (κ × Bool)} (hp : p.length < d) (k : κ)
    (r : Fin 3) :
    W (T.con i p k) r = T.var i p ∨ ∃ b, W (T.con i p k) r = T.var i ((k, b) :: p) := by
  obtain ⟨rp, hrp⟩ := T.mem_con i p k hp.le
  obtain ⟨r0, hr0⟩ := T.mem_child i p k false hp
  obtain ⟨r1, hr1⟩ := T.mem_child i p k true hp
  have hl : ∀ b, ((k, b) :: p).length ≤ d := fun b => by simp; omega
  have h0 : rp ≠ r0 := fun h => by
    rw [h, hr0] at hrp
    have := congrArg List.length (T.var_inj _ _ _ _ (hl false) hp.le hrp).2
    simp at this
  have h1 : rp ≠ r1 := fun h => by
    rw [h, hr1] at hrp
    have := congrArg List.length (T.var_inj _ _ _ _ (hl true) hp.le hrp).2
    simp at this
  have h01 : r0 ≠ r1 := fun h => by
    rw [h, hr1] at hr0
    have := (T.var_inj _ _ _ _ (hl true) (hl false) hr0).2
    simp at this
  have : r = rp ∨ r = r0 ∨ r = r1 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl hrp
  · exact Or.inr ⟨false, hr0⟩
  · exact Or.inr ⟨true, hr1⟩

/-- On an internal block, the parameters follow the table from the parent's position. -/
theorem varParam_internal (w : Fin n → G) (e : G) {i : Fin 3} {p : List (κ × Bool)}
    (hp : p.length < d) (k : κ) (r : Fin 3) :
    varParam T w e (W (T.con i p k) r) = blockParam (pos W (T.con i p k) (T.var i p))
      (param T w e i p) (w ∘ W (T.con i p k)) r := by
  have hinj := T.inj i p k hp.le
  rcases internal_pos T hp k r with h | ⟨b, h⟩
  · have hl := hp.le
    rw [h, varParam_var T w e hl, ← h, pos_eq hinj, blockParam_self]
  · have hl : ((k, b) :: p).length ≤ d := by simp; omega
    rw [h, varParam_var T w e hl, param, ← h, pos_eq hinj]

/-- **Internal blocks do not depend on `x`.** -/
theorem hostMap_gaugeZ_internal (ι : Multiplicative (ZMod q) →* G) (se : (Fin n → G) × G)
    (x : Fin (3 * 2 ^ d) → Bool) {i : Fin 3} {p : List (κ × Bool)} (hp : p.length < d)
    (k : κ) :
    hostMap W (gaugeZ T ι se x) (T.con i p k) =
      (blockParam (pos W (T.con i p k) (T.var i p)) (param T se.1 se.2 i p)
        (se.1 ∘ W (T.con i p k)) 0).1 *
      (blockParam (pos W (T.con i p k) (T.var i p)) (param T se.1 se.2 i p)
        (se.1 ∘ W (T.con i p k)) 2).2 := by
  rw [hostMap_gaugeZ T ι se x (varParam_internal T se.1 se.2 hp k),
    mulVec_expo_internal T x hp k, ofAdd_zero, map_one, mul_one]

omit [Group G] in
/-- `s_v(x)` depends only on the bits `x σ` with `z^σ_v ≠ 0`. -/
theorem expo_congr {x x' : Fin (3 * 2 ^ d) → Bool} {v : Fin n}
    (h : ∀ σ, T.z q (TernaryTree.index d σ) v ≠ 0 → x σ = x' σ) :
    expo T q x v = expo T q x' v := by
  simp only [expo, selSum_apply]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hz : T.z q (TernaryTree.index d σ) v = 0
  · simp [hz]
  · rw [h σ hz]

/-- `F_H(z(x))_c` depends only on the bits `x σ` with `z^σ` nonzero on the scope of `c`. -/
theorem hostMap_gaugeZ_congr (ι : Multiplicative (ZMod q) →* G) (se : (Fin n → G) × G)
    {x x' : Fin (3 * 2 ^ d) → Bool} {c : Fin m}
    (h : ∀ r σ, T.z q (TernaryTree.index d σ) (W c r) ≠ 0 → x σ = x' σ) :
    hostMap W (gaugeZ T ι se x) c = hostMap W (gaugeZ T ι se x') c := by
  simp only [hostMap_apply, gaugeZ, expo_congr T (h _)]

omit [Group G] in
/-- Off `j` and off the internal blocks, a block on which some `z^σ` is nonzero is a leaf block
of `σ`. -/
theorem exists_leaf_of_z_ne_zero {c : Fin m} (hcj : c ≠ j)
    (hc : ∀ i p k, p.length < d → c ≠ T.con i p k) {r : Fin 3} {σ : Fin 3 × (Fin d → Bool)}
    (hz : T.z q σ (W c r) ≠ 0) :
    ∃ p k, Chosen σ.2 p ∧ p.length = d ∧ c = T.con σ.1 p k := by
  have : ∃ p, Chosen σ.2 p ∧ T.var σ.1 p = W c r := by
    by_contra hne
    push Not at hne
    exact hz (T.z_eq_zero hne)
  obtain ⟨p, hp, hv⟩ := this
  rcases T.only σ.1 p hp.length_le c r hv.symm with ⟨-, h1⟩ | ⟨k, b, p', rfl, h2⟩ | ⟨k, h3⟩
  · exact absurd h1 hcj
  · have := hp.length_le
    simp only [List.length_cons] at this
    exact absurd h2 (hc _ _ _ (by omega))
  · rcases lt_or_eq_of_le hp.length_le with hlt | heq
    · exact absurd h3 (hc _ _ _ hlt)
    · exact ⟨p, k, hp, heq, h3⟩

omit [Group G] in
/-- **A leaf block sees a single index**: off `j` and off the internal blocks, at most one `σ`
has `z^σ` nonzero on the scope of `c`. -/
theorem unique_of_not_internal {c : Fin m} (hcj : c ≠ j)
    (hc : ∀ i p k, p.length < d → c ≠ T.con i p k) {r r' : Fin 3} {σ τ : Fin (3 * 2 ^ d)}
    (hσ : T.z q (TernaryTree.index d σ) (W c r) ≠ 0)
    (hτ : T.z q (TernaryTree.index d τ) (W c r') ≠ 0) : σ = τ := by
  obtain ⟨p, k, hp, hl, h⟩ := exists_leaf_of_z_ne_zero T hcj hc hσ
  obtain ⟨p', k', hp', hl', h'⟩ := exists_leaf_of_z_ne_zero T hcj hc hτ
  obtain ⟨h1, rfl, -⟩ := T.con_inj _ _ _ _ _ _ hl.le hl'.le (h.symm.trans h')
  exact (TernaryTree.index d).injective (Prod.ext h1 (hp.eq_of_length hp' hl))

/-- **Outside `j`, every output of the gauged point is constant or depends on a single bit**:
internal blocks are constant, a leaf block depends on the bit of its index, the other blocks
are constant. -/
theorem dependsOnOne_gaugeZ (ι : Multiplicative (ZMod q) →* G) (se : (Fin n → G) × G)
    {c : Fin m} (hcj : c ≠ j) : DependsOnOne fun x => hostMap W (gaugeZ T ι se x) c := by
  by_cases hint : ∃ i p k, p.length < d ∧ c = T.con i p k
  · obtain ⟨i, p, k, hp, rfl⟩ := hint
    exact Or.inl fun x x' =>
      (hostMap_gaugeZ_internal T ι se x hp k).trans
        (hostMap_gaugeZ_internal T ι se x' hp k).symm
  · have hc : ∀ i p k, p.length < d → c ≠ T.con i p k := fun i p k hp h =>
      hint ⟨i, p, k, hp, h⟩
    by_cases hex : ∃ r σ, T.z q (TernaryTree.index d σ) (W c r) ≠ 0
    · obtain ⟨r₀, σ₀, h₀⟩ := hex
      refine Or.inr ⟨σ₀, fun x x' hx => hostMap_gaugeZ_congr T ι se fun r σ hσ => ?_⟩
      rw [unique_of_not_internal T hcj hc hσ h₀]
      exact hx
    · exact Or.inl fun x x' => hostMap_gaugeZ_congr T ι se fun r σ hσ => absurd ⟨r, σ, hσ⟩ hex

/-- One step of the uniformity proof: if two seeds `(w, e)`, `(w', e)` give the same point and
the parameters on the scope of `c` follow the table from the same `P` at `r₀`, then `w` and `w'`
agree at the two other positions of `c`. -/
theorem block_step (ι : Multiplicative (ZMod q) →* G) {w w' : Fin n → G} {e : G}
    {x : Fin (3 * 2 ^ d) → Bool} (H : ∀ v, gaugeZ T ι (w, e) x v = gaugeZ T ι (w', e) x v)
    {c : Fin m} {r₀ : Fin 3} {P : G × G}
    (hP : ∀ r, varParam T w e (W c r) = blockParam r₀ P (w ∘ W c) r)
    (hP' : ∀ r, varParam T w' e (W c r) = blockParam r₀ P (w' ∘ W c) r) :
    ∀ r, r ≠ r₀ → w (W c r) = w' (W c r) :=
  blockParam_inj (a := w ∘ W c) (a' := w' ∘ W c)
    (u := fun r => ι (Multiplicative.ofAdd (expo T q x (W c r)))) fun r _ => by
      have := H (W c r)
      simp only [gaugeZ] at this
      rw [hP, hP'] at this
      exact this

/-- **Uniformity of the gauge**: for every `e` and `x`, `w ↦ z(x)` is injective (by induction
down the tree, every fresh value is recovered from `z(x)` and the parameters above it). -/
theorem gaugeZ_injective (ι : Multiplicative (ZMod q) →* G) (e : G)
    (x : Fin (3 * 2 ^ d) → Bool) : Function.Injective fun w => gaugeZ T ι (w, e) x := by
  intro w w' hww
  have H : ∀ v, gaugeZ T ι (w, e) x v = gaugeZ T ι (w', e) x v := fun v => congrFun hww v
  have hroot0 : w (W j 0) = w' (W j 0) := by
    have := H (W j 0)
    simp only [gaugeZ, varParam_root, blockParam_self] at this
    exact mul_left_cancel this
  have hroot : ∀ r, r ≠ 0 → w (W j r) = w' (W j r) :=
    block_step T ι H (varParam_root T w e) fun r => by rw [varParam_root, hroot0]
  have key : ∀ p : List (κ × Bool), p.length ≤ d → ∀ i,
      param T w e i p = param T w' e i p ∧ w (T.var i p) = w' (T.var i p) := by
    intro p
    induction p with
    | nil =>
      intro _ i
      refine ⟨?_, ?_⟩
      · simp only [param]
        rw [blockParam_congr (a := w ∘ W j) (a' := w' ∘ W j) hroot, hroot0]
      · rw [T.var_nil]
        by_cases hi : i = 0
        · subst hi
          exact hroot0
        · exact hroot i hi
    | cons kb p ih =>
      obtain ⟨k, b⟩ := kb
      intro hl i
      have hp : p.length < d := by simp at hl; omega
      have hP := (ih hp.le i).1
      have hstep := block_step T ι H (varParam_internal T w e hp k)
        fun r => by rw [varParam_internal T w' e hp k, ← hP]
      refine ⟨?_, ?_⟩
      · simp only [param]
        rw [blockParam_congr (a := w ∘ W (T.con i p k)) (a' := w' ∘ W (T.con i p k)) hstep, hP]
      · obtain ⟨rb, hrb⟩ := T.mem_child i p k b hp
        obtain ⟨rp, hrp⟩ := T.mem_con i p k hp.le
        rw [← hrb]
        refine hstep rb fun h => ?_
        rw [← hrp, pos_eq (T.inj i p k hp.le)] at h
        rw [h, hrp] at hrb
        have := congrArg List.length (T.var_inj _ _ _ _ hp.le hl hrb).2
        simp at this
  funext v
  by_cases hv : ∃ i p, p.length ≤ d ∧ T.var i p = v
  · obtain ⟨i, p, hp, rfl⟩ := hv
    exact (key p hp i).2
  · push Not at hv
    have := H v
    simp only [gaugeZ, varParam_of_not T _ _ hv, mul_one] at this
    exact mul_right_cancel this

variable [Fintype G] [DecidableEq G]

/-- **Exact uniformity**: for every `x`, every point of `G^n` is `z(x)` for exactly `|G|`
seeds `(w, e)`. -/
theorem card_gaugeZ (ι : Multiplicative (ZMod q) →* G) (x : Fin (3 * 2 ^ d) → Bool)
    (target : Fin n → G) :
    (univ.filter fun se : (Fin n → G) × G => gaugeZ T ι se x = target).card =
      Fintype.card G := by
  rw [card_filter, Fintype.sum_prod_type_right]
  have h1 : ∀ e : G, (∑ w : Fin n → G, if gaugeZ T ι (w, e) x = target then 1 else 0) = 1 := by
    intro e
    rw [← card_filter]
    obtain ⟨w₀, hw₀⟩ := Finite.surjective_of_injective (gaugeZ_injective T ι e x) target
    rw [card_eq_one]
    refine ⟨w₀, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => gaugeZ_injective T ι e x (h.trans hw₀.symm), fun h => h ▸ hw₀⟩
  rw [sum_congr rfl fun e _ => h1 e, sum_const, card_univ, smul_eq_mul, mul_one]

/-- **The gauge on a ternary tree** of depth `d + 1` at `j`, on `N = 3 · 2^d` bits, with seeds
`(w, e) ∈ G^n × G`, `λ = e` and `ρ = w_{W j 2}`. -/
noncomputable def treeGauge (ι : Multiplicative (ZMod q) →* G) :
    Gauge ι W j (3 * 2 ^ d) ((Fin n → G) × G) where
  z := gaugeZ T ι
  lam := Prod.snd
  rho := fun se => se.1 (W j 2)
  nonempty := inferInstance
  uniform := fun x w w' => by rw [card_gaugeZ, card_gaugeZ]
  off_root := fun se _ hc => dependsOnOne_gaugeZ T ι se hc
  root := fun se x => hostMap_gaugeZ_root T ι se x

end TreeGauge

/-! ## (IX) The rung on tree hosts -/

/-- **Inversion rung AC⁰[p] on tree hosts** (IX, R2). Under `SmolenskyApprox`, for primes
`p ≠ q` and every depth `ℓ` there are `ε > 0` and `N₀` such that, for every finite group `G`,
every injective `ι : ZMod q → G`, every host `W` with a ternary tree of depth `d + 1` at a
constraint `j` and `3 · 2^d ≥ N₀`, every AC⁰[p] inverter of `F_H` whose one-hot output bits have
depth-`ℓ` programs with `s` entries and which succeeds with probability `β`, every `θ` for which
Proposition P holds at `j`, and every `t` with `(1 − β)^t + t θ ≤ 1/(4q)`,
`exp((3 · 2^d)^ε) ≤ t (m (|G|^3 (4 s + 1) + 1) + 1) + 1`. -/
theorem rung_inversion (hS : SmolenskyApprox) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ℓ : ℕ) :
    ∃ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G]
      (ι : Multiplicative (ZMod q) →* G), Function.Injective ι → ∀ {κ : Type*} {n m d : ℕ}
      (W : Fin m → Fin 3 → Fin n) (j : Fin m), TernaryTree W j κ d → N₀ ≤ 3 * 2 ^ d →
      ∀ {s : ℕ} (I : Inverter p G n m s ℓ) (β θ : ℝ) (t : ℕ), Succeeds W I β →
        PropositionP G W j θ → (1 - β) ^ t + t * θ ≤ 1 / (4 * q) →
          Real.exp (((3 * 2 ^ d : ℕ) : ℝ) ^ ε) ≤ (t * testSize G m s + 1 : ℕ) := by
  obtain ⟨ε, hε, N₀, H⟩ := rung_inversion_of_gauge hS hp hq hpq ℓ
  exact ⟨ε, hε, N₀, fun ι hι _ _ _ _ W j T hN _ I β θ t hβ hθ hc =>
    H ι hι W j (treeGauge T ι) hN I β θ t hβ hθ hc⟩

end InversionRung

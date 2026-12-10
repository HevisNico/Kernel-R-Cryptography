import CircuitTransfer
import GadgetCurriculum

/-! # Rungs DT, AC⁰ and AC⁰[p] of the spine, through a projection

This file holds items M7 and M9 of the spine design (the rungs of §3.3 of the design
notes that do not need `PinnedSplit.lean`). A rung is the missing lower bound of the spine
restricted to a weak class of separators. Model of `ArrowPair.lean` (namespace `M2`): `arrowA c`
is the set of packing unions of the curriculum `c` (the lived pasts) and `arrowB c` the set of
their complements (the lived futures). A separator, read on port bits, is `true` on the first set
and `false` on the second (`CircuitTransfer.SeparatesStates`, the orientation of `M2.Separates`
and of the design's `SeparatesNative`; CIRCUIT-RUNGS uses the opposite orientation, which costs one
NOT gate, `ACCircuit.HasAC.not`).

Main results
1. **Rung DT** (CIRCUIT-RUNGS §1.4). `covered_of_width`: if every set of at most `s` constraints
   of `(W, b)` is satisfiable, every set of at most `s` ports of the instance curriculum `C_b`
   lies in a packing union (the constraints touched by the ports are satisfiable, and `a_T ⊇
   blocks(T)` is a packing union, `GadgetCurriculum.packUnion_mem_arrowA`,
   `blocks_subset_packUnion`). `rung_DT`: every decision tree separating the arrow-of-time pair of
   `C_b` has depth greater than `s` (`M2.depth_gt_of_covered`).
2. **AC⁰ through a parity projection.** `ModProjects 𝒜 ℬ q t π`: `π` is a literal projection of
   `t`-bit strings into states sending the strings with `≡ 0 (mod q)` ones into `𝒜` and those with
   `≡ 1 (mod q)` ones into `ℬ` (the design's `ModProjects`, for any pair of sets of states).
   `rung_AC0_of_proj`: under `ACCircuit.HastadBound`, for every depth `h` there are `ε > 0` and
   `t₀` such that, whenever `MOD₂` on `t ≥ t₀` bits projects into `(𝒜, ℬ)`, every depth-`h` AC⁰
   separator of `(𝒜, ℬ)` has at least `exp(t^ε)` entries. For `q = 2` there is no promise: the
   separator read through `π` is `MOD₂` itself, with the same size and depth
   (`CircuitTransfer.transfer_AC_sep`).
3. **AC⁰[p] through a `MOD_q` projection.** `rung_AC0p_of_proj`: under `ACCircuit.SmolenskyBound`,
   for primes `p ≠ q` and every depth `h` there are `ε > 0` and `t₀` such that, whenever `MOD_q` on
   `t ≥ t₀` bits projects into `(𝒜, ℬ)`, every depth-`h` AC⁰[p] separator of size `s` satisfies
   `exp(t^ε) ≤ (q − 1) s + 1`. The separator read through `π` solves the promise problem
   "`≡ 0` versus `≡ 1 (mod q)`" on `t` bits; `ACCircuit.promise_to_mod` turns it into `MOD_q` on
   `⌊t/(q − 1)⌋` bits at depth `h + 1`; `rpow_half_le_div` absorbs the division into the exponent.
4. **Families of curricula.** `rung_AC0_family`, `rung_AC0p_family`: the same bounds, uniformly
   over a family of curricula `C i` on ports `Fin (N i)` (the shape of the design's `Family`)
   into whose arrow-of-time pairs `MOD₂`, resp. `MOD_q`, on `t i` bits projects by literals.

The classical theorems enter only as hypotheses (`HastadBound`, `SmolenskyBound` are definitions
of `ACCircuit.lean`, whose docstrings explain why they hold in the `ACSeq` model). The projection is
a hypothesis too: the concrete projection on the ladder host (CIRCUIT-RUNGS Lemma 3.2) is in
`PinnedSplit.lean`, which this file does not import.

Not formalised: the classical bounds; the ladder instance (CIRCUIT-RUNGS Theorem 3.3, which needs
the projection of Lemma 3.2 in the form `ModProjects (arrowA C) (arrowB C) q K π`); the sharper
AC⁰[p] exponent `1/(2h)` obtained through probabilistic polynomials (the route here is Smolensky's
circuit bound at depth `h + 1`); and the AC⁰ rung on expanding hosts (CIRCUIT-RUNGS Theorem 5.2,
whose hypothesis (K) is open).
-/

namespace CircuitRungs

open Finset ACCircuit CircuitTransfer

/-! ## Rung DT -/

section DT

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n m : ℕ}

/-- **Satisfiability width ⇒ coverage.** If every set of at most `s` constraints is satisfiable,
every set of at most `s` ports of `C_b` lies inside some packing union: the constraints `T₀(S)`
touched by the ports are at most `|S| ≤ s`, hence satisfied by some `x`, and
`S ⊆ blocks(T₀(S)) ⊆ a_{T₀(S)}`, a packing union. -/
theorem covered_of_width {W : Fin m → Fin 3 → Fin n} {b : Fin m → G} {s : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → GadgetCurriculum.SatisfiableOn W b T)
    (S : Finset (GadgetCurriculum.Port m G)) (hS : S.card ≤ s) :
    M2.Covered (GadgetCurriculum.curriculum W b) S := by
  obtain ⟨x, hx⟩ := hs _ ((GadgetCurriculum.card_touched_le S).trans hS)
  obtain ⟨P, hP, hdP, hU⟩ := GadgetCurriculum.packUnion_mem_arrowA hx
  refine ⟨P, hP, hdP, ?_⟩
  rw [hU]
  exact (GadgetCurriculum.subset_blocks_touched S).trans
    (GadgetCurriculum.blocks_subset_packUnion _ x)

/-- **Rung DT** (CIRCUIT-RUNGS §1.4). If every set of at most `s` constraints of `(W, b)` is
satisfiable, every decision tree separating the arrow-of-time pair of `C_b` (true on the packing
unions, false on their complements) has depth greater than `s`. -/
theorem rung_DT {W : Fin m → Fin 3 → Fin n} {b : Fin m → G} {s : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → GadgetCurriculum.SatisfiableOn W b T)
    {T : M2.DTree (GadgetCurriculum.Port m G)}
    (hT : M2.Separates T (GadgetCurriculum.curriculum W b)) : s < T.depth :=
  M2.depth_gt_of_covered (covered_of_width hs) hT

end DT

/-! ## Rungs AC⁰ and AC⁰[p] through a projection -/

section AC

/-- `MOD_q` on `t` bits **projects by literals** into the pair `(𝒜, ℬ)` of sets of states:
`π` is a literal projection sending every string with `≡ 0 (mod q)` ones into `𝒜` and every
string with `≡ 1 (mod q)` ones into `ℬ` (the shape of CIRCUIT-RUNGS Lemma 3.2). -/
abbrev ModProjects {α : Type} (𝒜 ℬ : Set (Finset α)) (q t : ℕ) (π : (Fin t → Bool) → Finset α) :
    Prop :=
  ProjectsInto 𝒜 ℬ {y | ones y % q = 0} {y | ones y % q = 1} π

/-- `√t ≤ ⌊t/a⌋` in exponent form: for `t ≥ 4a²`, `t^{ε/2} ≤ ⌊t/a⌋^ε`. -/
theorem rpow_half_le_div {a : ℕ} (ha : 0 < a) {ε : ℝ} (hε : 0 ≤ ε) {t : ℕ}
    (ht : 4 * a * a ≤ t) : (t : ℝ) ^ (ε / 2) ≤ ((t / a : ℕ) : ℝ) ^ ε := by
  set n := t / a with hn
  have h4 : 4 * a ≤ n := (Nat.le_div_iff_mul_le ha).2 ht
  have hlt : t < a * n + a := by
    have h1 := Nat.div_add_mod t a
    have h2 := Nat.mod_lt t ha
    rw [← hn] at h1
    omega
  have h5 : 4 * a * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ h4
  have htn : t ≤ n ^ 2 := by nlinarith
  have hreal : (t : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast htn
  calc (t : ℝ) ^ (ε / 2) ≤ ((n : ℝ) ^ 2) ^ (ε / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hreal (by positivity)
    _ = (n : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      ring

/-- **Rung AC⁰ through a parity projection** (CIRCUIT-RUNGS Theorem 3.3(a), with the projection
as a hypothesis). Under Håstad's bound, for every depth `h` there are `ε > 0` and `t₀` such that,
whenever `MOD₂` on `t ≥ t₀` bits projects by literals into `(𝒜, ℬ)`, every depth-`h` AC⁰
separator of `(𝒜, ℬ)` has at least `exp(t^ε)` entries. -/
theorem rung_AC0_of_proj (hH : HastadBound) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α]
      (𝒜 ℬ : Set (Finset α)) (t : ℕ) (π : (Fin t → Bool) → Finset α), t₀ ≤ t →
      ModProjects 𝒜 ℬ 2 t π → ∀ (f : (α → Bool) → Bool) (s : ℕ), SeparatesStates 𝒜 ℬ f →
        HasAC ∅ f s h → Real.exp ((t : ℝ) ^ ε) ≤ s := by
  obtain ⟨ε, hε, n₀, hn₀⟩ := hH h
  refine ⟨ε, hε, n₀, ?_⟩
  intro α _ _ 𝒜 ℬ t π ht hπ f s hf hs
  obtain ⟨hA, hB, hP⟩ := transfer_AC_sep hπ hf hs
  have he : (fun y => f (bitsOf (π y))) = modFn 2 t := by
    funext y
    rw [modFn_eq]
    rcases Nat.mod_two_eq_zero_or_one (ones y) with h0 | h1
    · rw [hA y h0, h0]
      rfl
    · rw [hB y h1, h1]
      rfl
  rw [he] at hP
  exact hn₀ t ht s hP

/-- **Rung AC⁰[p] through a `MOD_q` projection** (CIRCUIT-RUNGS Theorem 3.3(b), with the
projection as a hypothesis). Under the Razborov–Smolensky bound, for primes `p ≠ q` and every
depth `h` there are `ε > 0` and `t₀` such that, whenever `MOD_q` on `t ≥ t₀` bits projects by
literals into `(𝒜, ℬ)`, every depth-`h` AC⁰[p] separator of `(𝒜, ℬ)` with `s` entries satisfies
`exp(t^ε) ≤ (q − 1) s + 1`. -/
theorem rung_AC0p_of_proj (hS : SmolenskyBound) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α]
      (𝒜 ℬ : Set (Finset α)) (t : ℕ) (π : (Fin t → Bool) → Finset α), t₀ ≤ t →
      ModProjects 𝒜 ℬ q t π → ∀ (f : (α → Bool) → Bool) (s : ℕ), SeparatesStates 𝒜 ℬ f →
        HasAC {p} f s h → Real.exp ((t : ℝ) ^ ε) ≤ ((q - 1) * s + 1 : ℕ) := by
  obtain ⟨ε₀, hε₀, n₀, hn₀⟩ := hS p q hp hq hpq (h + 1)
  have ha : 0 < q - 1 := by
    have := hq.two_le
    omega
  refine ⟨ε₀ / 2, by positivity, 4 * (q - 1) * (q - 1) + n₀ * (q - 1), ?_⟩
  intro α _ _ 𝒜 ℬ t π ht hπ f s hf hs
  obtain ⟨hA, hB, hP⟩ := transfer_AC_sep hπ hf hs
  have hmod := promise_to_mod (n := t / (q - 1)) hq (Nat.mul_div_le t (q - 1)) hP hA hB
  have hn : n₀ ≤ t / (q - 1) := (Nat.le_div_iff_mul_le ha).2 (by omega)
  calc Real.exp ((t : ℝ) ^ (ε₀ / 2)) ≤ Real.exp (((t / (q - 1) : ℕ) : ℝ) ^ ε₀) :=
        Real.exp_le_exp.2 (rpow_half_le_div ha hε₀.le (by omega))
    _ ≤ _ := hn₀ _ hn _ hmod

/-- **Rung AC⁰ for a family of curricula.** If, for every member `i` of a family of curricula on
the ports `Fin (N i)`, `MOD₂` on `t i` bits projects by literals into the arrow-of-time pair
(`M2.arrowA (C i)`, `M2.arrowB (C i)`), then under Håstad's bound, for every depth `h`, every
depth-`h` AC⁰ separator of member `i` has at least `exp((t i)^ε)` entries once `t i ≥ t₀`. -/
theorem rung_AC0_family (hH : HastadBound) {N : ℕ → ℕ} (C : (i : ℕ) → List (Finset (Fin (N i))))
    (t : ℕ → ℕ) (hproj : ∀ i, ∃ π, ModProjects (M2.arrowA (C i)) (M2.arrowB (C i)) 2 (t i) π)
    (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ i, t₀ ≤ t i → ∀ (f : (Fin (N i) → Bool) → Bool) (s : ℕ),
      SeparatesStates (M2.arrowA (C i)) (M2.arrowB (C i)) f → HasAC ∅ f s h →
        Real.exp ((t i : ℝ) ^ ε) ≤ s := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0_of_proj hH h
  refine ⟨ε, hε, t₀, fun i hi f s hf hs => ?_⟩
  obtain ⟨π, hπ⟩ := hproj i
  exact H _ _ (t i) π hi hπ f s hf hs

/-- **Rung AC⁰[p] for a family of curricula.** If `MOD_q` on `t i` bits projects by literals into
the arrow-of-time pair of every member, then under the Razborov–Smolensky bound (`p ≠ q` primes),
for every depth `h`, every depth-`h` AC⁰[p] separator of member `i` with `s` entries satisfies
`exp((t i)^ε) ≤ (q − 1) s + 1` once `t i ≥ t₀`. -/
theorem rung_AC0p_family (hS : SmolenskyBound) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {N : ℕ → ℕ} (C : (i : ℕ) → List (Finset (Fin (N i)))) (t : ℕ → ℕ)
    (hproj : ∀ i, ∃ π, ModProjects (M2.arrowA (C i)) (M2.arrowB (C i)) q (t i) π) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ i, t₀ ≤ t i → ∀ (f : (Fin (N i) → Bool) → Bool) (s : ℕ),
      SeparatesStates (M2.arrowA (C i)) (M2.arrowB (C i)) f → HasAC {p} f s h →
        Real.exp ((t i : ℝ) ^ ε) ≤ ((q - 1) * s + 1 : ℕ) := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0p_of_proj hS hp hq hpq h
  refine ⟨ε, hε, t₀, fun i hi f s hf hs => ?_⟩
  obtain ⟨π, hπ⟩ := hproj i
  exact H _ _ (t i) π hi hπ f s hf hs

end AC

end CircuitRungs

import GadgetCurriculum
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-! # The greedy rank closure over `F₂`: the lower bound of Theorem 1 (rung S2)

Formalises Steps 1a and 2a of §4 of `last-gate/LINEAR-INVARIANTS.md` and, with Steps 3–6 of
`GadgetCurriculum.lean` (namespace `GadgetCurriculum`), the lower bound of its Theorem 1: over
`F₂ = ZMod 2`, if `Hom(G, F₂) = 0`, every set of at most `s` constraints is satisfiable and the
host has maximum variable degree at most `Δ`, then no invariant of the instance curriculum `C_b`
depends on the state only through `r` linear forms with `Δ·r ≤ s`.

Setting. Ports form a finite type `α`, `u : (α → ZMod p) →ₗ[ZMod p] M` is a linear map (`M` a
`ZMod p`-module, `p` prime), `U(X) = spanFeat u X` is the span of the features of the single ports
of `X`, and `ρ(X) = dim U(X)` (`rho u X`). For frozen ports `Z`, `out = univ \ Z`. One round of the
greedy closure of Step 1a (`GreedyStep`) adds to `Z` a lesson `L` of the curriculum, disjoint from
`Z`, with `ρ(out \ L) < ρ(out)`. `GreedyRun c u k Z` : `Z` is reached from `∅` in `k` rounds;
`GreedyStopped c u Z` : no round applies. The rounds and the touched blocks are counted through an
arbitrary map `blk : α → β` (on `C_b`, `Port.constraint`, so that `Z.image blk` is `T₀(Z)`,
`touched Z`). The rank of `u` is `ρ(univ)`, the dimension of its range (`rho_univ_eq_finrank`);
for `u : F₂^N → F₂^r` it is at most `r`.

Main results
1. Step 1a (greedy closure, every prime field). `rho_lt_of_greedyStep` : each round lowers
   `ρ(out)` by at least one; `GreedyRun.add_rho_le` : after `k` rounds, `k + ρ(out) ≤ ρ(univ)`, so
   `GreedyRun.le_of_rho_le` : at most `r` rounds when `ρ(univ) ≤ r`;
   `GreedyRun.card_image_le` : if every lesson meets at most `Δ` blocks, the frozen ports of a run
   of `k` rounds meet at most `Δ·k` blocks; `exists_greedyRun_stopped` : the greedy closure
   terminates (strong induction on `ρ(out)`).
2. Step 2a. `spanFeat_eq_of_stopped` : when the closure has stopped, `U(out \ L) = U(out)` for
   every lesson `L` disjoint from `Z` (inclusion and equal dimension). `mem_spanFeat_two_iff` :
   over `ZMod 2`, `U(X) = Sums(X)`, the features of the subsets of `X` (a symmetric difference adds
   indicators, `ind_symmDiff_two`). `sumsCover_of_stopped` : so the stopped closure satisfies
   property (R) (`SumsCover`). `exists_sumsCover` : over `ZMod 2`, the greedy closure reaches, in
   `k ≤ ρ(univ)` rounds, frozen ports `Z` that meet at most `Δ·k` blocks and satisfy (R).
3. The lesson bound on `C_b`. `varDegree W v` : the number of constraints whose scope contains
   `v`. `card_touched_ports_le` : if every variable has degree at most `Δ`, every lesson of `C_b`
   meets at most `Δ` blocks (`Var(v, g)` the `d_v` blocks of the constraints through `v`,
   `Con(j, a)` only `block(j)`, and `1 ≤ d_{W(j,0)} ≤ Δ`); `card_touched_le_of_mem_curriculum`.
4. Theorem 1 (`F₂`), lower bound. `not_invariant_preimage_of_rank` : if `NoHom G (ZMod 2)`, every
   set of at most `s` constraints is satisfiable, every variable has degree at most `Δ`, and
   `Δ·ρ(univ) ≤ s`, no pullback `feat u ⁻¹' S` is an invariant of `C_b`, whatever `S`;
   `not_invariant_preimage_of_mul_le` : the same for `u : F₂^N → F₂^r` with `Δ·r ≤ s`.
   `lt_mul_rho_of_invariant` : every invariant `feat u ⁻¹' S` of `C_b` has
   `s < Δ·ρ(univ)`, that is rank `> s/Δ`; `div_add_one_le_of_invariant` : for
   `u : F₂^N → F₂^r`, `⌊s/Δ⌋ + 1 ≤ r` (the form `⌊s/Δ⌋ + 1 ≤ r_min(2)` of the paper).
5. `A₅`. `noHom_alternatingGroup_five` : `Hom(A₅, K) = 0` for every additive group `K` (`A₅` is
   perfect); `not_invariant_preimage_alternatingGroup_five`,
   `div_add_one_le_of_invariant_alternatingGroup_five` : Theorem 1 for `G = A₅`.

Comparison with the paper. Steps 1a and 2a hold as stated; only `mem_spanFeat_two_iff` uses
`p = 2`. `Δ` is any bound on the variable degrees, not necessarily the maximum; `b` need not be
unsatisfiable (if it is satisfiable, `C_b` has no invariant at all) and the scopes need not be
injective. The paper bounds `|T₀|` by `Δr` through `ρ(univ) ≤ r`; here the bound is
`Δ·ρ(univ)`, with `ρ(univ)` the rank of `u`, at most `r` for `u : F₂^N → F₂^r`. The target `M`
is an additive group, for `finrank`. If `Δ = 0`, then `m = 0` (constraint `j` contains
`W(j, 0)`), the full state is empty and `C_b` has no invariant, so the bound `⌊s/0⌋ + 1 ≤ r`
(Lean's `s / 0 = 0`) is vacuous.

Reading: with Steps 3–6 of `GadgetCurriculum.lean`, the lower bound `⌊s/Δ⌋ + 1 ≤ r_min(2)` of
Theorem 1 holds in Lean, for `A₅` in particular. Theorem 2 (`F_p`, `p` odd) still needs a closure
with property (R) over `ZMod p`, where `Sums(X)` is not `U(X)` and a stopped greedy closure does
not suffice: the Edmonds closure with the Alon–Linial–Meshulam bound (Steps 1b, 2b) or the Fourier
closure with the counting lemma (Steps 1c, 2c).
-/

namespace GadgetCurriculum

open Finset ArrowInvariant LinearInvariant WalkInvariant
open scoped symmDiff

/-! ## The rank `ρ` -/

section Span

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {p : ℕ} {M : Type*} [AddCommMonoid M] [Module (ZMod p) M]

omit [Fintype α] in
/-- `U` is monotone. -/
theorem spanFeat_mono (u : (α → ZMod p) →ₗ[ZMod p] M) {X Y : Finset α} (h : X ⊆ Y) :
    spanFeat u X ≤ spanFeat u Y :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h))

/-- `U(univ)` is the range of `u`: the indicators of single ports span `α → ZMod p`. -/
theorem spanFeat_univ_eq_range (u : (α → ZMod p) →ₗ[ZMod p] M) :
    spanFeat u univ = LinearMap.range u := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have hx : x = ∑ q, x q • ind (ZMod p) {q} := by
      conv_lhs => rw [pi_eq_sum_univ x]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      funext j
      simp [ind_apply, eq_comm]
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, Finset.mem_coe.2 (mem_univ q), rfl⟩)

end Span

section Rank

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]

/-- `ρ(X) = dim U(X)`: the dimension of the span of the features of the single ports of `X`. -/
noncomputable def rho (u : (α → ZMod p) →ₗ[ZMod p] M) (X : Finset α) : ℕ :=
  Module.finrank (ZMod p) (spanFeat u X)

/-- `U(X)` is finite-dimensional: it is spanned by the finitely many features of single ports. -/
instance finiteDimensional_spanFeat (u : (α → ZMod p) →ₗ[ZMod p] M) (X : Finset α) :
    FiniteDimensional (ZMod p) (spanFeat u X) :=
  FiniteDimensional.span_of_finite (ZMod p) (X.finite_toSet.image _)

omit [Fintype α] in
/-- `ρ` is monotone. -/
theorem rho_mono (u : (α → ZMod p) →ₗ[ZMod p] M) {X Y : Finset α} (h : X ⊆ Y) :
    rho u X ≤ rho u Y :=
  Submodule.finrank_mono (spanFeat_mono u h)

/-- The rank of `u`: `ρ(univ)` is the dimension of the range of `u`. -/
theorem rho_univ_eq_finrank (u : (α → ZMod p) →ₗ[ZMod p] M) :
    rho u univ = Module.finrank (ZMod p) (LinearMap.range u) := by
  rw [rho, spanFeat_univ_eq_range]

/-- For `u : (ZMod p)^α → (ZMod p)^r`, `ρ(univ) ≤ r`. -/
theorem rho_univ_le_of_fin {r : ℕ} (u : (α → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p)) :
    rho u univ ≤ r :=
  (Submodule.finrank_le _).trans (Module.finrank_fin_fun (ZMod p)).le

end Rank

/-! ## Step 1a: the greedy closure -/

section Greedy

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]

/-- **One round of the greedy closure** (Step 1a): a lesson `L` of `c`, disjoint from the frozen
ports `Z`, whose removal lowers the rank, `ρ(out \ L) < ρ(out)` with `out = univ \ Z`; the new
frozen set is `Z ∪ L`. -/
def GreedyStep (c : List (Finset α)) (u : (α → ZMod p) →ₗ[ZMod p] M) (Z Z' : Finset α) : Prop :=
  ∃ L ∈ c, Disjoint L Z ∧ rho u ((univ \ Z) \ L) < rho u (univ \ Z) ∧ Z' = Z ∪ L

/-- **The greedy closure has stopped**: no lesson disjoint from `Z` lowers `ρ(out)`. -/
def GreedyStopped (c : List (Finset α)) (u : (α → ZMod p) →ₗ[ZMod p] M) (Z : Finset α) : Prop :=
  ∀ L ∈ c, Disjoint L Z → ¬ rho u ((univ \ Z) \ L) < rho u (univ \ Z)

/-- **A run of the greedy closure**: `GreedyRun c u k Z` says that `Z` is reached from `∅` in `k`
rounds. -/
inductive GreedyRun (c : List (Finset α)) (u : (α → ZMod p) →ₗ[ZMod p] M) :
    ℕ → Finset α → Prop
  /-- The closure starts from no frozen port. -/
  | nil : GreedyRun c u 0 ∅
  /-- One more round. -/
  | step {k : ℕ} {Z Z' : Finset α} : GreedyRun c u k Z → GreedyStep c u Z Z' →
      GreedyRun c u (k + 1) Z'

/-- **Each round lowers `ρ(out)` by at least one.** -/
theorem rho_lt_of_greedyStep {c : List (Finset α)} {u : (α → ZMod p) →ₗ[ZMod p] M}
    {Z Z' : Finset α} (h : GreedyStep c u Z Z') : rho u (univ \ Z') < rho u (univ \ Z) := by
  obtain ⟨L, -, -, hlt, rfl⟩ := h
  rwa [sdiff_sdiff_left, Finset.sup_eq_union] at hlt

/-- **At most `ρ(univ)` rounds**: after `k` rounds, `k + ρ(out) ≤ ρ(univ)`. -/
theorem GreedyRun.add_rho_le {c : List (Finset α)} {u : (α → ZMod p) →ₗ[ZMod p] M} {k : ℕ}
    {Z : Finset α} (h : GreedyRun c u k Z) : k + rho u (univ \ Z) ≤ rho u univ := by
  induction h with
  | nil => simp
  | step _ hs ih =>
    have := rho_lt_of_greedyStep hs
    omega

/-- **At most `r` rounds** when `ρ(univ) ≤ r`. -/
theorem GreedyRun.le_of_rho_le {c : List (Finset α)} {u : (α → ZMod p) →ₗ[ZMod p] M} {k r : ℕ}
    {Z : Finset α} (h : GreedyRun c u k Z) (hr : rho u univ ≤ r) : k ≤ r := by
  have := h.add_rho_le
  omega

/-- **The touched blocks of a run.** If every lesson of `c` meets at most `Δ` blocks (through the
block map `blk`), the frozen ports of a run of `k` rounds meet at most `Δ·k` blocks. -/
theorem GreedyRun.card_image_le {β : Type*} [DecidableEq β] {c : List (Finset α)}
    {u : (α → ZMod p) →ₗ[ZMod p] M} {blk : α → β} {Δ : ℕ}
    (hΔ : ∀ L ∈ c, (L.image blk).card ≤ Δ) {k : ℕ} {Z : Finset α} (h : GreedyRun c u k Z) :
    (Z.image blk).card ≤ Δ * k := by
  induction h with
  | nil => simp
  | step _ hs ih =>
    obtain ⟨L, hL, -, -, rfl⟩ := hs
    rw [Finset.image_union, Nat.mul_succ]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih (hΔ L hL))

/-- From a run whose `ρ(out)` is at most `d`, the closure reaches a stopped run. -/
theorem exists_greedyRun_stopped_of_le {c : List (Finset α)} (u : (α → ZMod p) →ₗ[ZMod p] M)
    (d : ℕ) : ∀ {k : ℕ} {Z : Finset α}, GreedyRun c u k Z → rho u (univ \ Z) ≤ d →
      ∃ k' Z', GreedyRun c u k' Z' ∧ GreedyStopped c u Z' := by
  induction d with
  | zero =>
    intro k Z h hd
    refine ⟨k, Z, h, fun L _ _ hlt => ?_⟩
    omega
  | succ d ih =>
    intro k Z h hd
    by_cases hZ : GreedyStopped c u Z
    · exact ⟨k, Z, h, hZ⟩
    · simp only [GreedyStopped, not_forall, not_not] at hZ
      obtain ⟨L, hL, hLZ, hlt⟩ := hZ
      have hs : GreedyStep c u Z (Z ∪ L) := ⟨L, hL, hLZ, hlt, rfl⟩
      exact ih (h.step hs) (by have := rho_lt_of_greedyStep hs; omega)

/-- **The greedy closure terminates.** -/
theorem exists_greedyRun_stopped (c : List (Finset α)) (u : (α → ZMod p) →ₗ[ZMod p] M) :
    ∃ k Z, GreedyRun c u k Z ∧ GreedyStopped c u Z :=
  exists_greedyRun_stopped_of_le u _ GreedyRun.nil le_rfl

/-- **Step 2a, rank part.** When the closure has stopped, every lesson `L` disjoint from `Z` has
`U(out \ L) = U(out)`: inclusion and equal dimension. -/
theorem spanFeat_eq_of_stopped {c : List (Finset α)} {u : (α → ZMod p) →ₗ[ZMod p] M}
    {Z : Finset α} (h : GreedyStopped c u Z) {L : Finset α} (hL : L ∈ c) (hLZ : Disjoint L Z) :
    spanFeat u ((univ \ Z) \ L) = spanFeat u (univ \ Z) :=
  Submodule.eq_of_le_of_finrank_le (spanFeat_mono u Finset.sdiff_subset)
    (not_lt.1 (h L hL hLZ))

end Greedy

/-! ## Step 2a over `F₂`: subset sums fill the span -/

section Two

variable {α : Type*} [DecidableEq α]

/-- Over `ZMod 2`, the indicator of a symmetric difference is the sum of the indicators. -/
theorem ind_symmDiff_two (w w' : Finset α) :
    ind (ZMod 2) (w ∆ w') = ind (ZMod 2) w + ind (ZMod 2) w' := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  funext q
  simp only [Pi.add_apply, ind_apply, Finset.mem_symmDiff]
  by_cases h : q ∈ w <;> by_cases h' : q ∈ w' <;> simp [h, h', h2]

variable {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]

/-- Over `ZMod 2`, the feature of a symmetric difference is the sum of the features. -/
theorem feat_symmDiff_two (u : (α → ZMod 2) →ₗ[ZMod 2] M) (w w' : Finset α) :
    feat u (w ∆ w') = feat u w + feat u w' := by
  simp only [feat]
  rw [ind_symmDiff_two, map_add]

/-- **Over `F₂`, `U(X) = Sums(X)`**: every element of the span of the features of the single
ports of `X` is the feature of a subset of `X`. -/
theorem mem_spanFeat_two_iff {u : (α → ZMod 2) →ₗ[ZMod 2] M} {X : Finset α} {t : M} :
    t ∈ spanFeat u X ↔ ∃ w ⊆ X, feat u w = t := by
  refine ⟨fun ht => ?_, fun ⟨w, hw, hwt⟩ => hwt ▸ feat_mem_spanFeat u hw⟩
  induction ht using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, rfl⟩ := hy
    exact ⟨{q}, Finset.singleton_subset_iff.2 hq, rfl⟩
  | zero => exact ⟨∅, Finset.empty_subset _, feat_empty u⟩
  | add y z _ _ hy hz =>
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨w', hw', rfl⟩ := hz
    exact ⟨w ∆ w', symmDiff_le_sup.trans (Finset.union_subset hw hw'),
      feat_symmDiff_two u w w'⟩
  | smul a y _ hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
    · exact ⟨∅, Finset.empty_subset _, by rw [feat_empty, zero_smul]⟩
    · exact ⟨w, hw, (one_smul _ _).symm⟩

end Two

section Sums

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

/-- **Step 2a.** Over `ZMod 2`, a stopped greedy closure satisfies property (R): every lesson `L`
disjoint from `Z` has `Sums(out \ L) = U(out \ L) = U(out)`. -/
theorem sumsCover_of_stopped {c : List (Finset α)} {u : (α → ZMod 2) →ₗ[ZMod 2] M}
    {Z : Finset α} (h : GreedyStopped c u Z) : SumsCover c u Z := by
  intro L hL hLZ t ht
  rw [← spanFeat_eq_of_stopped h hL hLZ] at ht
  exact mem_spanFeat_two_iff.1 ht

/-- **Steps 1a and 2a.** Over `ZMod 2`, if every lesson of `c` meets at most `Δ` blocks, the greedy
closure reaches, in `k ≤ ρ(univ)` rounds, a set `Z` of frozen ports that meets at most `Δ·k`
blocks and satisfies property (R). -/
theorem exists_sumsCover {β : Type*} [DecidableEq β] {c : List (Finset α)} {blk : α → β}
    {Δ : ℕ} (hΔ : ∀ L ∈ c, (L.image blk).card ≤ Δ) (u : (α → ZMod 2) →ₗ[ZMod 2] M) :
    ∃ k Z, GreedyRun c u k Z ∧ k ≤ rho u univ ∧ (Z.image blk).card ≤ Δ * k ∧
      SumsCover c u Z := by
  obtain ⟨k, Z, h, hZ⟩ := exists_greedyRun_stopped c u
  exact ⟨k, Z, h, h.le_of_rho_le le_rfl, h.card_image_le hΔ, sumsCover_of_stopped hZ⟩

end Sums

/-! ## The lesson bound and Theorem 1 on `C_b` -/

section Host

variable {n m : ℕ} {G : Type*}

/-- The degree `d_v` of a variable: the number of constraints whose scope contains it. -/
def varDegree (W : Fin m → Fin 3 → Fin n) (v : Fin n) : ℕ :=
  (univ.filter fun j => ∃ r, W j r = v).card

variable [Group G] [Fintype G] [DecidableEq G] {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

omit [Group G] in
/-- **A lesson meets at most `Δ` blocks.** If every variable has degree at most `Δ`, the lesson
`Var(v, g)` meets only the blocks of the `d_v ≤ Δ` constraints through `v`, and `Con(j, a)` meets
only `block(j)`, with `1 ≤ d_{W(j,0)} ≤ Δ`. -/
theorem card_touched_ports_le {Δ : ℕ} (hΔ : ∀ v, varDegree W v ≤ Δ) (ℓ : Label n m G) :
    (touched (ports W ℓ)).card ≤ Δ := by
  cases ℓ with
  | var v g =>
    refine (Finset.card_le_card fun j hj => ?_).trans (hΔ v)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj
    simp only [ports, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    cases q with
    | con j => simp [Label.Mem] at hq
    | sel j => simp [Label.Mem] at hq
    | cell j r h => exact Finset.mem_filter.2 ⟨Finset.mem_univ _, r, hq.1⟩
  | con j a =>
    have h1 : touched (ports W (Label.con j a : Label n m G)) ⊆ {j} := by
      intro j' hj'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj'
      simp only [ports, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [Finset.mem_singleton]
      cases q with
      | con j'' => exact hq
      | sel j'' => exact hq
      | cell j'' r h => exact hq.1
    have h2 : 1 ≤ varDegree W (W j 0) :=
      Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩⟩
    exact (Finset.card_le_card h1).trans ((Finset.card_singleton j).le.trans (h2.trans (hΔ _)))

/-- **Every lesson of `C_b` meets at most `Δ` blocks** when every variable has degree at most
`Δ`. -/
theorem card_touched_le_of_mem_curriculum {Δ : ℕ} (hΔ : ∀ v, varDegree W v ≤ Δ)
    {L : Finset (Port m G)} (hL : L ∈ curriculum W b) : (touched L).card ≤ Δ := by
  obtain ⟨ℓ, -, rfl⟩ := mem_curriculum.1 hL
  exact card_touched_ports_le hΔ ℓ

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

/-- **Theorem 1 (`F₂`), lower bound.** If `Hom(G, F₂) = 0`, every set of at most `s` constraints is
satisfiable, every variable has degree at most `Δ`, and `Δ·ρ(univ) ≤ s` (`ρ(univ)` the rank of
`u`), then no pullback `feat u ⁻¹' S` is an invariant of `C_b`, whatever `S`: the greedy closure
gives frozen ports `Z` with property (R) and `|T₀(Z)| ≤ Δ·ρ(univ) ≤ s`, and Steps 3–6 apply
(`not_invariant_preimage_of_width`). -/
theorem not_invariant_preimage_of_rank (hG : NoHom G (ZMod 2)) {s Δ : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hΔ : ∀ v, varDegree W v ≤ Δ) (u : (Port m G → ZMod 2) →ₗ[ZMod 2] M)
    (hr : Δ * rho u univ ≤ s) (S : Set M) :
    ¬ Invariant (curriculum W b) (feat u ⁻¹' S) := by
  obtain ⟨k, Z, -, hk, hZ, hR⟩ := exists_sumsCover (blk := Port.constraint)
    (fun L hL => card_touched_le_of_mem_curriculum (b := b) hΔ hL) u
  exact not_invariant_preimage_of_width hG hs
    (hZ.trans ((Nat.mul_le_mul_left Δ hk).trans hr)) u hR S

/-- **Theorem 1 (`F₂`), lower bound, with `r` linear forms.** Under the hypotheses on `G`, `s` and
`Δ` of `not_invariant_preimage_of_rank`, if `Δ·r ≤ s`, no set `{w : u(1_w) ∈ S}` with
`u : F₂^N → F₂^r` is an invariant of `C_b`. -/
theorem not_invariant_preimage_of_mul_le (hG : NoHom G (ZMod 2)) {s Δ r : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hΔ : ∀ v, varDegree W v ≤ Δ) (hr : Δ * r ≤ s)
    (u : (Port m G → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (S : Set (Fin r → ZMod 2)) :
    ¬ Invariant (curriculum W b) (feat u ⁻¹' S) :=
  not_invariant_preimage_of_rank hG hs hΔ u
    ((Nat.mul_le_mul_left _ (rho_univ_le_of_fin u)).trans hr) S

/-- **Every `F₂`-linear invariant of `C_b` has rank `> s/Δ`**: if `feat u ⁻¹' S` is an invariant,
then `s < Δ·ρ(univ)`. -/
theorem lt_mul_rho_of_invariant (hG : NoHom G (ZMod 2)) {s Δ : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hΔ : ∀ v, varDegree W v ≤ Δ) (u : (Port m G → ZMod 2) →ₗ[ZMod 2] M) {S : Set M}
    (hI : Invariant (curriculum W b) (feat u ⁻¹' S)) : s < Δ * rho u univ :=
  not_le.1 fun hr => not_invariant_preimage_of_rank hG hs hΔ u hr S hI

/-- **`⌊s/Δ⌋ + 1 ≤ r_min(2)`**: if `{w : u(1_w) ∈ S}` is an invariant of `C_b` for some
`u : F₂^N → F₂^r`, then `⌊s/Δ⌋ + 1 ≤ r`. -/
theorem div_add_one_le_of_invariant (hG : NoHom G (ZMod 2)) {s Δ r : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hΔ : ∀ v, varDegree W v ≤ Δ) (u : (Port m G → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    {S : Set (Fin r → ZMod 2)} (hI : Invariant (curriculum W b) (feat u ⁻¹' S)) :
    s / Δ + 1 ≤ r := by
  have h := (lt_mul_rho_of_invariant hG hs hΔ u hI).trans_le
    (Nat.mul_le_mul_left Δ (rho_univ_le_of_fin u))
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ0
  · simp at h
  · exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hΔ0).2 (by rwa [mul_comm]))

end Host

/-! ## `A₅` -/

section Alternating

/-- **`Hom(A₅, K) = 0`** for every additive group `K`: `A₅` is perfect. -/
theorem noHom_alternatingGroup_five (K : Type*) [AddCommGroup K] :
    NoHom (alternatingGroup (Fin 5)) K :=
  noHom_of_perfect (commutator_alternatingGroup_eq_top (by simp))

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {b : Fin m → alternatingGroup (Fin 5)}

/-- **Theorem 1 for `A₅`.** If every set of at most `s` constraints of an `A₅` system is
satisfiable, every variable has degree at most `Δ` and `Δ·r ≤ s`, no set `{w : u(1_w) ∈ S}` with
`u : F₂^N → F₂^r` is an invariant of `C_b`. -/
theorem not_invariant_preimage_alternatingGroup_five {s Δ r : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hΔ : ∀ v, varDegree W v ≤ Δ) (hr : Δ * r ≤ s)
    (u : (Port m (alternatingGroup (Fin 5)) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (S : Set (Fin r → ZMod 2)) : ¬ Invariant (curriculum W b) (feat u ⁻¹' S) :=
  not_invariant_preimage_of_mul_le (noHom_alternatingGroup_five _) hs hΔ hr u S

/-- **`⌊s/Δ⌋ + 1 ≤ r_min(2)` for `A₅`.** -/
theorem div_add_one_le_of_invariant_alternatingGroup_five {s Δ r : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hΔ : ∀ v, varDegree W v ≤ Δ)
    (u : (Port m (alternatingGroup (Fin 5)) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    {S : Set (Fin r → ZMod 2)} (hI : Invariant (curriculum W b) (feat u ⁻¹' S)) :
    s / Δ + 1 ≤ r :=
  div_add_one_le_of_invariant (noHom_alternatingGroup_five _) hs hΔ u hI

end Alternating

end GadgetCurriculum

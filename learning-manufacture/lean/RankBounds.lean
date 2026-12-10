import RankClosure
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.Finiteness

/-! # Rank bounds for linear invariants of `C_b`: the junta and the Fourier closure (rung S2)

Formalises Step 7 of §4 of `last-gate/LINEAR-INVARIANTS.md` (the junta, hence the upper bound of
Theorem 1, over every field), and Steps 1c and 2c (the Fourier closure and the counting lemma),
hence version (ii) of Theorem 2, on top of `GadgetCurriculum.lean` (Steps 3–6, from property (R))
and `RankClosure.lean` (the rank `ρ`, the greedy closure and the lower bound of Theorem 1), in the
namespace `GadgetCurriculum`.

Setting. As in `RankClosure.lean`: ports form a finite type `α`, `feat u w = u(1_w)` for a linear
map `u`, `U(X) = spanFeat u X` and `ρ(X) = rho u X`; on `C_b` (`curriculum W b`) the satisfiability
width enters through the hypothesis "every set of at most `s` constraints is satisfiable", and
`T₀(Z) = touched Z`. `HasRankInvariant K c r` : some linear `u : K^α → K^r` and some set `S` make
`feat u ⁻¹' S` an invariant (a `K`-linear invariant of rank `≤ r`); `rMin K c` is the least such
`r` (`sInf`, hence `0` when there is none, where the paper writes `∞`). `junta c B` is the set
`I_B` of states whose trace on `B` is a disjoint union of traces of lessons. For the Fourier
closure, `formSupport u ξ X` is the set of ports `q ∈ X` with `ξ(u_q) ≠ 0`, of cardinality
`n_ξ(X)`, for a linear form `ξ` on the target of `u`.

Main results
1. Step 7 (the junta). `invariant_junta` : if `B` is not a disjoint union of traces of lessons,
   `I_B` is an invariant; `mem_junta_congr`, `junta_eq_preimage` : it depends only on the trace
   on `B`, so it is the pullback `feat u ⁻¹' S` along the restriction `u` to `B`;
   `exists_invariant_preimage_of_card`. On `C_b`: `card_blocks` : `|blocks(T)| = (2 + 3|G|)·|T|`;
   `invariant_junta_blocks` : for unsatisfiable `T`, `I_T` is an invariant (Lemma 1(a));
   `exists_invariant_preimage_of_not_satisfiableOn` : over every semiring `K` with `0 ≠ 1` (every
   field, `ZMod p` for every `p`), some `u : K^N → K^{(2+3|G|)|T|}` and `S` give an invariant
   `feat u ⁻¹' S`; `rMin_le_of_not_satisfiableOn` : `r_min(K) ≤ (2 + 3|G|)·|T|`.
2. Theorem 1 (`F₂`), both bounds. `exists_core` : an unsatisfiable `b` has a satisfiability width
   `s` and an unsatisfiable core of exactly `s + 1` constraints; `rMin_two_bounds` :
   `⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ (2 + 3|G|)(s + 1)` when `Hom(G, F₂) = 0`;
   `rMin_two_bounds_alternatingGroup_five` : for `A₅`, `⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ 182(s + 1)`
   (`card_alternatingGroup_five` : `|A₅| = 60`).
3. The counting lemma (Step 2c). `card_mul_card_filter_eq` : the character-sum identity
   `|A|·#{w ⊆ X : ∑_w v = t} = ∑_ψ ψ(−t) ∏_{q ∈ X} (1 + ψ(v q))`; `norm_one_add_exp_pow_le` :
   `|1 + ω^i| = 2|cos(πi/p)| ≤ 2 cos(π/p)` for `0 < i < p`; `norm_one_add_le_cos`,
   `norm_prod_one_add_le` : the bound for a nontrivial character;
   `exists_subset_sum_eq_of_addChar`, `exists_subset_sum_eq_of_dual` : if every nontrivial
   character (every nonzero linear form) is nontrivial at `≥ m` of the vectors and
   `(|A| − 1)·cos(π/p)^m < 1`, every element is a subset sum (`exists_dual_of_addChar_ne_one`
   passes from characters to linear forms); `cos_pi_div_le` : `cos(π/p) ≤ 1 − 2/p²`;
   `sub_one_mul_cos_pow_lt` : `p² d ln p ≤ 2m ⇒ (p^d − 1)·cos(π/p)^m < 1`; `counting_lemma` : the
   lemma for an `F_p`-space of dimension `d` with `p² d ln p ≤ 2m`.
4. The Fourier closure (Step 1c). `FourierStep`, `FourierRun`, `FourierStopped` (threshold `K`,
   `K = D′ + M` in the paper); `rho_lt_of_fourierStep` : each round lowers `ρ(out)`;
   `FourierRun.add_rho_le` : at most `ρ(univ)` rounds; `FourierRun.card_le` : `|Z| ≤ (K − 1)·k`
   after `k` rounds; `exists_fourierRun_stopped` : the closure terminates;
   `sumsCover_of_fourierStopped` : a stopped closure with threshold `D + M`, lessons of at most
   `D` ports and `p² ρ(univ) ln p ≤ 2M` satisfies property (R) (`SumsCover`).
5. Theorem 2 (ii) (`F_p`, self-contained). `card_ports_le`, `card_le_of_mem_curriculum` : with
   injective scopes, every lesson of `C_b` has at most `D′ = max(Δ(|G| − 1), 5)` ports;
   `not_invariant_preimage_of_fourier` : the rank form (`ρ(univ)·(D + M − 1) ≤ s`);
   `not_invariant_preimage_fourier` : if `Hom(G, F_p) = 0` and `r·(D′ + ⌈p² r ln p⌉) ≤ s`, no
   `{w : u(1_w) ∈ S}` with `u : F_p^N → F_p^r` is an invariant of `C_b`, whatever `S`;
   `lt_of_invariant_fourier` : the contrapositive; `not_invariant_preimage_fourier_of_le`,
   `min_add_one_le_of_invariant_fourier` : the consequence
   `min(⌊s/(2D′ + 2)⌋, ⌊√(s/(2p² ln p))⌋) + 1 ≤ r` stated after Theorem 2 in the paper;
   `rMin_fourier_bounds` : these lower bounds on `r_min(p)` together with
   `r_min(p) ≤ (2 + 3|G|)(s + 1)`; `not_invariant_preimage_fourier_alternatingGroup_five`,
   `rMin_fourier_bounds_alternatingGroup_five` : the forms for `A₅`, every prime `p`.

Comparison with the paper. Step 7 holds as stated, over every semiring with `0 ≠ 1` and for every
unsatisfiable `T`, not only a core. Steps 1c and 2c hold as stated, with one change of constant in
the counting lemma: the bound `cos(π/p) ≤ 1 − 2/p² ≤ exp(−2/p²)` (Jordan's inequality) replaces
`ln cos x ≤ −x²/2`, so the lemma asks `m ≥ p² d ln p / 2` instead of `m ≥ (2/π²) p² d ln p`; the
choice `M = ⌈p² r ln p⌉` of Theorem 2 (ii) satisfies both, since `d ≤ r`. Theorem 2 (ii) is proved
for every prime `p`, `p = 2` included (where Theorem 1 is stronger). Its lesson bound `D′` uses
injective scopes: in this encoding the cells of `Var(v, g)` are indexed by positions, so without
injectivity `Var(v, g)` has `(number of occurrences of v)·(|G| − 1)` ports, which can exceed
`d_v(|G| − 1)`; the rank form `not_invariant_preimage_of_fourier` takes any lesson bound `D`
instead. The hypothesis `r(D′ + M) ≤ s` is the paper's; the proof only uses
`ρ(univ)·(D′ + M − 1) ≤ s`. The consequence `r_min(p) ≥ min(⌊s/(2D′ + 2)⌋, ⌊√(s/(2p² ln p))⌋) + 1`,
added at write-up without refereeing, holds as stated.

Reading: with `GadgetCurriculum.lean` and `RankClosure.lean`, Theorem 1 holds in Lean with both
bounds, and Theorem 2 (ii) holds in Lean, for `A₅` in particular. What remains of rung S2 outside
Lean is version (i) of Theorem 2 (Steps 1b and 2b: Edmonds–Nash-Williams base packing and the
Alon–Linial–Meshulam bound), the rank formula of Lemma 4 with the description of its image,
Proposition 3, and parts (a) and (b) of Proposition 6 (part (c) is Step 7).
-/

namespace GadgetCurriculum

open Finset M2 ArrowInvariant LinearInvariant WalkInvariant
open scoped Real

/-! ## Step 7: the junta invariant -/

section Junta

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **The junta `I_B`** of a port set `B`: the states `w` whose trace `w ∩ B` is the disjoint union
of the traces `L ∩ B` of some lessons `L` of `c`. -/
def junta (c : List (Finset α)) (B : Finset α) : Set (Finset α) :=
  {w | ∃ P : List (Finset α), (∀ L ∈ P, L ∈ c) ∧
    P.Pairwise (fun L L' => Disjoint (L ∩ B) (L' ∩ B)) ∧ bigU P ∩ B = w ∩ B}

omit [Fintype α] in
/-- Membership in the junta depends only on the trace on `B`. -/
theorem mem_junta_congr {c : List (Finset α)} {B w w' : Finset α} (h : w ∩ B = w' ∩ B) :
    w ∈ junta c B ↔ w' ∈ junta c B := by
  show (∃ P : List (Finset α), _ ∧ _ ∧ bigU P ∩ B = w ∩ B) ↔
    ∃ P : List (Finset α), _ ∧ _ ∧ bigU P ∩ B = w' ∩ B
  rw [h]

/-- **The junta is an invariant** when `B` is not a disjoint union of traces of lessons. The empty
union gives `∅`; a lived step `w ↦ w ∪ L` adds the trace `L ∩ B`, disjoint from `w ∩ B`; and the
full state would make `B` a disjoint union of traces. -/
theorem invariant_junta {c : List (Finset α)} {B : Finset α}
    (hB : ∀ P : List (Finset α), (∀ L ∈ P, L ∈ c) →
      P.Pairwise (fun L L' => Disjoint (L ∩ B) (L' ∩ B)) → ¬ B ⊆ bigU P) :
    Invariant c (junta c B) := by
  refine ⟨⟨[], by simp, List.Pairwise.nil, by simp [bigU]⟩, ?_, ?_⟩
  · rintro ⟨P, hc, hd, hU⟩
    refine hB P hc hd fun q hq => ?_
    have hq' : q ∈ univ ∩ B := Finset.mem_inter.2 ⟨Finset.mem_univ q, hq⟩
    rw [← hU] at hq'
    exact (Finset.mem_inter.1 hq').1
  · rintro w L ⟨P, hc, hd, hU⟩ hL hLw
    refine ⟨L :: P, ?_, List.pairwise_cons.2 ⟨fun L' hL' => ?_, hd⟩, ?_⟩
    · intro L' hL'
      rcases List.mem_cons.1 hL' with rfl | hL'
      · exact hL
      · exact hc L' hL'
    · have h1 : L' ∩ B ⊆ w := fun q hq => by
        have hq' : q ∈ bigU P ∩ B :=
          Finset.mem_inter.2 ⟨subset_bigU hL' (Finset.mem_inter.1 hq).1, (Finset.mem_inter.1 hq).2⟩
        rw [hU] at hq'
        exact (Finset.mem_inter.1 hq').1
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right h1 hLw)
    · show (L ∪ bigU P) ∩ B = (w ∪ L) ∩ B
      rw [Finset.union_inter_distrib_right, hU, Finset.union_inter_distrib_right,
        Finset.union_comm]

variable {K : Type*} [Semiring K]

omit [Fintype α] in
/-- The restriction to the ports listed by `e`: `x ↦ (x (e i))_i`. -/
def restrictTo {ι : Type*} (K : Type*) [Semiring K] (e : ι → α) : (α → K) →ₗ[K] (ι → K) :=
  LinearMap.funLeft K K e

omit [Fintype α] in
/-- The feature of a state under the restriction to `e` is its indicator along `e`. -/
theorem feat_restrictTo {ι : Type*} (e : ι → α) (w : Finset α) (i : ι) :
    feat (restrictTo K e) w i = if e i ∈ w then 1 else 0 := rfl

omit [Fintype α] in
/-- Two states with the same feature under the restriction to an enumeration `e` of `B` have the
same trace on `B`. -/
theorem inter_eq_of_feat_restrictTo [Nontrivial K] {ι : Type*} {e : ι → α} {B : Finset α}
    (he : ∀ q ∈ B, ∃ i, e i = q) {w w' : Finset α}
    (h : feat (restrictTo K e) w = feat (restrictTo K e) w') : w ∩ B = w' ∩ B := by
  ext q
  simp only [Finset.mem_inter]
  refine ⟨fun ⟨hq, hqB⟩ => ⟨?_, hqB⟩, fun ⟨hq, hqB⟩ => ⟨?_, hqB⟩⟩
  · obtain ⟨i, rfl⟩ := he q hqB
    have := congrFun h i
    simp only [feat_restrictTo, hq, ite_true] at this
    by_contra hn
    simp only [hn, ite_false] at this
    exact one_ne_zero this
  · obtain ⟨i, rfl⟩ := he q hqB
    have := congrFun h i
    simp only [feat_restrictTo, hq, ite_true] at this
    by_contra hn
    simp only [hn, ite_false] at this
    exact zero_ne_one this

omit [Fintype α] in
/-- **The junta is a pullback along the restriction to `B`**: for an enumeration `e : Fin r → α`
of `B`, `junta c B = feat u ⁻¹' S` with `u` the restriction to `e` and `S` the image of the
junta. -/
theorem junta_eq_preimage [Nontrivial K] {r : ℕ} {e : Fin r → α} {c : List (Finset α)}
    {B : Finset α}
    (he : ∀ q ∈ B, ∃ i, e i = q) :
    junta c B = feat (restrictTo K e) ⁻¹' (feat (restrictTo K e) '' junta c B) := by
  ext w
  refine ⟨fun hw => ⟨w, hw, rfl⟩, ?_⟩
  rintro ⟨w', hw', hf⟩
  exact (mem_junta_congr (inter_eq_of_feat_restrictTo he hf)).1 hw'

/-- **Step 7, abstract form.** If the port set `B` is not a disjoint union of traces of lessons of
`c`, then for every semiring `K` with `0 ≠ 1` there are a linear map `u : K^α → K^|B|` and a set `S`
such that `feat u ⁻¹' S` is an invariant: `u` is the restriction to `B`. -/
theorem exists_invariant_preimage_of_card {c : List (Finset α)} {B : Finset α}
    (hB : ∀ P : List (Finset α), (∀ L ∈ P, L ∈ c) →
      P.Pairwise (fun L L' => Disjoint (L ∩ B) (L' ∩ B)) → ¬ B ⊆ bigU P)
    (K : Type*) [Semiring K] [Nontrivial K] {r : ℕ} (hr : B.card = r) :
    ∃ (u : (α → K) →ₗ[K] (Fin r → K)) (S : Set (Fin r → K)), Invariant c (feat u ⁻¹' S) := by
  let e : Fin r ≃ B := ((B.equivFin).trans (finCongr hr)).symm
  have he : ∀ q ∈ B, ∃ i, (e i : α) = q := fun q hq => ⟨e.symm ⟨q, hq⟩, by simp⟩
  refine ⟨restrictTo K fun i => (e i : α), feat (restrictTo K fun i => (e i : α)) '' junta c B,
    ?_⟩
  rw [← junta_eq_preimage he]
  exact invariant_junta hB

/-- **`c` has a `K`-linear invariant of rank at most `r`**: a linear map `u : K^α → K^r` and a set
`S` such that `feat u ⁻¹' S` is an invariant. -/
def HasRankInvariant (K : Type*) [Semiring K] (c : List (Finset α)) (r : ℕ) : Prop :=
  ∃ (u : (α → K) →ₗ[K] (Fin r → K)) (S : Set (Fin r → K)), Invariant c (feat u ⁻¹' S)

/-- **`r_min(K)`**: the least `r` such that `c` has a `K`-linear invariant of rank at most `r`
(`0` if there is none, where the paper writes `∞`; every statement below about a lower bound on
`rMin` also proves that some such invariant exists). -/
noncomputable def rMin (K : Type*) [Semiring K] (c : List (Finset α)) : ℕ :=
  sInf {r | HasRankInvariant K c r}

/-- An invariant of rank at most `r` bounds `r_min` from above. -/
theorem rMin_le {K : Type*} [Semiring K] {c : List (Finset α)} {r : ℕ}
    (h : HasRankInvariant K c r) : rMin K c ≤ r :=
  Nat.sInf_le h

/-- If some invariant of finite rank exists, `r_min` is attained. -/
theorem hasRankInvariant_rMin {K : Type*} [Semiring K] {c : List (Finset α)}
    (h : ∃ r, HasRankInvariant K c r) : HasRankInvariant K c (rMin K c) :=
  Nat.sInf_mem h

/-- A lower bound on the rank of every invariant bounds `r_min` from below, once some invariant of
finite rank exists. -/
theorem le_rMin {K : Type*} [Semiring K] {c : List (Finset α)} {k : ℕ}
    (hex : ∃ r, HasRankInvariant K c r) (h : ∀ r, HasRankInvariant K c r → k ≤ r) :
    k ≤ rMin K c :=
  h _ (hasRankInvariant_rMin hex)

end Junta

/-! ## Step 7 on `C_b`: the upper bound of Theorem 1 -/

section Upper

variable {n m : ℕ} {G : Type*} [Fintype G]

/-- `blocks(T)` is the union of the blocks of the constraints of `T`. -/
theorem blocks_eq_biUnion [DecidableEq G] (T : Finset (Fin m)) :
    (blocks T : Finset (Port m G)) = T.biUnion fun j => blocks {j} := by
  ext q
  simp [mem_blocks]

/-- **`|blocks(T)| = (2 + 3|G|)·|T|`**: the blocks are disjoint and each has `2 + 3|G|` ports. -/
theorem card_blocks [DecidableEq G] (T : Finset (Fin m)) :
    (blocks T : Finset (Port m G)).card = (2 + 3 * Fintype.card G) * T.card := by
  rw [blocks_eq_biUnion, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun j _ => card_block (G := G) j, Finset.sum_const, smul_eq_mul,
      mul_comm]
  · intro j _ j' _ hjj'
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    rw [mem_blocks, Finset.mem_singleton] at hq hq'
    exact hjj' (hq.symm.trans hq')

variable [Group G] [DecidableEq G] {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- **If `T` is unsatisfiable, `blocks(T)` is not a disjoint union of traces of lessons of `C_b`**
(Lemma 1(a)). -/
theorem not_subset_bigU_of_not_satisfiableOn {T : Finset (Fin m)} (hT : ¬ SatisfiableOn W b T)
    (P : List (Finset (Port m G))) (hc : ∀ L ∈ P, L ∈ curriculum W b)
    (hd : P.Pairwise (fun L L' => Disjoint (L ∩ blocks T) (L' ∩ blocks T))) :
    ¬ blocks T ⊆ bigU P := fun hB => hT (satisfiableOn_of_traceCover ⟨hc, hd, hB⟩)

/-- **Step 7 (the junta invariant).** If `T` is unsatisfiable, the junta `I_T` of `blocks(T)` is an
invariant of `C_b`; it depends on a state only through its trace on the `(2 + 3|G|)·|T|` ports of
`blocks(T)` (`mem_junta_congr`). -/
theorem invariant_junta_blocks {T : Finset (Fin m)} (hT : ¬ SatisfiableOn W b T) :
    Invariant (curriculum W b) (junta (curriculum W b) (blocks T)) :=
  invariant_junta (not_subset_bigU_of_not_satisfiableOn hT)

/-- **Step 7 (upper bound, linear form).** If `T` is unsatisfiable, then over every semiring `K`
with `0 ≠ 1` (every field, `ZMod p` in particular) there are a linear map
`u : K^N → K^r` with `r = (2 + 3|G|)·|T|` (the restriction to `blocks(T)`) and a set `S` such that
`feat u ⁻¹' S` is an invariant of `C_b`. -/
theorem exists_invariant_preimage_of_not_satisfiableOn (K : Type*) [Semiring K] [Nontrivial K]
    {T : Finset (Fin m)} (hT : ¬ SatisfiableOn W b T) :
    ∃ (u : (Port m G → K) →ₗ[K] (Fin ((2 + 3 * Fintype.card G) * T.card) → K))
      (S : Set (Fin ((2 + 3 * Fintype.card G) * T.card) → K)),
      Invariant (curriculum W b) (feat u ⁻¹' S) :=
  exists_invariant_preimage_of_card (not_subset_bigU_of_not_satisfiableOn hT) K (card_blocks T)

/-- **Step 7 (upper bound on `r_min`).** If `T` is unsatisfiable, `r_min(K) ≤ (2 + 3|G|)·|T|` over
every semiring `K` with `0 ≠ 1`. -/
theorem rMin_le_of_not_satisfiableOn (K : Type*) [Semiring K] [Nontrivial K]
    {T : Finset (Fin m)} (hT : ¬ SatisfiableOn W b T) :
    rMin K (curriculum W b) ≤ (2 + 3 * Fintype.card G) * T.card :=
  rMin_le (exists_invariant_preimage_of_not_satisfiableOn K hT)

omit [Fintype G] [DecidableEq G] in
/-- A set of no constraints is satisfiable. -/
theorem satisfiableOn_empty : SatisfiableOn W b ∅ :=
  ⟨fun _ => 1, fun j hj => absurd hj (Finset.notMem_empty j)⟩

omit [Fintype G] [DecidableEq G] in
/-- **Unsatisfiable core** (§1.3). If `b` is unsatisfiable, its satisfiability width `s` is
defined: every set of at most `s` constraints is satisfiable and some set `T` of exactly `s + 1`
constraints is not. -/
theorem exists_core (h : ¬ Satisfiable W b) :
    ∃ (s : ℕ) (T : Finset (Fin m)), (∀ T' : Finset (Fin m), T'.card ≤ s → SatisfiableOn W b T') ∧
      T.card = s + 1 ∧ ¬ SatisfiableOn W b T := by
  classical
  have hex : ∃ k, ∃ T : Finset (Fin m), T.card = k ∧ ¬ SatisfiableOn W b T :=
    ⟨m, univ, by simp, fun ⟨x, hx⟩ => h ⟨x, fun j => hx j (Finset.mem_univ j)⟩⟩
  obtain ⟨T, hTk, hT⟩ := Nat.find_spec hex
  have hk : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, Finset.card_eq_zero] at hTk
    exact hT (hTk ▸ satisfiableOn_empty)
  refine ⟨Nat.find hex - 1, T, fun T' hT' => ?_, by omega, hT⟩
  by_contra hn
  exact Nat.find_min hex (show T'.card < Nat.find hex by omega) ⟨T', rfl, hn⟩

/-- **Theorem 1 (`F₂`), both bounds.** If `Hom(G, F₂) = 0`, every set of at most `s` constraints is
satisfiable, some set `T` of `s + 1` constraints is not (so `s` is the satisfiability width), and
every variable has degree at most `Δ`, then `⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ (2 + 3|G|)(s + 1)`. -/
theorem rMin_two_bounds (hG : NoHom G (ZMod 2)) {s Δ : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T) {T : Finset (Fin m)}
    (hT : ¬ SatisfiableOn W b T) (hTs : T.card = s + 1) (hΔ : ∀ v, varDegree W v ≤ Δ) :
    s / Δ + 1 ≤ rMin (ZMod 2) (curriculum W b) ∧
      rMin (ZMod 2) (curriculum W b) ≤ (2 + 3 * Fintype.card G) * (s + 1) := by
  refine ⟨le_rMin ⟨_, exists_invariant_preimage_of_not_satisfiableOn (ZMod 2) hT⟩
    fun r ⟨u, S, hI⟩ => div_add_one_le_of_invariant hG hs hΔ u hI, ?_⟩
  rw [← hTs]
  exact rMin_le_of_not_satisfiableOn (ZMod 2) hT

end Upper

section Analytic

/-- **`|1 + ω^i| ≤ 2 cos(π/p)` for `0 < i < p`**, with `ω = e^{2πi/p}`: writing `θ = πi/p`,
`1 + ω^i = e^{iθ}·2 cos θ`, and `|cos θ| ≤ cos(π/p)` since `π/p ≤ θ ≤ π − π/p`. -/
theorem norm_one_add_exp_pow_le {p i : ℕ} (hi0 : 0 < i) (hip : i < p) :
    ‖1 + Complex.exp (2 * π * Complex.I / p) ^ i‖ ≤ 2 * Real.cos (π / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast hi0.trans hip
  set θ : ℝ := π * i / p with hθ
  have he : Complex.exp (2 * π * Complex.I / p) ^ i =
      Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast [hθ]
    field_simp
    ring
  have h1 : 1 + Complex.exp (2 * π * Complex.I / p) ^ i =
      Complex.exp (θ * Complex.I) * (2 * Complex.cos θ) := by
    rw [he, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    rw [show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, ← Complex.ofReal_cos,
    Complex.norm_real, Complex.norm_two, Real.norm_eq_abs]
  have hpi := Real.pi_pos
  have hθ1 : π / p ≤ θ := by
    rw [hθ]
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi0
    gcongr
    exact le_mul_of_one_le_right hpi.le this
  have hθ2 : θ ≤ π - π / p := by
    have : (i : ℝ) + 1 ≤ p := by exact_mod_cast hip
    rw [hθ, le_sub_iff_add_le, ← add_div, div_le_iff₀ hp]
    nlinarith
  have hθ0 : 0 ≤ π / p := div_nonneg hpi.le hp.le
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by norm_num)
  · have := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith : π - θ ≤ π) (by linarith)
    rw [Real.cos_pi_sub] at this
    linarith
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith) hθ1

/-- `cos(π/p) ≥ 0` for `p ≥ 2`. -/
theorem cos_pi_div_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ Real.cos (π / p) := by
  have hp1 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpi := Real.pi_pos
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have : 0 ≤ π / p := div_nonneg hpi.le (by linarith)
    linarith
  · rw [div_le_div_iff₀ (by linarith) (by norm_num : (0:ℝ) < 2)]
    nlinarith

/-- `cos(π/p) ≤ 1 − 2/p²` (from `cos x = 1 − 2 sin²(x/2)` and Jordan's inequality
`sin y ≥ 2y/π` on `[0, π/2]`). -/
theorem cos_pi_div_le {p : ℕ} (hp : 1 ≤ p) : Real.cos (π / p) ≤ 1 - 2 / (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpi := Real.pi_pos
  have h1 : Real.cos (π / p) = 1 - 2 * Real.sin (π / (2 * p)) ^ 2 := by
    rw [show π / p = 2 * (π / (2 * p)) by field_simp, Real.cos_two_mul, Real.cos_sq']
    ring
  have h2 : 1 / (p : ℝ) ≤ Real.sin (π / (2 * p)) := by
    have hx : π / (2 * p) ≤ π / 2 := by
      gcongr
      linarith
    calc 1 / (p : ℝ) = 2 / π * (π / (2 * p)) := by field_simp
      _ ≤ _ := Real.mul_le_sin (by positivity) hx
  have h3 : (1 / (p : ℝ)) ^ 2 ≤ Real.sin (π / (2 * p)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  rw [h1]
  have : 2 / (p : ℝ) ^ 2 = 2 * (1 / (p : ℝ)) ^ 2 := by ring
  linarith

/-- **The analytic estimate of the counting lemma.** If `p ≥ 2` and `p² d ln p ≤ 2m`, then
`(p^d − 1)·cos(π/p)^m < 1`. Indeed `cos(π/p) ≤ 1 − 2/p² ≤ exp(−2/p²)`, so
`p^d cos(π/p)^m ≤ exp(d ln p − 2m/p²) ≤ 1`. -/
theorem sub_one_mul_cos_pow_lt {p d m : ℕ} (hp : 2 ≤ p)
    (hm : (p : ℝ) ^ 2 * d * Real.log p ≤ 2 * m) :
    ((p : ℝ) ^ d - 1) * Real.cos (π / p) ^ m < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set c := Real.cos (π / p)
  have hc0 : 0 ≤ c := cos_pi_div_nonneg hp
  have hc1 : c ≤ Real.exp (-(2 / (p : ℝ) ^ 2)) :=
    (cos_pi_div_le (by omega)).trans (by linarith [Real.add_one_le_exp (-(2 / (p : ℝ) ^ 2))])
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hkey : (p : ℝ) ^ d * c ^ m ≤ 1 := by
    calc (p : ℝ) ^ d * c ^ m ≤ Real.exp (d * Real.log p) * Real.exp (m * -(2 / (p : ℝ) ^ 2)) := by
          rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp0]
          gcongr
      _ = Real.exp (d * Real.log p - 2 * m / (p : ℝ) ^ 2) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff, sub_nonpos, le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) hlog]
  rcases (pow_nonneg hc0 m).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact one_pos
  · nlinarith

end Analytic

section Characters

variable {A : Type*} [AddCommGroup A]

/-- An additive character sends a finite sum to the product of the values. -/
theorem addChar_map_sum {ι : Type*} (ψ : AddChar A ℂ) (w : Finset ι) (v : ι → A) :
    ψ (∑ q ∈ w, v q) = ∏ q ∈ w, ψ (v q) := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | insert a w ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **The character-sum identity of the counting lemma.** For `v : ι → A` and `X : Finset ι`, the
number of subsets `w ⊆ X` with `∑_{q ∈ w} v q = t`, times `|A|`, is
`∑_ψ ψ(−t) ∏_{q ∈ X} (1 + ψ(v q))`, the sum over the additive characters `ψ : A → ℂ`. -/
theorem card_mul_card_filter_eq [Fintype A] [DecidableEq A] {ι : Type*} [DecidableEq ι]
    (X : Finset ι) (v : ι → A) (t : A) :
    (Fintype.card A : ℂ) * ((X.powerset.filter fun w => ∑ q ∈ w, v q = t).card : ℂ) =
      ∑ ψ : AddChar A ℂ, ψ (-t) * ∏ q ∈ X, (1 + ψ (v q)) := by
  simp_rw [Finset.prod_one_add, Finset.mul_sum, ← addChar_map_sum, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext w
  simp only [Finset.mem_filter, neg_add_eq_zero, eq_comm]

/-- `|1 + ψ a| ≤ 2`. -/
theorem norm_one_add_le_two [Finite A] (ψ : AddChar A ℂ) (a : A) : ‖1 + ψ a‖ ≤ 2 := by
  calc ‖1 + ψ a‖ ≤ ‖(1 : ℂ)‖ + ‖ψ a‖ := norm_add_le _ _
    _ = 2 := by rw [AddChar.norm_apply, norm_one]; norm_num

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]

/-- **`|1 + ψ a| ≤ 2 cos(π/p)` when `ψ a ≠ 1`**, over an `F_p`-space: `ψ a` is a `p`-th root of
unity `ω^i` with `0 < i < p`, `ω = e^{2πi/p}`. -/
theorem norm_one_add_le_cos (ψ : AddChar A ℂ) {a : A} (ha : ψ a ≠ 1) :
    ‖1 + ψ a‖ ≤ 2 * Real.cos (π / p) := by
  have hp := (Fact.out : p.Prime)
  have hpa : ψ a ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,
      zero_smul, AddChar.map_zero_eq_one]
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i, hip, hi⟩ := (Complex.isPrimitiveRoot_exp p hp.ne_zero).eq_pow_of_pow_eq_one hpa
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [pow_zero] at hi
      exact absurd hi.symm ha
    · exact h
  rw [← hi]
  exact norm_one_add_exp_pow_le hi0 hip

/-- **The product bound.** If `ψ(v q) ≠ 1` for at least `m` ports `q ∈ X`, then
`|∏_{q ∈ X} (1 + ψ(v q))| ≤ 2^|X| cos(π/p)^m`. -/
theorem norm_prod_one_add_le [Finite A] {ι : Type*} [DecidableEq ι] (X : Finset ι) (v : ι → A)
    (ψ : AddChar A ℂ) {m : ℕ} (hm : m ≤ (X.filter fun q => ψ (v q) ≠ 1).card) :
    ‖∏ q ∈ X, (1 + ψ (v q))‖ ≤ 2 ^ X.card * Real.cos (π / p) ^ m := by
  set c := Real.cos (π / p)
  have hc0 : 0 ≤ c := cos_pi_div_nonneg (Fact.out : p.Prime).two_le
  have hc1 : c ≤ 1 := Real.cos_le_one _
  rw [norm_prod]
  calc ∏ q ∈ X, ‖1 + ψ (v q)‖ ≤ ∏ q ∈ X, (2 * if ψ (v q) ≠ 1 then c else 1) := by
        refine Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => ?_
        split_ifs with h
        · exact norm_one_add_le_cos ψ h
        · rw [mul_one]
          exact norm_one_add_le_two ψ _
    _ = 2 ^ X.card * c ^ (X.filter fun q => ψ (v q) ≠ 1).card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
          Finset.prod_const_one, mul_one]
    _ ≤ 2 ^ X.card * c ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 hm) (by positivity)

/-- **Counting lemma, character form.** Let `A` be a finite `F_p`-space, `v : ι → A` and
`X : Finset ι`. If every nontrivial character `ψ` has `ψ(v q) ≠ 1` for at least `m` ports `q ∈ X`
and `(|A| − 1) cos(π/p)^m < 1`, then every `t ∈ A` is a subset sum `∑_{q ∈ w} v q`, `w ⊆ X`: in the
identity `card_mul_card_filter_eq`, the trivial character contributes `2^|X|` and each of the
`|A| − 1` others at most `2^|X| cos(π/p)^m` in modulus. -/
theorem exists_subset_sum_eq_of_addChar [Fintype A] [DecidableEq A] {ι : Type*} [DecidableEq ι]
    (X : Finset ι) (v : ι → A) {m : ℕ}
    (hm : ((Fintype.card A : ℝ) - 1) * Real.cos (π / p) ^ m < 1)
    (hv : ∀ ψ : AddChar A ℂ, ψ ≠ 1 → m ≤ (X.filter fun q => ψ (v q) ≠ 1).card) (t : A) :
    ∃ w ⊆ X, ∑ q ∈ w, v q = t := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have h0 : (X.powerset.filter fun w => ∑ q ∈ w, v q = t) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun w hw => hne w (Finset.mem_powerset.1 hw)
  have hid := card_mul_card_filter_eq X v t
  rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : AddChar A ℂ))] at hid
  simp only [AddChar.one_apply, one_mul] at hid
  set E := ∑ ψ ∈ (univ : Finset (AddChar A ℂ)).erase 1, ψ (-t) * ∏ q ∈ X, (1 + ψ (v q)) with hE
  have h2 : ∏ q ∈ X, (1 + (1 : ℂ)) = 2 ^ X.card := by
    rw [Finset.prod_const]
    norm_num
  rw [h2] at hid
  have hnorm : ‖E‖ = 2 ^ X.card := by
    rw [show E = -(2 ^ X.card) by linear_combination -hid, norm_neg, norm_pow, Complex.norm_two]
  have hbound : ‖E‖ ≤ ((Fintype.card A : ℝ) - 1) * (2 ^ X.card * Real.cos (π / p) ^ m) := by
    calc ‖E‖ ≤ ∑ ψ ∈ (univ : Finset (AddChar A ℂ)).erase 1,
          ‖ψ (-t) * ∏ q ∈ X, (1 + ψ (v q))‖ := norm_sum_le _ _
      _ ≤ ∑ ψ ∈ (univ : Finset (AddChar A ℂ)).erase 1,
          (2 ^ X.card * Real.cos (π / p) ^ m) := by
          refine Finset.sum_le_sum fun ψ hψ => ?_
          rw [norm_mul, AddChar.norm_apply, one_mul]
          exact norm_prod_one_add_le X v ψ (hv ψ (Finset.ne_of_mem_erase hψ))
      _ = ((Fintype.card A : ℝ) - 1) * (2 ^ X.card * Real.cos (π / p) ^ m) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            AddChar.card_eq, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hnorm] at hbound
  have h2pos : (0 : ℝ) < 2 ^ X.card := by positivity
  nlinarith

/-- **A nontrivial character is nontrivial on a hyperplane complement.** Over an `F_p`-space, the
kernel `{a : ψ a = 1}` of a character `ψ ≠ 1` is a proper subspace, so it lies in the kernel of a
nonzero linear form `ξ`: `ξ a ≠ 0` implies `ψ a ≠ 1`. -/
theorem exists_dual_of_addChar_ne_one (ψ : AddChar A ℂ) (hψ : ψ ≠ 1) :
    ∃ ξ : A →ₗ[ZMod p] ZMod p, ξ ≠ 0 ∧ ∀ a, ξ a ≠ 0 → ψ a ≠ 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let S : Submodule (ZMod p) A :=
    { carrier := {a | ψ a = 1}
      add_mem' := fun {a b} (ha : ψ a = 1) (hb : ψ b = 1) => by
        show ψ (a + b) = 1
        rw [AddChar.map_add_eq_mul, ha, hb, one_mul]
      zero_mem' := AddChar.map_zero_eq_one ψ
      smul_mem' := fun c a (ha : ψ a = 1) => by
        show ψ (c • a) = 1
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, AddChar.map_nsmul_eq_pow, ha,
          one_pow] }
  have hS : S < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 hψ
    exact hx (show x ∈ S from h ▸ Submodule.mem_top)
  obtain ⟨ξ, hξ, hle⟩ := S.exists_le_ker_of_lt_top hS
  exact ⟨ξ, hξ, fun a ha h1 => ha (LinearMap.mem_ker.1 (hle (show a ∈ S from h1)))⟩

/-- **Counting lemma, linear-form form.** Let `A` be a finite `F_p`-space, `v : ι → A` and
`X : Finset ι`. If every nonzero linear form `ξ` on `A` has `ξ(v q) ≠ 0` for at least `m` ports
`q ∈ X`, and `(|A| − 1) cos(π/p)^m < 1`, then every `t ∈ A` is a subset sum of the `v q`,
`q ∈ X`. -/
theorem exists_subset_sum_eq_of_dual [Fintype A] [DecidableEq A] {ι : Type*} [DecidableEq ι]
    (X : Finset ι) (v : ι → A) {m : ℕ}
    (hm : ((Fintype.card A : ℝ) - 1) * Real.cos (π / p) ^ m < 1)
    (hv : ∀ ξ : A →ₗ[ZMod p] ZMod p, ξ ≠ 0 → m ≤ (X.filter fun q => ξ (v q) ≠ 0).card) (t : A) :
    ∃ w ⊆ X, ∑ q ∈ w, v q = t := by
  refine exists_subset_sum_eq_of_addChar X v hm (fun ψ hψ => ?_) t
  obtain ⟨ξ, hξ, himp⟩ := exists_dual_of_addChar_ne_one (p := p) ψ hψ
  exact (hv ξ hξ).trans (Finset.card_le_card (Finset.monotone_filter_right _
    fun q _ hq => himp _ hq))

/-- **Counting lemma** (Step 2c, with the constant `1/2` in place of `2/π²`). Let `A` be a finite
`F_p`-space of dimension `d`, `v : ι → A` and `X : Finset ι`. If every nonzero linear form on `A`
is nonzero at `v q` for at least `m` ports `q ∈ X`, and `p² d ln p ≤ 2m`, then every `t ∈ A` is a
subset sum of the `v q`, `q ∈ X`. -/
theorem counting_lemma [Fintype A] [DecidableEq A] {ι : Type*} [DecidableEq ι]
    (X : Finset ι) (v : ι → A) {m : ℕ}
    (hm : (p : ℝ) ^ 2 * Module.finrank (ZMod p) A * Real.log p ≤ 2 * m)
    (hv : ∀ ξ : A →ₗ[ZMod p] ZMod p, ξ ≠ 0 → m ≤ (X.filter fun q => ξ (v q) ≠ 0).card) (t : A) :
    ∃ w ⊆ X, ∑ q ∈ w, v q = t := by
  refine exists_subset_sum_eq_of_dual X v ?_ hv t
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, Nat.cast_pow]
  exact sub_one_mul_cos_pow_lt (Fact.out : p.Prime).two_le hm

end Characters

section Fourier

variable {α : Type*} [DecidableEq α]
variable {p : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod p) M]

/-- The ports of `X` at which the linear form `ξ` is nonzero on the feature: `n_ξ(X)` is its
cardinality. -/
def formSupport (u : (α → ZMod p) →ₗ[ZMod p] M) (ξ : M →ₗ[ZMod p] ZMod p) (X : Finset α) :
    Finset α :=
  X.filter fun q => ξ (feat u {q}) ≠ 0

/-- `ξ` vanishes on `U(X \ supp_ξ(X))`. -/
theorem spanFeat_sdiff_formSupport_le_ker (u : (α → ZMod p) →ₗ[ZMod p] M)
    (ξ : M →ₗ[ZMod p] ZMod p) (X : Finset α) :
    spanFeat u (X \ formSupport u ξ X) ≤ LinearMap.ker ξ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨hqX, hqS⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hq)
  by_contra h
  exact hqS (Finset.mem_filter.2 ⟨hqX, h⟩)

variable [Fintype α]

/-- **One round of the Fourier closure** (Step 1c) with threshold `K` (`K = D′ + M` in the paper):
a linear form `ξ` with `0 < n_ξ(out) < K`, `out = univ \ Z`; the `n_ξ(out)` ports of `out` where
`ξ` is nonzero are frozen. -/
def FourierStep (u : (α → ZMod p) →ₗ[ZMod p] M) (K : ℕ) (Z Z' : Finset α) : Prop :=
  ∃ ξ : M →ₗ[ZMod p] ZMod p, 0 < (formSupport u ξ (univ \ Z)).card ∧
    (formSupport u ξ (univ \ Z)).card < K ∧ Z' = Z ∪ formSupport u ξ (univ \ Z)

/-- **The Fourier closure has stopped**: every linear form `ξ` with `n_ξ(out) > 0` has
`n_ξ(out) ≥ K`. -/
def FourierStopped (u : (α → ZMod p) →ₗ[ZMod p] M) (K : ℕ) (Z : Finset α) : Prop :=
  ∀ ξ : M →ₗ[ZMod p] ZMod p, 0 < (formSupport u ξ (univ \ Z)).card →
    K ≤ (formSupport u ξ (univ \ Z)).card

/-- **A run of the Fourier closure**: `FourierRun u K k Z` says that `Z` is reached from `∅` in `k`
rounds. -/
inductive FourierRun (u : (α → ZMod p) →ₗ[ZMod p] M) (K : ℕ) : ℕ → Finset α → Prop
  /-- The closure starts from no frozen port. -/
  | nil : FourierRun u K 0 ∅
  /-- One more round. -/
  | step {k : ℕ} {Z Z' : Finset α} : FourierRun u K k Z → FourierStep u K Z Z' →
      FourierRun u K (k + 1) Z'

/-- **Each round freezes fewer than `K` ports**: after `k` rounds, `|Z| ≤ (K − 1)·k`. -/
theorem FourierRun.card_le {u : (α → ZMod p) →ₗ[ZMod p] M} {K k : ℕ} {Z : Finset α}
    (h : FourierRun u K k Z) : Z.card ≤ (K - 1) * k := by
  induction h with
  | nil => simp
  | step _ hs ih =>
    obtain ⟨ξ, -, hlt, rfl⟩ := hs
    rw [Nat.mul_succ]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih (by omega))

variable [Fact p.Prime]

/-- **Each round lowers `ρ(out)` by at least one**: after the round `ξ` vanishes on the new
`U_out`, before it did not. -/
theorem rho_lt_of_fourierStep {u : (α → ZMod p) →ₗ[ZMod p] M} {K : ℕ} {Z Z' : Finset α}
    (h : FourierStep u K Z Z') : rho u (univ \ Z') < rho u (univ \ Z) := by
  obtain ⟨ξ, hpos, -, rfl⟩ := h
  have hout : univ \ (Z ∪ formSupport u ξ (univ \ Z)) =
      (univ \ Z) \ formSupport u ξ (univ \ Z) := by
    rw [sdiff_sdiff_left, Finset.sup_eq_union]
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.1 hpos
  obtain ⟨hq₀Z, hq₀ξ⟩ := Finset.mem_filter.1 hq₀
  have hlt : spanFeat u ((univ \ Z) \ formSupport u ξ (univ \ Z)) < spanFeat u (univ \ Z) := by
    refine lt_of_le_of_ne (spanFeat_mono u Finset.sdiff_subset) fun heq => hq₀ξ ?_
    have hmem : feat u {q₀} ∈ spanFeat u (univ \ Z) := Submodule.subset_span ⟨q₀, hq₀Z, rfl⟩
    rw [← heq] at hmem
    exact LinearMap.mem_ker.1 (spanFeat_sdiff_formSupport_le_ker u ξ _ hmem)
  rw [hout]
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- **At most `ρ(univ)` rounds**: after `k` rounds, `k + ρ(out) ≤ ρ(univ)`. -/
theorem FourierRun.add_rho_le {u : (α → ZMod p) →ₗ[ZMod p] M} {K k : ℕ} {Z : Finset α}
    (h : FourierRun u K k Z) : k + rho u (univ \ Z) ≤ rho u univ := by
  induction h with
  | nil => simp
  | step _ hs ih =>
    have := rho_lt_of_fourierStep hs
    omega

/-- From a run whose `ρ(out)` is at most `d`, the Fourier closure reaches a stopped run. -/
theorem exists_fourierRun_stopped_of_le (u : (α → ZMod p) →ₗ[ZMod p] M) (K d : ℕ) :
    ∀ {k : ℕ} {Z : Finset α}, FourierRun u K k Z → rho u (univ \ Z) ≤ d →
      ∃ k' Z', FourierRun u K k' Z' ∧ FourierStopped u K Z' := by
  induction d with
  | zero =>
    intro k Z h hd
    refine ⟨k, Z, h, fun ξ hpos => ?_⟩
    by_contra hlt
    have := rho_lt_of_fourierStep (Z' := Z ∪ formSupport u ξ (univ \ Z))
      ⟨ξ, hpos, not_le.1 hlt, rfl⟩
    omega
  | succ d ih =>
    intro k Z h hd
    by_cases hZ : FourierStopped u K Z
    · exact ⟨k, Z, h, hZ⟩
    · simp only [FourierStopped, not_forall, not_le] at hZ
      obtain ⟨ξ, hpos, hlt⟩ := hZ
      have hs : FourierStep u K Z (Z ∪ formSupport u ξ (univ \ Z)) := ⟨ξ, hpos, hlt, rfl⟩
      exact ih (h.step hs) (by have := rho_lt_of_fourierStep hs; omega)

/-- **The Fourier closure terminates.** -/
theorem exists_fourierRun_stopped (u : (α → ZMod p) →ₗ[ZMod p] M) (K : ℕ) :
    ∃ k Z, FourierRun u K k Z ∧ FourierStopped u K Z :=
  exists_fourierRun_stopped_of_le u K _ FourierRun.nil le_rfl

/-- **Step 2c: the stopped Fourier closure satisfies property (R).** Let the closure have stopped
with threshold `D + m` (`D′ + M` in the paper), let every lesson have at most `D` ports, and let
`p² ρ(univ) ln p ≤ 2m`. For a lesson `L` disjoint from `Z`, every nonzero linear form `ξ'` on
`U_out` extends to a linear form `ξ` on the target of `u`, nonzero at some `u_q`, `q ∈ out`; so
`n_ξ(out) ≥ D + m` and `n_ξ(out \ L) ≥ m`. The counting lemma, applied in `U_out` (of dimension
`ρ(out) ≤ ρ(univ)`) to the features of the ports of `out \ L`, gives `Sums(out \ L) ⊇ U_out`. -/
theorem sumsCover_of_fourierStopped {c : List (Finset α)} {u : (α → ZMod p) →ₗ[ZMod p] M}
    {D m : ℕ} {Z : Finset α} (hZ : FourierStopped u (D + m) Z) (hc : ∀ L ∈ c, L.card ≤ D)
    (hm : (p : ℝ) ^ 2 * rho u univ * Real.log p ≤ 2 * m) : SumsCover c u Z := by
  classical
  intro L hL hLZ t ht
  set U := spanFeat u (univ \ Z)
  have : Finite U := Module.finite_of_finite (ZMod p)
  let : Fintype U := Fintype.ofFinite U
  let v : α → U := fun q =>
    if h : q ∈ univ \ Z then ⟨feat u {q}, Submodule.subset_span ⟨q, h, rfl⟩⟩ else 0
  have hv : ∀ q ∈ univ \ Z, (v q : M) = feat u {q} := fun q hq => by
    simp [v, (Finset.mem_sdiff.1 hq).2]
  have hlog : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hdim : (p : ℝ) ^ 2 * Module.finrank (ZMod p) U * Real.log p ≤ 2 * m := by
    have h1 : (Module.finrank (ZMod p) U : ℝ) ≤ rho u univ := by
      exact_mod_cast rho_mono u (Finset.subset_univ _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hlog).trans hm
  have hcount : ∀ ξ' : U →ₗ[ZMod p] ZMod p, ξ' ≠ 0 →
      m ≤ (((univ \ Z) \ L).filter fun q => ξ' (v q) ≠ 0).card := by
    intro ξ' hξ'
    obtain ⟨ξ, hξ⟩ := LinearMap.exists_extend ξ'
    have hξv : ∀ q ∈ univ \ Z, ξ' (v q) = ξ (feat u {q}) := fun q hq => by
      rw [← hξ, LinearMap.comp_apply, Submodule.subtype_apply, hv q hq]
    have hpos : 0 < (formSupport u ξ (univ \ Z)).card := by
      by_contra h0
      rw [not_lt, Nat.le_zero, Finset.card_eq_zero, formSupport, Finset.filter_eq_empty_iff] at h0
      apply hξ'
      have hle : U ≤ LinearMap.ker ξ := Submodule.span_le.2 (by
        rintro _ ⟨q, hq, rfl⟩
        exact not_not.1 (h0 (Finset.mem_coe.1 hq)))
      ext ⟨y, hy⟩
      rw [← hξ, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply]
      exact hle hy
    have hK := hZ ξ hpos
    have hsub : formSupport u ξ (univ \ Z) ⊆
        (((univ \ Z) \ L).filter fun q => ξ' (v q) ≠ 0) ∪ L := by
      intro q hq
      obtain ⟨hqZ, hqξ⟩ := Finset.mem_filter.1 hq
      by_cases hqL : q ∈ L
      · exact Finset.mem_union_right _ hqL
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hqZ, hqL⟩, ?_⟩)
        rw [hξv q hqZ]
        exact hqξ
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 := hc L hL
    omega
  obtain ⟨w, hw, hwt⟩ := counting_lemma ((univ \ Z) \ L) v hdim hcount ⟨t, ht⟩
  refine ⟨w, hw, ?_⟩
  have h1 : ((∑ q ∈ w, v q : U) : M) = t := congrArg Subtype.val hwt
  rw [Submodule.coe_sum] at h1
  rw [feat_eq_sum, ← h1]
  exact Finset.sum_congr rfl fun q hq => (hv q (Finset.sdiff_subset (hw hq))).symm

end Fourier

/-! ## Theorem 2 (ii) on `C_b` -/

section Host

variable {n m : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

omit [Group G] in
/-- **Lesson sizes.** With injective scopes and variable degrees at most `Δ`, every lesson has at
most `D′ = max(Δ(|G| − 1), 5)` ports: `Var(v, g)` has `d_v(|G| − 1)` and `Con(j, a)` has `5`. -/
theorem card_ports_le (hW : ∀ j, Function.Injective (W j)) {Δ : ℕ}
    (hΔ : ∀ v, varDegree W v ≤ Δ) (ℓ : Label n m G) :
    (ports W ℓ).card ≤ max (Δ * (Fintype.card G - 1)) 5 := by
  cases ℓ with
  | var v g =>
    refine le_trans ?_ (le_max_left _ _)
    let f : Port m G → Fin m × G := fun q => (q.constraint, match q with
      | .cell _ _ h => h
      | _ => g)
    have hmaps : ∀ q ∈ ports W (.var v g),
        f q ∈ (univ.filter fun j => ∃ r, W j r = v) ×ˢ (univ.erase g) := by
      intro q hq
      rw [mem_ports] at hq
      cases q with
      | con j => simp [Label.Mem] at hq
      | sel j => simp [Label.Mem] at hq
      | cell j r h =>
        simp only [Label.Mem] at hq
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, r, hq.1⟩,
          Finset.mem_erase.2 ⟨hq.2, Finset.mem_univ _⟩⟩
    have hinj : Set.InjOn f (ports W (.var v g) : Set (Port m G)) := by
      intro q hq q' hq' hqq
      rw [Finset.mem_coe, mem_ports] at hq hq'
      cases q with
      | con j => simp [Label.Mem] at hq
      | sel j => simp [Label.Mem] at hq
      | cell j r h =>
        cases q' with
        | con j' => simp [Label.Mem] at hq'
        | sel j' => simp [Label.Mem] at hq'
        | cell j' r' h' =>
          simp only [Label.Mem] at hq hq'
          simp only [f, Port.constraint, Prod.mk.injEq] at hqq
          obtain ⟨rfl, rfl⟩ := hqq
          rw [hW j (hq.1.trans hq'.1.symm)]
    refine (Finset.card_le_card_of_injOn f hmaps hinj).trans ?_
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    exact Nat.mul_le_mul_right _ (hΔ v)
  | con j a =>
    refine le_trans ?_ (le_max_right _ _)
    have hsub : ports W (.con j a) ⊆
        insert (Port.con j) (insert (Port.sel j) (univ.image fun r => Port.cell j r (a r))) := by
      intro q hq
      rw [mem_ports] at hq
      cases q with
      | con j' =>
        simp only [Label.Mem] at hq
        rw [hq]
        exact Finset.mem_insert_self _ _
      | sel j' =>
        simp only [Label.Mem] at hq
        rw [hq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      | cell j' r h =>
        simp only [Label.Mem] at hq
        obtain ⟨rfl, rfl⟩ := hq
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩))
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_insert_le _ _).trans ?_
    refine (Nat.succ_le_succ (Finset.card_insert_le _ _)).trans ?_
    have := Finset.card_image_le (s := (univ : Finset (Fin 3)))
      (f := fun r => (Port.cell j r (a r) : Port m G))
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega

/-- Every lesson of `C_b` has at most `max(Δ(|G| − 1), 5)` ports. -/
theorem card_le_of_mem_curriculum (hW : ∀ j, Function.Injective (W j)) {Δ : ℕ}
    (hΔ : ∀ v, varDegree W v ≤ Δ) {L : Finset (Port m G)} (hL : L ∈ curriculum W b) :
    L.card ≤ max (Δ * (Fintype.card G - 1)) 5 := by
  obtain ⟨ℓ, -, rfl⟩ := mem_curriculum.1 hL
  exact card_ports_le hW hΔ ℓ

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- **Theorem 2 (ii), rank form.** Over `ZMod p` (`p` prime) with `Hom(G, F_p) = 0`: if every set
of at most `s` constraints is satisfiable, every lesson of `C_b` has at most `D` ports,
`p² ρ(univ) ln p ≤ 2M` and `ρ(univ)·(D + M − 1) ≤ s` (`ρ(univ)` the rank of `u`), then no pullback
`feat u ⁻¹' S` is an invariant of `C_b`, whatever `S`. The Fourier closure with threshold `D + M`
stops after `k ≤ ρ(univ)` rounds with `|Z| ≤ (D + M − 1)·k`, so `|T₀(Z)| ≤ s`; it satisfies (R)
(`sumsCover_of_fourierStopped`), and Steps 3–6 apply (`not_invariant_preimage_of_width`). -/
theorem not_invariant_preimage_of_fourier (hG : NoHom G (ZMod p)) {s D M : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hD : ∀ L ∈ curriculum W b, L.card ≤ D) (u : (Port m G → ZMod p) →ₗ[ZMod p] V)
    (hM : (p : ℝ) ^ 2 * rho u univ * Real.log p ≤ 2 * M)
    (hr : rho u univ * (D + M - 1) ≤ s) (S : Set V) :
    ¬ Invariant (curriculum W b) (feat u ⁻¹' S) := by
  obtain ⟨k, Z, hrun, hstop⟩ := exists_fourierRun_stopped u (D + M)
  have hk : k ≤ rho u univ := by
    have := hrun.add_rho_le
    omega
  have hZ : (touched Z).card ≤ s := by
    refine (card_touched_le Z).trans (hrun.card_le.trans ?_)
    rw [mul_comm] at hr
    exact (Nat.mul_le_mul_left _ hk).trans hr
  exact not_invariant_preimage_of_width hG hs hZ u (sumsCover_of_fourierStopped hstop hD hM) S

/-- **Theorem 2 (ii)** (`F_p`, self-contained version). Let `p` be a prime with
`Hom(G, F_p) = 0`, the scopes injective, every variable of degree at most `Δ`, and every set of at
most `s` constraints satisfiable. If `r·(D′ + ⌈p² r ln p⌉) ≤ s` with `D′ = max(Δ(|G| − 1), 5)`, no
set `{w : u(1_w) ∈ S}` with `u : F_p^N → F_p^r` is an invariant of `C_b`. -/
theorem not_invariant_preimage_fourier (hG : NoHom G (ZMod p)) {s Δ r : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hW : ∀ j, Function.Injective (W j)) (hΔ : ∀ v, varDegree W v ≤ Δ)
    (hr : r * (max (Δ * (Fintype.card G - 1)) 5 + ⌈(p : ℝ) ^ 2 * r * Real.log p⌉₊) ≤ s)
    (u : (Port m G → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p)) (S : Set (Fin r → ZMod p)) :
    ¬ Invariant (curriculum W b) (feat u ⁻¹' S) := by
  have hρ := rho_univ_le_of_fin u
  have hlog : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine not_invariant_preimage_of_fourier (M := ⌈(p : ℝ) ^ 2 * r * Real.log p⌉₊) hG hs
    (fun L hL => card_le_of_mem_curriculum hW hΔ hL) u ?_ ?_ S
  · have h1 : (rho u univ : ℝ) ≤ r := by exact_mod_cast hρ
    calc (p : ℝ) ^ 2 * rho u univ * Real.log p ≤ (p : ℝ) ^ 2 * r * Real.log p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hlog
      _ ≤ ⌈(p : ℝ) ^ 2 * r * Real.log p⌉₊ := Nat.le_ceil _
      _ ≤ 2 * (⌈(p : ℝ) ^ 2 * r * Real.log p⌉₊ : ℝ) := by
          have : (0 : ℝ) ≤ ⌈(p : ℝ) ^ 2 * r * Real.log p⌉₊ := Nat.cast_nonneg _
          linarith
  · exact (Nat.mul_le_mul hρ (Nat.sub_le _ 1)).trans hr

/-- **Theorem 2 (ii), lower-bound form.** Under the hypotheses of `not_invariant_preimage_fourier`
on `G`, `W`, `Δ` and `s`, every invariant `{w : u(1_w) ∈ S}` with `u : F_p^N → F_p^r` has
`s < r·(D′ + ⌈p² r ln p⌉)`. -/
theorem lt_of_invariant_fourier (hG : NoHom G (ZMod p)) {s Δ r : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hW : ∀ j, Function.Injective (W j)) (hΔ : ∀ v, varDegree W v ≤ Δ)
    (u : (Port m G → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p)) {S : Set (Fin r → ZMod p)}
    (hI : Invariant (curriculum W b) (feat u ⁻¹' S)) :
    s < r * (max (Δ * (Fintype.card G - 1)) 5 + ⌈(p : ℝ) ^ 2 * r * Real.log p⌉₊) :=
  not_le.1 fun hr => not_invariant_preimage_fourier hG hs hW hΔ hr u S hI

/-- **The explicit consequence of Theorem 2 (ii), arithmetic form.** If `r(2D′ + 2) ≤ s` and
`2p² r² ln p ≤ s`, then `r(D′ + ⌈p² r ln p⌉) ≤ r(D′ + 1) + p² r² ln p ≤ s`, so no set
`{w : u(1_w) ∈ S}` with `u : F_p^N → F_p^r` is an invariant of `C_b`. -/
theorem not_invariant_preimage_fourier_of_le (hG : NoHom G (ZMod p)) {s Δ r : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hW : ∀ j, Function.Injective (W j)) (hΔ : ∀ v, varDegree W v ≤ Δ)
    (h1 : r * (2 * max (Δ * (Fintype.card G - 1)) 5 + 2) ≤ s)
    (h2 : 2 * (p : ℝ) ^ 2 * r ^ 2 * Real.log p ≤ s)
    (u : (Port m G → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p)) (S : Set (Fin r → ZMod p)) :
    ¬ Invariant (curriculum W b) (feat u ⁻¹' S) := by
  refine not_invariant_preimage_fourier hG hs hW hΔ ?_ u S
  set D := max (Δ * (Fintype.card G - 1)) 5
  have hlog : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hx0 : 0 ≤ (p : ℝ) ^ 2 * r * Real.log p := by positivity
  have hceil := Nat.ceil_lt_add_one hx0
  have h1' : (r : ℝ) * (2 * D + 2) ≤ s := by exact_mod_cast h1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have key : (r : ℝ) * (D + ⌈(p : ℝ) ^ 2 * r * Real.log p⌉₊) ≤ s := by
    calc (r : ℝ) * (D + ⌈(p : ℝ) ^ 2 * r * Real.log p⌉₊)
        ≤ r * (D + ((p : ℝ) ^ 2 * r * Real.log p + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hr0
      _ = r * (2 * D + 2) / 2 + 2 * (p : ℝ) ^ 2 * r ^ 2 * Real.log p / 2 := by ring
      _ ≤ s / 2 + s / 2 := by gcongr
      _ = s := by ring
  exact_mod_cast key

/-- **`r_min(p) ≥ min(⌊s/(2D′ + 2)⌋, ⌊√(s/(2p² ln p))⌋) + 1`** (the consequence of Theorem 2 (ii)
stated after it in the paper): every invariant `{w : u(1_w) ∈ S}` with `u : F_p^N → F_p^r` has
`r` at least that bound. -/
theorem min_add_one_le_of_invariant_fourier (hG : NoHom G (ZMod p)) {s Δ r : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hW : ∀ j, Function.Injective (W j)) (hΔ : ∀ v, varDegree W v ≤ Δ)
    (u : (Port m G → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p)) {S : Set (Fin r → ZMod p)}
    (hI : Invariant (curriculum W b) (feat u ⁻¹' S)) :
    min (s / (2 * max (Δ * (Fintype.card G - 1)) 5 + 2))
      ⌊Real.sqrt (s / (2 * (p : ℝ) ^ 2 * Real.log p))⌋₊ + 1 ≤ r := by
  by_contra hlt
  rw [not_le, Nat.lt_succ_iff, le_min_iff] at hlt
  obtain ⟨ha, hb⟩ := hlt
  refine not_invariant_preimage_fourier_of_le hG hs hW hΔ ?_ ?_ u S hI
  · exact (Nat.le_div_iff_mul_le (by positivity)).1 ha
  · have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hb' := (Nat.le_floor_iff (Real.sqrt_nonneg _)).1 hb
    have hb'' := (Real.le_sqrt (Nat.cast_nonneg r) (by positivity)).1 hb'
    rw [le_div_iff₀ (by positivity)] at hb''
    linarith

/-- **Theorem 2 (ii) on `r_min(p)`, with the upper bound.** If `Hom(G, F_p) = 0`, the scopes are
injective, every variable has degree at most `Δ`, every set of at most `s` constraints is
satisfiable and some set `T` of `s + 1` constraints is not, then with `D′ = max(Δ(|G| − 1), 5)`:
`s < r_min(p)·(D′ + ⌈p² r_min(p) ln p⌉)`, `min(⌊s/(2D′ + 2)⌋, ⌊√(s/(2p² ln p))⌋) + 1 ≤ r_min(p)`,
and `r_min(p) ≤ (2 + 3|G|)(s + 1)`. -/
theorem rMin_fourier_bounds (hG : NoHom G (ZMod p)) {s Δ : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T) {T : Finset (Fin m)}
    (hT : ¬ SatisfiableOn W b T) (hTs : T.card = s + 1)
    (hW : ∀ j, Function.Injective (W j)) (hΔ : ∀ v, varDegree W v ≤ Δ) :
    s < rMin (ZMod p) (curriculum W b) * (max (Δ * (Fintype.card G - 1)) 5 +
      ⌈(p : ℝ) ^ 2 * rMin (ZMod p) (curriculum W b) * Real.log p⌉₊) ∧
    min (s / (2 * max (Δ * (Fintype.card G - 1)) 5 + 2))
      ⌊Real.sqrt (s / (2 * (p : ℝ) ^ 2 * Real.log p))⌋₊ + 1 ≤ rMin (ZMod p) (curriculum W b) ∧
    rMin (ZMod p) (curriculum W b) ≤ (2 + 3 * Fintype.card G) * (s + 1) := by
  obtain ⟨u, S, hI⟩ := hasRankInvariant_rMin
    ⟨_, exists_invariant_preimage_of_not_satisfiableOn (ZMod p) hT⟩
  refine ⟨lt_of_invariant_fourier hG hs hW hΔ u hI,
    min_add_one_le_of_invariant_fourier hG hs hW hΔ u hI, ?_⟩
  rw [← hTs]
  exact rMin_le_of_not_satisfiableOn (ZMod p) hT

end Host

/-! ## `A₅` -/

section Alternating

/-- `|A₅| = 60`. -/
theorem card_alternatingGroup_five : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {b : Fin m → alternatingGroup (Fin 5)}

/-- **Theorem 1 for `A₅`, both bounds.** If an `A₅` system is unsatisfiable and every variable has
degree at most `Δ`, its satisfiability width `s` (every set of at most `s` constraints is
satisfiable, some set of `s + 1` is not) satisfies `⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ 182(s + 1)`. -/
theorem rMin_two_bounds_alternatingGroup_five (h : ¬ Satisfiable W b) {Δ : ℕ}
    (hΔ : ∀ v, varDegree W v ≤ Δ) :
    ∃ s : ℕ, (∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T) ∧
      (∃ T : Finset (Fin m), T.card = s + 1 ∧ ¬ SatisfiableOn W b T) ∧
      s / Δ + 1 ≤ rMin (ZMod 2) (curriculum W b) ∧
      rMin (ZMod 2) (curriculum W b) ≤ 182 * (s + 1) := by
  obtain ⟨s, T, hs, hTs, hT⟩ := exists_core h
  have h2 := rMin_two_bounds (noHom_alternatingGroup_five _) hs hT hTs hΔ
  rw [card_alternatingGroup_five] at h2
  exact ⟨s, hs, ⟨T, hTs, hT⟩, h2⟩

/-- **Theorem 2 (ii) for `A₅`.** For every prime `p`, with injective scopes, variable degrees at
most `Δ` and every set of at most `s` constraints satisfiable, if
`r·(max(59Δ, 5) + ⌈p² r ln p⌉) ≤ s`, no set `{w : u(1_w) ∈ S}` with `u : F_p^N → F_p^r` is an
invariant of `C_b`. -/
theorem not_invariant_preimage_fourier_alternatingGroup_five {p : ℕ} [Fact p.Prime] {s Δ r : ℕ}
    (hs : ∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T)
    (hW : ∀ j, Function.Injective (W j)) (hΔ : ∀ v, varDegree W v ≤ Δ)
    (hr : r * (max (Δ * 59) 5 + ⌈(p : ℝ) ^ 2 * r * Real.log p⌉₊) ≤ s)
    (u : (Port m (alternatingGroup (Fin 5)) → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p))
    (S : Set (Fin r → ZMod p)) : ¬ Invariant (curriculum W b) (feat u ⁻¹' S) :=
  not_invariant_preimage_fourier (noHom_alternatingGroup_five _) hs hW hΔ
    (by rwa [card_alternatingGroup_five]) u S

/-- **Theorem 2 (ii) for `A₅` on `r_min(p)`, with the upper bound.** If an `A₅` system is
unsatisfiable, with injective scopes and variable degrees at most `Δ`, its satisfiability width
`s` satisfies, for every prime `p`,
`min(⌊s/(2·max(59Δ, 5) + 2)⌋, ⌊√(s/(2p² ln p))⌋) + 1 ≤ r_min(p) ≤ 182(s + 1)`. -/
theorem rMin_fourier_bounds_alternatingGroup_five {p : ℕ} [Fact p.Prime] (h : ¬ Satisfiable W b)
    (hW : ∀ j, Function.Injective (W j)) {Δ : ℕ} (hΔ : ∀ v, varDegree W v ≤ Δ) :
    ∃ s : ℕ, (∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T) ∧
      (∃ T : Finset (Fin m), T.card = s + 1 ∧ ¬ SatisfiableOn W b T) ∧
      min (s / (2 * max (Δ * 59) 5 + 2)) ⌊Real.sqrt (s / (2 * (p : ℝ) ^ 2 * Real.log p))⌋₊ + 1 ≤
        rMin (ZMod p) (curriculum W b) ∧
      rMin (ZMod p) (curriculum W b) ≤ 182 * (s + 1) := by
  obtain ⟨s, T, hs, hTs, hT⟩ := exists_core h
  have h2 := rMin_fourier_bounds (p := p) (noHom_alternatingGroup_five _) hs hT hTs hW hΔ
  rw [card_alternatingGroup_five] at h2
  exact ⟨s, hs, ⟨T, hTs, hT⟩, h2.2.1, h2.2.2⟩

end Alternating

end GadgetCurriculum

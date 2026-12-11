import AndFourier
import BallDecoder
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Beyond quadratics: shared multiplications and the erased letter

Formalises the deterministic and finite parts of the note "Rang au-delà des quadratiques et
décodage local du bit effacé". §1 follows the correlation with the balanced bit of a fixed port
that a circuit reusing its AND gates can reach: each new product `w = L R` of two accessible
functions at most doubles the best accessible correlation (the four-phase identity), so an
output of error `ε` needs `d ≥ log₂ (1/η) + log₂ (1 - 2ε)` directions beyond the quadratics,
and a decoder that reads `k` accessible functions jointly gains at most `½ √(2^k - 1) M`. §2
turns an average error `ε` into correctness on a whole Hamming ball of witnesses around most
centres, by a union bound over the shifts. §3 decodes, from a reference `z₀` and the visible
outputs, every witness close to `z₀`, with one output line erased. The pseudorandomness of
quadratic phases (HOST-MAP, Proposition 3.2‴D), which gives the base bound `M₀ ≤ η`, and the
expansion of random hosts stay on paper; here they are hypotheses.

Setting.
- §1. `Ω` is a finite type (the support of the visible outputs `X`), `μ : Ω → ℝ` are the
  weights of the planted law and `B : Ω → ℝ` is the target (`B = (-1)^(b(Y_j))` in the note).
  Bits are `ZMod 2`, `sgn a = (-1)^a` (`AndFourier.sgn`) and `Fn Ω = Ω → ZMod 2`.
  `phaseCorr μ B P` is `c(P) = ∑ ω, μ ω B ω (-1)^(P ω)` and `maxCorr μ B V` is
  `M(V) = max_{P ∈ V} |c(P)|` for a subspace `V` of `Fn Ω` over `F₂`. `GateRun V₀ V`: `V` is
  obtained from `V₀` by gates, each replacing the current `V` by `V ⊔ span {L R}` with
  `L, R ∈ V`; XOR, constants and fan-out are free. `extraDim V₀ V = dim V - dim V₀` is the
  note's `d_t`. For `P : Fin k → Fn Ω`, `tup P ω = (P_1(ω), …, P_k(ω))` is `T`,
  `jointMass μ B P a` is `q(a) = E[B 1_{T = a}]`, and `successProb μ b P g` is `Pr[g(T) = b]`
  for a decoder `g : F₂^k → F₂`.
- §2. `G` is a finite group, a witness is `z : Fin n → G`, and a shift `h` acts by
  coordinatewise right multiplication `z ↦ z h`. `Err : Fin m → (Fin n → G) → Prop` is the
  error event of a fixed predictor at each port (`C(j, Y_{-j}) ≠ b(Y_j)` at `z` in the note);
  `risk Err` is `ε = Pr_{z, j}[Err_j z]` for `z` uniform on `G^n` and `j` uniform on the `m`
  ports. `badCentres Err H` is the set of the `z` such that `Err_j (z h)` for some `h ∈ H` and
  some `j`; `BallDecoder.ball 1 r` is the set of the shifts of weight at most `r`.
- §3. The host map `F_H = hostMap W` (`HostMap.lean`) and the vocabulary of `BallDecoder.lean`:
  `nbhd W S = N(S)`, `bdry1 W S = ∂₁S`, `DegLE W 4`, `OneTouchExp`, `MarkClosed`, `diffSet`,
  `marks`. `NbhdExpWeak W κ` is the note's expansion `4 |N(U)| ≥ 11 |U|` for `1 ≤ |U| ≤ κ`
  (`BallDecoder.NbhdExp` is its strict form). For a reference `z₀`, an erased line `j` and
  outputs `y`, `erasedMarks W z₀ j y` is `D`: the lines where `F_H(z₀)` differs from `y`, and
  `j`; it depends only on the visible values of `y` (`erasedMarks_congr`). `lineVars W D` is
  `T₀`, the set of the variables of the lines of `D`. `ReachFrom W T₀ T`: `T` is reached from
  `T₀` by adding, one at a time, a variable that lies in at least two marked lines, the marked
  lines being `N(T)`. `NClosed W T`: every variable lying in two lines of `N(T)` is in `T`.

Main results
1. The four-phase identity (§1). **`sgn_mul_eq`** :
   `(-1)^(L R) = ½ (1 + (-1)^L + (-1)^R - (-1)^(L + R))`; **`phaseCorr_add_mul`** :
   `c(P + L R) = ½ (c(P) + c(P + L) + c(P + R) - c(P + L + R))`. `phaseCorr_sgn` :
   `c(P) = 1 - 2 Pr[P ≠ b]` for `B = (-1)^b`; `abs_phaseCorr_le_one`.
2. Doubling and the rank bound (Proposition 1). `mem_sup_span_singleton`;
   `sup_span_eq_of_mem` : a gate whose output is already accessible changes nothing;
   **`abs_le_two_mul_of_mem_sup`**, `maxCorr_sup_le` : `M(V ⊔ span {L R}) ≤ 2 M(V)` for
   `L, R ∈ V`; **`GateRun.abs_le`**, `GateRun.maxCorr_le_two_pow` : `M(V) ≤ 2^d M(V₀)` along a
   run, with `d = dim V - dim V₀`; `GateRun.maxCorr_le_min` : `M(V) ≤ min(1, 2^d η)`;
   **`GateRun.one_sub_le`** : if `P ∈ V` has `c(P) ≥ 1 - 2ε`, then `1 - 2ε ≤ 2^d η`;
   `GateRun.logb_le` : `d ≥ log₂ (1/η) + log₂ (1 - 2ε)`.
3. Joint observation (§1). `sum_jointMass_mul_chi` : `q̂(λ) = c(∑ λ_i P_i)`; `sum_walsh_sq`
   (Parseval), `sq_sum_abs_le` (Cauchy–Schwarz); `sq_sum_abs_jointMass_le` :
   `(∑ a, |q(a)|)^2 ≤ E[B]^2 + (2^k - 1) η^2`; **`sum_abs_jointMass_le`** :
   `∑ a, |q(a)| ≤ √(2^k - 1) η` when `E[B] = 0`; `sum_abs_jointMass_le_maxCorr` (the same
   with `M(V)`); `sum_abs_jointMass_le_sqrt_two_pow` (`√(2^k) η` without `E[B] = 0`).
   Advantage: `successProb_eq` : `Pr[g(T) = b] = ½ + ½ ∑ a, (-1)^(g a) q(a)`;
   `successProb_le`, `exists_successProb_eq` : the best decoder of `T` has advantage exactly
   `½ ∑ a, |q(a)|`; **`successProb_le_of_mem`** : `Pr[g(T) = b] ≤ ½ + ½ √(2^k - 1) η` for a
   balanced bit.
4. Proposition 2. `card_filter_mul_right` (`z ↦ z h` is a bijection);
   **`card_badCentres_le`** : `|badCentres Err H| ≤ |H| ∑_j |{z | Err_j z}|` for every finite
   set `H` of shifts; `hammingDist_inv_mul`, `card_bad_ball_le` : the same with `H` the ball
   of radius `r`. `hammingDist_cons_one`, `card_sphere_one`, **`card_ball_one`** :
   `|Ball(r)| = V(n, r) = ∑_{i ≤ r} C(n, i) (|G| - 1)^i`. `sum_div_card_eq` :
   `∑_j ε_j = m ε`; `one_sub_le_good`, **`one_sub_volume_le_good`** : with probability at
   least `1 - V(n, r) m ε` over the centre `z`, no `z'` within distance `r` of `z` has an error
   at any port.
5. Proposition 3. Expansion: `nbhdExpWeak_of_nbhdExp`; `three_mul_le_two_mul_card_bdry1` :
   `|∂₁U| ≥ 3|U|/2`; `oneTouchExp_of_weak`; `two_le_card_bdry1` : two one-touch lines.
   Budget: `card_nbhd_le_four_mul`; `card_lineVars_le` : `|T₀| ≤ 3 |D|`;
   `subset_nbhd_lineVars`; `card_nbhd_le_of_meets`, `card_nbhd_lineVars_le` :
   `|N(T₀)| ≤ |D| + 3 |T₀|`; `ReachFrom.card_nbhd_le` : each addition marks at most two new
   lines; **`ReachFrom.three_mul_card_le`** : `3 |T| ≤ 4 (q + |T₀|)` along a run when
   `|N(T₀)| ≤ q + 3 |T₀|` and `4 (q + |T₀|) + 3 ≤ 3 κ`; `ReachFrom.three_mul_card_le_lineVars` :
   `3 |T| ≤ 16 |D|`. Runs: `ReachFrom.superset`, `ReachFrom.subset` (a run stays inside every
   closed set containing `T₀`), `exists_reachFrom_closed`, `NClosed.markClosed`. Marking:
   `marks_subset_nbhd_diffSet`; `card_erasedMarks_le` : `q ≤ 4 d + 1`;
   **`diffSet_subset_of_nClosed`** : every closed `T ⊇ T₀` contains all the errors of `z₀`
   (from `BallDecoder.diffSet_subset_of_markClosed`). Reconstruction: **`eq_of_visible`** : if
   every nonempty `U ⊆ T` has `|∂₁U| ≥ 2`, two assignments that agree off `T` and on every
   output but `j` are equal. **`erasedDecoder`** (Proposition 3, deterministic part) : for
   `64 d + 19 ≤ 3 κ`, the end `T` of a closed run from `T₀` contains every error of `z₀`, has
   `3 |T| ≤ 16 (4 d + 1)`, and `z` is the only assignment that agrees with `z₀` off `T` and
   has the visible outputs of `z`; `erasedDecoder_eq_singleton` (the same as a set equality,
   so the erased letter is `F_H(z)_j`), `exists_erasedDecoder`.

Comparison with the note
- §1. The spaces are subspaces of the functions on the finite support `Ω`, so two functions that
  coincide on the support are one direction, as in the note. `V₀` is any subspace (the note's
  `Q₂`), and `|c| ≤ η` on `V₀` is a hypothesis. The weights `μ` and the target `B` are
  arbitrary in the identity and in the joint bounds; nonnegativity, total mass `1` and
  `|B| ≤ 1` enter only `M ≤ 1`, and total mass `1` the error and advantage forms. The induction
  is on the effective increases of dimension: a gate with `w ∈ V` changes nothing, any other
  adds exactly one dimension (`Submodule.finrank_sup_span_singleton`) and at most doubles the
  bound.
- The note's advantage `E_T |Pr[b = 1 | T] - ½|` equals `½ ∑ a, |q(a)|`; it is stated here as
  the advantage of the best decoder of `T` (`successProb_le`, `exists_successProb_eq`).
- §2. The predictor enters only through its error events `Err_j`, so the bound holds for any
  family of events. It is proved for every finite set of shifts, then for the ball of radius
  `r`, whose size `V(n, r)` is computed exactly (`59^i` for `A₅`).
- §3. The expansion is the note's non-strict `|N(S)| ≥ (11/4) |S|`. The run starts at `T₀`
  with all of `N(T₀)` marked, adds variables in any order, and ends inside every closed set
  containing `T₀`. The condition `64 d + 19 ≤ 3 κ` is the integer form of "the run stays in
  the range of the expansion": `4 (q + |T₀|) + 3 ≤ 16 q + 3 ≤ 16 (4 d + 1) + 3`; with
  `κ = ⌊δ n⌋` and `d ≤ δ n / 64` it holds for `n` large, as the note's `τ = δ/64`.
  Reconstruction is stated as uniqueness (`eq_of_visible`), as in `BallDecoder.eq_of_peelExp`:
  the visible line of `∂₁U` is the note's peeling step (`BallDecoder.eq_at_of_oneTouch`).

Not formalised
- Proposition 3.2‴D (quadratic pseudorandomness, hence `M₀ ≤ η` on random hosts) and the
  conversion of an acceptance probability into a phase error, Proposition P, random hosts and
  their expansion.
- Circuits as such: the translation of a circuit's AND gates into a `GateRun`, circuit sizes,
  the running time of the decoder, and the remarks of §1 on the `A₄` control and on the
  one-against-three test.
- The asymptotics of `V(n, r)` in §2 (`ln V(n, r) ≤ (1/2 + o(1)) √n` for `r = ⌊√n / ln n⌋`,
  the entropy bound for `r = ⌊α n⌋`), Theorem E2⁺ and the magnification question of §4.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
`NbhdExpWeak`, `OneTouchExp` and `DegLE` are hypotheses (definitions of propositions, never
postulated), as is the base bound `|c| ≤ η` on `V₀`.
-/

namespace BeyondQuadratic

open Finset AndFourier

/-! ## Part A. The four-phase identity -/

section FourPhase

/-- `sgn (x + y)` is `1` when the bits agree and `-1` otherwise. -/
theorem sgn_add_eq_ite (x y : ZMod 2) : sgn (x + y) = if x = y then 1 else -1 := by
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;> rfl

/-- **The four-phase identity.** `(-1)^(L R) = ½ (1 + (-1)^L + (-1)^R - (-1)^(L + R))`. -/
theorem sgn_mul_eq (L R : ZMod 2) :
    sgn (L * R) = (1 + sgn L + sgn R - sgn (L + R)) / 2 := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases zmod_two_cases L with rfl | rfl <;> rcases zmod_two_cases R with rfl | rfl <;>
    simp only [mul_zero, mul_one, add_zero, zero_add, h11, sgn_zero, sgn_one] <;>
    norm_num

variable {Ω : Type*} [Fintype Ω]

/-- The correlation `c(P) = E[B (-1)^P] = ∑ ω, μ ω B ω (-1)^(P ω)` on the finite weighted
space `(Ω, μ)`. -/
noncomputable def phaseCorr (μ B : Ω → ℝ) (P : Ω → ZMod 2) : ℝ :=
  ∑ ω, μ ω * B ω * sgn (P ω)

/-- **The four-phase identity for correlations** (§1):
`c(P + L R) = ½ (c(P) + c(P + L) + c(P + R) - c(P + L + R))`. -/
theorem phaseCorr_add_mul (μ B : Ω → ℝ) (P L R : Ω → ZMod 2) :
    phaseCorr μ B (P + L * R) = (phaseCorr μ B P + phaseCorr μ B (P + L) +
      phaseCorr μ B (P + R) - phaseCorr μ B (P + L + R)) / 2 := by
  simp only [phaseCorr, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun ω _ => ?_
  simp only [Pi.add_apply, Pi.mul_apply, sgn_add, sgn_mul_eq]
  ring

/-- The correlation of the zero function is `E[B]`. -/
theorem phaseCorr_zero (μ B : Ω → ℝ) : phaseCorr μ B 0 = ∑ ω, μ ω * B ω := by
  simp [phaseCorr]

/-- **Correlation and error.** For `B = (-1)^b` and weights of total mass `1`,
`c(P) = 1 - 2 Pr[P ≠ b]`. -/
theorem phaseCorr_sgn (μ : Ω → ℝ) (hμ : ∑ ω, μ ω = 1) (b P : Ω → ZMod 2) :
    phaseCorr μ (fun ω => sgn (b ω)) P = 1 - 2 * ∑ ω, if P ω = b ω then 0 else μ ω := by
  rw [phaseCorr, mul_sum, ← hμ, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_assoc, ← sgn_add, sgn_add_eq_ite]
  by_cases h : b ω = P ω
  · simp [h]
  · simp [h, Ne.symm h]
    ring

/-- With nonnegative weights of total mass `1` and `|B| ≤ 1`, `|c(P)| ≤ 1`. -/
theorem abs_phaseCorr_le_one {μ B : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ : ∑ ω, μ ω = 1)
    (hB : ∀ ω, |B ω| ≤ 1) (P : Ω → ZMod 2) : |phaseCorr μ B P| ≤ 1 := by
  rw [phaseCorr, ← hμ]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_mul, abs_sgn, mul_one, abs_of_nonneg (hμ0 ω)]
  exact mul_le_of_le_one_right (hμ0 ω) (hB ω)

end FourPhase

/-! ## Part B. Doubling and the rank bound -/

section Spaces

variable {Ω : Type*}

/-- The functions on `Ω`, a vector space over `F₂`. -/
abbrev Fn (Ω : Type*) := Ω → ZMod 2

/-- The elements of `V ⊔ span {w}` over `F₂`: those of `V` and their translates by `w`. -/
theorem mem_sup_span_singleton {V : Submodule (ZMod 2) (Fn Ω)} {w P : Fn Ω}
    (hP : P ∈ V ⊔ Submodule.span (ZMod 2) {w}) : P ∈ V ∨ ∃ Q ∈ V, P = Q + w := by
  obtain ⟨Q, hQ, x, hx, rfl⟩ := Submodule.mem_sup.1 hP
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rcases zmod_two_cases a with rfl | rfl
  · left
    simpa using hQ
  · right
    exact ⟨Q, hQ, by simp⟩

/-- If the gate's output already lies in `V`, the space does not change. -/
theorem sup_span_eq_of_mem {V : Submodule (ZMod 2) (Fn Ω)} {w : Fn Ω} (hw : w ∈ V) :
    V ⊔ Submodule.span (ZMod 2) {w} = V :=
  sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hw)

/-- **Runs of gates** (§1). `GateRun V₀ V`: `V` is reached from `V₀` by gates `w = L R` with
`L, R` in the current space, each replacing `V` by `V ⊔ span {w}`. XOR and fan-out are free. -/
inductive GateRun (V₀ : Submodule (ZMod 2) (Fn Ω)) : Submodule (ZMod 2) (Fn Ω) → Prop
  | nil : GateRun V₀ V₀
  | gate {V : Submodule (ZMod 2) (Fn Ω)} {L R : Fn Ω} : GateRun V₀ V → L ∈ V → R ∈ V →
      GateRun V₀ (V ⊔ Submodule.span (ZMod 2) {L * R})

/-- A run only enlarges the space. -/
theorem GateRun.le {V₀ V : Submodule (ZMod 2) (Fn Ω)} (h : GateRun V₀ V) : V₀ ≤ V := by
  induction h with
  | nil => exact le_rfl
  | gate _ _ _ ih => exact ih.trans le_sup_left

end Spaces

section Doubling

variable {Ω : Type*} [Fintype Ω] {μ B : Ω → ℝ}

/-- `M(V) = max_{P ∈ V} |c(P)|`. -/
noncomputable def maxCorr (μ B : Ω → ℝ) (V : Submodule (ZMod 2) (Fn Ω)) : ℝ :=
  ⨆ P : V, |phaseCorr μ B P|

/-- Every accessible correlation is at most `M(V)`. -/
theorem abs_le_maxCorr {V : Submodule (ZMod 2) (Fn Ω)} {P : Fn Ω} (hP : P ∈ V) :
    |phaseCorr μ B P| ≤ maxCorr μ B V :=
  le_ciSup (f := fun P : V => |phaseCorr μ B P|) (Set.finite_range _).bddAbove ⟨P, hP⟩

/-- A bound on every accessible correlation bounds `M(V)`. -/
theorem maxCorr_le {V : Submodule (ZMod 2) (Fn Ω)} {η : ℝ}
    (h : ∀ P ∈ V, |phaseCorr μ B P| ≤ η) : maxCorr μ B V ≤ η :=
  ciSup_le fun P => h P P.2

/-- **Doubling** (§1). If `|c| ≤ η` on `V` and `L, R ∈ V`, then `|c| ≤ 2 η` on
`V ⊔ span {L R}`. -/
theorem abs_le_two_mul_of_mem_sup {V : Submodule (ZMod 2) (Fn Ω)} {η : ℝ}
    (hV : ∀ P ∈ V, |phaseCorr μ B P| ≤ η) {L R : Fn Ω} (hL : L ∈ V) (hR : R ∈ V) {P : Fn Ω}
    (hP : P ∈ V ⊔ Submodule.span (ZMod 2) {L * R}) : |phaseCorr μ B P| ≤ 2 * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hV 0 V.zero_mem)
  rcases mem_sup_span_singleton hP with hP | ⟨Q, hQ, rfl⟩
  · linarith [hV P hP]
  · rw [phaseCorr_add_mul]
    have h1 := abs_le.1 (hV Q hQ)
    have h2 := abs_le.1 (hV _ (V.add_mem hQ hL))
    have h3 := abs_le.1 (hV _ (V.add_mem hQ hR))
    have h4 := abs_le.1 (hV _ (V.add_mem (V.add_mem hQ hL) hR))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- **Doubling for the maximum**: `M(V ⊔ span {L R}) ≤ 2 M(V)` when `L, R ∈ V`. -/
theorem maxCorr_sup_le {V : Submodule (ZMod 2) (Fn Ω)} {L R : Fn Ω} (hL : L ∈ V) (hR : R ∈ V) :
    maxCorr μ B (V ⊔ Submodule.span (ZMod 2) {L * R}) ≤ 2 * maxCorr μ B V :=
  maxCorr_le fun _ hP => abs_le_two_mul_of_mem_sup (fun _ hQ => abs_le_maxCorr hQ) hL hR hP

/-- The number `d = dim V - dim V₀` of directions beyond `V₀`. -/
noncomputable abbrev extraDim (V₀ V : Submodule (ZMod 2) (Fn Ω)) : ℕ :=
  Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₀

/-- **The rank bound** (Proposition 1). Along a run of gates, `|c| ≤ 2^d η` on `V` when
`|c| ≤ η` on `V₀`, with `d = dim V - dim V₀`: a gate whose output lies in the current space
changes nothing, any other one raises the dimension by one and at most doubles the bound. -/
theorem GateRun.abs_le {V₀ V : Submodule (ZMod 2) (Fn Ω)} (hrun : GateRun V₀ V) {η : ℝ}
    (h0 : ∀ P ∈ V₀, |phaseCorr μ B P| ≤ η) :
    ∀ P ∈ V, |phaseCorr μ B P| ≤ 2 ^ extraDim V₀ V * η := by
  induction hrun with
  | nil => simpa using h0
  | @gate V L R hrun hL hR ih =>
    by_cases hw : L * R ∈ V
    · rw [sup_span_eq_of_mem hw]
      exact ih
    · have hle := Submodule.finrank_mono hrun.le
      have hd : extraDim V₀ (V ⊔ Submodule.span (ZMod 2) {L * R}) = extraDim V₀ V + 1 := by
        rw [extraDim, extraDim, Submodule.finrank_sup_span_singleton hw]
        omega
      rw [hd, pow_succ, mul_comm _ (2 : ℝ), mul_assoc]
      exact fun P hP => abs_le_two_mul_of_mem_sup ih hL hR hP

/-- **The rank bound for the maximum**: `M(V) ≤ 2^d M(V₀)`. -/
theorem GateRun.maxCorr_le_two_pow {V₀ V : Submodule (ZMod 2) (Fn Ω)} (hrun : GateRun V₀ V) :
    maxCorr μ B V ≤ 2 ^ extraDim V₀ V * maxCorr μ B V₀ :=
  maxCorr_le (hrun.abs_le fun _ hP => abs_le_maxCorr hP)

/-- **`M_t ≤ min(1, 2^d η)`** (Proposition 1), for nonnegative weights of mass `1` and
`|B| ≤ 1`. -/
theorem GateRun.maxCorr_le_min {V₀ V : Submodule (ZMod 2) (Fn Ω)} (hrun : GateRun V₀ V)
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ : ∑ ω, μ ω = 1) (hB : ∀ ω, |B ω| ≤ 1) {η : ℝ}
    (h0 : ∀ P ∈ V₀, |phaseCorr μ B P| ≤ η) : maxCorr μ B V ≤ min 1 (2 ^ extraDim V₀ V * η) :=
  maxCorr_le fun P hP => le_min (abs_phaseCorr_le_one hμ0 hμ hB P) (hrun.abs_le h0 P hP)

/-- **Accessible correlation needs directions** (Proposition 1, consequence). If `P ∈ V` has
`c(P) ≥ 1 - 2 ε` (an output of error `ε`), then `1 - 2 ε ≤ 2^d η`. -/
theorem GateRun.one_sub_le {V₀ V : Submodule (ZMod 2) (Fn Ω)} (hrun : GateRun V₀ V) {η : ℝ}
    (h0 : ∀ P ∈ V₀, |phaseCorr μ B P| ≤ η) {P : Fn Ω} (hP : P ∈ V) {ε : ℝ}
    (hc : 1 - 2 * ε ≤ phaseCorr μ B P) : 1 - 2 * ε ≤ 2 ^ extraDim V₀ V * η :=
  hc.trans ((le_abs_self _).trans (hrun.abs_le h0 P hP))

/-- **The logarithmic form** (Proposition 1): `d ≥ log₂ (1/η) + log₂ (1 - 2ε)` for `η > 0` and
`ε < 1/2`. -/
theorem GateRun.logb_le {V₀ V : Submodule (ZMod 2) (Fn Ω)} (hrun : GateRun V₀ V) {η : ℝ}
    (hη : 0 < η) (h0 : ∀ P ∈ V₀, |phaseCorr μ B P| ≤ η) {P : Fn Ω} (hP : P ∈ V) {ε : ℝ}
    (hε : ε < 1 / 2) (hc : 1 - 2 * ε ≤ phaseCorr μ B P) :
    Real.logb 2 (1 / η) + Real.logb 2 (1 - 2 * ε) ≤ extraDim V₀ V := by
  have h := hrun.one_sub_le h0 hP hc
  have hpos : 0 < 1 - 2 * ε := by linarith
  have hle : (1 - 2 * ε) / η ≤ 2 ^ extraDim V₀ V := by rwa [div_le_iff₀ hη]
  rw [← Real.logb_mul (by positivity) hpos.ne', one_div_mul_eq_div]
  calc Real.logb 2 ((1 - 2 * ε) / η) ≤ Real.logb 2 (2 ^ extraDim V₀ V) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
    _ = extraDim V₀ V := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end Doubling

/-! ## Part C. Joint observation of accessible functions -/

section Joint

variable {Ω : Type*} [Fintype Ω] {k : ℕ}

/-- The tuple `T(ω) = (P_1(ω), …, P_k(ω))`. -/
def tup (P : Fin k → Fn Ω) (ω : Ω) : Fin k → ZMod 2 := fun i => P i ω

/-- The signed mass `q(a) = E[B 1_{T = a}]` of the tuple `T`. -/
noncomputable def jointMass (μ B : Ω → ℝ) (P : Fin k → Fn Ω) (a : Fin k → ZMod 2) : ℝ :=
  ∑ ω, if tup P ω = a then μ ω * B ω else 0

/-- **The Walsh transform of the signed mass** (§1, "Observation conjointe"):
`q̂(λ) = ∑ a, q(a) χ_λ(a) = c(∑ λ_i P_i)`. -/
theorem sum_jointMass_mul_chi (μ B : Ω → ℝ) (P : Fin k → Fn Ω) (l : Fin k → ZMod 2) :
    ∑ a, jointMass μ B P a * chi l a = phaseCorr μ B (∑ i, l i • P i) := by
  simp only [jointMass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_ite_eq]
  simp only [mem_univ, ite_true, chi, dotProduct, tup, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

/-- **Parseval for the unnormalised transform**: `∑ λ, F̂(λ)^2 = 2^k ∑ a, F(a)^2`. -/
theorem sum_walsh_sq (F : (Fin k → ZMod 2) → ℝ) :
    ∑ l, (∑ a, F a * chi l a) ^ 2 = 2 ^ k * ∑ a, F a ^ 2 := by
  have h := parseval F
  simp only [coeff, mul_pow, ← mul_sum, Fintype.card_fin] at h
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp at h
  linear_combination h

/-- The sum of `|q|` by Cauchy–Schwarz: `(∑ a, |q(a)|)^2 ≤ 2^k ∑ a, q(a)^2`. -/
theorem sq_sum_abs_le (F : (Fin k → ZMod 2) → ℝ) :
    (∑ a, |F a|) ^ 2 ≤ 2 ^ k * ∑ a, F a ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k → ZMod 2)))
    (f := fun a => |F a|)
  simpa [sq_abs, Fintype.card_fun, ZMod.card] using h

/-- The number of nonzero frequencies, `2^k - 1`, as a real number. -/
theorem card_erase_zero :
    ((univ.erase (0 : Fin k → ZMod 2)).card : ℝ) = 2 ^ k - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  ring

/-- **Joint observation, general form.** If `|c| ≤ η` on `V` and every `P_i ∈ V`, then
`(∑ a, |q(a)|)^2 ≤ E[B]^2 + (2^k - 1) η^2`. -/
theorem sq_sum_abs_jointMass_le {μ B : Ω → ℝ} {V : Submodule (ZMod 2) (Fn Ω)} {η : ℝ}
    (hV : ∀ Q ∈ V, |phaseCorr μ B Q| ≤ η) {P : Fin k → Fn Ω} (hP : ∀ i, P i ∈ V) :
    (∑ a, |jointMass μ B P a|) ^ 2 ≤ (∑ ω, μ ω * B ω) ^ 2 + (2 ^ k - 1) * η ^ 2 := by
  have hcs := sq_sum_abs_le (jointMass μ B P)
  rw [← sum_walsh_sq] at hcs
  simp_rw [sum_jointMass_mul_chi] at hcs
  rw [← add_sum_erase univ (fun l : Fin k → ZMod 2 => phaseCorr μ B (∑ i, l i • P i) ^ 2)
    (mem_univ 0)] at hcs
  have h0 : phaseCorr μ B (∑ i, (0 : Fin k → ZMod 2) i • P i) = ∑ ω, μ ω * B ω := by
    simp [phaseCorr_zero]
  have hrest : ∑ l ∈ univ.erase (0 : Fin k → ZMod 2), phaseCorr μ B (∑ i, l i • P i) ^ 2 ≤
      (2 ^ k - 1) * η ^ 2 := by
    calc _ ≤ ∑ _l ∈ univ.erase (0 : Fin k → ZMod 2), η ^ 2 := by
          refine sum_le_sum fun l _ => ?_
          have h := hV (∑ i, l i • P i) (V.sum_mem fun i _ => V.smul_mem (l i) (hP i))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = (2 ^ k - 1) * η ^ 2 := by rw [sum_const, nsmul_eq_mul, card_erase_zero]
  rw [h0] at hcs
  linarith

/-- **Joint observation** (§1). If `|c| ≤ η` on `V`, every `P_i ∈ V` and `E[B] = 0`, then
`∑ a, |q(a)| ≤ √(2^k - 1) η`. -/
theorem sum_abs_jointMass_le {μ B : Ω → ℝ} {V : Submodule (ZMod 2) (Fn Ω)} {η : ℝ}
    (hV : ∀ Q ∈ V, |phaseCorr μ B Q| ≤ η) {P : Fin k → Fn Ω} (hP : ∀ i, P i ∈ V)
    (hB : ∑ ω, μ ω * B ω = 0) :
    ∑ a, |jointMass μ B P a| ≤ Real.sqrt (2 ^ k - 1) * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hV 0 V.zero_mem)
  have h := sq_sum_abs_jointMass_le hV hP
  rw [hB, zero_pow two_ne_zero, zero_add] at h
  have hS : 0 ≤ ∑ a, |jointMass μ B P a| := sum_nonneg fun _ _ => abs_nonneg _
  have hk : (0 : ℝ) ≤ 2 ^ k - 1 := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  calc ∑ a, |jointMass μ B P a| = Real.sqrt ((∑ a, |jointMass μ B P a|) ^ 2) :=
        (Real.sqrt_sq hS).symm
    _ ≤ Real.sqrt ((2 ^ k - 1) * η ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (2 ^ k - 1) * η := by rw [Real.sqrt_mul hk, Real.sqrt_sq hη]

/-- The same with `M(V)`: `∑ a, |q(a)| ≤ √(2^k - 1) M(V)`. -/
theorem sum_abs_jointMass_le_maxCorr {μ B : Ω → ℝ} {V : Submodule (ZMod 2) (Fn Ω)}
    {P : Fin k → Fn Ω} (hP : ∀ i, P i ∈ V) (hB : ∑ ω, μ ω * B ω = 0) :
    ∑ a, |jointMass μ B P a| ≤ Real.sqrt (2 ^ k - 1) * maxCorr μ B V :=
  sum_abs_jointMass_le (fun _ hQ => abs_le_maxCorr hQ) hP hB

/-- Without `E[B] = 0`: `∑ a, |q(a)| ≤ √(2^k) η`, since `|E[B]| = |c(0)| ≤ η`. -/
theorem sum_abs_jointMass_le_sqrt_two_pow {μ B : Ω → ℝ} {V : Submodule (ZMod 2) (Fn Ω)}
    {η : ℝ} (hV : ∀ Q ∈ V, |phaseCorr μ B Q| ≤ η) {P : Fin k → Fn Ω} (hP : ∀ i, P i ∈ V) :
    ∑ a, |jointMass μ B P a| ≤ Real.sqrt (2 ^ k) * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hV 0 V.zero_mem)
  have h := sq_sum_abs_jointMass_le hV hP
  have h0 := hV 0 V.zero_mem
  rw [phaseCorr_zero, ← sq_le_sq₀ (abs_nonneg _) hη, sq_abs] at h0
  have hS : 0 ≤ ∑ a, |jointMass μ B P a| := sum_nonneg fun _ _ => abs_nonneg _
  calc ∑ a, |jointMass μ B P a| = Real.sqrt ((∑ a, |jointMass μ B P a|) ^ 2) :=
        (Real.sqrt_sq hS).symm
    _ ≤ Real.sqrt (2 ^ k * η ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt (2 ^ k) * η := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hη]

/-- The success probability `Pr[g(T) = b]` of a decoder `g` that reads `T`. -/
noncomputable def successProb (μ : Ω → ℝ) (b : Fn Ω) (P : Fin k → Fn Ω)
    (g : (Fin k → ZMod 2) → ZMod 2) : ℝ :=
  ∑ ω, if g (tup P ω) = b ω then μ ω else 0

/-- **The advantage of a decoder** (§1): for `B = (-1)^b` and weights of mass `1`,
`Pr[g(T) = b] = ½ + ½ ∑ a, (-1)^(g a) q(a)`. -/
theorem successProb_eq {μ : Ω → ℝ} (hμ : ∑ ω, μ ω = 1) (b : Fn Ω) (P : Fin k → Fn Ω)
    (g : (Fin k → ZMod 2) → ZMod 2) :
    successProb μ b P g =
      1 / 2 + 1 / 2 * ∑ a, sgn (g a) * jointMass μ (fun ω => sgn (b ω)) P a := by
  have key : ∑ a, sgn (g a) * jointMass μ (fun ω => sgn (b ω)) P a =
      phaseCorr μ (fun ω => sgn (b ω)) (fun ω => g (tup P ω)) := by
    simp only [jointMass, mul_sum, phaseCorr]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq]
    simp only [mem_univ, ite_true]
    ring
  rw [key, phaseCorr_sgn μ hμ]
  have hsum : successProb μ b P g + ∑ ω, (if g (tup P ω) = b ω then 0 else μ ω) = 1 := by
    rw [successProb, ← sum_add_distrib, ← hμ]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  linarith

/-- Every decoder has advantage at most `½ ∑ a, |q(a)|`. -/
theorem successProb_le {μ : Ω → ℝ} (hμ : ∑ ω, μ ω = 1) (b : Fn Ω) (P : Fin k → Fn Ω)
    (g : (Fin k → ZMod 2) → ZMod 2) :
    successProb μ b P g ≤ 1 / 2 + 1 / 2 * ∑ a, |jointMass μ (fun ω => sgn (b ω)) P a| := by
  rw [successProb_eq hμ]
  have : ∑ a, sgn (g a) * jointMass μ (fun ω => sgn (b ω)) P a ≤
      ∑ a, |jointMass μ (fun ω => sgn (b ω)) P a| := by
    refine sum_le_sum fun a _ => ?_
    calc _ ≤ |sgn (g a) * jointMass μ (fun ω => sgn (b ω)) P a| := le_abs_self _
      _ = _ := by rw [abs_mul, abs_sgn, one_mul]
  linarith

/-- **The optimal decoder** answers the sign of `q`: its advantage is exactly
`½ ∑ a, |q(a)|`. -/
theorem exists_successProb_eq {μ : Ω → ℝ} (hμ : ∑ ω, μ ω = 1) (b : Fn Ω) (P : Fin k → Fn Ω) :
    ∃ g, successProb μ b P g =
      1 / 2 + 1 / 2 * ∑ a, |jointMass μ (fun ω => sgn (b ω)) P a| := by
  refine ⟨fun a => if 0 ≤ jointMass μ (fun ω => sgn (b ω)) P a then 0 else 1, ?_⟩
  rw [successProb_eq hμ]
  congr 2
  refine sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [sgn_zero, one_mul, abs_of_nonneg h]
  · rw [sgn_one, abs_of_neg (not_le.1 h)]
    ring

/-- **Joint observation, advantage form** (§1). For a balanced bit (`E[(-1)^b] = 0`), if
`|c| ≤ η` on `V` and every `P_i ∈ V`, every decoder of `T` has
`Pr[g(T) = b] ≤ ½ + ½ √(2^k - 1) η`. -/
theorem successProb_le_of_mem {μ : Ω → ℝ} (hμ : ∑ ω, μ ω = 1) {b : Fn Ω}
    (hbal : ∑ ω, μ ω * sgn (b ω) = 0) {V : Submodule (ZMod 2) (Fn Ω)} {η : ℝ}
    (hV : ∀ Q ∈ V, |phaseCorr μ (fun ω => sgn (b ω)) Q| ≤ η) {P : Fin k → Fn Ω}
    (hP : ∀ i, P i ∈ V) (g : (Fin k → ZMod 2) → ZMod 2) :
    successProb μ b P g ≤ 1 / 2 + 1 / 2 * (Real.sqrt (2 ^ k - 1) * η) := by
  have h1 := successProb_le hμ b P g
  have h2 := sum_abs_jointMass_le hV hP hbal
  linarith

end Joint

/-! ## Part D. From the average error to a whole ball (Proposition 2) -/

section Risk

variable {G : Type*} [Fintype G] {n m : ℕ}

/-- The overall risk `ε = Pr_{z, j}[Err_j z]`, for `z` uniform on `G^n` and `j` uniform on the
`m` ports. -/
noncomputable def risk (Err : Fin m → (Fin n → G) → Prop) [∀ j, DecidablePred (Err j)] : ℝ :=
  (∑ j, (#(univ.filter (Err j)) : ℝ)) / (m * Fintype.card (Fin n → G))

/-- The sum of the per-port risks is `m ε`. -/
theorem sum_div_card_eq (Err : Fin m → (Fin n → G) → Prop) [∀ j, DecidablePred (Err j)] :
    (∑ j, (#(univ.filter (Err j)) : ℝ)) / Fintype.card (Fin n → G) = m * risk Err := by
  rw [risk]
  by_cases hm : m = 0
  · subst hm
    rw [univ_eq_empty, sum_empty, zero_div, Nat.cast_zero, zero_mul]
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [mul_div_assoc', mul_div_mul_left _ _ hm']

end Risk

section UnionBound

variable {G : Type*} [Group G] {n m : ℕ}

/-- `z⁻¹ z'` has weight `d(z', z)`. -/
theorem hammingDist_inv_mul [DecidableEq G] (z z' : Fin n → G) :
    hammingDist (z⁻¹ * z') 1 = hammingDist z' z := by
  unfold hammingDist
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Pi.mul_apply, Pi.inv_apply, Pi.one_apply, ne_eq,
    inv_mul_eq_one]
  exact ne_comm

/-- `d(cons a h, 1) = [a ≠ 1] + d(h, 1)`. -/
theorem hammingDist_cons_one [DecidableEq G] (a : G) (h : Fin n → G) :
    hammingDist (Fin.cons a h : Fin (n + 1) → G) 1 =
      (if a = 1 then 0 else 1) + hammingDist h 1 := by
  simp only [hammingDist, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.one_apply, ne_eq, ite_not]

/-- Right multiplication by a fixed shift is a bijection, so it preserves the size of an
event. -/
theorem card_filter_mul_right [Fintype G] (p : (Fin n → G) → Prop) [DecidablePred p]
    (h : Fin n → G) :
    #(univ.filter fun z => p (z * h)) = #(univ.filter p) := by
  rw [card_filter, card_filter]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun z => if p z then 1 else 0)

variable [Fintype G] [DecidableEq G]

/-- **The Hamming sphere**: `|{h | d(h, 1) = i}| = C(n, i) (|G| - 1)^i`. -/
theorem card_sphere_one (i : ℕ) :
    #(univ.filter fun h : Fin n → G => hammingDist h 1 = i) =
      n.choose i * (Fintype.card G - 1) ^ i := by
  induction n generalizing i with
  | zero => rcases i with _ | i <;> simp [hammingDist]
  | succ n ih =>
    rw [card_filter, ← (Fin.consEquiv fun _ => G).sum_comp]
    change ∑ p : G × (Fin n → G),
      (if hammingDist (Fin.cons p.1 p.2 : Fin (n + 1) → G) 1 = i then 1 else 0) = _
    rw [Fintype.sum_prod_type]
    simp only [hammingDist_cons_one]
    rw [← add_sum_erase _ _ (mem_univ (1 : G))]
    simp only [ite_true, zero_add]
    have hrest : ∀ a ∈ univ.erase (1 : G), (∑ h : Fin n → G,
        if (if a = 1 then 0 else 1) + hammingDist h 1 = i then 1 else 0) =
        #(univ.filter fun h : Fin n → G => 1 + hammingDist h 1 = i) := by
      intro a ha
      rw [ite_eq_right (ne_of_mem_erase ha), card_filter]
    rw [sum_congr rfl hrest, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      ← card_filter, ih, smul_eq_mul]
    rcases i with _ | i
    · simp
    · have : (univ.filter fun h : Fin n → G => 1 + hammingDist h 1 = i + 1) =
          univ.filter fun h : Fin n → G => hammingDist h 1 = i := by
        ext h
        simp only [mem_filter, mem_univ, true_and]
        omega
      rw [this, ih, Nat.choose_succ_succ', pow_succ]
      ring

/-- **The Hamming ball**: `|Ball(r)| = V(n, r) = ∑_{i ≤ r} C(n, i) (|G| - 1)^i`. -/
theorem card_ball_one (r : ℕ) :
    #(BallDecoder.ball (1 : Fin n → G) r) =
      ∑ i ∈ range (r + 1), n.choose i * (Fintype.card G - 1) ^ i := by
  rw [card_eq_sum_card_fiberwise (f := fun h => hammingDist h 1) (t := range (r + 1))
    fun h hh => mem_range.2 (Nat.lt_succ_of_le (BallDecoder.mem_ball.1 hh))]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_sphere_one i]
  congr 1
  ext h
  have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
  simp only [mem_filter, BallDecoder.mem_ball, mem_univ, true_and, and_iff_right_iff_imp]
  omega

/-- The bad centres for the shifts `H`: some shift `z h` and some port `j` with an error. -/
def badCentres (Err : Fin m → (Fin n → G) → Prop) [∀ j, DecidablePred (Err j)]
    (H : Finset (Fin n → G)) : Finset (Fin n → G) :=
  univ.filter fun z => ∃ h ∈ H, ∃ j, Err j (z * h)

/-- **Proposition 2, union bound.** For every finite set `H` of shifts,
`|{z | ∃ h ∈ H, ∃ j, Err_j(z h)}| ≤ |H| ∑_j |{z | Err_j z}|`: for each `h`, `z ↦ z h` is a
bijection, so no independence between the shifts is needed. -/
theorem card_badCentres_le (Err : Fin m → (Fin n → G) → Prop) [∀ j, DecidablePred (Err j)]
    (H : Finset (Fin n → G)) :
    #(badCentres Err H) ≤ #H * ∑ j, #(univ.filter (Err j)) := by
  have hsub : badCentres Err H ⊆
      H.biUnion fun h => univ.biUnion fun j => univ.filter fun z => Err j (z * h) := by
    intro z hz
    obtain ⟨h, hh, j, hj⟩ := (mem_filter.1 hz).2
    exact mem_biUnion.2 ⟨h, hh, mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨mem_univ _, hj⟩⟩⟩
  calc #(badCentres Err H)
      ≤ #(H.biUnion fun h => univ.biUnion fun j => univ.filter fun z => Err j (z * h)) :=
        card_le_card hsub
    _ ≤ ∑ h ∈ H, #(univ.biUnion fun j => univ.filter fun z => Err j (z * h)) :=
        card_biUnion_le
    _ ≤ ∑ _h ∈ H, ∑ j, #(univ.filter (Err j)) := by
        refine sum_le_sum fun h _ => card_biUnion_le.trans_eq (sum_congr rfl fun j _ => ?_)
        exact card_filter_mul_right (Err j) h
    _ = #H * ∑ j, #(univ.filter (Err j)) := by rw [sum_const, smul_eq_mul]

/-- **Proposition 2, ball form.** The centres `z` such that some `z'` within distance `r` has an
error at some port are at most `|Ball(r)| ∑_j |{z | Err_j z}|`. -/
theorem card_bad_ball_le (Err : Fin m → (Fin n → G) → Prop) [∀ j, DecidablePred (Err j)]
    (r : ℕ) :
    #(univ.filter fun z => ∃ z', hammingDist z' z ≤ r ∧ ∃ j, Err j z') ≤
      #(BallDecoder.ball (1 : Fin n → G) r) * ∑ j, #(univ.filter (Err j)) := by
  refine (card_le_card fun z hz => ?_).trans (card_badCentres_le Err _)
  obtain ⟨z', hz', j, hj⟩ := (mem_filter.1 hz).2
  refine mem_filter.2 ⟨mem_univ _, z⁻¹ * z', ?_, j, by rwa [mul_inv_cancel_left]⟩
  rw [BallDecoder.mem_ball, hammingDist_inv_mul]
  exact hz'

/-- **Proposition 2, probability form.** With probability at least `1 - |Ball(r)| m ε` over the
centre `z`, every `z'` within distance `r` of `z` is free of errors at every port. -/
theorem one_sub_le_good (Err : Fin m → (Fin n → G) → Prop) [∀ j, DecidablePred (Err j)]
    (r : ℕ) :
    1 - #(BallDecoder.ball (1 : Fin n → G) r) * (m * risk Err) ≤
      (#(univ.filter fun z => ∀ z', hammingDist z' z ≤ r → ∀ j, ¬ Err j z') : ℝ) /
        Fintype.card (Fin n → G) := by
  have hX : (0 : ℝ) < Fintype.card (Fin n → G) := Nat.cast_pos.2 Fintype.card_pos
  have hsplit := card_filter_add_card_filter_not (s := univ)
    (fun z : Fin n → G => ∃ z', hammingDist z' z ≤ r ∧ ∃ j, Err j z')
  have hgood : (univ.filter fun z : Fin n → G => ∀ z', hammingDist z' z ≤ r → ∀ j, ¬ Err j z') =
      univ.filter fun z => ¬ ∃ z', hammingDist z' z ≤ r ∧ ∃ j, Err j z' := by
    ext z
    simp
  rw [hgood, ← sum_div_card_eq]
  have hbad := card_bad_ball_le Err r
  rw [card_univ] at hsplit
  have hcast : ((#(univ.filter fun z : Fin n → G => ∃ z', hammingDist z' z ≤ r ∧ ∃ j, Err j z') :
      ℕ) : ℝ) ≤ #(BallDecoder.ball (1 : Fin n → G) r) * ∑ j, (#(univ.filter (Err j)) : ℝ) := by
    exact_mod_cast hbad
  have hsplit' : ((#(univ.filter fun z : Fin n → G => ∃ z', hammingDist z' z ≤ r ∧ ∃ j, Err j z') :
      ℕ) : ℝ) + (#(univ.filter fun z : Fin n → G => ¬ ∃ z', hammingDist z' z ≤ r ∧
        ∃ j, Err j z') : ℕ) = Fintype.card (Fin n → G) := by exact_mod_cast hsplit
  have hdiv : (∑ j, (#(univ.filter (Err j)) : ℝ)) / Fintype.card (Fin n → G) *
      Fintype.card (Fin n → G) = ∑ j, (#(univ.filter (Err j)) : ℝ) :=
    div_mul_cancel₀ _ hX.ne'
  rw [le_div_iff₀ hX, sub_mul, one_mul, mul_assoc, hdiv]
  linarith

/-- **Proposition 2** with `V(n, r) = ∑_{i ≤ r} C(n, i) (|G| - 1)^i` (`59^i` over `A₅`): with
probability at least `1 - V(n, r) m ε` over the centre, the predictor is correct on the whole
ball of radius `r` and at every port. -/
theorem one_sub_volume_le_good (Err : Fin m → (Fin n → G) → Prop) [∀ j, DecidablePred (Err j)]
    (r : ℕ) :
    1 - ((∑ i ∈ range (r + 1), n.choose i * (Fintype.card G - 1) ^ i : ℕ) : ℝ) * (m * risk Err) ≤
      (#(univ.filter fun z => ∀ z', hammingDist z' z ≤ r → ∀ j, ¬ Err j z') : ℝ) /
        Fintype.card (Fin n → G) := by
  rw [← card_ball_one]
  exact one_sub_le_good Err r

end UnionBound

/-! ## Part E. Decoding with a reference and one erased line (Proposition 3) -/

section Expansion

open BallDecoder RepairBound

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **The expansion of §3**, non-strict: `4 |N(U)| ≥ 11 |U|` for `1 ≤ |U| ≤ κ`. -/
def NbhdExpWeak (W : Fin m → Fin 3 → Fin n) (κ : ℕ) : Prop :=
  ∀ U : Finset (Fin n), U.Nonempty → #U ≤ κ → 11 * #U ≤ 4 * #(nbhd W U)

/-- The strict expansion `NbhdExp` of `BallDecoder.lean` implies the non-strict one. -/
theorem nbhdExpWeak_of_nbhdExp {κ : ℕ} (h : NbhdExp W κ) : NbhdExpWeak W κ :=
  fun U hU hUκ => (h U hU hUκ).le

/-- **`|∂₁U| ≥ 3|U|/2`** (§3): with at most `4` positions per variable,
`|∂₁U| ≥ 2 |N(U)| - 4 |U| ≥ (3/2) |U|`. -/
theorem three_mul_le_two_mul_card_bdry1 (hdeg : DegLE W 4) {κ : ℕ} (h : NbhdExpWeak W κ)
    {U : Finset (Fin n)} (hU : U.Nonempty) (hUκ : #U ≤ κ) : 3 * #U ≤ 2 * #(bdry1 W U) := by
  have h1 := h U hU hUκ
  have h2 := two_mul_card_nbhd_le (W := W) (S := U) fun v _ => hdeg v
  omega

/-- The non-strict expansion gives one-touch expansion. -/
theorem oneTouchExp_of_weak (hdeg : DegLE W 4) {κ : ℕ} (h : NbhdExpWeak W κ) :
    OneTouchExp W κ := by
  intro U hU hUκ
  have h1 := three_mul_le_two_mul_card_bdry1 hdeg h hU hUκ
  have h2 := hU.card_pos
  omega

/-- **Two one-touch lines** (§3, "Reconstruction"): under one-touch expansion, every nonempty
`U ⊆ T` with `|T| ≤ κ` meets at least two lines exactly once. -/
theorem two_le_card_bdry1 {κ : ℕ} (h : OneTouchExp W κ) {T : Finset (Fin n)} (hT : #T ≤ κ) :
    ∀ U ⊆ T, U.Nonempty → 2 ≤ #(bdry1 W U) := by
  intro U hUT hU
  have h1 := h U hU ((card_le_card hUT).trans hT)
  have h2 := hU.card_pos
  omega

/-- `|N(S)| ≤ 4 |S|` when every variable lies in at most `4` lines. -/
theorem card_nbhd_le_four_mul (hdeg : ∀ v, #(incident W v) ≤ 4) (S : Finset (Fin n)) :
    #(nbhd W S) ≤ 4 * #S := by
  have hsub : nbhd W S ⊆ S.biUnion (incident W) := by
    intro c hc
    obtain ⟨r, hr⟩ := mem_nbhd.1 hc
    exact mem_biUnion.2 ⟨_, hr, mem_incident.2 ⟨r, rfl⟩⟩
  calc #(nbhd W S) ≤ #(S.biUnion (incident W)) := card_le_card hsub
    _ ≤ ∑ v ∈ S, #(incident W v) := card_biUnion_le
    _ ≤ ∑ _v ∈ S, 4 := sum_le_sum fun v _ => hdeg v
    _ = 4 * #S := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The variables `T₀` of the lines of `D`. -/
def lineVars (W : Fin m → Fin 3 → Fin n) (D : Finset (Fin m)) : Finset (Fin n) :=
  D.biUnion fun c => univ.image (W c)

/-- `v ∈ T₀` iff `v` is a position of a line of `D`. -/
theorem mem_lineVars {D : Finset (Fin m)} {v : Fin n} :
    v ∈ lineVars W D ↔ ∃ c ∈ D, ∃ r, W c r = v := by
  simp [lineVars]

/-- `|T₀| ≤ 3 |D|`. -/
theorem card_lineVars_le (D : Finset (Fin m)) : #(lineVars W D) ≤ 3 * #D := by
  calc #(lineVars W D) ≤ ∑ c ∈ D, #(univ.image (W c)) := card_biUnion_le
    _ ≤ ∑ _c ∈ D, 3 := sum_le_sum fun c _ => card_image_le.trans (by simp)
    _ = 3 * #D := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Every line of `D` lies in `N(T₀)`. -/
theorem subset_nbhd_lineVars (D : Finset (Fin m)) : D ⊆ nbhd W (lineVars W D) :=
  fun c hc => mem_nbhd.2 ⟨0, mem_lineVars.2 ⟨c, hc, 0, rfl⟩⟩

/-- **Initial budget** (§3). If every variable of `S` lies in some line of `D` and in at most
`4` lines, then `|N(S)| ≤ |D| + 3 |S|`. -/
theorem card_nbhd_le_of_meets (hdeg : ∀ v, #(incident W v) ≤ 4) {D : Finset (Fin m)}
    {S : Finset (Fin n)} (hS : ∀ v ∈ S, ∃ c ∈ D, c ∈ incident W v) :
    #(nbhd W S) ≤ #D + 3 * #S := by
  have hsub : nbhd W S ⊆ D ∪ S.biUnion fun v => incident W v \ D := by
    intro c hc
    obtain ⟨r, hr⟩ := mem_nbhd.1 hc
    by_cases hcD : c ∈ D
    · exact mem_union_left _ hcD
    · exact mem_union_right _ (mem_biUnion.2 ⟨_, hr, mem_sdiff.2 ⟨mem_incident.2 ⟨r, rfl⟩, hcD⟩⟩)
  have h3 : ∀ v ∈ S, #(incident W v \ D) ≤ 3 := by
    intro v hv
    obtain ⟨c, hcD, hcv⟩ := hS v hv
    have h1 := card_sdiff_add_card_inter (incident W v) D
    have h2 : 1 ≤ #(incident W v ∩ D) := card_pos.2 ⟨c, mem_inter.2 ⟨hcv, hcD⟩⟩
    have := hdeg v
    omega
  calc #(nbhd W S) ≤ #(D ∪ S.biUnion fun v => incident W v \ D) := card_le_card hsub
    _ ≤ #D + #(S.biUnion fun v => incident W v \ D) := card_union_le _ _
    _ ≤ #D + ∑ v ∈ S, #(incident W v \ D) := Nat.add_le_add_left card_biUnion_le _
    _ ≤ #D + ∑ _v ∈ S, 3 := Nat.add_le_add_left (sum_le_sum h3) _
    _ = #D + 3 * #S := by rw [sum_const, smul_eq_mul, mul_comm]

/-- `|N(T₀)| ≤ |D| + 3 |T₀|`: every variable of `T₀` already has an incidence in `D`. -/
theorem card_nbhd_lineVars_le (hdeg : ∀ v, #(incident W v) ≤ 4) (D : Finset (Fin m)) :
    #(nbhd W (lineVars W D)) ≤ #D + 3 * #(lineVars W D) :=
  card_nbhd_le_of_meets hdeg fun v hv => by
    obtain ⟨c, hc, r, rfl⟩ := mem_lineVars.1 hv
    exact ⟨c, hc, mem_incident.2 ⟨r, rfl⟩⟩

end Expansion

section Run

open BallDecoder RepairBound

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **The marking run from `T₀`** (§3, "Marquage"). Starting from `T₀`, whose incident lines
are all marked, add one variable at a time, provided it lies in at least two marked lines
`N(T)`, and mark its lines. -/
inductive ReachFrom (W : Fin m → Fin 3 → Fin n) (T₀ : Finset (Fin n)) : Finset (Fin n) → Prop
  | base : ReachFrom W T₀ T₀
  | step {T : Finset (Fin n)} {u : Fin n} : ReachFrom W T₀ T → u ∉ T →
      2 ≤ #(nbhd W T ∩ incident W u) → ReachFrom W T₀ (insert u T)

/-- A set is closed for the run if every variable lying in two lines of `N(T)` belongs
to `T`. -/
def NClosed (W : Fin m → Fin 3 → Fin n) (T : Finset (Fin n)) : Prop :=
  ∀ u, 2 ≤ #(nbhd W T ∩ incident W u) → u ∈ T

/-- A run from `T₀` contains `T₀`. -/
theorem ReachFrom.superset {T₀ T : Finset (Fin n)} (h : ReachFrom W T₀ T) : T₀ ⊆ T := by
  induction h with
  | base => exact Subset.refl _
  | step _ _ _ ih => exact ih.trans (subset_insert _ _)

/-- A run stays inside every closed set that contains `T₀`. -/
theorem ReachFrom.subset {T₀ T T' : Finset (Fin n)} (h : ReachFrom W T₀ T) (hT' : NClosed W T')
    (h0 : T₀ ⊆ T') : T ⊆ T' := by
  induction h with
  | base => exact h0
  | step _ _ h2 ih =>
    refine insert_subset (hT' _ (h2.trans (card_le_card ?_))) ih
    exact inter_subset_inter (nbhd_mono ih) subset_rfl

/-- Some run from `T₀` ends at a closed set: take a reached set of largest size. -/
theorem exists_reachFrom_closed (W : Fin m → Fin 3 → Fin n) (T₀ : Finset (Fin n)) :
    ∃ T, ReachFrom W T₀ T ∧ NClosed W T := by
  classical
  obtain ⟨T, hT, hmax⟩ := exists_max_image (univ.filter (ReachFrom W T₀)) card
    ⟨T₀, mem_filter.2 ⟨mem_univ _, ReachFrom.base⟩⟩
  have hTr := (mem_filter.1 hT).2
  refine ⟨T, hTr, fun u hu => ?_⟩
  by_contra huT
  have := hmax _ (mem_filter.2 ⟨mem_univ _, hTr.step huT hu⟩)
  rw [card_insert_of_notMem huT] at this
  omega

/-- A closed set whose neighbourhood contains `D` is closed for `D` in the sense of
`BallDecoder.MarkClosed`. -/
theorem NClosed.markClosed {T : Finset (Fin n)} (hT : NClosed W T) {D : Finset (Fin m)}
    (hD : D ⊆ nbhd W T) : MarkClosed W D T := by
  intro u hu
  rw [union_eq_right.2 hD] at hu
  exact hT u hu

/-- **Each addition marks at most two new lines** (§3, "Budget"): if `|N(T₀)| ≤ q + 3 |T₀|`,
then `|N(T)| ≤ q + |T₀| + 2 |T|` along a run. -/
theorem ReachFrom.card_nbhd_le (hdeg : ∀ v, #(incident W v) ≤ 4) {T₀ T : Finset (Fin n)}
    {q : ℕ} (h0 : #(nbhd W T₀) ≤ q + 3 * #T₀) (h : ReachFrom W T₀ T) :
    #(nbhd W T) ≤ q + #T₀ + 2 * #T := by
  induction h with
  | base => omega
  | @step T u _ hu h2 ih =>
    rw [nbhd_insert, card_insert_of_notMem hu]
    have h3 := card_union_add_card_inter (nbhd W T) (incident W u)
    have h4 := hdeg u
    omega

/-- **Budget** (§3). Under `DegLE W 4` and `4 |N(U)| ≥ 11 |U|` for `1 ≤ |U| ≤ κ`, if
`|N(T₀)| ≤ q + 3 |T₀|` and `4 (q + |T₀|) + 3 ≤ 3 κ`, every set reached from `T₀` has
`3 |T| ≤ 4 (q + |T₀|)`: from `11 |T| ≤ 4 |N(T)| ≤ 4 (q + |T₀| + 2 |T|)`, and the run cannot
leave the range of the expansion since it grows one variable at a time. -/
theorem ReachFrom.three_mul_card_le (hdeg : DegLE W 4) {κ : ℕ} (hexp : NbhdExpWeak W κ)
    {T₀ T : Finset (Fin n)} {q : ℕ} (h0 : #(nbhd W T₀) ≤ q + 3 * #T₀)
    (hκ : 4 * (q + #T₀) + 3 ≤ 3 * κ) (h : ReachFrom W T₀ T) : 3 * #T ≤ 4 * (q + #T₀) := by
  induction h with
  | base => omega
  | @step T u hT hu h2 ih =>
    have hc := (ReachFrom.step hT hu h2).card_nbhd_le hdeg.card_incident_le h0
    have hcard := card_insert_of_notMem (s := T) hu
    have hk : #(insert u T) ≤ κ := by omega
    have he := hexp _ (insert_nonempty u T) hk
    omega

/-- **Budget from the marked lines** (§3): when `T₀` is the set of variables of the lines of
`D` and `16 |D| + 3 ≤ 3 κ`, every set reached from `T₀` has `|T| ≤ 16 |D| / 3`. -/
theorem ReachFrom.three_mul_card_le_lineVars (hdeg : DegLE W 4) {κ : ℕ}
    (hexp : NbhdExpWeak W κ) {D : Finset (Fin m)} (hκ : 16 * #D + 3 ≤ 3 * κ)
    {T : Finset (Fin n)} (h : ReachFrom W (lineVars W D) T) : 3 * #T ≤ 16 * #D := by
  have h0 := card_nbhd_lineVars_le hdeg.card_incident_le D
  have h1 := card_lineVars_le (W := W) D
  have := h.three_mul_card_le hdeg hexp h0 (by omega)
  omega

end Run

section Decoder

open BallDecoder RepairBound HostMap

variable {G : Type*} [Group G] [DecidableEq G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **The marked lines `D`** (§3): the lines where `F_H(z₀)` differs from `y`, and the erased
line `j`. Only the visible values of `y` matter (`erasedMarks_congr`). -/
def erasedMarks (W : Fin m → Fin 3 → Fin n) (z₀ : Fin n → G) (j : Fin m) (y : Fin m → G) :
    Finset (Fin m) :=
  insert j (marks W z₀ y)

/-- `D` is computed from the visible outputs. -/
theorem erasedMarks_congr {z₀ : Fin n → G} {j : Fin m} {y y' : Fin m → G}
    (h : ∀ c, c ≠ j → y c = y' c) : erasedMarks W z₀ j y = erasedMarks W z₀ j y' := by
  ext c
  by_cases hc : c = j
  · subst hc
    simp [erasedMarks]
  · simp [erasedMarks, hc, mem_marks, h c hc]

/-- A line where `F_H(z₀)` and `F_H(z)` differ meets `diffSet z z₀`. -/
theorem marks_subset_nbhd_diffSet (z z₀ : Fin n → G) :
    marks W z₀ (hostMap W z) ⊆ nbhd W (diffSet z z₀) := by
  intro c hc
  rw [mem_marks] at hc
  by_contra hcn
  apply hc
  have h : ∀ r, z₀ (W c r) = z (W c r) := fun r => by
    by_contra hne
    exact hcn (mem_nbhd.2 ⟨r, mem_diffSet.2 (Ne.symm hne)⟩)
  simp only [hostMap_apply, h]

/-- **`q ≤ 4 d + 1`** (§3, "Marquage"). -/
theorem card_erasedMarks_le (hdeg : ∀ v, #(incident W v) ≤ 4) (z z₀ : Fin n → G) (j : Fin m) :
    #(erasedMarks W z₀ j (hostMap W z)) ≤ 4 * hammingDist z z₀ + 1 := by
  calc #(erasedMarks W z₀ j (hostMap W z)) ≤ #(marks W z₀ (hostMap W z)) + 1 :=
        card_insert_le _ _
    _ ≤ #(nbhd W (diffSet z z₀)) + 1 :=
        Nat.add_le_add_right (card_le_card (marks_subset_nbhd_diffSet z z₀)) 1
    _ ≤ 4 * #(diffSet z z₀) + 1 := Nat.add_le_add_right (card_nbhd_le_four_mul hdeg _) 1
    _ = 4 * hammingDist z z₀ + 1 := by rw [card_diffSet]

/-- **All errors are marked** (§3). Under one-touch expansion up to `κ`, if
`d(z, z₀) ≤ κ`, every closed `T` that contains the variables of the lines of `D` contains
`diffSet z z₀`. This is `BallDecoder.diffSet_subset_of_markClosed`, since `D` contains every
line where `F_H(z₀) ≠ F_H(z)`, the erased one included. -/
theorem diffSet_subset_of_nClosed {κ : ℕ} (hexp : OneTouchExp W κ) {z z₀ : Fin n → G}
    {j : Fin m} (hS : hammingDist z z₀ ≤ κ) {T : Finset (Fin n)}
    (hT₀ : lineVars W (erasedMarks W z₀ j (hostMap W z)) ⊆ T) (hT : NClosed W T) :
    diffSet z z₀ ⊆ T :=
  diffSet_subset_of_markClosed hexp rfl (fun _ hc => mem_insert_of_mem (mem_marks.2 hc)) hS
    (hT.markClosed ((subset_nbhd_lineVars _).trans (nbhd_mono hT₀)))

/-- **Visible peeling** (§3, "Reconstruction"). If every nonempty `U ⊆ T` meets at least two
lines exactly once, one of them is visible, and two assignments that agree off `T` and on
every output but `j` are equal. -/
theorem eq_of_visible {j : Fin m} {T : Finset (Fin n)}
    (hT : ∀ U ⊆ T, U.Nonempty → 2 ≤ #(bdry1 W U)) {z z' : Fin n → G}
    (hzz' : ∀ i ∉ T, z i = z' i) (h : ∀ c, c ≠ j → hostMap W z c = hostMap W z' c) :
    z = z' := by
  by_contra hne
  have hsub : diffSet z z' ⊆ T := fun i hi => by
    by_contra hiT
    exact mem_diffSet.1 hi (hzz' i hiT)
  have hne' : (diffSet z z').Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact ⟨i, mem_diffSet.2 hi⟩
  obtain ⟨c, hc, hcj⟩ := exists_mem_ne (hT _ hsub hne') j
  exact hostMap_ne_of_mem_bdry1 rfl hc (h c hcj).symm

/-- **Proposition 3** (deterministic part). Under `DegLE W 4` and `4 |N(U)| ≥ 11 |U|` for
`1 ≤ |U| ≤ κ`, let `d = d(z, z₀)` with `64 d + 19 ≤ 3 κ`, let `j` be the erased line and let
`T` be the end of a closed run from the variables of the lines of `D`. Then `T` contains every
error of `z₀`, `3 |T| ≤ 16 (4 d + 1)`, and `z` is the only assignment that agrees with `z₀`
off `T` and has the visible outputs of `z`. -/
theorem erasedDecoder {κ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExpWeak W κ) {z z₀ : Fin n → G}
    {j : Fin m} (hd : 64 * hammingDist z z₀ + 19 ≤ 3 * κ) {T : Finset (Fin n)}
    (hrun : ReachFrom W (lineVars W (erasedMarks W z₀ j (hostMap W z))) T) (hT : NClosed W T) :
    diffSet z z₀ ⊆ T ∧ 3 * #T ≤ 16 * (4 * hammingDist z z₀ + 1) ∧
      ∀ z' : Fin n → G, (∀ i ∉ T, z' i = z₀ i) →
        (∀ c, c ≠ j → hostMap W z' c = hostMap W z c) → z' = z := by
  have hq := card_erasedMarks_le hdeg.card_incident_le z z₀ j
  have hcard := hrun.three_mul_card_le_lineVars hdeg hexp (by omega)
  have hTκ : #T ≤ κ := by omega
  have hone := oneTouchExp_of_weak hdeg hexp
  have hsub := diffSet_subset_of_nClosed hone (by omega) hrun.superset hT
  refine ⟨hsub, by omega, fun z' hz'0 hz' => ?_⟩
  refine eq_of_visible (j := j) (two_le_card_bdry1 hone hTκ) (fun i hi => ?_) hz'
  rw [hz'0 i hi]
  by_contra hne
  exact hi (hsub (mem_diffSet.2 (Ne.symm hne)))

/-- **Proposition 3, output set.** Under the hypotheses of `erasedDecoder`, the assignments
that agree with `z₀` off `T` and have the visible outputs of `z` are exactly `{z}`; the erased
letter is `F_H(z)_j`. -/
theorem erasedDecoder_eq_singleton {κ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExpWeak W κ)
    {z z₀ : Fin n → G} {j : Fin m} (hd : 64 * hammingDist z z₀ + 19 ≤ 3 * κ)
    {T : Finset (Fin n)}
    (hrun : ReachFrom W (lineVars W (erasedMarks W z₀ j (hostMap W z))) T) (hT : NClosed W T) :
    {z' : Fin n → G | (∀ i ∉ T, z' i = z₀ i) ∧ ∀ c, c ≠ j → hostMap W z' c = hostMap W z c} =
      {z} := by
  obtain ⟨hsub, -, huniq⟩ := erasedDecoder hdeg hexp hd hrun hT
  ext z'
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun h => huniq z' h.1 h.2, ?_⟩
  rintro rfl
  refine ⟨fun i hi => ?_, fun _ _ => rfl⟩
  by_contra hne
  exact hi (hsub (mem_diffSet.2 hne))

/-- **The decoder exists** for every reference, port and witness of the ball: some closed run
from the variables of the lines of `D` exists (`exists_reachFrom_closed`), and its end decodes
`z`. -/
theorem exists_erasedDecoder {κ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExpWeak W κ)
    {z z₀ : Fin n → G} {j : Fin m} (hd : 64 * hammingDist z z₀ + 19 ≤ 3 * κ) :
    ∃ T, ReachFrom W (lineVars W (erasedMarks W z₀ j (hostMap W z))) T ∧ NClosed W T ∧
      {z' : Fin n → G | (∀ i ∉ T, z' i = z₀ i) ∧ ∀ c, c ≠ j → hostMap W z' c = hostMap W z c} =
        {z} := by
  obtain ⟨T, hrun, hT⟩ := exists_reachFrom_closed W (lineVars W (erasedMarks W z₀ j (hostMap W z)))
  exact ⟨T, hrun, hT, erasedDecoder_eq_singleton hdeg hexp hd hrun hT⟩

end Decoder

end BeyondQuadratic

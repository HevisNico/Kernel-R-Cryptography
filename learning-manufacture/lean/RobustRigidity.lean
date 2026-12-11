import CrossNormal
import BallDecoder
import PlantedReads
import DirectProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Choose.Multinomial

/-! # Robust rigidity of the host map over `A₅`: entropy gap, puncturing and transfer

Formalises the finite and deterministic parts of the note on robust rigidity, simultaneous
puncturing and the transfer of the direct-product bound. A pair `(z, w)` of words over `A₅`
has a vertex type `ν`, a law on `K = A₅ × A₅`, and a line type `Q`, a law on `K³` whose three
marginals average to `ν`. The group core (§2): a left and a right coset of the diagonal `Δ`
meet inside `Δ` or in at most `5` points, since `|aΔ ∩ Δa| = |C(h⁻¹ g)|` and
`N_K(Δ) = Δ · (1 × Z(G)) = Δ`. The entropy core (§2): `H(Q) ≤ 3 H(ν)`,
`H(Q) ≤ 2 H(ν) + ln 60 + f(e)`, `D(Q ‖ ν⊗ν⊗ν) = 3 H(ν) - H(Q)`, and for far, quasi-satisfying
types the gap `Ψ = (4/3) H(Q) - 3 H(ν) < ln 60 - κ²/100`. The configuration count (§3): the
expected number of pairs of given types is `multinomial(n; k) multinomial(m; Q) /
multinomial(4n; 4k)`. Rigidity (§3): at a seed without far partner, `d(z, w) ≤ 2t/3`
simultaneously for every `w`; puncturing (§4): `d(z, w) ≤ 2t` off a set `S` satisfying the
local incidence condition. Transfer (§5): `Pr[at most t violated lines] ≤
δ + (100/99) 2^a e^{-r D(q‖p)}` with `q = 1 - ⌊2t/3⌋/r`, or `q = 1 - 2t/r` when punctured.

Setting.
- Laws are weights `p : α → ℝ` on finite types; `PlantedReads.IsProb p` says that they are
  nonnegative of mass one. `ent p = ∑ₓ -p(x) ln p(x)` is the entropy (natural logarithms),
  `push f p` the pushforward `f_* p`, `kld q p = ∑ₓ q(x) ln (q(x) / p(x))` the divergence and
  `binEntropy` Mathlib's binary entropy `h`. A law `Q` of triples has the marginals
  `push (·.1) Q`, `push (·.2.1) Q`, `push (·.2.2) Q`; "the marginals average to `ν`" is
  `∀ y, Q₁ y + Q₂ y + Q₃ y = 3 ν y`. `sat D x` tests `x₁ x₂ x₃ ∈ D`, so that
  `e = push (sat D) Q false` is the violation mass. `f(x) = h(x) + x ln 59`, `γ = κ²/100`,
  `α = κ³/100`.
- `diag G` is the diagonal subgroup `Δ` of `G × G` and `diagA` its finite set for `G = A₅`;
  cosets are Mathlib's `x • Δ` and `op y • Δ`, centralisers `Subgroup.centralizer {g}`. `A₅` is
  `WordGauge.A5`, with the centraliser table `CrossNormal.cl`.
- §3, the count. `fibre f y = |f⁻¹(y)|`. The slots are `Fin m × Fin 3` (ordered within a line),
  the half-edges a finite type `H` labelled by `ℓ : H → Y`, and a configuration is a bijection
  `σ : Fin m × Fin 3 ≃ H`, uniform; `lineType τ c` is the triple of labels of the line `c`,
  `mult L y` the number of slots of `L` labelled `y`. For pairs, `Y = G × G`, the half-edges
  are `Fin n × Fin 4` and the label of `(v, i)` is `y_v = (z_v, w_v)`.
- §§3–4, the host. `F_H = hostMap W`, `W : Fin m → Fin 3 → Fin n`, over any group (from
  `HostMap`); `nbhd W U` is `N_H(U)`, `bdry1 W D` the set of the lines meeting `D` exactly
  once, `DegLE W 4` says that every variable lies on at most four lines, `diffSet z w` is the
  set `D` where `z` and `w` differ (from `BallDecoder`), `incident W v` the set of the lines
  through `v` (from `RepairBound`). `NbhdExpGe W κ` is the expansion `4 |N(U)| ≥ 11 |U|` for
  `|U| ≤ κ`. `NoFarPartner W z T κ` says that every `w` with `d(F_H(z), F_H(w)) ≤ T` has
  `d(z, w) ≤ κ`: the seed `z` lies in `G_H`. `LocalInc W S` is the local incidence condition
  and `extViol W S z w` the set of the violated lines outside `E(S) = N(S)`.
- §5. `rightRoots c z w` is the set of the roots `c_i` where `w` is right. Masks, planted bits
  and coins carry the weights `κm`, `μ`, `ν` of `PlantedReads.combined_bound`; the seed is
  `z m x`, the decoder with advice `α` proposes `dec m α x`, and the advice used is `A m x`.

Main results
1. Cosets of the diagonal (§2). `leftCoset_eq_of_mem`, `rightCoset_eq_of_mem`,
   **`cosets_of_meet`** (a left and a right coset through `a` are `aΔ` and `Δa`),
   `leftCoset_of_mem`; `diag`, `mem_diag`, `card_diag`, `mem_inter_iff`, `interEquiv`;
   **`card_inter`**: `|aΔ ∩ Δa| = |C(h⁻¹ g)|` for `a = (g, h)`; `card_centralizer_conj` (the
   same as `|C(g h⁻¹)|`); **`mem_normalizer_diag`**, **`mem_normalizer_diag_iff`**
   (`N_K(Δ) = Δ · (1 × Z(G))`), **`normalizer_diag_eq`** (`N_K(Δ) = Δ` when `Z(G) = 1`). In
   `A₅`: `cl_length_le`, **`card_centralizer_le_five`**, **`center_A5`**,
   `normalizer_diag_A5`, **`inter_subset_or_card_le`** and **`coset_alternative`**: a set
   inside `xΔ ∩ Δy` lies in `Δ` or has at most `5` points.
2. Entropy (§2). `push_nonneg`, `le_push`, `sum_push`, `sum_push_mul`, `ent_push`,
   `mul_log_sub_le`, `push_pair_le_fst`, `push_pair_le_snd`; **`ent_pair_le`**
   (subadditivity); `sum_negMulLog_le`, **`ent_le_push_add`** (grouping);
   `negMulLog_add_three_le`, **`ent_marg_le`** (concavity, `∑ H(Q_i) ≤ 3 H(ν)`); `ent_bool`,
   `marg_pos`, `isProb_of_marg`, `isProb_prod3`, `push_id`; **`ent_le_three_ent`**
   (`H(Q) ≤ 3 H(ν)`); **`kld_eq`** (`D(Q ‖ ν⊗ν⊗ν) = 3 H(ν) - H(Q)`, exactly);
   **`ent_le_chain`** (chain rule through the violation indicator); `mul_log_div_ge`,
   `sum_pos_of_ac`, **`logsum_le`**; **`mul_mass_le_kld`**:
   `(1 - Q(s)) P(s) ≤ D(q ‖ p) + h(Q(s))`, the substitute for Pinsker; `ent_le_of_mass`,
   **`ent_le_of_mass_le`** (mass `≥ 1 - κ` on `M` points gives `H ≤ ln M + h(κ) + κ ln |α|`);
   `card_filter_equiv`, `card_fibre_le`, `sat`, **`ent_le_two_ent`** (the averaged chain bound
   `H(Q) ≤ 2 H(ν) + h(e) + (1 - e) ln |D| + e ln (|K| - |D|)`, in any finite group).
3. Constants (§2), for `0 < κ ≤ 1/100`. `binEntropy_le_mul` (`h(x) ≤ x (1 + ln (1/x))`),
   `mul_log_inv_le`, `sqrt_le_tenth`, `log_le_mul_log_two`; **`f_alpha_le`** (`f(α) ≤ γ`),
   **`gap_const`** (`ln 5 + h(κ) + κ ln 3600 < ln 60 - γ`), **`eta_lt`**
   (`η = α + √(3 (γ + f(α)) / 2) < κ/2`), `f_mono`; **`psi_le`**, **`psi_consequences`** (the
   algebra of `Ψ`: `ln 60 - γ ≤ H(ν) ≤ ln 60 + 3γ + 4f` and `D ≤ 3 (γ + f)`).
4. The entropy gap (§2). `exists_le_of_le_sum_mul`, `sum_sat_left`, `sum_sat_right`,
   `sum_sat_true`, **`exists_left`**, **`exists_right`** (a left and a right coset of mass
   `≥ 1 - π`), `diagA`, `card_diagA`, `card_K`, **`ent_le_chain_A5`**
   (`H(Q) ≤ 2 H(ν) + ln 60 + h(e) + e ln 59`); **`entropy_gap`**: if `ν(K \ Δ) ≥ κ` and
   `e ≤ α`, then `Ψ < ln 60 - γ`.
5. The configuration count (§3). `fibre`, `card_subtype_eq_fibre`, `fibre_comp_equiv`,
   `exists_equiv_comp`; **`card_equiv_comp`**: `∏_y k_y!` bijections carry `ℓ` to a labelling
   with the same counts; `card_equiv_eq_sum`, `card_fibre_mul`,
   **`card_fibre_eq_multinomial`** (the maps with fibre counts `k` number `multinomial(k)`);
   `lineType`, `mult`, `fibre_eq_sum_lineType`, `sum_mult`, `sum_fibre`;
   **`prob_lineCounts`**: the line types have counts `Q` with probability
   `multinomial(m; Q) / multinomial(3m; k)`; `fibre_vertex`; **`first_moment`**: the sum over
   the vertex labellings with counts `k` is
   `multinomial(n; k) multinomial(m; Q) / multinomial(4n; 4k)`.
6. Rigidity and puncturing (§§3–4). `NbhdExpGe`, `nbhdExpGe_of_nbhdExp`,
   **`three_mul_le_bdry1`** (`2 |∂₁D| ≥ 3 |D|`), `viol`, `card_viol`, `bdry1_subset_viol`
   (the latin property), **`three_mul_hammingDist_le`** (local rigidity, `3d ≤ 2t`);
   `NoFarPartner`, **`robust_rigidity`**: at a seed without far partner, `3 d(z, w) ≤ 2t` for
   every `w` with `t ≤ T`; `hammingDist_le_floor` (`d ≤ ⌊2t/3⌋`), **`eq_of_hostMap_eq`**
   (`t = 0`). `LocalInc`, `extViol`, `card_nbhd_le` (`|E(S)| ≤ 4 |S|`),
   **`hammingDist_le_ext`** (`d(F_H(w), F_H(z)) ≤ t + 4 |S|`), `extViol_piecewise` (the
   extension by `z_S` changes no external line), **`card_bdry1_inter_le`** (at most `|D|`
   one-touch lines are deleted); **`punctured_rigidity`**: `d(z, w) ≤ 2t` for every `w` equal
   to `z` on `S` with `t + 4 |S| ≤ T`; **`eq_of_extViol_empty`** (`t = 0`).
7. Transfer (§5). `rightRoots`, `le_card_rightRoots` (at most `d(z, w)` distinct roots are
   wrong); **`card_rightRoots_ge`** (at least `r - ⌊2t/3⌋` roots right),
   **`card_rightRoots_ge_punct`** (at least `r - 2t`); `prob_union_le`, **`prob_mem_le`** (from
   a count of bad seeds to a mass); **`transfer_bound`**, **`transfer_bound_punct`**:
   `Pr[at most t violated lines] ≤ δ + min {1, (100/99) 2^a e^{-r D(q‖p)}}`, through
   `PlantedReads.combined_bound`; `sub_le_cast_sub`, `q_mul_le`, `q_mul_le_punct` (the note's
   `q` satisfy the hypotheses); **`q_ge`** (`t ≤ (3/4 - ε) r` gives `q ≥ 1/2 + 2ε/3`),
   **`q_ge_punct`** (`t ≤ (1/4 - ε) r` gives `q ≥ 1/2 + 2ε`); **`advice_lower_bound`**
   (`a ln 2 ≥ r D + ln s - ln (100/99)` for a success probability `s`); `pBound_pos`,
   **`prob_subset_agree_le`** (the hypothesis on `I ⊆ C` from
   `DirectProduct.density_agreeSet_le`).

Comparison with the note
- §2, group. The note's `|Δ ∩ a⁻¹ Δ a| = |C_G(g h⁻¹)|` "up to the convention" is `card_inter`
  (`C(h⁻¹ g)`) with `card_centralizer_conj` (conjugate to `C(g h⁻¹)`). The bound `5` on the
  nontrivial centralisers is read off the table of `CrossNormal`. The alternative is stated
  for any subset of `xΔ ∩ Δy`; the masses enter in `entropy_gap`.
- §2, entropy. Correct as written. `ent_le_two_ent` averages over the three choices of the
  unknown coordinate, as in the note, for any finite group `K` and target set `D`;
  `ent_le_chain_A5` is the case `D = Δ`, `|D| = 60`, `|K| - |D| = 3540 = 60 · 59`. The
  Pinsker step is replaced by `mul_mass_le_kld` on the event `{x₁ x₂ x₃ ∉ Δ}`: with `e ≤ α` it
  gives `(1 - α) π ≤ 3 (γ + f(α)) + h(α) ≤ 7γ`, so `π` is of order `κ²` and `2π < κ` follows
  at once. The note's own bound `η < κ/2` is proved separately (`eta_lt`), as are `f(α) ≤ γ`
  (the note's `0.235`) and `ln 5 + h(κ) + κ ln 3600 < ln 60 - γ`. The averaging of the
  marginals is the hypothesis `hm`; it gives `Q ≪ ν⊗ν⊗ν` (`marg_pos`).
- §3, count. Exact, for any finite label set (`first_moment`); `4n = 3m` follows from the
  compatibility `∑_L Q_L mult(L, a) = 4 k_a` and `∑ Q = m`. The slots are ordered, as in the
  note.
- §3, rigidity. The note's `t ≤ αm` and `d < κn` become the integers `T` and `κ` of
  `NoFarPartner` and `NbhdExpGe`. `robust_rigidity` uses only `DegLE W 4`, the expansion of
  the sets of size at most `κ`, and the latin property, in any group.
- §4. As in the note, `3|D|/2 - |D| = |D|/2` gives `d ≤ 2t`. The extension by `z_S` is
  `S.piecewise z w`. The conclusion holds for every `S` with the condition, so `S` may be
  chosen after the observation.
- §5. The exceptional seeds enter as `hbad` (mass at most `δ`); `prob_mem_le` turns the note's
  count `60^n e^{-γn/2}` into the mass `e^{-γn/2}` when every value of the seed has mass at
  most `60^{-n}` (the note's uniform witness). That the approximation is right on the right
  roots is the hypothesis `hagree` of `combined_bound`, for `rightRoots`. `combined_bound`
  needs `q < 1`: the note's `q = 1` (when `t ≤ 1`) is not covered, but every `q < 1` with
  `q r ≤ r - ⌊2t/3⌋` is (`hqt`). The punctured threshold `t ≤ (1/4 - ε) r` gives
  `q ≥ 1/2 + 2ε` (`q_ge_punct`); the note gives no value.

Not formalised
- Random hosts and every asymptotic statement: the configuration model conditioned on
  simplicity, the expansion of `H` with high probability, the multinomial bounds
  `poly(n) e^{nΨ}`, the polynomial number of types, Markov's inequality over `H` and the
  intersection of the events; they enter as the hypotheses `NbhdExpGe`, `NoFarPartner` and
  `hbad`.
- Pinsker's inequality itself, absent from Mathlib; `mul_mass_le_kld` replaces it.
- §3, the remark on groups without central `3`-torsion.
- §4, the sufficient condition (centres at primal distance `≥ 3`, outside Berge `2`-cycles)
  and the greedy choice of a linear `S`; `LocalInc` is a hypothesis.
- §5, `p_B = 1/2 + o(1)` for `d = o(√B)`, the AC⁰[2] approximation (it enters as `hagree` and
  `hdp`), the decoding of the root letter into its `F₄` phase, the `o(1)` forms of the advice
  bound, and the discussion of §6.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The probabilistic properties of the host and of the circuit (expansion, the exceptional seeds,
the approximation, the direct-product bound) are explicit hypotheses of the theorems. The
finite check is by `decide +kernel`: `cl_length_le` (`60` centraliser lists).
-/

namespace RobustRigidity

open Finset Real

/-! ## Part 1. Cosets of the diagonal (§2) -/

section Cosets

open MulOpposite Pointwise Subgroup

variable {K : Type*} [Group K] (H : Subgroup K)

/-- A left coset is the left coset of each of its elements. -/
theorem leftCoset_eq_of_mem {x a : K} (ha : a ∈ x • (H : Set K)) :
    x • (H : Set K) = a • (H : Set K) := by
  rw [mem_leftCoset_iff, SetLike.mem_coe] at ha
  ext k
  rw [mem_leftCoset_iff, mem_leftCoset_iff, SetLike.mem_coe, SetLike.mem_coe,
    show a⁻¹ * k = (x⁻¹ * a)⁻¹ * (x⁻¹ * k) by group, H.mul_mem_cancel_left (H.inv_mem ha)]

/-- A right coset is the right coset of each of its elements. -/
theorem rightCoset_eq_of_mem {y a : K} (ha : a ∈ op y • (H : Set K)) :
    op y • (H : Set K) = op a • (H : Set K) := by
  rw [mem_rightCoset_iff, SetLike.mem_coe] at ha
  ext k
  rw [mem_rightCoset_iff, mem_rightCoset_iff, SetLike.mem_coe, SetLike.mem_coe,
    show k * a⁻¹ = k * y⁻¹ * (a * y⁻¹)⁻¹ by group, H.mul_mem_cancel_right (H.inv_mem ha)]

/-- **A left and a right coset that meet are `aΔ` and `Δa`** for any `a` in both. -/
theorem cosets_of_meet {x y a : K} (hx : a ∈ x • (H : Set K)) (hy : a ∈ op y • (H : Set K)) :
    x • (H : Set K) = a • (H : Set K) ∧ op y • (H : Set K) = op a • (H : Set K) :=
  ⟨leftCoset_eq_of_mem H hx, rightCoset_eq_of_mem H hy⟩

/-- The left coset of an element of the subgroup is the subgroup. -/
theorem leftCoset_of_mem {a : K} (ha : a ∈ H) : a • (H : Set K) = H := by
  ext k
  rw [mem_leftCoset_iff, SetLike.mem_coe, SetLike.mem_coe, H.mul_mem_cancel_left (H.inv_mem ha)]

end Cosets

section Diagonal

open MulOpposite Pointwise Subgroup

variable {G : Type*} [Group G]

/-- The diagonal `Δ = {(g, g)}` of `K = G × G`. -/
def diag (G : Type*) [Group G] : Subgroup (G × G) where
  carrier := {k | k.1 = k.2}
  mul_mem' {a b} (ha : a.1 = a.2) (hb : b.1 = b.2) :=
    show (a * b).1 = (a * b).2 by rw [Prod.fst_mul, Prod.snd_mul, ha, hb]
  one_mem' := rfl
  inv_mem' {a} (ha : a.1 = a.2) := show a⁻¹.1 = a⁻¹.2 by rw [Prod.fst_inv, Prod.snd_inv, ha]

/-- `k ∈ Δ` iff its two coordinates agree; in particular `(g, h) ∈ Δ` iff `g = h`. -/
theorem mem_diag {k : G × G} : k ∈ diag G ↔ k.1 = k.2 :=
  Iff.rfl

/-- Membership in `Δ` is decidable when equality in `G` is. -/
instance [DecidableEq G] : DecidablePred (· ∈ diag G) := fun _ =>
  decidable_of_iff _ mem_diag.symm

/-- `|Δ| = |G|`. -/
theorem card_diag [Fintype G] [DecidableEq G] :
    #(univ.filter fun k : G × G => k ∈ diag G) = Fintype.card G := by
  rw [← card_univ (α := G)]
  refine card_bij' (fun k _ => k.1) (fun g _ => (g, g)) (by simp) (fun g _ => by simp [mem_diag])
    (fun k hk => ?_) (by simp)
  rw [mem_filter] at hk
  exact Prod.ext rfl hk.2

/-- Membership in `aΔ ∩ Δa` for `a = (g, h)`. -/
theorem mem_inter_iff {g h : G} {k : G × G} :
    k ∈ (g, h) • (diag G : Set (G × G)) ∩ op (g, h) • (diag G : Set (G × G)) ↔
      g⁻¹ * k.1 = h⁻¹ * k.2 ∧ k.1 * g⁻¹ = k.2 * h⁻¹ := by
  rw [Set.mem_inter_iff, mem_leftCoset_iff, mem_rightCoset_iff]
  rfl

/-- The bijection `C(h⁻¹ g) ≃ aΔ ∩ Δa`, `d ↦ (g d, h d)`, for `a = (g, h)`. -/
def interEquiv (g h : G) :
    centralizer {h⁻¹ * g} ≃
      ((g, h) • (diag G : Set (G × G)) ∩ op (g, h) • (diag G : Set (G × G)) : Set (G × G)) where
  toFun d := ⟨(g * d, h * d), by
    have hd := mem_centralizer_singleton_iff.1 d.2
    rw [mem_inter_iff]
    refine ⟨by group, ?_⟩
    calc g * d * g⁻¹ = h * ((h⁻¹ * g) * d) * g⁻¹ := by group
      _ = h * (d * (h⁻¹ * g)) * g⁻¹ := by rw [← hd]
      _ = h * d * h⁻¹ := by group⟩
  invFun k := ⟨g⁻¹ * k.1.1, by
    obtain ⟨h1, h2⟩ := mem_inter_iff.1 k.2
    rw [mem_centralizer_singleton_iff]
    have e2 : k.1.2 = h * (g⁻¹ * k.1.1) := by rw [h1]; group
    have e1 : k.1.1 = g * (g⁻¹ * k.1.1) := by group
    rw [e1, e2] at h2
    calc g⁻¹ * k.1.1 * (h⁻¹ * g) = h⁻¹ * (h * (g⁻¹ * k.1.1) * h⁻¹) * g := by group
      _ = h⁻¹ * (g * (g⁻¹ * k.1.1) * g⁻¹) * g := by rw [← h2]
      _ = h⁻¹ * g * (g⁻¹ * k.1.1) := by group⟩
  left_inv d := by ext; simp
  right_inv k := by
    obtain ⟨h1, _⟩ := mem_inter_iff.1 k.2
    ext
    · simp
    · simp only
      rw [← mul_assoc, show h * g⁻¹ * k.1.1 = h * (g⁻¹ * k.1.1) by group, h1]
      group

/-- **`|aΔ ∩ Δa| = |C_G(h⁻¹ g)|`** for `a = (g, h)`. -/
theorem card_inter (g h : G) :
    Nat.card ((g, h) • (diag G : Set (G × G)) ∩ op (g, h) • (diag G : Set (G × G)) : Set _) =
      Nat.card (centralizer {h⁻¹ * g}) :=
  (Nat.card_congr (interEquiv g h)).symm

/-- `C(h⁻¹ g)` and `C(g h⁻¹)` are conjugate, so `|aΔ ∩ Δa| = |C_G(g h⁻¹)|` as well. -/
theorem card_centralizer_conj (g h : G) :
    Nat.card (centralizer {h⁻¹ * g}) = Nat.card (centralizer {g * h⁻¹}) := by
  refine Nat.card_congr ((MulAut.conj h).toEquiv.subtypeEquiv fun d => ?_)
  rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
  constructor
  · intro hd
    calc h * d * h⁻¹ * (g * h⁻¹) = h * (d * (h⁻¹ * g)) * h⁻¹ := by group
      _ = h * (h⁻¹ * g * d) * h⁻¹ := by rw [hd]
      _ = g * h⁻¹ * (h * d * h⁻¹) := by group
  · intro hd
    calc d * (h⁻¹ * g) = h⁻¹ * (h * d * h⁻¹ * (g * h⁻¹)) * h := by group
      _ = h⁻¹ * (g * h⁻¹ * (h * d * h⁻¹)) * h := by rw [hd]
      _ = h⁻¹ * g * d := by group

/-- **The normaliser of the diagonal**: `(g, h)` normalises `Δ` iff `h⁻¹ g` is central. -/
theorem mem_normalizer_diag {g h : G} :
    (g, h) ∈ normalizer (diag G : Set (G × G)) ↔ h⁻¹ * g ∈ center G := by
  rw [mem_normalizer_iff, mem_center_iff]
  constructor
  · intro H d
    have := (H (d, d)).1 rfl
    simp only [mem_diag, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv] at this
    calc d * (h⁻¹ * g) = h⁻¹ * (h * d * h⁻¹) * g := by group
      _ = h⁻¹ * (g * d * g⁻¹) * g := by rw [this]
      _ = h⁻¹ * g * d := by group
  · intro H k
    simp only [mem_diag, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
    have e : g * k.1 * g⁻¹ = h * k.1 * h⁻¹ := by
      calc g * k.1 * g⁻¹ = h * (k.1 * (h⁻¹ * g)) * g⁻¹ := by rw [H k.1]; group
        _ = h * k.1 * h⁻¹ := by group
    rw [e]
    constructor
    · intro hk; rw [hk]
    · intro hk; simpa using hk

/-- **`N_K(Δ) = Δ · (1 × Z(G))`**: `(g, h)` normalises `Δ` iff it is `d (1, c)` with `d ∈ Δ` and
`c` central. -/
theorem mem_normalizer_diag_iff {g h : G} :
    (g, h) ∈ normalizer (diag G : Set (G × G)) ↔
      ∃ d ∈ diag G, ∃ c ∈ center G, (g, h) = d * (1, c) := by
  rw [mem_normalizer_diag]
  constructor
  · intro H
    refine ⟨(g, g), rfl, g⁻¹ * h, ?_, by simp⟩
    have := (center G).inv_mem H
    simpa using this
  · rintro ⟨d, hd, c, hc, he⟩
    simp only [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, mul_one] at he
    rw [he.1, he.2, ← mem_diag.1 hd, show (d.1 * c)⁻¹ * d.1 = c⁻¹ by group]
    exact (center G).inv_mem hc

/-- **With a trivial centre, `N_K(Δ) = Δ`.** -/
theorem normalizer_diag_eq (hZ : center G = ⊥) :
    normalizer (diag G : Set (G × G)) = diag G := by
  ext ⟨g, h⟩
  rw [mem_normalizer_diag, hZ, mem_bot, mem_diag, inv_mul_eq_one, eq_comm]

end Diagonal

section A5

open MulOpposite Pointwise Subgroup WordGauge CrossNormal

/-- The non-identity indices have centraliser lists of length at most `5`. -/
theorem cl_length_le : ∀ i : Fin 60, i ≠ 59 → (cl i).length ≤ 5 := by
  decide +kernel

/-- **In `A₅` every non-identity element has a centraliser of order at most `5`.** -/
theorem card_centralizer_le_five {g : A5} (hg : g ≠ 1) : Nat.card (centralizer {g}) ≤ 5 := by
  rw [card_centralizer]
  exact cl_length_le _ fun h => hg ((idx_eq_iff g).1 h)

/-- **`Z(A₅) = 1`.** -/
theorem center_A5 : center A5 = ⊥ := by
  rw [eq_bot_iff_forall]
  intro g hg
  by_contra h1
  have h5 := card_centralizer_le_five h1
  have htop : centralizer {g} = ⊤ := by
    rw [eq_top_iff]
    intro k _
    rw [mem_centralizer_singleton_iff]
    exact (mem_center_iff.1 hg k)
  rw [htop, card_top, Nat.card_eq_fintype_card, card_A5] at h5
  omega

/-- `N(Δ) = Δ` in `A₅ × A₅`. -/
theorem normalizer_diag_A5 : normalizer (diag A5 : Set (A5 × A5)) = diag A5 :=
  normalizer_diag_eq center_A5

/-- **The coset alternative in `A₅ × A₅`.** A left coset and a right coset of `Δ` meet either
inside `Δ` or in at most `5` points. -/
theorem inter_subset_or_card_le (x y : A5 × A5) :
    x • (diag A5 : Set (A5 × A5)) ∩ op y • (diag A5 : Set (A5 × A5)) ⊆ diag A5 ∨
      Nat.card (x • (diag A5 : Set (A5 × A5)) ∩ op y • (diag A5 : Set (A5 × A5)) : Set _) ≤
        5 := by
  rcases (x • (diag A5 : Set (A5 × A5)) ∩ op y • (diag A5 : Set (A5 × A5))).eq_empty_or_nonempty
    with h | ⟨a, ha⟩
  · right
    rw [h]
    simp
  obtain ⟨hx, hy⟩ := cosets_of_meet (diag A5) ha.1 ha.2
  rw [hx, hy]
  by_cases had : a ∈ diag A5
  · left
    rw [leftCoset_of_mem _ had]
    exact Set.inter_subset_left
  · right
    obtain ⟨g, h⟩ := a
    rw [card_inter]
    refine card_centralizer_le_five fun e => had ?_
    rw [mem_diag, eq_comm, ← inv_mul_eq_one]
    exact e

/-- **The coset alternative for a subset**: a set inside `xΔ ∩ Δy` lies in `Δ` or has at most
`5` points. -/
theorem coset_alternative {x y : A5 × A5} {S : Set (A5 × A5)}
    (hS : S ⊆ x • (diag A5 : Set (A5 × A5)) ∩ op y • (diag A5 : Set (A5 × A5))) :
    S ⊆ diag A5 ∨ Nat.card S ≤ 5 := by
  rcases inter_subset_or_card_le x y with h | h
  · exact Or.inl (hS.trans h)
  · exact Or.inr ((Nat.card_mono (Set.toFinite _) hS).trans h)

end A5

/-! ## Part 2. Entropy (§2) -/

section Entropy

variable {α β γ : Type*} [Fintype α]

/-- The entropy `H(p) = ∑ₓ -p(x) ln p(x)` of a weight on a finite type. -/
noncomputable def ent (p : α → ℝ) : ℝ :=
  ∑ x, negMulLog (p x)

/-- The pushforward `f_* p` of a weight along `f`: `(f_* p)(y) = ∑_{f x = y} p(x)`. -/
noncomputable def push [DecidableEq β] (f : α → β) (p : α → ℝ) (y : β) : ℝ :=
  ∑ x ∈ univ.filter (fun x => f x = y), p x

/-- The divergence `D(q‖p) = ∑ₓ q(x) ln (q(x) / p(x))`. -/
noncomputable def kld (q p : α → ℝ) : ℝ :=
  ∑ x, q x * log (q x / p x)

variable [DecidableEq β] [DecidableEq γ]

/-- A pushforward of a nonnegative weight is nonnegative. -/
theorem push_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (f : α → β) (y : β) : 0 ≤ push f p y :=
  sum_nonneg fun x _ => hp x

/-- A point weighs at most its image. -/
theorem le_push {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (f : α → β) (x : α) : p x ≤ push f p (f x) :=
  single_le_sum (f := p) (fun x _ => hp x) (mem_filter.2 ⟨mem_univ x, rfl⟩)

/-- A pushforward keeps the total mass. -/
theorem sum_push [Fintype β] (f : α → β) (p : α → ℝ) : ∑ y, push f p y = ∑ x, p x :=
  sum_fiberwise univ f p

/-- Integrating along the pushforward: `∑_y (f_* p)(y) g(y) = ∑ₓ p(x) g(f x)`. -/
theorem sum_push_mul [Fintype β] (f : α → β) (p : α → ℝ) (g : β → ℝ) :
    ∑ y, push f p y * g y = ∑ x, p x * g (f x) := by
  rw [← sum_fiberwise univ f (fun x => p x * g (f x))]
  refine sum_congr rfl fun y _ => ?_
  rw [push, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.1 hx).2]

/-- The entropy of a pushforward, read on the source. -/
theorem ent_push [Fintype β] (f : α → β) (p : α → ℝ) :
    ent (push f p) = -∑ x, p x * log (push f p (f x)) := by
  rw [ent, ← sum_push_mul f p (fun y => log (push f p y)), ← sum_neg_distrib]
  simp only [negMulLog, neg_mul]

/-- The termwise Gibbs inequality: `x (ln y - ln x) ≤ y - x` for `x, y > 0`. -/
theorem mul_log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x * (log y - log x) ≤ y - x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  calc x * (log y - log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h hx.le
    _ = y - x := by field_simp

/-- The pair weighs at most its first coordinate. -/
theorem push_pair_le_fst {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (f : α → β) (g : α → γ) (b : β)
    (c : γ) : push (fun x => (f x, g x)) p (b, c) ≤ push f p b := by
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hp x
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hx ⊢
  exact hx.1

/-- The pair weighs at most its second coordinate. -/
theorem push_pair_le_snd {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (f : α → β) (g : α → γ) (b : β)
    (c : γ) : push (fun x => (f x, g x)) p (b, c) ≤ push g p c := by
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hp x
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hx ⊢
  exact hx.2

/-- **Subadditivity**: `H(f, g) ≤ H(f) + H(g)` for a probability weight. -/
theorem ent_pair_le [Fintype β] [Fintype γ] {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h1 : ∑ x, p x = 1) (f : α → β) (g : α → γ) :
    ent (push (fun x => (f x, g x)) p) ≤ ent (push f p) + ent (push g p) := by
  set P := push (fun x => (f x, g x)) p with hP
  have e1 : ent (push f p) = -∑ bc, P bc * log (push f p bc.1) := by
    rw [sum_push_mul (fun x => (f x, g x)) p (fun bc => log (push f p bc.1)), ent_push]
  have e2 : ent (push g p) = -∑ bc, P bc * log (push g p bc.2) := by
    rw [sum_push_mul (fun x => (f x, g x)) p (fun bc => log (push g p bc.2)), ent_push]
  have hsum : ∑ bc : β × γ, push f p bc.1 * push g p bc.2 = 1 := by
    rw [Fintype.sum_prod_type, ← sum_mul_sum, sum_push, sum_push, h1, one_mul]
  have hP1 : ∑ bc, P bc = 1 := by rw [hP, sum_push, h1]
  have key : ∀ bc : β × γ, negMulLog (P bc) + P bc * log (push f p bc.1) +
      P bc * log (push g p bc.2) ≤ push f p bc.1 * push g p bc.2 - P bc := by
    rintro ⟨b, c⟩
    have h0 : 0 ≤ P (b, c) := push_nonneg hp _ _
    have hb := push_pair_le_fst hp f g b c
    have hc := push_pair_le_snd hp f g b c
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      simp only [negMulLog_zero, zero_mul, add_zero, sub_zero]
      exact mul_nonneg (push_nonneg hp _ _) (push_nonneg hp _ _)
    · have hb' : 0 < push f p b := h.trans_le hb
      have hc' : 0 < push g p c := h.trans_le hc
      have := mul_log_sub_le h (mul_pos hb' hc')
      rw [log_mul hb'.ne' hc'.ne'] at this
      simp only [negMulLog]
      linarith
  have := sum_le_sum fun bc (_ : bc ∈ univ) => key bc
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, hsum, hP1] at this
  rw [e1, e2, ent]
  linarith

omit [Fintype α] in
/-- The entropy on a set of `N` points is at most `P ln N`, written for a sub-weight of mass
`P`: `∑_{x ∈ s} -p ln p ≤ -P ln P + P ln |s|`. -/
theorem sum_negMulLog_le {s : Finset α} {p : α → ℝ} (hp : ∀ x ∈ s, 0 ≤ p x) :
    ∑ x ∈ s, negMulLog (p x) ≤
      negMulLog (∑ x ∈ s, p x) + (∑ x ∈ s, p x) * log #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hJ := concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => (#s : ℝ)⁻¹) (p := p)
    (fun _ _ => inv_nonneg.2 hn.le) (by simp [hn.ne']) (fun x hx => Set.mem_Ici.2 (hp x hx))
  simp only [smul_eq_mul] at hJ
  rw [← mul_sum, ← mul_sum, mul_comm, negMulLog_mul] at hJ
  have hl : negMulLog (#s : ℝ)⁻¹ = (#s : ℝ)⁻¹ * log #s := by
    rw [negMulLog, log_inv]; ring
  rw [hl] at hJ
  calc ∑ x ∈ s, negMulLog (p x) = (∑ x ∈ s, negMulLog (p x)) * (#s : ℝ)⁻¹ * #s := by
        field_simp
    _ ≤ ((∑ x ∈ s, p x) * ((#s : ℝ)⁻¹ * log #s) +
          (#s : ℝ)⁻¹ * negMulLog (∑ x ∈ s, p x)) * #s := mul_le_mul_of_nonneg_right hJ hn.le
    _ = _ := by field_simp; ring

/-- **Grouping**: if every fibre of `f` over `y` has at most `N y` points, then
`H(p) ≤ H(f_* p) + ∑_y (f_* p)(y) ln N(y)`. -/
theorem ent_le_push_add [Fintype β] {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (f : α → β) (N : β → ℝ)
    (hN : ∀ y, (#(univ.filter fun x => f x = y) : ℝ) ≤ N y) :
    ent p ≤ ent (push f p) + ∑ y, push f p y * log (N y) := by
  rw [ent, ← sum_fiberwise univ f (fun x => negMulLog (p x)), ent, ← sum_add_distrib]
  refine sum_le_sum fun y _ => (sum_negMulLog_le fun x _ => hp x).trans ?_
  change negMulLog (push f p y) + push f p y * _ ≤ negMulLog (push f p y) + push f p y * _
  refine add_le_add le_rfl ?_
  rcases (univ.filter fun x => f x = y).eq_empty_or_nonempty with h | h
  · have h0 : push f p y = 0 := by rw [push, h, sum_empty]
    rw [h0, zero_mul, zero_mul]
  · have h1 : (1 : ℝ) ≤ #(univ.filter fun x => f x = y) := by exact_mod_cast h.card_pos
    exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (hN y)) (push_nonneg hp f y)

/-- Concavity at three points: `η(a) + η(b) + η(c) ≤ 3 η((a + b + c)/3)` for `η = negMulLog`. -/
theorem negMulLog_add_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    negMulLog a + negMulLog b + negMulLog c ≤ 3 * negMulLog ((a + b + c) / 3) := by
  have h := concaveOn_negMulLog.le_map_sum (t := univ) (w := fun _ : Fin 3 => (1 / 3 : ℝ))
    (p := ![a, b, c]) (fun _ _ => by norm_num) (by simp) (fun i _ => by
      fin_cases i <;> simpa)
  simp only [smul_eq_mul, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  have e : 1 / 3 * a + 1 / 3 * b + 1 / 3 * c = (a + b + c) / 3 := by ring
  rw [e] at h
  linarith

/-- **Concavity of the entropy**: if the three marginals of `Q` average to `ν`, then
`H(Q₁) + H(Q₂) + H(Q₃) ≤ 3 H(ν)`. -/
theorem ent_marg_le {Q : α × α × α → ℝ} (hQ : ∀ x, 0 ≤ Q x) {ν : α → ℝ} [DecidableEq α]
    (hm : ∀ y, push (·.1) Q y + push (·.2.1) Q y + push (·.2.2) Q y = 3 * ν y) :
    ent (push (·.1) Q) + ent (push (·.2.1) Q) + ent (push (·.2.2) Q) ≤ 3 * ent ν := by
  rw [ent, ent, ent, ent, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have := negMulLog_add_three_le (push_nonneg hQ (·.1) y) (push_nonneg hQ (·.2.1) y)
    (push_nonneg hQ (·.2.2) y)
  rwa [hm y, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at this

/-- The entropy of a weight on `Bool` of total mass one is the binary entropy of its value at
`false`. -/
theorem ent_bool {q : Bool → ℝ} (h : q true + q false = 1) : ent q = binEntropy (q false) := by
  rw [ent, Fintype.sum_bool, binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← h]
  ring_nf

/-- If the three marginals of `Q` average to `ν`, every letter of a charged triple is charged
by `ν`. -/
theorem marg_pos [DecidableEq α] {Q : α × α × α → ℝ} (hQ : ∀ x, 0 ≤ Q x) {ν : α → ℝ}
    (hm : ∀ y, push (·.1) Q y + push (·.2.1) Q y + push (·.2.2) Q y = 3 * ν y) {x : α × α × α}
    (hx : 0 < Q x) : 0 < ν x.1 ∧ 0 < ν x.2.1 ∧ 0 < ν x.2.2 := by
  have a1 : Q x ≤ push (·.1) Q x.1 := le_push hQ (·.1) x
  have a2 : Q x ≤ push (·.2.1) Q x.2.1 := le_push hQ (·.2.1) x
  have a3 : Q x ≤ push (·.2.2) Q x.2.2 := le_push hQ (·.2.2) x
  have h1 := hm x.1
  have h2 := hm x.2.1
  have h3 := hm x.2.2
  have b1 := push_nonneg hQ (·.1) x.2.1
  have b2 := push_nonneg hQ (·.1) x.2.2
  have b3 := push_nonneg hQ (·.2.1) x.1
  have b4 := push_nonneg hQ (·.2.1) x.2.2
  have b5 := push_nonneg hQ (·.2.2) x.1
  have b6 := push_nonneg hQ (·.2.2) x.2.1
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- If the three marginals of a probability weight `Q` average to `ν`, then `ν` is a probability
weight. -/
theorem isProb_of_marg [DecidableEq α] {Q : α × α × α → ℝ} (hQ : PlantedReads.IsProb Q)
    {ν : α → ℝ} (hm : ∀ y, push (·.1) Q y + push (·.2.1) Q y + push (·.2.2) Q y = 3 * ν y) :
    PlantedReads.IsProb ν where
  nonneg y := by
    have := hm y
    have := push_nonneg hQ.nonneg (·.1) y
    have := push_nonneg hQ.nonneg (·.2.1) y
    have := push_nonneg hQ.nonneg (·.2.2) y
    linarith
  sum_eq_one := by
    have h := sum_congr rfl fun y (_ : y ∈ univ) => hm y
    rw [sum_add_distrib, sum_add_distrib, sum_push, sum_push, sum_push, hQ.sum_eq_one,
      ← mul_sum] at h
    linarith

/-- The product weight `ν ⊗ ν ⊗ ν` of a probability weight is a probability weight. -/
theorem isProb_prod3 {ν : α → ℝ} (hν : PlantedReads.IsProb ν) :
    PlantedReads.IsProb (fun x : α × α × α => ν x.1 * ν x.2.1 * ν x.2.2) where
  nonneg x := mul_nonneg (mul_nonneg (hν.nonneg _) (hν.nonneg _)) (hν.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, mul_assoc, ← mul_sum]
    rw [← sum_mul, hν.sum_eq_one, one_mul, ← sum_mul, hν.sum_eq_one, one_mul]

/-- The pushforward along the identity is the weight itself. -/
theorem push_id [DecidableEq α] (p : α → ℝ) : push (fun x => x) p = p := by
  funext y
  rw [push, filter_eq']
  simp

/-- **Subadditivity for three letters and concavity** (§2): if the marginals of `Q` average to
`ν`, then `H(Q) ≤ H(Q₁) + H(Q₂) + H(Q₃) ≤ 3 H(ν)`. -/
theorem ent_le_three_ent [DecidableEq α] {Q : α × α × α → ℝ} (hQ : PlantedReads.IsProb Q)
    {ν : α → ℝ} (hm : ∀ y, push (·.1) Q y + push (·.2.1) Q y + push (·.2.2) Q y = 3 * ν y) :
    ent Q ≤ ent (push (·.1) Q) + ent (push (·.2.1) Q) + ent (push (·.2.2) Q) ∧
      ent Q ≤ 3 * ent ν := by
  have h1 : ent Q ≤ ent (push (·.1) Q) + ent (push (fun x => (x.2.1, x.2.2)) Q) := by
    have := ent_pair_le hQ.nonneg hQ.sum_eq_one (·.1) (fun x => (x.2.1, x.2.2))
    rwa [show push (fun x : α × α × α => (x.1, (x.2.1, x.2.2))) Q = push (fun x => x) Q from rfl,
      push_id] at this
  have h2 : ent (push (fun x => (x.2.1, x.2.2)) Q) ≤
      ent (push (·.2.1) Q) + ent (push (·.2.2) Q) :=
    ent_pair_le hQ.nonneg hQ.sum_eq_one (·.2.1) (·.2.2)
  have h3 := ent_marg_le hQ.nonneg hm
  exact ⟨by linarith, by linarith⟩

/-- **The exact divergence**: if the three marginals of `Q` average to `ν`, then
`D(Q ‖ ν ⊗ ν ⊗ ν) = 3 H(ν) - H(Q)`. -/
theorem kld_eq [DecidableEq α] {Q : α × α × α → ℝ} (hQ : ∀ x, 0 ≤ Q x) {ν : α → ℝ}
    (hm : ∀ y, push (·.1) Q y + push (·.2.1) Q y + push (·.2.2) Q y = 3 * ν y) :
    kld Q (fun x => ν x.1 * ν x.2.1 * ν x.2.2) = 3 * ent ν - ent Q := by
  have term : ∀ x, Q x * log (Q x / (ν x.1 * ν x.2.1 * ν x.2.2)) = -negMulLog (Q x) -
      (Q x * log (ν x.1) + Q x * log (ν x.2.1) + Q x * log (ν x.2.2)) := by
    intro x
    rcases (hQ x).eq_or_lt with h | h
    · rw [← h]
      simp
    · obtain ⟨p1, p2, p3⟩ := marg_pos hQ hm h
      rw [log_div h.ne' (by positivity), log_mul (by positivity) p3.ne', log_mul p1.ne' p2.ne',
        negMulLog]
      ring
  have s1 : ∑ x, Q x * log (ν x.1) = ∑ y, push (·.1) Q y * log (ν y) :=
    (sum_push_mul (·.1) Q (fun y => log (ν y))).symm
  have s2 : ∑ x, Q x * log (ν x.2.1) = ∑ y, push (·.2.1) Q y * log (ν y) :=
    (sum_push_mul (·.2.1) Q (fun y => log (ν y))).symm
  have s3 : ∑ x, Q x * log (ν x.2.2) = ∑ y, push (·.2.2) Q y * log (ν y) :=
    (sum_push_mul (·.2.2) Q (fun y => log (ν y))).symm
  have s4 : ∑ y, push (·.1) Q y * log (ν y) + ∑ y, push (·.2.1) Q y * log (ν y) +
      ∑ y, push (·.2.2) Q y * log (ν y) = -(3 * ent ν) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ent, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← add_mul, ← add_mul, hm y, negMulLog]
    ring
  rw [kld, sum_congr rfl fun x _ => term x, sum_sub_distrib, sum_neg_distrib, sum_add_distrib,
    sum_add_distrib, s1, s2, s3, s4]
  unfold ent
  ring

/-- **The chain bound.** If, given `pr x = y` and the indicator `V x = v`, the point `x` has at
most `N v` possibilities, then
`H(Q) ≤ H(pr_* Q) + h(e) + (1 - e) ln N(true) + e ln N(false)`, with `e = Q[V = false]`. -/
theorem ent_le_chain [Fintype β] {Q : α → ℝ} (hQ : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x, Q x = 1)
    (pr : α → β) (V : α → Bool) (N : Bool → ℝ)
    (hN : ∀ y v, (#(univ.filter fun x => (pr x, V x) = (y, v)) : ℝ) ≤ N v) :
    ent Q ≤ ent (push pr Q) + binEntropy (push V Q false) +
      (1 - push V Q false) * log (N true) + push V Q false * log (N false) := by
  have h1 := ent_le_push_add hQ (fun x => (pr x, V x)) (fun yv => N yv.2)
    (fun yv => hN yv.1 yv.2)
  have h2 := ent_pair_le hQ hQ1 pr V
  have hb : push V Q true + push V Q false = 1 := by
    rw [← Fintype.sum_bool, sum_push, hQ1]
  have h3 : ∑ yv, push (fun x => (pr x, V x)) Q yv * log (N yv.2) =
      push V Q true * log (N true) + push V Q false * log (N false) := by
    rw [sum_push_mul (fun x => (pr x, V x)) Q (fun yv => log (N yv.2)),
      ← sum_push_mul V Q (fun v => log (N v)), Fintype.sum_bool]
  have h4 : ent (push V Q) = binEntropy (push V Q false) := ent_bool hb
  have h5 : push V Q true = 1 - push V Q false := by linarith
  rw [h3, h5] at h1
  linarith

/-- The termwise log-sum inequality: `q ln c - (p c - q) ≤ q ln (q / p)`. -/
theorem mul_log_div_ge {q p c : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hac : 0 < q → 0 < p)
    (hc : 0 < c) : q * log c - (p * c - q) ≤ q * log (q / p) := by
  rcases hq.eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul, sub_zero, zero_div, log_zero, mul_zero, zero_sub, neg_nonpos]
    positivity
  · have hp' := hac h
    have := mul_log_sub_le h (mul_pos hp' hc)
    rw [log_mul hp'.ne' hc.ne'] at this
    rw [log_div h.ne' hp'.ne']
    linarith

omit [Fintype α] in
/-- Absolute continuity passes to sums: positive `q`-mass on `s` forces positive `p`-mass. -/
theorem sum_pos_of_ac {q p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hac : ∀ x, 0 < q x → 0 < p x)
    {s : Finset α} (h : 0 < ∑ x ∈ s, q x) : 0 < ∑ x ∈ s, p x := by
  by_contra hn
  have : ∀ x ∈ s, q x ≤ 0 := fun x hx => by
    by_contra hx'
    exact hn ((hac x (lt_of_not_ge hx')).trans_le (single_le_sum (fun y _ => hp y) hx))
  exact absurd (sum_nonpos this) (not_le.2 h)

omit [Fintype α] in
/-- **The log-sum inequality** on a set `s`, under absolute continuity:
`Q(s) ln (Q(s) / P(s)) ≤ ∑_{x ∈ s} q(x) ln (q(x) / p(x))`. -/
theorem logsum_le {q p : α → ℝ} (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (hac : ∀ x, 0 < q x → 0 < p x) (s : Finset α) :
    (∑ x ∈ s, q x) * log ((∑ x ∈ s, q x) / ∑ x ∈ s, p x) ≤ ∑ x ∈ s, q x * log (q x / p x) := by
  rcases (sum_nonneg fun x _ => hq x : 0 ≤ ∑ x ∈ s, q x).eq_or_lt with h0 | hQ
  · rw [← h0, zero_mul]
    have h : ∀ x ∈ s, q x = 0 := (sum_eq_zero_iff_of_nonneg fun x _ => hq x).1 h0.symm
    rw [sum_eq_zero fun x hx => by rw [h x hx, zero_mul]]
  · have hP := sum_pos_of_ac hp hac hQ
    have hc : 0 < (∑ x ∈ s, q x) / ∑ x ∈ s, p x := div_pos hQ hP
    have := sum_le_sum fun x (_ : x ∈ s) => mul_log_div_ge (hq x) (hp x) (hac x) hc
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
      mul_div_cancel₀ _ hP.ne', sub_self, sub_zero] at this
    exact this

/-- **A divergence bound on one event** (used in place of Pinsker): for probability weights
`q ≪ p` and any set `s`, `(1 - Q(s)) P(s) ≤ D(q‖p) + h(Q(s))`. -/
theorem mul_mass_le_kld {q p : α → ℝ} (hq : PlantedReads.IsProb q) (hp : PlantedReads.IsProb p)
    (hac : ∀ x, 0 < q x → 0 < p x) (s : Finset α) :
    (1 - ∑ x ∈ s, q x) * ∑ x ∈ s, p x ≤ kld q p + binEntropy (∑ x ∈ s, q x) := by
  classical
  have l1 := logsum_le hq.nonneg hp.nonneg hac s
  have l2 := logsum_le hq.nonneg hp.nonneg hac sᶜ
  have eq : ∑ x ∈ sᶜ, q x = 1 - ∑ x ∈ s, q x := by
    rw [← hq.sum_eq_one, ← sum_add_sum_compl s q]; ring
  have ep : ∑ x ∈ sᶜ, p x = 1 - ∑ x ∈ s, p x := by
    rw [← hp.sum_eq_one, ← sum_add_sum_compl s p]; ring
  have hk : kld q p = ∑ x ∈ s, q x * log (q x / p x) + ∑ x ∈ sᶜ, q x * log (q x / p x) :=
    (sum_add_sum_compl s _).symm
  rw [eq, ep] at l2
  set a := ∑ x ∈ s, q x
  set b := ∑ x ∈ s, p x
  have ha0 : 0 ≤ a := sum_nonneg fun x _ => hq.nonneg x
  have hb0 : 0 ≤ b := sum_nonneg fun x _ => hp.nonneg x
  have ha1 : 0 ≤ 1 - a := eq ▸ sum_nonneg fun x _ => hq.nonneg x
  have hb1 : 0 ≤ 1 - b := ep ▸ sum_nonneg fun x _ => hp.nonneg x
  have p1 : a * log a ≤ a * log (a / b) := by
    rcases ha0.eq_or_lt with h | h
    · rw [← h]; simp
    · have hb := sum_pos_of_ac hp.nonneg hac h
      rw [log_div h.ne' hb.ne']
      have : log b ≤ 0 := log_nonpos hb0 (by linarith)
      nlinarith
  have p2 : (1 - a) * log (1 - a) + (1 - a) * b ≤ (1 - a) * log ((1 - a) / (1 - b)) := by
    rcases ha1.eq_or_lt with h | h
    · rw [← h]; simp
    · have hb : 0 < 1 - b := by
        have := sum_pos_of_ac hp.nonneg hac (s := sᶜ) (by rw [eq]; exact h)
        rwa [ep] at this
      rw [log_div h.ne' hb.ne']
      have : log (1 - b) ≤ -b := by have := log_le_sub_one_of_pos hb; linarith
      nlinarith
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  linarith

/-- **Entropy of a concentrated law.** If `p` puts mass `1 - s` on a set `A` of at most `M`
points, `H(p) ≤ h(s) + (1 - s) ln M + s ln |α|`. -/
theorem ent_le_of_mass [DecidableEq α] {p : α → ℝ} (hp : PlantedReads.IsProb p) (A : Finset α)
    {M : ℕ} (hM : #A ≤ M) :
    ent p ≤ binEntropy (∑ x ∈ Aᶜ, p x) + (1 - ∑ x ∈ Aᶜ, p x) * log M +
      (∑ x ∈ Aᶜ, p x) * log (Fintype.card α) := by
  have hf : ∀ v : Bool, univ.filter (fun x => decide (x ∈ A) = v) = cond v A Aᶜ := by
    intro v
    ext x
    cases v <;> simp
  have h1 := ent_le_push_add hp.nonneg (fun x => decide (x ∈ A))
    (fun v => cond v (M : ℝ) (Fintype.card α)) (fun v => by
      rw [hf v]
      cases v
      · simp only [Bool.cond_false]
        exact_mod_cast card_le_univ _
      · simp only [Bool.cond_true]
        exact_mod_cast hM)
  have e : ∀ v, push (fun x => decide (x ∈ A)) p v = ∑ x ∈ cond v A Aᶜ, p x := fun v => by
    rw [push, hf v]
  have hb : push (fun x => decide (x ∈ A)) p true + push (fun x => decide (x ∈ A)) p false = 1 :=
    by rw [← Fintype.sum_bool, sum_push, hp.sum_eq_one]
  rw [Fintype.sum_bool, ent_bool hb, e, e] at h1
  simp only [Bool.cond_true, Bool.cond_false] at h1
  have : ∑ x ∈ A, p x = 1 - ∑ x ∈ Aᶜ, p x := by
    rw [← hp.sum_eq_one, ← sum_add_sum_compl A p]; ring
  rw [this] at h1
  linarith

/-- **Entropy of a law with mass at least `1 - κ` on at most `M` points**, for `κ ≤ 1/2`:
`H(p) ≤ ln M + h(κ) + κ ln |α|`. -/
theorem ent_le_of_mass_le [DecidableEq α] {p : α → ℝ} (hp : PlantedReads.IsProb p)
    (A : Finset α) {M : ℕ} (hM : #A ≤ M) (hM1 : 1 ≤ M) {κ : ℝ} (hs : ∑ x ∈ Aᶜ, p x ≤ κ)
    (hκ : κ ≤ 1 / 2) :
    ent p ≤ log M + binEntropy κ + κ * log (Fintype.card α) := by
  have h := ent_le_of_mass hp A hM
  set s := ∑ x ∈ Aᶜ, p x
  have hs0 : 0 ≤ s := sum_nonneg fun x _ => hp.nonneg x
  have hb : binEntropy s ≤ binEntropy κ :=
    binEntropy_strictMonoOn.monotoneOn ⟨hs0, by linarith⟩ ⟨hs0.trans hs, by linarith⟩ hs
  have hlM : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM1)
  have hlα : 0 ≤ log (Fintype.card α : ℝ) := log_natCast_nonneg _
  nlinarith

end Entropy

section GroupChain

variable {K : Type*} [Group K] [Fintype K] [DecidableEq K]

omit [Group K] in
/-- A bijection of `K` preserves the size of a preimage of `D`. -/
theorem card_filter_equiv (e : K ≃ K) (D : Finset K) : #(univ.filter fun c => e c ∈ D) = #D := by
  have : univ.filter (fun c => e c ∈ D) = D.map e.symm.toEmbedding := by
    ext c
    simp [Finset.mem_map_equiv]
  rw [this, card_map]

omit [Group K] in
/-- The fibres of the chain bound: if the unknown coordinate `u x` and the known part `pr x`
determine `x`, and the product is `e (pr x) (u x)` with `e y` a bijection of `K`, then a fibre
has at most `|D|` points with product in `D` and `|K| - |D|` points outside. -/
theorem card_fibre_le {Ω Y : Type*} [Fintype Ω] [DecidableEq Y] (D : Finset K) (pr : Ω → Y)
    (u : Ω → K) (hinj : ∀ x x', pr x = pr x' → u x = u x' → x = x') (e : Y → K ≃ K)
    (V : Ω → Bool) (hV : ∀ x, (V x = true ↔ e (pr x) (u x) ∈ D)) (y : Y) (v : Bool) :
    (#(univ.filter fun x => (pr x, V x) = (y, v)) : ℝ) ≤
      cond v (#D : ℝ) ((Fintype.card K : ℝ) - #D) := by
  have h1 : #(univ.filter fun x => (pr x, V x) = (y, v)) ≤
      #(univ.filter fun c => decide (e y c ∈ D) = v) := by
    refine card_le_card_of_injOn u (fun x hx => ?_) (fun x hx x' hx' h => ?_)
    · have hx' := (mem_filter.1 (mem_coe.1 hx)).2
      rw [Prod.mk.injEq] at hx'
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← hx'.1, ← hx'.2, Bool.eq_iff_iff, decide_eq_true_iff, hV x]
    · have h1 := (mem_filter.1 (mem_coe.1 hx)).2
      have h2 := (mem_filter.1 (mem_coe.1 hx')).2
      rw [Prod.mk.injEq] at h1 h2
      exact hinj x x' (h1.1.trans h2.1.symm) h
  have h2 := card_filter_add_card_filter_not (s := univ) (fun c => e y c ∈ D)
  rw [card_filter_equiv, card_univ] at h2
  cases v
  · have : univ.filter (fun c => decide (e y c ∈ D) = false) =
        univ.filter (fun c => ¬ e y c ∈ D) := by
      ext c; simp
    rw [this] at h1
    simp only [Bool.cond_false]
    have : (#(univ.filter fun c => ¬ e y c ∈ D) : ℝ) = Fintype.card K - #D := by
      rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast h2
    rw [← this]
    exact_mod_cast h1
  · have : univ.filter (fun c => decide (e y c ∈ D) = true) = univ.filter (fun c => e y c ∈ D) :=
      by ext c; simp
    rw [this, card_filter_equiv] at h1
    simp only [Bool.cond_true]
    exact_mod_cast h1

/-- The indicator that the product of three letters lies in `D`. -/
def sat (D : Finset K) (x : K × K × K) : Bool :=
  decide (x.1 * x.2.1 * x.2.2 ∈ D)

/-- **The averaged chain bound** (§2). If the marginals of `Q` average to `ν` and
`e = Q[x₁ x₂ x₃ ∉ D]`, then `H(Q) ≤ 2 H(ν) + h(e) + (1 - e) ln |D| + e ln (|K| - |D|)`. -/
theorem ent_le_two_ent (D : Finset K) {Q : K × K × K → ℝ} (hQ : PlantedReads.IsProb Q)
    {ν : K → ℝ} (hm : ∀ y, push (·.1) Q y + push (·.2.1) Q y + push (·.2.2) Q y = 3 * ν y) :
    ent Q ≤ 2 * ent ν + binEntropy (push (sat D) Q false) +
      (1 - push (sat D) Q false) * log #D +
        push (sat D) Q false * log ((Fintype.card K : ℝ) - #D) := by
  have c3 := ent_le_chain hQ.nonneg hQ.sum_eq_one (fun x => (x.1, x.2.1)) (sat D) (fun v =>
    cond v (#D : ℝ) ((Fintype.card K : ℝ) - #D))
    (card_fibre_le (Ω := K × K × K) D (fun x => (x.1, x.2.1)) (·.2.2)
      (fun x x' h h' => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2 h'))
      (fun y : K × K => Equiv.mulLeft (y.1 * y.2)) (sat D) (fun x => by
        simp only [sat, decide_eq_true_eq, Equiv.coe_mulLeft]))
  have c1 := ent_le_chain hQ.nonneg hQ.sum_eq_one (fun x => (x.2.1, x.2.2)) (sat D) (fun v =>
    cond v (#D : ℝ) ((Fintype.card K : ℝ) - #D))
    (card_fibre_le (Ω := K × K × K) D (fun x => (x.2.1, x.2.2)) (·.1)
      (fun x x' h h' => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h' (Prod.ext h.1 h.2))
      (fun y : K × K => Equiv.mulRight (y.1 * y.2)) (sat D) (fun x => by
        simp only [sat, decide_eq_true_eq, Equiv.coe_mulRight, mul_assoc]))
  have c2 := ent_le_chain hQ.nonneg hQ.sum_eq_one (fun x => (x.1, x.2.2)) (sat D) (fun v =>
    cond v (#D : ℝ) ((Fintype.card K : ℝ) - #D))
    (card_fibre_le (Ω := K × K × K) D (fun x => (x.1, x.2.2)) (·.2.1)
      (fun x x' h h' => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h' h.2))
      (fun y : K × K => (Equiv.mulRight y.2).trans (Equiv.mulLeft y.1)) (sat D)
      (fun x => by simp only [sat, decide_eq_true_eq, Equiv.trans_apply, Equiv.coe_mulRight,
        Equiv.coe_mulLeft, mul_assoc]))
  simp only [Bool.cond_true, Bool.cond_false] at c1 c2 c3
  have p12 : ent (push (fun x => (x.1, x.2.1)) Q) ≤ ent (push (·.1) Q) + ent (push (·.2.1) Q) :=
    ent_pair_le hQ.nonneg hQ.sum_eq_one (·.1) (·.2.1)
  have p23 : ent (push (fun x => (x.2.1, x.2.2)) Q) ≤
      ent (push (·.2.1) Q) + ent (push (·.2.2) Q) :=
    ent_pair_le hQ.nonneg hQ.sum_eq_one (·.2.1) (·.2.2)
  have p13 : ent (push (fun x => (x.1, x.2.2)) Q) ≤ ent (push (·.1) Q) + ent (push (·.2.2) Q) :=
    ent_pair_le hQ.nonneg hQ.sum_eq_one (·.1) (·.2.2)
  have hc := ent_marg_le hQ.nonneg hm
  linarith

end GroupChain

/-! ## Part 3. The constants (§2) -/

section Numerics

/-- `h(x) ≤ x (1 + ln (1/x))` for `x < 1`. -/
theorem binEntropy_le_mul {x : ℝ} (h1 : x < 1) :
    binEntropy x ≤ x * (1 + log x⁻¹) := by
  have h1' : 0 < 1 - x := by linarith
  have hl := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h1') h1'.le
  have e : (1 - x) * (1 - (1 - x)⁻¹) = -x := by field_simp; ring
  rw [e] at hl
  rw [binEntropy, log_inv (1 - x)]
  nlinarith

/-- `κ ln (1/κ) ≤ 2 √κ` for `κ > 0`. -/
theorem mul_log_inv_le {κ : ℝ} (hκ : 0 < κ) : κ * log κ⁻¹ ≤ 2 * √κ := by
  have hs : 0 < √κ := sqrt_pos.2 hκ
  have h1 : log κ⁻¹ = 2 * log (√κ)⁻¹ := by
    rw [log_inv, log_inv, log_sqrt hκ.le]; ring
  have h2 : log (√κ)⁻¹ ≤ (√κ)⁻¹ := (log_le_sub_one_of_pos (inv_pos.2 hs)).trans (by linarith)
  have h3 : κ * (√κ)⁻¹ = √κ := by
    rw [eq_comm, eq_mul_inv_iff_mul_eq₀ hs.ne', mul_self_sqrt hκ.le]
  calc κ * log κ⁻¹ = 2 * (κ * log (√κ)⁻¹) := by rw [h1]; ring
    _ ≤ 2 * (κ * (√κ)⁻¹) := by gcongr
    _ = 2 * √κ := by rw [h3]

/-- `√κ ≤ 1/10` for `κ ≤ 1/100`. -/
theorem sqrt_le_tenth {κ : ℝ} (h1 : κ ≤ 1 / 100) : √κ ≤ 1 / 10 := by
  calc √κ ≤ √(1 / 100) := sqrt_le_sqrt h1
    _ = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- `ln k ≤ e ln 2` when `k ≤ 2^e`. -/
theorem log_le_mul_log_two {k : ℝ} (hk : 0 < k) {e : ℕ} (h : k ≤ 2 ^ e) :
    log k ≤ e * log 2 := by
  rw [← log_pow]
  exact log_le_log hk h

/-- **The first constant** (§2): `f(κ³/100) ≤ κ²/100` for `0 < κ ≤ 1/100`, where
`f(x) = h(x) + x ln 59`. -/
theorem f_alpha_le {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 100) :
    binEntropy (κ ^ 3 / 100) + κ ^ 3 / 100 * log 59 ≤ κ ^ 2 / 100 := by
  have ha0 : 0 < κ ^ 3 / 100 := by positivity
  have hk3 : κ ^ 3 ≤ 1 := by
    calc κ ^ 3 ≤ 1 ^ 3 := by gcongr; linarith
      _ = 1 := by norm_num
  have ha1 : κ ^ 3 / 100 < 1 := by linarith
  have hb := binEntropy_le_mul ha1
  have hla : log (κ ^ 3 / 100)⁻¹ = log 100 + 3 * log κ⁻¹ := by
    rw [show (κ ^ 3 / 100)⁻¹ = 100 * κ⁻¹ ^ 3 by field_simp, log_mul (by norm_num) (by positivity),
      log_pow]
    push_cast
    ring
  have l59 : log 59 ≤ 6 * log 2 := by
    have := log_le_mul_log_two (k := 59) (by norm_num) (e := 6) (by norm_num)
    exact_mod_cast this
  have l100 : log 100 ≤ 7 * log 2 := by
    have := log_le_mul_log_two (k := 100) (by norm_num) (e := 7) (by norm_num)
    exact_mod_cast this
  have l2 := log_two_lt_d9
  have l59' : 0 ≤ log 59 := log_nonneg (by norm_num)
  have l100' : 0 ≤ log 100 := log_nonneg (by norm_num)
  have hk := mul_log_inv_le h0
  have hs := sqrt_le_tenth h1
  have hX : κ * (1 + log 100 + log 59) ≤ 1 / 100 * (1 + 13 * 0.6931471808) := by
    calc κ * (1 + log 100 + log 59) ≤ 1 / 100 * (1 + log 100 + log 59) := by gcongr
      _ ≤ 1 / 100 * (1 + 13 * 0.6931471808) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  calc binEntropy (κ ^ 3 / 100) + κ ^ 3 / 100 * log 59
      ≤ κ ^ 3 / 100 * (1 + log (κ ^ 3 / 100)⁻¹) + κ ^ 3 / 100 * log 59 := by linarith
    _ = κ ^ 2 / 100 * (κ * (1 + log 100 + log 59) + 3 * (κ * log κ⁻¹)) := by rw [hla]; ring
    _ ≤ κ ^ 2 / 100 * 1 := by gcongr; linarith
    _ = κ ^ 2 / 100 := mul_one _

/-- **The second constant** (§2): `ln 5 + h(κ) + κ ln 3600 < ln 60 - κ²/100` for
`0 < κ ≤ 1/100`. -/
theorem gap_const {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 100) :
    log 5 + binEntropy κ + κ * log 3600 < log 60 - κ ^ 2 / 100 := by
  have hb := binEntropy_le_mul (x := κ) (by linarith)
  have hk := mul_log_inv_le h0
  have hs := sqrt_le_tenth h1
  have l60 : log 60 = log 5 + log 12 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have l12 : 3 * log 2 ≤ log 12 := by
    have := log_le_log (by norm_num) (show (2 : ℝ) ^ 3 ≤ 12 by norm_num)
    rw [log_pow] at this
    exact_mod_cast this
  have l3600 : log 3600 ≤ 12 * log 2 := by
    have := log_le_mul_log_two (k := 3600) (by norm_num) (e := 12) (by norm_num)
    exact_mod_cast this
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have e1 : κ * log 3600 ≤ 1 / 100 * (12 * 0.6931471808) :=
    mul_le_mul h1 (by linarith) (log_nonneg (by norm_num)) (by norm_num)
  have e2 : κ ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- **The third constant** (§2, the note's `η`): with `γ = κ²/100`, `α = κ³/100` and
`f(α) = h(α) + α ln 59`, `η = α + √(3 (γ + f(α)) / 2) < κ/2` for `0 < κ ≤ 1/100`. -/
theorem eta_lt {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 100) :
    κ ^ 3 / 100 + √(3 * (κ ^ 2 / 100 + (binEntropy (κ ^ 3 / 100) + κ ^ 3 / 100 * log 59)) / 2)
      < κ / 2 := by
  have hf := f_alpha_le h0 h1
  have hsq : √(3 * (κ ^ 2 / 100 + (binEntropy (κ ^ 3 / 100) + κ ^ 3 / 100 * log 59)) / 2) <
      9 / 50 * κ := by
    rw [sqrt_lt' (by positivity)]
    nlinarith
  have hk3 : κ ^ 3 / 100 ≤ κ / 10000 := by
    have : κ ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith
  linarith

/-- `f(x) = h(x) + x ln 59` is monotone on `[0, 1/2]`. -/
theorem f_mono {e a : ℝ} (he : 0 ≤ e) (hea : e ≤ a) (ha : a ≤ 1 / 2) :
    binEntropy e + e * log 59 ≤ binEntropy a + a * log 59 := by
  have := binEntropy_strictMonoOn.monotoneOn ⟨he, by linarith⟩ ⟨he.trans hea, by linarith⟩ hea
  have l59 : 0 ≤ log 59 := log_nonneg (by norm_num)
  nlinarith

/-- **The algebra of `Ψ = (4/3) H(Q) - 3 H(ν)`** (§2): from `H(Q) ≤ 3 H(ν)` and
`H(Q) ≤ 2 H(ν) + L + f`, `Ψ ≤ min (H(ν), (4/3)(L + f) - H(ν)/3)`. -/
theorem psi_le {HQ Hν L f : ℝ} (h1 : HQ ≤ 3 * Hν) (h2 : HQ ≤ 2 * Hν + L + f) :
    4 / 3 * HQ - 3 * Hν ≤ min Hν (4 / 3 * (L + f) - Hν / 3) :=
  le_min (by linarith) (by linarith)

/-- **The consequences of `Ψ ≥ L - γ`** (§2): `L - γ ≤ H(ν) ≤ L + 3γ + 4f`, and the divergence
`3 H(ν) - H(Q) = (3/4)(H(ν) - Ψ)` is at most `3 (γ + f)`. -/
theorem psi_consequences {HQ Hν L f γ : ℝ} (h1 : HQ ≤ 3 * Hν) (h2 : HQ ≤ 2 * Hν + L + f)
    (hψ : L - γ ≤ 4 / 3 * HQ - 3 * Hν) :
    L - γ ≤ Hν ∧ Hν ≤ L + 3 * γ + 4 * f ∧
      3 * Hν - HQ = 3 / 4 * (Hν - (4 / 3 * HQ - 3 * Hν)) ∧ 3 * Hν - HQ ≤ 3 * (γ + f) :=
  ⟨by linarith, by linarith, by ring, by linarith⟩

end Numerics

/-! ## Part 4. The entropy gap (§2) -/

section Gap

open MulOpposite Pointwise Subgroup WordGauge CrossNormal

/-- A weighted average at least `t` has a point at least `t`. -/
theorem exists_le_of_le_sum_mul {ι : Type*} [Fintype ι] {w g : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) {t : ℝ} (h : t ≤ ∑ i, w i * g i) : ∃ i, t ≤ g i := by
  by_contra hc
  push Not at hc
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < w i := by
    by_contra h0
    push Not at h0
    have : ∑ i, w i ≤ 0 := sum_nonpos fun i _ => h0 i
    linarith
  have : ∑ i, w i * g i < ∑ i, w i * t :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i).le (hw i))
      ⟨i₀, mem_univ _, mul_lt_mul_of_pos_left (hc i₀) hi₀⟩
  rw [← sum_mul, h1, one_mul] at this
  linarith

variable {K : Type*} [Group K] [Fintype K] [DecidableEq K]

/-- The `ν ⊗ ν ⊗ ν`-mass of the triples with product in `D`, regrouped by the first two
letters. -/
theorem sum_sat_left (D : Finset K) (ν : K → ℝ) :
    ∑ x ∈ univ.filter (fun x => sat D x = true), ν x.1 * ν x.2.1 * ν x.2.2 =
      ∑ ab : K × K, ν ab.1 * ν ab.2 * ∑ c ∈ univ.filter (fun c => ab.1 * ab.2 * c ∈ D), ν c := by
  simp only [sum_filter, Fintype.sum_prod_type, mul_sum, sat, decide_eq_true_eq, mul_ite,
    mul_zero]

/-- The same mass, regrouped by the last two letters. -/
theorem sum_sat_right (D : Finset K) (ν : K → ℝ) :
    ∑ x ∈ univ.filter (fun x => sat D x = true), ν x.1 * ν x.2.1 * ν x.2.2 =
      ∑ bc : K × K, ν bc.1 * ν bc.2 * ∑ a ∈ univ.filter (fun a => a * bc.1 * bc.2 ∈ D), ν a := by
  simp only [sum_filter, Fintype.sum_prod_type, mul_sum, sat, decide_eq_true_eq, mul_ite,
    mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- `Pr_{ν⊗ν⊗ν}[x₁ x₂ x₃ ∈ D] = 1 - Pr[x₁ x₂ x₃ ∉ D]`. -/
theorem sum_sat_true {D : Finset K} {ν : K → ℝ} (hν : PlantedReads.IsProb ν) :
    ∑ x ∈ univ.filter (fun x => sat D x = true), ν x.1 * ν x.2.1 * ν x.2.2 =
      1 - ∑ x ∈ univ.filter (fun x => sat D x = false), ν x.1 * ν x.2.1 * ν x.2.2 := by
  have h := sum_filter_add_sum_filter_not univ (fun x => sat D x = true)
    (fun x : K × K × K => ν x.1 * ν x.2.1 * ν x.2.2)
  simp only [Bool.not_eq_true] at h
  rw [(isProb_prod3 hν).sum_eq_one] at h
  linarith

/-- **Fixing the first two letters** (§2): if `Pr_{ν⊗ν⊗ν}[A B C ∉ D] = π`, some `(a, b)` has
`ν {c | a b c ∈ D} ≥ 1 - π`; for `D = Δ` this set is the left coset `(a b)⁻¹ Δ`. -/
theorem exists_left {D : Finset K} {ν : K → ℝ} (hν : PlantedReads.IsProb ν) :
    ∃ ab : K × K, 1 - ∑ x ∈ univ.filter (fun x => sat D x = false), ν x.1 * ν x.2.1 * ν x.2.2 ≤
      ∑ c ∈ univ.filter (fun c => ab.1 * ab.2 * c ∈ D), ν c := by
  refine exists_le_of_le_sum_mul (w := fun ab : K × K => ν ab.1 * ν ab.2)
    (fun ab => mul_nonneg (hν.nonneg _) (hν.nonneg _)) ?_ ?_
  · rw [Fintype.sum_prod_type, ← sum_mul_sum, hν.sum_eq_one, one_mul]
  · rw [← sum_sat_true hν, sum_sat_left]

/-- **Fixing the last two letters** (§2): some `(b, c)` has `ν {a | a b c ∈ D} ≥ 1 - π`; for
`D = Δ` this set is the right coset `Δ (b c)⁻¹`. -/
theorem exists_right {D : Finset K} {ν : K → ℝ} (hν : PlantedReads.IsProb ν) :
    ∃ bc : K × K, 1 - ∑ x ∈ univ.filter (fun x => sat D x = false), ν x.1 * ν x.2.1 * ν x.2.2 ≤
      ∑ a ∈ univ.filter (fun a => a * bc.1 * bc.2 ∈ D), ν a := by
  refine exists_le_of_le_sum_mul (w := fun bc : K × K => ν bc.1 * ν bc.2)
    (fun bc => mul_nonneg (hν.nonneg _) (hν.nonneg _)) ?_ ?_
  · rw [Fintype.sum_prod_type, ← sum_mul_sum, hν.sum_eq_one, one_mul]
  · rw [← sum_sat_true hν, sum_sat_right]

/-- The diagonal of `A₅ × A₅` as a finite set. -/
def diagA : Finset (A5 × A5) :=
  univ.filter (· ∈ diag A5)

/-- `|Δ| = 60`. -/
theorem card_diagA : #diagA = 60 := by
  rw [diagA, card_diag, card_A5]

/-- `|A₅ × A₅| = 3600`. -/
theorem card_K : Fintype.card (A5 × A5) = 3600 := by
  rw [Fintype.card_prod, card_A5]

/-- **The averaged chain bound in `A₅`** (§2): `H(Q) ≤ 2 H(ν) + ln 60 + h(e) + e ln 59`, where
`e = Q[x₁ x₂ x₃ ∉ Δ]`: given two letters the third has `60` values if the product lies in `Δ`
and `3540` otherwise. -/
theorem ent_le_chain_A5 {Q : (A5 × A5) × (A5 × A5) × (A5 × A5) → ℝ}
    (hQ : PlantedReads.IsProb Q) {ν : A5 × A5 → ℝ}
    (hm : ∀ y, push (·.1) Q y + push (·.2.1) Q y + push (·.2.2) Q y = 3 * ν y) :
    ent Q ≤ 2 * ent ν + log 60 + (binEntropy (push (sat diagA) Q false) +
      push (sat diagA) Q false * log 59) := by
  have h := ent_le_two_ent diagA hQ hm
  rw [card_diagA, card_K] at h
  have e : log ((3600 : ℕ) - (60 : ℕ) : ℝ) = log 60 + log 59 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [e] at h
  push_cast at h
  linarith

/-- **The entropy gap** (§2, conclusion). Let `Q` be a law of triples of letters of
`K = A₅ × A₅` whose three marginals average to `ν`, with `ν(K \ Δ) ≥ κ` (far pairs) and
`Q[x₁ x₂ x₃ ∉ Δ] ≤ κ³/100` (quasi-satisfying), for `0 < κ ≤ 1/100`. Then
`Ψ = (4/3) H(Q) - 3 H(ν) < ln 60 - κ²/100`. -/
theorem entropy_gap {Q : (A5 × A5) × (A5 × A5) × (A5 × A5) → ℝ} (hQ : PlantedReads.IsProb Q)
    {ν : A5 × A5 → ℝ} (hm : ∀ y, push (·.1) Q y + push (·.2.1) Q y + push (·.2.2) Q y = 3 * ν y)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 100)
    (hfar : κ ≤ ∑ k ∈ univ.filter (fun k => k ∉ diag A5), ν k)
    (hviol : push (sat diagA) Q false ≤ κ ^ 3 / 100) :
    4 / 3 * ent Q - 3 * ent ν < log 60 - κ ^ 2 / 100 := by
  have hν := isProb_of_marg hQ hm
  set e := push (sat diagA) Q false with he_def
  have he0 : 0 ≤ e := push_nonneg hQ.nonneg _ _
  have hk3 : κ ^ 3 ≤ κ := by
    have : κ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hα : κ ^ 3 / 100 ≤ 1 / 2 := by linarith
  have hf := f_alpha_le hκ0 hκ1
  have hfe := f_mono he0 hviol hα
  have hH1 := (ent_le_three_ent hQ hm).2
  have hH2 := ent_le_chain_A5 hQ hm
  rw [← he_def] at hH2
  by_contra hcon
  push Not at hcon
  obtain ⟨hHν, -, -, hD⟩ := psi_consequences hH1 hH2 hcon
  have hkld := kld_eq hQ.nonneg hm
  have hP := isProb_prod3 hν
  have hac : ∀ x, 0 < Q x → 0 < ν x.1 * ν x.2.1 * ν x.2.2 := fun x hx => by
    obtain ⟨a, b, c⟩ := marg_pos hQ.nonneg hm hx
    positivity
  have hw := mul_mass_le_kld hQ hP hac (univ.filter fun x => sat diagA x = false)
  have hQe : ∑ x ∈ univ.filter (fun x => sat diagA x = false), Q x = e := rfl
  rw [hQe, hkld] at hw
  have l59 : 0 ≤ log 59 := log_nonneg (by norm_num)
  have hbe : binEntropy e ≤ binEntropy e + e * log 59 := by nlinarith
  set pv := ∑ x ∈ univ.filter (fun x => sat diagA x = false), ν x.1 * ν x.2.1 * ν x.2.2
  have hpv0 : 0 ≤ pv := sum_nonneg fun x _ => hP.nonneg x
  have hpv : 2 * pv < κ := by nlinarith
  obtain ⟨ab, hL⟩ := exists_left (D := diagA) hν
  obtain ⟨bc, hR⟩ := exists_right (D := diagA) hν
  generalize hLd : univ.filter (fun c => ab.1 * ab.2 * c ∈ diagA) = L at hL
  generalize hRd : univ.filter (fun a => a * bc.1 * bc.2 ∈ diagA) = R at hR
  have hLR : 1 - 2 * pv ≤ ∑ k ∈ L ∩ R, ν k := by
    have h1 := sum_union_inter (s₁ := L) (s₂ := R) (f := ν)
    have hU : ∑ k ∈ L ∪ R, ν k ≤ 1 := hν.sum_eq_one ▸
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hν.nonneg _)
    linarith
  have hsub : (↑(L ∩ R) : Set (A5 × A5)) ⊆ (ab.1 * ab.2)⁻¹ • (diag A5 : Set (A5 × A5)) ∩
      op (bc.1 * bc.2)⁻¹ • (diag A5 : Set (A5 × A5)) := by
    intro k hk
    rw [mem_coe, mem_inter, ← hLd, ← hRd] at hk
    simp only [diagA, mem_filter, mem_univ, true_and] at hk
    rw [Set.mem_inter_iff, mem_leftCoset_iff, mem_rightCoset_iff, inv_inv, inv_inv,
      SetLike.mem_coe, SetLike.mem_coe, ← mul_assoc]
    exact hk
  rcases coset_alternative hsub with hΔ | h5
  · have hsub' : L ∩ R ⊆ diagA := by
      intro k hk
      have h2 := hΔ (mem_coe.2 hk)
      rw [SetLike.mem_coe] at h2
      simp only [diagA, mem_filter, mem_univ, true_and]
      exact h2
    have h1 := sum_le_sum_of_subset_of_nonneg (f := ν) hsub' (fun _ _ _ => hν.nonneg _)
    have h2 := sum_filter_add_sum_filter_not univ (· ∈ diag A5) ν
    rw [hν.sum_eq_one] at h2
    have h3 : ∑ k ∈ diagA, ν k = ∑ k ∈ univ.filter (· ∈ diag A5), ν k := rfl
    linarith
  · have hcard : #(L ∩ R) ≤ 5 := by
      rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h5
    have hs : ∑ k ∈ (L ∩ R)ᶜ, ν k ≤ κ := by
      have := sum_add_sum_compl (L ∩ R) ν
      rw [hν.sum_eq_one] at this
      linarith
    have h1 := ent_le_of_mass_le hν (L ∩ R) hcard (by norm_num) hs (by linarith)
    rw [card_K] at h1
    have h2 := gap_const hκ0 hκ1
    push_cast at h1
    linarith

end Gap

/-! ## Part 5. The configuration count (§3) -/

section Count

open Equiv Nat

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The fibre count `|f⁻¹(y)|`. -/
def fibre {α : Type*} [Fintype α] (f : α → Y) (y : Y) : ℕ := #(univ.filter fun a => f a = y)

omit [Fintype Y] in
/-- The fibre count as the cardinality of a subtype. -/
theorem card_subtype_eq_fibre {α : Type*} [Fintype α] (f : α → Y) (y : Y) :
    Fintype.card {a // f a = y} = fibre f y :=
  Fintype.card_subtype _

omit [Fintype Y] in
/-- Relabelling the domain by a bijection does not change the fibre counts. -/
theorem fibre_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (f : β → Y) (e : α ≃ β)
    (y : Y) : fibre (f ∘ e) y = fibre f y := by
  rw [← card_subtype_eq_fibre, ← card_subtype_eq_fibre]
  exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

omit [Fintype Y] in
/-- Equal fibre counts give a bijection carrying one labelling to the other. -/
theorem exists_equiv_comp {S H : Type*} [Fintype S] [Fintype H] (τ : S → Y) (ℓ : H → Y)
    (h : ∀ y, fibre τ y = fibre ℓ y) : ∃ σ₀ : S ≃ H, ∀ s, ℓ (σ₀ s) = τ s := by
  let e : ∀ y, {s // τ s = y} ≃ {x // ℓ x = y} := fun y =>
    Fintype.equivOfCardEq (by rw [card_subtype_eq_fibre, card_subtype_eq_fibre, h])
  refine ⟨(sigmaFiberEquiv τ).symm.trans ((sigmaCongrRight e).trans (sigmaFiberEquiv ℓ)),
    fun s => ?_⟩
  exact (e (τ s) ⟨s, rfl⟩).2

/-- **Labelled bijections** (§3): if `τ : S → Y` and `ℓ : H → Y` have the same fibre counts
`k`, exactly `∏_y k_y!` bijections `σ : S ≃ H` satisfy `ℓ ∘ σ = τ`. -/
theorem card_equiv_comp {S H : Type*} [Fintype S] [Fintype H] [DecidableEq S] [DecidableEq H]
    (τ : S → Y) (ℓ : H → Y) (h : ∀ y, fibre τ y = fibre ℓ y) :
    Fintype.card {σ : S ≃ H // ℓ ∘ σ = τ} = ∏ y, (fibre ℓ y)! := by
  obtain ⟨σ₀, hσ₀⟩ := exists_equiv_comp τ ℓ h
  have e : {σ : S ≃ H // ℓ ∘ σ = τ} ≃ {g : Perm H // ℓ ∘ g = ℓ} :=
    { toFun := fun σ => ⟨σ₀.symm.trans σ.1, funext fun x => by
        have := congrFun σ.2 (σ₀.symm x)
        simp only [Function.comp_apply] at this ⊢
        rw [trans_apply, this, ← hσ₀, apply_symm_apply]⟩
      invFun := fun g => ⟨σ₀.trans g.1, funext fun s => by
        have := congrFun g.2 (σ₀ s)
        simp only [Function.comp_apply] at this ⊢
        rw [trans_apply, this, hσ₀]⟩
      left_inv := fun σ => Subtype.ext (Equiv.ext fun s => by simp)
      right_inv := fun g => Subtype.ext (Equiv.ext fun x => by simp) }
  rw [Fintype.card_congr e, DomMulAct.stabilizer_card]
  simp_rw [card_subtype_eq_fibre]

/-- Counting bijections by the labelling they induce. -/
theorem card_equiv_eq_sum {S H : Type*} [Fintype S] [Fintype H] [DecidableEq S] [DecidableEq H]
    (ℓ : H → Y) :
    Fintype.card (S ≃ H) = ∑ τ : S → Y, Fintype.card {σ : S ≃ H // ℓ ∘ σ = τ} := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (sigmaFiberEquiv fun σ : S ≃ H => ℓ ∘ σ).symm

/-- **The multinomial count**: the maps `α → Y` with fibre counts `k`, `∑ k = |α|`, number
`|α|! / ∏_y k_y!`. -/
theorem card_fibre_mul {α : Type*} [Fintype α] [DecidableEq α] (k : Y → ℕ)
    (hk : ∑ y, k y = Fintype.card α) :
    Fintype.card {f : α → Y // ∀ y, fibre f y = k y} * ∏ y, (k y)! = (Fintype.card α)! := by
  let ℓ : (Σ y : Y, Fin (k y)) → Y := Sigma.fst
  have hℓ : ∀ y, fibre ℓ y = k y := fun y => by
    rw [← card_subtype_eq_fibre, Fintype.card_congr (Equiv.sigmaSubtype y), Fintype.card_fin]
  have hH : Fintype.card (Σ y : Y, Fin (k y)) = Fintype.card α := by
    simp [Fintype.card_sigma, hk]
  have h1 := Fintype.card_equiv (Fintype.equivOfCardEq hH.symm)
  have h3 : ∀ τ : α → Y, Fintype.card {σ : α ≃ (Σ y : Y, Fin (k y)) // ℓ ∘ σ = τ} =
      if ∀ y, fibre τ y = k y then ∏ y, (k y)! else 0 := by
    intro τ
    split_ifs with hτ
    · rw [card_equiv_comp τ ℓ fun y => (hτ y).trans (hℓ y).symm]
      simp_rw [hℓ]
    · rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨σ, hσ⟩ => hτ fun y => ?_⟩
      rw [← hσ, fibre_comp_equiv, hℓ]
  rw [← h1, card_equiv_eq_sum ℓ, Fintype.sum_congr _ _ h3, sum_ite, sum_const_zero, add_zero,
    sum_const, smul_eq_mul, Fintype.card_subtype]

/-- The multinomial count, in multinomial form. -/
theorem card_fibre_eq_multinomial {α : Type*} [Fintype α] [DecidableEq α] (k : Y → ℕ)
    (hk : ∑ y, k y = Fintype.card α) :
    Fintype.card {f : α → Y // ∀ y, fibre f y = k y} = Nat.multinomial univ k := by
  have h1 := card_fibre_mul k hk
  have h2 := Nat.multinomial_spec univ k
  rw [hk] at h2
  have hpos : 0 < ∏ y, (k y)! := prod_pos fun y _ => factorial_pos _
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h1, ← h2, mul_comm])

/-- The type of the line `c` under a slot labelling `τ`: its three labels, in order. -/
def lineType {m : ℕ} (τ : Fin m × Fin 3 → Y) (c : Fin m) : Fin 3 → Y := fun j => τ (c, j)

/-- The number of slots of the line type `L` carrying the label `y`. -/
def mult (L : Fin 3 → Y) (y : Y) : ℕ := #(univ.filter fun j => L j = y)

/-- Label counts from line-type counts: `|τ⁻¹(y)| = ∑_L Q_L mult(L, y)`. -/
theorem fibre_eq_sum_lineType {m : ℕ} (τ : Fin m × Fin 3 → Y) (y : Y) :
    fibre τ y = ∑ L, fibre (lineType τ) L * mult L y := by
  have h1 : fibre τ y = ∑ c, mult (lineType τ c) y := by
    unfold fibre mult lineType
    rw [card_filter, Fintype.sum_prod_type]
    simp_rw [card_filter]
  rw [h1, ← sum_fiberwise univ (lineType τ) (fun c => mult (lineType τ c) y)]
  refine sum_congr rfl fun L _ => ?_
  rw [sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2], sum_const, smul_eq_mul]
  rfl

/-- Every line type has three slots. -/
theorem sum_mult (L : Fin 3 → Y) : ∑ y, mult L y = 3 := by
  unfold mult
  rw [← card_eq_sum_card_fiberwise fun _ _ => mem_univ _]
  simp

/-- The fibre counts of a labelling sum to the size of its domain. -/
theorem sum_fibre {α : Type*} [Fintype α] (f : α → Y) : ∑ y, fibre f y = Fintype.card α := by
  unfold fibre
  rw [← card_eq_sum_card_fiberwise fun _ _ => mem_univ _, Finset.card_univ]

/-- **The configuration count** (§3). Slots `Fin m × Fin 3`, half-edges `H` labelled by `ℓ`
with label counts `k = |ℓ⁻¹(·)|`, and a uniform bijection `σ`. For line-type counts `Q` with
`∑ Q = m`, compatible with `k` (`∑_L Q_L mult(L, y) = k_y`), the probability that the line
types of `ℓ ∘ σ` have counts `Q` is `multinomial(m; Q) / multinomial(3m; k)`. -/
theorem prob_lineCounts {m : ℕ} {H : Type*} [Fintype H] [DecidableEq H] (ℓ : H → Y)
    (Q : (Fin 3 → Y) → ℕ) (hQ : ∑ L, Q L = m) (hcomp : ∀ y, ∑ L, Q L * mult L y = fibre ℓ y) :
    (Fintype.card {σ : Fin m × Fin 3 ≃ H // ∀ L, fibre (lineType (ℓ ∘ σ)) L = Q L} : ℝ) /
      Fintype.card (Fin m × Fin 3 ≃ H) =
      (Nat.multinomial univ Q : ℝ) / Nat.multinomial univ (fibre ℓ) := by
  have hH : Fintype.card H = Fintype.card (Fin m × Fin 3) := by
    rw [← sum_fibre ℓ]
    simp_rw [← hcomp]
    rw [sum_comm]
    simp_rw [← mul_sum, sum_mult, ← sum_mul, hQ]
    simp
  have hT : Fintype.card {τ : Fin m × Fin 3 → Y // ∀ L, fibre (lineType τ) L = Q L} =
      Nat.multinomial univ Q := by
    have e := (Equiv.curry (Fin m) (Fin 3) Y).subtypeEquiv
      (p := fun τ => ∀ L, fibre (lineType τ) L = Q L) (q := fun f => ∀ L, fibre f L = Q L)
      fun τ => Iff.rfl
    rw [Fintype.card_congr e, card_fibre_eq_multinomial Q (by rw [hQ, Fintype.card_fin])]
  have hN : Fintype.card {σ : Fin m × Fin 3 ≃ H // ∀ L, fibre (lineType (ℓ ∘ σ)) L = Q L} =
      Nat.multinomial univ Q * ∏ y, (fibre ℓ y)! := by
    rw [Fintype.card_subtype, card_eq_sum_card_fiberwise (f := fun σ : Fin m × Fin 3 ≃ H => ℓ ∘ σ)
      (t := univ.filter fun τ => ∀ L, fibre (lineType τ) L = Q L)
      (fun σ hσ => by simpa using hσ), ← hT, Fintype.card_subtype, card_eq_sum_ones, sum_mul,
      one_mul]
    refine sum_congr rfl fun τ hτ => ?_
    rw [mem_filter] at hτ
    have hfib : ∀ y, fibre τ y = fibre ℓ y := fun y => by
      rw [fibre_eq_sum_lineType, ← hcomp]
      simp_rw [hτ.2]
    rw [← card_equiv_comp τ ℓ hfib, Fintype.card_subtype]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hτ.2
  have hS := Nat.multinomial_spec univ (fibre ℓ)
  rw [sum_fibre, hH, ← Fintype.card_equiv (Fintype.equivOfCardEq hH.symm)] at hS
  rw [hN, ← hS]
  have hpos : (0 : ℝ) < ∏ y, ((fibre ℓ y)! : ℝ) := prod_pos fun y _ => by positivity
  have hm : (0 : ℝ) < Nat.multinomial univ (fibre ℓ) := by
    exact_mod_cast Nat.multinomial_pos _ _
  push_cast
  field_simp

omit [Fintype Y] in
/-- A vertex labelling repeated on the four half-edges of each vertex: the counts are
multiplied by four. -/
theorem fibre_vertex {n : ℕ} (y : Fin n → Y) (a : Y) :
    fibre (fun h : Fin n × Fin 4 => y h.1) a = 4 * fibre y a := by
  unfold fibre
  rw [card_filter, card_filter, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- **The first moment** (§3). `n` vertices of degree four, half-edges `Fin n × Fin 4`, `m`
lines of three slots. Summing, over the vertex labellings `y` with counts `k` (for pairs
`(z, w)`, `Y = G × G` and `y_v = (z_v, w_v)`), the probability that the line types have counts
`Q` gives `multinomial(n; k) multinomial(m; Q) / multinomial(4n; 4k)`. -/
theorem first_moment {n m : ℕ} (k : Y → ℕ) (hk : ∑ a, k a = n) (Q : (Fin 3 → Y) → ℕ)
    (hQ : ∑ L, Q L = m) (hcomp : ∀ a, ∑ L, Q L * mult L a = 4 * k a) :
    ∑ y : {y : Fin n → Y // ∀ a, fibre y a = k a},
      (Fintype.card {σ : Fin m × Fin 3 ≃ Fin n × Fin 4 //
          ∀ L, fibre (lineType ((fun h : Fin n × Fin 4 => y.1 h.1) ∘ σ)) L = Q L} : ℝ) /
        Fintype.card (Fin m × Fin 3 ≃ Fin n × Fin 4) =
      Nat.multinomial univ k * Nat.multinomial univ Q /
        Nat.multinomial univ (fun a => 4 * k a) := by
  have h : ∀ y : {y : Fin n → Y // ∀ a, fibre y a = k a},
      (Fintype.card {σ : Fin m × Fin 3 ≃ Fin n × Fin 4 //
          ∀ L, fibre (lineType ((fun h : Fin n × Fin 4 => y.1 h.1) ∘ σ)) L = Q L} : ℝ) /
        Fintype.card (Fin m × Fin 3 ≃ Fin n × Fin 4) =
      (Nat.multinomial univ Q : ℝ) / Nat.multinomial univ (fun a => 4 * k a) := by
    intro y
    have hl : fibre (fun h : Fin n × Fin 4 => y.1 h.1) = fun a => 4 * k a := by
      funext a
      rw [fibre_vertex, y.2]
    rw [prob_lineCounts _ Q hQ fun a => by rw [hl, hcomp], hl]
  rw [Fintype.sum_congr _ _ h, sum_const, Finset.card_univ, nsmul_eq_mul,
    card_fibre_eq_multinomial k (by rw [hk, Fintype.card_fin]), mul_div_assoc]

end Count

/-! ## Part 6. Rigidity and puncturing (§§3–4) -/

section Rigidity

open BallDecoder RepairBound HostMap

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- Expansion in the note's form, `|N(U)| ≥ (11/4) |U|`, for every `U` with `|U| ≤ κ`. -/
def NbhdExpGe (W : Fin m → Fin 3 → Fin n) (κ : ℕ) : Prop :=
  ∀ U : Finset (Fin n), #U ≤ κ → 11 * #U ≤ 4 * #(nbhd W U)

/-- The strict expansion of `BallDecoder` gives the note's form. -/
theorem nbhdExpGe_of_nbhdExp {κ : ℕ} (h : NbhdExp W κ) : NbhdExpGe W κ := by
  intro U hU
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact (h U hne hU).le

/-- **Expansion gives one-touch lines** (§3): with at most four positions per variable,
`|∂₁D| ≥ 2 |N(D)| - 4 |D|`, so `4 |N(D)| ≥ 11 |D|` gives `2 |∂₁D| ≥ 3 |D|`. -/
theorem three_mul_le_bdry1 (hdeg : DegLE W 4) {D : Finset (Fin n)}
    (h : 11 * #D ≤ 4 * #(nbhd W D)) : 3 * #D ≤ 2 * #(bdry1 W D) := by
  have := two_mul_card_nbhd_le (W := W) (S := D) fun v _ => hdeg v
  omega

variable {G : Type*} [Group G] [DecidableEq G]

/-- The lines where the outputs of `z` and `w` differ. -/
def viol (W : Fin m → Fin 3 → Fin n) (z w : Fin n → G) : Finset (Fin m) :=
  univ.filter fun c => hostMap W z c ≠ hostMap W w c

/-- There are `d(F_H(z), F_H(w))` of them. -/
theorem card_viol (z w : Fin n → G) : #(viol W z w) = hammingDist (hostMap W z) (hostMap W w) :=
  rfl

/-- **A line meeting the difference set exactly once is violated** (§3, latin property). -/
theorem bdry1_subset_viol (z w : Fin n → G) : bdry1 W (diffSet z w) ⊆ viol W z w := by
  intro c hc
  rw [viol, mem_filter]
  exact ⟨mem_univ _, (hostMap_ne_of_mem_bdry1 rfl hc).symm⟩

/-- **Local rigidity** (§3): if the difference set `D` of `z` and `w` satisfies
`4 |N(D)| ≥ 11 |D|`, then `3 d(z, w) ≤ 2 d(F_H(z), F_H(w))`, that is `t ≥ 3d/2`. -/
theorem three_mul_hammingDist_le (hdeg : DegLE W 4) {z w : Fin n → G}
    (hexp : 11 * #(diffSet z w) ≤ 4 * #(nbhd W (diffSet z w))) :
    3 * hammingDist z w ≤ 2 * hammingDist (hostMap W z) (hostMap W w) := by
  have h1 := three_mul_le_bdry1 hdeg hexp
  have h2 := card_le_card (bdry1_subset_viol (W := W) z w)
  rw [card_diffSet] at h1
  rw [card_viol] at h2
  omega

/-- **The robust hypothesis at a seed `z`** (§1, the global half): every `w` whose image is
within `T` of that of `z` is within `κ` of `z`. On paper this holds for every `z` outside an
exceptional set of mass `exp(-γ n/2)`, by the first moment of §3. -/
def NoFarPartner (W : Fin m → Fin 3 → Fin n) (z : Fin n → G) (T κ : ℕ) : Prop :=
  ∀ w : Fin n → G, hammingDist (hostMap W z) (hostMap W w) ≤ T → hammingDist z w ≤ κ

/-- **Robust rigidity** (§§1, 3): at a seed without far partner, simultaneously for every `w`
with `t = d(F_H(z), F_H(w)) ≤ T`, `3 d(z, w) ≤ 2 t`. -/
theorem robust_rigidity (hdeg : DegLE W 4) {κ T : ℕ} (hexp : NbhdExpGe W κ) {z : Fin n → G}
    (hz : NoFarPartner W z T κ) {w : Fin n → G}
    (hw : hammingDist (hostMap W z) (hostMap W w) ≤ T) :
    3 * hammingDist z w ≤ 2 * hammingDist (hostMap W z) (hostMap W w) :=
  three_mul_hammingDist_le hdeg (hexp _ (by rw [card_diffSet]; exact hz w hw))

/-- The robust bound in integers: `d(z, w) ≤ ⌊2t/3⌋`. -/
theorem hammingDist_le_floor (hdeg : DegLE W 4) {κ T : ℕ} (hexp : NbhdExpGe W κ)
    {z : Fin n → G} (hz : NoFarPartner W z T κ) {w : Fin n → G}
    (hw : hammingDist (hostMap W z) (hostMap W w) ≤ T) :
    hammingDist z w ≤ 2 * hammingDist (hostMap W z) (hostMap W w) / 3 := by
  have := robust_rigidity hdeg hexp hz hw
  omega

/-- **Quasi-uniqueness of the witness** (§3, `t = 0`): at a seed without far partner, a
preimage of `F_H(z)` is `z`. -/
theorem eq_of_hostMap_eq (hdeg : DegLE W 4) {κ T : ℕ} (hexp : NbhdExpGe W κ) {z : Fin n → G}
    (hz : NoFarPartner W z T κ) {w : Fin n → G} (hw : hostMap W w = hostMap W z) : w = z := by
  have h0 : hammingDist (hostMap W z) (hostMap W w) = 0 := by rw [hw, hammingDist_self]
  have := robust_rigidity hdeg hexp hz (by rw [h0]; exact Nat.zero_le T)
  rw [h0] at this
  exact (hammingDist_eq_zero.1 (by omega)).symm

/-- **The local incidence condition** (§4): every variable outside `S` lies on at most one line
of `E(S) = N(S)`. -/
def LocalInc (W : Fin m → Fin 3 → Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ v ∉ S, #(incident W v ∩ nbhd W S) ≤ 1

/-- The external lines violated by `w` against `z`: the lines off `E(S)` where the outputs
differ. They depend on `w` only off `S` (`extViol_piecewise`). -/
def extViol (W : Fin m → Fin 3 → Fin n) (S : Finset (Fin n)) (z w : Fin n → G) :
    Finset (Fin m) :=
  univ.filter fun c => c ∉ nbhd W S ∧ hostMap W z c ≠ hostMap W w c

/-- `|E(S)| ≤ 4 |S|` when every variable lies on at most four lines. -/
theorem card_nbhd_le (hdeg : DegLE W 4) (S : Finset (Fin n)) : #(nbhd W S) ≤ 4 * #S := by
  have hsub : nbhd W S ⊆ S.biUnion (incident W) := by
    intro c hc
    obtain ⟨r, hr⟩ := mem_nbhd.1 hc
    exact mem_biUnion.2 ⟨_, hr, mem_incident.2 ⟨r, rfl⟩⟩
  calc #(nbhd W S) ≤ #(S.biUnion (incident W)) := card_le_card hsub
    _ ≤ ∑ v ∈ S, #(incident W v) := card_biUnion_le
    _ ≤ ∑ _v ∈ S, 4 := sum_le_sum fun v _ => hdeg.card_incident_le v
    _ = 4 * #S := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Extending a proposition by `z_S`** (§4): `d(F_H(w), F_H(z)) ≤ t + 4 |S|`, where `t` counts
the external violated lines. -/
theorem hammingDist_le_ext (hdeg : DegLE W 4) (S : Finset (Fin n)) (z w : Fin n → G) :
    hammingDist (hostMap W z) (hostMap W w) ≤ #(extViol W S z w) + 4 * #S := by
  have hsub : viol W z w ⊆ extViol W S z w ∪ nbhd W S := by
    intro c hc
    rw [viol, mem_filter] at hc
    by_cases h : c ∈ nbhd W S
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, hc.2⟩)
  rw [← card_viol]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
    have := card_nbhd_le hdeg S
    omega))

/-- External lines do not see `S`: extending by `z_S` does not change them. -/
theorem extViol_piecewise (S : Finset (Fin n)) (z w : Fin n → G) [DecidablePred (· ∈ S)] :
    extViol W S z (S.piecewise z w) = extViol W S z w := by
  ext c
  simp only [extViol, mem_filter, mem_univ, true_and]
  refine and_congr_right fun hc => ?_
  rw [hostMap_eq_of_scope (z := S.piecewise z w) (w := w) fun r => ?_]
  have : W c r ∉ S := fun h => hc (mem_nbhd.2 ⟨r, h⟩)
  exact piecewise_eq_of_notMem _ _ _ this

/-- **At most `|D|` one-touch lines of `D` are deleted** (§4): each variable of `D`, outside
`S`, lies on at most one line of `E(S)`. -/
theorem card_bdry1_inter_le {S : Finset (Fin n)} (hloc : LocalInc W S) {D : Finset (Fin n)}
    (hD : Disjoint D S) : #(bdry1 W D ∩ nbhd W S) ≤ #D := by
  have hsub : bdry1 W D ∩ nbhd W S ⊆ D.biUnion fun v => incident W v ∩ nbhd W S := by
    intro c hc
    rw [mem_inter] at hc
    obtain ⟨r, hr, -⟩ := mem_bdry1.1 hc.1
    exact mem_biUnion.2 ⟨_, hr, mem_inter.2 ⟨mem_incident.2 ⟨r, rfl⟩, hc.2⟩⟩
  calc #(bdry1 W D ∩ nbhd W S) ≤ #(D.biUnion fun v => incident W v ∩ nbhd W S) :=
        card_le_card hsub
    _ ≤ ∑ v ∈ D, #(incident W v ∩ nbhd W S) := card_biUnion_le
    _ ≤ ∑ _v ∈ D, 1 := sum_le_sum fun v hv => hloc v (disjoint_left.1 hD hv)
    _ = #D := by simp

/-- **Simultaneous robust puncturing** (§4). Let `S` satisfy the local incidence condition and
`z` have no far partner within `T`. For every `w` equal to `z` on `S` with
`t + 4 |S| ≤ T`, where `t` counts the external violated lines, `d(z, w) ≤ 2t`. -/
theorem punctured_rigidity (hdeg : DegLE W 4) {κ T : ℕ} (hexp : NbhdExpGe W κ)
    {S : Finset (Fin n)} (hloc : LocalInc W S) {z : Fin n → G} (hz : NoFarPartner W z T κ)
    {w : Fin n → G} (hS : ∀ v ∈ S, w v = z v) (hT : #(extViol W S z w) + 4 * #S ≤ T) :
    hammingDist z w ≤ 2 * #(extViol W S z w) := by
  have hD : Disjoint (diffSet z w) S :=
    disjoint_left.2 fun v hv hvS => (mem_diffSet.1 hv) (hS v hvS).symm
  have hd : #(diffSet z w) ≤ κ := by
    rw [card_diffSet]
    exact hz w ((hammingDist_le_ext hdeg S z w).trans hT)
  have h1 := three_mul_le_bdry1 hdeg (hexp _ hd)
  have h2 := card_bdry1_inter_le hloc hD
  have h3 : bdry1 W (diffSet z w) \ nbhd W S ⊆ extViol W S z w := by
    intro c hc
    rw [mem_sdiff] at hc
    rw [extViol, mem_filter]
    exact ⟨mem_univ _, hc.2, (hostMap_ne_of_mem_bdry1 rfl hc.1).symm⟩
  have h4 := card_le_card h3
  have h5 := card_sdiff_add_card_inter (bdry1 W (diffSet z w)) (nbhd W S)
  rw [card_diffSet] at h1 h2
  omega

/-- **The punctured witness is unique off `S`** (§4, `t = 0`). -/
theorem eq_of_extViol_empty (hdeg : DegLE W 4) {κ T : ℕ} (hexp : NbhdExpGe W κ)
    {S : Finset (Fin n)} (hloc : LocalInc W S) {z : Fin n → G} (hz : NoFarPartner W z T κ)
    {w : Fin n → G} (hS : ∀ v ∈ S, w v = z v) (h0 : extViol W S z w = ∅) (hT : 4 * #S ≤ T) :
    w = z := by
  have := punctured_rigidity hdeg hexp hloc hz hS (by rw [h0, card_empty]; omega)
  rw [h0, card_empty] at this
  exact (hammingDist_eq_zero.1 (by omega)).symm

end Rigidity
/-! ## Part 7. Transfer of the direct-product bound (§5) -/

section Transfer

open BallDecoder HostMap PlantedReads

variable {n m r : ℕ} {W : Fin m → Fin 3 → Fin n} {G : Type*} [Group G] [DecidableEq G]

/-- The roots that `w` gets right: the `i` with `w (c_i) = z (c_i)`. -/
def rightRoots (c : Fin r → Fin n) (z w : Fin n → G) : Finset (Fin r) :=
  univ.filter fun i => w (c i) = z (c i)

omit [Group G] in
/-- With distinct roots, at most `d(z, w)` of them are wrong. -/
theorem le_card_rightRoots {c : Fin r → Fin n} (hc : Function.Injective c) (z w : Fin n → G) :
    r ≤ #(rightRoots c z w) + hammingDist z w := by
  have hwrong : #(univ.filter fun i => ¬ w (c i) = z (c i)) ≤ hammingDist z w := by
    rw [← card_diffSet]
    refine card_le_card_of_injOn c (fun i hi => ?_) hc.injOn
    simp only [coe_filter, mem_univ, true_and] at hi
    exact mem_diffSet.2 (Ne.symm hi)
  have := card_filter_add_card_filter_not (s := univ) (fun i : Fin r => w (c i) = z (c i))
  rw [card_univ, Fintype.card_fin] at this
  unfold rightRoots
  omega

/-- **The event inclusion of §5, without puncturing**: at a seed without far partner, a
proposition violating at most `t ≤ T` lines gets at least `r - ⌊2t/3⌋` roots right. -/
theorem card_rightRoots_ge (hdeg : DegLE W 4) {κ T t : ℕ} (hexp : NbhdExpGe W κ)
    {c : Fin r → Fin n} (hc : Function.Injective c) {z w : Fin n → G}
    (hz : NoFarPartner W z T κ) (htT : t ≤ T)
    (ht : hammingDist (hostMap W z) (hostMap W w) ≤ t) : r - 2 * t / 3 ≤ #(rightRoots c z w) := by
  have h1 := hammingDist_le_floor hdeg hexp hz (ht.trans htT)
  have h2 := le_card_rightRoots hc z w
  have h3 : 2 * hammingDist (hostMap W z) (hostMap W w) / 3 ≤ 2 * t / 3 :=
    Nat.div_le_div_right (by omega)
  omega

/-- **The event inclusion of §5, with puncturing**: for roots outside `S`, at a seed without
far partner, a proposition violating at most `t` external lines, `t + 4 |S| ≤ T`, gets at least
`r - 2t` roots right, whatever its letters on `S`. -/
theorem card_rightRoots_ge_punct (hdeg : DegLE W 4) {κ T t : ℕ} (hexp : NbhdExpGe W κ)
    {S : Finset (Fin n)} (hloc : LocalInc W S) {c : Fin r → Fin n} (hc : Function.Injective c)
    (hcS : ∀ i, c i ∉ S) {z w : Fin n → G} (hz : NoFarPartner W z T κ)
    (hT : t + 4 * #S ≤ T) (ht : #(extViol W S z w) ≤ t) : r - 2 * t ≤ #(rightRoots c z w) := by
  have hS : ∀ v ∈ S, S.piecewise z w v = z v := fun v hv => piecewise_eq_of_mem _ _ _ hv
  have he := extViol_piecewise (W := W) S z w
  have h1 := punctured_rigidity hdeg hexp hloc hz hS (by rw [he]; omega)
  rw [he] at h1
  have h2 := le_card_rightRoots hc z (S.piecewise z w)
  have h3 : rightRoots c z (S.piecewise z w) = rightRoots c z w := by
    ext i
    simp only [rightRoots, mem_filter, mem_univ, true_and]
    rw [piecewise_eq_of_notMem _ _ _ (hcS i)]
  rw [h3] at h2
  omega

/-- The union bound for two events. -/
theorem prob_union_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E F : Set Ω) :
    prob μ (E ∪ F) ≤ prob μ E + prob μ F := by
  classical
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  simp only [Set.indicator_apply, Set.mem_union]
  split_ifs <;> first | linarith [hμ ω] | (exfalso; tauto)

/-- **From a count to a mass** (§3): if every value of the witness has mass at most `u`, a set
`E` of values has mass at most `|E| u`. With `u = 60^{-n}` and at most `60^n e^{-γn/2}` bad
seeds, the bad seeds have mass at most `e^{-γn/2}`. -/
theorem prob_mem_le {Ω β : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (z : Ω → β)
    {u : ℝ} (hz : ∀ v, prob μ {ω | z ω = v} ≤ u) (E : Finset β) :
    prob μ {ω | z ω ∈ E} ≤ #E * u := by
  have h : {ω | z ω ∈ E} = ⋃ v ∈ E, {ω | z ω = v} := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun h => ⟨_, h, rfl⟩, fun ⟨i, hi, h⟩ => ?_⟩
    change z ω = i at h
    change z ω ∈ E
    rwa [h]
  rw [h]
  refine (prob_biUnion_le hμ E _).trans ?_
  calc ∑ v ∈ E, prob μ {ω | z ω = v} ≤ ∑ _v ∈ E, u := sum_le_sum fun v _ => hz v
    _ = #E * u := by rw [sum_const, nsmul_eq_mul]

/-- **Transfer of the direct-product bound, without puncturing** (§5). Masks `m` (weights
`κm`), planted bits `x` (weights `μ`) and coins `ρ` (weights `ν`); the seed is `z m x`, the
decoder with advice `α` proposes `dec m α x`, and the advice actually used is `A m x`. Under the
hypotheses of `PlantedReads.combined_bound` for the right roots, and if the seeds with a far
partner within `T` have mass at most `δ`, then for `t ≤ T` and `q r ≤ r - ⌊2t/3⌋`,
`Pr[at most t violated lines] ≤ δ + min {1, (100/99) 2^a e^{-r D(q‖p)}}`. -/
theorem transfer_bound {M X R : Type*} [Fintype M] [Fintype X] [Fintype R] {a : ℕ}
    {κm : M → ℝ} {μ : X → ℝ} {ν : R → ℝ} (hκ : IsProb κm) (hμ : IsProb μ) (hν : IsProb ν)
    (hdeg : DegLE W 4) {κ T t : ℕ} (hexp : NbhdExpGe W κ) {c : Fin r → Fin n}
    (hc : Function.Injective c) (z : M → X → Fin n → G)
    (dec : M → (Fin a → Bool) → X → Fin n → G) (A : M → X → Fin a → Bool)
    (C : M → (Fin a → Bool) → R → X → Finset (Fin r)) {p q δ : ℝ}
    (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hagree : ∀ m α x, 99 / 100 ≤ prob ν {ρ | rightRoots c (z m x) (dec m α x) ⊆ C m α ρ x})
    (hdp : ∀ m α ρ (I : Finset (Fin r)), prob μ {x | I ⊆ C m α ρ x} ≤ p ^ #I)
    (hbad : prob (fun ω : M × X => κm ω.1 * μ ω.2)
      {ω | ¬ NoFarPartner W (z ω.1 ω.2) T κ} ≤ δ)
    (htT : t ≤ T) (hqt : q * r ≤ ((r - 2 * t / 3 : ℕ) : ℝ)) :
    prob (fun ω : M × X => κm ω.1 * μ ω.2)
        {ω | hammingDist (hostMap W (z ω.1 ω.2)) (hostMap W (dec ω.1 (A ω.1 ω.2) ω.2)) ≤ t} ≤
      δ + min 1 (100 / 99 * 2 ^ a * Real.exp (-(r * kl q p))) := by
  have hsub : {ω : M × X |
      hammingDist (hostMap W (z ω.1 ω.2)) (hostMap W (dec ω.1 (A ω.1 ω.2) ω.2)) ≤ t} ⊆
      {ω | ¬ NoFarPartner W (z ω.1 ω.2) T κ} ∪
      {ω | q * r ≤ #(rightRoots c (z ω.1 ω.2) (dec ω.1 (A ω.1 ω.2) ω.2))} := by
    intro ω hω
    by_cases hz : NoFarPartner W (z ω.1 ω.2) T κ
    · refine Or.inr (hqt.trans ?_)
      exact_mod_cast card_rightRoots_ge hdeg hexp hc hz htT hω
    · exact Or.inl hz
  have hprod := isProb_prod hκ hμ
  refine (prob_mono hprod.nonneg hsub).trans ((prob_union_le hprod.nonneg _ _).trans ?_)
  exact add_le_add hbad (combined_bound hκ hμ hν A (fun m α x => rightRoots c (z m x) (dec m α x))
    C hp hpq hq hagree hdp)

/-- **Transfer with a fixed puncturing** (§5). As `transfer_bound`, with roots outside a set `S`
satisfying the local incidence condition, `t` counting the violated external lines,
`t + 4 |S| ≤ T` and `q r ≤ r - 2t`. -/
theorem transfer_bound_punct {M X R : Type*} [Fintype M] [Fintype X] [Fintype R] {a : ℕ}
    {κm : M → ℝ} {μ : X → ℝ} {ν : R → ℝ} (hκ : IsProb κm) (hμ : IsProb μ) (hν : IsProb ν)
    (hdeg : DegLE W 4) {κ T t : ℕ} (hexp : NbhdExpGe W κ) {S : Finset (Fin n)}
    (hloc : LocalInc W S) {c : Fin r → Fin n} (hc : Function.Injective c) (hcS : ∀ i, c i ∉ S)
    (z : M → X → Fin n → G) (dec : M → (Fin a → Bool) → X → Fin n → G)
    (A : M → X → Fin a → Bool) (C : M → (Fin a → Bool) → R → X → Finset (Fin r)) {p q δ : ℝ}
    (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hagree : ∀ m α x, 99 / 100 ≤ prob ν {ρ | rightRoots c (z m x) (dec m α x) ⊆ C m α ρ x})
    (hdp : ∀ m α ρ (I : Finset (Fin r)), prob μ {x | I ⊆ C m α ρ x} ≤ p ^ #I)
    (hbad : prob (fun ω : M × X => κm ω.1 * μ ω.2)
      {ω | ¬ NoFarPartner W (z ω.1 ω.2) T κ} ≤ δ)
    (hT : t + 4 * #S ≤ T) (hqt : q * r ≤ ((r - 2 * t : ℕ) : ℝ)) :
    prob (fun ω : M × X => κm ω.1 * μ ω.2)
        {ω | #(extViol W S (z ω.1 ω.2) (dec ω.1 (A ω.1 ω.2) ω.2)) ≤ t} ≤
      δ + min 1 (100 / 99 * 2 ^ a * Real.exp (-(r * kl q p))) := by
  have hsub : {ω : M × X | #(extViol W S (z ω.1 ω.2) (dec ω.1 (A ω.1 ω.2) ω.2)) ≤ t} ⊆
      {ω | ¬ NoFarPartner W (z ω.1 ω.2) T κ} ∪
      {ω | q * r ≤ #(rightRoots c (z ω.1 ω.2) (dec ω.1 (A ω.1 ω.2) ω.2))} := by
    intro ω hω
    by_cases hz : NoFarPartner W (z ω.1 ω.2) T κ
    · refine Or.inr (hqt.trans ?_)
      exact_mod_cast card_rightRoots_ge_punct hdeg hexp hloc hc hcS hz hT hω
    · exact Or.inl hz
  have hprod := isProb_prod hκ hμ
  refine (prob_mono hprod.nonneg hsub).trans ((prob_union_le hprod.nonneg _ _).trans ?_)
  exact add_le_add hbad (combined_bound hκ hμ hν A (fun m α x => rightRoots c (z m x) (dec m α x))
    C hp hpq hq hagree hdp)

/-- Truncated subtraction only helps: `r - k ≤ ↑(r - k)`. -/
theorem sub_le_cast_sub (r k : ℕ) : (r : ℝ) - k ≤ ((r - k : ℕ) : ℝ) := by
  rcases le_total k r with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
    exact_mod_cast h

/-- The note's `q = 1 - ⌊2t/3⌋/r` satisfies the hypothesis `q r ≤ r - ⌊2t/3⌋` of
`transfer_bound`. -/
theorem q_mul_le (hr : 0 < r) (t : ℕ) :
    (1 - ((2 * t / 3 : ℕ) : ℝ) / r) * r ≤ ((r - 2 * t / 3 : ℕ) : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hr'.ne']
  exact sub_le_cast_sub r _

/-- The punctured `q = 1 - 2t/r` satisfies `q r ≤ r - 2t`. -/
theorem q_mul_le_punct (hr : 0 < r) (t : ℕ) :
    (1 - 2 * (t : ℝ) / r) * r ≤ ((r - 2 * t : ℕ) : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hr'.ne']
  have := sub_le_cast_sub r (2 * t)
  push_cast at this
  exact this

/-- **The arithmetic of q, without puncturing** (§5): `t ≤ (3/4 - ε) r` gives
`q = 1 - ⌊2t/3⌋/r ≥ 1/2 + 2ε/3`. -/
theorem q_ge (hr : 0 < r) {t : ℕ} {ε : ℝ} (ht : (t : ℝ) ≤ (3 / 4 - ε) * r) :
    1 / 2 + 2 * ε / 3 ≤ 1 - ((2 * t / 3 : ℕ) : ℝ) / r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hk : ((2 * t / 3 : ℕ) : ℝ) ≤ 2 * t / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * t) (n := 3)
    push_cast at this
    exact this
  have : ((2 * t / 3 : ℕ) : ℝ) / r ≤ (1 / 2 - 2 * ε / 3) := by
    rw [div_le_iff₀ hr']
    linarith
  linarith

/-- **The arithmetic of q, with puncturing** (§5): `t ≤ (1/4 - ε) r` gives
`q = 1 - 2t/r ≥ 1/2 + 2ε`. -/
theorem q_ge_punct (hr : 0 < r) {t : ℕ} {ε : ℝ} (ht : (t : ℝ) ≤ (1 / 4 - ε) * r) :
    1 / 2 + 2 * ε ≤ 1 - 2 * (t : ℝ) / r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have : 2 * (t : ℝ) / r ≤ 1 / 2 - 2 * ε := by
    rw [div_le_iff₀ hr']
    linarith
  linarith

/-- **Advice lower bound** (§5): a success probability `s > 0` below
`(100/99) 2^a e^{-r D}` forces `a ln 2 ≥ r D + ln s - ln (100/99)`. -/
theorem advice_lower_bound {a r : ℕ} {D s : ℝ} (hs : 0 < s)
    (h : s ≤ 100 / 99 * 2 ^ a * Real.exp (-(r * D))) :
    r * D + log s - log (100 / 99) ≤ a * log 2 := by
  have h1 := log_le_log hs h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_exp] at h1
  linarith

/-- The note's `p_B` is positive: the empty set is counted. -/
theorem pBound_pos (B d : ℕ) : 0 < DirectProduct.pBound B d := by
  unfold DirectProduct.pBound DirectProduct.goodCount
  refine div_pos ?_ (by positivity)
  exact_mod_cast card_pos.2 ⟨∅, by simp⟩

/-- **The direct-product hypothesis from the direct-product lemma**: under uniform planted bits, the
blocks where degree-`d` functions `Q_i` equal their phases contain a given `I` with probability
at most `p_B^{|I|}`. This is the hypothesis `hdp` of `transfer_bound`. -/
theorem prob_subset_agree_le {K : Type*} [Field K] [DecidableEq K] {B d : ℕ} {ω : K}
    (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) (Q : Fin r → (Fin r × Fin B → Bool) → K)
    (hQ : ∀ i, Q i ∈ DirectProduct.degLE K d) (I : Finset (Fin r)) :
    prob (unif (Fin r × Fin B → Bool))
        {x | I ⊆ univ.filter fun i => Q i x = DirectProduct.uMono ω (DirectProduct.block r B i) x}
      ≤ DirectProduct.pBound B d ^ #I := by
  have h : {x | I ⊆ univ.filter fun i => Q i x = DirectProduct.uMono ω
      (DirectProduct.block r B i) x} = (DirectProduct.agreeSet ω (DirectProduct.block r B) Q I :
        Set (Fin r × Fin B → Bool)) := by
    ext x
    simp only [mem_coe, DirectProduct.mem_agreeSet, subset_iff, mem_filter, mem_univ, true_and]
    rfl
  rw [h, prob_unif, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact DirectProduct.density_agreeSet_le hω0 hω1 Q I fun i _ => hQ i

end Transfer

end RobustRigidity

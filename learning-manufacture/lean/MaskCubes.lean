import ACCircuit

/-! # Masks and cubes: the quantifiers over masks and the inversion of fixed cubes

Formalises the deterministic and finite parts of the note auditing the last implication:
compression and masks. The note plants `K` bits `x` in a witness `z_M(x)` through a mask seed
`M`, with public word `π_M(x) = F_H(z_M(x))`, under a gauge hypothesis: for every fixed `x`,
`z_M(x)` is a uniform witness when `M` is drawn. §5 shows that the masks add no hypothesis: the
average error fraction of an inverter `C` on the cube of a random mask is exactly its error `ε`
on a uniform witness, and the probability that the cube of a mask carries an error lies between
`ε` and `2^K ε`. §2 bounds the probability of a bad mask (some witness of its cube has a
competitor) by `2^K ε_H`, and its Proposition shows that, on a good mask whose word coordinates
are constants or functions of one bit, one-hot reads decode `x` on the cube `C_M = Im π_M`,
local checks recognise exactly `C_M`, and the recogniser is an AC⁰ program with `O(m)` entries.
§3 joins `q` good cubes by selecting the first positive test. The planting and its gauge, the
quasi-uniqueness lemma `ε_H ≤ exp(-cn)` and the computation of the witness from the bits stay
on paper; here they are hypotheses or data.

Setting.
- Masses. For weights `w : α → ℝ` on a finite type, `pr w p = ∑_{a | p a} w a`; `unif α` is the
  uniform law. The mask law is `μ : Mk → ℝ` on a finite type `Mk` of seeds and the witness law
  is `ν : Z → ℝ` on a finite type `Z` (`ν = unif Z` in the note).
- §5. Inputs are `x : Fin K → Bool` (`2^K` of them), `wit M x` is `z_M(x)`, `F : Z → Y` is the
  public map (the note's `F_H`, e.g. `HostMap.hostMap W` with `Z = G^n` and `Y = G^m`), so
  `π_M(x) = F (wit M x)`, and `C : Y → Z` is an inverter. `Gauge μ ν wit`: for every `x` and
  `z`, `Pr_M[z_M(x) = z] = ν z`. `eventSet wit P M` is `{x | P(z_M(x))}`, `errSet F C wit M` is
  `E_M = {x | C(π_M(x)) ≠ z_M(x)}` and `errProb ν F C` is `ε = Pr_Z[C(F(Z)) ≠ Z]`.
- §2. `HasCompetitor F z`: some `z' ≠ z` has `F z' = F z`; `competitorProb ν F` is
  `ε_H = Pr_Z[Z has a competitor]`; `Good F wit M`: every `z_M(x)` is the only preimage of
  `π_M(x)`, and `M` is bad otherwise.
- One cube. Words are `y : Fin m → S`. `Local src tab π`: `π(x)_j = tab_j(x_b)` if
  `src j = some b`, and `π(x)_j = tab_j(false)` if `src j = none` (`bitAt`); `OneBitCoords π`:
  every coordinate is a constant or a function of one bit. `ReadPlan src tab pick`: for every
  bit `i`, `src (pick i) = some i` and `tab_{pick i}(false) ≠ tab_{pick i}(true)`.
  `decodeBits tab pick y` reads `x_i` as `[y_{pick i} = tab_{pick i}(true)]`;
  `recognise src tab pick y` checks `y_j = tab_j(bit read)` for every `j`;
  `invertCube w tab pick y = w(decodeBits tab pick y)` for a witness map `w` (`w = wit M`).
- Programs are those of `ACCircuit.lean`: `HasAC Q f s h` says that `f` has a program with at
  most `s` entries (literals included) and depth at most `h` over the gate set `Q`, and `Q = ∅`
  is AC⁰. A word enters through its one-hot bits `oneHot y (j, s) = [y_j = s]`. `checkGate` is
  the local check of one coordinate, `recogGate` the AND of the `m` checks, and `unionGate` the
  OR of the `recogGate` of a list of masks.
- §3. For tests `test : Mk → Y → Bool` and decoders `dec : Mk → Y → Z`,
  `CubeSpec F wit test dec M`: `test M` accepts exactly the cube of `M`, and `dec M` returns
  `z_M(x)` on `π_M(x)`. `firstDecode test dec Ms y` is the output of the decoder of the first
  mask of the list `Ms` whose test accepts `y` (`none` if there is none), `unionRec test Ms y`
  is the OR of the tests, and `orSelect test dec φ Ms y a` is the OR over the masks of
  `test M y ∧ φ(dec M y) = a`. `cubeTest` and `cubeDec` are the recognisers and inverters of
  local cubes.

Main results
1. Quantifiers (§5). `Gauge.pr_comp`, `gauge_iff_pr_comp`: the gauge holds for every event,
   `Pr_M[P(z_M(x))] = Pr_Z[P]`; `Gauge.sum_eq`: `μ` and `ν` have the same total mass. For every
   event `P`: `sum_mul_card_eventSet` (`∑_M μ(M) |E^P_M| = 2^K Pr_Z[P]`),
   `expect_frac_eventSet`, `pr_le_pr_nonempty` and `pr_nonempty_le`.
   **`expect_card_errSet`** : `E_M[|E_M| / 2^K] = ε`; **`quantifiers`** : this identity and
   `ε ≤ Pr_M[E_M ≠ ∅] ≤ 2^K ε`. `pr_unif` : for `ν = unif Z`, `ε = |{z | C(F z) ≠ z}| / |Z|`.
2. Bad masks (§2). `not_good_iff` : a mask is bad iff some witness of its cube has a
   competitor; **`pr_bad_le`** : `Pr_M[M bad] ≤ 2^K ε_H`; `competitorProb_le_pr_bad` :
   `ε_H ≤ Pr_M[M bad]`.
3. One cube (§2, Proposition). `exists_local_iff` : local data exist iff every coordinate is a
   constant or a function of one bit. **`injective_of_good`** : a good mask with an injective
   witness map has an injective word map. (a) **`exists_reader`**, `exists_readPlan` : for an
   injective local `π`, every bit `i` is read by a coordinate `j_i` with two distinct symbols;
   `ReadPlan.injective`, `ReadPlan.le` (`K ≤ m`). (b) **`decodeBits_eq`** : the one-hot reads
   recover `x` on `Im π`. (c) **`recognise_iff`** : the recogniser accepts exactly `Im π`.
   (d) `invertCube_eq` : the inverter returns `w(x)` on `π(x)`; **`invertCube_unique`** : on a
   good mask, it returns the only preimage of every accepted word.
4. Programs (§2). `hasAC_any` (the OR twin of `ACCircuit.HasAC.all`), `hasAC_and2`,
   `hasAC_dnf2`; `hasAC_checkGate` : each local check has at most `7` entries and depth `2`;
   **`hasAC_recogGate`** : the recogniser is an AC⁰ program with at most `7 m + 1` entries and
   depth `3`, whatever the mask; `checkGate_oneHot`, **`recogGate_oneHot`** : on one-hot words it
   computes `recognise`; `decodeBits_oneHot` : each decoded bit is one literal.
   **`cubeProposition`** : 3 and 4 together, for a good mask with an injective witness map and
   local coordinates.
5. Unions of cubes (§3). **`wit_eq_of_overlap`** : on overlaps the witnesses agree;
   `CubeSpec.dec_eq`; **`unionRec_iff`** : the union recogniser accepts exactly the union;
   `firstDecode_eq_none_iff`; **`firstDecode_eq_some`** : on every word of the union, the first
   positive test returns every preimage, hence the unique witness; `firstDecode_spec` : every
   answer is a preimage; **`orSelect_iff`** : the OR of the masked outputs is the one-hot value
   of the witness; **`unionCubes`** : the corollary, abstract form. For local cubes:
   `cubeSpec_of_local`, **`hasAC_unionGate`** (at most `q (7 m + 1) + 1` entries, depth `4`),
   `unionGate_oneHot`, **`localCubeUnion`** : the corollary for `q` good local cubes.

Comparison with the note
- §5 holds for any witness law `ν`: only "the law of `z_M(x)` does not depend on `x`" enters,
  and uniformity is never used. The mask weights need only be nonnegative (`Gauge.sum_eq` gives
  total mass `1` when `ν` has it). Both bounds come from `∑_M μ(M) |E_M| = 2^K ε`: the upper one
  from `1 ≤ |E_M|` on nonempty sets (the note's union over the `2^K` inputs), the lower one from
  `|E_M| ≤ 2^K`.
- §2, bad masks: `not_good_iff` identifies a bad mask with a nonempty event set for the event
  "has a competitor", so `pr_bad_le` is the upper bound of §5 for that event; the lower bound
  `ε_H ≤ Pr_M[M bad]` also holds (`competitorProb_le_pr_bad`).
- Proposition: as in the note's proof, the injectivity of `π_M` uses the injectivity of
  `x ↦ z_M(x)` (a hypothesis of the note's §1) besides goodness (`injective_of_good`). The
  coordinate `j_i` is `pick i`, and the two distinct symbols are part of `ReadPlan`. The
  recogniser needs no goodness, only locality and the reading plan; its "only if" direction does
  not need the plan. The witness map is data: the inverter is exact on the cube
  (`invertCube_eq`) whatever `w` costs.
- Size: the program counts every entry. Each check re-reads its bit instead of sharing `K`
  reads, so the count is `m` checks of at most `7` entries plus one AND, `7 m + 1`, with depth
  `3`, rather than `K + O(m) + 1`; since `K ≤ m`, this is the note's `O(m)`, with a constant
  independent of `M`. The input is the one-hot encoding of the word.
- §3: the selection uses only the goodness of the mask it selects, and uniqueness makes every
  preimage its output; off the union it answers `none` (the note's arbitrary answer). The OR of
  the masked one-hot outputs is `orSelect`, for any observable `φ` (the whole witness, or one
  letter). In `localCubeUnion` the reading plans are given; `exists_readPlan` supplies one for
  each good mask with an injective witness map and local coordinates.

Not formalised
- The multiroot planting and its gauge: the uniformity of `z_M(x)`, the injectivity of
  `x ↦ z_M(x)` and the locality of `π_M` are hypotheses. The quasi-uniqueness lemma
  `ε_H ≤ exp(-cn)` and the regime `K = o(n)` are not used: the bounds are stated for every `K`
  and every `ε`, `ε_H`.
- The computation of the hidden letters from the bits (prefix sums modulo `3` over blocks of
  `B = 2^d` bits with `B - 1` additions, multiplication tables by the masks), hence the size
  `O(n)` of the inverter circuit, the fan-in-2 form of the Proposition, and the `O(q n)` circuit
  of the union inverter (only its recogniser is counted here).
- §4 (direct product, AC⁰[2] approximation and advice), §6 (the assembly and `NP ⊆ P/poly`).

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
`Gauge`, `Good`, `Local`, `ReadPlan`, `CubeSpec` and the nonnegativity of the mask weights are
explicit hypotheses (definitions of propositions, never postulated).
-/

namespace MaskCubes

open Finset ACCircuit

/-! ## Part A. Masses of events -/

section Mass

variable {α : Type*} [Fintype α]

/-- The mass `Pr_w[p] = ∑_{a | p a} w a` of the event `p` under the weights `w`. -/
def pr (w : α → ℝ) (p : α → Prop) [DecidablePred p] : ℝ := ∑ a ∈ univ.filter p, w a

/-- The mass as a sum of indicators. -/
theorem pr_eq_sum_ite (w : α → ℝ) (p : α → Prop) [DecidablePred p] :
    pr w p = ∑ a, if p a then w a else 0 := by
  rw [pr, sum_filter]

/-- Equivalent events have the same mass. -/
theorem pr_congr (w : α → ℝ) {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a ↔ q a) : pr w p = pr w q := by
  rw [pr, pr, filter_congr fun a _ => h a]

/-- Nonnegative weights give nonnegative masses. -/
theorem pr_nonneg {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (p : α → Prop) [DecidablePred p] :
    0 ≤ pr w p :=
  sum_nonneg fun a _ => hw a

/-- The uniform law on a finite type. -/
noncomputable def unif (α : Type*) [Fintype α] : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹

/-- Under the uniform law, the mass of an event is its density. -/
theorem pr_unif (p : α → Prop) [DecidablePred p] :
    pr (unif α) p = (univ.filter p).card / Fintype.card α := by
  rw [pr, div_eq_mul_inv, ← nsmul_eq_mul]
  exact sum_const _

end Mass

/-! ## Part B. The gauge and the quantifiers (§5) -/

section Gauge

variable {Mk Z Y : Type*} [Fintype Mk] [Fintype Z] [DecidableEq Z] {K : ℕ}

/-- **The gauge hypothesis.** For every input `x`, the law of `z_M(x)` under the mask law `μ`
is `ν`: `Pr_M[z_M(x) = z] = ν z` for every `z`. -/
def Gauge (μ : Mk → ℝ) (ν : Z → ℝ) (wit : Mk → (Fin K → Bool) → Z) : Prop :=
  ∀ x z, pr μ (fun M => wit M x = z) = ν z

variable {μ : Mk → ℝ} {ν : Z → ℝ} {wit : Mk → (Fin K → Bool) → Z}

/-- The gauge, for every event: `Pr_M[P(z_M(x))] = Pr_Z[P(Z)]`. -/
theorem Gauge.pr_comp (h : Gauge μ ν wit) (x : Fin K → Bool) (P : Z → Prop)
    [DecidablePred P] : pr μ (fun M => P (wit M x)) = pr ν P := by
  have key : ∀ M, (if P (wit M x) then μ M else 0) =
      ∑ z, if wit M x = z then (if P z then μ M else 0) else 0 := by
    intro M
    rw [sum_ite_eq]
    simp
  rw [pr_eq_sum_ite, sum_congr rfl fun M _ => key M, sum_comm, pr_eq_sum_ite]
  refine sum_congr rfl fun z _ => ?_
  rw [← h x z, pr_eq_sum_ite]
  split_ifs with hz
  · exact sum_congr rfl fun M _ => by split_ifs <;> rfl
  · simp

/-- Under the gauge, the mask weights and the witness law have the same total mass. -/
theorem Gauge.sum_eq (h : Gauge μ ν wit) : ∑ M, μ M = ∑ z, ν z := by
  have := h.pr_comp (fun _ => false) fun _ => True
  simpa [pr] using this

/-- Conversely, the form for every event gives the gauge. -/
theorem gauge_iff_pr_comp :
    Gauge μ ν wit ↔ ∀ x (P : Z → Prop) [DecidablePred P], pr μ (fun M => P (wit M x)) = pr ν P := by
  refine ⟨fun h x P _ => h.pr_comp x P, fun h x z => ?_⟩
  rw [h x (fun z' => z' = z)]
  simp [pr, filter_eq']

/-- The inputs `x` whose witness `z_M(x)` lies in the event `P`. -/
def eventSet (wit : Mk → (Fin K → Bool) → Z) (P : Z → Prop) [DecidablePred P] (M : Mk) :
    Finset (Fin K → Bool) :=
  univ.filter fun x => P (wit M x)

/-- The cube has `2^K` points. -/
theorem card_cube : (Fintype.card (Fin K → Bool) : ℝ) = 2 ^ K := by
  simp

omit [Fintype Mk] [Fintype Z] [DecidableEq Z] in
/-- An event set has at most `2^K` points. -/
theorem card_eventSet_le (P : Z → Prop) [DecidablePred P] (M : Mk) :
    ((eventSet wit P M).card : ℝ) ≤ 2 ^ K := by
  rw [← card_cube, ← card_univ]
  exact_mod_cast card_le_univ _

/-- `∑_M μ(M) |E_M| = 2^K Pr_Z[P]` for the event sets of any `P`. -/
theorem sum_mul_card_eventSet (h : Gauge μ ν wit) (P : Z → Prop) [DecidablePred P] :
    ∑ M, μ M * (eventSet wit P M).card = 2 ^ K * pr ν P := by
  have hM : ∀ M, μ M * ((eventSet wit P M).card : ℝ) = ∑ x, if P (wit M x) then μ M else 0 := by
    intro M
    rw [eventSet, card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl fun M _ => hM M, sum_comm]
  rw [sum_congr rfl fun x _ => (pr_eq_sum_ite μ (fun M => P (wit M x))).symm.trans
    (h.pr_comp x P)]
  rw [sum_const, card_univ, nsmul_eq_mul, card_cube]

/-- **`E_M[|E_M| / 2^K] = Pr_Z[P]`** for the event sets of any `P`. -/
theorem expect_frac_eventSet (h : Gauge μ ν wit) (P : Z → Prop) [DecidablePred P] :
    ∑ M, μ M * ((eventSet wit P M).card / 2 ^ K) = pr ν P := by
  have h2 : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero _ two_ne_zero
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  rw [← sum_mul, sum_mul_card_eventSet h P, mul_comm, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- Lower bound: `Pr_Z[P] ≤ Pr_M[E_M ≠ ∅]`. -/
theorem pr_le_pr_nonempty (hμ : ∀ M, 0 ≤ μ M) (h : Gauge μ ν wit) (P : Z → Prop)
    [DecidablePred P] : pr ν P ≤ pr μ (fun M => (eventSet wit P M).Nonempty) := by
  rw [← expect_frac_eventSet h P, pr_eq_sum_ite]
  refine sum_le_sum fun M _ => ?_
  have h2 : (0 : ℝ) < 2 ^ K := pow_pos two_pos _
  split_ifs with hne
  · have : ((eventSet wit P M).card : ℝ) / 2 ^ K ≤ 1 :=
      (div_le_one h2).2 (card_eventSet_le P M)
    simpa using mul_le_mul_of_nonneg_left this (hμ M)
  · rw [not_nonempty_iff_eq_empty.1 hne]
    simp

/-- Upper bound: `Pr_M[E_M ≠ ∅] ≤ 2^K Pr_Z[P]` (union bound over the `2^K` inputs). -/
theorem pr_nonempty_le (hμ : ∀ M, 0 ≤ μ M) (h : Gauge μ ν wit) (P : Z → Prop)
    [DecidablePred P] : pr μ (fun M => (eventSet wit P M).Nonempty) ≤ 2 ^ K * pr ν P := by
  rw [← sum_mul_card_eventSet h P, pr_eq_sum_ite]
  refine sum_le_sum fun M _ => ?_
  split_ifs with hne
  · have : (1 : ℝ) ≤ (eventSet wit P M).card := by exact_mod_cast hne.card_pos
    simpa using mul_le_mul_of_nonneg_left this (hμ M)
  · exact mul_nonneg (hμ M) (Nat.cast_nonneg _)

/-- The error probability `ε = Pr_Z[C(F(Z)) ≠ Z]` of the inverter `C` on a witness drawn from
`ν`. -/
def errProb (ν : Z → ℝ) (F : Z → Y) (C : Y → Z) : ℝ := pr ν fun z => C (F z) ≠ z

/-- The error set `E_M = {x | C(π_M(x)) ≠ z_M(x)}`, with `π_M(x) = F(z_M(x))`. -/
def errSet (F : Z → Y) (C : Y → Z) (wit : Mk → (Fin K → Bool) → Z) (M : Mk) :
    Finset (Fin K → Bool) :=
  eventSet wit (fun z => C (F z) ≠ z) M

/-- **§5, the identity**: `E_M[|E_M| / 2^K] = ε`. -/
theorem expect_card_errSet (h : Gauge μ ν wit) (F : Z → Y) (C : Y → Z) :
    ∑ M, μ M * ((errSet F C wit M).card / 2 ^ K) = errProb ν F C :=
  expect_frac_eventSet h _

/-- **§5, the quantifiers**: `E_M[|E_M| / 2^K] = ε` and `ε ≤ Pr_M[E_M ≠ ∅] ≤ 2^K ε`. -/
theorem quantifiers (hμ : ∀ M, 0 ≤ μ M) (h : Gauge μ ν wit) (F : Z → Y) (C : Y → Z) :
    ∑ M, μ M * ((errSet F C wit M).card / 2 ^ K) = errProb ν F C ∧
      errProb ν F C ≤ pr μ (fun M => (errSet F C wit M).Nonempty) ∧
      pr μ (fun M => (errSet F C wit M).Nonempty) ≤ 2 ^ K * errProb ν F C :=
  ⟨expect_card_errSet h F C, pr_le_pr_nonempty hμ h _, pr_nonempty_le hμ h _⟩

end Gauge

/-! ## Part C. Bad masks (§2) -/

section Bad

variable {Mk Z Y : Type*} {K : ℕ}

/-- `z` has a competitor: another `z' ≠ z` with the same public word. -/
def HasCompetitor (F : Z → Y) (z : Z) : Prop := ∃ z', z' ≠ z ∧ F z' = F z

/-- A mask is good if every witness `z_M(x)` is the only preimage of its word `π_M(x)`. -/
def Good (F : Z → Y) (wit : Mk → (Fin K → Bool) → Z) (M : Mk) : Prop :=
  ∀ x z, F z = F (wit M x) → z = wit M x

instance [Fintype Z] [DecidableEq Z] [DecidableEq Y] (F : Z → Y) :
    DecidablePred (HasCompetitor F) := fun z => by
  unfold HasCompetitor; infer_instance

instance [Fintype Z] [DecidableEq Z] [DecidableEq Y] (F : Z → Y)
    (wit : Mk → (Fin K → Bool) → Z) (M : Mk) : Decidable (Good F wit M) := by
  unfold Good; infer_instance

/-- The competitor probability `ε_H = Pr_Z[Z has a competitor]`. -/
def competitorProb [Fintype Z] [DecidableEq Z] [DecidableEq Y] (ν : Z → ℝ) (F : Z → Y) : ℝ :=
  pr ν (HasCompetitor F)

/-- A mask is bad iff some input has a witness with a competitor. -/
theorem not_good_iff [Fintype Z] [DecidableEq Z] [DecidableEq Y] {F : Z → Y}
    {wit : Mk → (Fin K → Bool) → Z} {M : Mk} :
    ¬ Good F wit M ↔ (eventSet wit (HasCompetitor F) M).Nonempty := by
  rw [eventSet, filter_nonempty_iff]
  simp only [mem_univ, true_and, Good, HasCompetitor, not_forall]
  constructor
  · rintro ⟨x, z, hz, hne⟩
    exact ⟨x, z, hne, hz⟩
  · rintro ⟨x, z, hne, hz⟩
    exact ⟨x, z, hz, hne⟩

/-- **§2, bad masks**: `Pr_M[M bad] ≤ 2^K ε_H`. -/
theorem pr_bad_le [Fintype Mk] [Fintype Z] [DecidableEq Z] [DecidableEq Y] {μ : Mk → ℝ}
    {ν : Z → ℝ} {wit : Mk → (Fin K → Bool) → Z} (hμ : ∀ M, 0 ≤ μ M) (h : Gauge μ ν wit)
    (F : Z → Y) : pr μ (fun M => ¬ Good F wit M) ≤ 2 ^ K * competitorProb ν F := by
  rw [pr_congr μ fun M => not_good_iff]
  exact pr_nonempty_le hμ h _

/-- Conversely, `ε_H ≤ Pr_M[M bad]`. -/
theorem competitorProb_le_pr_bad [Fintype Mk] [Fintype Z] [DecidableEq Z] [DecidableEq Y]
    {μ : Mk → ℝ} {ν : Z → ℝ} {wit : Mk → (Fin K → Bool) → Z} (hμ : ∀ M, 0 ≤ μ M)
    (h : Gauge μ ν wit) (F : Z → Y) : competitorProb ν F ≤ pr μ (fun M => ¬ Good F wit M) := by
  rw [pr_congr μ fun M => not_good_iff]
  exact pr_le_pr_nonempty hμ h _

end Bad

/-! ## Part D. One cube: reading the bits (§2, Proposition) -/

section Cube

variable {K m : ℕ} {S : Type*}

/-- The bit read at an optional index: `x_b` for `some b`, `false` for `none`. -/
def bitAt : Option (Fin K) → (Fin K → Bool) → Bool
  | none, _ => false
  | some b, x => x b

/-- **Local coordinates.** `π(x)_j = tab_j(x_{b_j})` when `src j = some b_j`, and the constant
`tab_j(false)` when `src j = none`. -/
def Local (src : Fin m → Option (Fin K)) (tab : Fin m → Bool → S)
    (π : (Fin K → Bool) → Fin m → S) : Prop :=
  ∀ x j, π x j = tab j (bitAt (src j) x)

/-- Each coordinate of `π` is a constant or a function of a single bit. -/
def OneBitCoords (π : (Fin K → Bool) → Fin m → S) : Prop :=
  ∀ j, (∃ c, ∀ x, π x j = c) ∨ ∃ (b : Fin K) (f : Bool → S), ∀ x, π x j = f (x b)

/-- Local data exist exactly when every coordinate is a constant or a function of one bit. -/
theorem exists_local_iff {π : (Fin K → Bool) → Fin m → S} :
    (∃ src tab, Local src tab π) ↔ OneBitCoords π := by
  constructor
  · rintro ⟨src, tab, h⟩ j
    cases hs : src j with
    | none => exact Or.inl ⟨tab j false, fun x => by rw [h, hs]; rfl⟩
    | some b => exact Or.inr ⟨b, tab j, fun x => by rw [h, hs]; rfl⟩
  · intro h
    have : ∀ j, ∃ (o : Option (Fin K)) (t : Bool → S), ∀ x, π x j = t (bitAt o x) := by
      intro j
      rcases h j with ⟨c, hc⟩ | ⟨b, f, hf⟩
      · exact ⟨none, fun _ => c, fun x => hc x⟩
      · exact ⟨some b, f, fun x => hf x⟩
    choose src tab h using this
    exact ⟨src, tab, fun x j => h j x⟩

/-- A reading plan: for each bit `i`, a coordinate `pick i` that reads `x_i` and shows it with
two distinct symbols. -/
def ReadPlan (src : Fin m → Option (Fin K)) (tab : Fin m → Bool → S) (pick : Fin K → Fin m) :
    Prop :=
  ∀ i, src (pick i) = some i ∧ tab (pick i) false ≠ tab (pick i) true

variable {src : Fin m → Option (Fin K)} {tab : Fin m → Bool → S}
  {π : (Fin K → Bool) → Fin m → S} {pick : Fin K → Fin m}

/-- **(a)** For an injective local `π`, every bit `i` is read by some coordinate `j` with two
distinct symbols. -/
theorem exists_reader (hπ : Function.Injective π) (hloc : Local src tab π) (i : Fin K) :
    ∃ j, src j = some i ∧ tab j false ≠ tab j true := by
  have hne : π (fun _ => false) ≠ π (Function.update (fun _ => false) i true) := by
    intro h
    have := congrFun (hπ h) i
    simp at this
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  rw [hloc, hloc] at hj
  cases hs : src j with
  | none => simp [bitAt, hs] at hj
  | some b =>
    rw [hs] at hj
    by_cases hb : b = i
    · subst hb
      simp only [bitAt, Function.update_self] at hj
      exact ⟨j, hs, hj⟩
    · simp [bitAt, Function.update_of_ne hb] at hj

/-- **(a)** An injective local `π` has a reading plan. -/
theorem exists_readPlan (hπ : Function.Injective π) (hloc : Local src tab π) :
    ∃ pick, ReadPlan src tab pick := by
  choose pick hpick using exists_reader hπ hloc
  exact ⟨pick, hpick⟩

/-- Distinct bits are read on distinct coordinates. -/
theorem ReadPlan.injective (hplan : ReadPlan src tab pick) : Function.Injective pick := by
  intro i i' h
  have h1 := (hplan i).1
  rw [h, (hplan i').1] at h1
  exact (Option.some_injective _ h1).symm

/-- A reading plan uses `K` distinct coordinates, so `K ≤ m`. -/
theorem ReadPlan.le (hplan : ReadPlan src tab pick) : K ≤ m := by
  simpa using Fintype.card_le_of_injective pick hplan.injective

variable [DecidableEq S]

/-- The decoder: `x_i` is read off coordinate `pick i` by one-hot comparison with the symbol
`tab_{pick i}(true)`. -/
def decodeBits (tab : Fin m → Bool → S) (pick : Fin K → Fin m) (y : Fin m → S) :
    Fin K → Bool :=
  fun i => decide (y (pick i) = tab (pick i) true)

/-- **(b)** The decoder recovers `x` on the cube `Im π`. -/
theorem decodeBits_eq (hloc : Local src tab π) (hplan : ReadPlan src tab pick)
    (x : Fin K → Bool) : decodeBits tab pick (π x) = x := by
  funext i
  obtain ⟨hs, hne⟩ := hplan i
  have hx : π x (pick i) = tab (pick i) (x i) := by rw [hloc, hs]; rfl
  simp only [decodeBits, hx]
  cases x i
  · simpa using hne
  · simp

/-- The recogniser: read the bits, then check that every coordinate carries the symbol that `π`
prescribes for the bit read (or the constant). -/
def recognise (src : Fin m → Option (Fin K)) (tab : Fin m → Bool → S) (pick : Fin K → Fin m)
    (y : Fin m → S) : Bool :=
  decide (∀ j, y j = tab j (bitAt (src j) (decodeBits tab pick y)))

/-- **(c)** The recogniser accepts exactly the cube `Im π`. -/
theorem recognise_iff (hloc : Local src tab π) (hplan : ReadPlan src tab pick)
    (y : Fin m → S) : recognise src tab pick y = true ↔ y ∈ Set.range π := by
  rw [recognise, decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨decodeBits tab pick y, funext fun j => (hloc _ j).trans (h j).symm⟩
  · rintro ⟨x, rfl⟩ j
    rw [decodeBits_eq hloc hplan, hloc]

/-- The inverter on one cube: decode the bits, then apply the witness map `w`. -/
def invertCube {Z : Type*} (w : (Fin K → Bool) → Z) (tab : Fin m → Bool → S)
    (pick : Fin K → Fin m) (y : Fin m → S) : Z :=
  w (decodeBits tab pick y)

/-- **(d)** The inverter is exact on the cube: it returns `w(x)` on `π(x)`. -/
theorem invertCube_eq {Z : Type*} (hloc : Local src tab π) (hplan : ReadPlan src tab pick)
    (w : (Fin K → Bool) → Z) (x : Fin K → Bool) : invertCube w tab pick (π x) = w x := by
  rw [invertCube, decodeBits_eq hloc hplan]

end Cube

/-! ## Part E. One cube with masks: good masks and the inverter -/

section GoodCube

variable {Mk Z : Type*} {K m : ℕ} {S : Type*} {F : Z → Fin m → S}
  {wit : Mk → (Fin K → Bool) → Z} {M : Mk}

/-- **A good mask with an injective witness map has an injective word map.** -/
theorem injective_of_good (hgood : Good F wit M) (hinj : Function.Injective (wit M)) :
    Function.Injective fun x => F (wit M x) :=
  fun x x' h => hinj (hgood x (wit M x') h.symm).symm

variable [DecidableEq S] {src : Fin m → Option (Fin K)} {tab : Fin m → Bool → S}
  {pick : Fin K → Fin m}

/-- **(d)** On a good mask, the inverter returns the only preimage of every accepted word. -/
theorem invertCube_unique (hgood : Good F wit M) (hloc : Local src tab fun x => F (wit M x))
    (hplan : ReadPlan src tab pick) {y : Fin m → S} {z : Z}
    (hy : recognise src tab pick y = true) (hz : F z = y) :
    invertCube (wit M) tab pick y = z := by
  obtain ⟨x, rfl⟩ := (recognise_iff hloc hplan y).1 hy
  rw [invertCube_eq hloc hplan]
  exact (hgood x z hz).symm

end GoodCube

/-! ## Part F. Programs for the recogniser (§2) -/

section Programs

variable {X : Type}

/-- **The OR of `r` functions** of size `≤ s` and depth `≤ h` has size `≤ r s + 1` and depth
`≤ h + 1` (the OR twin of `ACCircuit.HasAC.all`). -/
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

/-- The AND of two literals: three entries, depth `1`. -/
theorem hasAC_and2 (Q : Finset ℕ) (a c : X) (b₁ b₂ : Bool) :
    HasAC Q (fun u : X → Bool => (u a == b₁) && (u c == b₂)) 3 1 := by
  have h := HasAC.all (Q := Q) (s := 1) (h := 0)
    (Fs := [fun u => u a == b₁, fun u => u c == b₂]) fun F hF => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · exact HasAC.lit Q a b₁
      · exact HasAC.lit Q c b₂
  simp only [List.all_cons, List.all_nil, Bool.and_true] at h
  exact h

/-- A two-term DNF of literals: seven entries, depth `2`. -/
theorem hasAC_dnf2 (Q : Finset ℕ) (a c d e : X) (b₁ b₂ b₃ b₄ : Bool) :
    HasAC Q (fun u : X → Bool => ((u a == b₁) && (u c == b₂)) || ((u d == b₃) && (u e == b₄)))
      7 2 := by
  have h := hasAC_any (Q := Q) (s := 3) (h := 1)
    (Fs := [fun u => (u a == b₁) && (u c == b₂), fun u => (u d == b₃) && (u e == b₄)])
    fun F hF => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · exact hasAC_and2 Q a c b₁ b₂
      · exact hasAC_and2 Q d e b₃ b₄
  simp only [List.any_cons, List.any_nil, Bool.or_false] at h
  exact h

variable {K m : ℕ} {S : Type} [DecidableEq S]

/-- The one-hot encoding of a word: the bit `(j, s)` says `y_j = s`. -/
def oneHot (y : Fin m → S) : Fin m × S → Bool := fun p => decide (y p.1 = p.2)

/-- The local check of coordinate `j` on one-hot bits: for `src j = some b`, the bit `x_b` is
read at `(pick b, tab_{pick b}(true))` and the coordinate is compared with the symbol it
prescribes; for `src j = none`, with the constant. -/
def checkGate (src : Fin m → Option (Fin K)) (tab : Fin m → Bool → S) (pick : Fin K → Fin m)
    (j : Fin m) (u : Fin m × S → Bool) : Bool :=
  match src j with
  | none => u (j, tab j false) == true
  | some b => ((u (pick b, tab (pick b) true) == true) && (u (j, tab j true) == true)) ||
      ((u (pick b, tab (pick b) true) == false) && (u (j, tab j false) == true))

/-- The recogniser on one-hot bits: the AND of the `m` local checks. -/
def recogGate (src : Fin m → Option (Fin K)) (tab : Fin m → Bool → S) (pick : Fin K → Fin m)
    (u : Fin m × S → Bool) : Bool :=
  (List.finRange m).all fun j => checkGate src tab pick j u

variable (src : Fin m → Option (Fin K)) (tab : Fin m → Bool → S) (pick : Fin K → Fin m)

omit [DecidableEq S] in
/-- Each local check is a two-term DNF of literals: at most seven entries, depth `2`. -/
theorem hasAC_checkGate (j : Fin m) : HasAC ∅ (checkGate src tab pick j) 7 2 := by
  unfold checkGate
  cases src j with
  | none => exact (HasAC.lit ∅ (j, tab j false) true).mono (by norm_num) (by norm_num)
  | some b => exact hasAC_dnf2 ∅ _ _ _ _ _ _ _ _

omit [DecidableEq S] in
/-- **Size of the recogniser**: an AC⁰ program with at most `7 m + 1` entries and depth `3`
(`m` local checks of at most seven entries each, and one AND). -/
theorem hasAC_recogGate : HasAC ∅ (recogGate src tab pick) (7 * m + 1) 3 := by
  have h := HasAC.all (Fs := (List.finRange m).map (checkGate src tab pick)) fun F hF => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hF
    exact hasAC_checkGate src tab pick j
  rw [List.length_map, List.length_finRange, mul_comm] at h
  have he : (fun u => ((List.finRange m).map (checkGate src tab pick)).all fun F => F u) =
      recogGate src tab pick := by
    funext u
    rw [List.all_map]
    rfl
  rw [he] at h
  exact h

/-- On one-hot words, each check compares the coordinate with the symbol prescribed for the
bit read (or with the constant). -/
theorem checkGate_oneHot (j : Fin m) (y : Fin m → S) :
    checkGate src tab pick j (oneHot y) =
      decide (y j = tab j (bitAt (src j) (decodeBits tab pick y))) := by
  unfold checkGate
  cases src j with
  | none =>
    simp only [oneHot, bitAt, beq_true]
    rfl
  | some b =>
    simp only [oneHot, bitAt, decodeBits]
    by_cases h₁ : y (pick b) = tab (pick b) true <;> simp [h₁]

/-- On one-hot words, the program computes the recogniser. -/
theorem recogGate_oneHot (y : Fin m → S) :
    recogGate src tab pick (oneHot y) = recognise src tab pick y := by
  rw [recogGate, recognise, Bool.eq_iff_iff]
  simp [List.all_eq_true, checkGate_oneHot]

/-- Each decoded bit is one literal of the one-hot word. -/
theorem decodeBits_oneHot (y : Fin m → S) (i : Fin K) :
    (oneHot y (pick i, tab (pick i) true) == true) = decodeBits tab pick y i := by
  simp [oneHot, decodeBits]

end Programs

/-! ## Part G. The Proposition of §2 -/

section Proposition

variable {Mk Z : Type*} {K m : ℕ} {S : Type} [DecidableEq S] {F : Z → Fin m → S}
  {wit : Mk → (Fin K → Bool) → Z} {M : Mk} {src : Fin m → Option (Fin K)}
  {tab : Fin m → Bool → S}

/-- **The Proposition of §2, deterministic part.** For a good mask `M` with an injective witness
map and local coordinates, there is a reading plan (so `K ≤ m`) such that the decoder recovers
`x` on the cube, the recogniser accepts exactly the cube, the inverter returns `z_M(x)` on
`π_M(x)` and the only preimage of every accepted word, and the recogniser is an AC⁰ program with
at most `7 m + 1` entries and depth `3` on one-hot words. -/
theorem cubeProposition (hgood : Good F wit M) (hinj : Function.Injective (wit M))
    (hloc : Local src tab fun x => F (wit M x)) :
    ∃ pick : Fin K → Fin m, ReadPlan src tab pick ∧ K ≤ m ∧
      (∀ x, decodeBits tab pick (F (wit M x)) = x) ∧
      (∀ y, recognise src tab pick y = true ↔ ∃ x, F (wit M x) = y) ∧
      (∀ x, invertCube (wit M) tab pick (F (wit M x)) = wit M x) ∧
      (∀ y z, recognise src tab pick y = true → F z = y →
        invertCube (wit M) tab pick y = z) ∧
      HasAC ∅ (recogGate src tab pick) (7 * m + 1) 3 ∧
      ∀ y, recogGate src tab pick (oneHot y) = recognise src tab pick y := by
  obtain ⟨pick, hplan⟩ := exists_readPlan (injective_of_good hgood hinj) hloc
  exact ⟨pick, hplan, hplan.le, decodeBits_eq hloc hplan, fun y => recognise_iff hloc hplan y,
    invertCube_eq hloc hplan (wit M), fun _ _ hy hz => invertCube_unique hgood hloc hplan hy hz,
    hasAC_recogGate src tab pick, recogGate_oneHot src tab pick⟩

end Proposition

/-! ## Part H. Unions of cubes (§3) -/

section Union

variable {Mk Z Y : Type*} {K : ℕ}

/-- Selection by the first positive test: the output of the decoder of the first mask of the
list whose recogniser accepts `y`, or `none`. -/
def firstDecode (test : Mk → Y → Bool) (dec : Mk → Y → Z) : List Mk → Y → Option Z
  | [], _ => none
  | M :: Ms, y => if test M y then some (dec M y) else firstDecode test dec Ms y

/-- The union recogniser: the OR of the recognisers. -/
def unionRec (test : Mk → Y → Bool) (Ms : List Mk) (y : Y) : Bool := Ms.any fun M => test M y

/-- The OR of the masked outputs: `true` at `(y, a)` iff some recogniser accepts `y` and its
decoder's output `z` has `φ z = a` (with `φ = id`, the one-hot output; with `φ z = z v`, the
one-hot letter at `v`). -/
def orSelect {α : Type*} [DecidableEq α] (test : Mk → Y → Bool) (dec : Mk → Y → Z) (φ : Z → α)
    (Ms : List Mk) (y : Y) (a : α) : Bool :=
  Ms.any fun M => test M y && decide (φ (dec M y) = a)

/-- The recogniser of `M` accepts exactly the cube of `M`, and its decoder returns `z_M(x)` on
`π_M(x)`. -/
def CubeSpec (F : Z → Y) (wit : Mk → (Fin K → Bool) → Z) (test : Mk → Y → Bool)
    (dec : Mk → Y → Z) (M : Mk) : Prop :=
  (∀ y, test M y = true ↔ ∃ x, F (wit M x) = y) ∧ ∀ x, dec M (F (wit M x)) = wit M x

variable {F : Z → Y} {wit : Mk → (Fin K → Bool) → Z} {test : Mk → Y → Bool} {dec : Mk → Y → Z}
  {Ms : List Mk}

/-- **On overlaps the witnesses coincide**: a word of the cube of a good mask `M` that lies in
another cube has the same witness there. -/
theorem wit_eq_of_overlap {M M' : Mk} {x x' : Fin K → Bool} (hM : Good F wit M)
    (h : F (wit M' x') = F (wit M x)) : wit M' x' = wit M x :=
  hM x _ h

/-- On a good mask, the decoder returns every preimage of every accepted word. -/
theorem CubeSpec.dec_eq {M : Mk} {y : Y} {z : Z} (hs : CubeSpec F wit test dec M)
    (hgood : Good F wit M) (hy : test M y = true) (hz : F z = y) : dec M y = z := by
  obtain ⟨x, rfl⟩ := (hs.1 y).1 hy
  rw [hs.2 x]
  exact (hgood x z hz).symm

/-- The union recogniser accepts exactly the union of the cubes. -/
theorem unionRec_iff (hspec : ∀ M ∈ Ms, CubeSpec F wit test dec M) (y : Y) :
    unionRec test Ms y = true ↔ ∃ M ∈ Ms, ∃ x, F (wit M x) = y := by
  rw [unionRec, List.any_eq_true]
  exact ⟨fun ⟨M, hM, h⟩ => ⟨M, hM, ((hspec M hM).1 y).1 h⟩,
    fun ⟨M, hM, h⟩ => ⟨M, hM, ((hspec M hM).1 y).2 h⟩⟩

/-- The selection answers `none` exactly when no recogniser accepts. -/
theorem firstDecode_eq_none_iff (y : Y) :
    firstDecode test dec Ms y = none ↔ unionRec test Ms y = false := by
  induction Ms with
  | nil => simp [firstDecode, unionRec]
  | cons M Ms ih =>
    unfold unionRec at ih ⊢
    by_cases h : test M y = true <;> simp [firstDecode, h, ih]

/-- **Selection by the first positive test**: on every word `y` of the union, it returns every
preimage `z` of `y`, which is therefore unique. -/
theorem firstDecode_eq_some (hspec : ∀ M ∈ Ms, CubeSpec F wit test dec M)
    (hgood : ∀ M ∈ Ms, Good F wit M) {y : Y} {z : Z} (hy : unionRec test Ms y = true)
    (hz : F z = y) : firstDecode test dec Ms y = some z := by
  induction Ms with
  | nil => simp [unionRec] at hy
  | cons M Ms ih =>
    by_cases h : test M y = true
    · simp only [firstDecode, h, ↓reduceIte,
        (hspec M List.mem_cons_self).dec_eq (hgood M List.mem_cons_self) h hz]
    · simp only [firstDecode, h, Bool.false_eq_true, ↓reduceIte]
      refine ih (fun M' hM' => hspec M' (List.mem_cons_of_mem _ hM'))
        (fun M' hM' => hgood M' (List.mem_cons_of_mem _ hM')) ?_
      simpa [unionRec, h] using hy

/-- An answer of the selection is always a preimage. -/
theorem firstDecode_spec (hspec : ∀ M ∈ Ms, CubeSpec F wit test dec M) {y : Y} {z : Z}
    (h : firstDecode test dec Ms y = some z) : F z = y := by
  induction Ms with
  | nil => simp [firstDecode] at h
  | cons M Ms ih =>
    by_cases hr : test M y = true
    · simp only [firstDecode, hr, ↓reduceIte, Option.some_inj] at h
      obtain ⟨x, rfl⟩ := ((hspec M List.mem_cons_self).1 y).1 hr
      rw [← h, (hspec M List.mem_cons_self).2 x]
    · simp only [firstDecode, hr, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun M' hM' => hspec M' (List.mem_cons_of_mem _ hM')) h

/-- **The OR of the masked outputs** is the one-hot value of the witness: on a word `y = F(z)`,
it is `true` at `a` iff `y` is in the union and `φ z = a`. -/
theorem orSelect_iff {α : Type*} [DecidableEq α] (φ : Z → α)
    (hspec : ∀ M ∈ Ms, CubeSpec F wit test dec M) (hgood : ∀ M ∈ Ms, Good F wit M)
    {y : Y} {z : Z} (hz : F z = y) (a : α) :
    orSelect test dec φ Ms y a = true ↔ unionRec test Ms y = true ∧ φ z = a := by
  rw [orSelect, unionRec, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨M, hM, h⟩
    rw [Bool.and_eq_true, decide_eq_true_iff] at h
    rw [← (hspec M hM).dec_eq (hgood M hM) h.1 hz]
    exact ⟨⟨M, hM, h.1⟩, h.2⟩
  · rintro ⟨⟨M, hM, h⟩, rfl⟩
    refine ⟨M, hM, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_iff, (hspec M hM).dec_eq (hgood M hM) h hz]
    exact ⟨h, rfl⟩

/-- **Corollary of §3, abstract form.** For a list of good masks whose recognisers accept
exactly their cubes and whose decoders are exact there, the union recogniser accepts exactly the
union of the cubes, the selection by the first positive test returns `z_M(x)` on `π_M(x)` for
every mask of the list (the witness of every word of the union is unique, so overlaps agree),
and it answers `none` exactly off the union. -/
theorem unionCubes (hspec : ∀ M ∈ Ms, CubeSpec F wit test dec M)
    (hgood : ∀ M ∈ Ms, Good F wit M) :
    (∀ y, unionRec test Ms y = true ↔ ∃ M ∈ Ms, ∃ x, F (wit M x) = y) ∧
      (∀ M ∈ Ms, ∀ x, firstDecode test dec Ms (F (wit M x)) = some (wit M x)) ∧
      (∀ y z, unionRec test Ms y = true → F z = y → firstDecode test dec Ms y = some z) ∧
      ∀ y, firstDecode test dec Ms y = none ↔ ¬ ∃ M ∈ Ms, ∃ x, F (wit M x) = y := by
  refine ⟨unionRec_iff hspec, fun M hM x => ?_, fun y z hy hz => firstDecode_eq_some hspec hgood
    hy hz, fun y => ?_⟩
  · exact firstDecode_eq_some hspec hgood ((unionRec_iff hspec _).2 ⟨M, hM, x, rfl⟩) rfl
  · rw [firstDecode_eq_none_iff, ← unionRec_iff hspec, Bool.not_eq_true]

end Union

/-! ## Part I. Unions of local cubes -/

section LocalUnion

variable {Mk Z : Type*} {K m : ℕ} {S : Type} [DecidableEq S]

/-- The recogniser of the cube of each mask, from its local data. -/
def cubeTest (srcs : Mk → Fin m → Option (Fin K)) (tabs : Mk → Fin m → Bool → S)
    (picks : Mk → Fin K → Fin m) (M : Mk) : (Fin m → S) → Bool :=
  recognise (srcs M) (tabs M) (picks M)

/-- The inverter on the cube of each mask, from its local data and its witness map. -/
def cubeDec (wit : Mk → (Fin K → Bool) → Z) (tabs : Mk → Fin m → Bool → S)
    (picks : Mk → Fin K → Fin m) (M : Mk) : (Fin m → S) → Z :=
  invertCube (wit M) (tabs M) (picks M)

/-- The union recogniser on one-hot bits: the OR of the cube programs. -/
def unionGate (srcs : Mk → Fin m → Option (Fin K)) (tabs : Mk → Fin m → Bool → S)
    (picks : Mk → Fin K → Fin m) (Ms : List Mk) (u : Fin m × S → Bool) : Bool :=
  Ms.any fun M => recogGate (srcs M) (tabs M) (picks M) u

variable {F : Z → Fin m → S} {wit : Mk → (Fin K → Bool) → Z}
  (srcs : Mk → Fin m → Option (Fin K)) (tabs : Mk → Fin m → Bool → S)
  (picks : Mk → Fin K → Fin m)

/-- The recogniser and the inverter of a local cube meet `CubeSpec`. -/
theorem cubeSpec_of_local {M : Mk} (hloc : Local (srcs M) (tabs M) fun x => F (wit M x))
    (hplan : ReadPlan (srcs M) (tabs M) (picks M)) :
    CubeSpec F wit (cubeTest srcs tabs picks) (cubeDec wit tabs picks) M :=
  ⟨fun y => recognise_iff hloc hplan y, invertCube_eq hloc hplan (wit M)⟩

omit [DecidableEq S] in
/-- **Size of the union recogniser**: the OR of `q` cube programs is an AC⁰ program with at
most `q (7 m + 1) + 1` entries and depth `4`. -/
theorem hasAC_unionGate (Ms : List Mk) :
    HasAC ∅ (unionGate srcs tabs picks Ms) (Ms.length * (7 * m + 1) + 1) 4 := by
  have h := hasAC_any (Fs := Ms.map fun M => recogGate (srcs M) (tabs M) (picks M))
    fun G hG => by
      obtain ⟨M, -, rfl⟩ := List.mem_map.1 hG
      exact hasAC_recogGate (srcs M) (tabs M) (picks M)
  rw [List.length_map] at h
  have he : (fun u => (Ms.map fun M => recogGate (srcs M) (tabs M) (picks M)).any
      fun G => G u) = unionGate srcs tabs picks Ms := by
    funext u
    rw [List.any_map]
    rfl
  rw [he] at h
  exact h

/-- On one-hot words, the union program computes the union recogniser. -/
theorem unionGate_oneHot (Ms : List Mk) (y : Fin m → S) :
    unionGate srcs tabs picks Ms (oneHot y) = unionRec (cubeTest srcs tabs picks) Ms y := by
  simp only [unionGate, unionRec, cubeTest, recogGate_oneHot]

/-- **Corollary of §3 for local cubes.** For a list of `q` good masks with local coordinates and
reading plans, the union of the cube recognisers accepts exactly the union of the cubes, the
selection by the first positive test returns `z_M(x)` on `π_M(x)` and, more generally, the only
preimage of every word of the union, and the union recogniser is an AC⁰ program with at most
`q (7 m + 1) + 1` entries and depth `4` on one-hot words. -/
theorem localCubeUnion (Ms : List Mk) (hgood : ∀ M ∈ Ms, Good F wit M)
    (hloc : ∀ M ∈ Ms, Local (srcs M) (tabs M) fun x => F (wit M x))
    (hplan : ∀ M ∈ Ms, ReadPlan (srcs M) (tabs M) (picks M)) :
    (∀ y, unionRec (cubeTest srcs tabs picks) Ms y = true ↔ ∃ M ∈ Ms, ∃ x, F (wit M x) = y) ∧
      (∀ M ∈ Ms, ∀ x, firstDecode (cubeTest srcs tabs picks) (cubeDec wit tabs picks) Ms
        (F (wit M x)) = some (wit M x)) ∧
      (∀ y z, unionRec (cubeTest srcs tabs picks) Ms y = true → F z = y →
        firstDecode (cubeTest srcs tabs picks) (cubeDec wit tabs picks) Ms y = some z) ∧
      HasAC ∅ (unionGate srcs tabs picks Ms) (Ms.length * (7 * m + 1) + 1) 4 ∧
      ∀ y, unionGate srcs tabs picks Ms (oneHot y) = unionRec (cubeTest srcs tabs picks) Ms y := by
  have hspec : ∀ M ∈ Ms, CubeSpec F wit (cubeTest srcs tabs picks) (cubeDec wit tabs picks) M :=
    fun M hM => cubeSpec_of_local srcs tabs picks (hloc M hM) (hplan M hM)
  obtain ⟨h1, h2, h3, -⟩ := unionCubes hspec hgood
  exact ⟨h1, h2, h3, hasAC_unionGate srcs tabs picks Ms, unionGate_oneHot srcs tabs picks Ms⟩

end LocalUnion

end MaskCubes

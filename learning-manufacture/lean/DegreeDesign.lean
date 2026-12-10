import RankBounds

/-! # Degree-d zero-set invariants and designs of the instance curriculum `C_b` (rung S3)

Formalises the deterministic core of rung S3 of `last-gate/DEGREE-INVARIANTS.md`: the duality of
§1.2 (zero-set invariants, separators, designs), Lemma 1(b) of §1.3 (the Cov reformulation),
Theorem A of §3 with steps (i)–(iv) of its proof, Proposition 3 of §4 (the monomial separator),
Proposition 4(b) of §5, and steps (i), (ii) and (iv) of Proposition B of §6.7. It builds on
`ArrowInvariant.lean` (lived states `arrowA c`, invariants `Invariant c I`), `LinearInvariant.lean`
(indicators `ind F w`), `GadgetCurriculum.lean` (ports `Port m G`, labels, the curriculum
`C_b = curriculum W b`, `Sat`, `vars`, `blocks`, `touched`) and `RankBounds.lean`
(`exists_core`).

Setting. Polynomials are elements of `MvPolynomial α F` over an arbitrary field `F` (the paper
works over `F_q`); the degree is `totalDegree`, and the value of `P` on a state `w` is
`evalState P w = P(1_w)`. For a curriculum `c` (a list of lessons):
- `zeroSet S` is `Z(S)`, and `IsZeroSetInvariant c d S` says that `S` is a family of polynomials of
  degree `≤ d` whose zero set is an invariant of `c` (any family, finite or not);
- `IsSeparator c d P`: `deg P ≤ d`, `P` vanishes on `arrowA c` and `P(univ) ≠ 0`;
- `IsDesign c d ν`: `ν : Finset α → F` vanishes outside `arrowA c` (so it is a function on `A_C`
  extended by zero) and `∑_{a ⊇ T} ν(a) = 1` for every `|T| ≤ d`;
- `IsPacking c R` (a finite set of pairwise disjoint lessons of `c`), `Covers R T` (`R ∈ Cov(T)`)
  and `CovSolution c d f` (the equations `∑_{R ∈ Cov(T)} f(R) = 1`, `|T| ≤ d`).
For the host (scopes `W : Fin m → Fin 3 → Fin n`, right-hand side `b`): `boundary W I` is `∂I`;
`Expands W c s` says `|∂I| ≥ c|I|` for every `|I| ≤ s` (so `s_exp(c)` is the largest such `s`);
`Peels W K K'` says that `K' ⊇ K` is obtained by adding constraints one at a time, each with a
variable new to the constraints present (`K' \ K` is `K`-peelable); `Closed W s K` is closedness
in the sense of §3(ii); `satSet W b K` is `Sat(K)`, taken among the assignments of all `n`
variables, and `expect W b K φ` is the expectation under `Unif(K)`. For Proposition B,
`BaseSolution W b R` is an `R`-solution of the base affine system (single marginals and constraint
laws, signed), and `BaseSolution.PairwiseIndependent` says its constraint laws are PI.

Main results
1. §1.2 and Proposition 4(b). `IsDesign.sum_mul_evalState` : a design gives
   `∑_a ν(a) P(a) = P(univ)` for `deg P ≤ d`; `IsDesign.not_isSeparator`;
   `IsZeroSetInvariant.exists_separator` : a degree-`d` zero-set invariant contains a separator;
   `IsDesign.not_isZeroSetInvariant` : a design rules out every degree-`d` zero-set invariant;
   `exists_design_or_separator`, `exists_design_iff` : a design of degree `d` exists iff no
   separator of degree `d` does. These hold for every finite port type and every curriculum.
2. Lemma 1(b). `exists_design_iff_covSolution` : a design of degree `d` exists iff the Cov
   equations of degree `d` have a solution. The direction of Lemma 1(c) that is needed is
   `sum_covers_coeff_eq_zero` (a polynomial vanishing on `arrowA c` has
   `∑_{T : R ∈ Cov(T)} α_T = 0` for every packing `R`), proved by strong induction on `R` from the
   covering identity `sum_powerset_covers`; this replaces the Möbius inversion of the paper.
3. Theorem A. Step (i): `Peels.card_satSet` (`|G|^{|K|} · |Sat(K)| = |G|^n` for `∅`-peelable `K`),
   `Peels.expect_eq` (`marg Unif(K') = Unif(K)` along peeling, `|G|` invertible in `F`),
   `peels_union_of_boundary`, `Expands.peels_empty`, and `Expands.satisfiableOn` (`s_sat ≥ s_exp`,
   §1.4). Step (ii): `exists_closed` (under expansion, `|A| ≤ c·s/6` has a closed superset with
   `c|K| ≤ (c + 3)|A|`) and `Closed.peels`. Step (iii): `expect_eq_of_closed`. Step (iv):
   `designFun` (`f(R) = Unif(K)[R ⊆ π_x]`) and `covSolution_designFun`. The theorem itself:
   `theoremA` : with injective scopes, `(|G| : F) ≠ 0`, `c > 0` and `Expands W c s`, `C_b` has a
   design of every degree `d ≤ c·s/(2(c + 3))` over `F`, for every `b`;
   `theoremA_not_isSeparator`, `theoremA_not_isZeroSetInvariant` (no separator, no zero-set
   invariant of that degree); `theoremA_zmod` : over `ZMod q` with `q ∤ |G|`, all three at
   `d = ⌊c·s/(2(c + 3))⌋`.
4. Proposition 3. `exists_uncoverable` : for an unsatisfiable `T₀` and `|G| ≥ 2`, the set `Q` of
   the paper (`c_j` for `j ∈ T₀`, two cells of distinct values at one incidence of each
   `v ∈ V_{≥2}(T₀)`) has `|Q| ≤ 4|T₀|` (`two_mul_card_multVars_le`) and lies in no lived state;
   `exists_monomial_separator` : `x^Q` is a separator of degree `≤ 4|T₀|` over every field;
   `exists_separator_satWidth` : if `b` is unsatisfiable, a separator of degree `≤ 4(s_sat + 1)`
   exists; `separator_degree_bounds` : the two bounds of §4 ("Together") at once.
5. Proposition B, steps (i), (ii), (iv), over an integral domain `R`. `pi_law_uniform` (step (i)) :
   a PI law supported on `R_β` is uniform on a latin sub-square: its three supports have one size
   `h`, the marginals equal one constant `c` there with `h · c = 1`, the sub-square is closed under
   completion, and `h ∣ |G|` (`h` is the order of a stabiliser, the part of Lemma 9 that is used).
   `BaseSolution.pi_uniform`, `BaseSolution.card_support_eq_of_connected` (step (ii): `h` depends
   only on the variable, and is constant on a connected host). `BaseSolution.frozen` (step (iv)) :
   if no divisor `h > 1` of `|G|` is invertible in `R`, every PI base solution is frozen: some
   assignment `g` satisfies every constraint, every constraint law is `δ_{g|_j}` and every
   marginal of a variable in a constraint is `δ_{g_v}` (only these are frozen, as in the paper's
   corrected form). `BaseSolution.frozen_int` (`R = ℤ`, every `G`: step (i) alone gives `h = 1`)
   and `BaseSolution.frozen_zmod` (`R = ZMod p` for a `p`-group: the calibration `ℤ₃` over `F₃`).

Comparison with the paper.
- Fields: any field with `|G|` invertible stands for `F_q`, `q ∤ |G|`. Theorem A is stated for
  every `s` up to which the host expands, not only for `s_exp(c)`; this contains the paper's case.
- The 3-uniformity of the host is the explicit hypothesis of injective scopes (`hW`). Theorem A,
  Proposition 3 and Proposition B do not need `|G| ≥ 3`; Proposition 3 needs only `|G| ≥ 2`
  (`Nontrivial G`) and no injectivity of the scopes (the paper's proof invokes `|G| ≥ 3` for the
  uniqueness of the `Var` lesson of `v`; only the `Var` lesson covering the cell of `Q` whose value
  differs from `a^j_r` is used here).
- Consistency (step (iii)) needs neither expansion nor a bound on `|Sat(K)|`: closedness of
  `K₁, K₂` with `2|K_i| ≤ s` suffices.
- A design is a function on all states vanishing outside `arrowA c`, and a Cov solution is a
  function on all finite sets of lessons; only packings covering `T` enter, and they have at most
  `|T|` lessons, as in Lemma 1(b).
- Proposition B: steps (i), (ii), (iv) hold for every finite group over every integral domain;
  freezing needs no connectivity (H1) once no divisor `h > 1` of `|G|` is invertible.

Not formalised: the probabilistic statements (expansion of random hosts §1.4, the `Θ(n)`
consequences of §3–§4, (H1) and (H2) with high probability); the varieties `cl_d`, Lemma 1(a) and
the converse of Lemma 1(c); the description of packings as split partial assignments (§1.3); §2
(Proposition 2, the Nullstellensatz); "Where it breaks: `ℤ₃` over `F₃`" (§3); the zero-set
invariant of degree `(2 + 3|G|)(s_sat + 1)` (§4); Proposition 4(a), (c), (d), (e); §6.1–§6.6;
in §6.7 the affine systems `L_k`, Lemma 6, Proposition 7, Lemma 8, Lemma 9 (b) and (c), the port
graph, Proposition 10, step (iii) of Proposition B (holonomy, the subgroup table of `A₅`, (H2))
and Lemma 11; the experiments of §8.
-/

namespace DegreeDesign

open Finset M2 ArrowInvariant LinearInvariant GadgetCurriculum

/-! ## Polynomials on states, separators, zero-set invariants and designs (§1.2) -/

section Abstract

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Type*} [Field F]

/-- The value `P(w) := P(1_w)` of a polynomial in the port indicators on a state `w`. -/
noncomputable def evalState (P : MvPolynomial α F) (w : Finset α) : F :=
  MvPolynomial.eval (ind F w) P

omit [Fintype α] in
/-- On an indicator, a monomial `x^s` takes the value `[supp s ⊆ w]`. -/
theorem prod_ind_pow (s : α →₀ ℕ) (w : Finset α) :
    ∏ i ∈ s.support, ind F w i ^ s i = if s.support ⊆ w then 1 else 0 := by
  have h : ∀ i ∈ s.support, ind F w i ^ s i = if i ∈ w then 1 else 0 := by
    intro i hi
    have hs : s i ≠ 0 := Finsupp.mem_support_iff.1 hi
    by_cases hw : i ∈ w <;> simp [hw, hs]
  rw [Finset.prod_congr rfl h, Finset.prod_boole]
  rfl

omit [Fintype α] in
/-- **Multilinear form on states.** On states, `P(w) = ∑_s P_s [supp s ⊆ w]`: every polynomial
agrees with the multilinear one whose coefficient on `x^T` is the sum of the coefficients of the
monomials with support `T`. -/
theorem evalState_eq (P : MvPolynomial α F) (w : Finset α) :
    evalState P w = ∑ s ∈ P.support, P.coeff s * if s.support ⊆ w then 1 else 0 := by
  rw [evalState, MvPolynomial.eval_eq]
  exact Finset.sum_congr rfl fun s _ => by rw [prod_ind_pow]

omit [DecidableEq α] [Fintype α] in
/-- A monomial of `P` has at most `deg P` variables. -/
theorem card_support_le_totalDegree {P : MvPolynomial α F} {s : α →₀ ℕ} (hs : s ∈ P.support) :
    s.support.card ≤ P.totalDegree := by
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

/-- The zero set `Z(S) = {w : P(w) = 0 for every P ∈ S}` of a family of polynomials. -/
def zeroSet (S : Set (MvPolynomial α F)) : Set (Finset α) :=
  {w | ∀ P ∈ S, evalState P w = 0}

/-- A **degree-`d` zero-set invariant** of `c`: a family `S` of polynomials of degree `≤ d` whose
zero set is an invariant. Any family is allowed, finite or not (a finite family is a special
case). -/
def IsZeroSetInvariant (c : List (Finset α)) (d : ℕ) (S : Set (MvPolynomial α F)) : Prop :=
  (∀ P ∈ S, P.totalDegree ≤ d) ∧ Invariant c (zeroSet S)

/-- A **separator of degree `d`**: a polynomial of degree `≤ d` that vanishes on every packing
union (lived state) and not on the full state. -/
def IsSeparator (c : List (Finset α)) (d : ℕ) (P : MvPolynomial α F) : Prop :=
  P.totalDegree ≤ d ∧ (∀ a ∈ arrowA c, evalState P a = 0) ∧ evalState P univ ≠ 0

/-- A **design of degree `d`**: an `F`-valued weighting `ν` of the lived states (zero outside
`arrowA c`) such that `∑_{a ⊇ T} ν(a) = 1` for every set `T` of at most `d` ports, i.e.
`ev_d([N]) = ∑_a ν(a) ev_d(a)`. -/
def IsDesign (c : List (Finset α)) (d : ℕ) (ν : Finset α → F) : Prop :=
  (∀ a, ν a ≠ 0 → a ∈ arrowA c) ∧ ∀ T : Finset α, T.card ≤ d → ∑ a with T ⊆ a, ν a = 1

variable {c : List (Finset α)} {d : ℕ}

/-- A design looks like the full state to every polynomial of degree `≤ d`:
`∑_a ν(a) P(a) = P([N])`. -/
theorem IsDesign.sum_mul_evalState {ν : Finset α → F} (hν : IsDesign c d ν)
    {P : MvPolynomial α F} (hP : P.totalDegree ≤ d) :
    ∑ a, ν a * evalState P a = evalState P univ := by
  simp only [evalState_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 := hν.2 s.support ((card_support_le_totalDegree hs).trans hP)
  have h2 : ∑ a, ν a * (P.coeff s * if s.support ⊆ a then 1 else 0) =
      P.coeff s * ∑ a with s.support ⊆ a, ν a := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [h2, h1]
  simp

/-- **A design rules out every separator**: `P([N]) = ∑_a ν(a) P(a) = 0`. -/
theorem IsDesign.not_isSeparator {ν : Finset α → F} (hν : IsDesign c d ν) (P : MvPolynomial α F) :
    ¬ IsSeparator c d P := by
  rintro ⟨hd, hA, hU⟩
  apply hU
  rw [← hν.sum_mul_evalState hd]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : ν a = 0
  · rw [ha, zero_mul]
  · rw [hA a (hν.1 a ha), mul_zero]

/-- **A degree-`d` zero-set invariant contains a separator**: it contains `arrowA c` and excludes
the full state, so one of its polynomials vanishes on the lived states and not on `[N]`. -/
theorem IsZeroSetInvariant.exists_separator {S : Set (MvPolynomial α F)}
    (h : IsZeroSetInvariant c d S) : ∃ P ∈ S, IsSeparator c d P := by
  obtain ⟨hdeg, hI⟩ := h
  have hU : ∃ P ∈ S, evalState P univ ≠ 0 := by
    by_contra hcon
    exact hI.2.1 fun P hP => by_contra fun hne => hcon ⟨P, hP, hne⟩
  obtain ⟨P, hP, hne⟩ := hU
  exact ⟨P, hP, hdeg P hP, fun a ha => arrowA_subset hI ha P hP, hne⟩

/-- **A design rules out every degree-`d` zero-set invariant** (Proposition 4(b)). -/
theorem IsDesign.not_isZeroSetInvariant {ν : Finset α → F} (hν : IsDesign c d ν)
    (S : Set (MvPolynomial α F)) : ¬ IsZeroSetInvariant c d S := fun h =>
  let ⟨P, _, hP⟩ := h.exists_separator
  hν.not_isSeparator P hP

/-- The vector `ev_d(w) = ([T ⊆ w])_{|T| ≤ d}`, extended by zero to the sets of more than `d`
ports. -/
def evd (F : Type*) [Field F] (d : ℕ) (w : Finset α) : Finset α → F :=
  fun T => if T.card ≤ d ∧ T ⊆ w then 1 else 0

/-- **Duality (§1.2).** Over a field, either a design of degree `d` exists or a separator of
degree `d` does: if `ev_d([N])` is not in the span of the `ev_d(a)`, `a ∈ arrowA c`, a linear form
`β` vanishes on the span and not on `ev_d([N])`, and `∑_{|T| ≤ d} β_T x^T` is a separator. -/
theorem exists_design_or_separator (c : List (Finset α)) (d : ℕ) :
    (∃ ν : Finset α → F, IsDesign c d ν) ∨ ∃ P : MvPolynomial α F, IsSeparator c d P := by
  classical
  by_cases h : evd F d univ ∈ Submodule.span F (evd F d '' arrowA c)
  · left
    obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination F).1 h
    refine ⟨l, fun a ha => (Finsupp.mem_supported F l).1 hl (Finsupp.mem_support_iff.2 ha),
      fun T hT => ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hlx
    have h1 := congrFun hlx T
    rw [Finset.sum_apply] at h1
    simp only [evd, Pi.smul_apply, smul_eq_mul, hT, true_and, Finset.subset_univ, ite_true,
      mul_ite, mul_one, mul_zero] at h1
    rw [Finset.sum_filter]
    exact h1
  · right
    obtain ⟨φ, hφU, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    let β : Finset α → F := fun T => φ (fun T' => if T = T' then 1 else 0)
    have hφeq : ∀ v : Finset α → F, φ v = ∑ T, v T * β T := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      simp only [smul_eq_mul, β]
    let P : MvPolynomial α F :=
      ∑ T with T.card ≤ d, MvPolynomial.C (β T) * ∏ p ∈ T, MvPolynomial.X p
    have hP : ∀ w, evalState P w = φ (evd F d w) := by
      intro w
      rw [hφeq, evalState, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, ind_apply,
        Finset.prod_boole, evd]
      by_cases hT : T.card ≤ d
      · by_cases hTw : T ⊆ w
        · have : ∀ i ∈ T, i ∈ w := fun i hi => hTw hi
          simp only [iff_true_intro this, iff_true_intro hT, iff_true_intro hTw, and_self,
            ite_true, mul_one, one_mul]
        · have : ¬ ∀ i ∈ T, i ∈ w := fun h' => hTw h'
          simp [hT, hTw, this]
      · simp [hT]
    refine ⟨P, ?_, fun a ha => ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun T hT => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      simp only [MvPolynomial.totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.mem_filter.1 hT).2
    · rw [hP]
      have hmem : evd F d a ∈ Submodule.span F (evd F d '' arrowA c) :=
        Submodule.subset_span ⟨a, ha, rfl⟩
      have := Submodule.mem_map_of_mem (f := φ) hmem
      rwa [hφ, Submodule.mem_bot] at this
    · rw [hP]
      exact hφU

/-- **A design of degree `d` exists iff there is no separator of degree `d`** (§1.2). -/
theorem exists_design_iff (c : List (Finset α)) (d : ℕ) :
    (∃ ν : Finset α → F, IsDesign c d ν) ↔ ¬ ∃ P : MvPolynomial α F, IsSeparator c d P := by
  constructor
  · rintro ⟨ν, hν⟩ ⟨P, hP⟩
    exact hν.not_isSeparator P hP
  · intro h
    exact (exists_design_or_separator c d).resolve_right h

end Abstract

/-! ## Packings and the Cov criterion (Lemma 1) -/

section Cov

variable {α : Type*} [DecidableEq α] {F : Type*} [Field F]

/-- A **packing** of `c`, as a finite set of lessons: lessons of `c`, pairwise disjoint. -/
def IsPacking (c : List (Finset α)) (R : Finset (Finset α)) : Prop :=
  (∀ L ∈ R, L ∈ c) ∧ ∀ L ∈ R, ∀ L' ∈ R, L ≠ L' → Disjoint L L'

/-- Being a packing is decidable. -/
instance (c : List (Finset α)) : DecidablePred (IsPacking c) :=
  fun R => by unfold IsPacking; infer_instance

/-- `R ∈ Cov(T)`: the lessons of `R` cover `T`, and each of them meets `T`. -/
def Covers (R : Finset (Finset α)) (T : Finset α) : Prop :=
  T ⊆ R.biUnion id ∧ ∀ L ∈ R, (L ∩ T).Nonempty

/-- Membership in `Cov(T)` is decidable. -/
instance (T : Finset α) : DecidablePred fun R : Finset (Finset α) => Covers R T :=
  fun R => by unfold Covers; infer_instance

omit [DecidableEq α] in
/-- A subset of a packing is a packing. -/
theorem IsPacking.mono {c : List (Finset α)} {R S : Finset (Finset α)} (h : IsPacking c R)
    (hS : S ⊆ R) : IsPacking c S :=
  ⟨fun L hL => h.1 L (hS hL), fun L hL L' hL' => h.2 L (hS hL) L' (hS hL')⟩

/-- The union of a packing is a lived state. -/
theorem IsPacking.biUnion_mem_arrowA {c : List (Finset α)} {R : Finset (Finset α)}
    (h : IsPacking c R) : R.biUnion id ∈ arrowA c := by
  refine ⟨R.toList, List.subperm_of_subset (Finset.nodup_toList R)
    fun L hL => h.1 L (Finset.mem_toList.1 hL), ?_, ?_⟩
  · exact (Finset.nodup_toList R).pairwise_of_forall_ne fun L hL L' hL' hne =>
      h.2 L (Finset.mem_toList.1 hL) L' (Finset.mem_toList.1 hL') hne
  · ext q
    simp [mem_bigU]

/-- Every lived state is the union of a packing. -/
theorem exists_isPacking_of_mem_arrowA {c : List (Finset α)} {a : Finset α} (ha : a ∈ arrowA c) :
    ∃ R, IsPacking c R ∧ R.biUnion id = a := by
  obtain ⟨P, hP, hd, rfl⟩ := ha
  refine ⟨P.toFinset, ⟨fun L hL => hP.subset (List.mem_toFinset.1 hL), fun L hL L' hL' hne =>
    hd.forall (List.mem_toFinset.1 hL) (List.mem_toFinset.1 hL') hne⟩, ?_⟩
  ext q
  simp [mem_bigU]

/-- Inside a pairwise disjoint family `R` whose union contains `T`, a subfamily `S` lies in
`Cov(T)` iff it is the set of the lessons of `R` that meet `T`. -/
theorem covers_iff_eq {R S : Finset (Finset α)} {T : Finset α}
    (hR : ∀ L ∈ R, ∀ L' ∈ R, L ≠ L' → Disjoint L L') (hT : T ⊆ R.biUnion id) (hS : S ⊆ R) :
    Covers S T ↔ S = R.filter fun L => (L ∩ T).Nonempty := by
  constructor
  · rintro ⟨hST, hmeet⟩
    ext L
    rw [Finset.mem_filter]
    constructor
    · intro hL
      exact ⟨hS hL, hmeet L hL⟩
    · rintro ⟨hLR, t, ht⟩
      rw [Finset.mem_inter] at ht
      obtain ⟨L', hL', htL'⟩ := Finset.mem_biUnion.1 (hST ht.2)
      by_contra hLS
      have hne : L ≠ L' := fun h => hLS (h ▸ hL')
      exact Finset.disjoint_left.1 (hR L hLR L' (hS hL') hne) ht.1 htL'
  · rintro rfl
    refine ⟨fun t ht => ?_, fun L hL => (Finset.mem_filter.1 hL).2⟩
    obtain ⟨L, hL, htL⟩ := Finset.mem_biUnion.1 (hT ht)
    exact Finset.mem_biUnion.2 ⟨L, Finset.mem_filter.2 ⟨hL, t, Finset.mem_inter.2 ⟨htL, ht⟩⟩, htL⟩

/-- **The covering identity.** For a pairwise disjoint family `R` and any `T`, exactly one
`S ⊆ R` lies in `Cov(T)` if `T ⊆ ∪R`, and none otherwise. -/
theorem sum_powerset_covers {R : Finset (Finset α)}
    (hR : ∀ L ∈ R, ∀ L' ∈ R, L ≠ L' → Disjoint L L') (T : Finset α) :
    ∑ S ∈ R.powerset with Covers S T, (1 : F) = if T ⊆ R.biUnion id then 1 else 0 := by
  split_ifs with hT
  · rw [Finset.sum_eq_single_of_mem (R.filter fun L => (L ∩ T).Nonempty)]
    · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
        (covers_iff_eq hR hT (Finset.filter_subset _ _)).2 rfl⟩
    · intro S hS hne
      obtain ⟨hSR, hcov⟩ := Finset.mem_filter.1 hS
      exact absurd ((covers_iff_eq hR hT (Finset.mem_powerset.1 hSR)).1 hcov) hne
  · refine Finset.sum_eq_zero fun S hS => absurd ?_ hT
    obtain ⟨hSR, hcov⟩ := Finset.mem_filter.1 hS
    exact hcov.1.trans (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.mem_powerset.1 hSR))

/-- On the union of a packing, `P(∪R) = ∑_{S ⊆ R} β_S` with
`β_S = ∑_{s : supp s ∈ Cov⁻¹(S)} P_s`. -/
theorem evalState_biUnion {R : Finset (Finset α)}
    (hR : ∀ L ∈ R, ∀ L' ∈ R, L ≠ L' → Disjoint L L') (P : MvPolynomial α F) :
    evalState P (R.biUnion id) =
      ∑ S ∈ R.powerset, ∑ s ∈ P.support with Covers S s.support, P.coeff s := by
  rw [evalState_eq]
  simp_rw [← sum_powerset_covers (F := F) hR, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- **Lemma 1(c), the direction used.** If `P` vanishes on the lived states, then
`∑_{T ⊆ ∪R} [R ∈ Cov(T)] α_T = 0` for every packing `R`, where `α_T` is the multilinear
coefficient of `x^T` (strong induction on `R`, from `evalState_biUnion`). -/
theorem sum_covers_coeff_eq_zero {c : List (Finset α)} {P : MvPolynomial α F}
    (hP : ∀ a ∈ arrowA c, evalState P a = 0) (R : Finset (Finset α)) (hR : IsPacking c R) :
    ∑ s ∈ P.support with Covers R s.support, P.coeff s = 0 := by
  induction R using Finset.strongInduction with
  | H R ih =>
    have h0 := hP _ hR.biUnion_mem_arrowA
    rw [evalState_biUnion hR.2, Finset.sum_eq_single_of_mem R (Finset.mem_powerset_self R)]
      at h0
    · exact h0
    · intro S hS hne
      exact ih S (Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hS, hne⟩)
        (hR.mono (Finset.mem_powerset.1 hS))

variable [Fintype α]

/-- **The covering identity over packings.** For a packing `S` of `c`, the number of packings
`R ⊆ S` in `Cov(T)` is `[T ⊆ ∪S]`. -/
theorem sum_covers_subset {c : List (Finset α)} {S : Finset (Finset α)} (hS : IsPacking c S)
    (T : Finset α) :
    ∑ R with IsPacking c R ∧ Covers R T, (if R ⊆ S then (1 : F) else 0) =
      if T ⊆ S.biUnion id then 1 else 0 := by
  rw [← sum_powerset_covers hS.2 T, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun R => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨-, hcov⟩, hRS⟩
    exact ⟨hRS, hcov⟩
  · rintro ⟨hRS, hcov⟩
    exact ⟨⟨hS.mono hRS, hcov⟩, hRS⟩

/-- The **Cov equations** of degree `d`: `∑_{R ∈ Cov(T)} f(R) = 1` for every set `T` of at most
`d` ports, `R` ranging over the packings of `c`. -/
def CovSolution (c : List (Finset α)) (d : ℕ) (f : Finset (Finset α) → F) : Prop :=
  ∀ T : Finset α, T.card ≤ d → ∑ R with IsPacking c R ∧ Covers R T, f R = 1

/-- **A solution of the Cov equations rules out every separator**: with `β_R` as in
`sum_covers_coeff_eq_zero`, `P([N]) = ∑_T α_T ∑_{R ∈ Cov(T)} f(R) = ∑_R f(R) β_R = 0`. -/
theorem CovSolution.not_isSeparator {c : List (Finset α)} {d : ℕ} {f : Finset (Finset α) → F}
    (hf : CovSolution c d f) (P : MvPolynomial α F) : ¬ IsSeparator c d P := by
  rintro ⟨hd, hA, hU⟩
  apply hU
  have h0 := sum_covers_coeff_eq_zero hA
  calc evalState P univ = ∑ s ∈ P.support, P.coeff s := by simp [evalState_eq]
    _ = ∑ s ∈ P.support, P.coeff s * ∑ R with IsPacking c R ∧ Covers R s.support, f R := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hf _ ((card_support_le_totalDegree hs).trans hd), mul_one]
    _ = ∑ R with IsPacking c R, f R * ∑ s ∈ P.support with Covers R s.support, P.coeff s := by
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R _ => ?_
        split_ifs with hR
        · refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs <;> simp_all [mul_comm]
        · refine Finset.sum_eq_zero fun s _ => ?_
          simp [hR]
    _ = 0 := Finset.sum_eq_zero fun R hR => by
        rw [h0 R (Finset.mem_filter.1 hR).2, mul_zero]

/-- **Lemma 1(b).** A design of degree `d` exists iff the Cov equations of degree `d` have a
solution. From a design `ν`, `f(R) = ∑_a ν(a) [R ⊆ π_a]` for packings `π_a` of the `a`; the
converse is `CovSolution.not_isSeparator` with the duality `exists_design_iff`. -/
theorem exists_design_iff_covSolution (c : List (Finset α)) (d : ℕ) :
    (∃ ν : Finset α → F, IsDesign c d ν) ↔ ∃ f : Finset (Finset α) → F, CovSolution c d f := by
  constructor
  · rintro ⟨ν, hν⟩
    have hpk : ∀ a, ∃ R, ν a ≠ 0 → IsPacking c R ∧ R.biUnion id = a := by
      intro a
      by_cases ha : ν a = 0
      · exact ⟨∅, fun h => absurd ha h⟩
      · obtain ⟨R, hR⟩ := exists_isPacking_of_mem_arrowA (hν.1 a ha)
        exact ⟨R, fun _ => hR⟩
    choose π hπ using hpk
    refine ⟨fun R => ∑ a, ν a * if R ⊆ π a then 1 else 0, fun T hT => ?_⟩
    calc ∑ R with IsPacking c R ∧ Covers R T, ∑ a, ν a * (if R ⊆ π a then (1 : F) else 0)
        = ∑ a, ν a * ∑ R with IsPacking c R ∧ Covers R T, (if R ⊆ π a then (1 : F) else 0) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = ∑ a with T ⊆ a, ν a := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : ν a = 0
          · simp [ha]
          · rw [sum_covers_subset (hπ a ha).1 T, (hπ a ha).2]
            split_ifs <;> simp
      _ = 1 := hν.2 T hT
  · rintro ⟨f, hf⟩
    exact (exists_design_iff c d).2 fun ⟨P, hP⟩ => hf.not_isSeparator P hP

end Cov

/-! ## The host: assignments, peeling and uniform measures (§3, steps (i) and (iii)) -/

section Host

variable {n m : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Satisfaction of a constraint is decidable. -/
instance satDecidable (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (x : Fin n → G) (j : Fin m) :
    Decidable (Sat W b x j) :=
  inferInstanceAs (Decidable (x (W j 0) * x (W j 1) * x (W j 2) = b j))

/-- `Sat(K)`, as the set of the assignments of all the variables that satisfy every constraint of
`K`. A function of the variables of `K` has the same average on it as on the paper's `Sat(K)`. -/
def satSet (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (K : Finset (Fin m)) :
    Finset (Fin n → G) :=
  univ.filter fun x => ∀ j ∈ K, Sat W b x j

/-- `Peels W K K'`: `K'` is obtained from `K` by adding constraints one at a time, each with a
variable outside the scopes of the constraints already present (a new variable). So `K' \ K` is
`K`-peelable in the sense of §3(i). -/
inductive Peels (W : Fin m → Fin 3 → Fin n) (K : Finset (Fin m)) : Finset (Fin m) → Prop
  /-- No constraint added. -/
  | refl : Peels W K K
  /-- Add a constraint `j` whose variable at position `r` is new. -/
  | step {K' : Finset (Fin m)} {j : Fin m} (r : Fin 3) :
      Peels W K K' → W j r ∉ vars W K' → Peels W K (insert j K')

/-- `∂I`: the variables that lie in exactly one constraint of `I`. -/
def boundary (W : Fin m → Fin 3 → Fin n) (I : Finset (Fin m)) : Finset (Fin n) :=
  univ.filter fun v => (I.filter fun j => ∃ r, W j r = v).card = 1

/-- **Unique-neighbour expansion** with constant `c` up to `s` (the hypothesis of Theorem A):
every set `I` of at most `s` constraints has `|∂I| ≥ c|I|`. -/
def Expands (W : Fin m → Fin 3 → Fin n) (c : ℝ) (s : ℕ) : Prop :=
  ∀ I : Finset (Fin m), I.card ≤ s → c * I.card ≤ (boundary W I).card

/-- `K` is **closed** (§3(ii)): no nonempty set `I` of at most `s/2` constraints outside `K` has
`∂I ⊆ vars(K)`. -/
def Closed (W : Fin m → Fin 3 → Fin n) (s : ℕ) (K : Finset (Fin m)) : Prop :=
  ∀ I : Finset (Fin m), Disjoint I K → I.Nonempty → 2 * I.card ≤ s → ¬ boundary W I ⊆ vars W K

variable {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

omit [Group G] [Fintype G] [DecidableEq G] in
/-- `vars` is monotone. -/
theorem vars_mono {K K' : Finset (Fin m)} (h : K ⊆ K') : vars W K ⊆ vars W K' := fun v hv => by
  obtain ⟨j, hj, r, hr⟩ := mem_vars.1 hv
  exact mem_vars.2 ⟨j, h hj, r, hr⟩

omit [Group G] [Fintype G] [DecidableEq G] in
/-- `|vars(K)| ≤ 3|K|`. -/
theorem card_vars_le (K : Finset (Fin m)) : (vars W K).card ≤ 3 * K.card := by
  have he : vars W K = K.biUnion fun j => (univ : Finset (Fin 3)).image (W j) := by
    ext v
    simp [mem_vars]
  rw [he]
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ j ∈ K, ((univ : Finset (Fin 3)).image (W j)).card ≤ ∑ _j ∈ K, 3 :=
        Finset.sum_le_sum fun j _ => Finset.card_image_le.trans (by simp)
    _ = 3 * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [Group G] [DecidableEq G] in
/-- `blocks` is monotone. -/
theorem blocks_mono {K K' : Finset (Fin m)} (h : K ⊆ K') :
    (blocks K : Finset (Port m G)) ⊆ blocks K' := fun _ hq =>
  mem_blocks.2 (h (mem_blocks.1 hq))

/-- Membership in `Sat(K)` depends only on the variables of `K`. -/
theorem mem_satSet_congr {K : Finset (Fin m)} {x y : Fin n → G}
    (hxy : ∀ v ∈ vars W K, x v = y v) : x ∈ satSet W b K ↔ y ∈ satSet W b K := by
  have h : ∀ j ∈ K, ∀ r, x (W j r) = y (W j r) := fun j hj r =>
    hxy _ (mem_vars.2 ⟨j, hj, r, rfl⟩)
  unfold satSet
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Sat]
  constructor
  · intro hx j hj
    rw [← h j hj 0, ← h j hj 1, ← h j hj 2]
    exact hx j hj
  · intro hy j hj
    rw [h j hj 0, h j hj 1, h j hj 2]
    exact hy j hj

omit [Fintype G] [DecidableEq G] in
/-- **Latin property.** If the scope of `j` is injective, then for any values of the other
variables exactly one value at position `r` satisfies `j`. -/
theorem exists_sat_update_iff {j : Fin m} (hW : Function.Injective (W j)) (r : Fin 3)
    (x : Fin n → G) : ∃ g₀, ∀ g, Sat W b (Function.update x (W j r) g) j ↔ g = g₀ := by
  have hu : ∀ g r', Function.update x (W j r) g (W j r') = if r' = r then g else x (W j r') := by
    intro g r'
    by_cases h : r' = r
    · subst h
      simp
    · rw [Function.update_of_ne (hW.ne h)]
      simp [h]
  fin_cases r
  · refine ⟨b j * (x (W j 1) * x (W j 2))⁻¹, fun g => ?_⟩
    simp only [Sat, hu]
    simp only [Fin.zero_eta, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    constructor
    · intro h
      rw [← h]
      group
    · intro h
      rw [h]
      group
  · refine ⟨(x (W j 0))⁻¹ * b j * (x (W j 2))⁻¹, fun g => ?_⟩
    simp only [Sat, hu]
    simp only [Fin.mk_one, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    constructor
    · intro h
      rw [← h]
      group
    · intro h
      rw [h]
      group
  · refine ⟨(x (W j 0) * x (W j 1))⁻¹ * b j, fun g => ?_⟩
    simp only [Sat, hu]
    simp only [Fin.reduceFinMk, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    constructor
    · intro h
      rw [← h]
      group
    · intro h
      rw [h]
      group

/-- **One peeling step** (§3(i)): if the variable `u = W(j, r)` is new and `φ` does not depend on
it, then `|G| · ∑_{x ⊨ j} φ(x) = ∑_x φ(x)`. Split `x = (x_u, z)`: for each `z` exactly one value
of `x_u` satisfies `j` (latin), and `φ` does not see `x_u`. -/
theorem card_mul_sum_sat {R : Type*} [CommSemiring R] {j : Fin m}
    (hW : Function.Injective (W j)) (r : Fin 3) (φ : (Fin n → G) → R)
    (hφ : ∀ x g, φ (Function.update x (W j r) g) = φ x) :
    (Fintype.card G : R) * ∑ x with Sat W b x j, φ x = ∑ x, φ x := by
  have he : ∀ g z, (Equiv.funSplitAt (W j r) G).symm (g, z) =
      Function.update ((Equiv.funSplitAt (W j r) G).symm (1, z)) (W j r) g := by
    intro g z
    funext k
    rw [Equiv.funSplitAt_symm_apply]
    by_cases hk : k = W j r
    · subst hk
      rw [dite_eq_left rfl, Function.update_self]
    · rw [dite_eq_right hk, Function.update_of_ne hk, Equiv.funSplitAt_symm_apply,
        dite_eq_right hk]
  have hsplit : ∀ ψ : (Fin n → G) → R,
      ∑ x, ψ x = ∑ z, ∑ g, ψ ((Equiv.funSplitAt (W j r) G).symm (g, z)) := by
    intro ψ
    rw [← Equiv.sum_comp (Equiv.funSplitAt (W j r) G).symm, Fintype.sum_prod_type,
      Finset.sum_comm]
  rw [Finset.sum_filter, hsplit, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨g₀, hg₀⟩ := exists_sat_update_iff (b := b) hW r
    ((Equiv.funSplitAt (W j r) G).symm (1, z))
  have h1 : ∀ g, (if Sat W b ((Equiv.funSplitAt (W j r) G).symm (g, z)) j then
      φ ((Equiv.funSplitAt (W j r) G).symm (g, z)) else 0) =
      if g = g₀ then φ ((Equiv.funSplitAt (W j r) G).symm (1, z)) else 0 := by
    intro g
    rw [he g z, hφ]
    simp only [hg₀]
  have h2 : ∀ g, φ ((Equiv.funSplitAt (W j r) G).symm (g, z)) =
      φ ((Equiv.funSplitAt (W j r) G).symm (1, z)) := by
    intro g
    rw [he g z, hφ]
  rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_congr rfl fun g _ => h2 g,
    Finset.sum_ite_eq']
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Group G] [Fintype G] [DecidableEq G] in
/-- A peeling sequence only adds constraints. -/
theorem Peels.subset {K K' : Finset (Fin m)} (h : Peels W K K') : K ⊆ K' := by
  induction h with
  | refl => exact subset_rfl
  | step r _ _ ih => exact ih.trans (Finset.subset_insert _ _)

/-- **Peeling identity** (§3(i)): along a peeling sequence from `K` to `K'`, for every `φ` that
depends only on the variables of `K`,
`|G|^{|K'| - |K|} · ∑_{x ∈ Sat(K')} φ(x) = ∑_{x ∈ Sat(K)} φ(x)`. -/
theorem Peels.pow_mul_sum (hW : ∀ j, Function.Injective (W j)) {R : Type*} [CommSemiring R]
    {K K' : Finset (Fin m)} (h : Peels W K K') (φ : (Fin n → G) → R)
    (hφ : DependsOn φ (vars W K : Set (Fin n))) :
    (Fintype.card G : R) ^ (K'.card - K.card) * ∑ x ∈ satSet W b K', φ x =
      ∑ x ∈ satSet W b K, φ x := by
  induction h with
  | refl => simp
  | @step K' j r hK' hnew ih =>
    have hjK' : j ∉ K' := fun hj => hnew (mem_vars.2 ⟨j, hj, r, rfl⟩)
    have hcard : (insert j K').card - K.card = (K'.card - K.card) + 1 := by
      have := Finset.card_le_card hK'.subset
      rw [Finset.card_insert_of_notMem hjK']
      omega
    let ψ : (Fin n → G) → R := fun x => if x ∈ satSet W b K' then φ x else 0
    have hψ : ∀ x g, ψ (Function.update x (W j r) g) = ψ x := by
      intro x g
      have hagree : ∀ v ∈ vars W K', Function.update x (W j r) g v = x v := fun v hv =>
        Function.update_of_ne (fun he => hnew (by rw [← he]; exact hv)) _ _
      have hmem : (Function.update x (W j r) g ∈ satSet W b K') ↔ (x ∈ satSet W b K') :=
        mem_satSet_congr hagree
      have hφx : φ (Function.update x (W j r) g) = φ x :=
        hφ fun v hv => hagree v (vars_mono hK'.subset hv)
      simp only [ψ, hmem, hφx]
    have hstep := card_mul_sum_sat (b := b) (hW j) r ψ hψ
    have hl : ∑ x ∈ satSet W b (insert j K'), φ x = ∑ x with Sat W b x j, ψ x := by
      simp only [ψ, satSet, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, forall_eq_or_imp]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hj : Sat W b x j <;> by_cases hK : ∀ a ∈ K', Sat W b x a <;> simp [hj, hK]
    have hr : ∑ x, ψ x = ∑ x ∈ satSet W b K', φ x := by
      simp only [ψ]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hcard, pow_succ, mul_assoc, hl, hstep, hr, ih]

omit [Group G] [Fintype G] [DecidableEq G] in
/-- `vars(∅) = ∅`. -/
theorem vars_empty : vars W (∅ : Finset (Fin m)) = ∅ := by
  ext v
  simp [mem_vars]

/-- **Counting** (§3(i)): an `∅`-peelable set `K` has `|G|^{|K|} · |Sat(K)| = |G|^n`, that is,
`|Sat(K)| = |G|^{|vars K| - |K|}` on the variables of `K`. -/
theorem Peels.card_satSet (hW : ∀ j, Function.Injective (W j)) {K : Finset (Fin m)}
    (h : Peels W ∅ K) : Fintype.card G ^ K.card * (satSet W b K).card = Fintype.card G ^ n := by
  have h1 := h.pow_mul_sum (b := b) hW (R := ℕ) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [Finset.card_empty, Nat.sub_zero, Finset.sum_const, smul_eq_mul, mul_one,
    Nat.cast_id] at h1
  rw [h1]
  have : satSet W b (∅ : Finset (Fin m)) = univ := by
    ext x
    simp [satSet]
  rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- If `|G|` is invertible in `F`, an `∅`-peelable set has `|Sat(K)| ≠ 0` in `F`: this is the
normalisation of `Unif(K)`. -/
theorem Peels.card_satSet_ne_zero (hW : ∀ j, Function.Injective (W j)) {F : Type*} [Field F]
    (hG : (Fintype.card G : F) ≠ 0) {K : Finset (Fin m)} (h : Peels W ∅ K) :
    ((satSet W b K).card : F) ≠ 0 := by
  have h' := congrArg (fun k : ℕ => (k : F)) (h.card_satSet (b := b) hW)
  push_cast at h'
  intro h0
  rw [h0, mul_zero] at h'
  exact pow_ne_zero n hG h'.symm

/-- The expectation `E_K[φ] = |Sat(K)|^{-1} ∑_{x ∈ Sat(K)} φ(x)` under the uniform measure
`Unif(K)`. -/
noncomputable def expect (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) {F : Type*} [Field F]
    (K : Finset (Fin m)) (φ : (Fin n → G) → F) : F :=
  (∑ x ∈ satSet W b K, φ x) / (satSet W b K).card

/-- **Marginals along peeling** (§3(i)): `marg_{vars K} Unif(K') = Unif(K)`. -/
theorem Peels.expect_eq (hW : ∀ j, Function.Injective (W j)) {F : Type*} [Field F]
    (hG : (Fintype.card G : F) ≠ 0) {K K' : Finset (Fin m)} (h : Peels W K K')
    (φ : (Fin n → G) → F) (hφ : DependsOn φ (vars W K : Set (Fin n))) :
    expect W b K' φ = expect W b K φ := by
  have h1 := h.pow_mul_sum (b := b) hW φ hφ
  have h2 := h.pow_mul_sum (b := b) hW (R := F) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  rw [expect, expect, ← mul_div_mul_left _ _ (pow_ne_zero (K'.card - K.card) hG), h1, h2]

/-- **Peeling from boundaries** (§3(i)): if every nonempty `I' ⊆ I` has a boundary variable
outside `vars(K)`, then `I` is `K`-peelable (put such a constraint last and induct). -/
theorem peels_union_of_boundary {K I : Finset (Fin m)}
    (h : ∀ I' ⊆ I, I'.Nonempty → ∃ v ∈ boundary W I', v ∉ vars W K) : Peels W K (K ∪ I) := by
  induction I using Finset.strongInduction with
  | H I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · rw [Finset.union_empty]
      exact Peels.refl
    · obtain ⟨v, hv, hvK⟩ := h I subset_rfl hI
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hv).2
      have hjI : j ∈ I ∧ ∃ r, W j r = v :=
        Finset.mem_filter.1 (hj ▸ Finset.mem_singleton_self j)
      obtain ⟨r, hr⟩ := hjI.2
      have huniq : ∀ j' ∈ I, (∃ r', W j' r' = v) → j' = j := fun j' hj' hv' =>
        Finset.mem_singleton.1 (hj ▸ Finset.mem_filter.2 ⟨hj', hv'⟩)
      have hsub : I.erase j ⊂ I := Finset.erase_ssubset hjI.1
      have ih' := ih _ hsub fun I' hI' hne => h I' (hI'.trans hsub.subset) hne
      have hnew : W j r ∉ vars W (K ∪ I.erase j) := by
        rw [hr, mem_vars]
        rintro ⟨j', hj', r', hr'⟩
        rcases Finset.mem_union.1 hj' with hK | hE
        · exact hvK (mem_vars.2 ⟨j', hK, r', hr'⟩)
        · exact Finset.ne_of_mem_erase hE (huniq j' (Finset.mem_of_mem_erase hE) ⟨r', hr'⟩)
      have := Peels.step r ih' hnew
      rwa [← Finset.union_insert, Finset.insert_erase hjI.1] at this

omit [Group G] [Fintype G] [DecidableEq G] in
/-- Under expansion with `c > 0`, every nonempty set of at most `s` constraints has a boundary
variable. -/
theorem Expands.boundary_nonempty {c : ℝ} {s : ℕ} (hc : 0 < c) (h : Expands W c s)
    {I : Finset (Fin m)} (hI : I.card ≤ s) (hne : I.Nonempty) : (boundary W I).Nonempty := by
  have h1 := h I hI
  have h2 : (0 : ℝ) < I.card := by exact_mod_cast hne.card_pos
  have h3 : (0 : ℝ) < (boundary W I).card := lt_of_lt_of_le (mul_pos hc h2) h1
  exact Finset.card_pos.1 (by exact_mod_cast h3)

/-- Under expansion, every set of at most `s` constraints is `∅`-peelable (§3(i)). -/
theorem Expands.peels_empty {c : ℝ} {s : ℕ} (hc : 0 < c) (h : Expands W c s)
    {K : Finset (Fin m)} (hK : K.card ≤ s) : Peels W ∅ K := by
  have := peels_union_of_boundary (W := W) (K := ∅) (I := K) fun I' hI' hne => by
    obtain ⟨v, hv⟩ := h.boundary_nonempty hc ((Finset.card_le_card hI').trans hK) hne
    exact ⟨v, hv, by simp [vars_empty]⟩
  rwa [Finset.empty_union] at this

/-- **`s_sat ≥ s_exp`** (§1.4): on a host with injective scopes, expansion up to `s` makes every
set of at most `s` constraints satisfiable, for every right-hand side (`|Sat(K)| > 0` by
counting). -/
theorem Expands.satisfiableOn (hW : ∀ j, Function.Injective (W j)) {c : ℝ} {s : ℕ}
    (hc : 0 < c) (h : Expands W c s) {K : Finset (Fin m)} (hK : K.card ≤ s) :
    SatisfiableOn W b K := by
  have h1 := (h.peels_empty hc hK).card_satSet (b := b) hW
  have h2 : 0 < (satSet W b K).card := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h1
    exact (pow_pos Fintype.card_pos n).ne' h1.symm
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
  exact ⟨x, (Finset.mem_filter.1 hx).2⟩

omit [Group G] [Fintype G] [DecidableEq G] in
/-- **Closed sets peel** (§3(ii)): if `K` is closed, every set of at most `s/2` constraints
outside `K` is `K`-peelable. -/
theorem Closed.peels {s : ℕ} {K I : Finset (Fin m)} (hK : Closed W s K) (hIK : Disjoint I K)
    (hI : 2 * I.card ≤ s) : Peels W K (K ∪ I) :=
  peels_union_of_boundary fun I' hI' hne => by
    have h1 := Finset.card_le_card hI'
    obtain ⟨v, hv, hvK⟩ := Finset.not_subset.1
      (hK I' (Finset.disjoint_of_subset_left hI' hIK) hne (by omega))
    exact ⟨v, hv, hvK⟩

/-- **Consistency** (§3(iii)): two closed sets `K₁, K₂` of at most `s/2` constraints give the same
expectation to every function of their common variables: `K₂ \ K₁` is `K₁`-peelable and
`K₁ \ K₂` is `K₂`-peelable, so both measures are marginals of `Unif(K₁ ∪ K₂)`. -/
theorem expect_eq_of_closed (hW : ∀ j, Function.Injective (W j)) {F : Type*} [Field F]
    (hG : (Fintype.card G : F) ≠ 0) {s : ℕ} {K₁ K₂ : Finset (Fin m)} (h₁ : Closed W s K₁)
    (h₂ : Closed W s K₂) (hs₁ : 2 * K₁.card ≤ s) (hs₂ : 2 * K₂.card ≤ s) (φ : (Fin n → G) → F)
    (hφ₁ : DependsOn φ (vars W K₁ : Set (Fin n)))
    (hφ₂ : DependsOn φ (vars W K₂ : Set (Fin n))) : expect W b K₁ φ = expect W b K₂ φ := by
  have hP₁ := h₁.peels (I := K₂ \ K₁) Finset.sdiff_disjoint
    (by have := Finset.card_le_card (Finset.sdiff_subset (s := K₂) (t := K₁)); omega)
  have hP₂ := h₂.peels (I := K₁ \ K₂) Finset.sdiff_disjoint
    (by have := Finset.card_le_card (Finset.sdiff_subset (s := K₁) (t := K₂)); omega)
  rw [Finset.union_sdiff_self_eq_union] at hP₁ hP₂
  rw [← hP₁.expect_eq hW hG φ hφ₁, ← hP₂.expect_eq hW hG φ hφ₂, Finset.union_comm]

/-! ## Closure (§3(ii)) -/

omit [Group G] [Fintype G] [DecidableEq G] in
/-- The boundary of a disjoint union `B ∪ I` with `∂B ⊆ vars(A)` and `∂I ⊆ vars(A ∪ B)` lies in
`vars(A)`: a boundary variable of `B ∪ I` in `I` is not in `vars(B)`. -/
theorem boundary_union_subset {A B I : Finset (Fin m)} (hBI : Disjoint B I)
    (hI : boundary W I ⊆ vars W (A ∪ B)) (hB : boundary W B ⊆ vars W A) :
    boundary W (B ∪ I) ⊆ vars W A := by
  intro v hv
  have hv' := (Finset.mem_filter.1 hv).2
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hBI)]
    at hv'
  obtain h | h : (B.filter fun j => ∃ r, W j r = v).card = 1 ∨
      (B.filter fun j => ∃ r, W j r = v).card = 0 := by omega
  · exact hB (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  · have h1 : (I.filter fun j => ∃ r, W j r = v).card = 1 := by omega
    have hvI := hI (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    rw [mem_vars] at hvI ⊢
    obtain ⟨j, hj, r, hr⟩ := hvI
    rcases Finset.mem_union.1 hj with hA | hBj
    · exact ⟨j, hA, r, hr⟩
    · exfalso
      have hmem : j ∈ B.filter (fun j => ∃ r, W j r = v) := Finset.mem_filter.2 ⟨hBj, r, hr⟩
      rw [Finset.card_eq_zero.1 h] at hmem
      exact Finset.notMem_empty j hmem

omit [Group G] [Fintype G] [DecidableEq G] in
/-- **Closure** (§3(ii)): under expansion with `c > 0` up to `s`, every set `A` of constraints with
`|A| ≤ c·s/6` is contained in a closed set `K` with `|K| ≤ (1 + 3/c)|A|`. Starting from `K = A`,
add bad sets while some exist; the added constraints `B` keep `∂B ⊆ vars(A)` and `|B| ≤ s/2`,
hence `c|B| ≤ |∂B| ≤ 3|A|`. -/
theorem exists_closed {c : ℝ} {s : ℕ} (hc : 0 < c) (hexp : Expands W c s) {A : Finset (Fin m)}
    (hA : 6 * (A.card : ℝ) ≤ c * s) :
    ∃ K, A ⊆ K ∧ Closed W s K ∧ c * K.card ≤ (c + 3) * A.card := by
  suffices H : ∀ k, ∀ B : Finset (Fin m), m - B.card = k → Disjoint B A →
      boundary W B ⊆ vars W A → 2 * B.card ≤ s →
      ∃ K, A ⊆ K ∧ Closed W s K ∧ c * K.card ≤ (c + 3) * A.card by
    refine H _ ∅ rfl (Finset.disjoint_empty_left _) (fun v hv => ?_) (by simp)
    simp [boundary] at hv
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro B hk hBA hB hBs
  have hvA : ((vars W A).card : ℝ) ≤ 3 * A.card := by exact_mod_cast card_vars_le A
  have hcB : c * B.card ≤ 3 * A.card := by
    have h1 := hexp B (by omega)
    have h2 : ((boundary W B).card : ℝ) ≤ (vars W A).card := by
      exact_mod_cast Finset.card_le_card hB
    linarith
  by_cases hcl : Closed W s (A ∪ B)
  · refine ⟨A ∪ B, Finset.subset_union_left, hcl, ?_⟩
    have h' : ((A ∪ B).card : ℝ) ≤ A.card + B.card := by exact_mod_cast Finset.card_union_le A B
    nlinarith
  · simp only [Closed, not_forall, not_not, exists_prop] at hcl
    obtain ⟨I, hIK, hIne, hIs, hIb⟩ := hcl
    have hBI : Disjoint B I := (Finset.disjoint_of_subset_right Finset.subset_union_right hIK).symm
    have hIA : Disjoint I A := Finset.disjoint_of_subset_right Finset.subset_union_left hIK
    have hb' : boundary W (B ∪ I) ⊆ vars W A := boundary_union_subset hBI hIb hB
    have hcard : (B ∪ I).card = B.card + I.card := Finset.card_union_of_disjoint hBI
    have hle : (B ∪ I).card ≤ s := by omega
    have hexp' := hexp _ hle
    have hbv : ((boundary W (B ∪ I)).card : ℝ) ≤ 3 * A.card := by
      have : ((boundary W (B ∪ I)).card : ℝ) ≤ (vars W A).card := by
        exact_mod_cast Finset.card_le_card hb'
      linarith
    have h2 : 2 * (B ∪ I).card ≤ s := by
      have h3 : c * (2 * ((B ∪ I).card : ℝ)) ≤ c * s := by nlinarith
      have h4 : (2 * ((B ∪ I).card : ℝ)) ≤ s := le_of_mul_le_mul_left h3 hc
      exact_mod_cast h4
    have hlt : m - (B ∪ I).card < k := by
      have h5 : B.card < (B ∪ I).card := by
        have := hIne.card_pos
        omega
      have h6 : (B ∪ I).card ≤ m := by simpa using Finset.card_le_univ (B ∪ I)
      omega
    exact ih _ hlt (B ∪ I) rfl (Finset.disjoint_union_left.2 ⟨hBA, hIA⟩) hb' h2

end Host

/-! ## The design of Theorem A (§3(iv)) -/

section TheoremA

variable {n m : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- The lessons of the packing `π_x` of an assignment `x` of all the variables: `Var(v, x_v)` for
every `v`, and `Con(j, x|_j)` for every constraint `j` that `x` satisfies. -/
def lessonsOf (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (x : Fin n → G) :
    Finset (Finset (Port m G)) :=
  (univ.filter fun ℓ : Label n m G => Label.Agrees W x ℓ ∧ Label.Valid b ℓ).image (ports W)

/-- The variables of the cells of a port set. -/
def cellVars (W : Fin m → Fin 3 → Fin n) (L : Finset (Port m G)) : Finset (Fin n) :=
  univ.filter fun v => ∃ j r h, Port.cell j r h ∈ L ∧ W j r = v

/-- `U(R)`: the variables of the lessons of `R` (`v` for `Var(v, g)`, `vars(j)` for
`Con(j, a)`). -/
def packVars (W : Fin m → Fin 3 → Fin n) (R : Finset (Finset (Port m G))) : Finset (Fin n) :=
  R.biUnion (cellVars W)

/-- `π_x` is a packing of `C_b` (Lemma 1(b) of `LINEAR-INVARIANTS.md`). -/
theorem isPacking_lessonsOf (x : Fin n → G) :
    IsPacking (curriculum W b) (lessonsOf W b x) := by
  constructor
  · intro L hL
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hL
    exact mem_curriculum.2 ⟨ℓ, (Finset.mem_filter.1 hℓ).2.2, rfl⟩
  · intro L hL L' hL' hne
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨ℓ', hℓ', rfl⟩ := Finset.mem_image.1 hL'
    exact disjoint_ports_of_agrees (Finset.mem_filter.1 hℓ).2.1 (Finset.mem_filter.1 hℓ').2.1
      fun h => hne (by rw [h])

/-- If `x` satisfies `J`, then `blocks(J) ⊆ ∪π_x`. -/
theorem blocks_subset_biUnion_lessonsOf {J : Finset (Fin m)} {x : Fin n → G}
    (hx : ∀ j ∈ J, Sat W b x j) : blocks J ⊆ (lessonsOf W b x).biUnion id := by
  intro q hq
  obtain ⟨ℓ, hℓ, hqℓ⟩ := mem_packUnion.1 (blocks_subset_packUnion J x hq)
  refine Finset.mem_biUnion.2 ⟨ports W ℓ, Finset.mem_image.2 ⟨ℓ, Finset.mem_filter.2
    ⟨Finset.mem_univ _, (mem_packLabels.1 hℓ).2, mem_labels.1 (packLabels_subset_labels hx hℓ)⟩,
    rfl⟩, hqℓ⟩

/-- A nonempty lesson of `π_x` is a lesson of `π_y` as soon as `x` and `y` agree on its cell
variables. -/
theorem mem_lessonsOf_congr {L : Finset (Port m G)} (hL : L.Nonempty) {x y : Fin n → G}
    (hxy : ∀ v ∈ cellVars W L, x v = y v) (h : L ∈ lessonsOf W b x) : L ∈ lessonsOf W b y := by
  obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨-, hA, hV⟩ := Finset.mem_filter.1 hℓ
  refine Finset.mem_image.2 ⟨ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hV⟩, rfl⟩
  cases ℓ with
  | var v g =>
    simp only [Label.Agrees] at hA ⊢
    obtain ⟨q, hq⟩ := hL
    rw [mem_ports] at hq
    cases q with
    | con j => simp [Label.Mem] at hq
    | sel j => simp [Label.Mem] at hq
    | cell j r h =>
      simp only [Label.Mem] at hq
      have hv : v ∈ cellVars W (ports W (.var v g)) := Finset.mem_filter.2
        ⟨Finset.mem_univ _, j, r, h, by simp [Label.Mem, hq.1, hq.2], hq.1⟩
      rw [hA, hxy v hv]
  | con j a =>
    simp only [Label.Agrees] at hA ⊢
    subst hA
    funext r
    exact hxy _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, r, x (W j r), by simp [Label.Mem],
      rfl⟩)

/-- The event `R ⊆ π_x` depends only on `x` restricted to `U(R)`, when the lessons of `R` are
nonempty. -/
theorem dependsOn_subset_lessonsOf {F : Type*} [Field F] {R : Finset (Finset (Port m G))}
    (hne : ∀ L ∈ R, L.Nonempty) :
    DependsOn (fun x : Fin n → G => if R ⊆ lessonsOf W b x then (1 : F) else 0)
      (packVars W R : Set (Fin n)) := by
  have key : ∀ x y : Fin n → G, (∀ v ∈ packVars W R, x v = y v) →
      R ⊆ lessonsOf W b x → R ⊆ lessonsOf W b y := fun x y hxy hR L hL =>
    mem_lessonsOf_congr (hne L hL) (fun v hv => hxy v (Finset.mem_biUnion.2 ⟨L, hL, hv⟩)) (hR hL)
  intro x y hxy
  have hxy' : ∀ v ∈ packVars W R, x v = y v := fun v hv => hxy v hv
  by_cases hx : R ⊆ lessonsOf W b x
  · simp only [hx, key x y hxy' hx, ite_true]
  · have hy : ¬ R ⊆ lessonsOf W b y := fun hy =>
      hx (key y x (fun v hv => (hxy' v hv).symm) hy)
    simp only [hx, hy, ite_false]

omit [Group G] in
/-- Every port of a lesson `Con(j, a)` lies in the block of `j`. -/
theorem constraint_eq_of_mem_con {j : Fin m} {a : Fin 3 → G} {q : Port m G}
    (hq : q ∈ ports W (.con j a)) : q.constraint = j := by
  rw [mem_ports] at hq
  cases q <;> simp only [Label.Mem] at hq <;> simp [Port.constraint, hq]

/-- If `R` is a packing of `C_b` in `Cov(T)` and `T ⊆ blocks(J)`, then `U(R) ⊆ vars(J)`: each
lesson of `R` meets `T`, hence the blocks of `J`. -/
theorem packVars_subset {R : Finset (Finset (Port m G))} {T : Finset (Port m G)}
    {J : Finset (Fin m)} (hR : IsPacking (curriculum W b) R) (hcov : Covers R T)
    (hTJ : T ⊆ blocks J) : packVars W R ⊆ vars W J := by
  intro v hv
  obtain ⟨L, hL, hvL⟩ := Finset.mem_biUnion.1 hv
  obtain ⟨-, j, r, h, hcell, hjr⟩ := Finset.mem_filter.1 hvL
  obtain ⟨q, hq⟩ := hcov.2 L hL
  rw [Finset.mem_inter] at hq
  have hqJ := mem_blocks.1 (hTJ hq.2)
  obtain ⟨ℓ, -, rfl⟩ := mem_curriculum.1 (hR.1 L hL)
  cases ℓ with
  | var v' g =>
    rw [mem_ports] at hcell hq
    simp only [Label.Mem] at hcell
    cases q with
    | con j' => simp [Label.Mem] at hq
    | sel j' => simp [Label.Mem] at hq
    | cell j' r' h' =>
      simp only [Label.Mem] at hq
      simp only [Port.constraint] at hqJ
      rw [← hjr, hcell.1, ← hq.1.1]
      exact mem_vars.2 ⟨j', hqJ, r', rfl⟩
  | con j₀ a =>
    have h1 := constraint_eq_of_mem_con hcell
    have h2 := constraint_eq_of_mem_con hq.1
    simp only [Port.constraint] at h1
    rw [h2] at hqJ
    rw [← hjr, h1]
    exact mem_vars.2 ⟨j₀, hqJ, r, rfl⟩

/-- **The weights `f(R)` of §3(iv)**: `f(R) = Unif(K)[R ⊆ π_x]` for a closed set `K` of at most
`s/2` constraints with `U(R) ⊆ vars(K)` (the choice does not matter, by
`expect_eq_of_closed`), and `f(R) = 0` if there is none. -/
noncomputable def designFun (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (s : ℕ) (F : Type*)
    [Field F] (R : Finset (Finset (Port m G))) : F :=
  haveI := Classical.propDecidable
    (∃ K, Closed W s K ∧ 2 * K.card ≤ s ∧ packVars W R ⊆ vars W K)
  if h : ∃ K, Closed W s K ∧ 2 * K.card ≤ s ∧ packVars W R ⊆ vars W K then
    expect W b h.choose fun x => if R ⊆ lessonsOf W b x then 1 else 0
  else 0

/-- **Theorem A, the Cov equations** (§3(iv)). Under the hypotheses of Theorem A and
`2(c + 3)d ≤ c·s`, the weights `designFun` solve the Cov equations of degree `d`. For `|T| ≤ d`,
let `K_T` close the constraints `J(T)` whose blocks meet `T`; every `R ∈ Cov(T)` has
`f(R) = Unif(K_T)[R ⊆ π_x]`, and for `x ∈ Sat(K_T)` exactly one `R ∈ Cov(T)` lies in `π_x`. -/
theorem covSolution_designFun (hW : ∀ j, Function.Injective (W j)) {F : Type*} [Field F]
    (hG : (Fintype.card G : F) ≠ 0) {c : ℝ} {s : ℕ} (hc : 0 < c) (hexp : Expands W c s) {d : ℕ}
    (hd : 2 * (c + 3) * d ≤ c * s) : CovSolution (curriculum W b) d (designFun W b s F) := by
  intro T hT
  have hA : ((touched T).card : ℝ) ≤ d := by exact_mod_cast (card_touched_le T).trans hT
  have hA6 : 6 * ((touched T).card : ℝ) ≤ c * s := by nlinarith
  obtain ⟨K, hAK, hKcl, hKc⟩ := exists_closed hc hexp hA6
  have hKs : 2 * K.card ≤ s := by
    have h1 : c * (2 * (K.card : ℝ)) ≤ c * s := by nlinarith
    exact_mod_cast le_of_mul_le_mul_left h1 hc
  have hTK : T ⊆ blocks (touched T) := subset_blocks_touched T
  let φ : Finset (Finset (Port m G)) → (Fin n → G) → F := fun R x =>
    if R ⊆ lessonsOf W b x then 1 else 0
  have h1 : ∀ R, IsPacking (curriculum W b) R ∧ Covers R T →
      designFun W b s F R = expect W b K (φ R) := by
    rintro R ⟨hR, hcov⟩
    have hRK : packVars W R ⊆ vars W K := (packVars_subset hR hcov hTK).trans (vars_mono hAK)
    have hex : ∃ K', Closed W s K' ∧ 2 * K'.card ≤ s ∧ packVars W R ⊆ vars W K' :=
      ⟨K, hKcl, hKs, hRK⟩
    rw [designFun, dite_eq_left hex]
    obtain ⟨h1', h2', h3'⟩ := hex.choose_spec
    have hne : ∀ L ∈ R, L.Nonempty := fun L hL => (hcov.2 L hL).mono Finset.inter_subset_left
    exact expect_eq_of_closed hW hG h1' hKcl h2' hKs _
      ((dependsOn_subset_lessonsOf hne).mono (Finset.coe_subset.2 h3'))
      ((dependsOn_subset_lessonsOf hne).mono (Finset.coe_subset.2 hRK))
  rw [Finset.sum_congr rfl fun R hR => h1 R (Finset.mem_filter.1 hR).2]
  have hN := (hexp.peels_empty hc (by omega : K.card ≤ s)).card_satSet_ne_zero (b := b) hW hG
  have h2 : ∀ x ∈ satSet W b K,
      ∑ R with IsPacking (curriculum W b) R ∧ Covers R T, φ R x = 1 := by
    intro x hx
    have hxK : ∀ j ∈ touched T, Sat W b x j := fun j hj => (Finset.mem_filter.1 hx).2 j (hAK hj)
    rw [sum_covers_subset (isPacking_lessonsOf x) T,
      ite_eq_left (hTK.trans (blocks_subset_biUnion_lessonsOf hxK))]
  simp only [expect]
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl h2]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self hN

/-- **Theorem A** (§3; the non-modular case). Let the scopes be injective (a 3-uniform host), let
`|G|` be invertible in the field `F` (`F = ZMod q` with `q ∤ |G|`: `theoremA_zmod`), and let every
set `I` of at most `s` constraints have `|∂I| ≥ c|I|`, `c > 0`. Then for every right-hand side `b`
and every `d ≤ c·s/(2(c + 3))`, `C_b` has a design of degree `d` over `F`. -/
theorem theoremA (hW : ∀ j, Function.Injective (W j)) {F : Type*} [Field F]
    (hG : (Fintype.card G : F) ≠ 0) {c : ℝ} {s : ℕ} (hc : 0 < c) (hexp : Expands W c s) {d : ℕ}
    (hd : (d : ℝ) ≤ c * s / (2 * (c + 3))) : ∃ ν : Finset (Port m G) → F,
      IsDesign (curriculum W b) d ν := by
  have hd' : 2 * (c + 3) * d ≤ c * s := by
    rw [le_div_iff₀ (by positivity)] at hd
    linarith
  exact (exists_design_iff_covSolution _ d).2 ⟨_, covSolution_designFun hW hG hc hexp hd'⟩

/-- **Theorem A, separators.** Under the hypotheses of `theoremA`, `C_b` has no separator of degree
`≤ c·s/(2(c + 3))` over `F`. -/
theorem theoremA_not_isSeparator (hW : ∀ j, Function.Injective (W j)) {F : Type*} [Field F]
    (hG : (Fintype.card G : F) ≠ 0) {c : ℝ} {s : ℕ} (hc : 0 < c) (hexp : Expands W c s) {d : ℕ}
    (hd : (d : ℝ) ≤ c * s / (2 * (c + 3))) (P : MvPolynomial (Port m G) F) :
    ¬ IsSeparator (curriculum W b) d P :=
  let ⟨_, hν⟩ := theoremA (b := b) hW hG hc hexp hd
  hν.not_isSeparator P

/-- **Theorem A, zero-set invariants.** Under the hypotheses of `theoremA`, `C_b` has no zero-set
invariant of degree `≤ c·s/(2(c + 3))` over `F`, for any family of polynomials. -/
theorem theoremA_not_isZeroSetInvariant (hW : ∀ j, Function.Injective (W j)) {F : Type*}
    [Field F] (hG : (Fintype.card G : F) ≠ 0) {c : ℝ} {s : ℕ} (hc : 0 < c)
    (hexp : Expands W c s) {d : ℕ} (hd : (d : ℝ) ≤ c * s / (2 * (c + 3)))
    (S : Set (MvPolynomial (Port m G) F)) : ¬ IsZeroSetInvariant (curriculum W b) d S :=
  let ⟨_, hν⟩ := theoremA (b := b) hW hG hc hexp hd
  hν.not_isZeroSetInvariant S

/-- **Theorem A over `F_q`, `q ∤ |G|`**, at the degree `⌊c·s/(2(c + 3))⌋` of the paper: a design
exists, so there is no separator and no zero-set invariant of that degree. -/
theorem theoremA_zmod (hW : ∀ j, Function.Injective (W j)) {q : ℕ} [Fact q.Prime]
    (hq : ¬ q ∣ Fintype.card G) {c : ℝ} {s : ℕ} (hc : 0 < c) (hexp : Expands W c s) :
    let d := ⌊c * s / (2 * (c + 3))⌋₊
    (∃ ν : Finset (Port m G) → ZMod q, IsDesign (curriculum W b) d ν) ∧
      (∀ P : MvPolynomial (Port m G) (ZMod q), ¬ IsSeparator (curriculum W b) d P) ∧
      ∀ S : Set (MvPolynomial (Port m G) (ZMod q)), ¬ IsZeroSetInvariant (curriculum W b) d S := by
  intro d
  have hG : (Fintype.card G : ZMod q) ≠ 0 := fun h => hq ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have hd : (d : ℝ) ≤ c * s / (2 * (c + 3)) := Nat.floor_le (by positivity)
  exact ⟨theoremA hW hG hc hexp hd, theoremA_not_isSeparator hW hG hc hexp hd,
    theoremA_not_isZeroSetInvariant hW hG hc hexp hd⟩

end TheoremA

/-! ## Upper bound: the monomial separator (§4, Proposition 3) -/

section Upper

variable {n m : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- The incidences `(j, r)` of the variable `v` in `T₀`: `j ∈ T₀` and `W(j, r) = v`. -/
def occ (W : Fin m → Fin 3 → Fin n) (T₀ : Finset (Fin m)) (v : Fin n) : Finset (Fin m × Fin 3) :=
  (T₀ ×ˢ univ).filter fun p => W p.1 p.2 = v

/-- `V_{≥2}(T₀)`: the variables with at least two incidences in `T₀`. -/
def multVars (W : Fin m → Fin 3 → Fin n) (T₀ : Finset (Fin m)) : Finset (Fin n) :=
  univ.filter fun v => 2 ≤ (occ W T₀ v).card

/-- `2|V_{≥2}(T₀)| ≤ 3|T₀|`: each such variable uses two of the `3|T₀|` incidences. -/
theorem two_mul_card_multVars_le (T₀ : Finset (Fin m)) :
    2 * (multVars W T₀).card ≤ 3 * T₀.card := by
  have h1 : (T₀ ×ˢ (univ : Finset (Fin 3))).card = ∑ v, (occ W T₀ v).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun p : Fin m × Fin 3 => W p.1 p.2)
      (t := univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
  calc 2 * (multVars W T₀).card = ∑ _v ∈ multVars W T₀, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ multVars W T₀, (occ W T₀ v).card :=
        Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2
    _ ≤ ∑ v, (occ W T₀ v).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 3 * T₀.card := by rw [← h1, mul_comm]

omit [Group G] [Fintype G] in
/-- On states, `x^Q = ∏_{p ∈ Q} x_p` takes the value `[Q ⊆ w]`. -/
theorem evalState_prod_X {F : Type*} [Field F] (Q w : Finset (Port m G)) :
    evalState (∏ p ∈ Q, MvPolynomial.X p : MvPolynomial (Port m G) F) w =
      if Q ⊆ w then 1 else 0 := by
  rw [evalState, map_prod]
  simp only [MvPolynomial.eval_X, ind_apply]
  rw [Finset.prod_boole]
  rfl

/-- **Proposition 3 (monomial separator), covering part.** Let `T₀` be unsatisfiable and `|G| ≥ 2`.
`Q` consists of the ports `c_j`, `j ∈ T₀`, and, for each `v ∈ V_{≥2}(T₀)`, two cells of distinct
values at one incidence of `v` in `T₀`. Then `|Q| ≤ 4|T₀|` and no lived state contains `Q`: a
covering packing would hold one `Con(j, a^j)` for each `j ∈ T₀` and, for each `v ∈ V_{≥2}(T₀)`,
a lesson `Var(v, g_v)` disjoint from them, so the `a^j` would agree and `T₀` would be
satisfiable. -/
theorem exists_uncoverable [Nontrivial G] {T₀ : Finset (Fin m)} (hT₀ : ¬ SatisfiableOn W b T₀) :
    ∃ Q : Finset (Port m G), Q.card ≤ 4 * T₀.card ∧
      ∀ a ∈ arrowA (curriculum W b), ¬ Q ⊆ a := by
  obtain ⟨h₀, h₁, hne01⟩ := exists_pair_ne G
  obtain ⟨j₀, -⟩ : T₀.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hT₀ ⟨fun _ => 1, by simp [h]⟩
  have hinc : ∀ v, ∃ p : Fin m × Fin 3, v ∈ multVars W T₀ → p ∈ occ W T₀ v := by
    intro v
    by_cases hv : v ∈ multVars W T₀
    · obtain ⟨p, hp⟩ : (occ W T₀ v).Nonempty :=
        Finset.card_pos.1 (by have := (Finset.mem_filter.1 hv).2; omega)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(j₀, 0), fun h => absurd h hv⟩
  choose inc hinc using hinc
  let Q : Finset (Port m G) := T₀.image Port.con ∪ (multVars W T₀).biUnion fun v =>
    {Port.cell (inc v).1 (inc v).2 h₀, Port.cell (inc v).1 (inc v).2 h₁}
  refine ⟨Q, ?_, ?_⟩
  · show (T₀.image Port.con ∪ _).card ≤ 4 * T₀.card
    have h2 := two_mul_card_multVars_le (W := W) T₀
    have h3 : ((multVars W T₀).biUnion fun v =>
        ({Port.cell (inc v).1 (inc v).2 h₀, Port.cell (inc v).1 (inc v).2 h₁} :
          Finset (Port m G))).card ≤ 2 * (multVars W T₀).card := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ v ∈ multVars W T₀, ({Port.cell (inc v).1 (inc v).2 h₀,
            Port.cell (inc v).1 (inc v).2 h₁} : Finset (Port m G)).card
          ≤ ∑ _v ∈ multVars W T₀, 2 := Finset.sum_le_sum fun v _ => Finset.card_le_two
        _ = 2 * (multVars W T₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h4 := Finset.card_union_le (T₀.image (Port.con (G := G))) ((multVars W T₀).biUnion fun v =>
      ({Port.cell (inc v).1 (inc v).2 h₀, Port.cell (inc v).1 (inc v).2 h₁} : Finset (Port m G)))
    have h5 : (T₀.image (Port.con (G := G))).card ≤ T₀.card := Finset.card_image_le
    omega
  · rintro a ⟨P, hP, hd, rfl⟩ hQa
    have huniq : ∀ L ∈ P, ∀ L' ∈ P, ∀ q, q ∈ L → q ∈ L' → L = L' := by
      intro L hL L' hL' q hq hq'
      by_contra hne
      exact Finset.disjoint_left.1 (hd.forall hL hL' hne) hq hq'
    have hcov : ∀ q ∈ Q, ∃ ℓ, Label.Valid b ℓ ∧ ports W ℓ ∈ P ∧ q ∈ ports W ℓ := by
      intro q hq
      obtain ⟨L, hL, hqL⟩ := mem_bigU.1 (hQa hq)
      obtain ⟨ℓ, hv, rfl⟩ := mem_curriculum.1 (hP.subset hL)
      exact ⟨ℓ, hv, hL, hqL⟩
    have hA : ∀ j, ∃ a : Fin 3 → G, j ∈ T₀ → a 0 * a 1 * a 2 = b j ∧ ports W (.con j a) ∈ P := by
      intro j
      by_cases hj : j ∈ T₀
      · obtain ⟨ℓ, hv, hPℓ, hq⟩ := hcov (.con j)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
        cases ℓ with
        | var v g => simp [Label.Mem] at hq
        | con j' a =>
          simp only [mem_ports, Label.Mem] at hq
          subst hq
          exact ⟨a, fun _ => ⟨hv, hPℓ⟩⟩
      · exact ⟨fun _ => 1, fun h => absurd h hj⟩
    choose A hA using hA
    have hV : ∀ v, ∃ g : G, v ∈ multVars W T₀ → ports W (.var v g) ∈ P := by
      intro v
      by_cases hv : v ∈ multVars W T₀
      · have hmem := hinc v hv
        rcases hpair : inc v with ⟨j, r⟩
        rw [hpair] at hmem
        obtain ⟨hjT, hjv'⟩ := Finset.mem_filter.1 hmem
        have hj : j ∈ T₀ := (Finset.mem_product.1 hjT).1
        have hjv : W j r = v := hjv'
        let h : G := if A j r = h₀ then h₁ else h₀
        have hh : h ≠ A j r := by
          by_cases e : A j r = h₀
          · simp only [h, e, ite_true]
            exact fun e' => hne01 e'.symm
          · simp only [h, e, ite_false]
            exact fun e' => e e'.symm
        have hqQ : Port.cell j r h ∈ Q := by
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hv, ?_⟩)
          rw [hpair]
          by_cases e : A j r = h₀ <;> simp [h, e]
        obtain ⟨ℓ, -, hPℓ, hq⟩ := hcov _ hqQ
        cases ℓ with
        | var v' g =>
          simp only [mem_ports, Label.Mem] at hq
          refine ⟨g, fun _ => ?_⟩
          rw [← hjv, hq.1] at *
          exact hPℓ
        | con j' a' =>
          exfalso
          simp only [mem_ports, Label.Mem] at hq
          obtain ⟨rfl, hha⟩ := hq
          have he := huniq _ hPℓ _ (hA j hj).2 (.con j) (by simp [Label.Mem]) (by simp [Label.Mem])
          have h4 : Port.cell j r h ∈ ports W (.con j (A j)) := by
            rw [← he]
            simp [Label.Mem, hha]
          simp only [mem_ports, Label.Mem, true_and] at h4
          exact hh h4
      · exact ⟨1, fun h => absurd h hv⟩
    choose gv hgv using hV
    have hcons : ∀ v ∈ multVars W T₀, ∀ p ∈ occ W T₀ v, A p.1 p.2 = gv v := by
      intro v hv p hp
      obtain ⟨hpT, hpv⟩ := Finset.mem_filter.1 hp
      obtain ⟨hj, -⟩ := Finset.mem_product.1 hpT
      by_contra hne
      have h1 : Port.cell p.1 p.2 (A p.1 p.2) ∈ ports W (.var v (gv v)) := by
        simp [Label.Mem, hpv, hne]
      have h2 : Port.cell p.1 p.2 (A p.1 p.2) ∈ ports W (.con p.1 (A p.1)) := by
        simp [Label.Mem]
      have he := huniq _ (hgv v hv) _ (hA p.1 hj).2 _ h1 h2
      have h3 : Port.con p.1 ∈ ports W (.con p.1 (A p.1)) := by simp [Label.Mem]
      rw [← he] at h3
      simp [Label.Mem] at h3
    let x : Fin n → G := fun v => if v ∈ multVars W T₀ then gv v else
      if h : (occ W T₀ v).Nonempty then A h.choose.1 h.choose.2 else 1
    have hx : ∀ j ∈ T₀, ∀ r, x (W j r) = A j r := by
      intro j hj r
      have hmem : (j, r) ∈ occ W T₀ (W j r) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj, Finset.mem_univ _⟩, rfl⟩
      by_cases hv : W j r ∈ multVars W T₀
      · simp only [x, hv, ite_true]
        exact (hcons _ hv _ hmem).symm
      · have hle : (occ W T₀ (W j r)).card ≤ 1 := by
          have := hv
          simp only [multVars, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
          omega
        have hne : (occ W T₀ (W j r)).Nonempty := ⟨_, hmem⟩
        simp only [x, hv, ite_false, dite_eq_left hne]
        rw [Finset.card_le_one.1 hle _ hne.choose_spec _ hmem]
    apply hT₀
    refine ⟨x, fun j hj => ?_⟩
    show x (W j 0) * x (W j 1) * x (W j 2) = b j
    rw [hx j hj, hx j hj, hx j hj]
    exact (hA j hj).1

/-- **Proposition 3 (monomial separator).** If `T₀` is unsatisfiable and `|G| ≥ 2`, the monomial
`x^Q` of `exists_uncoverable` is a separator of degree `≤ 4|T₀|` over every field: it vanishes on
the lived states and `x^Q([N]) = 1`. -/
theorem exists_monomial_separator [Nontrivial G] {T₀ : Finset (Fin m)}
    (hT₀ : ¬ SatisfiableOn W b T₀) (F : Type*) [Field F] :
    ∃ Q : Finset (Port m G), Q.card ≤ 4 * T₀.card ∧
      IsSeparator (curriculum W b) (4 * T₀.card)
        (∏ p ∈ Q, MvPolynomial.X p : MvPolynomial (Port m G) F) := by
  obtain ⟨Q, hQ, hA⟩ := exists_uncoverable hT₀
  refine ⟨Q, hQ, ?_, fun a ha => ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp only [MvPolynomial.totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one]
    exact hQ
  · rw [evalState_prod_X, ite_eq_right (hA a ha)]
  · rw [evalState_prod_X, ite_eq_left (Finset.subset_univ Q)]
    exact one_ne_zero

/-- **The upper bound with the satisfiability width** (§4). If `b` is unsatisfiable and
`|G| ≥ 2`, then for the satisfiability width `s_sat` (every set of at most `s_sat` constraints is
satisfiable, and some set of `s_sat + 1` is not), `C_b` has a separator of degree
`≤ 4(s_sat + 1)` over every field. -/
theorem exists_separator_satWidth [Nontrivial G] (h : ¬ Satisfiable W b) (F : Type*) [Field F] :
    ∃ s : ℕ, (∀ T : Finset (Fin m), T.card ≤ s → SatisfiableOn W b T) ∧
      (∃ T : Finset (Fin m), T.card = s + 1 ∧ ¬ SatisfiableOn W b T) ∧
      ∃ P : MvPolynomial (Port m G) F, IsSeparator (curriculum W b) (4 * (s + 1)) P := by
  obtain ⟨s, T, hs, hT, hTs⟩ := exists_core h
  obtain ⟨Q, -, hQ⟩ := exists_monomial_separator hTs F
  exact ⟨s, hs, ⟨T, hT, hTs⟩, _, hT ▸ hQ⟩

/-- **Both bounds together** (§4). With injective scopes, `|G| ≥ 2` invertible in `F`, expansion
`(c, s)` with `c > 0`, and `b` unsatisfiable: no separator has degree `≤ c·s/(2(c + 3))`, and some
separator has degree `≤ 4(s_sat + 1)`, `s_sat` being the satisfiability width. -/
theorem separator_degree_bounds [Nontrivial G] (hW : ∀ j, Function.Injective (W j))
    (h : ¬ Satisfiable W b) {F : Type*} [Field F] (hG : (Fintype.card G : F) ≠ 0) {c : ℝ}
    {s : ℕ} (hc : 0 < c) (hexp : Expands W c s) :
    (∀ d : ℕ, (d : ℝ) ≤ c * s / (2 * (c + 3)) →
      ∀ P : MvPolynomial (Port m G) F, ¬ IsSeparator (curriculum W b) d P) ∧
    ∃ s_sat : ℕ, (∀ T : Finset (Fin m), T.card ≤ s_sat → SatisfiableOn W b T) ∧
      (∃ T : Finset (Fin m), T.card = s_sat + 1 ∧ ¬ SatisfiableOn W b T) ∧
      ∃ P : MvPolynomial (Port m G) F, IsSeparator (curriculum W b) (4 * (s_sat + 1)) P :=
  ⟨fun _ hd P => theoremA_not_isSeparator hW hG hc hexp hd P, exists_separator_satWidth h F⟩

end Upper

/-! ## Proposition B, steps (i), (ii) and (iv) (§6.7) -/

section PropB

open Pointwise

variable {n m : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

omit [Fintype G] [DecidableEq G] in
/-- **Latin, uniqueness**: two triples of `R_β` that agree at two positions are equal. -/
theorem latin_eq {β : G} {a a' : Fin 3 → G} (ha : a 0 * a 1 * a 2 = β)
    (ha' : a' 0 * a' 1 * a' 2 = β) {r s : Fin 3} (hrs : r ≠ s) (hr : a r = a' r)
    (hs : a s = a' s) : a = a' := by
  have e : a 0 * a 1 * a 2 = a' 0 * a' 1 * a' 2 := ha.trans ha'.symm
  have h01 : a 0 = a' 0 → a 1 = a' 1 → a = a' := fun h0 h1 => by
    rw [h0, h1] at e
    have h2 := mul_left_cancel e
    funext t
    fin_cases t
    · exact h0
    · exact h1
    · exact h2
  have h02 : a 0 = a' 0 → a 2 = a' 2 → a = a' := fun h0 h2 => by
    rw [h0, h2] at e
    have h1 := mul_left_cancel (mul_right_cancel e)
    funext t
    fin_cases t
    · exact h0
    · exact h1
    · exact h2
  have h12 : a 1 = a' 1 → a 2 = a' 2 → a = a' := fun h1 h2 => by
    rw [h1, h2] at e
    have h0 := mul_right_cancel (mul_right_cancel e)
    funext t
    fin_cases t
    · exact h0
    · exact h1
    · exact h2
  fin_cases r <;> fin_cases s
  all_goals first
    | exact absurd rfl hrs
    | exact h01 hr hs | exact h01 hs hr | exact h02 hr hs | exact h02 hs hr
    | exact h12 hr hs | exact h12 hs hr

omit [Fintype G] [DecidableEq G] in
/-- **Latin, existence**: any values at two distinct positions extend to a triple of `R_β`. -/
theorem latin_exists (β : G) {r s : Fin 3} (hrs : r ≠ s) (x y : G) :
    ∃ a : Fin 3 → G, a 0 * a 1 * a 2 = β ∧ a r = x ∧ a s = y := by
  fin_cases r <;> fin_cases s
  · exact absurd rfl hrs
  · exact ⟨![x, y, (x * y)⁻¹ * β], by simp [mul_assoc], rfl, rfl⟩
  · exact ⟨![x, x⁻¹ * β * y⁻¹, y], by simp [mul_assoc], rfl, rfl⟩
  · exact ⟨![y, x, (y * x)⁻¹ * β], by simp [mul_assoc], rfl, rfl⟩
  · exact absurd rfl hrs
  · exact ⟨![β * (x * y)⁻¹, x, y], by simp [mul_assoc], rfl, rfl⟩
  · exact ⟨![y, y⁻¹ * β * x⁻¹, x], by simp [mul_assoc], rfl, rfl⟩
  · exact ⟨![β * (y * x)⁻¹, y, x], by simp [mul_assoc], rfl, rfl⟩
  · exact absurd rfl hrs

/-- For two distinct positions there is a third one. -/
theorem exists_third {r s : Fin 3} (hrs : r ≠ s) : ∃ t, t ≠ r ∧ t ≠ s := by
  fin_cases r <;> fin_cases s
  all_goals first
    | exact absurd rfl hrs
    | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

variable {R : Type*} [CommRing R]

omit [Fintype G] in
/-- On a law supported on `R_β`, a pair marginal is the value at the unique completion, so the
PI equations read `μ(a) = β_r(a_r) β_s(a_s)` on `R_β`. -/
theorem pi_pointwise [Fintype G] {β : G} {μ : (Fin 3 → G) → R} {B : Fin 3 → G → R}
    (hsupp : ∀ a, μ a ≠ 0 → a 0 * a 1 * a 2 = β)
    (hpi : ∀ r s, r ≠ s → ∀ x y, ∑ a with a r = x ∧ a s = y, μ a = B r x * B s y)
    {a : Fin 3 → G} (ha : a 0 * a 1 * a 2 = β) {r s : Fin 3} (hrs : r ≠ s) :
    μ a = B r (a r) * B s (a s) := by
  rw [← hpi r s hrs, Finset.sum_eq_single_of_mem a (by simp)]
  intro a' ha' hne
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha'
  by_contra hμ
  exact hne (latin_eq (hsupp a' hμ) ha hrs h1 h2)

variable [IsDomain R] [DecidableEq R]

/-- **Proposition B, step (i): a PI law on a latin relation is uniform on a latin sub-square of
invertible side** (over an integral domain, signed laws allowed). Let `μ` be supported on `R_β`,
with single marginals `B r` of mass 1 and pair marginals `B r ⊗ B s`. Then the supports `S_r` of
the `B r` all have the same number `h` of elements, `B r = c` on `S_r` with `h · c = 1` (so `h` is
invertible), a triple of `R_β` with two coordinates in the supports has the third one there too
(the sub-square `R_β ∩ ∏ S_r` is latin), and `h` divides `|G|`: `h` is the order of the left
stabiliser of `S_1`, as in Lemma 9(a). -/
theorem pi_law_uniform {β : G} {μ : (Fin 3 → G) → R} {B : Fin 3 → G → R}
    (hsupp : ∀ a, μ a ≠ 0 → a 0 * a 1 * a 2 = β) (hmass : ∀ r, ∑ g, B r g = 1)
    (hpi : ∀ r s, r ≠ s → ∀ x y, ∑ a with a r = x ∧ a s = y, μ a = B r x * B s y) :
    ∃ (h : ℕ) (c : R), (h : R) * c = 1 ∧ h ∣ Fintype.card G ∧
      (∀ r, (univ.filter fun g => B r g ≠ 0).card = h) ∧ (∀ r g, B r g ≠ 0 → B r g = c) ∧
      ∀ a : Fin 3 → G, a 0 * a 1 * a 2 = β → ∀ r s, r ≠ s → B r (a r) ≠ 0 → B s (a s) ≠ 0 →
        ∀ t, B t (a t) ≠ 0 := by
  classical
  have hpt := fun {a : Fin 3 → G} (ha : a 0 * a 1 * a 2 = β) {r s : Fin 3} (hrs : r ≠ s) =>
    pi_pointwise hsupp hpi ha hrs
  let S : Fin 3 → Finset G := fun r => univ.filter fun g => B r g ≠ 0
  have hS : ∀ r g, g ∈ S r ↔ B r g ≠ 0 := fun r g => by simp [S]
  -- a triple with two coordinates in the supports has the third one there
  have hclos : ∀ a : Fin 3 → G, a 0 * a 1 * a 2 = β → ∀ r s, r ≠ s → B r (a r) ≠ 0 →
      B s (a s) ≠ 0 → ∀ t, B t (a t) ≠ 0 := by
    intro a ha r s hrs hr hs t
    by_cases htr : t = r
    · rw [htr]
      exact hr
    · have hμ : μ a ≠ 0 := by
        rw [hpt ha hrs]
        exact mul_ne_zero hr hs
      rw [hpt ha (Ne.symm htr)] at hμ
      exact right_ne_zero_of_mul hμ
  -- on a triple of the sub-square, the three values are equal
  have heq : ∀ a : Fin 3 → G, a 0 * a 1 * a 2 = β → (∀ t, B t (a t) ≠ 0) →
      ∀ r s, B r (a r) = B s (a s) := by
    intro a ha hall r s
    by_cases hrs : r = s
    · rw [hrs]
    · obtain ⟨t, htr, hts⟩ := exists_third hrs
      exact mul_left_cancel₀ (hall t) ((hpt ha htr).symm.trans (hpt ha hts))
  -- the supports are nonempty
  have hne : ∀ r, (S r).Nonempty := by
    intro r
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ g, B r g = 0 := Finset.sum_eq_zero fun g _ => by
      by_contra hg
      have hg' : g ∈ S r := (hS r g).2 hg
      rw [h] at hg'
      exact Finset.notMem_empty g hg'
    rw [hmass r] at h0
    exact one_ne_zero h0
  obtain ⟨x₀, hx₀⟩ := hne 0
  have hx₀' : B 0 x₀ ≠ 0 := (hS 0 x₀).1 hx₀
  -- the values are a constant `c`
  have hconst : ∀ r g, B r g ≠ 0 → B r g = B 0 x₀ := by
    intro r g hg
    by_cases hr : r = 0
    · subst hr
      obtain ⟨y, hy⟩ := hne 1
      have hy' : B 1 y ≠ 0 := (hS 1 y).1 hy
      obtain ⟨a, ha, ha0, ha1⟩ := latin_exists β (by decide : (0 : Fin 3) ≠ 1) g y
      obtain ⟨a', ha', ha0', ha1'⟩ := latin_exists β (by decide : (0 : Fin 3) ≠ 1) x₀ y
      have h1 := heq a ha (hclos a ha 0 1 (by decide) (by rw [ha0]; exact hg)
        (by rw [ha1]; exact hy')) 0 1
      have h2 := heq a' ha' (hclos a' ha' 0 1 (by decide) (by rw [ha0']; exact hx₀')
        (by rw [ha1']; exact hy')) 0 1
      rw [ha0, ha1] at h1
      rw [ha0', ha1'] at h2
      rw [h1, ← h2]
    · obtain ⟨a, ha, har, ha0⟩ := latin_exists β hr g x₀
      have h1 := heq a ha (hclos a ha r 0 hr (by rw [har]; exact hg)
        (by rw [ha0]; exact hx₀')) r 0
      rw [har, ha0] at h1
      exact h1
  -- the supports have the same size
  have hcard_le : ∀ s t, s ≠ t → (S s).card ≤ (S t).card := by
    intro s t hst
    obtain ⟨r, hrs, hrt⟩ := exists_third hst
    obtain ⟨x₁, hx₁⟩ := hne r
    choose f hf using fun y => latin_exists β hrs x₁ y
    refine Finset.card_le_card_of_injOn (fun y => f y t) (fun y hy => ?_) (fun y hy y' hy' he => ?_)
    · obtain ⟨ha, har, has⟩ := hf y
      exact (hS t _).2 (hclos (f y) ha r s hrs (by rw [har]; exact (hS r x₁).1 hx₁)
        (by rw [has]; exact (hS s y).1 hy) t)
    · obtain ⟨ha, har, has⟩ := hf y
      obtain ⟨ha', har', has'⟩ := hf y'
      have := latin_eq ha ha' hrt (by rw [har, har']) he
      rw [← has, ← has', this]
  have hcard : ∀ r, (S r).card = (S 0).card := fun r => by
    by_cases hr : r = 0
    · rw [hr]
    · exact le_antisymm (hcard_le r 0 hr) (hcard_le 0 r (Ne.symm hr))
  -- `h · c = 1`
  have hsum : ((S 0).card : R) * B 0 x₀ = 1 := by
    rw [← hmass 0, ← Finset.sum_filter_ne_zero]
    rw [Finset.sum_congr rfl fun g hg => hconst 0 g (Finset.mem_filter.1 hg).2]
    rw [Finset.sum_const, nsmul_eq_mul]
  -- `h` divides `|G|`: the left stabiliser of `S 1` has `h` elements
  obtain ⟨y₀, hy₀⟩ := hne 1
  let T : Finset G := (S 2).image fun z => β * z⁻¹
  have hT : ∀ x ∈ S 0, x • S 1 = T := by
    intro x hx
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hw
      obtain ⟨a, ha, ha0, ha1⟩ := latin_exists β (by decide : (0 : Fin 3) ≠ 1) x y
      have h2 := hclos a ha 0 1 (by decide) (by rw [ha0]; exact (hS 0 x).1 hx)
        (by rw [ha1]; exact (hS 1 y).1 hy) 2
      refine Finset.mem_image.2 ⟨a 2, (hS 2 _).2 h2, ?_⟩
      rw [← ha, ← ha0, ← ha1, smul_eq_mul]
      group
    · rw [Finset.card_smul_finset, hcard 1]
      exact Finset.card_image_le.trans (hcard 2).le
  let K : Subgroup G := MulAction.stabilizer G (S 1)
  have hKS0 : ∀ x ∈ S 0, x₀⁻¹ * x ∈ K := by
    intro x hx
    rw [MulAction.mem_stabilizer_iff, mul_smul, hT x hx, ← hT x₀ hx₀, inv_smul_smul]
  have hKcard : Nat.card K = (S 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_antisymm ?_ ?_
    · rw [← hcard 1]
      refine Finset.card_le_card_of_injOn (fun k => k * y₀) (fun k hk => ?_)
        (fun k _ k' _ he => mul_right_cancel he)
      have hk' : k • S 1 = S 1 := MulAction.mem_stabilizer_iff.1 (Finset.mem_filter.1 hk).2
      rw [← hk']
      exact Finset.smul_mem_smul_finset hy₀
    · refine Finset.card_le_card_of_injOn (fun x => x₀⁻¹ * x) (fun x hx => ?_)
        (fun x _ x' _ he => mul_left_cancel he)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hKS0 x hx⟩
  refine ⟨(S 0).card, B 0 x₀, hsum, ?_, hcard, hconst, hclos⟩
  rw [← hKcard, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card K

/-- A solution over `R` of the **base affine system** of the instance (§6.7): single marginals
`β_v` of mass 1, and constraint laws `μ_j` on the triples of values of the scope of `j`, supported
on `R_{b_j}`, whose single marginals are the `β_{W(j,r)}`. With injective scopes a triple is an
assignment of `vars(j)`; positivity is not required (signed laws). -/
structure BaseSolution (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (R : Type*) [CommRing R] where
  /-- The single marginal `z({v}, ·)`. -/
  β : Fin n → G → R
  /-- The constraint law `μ_j = z(vars(j), ·)`. -/
  μ : Fin m → (Fin 3 → G) → R
  /-- `∑_g β_v(g) = z(∅, ∅) = 1`. -/
  mass : ∀ v, ∑ g, β v g = 1
  /-- `μ_j` vanishes outside `R_{b_j}`. -/
  supp : ∀ j a, μ j a ≠ 0 → a 0 * a 1 * a 2 = b j
  /-- The single marginals of `μ_j` are the `β_{W(j,r)}`. -/
  marg : ∀ j r g, ∑ a with a r = g, μ j a = β (W j r) g

/-- The constraint laws of a base solution are **pairwise independent**: every pair marginal is
the product of the two single marginals. -/
def BaseSolution.PairwiseIndependent (z : BaseSolution W b R) : Prop :=
  ∀ j r s, r ≠ s → ∀ x y, ∑ a with a r = x ∧ a s = y, z.μ j a = z.β (W j r) x * z.β (W j s) y

/-- **Proposition B, steps (i) and (ii).** For a PI base solution over a domain, on every
constraint `j` the supports of the three marginals have one size `h_j`, which divides `|G|` and is
invertible in `R`; the marginals equal `c_j` on their supports, `h_j c_j = 1`; and the sub-square
is latin. In particular `h` depends only on the variable (step (ii)). -/
theorem BaseSolution.pi_uniform (z : BaseSolution W b R) (hpi : z.PairwiseIndependent)
    (j : Fin m) :
    ∃ (h : ℕ) (c : R), (h : R) * c = 1 ∧ h ∣ Fintype.card G ∧
      (∀ r, (univ.filter fun g => z.β (W j r) g ≠ 0).card = h) ∧
      (∀ r g, z.β (W j r) g ≠ 0 → z.β (W j r) g = c) ∧
      ∀ a : Fin 3 → G, a 0 * a 1 * a 2 = b j → ∀ r s, r ≠ s → z.β (W j r) (a r) ≠ 0 →
        z.β (W j s) (a s) ≠ 0 → ∀ t, z.β (W j t) (a t) ≠ 0 :=
  pi_law_uniform (z.supp j) (fun r => z.mass (W j r)) (hpi j)

/-- **Proposition B, step (ii) on a connected host.** If any two variables are joined by a chain
of constraints, the supports of all the single marginals of a PI base solution have the same
size. -/
theorem BaseSolution.card_support_eq_of_connected (z : BaseSolution W b R)
    (hpi : z.PairwiseIndependent)
    (hconn : ∀ v v', Relation.ReflTransGen (fun u u' => ∃ j r s, W j r = u ∧ W j s = u') v v')
    (v v' : Fin n) :
    (univ.filter fun g => z.β v g ≠ 0).card = (univ.filter fun g => z.β v' g ≠ 0).card := by
  induction hconn v v' with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨j, r, s, rfl, rfl⟩ := hstep
    obtain ⟨h, -, -, -, hcard, -⟩ := z.pi_uniform hpi j
    rw [ih, hcard r, hcard s]

/-- **Proposition B, step (iv) (freezing).** Over a domain `R` in which no divisor `h > 1` of
`|G|` is invertible, every PI base solution is frozen: there is an assignment `g` satisfying every
constraint such that each constraint law is the point mass at `g|_j` and each variable that lies
in a constraint has the point mass at `g_v` as marginal. This covers `R = ℤ` for every `G`
(`BaseSolution.frozen_int`) and `R = ZMod p` for a `p`-group (`BaseSolution.frozen_zmod`; the
calibration `ℤ₃` over `F₃`). For `A₅` over `F₂`, `F₃` or `F₅` some divisor `h > 1` of `60` is
invertible (`3`, `2`, `2`), the hypothesis fails, and step (iii) (holonomy) is needed; it is not
formalised. -/
theorem BaseSolution.frozen (z : BaseSolution W b R) (hpi : z.PairwiseIndependent)
    (hR : ∀ h : ℕ, h ∣ Fintype.card G → IsUnit (h : R) → h = 1) :
    ∃ g : Fin n → G, (∀ j, Sat W b g j) ∧
      (∀ j a, z.μ j a = if a = (fun r => g (W j r)) then 1 else 0) ∧
      ∀ j r x, z.β (W j r) x = if x = g (W j r) then 1 else 0 := by
  classical
  -- on every constraint the side is `1` and the value `1`
  have hone : ∀ j, (∀ r, (univ.filter fun g => z.β (W j r) g ≠ 0).card = 1) ∧
      (∀ r g, z.β (W j r) g ≠ 0 → z.β (W j r) g = 1) ∧
      ∀ a : Fin 3 → G, a 0 * a 1 * a 2 = b j → ∀ r s, r ≠ s → z.β (W j r) (a r) ≠ 0 →
        z.β (W j s) (a s) ≠ 0 → ∀ t, z.β (W j t) (a t) ≠ 0 := by
    intro j
    obtain ⟨h, c, hc, hdvd, hcard, hconst, hclos⟩ := z.pi_uniform hpi j
    have hu : IsUnit (h : R) := ⟨⟨h, c, hc, by rw [mul_comm]; exact hc⟩, rfl⟩
    have h1 := hR h hdvd hu
    subst h1
    rw [Nat.cast_one, one_mul] at hc
    exact ⟨hcard, fun r g hg => (hconst r g hg).trans hc, hclos⟩
  -- the support point of each variable
  let g : Fin n → G := fun v =>
    if hne : (univ.filter fun x => z.β v x ≠ 0).Nonempty then hne.choose else 1
  have hβ : ∀ j r x, z.β (W j r) x = if x = g (W j r) then 1 else 0 := by
    intro j r x
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 ((hone j).1 r)
    have hne : (univ.filter fun x => z.β (W j r) x ≠ 0).Nonempty := ⟨y, by rw [hy]; simp⟩
    have hg : g (W j r) = y := by
      simp only [g, dite_eq_left hne]
      have h2 : hne.choose ∈ ({y} : Finset G) := by
        rw [← hy]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hne.choose_spec).2⟩
      exact Finset.mem_singleton.1 h2
    rw [hg]
    by_cases hxy : x = y
    · subst hxy
      have hmem : x ∈ univ.filter fun x => z.β (W j r) x ≠ 0 := by rw [hy]; simp
      rw [ite_eq_left rfl]
      exact (hone j).2.1 r x (Finset.mem_filter.1 hmem).2
    · rw [ite_eq_right hxy]
      by_contra h0
      have hmem : x ∈ univ.filter fun x => z.β (W j r) x ≠ 0 := by simp [h0]
      rw [hy] at hmem
      exact hxy (Finset.mem_singleton.1 hmem)
  have hgsat : ∀ j, Sat W b g j := by
    intro j
    obtain ⟨a, ha, ha0, ha1⟩ := latin_exists (b j) (by decide : (0 : Fin 3) ≠ 1)
      (g (W j 0)) (g (W j 1))
    have h2 := (hone j).2.2 a ha 0 1 (by decide) (by rw [ha0, hβ]; simp)
      (by rw [ha1, hβ]; simp) 2
    rw [hβ] at h2
    have ha2 : a 2 = g (W j 2) := by
      by_contra hne
      exact h2 (by rw [ite_eq_right hne])
    show g (W j 0) * g (W j 1) * g (W j 2) = b j
    rw [← ha0, ← ha1, ← ha2]
    exact ha
  refine ⟨g, hgsat, fun j a => ?_, hβ⟩
  by_cases ha : a 0 * a 1 * a 2 = b j
  · rw [pi_pointwise (z.supp j) (hpi j) ha (by decide : (0 : Fin 3) ≠ 1), hβ, hβ]
    by_cases hag : a = fun r => g (W j r)
    · rw [ite_eq_left hag]
      subst hag
      simp
    · rw [ite_eq_right hag]
      by_cases h0 : a 0 = g (W j 0)
      · by_cases h1 : a 1 = g (W j 1)
        · exact absurd (latin_eq (a' := fun r => g (W j r)) ha (by exact hgsat j)
            (by decide : (0 : Fin 3) ≠ 1) h0 h1) hag
        · rw [ite_eq_right h1, mul_zero]
      · rw [ite_eq_right h0, zero_mul]
  · have hμ : z.μ j a = 0 := by
      by_contra h0
      exact ha (z.supp j a h0)
    rw [hμ]
    have hag : a ≠ fun r => g (W j r) := by
      rintro rfl
      exact ha (hgsat j)
    rw [ite_eq_right hag]

/-- **Over `ℤ`, PI base solutions are frozen** (step (i) alone gives `h = 1`): for every group. -/
theorem BaseSolution.frozen_int (z : BaseSolution W b ℤ) (hpi : z.PairwiseIndependent) :
    ∃ g : Fin n → G, (∀ j, Sat W b g j) ∧
      (∀ j a, z.μ j a = if a = (fun r => g (W j r)) then 1 else 0) ∧
      ∀ j r x, z.β (W j r) x = if x = g (W j r) then 1 else 0 :=
  z.frozen hpi fun h _ hu => by
    rcases Int.isUnit_iff.1 hu with h1 | h1
    · exact_mod_cast h1
    · omega

/-- **Over `F_p`, PI base solutions of a `p`-group are frozen** (the calibration of §6.7: `ℤ₃`
over `F₃`, under no connectivity hypothesis). -/
theorem BaseSolution.frozen_zmod {p k : ℕ} [Fact p.Prime] (hG : Fintype.card G = p ^ k)
    (z : BaseSolution W b (ZMod p)) (hpi : z.PairwiseIndependent) :
    ∃ g : Fin n → G, (∀ j, Sat W b g j) ∧
      (∀ j a, z.μ j a = if a = (fun r => g (W j r)) then 1 else 0) ∧
      ∀ j r x, z.β (W j r) x = if x = g (W j r) then 1 else 0 :=
  z.frozen hpi fun h hdvd hu => by
    rw [hG] at hdvd
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
    rcases Nat.eq_zero_or_pos i with hi | hi
    · rw [hi, pow_zero]
    · exfalso
      have h0 : ((p ^ i : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_pow, ZMod.natCast_self, zero_pow hi.ne']
      rw [h0] at hu
      exact not_isUnit_zero hu

end PropB

end DegreeDesign

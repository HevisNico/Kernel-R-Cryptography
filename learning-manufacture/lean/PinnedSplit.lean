import GadgetCurriculum

/-! # Pinned splits: the AC⁰ and AC⁰[p] rungs of an instance curriculum, combinatorial core

Formalises the combinatorial part of §§1.3, 1.5, 2 and 3 of `last-gate/CIRCUIT-RUNGS.md`: the
pinned splits and their states (Theorem 2.1), the three reductions of Corollary 2.2, the ladder
host `H_L` with the reduction of `MOD_q` to the separation problem (Lemmas 3.1 and 3.2, and the
reductions behind Theorem 3.3), and the weight bounds of §1.3. It builds on the curriculum `C_b` of
`GadgetCurriculum.lean` (namespace `GadgetCurriculum`: `Port`, `Label`, `ports`, `vars`,
`curriculum`, `Sat`, `Satisfiable`) and on `A_C = arrowA (curriculum W b)` and
`B_C = arrowB (curriculum W b)` (`w ∈ B_C` iff `univ \ w ∈ A_C`) of `ArrowPair.lean`.

Setting. `G` is a finite group, `W : Fin m → Fin 3 → Fin n` are the scopes, `b : Fin m → G` the
right-hand side. A separator of `(A_C, B_C)` is any `F : Finset (Port m G) → Bool` that is `false`
on `A_C` and `true` on `B_C` (`IsSeparator`). `∂J = vars(J) ∩ vars(Jᶜ)` (`boundary W J`). A pinned
split is a cut `J`, pins `P ⊇ ∂J`, pin values `x` (a total function `Fin n → G`; only `x` on `P`
matters) and types `τ : Fin n → PinType` (`IsPinnedSplit W J P τ`; a type II pin lies in no
constraint of `Jᶜ` unless it lies in one of `J`, a type I pin in no constraint of `J` unless it
lies in one of `Jᶜ`). Its state is `state W J P x τ`. `PinSat W b J P x` is "`J ∧ x` is
satisfiable": some assignment satisfies every constraint of `J` and agrees with `x` on
`P ∩ vars(J)`.

Main results
1. Theorem 2.1 (pinned splits). `state_mem_arrowA_iff` : for a pinned split and `|G| ≥ 2`
   (`Nontrivial G`), `state W J P x τ ∈ A_C ↔ PinSat W b J P x` (part (a)); the direction ⇐ is
   `state_mem_arrowA_of_pinSat` (only `∂J ⊆ P`, no hypothesis on `G`), the direction ⇒ is
   `pinSat_of_state_mem_arrowA`. `state_mem_arrowB_iff` : `state W J P x τ ∈ B_C ↔
   PinSat W b Jᶜ P x` (part (b)), through `compl_state` : `univ \ w(J, P, x, τ) =
   w(Jᶜ, P, x, τ̄)`. Part (c): the local tests of §1.5 are `PassA` (A-tests: families A1 or A2 at
   every variable, `PatA1`, `PatA2`, with `c_j ∈ w ↔ σ_j ∈ w`) and `PassB` (the A-tests on
   `univ \ w`). `passA_of_mem_arrowA`, `passB_of_mem_arrowB` : for `|G| ≥ 3`, every packing union
   passes the A-tests and every complement passes the B-tests. `isPinnedSplit_decode`,
   `state_decode` : for `|G| ≥ 2`, every doubly consistent state `w` is the state of the decoded
   pinned split `(decJ w, decP W w, decx W w, decτ W w)`, with `decJ w = {j : c_j ∈ w}`.
   `doublyConsistent_mem_iff` combines (a), (b) and (c).
2. Corollary 2.2(1) (fixed cut). `cutMap W J` (`Φ_J : y ↦ w(J, ∂J, y, II)` on `y : ∂J → G`),
   `cutU W b J` (`U_J`), `cutV W b J` (`V_J`). `cutMap_literal` : every port of `Φ_J(y)` is
   constantly in, constantly out, or in iff `y_v = h` for one `v ∈ ∂J` and one `h`.
   `cutMap_mem_arrowA`, `cutMap_mem_arrowB` : `Φ_J(U_J) ⊆ A_C`, `Φ_J(V_J) ⊆ B_C` (no hypothesis on
   `G`; equivalences for `|G| ≥ 2` in `cutMap_mem_arrowA_iff`, `cutMap_mem_arrowB_iff`).
   `disjoint_cutU_cutV` : if `b` is unsatisfiable, `U_J ∩ V_J = ∅`. `isSeparator_comp_cutMap` : a
   separator `F` gives `F ∘ Φ_J`, `false` on `U_J` and `true` on `V_J`.
3. Corollary 2.2(2) and (3) (all cuts at once). `PSA W b`, `PSB W b` (`PS_A`, `PS_B`, triples
   `(J, P, x)` with `∂J ⊆ P`). `isSeparator_comp_forwardState` : `F ∘ forwardState W` separates
   `PS_A` from `PS_B`, with types `canonType W J`; `forwardState_cell_iff` : a cell of the forward
   state depends only on `[j' ∈ J]` for the constraints `j'` of its variable `v`, on `[v ∈ P]` and
   on `x_v`. `isSeparator_backSep` : for `|G| ≥ 3`, if `F` separates `PS_A` from `PS_B`, then
   `backSep W F` (`fail_A ∨ (¬fail_B ∧ F(J, P, x))`, with `(J, P, x)` decoded) separates `A_C`
   from `B_C`.
4. §1.3 (weight does not separate). `distFull W b` (`D₀`), `minDel W b` (`MinDel`).
   `minDel_le_distFull_le` : `MinDel ≤ D₀ ≤ 5·MinDel`, for every `G`. `two_mul_distFull_le` :
   `2·D₀ ≤ N` for `|G| ≥ 3` (`card_port` : `N = (2 + 3|G|)·m`). `not_isSeparator_threshold` : if
   `2·D₀ ≤ N`, no threshold `[|w| > θ]` or `[|w| < θ]` separates. `weights_dense_arrowA`,
   `weights_dense_arrowB` : for any bound `D′ ≥ 1` on the sizes of the lessons, the weights of
   `A_C` are `D′`-dense in `[0, N − D₀]` and those of `B_C` in `[D₀, N]`.
5. §3, the ladder host. `ladderW L` (`H_L`, variables `LVar L`, constraints `Bool × Fin L`,
   numbered by `ladderV L`, `ladderC L`), `railSet L false` (`J`), `ladderB L a` (`b^{(a)}`).
   Legality: `ladderW_injective` (`L ≥ 2`), `ladderW_cover`, `card_ladderV` (`n = 3L − 1`),
   `card_ladderC` (`m = 2L`), `mem_boundary_ladder` (`∂J = {o, u_1, …, u_L}`). The pinned rail
   is a holonomy: `pinSat_railSet_iff`, `railSat_iff`. `ladder_not_satisfiable` : Lemma 3.1, for
   `L ≥ 1` and `a ≠ e`. `ladderState K a y` (`w(y)` on `H_{2K}`): `ladderState_mem_arrowA_iff`,
   `ladderState_mem_arrowB_iff` : Lemma 3.2, for `|G| ≥ 2`, `w(y) ∈ A_C ↔ q ∣ Σ y` and
   `w(y) ∈ B_C ↔ Σ y ≡ 1 [MOD q]`, `q = orderOf a`; `isLiteralProjection_ladderState` : `y ↦ w(y)`
   is a literal projection (`IsLiteralProjection`). Theorem 3.3, reductions: `ladder_promise`,
   `ladder_parity` (`orderOf a = 2`: `F (w(y)) = [Σ y odd]`), `mod_iff_of_promise` (the
   `(q − 1)`-copy reduction `MOD_q(y) = ∧_{c=1}^{q−1} ¬P(y^{×c})`, `q` prime, `(q − 1)n′ ≤ K`),
   `ladder_mod`. Conditional forms: `no_separator_of_parity_bound`, `no_separator_of_mod_bound` :
   for classes of functions closed under composition with literal projections (and, for `MOD_q`,
   under the AND of `q − 1` negated such compositions), a lower bound for PARITY (resp. `MOD_q`),
   given as a hypothesis, excludes every separator of the class.

Comparison with the paper
- Theorem 2.1 (a)–(c) need only `|G| ≥ 2`, and their directions ⇐ need nothing: the families A1
  and A2 are stated with their block conditions (cells `G` or `G ∖ {g}` according to `c_j ∈ w`;
  a singleton or `∅` according to `c_j ∈ w`), which the paper lists among the per-block tests.
  `|G| ≥ 3` is used, as in the paper, for the soundness of the local tests (`passA_of_mem_arrowA`,
  hence `isSeparator_backSep`) and for `2·D₀ ≤ N`. The triple condition of the A-tests (pinned
  triples in `R_{b_j}`) is not part of `PassA`; the decoding does not need it.
- Pins are a total function and types are given for every variable; the pinned-split condition
  is the paper's for every variable that lies in a constraint (a pin in no constraint may have
  either type). Cells are indexed by position in the scope, as in `GadgetCurriculum.lean`.
- `H_L` is indexed from `0`: rung `i : Fin L` is the paper's rung `i + 1` (`mid i` is `u_{i+1}`),
  and Lemma 3.2 is stated on `H_{2K}` with `K = L/2` bits; `y_k` (0-based) pins `u_{2(k+1)}`.
  Lemma 3.1 holds for every `L ≥ 1`. Lemma 3.2 holds for every `a`, with `q = orderOf a`.
- `MinDel ≤ D₀` holds for every `G` (Lemma 1(a) of `GadgetCurriculum.lean` replaces the
  `|G| ≥ 3` argument). `D′` is any bound on the sizes of the lessons, given as a hypothesis.
- There is no circuit model: a separator is an arbitrary Boolean function, and a projection is
  `IsLiteralProjection` (each port a constant or a literal), which is what keeps size and depth.

Not formalised
- The classical lower bounds (Håstad for PARITY, Razborov–Smolensky for `MOD_q`): they enter only
  as hypotheses of `no_separator_of_parity_bound` and `no_separator_of_mod_bound`, never as axioms.
  Circuit size and depth, the AC⁰ complexity of `fail_A`, `fail_B` and of the decoding, the NC⁰
  bound of the forward map (only its locality, `forwardState_cell_iff`), and the overheads
  `+ poly(N)`, depth `+ 2`, `+ 3` of Corollary 2.2.
- Corollary 2.2(4) (interpolants uniform in `J`), the Gauss interpolant for `Z₃`, the union bound
  `D₀ = Θ(N)` for random `b`, the widths `s_sat` and `s_exp` of `H_L`, the degree `Δ`, the choice
  of `q` by Cauchy's theorem and the list of groups, §1.4 (see `ArrowPair.lean`) and §§4–7.
-/

namespace PinnedSplit

open Finset M2 GadgetCurriculum

/-- The type of a pin: type I (cells `G` in the blocks of `J`, `G ∖ {x_v}` outside) or type II
(cells `{x_v}` in the blocks of `J`, `∅` outside). -/
inductive PinType
  /-- Type I. -/
  | I
  /-- Type II. -/
  | II
  deriving DecidableEq

/-- Exchange of the two types, `τ ↦ τ̄`. -/
def PinType.swap : PinType → PinType
  | .I => .II
  | .II => .I

/-- `F` *separates* `A` from `B`: it is `false` on `A` and `true` on `B`, with any values
elsewhere (§1.1; for `A_C`, `B_C` this is the target (Sep) of §1.2). -/
def IsSeparator {β : Type*} (F : β → Bool) (A B : Set β) : Prop :=
  (∀ w ∈ A, F w = false) ∧ ∀ w ∈ B, F w = true

/-- A map from bit strings to states is a *literal projection*: every port is constantly in,
constantly out, in iff a given bit is `true`, or in iff a given bit is `false`. Composing a
circuit on the ports with such a map relabels its inputs by constants and literals, which keeps
its size and depth. -/
def IsLiteralProjection {ι α : Type*} (π : (ι → Bool) → Finset α) : Prop :=
  ∀ q, (∀ y, q ∈ π y) ∨ (∀ y, q ∉ π y) ∨
    ∃ k, (∀ y, q ∈ π y ↔ y k = true) ∨ (∀ y, q ∈ π y ↔ y k = false)

/-- A literal projection composed with a substitution of every bit by the constant `false` or by a
bit is a literal projection. -/
theorem IsLiteralProjection.comp {ι κ α : Type*} {π : (ι → Bool) → Finset α}
    (hπ : IsLiteralProjection π) {σ : (κ → Bool) → ι → Bool}
    (hσ : ∀ k, (∀ y, σ y k = false) ∨ ∃ i, ∀ y, σ y k = y i) :
    IsLiteralProjection (π ∘ σ) := by
  intro q
  rcases hπ q with h | h | ⟨k, h | h⟩
  · exact Or.inl fun y => h (σ y)
  · exact Or.inr (Or.inl fun y => h (σ y))
  · rcases hσ k with hk | ⟨i, hi⟩
    · exact Or.inr (Or.inl fun y => by simp [h, hk])
    · exact Or.inr (Or.inr ⟨i, Or.inl fun y => by simp [h, hi]⟩)
  · rcases hσ k with hk | ⟨i, hi⟩
    · exact Or.inl fun y => by simp [h, hk]
    · exact Or.inr (Or.inr ⟨i, Or.inr fun y => by simp [h, hi]⟩)

section State

variable {n m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]

/-- `∂J`: the variables that lie in a constraint of `J` and in a constraint of `Jᶜ`. -/
def boundary (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) : Finset (Fin n) :=
  vars W J ∩ vars W Jᶜ

/-- **Pinned split** (§2): `∂J ⊆ P`, a type II pin has a constraint in `J` unless it has none in
`Jᶜ`, and a type I pin has a constraint in `Jᶜ` unless it has none in `J`. This is the paper's
"type II if all constraints of `v` lie in `J`, type I if they all lie in `Jᶜ`, either type if
`v ∈ ∂J`" (a pin in no constraint may have either type). -/
structure IsPinnedSplit (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) (P : Finset (Fin n))
    (τ : Fin n → PinType) : Prop where
  /-- The boundary is pinned. -/
  boundary_subset : boundary W J ⊆ P
  /-- A type II pin is not interior to `Jᶜ`. -/
  typeII : ∀ v ∈ P, τ v = .II → v ∈ vars W Jᶜ → v ∈ vars W J
  /-- A type I pin is not interior to `J`. -/
  typeI : ∀ v ∈ P, τ v = .I → v ∈ vars W J → v ∈ vars W Jᶜ

/-- The cells of the variable `v` in block `j`, as a predicate on the value `h`: for `v ∉ P` (free),
`G` if `j ∈ J` and `∅` otherwise; for type II, `{x_v}` if `j ∈ J` and `∅` otherwise; for type I,
`G` if `j ∈ J` and `G ∖ {x_v}` otherwise. -/
def CellIn (J : Finset (Fin m)) (P : Finset (Fin n)) (x : Fin n → G) (τ : Fin n → PinType)
    (v : Fin n) (j : Fin m) (h : G) : Prop :=
  if v ∈ P then (if τ v = .II then j ∈ J ∧ h = x v else j ∈ J ∨ h ≠ x v) else j ∈ J

/-- Membership in the state `w(J, P, x, τ)`: `c_j, σ_j ∈ w` iff `j ∈ J`, and the cell `(j, r, h)`
follows `CellIn` for the variable `W j r`. -/
def StateMem (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) (P : Finset (Fin n))
    (x : Fin n → G) (τ : Fin n → PinType) : Port m G → Prop
  | .con j => j ∈ J
  | .sel j => j ∈ J
  | .cell j r h => CellIn J P x τ (W j r) j h

/-- Membership in a state is decidable. -/
instance (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) (P : Finset (Fin n))
    (x : Fin n → G) (τ : Fin n → PinType) : DecidablePred (StateMem W J P x τ) :=
  fun q => by cases q <;> simp only [StateMem, CellIn] <;> infer_instance

/-- **The state `w(J, P, x, τ)` of a pinned split** (§2). Pins are a total function `x`; only its
values on `P` matter. -/
def state (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) (P : Finset (Fin n))
    (x : Fin n → G) (τ : Fin n → PinType) : Finset (Port m G) :=
  univ.filter (StateMem W J P x τ)

variable {W : Fin m → Fin 3 → Fin n} {J : Finset (Fin m)} {P : Finset (Fin n)} {x : Fin n → G}
  {τ : Fin n → PinType}

/-- Membership in `w(J, P, x, τ)`. -/
theorem mem_state {q : Port m G} : q ∈ state W J P x τ ↔ StateMem W J P x τ q := by
  simp [state]

/-- **The complement map `κ` on pinned splits:** `κ w(J, P, x, τ) = w(Jᶜ, P, x, τ̄)`. (`κ` swaps
`G` with `∅` and `{x}` with `G ∖ {x}`.) -/
theorem compl_state : univ \ state W J P x τ = state W Jᶜ P x (PinType.swap ∘ τ) := by
  ext q
  rw [Finset.mem_sdiff, mem_state, mem_state]
  cases q with
  | con j => simp [StateMem]
  | sel j => simp [StateMem]
  | cell j r h =>
    simp only [Finset.mem_univ, true_and, StateMem, CellIn, Function.comp_apply, mem_compl]
    by_cases hv : W j r ∈ P
    · cases τ (W j r) <;> simp [hv, PinType.swap, imp_iff_not_or]
    · simp [hv]

/-- `∂(Jᶜ) = ∂J`. -/
theorem boundary_compl : boundary W Jᶜ = boundary W J := by
  rw [boundary, boundary, compl_compl, Finset.inter_comm]

/-- `(Jᶜ, P, x, τ̄)` is a pinned split whenever `(J, P, x, τ)` is. -/
theorem IsPinnedSplit.compl (hs : IsPinnedSplit W J P τ) :
    IsPinnedSplit W Jᶜ P (PinType.swap ∘ τ) where
  boundary_subset := boundary_compl.symm ▸ hs.boundary_subset
  typeII v hv hτ h := by
    have := hs.typeI v hv (by cases h' : τ v <;> simp_all [PinType.swap])
    exact this (by simpa using h)
  typeI v hv hτ h := by
    have := hs.typeII v hv (by cases h' : τ v <;> simp_all [PinType.swap])
    simpa using this h

/-! ## Local tests (§1.5) and decoding -/

/-- **Family A1 at `v`, with value `g`** (§1.5), block conditions explicit: in every block of `v`
the cells of `v` are `G` if `c_j ∈ w` and `G ∖ {g}` otherwise. -/
def PatA1 (W : Fin m → Fin 3 → Fin n) (w : Finset (Port m G)) (v : Fin n) (g : G) : Prop :=
  ∀ j r, W j r = v → ∀ h, (Port.cell j r h ∈ w ↔ (Port.con j ∈ w ∨ h ≠ g))

/-- **Family A2 at `v`** (§1.5), block conditions explicit: in every block of `v` the cells of `v`
form a singleton (which may depend on the block) if `c_j ∈ w`, and are empty otherwise. -/
def PatA2 (W : Fin m → Fin 3 → Fin n) (w : Finset (Port m G)) (v : Fin n) : Prop :=
  ∀ j r, W j r = v → (Port.con j ∈ w → ∃ g, ∀ h, Port.cell j r h ∈ w ↔ h = g) ∧
    (Port.con j ∉ w → ∀ h, Port.cell j r h ∉ w)

/-- **The A-tests** (pattern part of §1.5): `c_j ∈ w ↔ σ_j ∈ w` for every `j`, and every variable
is in family A1 (for some value) or in family A2. -/
def PassA (W : Fin m → Fin 3 → Fin n) (w : Finset (Port m G)) : Prop :=
  (∀ j, Port.con j ∈ w ↔ Port.sel j ∈ w) ∧ ∀ v, (∃ g, PatA1 W w v g) ∨ PatA2 W w v

/-- **The B-tests**: the A-tests applied to `κ w = univ \ w`. A state that passes both the A-tests
and the B-tests is *doubly consistent*. -/
def PassB (W : Fin m → Fin 3 → Fin n) (w : Finset (Port m G)) : Prop :=
  PassA W (univ \ w)

/-- The decoded cut `J = {j : c_j ∈ w}`. -/
def decJ (w : Finset (Port m G)) : Finset (Fin m) := univ.filter fun j => Port.con j ∈ w

open Classical in
/-- The decoded pins: the variables in A1 that have a constraint outside `J`, and the variables not
in A1 that have a constraint in `J`. -/
noncomputable def decP (W : Fin m → Fin 3 → Fin n) (w : Finset (Port m G)) : Finset (Fin n) :=
  univ.filter fun v => ((∃ g, PatA1 W w v g) ∧ v ∈ vars W (decJ w)ᶜ) ∨
    (¬ (∃ g, PatA1 W w v g) ∧ v ∈ vars W (decJ w))

open Classical in
/-- The decoded types: type I in A1, type II otherwise. -/
noncomputable def decτ (W : Fin m → Fin 3 → Fin n) (w : Finset (Port m G)) (v : Fin n) :
    PinType :=
  if ∃ g, PatA1 W w v g then .I else .II

open Classical in
/-- The decoded pin values: the value of A1 if there is one, else the value of B1 (A1 on `κ w`). -/
noncomputable def decx [Nonempty G] (W : Fin m → Fin 3 → Fin n) (w : Finset (Port m G))
    (v : Fin n) : G :=
  if h : ∃ g, PatA1 W w v g then h.choose
  else if h' : ∃ g, PatA1 W (univ \ w) v g then h'.choose else Classical.arbitrary G

omit [Fintype G] in
/-- Membership in the decoded cut. -/
theorem mem_decJ {w : Finset (Port m G)} {j : Fin m} : j ∈ decJ w ↔ Port.con j ∈ w := by
  simp [decJ]

/-- The decoded tuple is a pinned split, for every state. -/
theorem isPinnedSplit_decode [Nonempty G] (w : Finset (Port m G)) :
    IsPinnedSplit W (decJ w) (decP W w) (decτ W w) where
  boundary_subset v hv := by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hv
    simp only [decP, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hA : ∃ g, PatA1 W w v g
    · exact Or.inl ⟨hA, h2⟩
    · exact Or.inr ⟨hA, h1⟩
  typeII v hv hτ _ := by
    simp only [decP, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [decτ] at hτ
    split_ifs at hτ with hA
    exact (hv.resolve_left fun h => hA h.1).2
  typeI v hv hτ _ := by
    simp only [decP, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [decτ] at hτ
    split_ifs at hτ with hA
    exact (hv.resolve_right fun h => h.1 hA).2

/-- Membership in the decoded pins. -/
theorem mem_decP [Nonempty G] {w : Finset (Port m G)} {v : Fin n} :
    v ∈ decP W w ↔ ((∃ g, PatA1 W w v g) ∧ v ∈ vars W (decJ w)ᶜ) ∨
      (¬ (∃ g, PatA1 W w v g) ∧ v ∈ vars W (decJ w)) := by
  simp [decP]

/-- At a variable outside A1, double consistency forces family B1 (A1 on `κ w`): A2 and B2 are
incompatible at a variable that lies in a constraint, for `|G| ≥ 2`. -/
theorem exists_patB1 [Nontrivial G] {w : Finset (Port m G)} (hA : PassA W w) (hB : PassB W w)
    {v : Fin n} (hv : ¬ ∃ g, PatA1 W w v g) : ∃ g, PatA1 W (univ \ w) v g := by
  have hocc : ∃ j r, W j r = v := by
    by_contra hno
    exact hv ⟨Classical.arbitrary G, fun j r hjr => absurd ⟨j, r, hjr⟩ hno⟩
  obtain ⟨j, r, hjr⟩ := hocc
  have hA2 := (hA.2 v).resolve_left hv
  refine (hB.2 v).resolve_right fun hB2 => ?_
  obtain ⟨hA2a, hA2b⟩ := hA2 j r hjr
  obtain ⟨hB2a, hB2b⟩ := hB2 j r hjr
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hB2a hB2b
  by_cases hj : Port.con j ∈ w
  · obtain ⟨g, hg⟩ := hA2a hj
    obtain ⟨h, hh⟩ := exists_ne g
    exact hh ((hg h).1 (hB2b hj h))
  · obtain ⟨g, hg⟩ := hB2a hj
    obtain ⟨h, hh⟩ := exists_ne g
    exact hA2b hj h (by_contra fun hc => hh ((hg h).1 hc))

/-- **Theorem 2.1(c).** For `|G| ≥ 2`, every doubly consistent state is the state of its decoded
pinned split, with `J = {j : c_j ∈ w}`. -/
theorem state_decode [Nontrivial G] {w : Finset (Port m G)} (hA : PassA W w) (hB : PassB W w) :
    state W (decJ w) (decP W w) (decx W w) (decτ W w) = w := by
  ext q
  rw [mem_state]
  cases q with
  | con j => simp [StateMem, mem_decJ]
  | sel j => simp [StateMem, mem_decJ, hA.1 j]
  | cell j r h =>
    simp only [StateMem, CellIn]
    by_cases hA1 : ∃ g, PatA1 W w (W j r) g
    · have hτ : decτ W w (W j r) = .I := ite_eq_left hA1
      have hx : decx W w (W j r) = hA1.choose := dite_eq_left hA1
      have hg := hA1.choose_spec j r rfl h
      by_cases hc : W j r ∈ vars W (decJ w)ᶜ
      · rw [ite_eq_left (mem_decP.2 (Or.inl ⟨hA1, hc⟩)), hτ, ite_eq_right (by simp), hx, mem_decJ]
        exact hg.symm
      · have hj : j ∈ decJ w := by
          by_contra hj
          exact hc (mem_vars.2 ⟨j, mem_compl.2 hj, r, rfl⟩)
        rw [ite_eq_right (fun hP => (mem_decP.1 hP).elim (fun h' => hc h'.2) (fun h' => h'.1 hA1))]
        exact iff_of_true hj (hg.2 (Or.inl (mem_decJ.1 hj)))
    · have hB1 := exists_patB1 hA hB hA1
      have hτ : decτ W w (W j r) = .II := ite_eq_right hA1
      have hx : decx W w (W j r) = hB1.choose := by
        simp only [decx, dite_eq_right hA1, dite_eq_left hB1]
      have hg := hB1.choose_spec j r rfl h
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hg
      by_cases hc : W j r ∈ vars W (decJ w)
      · rw [ite_eq_left (mem_decP.2 (Or.inr ⟨hA1, hc⟩)), hτ, ite_eq_left rfl, hx, mem_decJ]
        constructor
        · rintro ⟨hj, rfl⟩
          by_contra hq
          rcases hg.1 hq with hj' | hh
          · exact hj' hj
          · exact hh rfl
        · intro hq
          by_contra hn
          rw [not_and_or] at hn
          exact (hg.2 hn) hq
      · have hj : j ∉ decJ w := fun hj => hc (mem_vars.2 ⟨j, hj, r, rfl⟩)
        rw [ite_eq_right (fun hP => (mem_decP.1 hP).elim (fun h' => hA1 h'.1) (fun h' => hc h'.2))]
        exact iff_of_false hj fun hq => (hg.2 (Or.inl fun h' => hj (mem_decJ.2 h'))) hq

end State

section Theorem21

variable {n m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] [Group G]
variable {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- `J ∧ x` is satisfiable: some assignment satisfies every constraint of `J` and agrees with `x`
on `P ∩ vars(J)`. -/
def PinSat (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (J : Finset (Fin m)) (P : Finset (Fin n))
    (x : Fin n → G) : Prop :=
  ∃ z : Fin n → G, (∀ j ∈ J, Sat W b z j) ∧ ∀ v ∈ P, v ∈ vars W J → z v = x v

/-- A finset of labels of `C_b` that all agree with one assignment names pairwise disjoint
lessons, so their union is a packing union. -/
theorem biUnion_mem_arrowA {S : Finset (Label n m G)} {z : Fin n → G}
    (hv : ∀ ℓ ∈ S, Label.Valid b ℓ) (ha : ∀ ℓ ∈ S, Label.Agrees W z ℓ) :
    S.biUnion (ports W) ∈ arrowA (curriculum W b) := by
  refine mem_arrowA_iff.2 ⟨(S.image (ports W)).toList, ?_, ?_, ?_⟩
  · refine List.subperm_of_subset (Finset.nodup_toList _) fun L hL => ?_
    rw [Finset.mem_toList, Finset.mem_image] at hL
    obtain ⟨ℓ, hℓ, rfl⟩ := hL
    exact mem_curriculum.2 ⟨ℓ, hv ℓ hℓ, rfl⟩
  · refine (Finset.nodup_toList _).pairwise_of_forall_ne fun L hL L' hL' hne => ?_
    rw [Finset.mem_toList, Finset.mem_image] at hL hL'
    obtain ⟨ℓ, hℓ, rfl⟩ := hL
    obtain ⟨ℓ', hℓ', rfl⟩ := hL'
    exact disjoint_ports_of_agrees (ha ℓ hℓ) (ha ℓ' hℓ') (fun h => hne (by rw [h]))
  · ext q
    simp only [mem_bigU, Finset.mem_toList, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨L, ⟨ℓ, hℓ, rfl⟩, hq⟩
      exact ⟨ℓ, hℓ, hq⟩
    · rintro ⟨ℓ, hℓ, hq⟩
      exact ⟨_, ⟨ℓ, hℓ, rfl⟩, hq⟩

variable {J : Finset (Fin m)} {P : Finset (Fin n)} {x : Fin n → G} {τ : Fin n → PinType}

/-- **Theorem 2.1(a), ⇐.** If `∂J ⊆ P` and `J ∧ x` is satisfiable by `z`, then `w(J, P, x, τ)` is
the union of `Con(j, z|_j)` (`j ∈ J`), `Var(v, x_v)` (`v` of type I) and `Var(v, z_v)` (`v`
free in `vars(J)`). No hypothesis on `G` or on the types is needed. -/
theorem state_mem_arrowA_of_pinSat (hP : boundary W J ⊆ P) (h : PinSat W b J P x) :
    state W J P x τ ∈ arrowA (curriculum W b) := by
  classical
  obtain ⟨z, hz, hzx⟩ := h
  set z' : Fin n → G := fun v => if v ∈ P then x v else z v with hz'
  have hzz : ∀ v ∈ vars W J, z' v = z v := by
    intro v hv
    by_cases hvP : v ∈ P
    · simp [hz', hvP, hzx v hvP hv]
    · simp [hz', hvP]
  let chosen : Label n m G → Prop := fun ℓ => match ℓ with
    | .var v _ => (v ∈ P ∧ τ v = .I) ∨ (v ∉ P ∧ v ∈ vars W J)
    | .con j _ => j ∈ J
  let S : Finset (Label n m G) := univ.filter fun ℓ => chosen ℓ ∧ Label.Agrees W z' ℓ
  have hS : S.biUnion (ports W) = state W J P x τ := by
    ext q
    simp only [Finset.mem_biUnion, S, Finset.mem_filter, Finset.mem_univ, true_and, mem_ports,
      mem_state]
    cases q with
    | con j =>
      simp only [StateMem]
      constructor
      · rintro ⟨ℓ, ⟨hc, -⟩, hq⟩
        cases ℓ with
        | var v g => simp [Label.Mem] at hq
        | con j' a =>
          simp only [Label.Mem] at hq
          subst hq
          exact hc
      · intro hj
        exact ⟨.con j fun r => z' (W j r), ⟨hj, rfl⟩, rfl⟩
    | sel j =>
      simp only [StateMem]
      constructor
      · rintro ⟨ℓ, ⟨hc, -⟩, hq⟩
        cases ℓ with
        | var v g => simp [Label.Mem] at hq
        | con j' a =>
          simp only [Label.Mem] at hq
          subst hq
          exact hc
      · intro hj
        exact ⟨.con j fun r => z' (W j r), ⟨hj, rfl⟩, rfl⟩
    | cell j r h =>
      simp only [StateMem, CellIn]
      have hvJ : j ∈ J → W j r ∈ vars W J := fun hj => mem_vars.2 ⟨j, hj, r, rfl⟩
      have hvJc : j ∉ J → W j r ∈ vars W Jᶜ := fun hj => mem_vars.2 ⟨j, mem_compl.2 hj, r, rfl⟩
      constructor
      · rintro ⟨ℓ, ⟨hc, hA⟩, hq⟩
        cases ℓ with
        | var v g =>
          simp only [Label.Mem] at hq
          obtain ⟨hv, hg⟩ := hq
          subst hv
          simp only [Label.Agrees] at hA
          subst hA
          rcases hc with ⟨hvP, hτ⟩ | ⟨hvP, hvJ'⟩
          · have hx : z' (W j r) = x (W j r) := by simp [hz', hvP]
            simp only [hvP, hτ, ite_true, reduceCtorEq, ite_false]
            exact Or.inr (hx ▸ hg)
          · simp only [hvP, ite_false]
            by_contra hj
            exact hvP (hP (Finset.mem_inter.2 ⟨hvJ', hvJc hj⟩))
        | con j' a =>
          simp only [Label.Mem] at hq
          obtain ⟨rfl, rfl⟩ := hq
          simp only [Label.Agrees] at hA
          subst hA
          change j ∈ J at hc
          by_cases hvP : W j r ∈ P
          · have hx : z' (W j r) = x (W j r) := by simp [hz', hvP]
            simp only [hvP, ite_true]
            split_ifs
            · exact ⟨hc, hx⟩
            · exact Or.inl hc
          · simp only [hvP, ite_false]
            exact hc
      · intro hcell
        have hcon : j ∈ J → h = z' (W j r) → ∃ ℓ, (chosen ℓ ∧ Label.Agrees W z' ℓ) ∧
            Label.Mem W ℓ (Port.cell j r h) := fun hj hh =>
          ⟨.con j fun r => z' (W j r), ⟨hj, rfl⟩, rfl, hh⟩
        by_cases hvP : W j r ∈ P
        · have hx : z' (W j r) = x (W j r) := by simp [hz', hvP]
          simp only [hvP, ite_true] at hcell
          split_ifs at hcell with hτ
          · exact hcon hcell.1 (hx ▸ hcell.2)
          · by_cases hh : h = x (W j r)
            · exact hcon (hcell.resolve_right (not_not.2 hh)) (hx ▸ hh)
            · have hτ' : τ (W j r) = .I := by cases h' : τ (W j r) <;> simp_all
              exact ⟨.var (W j r) (z' (W j r)), ⟨Or.inl ⟨hvP, hτ'⟩, rfl⟩, rfl, hx ▸ hh⟩
        · simp only [hvP, ite_false] at hcell
          by_cases hh : h = z' (W j r)
          · exact hcon hcell hh
          · exact ⟨.var (W j r) (z' (W j r)), ⟨Or.inr ⟨hvP, hvJ hcell⟩, rfl⟩, rfl, hh⟩
  rw [← hS]
  refine biUnion_mem_arrowA (z := z') (fun ℓ hℓ => ?_) (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2.2)
  obtain ⟨-, hc, hA⟩ := Finset.mem_filter.1 hℓ
  cases ℓ with
  | var v g => trivial
  | con j a =>
    simp only [Label.Agrees] at hA
    subst hA
    simp only [chosen] at hc
    show z' (W j 0) * z' (W j 1) * z' (W j 2) = b j
    rw [hzz _ (mem_vars.2 ⟨j, hc, 0, rfl⟩), hzz _ (mem_vars.2 ⟨j, hc, 1, rfl⟩),
      hzz _ (mem_vars.2 ⟨j, hc, 2, rfl⟩)]
    exact hz j hc

/-- **Theorem 2.1(a), ⇒.** For `|G| ≥ 2`, if type I pins are not interior to `J` and
`w(J, P, x, τ)` is a packing union, then `J ∧ x` is satisfiable. Read the `Con(j, a^j)` of the
packing for `j ∈ J`: a type II pin shows `{x_v}`, so `a^j_r = x_v`; a type I pin shows
`G ∖ {x_v}` in a block of `Jᶜ`, which forces `Var(v, x_v)`, hence `a^j_r = x_v`; a free
variable needs some `Var(v, g)`, which forces `a^j_r = g` in all its blocks. -/
theorem pinSat_of_state_mem_arrowA [Nontrivial G]
    (hI : ∀ v ∈ P, τ v = .I → v ∈ vars W J → v ∈ vars W Jᶜ)
    (hw : state W J P x τ ∈ arrowA (curriculum W b)) : PinSat W b J P x := by
  obtain ⟨Q, hsub, hd, hU⟩ := mem_arrowA_iff.1 hw
  have hmem : ∀ q, q ∈ bigU Q ↔ StateMem W J P x τ q := fun q => by rw [hU, mem_state]
  have huniq : ∀ L ∈ Q, ∀ L' ∈ Q, ∀ q, q ∈ L → q ∈ L' → L = L' := by
    intro L hL L' hL' q hqL hqL'
    by_contra hne
    exact Finset.disjoint_left.1 (hd.forall hL hL' hne) hqL hqL'
  have hcov : ∀ q, StateMem W J P x τ q → ∃ ℓ, ports W ℓ ∈ Q ∧ q ∈ ports W ℓ := by
    intro q hq
    obtain ⟨L, hL, hqL⟩ := mem_bigU.1 ((hmem q).2 hq)
    obtain ⟨ℓ, -, rfl⟩ := mem_curriculum.1 (hsub.subset hL)
    exact ⟨ℓ, hL, hqL⟩
  have hinw : ∀ ℓ, ports W ℓ ∈ Q → ∀ q, q ∈ ports W ℓ → StateMem W J P x τ q :=
    fun ℓ hℓ q hq => (hmem q).1 (mem_bigU.2 ⟨_, hℓ, hq⟩)
  -- the `Con` lesson of each block of `J`
  have hA : ∀ j, ∃ a : Fin 3 → G, j ∈ J → a 0 * a 1 * a 2 = b j ∧ ports W (.con j a) ∈ Q := by
    intro j
    by_cases hj : j ∈ J
    · obtain ⟨L, hL, hqL⟩ := mem_bigU.1 ((hmem (.con j)).2 hj)
      obtain ⟨ℓ, hv, rfl⟩ := mem_curriculum.1 (hsub.subset hL)
      cases ℓ with
      | var v g => simp [Label.Mem] at hqL
      | con j' a =>
        simp only [mem_ports, Label.Mem] at hqL
        subst hqL
        exact ⟨a, fun _ => ⟨hv, hL⟩⟩
    · exact ⟨fun _ => 1, fun h => absurd h hj⟩
  choose A hA using hA
  -- a `Var(v, g)` lesson of the packing forces `a^j_r = g` in the blocks of `J`
  have hVarCon : ∀ v g, ports W (.var v g) ∈ Q → ∀ j ∈ J, ∀ r, W j r = v → A j r = g := by
    intro v g hvg j hj r hjr
    by_contra hne
    have he := huniq _ hvg _ (hA j hj).2 (.cell j r (A j r))
      (by simp [Label.Mem, hjr, hne]) (by simp [Label.Mem])
    have hc : Port.con j ∈ ports W (.con j (A j)) := by simp [Label.Mem]
    rw [← he] at hc
    simp [Label.Mem] at hc
  -- pinned variables
  have hpin : ∀ j ∈ J, ∀ r, W j r ∈ P → A j r = x (W j r) := by
    intro j hj r hvP
    cases hτ : τ (W j r) with
    | II =>
      have h1 := hinw _ (hA j hj).2 (.cell j r (A j r)) (by simp [Label.Mem])
      simp only [StateMem, CellIn, hvP, hτ, ite_true] at h1
      exact h1.2
    | I =>
      obtain ⟨j', hj', r', hjr'⟩ := mem_vars.1 (hI _ hvP hτ (mem_vars.2 ⟨j, hj, r, rfl⟩))
      have hj'J : j' ∉ J := mem_compl.1 hj'
      obtain ⟨h, hh⟩ := exists_ne (x (W j r))
      obtain ⟨ℓ, hℓQ, hqℓ⟩ := hcov (.cell j' r' h) (by
        simp only [StateMem, CellIn, hjr', hvP, hτ, ite_true, reduceCtorEq, ite_false]
        exact Or.inr hh)
      cases ℓ with
      | con j'' a =>
        simp only [mem_ports, Label.Mem] at hqℓ
        obtain ⟨rfl, -⟩ := hqℓ
        exact absurd (hinw _ hℓQ (.con j') (by simp [Label.Mem])) hj'J
      | var v g =>
        simp only [mem_ports, Label.Mem] at hqℓ
        obtain ⟨hv, -⟩ := hqℓ
        have hg : g = x (W j r) := by
          by_contra hg
          have h2 := hinw _ hℓQ (.cell j' r' (x (W j r))) (by simp [Label.Mem, hv, Ne.symm hg])
          simp [StateMem, CellIn, hjr', hvP, hτ, hj'J] at h2
        rw [← hjr', hv] at hg ⊢
        exact hVarCon v g hℓQ j hj r (by rw [← hv, hjr']) |>.trans hg
  -- free variables
  have hfree : ∀ j ∈ J, ∀ r, W j r ∉ P → ∃ g, ports W (.var (W j r) g) ∈ Q := by
    intro j hj r hvP
    obtain ⟨h, hh⟩ := exists_ne (A j r)
    obtain ⟨ℓ, hℓQ, hqℓ⟩ := hcov (.cell j r h) (by simp [StateMem, CellIn, hvP, hj])
    cases ℓ with
    | con j'' a =>
      simp only [mem_ports, Label.Mem] at hqℓ
      obtain ⟨rfl, hha⟩ := hqℓ
      have he := huniq _ hℓQ _ (hA j hj).2 (.con j) (by simp [Label.Mem]) (by simp [Label.Mem])
      have h3 : Port.cell j r h ∈ ports W (.con j (A j)) := by
        rw [← he]
        simp [Label.Mem, hha]
      simp [Label.Mem] at h3
      exact absurd h3 hh
    | var v g =>
      simp only [mem_ports, Label.Mem] at hqℓ
      obtain ⟨hv, -⟩ := hqℓ
      exact ⟨g, hv ▸ hℓQ⟩
  -- consistency
  have hcons : ∀ j ∈ J, ∀ j' ∈ J, ∀ r r', W j r = W j' r' → A j r = A j' r' := by
    intro j hj j' hj' r r' hW
    by_cases hvP : W j r ∈ P
    · rw [hpin j hj r hvP, hpin j' hj' r' (hW ▸ hvP), hW]
    · obtain ⟨g, hg⟩ := hfree j hj r hvP
      rw [hVarCon _ g hg j hj r rfl, hVarCon _ g hg j' hj' r' hW.symm]
  let z : Fin n → G := fun v =>
    if h : ∃ jr : Fin m × Fin 3, jr.1 ∈ J ∧ W jr.1 jr.2 = v then A h.choose.1 h.choose.2 else x v
  have hz : ∀ j ∈ J, ∀ r, z (W j r) = A j r := by
    intro j hj r
    have h : ∃ jr : Fin m × Fin 3, jr.1 ∈ J ∧ W jr.1 jr.2 = W j r := ⟨(j, r), hj, rfl⟩
    simp only [z, dite_eq_left h]
    exact hcons _ h.choose_spec.1 _ hj _ _ h.choose_spec.2
  refine ⟨z, fun j hj => ?_, fun v hvP hv => ?_⟩
  · show z (W j 0) * z (W j 1) * z (W j 2) = b j
    rw [hz j hj, hz j hj, hz j hj]
    exact (hA j hj).1
  · obtain ⟨j, hj, r, rfl⟩ := mem_vars.1 hv
    rw [hz j hj, hpin j hj r hvP]

/-- **Theorem 2.1(a).** For a pinned split and `|G| ≥ 2`: `w(J, P, x, τ) ∈ A_C` iff `J ∧ x` is
satisfiable. -/
theorem state_mem_arrowA_iff [Nontrivial G] (hs : IsPinnedSplit W J P τ) :
    state W J P x τ ∈ arrowA (curriculum W b) ↔ PinSat W b J P x :=
  ⟨pinSat_of_state_mem_arrowA hs.typeI, state_mem_arrowA_of_pinSat hs.boundary_subset⟩

/-- **Theorem 2.1(b).** For a pinned split and `|G| ≥ 2`: `w(J, P, x, τ) ∈ B_C` iff `Jᶜ ∧ x` is
satisfiable (apply (a) to `κ w = w(Jᶜ, P, x, τ̄)`). -/
theorem state_mem_arrowB_iff [Nontrivial G] (hs : IsPinnedSplit W J P τ) :
    state W J P x τ ∈ arrowB (curriculum W b) ↔ PinSat W b Jᶜ P x := by
  show univ \ state W J P x τ ∈ arrowA (curriculum W b) ↔ _
  rw [compl_state]
  exact state_mem_arrowA_iff hs.compl

/-- **Soundness of the A-tests** (§1.5; `|G| ≥ 3`). Every packing union passes the A-tests: a
variable with a `Var(v, g)` lesson in the packing is in A1 with value `g` (two `Var` lessons of
one variable would overlap, as `|G| ≥ 3`), and a variable without one is in A2. -/
theorem passA_of_mem_arrowA (hG : 2 < Fintype.card G) {w : Finset (Port m G)}
    (hw : w ∈ arrowA (curriculum W b)) : PassA W w := by
  obtain ⟨Q, hsub, hd, hU⟩ := mem_arrowA_iff.1 hw
  have huniq : ∀ L ∈ Q, ∀ L' ∈ Q, ∀ q, q ∈ L → q ∈ L' → L = L' := by
    intro L hL L' hL' q hqL hqL'
    by_contra hne
    exact Finset.disjoint_left.1 (hd.forall hL hL' hne) hqL hqL'
  have hcov : ∀ q ∈ w, ∃ ℓ, ports W ℓ ∈ Q ∧ q ∈ ports W ℓ := by
    intro q hq
    rw [← hU] at hq
    obtain ⟨L, hL, hqL⟩ := mem_bigU.1 hq
    obtain ⟨ℓ, -, rfl⟩ := mem_curriculum.1 (hsub.subset hL)
    exact ⟨ℓ, hL, hqL⟩
  have hinw : ∀ ℓ, ports W ℓ ∈ Q → ∀ q, q ∈ ports W ℓ → q ∈ w :=
    fun ℓ hℓ q hq => hU ▸ mem_bigU.2 ⟨_, hℓ, hq⟩
  -- the lesson covering `c_j`
  have hconL : ∀ j, Port.con j ∈ w → ∃ a, ports W (.con j a) ∈ Q := by
    intro j hj
    obtain ⟨ℓ, hℓ, hq⟩ := hcov _ hj
    cases ℓ with
    | var v g => simp [Label.Mem] at hq
    | con j' a =>
      simp only [mem_ports, Label.Mem] at hq
      subst hq
      exact ⟨a, hℓ⟩
  have hselL : ∀ j, Port.sel j ∈ w → ∃ a, ports W (.con j a) ∈ Q := by
    intro j hj
    obtain ⟨ℓ, hℓ, hq⟩ := hcov _ hj
    cases ℓ with
    | var v g => simp [Label.Mem] at hq
    | con j' a =>
      simp only [mem_ports, Label.Mem] at hq
      subst hq
      exact ⟨a, hℓ⟩
  -- a `Var` lesson and a `Con` lesson of the packing agree
  have hVarCon : ∀ v g j a, ports W (.var v g) ∈ Q → ports W (.con j a) ∈ Q → ∀ r,
      W j r = v → a r = g := by
    intro v g j a hvg hja r hjr
    by_contra hne
    have he := huniq _ hvg _ hja (.cell j r (a r)) (by simp [Label.Mem, hjr, hne])
      (by simp [Label.Mem])
    have hc : Port.con j ∈ ports W (.con j a) := by simp [Label.Mem]
    rw [← he] at hc
    simp [Label.Mem] at hc
  refine ⟨fun j => ⟨fun hj => ?_, fun hj => ?_⟩, fun v => ?_⟩
  · obtain ⟨a, ha⟩ := hconL j hj
    exact hinw _ ha _ (by simp [Label.Mem])
  · obtain ⟨a, ha⟩ := hselL j hj
    exact hinw _ ha _ (by simp [Label.Mem])
  by_cases hV : ∃ g, ports W (.var v g) ∈ Q
  · obtain ⟨g, hg⟩ := hV
    refine Or.inl ⟨g, fun j r hjr h => ⟨fun hq => ?_, fun hq => ?_⟩⟩
    · by_cases hh : h = g
      · subst hh
        obtain ⟨ℓ, hℓ, hqℓ⟩ := hcov _ hq
        cases ℓ with
        | con j' a =>
          simp only [mem_ports, Label.Mem] at hqℓ
          obtain ⟨rfl, -⟩ := hqℓ
          exact Or.inl (hinw _ hℓ _ (by simp [Label.Mem]))
        | var v' g' =>
          simp only [mem_ports, Label.Mem] at hqℓ
          obtain ⟨hv', hhg'⟩ := hqℓ
          rw [hjr] at hv'
          subst hv'
          obtain ⟨k, hk⟩ : ∃ k, k ∉ ({h, g'} : Finset G) := by
            by_contra hall
            push Not at hall
            have := Finset.card_le_card (fun k _ => hall k : (univ : Finset G) ⊆ {h, g'})
            rw [Finset.card_univ] at this
            exact absurd (this.trans Finset.card_le_two) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have he := huniq _ hg _ hℓ (.cell j r k) (by simp [Label.Mem, hjr, hk.1])
            (by simp [Label.Mem, hjr, hk.2])
          have h5 : Port.cell j r g' ∈ ports W (.var v h) := by
            simp [Label.Mem, hjr, Ne.symm hhg']
          rw [he] at h5
          simp [Label.Mem] at h5
      · exact Or.inr hh
    · rcases hq with hj | hh
      · by_cases hh : h = g
        · subst hh
          obtain ⟨a, ha⟩ := hconL j hj
          have har := hVarCon v h j a hg ha r hjr
          exact hinw _ ha _ (by simp [Label.Mem, har])
        · exact hinw _ hg _ (by simp [Label.Mem, hjr, hh])
      · exact hinw _ hg _ (by simp [Label.Mem, hjr, hh])
  · refine Or.inr fun j r hjr => ⟨fun hj => ?_, fun hj h hq => ?_⟩
    · obtain ⟨a, ha⟩ := hconL j hj
      refine ⟨a r, fun h => ⟨fun hq => ?_, fun hh => hinw _ ha _ (by simp [Label.Mem, hh])⟩⟩
      obtain ⟨ℓ, hℓ, hqℓ⟩ := hcov _ hq
      cases ℓ with
      | var v' g' =>
        simp only [mem_ports, Label.Mem] at hqℓ
        exact absurd ⟨g', hjr ▸ hqℓ.1 ▸ hℓ⟩ hV
      | con j' a' =>
        simp only [mem_ports, Label.Mem] at hqℓ
        obtain ⟨rfl, hha⟩ := hqℓ
        have he := huniq _ hℓ _ ha (.con j) (by simp [Label.Mem]) (by simp [Label.Mem])
        have h6 : Port.cell j r h ∈ ports W (.con j a) := by
          rw [← he]
          simp [Label.Mem, hha]
        simpa [Label.Mem] using h6
    · obtain ⟨ℓ, hℓ, hqℓ⟩ := hcov _ hq
      cases ℓ with
      | var v' g' =>
        simp only [mem_ports, Label.Mem] at hqℓ
        exact hV ⟨g', hjr ▸ hqℓ.1 ▸ hℓ⟩
      | con j' a' =>
        simp only [mem_ports, Label.Mem] at hqℓ
        obtain ⟨rfl, -⟩ := hqℓ
        exact hj (hinw _ hℓ _ (by simp [Label.Mem]))

/-- **Soundness of the B-tests** (`|G| ≥ 3`): every complement of a packing union passes the
B-tests. -/
theorem passB_of_mem_arrowB (hG : 2 < Fintype.card G) {w : Finset (Port m G)}
    (hw : w ∈ arrowB (curriculum W b)) : PassB W w :=
  passA_of_mem_arrowA hG hw

/-! ## Doubly consistent states and the dictionary of Corollary 2.2 -/

/-- **Theorem 2.1, decoded form.** For `|G| ≥ 2`, a doubly consistent state is lived iff its
decoded `J ∧ x` is satisfiable, and is a complement iff its decoded `Jᶜ ∧ x` is. -/
theorem doublyConsistent_mem_iff [Nontrivial G] {w : Finset (Port m G)} (hA : PassA W w)
    (hB : PassB W w) :
    (w ∈ arrowA (curriculum W b) ↔ PinSat W b (decJ w) (decP W w) (decx W w)) ∧
      (w ∈ arrowB (curriculum W b) ↔ PinSat W b (decJ w)ᶜ (decP W w) (decx W w)) := by
  have hs := isPinnedSplit_decode (W := W) w
  have he := state_decode hA hB
  exact ⟨Iff.trans (by rw [he]) (state_mem_arrowA_iff hs),
    Iff.trans (by rw [he]) (state_mem_arrowB_iff hs)⟩

/-- `PS_A = {(J, P, x) : ∂J ⊆ P, J ∧ x satisfiable}` (Corollary 2.2). -/
def PSA (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) :
    Set (Finset (Fin m) × Finset (Fin n) × (Fin n → G)) :=
  {t | boundary W t.1 ⊆ t.2.1 ∧ PinSat W b t.1 t.2.1 t.2.2}

/-- `PS_B = {(J, P, x) : ∂J ⊆ P, Jᶜ ∧ x satisfiable}` (Corollary 2.2). -/
def PSB (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) :
    Set (Finset (Fin m) × Finset (Fin n) × (Fin n → G)) :=
  {t | boundary W t.1 ⊆ t.2.1 ∧ PinSat W b t.1ᶜ t.2.1 t.2.2}

/-- The types `τ(J, P)` of Corollary 2.2(2): type II for the variables with a constraint in `J`,
type I for the others. -/
def canonType (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) (v : Fin n) : PinType :=
  if v ∈ vars W J then .II else .I

/-- The forward map of Corollary 2.2(2): `(J, P, x) ↦ w(J, P, x, τ(J, P))`. -/
def forwardState (W : Fin m → Fin 3 → Fin n)
    (t : Finset (Fin m) × Finset (Fin n) × (Fin n → G)) : Finset (Port m G) :=
  state W t.1 t.2.1 t.2.2 (canonType W t.1)

omit [Group G] in
/-- `(J, P, x, τ(J, P))` is a pinned split whenever `∂J ⊆ P`. -/
theorem isPinnedSplit_canonType (hP : boundary W J ⊆ P) : IsPinnedSplit W J P (canonType W J) where
  boundary_subset := hP
  typeII v _ hτ _ := by
    by_contra hv
    simp [canonType, hv] at hτ
  typeI v _ hτ hv := by simp [canonType, hv] at hτ

omit [Group G] in
/-- **Corollary 2.2(2), locality.** The membership of a cell `(j, r, h)` in the forward state
depends only on `[j' ∈ J]` for the constraints `j'` of `v = W j r`, on `[v ∈ P]` and on `x_v`
(and that of `c_j`, `σ_j` only on `[j ∈ J]`): at bounded degree, an NC⁰ map. -/
theorem forwardState_cell_iff {t t' : Finset (Fin m) × Finset (Fin n) × (Fin n → G)}
    {j : Fin m} {r : Fin 3} {h : G}
    (hJ : ∀ j', (∃ r', W j' r' = W j r) → (j' ∈ t.1 ↔ j' ∈ t'.1))
    (hP : W j r ∈ t.2.1 ↔ W j r ∈ t'.2.1) (hx : t.2.2 (W j r) = t'.2.2 (W j r)) :
    Port.cell j r h ∈ forwardState W t ↔ Port.cell j r h ∈ forwardState W t' := by
  have hv : W j r ∈ vars W t.1 ↔ W j r ∈ vars W t'.1 := by
    simp only [mem_vars]
    exact ⟨fun ⟨j', hj', r', h'⟩ => ⟨j', (hJ j' ⟨r', h'⟩).1 hj', r', h'⟩,
      fun ⟨j', hj', r', h'⟩ => ⟨j', (hJ j' ⟨r', h'⟩).2 hj', r', h'⟩⟩
  have hj : j ∈ t.1 ↔ j ∈ t'.1 := hJ j ⟨r, rfl⟩
  simp only [forwardState, mem_state, StateMem, CellIn, canonType]
  by_cases hp : W j r ∈ t.2.1
  · have hp' : W j r ∈ t'.2.1 := hP.1 hp
    simp only [hp, hp', ite_true]
    by_cases hw : W j r ∈ vars W t.1
    · simp only [hw, hv.1 hw, ite_true, hj, hx]
    · have hw' : W j r ∉ vars W t'.1 := fun h' => hw (hv.2 h')
      simp only [hw, hw', ite_false, reduceCtorEq, hj, hx]
  · have hp' : W j r ∉ t'.2.1 := fun h' => hp (hP.2 h')
    simp only [hp, hp', ite_false, hj]

/-- **Corollary 2.2(2).** A separator of `(A_C, B_C)` composed with the forward map separates
`PS_A` from `PS_B`. -/
theorem isSeparator_comp_forwardState {F : Finset (Port m G) → Bool}
    (hF : IsSeparator F (arrowA (curriculum W b)) (arrowB (curriculum W b))) :
    IsSeparator (F ∘ forwardState W) (PSA W b) (PSB W b) := by
  refine ⟨fun t ht => hF.1 _ (state_mem_arrowA_of_pinSat ht.1 ht.2), fun t ht => hF.2 _ ?_⟩
  show univ \ state W t.1 t.2.1 t.2.2 (canonType W t.1) ∈ arrowA (curriculum W b)
  rw [compl_state]
  exact state_mem_arrowA_of_pinSat (boundary_compl.symm ▸ ht.1) ht.2

open Classical in
/-- The backward separator of Corollary 2.2(3):
`Sep(w) = fail_A(w) ∨ (¬fail_B(w) ∧ F(J, P, x))`, with `(J, P, x)` decoded from `w`. -/
noncomputable def backSep (W : Fin m → Fin 3 → Fin n)
    (F : Finset (Fin m) × Finset (Fin n) × (Fin n → G) → Bool) (w : Finset (Port m G)) : Bool :=
  decide (¬ PassA W w) || (decide (PassB W w) && F (decJ w, decP W w, decx W w))

/-- **Corollary 2.2(3).** For `|G| ≥ 3`, if `F` separates `PS_A` from `PS_B`, the backward map
separates `A_C` from `B_C`. -/
theorem isSeparator_backSep (hG : 2 < Fintype.card G)
    {F : Finset (Fin m) × Finset (Fin n) × (Fin n → G) → Bool}
    (hF : IsSeparator F (PSA W b) (PSB W b)) :
    IsSeparator (backSep W F) (arrowA (curriculum W b)) (arrowB (curriculum W b)) := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hbd : ∀ w : Finset (Port m G), boundary W (decJ w) ⊆ decP W w :=
    fun w => (isPinnedSplit_decode w).boundary_subset
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hA := passA_of_mem_arrowA hG hw
    by_cases hB : PassB W w
    · have hF' := hF.1 (decJ w, decP W w, decx W w)
        ⟨hbd w, ((doublyConsistent_mem_iff hA hB).1.1 hw)⟩
      simp [backSep, hA, hB, hF']
    · simp [backSep, hA, hB]
  · have hB := passB_of_mem_arrowB hG hw
    by_cases hA : PassA W w
    · have hF' := hF.2 (decJ w, decP W w, decx W w)
        ⟨hbd w, ((doublyConsistent_mem_iff hA hB).2.1 hw)⟩
      simp [backSep, hA, hB, hF']
    · simp [backSep, hA]

/-! ## Corollary 2.2(1): the fixed cut -/

/-- Boundary values `y ∈ G^{∂J}`, extended by `1` to all variables. -/
def extendPins (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) (y : boundary W J → G) :
    Fin n → G :=
  fun v => if h : v ∈ boundary W J then y ⟨v, h⟩ else 1

/-- **`Φ_J`** (Corollary 2.2(1)): `y ↦ w(J, ∂J, y, II)`, on boundary values `y ∈ G^{∂J}`. -/
def cutMap (W : Fin m → Fin 3 → Fin n) (J : Finset (Fin m)) (y : boundary W J → G) :
    Finset (Port m G) :=
  state W J (boundary W J) (extendPins W J y) fun _ => .II

/-- `U_J = proj_{∂J} Sat(J)`. -/
def cutU (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (J : Finset (Fin m)) :
    Set (boundary W J → G) :=
  {y | ∃ z : Fin n → G, (∀ j ∈ J, Sat W b z j) ∧ ∀ v : boundary W J, z v = y v}

/-- `V_J = proj_{∂J} Sat(Jᶜ)`. -/
def cutV (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (J : Finset (Fin m)) :
    Set (boundary W J → G) :=
  {y | ∃ z : Fin n → G, (∀ j ∈ Jᶜ, Sat W b z j) ∧ ∀ v : boundary W J, z v = y v}

omit [Fintype G] [DecidableEq G] in
/-- The extension agrees with `y` on `∂J`. -/
theorem extendPins_apply {y : boundary W J → G} (v : boundary W J) :
    extendPins W J y v = y v := by
  simp [extendPins]

/-- `(J, ∂J, x, II)` is a pinned split. -/
theorem isPinnedSplit_cut : IsPinnedSplit W J (boundary W J) fun _ => .II where
  boundary_subset := le_rfl
  typeII v hv _ _ := (Finset.mem_inter.1 hv).1
  typeI _ _ hτ _ := absurd hτ (by simp)

omit [Fintype G] [DecidableEq G] in
/-- `J ∧ y` is satisfiable (pins `∂J`) iff `y ∈ U_J`. -/
theorem pinSat_cut_iff {y : boundary W J → G} :
    PinSat W b J (boundary W J) (extendPins W J y) ↔ y ∈ cutU W b J := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    exact ⟨z, hz, fun v => (hzx v v.2 (Finset.mem_inter.1 v.2).1).trans (extendPins_apply v)⟩
  · rintro ⟨z, hz, hzy⟩
    exact ⟨z, hz, fun v hv _ => (hzy ⟨v, hv⟩).trans (extendPins_apply ⟨v, hv⟩).symm⟩

omit [Fintype G] [DecidableEq G] in
/-- `Jᶜ ∧ y` is satisfiable (pins `∂J`) iff `y ∈ V_J`. -/
theorem pinSat_cut_compl_iff {y : boundary W J → G} :
    PinSat W b Jᶜ (boundary W J) (extendPins W J y) ↔ y ∈ cutV W b J := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    exact ⟨z, hz, fun v => (hzx v v.2 (Finset.mem_inter.1 v.2).2).trans (extendPins_apply v)⟩
  · rintro ⟨z, hz, hzy⟩
    exact ⟨z, hz, fun v hv _ => (hzy ⟨v, hv⟩).trans (extendPins_apply ⟨v, hv⟩).symm⟩

/-- **Corollary 2.2(1): `Φ_J` is a projection.** Every port is constantly in, constantly out, or
in iff `y_v = h` for one boundary variable `v` and one value `h`. -/
theorem cutMap_literal (q : Port m G) :
    (∀ y, q ∈ cutMap W J y) ∨ (∀ y, q ∉ cutMap W J y) ∨
      ∃ (v : boundary W J) (h : G), ∀ y, q ∈ cutMap W J y ↔ y v = h := by
  simp only [cutMap, mem_state]
  cases q with
  | con j =>
    by_cases hj : j ∈ J
    · exact Or.inl fun _ => hj
    · exact Or.inr (Or.inl fun _ => hj)
  | sel j =>
    by_cases hj : j ∈ J
    · exact Or.inl fun _ => hj
    · exact Or.inr (Or.inl fun _ => hj)
  | cell j r h =>
    simp only [StateMem, CellIn, ite_true]
    by_cases hv : W j r ∈ boundary W J
    · simp only [hv, ite_true]
      by_cases hj : j ∈ J
      · refine Or.inr (Or.inr ⟨⟨W j r, hv⟩, h, fun y => ?_⟩)
        rw [show extendPins W J y (W j r) = y ⟨W j r, hv⟩ from extendPins_apply ⟨W j r, hv⟩]
        simp [hj, eq_comm]
      · exact Or.inr (Or.inl fun _ h' => hj h'.1)
    · simp only [hv, ite_false]
      by_cases hj : j ∈ J
      · exact Or.inl fun _ => hj
      · exact Or.inr (Or.inl fun _ => hj)

/-- **Corollary 2.2(1): `Φ_J(U_J) ⊆ A_C`** (no hypothesis on `G`). -/
theorem cutMap_mem_arrowA {y : boundary W J → G} (hy : y ∈ cutU W b J) :
    cutMap W J y ∈ arrowA (curriculum W b) :=
  state_mem_arrowA_of_pinSat le_rfl (pinSat_cut_iff.2 hy)

/-- **Corollary 2.2(1): `Φ_J(V_J) ⊆ B_C`** (no hypothesis on `G`). -/
theorem cutMap_mem_arrowB {y : boundary W J → G} (hy : y ∈ cutV W b J) :
    cutMap W J y ∈ arrowB (curriculum W b) := by
  show univ \ cutMap W J y ∈ arrowA (curriculum W b)
  rw [cutMap, compl_state]
  exact state_mem_arrowA_of_pinSat boundary_compl.le (pinSat_cut_compl_iff.2 hy)

/-- For `|G| ≥ 2`, `Φ_J(y) ∈ A_C` iff `y ∈ U_J`. -/
theorem cutMap_mem_arrowA_iff [Nontrivial G] {y : boundary W J → G} :
    cutMap W J y ∈ arrowA (curriculum W b) ↔ y ∈ cutU W b J :=
  (state_mem_arrowA_iff isPinnedSplit_cut).trans pinSat_cut_iff

/-- For `|G| ≥ 2`, `Φ_J(y) ∈ B_C` iff `y ∈ V_J`. -/
theorem cutMap_mem_arrowB_iff [Nontrivial G] {y : boundary W J → G} :
    cutMap W J y ∈ arrowB (curriculum W b) ↔ y ∈ cutV W b J :=
  (state_mem_arrowB_iff isPinnedSplit_cut).trans pinSat_cut_compl_iff

omit [Fintype G] [DecidableEq G] in
/-- **Gluing.** If `b` is unsatisfiable, `U_J ∩ V_J = ∅`: two solutions of `J` and `Jᶜ` that
agree on `∂J` glue into a solution of `b`. -/
theorem disjoint_cutU_cutV (hb : ¬ Satisfiable W b) : Disjoint (cutU W b J) (cutV W b J) := by
  classical
  rw [Set.disjoint_left]
  rintro y ⟨z₁, hz₁, hy₁⟩ ⟨z₂, hz₂, hy₂⟩
  apply hb
  refine ⟨fun v => if v ∈ vars W J then z₁ v else z₂ v, fun j => ?_⟩
  have key : ∀ r, (if W j r ∈ vars W J then z₁ (W j r) else z₂ (W j r)) =
      if j ∈ J then z₁ (W j r) else z₂ (W j r) := by
    intro r
    by_cases hj : j ∈ J
    · simp [hj, mem_vars.2 ⟨j, hj, r, rfl⟩]
    · by_cases hv : W j r ∈ vars W J
      · have hb' : W j r ∈ boundary W J :=
          Finset.mem_inter.2 ⟨hv, mem_vars.2 ⟨j, mem_compl.2 hj, r, rfl⟩⟩
        simp [hj, hv, hy₁ ⟨_, hb'⟩, hy₂ ⟨_, hb'⟩]
      · simp [hj, hv]
  show (if W j 0 ∈ vars W J then z₁ (W j 0) else z₂ (W j 0)) *
    (if W j 1 ∈ vars W J then z₁ (W j 1) else z₂ (W j 1)) *
    (if W j 2 ∈ vars W J then z₁ (W j 2) else z₂ (W j 2)) = b j
  rw [key 0, key 1, key 2]
  by_cases hj : j ∈ J
  · simp only [hj, ite_true]
    exact hz₁ j hj
  · simp only [hj, ite_false]
    exact hz₂ j (mem_compl.2 hj)

/-- **Corollary 2.2(1), interpolants.** A separator `F` of `(A_C, B_C)` gives `F ∘ Φ_J`, a function
of the boundary values that is `false` on `U_J` and `true` on `V_J`; its negation is a Craig
interpolant of the cut. -/
theorem isSeparator_comp_cutMap {F : Finset (Port m G) → Bool}
    (hF : IsSeparator F (arrowA (curriculum W b)) (arrowB (curriculum W b))) :
    IsSeparator (F ∘ cutMap W J) (cutU W b J) (cutV W b J) :=
  ⟨fun _ hy => hF.1 _ (cutMap_mem_arrowA hy), fun _ hy => hF.2 _ (cutMap_mem_arrowB hy)⟩

end Theorem21

/-! ## §1.3: the distance `D₀` from the full state to `A_C` -/

/-- Removing the lessons of a packing one at a time lowers the weight by at most `D′` per step:
if every lesson has at most `D′ ≥ 1` ports, then below the weight of a packing union every
window `[k, k + D′)` contains the weight of a packing union. -/
theorem exists_mem_arrowA_card_window {α : Type*} [DecidableEq α] {c : List (Finset α)} {D' : ℕ}
    (hD' : 0 < D') (hD : ∀ L ∈ c, L.card ≤ D') {a : Finset α} (ha : a ∈ arrowA c) {k : ℕ}
    (hk : k ≤ a.card) : ∃ a' ∈ arrowA c, k ≤ a'.card ∧ a'.card < k + D' := by
  obtain ⟨P, hP, hd, rfl⟩ := ha
  induction P generalizing k with
  | nil => exact ⟨∅, empty_mem_arrowA c, hk, by simp [bigU] at hk ⊢; omega⟩
  | cons L P ih =>
    have hP' : P.Subperm c := (List.sublist_cons_self L P).subperm.trans hP
    obtain ⟨hL, hd'⟩ := List.pairwise_cons.1 hd
    have hcard : (bigU (L :: P)).card = L.card + (bigU P).card :=
      Finset.card_union_of_disjoint (disjoint_bigU hL)
    by_cases hkP : k ≤ (bigU P).card
    · exact ih hP' hd' hkP
    · refine ⟨bigU (L :: P), ⟨L :: P, hP, hd, rfl⟩, hk, ?_⟩
      have := hD L (hP.subset (List.mem_cons_self))
      omega

section Distance

variable {n m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] [Group G]
variable {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- `D₀ = min_{a ∈ A_C} |[N] ∖ a|`, the distance from the full state to `A_C`. -/
noncomputable def distFull (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) : ℕ :=
  sInf {k | ∃ a ∈ arrowA (curriculum W b), (univ \ a).card = k}

/-- `MinDel`: the least number of constraints whose deletion makes `b` satisfiable. -/
noncomputable def minDel (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) : ℕ :=
  sInf {k | ∃ T : Finset (Fin m), T.card = k ∧ SatisfiableOn W b Tᶜ}

/-- The five ports of block `j` that the packing of an assignment `x` without `Con(j, ·)` leaves
uncovered: `c_j`, `σ_j` and the three cells `(j, r, x_{W(j,r)})`. -/
def missing (W : Fin m → Fin 3 → Fin n) (x : Fin n → G) (j : Fin m) : Finset (Port m G) :=
  {.con j, .sel j, .cell j 0 (x (W j 0)), .cell j 1 (x (W j 1)), .cell j 2 (x (W j 2))}

omit [Fintype G] [Group G] in
/-- These five ports are distinct. -/
theorem card_missing (x : Fin n → G) (j : Fin m) : (missing W x j).card = 5 := by
  simp [missing]

/-- **§1.3, upper bound.** If `x` satisfies every constraint outside `T`, the packing
`{Var(v, x_v)} ∪ {Con(j, x|_j) : j ∉ T}` misses exactly `5|T|` ports. -/
theorem exists_arrowA_card_compl {T : Finset (Fin m)} {x : Fin n → G}
    (hx : ∀ j ∈ Tᶜ, Sat W b x j) :
    ∃ a ∈ arrowA (curriculum W b), (univ \ a).card = 5 * T.card := by
  classical
  let keep : Label n m G → Prop := fun ℓ => match ℓ with
    | .var _ _ => True
    | .con j _ => j ∉ T
  let S : Finset (Label n m G) := univ.filter fun ℓ => keep ℓ ∧ Label.Agrees W x ℓ
  have ha : S.biUnion (ports W) ∈ arrowA (curriculum W b) := by
    refine biUnion_mem_arrowA (z := x) (fun ℓ hℓ => ?_) (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2.2)
    obtain ⟨-, hk, hA⟩ := Finset.mem_filter.1 hℓ
    cases ℓ with
    | var v g => trivial
    | con j a =>
      simp only [Label.Agrees] at hA
      subst hA
      exact hx j (mem_compl.2 hk)
  have hc : univ \ S.biUnion (ports W) = T.biUnion (missing W x) := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, S,
      Finset.mem_filter, mem_ports, missing, Finset.mem_insert, Finset.mem_singleton]
    cases q with
    | con j =>
      constructor
      · intro h
        refine ⟨j, by_contra fun hj => h ⟨.con j fun r => x (W j r), ⟨hj, rfl⟩, rfl⟩, by simp⟩
      · rintro ⟨j', hj', hq⟩ ⟨ℓ, ⟨hk, -⟩, hm⟩
        simp only [Port.con.injEq, reduceCtorEq, or_false] at hq
        subst hq
        cases ℓ with
        | var v g => simp [Label.Mem] at hm
        | con j'' a =>
          simp only [Label.Mem] at hm
          subst hm
          exact hk hj'
    | sel j =>
      constructor
      · intro h
        refine ⟨j, by_contra fun hj => h ⟨.con j fun r => x (W j r), ⟨hj, rfl⟩, rfl⟩, by simp⟩
      · rintro ⟨j', hj', hq⟩ ⟨ℓ, ⟨hk, -⟩, hm⟩
        simp only [Port.sel.injEq, reduceCtorEq, false_or, or_false] at hq
        subst hq
        cases ℓ with
        | var v g => simp [Label.Mem] at hm
        | con j'' a =>
          simp only [Label.Mem] at hm
          subst hm
          exact hk hj'
    | cell j r h =>
      have key : (∃ j', j' ∈ T ∧ (Port.cell j r h = .con j' ∨ Port.cell j r h = .sel j' ∨
          Port.cell j r h = .cell j' 0 (x (W j' 0)) ∨ Port.cell j r h = .cell j' 1 (x (W j' 1)) ∨
          Port.cell j r h = .cell j' 2 (x (W j' 2)))) ↔ j ∈ T ∧ h = x (W j r) := by
        constructor
        · rintro ⟨j', hj', hq⟩
          simp only [reduceCtorEq, Port.cell.injEq, false_or] at hq
          rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨hj', rfl⟩
        · rintro ⟨hj, rfl⟩
          refine ⟨j, hj, ?_⟩
          fin_cases r <;> simp
      rw [key]
      constructor
      · intro hq
        by_cases hh : h = x (W j r)
        · refine ⟨by_contra fun hj => hq ⟨.con j fun r => x (W j r), ⟨hj, rfl⟩, ?_⟩, hh⟩
          simp [Label.Mem, hh]
        · exact absurd ⟨.var (W j r) (x (W j r)), ⟨trivial, rfl⟩, by simp [Label.Mem, hh]⟩ hq
      · rintro ⟨hj, rfl⟩ ⟨ℓ, ⟨hk, hA⟩, hm⟩
        cases ℓ with
        | var v g =>
          simp only [Label.Mem] at hm
          simp only [Label.Agrees] at hA
          obtain ⟨hv, hg⟩ := hm
          exact hg (by rw [hA, hv])
        | con j'' a =>
          simp only [Label.Mem] at hm
          obtain ⟨rfl, -⟩ := hm
          exact hk hj
  refine ⟨_, ha, ?_⟩
  rw [hc, Finset.card_biUnion, Finset.sum_congr rfl fun j _ => card_missing x j, Finset.sum_const,
    smul_eq_mul, mul_comm]
  intro j _ j' _ hne
  show Disjoint (missing W x j) (missing W x j')
  rw [Finset.disjoint_left]
  intro q hq hq'
  simp only [missing, Finset.mem_insert, Finset.mem_singleton] at hq hq'
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp only [reduceCtorEq, Port.con.injEq, Port.sel.injEq, Port.cell.injEq, false_or,
      or_false] at hq' <;> simp_all

/-- **§1.3, lower bound.** For a packing union `a`, the constraints `T` whose block is not covered
number at most `|[N] ∖ a|`, and `Tᶜ` is satisfiable (Lemma 1(a), `satisfiableOn_of_traceCover`). -/
theorem exists_card_le_of_mem_arrowA {a : Finset (Port m G)} (ha : a ∈ arrowA (curriculum W b)) :
    ∃ T : Finset (Fin m), T.card ≤ (univ \ a).card ∧ SatisfiableOn W b Tᶜ := by
  classical
  obtain ⟨Q, hsub, hd, hU⟩ := mem_arrowA_iff.1 ha
  let T : Finset (Fin m) := univ.filter fun j => ¬ blocks {j} ⊆ a
  have hpick : ∀ j ∈ T, ∃ q, q ∈ univ \ a ∧ q.constraint = j := by
    intro j hj
    obtain ⟨q, hq, hqa⟩ := Finset.not_subset.1 (Finset.mem_filter.1 hj).2
    exact ⟨q, Finset.mem_sdiff.2 ⟨Finset.mem_univ q, hqa⟩, by simpa [mem_blocks] using hq⟩
  choose f hf using hpick
  refine ⟨T, ?_, ?_⟩
  · refine Finset.card_le_card_of_injOn (fun j => if h : j ∈ T then f j h else .con j)
      (fun j hj => ?_) (fun j hj j' hj' he => ?_)
    · simp only [Finset.mem_coe] at hj
      simp only [hj, dite_true]
      exact (hf j hj).1
    · simp only [Finset.mem_coe] at hj hj'
      simp only [hj, hj', dite_true] at he
      rw [← (hf j hj).2, ← (hf j' hj').2, he]
  · refine satisfiableOn_of_traceCover (P := Q) ⟨fun L hL => hsub.subset hL, hd.imp fun h =>
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left h), fun q hq => ?_⟩
    rw [hU]
    have hj : q.constraint ∉ T := mem_compl.1 (mem_blocks.1 hq)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact hj (mem_blocks.2 (Finset.mem_singleton_self _))

/-- **§1.3: `MinDel ≤ D₀ ≤ 5·MinDel`.** No hypothesis on `G` is needed. -/
theorem minDel_le_distFull_le :
    minDel W b ≤ distFull W b ∧ distFull W b ≤ 5 * minDel W b := by
  have hne : Set.Nonempty {k | ∃ a ∈ arrowA (curriculum W b), (univ \ a).card = k} :=
    ⟨(univ \ ∅).card, ∅, empty_mem_arrowA _, rfl⟩
  have hne' : Set.Nonempty {k | ∃ T : Finset (Fin m), T.card = k ∧ SatisfiableOn W b Tᶜ} :=
    ⟨(univ : Finset (Fin m)).card, univ, rfl, fun _ => 1,
      fun j hj => absurd (mem_compl.1 hj) (by simp)⟩
  constructor
  · obtain ⟨a, ha, hk⟩ := Nat.sInf_mem hne
    obtain ⟨T, hT, hsat⟩ := exists_card_le_of_mem_arrowA ha
    have h1 : minDel W b ≤ T.card := Nat.sInf_le ⟨T, rfl, hsat⟩
    have h2 : distFull W b = (univ \ a).card := hk.symm
    omega
  · obtain ⟨T, hT, x, hx⟩ := Nat.sInf_mem hne'
    obtain ⟨a, ha, hk⟩ := exists_arrowA_card_compl hx
    have h1 : distFull W b ≤ (univ \ a).card := Nat.sInf_le ⟨a, ha, rfl⟩
    have h2 : minDel W b = T.card := hT.symm
    omega

omit [DecidableEq G] [Group G] in
/-- `N = (2 + 3|G|)·m`. -/
theorem card_port : Fintype.card (Port m G) = (2 + 3 * Fintype.card G) * m := by
  let e : Port m G ≃ Fin m ⊕ Fin m ⊕ (Fin m × Fin 3 × G) :=
    { toFun := fun q => match q with
        | .con j => .inl j
        | .sel j => .inr (.inl j)
        | .cell j r h => .inr (.inr (j, r, h))
      invFun := fun y => match y with
        | .inl j => .con j
        | .inr (.inl j) => .sel j
        | .inr (.inr (j, r, h)) => .cell j r h
      left_inv := fun q => by cases q <;> rfl
      right_inv := fun y => by rcases y with j | j | ⟨j, r, h⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

omit [Fintype G] [DecidableEq G] in
/-- `MinDel ≤ m`: deleting every constraint leaves a satisfiable system. -/
theorem minDel_le : minDel W b ≤ m := by
  have h : m ∈ {k | ∃ T : Finset (Fin m), T.card = k ∧ SatisfiableOn W b Tᶜ} :=
    ⟨univ, by simp, fun _ => 1, fun j hj => absurd (mem_compl.1 hj) (by simp)⟩
  exact Nat.sInf_le h

/-- `2·D₀ ≤ N` for `|G| ≥ 3` (`D₀ ≤ 5m` and `N ≥ 11m`). -/
theorem two_mul_distFull_le (hG : 3 ≤ Fintype.card G) :
    2 * distFull W b ≤ Fintype.card (Port m G) := by
  rw [card_port]
  have h1 := minDel_le_distFull_le (W := W) (b := b)
  have h2 := minDel_le (W := W) (b := b)
  nlinarith

/-- **§1.3: no threshold of the weight separates.** If `2·D₀ ≤ N`, neither `[|w| > θ]` nor
`[|w| < θ]` separates `A_C` from `B_C`, whatever `θ`: `A_C` contains `∅` and a state of weight
`N − D₀`, and `B_C` contains `[N]` and a state of weight `D₀`. -/
theorem not_isSeparator_threshold (h : 2 * distFull W b ≤ Fintype.card (Port m G)) (θ : ℕ) :
    ¬ IsSeparator (fun w : Finset (Port m G) => decide (θ < w.card))
        (arrowA (curriculum W b)) (arrowB (curriculum W b)) ∧
      ¬ IsSeparator (fun w : Finset (Port m G) => decide (w.card < θ))
        (arrowA (curriculum W b)) (arrowB (curriculum W b)) := by
  have hne : Set.Nonempty {k | ∃ a ∈ arrowA (curriculum W b), (univ \ a).card = k} :=
    ⟨(univ \ ∅).card, ∅, empty_mem_arrowA _, rfl⟩
  obtain ⟨a, ha, hk⟩ := Nat.sInf_mem hne
  have hD : (univ \ a).card = distFull W b := hk
  have hca : a.card + (univ \ a).card = Fintype.card (Port m G) := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ a), Finset.card_univ]
  have hb : univ \ a ∈ arrowB (curriculum W b) := by
    show univ \ (univ \ a) ∈ arrowA _
    rwa [sdiff_sdiff_right_self, inf_eq_inter, Finset.univ_inter]
  constructor
  · rintro ⟨hA, hB⟩
    have h1 := hA a ha
    have h2 := hB _ hb
    simp only [decide_eq_false_iff_not, not_lt, decide_eq_true_eq] at h1 h2
    omega
  · rintro ⟨hA, hB⟩
    have h1 := hA ∅ (empty_mem_arrowA _)
    have h2 := hB univ (univ_mem_arrowB _)
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
    rw [Finset.card_empty] at h1
    rw [Finset.card_univ] at h2
    omega

/-- **§1.3: the weights of `A_C` are `D′`-dense in `[0, N − D₀]`**, for any bound `D′ ≥ 1` on the
sizes of the lessons: every window `[k, k + D′)` with `k ≤ N − D₀` contains one. -/
theorem weights_dense_arrowA {D' : ℕ} (hD' : 0 < D') (hD : ∀ L ∈ curriculum W b, L.card ≤ D')
    {k : ℕ} (hk : k + distFull W b ≤ Fintype.card (Port m G)) :
    ∃ a ∈ arrowA (curriculum W b), k ≤ a.card ∧ a.card < k + D' := by
  have hne : Set.Nonempty {k | ∃ a ∈ arrowA (curriculum W b), (univ \ a).card = k} :=
    ⟨(univ \ ∅).card, ∅, empty_mem_arrowA _, rfl⟩
  obtain ⟨a, ha, hka⟩ := Nat.sInf_mem hne
  have hD₀ : (univ \ a).card = distFull W b := hka
  have hca : a.card + (univ \ a).card = Fintype.card (Port m G) := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ a), Finset.card_univ]
  exact exists_mem_arrowA_card_window hD' hD ha (by omega)

/-- **§1.3: the weights of `B_C` are `D′`-dense in `[D₀, N]`** (by `κ`). -/
theorem weights_dense_arrowB {D' : ℕ} (hD' : 0 < D') (hD : ∀ L ∈ curriculum W b, L.card ≤ D')
    {k : ℕ} (hk₀ : distFull W b ≤ k) (hk : k ≤ Fintype.card (Port m G)) :
    ∃ w ∈ arrowB (curriculum W b), w.card ≤ k ∧ k < w.card + D' := by
  obtain ⟨a, ha, h1, h2⟩ := weights_dense_arrowA hD' hD (k := Fintype.card (Port m G) - k)
    (by omega)
  have hca : (univ \ a).card + a.card = Fintype.card (Port m G) := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ a), Finset.card_univ]
  refine ⟨univ \ a, ?_, by omega, by omega⟩
  show univ \ (univ \ a) ∈ arrowA _
  rwa [sdiff_sdiff_right_self, inf_eq_inter, Finset.univ_inter]

end Distance

/-! ## The ladder host `H_L` (§3) -/

section Ladder

/-- The variables of the ladder host `H_L` (§3). -/
inductive LVar (L : ℕ)
  /-- The hub `o`. -/
  | hub
  /-- The rail variable `v_i` (`s = false`) or `v′_i` (`s = true`), `0 < i < L`. -/
  | rail (s : Bool) (i : {i : Fin L // (i : ℕ) ≠ 0})
  /-- The middle variable of rung `i` (the paper's `u_{i+1}`). -/
  | mid (i : Fin L)
  deriving DecidableEq, Fintype

variable {L : ℕ}

/-- The rail variable `v_k` (`s = false`) or `v′_k` (`s = true`) for `0 ≤ k ≤ L`, with
`v_0 = v_L = v′_0 = v′_L = o`. -/
def railVar (L : ℕ) (s : Bool) (k : ℕ) : LVar L :=
  if h : k ≠ 0 ∧ k < L then .rail s ⟨⟨k, h.2⟩, h.1⟩ else .hub

/-- `v_0 = o`. -/
theorem railVar_zero (s : Bool) : railVar L s 0 = .hub := by
  simp [railVar]

/-- `v_L = o`. -/
theorem railVar_self (s : Bool) : railVar L s L = .hub := by
  simp [railVar]

/-- `v_k` for `0 < k < L` is a rail variable. -/
theorem railVar_of_lt {s : Bool} {k : ℕ} (h0 : k ≠ 0) (hk : k < L) :
    railVar L s k = .rail s ⟨⟨k, hk⟩, h0⟩ := by
  simp [railVar, h0, hk]

/-- The scope of rung `i` of rail `s`: `(v_i, u, v_{i+1})` for `s = false` (the paper's `j_{i+1}`)
and `(v′_i, u, v′_{i+1})` for `s = true` (the paper's `j′_{i+1}`), with the same middle
variable `u = mid i` (the paper's `u_{i+1}`). -/
def ladderScope (L : ℕ) (c : Bool × Fin L) : Fin 3 → LVar L :=
  ![railVar L c.1 c.2, .mid c.2, railVar L c.1 ((c.2 : ℕ) + 1)]

/-- The variable lies in a constraint of rail `s`. -/
def OnRail (s : Bool) (X : LVar L) : Prop := ∃ (i : Fin L) (r : Fin 3), ladderScope L (s, i) r = X

/-- The hub lies on both rails (`L ≥ 1`). -/
theorem onRail_hub [NeZero L] (s : Bool) : OnRail s (.hub : LVar L) :=
  ⟨0, 0, by simp [ladderScope, railVar_zero]⟩

/-- The middle variables lie on both rails. -/
theorem onRail_mid (s : Bool) (i : Fin L) : OnRail s (.mid i) := ⟨i, 1, rfl⟩

/-- A rail variable of rail `s'` met on rail `s` has `s = s'`. -/
theorem railVar_eq_rail {s s' : Bool} {k : ℕ} {i : {i : Fin L // (i : ℕ) ≠ 0}}
    (h : railVar L s k = .rail s' i) : s = s' := by
  unfold railVar at h
  split_ifs at h
  cases h
  rfl

/-- A rail variable lies on its own rail only. -/
theorem onRail_rail {s s' : Bool} {i : {i : Fin L // (i : ℕ) ≠ 0}} :
    OnRail s (.rail s' i) ↔ s = s' := by
  constructor
  · rintro ⟨i', r, h⟩
    fin_cases r
    · exact railVar_eq_rail h
    · simp [ladderScope] at h
    · exact railVar_eq_rail h
  · rintro rfl
    exact ⟨i.1, 0, by simp [ladderScope, railVar_of_lt i.2 i.1.2]⟩

end Ladder

section LadderGroup

variable {L : ℕ} {G : Type*} [Group G]

/-- Latin propagation along a rail from the hub value `e₀`: `p_0 = e₀`,
`p_{k+1} = (p_k π_k)⁻¹ β_k`, with middle pins `π` and right-hand sides `β`. -/
def railProp (β π : ℕ → G) (e₀ : G) : ℕ → G
  | 0 => e₀
  | k + 1 => (railProp β π e₀ k * π k)⁻¹ * β k

/-- Rail `s`, with right-hand sides `β`, middle pins `π` and hub pin `e₀`, is satisfiable (by an
assignment of `LVar L`). -/
def RailSat (L : ℕ) (s : Bool) (β π : ℕ → G) (e₀ : G) : Prop :=
  ∃ Z : LVar L → G, Z .hub = e₀ ∧ (∀ i : Fin L, Z (.mid i) = π i) ∧
    ∀ i : Fin L, Z (railVar L s i) * Z (.mid i) * Z (railVar L s ((i : ℕ) + 1)) = β i

/-- **Holonomy.** A pinned rail is satisfiable iff the propagation from the hub returns to the hub
value: `p_L = e₀`. -/
theorem railSat_iff {s : Bool} {β π : ℕ → G} {e₀ : G} :
    RailSat L s β π e₀ ↔ railProp β π e₀ L = e₀ := by
  constructor
  · rintro ⟨Z, hhub, hmid, hcon⟩
    have key : ∀ k ≤ L, Z (railVar L s k) = railProp β π e₀ k := by
      intro k
      induction k with
      | zero => intro _; rw [railVar_zero, hhub]; rfl
      | succ k ih =>
        intro hk
        have h := hcon ⟨k, by omega⟩
        rw [hmid] at h
        simp only at h
        rw [ih (by omega)] at h
        show _ = (railProp β π e₀ k * π k)⁻¹ * β k
        rw [← h]
        exact (inv_mul_cancel_left _ _).symm
    rw [← key L le_rfl, railVar_self, hhub]
  · intro hL
    let Z : LVar L → G := fun X => match X with
      | .hub => e₀
      | .mid i => π i
      | .rail s' i => if s' = s then railProp β π e₀ i.1 else 1
    have key : ∀ k ≤ L, Z (railVar L s k) = railProp β π e₀ k := by
      intro k hk
      by_cases h0 : k = 0
      · subst h0
        rw [railVar_zero]
        rfl
      · rcases Nat.lt_or_ge k L with hkL | hkL
        · rw [railVar_of_lt h0 hkL]
          simp [Z]
        · rw [show k = L by omega, railVar_self, hL]
    refine ⟨Z, rfl, fun _ => rfl, fun i => ?_⟩
    rw [key i (by omega), key (i + 1) (by omega)]
    show railProp β π e₀ i * π i * ((railProp β π e₀ i * π i)⁻¹ * β i) = β i
    exact mul_inv_cancel_left _ _

/-- Rails with the same right-hand sides before `k₀` propagate alike up to `k₀`. -/
theorem railProp_congr {β β' π : ℕ → G} {e₀ : G} {k₀ : ℕ} (h : ∀ k < k₀, β k = β' k) :
    ∀ k ≤ k₀, railProp β π e₀ k = railProp β' π e₀ k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    show (railProp β π e₀ k * π k)⁻¹ * β k = (railProp β' π e₀ k * π k)⁻¹ * β' k
    rw [ih (by omega), h k (by omega)]

end LadderGroup

section LadderHost

variable {L : ℕ}

/-- A numbering of the variables of `H_L` (`n = |LVar L| = 3L − 1`, `card_ladderV`). -/
noncomputable def ladderV (L : ℕ) : LVar L ≃ Fin (Fintype.card (LVar L)) := Fintype.equivFin _

/-- A numbering of the constraints of `H_L` (`m = 2L`, `card_ladderC`). -/
noncomputable def ladderC (L : ℕ) : Bool × Fin L ≃ Fin (Fintype.card (Bool × Fin L)) :=
  Fintype.equivFin _

/-- **The ladder host `H_L`**: its scopes, through the numberings. -/
noncomputable def ladderW (L : ℕ) :
    Fin (Fintype.card (Bool × Fin L)) → Fin 3 → Fin (Fintype.card (LVar L)) :=
  fun j r => ladderV L (ladderScope L ((ladderC L).symm j) r)

/-- The constraints of rail `s`; `J = railSet L false = {j_1, …, j_L}` and
`Jᶜ = railSet L true` (`compl_railSet`). -/
noncomputable def railSet (L : ℕ) (s : Bool) : Finset (Fin (Fintype.card (Bool × Fin L))) :=
  univ.filter fun j => ((ladderC L).symm j).1 = s

/-- Membership in a rail. -/
theorem mem_railSet {s : Bool} {j : Fin (Fintype.card (Bool × Fin L))} :
    j ∈ railSet L s ↔ ((ladderC L).symm j).1 = s := by
  simp [railSet]

/-- The complement of a rail is the other rail. -/
theorem compl_railSet (s : Bool) : (railSet L s)ᶜ = railSet L (!s) := by
  ext j
  rw [mem_compl, mem_railSet, mem_railSet]
  cases ((ladderC L).symm j).1 <;> cases s <;> simp

/-- The scope of a numbered constraint. -/
theorem ladderW_apply (c : Bool × Fin L) (r : Fin 3) :
    ladderW L (ladderC L c) r = ladderV L (ladderScope L c r) := by
  simp [ladderW]

/-- The variables of a rail. -/
theorem mem_vars_railSet {s : Bool} {v : Fin (Fintype.card (LVar L))} :
    v ∈ vars (ladderW L) (railSet L s) ↔ OnRail s ((ladderV L).symm v) := by
  rw [mem_vars]
  constructor
  · rintro ⟨j, hj, r, rfl⟩
    refine ⟨((ladderC L).symm j).2, r, ?_⟩
    rw [← mem_railSet.1 hj]
    simp [ladderW]
  · rintro ⟨i, r, h⟩
    refine ⟨ladderC L (s, i), by simp [mem_railSet], r, ?_⟩
    rw [ladderW_apply, h, Equiv.apply_symm_apply]

/-- **`∂J = {o, u_1, …, u_L}`** (`L ≥ 1`). -/
theorem mem_boundary_ladder [NeZero L] {v : Fin (Fintype.card (LVar L))} :
    v ∈ boundary (ladderW L) (railSet L false) ↔
      ((ladderV L).symm v = .hub ∨ ∃ i, (ladderV L).symm v = .mid i) := by
  rw [boundary, Finset.mem_inter, compl_railSet, mem_vars_railSet, mem_vars_railSet]
  cases (ladderV L).symm v with
  | hub => simp [onRail_hub]
  | mid i => simp [onRail_mid]
  | rail s' i => simp [onRail_rail]

/-- A rail variable is not a middle variable. -/
theorem railVar_ne_mid (s : Bool) (k : ℕ) (i : Fin L) : railVar L s k ≠ .mid i := by
  unfold railVar
  split_ifs <;> simp

/-- For `L ≥ 2`, consecutive rail variables differ. -/
theorem railVar_ne_succ (hL : 2 ≤ L) (s : Bool) {k : ℕ} (hk : k < L) :
    railVar L s k ≠ railVar L s (k + 1) := by
  by_cases h0 : k = 0
  · subst h0
    rw [railVar_zero, zero_add, railVar_of_lt one_ne_zero (by omega)]
    simp
  · rw [railVar_of_lt h0 hk]
    by_cases hk1 : k + 1 < L
    · rw [railVar_of_lt (Nat.succ_ne_zero k) hk1]
      simp
    · rw [show k + 1 = L by omega, railVar_self]
      simp

/-- **Legality:** `H_L` has injective scopes for `L ≥ 2`. -/
theorem ladderW_injective (hL : 2 ≤ L) (j : Fin (Fintype.card (Bool × Fin L))) :
    Function.Injective (ladderW L j) := by
  intro r r' h
  simp only [ladderW, EmbeddingLike.apply_eq_iff_eq] at h
  have hne := railVar_ne_succ hL ((ladderC L).symm j).1 ((ladderC L).symm j).2.2
  have hm := railVar_ne_mid (L := L) ((ladderC L).symm j).1
  fin_cases r <;> fin_cases r' <;> simp [ladderScope] at h ⊢
  · exact hm _ _ h
  · exact hne h
  · exact hm _ _ h.symm
  · exact hm _ _ h.symm
  · exact hne h.symm
  · exact hm _ _ h

/-- **Legality:** every variable of `H_L` lies in a constraint. -/
theorem ladderW_cover [NeZero L] (v : Fin (Fintype.card (LVar L))) :
    ∃ j r, ladderW L j r = v := by
  have h : OnRail false ((ladderV L).symm v) ∨ OnRail true ((ladderV L).symm v) := by
    cases (ladderV L).symm v with
    | hub => exact Or.inl (onRail_hub false)
    | mid i => exact Or.inl (onRail_mid false i)
    | rail s i => cases s
                  · exact Or.inl (onRail_rail.2 rfl)
                  · exact Or.inr (onRail_rail.2 rfl)
  rcases h with ⟨i, r, h⟩ | ⟨i, r, h⟩
  · exact ⟨ladderC L (false, i), r, by rw [ladderW_apply, h, Equiv.apply_symm_apply]⟩
  · exact ⟨ladderC L (true, i), r, by rw [ladderW_apply, h, Equiv.apply_symm_apply]⟩

/-- `m = 2L`. -/
theorem card_ladderC : Fintype.card (Bool × Fin L) = 2 * L := by
  simp

/-- `n = 3L − 1` (`L ≥ 1`). -/
theorem card_ladderV (hL : L ≠ 0) : Fintype.card (LVar L) = 3 * L - 1 := by
  let e : LVar L ≃ Unit ⊕ (Bool × {i : Fin L // (i : ℕ) ≠ 0}) ⊕ Fin L :=
    { toFun := fun X => match X with
        | .hub => .inl ()
        | .rail s i => .inr (.inl (s, i))
        | .mid i => .inr (.inr i)
      invFun := fun Y => match Y with
        | .inl _ => .hub
        | .inr (.inl p) => .rail p.1 p.2
        | .inr (.inr i) => .mid i
      left_inv := fun X => by cases X <;> rfl
      right_inv := fun Y => by rcases Y with _ | ⟨s, i⟩ | i <;> rfl }
  have hsub : Fintype.card {i : Fin L // (i : ℕ) ≠ 0} = L - 1 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
    rw [Fintype.card_subtype]
    have : (univ.filter fun i : Fin (l + 1) => (i : ℕ) ≠ 0) = univ.erase 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      rw [Ne, Ne, Fin.ext_iff, Fin.val_zero]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, hsub]
  simp only [Fintype.card_unit, Fintype.card_bool, Fintype.card_fin]
  omega

variable {G : Type*} [Group G]

/-- **The pinned rail.** If the pins of `P` in `vars(rail s)` are exactly the hub and the middle
variables, `rail s ∧ x` is satisfiable iff the rail, pinned by `x` at the hub and the middle
variables, is satisfiable on `LVar L`. -/
theorem pinSat_railSet_iff {b : Fin (Fintype.card (Bool × Fin L)) → G}
    {P : Finset (Fin (Fintype.card (LVar L)))} {x : Fin (Fintype.card (LVar L)) → G} {s : Bool}
    (hP : ∀ v, v ∈ P ∧ v ∈ vars (ladderW L) (railSet L s) ↔
      ((ladderV L).symm v = .hub ∨ ∃ i, (ladderV L).symm v = .mid i)) :
    PinSat (ladderW L) b (railSet L s) P x ↔
      RailSat L s (fun k => if h : k < L then b (ladderC L (s, ⟨k, h⟩)) else 1)
        (fun k => if h : k < L then x (ladderV L (.mid ⟨k, h⟩)) else 1) (x (ladderV L .hub)) := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    have hpin : ∀ X, (X = .hub ∨ ∃ i, X = .mid i) → z (ladderV L X) = x (ladderV L X) := by
      intro X hX
      have h := (hP (ladderV L X)).2 (by simpa using hX)
      exact hzx _ h.1 h.2
    refine ⟨z ∘ ladderV L, hpin _ (Or.inl rfl), fun i => ?_, fun i => ?_⟩
    · simp only [Function.comp_apply, i.2, dite_true, Fin.eta]
      exact hpin _ (Or.inr ⟨i, rfl⟩)
    · have h := hz (ladderC L (s, i)) (by simp [mem_railSet])
      simp only [Sat, ladderW_apply] at h
      simp only [Function.comp_apply, i.2, dite_true, Fin.eta]
      exact h
  · rintro ⟨Z, hhub, hmid, hcon⟩
    refine ⟨Z ∘ (ladderV L).symm, fun j hj => ?_, fun v hv hvJ => ?_⟩
    · obtain ⟨c, rfl⟩ := (ladderC L).surjective j
      have hc : c = (s, c.2) := by
        rw [mem_railSet, Equiv.symm_apply_apply] at hj
        rw [← hj]
      have h := hcon c.2
      simp only [c.2.2, dite_true, Fin.eta] at h
      simp only [Sat, ladderW_apply, Function.comp_apply, Equiv.symm_apply_apply]
      rw [hc]
      exact h
    · rcases (hP v).1 ⟨hv, hvJ⟩ with h | ⟨i, h⟩
      · simp only [Function.comp_apply, h, hhub]
        rw [← h, Equiv.apply_symm_apply]
      · have h' := hmid i
        simp only [i.2, dite_true, Fin.eta] at h'
        simp only [Function.comp_apply, h, h']
        rw [← h, Equiv.apply_symm_apply]

end LadderHost

section Ladder32

variable {G : Type*} [Group G]

/-- **The right-hand side `b^{(a)}`**: `e` everywhere except `b_{j′_L} = a`. -/
noncomputable def ladderB (L : ℕ) (a : G) : Fin (Fintype.card (Bool × Fin L)) → G :=
  fun j => if ((ladderC L).symm j).1 = true ∧ (((ladderC L).symm j).2 : ℕ) + 1 = L then a else 1

variable {L : ℕ}

/-- Value of `b^{(a)}`. -/
theorem ladderB_apply (a : G) (c : Bool × Fin L) :
    ladderB L a (ladderC L c) = if c.1 = true ∧ (c.2 : ℕ) + 1 = L then a else 1 := by
  simp [ladderB]

/-- The right-hand sides of rail `J` are all `e`. -/
theorem railRhs_false (a : G) :
    (fun k => if h : k < L then ladderB L a (ladderC L (false, ⟨k, h⟩)) else 1) = fun _ => 1 := by
  funext k
  split_ifs <;> simp [ladderB_apply]

/-- The right-hand sides of rail `Jᶜ`: `e`, except `a` on the last rung. -/
theorem railRhs_true (a : G) :
    (fun k => if h : k < L then ladderB L a (ladderC L (true, ⟨k, h⟩)) else 1) =
      fun k => if k + 1 = L then a else 1 := by
  funext k
  by_cases h : k < L
  · simp [ladderB_apply, h]
  · have : k + 1 ≠ L := by omega
    simp [h, this]

/-- The two rails, with the same pins, propagate to holonomies that differ by `a`:
`p′_L = p_L · a`. -/
theorem railProp_true (hL : L ≠ 0) (a : G) (π : ℕ → G) (e₀ : G) :
    railProp (fun k => if k + 1 = L then a else 1) π e₀ L = railProp (fun _ => 1) π e₀ L * a := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  have hc := railProp_congr (β := fun _ => (1 : G)) (β' := fun k => if k + 1 = l.succ then a else 1)
    (π := π) (e₀ := e₀) (k₀ := l) (fun k hk => by simp; omega) l le_rfl
  show (railProp _ π e₀ l * π l)⁻¹ * (if l + 1 = l.succ then a else 1) =
    (railProp _ π e₀ l * π l)⁻¹ * 1 * a
  rw [← hc]
  simp

/-- The pins `∂J` meet each rail in the hub and the middle variables. -/
theorem hP_ladder [NeZero L] (s : Bool) (v : Fin (Fintype.card (LVar L))) :
    v ∈ boundary (ladderW L) (railSet L false) ∧ v ∈ vars (ladderW L) (railSet L s) ↔
      ((ladderV L).symm v = .hub ∨ ∃ i, (ladderV L).symm v = .mid i) := by
  constructor
  · exact fun h => mem_boundary_ladder.1 h.1
  · intro h
    have hb := mem_boundary_ladder.2 h
    refine ⟨hb, ?_⟩
    have hb' := Finset.mem_inter.1 hb
    cases s
    · exact hb'.1
    · rw [compl_railSet] at hb'
      exact hb'.2

/-- **Lemma 3.1.** For `L ≥ 1` and `a ≠ e`, `b^{(a)}` is unsatisfiable on `H_L`: both rails would
return to the hub value, but their holonomies differ by `a`. -/
theorem ladder_not_satisfiable [NeZero L] {a : G} (ha : a ≠ 1) :
    ¬ Satisfiable (ladderW L) (ladderB L a) := by
  rintro ⟨z, hz⟩
  have hR : ∀ s, RailSat L s
      (fun k => if h : k < L then ladderB L a (ladderC L (s, ⟨k, h⟩)) else 1)
      (fun k => if h : k < L then z (ladderV L (.mid ⟨k, h⟩)) else 1) (z (ladderV L .hub)) :=
    fun s => (pinSat_railSet_iff (P := boundary (ladderW L) (railSet L false)) (hP_ladder s)).1
      ⟨z, fun j _ => hz j, fun _ _ _ => rfl⟩
  have h0 := railSat_iff.1 (hR false)
  have h1 := railSat_iff.1 (hR true)
  rw [railRhs_false] at h0
  rw [railRhs_true, railProp_true (NeZero.ne L), h0] at h1
  exact ha (mul_eq_left.1 h1)

end Ladder32

section Lemma32

variable {G : Type*} [Group G] {K : ℕ}

/-- `a^t` for a bit `t`. -/
def bitPow (a : G) (t : Bool) : G := if t then a else 1

/-- `Σ_k y_k`, the number of ones of `y`. -/
def bitSum {K : ℕ} (y : Fin K → Bool) : ℕ := ∑ k, if y k then 1 else 0

/-- The middle pins of Lemma 3.2, by rung (0-based): `e` on even rungs (the paper's `u_i`, `i` odd)
and `a^{y_k}` on rung `2k + 1` (the paper's `u_{2(k+1)}`). -/
def midPin (a : G) (y : Fin K → Bool) (k : ℕ) : G :=
  if h : k < 2 * K ∧ k % 2 = 1 then bitPow a (y ⟨k / 2, by omega⟩) else 1

/-- **The pins of Lemma 3.2** (`L = 2K`): `x_o = e`, `x_{u_i} = e` for odd `i`,
`x_{u_{2k}} = a^{y_k}`; the value on the rail variables is irrelevant (they are not pinned). -/
noncomputable def ladderPins (K : ℕ) (a : G) (y : Fin K → Bool) :
    Fin (Fintype.card (LVar (2 * K))) → G :=
  fun v => match (ladderV (2 * K)).symm v with
    | .mid i => midPin a y i
    | _ => 1

/-- Partial sums `S_k = y_1 + ⋯ + y_k`. -/
def partSum (y : Fin K → Bool) (k : ℕ) : ℕ :=
  ∑ k' ∈ Finset.range k, if h : k' < K then (if y ⟨k', h⟩ then 1 else 0) else 0

/-- `Σ_k y_k = S_K`. -/
theorem bitSum_eq_partSum (y : Fin K → Bool) : bitSum y = partSum y K := by
  rw [bitSum, partSum, ← Fin.sum_univ_eq_sum_range]
  simp

/-- `a^{y_k}` as an integer power. -/
theorem bitPow_eq_zpow (a : G) (t : Bool) :
    bitPow a t = a ^ ((if t then 1 else 0 : ℕ) : ℤ) := by
  cases t <;> simp [bitPow]

/-- **Propagation along `J`** (Lemma 3.2): `x_{v_{2k}} = a^{−S_k}`. -/
theorem railProp_midPin (a : G) (y : Fin K → Bool) :
    ∀ k ≤ K, railProp (fun _ => 1) (midPin a y) 1 (2 * k) = a ^ (-(partSum y k : ℤ)) := by
  intro k
  induction k with
  | zero => intro _; simp [railProp, partSum]
  | succ k ih =>
    intro hk
    have h1 : midPin a y (2 * k) = 1 := by
      simp [midPin]
    have h2 : midPin a y (2 * k + 1) = bitPow a (y ⟨k, by omega⟩) := by
      have : (2 * k + 1) / 2 = k := by omega
      simp only [midPin]
      rw [dite_eq_left (by omega)]
      simp [this]
    show (((railProp (fun _ => 1) (midPin a y) 1 (2 * k) * midPin a y (2 * k))⁻¹ * 1) *
      midPin a y (2 * k + 1))⁻¹ * 1 = _
    have hS : partSum y (k + 1) = partSum y k + (if y ⟨k, by omega⟩ then 1 else 0) := by
      rw [partSum, Finset.sum_range_succ, dite_eq_left (show k < K by omega)]
      rfl
    rw [ih (by omega), h1, h2, bitPow_eq_zpow, hS]
    simp only [mul_one, zpow_neg, inv_inv, ← zpow_add]
    push_cast
    rfl

end Lemma32

section Lemma32State

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {K : ℕ}

/-- **The state `w(y)` of Lemma 3.2** on `H_{2K}`: `P = ∂J`, every pin of type II, pins
`ladderPins K a y`. -/
noncomputable def ladderState (K : ℕ) (a : G) (y : Fin K → Bool) :
    Finset (Port (Fintype.card (Bool × Fin (2 * K))) G) :=
  state (ladderW (2 * K)) (railSet (2 * K) false)
    (boundary (ladderW (2 * K)) (railSet (2 * K) false)) (ladderPins K a y) fun _ => .II

omit [Fintype G] [DecidableEq G] in
/-- The middle pins of `ladderPins`, by rung. -/
theorem ladderPins_mid (a : G) (y : Fin K → Bool) :
    (fun k => if h : k < 2 * K then ladderPins K a y (ladderV (2 * K) (.mid ⟨k, h⟩)) else 1) =
      midPin a y := by
  funext k
  by_cases h : k < 2 * K
  · simp [ladderPins, h]
  · simp [midPin, h]

omit [Fintype G] [DecidableEq G] in
/-- The hub pin is `e`. -/
theorem ladderPins_hub (a : G) (y : Fin K → Bool) :
    ladderPins K a y (ladderV (2 * K) .hub) = 1 := by
  simp [ladderPins]

omit [Fintype G] [DecidableEq G] in
/-- **Lemma 3.2, the `J` side:** `J ∧ x` is satisfiable iff `Σ_k y_k ≡ 0 (mod q)`, `q` the order
of `a`. -/
theorem ladder_pinSat_iff [NeZero K] (a : G) (y : Fin K → Bool) :
    PinSat (ladderW (2 * K)) (ladderB (2 * K) a) (railSet (2 * K) false)
      (boundary (ladderW (2 * K)) (railSet (2 * K) false)) (ladderPins K a y) ↔
      orderOf a ∣ bitSum y := by
  rw [pinSat_railSet_iff (hP_ladder false), railRhs_false, ladderPins_mid, ladderPins_hub,
    railSat_iff, railProp_midPin a y K le_rfl, zpow_neg, inv_eq_one, zpow_natCast,
    ← orderOf_dvd_iff_pow_eq_one, bitSum_eq_partSum]

omit [Fintype G] [DecidableEq G] in
/-- **Lemma 3.2, the `Jᶜ` side:** `Jᶜ ∧ x` is satisfiable iff `Σ_k y_k ≡ 1 (mod q)`. -/
theorem ladder_pinSat_compl_iff [NeZero K] (a : G) (y : Fin K → Bool) :
    PinSat (ladderW (2 * K)) (ladderB (2 * K) a) (railSet (2 * K) false)ᶜ
      (boundary (ladderW (2 * K)) (railSet (2 * K) false)) (ladderPins K a y) ↔
      bitSum y ≡ 1 [MOD orderOf a] := by
  rw [compl_railSet, Bool.not_false, pinSat_railSet_iff (hP_ladder true), railRhs_true,
    ladderPins_mid, ladderPins_hub, railSat_iff, railProp_true (NeZero.ne _),
    railProp_midPin a y K le_rfl, mul_eq_one_iff_inv_eq, zpow_neg, inv_inv, zpow_natCast,
    bitSum_eq_partSum]
  conv_lhs => rw [show a ^ partSum y K = a ↔ a ^ partSum y K = a ^ 1 by rw [pow_one]]
  exact pow_eq_pow_iff_modEq

/-- **Lemma 3.2(a).** For `|G| ≥ 2`: `w(y) ∈ A_C` iff `Σ_k y_k ≡ 0 (mod q)`, `q` the order of
`a`. -/
theorem ladderState_mem_arrowA_iff [NeZero K] [Nontrivial G] (a : G) (y : Fin K → Bool) :
    ladderState K a y ∈ arrowA (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)) ↔
      orderOf a ∣ bitSum y :=
  (state_mem_arrowA_iff isPinnedSplit_cut).trans (ladder_pinSat_iff a y)

/-- **Lemma 3.2(b).** For `|G| ≥ 2`: `w(y) ∈ B_C` iff `Σ_k y_k ≡ 1 (mod q)`. -/
theorem ladderState_mem_arrowB_iff [NeZero K] [Nontrivial G] (a : G) (y : Fin K → Bool) :
    ladderState K a y ∈ arrowB (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)) ↔
      bitSum y ≡ 1 [MOD orderOf a] :=
  (state_mem_arrowB_iff isPinnedSplit_cut).trans (ladder_pinSat_compl_iff a y)

/-- `Σ_k y_k ≡ 0 (mod q)` puts `w(y)` in `A_C` (no hypothesis on `G`). -/
theorem ladderState_mem_arrowA [NeZero K] {a : G} {y : Fin K → Bool}
    (h : orderOf a ∣ bitSum y) :
    ladderState K a y ∈ arrowA (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)) :=
  state_mem_arrowA_of_pinSat le_rfl ((ladder_pinSat_iff a y).2 h)

/-- `Σ_k y_k ≡ 1 (mod q)` puts `w(y)` in `B_C` (no hypothesis on `G`). -/
theorem ladderState_mem_arrowB [NeZero K] {a : G} {y : Fin K → Bool}
    (h : bitSum y ≡ 1 [MOD orderOf a]) :
    ladderState K a y ∈ arrowB (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)) := by
  show univ \ ladderState K a y ∈ arrowA _
  rw [ladderState, compl_state]
  exact state_mem_arrowA_of_pinSat boundary_compl.le ((ladder_pinSat_compl_iff a y).2 h)

omit [Fintype G] [DecidableEq G] in
/-- Each pin is constant or `a^{y_k}` for one `k`. -/
theorem ladderPins_cases (a : G) (v : Fin (Fintype.card (LVar (2 * K)))) :
    (∀ y : Fin K → Bool, ladderPins K a y v = 1) ∨
      ∃ k, ∀ y : Fin K → Bool, ladderPins K a y v = bitPow a (y k) := by
  simp only [ladderPins]
  cases (ladderV (2 * K)).symm v with
  | hub => exact Or.inl fun _ => rfl
  | rail s i => exact Or.inl fun _ => rfl
  | mid i =>
    simp only [midPin]
    by_cases h : (i : ℕ) < 2 * K ∧ (i : ℕ) % 2 = 1
    · exact Or.inr ⟨⟨i / 2, by omega⟩, fun y => by rw [dite_eq_left h]⟩
    · exact Or.inl fun y => by rw [dite_eq_right h]

/-- **Lemma 3.2, projection.** `y ↦ w(y)` is a literal projection: the bits enter only through
the cells `e_{u_{2k}, j_{2k}, a} = y_k` and `e_{u_{2k}, j_{2k}, e} = ¬y_k`. -/
theorem isLiteralProjection_ladderState (a : G) :
    IsLiteralProjection (ladderState K a) := by
  intro q
  simp only [ladderState, mem_state]
  cases q with
  | con j =>
    by_cases hj : j ∈ railSet (2 * K) false
    · exact Or.inl fun _ => hj
    · exact Or.inr (Or.inl fun _ => hj)
  | sel j =>
    by_cases hj : j ∈ railSet (2 * K) false
    · exact Or.inl fun _ => hj
    · exact Or.inr (Or.inl fun _ => hj)
  | cell j r h =>
    simp only [StateMem, CellIn, ite_true]
    by_cases hv : ladderW (2 * K) j r ∈ boundary (ladderW (2 * K)) (railSet (2 * K) false)
    · simp only [hv, ite_true]
      by_cases hj : j ∈ railSet (2 * K) false
      · simp only [hj, true_and]
        rcases ladderPins_cases (K := K) a (ladderW (2 * K) j r) with hc | ⟨k, hk⟩
        · by_cases h1 : h = 1
          · exact Or.inl fun y => by rw [hc y, h1]
          · exact Or.inr (Or.inl fun y => by rw [hc y]; exact h1)
        · simp only [hk, bitPow]
          by_cases ha : h = a <;> by_cases h1 : h = 1
          · exact Or.inl fun y => by cases y k <;> simp <;> assumption
          · exact Or.inr (Or.inr ⟨k, Or.inl fun y => by cases y k <;> simp <;> assumption⟩)
          · exact Or.inr (Or.inr ⟨k, Or.inr fun y => by cases y k <;> simp <;> assumption⟩)
          · exact Or.inr (Or.inl fun y => by cases y k <;> simp <;> assumption)
      · exact Or.inr (Or.inl fun _ h' => hj h'.1)
    · simp only [hv, ite_false]
      by_cases hj : j ∈ railSet (2 * K) false
      · exact Or.inl fun _ => hj
      · exact Or.inr (Or.inl fun _ => hj)

/-- **Theorem 3.3, the reduction.** A separator of `(A_C, B_C)` on `(H_{2K}, b^{(a)})`, composed
with `w`, solves the promise problem `Σ y ≡ 0` versus `Σ y ≡ 1 (mod q)` on `K` bits. -/
theorem ladder_promise [NeZero K] {a : G}
    {F : Finset (Port (Fintype.card (Bool × Fin (2 * K))) G) → Bool}
    (hF : IsSeparator F (arrowA (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)))
      (arrowB (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)))) (y : Fin K → Bool) :
    (orderOf a ∣ bitSum y → F (ladderState K a y) = false) ∧
      (bitSum y ≡ 1 [MOD orderOf a] → F (ladderState K a y) = true) :=
  ⟨fun h => hF.1 _ (ladderState_mem_arrowA h), fun h => hF.2 _ (ladderState_mem_arrowB h)⟩

/-- **Theorem 3.3(a), the reduction.** If `a` is an involution, a separator composed with `w`
computes PARITY of `K` bits (the promise is vacuous for `q = 2`). -/
theorem ladder_parity [NeZero K] {a : G} (ha : orderOf a = 2)
    {F : Finset (Port (Fintype.card (Bool × Fin (2 * K))) G) → Bool}
    (hF : IsSeparator F (arrowA (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)))
      (arrowB (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)))) (y : Fin K → Bool) :
    F (ladderState K a y) = decide (bitSum y % 2 = 1) := by
  have hp := ladder_promise hF y
  rw [ha] at hp
  rcases Nat.mod_two_eq_zero_or_one (bitSum y) with h | h
  · rw [hp.1 (Nat.dvd_of_mod_eq_zero h), h]
    rfl
  · rw [hp.2 h, h]
    rfl

end Lemma32State

/-! ## The promise reduction of Theorem 3.3(b) -/

section Promise

/-- `y^{×c}`: `c` copies of `y`, padded with zeros to length `K`. -/
def copies (K c : ℕ) {n' : ℕ} (y : Fin n' → Bool) : Fin K → Bool :=
  fun k => if h : (k : ℕ) < c * n' then
    y ⟨k % n', Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)⟩ else false

/-- The bits of `y` as a function on `ℕ`, `0` beyond the length. -/
def bitNat {n' : ℕ} (y : Fin n' → Bool) (i : ℕ) : ℕ :=
  if h : i < n' then (if y ⟨i, h⟩ then 1 else 0) else 0

/-- `Σ_k y_k` as a sum over `range`. -/
theorem bitSum_eq_sum_bitNat {n' : ℕ} (y : Fin n' → Bool) :
    bitSum y = ∑ i ∈ Finset.range n', bitNat y i := by
  rw [bitSum, ← Fin.sum_univ_eq_sum_range]
  simp [bitNat]

/-- `c` copies have `c` times as many ones. -/
theorem bitSum_copies {K c n' : ℕ} (hK : c * n' ≤ K) (y : Fin n' → Bool) :
    bitSum (copies K c y) = c * bitSum y := by
  have h1 : bitSum (copies K c y) =
      ∑ k ∈ Finset.range K, if k < c * n' then bitNat y (k % n') else 0 := by
    rw [bitSum, ← Fin.sum_univ_eq_sum_range (fun k => if k < c * n' then bitNat y (k % n') else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) < c * n'
    · have hn : k % n' < n' := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk)
      simp [copies, hk, bitNat, hn]
    · simp [copies, hk]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hK
  have h2 : ∑ k ∈ Finset.range K, (if k < c * n' then bitNat y (k % n') else 0) =
      ∑ k ∈ Finset.range (c * n'), bitNat y (k % n') := by
    rw [hd, Finset.sum_range_add]
    rw [Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.1 hk)]
    rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), add_zero]
  have h3 : ∀ c, ∑ k ∈ Finset.range (c * n'), bitNat y (k % n') = c * bitSum y := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul, bitSum_eq_sum_bitNat y]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_comm c n', Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 hk)]
  rw [h1, h2, h3]

/-- **The promise reduction of Theorem 3.3(b).** For `q` prime and a solver of the promise problem
(`false` on `Σ y ≡ 0`, `true` on `Σ y ≡ 1 (mod q)`, any value elsewhere) on `K` bits,
`MOD_q(y) = ∧_{c = 1}^{q − 1} ¬P(y^{×c})` for `y` of length `n′` with `(q − 1)n′ ≤ K`. -/
theorem mod_iff_of_promise {q K n' : ℕ} (hq : q.Prime) (Psol : (Fin K → Bool) → Bool)
    (hP0 : ∀ y, q ∣ bitSum y → Psol y = false) (hP1 : ∀ y, bitSum y ≡ 1 [MOD q] → Psol y = true)
    (hK : (q - 1) * n' ≤ K) (y : Fin n' → Bool) :
    q ∣ bitSum y ↔ ∀ c, 1 ≤ c → c ≤ q - 1 → Psol (copies K c y) = false := by
  have : Fact q.Prime := ⟨hq⟩
  constructor
  · intro hd c _ hc
    have hcK : c * n' ≤ K := (Nat.mul_le_mul_right n' hc).trans hK
    exact hP0 _ (by rw [bitSum_copies hcK]; exact Dvd.dvd.mul_left hd c)
  · intro hall
    by_contra hnd
    have hne : (bitSum y : ZMod q) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff _ _).1 h)
    set c := ((bitSum y : ZMod q)⁻¹).val with hc
    have hc0 : c ≠ 0 := by
      rw [hc, Ne, ZMod.val_eq_zero]
      exact inv_ne_zero hne
    have hcq : c < q := ZMod.val_lt _
    have hcK : c * n' ≤ K := (Nat.mul_le_mul_right n' (by omega)).trans hK
    have h1 : bitSum (copies K c y) ≡ 1 [MOD q] := by
      rw [bitSum_copies hcK, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hc,
        ZMod.natCast_zmod_val, Nat.cast_one, inv_mul_cancel₀ hne]
    have h2 := hP1 _ h1
    rw [hall c (by omega) (by omega)] at h2
    exact Bool.false_ne_true h2

/-- Each bit of `y^{×c}` is the constant `false` or a bit of `y`. -/
theorem copies_subst (K c n' : ℕ) (k : Fin K) :
    (∀ y : Fin n' → Bool, copies K c y k = false) ∨
      ∃ i : Fin n', ∀ y : Fin n' → Bool, copies K c y k = y i := by
  by_cases hk : (k : ℕ) < c * n'
  · exact Or.inr ⟨⟨k % n', Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk)⟩,
      fun y => by simp [copies, hk]⟩
  · exact Or.inl fun y => by simp [copies, hk]

end Promise

section Consequences

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {K : ℕ}

/-- **Theorem 3.3(b), the reduction.** For `q`, the order of `a`, prime and `(q − 1)n′ ≤ K`, a
separator `F` gives `MOD_q(y) = ∧_{c = 1}^{q − 1} ¬F(w(y^{×c}))` on `n′` bits. -/
theorem ladder_mod [NeZero K] {a : G} (hq : (orderOf a).Prime)
    {F : Finset (Port (Fintype.card (Bool × Fin (2 * K))) G) → Bool}
    (hF : IsSeparator F (arrowA (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)))
      (arrowB (curriculum (ladderW (2 * K)) (ladderB (2 * K) a))))
    {n' : ℕ} (hK : (orderOf a - 1) * n' ≤ K) (y : Fin n' → Bool) :
    orderOf a ∣ bitSum y ↔
      ∀ c, 1 ≤ c → c ≤ orderOf a - 1 → F (ladderState K a (copies K c y)) = false :=
  mod_iff_of_promise hq (fun y => F (ladderState K a y)) (fun y h => (ladder_promise hF y).1 h)
    (fun y h => (ladder_promise hF y).2 h) hK y

/-- `y ↦ w(y^{×c})` is a literal projection. -/
theorem isLiteralProjection_ladderState_copies (a : G) (c n' : ℕ) :
    IsLiteralProjection fun y : Fin n' → Bool => ladderState K a (copies K c y) :=
  (isLiteralProjection_ladderState a).comp (copies_subst K c n')

/-- **Theorem 3.3(a), conditional form.** Let `Small` and `SmallK` be classes of Boolean functions
on the ports and on `K` bits, such that composing a `Small` function with a literal projection
gives a `SmallK` function (as for AND/OR circuits with negated inputs of given size and depth).
If no `SmallK` function computes PARITY of `K` bits (Håstad's theorem, taken as a hypothesis),
no `Small` function separates `(A_C, B_C)` on `(H_{2K}, b^{(a)})` for an involution `a`. -/
theorem no_separator_of_parity_bound [NeZero K] {a : G} (ha : orderOf a = 2)
    (Small : (Finset (Port (Fintype.card (Bool × Fin (2 * K))) G) → Bool) → Prop)
    (SmallK : ((Fin K → Bool) → Bool) → Prop)
    (hcomp : ∀ F, Small F →
      ∀ π : (Fin K → Bool) → Finset (Port (Fintype.card (Bool × Fin (2 * K))) G),
      IsLiteralProjection π → SmallK (F ∘ π))
    (hparity : ∀ f, SmallK f → ∃ y, f y ≠ decide (bitSum y % 2 = 1))
    (F : Finset (Port (Fintype.card (Bool × Fin (2 * K))) G) → Bool) (hS : Small F) :
    ¬ IsSeparator F (arrowA (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)))
      (arrowB (curriculum (ladderW (2 * K)) (ladderB (2 * K) a))) := by
  intro hF
  obtain ⟨y, hy⟩ := hparity _ (hcomp F hS _ (isLiteralProjection_ladderState a))
  exact hy (ladder_parity ha hF y)

open Classical in
/-- **Theorem 3.3(b), conditional form.** Same with `q`, the order of `a`, prime, and a class
`SmallMod` on `n′ ≤ K/(q − 1)` bits that receives the AND of `q − 1` negated compositions of a
`Small` function with literal projections (one more level, `q − 1` times the size). If no
`SmallMod` function computes `MOD_q` (Razborov–Smolensky, taken as a hypothesis), no `Small`
function separates. -/
theorem no_separator_of_mod_bound [NeZero K] {a : G} (hq : (orderOf a).Prime) {n' : ℕ}
    (hK : (orderOf a - 1) * n' ≤ K)
    (Small : (Finset (Port (Fintype.card (Bool × Fin (2 * K))) G) → Bool) → Prop)
    (SmallMod : ((Fin n' → Bool) → Bool) → Prop)
    (hcomp : ∀ F : Finset (Port (Fintype.card (Bool × Fin (2 * K))) G) → Bool, Small F →
      ∀ π : ℕ → (Fin n' → Bool) → Finset (Port (Fintype.card (Bool × Fin (2 * K))) G),
      (∀ c, IsLiteralProjection (π c)) →
        SmallMod fun y => decide (∀ c, 1 ≤ c → c ≤ orderOf a - 1 → F (π c y) = false))
    (hmod : ∀ f, SmallMod f → ∃ y, f y ≠ decide (orderOf a ∣ bitSum y))
    (F : Finset (Port (Fintype.card (Bool × Fin (2 * K))) G) → Bool) (hS : Small F) :
    ¬ IsSeparator F (arrowA (curriculum (ladderW (2 * K)) (ladderB (2 * K) a)))
      (arrowB (curriculum (ladderW (2 * K)) (ladderB (2 * K) a))) := by
  intro hF
  obtain ⟨y, hy⟩ := hmod _ (hcomp F hS (fun c y => ladderState K a (copies K c y))
    (fun c => isLiteralProjection_ladderState_copies a c n'))
  exact hy (decide_eq_decide.2 (ladder_mod hq hF hK y).symm)

end Consequences

end PinnedSplit

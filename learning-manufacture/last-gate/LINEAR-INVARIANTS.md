# Rank-r linear invariants of an instance curriculum (rung S2)

**Status: [paper, refereed by a second collaborator]. Theorem 1 (both bounds) and version (ii) of
Theorem 2 are in Lean, with their A₅ corollaries (`lean/WalkInvariant.lean`,
`lean/GadgetCurriculum.lean`, `lean/RankClosure.lean`, `lean/RankBounds.lean`): C_b, Lemmas 1, 2
and 5, Corollary 1, the surjectivity criterion of Lemma 4, the counting lemma, Steps 1a, 1c, 2a,
2c, 5, 6 and 7. Not in Lean: version (i) of Theorem 2 (Steps 1b and 2b), the rank formula of
Lemma 4, Propositions 3 and 6(a), 6(b).** Started on 2026-12-09. The proof
is collaborator V's. Referee R checked every step independently, required the corrections that are
included below, and reconstructed the Fourier version of Steps 1c and 2c. This file is the rung S2
of the ladder of restricted invariant classes in `TOPDOWN.md` §5ter. S1 is subspace invariants
(`lean/LinearInvariant.lean`), S2 is functions of r linear forms, and S3 is zero sets of low-degree
polynomials.

Tags, as in `TOPDOWN.md`:
- **[paper]**: proved on paper.
- **[checked]**: a numerical check run with the scripts of the working notes. Those scripts are not
  in the repository.
- **[Lean]**: proved in Lean, in the module named, under the audit of `lean/Audit.lean`.
- **[recalled]**: a published statement recalled, or read in an abstract only, and not re-checked.
- **[open]**, **[conjecture]**: not proved.

**Nothing here proves NP ⊄ P/poly, and nothing here is a circuit lower bound.** The class studied is
weak (§8).

## 0. Results in brief

Fix a finite group G, a 3-uniform host H of maximum degree Δ, and an **unsatisfiable** right-hand
side b. Let s be its satisfiability width: every set of at most s constraints is satisfiable. Let
r_min(p) be the least r for which the instance curriculum C_b has an invariant that depends on the
state only through r linear forms over F_p.

- **Theorem 1 (F₂).** If Hom(G, F₂) = 0, then ⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ (2 + 3|G|)(s + 1).
- **Theorem 2 (F_p).** Let Hom(G, F_p) = 0 and D′ = max(Δ(|G| − 1), 5). There is no such invariant
  of rank ≤ r if r·(D′ + k_ALM(p, r)) ≤ s (this version is modulo Alon–Linial–Meshulam), nor if
  r·(D′ + ⌈p² r ln p⌉) ≤ s (this version is self-contained).
- **Calibration.**
  - A₅ is perfect, so both theorems apply to it for every p. On hosts where every set of εn
    constraints is satisfiable, r_min(2) = Θ(n) at bounded Δ.
  - For Z₃ over F₃, one linear form suffices (Gauss): r_min(3) = 1.
  - Z₃ over F₂ falls under Theorem 1.
- **Limits.**
  - The version with a single lived state fails at r = 1 once p > (2 + 3|G|)(s + 1).
  - Every lower bound fails once r·log₂ p > 2N.
  - The junta upper bound holds over every field.
- **Reading.** S2 is local s-consistency plus S1. It is a calibrated lower bound for a weak,
  barrier-free class.

## 1. Setting

### 1.1 The instance curriculum C_b

- **The system.** Let G be a finite group with |G| ≥ 2 (for |G| = 1 every b is satisfiable) and H
  a 3-uniform hypergraph with n variables and m constraints.
  - Each constraint j has an injective scope (W(j, 1), W(j, 2), W(j, 3)).
  - Every variable lies in at least one constraint. A variable v has degree d_v, and
    Δ = max_v d_v.
  - For β ∈ G, R_β = {a ∈ G³ : a₁a₂a₃ = β}. A right-hand side b ∈ G^m defines the system
    x_{W(j,1)} x_{W(j,2)} x_{W(j,3)} = b_j.
  - For a set T of constraints, vars(T) is the union of their scopes.
- **Ports.** Each constraint j has a block
  block(j) = {c_j, σ_j} ∪ {e_{v,j,h} : v ∈ j, h ∈ G}, with |block(j)| = 2 + 3|G|.
  The blocks partition [N], so N = (2 + 3|G|)m. Write blocks(T) = ∪_{j∈T} block(j).
- **Lessons.**
  - Var(v, g) = {e_{v,j,h} : j ∋ v, h ≠ g} for g ∈ G. It has d_v(|G| − 1) ≤ D := Δ(|G| − 1)
    ports.
  - Con(j, a) = {c_j, σ_j} ∪ {e_{W(j,r),j,a_r} : r = 1, 2, 3} for a ∈ R_{b_j}. It has 5 ports.

  So every lesson has at most D′ := max(D, 5) ports.

This is the group gadget of `TOPDOWN.md` §4, restricted to one right-hand side.
- Only the selector σ_j = σ_{j,b_j} is kept, and only the lessons Con(j, a) with a ∈ R_{b_j}.
- The hub of the law is dropped: liveness on the selector cube is exact cover of the state minus
  the hub (`a5-killtest/gadget/README.md`).
- The full state [N] is the cube state that encodes b.
- For A₅, 2 + 3|G| = 182 and D = 59Δ.

A lesson meets at most Δ blocks: Var(v, ·) meets the d_v blocks of the constraints through v, and
Con(j, ·) meets only block(j). The lessons that meet blocks(T) are exactly

  𝓛_T := {Var(v, g) : v ∈ vars(T), g ∈ G} ∪ {Con(j, a) : j ∈ T, a ∈ R_{b_j}}.

### 1.2 Invariants and rank-r linear invariants

- **States and steps.** A state is a set w ⊆ [N]. A lived step is w → w ⊔ L with L ∈ C_b and
  L ∩ w = ∅. A_C is the set of packing unions (the lived states).
- **Invariants.** An invariant is a set I of states with ∅ ∈ I and [N] ∉ I that is closed under
  lived steps *from every state of I*, lived or not (`ArrowInvariant.Invariant`).
- **Rank-r linear invariants.** Take a prime p, a linear map u : F_p^N → F_p^r and any set
  S ⊆ F_p^r. Write 1_w ∈ F_p^N for the indicator of w, and put I(u, S) := {w : u(1_w) ∈ S}.
  - An invariant of this form is an *F_p-linear invariant of rank ≤ r*.
  - r_min(p) is the least such r, and ∞ if there is none.
- **Relation to S1.** When S is a subspace, this is rung S1. `lean/LinearInvariant.lean` settles
  it: such an invariant exists iff the F_p cover equations Σ_{L∋q} y_L = 1 (q ∈ [N]) are
  unsolvable, and then r = 1 suffices. Here S is arbitrary.
- **Fourier dimension.** Over F₂, I(u, S) is a Boolean function of r parities of the state. So
  r_min(2) is the least Fourier dimension of an invariant, that is, of the span of the Fourier
  support of its indicator (Kannan–Mossel–Sanyal–Yaroslavtsev [recalled]).
- **What r_min measures.** The table circuit of I(u, S) has size about p^r·N. So the class is small
  while r = O(log N). r_min counts linear measurements, not circuit size.

### 1.3 Satisfiability width

s = s(H, b) := max{t : every set of at most t constraints is satisfiable}.
- s ≥ 1, since one constraint is satisfiable.
- If b is unsatisfiable, some set of exactly s + 1 constraints is unsatisfiable: an
  *unsatisfiable core*.
- If b is satisfiable, s = m and there is no invariant at all (Corollary 1 below). This is why every
  statement assumes b unsatisfiable.
- **The host enters only through s.** Expansion of H is not used anywhere. On latin hosts, a set of
  constraints that peels is satisfiable: repeatedly remove a constraint with a private variable,
  then extend in reverse order (`LatinHost.exists_extend`). On sparse random hosts, every set of at
  most εn constraints peels [recalled, standard expansion], so s ≥ εn.

### 1.4 Exact traces and satisfiability

For x satisfying a set T of constraints, put

  P_T := {Var(v, x_v) : v ∈ vars(T)} ∪ {Con(j, x|_j) : j ∈ T}  and  a_T := ⊔_{L∈P_T} L.

**Lemma 1 (exact traces)** [paper, refereed; Lean: `GadgetCurriculum.satisfiableOn_iff_traceCover`,
`exactCover_packList`, `packUnion_mem_arrowA`, `blocks_subset_packUnion`]. Let T be a set of constraints and B = blocks(T).
- (a) If B is a disjoint union of traces L₁ ∩ B, …, L_k ∩ B of lessons L_i ∈ C_b, then T is
  satisfiable.
- (b) Conversely, if x satisfies T, the lessons of P_T are pairwise disjoint. So a_T is a lived
  state, and a_T ⊇ B.

*Proof.*
- (a) We may assume every trace is nonempty.
  - **One Con lesson per constraint.** For j ∈ T, the port c_j lies only in the lessons Con(j, ·).
    So exactly one Con(j, a^j) is used, with a^j ∈ R_{b_j}.
  - **At least one Var lesson per variable.** Let v ∈ vars(T) sit at position r of some j ∈ T. The
    cells e_{v,j,h} with h ≠ a^j_r are at least |G| − 1 ≥ 1 in number. Only the lessons Con(j, ·)
    among the Con lessons contain cells of block(j), and the one used, Con(j, a^j), holds only
    e_{v,j,a^j_r}. So these cells need traces of lessons Var(v, ·).
  - **At most one.** Two distinct traces Var(v, g) ∩ B and Var(v, g′) ∩ B overlap. If |G| ≥ 3, both
    contain e_{v,j,h} for h ∉ {g, g′}. If |G| = 2, together they hold both cells of v in block(j),
    which meets the trace of Con(j, a^j).
  - **Consistency.** So there is exactly one Var(v, g_v). It misses e_{v,j,g_v}, which must then
    lie in Con(j, a^j), so a^j_r = g_v. Hence x_v := g_v satisfies every constraint of T.
- (b) The lessons of P_T are pairwise disjoint.
  - Distinct Var lessons hold cells of distinct variables.
  - Distinct Con lessons lie in distinct blocks.
  - Con(j, x|_j) holds e_{v,j,x_v}, which Var(v, x_v) excludes.

  They cover B. The ports c_j and σ_j lie in Con(j, x|_j). The cell e_{v,j,h} lies in Con(j, x|_j)
  if h = x_v, and in Var(v, x_v) otherwise. ∎

**Corollary 1.** Take T to be all constraints. Then the exact covers of [N] by C_b correspond to
the solutions of b. So C_b has an invariant iff b is unsatisfiable (`ArrowInvariant.exists_invariant_iff`).
[Lean: `GadgetCurriculum.satisfiable_iff_exists_exactCover`, `exists_invariant_iff_not_satisfiable`;
the bijection, which needs |G| ≥ 2 and every variable in a constraint, is `exactCover_iff_packLabels`.]

## 2. The walk characterisation

Fix u. Let Reach(u) ⊆ F_p^r be the least set with the following two properties.
- 0 ∈ Reach(u).
- Let ζ ∈ Reach(u) and L ∈ C_b. If some state w with u(1_w) = ζ satisfies w ∩ L = ∅, then
  ζ + u(1_L) ∈ Reach(u).

**Lemma 2 (walk characterisation)** [paper, refereed; Lean]. Some S makes I(u, S) an invariant iff
u(1_[N]) ∉ Reach(u). Then I(u, Reach(u)) is the least such invariant.

Lean: `WalkInvariant.exists_invariant_preimage_iff`, `invariant_preimage_reach_iff` and
`reach_subset_of_invariant`, for any feature map f : Finset α → β in place of w ↦ u(1_w). The walk
closure `Reach c f` steps from f(w) to f(w ∪ L) for any state w of the current fibre with L disjoint
from w; for linear f this is the step ζ → ζ + u(1_L) above. `exists_invariant_saturated_iff` states
the same for invariants that are unions of fibres of f.

*Proof.*
- (⇒) Let I(u, S) be an invariant. Then 0 = u(1_∅) ∈ S. Suppose ζ ∈ S and w with u(1_w) = ζ avoids
  L. Then w ∈ I(u, S), so w ⊔ L ∈ I(u, S), so ζ + u(1_L) ∈ S. By induction Reach(u) ⊆ S, and
  u(1_[N]) ∉ S.
- (⇐) Take S := Reach(u). Then ∅ is in it. If w is in it and L avoids w, then w itself witnesses
  the step, so u(1_{w⊔L}) = u(1_w) + u(1_L) ∈ Reach(u). ∎

**Remark (teleportation).** The witness w need not be lived, because an invariant must be closed at
every one of its states. Between two steps, a walk may therefore jump to any state of the current
fibre.
- This makes the walk condition weaker than the single-lived-state condition
  u(1_[N]) ∈ u(A_C). The latter is the fibre lemma (`LinearInvariant.not_invariant_of_mem_image`).
- Step 6 uses the jumps.
- §7(a) shows that the gap between the two conditions is real.

**Remark (without the guard).** Drop the guard L ∩ w = ∅, so that every step is allowed.
- Then Reach(u) is the additive monoid generated by the vectors u(1_L). In the finite group F_p^r
  this monoid is the F_p-span.
- So an invariant exists iff u(1_[N]) ∉ span{u(1_L)}. That is rung S1.
- W's "rich fibres" remark is the same statement: if every step is realisable in its fibre, the
  least u-measurable invariant is u⁻¹(span{u(1_L)}).
- Lean: `WalkInvariant.reach_eq_span_zmod` (over ZMod n with every step realisable, Reach(u) is
  the span of the u(1_L)), `exists_invariant_preimage_iff_zmod`, and `not_invariant_preimage_zmod`
  (over ZMod p with solvable cover equations, no I(u, S) is an invariant, whatever S). Over GF(p^k)
  with k > 1 the additive monoid is only the F_p-span, so the general-field form
  `not_invariant_preimage_of_coverEq` keeps that inclusion as a hypothesis.

So everything S2 adds to S1 comes from the guard (§6).

## 3. Theorems

**Theorem 1 (F₂)** [paper, refereed; Lean: both bounds, `GadgetCurriculum.rMin_two_bounds`, and for A₅
`rMin_two_bounds_alternatingGroup_five` (⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ 182(s + 1)); lower bound alone:
`div_add_one_le_of_invariant`, `not_invariant_preimage_of_rank`]. In Lean r_min is `rMin`, an
infimum, so it reads 0 when no invariant exists; the bounds are stated with an unsatisfiable core,
which gives an invariant.
In Lean, Δ is any bound on the number of constraints through a variable, scopes need not be
injective, b need not be unsatisfiable (if it is satisfiable there is no invariant at all), and the
bound reads Δ·rank(u) ≤ s ⇒ no invariant I(u, S); `div_add_one_le_of_invariant` is the form
⌊s/Δ⌋ + 1 ≤ r for u valued in F₂^r.
- **Hypotheses.**
  - G is a finite group with Hom(G, F₂) = 0, that is, with no subgroup of index 2. Examples: A₅,
    A₄, Z₃, every group of odd order.
  - H is 3-uniform with injective scopes and maximum degree Δ.
  - b is unsatisfiable, with satisfiability width s.
- **Conclusion.**

    ⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ (2 + 3|G|)(s + 1).

- **Reformulation.** Every invariant of C_b has Fourier dimension > s/Δ. Some invariant is a junta
  on (2 + 3|G|)(s + 1) ports.
- **Tightness.** The upper bound holds over every field (Step 7). The two bounds differ by a factor
  of about Δ(2 + 3|G|), which is 728 for A₅ at Δ = 4.

*Consequences.*
- **A₅, any p.** Hom(A₅, F_p) = 0 for every p, since A₅ is perfect. On a host with s ≥ εn (for
  example, one where every set of at most εn constraints peels), r_min(2) ≥ ⌊εn/Δ⌋ + 1. Also
  r_min(2) ≤ 182(s + 1) ≤ 182m. So r_min(2) = Θ(n) at bounded Δ.
- **Z₃.** Over F₃, r_min(3) = 1 for every unsatisfiable b (Proposition 3, the Gauss functional).
  Over F₂, Theorem 1 applies, since Hom(Z₃, F₂) = 0.
- **What the rung separates.** It separates the pairs (G, p) by Hom(G, F_p), not the groups as
  such. A₅ has no good field.

**Proposition 3 (abelian functional; calibration)** [paper, refereed].
- **Hypothesis.** Let χ ∈ Hom(G, F_p). Suppose the linear system
  X_{W(j,1)} + X_{W(j,2)} + X_{W(j,3)} = χ(b_j) over F_p (unknowns X_v ∈ F_p) has no solution.
- **The form.** Then some α ∈ F_p^m has Σ_{j∋v} α_j = 0 for every v and Σ_j α_j χ(b_j) ≠ 0. Define
  the linear form λ by λ(c_j) = −α_j χ(b_j), λ(σ_j) = 0 and λ(e_{v,j,h}) = α_j χ(h).
- **Conclusion.** λ vanishes on every lesson and λ(1_[N]) ≠ 0. So {w : λ(1_w) = 0} is a rank-1
  invariant (`LinearInvariant.invariant_linInv_iff`).
- **Instances.**
  - The Gauss functional: Z₃, p = 3, χ = id. An unsatisfiable Z₃ instance is its own
    abelianisation.
  - The sign functional: S₃, p = 2.
  - The abelianisation functional: A₄ → A₄/V₄ ≅ Z₃, p = 3.

*Proof.*
- α exists by the Fredholm alternative.
- Con(j, a) has weight −α_j χ(b_j) + α_j χ(a₁a₂a₃) = 0.
- Var(v, g) has weight (Σ_{h≠g} χ(h))·Σ_{j∋v} α_j = 0.
- λ(1_[N]) = −Σ_j α_j χ(b_j) + (Σ_h χ(h))·3Σ_j α_j, and 3Σ_j α_j = Σ_v Σ_{j∋v} α_j = 0. ∎

**Theorem 2 (F_p)** [paper, refereed; version (i) modulo ALM; Lean: version (ii) only, for every prime p,
`GadgetCurriculum.not_invariant_preimage_fourier` and `rMin_fourier_bounds`, with the A₅ forms
`not_invariant_preimage_fourier_alternatingGroup_five` and `rMin_fourier_bounds_alternatingGroup_five`].
In Lean the counting lemma asks m ≥ p²d ln p / 2 in place of (2/π²)p²d ln p (via
cos(π/p) ≤ 1 − 2/p²); M = ⌈p²r ln p⌉ satisfies both, so the theorem is not weakened. The bound
D′ = max(Δ(|G| − 1), 5) uses injective scopes, as in the paper; the rank form
`not_invariant_preimage_of_fourier` takes any bound D on lesson sizes and needs no injectivity.
- **Hypotheses.** p is a prime with Hom(G, F_p) = 0 (for A₅, every p; for Z₃, every p ≠ 3). H, b,
  s and Δ are as in Theorem 1. D = Δ(|G| − 1) and D′ = max(D, 5).
- **Conclusions.**
  - (i) [modulo ALM] If r·(D′ + k_ALM(p, r)) ≤ s, then C_b has no F_p-linear invariant of rank ≤ r.
  - (ii) [self-contained] If r·(D′ + ⌈p² r ln p⌉) ≤ s, then C_b has no F_p-linear invariant of
    rank ≤ r.

**The constant k_ALM.** Let k(p, d) be the least k such that the multiset union of any k bases of
F_p^d is an additive basis, that is, every vector is the sum of a sub-multiset. Put
k_ALM(p, r) := max_{d≤r} k(p, d).
- **Lower bound.** k(p, d) ≥ p − 1, since k copies of the standard basis reach only the vectors
  with coordinates in {0, …, k}.
- **d = 1.** k(p, 1) = p − 1: by Cauchy–Davenport, k nonzero elements of F_p have at least
  min(p, k + 1) subset sums.
- **Upper bound.** Alon–Linial–Meshulam show that the union of any c(p)·log d bases is an additive
  basis, with c(p) = O(p) [recalled: abstract only; the constant was not re-read]. So
  k_ALM(p, r) ≤ O(p log r) + p − 1.
- **Under JLPT.** The additive basis conjecture of Jaeger–Linial–Payan–Tarsi [open] would give
  k_ALM(p, r) ≤ c(p), and (i) would read r·(D′ + c(p)) ≤ s.

Why D′ and not D: a lesson Con(j, a) has 5 ports, which exceeds D when D < 5 (for example G = Z₂,
p odd, Δ ≤ 4).

*Consequences.* Fix p, G and Δ.
- [paper, added at write-up, not refereed; Lean, as stated: `GadgetCurriculum.rMin_fourier_bounds`,
  `min_add_one_le_of_invariant_fourier`] Version (ii) gives r_min(p) ≥ min(⌊s/(2D′ + 2)⌋, ⌊√(s/(2p² ln p))⌋) + 1. Indeed
  r(D′ + ⌈p² r ln p⌉) ≤ r(D′ + 1) + p² r² ln p.
- Version (i) gives r_min(p) = Ω(s/log s).
- Under the JLPT conjecture, r_min(p) = Ω(s), as over F₂.
- For A₅ on hosts with s ≥ εn: Ω(√n) self-contained, Ω(n/log n) modulo ALM, and Θ(n) over F₂.

For p = 2, Theorem 1 is stronger than Theorem 2, and the proof below uses Step 1a there.

## 4. Proof

**Notation.** Fix u : F_p^N → F_p^r and write u_q := u(e_q), so that u(1_w) = Σ_{q∈w} u_q. For a
port set X, write:
- U(X) := span{u_q : q ∈ X};
- ρ(X) := dim U(X);
- Sums(X) := {u(1_w) : w ⊆ X}, the subset sums.

Over F₂, Sums(X) = U(X). Over F_p with p odd, Sums(X) ⊆ U(X) is in general not a subspace. By Lemma 2
it suffices to show u(1_[N]) ∈ Reach(u).

**Plan.**
- Steps 1–2 find a small set Z of ports, the closure, outside of which every lesson leaves the
  fibre rich.
- Steps 3–5 follow an honest packing on the few constraints that meet Z.
- Step 6 walks to the target.

### Step 1: closure

Build Z ⊆ [N] and put out := [N] ∖ Z, U_out := U(out) and T₀ := {j : block(j) ∩ Z ≠ ∅}. The
construction depends on the version.

**1a (p = 2, greedy).**
- Start with Z := ∅.
- While some lesson L with L ∩ Z = ∅ has ρ(out ∖ L) < ρ(out), put Z := Z ∪ L.
- Each round lowers ρ(out) by at least 1, and ρ([N]) ≤ r, so there are at most r rounds.
- Each added lesson meets at most Δ blocks, so |T₀| ≤ Δr.
- Lean: `GadgetCurriculum.GreedyRun`, `GreedyRun.add_rho_le` (k rounds lower ρ(out) by k, over any
  ZMod p), `GreedyRun.card_image_le`, `card_touched_ports_le`, `exists_greedyRun_stopped`. The bounds
  hold for every run, whatever the order of the lessons.

**1b (p odd, Edmonds closure, for (i)).**
- Let k := D′ + k_ALM(p, r).
- **Base packing** (Edmonds; Nash-Williams [classical, recalled]): the vectors {u_q : q ∈ E} contain
  k pairwise disjoint bases of U(E) iff |E ∖ F| ≥ k(ρ(E) − ρ(F)) for every F ⊆ E.
- Start with Z := ∅. While some F ⊆ out violates the condition, put Z := Z ∪ (out ∖ F), so that
  out becomes F.
- Each round adds fewer than kδ ports, where δ = ρ(out) − ρ(F) ≥ 1 is the rank drop. The total
  rank drop is at most r, so |Z| ≤ kr.
- At the end, out contains k bases of U_out that are pairwise disjoint as port sets.
- Each port lies in one block, so |T₀| ≤ |Z| ≤ kr.

**1c (p odd, Fourier closure, for (ii)).**
- Let M := ⌈p² r ln p⌉. For a nonzero linear form ξ on F_p^r and a port set X, let
  n_ξ(X) := #{q ∈ X : ξ(u_q) ≠ 0}.
- Start with Z := ∅. While some ξ has 0 < n_ξ(out) < D′ + M, add those n_ξ(out) ports to Z.
- After the round, ξ vanishes on the new U_out; before the round, it did not. So dim U_out drops by
  at least 1 in each round, and there are at most r rounds.
- So |T₀| ≤ |Z| ≤ r(D′ + M − 1).
- Lean: `GadgetCurriculum.FourierRun`, `FourierRun.add_rho_le`, `FourierRun.card_le`,
  `exists_fourierRun_stopped`. Only ρ(univ)·(D′ + M − 1) ≤ s is used; Step 3's strict "< s" can be
  "≤ s".

### Step 2: realisability

The closure gives the following property:

  (R) for every lesson L with L ∩ Z = ∅: Sums(out ∖ L) ⊇ U_out.

**2a (p = 2).** Every L that avoids Z has U(out ∖ L) = U_out, by inclusion and equal dimension
(Step 1a stopped). Over F₂, Sums = U. [Lean: `spanFeat_eq_of_stopped`, `mem_spanFeat_two_iff`,
`sumsCover_of_stopped`.]

**2b (ALM).**
- A lesson L that avoids Z has at most D′ ports, so it meets at most D′ of the k bases.
- So at least k_ALM(p, r) of the bases lie in out ∖ L. They are bases of U_out ≅ F_p^d with d ≤ r.
- By ALM, every vector of U_out is the sum of a sub-multiset of their union.
- The bases are disjoint sets of ports, so a sub-multiset is a set of ports w ⊆ out ∖ L.

**2c (Fourier).**
- At the end of Step 1c, every ξ that is nonzero on U_out has n_ξ(out) ≥ D′ + M.
- So n_ξ(out ∖ L) ≥ M for every lesson L.
- Every linear form on U_out extends to F_p^r. So (R) follows from the counting lemma, applied to
  U = U_out, the vectors u_q (q ∈ out ∖ L) and m = M ≥ (2/π²)p² d ln p.

**Counting lemma** [paper; R's reconstruction, refereed; Lean: `GadgetCurriculum.counting_lemma`, with
m ≥ p²d ln p / 2, and `sumsCover_of_fourierStopped` for (R)]. Let U be an F_p-space of dimension d and
v₁, …, v_n ∈ U. Suppose every nonzero linear form on U is nonzero on at least m of the v_i, where
m ≥ (2/π²)p² d ln p (for p = 2, m ≥ 1 suffices). Then every t ∈ U is a subset sum of the v_i.

*Proof.* Let ω = e^{2πi/p}.
- **Character sum.** By orthogonality of characters,

    #{ε ∈ {0, 1}^n : Σ_i ε_i v_i = t} = p^{−d} Σ_ξ ω^{−ξ(t)} Π_i (1 + ω^{ξ(v_i)}),

  where ξ runs over the linear forms on U. The term ξ = 0 is 2^n.
- **Nonzero ξ.** |1 + ω^a| = 2|cos(πa/p)|. This is 2 for a ≡ 0 and at most 2cos(π/p) otherwise. So
  the term of ξ has modulus at most 2^n cos(π/p)^m, and the count is at least
  2^n p^{−d}(1 − (p^d − 1)cos(π/p)^m).
- **Positivity.** For p = 2, cos(π/2) = 0. For p odd:
  - ln cos x ≤ −x²/2 on [0, π/2), since the derivative of the difference is x − tan x ≤ 0;
  - π/p ≤ π/3;
  - so cos(π/p)^m ≤ exp(−π²m/(2p²)) ≤ p^{−d}.

  Either way the count is positive. ∎

### Step 3: local satisfiability

In every version, the hypothesis gives |T₀| ≤ s:
- Δr ≤ s for Theorem 1;
- kr ≤ s for (i);
- r(D′ + M − 1) < s for (ii).

So T₀ is satisfiable. Fix x on vars(T₀) satisfying T₀, and put P := P_{T₀} and a := a_{T₀}. By
Lemma 1(b), a is a lived state and a ⊇ blocks(T₀) ⊇ Z.

### Step 4: local integrality

**Lemma 4 (marginals)** [paper; the rank and the surjectivity criterion are refereed, the description of the image by the χ-conditions was added at write-up and is not refereed; ranks checked; Lean: the surjectivity criterion only, `GadgetCurriculum.exists_marginal_iff`, over any
field K, with Hom(G, K) = 0 stated as `NoHom G K`]. For β ∈ G, consider the marginal map

  M_β : F_p^{R_β} → (F_p^G)³,  y ↦ (m₁, m₂, m₃),  m_r(h) = Σ_{a∈R_β, a_r=h} y_a.

- It has rank 3|G| − 2 − dim Hom(G, F_p).
- Its image is the set of triples that satisfy two conditions:
  - equal totals, Σ_h m₁(h) = Σ_h m₂(h) = Σ_h m₃(h) =: t;
  - Σ_r ⟨χ, m_r⟩ = χ(β)·t for every χ ∈ Hom(G, F_p).
- In particular, M_β maps onto the equal-totals subspace iff Hom(G, F_p) = 0.

*Proof.*
- **The dual.** The image is the annihilator of ker M_β^T, and
  ker M_β^T = {(φ₁, φ₂, φ₃) : φ₁(a₁) + φ₂(a₂) + φ₃(a₃) = 0 for all a ∈ R_β}.
- **Pexider argument.**
  - Write a = (x, y, (xy)⁻¹β) and ψ(z) := φ₃(z⁻¹β). The condition becomes
    φ₁(x) + φ₂(y) + ψ(xy) = 0 for all x, y ∈ G.
  - Setting y = e, then x = e, gives φ₁(x) = −φ₂(e) − ψ(x) and φ₂(y) = −φ₁(e) − ψ(y). So
    ψ(xy) = ψ(x) + ψ(y) + φ₁(e) + φ₂(e).
  - At x = y = e this gives φ₁(e) + φ₂(e) = −ψ(e). So χ := ψ(e) − ψ is a homomorphism G → F_p.
- **The kernel.** Unwinding gives
  ker M_β^T = {(χ + α, χ + γ, χ − χ(β) − α − γ) : χ ∈ Hom(G, F_p), α, γ ∈ F_p}.
  - The constants α and γ are constant functions on G.
  - Every such triple lies in the kernel, since χ(a₁) + χ(a₂) + χ(a₃) = χ(β).
  - The parametrisation is injective: α = φ₁(e), γ = φ₂(e), χ = φ₁ − α.
- **Rank and image.**
  - The kernel of M_β^T has dimension dim Hom(G, F_p) + 2.
  - The elements with χ = 0 annihilate exactly the equal-totals triples.
  - The elements with α = γ = 0 give the conditions in χ. ∎

**Lemma 5 (local integrality)** [paper, refereed; Lean: `GadgetCurriculum.local_integrality`, over any
field K with `NoHom G K`]. Assume Hom(G, F_p) = 0. Let T be any set of
constraints and x an assignment of vars(T) that satisfies T. Then the F_p cover equations
Σ_{L∋q} y_L = 1 (q ∈ [N]) have a solution y : C_b → F_p that equals the indicator of P_T on 𝓛_T.

*Proof.*
- **Variables.** For each variable v, choose β^v ∈ F_p^G with Σ_g β^v(g) = 1: β^v := δ_{x_v} if
  v ∈ vars(T), and β^v := δ_e otherwise (any total-1 vector works). Put y_{Var(v,g)} := β^v(g).
- **Constraints.** For each constraint j with scope (v₁, v₂, v₃), choose y_{Con(j,·)} ∈ F_p^{R_{b_j}}
  with marginals (β^{v₁}, β^{v₂}, β^{v₃}).
  - For j ∈ T, take the point mass at x|_j, which lies in R_{b_j}.
  - For j ∉ T, the marginals exist by Lemma 4, since all three totals are 1. This includes boundary
    constraints, with some variables in vars(T).
- **Port equations.**
  - The ports c_j and σ_j lie exactly in the lessons Con(j, ·), with total 1.
  - Let v = W(j, r). The cell e_{v,j,h} lies in Var(v, g) for g ≠ h, and in Con(j, a) for a_r = h.
    Its sum is Σ_{g≠h} β^v(g) + β^v(h) = 1.
- **On 𝓛_T.** y is δ_{x_v} on Var(v, ·) for v ∈ vars(T), and the point mass at x|_j on Con(j, ·)
  for j ∈ T. That is the indicator of P_T. ∎

Remarks on Lemma 5.
- **Where Hom(G, F_p) = 0 is used.** Here, and nowhere else.
- **What it adds.** For T = ∅ the lemma only says that the F_p cover equations are solvable (S1
  fails). The point is that the solution can be made integral, a genuine packing, on every lesson
  that meets blocks(T).
- **No condition on T.** T need not be closed in any sense.
- **An omitted closure.** An earlier version also closed T₀ under expansion of H. That step is
  correct but unused, since only s enters.

### Step 5: phase condition

Apply Lemma 5 with T = T₀. Then 1_[N] = Σ_L y_L 1_L over F_p. On 𝓛_{T₀}, y is the indicator of P,
whose lessons are pairwise disjoint with union a (Lemma 1(b)). So

  (Φ)  u(1_{[N]∖a}) = Σ_{L∉𝓛_{T₀}} y_L u(1_L),

and every lesson L ∉ 𝓛_{T₀} avoids blocks(T₀) ⊇ Z.

Lean: `GadgetCurriculum.phaseEq_packUnion`. The phase condition `PhaseEq` says that the cover
equations of [N] ∖ a have a solution supported on lessons disjoint from Z. These lessons avoid
blocks(T₀) but may meet a outside it. The stronger form "cover equations of [N] ∖ a by lessons
inside [N] ∖ a" is false in general: `GadgetCurriculum.not_coverEq_compl_packUnion` (a constraint
outside T₀ whose variables all lie in vars(T₀) and which a violates), with an explicit instance
`exists_not_coverEq_compl_packUnion` for every nontrivial G.

### Step 6: walk with teleportation

**Phase 1 (lived).** a is a packing union. Adding its lessons one at a time from ∅ is a sequence of
lived steps, each allowed with the current state as witness. So u(1_a) ∈ Reach(u).

**Phase 2 (teleported).**
- **The steps.** List the lessons L ∉ 𝓛_{T₀}, each repeated y_L times with y_L read in
  {0, …, p − 1}. Call the list L₁, …, L_K. Put ζ₀ := u(1_a) and ζ_t := ζ_{t−1} + u(1_{L_t}).
- **The end.** By (Φ), ζ_K = u(1_a) + u(1_{[N]∖a}) = u(1_[N]).
- **Each step is allowed.**
  - Since Z ⊆ a, ζ_{t−1} − u(1_Z) = u(1_{a∖Z}) + Σ_{i<t} u(1_{L_i}).
  - This lies in U_out, because a ∖ Z ⊆ out and every L_i ⊆ out.
  - By (R) applied to L_t, which avoids Z, some w_out ⊆ out ∖ L_t has
    u(1_{w_out}) = ζ_{t−1} − u(1_Z).
  - The state w := Z ⊔ w_out has u(1_w) = ζ_{t−1}. It avoids L_t, since L_t ∩ Z = ∅ and
    w_out ∩ L_t = ∅.
  - So ζ_t ∈ Reach(u).
- **The witnesses are not lived.** In general w is not lived. Lemma 2 allows this (teleportation).

Lean, Step 6: `GadgetCurriculum.not_invariant_preimage_frozen_phase_zmod`. Hypotheses: a packing
union a ⊇ Z (Phase 1), every frozen step realisable (`RealisableFrozen`), and the phase condition
`PhaseEq` of Step 5. (R) gives realisability: `realisableFrozen_of_sumsCover`, where (R) is
`SumsCover`. On C_b: `not_invariant_preimage_of_width`: if Hom(G, F_p) = 0, every set of at most s
constraints is satisfiable, |T₀(Z)| ≤ s and Z satisfies (R), then no I(u, S) is an invariant. An
earlier version of this note stated Step 6 with cover equations of [N] ∖ a by lessons inside
[N] ∖ a (`WalkInvariant.not_invariant_preimage_frozen_zmod`). That theorem is correct, but Step 5
does not supply its hypothesis (see Step 5).

So u(1_[N]) ∈ Reach(u), and by Lemma 2 no S makes I(u, S) an invariant. With Step 1a this proves
the lower bound of Theorem 1, and with Steps 1b and 1c the two versions of Theorem 2. ∎

### Step 7: the upper bound (junta)

[paper, refereed; Lean: `GadgetCurriculum.invariant_junta`, `exists_invariant_preimage_of_not_satisfiableOn`
(for every unsatisfiable T, not only a core, over every semiring with 0 ≠ 1), `exists_core`, `card_blocks`]
- **The set.** Let T be an unsatisfiable core of s + 1 constraints and B := blocks(T), so that
  |B| = (2 + 3|G|)(s + 1). Put

    I_T := {w : w ∩ B is a disjoint union of traces L ∩ B, L ∈ C_b}.

- **Invariance.**
  - ∅ ∈ I_T, as the empty union.
  - If w ∈ I_T and L avoids w, then (w ⊔ L) ∩ B = (w ∩ B) ⊔ (L ∩ B) is again such a union.
  - [N] ∉ I_T by Lemma 1(a).
- **Rank.** I_T depends only on the |B| coordinates of 1_w on B. So it is I(u, S) for u the
  restriction to B, which has rank |B|, over every field. ∎
- **Formulas.** ¬I_T is also a separator that reads only blocks(T), so the formula bound
  L_sep ≥ s_sat + 1 of `FORMULA-RUNGS.md` §2 cannot be improved by counting blocks.

## 5. Where the proof breaks: Z₃/F₃, S₃/F₂, A₄/F₃

**Where p and G enter.**
- Apart from Lemma 5, the proof sees p only through the realisability property (R) of Steps 1–2.
- It sees the group only through s and the lesson-size bound D′.
- Hom(G, F_p) = 0 is used once, in Lemma 5, through Lemma 4.

**What Lemma 5 needs when Hom(G, F_p) ≠ 0** [paper, added at write-up, not refereed].
- By Lemma 4, the image of the marginal map then has the extra conditions
  Σ_r ⟨χ, m_r⟩ = χ(b_j)·t.
- With the total-1 vectors β^v of Lemma 5, these conditions say that X_v := ⟨χ, β^v⟩ solves
  X_{W(j,1)} + X_{W(j,2)} + X_{W(j,3)} = χ(b_j) at every constraint outside T.
- The values ⟨χ, β^v⟩ can be prescribed freely for v ∉ vars(T). So the construction goes through
  iff this abelianised system has a solution over F_p that extends X_v = χ(x_v) on vars(T).
- At T = ∅, this is the solvability of the abelianised system mod p.

**The three controls.**
- **Z₃ over F₃.** An unsatisfiable Z₃ instance is its own abelianisation (χ = id), so the
  construction fails already at T = ∅, before the closure plays any role. Proposition 3 then gives
  the rank-1 Gauss invariant, so no proof could succeed there. This one fails exactly at the
  integrality step.
- **S₃ over F₂.** The same happens with the sign χ when the sign system is unsolvable.
- **A₄ over F₃.** The same happens with A₄ → Z₃ when the abelianised system is unsolvable.

R's controls (§9) confirm this. In these cases, exact search finds Reach(u) = {0} for the abelian
functional. The proof, run as an algorithm, stops at Lemma 5 with an infeasible marginal system,
with Z = T₀ = ∅.

**Not covered.** When Hom(G, F_p) ≠ 0 but the abelianised system is solvable (for example, S₃ over
F₂ with a sign-satisfiable b), the theorems claim nothing.

## 6. Where the disjointness guard is used

- **Realisability.** Each phase-2 step needs a state of the current fibre that avoids the next
  lesson.
  - The closure Z buys this.
  - Outside Z, removing any lesson leaves the fibre rich. Over F₂ this is rank; over F_p it is k
    disjoint bases or Fourier mass.
- **Local satisfiability.**
  - On Z nothing is rich. So the walk freezes Z inside an honest packing a ⊇ blocks(T₀).
  - The lessons that meet Z enter only through that packing; Lemma 5 makes the cover solution
    integral there.
  - An honest packing of blocks(T₀) exists iff T₀ is satisfiable (Lemma 1).
  - This is the only place where s enters, and the only reason the host's expansion could matter.
- **Without the guard.** Reach(u) is span{u(1_L)} (§2), and S2 collapses to S1: Lemma 5 with T = ∅
  would suffice.

## 7. Limits

**Proposition 6** [paper, refereed].

**(a) The single-lived-state version fails for large p.**
- **The form.** Let T be an unsatisfiable set of constraints, B = blocks(T), and p a prime with
  p > |B| = (2 + 3|G|)|T|. The rank-1 form λ(1_w) := |w ∩ B| mod p satisfies
  λ(1_[N]) ∉ λ(A_C).
- **Proof.**
  - Both |a ∩ B| and |B| lie in [0, |B|], and p > |B|. So for a lived a, λ(1_a) = λ(1_[N]) forces
    a ⊇ B.
  - The lessons of a packing of a then cut B into disjoint traces.
  - So T would be satisfiable by Lemma 1(a), a contradiction.
- **Consequence.** The fibre-lemma route (find a lived a with u(1_a) = u(1_[N])) fails at r = 1 as
  soon as p > (2 + 3|G|)(s + 1). For A₅ the threshold is 182(s + 1).
- **The walk still reaches the target.**
  - Choose one Var(v, g_v) for each v ∈ vars(T) and one Con(j, a^j) for each j ∈ T, not
    necessarily consistent. Their traces on B have total size 5|T| + 3|T|(|G| − 1) = |B|.
  - Add them one at a time. Before a step with lesson L at value ζ, the partial sum after the step
    is at most |B|, so ζ ≤ |B ∖ L|. Teleport to any w ⊆ B ∖ L of size ζ.
  - The walk ends at |B| = λ(1_[N]). So no invariant has the form I(λ, S).
- So the walk version is strictly weaker than the single-lived-state version, and the
  teleportation of §2 is needed.

**(b) The walk version fails once r·log₂ p > 2N.**
- **A random sketch.** Take u : F_p^N → F_p^r linear and uniformly random. For states w ≠ w′,
  P[u(1_w) = u(1_{w′})] = p^{−r}.
- **Injectivity.** There are fewer than 2^{2N−1} pairs. When p^r > 4^N, a union bound makes u
  injective on states with probability > 1/2.
- **The invariant.** Then every fibre is one state, so Reach(u) = u(A_C) ∌ u(1_[N]). The set
  A_C = I(u, u(A_C)) is then a rank-r invariant.
- **Consequence.** r_min(p) ≤ ⌊2N/log₂ p⌋ + 1 for every G, H and unsatisfiable b. The table of S has
  p^r > 4^N entries: this bounds the rank, not the size.

**(c) The junta.** r_min(p) ≤ (2 + 3|G|)(s + 1) for every p (Step 7).

**Summary of the limits.**
- For fixed p, G and Δ, Theorem 1 is tight up to a constant factor. Theorem 2 is tight up to a
  factor O(log s) modulo ALM, and up to a factor O(√s) in its self-contained version.
- In terms of r·log p, the threshold lies between the bounds of Theorem 2 and 2N.
- [conjecture, V]: no invariant exists whenever r·log p ≤ c·s.

## 8. Reading

- **S2 is local s-consistency plus S1.** The proof uses exactly two facts about the instance.
  - Every set of at most s constraints is satisfiable: local consistency (Step 3).
  - The F_p cover equations are solvable in the localised form of Lemma 5. This is the S1
    obstruction, Hom(G, F_p) = 0.

  So against C_b, functions of r ≤ s/Δ linear forms are no stronger than s-local consistency
  combined with F_p Gaussian elimination. The upper bound shows that the dependence on s is real: an
  unsatisfiable core of s + 1 constraints gives a junta invariant.
- **Calibrated.**
  - The class contains Gauss for Z₃ (rank 1 over F₃).
  - On hosts with s = Θ(n) and bounded Δ, A₅ needs rank Θ(n) over F₂, and rank Ω(√n) over every
    F_p (Ω(n/log n) modulo ALM).
  - This is a lower bound for a class of instance invariants that is not a proof system and that is
    calibrated against the abelian twin.
- **Weak, and barrier-free.**
  - The class is learnable in time p^{O(r)}·poly, so it holds no PRF (W, `TOPDOWN.md` §5ter). That
    a rank argument works here is consistent with this.
  - The bound counts linear measurements, not circuit size. A function of Θ(n) linear forms can
    have a small circuit.
  - Closure enters only through the walk (Lemma 2). The argument does not use closure across layers
    in the sense of (P1) of `TOPDOWN.md` §5ter.
  - Non-commutativity enters only through Hom(G, F_p) = 0: for this class, Z₃ over F₂ is as hard as
    A₅.
  - S3 (zero sets of polynomials of degree ≤ d) is where closure would have to do real work.
    `DEGREE-INVARIANTS.md` §5 finds that at d ≥ 2 closure can do more than a design, so far only on
    a degenerate tiny host; its lower bounds use designs only.

## 9. Numerical checks [checked]

**What these checks are.**
- They detect reasoning errors; they do not replace the proof.
- The hosts are tiny: at most 52 constraints, and A₅ only on the Fano host, where s = 3. They are far
  from the asymptotic regime.
- The scripts and raw logs are in the working notes, not in the repository.

**V's runs.**
- **Marginal ranks.** The rank of M_β is:
  - 178 = 3·60 − 2 for A₅, p = 2, 3, 5, 7, 59;
  - 7 for Z₃, p = 2, and 6 for Z₃, p = 3;
  - 15 for S₃, p = 2, and 16 for S₃, p = 3.

  This is 3|G| − 2 − dim Hom(G, F_p), as Lemma 4 predicts.
- **Local integrality.** On A₅, with a host of 8 constraints, T = one constraint and x satisfying T,
  an F_p cover solution equal to 1_P on 𝓛_T exists for p = 2, 3, 5, 7. With T = ∅ it exists for
  p = 2, 3.
  - Only a sample of the Con columns was used. A solution found on a subset of columns is still a
    solution.
  - Twelve further systems on a 3-constraint host were all solvable.
- **An earlier draft refuted.** One check tested a prediction of an earlier draft of the integrality
  step. The draft predicted 11 of 80 systems unsolvable over F₂; all 80 were solvable. This led to
  Lemma 5 as stated.
- **Exact walk search on the Fano host** (7 constraints, 3-regular, unsatisfiable b).
  - **Controls.** The Gauss functional (Z₃/F₃) and the sign functional (S₃/F₂) are unreachable, with
    |Reach(u)| = 1.
  - **Z₃ and S₃.** For Z₃ and S₃ over F₂ and F₃, three families were tried: random u (r up to 12
    over F₂ and up to 7 over F₃), u supported on one block, and single-port indicators. The target
    was reachable in 3 of 3 instances per cell.
  - **A₅ over F₂** (N = 1,274 ports, 25,620 lessons, one instance per cell). The families were random
    u with r = 4, 8, 12, 14, u on one or two blocks (r ≤ 14), and 14 single-port indicators. The
    target was always reachable.

**R's runs** (independent code, which does not import V's).
- **Marginal ranks.** 36 cases: Z₂, Z₃, S₃, A₄, Z₆, A₅, with p ∈ {2, 3, 5, 7} and two b each. The
  rank was 3|G| − 2 − dim Hom(G, F_p) in every case.
  - This includes the cases with Hom ≠ 0: Z₂/F₂, Z₃/F₃, S₃/F₂, A₄/F₃ (A₄^ab = Z₃), Z₆/F₂ and
    Z₆/F₃.
- **Controls.** 19 runs:
  - Z₃/F₃ with the Gauss functional, on the K₃,₃-dual and Fano hosts, 4 b each;
  - S₃/F₂ with the sign functional, on the same two hosts, 4 b each;
  - A₄/F₃ with the abelianisation functional, on Fano, 3 b.

  In every run, exact search gives Reach(u) = {0}. The proof, run as an algorithm, fails exactly at
  Lemma 5 (infeasible marginal system), with Z = T₀ = ∅.
- **The proof run as an algorithm, p = 2.** Each run executes the closure, then T₀, x and the
  explicit y. It checks the cover equations, then runs phase 1, then phase 2, checking every
  teleport state w (u(1_w) = ζ, w ∩ L = ∅). An independent exact search for Reach(u) is run
  alongside.
  - **Hosts.** The K₃,₃-dual (m = 6, Δ = 2, s = 5), the Q₃-dual (m = 8, Δ = 2, s = 7) and Fano
    (m = 7, Δ = 3).
  - **Groups.** Z₃ and A₄ (196 runs), and A₅ on Fano (21 runs, s = 3).
  - **Sketches.** r from 1 to 8, with seven families of u: dense random, concentrated on one or two
    blocks, single-port indicators, block indicators, a "fake Gauss" with χ not a homomorphism, and
    sparse.
  - **Outcome.** In 208 of 217 runs T₀ was satisfiable, and the walk was built and verified step by
    step. In the other 9, T₀ was unsatisfiable, all outside the regime rΔ ≤ s. All 70 runs inside
    the regime (63 on Z₃ and A₄, 7 on A₅ at r = 1) succeeded. The exact search agreed every time.
- **The proof run as an algorithm, p odd.**
  - **Setting.** S₃/F₃, Z₃/F₅, Z₂/F₃ and A₄/F₅, on the K₃,₃-dual and Fano hosts.
  - **Closures.** A direct closure, with (R) checked by exact subset sums, and the Fourier closure
    with M = ⌈p² r ln p⌉.
  - **Outcome.** 196 runs: 166 walks built and verified, 30 with T₀ unsatisfiable, no teleport
    failure and no disagreement with the exact search. All of these runs lie outside the regime of
    Theorem 2.
  - **Inside the regime of Theorem 2(ii).** G = Z₂, p = 3, on the dual of the prism C_k × K₂
    (Δ = 2, s = m − 1).
    - k = 10: m = 20 and r = 1, with r(D′ + M) = 15 ≤ 19.
    - k = 26: m = 52 and r = 1, 2, with 2·25 = 50 ≤ 51.

    All 21 walks were built and verified, and the exact search agreed.
- **Adversarial search for an invariant.** This tests the theorems themselves, not the construction.
  A labelling assigns each port a vector u_q; its support is the number of ports with a nonzero
  label.
  - **Z₃ on the K₃,₃-dual, F₂, r = 2** (inside the regime, 4 ≤ 5), 2 instances: every labelling of
    support ≤ 3 (1,255,023 per instance) and 200,000 random ones of support 4–12.
  - **Z₃ on the Q₃-dual, F₂.**
    - r = 3: support ≤ 2 (188,188) and 200,000 random.
    - r = 2: support ≤ 3 (2,997,588) and 100,000 random.
  - **Z₂ on prism10, F₃, r = 1:** support ≤ 3 (5,410,560) and 400,000 random.
  - **Z₂ on prism26, F₃, r = 2:** support ≤ 2 (5,527,808) and 100,000 random.
  - **Typed labellings** (depending on the port type, the position, h, v or j):
    - 4,024 on the K₃,₃-dual, r = 2;
    - 4,024 on Fano, r = 2;
    - 35,768 on the Q₃-dual, r = 3.

  No invariant was found.
- **Limits.** The all-ones λ and λ = 1_{blocks(core)} were tried with p just above |B|:
  - Z₃ on the K₃,₃-dual, p = 67;
  - Z₃ on Fano, p = 79;
  - S₃ on Fano, p = 149, and p = 83 for a core of 4 constraints.

  In all six cases the walk reaches the target, as Proposition 6(a) predicts.

## 10. Literature and prior work

- **Alon–Linial–Meshulam**, additive bases of vector spaces over prime fields (J. Combin. Theory
  Ser. A, 1991) [recalled: abstract only; the constant was not re-read]. Theorem 2(i) rests on it.
- **Base packing in matroids**, Edmonds (1965) and Nash-Williams [classical, recalled]. Used in
  Step 1b.
- **Kannan–Mossel–Sanyal–Yaroslavtsev**, linear sketching over F₂ (CCC 2018) [recalled]. A function
  of r parities is one of Fourier dimension ≤ r, so Theorem 1 bounds the least Fourier dimension of
  an invariant.
- **The Jaeger–Linial–Payan–Tarsi additive basis conjecture** [open; recalled]. It would make
  k_ALM(p, r) independent of r.
- **Cauchy–Davenport** [classical]. Used for k(p, 1) = p − 1.
- **The proof pattern.** A closure set, then local satisfiability, then a global step: this is the
  pattern of the closure arguments behind proof-system lower bounds on expanders [recalled].
- **Prior statements.** A literature check covered refutation of random CSPs over groups, restricted
  classes of inductive invariants, linear sketching and Res(⊕). We found no prior statement of this
  result.

## 11. Open

- **The single-lived-state version for small p.** For r ≤ εn and small p, is u(1_[N]) ∈ u(A_C)?
  This is the fibre-lemma form; §7(a) shows that it fails for p > (2 + 3|G|)(s + 1).
- **The large-p window.** It lies between the thresholds of Theorem 2 and r·log₂ p > 2N.
  [conjecture, V]: r·log p ≤ c·s suffices.
- **Hom(G, F_p) ≠ 0 with a solvable abelianisation** (for example S₃ over F₂). It is not covered.
- **Beyond S2.** S3 is written up in `DEGREE-INVARIANTS.md`: Theorem A (q ∤ |G|, classical in
  substance) and Conjecture B (A₅ over F₂, F₃, F₅, open). Nonlinear sketches for S₃ remain open.
- **Lean.** In `lean/WalkInvariant.lean` and `lean/GadgetCurriculum.lean`: C_b, Lemma 1,
  Corollary 1, Lemma 2 and the rich-fibres remark of §2, the surjectivity criterion of Lemma 4,
  Lemma 5, and Steps 5 and 6; in `lean/RankClosure.lean`: Steps 1a and 2a, hence the lower bound of
  Theorem 1, and the perfection of A₅ (`noHom_alternatingGroup_five`, from Mathlib's
  `commutator_alternatingGroup_eq_top`); in `lean/RankBounds.lean`: Step 7 (so both bounds of
  Theorem 1), Steps 1c and 2c with the counting lemma (so version (ii) of Theorem 2, for every prime
  p), and the A₅ forms. Lemma 2 refines the fibre lemma `LinearInvariant.not_invariant_preimage`
  (`WalkInvariant.image_arrowA_subset_reach`). Not in Lean: version (i) of Theorem 2 (Steps 1b and
  2b need the Edmonds–Nash-Williams base packing and Alon–Linial–Meshulam, neither in Mathlib); the
  rank formula of Lemma 4 and the description of its image; Proposition 3 (the Gauss functional for
  Z₃) and Proposition 6(a), 6(b); the recalled fact s ≥ εn on random hosts.

## Credits

- **Proof:** V.
- **Refereeing:** R. R validated every step and required the corrections included here:
  - the explicit hypothesis "b unsatisfiable";
  - D′ = max(D, 5);
  - k_ALM(p, r) ≥ p − 1 in place of c_p·log r, which vanishes at r = 1;
  - the written Fourier version;
  - the removal of an obsolete draft of the integrality step.
- **W:** the rich-fibres remark of §2 and the barrier remark of §8.
- **Lean:** a third collaborator wrote `lean/WalkInvariant.lean`, a fourth
  `lean/GadgetCurriculum.lean`, a fifth `lean/RankClosure.lean`, and a sixth `lean/RankBounds.lean`.
  The fourth found that the stronger form of (Φ) first used in Lean is false in general (Step 5).
  The fifth and sixth found Steps 1a, 1c, 2a, 2c and 7 correct as written.

## Changelog

- 2026-12-10: Step 7 points to the formula bound of `FORMULA-RUNGS.md` §2.
- 2026-12-10: Step 7, Steps 1c and 2c and the counting lemma proved in Lean (`lean/RankBounds.lean`,
  audited): Theorem 1 (both bounds) and version (ii) of Theorem 2 are now in Lean, with their A₅
  forms; the asymptotic corollary of version (ii), added at write-up, is verified in Lean as stated.
- 2026-12-10: Steps 1a and 2a and the perfection of A₅ proved in Lean (`lean/RankClosure.lean`,
  audited): the lower bound of Theorem 1 (F₂) is now fully in Lean, with its A₅ corollary.
- 2026-12-10: C_b, Lemma 1, Corollary 1, the surjectivity criterion of Lemma 4, Lemma 5 and
  Steps 5–6 proved in Lean (`lean/GadgetCurriculum.lean`, audited); Theorems 1 and 2 reduced in Lean
  to Steps 1 and 2. The Lean note on Step 6 is corrected: the cover equations of [N] ∖ a by lessons
  inside [N] ∖ a are false in general; Step 5 gives the phase condition, which suffices.
- 2026-12-10: §8 and §11 point to the S3 write-up `DEGREE-INVARIANTS.md`.
- 2026-12-10: Lemma 2, the rich-fibres remark and the abstract form of Step 6 proved in Lean
  (`lean/WalkInvariant.lean`, audited); status lines updated.
- 2026-12-09: first version. Theorems 1 and 2, Propositions 3 and 6, the full proof, and a summary
  of V's and R's checks.

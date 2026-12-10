# AC⁰ and AC⁰[p] separators and invariants of an instance curriculum (rungs AC⁰, AC⁰[p])

**Status: the formulation, the absence of an easy separator, the reduction to pinned splits and to
uniform interpolants (Theorem 2.1, Corollary 2.2), the MOD_q embedding on the ladder host H_L
(Lemmas 3.1, 3.2, Theorem 3.3), the transfer of Braverman–Tal to the alphabet G with the
implication "k-uniform cut ⇒ AC⁰ bound" (Theorem 5.2), the exact-degree depth-2 slice of AC⁰[q]
and the calibration facts are [paper, refereed by a second collaborator]. Theorem 3.3(b),
Theorem 5.2 and §7.3 hold only in the referee's repaired form, which is the form stated. On
expanding hosts both rungs are open beyond that depth-2 slice; three precise statements are
isolated: (K), refuted w.h.p. on random 4-regular hosts for |G| even (§5.5), and the open
statements (P_p) and (SD_q). The obstructions to (K) of §5.5 are [paper, refereed by referee
R5], in R5's repaired form, except KP's Theorem A, which is false (erratum, found by collaborator
LK during the Lean formalisation and checked by referee R7). With R7's corrected bound
|∂J| ≤ 5n/13 in its place, certificates of k-wise uniformity valid for every b stop at
k ≤ max(11, n/39). Collaborator KX's sharper Theorem A′ (|∂J| ≤ 19n/51, in Lean) caps two-sided
peeling at k ≤ max(11, n/51), proves Corollary A on hosts with n < 612, and in its multiscale form
shows that two-sided peeling certifies only k = O(n^{0.387}); Corollary A is open beyond n < 612.
(K) itself is false w.h.p. (§5.5; collaborator KM, refereed by referee R14 with independent code
and an independent certificate): on random 4-regular hosts every cut has min(L_J, L_Jc) ≤ 5 with
probability 1 − O(1/n), so for A₅ (any |G| even) no cut has both boundary projections 5-wise
uniform, for any b. The AC⁰ rung on random hosts remains open by other routes. The deterministic
core of §§1–3 is in Lean (`lean/PinnedSplit.lean`): Theorem 2.1, Corollary 2.2, Lemmas 3.1 and
3.2 with the reductions of Theorem 3.3, and the bounds of §1.3; circuit size and depth, and the
classical bounds, are not.**
Written up on 2026-12-10. The
theory is collaborator AC's (a label, not the class AC⁰). Referee R4 checked every claim
independently, re-ran AC's two checks, ran independent ones, and required the corrections that are
included below. §5.5 was added the same day: collaborators KP, KN, KL, KA and KB attacked (K), and
referee R5 checked their notes line by line, with independent code. Collaborator LK then
formalised part of §5.5 in Lean (`lean/KUniform.lean`) and found KP's Theorem A false; referee R7
re-checked the counterexample with independent code (`kp_theoremA_cex.py`) and corrected the
statements that depend on it, and collaborator LK2 formalised R7's corrected Theorem A and the
peeling cap (`lean/PeelCap.lean`). This file is the rung AC⁰ /
AC⁰[p] of the ladder of restricted invariant classes in `TOPDOWN.md` §5ter, after S1 (subspace
invariants, `lean/LinearInvariant.lean`), S2
(`LINEAR-INVARIANTS.md`) and S3 (`DEGREE-INVARIANTS.md`). Theorem, lemma and subsection numbers in
§2–§7 follow AC's working notes; §1 merges their §0 and §1.

Tags, as in `DEGREE-INVARIANTS.md`:
- **[paper, refereed]**: proved on paper by AC and checked step by step by R4. R4's own short
  arguments are marked R4. In §5.5: proved on paper by KP, KN, KL, KA or KB and checked step by
  step by R5. R5's own arguments are marked R5, as R4's are; no further referee checked them.
  KP's Theorem A carried this tag and is false (§5.5, erratum); R7 refereed the erratum and the
  statements that depend on Theorem A, and R7's own arguments there are marked R7.
- **[paper, refereed, repaired]**: AC's statement or proof was wrong or incomplete, and R4 gave the
  repair (in §5.5: the collaborator's, and R5). The repaired form is the one stated; the original
  is recorded only to show what changed.
- **[paper, sketch]**: the argument is written down but not in full.
- **[not refereed]** (§5.5 only): stated by a collaborator and not checked by R5. Nothing below
  depends on it.
- **[heuristic]**: a guiding principle or a reading, stated without proof.
- **[checked]**: an exact or numerical computation run with the scripts of the working notes (AC's,
  and R4's independent ones; in §5.5, KP's, KA's, R5's and R7's, the referees' code being
  independent of the collaborators'). Those scripts are not in the repository, except R7's check of
  the counterexample to KP's Theorem A, `kp_theoremA_cex.py` (in this folder). Summary in §8.
- **[recalled]**: a published statement recalled, or read in an abstract only, and not re-checked.
  **[read]**: R4 read the relevant text.
- **[open]**, **[conjecture]**: not proved.
- **[Lean]**: machine-checked in `lean/PinnedSplit.lean` (standard axioms only); only the items
  listed under "Lean" in §11 are. Everything else here is on paper. In §5.5, [Lean] refers to LK's
  `lean/KUniform.lean` and LK2's `lean/PeelCap.lean` (both in the audited build, standard axioms
  only; R7 also re-elaborated `KUniform.lean` and printed the axioms of the theorems cited).

**Nothing here proves NP ⊄ P/poly, and nothing here is a lower bound against a strong class.** The
lower bounds that are proved concern AC⁰ and AC⁰[p] on a special host, where they follow from
Håstad and Razborov–Smolensky with nothing specific to A₅. On expanding hosts only an exact-degree
depth-2 slice is proved (§10).

## 0. Results in brief

Fix a finite group G with |G| ≥ 3, a 3-uniform host H and an unsatisfiable right-hand side b. A_C
is the set of lived states of the instance curriculum C_b and B_C the set of their complements. The
circuits read the N port bits of a state.

- **Target.** A *separator* is 0 on A_C and 1 on B_C. Every invariant gives one, so a lower bound
  for separators (Sep) implies one for invariants (Inv). (Sep) is the recommended target at this
  level, with (Inv) as a fallback. This departs from (E4) and (P1) of `TOPDOWN.md`. [paper,
  refereed]
- **No easy separator.** The distance D₀ from [N] to A_C satisfies MinDel ≤ D₀ ≤ 5·MinDel, so
  D₀ = Θ(N) w.h.p. for uniform b when m ≥ (1 + ε)n (R4). The weights of A_C are D′-dense in
  [0, N − D₀], so weight does not separate. Decision trees need depth > s_sat. Local per-variable
  tests are depth-2 AC⁰ and decide every state except the "doubly consistent" ones. [paper,
  refereed; the density statement repaired]
- **Pinned splits (Theorem 2.1, Corollary 2.2).** The doubly consistent states are exactly the
  states w(J, P, x, τ) of a constraint cut J with pinned boundary values x. Such a state is lived
  iff J with the pins is satisfiable, and a complement iff J^c with the pins is. Up to NC⁰ and
  depth-3 AC⁰ reductions of polynomial size, separating A_C from B_C is computing, uniformly in
  J ⊆ [m], a Craig interpolant of b cut into J and J^c. For Z₃ the Gauss form gives one, a single
  MOD₃ gate. The closest antecedent is FPPR's interpolation for any CNF and any variable partition.
  [paper, refereed]
- **A ladder host (Theorem 3.3).** On a host H_L of length L (so N = Θ(L) at fixed G) with
  s_sat = m − 1 and s_exp = O(1), MOD_q projects
  into (A_C, B_C) through pins. Every separator, hence every invariant, needs depth-h AC⁰ size
  exp(Ω(L^{1/(h−1)})) if G has an involution, and AC⁰[p] size exp(Ω_{p,q}(L^{1/(2h)})) if q ≠ p is
  a prime dividing |G| (G not a p-group). This covers A₅ for every p and Z₃ for every p ≠ 3, and uses nothing
  specific to A₅. [paper, refereed, repaired]
- **Expanding hosts, AC⁰.** Braverman–Tal transfers to the alphabet G. If the pair (H, b) has a
  k-uniform cut, every depth-h AC⁰ separator has size exp(k^{Ω(1/h)}) − poly(N) (Theorem 5.2).
  On random 4-regular hosts such cuts do not exist w.h.p. for k ≥ 5 when |G| is even, A₅ included
  ((K) is false, §5.5), and k-wise indistinguishability alone would not suffice. [paper, refereed,
  repaired; (K) false w.h.p. for |G| even]
- **Obstructions to (K) (§5.5).** Collaborators KP, KN, KL, KA and KB attacked (K); referee R5
  checked them, with repairs. Peeling (the closure lemma of BGMT and KMOW) makes both boundary
  projections k-wise uniform for every G and b. KP's Theorem A (|∂J| ≤ n/3 when both closing
  costs are ≥ 13) is false: LK found a counterexample in the Lean formalisation, and R7 checked
  it. R7's corrected bound |∂J| ≤ 5n/13 (more precisely n/3 plus a twelfth of a count of free
  variables) caps two-sided peeling at k ≤ max(11, n/39) on every 4-regular host. KX's Theorem
  A′ (|∂J| ≤ 19n/51, in Lean) lowers this to k ≤ max(11, n/51), proves KP's Corollary A (k ≤ 11)
  on hosts with n < 612, and shows that two-sided peeling certifies only k = O(n^{0.387});
  Corollary A is open beyond, and exact search finds min(d_J, d_Jc) ≤ 3 on every host tested
  (n ≤ 90).
  Every certificate valid for all b, with both sides satisfiable for all b, stops at
  k ≤ max(11, n/39) under incidence girth > 20, and w.h.p. on random hosts when |G| is even (the
  repaired Theorem C). These caps left (K) open for a fixed random b (a witness needed
  |∂J| ≤ 5n/13, an excess of 2k − (|∂J| − n/3) over the b-average count of solutions, and
  k ≤ 0.1385n for A₅); the next item refutes it on random hosts. Single cycles fail for A₅, at
  total variation ≥ 1/4. On random b, Barrington-type embeddings by projections carry O(1) bits.
  [paper, refereed, partly repaired; Theorem A false; checked]
- **(K) is false w.h.p. (§5.5)** [paper, refereed by R14; certified twice with interval
  arithmetic]. Collaborator KM: on random 4-regular hosts, with probability 1 − O(1/n), every cut
  has min(L_J, L_Jc) ≤ 5. So for |G| even, A₅ included, every cut has a side whose boundary
  projection is not 5-wise uniform, for every b (k ≤ 4), and two-sided peeling certifies at most
  4-wise uniformity for every G. A first moment over a coarse labelling of half-edges, exact for
  min(L_J, L_Jc) ≥ 6, has exponent sup Φ₆ < 0; at 5 it is positive (sup Φ₅ ≥ 0.0202), in line with
  KS's exact search. Asymptotic (failure probability about 100/n); |G| odd and other host families
  are open.
- **Expanding hosts, AC⁰[p].** Razborov–Smolensky arguments are lower bounds on the probabilistic
  F_p-degree pdeg. The exact designs of rung S3 do not reach it on random b (their supports are too
  large for the union bound). They do give the exact-degree depth-2 slice: if q ∤ |G|, no Boolean
  combination of t MOD_q gates over ANDs of fan-in d separates, of any size, when t·d·(q − 1) is
  below about εn/8 on random hosts. For A₅ and q ∈ {2, 3, 5} this would follow from Conjecture B.
  (P_p) and (SD_q) are open, and no implication between (P_p) and Conjecture B is known. [paper,
  refereed; (P_p) and (SD_q) open]
- **Calibration.** Z₃ has a depth-2 AC⁰[3] separator and invariant (Gauss). If Hom(G, Z_p) ≠ 0, a
  random b has w.h.p. an AC⁰[p] invariant, one MOD_p gate. At fixed p the necessary condition on
  random b is Hom(G, F_p) = 0, which already implies an element of prime order ≠ p. [paper,
  refereed, repaired]
- **Reading.** The rung must be posed on expanding hosts without a channel, and there nothing beyond
  the exact-degree depth-2 slice is proved. No barrier applies. These are weak classes.

## 1. Formulation, and no easy separator

### 1.1 Setting

- **The curriculum.** C_b is the instance curriculum of `LINEAR-INVARIANTS.md` §1.1: ports c_j, σ_j
  and e_{v,j,h}, grouped in blocks block(j); lessons Var(v, g) and Con(j, a) with a ∈ R_{b_j};
  N = (2 + 3|G|)m. A_C (the packing unions, or lived states) and B_C (their complements) are as in
  `DEGREE-INVARIANTS.md` §1.1. Every invariant contains A_C and avoids B_C (`ArrowInvariant`).
- **Notation.** vars(K), blocks(T), a_T and π_x are as in `LINEAR-INVARIANTS.md` §1.4 and
  `DEGREE-INVARIANTS.md` §1.1. Sat(K) ⊆ G^{vars(K)} is the set of assignments that satisfy every
  constraint of K, and Unif Sat(K) the uniform probability measure on it (real-valued here, unlike
  the F_q-valued measures of Theorem A). s_sat and s_exp(c) are the two widths of
  `DEGREE-INVARIANTS.md` §1.4. D′ = max(Δ(|G| − 1), 5) bounds the size of a lesson.
- **Cuts.** For a set J of constraints, J^c := [m] ∖ J, and ∂J is the set of variables that lie in a
  constraint of J and in a constraint of J^c. This ∂J is the boundary of the cut, not the
  unique-neighbour set of `DEGREE-INVARIANTS.md` §1.4, which is written ∂₁I below.
- **|G| ≥ 3** throughout. The pattern analysis of §1.5 needs it: two Var lessons of one variable
  overlap (R4). Z₃, Z₅, S₃, A₄ and A₅ satisfy it.
- **Circuits.** AC⁰_h: depth h, gates AND and OR of unbounded fan-in, inputs and negated inputs.
  AC⁰[p]_h: MOD_p gates as well. The inputs are the N bits of 1_w, and size counts gates. A circuit
  F *separates* (A_C, B_C) if F = 0 on A_C and F = 1 on B_C, with any values elsewhere.
- **Random hosts** are as in `DEGREE-INVARIANTS.md` §1.4: w.h.p. |vars(I)| ≥ (2 − δ)|I| for every
  set I of at most εn constraints.

### 1.2 Two targets: (Sep) and (Inv) [paper, refereed]

For a class 𝒞:
- **(Inv)**: no small 𝒞-circuit computes an invariant of C_b;
- **(Sep)**: no small 𝒞-circuit separates A_C from B_C.

- **(Sep) ⇒ (Inv).** An invariant I contains every lived state, and it avoids every complement
  [N] ∖ a: adding the lessons of a packing of a to [N] ∖ a reaches [N] ∉ I. So ¬I separates, and
  (Sep) is the stronger statement. (Sep) is a promise problem on two explicit sets; (Inv) adds
  closure at every state.
- **The symmetry κ.** κ(w) := [N] ∖ w maps A_C onto B_C and B_C onto A_C (by definition of B_C), and
  is an involution. If f separates, so does f′(w) := 1 − f(κw). κ negates every input: a projection,
  free in AC⁰ and AC⁰[p].
- **Recommendation** (AC; endorsed by R4). State the rung as (Sep), and keep (Inv) as a fallback. At
  AC⁰ and AC⁰[p] every known technique (switching lemmas, Braverman, Razborov–Smolensky) is a
  statement about a function on a distribution of inputs, and closure on unlived states is never
  used.
- **A deviation from (E4) and (P1)** (R4). (E4) and (P1) of `TOPDOWN.md` ask an argument on the
  P/poly route to use the global closure of the invariant. (Sep) drops closure. This is legitimate
  at a barrier-free level, but (Sep) may be false at a level where (Inv) is true, so the fallback
  stays.

### 1.3 Weight does not separate [paper, refereed, repaired; the bound on D₀ is R4's]

Let D₀ := min_{a∈A_C} |[N] ∖ a|, the distance from [N] to A_C.
- A_C contains ∅ and a state of weight N − D₀; B_C contains [N] and a state of weight D₀.
  Removing the lessons of a packing of weight N − D₀ one at a time lowers the weight by at most D′
  per step. So the weights of A_C are **D′-dense** in [0, N − D₀]: every interval of length D′ there
  contains one. By κ, the weights of B_C are D′-dense in [D₀, N].
- AC's draft said that every weight in [0, N − D₀] occurs. That is false as written (R4): weights
  below the size of the smallest lesson never occur, and gaps up to D′ are possible. Density is what
  is needed.
- Weight alone gives only |w| < D₀ ⇒ w ∉ B_C and |w| > N − D₀ ⇒ w ∉ A_C. Since D₀ < N − D₀
  (D₀ ≤ 5m < N/2 by the bound below), no threshold of the weight separates. Approximate counting
  does not trivialise the rung, and a hard distribution must be weight-matched (a slice or a band),
  consistently with (E1) of `TOPDOWN.md`.

**D₀ = Θ(N) on random b** [paper, refereed; R4]. Let MinDel be the least number of constraints whose
deletion makes b satisfiable. Then

  MinDel ≤ D₀ ≤ 5·MinDel.

- *Upper bound.* Take x satisfying every constraint outside a set T with |T| = MinDel, and the
  packing {Var(v, x_v)} ∪ {Con(j, x|_j) : j ∉ T}. Each block of T leaves exactly c_j, σ_j and the
  three cells e_{v,j,x_v} uncovered.
- *Lower bound.* Take a packing of weight N − D₀, and let T be the constraints whose block it does
  not cover fully; |T| ≤ D₀. A fully covered block contains c_j, hence one Con(j, a). With |G| ≥ 3
  the cells e_{v,j,h} with h ≠ a_r force exactly one Var(v, g), and disjointness forces g = a_r. So
  every variable of a constraint outside T carries one value, and these values satisfy [m] ∖ T:
  |T| ≥ MinDel.
- *Union bound.* For b uniform on G^m and any host with m ≥ (1 + ε)n,

    Pr[MinDel ≤ δm] ≤ |G|^n · 2^{mH(δ)} · |G|^{−(1−δ)m} → 0

  for some δ = δ(ε, |G|) > 0. With m = 4n/3 and |G| ∈ {3, 60}, δ = 0.02 works. So w.h.p. D₀ ≥ δm and
  D₀/N ≥ δ/(2 + 3|G|) = Θ(1).

This replaces AC's sketch, whose bookkeeping of per-variable costs is not needed.

### 1.4 Decision trees and juntas [paper, refereed]

Every decision tree that separates A_C from B_C has depth > s_sat. A tree of depth t ≤ s_sat sends
[N] along a path that queries at most t ports, all answered 1. These ports meet a set T of at most t
blocks. T is satisfiable, so a_T ⊇ blocks(T) is a lived state (Lemma 1(b) of
`LINEAR-INVARIANTS.md`), and it follows the same path. This is κ₁ > s_sat, combined with the generic
`kappaOne_le_depth` of `lean/ArrowPair.lean`. A junta on at most s_sat ports fails in the same way.
For De Morgan formulas the block form holds: every separator reads ports of an unsatisfiable set
of blocks, so L_sep ≥ s_sat + 1, and the junta ¬I_T of `LINEAR-INVARIANTS.md` Step 7 shows that
counting blocks gives no more (`FORMULA-RUNGS.md` §2).

### 1.5 Per-variable patterns: the local tests [paper, refereed; needs |G| ≥ 3]

For a state w, a variable v and a constraint j ∋ v, put P_{v,j}(w) := {h : e_{v,j,h} ∈ w}.
- **Lived states.** Either some Var(v, g) is used, and then P_{v,j} ∈ {G ∖ {g}, G} for every j ∋ v,
  with one g (family A1). Or none is, and then each P_{v,j} is ∅ or a singleton, and the singletons
  may differ from block to block (family A2).
- **Complements.** Either P_{v,j} ∈ {{g}, ∅} with one g (family B1), or P_{v,j} ∈ {G} ∪ {G ∖ {h}},
  with h depending on j (family B2).
- **Local tests.** Membership in A1 ∪ A2, together with per-block conditions (c_j ∈ w iff σ_j ∈ w;
  pinned triples lie in R_{b_j}), is decided by conditions on single blocks and on pairs of blocks.
  For example, two different singletons at v exclude B_C, and two different missing values at v
  exclude A_C. The B-tests are the A-tests applied to κ(w).
- So fail_A(w), "w fails an A-test", is an OR of poly(N) conjunctions of O(|G|) literals,
  independent of Δ: depth-2 AC⁰. So is fail_B. A state that fails an A-test is not lived, and a
  state that fails a B-test is not a complement.
- A state that passes both is **doubly consistent**. Depth-2 AC⁰ handles every other state, and §2
  describes the doubly consistent ones.
- [checked; R4] On 5 tiny instances with full enumeration of A_C (2,905 to 14,522 lived states
  each), every lived state passes the A-tests and every complement passes the B-tests.

## 2. Pinned splits: the reduction to uniform interpolants

**Definition** (AC). A *pinned split* is a tuple (J, P, x, τ):
- J ⊆ [m] is any set of constraints, not only a balanced cut;
- P is a set of variables with ∂J ⊆ P (the pins), and x ∈ G^P;
- τ_v ∈ {I, II} for v ∈ P: type II if all constraints of v lie in J, type I if they all lie in J^c,
  either type if v ∈ ∂J.

Its state w = w(J, P, x, τ) is defined as follows.
- c_j, σ_j ∈ w iff j ∈ J.
- The cells of v in block(j), as a subset of G:
  - v free (v ∉ P; then all its constraints lie on one side): G if j ∈ J, ∅ if j ∉ J;
  - v of type II: {x_v} if j ∈ J, ∅ if j ∉ J;
  - v of type I: G if j ∈ J, G ∖ {x_v} if j ∉ J.

"J ∧ x is satisfiable" means that some assignment satisfies every constraint of J and agrees with x
on P ∩ vars(J). For P = ∂J put

  U_J := proj_{∂J} Sat(J),  V_J := proj_{∂J} Sat(J^c),  both subsets of G^{∂J}.

U_J ∩ V_J = ∅, since b is unsatisfiable: two solutions of J and J^c that agree on ∂J glue into a
solution of b.

**Theorem 2.1 (pinned splits)** [paper, refereed; |G| ≥ 3].
- (a) w(J, P, x, τ) ∈ A_C iff J ∧ x is satisfiable.
- (b) w(J, P, x, τ) ∈ B_C iff J^c ∧ x is satisfiable.
- (c) Conversely, every doubly consistent state (§1.5) is of the form w(J, P, x, τ), with
  J = {j : c_j ∈ w}.

*Proof.*
- **(a), ⇐.** Take a solution z of J that extends x. Use Con(j, z|_j) for j ∈ J, Var(v, x_v) for
  every v of type I, Var(v, z_v) for every free v of J, and nothing else. These lessons are
  disjoint and cover w, block by block, as in Lemma 1(b) of `LINEAR-INVARIANTS.md`: type II cells
  {x_v} lie in Con(j, z|_j); type I cells G ∖ {x_v} lie in Var(v, x_v), and in a J-block the cell
  e_{v,j,x_v} lies in Con; a free variable of J shows G, made of Var(v, z_v) and the Con cells.
- **(a), ⇒** (AC's argument, checked by R4). Read a packing whose union is w. c_j ∈ w iff some
  Con(j, a^j) is used.
  - A type II variable shows ∅ or a singleton in each block. A Var(v, ·) lesson would show
    |G| − 1 ≥ 2 cells, so none is used, and its J-cells come from Con: a^j_r = x_v.
  - A type I variable with a J^c-block shows G ∖ {x_v} there, where no Con lesson holds a cell, so
    exactly Var(v, x_v) is used (|G| ≥ 3). In its J-blocks the cell e_{v,j,x_v} must then come from
    Con: a^j_r = x_v.
  - A free variable of J shows G in all its blocks. This needs one Var(v, g), and it forces
    a^j_r = g in each of them.
  - So the a^j (j ∈ J) glue into a solution of J that extends x.
- **(b).** κ(w(J, P, x, τ)) = w(J^c, P, x, τ̄), where τ̄ swaps I and II: κ swaps G with ∅ and {x}
  with G ∖ {x}, and J with J^c. Apply (a).
- **(c).** At each variable a doubly consistent state has patterns in (A1 ∪ A2) ∩ (B1 ∪ B2). A1 ∩ B1
  and A2 ∩ B2 are empty (A1 and B2 patterns have at least |G| − 1 ≥ 2 elements, A2 and B1 patterns
  at most 1). A boundary variable is in A1 ∩ B2 (J-blocks G, J^c-blocks G ∖ {g}: type I) or in
  A2 ∩ B1 (J-blocks {g}, J^c-blocks ∅: type II). An interior J-variable shows G (free) or one common
  singleton (type II). An interior J^c-variable shows ∅ (free) or G ∖ {g} (type I). ∎

**Checks** [checked].
- AC: 360 random pinned splits over Z₃ and S₃ on random hosts with n = m = 5, exact membership by
  exact-cover search against brute-force satisfiability: 0 mismatches. R4 re-ran it and found it
  correct but weak: only 85 of the 360 states lie in A_C or B_C, and (c) is not tested.
- R4, with independent code, a SAT-based exact cover, and pins biased towards solutions, for (a) and
  (b): Z₃ 300 trials (138 in A_C, 126 in B_C), S₃ 300 (95/107), A₄ 120 (56/50), Z₅ 150 (69/53).
  0 mismatches in 870 trials.
- R4, full enumeration of A_C on 5 tiny instances (Z₃ and S₃, satisfiable and unsatisfiable b):
  every doubly consistent state of A_C ∪ B_C (11,744 / 2,816 / 11,744 / 11,714 / 1,838 states)
  decodes to a pinned split equal to it, with the predicted memberships; (a) and (b) hold on all
  20,480 / 5,120 / 20,480 pinned splits of three instances and on 899 / 222 sampled ones of the two
  S₃ instances. 0 failures.

**Mixed arities** [paper, refereed by R6; `HOST-MAP.md` §4.3]. Theorem 2.1(a), (b) and Corollary
2.2(1) hold verbatim for constraints with injective scopes of any arities and any relations R_b:
neither the arity, nor the product form, nor latinity is used. Theorem 5.2 holds unchanged.

**Corollary 2.2 (what "up to AC⁰" means)** [paper, refereed; the precise form is R4's]. Let

  PS_A := {(J, P, x) : ∂J ⊆ P, J ∧ x satisfiable},
  PS_B := {(J, P, x) : ∂J ⊆ P, J^c ∧ x satisfiable},

with J given by m bits, P by n bits and x in one-hot form.
1. **Fixed cut.** For J ⊆ [m], P = ∂J and τ ≡ II, the map Φ_J : x ↦ w(J, ∂J, x, II) sends each port
   to 0, 1 or a one-hot bit [x_v = h] (τ ≡ I gives negated bits). It is a projection, with
   Φ_J(U_J) ⊆ A_C and Φ_J(V_J) ⊆ B_C. So every separator of (A_C, B_C) of size S and depth h is,
   after relabelling its inputs, a function of the one-hot encoding of x ∈ G^{∂J}, of size S and
   depth h, that is 0 on U_J and 1 on V_J (arbitrary off the one-hot image). Its negation is a
   Craig interpolant of the cut.
2. **All cuts at once, forward.** The map (J, P, x) ↦ w(J, P, x, τ(J, P)), with type II for the pins
   that have a J-block and type I for the pins interior to J^c, has each output bit a function of
   O(Δ) input bits ([j′ ∈ J] for the blocks of v, [v ∈ P], [x_v = h]). It is an NC⁰ map at bounded
   Δ. So size Sep(PS_A, PS_B) ≤ size Sep(A_C, B_C) + poly(N), with depth + 2.
3. **Backward.** fail_A and fail_B (§1.5, with c_j ⊕ σ_j) and the decoded (J, P, x) (each bit an OR
   over at most Δ blocks of terms of width O(|G|)) have depth ≤ 3 and size poly(N). For a separator
   F of (PS_A, PS_B),

     Sep(A_C, B_C)(w) = fail_A(w) ∨ (¬fail_B(w) ∧ F(J, P, x)),

   so size Sep(A_C, B_C) ≤ size Sep(PS_A, PS_B) + poly(N), with depth + 3.
4. **Interpolants.** ∂J is computable from J in depth 2. A separator of the cut J (a function of
   x_{∂J}, 0 on U_J and 1 on V_J) also separates PS_A from PS_B for every P ⊇ ∂J. So, up to the same
   overheads, Sep(A_C, B_C) is the problem of computing F(J, x_{∂J}) such that ¬F(J, ·) is a Craig
   interpolant of the split (J(x_∂, y), J^c(x_∂, z)) for every J ⊆ [m] at once, J being part of the
   input. Every subset J counts, not only balanced cuts.

**Reading** [paper, refereed]. Separating the lived states from their complements is computing,
uniformly in J, an interpolant of the unsatisfiable system b cut into J and J^c along the shared
variables ∂J.

**Moving one constraint across the cut** [Lean: `lean/CutTransition.lean`; statements KC, Lean
LT]. Write Φ_J(y) for the cut state of Corollary 2.2(1), Con(j, a) for the ports of the label
(j, a) and Var(v, g) for those of (v, g), valid lessons or not.
- **Normal form** (`cutMap_eq_biUnion`). For every assignment z, Φ_J(z|_{∂J}) is the disjoint
  union of the Con(j, z|_j), j ∈ J, and of the Var(v, z_v), v interior to J.
- **Transition** (`cutMap_insert`, with three disjointness lemmas). For j ∉ J, Φ_{J∪{j}} is Φ_J
  plus Con(j, z|_j) plus the Var(v, z_v) of the variables that j closes, all pairwise disjoint.
  Φ_J(y) ⊆ Φ_{J′}(y′) iff J ⊆ J′ and y, y′ agree on ∂J ∩ ∂J′ (`cutMap_subset_cutMap_iff`).
- **Lived block** (`block_valid`, `cutMap_insert_sdiff_mem_arrowA_iff`). If z satisfies j, the
  added block is a family of at most 4 pairwise disjoint lessons of C_b; the added set is a
  packing union iff z can be changed on the private variables of j so as to satisfy j.
- **Fusion** (`cutMap_union`): for disjoint J₁, J₂, Φ_{J₁∪J₂} is Φ_{J₁} ⊔ Φ_{J₂} plus the Var
  lessons of the variables that the fusion closes.
- **Lesson commutation** (`sep_cutMap_insert_of_cutU`, `sep_cutMap_insert_of_cutV`). For every
  separator D and every z satisfying j: if z|_{∂J} ∈ U_J or z|_{∂J′} ∈ V_{J′}, then D takes the
  same value on Φ_J(z|_{∂J}) and on Φ_{J′}(z|_{∂J′}) (`LessonSwitch.separator_family`).
- **Freedom** (`cutMap_sigma_injective`, `exists_separator_cutMap`). If b is unsatisfiable,
  (J, y) ↦ Φ_J(y) is injective, and any values on the neutral cut states (in neither A_C nor B_C)
  are taken by some separator. So lesson commutation is the only relation that all separators
  share across cuts: on neutral states the interpolants of different cuts are unrelated.
- *Reading* (KC). An argument for (Sep) that uses only properties common to all separators is an
  argument cut by cut (Corollary 2.2(1)); the joint structure of the 2^m interpolants can enter
  only through circuit size. [checked; KC] On small Z₂, Z₃ and S₃ instances, 63–92% of the
  pinned cut points are neutral, and no instance (170 tested) has an order of the constraints
  without a neutral-to-neutral step.

**Z₃: the Gauss form is an interpolant** [paper, refereed]. Let λ be a Gauss certificate over F₃:
Σ_j λ_j row_j = 0 and Σ_j λ_j b_j = β ≠ 0, where row_j·x = x_{W(j,1)} + x_{W(j,2)} + x_{W(j,3)}. Put
ℓ_J(x) := Σ_{j∈J} λ_j (row_j·x − b_j).
- Its coefficient on an interior J-variable v is Σ_{j∋v} λ_j = 0, so ℓ_J depends on x_{∂J} only.
- It vanishes on U_J, and it equals −β on V_J, since ℓ_J + ℓ_{J^c} ≡ −β.
- So [ℓ_J ≠ 0] separates the cut: it is *an* interpolant (up to negation), not "the" interpolant.
  Uniformly in J it is one MOD₃ gate over ANDs of two literals [j ∈ J] ∧ [x_v = h].
- [checked; R4] 40 cuts of random unsatisfiable Z₃ systems, all boundary assignments: 0 violations.

**The closest antecedent: FPPR** [read by R4: introduction and §2]. Fleming–Pankratov–Pitassi–Robere
(arXiv 1703.02469) note that interpolation, as usually stated, is limited to split formulas, and
extend it to any unsatisfiable CNF and any partition of its variables, through the monotone
function CSP-SAT: its accepting inputs U(x) are the truth tables that are point indicators of an
assignment x, and its rejecting inputs V(y) are the truth tables of the non-violated tuples. They
prove monotone (real) circuit lower bounds for random d-CNFs in this way. §2 is the same kind of
reduction with the constraints split instead of the variables (shared variables ∂J), and with AC⁰
and AC⁰[p] in place of monotone circuits, uniformly in the cut. Hrubeš–Pudlák (FOCS 2017) is the
split random-CNF version [recalled]. (R4 identified FPPR as the closest prior art.)

## 3. The ladder host H_L: MOD_q through pins

**The host** (AC). Fix an even L ≥ 2. The variables are o, v_1, …, v_{L−1}, v′_1, …, v′_{L−1} and
u_1, …, u_L. With v_0 = v_L = v′_0 = v′_L := o, the constraints are

  j_i = (v_{i−1}, u_i, v_i),  j′_i = (v′_{i−1}, u_i, v′_i),  i = 1, …, L.

(AC's notes call the hub w; it is renamed o here, to avoid a clash with states.) For a ∈ G of order
q, the right-hand side b = b^{(a)} is e everywhere except b_{j′_L} = a. Let J := {j_1, …, j_L}. Then
J^c = {j′_1, …, j′_L} and ∂J = {o, u_1, …, u_L}.

- **Legality** [paper, refereed]. H_L is 3-uniform, with injective scopes (L ≥ 2), and every
  variable lies in a constraint. Δ = 4 at o and 2 elsewhere; n = 3L − 1, m = 2L,
  N = (2 + 3|G|)·2L. The pattern analysis needs |G| ≥ 3, which Z₃, S₃, A₄ and A₅ satisfy.
- **Widths** [paper, refereed; R4]. s_sat = m − 1: removing any constraint creates a private
  variable, and the rest peels, so every proper subset of the constraints is satisfiable [checked,
  by SAT, for Z₃, S₃, A₅ at L = 6 and A₅ at L = 10]. And s_exp(c) = O(1/c): a segment of t
  consecutive rungs (j_i, j′_i) has 2t constraints and only 4 variables that lie in exactly one of
  them. So H_L is far from expanding, and Theorem A of `DEGREE-INVARIANTS.md` gives nothing on it.
  **H_L satisfies every host hypothesis of the S2 theorems, which see the host only through s_sat,
  and none of the hypotheses of Theorem A.**

**Lemma 3.1** [paper, refereed]. For every G and every a ≠ e, b is unsatisfiable.

*Proof.* j_i and j′_i have the same middle variable u_i and the same right-hand side e for i < L, so
latin propagation from x_o and the x_{u_i} gives x_{v_i} = x_{v′_i} for i < L. Then j_L and j′_L
read x_{v_{L−1}} x_{u_L} x_o = e and = a. ∎ [checked: AC, brute force for Z₃ at L = 4; R4, by SAT,
above]

**Lemma 3.2** [paper, refereed, repaired: R4 corrected the displayed propagation]. Pin x_o = e,
x_{u_i} = e for odd i, and x_{u_{2k}} = a^{y_k} for k = 1, …, L/2, with y ∈ {0, 1}^{L/2}. The v_i
are free in J and the v′_i free in J^c; P = ∂J, and every pin has type II. Write w(y) for the
state. Then

  w(y) ∈ A_C iff Σ_k y_k ≡ 0 (mod q),  and  w(y) ∈ B_C iff Σ_k y_k ≡ 1 (mod q).

*Proof.* j_i gives x_{v_i} = (x_{v_{i−1}} x_{u_i})^{−1}. Everything lies in the abelian group ⟨a⟩,
so x_{v_{2k}} = a^{−S_k} and x_{v_{2k+1}} = a^{S_k}, with S_k := y_1 + ⋯ + y_k. So j_L reads
a^{S_{L/2}} = e, and, by the same propagation in J^c, j′_L reads a^{S_{L/2}} = a. Theorem 2.1 turns
this into membership. The bits y enter w(y) only through e_{u_{2k}, j_{2k}, a} = y_k and
e_{u_{2k}, j_{2k}, e} = ¬y_k: a projection. ∎

[checked] AC: exact membership in A_C and B_C by exact-cover search on the full A₅ curriculum, for
q = 2, 3, 5 and the Z₃ control, 32 states, 0 mismatches (re-run by R4). R4, with independent code, a
SAT-based exact cover and every y: Z₃ (L = 6, 8), Z₅ (L = 10), S₃ (q = 2 at L = 6; q = 3 at L = 6,
8), A₄ (q = 2, 3 at L = 6) and A₅ (q = 2 and q = 3 at L = 6, 8; q = 5 at L = 10), up to N = 3,640
ports and 73,740 lessons: 184 states, 0 mismatches. Residues outside {0, 1} lie in neither A_C nor
B_C, as they should.

**Theorem 3.3** [paper, refereed; (b) repaired; Håstad and Razborov–Smolensky recalled]. On
(H_L, b^{(a)}), with |G| ≥ 3:
- **(a) AC⁰.** If a has order 2 (G has an involution), every depth-h AC⁰ separator of (A_C, B_C) has
  size exp(Ω(L^{1/(h−1)})). For q = 2 the promise is vacuous (Σ_k y_k mod 2 ∈ {0, 1}), so the
  separator, composed with the projection of Lemma 3.2, computes PARITY of L/2 bits up to negation.
  Apply Håstad.
- **(b) AC⁰[p].** Let p be a prime and q a prime with q ≠ p and q | |G|; such a q exists iff G is
  not a p-group. Take a of order q (Cauchy). Every depth-h AC⁰[p] separator of (A_C, B_C) has size
  exp(Ω_{p,q}(L^{1/(2h)})) through probabilistic polynomials, or exp(Ω(L^{1/(2h+2)})) through
  Smolensky's circuit bound at depth h + 1.

Since N = (2 + 3|G|)·2L, L can be replaced by N for fixed G.

*The promise reduction for (b)* [paper, refereed; R4]. Let P be any solver of the promise problem
"Σy ≡ 0 versus Σy ≡ 1 (mod q)" (it outputs 0 on the first and 1 on the second). For q prime,

  MOD_q(y) = ∧_{c=1}^{q−1} ¬P(y^{×c}),

where MOD_q(y) = 1 iff Σy ≡ 0 (mod q), and y^{×c} is c copies of y, padded with zeros.
- If Σy ≡ 0, every query has sum ≡ 0 and is answered 0.
- If Σy ≡ r ≢ 0, the query with c ≡ r^{−1} (mod q) has sum ≡ 1 and is answered 1.
- This needs L/2 ≥ (q − 1)n′ for a MOD_q instance of n′ bits. It multiplies the size by q − 1 and
  adds one level. At the level of probabilistic polynomials it multiplies the degree by
  (q − 1)(p − 1) and the error by q − 1, so Smolensky's exp(Ω(n′^{1/(2h)})) survives, with constants
  that depend on p and q.
- For q = 3 one can also run Smolensky's dimension argument directly on the promise set, whose
  density 2/3 exceeds 1/2.
- [checked; R4] 0 errors for q = 3, 5, 7.

**What was repaired** (R4).
- AC stated (b) for every q ≠ p dividing the exponent of G. That is false for prime powers q = p^k,
  since MOD_{p^k} ∈ AC⁰[p]. Counterexample: G = Z₄, p = 2, a of order 4. Then "Σy ≡ 0 versus 1
  (mod 4)" is in depth-2 AC⁰[2], and Z₄ systems are solved by Gauss over Z₄ (Smith normal form),
  which gives an AC⁰[2] interpolant. The repair asks q to be prime. Exponent and order have the same
  prime divisors, so nothing else changes.
- AC's reduction MOD_q(y) = [P(y) = 0 ∧ P(y, 1) = 1] is correct only for q = 3. For q ≥ 5 and
  Σy ≡ r ∉ {0, 1, q − 1} both queries leave the promise: for q = 5, a solver that answers 0 on
  residue 2 and 1 on residue 3 makes the formula output 1 on Σy ≡ 2. [checked; R4: over all
  residue-level adversaries, the formula errs in 4 cases for q = 5, 32 for q = 7, and 0 for q = 3.]
  The (q − 1)-copy reduction above replaces it.
- R4 relied on no published statement for two residues: the known bounds cover the promise through
  the reduction, and for q = 2 there is no promise.

**Which groups** [paper, refereed]. A₅: every p (q = 3 for p = 2, q = 2 for p ≠ 2; q = 5 is not
needed). Z₃: every p ≠ 3. S₃, A₄ and Z₆: AC⁰[3] through q = 2, AC⁰[2] through q = 3. For a group of
odd order, (b) with any prime p ∤ |G| still gives an AC⁰ bound, with exponent 1/(2h), since
AC⁰ ⊆ AC⁰[p].

**Reading** [paper, refereed, repaired].
- **On some hosts the rungs are provable now.** AC's notes said "on arbitrary hosts". R4: there
  exist hosts, namely H_L (s_sat = m − 1, Δ = 4, s_exp = O(1)), on which the AC⁰ and AC⁰[p] rungs
  are provable now. Nothing is proved for all hosts, nor for random or expanding ones.
- The bound uses only an element of prime order q ≠ p, that is, "G is not a p-group". It does not
  use perfection, and it says nothing about A₅ beyond Smolensky.
- H_L is a handle host: the pinned problem is a holonomy along the ladder, the mechanism of the
  Barrington twin (channel W) of `TOPDOWN.md` §5 Q (AC's reading). On H_L the whole separation
  problem is in NC¹ [paper, sketch]: the pinned host has bounded treewidth, and the problem reduces
  to products of Boolean transfer matrices whose states are the |G|² pairs (x_{v_i}, x_{v′_i}) (R4;
  AC's draft counted |G| states).
- For De Morgan formulas, Lemma 3.2 with a of order 2 gives L_sep ≥ (L/2)² = N²/529,984 for A₅
  on H_L: PARITY through pins (`FORMULA-RUNGS.md` §5.1).
- Whether "G is not a p-group" is also necessary on H_L is not shown, and is not claimed.

## 4. Expanding hosts: what pins can build

### 4.1 Overdetermination [paper, refereed; the reading is heuristic]

- The free variables of a pinned split have all their constraints in J, or all in J^c, since
  ∂J ⊆ P.
- On a Δ-regular host, let F be the set of free variables of J, and f_j the number of free variables
  of j ∈ J. Then Σ_{j∈J} f_j = Δ|F|, so

    |F| − |J| = Σ_{j∈J} (f_j/Δ − 1) < 0  for Δ ≥ 4 and J ≠ ∅.

  For Δ = 3 it is ≤ 0, with equality iff every constraint of J has three free variables.
  [checked; R4: |F| < |J| on 20 of 20 random half-cuts of 4-regular hosts with n = 300]
- So the pinned free system is overdetermined. A free region can never be peeled from inside: no
  free variable is private before one of its Δ constraints is removed. The degree-2 path of H_L does
  not exist on a regular host.
- [heuristic] AC reads this as "U_J and V_J are sparse non-abelian codes in G^{∂J}". Counting gives
  no upper bound on |Sat(J)| without independence of the constraints, so this is a heuristic, not a
  statement (R4).

### 4.2 Undetermined cores are global [paper, refereed]

Let Δ = 4. Let F₀ be the set of free variables of J that unit propagation from the pins does not fix
(latin: two known values in a constraint fix the third), and J₀ the set of constraints of J that
meet F₀.
- Every constraint of J₀ has at least 2 variables in F₀, or propagation would fix the third. Every
  variable of F₀ has J-degree 4. So 4|F₀| ≤ 3|J₀|, and |vars(J₀)| ≤ |F₀| + |J₀| ≤ 1.75|J₀|.
- If every set I of at most s constraints has |vars(I)| ≥ (2 − δ)|I| with δ < 1/4, then F₀ ≠ ∅
  forces |J₀| > s. On random hosts s = Θ(n).
- For Δ > 4 the constant 1.75 improves to 1 + 3/Δ.

### 4.3 Long propagation chains [open]

4.2 does not exclude long propagation chains: iterated products of pins along a determination DAG.
AC sees them as the only remaining way to embed a word problem or MOD_q locally into U_J versus V_J
[heuristic]. On a random host each chain variable has Δ − 2 further constraints, which act as
consistency checks on the pins. AC could not make these checks vanish on a subcube.

## 5. AC⁰ on expanding hosts: the Braverman route

### 5.1 Braverman–Tal over the alphabet G [paper, refereed; Braverman and Tal recalled]

Let μ be k-wise uniform on G^n (any k coordinates are jointly uniform), and F an AC⁰ circuit of size
S and depth h on the one-hot encoding of G^n. Then

  |E_μ F − E_{U(G^n)} F| ≤ 2ε  whenever k ≥ (log(S′/ε))^{O(h)}, with S′ = S + poly(n).

*Proof.*
- Encode each coordinate by r = ⌈log₂ n⌉ + 7 bits. Let φ : {0,1}^r → G map the first
  |G|·⌊2^r/|G|⌋ values evenly onto G, and let good(z) say that every block lies in that range. Then
  Pr[good] ≥ 1 − n|G|/2^r ≥ 1 − |G|/128 ≥ 1/2 for |G| ≤ 60; for larger G take
  r = ⌈log₂ n⌉ + ⌈log₂|G|⌉ + 1. good and the one-hot decoding have depth 2 and size poly(n).
- F″(z) := good(z) ∧ F(onehot(φ(z))) has size S + poly(n) and depth h + 2.
- Lift μ to μ̃: draw x from μ, and each block z_i uniformly in φ^{−1}(x_i) within the range. Put
  λ := Pr[good]·μ̃ + (1 − Pr[good])·(U | ¬good), with U uniform on {0,1}^{rn}. Any k blocks of μ̃
  are distributed as under U | good, and U = Pr[good]·(U | good) + Pr[¬good]·(U | ¬good). So any k
  blocks of λ are distributed as under U, and λ is k-wise independent on bits.
- E_λ F″ = Pr[good]·E_μ F and E_U F″ = Pr[good]·E_{U(G^n)} F. Braverman, with Tal's bound
  k = (log(S′/ε))^{O(h)}, gives |E_λ F″ − E_U F″| ≤ ε. Divide by Pr[good] ≥ 1/2. ∎

[checked; R4] An exact rational computation for G = Z₃, n = 3 and μ uniform on {x₁ + x₂ + x₃ = 0},
which is 2-wise uniform: λ has mass 1 and is exactly 2-wise independent on the 6 bits, and not
4-wise, as expected.

**Almost k-wise** (R4). AC noted that "almost k-wise" independence would not do. That refers to
Aaronson's multiplicative notion: ECCC TR25-058 (Alekseev, Göös et al.) shows that the generalised
Linial–Nisan conjecture is false for DNFs [recalled, abstract]. Additive δ-almost k-wise
independence with δ ≤ n^{−k} is still fine (Alon–Goldreich–Mansour) [recalled].

### 5.2 k-uniform cuts give AC⁰ bounds [paper, refereed, repaired]

**Definition.** A pair (H, b), with b unsatisfiable, has a *k-uniform cut* if some J ⊆ [m] has both
proj_{∂J} Unif Sat(J) and proj_{∂J} Unif Sat(J^c) k-wise uniform on G^{∂J}.

**Theorem 5.2.** If (H, b) has a k-uniform cut, every depth-h AC⁰ separator of (A_C, B_C) has size
at least exp(k^{Ω(1/h)}) − poly(N).

*Proof.* Compose the separator with the projection Φ_J of Corollary 2.2(1). The result F′ has
E F′ = 0 under μ_A := proj_{∂J} Unif Sat(J), which lives on U_J, and E F′ = 1 under
μ_B := proj_{∂J} Unif Sat(J^c), which lives on V_J. By 5.1 both expectations are within 2ε of
E_{U(G^{∂J})} F′, so 1 ≤ 4ε unless k < (log(S′/ε))^{O(h)}. Take ε = 1/8. ∎

**The repair** (R4).
- AC stated the hypothesis as a property of the host: "if the host has a cut J such that …, then
  for every unsatisfiable b". But Sat(J) and Sat(J^c) depend on b, and for non-abelian G so does the
  k-wise uniformity of their boundary projections.
- Example [checked; R4]. G = S₃, the constraints (4, 3, 0), (4, 5, 2), (3, 1, 2), (3, 2, 4) on the
  variables 0, …, 5, projected onto K = {0, 1, 5}. With b ≡ e the projection of the uniform measure
  on the 36 solutions is 2-wise uniform on K. Changing the fourth right-hand side to a transposition
  keeps 36 solutions, but the pair (0, 1) then takes only 24 of its 36 values.
- So the hypothesis is on the pair (H, b). For abelian G it does not depend on b once Sat(J) and
  Sat(J^c) are nonempty: the projections are then cosets of fixed subgroups, and a coset is k-wise
  uniform iff its subgroup is [paper, refereed; R4].
- The hypothesis has two sides, J and J^c.

Theorem 5.2 holds for Z₃ as well: no calibration is needed at AC⁰, where no abelian twin lies in the
class (§7.4).

### 5.3 Why k-wise indistinguishability does not suffice [paper, refereed for the duality; literature read or recalled]

- **Indistinguishability does not fool AC⁰.** By BIVW, Corollary 1.3 [read], a Boolean function f
  admits k-wise indistinguishable distributions on f^{−1}(0) and f^{−1}(1) iff its threshold degree
  exceeds k. With Aaronson–Shi this gives Ω̃(n^{2/3})-wise indistinguishable pairs over bits that
  AC⁰ tells apart, and (n − n/polylog n)-wise ones over the alphabet {0,1}^{poly(n)}. BDFIKS
  [recalled]: Ω(√n)-wise indistinguishable pairs samplable by maps of degree O(log n) are told apart
  by OR.
- **Update** (R4). With Sherstov–Wu (threshold degree Ω(n^{1−ε}) in AC⁰) and BIVW Corollary 1.3,
  n^{1−ε}-wise indistinguishable pairs are perfectly told apart by AC⁰. AC's notes still had n^{2/3}
  here.
- **Duality** [paper, refereed]. By Gordan's alternative, k-wise indistinguishable μ_A on A_C and
  μ_B on B_C exist iff the threshold degree of the promise pair (A_C, B_C) exceeds k. This rules out
  only separators of threshold degree ≤ k, such as circuits of approximate degree ≤ k. For AC⁰ that
  means near-linear size: linear-size depth-h AC⁰ has approximate degree Õ(N^{1−2^{−h}}) (BKT
  [recalled]).
- For formulas the duality does give a bound: k-wise indistinguishable μ_A and μ_B force
  L_sep = Ω(k²) (BBCMW and Reichardt). Their existence, (TD), follows from (K); at
  k = N^{1/2+ε} it would give L_sep = Ω(N^{1+2ε}), and it is open (`FORMULA-RUNGS.md` §§4.2–4.3).
- So the uniformity of the pins (Braverman), not equality of moments, carries the AC⁰ rung (AC; the
  logic is confirmed by R4).

### 5.4 Do k-uniform cuts exist? [conjecture; false w.h.p. for |G| even (5.5)]

**(K)** [conjecture; false w.h.p., §5.5] On random 4-regular hosts with random unsatisfiable b
(G = A₅), some cut J has proj_{∂J} Unif Sat(J) and proj_{∂J} Unif Sat(J^c) both k-wise uniform,
with k = n^{Ω(1)}. AC expects k = Θ(n). By Theorem 5.2, (K) would give the AC⁰ rung on such
hosts, with size exp(n^{Ω(1/h)}).

**Status** (after 5.5). **(K) is false w.h.p.** (KM, refereed by R14). On random 4-regular hosts,
with probability 1 − O(1/n), every cut has min(L_J, L_Jc) ≤ 5. For |G| even, A₅ included, a
cheapest closing tree then maps onto a tree or a tight cycle of at most three constraints, which
kills 5-wise uniformity of that side for every b. So k ≤ 4 for every cut and every b, and
two-sided peeling gives k ≤ 4 for every G. The result is asymptotic (failure probability about
100/n) and specific to this host model. Still open: |G| odd on unconditioned random hosts (tight
3-cycles are uniform there); other host families; k ≤ 3 asymptotically (it holds on KS's 26
hosts); (TD). The caps below remain the best results off random hosts.

*Status before KM's result* (after 5.5 and its erratum). (K) was open. Every certificate of k-wise
uniformity valid
for all b, with both sides satisfiable for all b, stops at k ≤ max(11, n/39): for peeling on every
4-regular host, and for all such certificates under incidence girth > 20, or w.h.p. on random hosts
when |G| is even. These caps were k ≤ 11 before KP's Theorem A was found false; k ≤ 11 is now
open, even for peeling (Corollary A). For a fixed random b a witness is not excluded; it needs
|∂J| ≤ 5n/13, an excess t_J + t_Jc ≥ 2k − (|∂J| − n/3) (so sides with 2-cores once k > n/39),
and w.h.p. k ≤ 0.1385·n for A₅ (Corollary B′, corrected), which caps the constant in AC's
expectation.

- **Abelian groups: a code statement.** For Z₃ and one side J, k + 1 is the least ∂J-weight (the
  number of boundary variables with a nonzero coefficient) of a nonzero implied boundary form
  Σ_{j∈J} λ_j eq_j, where λ satisfies Σ_{j∋v} λ_j = 0 at every free variable v: an LDPC-type dual
  distance.
- **Peeling fails on random half-cuts.** By 4.1 free variables are never private. A random half-cut
  has about 67% of its J-constraints with all three variables on ∂J, and each such constraint
  already kills 3-wise uniformity [checked; R4: 0.677 on 20 random half-cuts with n = 300, against
  (7/8)³ = 0.670]. So a random half-cut is not 3-uniform. For peeling on chosen cuts, 5.5 proves
  only k ≤ max(11, n/39) on every 4-regular host (R7, after the erratum to KP's Theorem A);
  KP's Corollary A, that two-sided peeling never certifies k ≥ 12, is open. Exact search finds
  min(d_J, d_Jc) ≤ 3 on every host tested (n ≤ 90), so peeling looks weak, but no proof excludes
  it for k = n^{Ω(1)}.
- **A partial result** [paper, refereed as a counting lemma]. Suppose that every J-constraint has at
  most one variable in ∂J, that the J-constraints meeting ∂J are pairwise disjoint, and that every
  set I of at most s constraints has |vars(I)| ≥ (2 − δ)|I| with δ < 1/5. Then every I ⊆ J with
  |I| ≤ s has a free private variable. So every set of at most s constraints of J peels through free
  variables.
  - *Proof.* Let ∂₁I be the set of variables in exactly one constraint of I; |∂₁I| ≥ (1 − 2δ)|I|.
    Suppose all of them lie in ∂J. Then at least (1 − 2δ)|I| constraints of I carry one; call them
    I₁, and put I₀ := I ∖ I₁. The two other variables of a constraint of I₁ are not private, and the
    constraints of I₁ are pairwise disjoint, so these variables need incidences in I₀:
    2|I₁| ≤ 3|I₀| ≤ 6δ|I|. With |I₁| ≥ (1 − 2δ)|I| this is impossible for δ < 1/5. ∎
  - *Scope* (R4). For abelian G the lemma means that a failure of k-wise uniformity must involve
    more than s constraints: for Z₃, every implied boundary form has λ-support > s, since a free
    private variable kills its λ_j. For non-abelian G there is no such reading, and none is proved.
    The lemma treats one side of the cut (J, not J^c), and it does not bound the boundary weight of
    forms with large support. The notes do not show that cuts with its hypotheses exist on random
    hosts.
- **Missing.** Large supports (|I| > s), where expansion says nothing: a global statement of the
  code-distance type, which AC compares to the closure step of Theorem A [heuristic].

### 5.5 Obstructions to (K) [paper, refereed; Theorem A false; Lean in part; (K) false w.h.p.]

This is the attack on (K) by collaborators KP, KN, KL, KA and KB, refereed by R5. Here [paper,
refereed] means proved on paper by the collaborator named and checked step by step by R5, with
R5's repairs included; arguments marked R5 are R5's own. Where a collaborator and R5 differ, R5's
version is given, and the repair is said. R5 re-ran most computations with code independent of
the collaborators'; the exceptions are marked. **The outcome of that attack is a set of
obstructions, not a refutation;** the refutation of (K) on random hosts for |G| even came later,
from KM's first moment (refereed by R14), in the block after KS's exact search.

**Erratum** (2026-12-10). KP's Theorem A below is false. Collaborator LK found this while
formalising the section in Lean (`lean/KUniform.lean`), with an explicit counterexample; R5 had
missed it. Referee R7 re-checked the counterexample with independent code (`kp_theoremA_cex.py`),
located the failing step, and corrected every statement that used Theorem A; arguments marked R7
are R7's own. In short: Lemmas 1–3 stand (in Lean); Theorem A is replaced by the weaker
|∂J| ≤ n/3 + τ₅/12, hence |∂J| ≤ 5n/13; Corollary A is open; Theorem B, the repaired Theorem C and
Corollary B′ hold with weaker constants. Certificates of k-wise uniformity valid for every b stop
at k ≤ max(11, n/39), and k ≤ 11 is open; (K) for a fixed random b is open ("What is left of
(K)", at the end). KP's Theorem A is unrelated to Theorem A of `DEGREE-INVARIANTS.md` (closure
designs for q ∤ |G|), cited elsewhere in this file, which is not affected.

**Notation** (KP's, with the symbols of this file).
- Fix a cut J and a side S ∈ {J, J^c}. A variable is *S-free* if all its constraints lie in S;
  F_S is the set of S-free variables. For I ⊆ S, ∂₁I is the set of variables in exactly one
  constraint of I, the *private* variables of I (KP writes P(I)).
- I is *stuck* if ∂₁I ⊆ ∂J: no S-free variable is private to I. S itself is stuck, since an S-free
  variable lies in Δ ≥ 2 constraints of S.
- The *stopping distance* of S is d_S := min{|∂₁I| : ∅ ≠ I ⊆ S, I stuck}. So d_S ≤ |∂₁S| ≤ |∂J|.
- A constraint of S is *f_i* if it has exactly i S-free variables, hence 3 − i boundary variables.
  The *f2 graph* Γ_S has vertex set F_S and one edge per f2 constraint, joining its two free
  variables.
- The *2-core* of S is what remains after repeatedly deleting a constraint that has a variable in
  no other remaining constraint. S is *2-core-free* if nothing remains (S peels from ∅).
- The *excess* of S is t_S := log_{|G|} |Sat_b(S)| − (|vars(S)| − |S|). Each assignment satisfies S
  for exactly one b, so the average of |Sat_b(S)| over b is |G|^{|vars(S)| − |S|}. So t_S measures,
  on a log scale, how far |Sat_b(S)| lies above its average over b. t_S = 0 on 2-core-free sides
  (by (PEEL) below). For G = Z_p and Sat_b(S) ≠ ∅, t_S is the dimension of the internal
  dependencies of S (λ ∈ F_p^S with Σ_{j∋v} λ_j = 0 at every variable v).
- k_S is the largest k for which proj_{∂J} Unif Sat_b(S) is k-wise uniform.
- The *incidence girth* is the girth of the bipartite graph of variables and constraints. Hosts are
  3-uniform with injective scopes.

**(PEEL) and two-sided (K_peel)** [paper, refereed; the literature recalled; Lean: (PEEL)
`card_extensions_eq`, uniformity `bilateral_kwise_uniform`, the counting bound
`counting_bound_kPeel`].
- **(PEEL).** Let K be any set of variables, and suppose J *peels relative to K*: repeatedly
  deleting a constraint that has a variable v ∉ K in no other remaining constraint empties J. Then
  for every finite group G, every b and every x ∈ G^K, exactly |G|^{|vars(J)∖K| − |J|} solutions of
  J extend x.
  - *Proof.* Induction on |J|. Let j be the first constraint deleted and v ∉ K its private
    variable. Given a solution of J ∖ {j} that extends x, the other new variables of j outside K
    are free, and v is then unique: in x_a x_b x_c = b_j any two factors fix the third, whatever
    the slot. ∎
  - Only latinity in each slot and injective scopes are used. K ⊆ ∂J is not needed (R5).
  - The sets I ⊆ J with ∂₁I ⊆ K (*K-stuck* sets) are closed under union. So peeling ends at the
    largest K-stuck set, in any order, and J peels relative to K iff no nonempty I ⊆ J has
    ∂₁I ⊆ K.
- **Two-sided (K_peel).** min(d_J, d_Jc) > k. Then both sides peel relative to every K ⊆ ∂J with
  |K| ≤ k. So both boundary projections are k-wise uniform, and both Sat_b are nonempty, for every G
  and every b. It is a property of the host and the cut alone.
- **Literature** [recalled]. (PEEL) is the closure lemma of Benabbas–Georgiou–Magen–Tulsiani
  (BGMT; ToC 2012, Lemma 3.2 / Claim 3.3) and of Kothari–Mori–O'Donnell–Witmer (KMOW; arXiv
  1701.04521, Definitions 5.1–5.3 and the proof of Theorem 5.12), for arity 3 and pairwise uniform
  predicates. In KMOW's form the K-marginal of Unif Sat(J) is uniform plus correction terms indexed
  by the K-stuck sets; (K_peel) says that there is no such term. (PEEL) is not new.
- **The counting bound** [paper, refereed]. Suppose min(d_J, d_Jc) > k. Then |∂J| ≥ d_S > k, and
  both sides peel relative to any K ⊆ ∂J with |K| = k. Each step consumes a distinct private
  variable outside K, so |vars(S)| − k ≥ |S| on each side. Since
  |vars(J)| + |vars(J^c)| = n + |∂J|,

    n + |∂J| − 2k ≥ m,  hence  |∂J| ≥ m − n + 2k = n/3 + 2k on 4-regular hosts (m = 4n/3).

  For k ≥ 3, counting boundary incidences also gives at least m₀ + 8k constraints with exactly two
  boundary variables, where m₀ counts those with none (checked by R5). This is the boundary
  identity 4|∂J| − m = 2e₀ + e₁ − e₃ below, with e₀ = 0 for k ≥ 3. In Lean the counting bound is
  `n + 6k ≤ 3|∂J|` on 4-regular hosts with n ≥ 1, where k ≤ |∂J| follows from degrees ≥ 2.

**Theorem A and Corollary A (KP): Theorem A is false, Corollary A is open** [closing costs and
Lemmas 1–3: paper, refereed, and Lean; Theorem A: false (erratum by LK, checked by R7); corrected
bounds: LK's in Lean, R7's on paper; Corollary A: open].
- **Closing costs.** Fix a side S. For an incidence (v, j) with j ∈ S, put c(v, j) := 1 if
  v ∈ ∂J. If v is S-free, put c(v, j) := min_{j′ ∋ v, j′ ≠ j} Σ_{u ∈ j′, u ≠ v} c(u, j′), as the
  greatest fixed point in ℕ ∪ {∞}, the limit of the iteration from ∞ (∞ if no finite closing
  exists; the least fixed point would be wrong, e.g. 0 on a cycle of free variables; corrected by
  R11). Then cost(j) := Σ_{v∈j} c(v, j) is the least
  cost |∂₁I| of a finite stuck tree containing j in the universal cover of the incidence graph.
  Put L_S := min_{j∈S} cost(j). [Lean: `closeCost`, `cost`, `Lside`.]
- **Lemma 1.** d_S ≤ L_S. The image in the host of a stuck tree of the cover is a stuck set of no
  larger cost: the covering map is bijective on stars, so a free variable keeps two constraints,
  and a variable of degree 1 in the image is a boundary variable with a private lift. No girth is
  used. [Lean: `lt_Lside_of_kPeel`, d_S > k ⇒ L_S > k.]
- **Lemmas 2 and 3.** Let v be S-free and s₁ ≤ s₂ ≤ s₃ ≤ s₄ the four values
  Σ_{u ∈ j′, u ≠ v} c(u, j′) over its constraints j′. Then c(v, j) = s₁ except at one argmin j_b,
  where it is s₂, and s₁ + s₂ = cost(j_b) ≥ L_S. Fix θ ≥ 3 with 3θ − 2 ≤ L_S. Call v a *core* if
  s₁ ≥ θ and a *terminal* otherwise. Charging the incidences with c ≥ θ gives, on each side,

    |S| ≤ 2|F_S| − τ_S + (3/2)·τ_S(θ),

  with τ_S the number of terminals and τ_S(θ) the number of those with s₁ ∈ [⌈θ/2⌉, θ − 1]. (τ here
  counts terminals; it is unrelated to the types τ of §2.) [Lean: `lemma3`, degree 4, every
  θ ≥ 3.] The count τ_S depends on θ. Below, τ(θ) and τ_θ are the numbers of terminals and of
  terminals of scale θ at the threshold θ, summed over the two sides. Every s(v, j′) is ≥ 2, so
  τ_3 = τ(3): at θ = 3 every terminal has scale 3.
- **Theorem A, as KP stated it** [false]. Let every variable have degree ≥ 3, and let J be a cut
  with min(L_J, L_Jc) ≥ 13. Then Σ_{v∈∂J} deg(v) ≤ m. On 4-regular hosts, |∂J| ≤ n/3 − τ/8, with
  τ := τ_J + τ_Jc.
  - *KP's proof* (4-regular). θ = 3 and θ = 5 satisfy 3θ − 2 ≤ 13, and their intervals [2, 2]
    and [3, 4] are disjoint, so one of them has τ_J(θ) + τ_Jc(θ) ≤ τ/2. Adding Lemma 3 over the
    two sides for that θ gives m ≤ 2(n − |∂J|) − τ/4. R5 checked it and re-derived a version for
    general degrees.
  - *The failing step* (LK; R7). Lemma 3 at θ involves τ(θ), not one fixed τ. The disjointness
    gives τ_3 + τ_5 ≤ τ(5). If τ_5 ≤ τ(5)/2, Lemma 3 at θ = 5 gives |∂J| ≤ n/3 − τ(5)/8, as
    claimed. Otherwise τ_3 < τ(5)/2 and the proof takes θ = 3, where Lemma 3 gives only
    m ≤ 2(n − |∂J|) + τ(3)/2 (since τ_3 = τ(3)), that is 12|∂J| ≤ 4n + 3τ(3): above n/3 as soon
    as τ(3) > 0. The proof treats this branch with τ(5) in place of τ(3). Lemma 3 itself is
    correct.
- **The counterexample** (LK) [checked: by LK, also with R5's cost code; by R7, with independent
  code, `kp_theoremA_cex.py`, N = 4 and 8]. For every N divisible by 4: a 4-regular host with
  injective scopes, n = 2919N/4 and m = 973N, and a cut with L_J = 13, L_Jc = ∞ and
  3|∂J| = n + 3N/4 (N = 4: n = 2919, |∂J| = 974 > n/3 = 973).
  - *Side J.* N f1 constraints (T, b, b′); 3N free variables T₃ in (T₃, b, T); 9N free variables
    T₄ in (T₄, b, T₃); 27N cores w in (w, b, T₄); 81N free variables u, each in one (w, u, b) and
    in three constraints (u, u′, b) along a cubic graph. Every b is a fresh boundary variable, of
    J-degree 1. So s₁ = 2, 3, 4, 5, 6 on T, T₃, T₄, w, u.
  - *Side J^c.* Only f2 constraints, along a 4-regular graph on 3|∂J|/2 free variables; every
    boundary variable lies in three of them. Closing never ends, so L_Jc = ∞.
  - Here τ(3) = N ≤ τ(5)/2 = 13N/2, so KP's proof takes θ = 3, where Lemma 3 is an equality on
    both sides and gives exactly 3|∂J| = n + 3N/4. At θ = 5, 3τ_5 = 36N > 2τ(5) = 26N.
  - The script builds a deterministic instance (the cubic graph a Möbius ladder) and computes the
    closing costs from the definition by two methods.
  - It does not touch Corollary A. d_Jc = 0: J^c is stuck and has no private variable. d_J is at
    most the girth of the f2 graph of J (a cycle of length ℓ is a stuck set of cost ℓ): 4 in the
    script's instance.
- **What remains true** [R7 unless marked]. Let e_i count the f_i constraints of both sides.
  - *The boundary identity* [paper; KP's count, checked by R5]. With injective scopes, counting
    boundary incidences constraint by constraint gives Σ_{v∈∂J} deg(v) − m = 2e₀ + e₁ − e₃ for
    every cut; on 4-regular hosts, |∂J| − n/3 = (2e₀ + e₁ − e₃)/4. So Theorem A claimed e₁ ≤ e₃
    whenever min(L_J, L_Jc) ≥ 13 (e₀ = 0 once L ≥ 4). The counterexample has e₁ = N, e₃ = 0.
  - *Lemma 3 on both sides* [Lean: `boundary_bound`, `three_mul_boundary_le_of_scale`; LK]. On a
    4-regular host with injective scopes, θ ≥ 3 and L_J, L_Jc ≥ 3θ − 2 give
    12|∂J| + 6τ(θ) ≤ 4n + 9τ_θ, hence |∂J| ≤ n/3 when 3τ_θ ≤ 2τ(θ). This is Theorem A on the
    cuts that satisfy this scale condition for some admissible θ.
  - *θ = 3* [Lean: `boundary_bound_three`; LK]. L_J, L_Jc ≥ 7 give 12|∂J| ≤ 4n + 3τ(3). Since
    τ(3) = e₁ (the free variables of f1 constraints, distinct once L ≥ 5) and e₀ = 0, this is the
    boundary identity together with e₃ ≥ 0 (R7). It is attained by the counterexample, where
    e₃ = 0, and it adds nothing to the identity.
  - **Corrected Theorem A** [paper, R7, from `boundary_bound` at θ = 3 and θ = 5; Lean:
    `theoremA_corrected`, `thirteen_mul_boundary_le`; LK2].
    On a 4-regular host with injective scopes, if min(L_J, L_Jc) ≥ 13, then

      12|∂J| ≤ 4n + τ₅,  that is  |∂J| ≤ n/3 + τ₅/12,  and so  |∂J| ≤ 5n/13,

    where τ₅ := τ_5 counts the free variables (of both sides) with s₁ ∈ {3, 4}.
    - *Proof.* By Lemma 2, s₁ + s₂ = cost(j_b) ≥ 13 at every terminal, so the terminals at θ = 5
      are those at θ = 3 (s₁ = 2) and those of scale 5 (s₁ ∈ {3, 4}), disjointly:
      τ(5) = τ(3) + τ₅. Twice the bound at θ = 3 plus the bound at θ = 5 gives
      36|∂J| ≤ 12n + 3τ₅. Finally τ₅ ≤ n − |∂J| gives 13|∂J| ≤ 5n. ∎
    - In Lean (`card_terminals_five`), the decomposition τ(5) = τ(3) + τ₅ needs only L_S ≥ 7 on
      each side and degrees ≥ 2 (`exists_bad_of_terminal_three` gives the case s₂ ≥ 11 above).
    - Equivalently 3(e₁ − e₃) ≤ τ₅; Lemma 3 at θ = 5 alone reads 3e₁ ≤ e₃ + τ₅.
    - On the counterexample, 12|∂J| = 2922N ≤ 4n + τ₅ = 2931N.
  - So the largest |∂J| over cuts with min(L_J, L_Jc) ≥ 13 on 4-regular hosts lies between
    n/3 + n/2919 (the counterexample) and 5n/13. The general-degree form of Theorem A is false
    (the counterexample is a case of it), and nothing replaces it here.
- **Corollary A (KP)** [open; KP's proof used Theorem A]. On every 4-regular host, every cut has
  min(d_J, d_Jc) ≤ 12, so (K_peel) holds for no k ≥ 12.
  - *KP's proof.* min(d_J, d_Jc) ≥ 13 gives min(L_J, L_Jc) ≥ 13 (Lemma 1), hence |∂J| ≤ n/3
    (Theorem A), while the counting bound with k = 12 needs |∂J| ≥ n/3 + 24. The middle step
    fails. R5's addition, that min(L_J, L_Jc) ≥ 13 contradicts (K_peel) for every k ≥ 1, falls
    with it.
  - *What is proved* [Lean: `corollaryA_count`, `corollaryA_of_scale`; LK]. On a 4-regular host
    with injective scopes and n ≥ 1, (K_peel) at k = 12 on both sides forces
    6τ(5) + 288 ≤ 9τ_5, that is τ₅ ≥ 2e₁ + 96. So Corollary A holds on every cut with
    3τ_5 ≤ 2τ(5).
  - **The peeling cap** [paper, R7; Lean: `peeling_cap`, `le_max_of_kPeel`; LK2]. (K_peel) at
    k ≥ 12 gives L_J, L_Jc ≥ 13, so the corrected Theorem A and the counting bound give
    2k ≤ |∂J| − n/3 ≤ τ₅/12, with τ₅ ≤ n − |∂J| ≤ 2n/3 − 2k.
    So 24k ≤ τ₅ and 26k ≤ 2n/3: two-sided peeling certifies at most k ≤ max(11, n/39) on every
    4-regular host with injective scopes, and k ≥ 12 needs τ₅ ≥ 24k. Theorem A′ below sharpens
    it; k ≤ 11 is open on hosts with n ≥ 612.
  - **Theorem A′ and the multiscale peeling bound** [paper, KX; Lean: `theoremA_prime`,
    `multiscale_boundary_le`, `fiftyone_mul_le_of_kPeel`, `not_kPeel_twelve`,
    `multiscale_peeling`, `kPeel_log_bound`; LK3]. Put X := |∂J| − n/3 and let τ(θ) count the
    terminals at θ on both sides.
    - τ(3) ≥ 4X by the bound at θ = 3. If L_S ≥ θ + ⌈θ/2⌉ − 1 on both sides, the terminals of
      scale θ are the terminals at θ that are not terminals at ⌈θ/2⌉ (`scaleTerminals_eq_sdiff`,
      which generalises τ(5) = τ(3) + τ₅). With Lemma 3 at θ this gives
      τ(θ) ≥ 4X + 3τ(⌈θ/2⌉) when L_J, L_Jc ≥ 3θ − 2 (`scale_step`).
    - Along θ_i = 2^{i+1} + 1, so that ⌈θ_i/2⌉ = θ_{i−1}: τ(θ_i) ≥ 2(3^{i+1} − 1)X, while
      τ(θ_i) ≤ 2n/3 − X. With M_i := 2·3^{i+1} − 1, L_J, L_Jc ≥ 3·2^{i+1} + 1 give
      3M_i|∂J| ≤ (M_i + 2)n: 15|∂J| ≤ 7n at L ≥ 7, **51|∂J| ≤ 19n at L ≥ 13** (better than
      5n/13), 159|∂J| ≤ 55n at L ≥ 25.
    - Peeling. Two-sided (K_peel) with k ≥ 12 forces 51k ≤ n, so k ≤ max(11, n/51), and
      Corollary A holds on every such host with n < 612. With k ≥ 3·2^{i+1} it forces
      3kM_i ≤ n (k = 24: n ≥ 3816), and `kPeel_log_bound` gives k·3^{⌊log₂(k/3)⌋+1} ≤ n: two-sided
      peeling certifies only k = O(n^{log 2/log 6}) = O(n^{0.387}).
    - This still allows k = n^{Ω(1)}, which is what Theorem 5.2 needs. The constants of Theorems
      B and C and Corollary B′ below keep R7's values; KX's sharper constants (n/51 and 0.1325·n)
      are not refereed (R10 re-read their arithmetic and found no error).
  - *One side is not enough* [paper; R7; large-girth covers recalled]. Every finite graph has
    finite covers of arbitrarily large girth [recalled]. Lift the incidence graph of LK's host to
    one of incidence girth ≥ 26, with J lifted to its preimage. Degrees, injective scopes, closing
    costs and |∂J|/n do not change. On the lifted side J every constraint has a boundary variable
    of J-degree 1 and there is no f3 constraint, so a stuck set costs at least its number of
    constraints. It has ≥ 13 of them if its f2 graph has a cycle, and costs ≥ L_J = 13 if it is a
    forest (prune each tree component to a closing tree). So d_J ≥ 13 and L_Jc = ∞ while
    |∂J| > n/3; d_Jc = 0 still. A proof of Corollary A must use the stopping distance on both
    sides, not only the closing costs.
  - *What a counterexample needs* [paper; R7]. Let p_i^S count the boundary variables of
    S-degree i. Then |vars(S)| − |S| = (p₁^S − p₃^S)/2 + (2e₀^S + e₁^S − e₃^S)/4 on each side,
    the counting bound asks ≥ k on each side, and p₁^J = p₃^Jc. So the side with p₁^S ≤ p₃^S
    needs e₁^S − e₃^S ≥ 4k + 2(p₃^S − p₁^S) ≥ 48, and both sides need p₁^S ≥ d_S ≥ 13 (S is
    stuck, and ∂₁S is the set of boundary variables of S-degree 1). Moreover L_S ≥ 13 keeps the
    free variables of distinct f1 constraints at distance ≥ 9 in the f2 graph Γ_S (a path of
    length D between two of them closes a stuck tree of cost ≤ D + 4). This suggests hosts with n
    in the thousands, far beyond the exact searches [heuristic].
  - [checked; R7] Simulated annealing over 4-regular hosts and cuts (moves: move a constraint
    across the cut, or swap two variable slots between constraints; score min(d_J, d_Jc), then
    d_J + d_Jc; d_S exact by MILP; scopes not forced injective), n = 30, 45 (two seeds) and 60,
    about 26 minutes per run (thousands of steps, the run budget, not convergence): every run
    reaches min(d_J, d_Jc) = 3 within 901 steps and none exceeds it. This agrees with the exact
    searches below and says nothing about the hosts with n in the thousands suggested above.
- **How sharp** (R5, before the erratum; corrected by R7).
  - R5's all-f2 example (every constraint with exactly one boundary variable; L_J = L_Jc = ∞ and
    |∂J| = m/4 = n/3) shows that n/3 is attained. R5 called the bound n/3 optimal; the
    counterexample exceeds it. There d_J and d_Jc are at most the girths of the f2 graphs,
    O(log n): L and d can differ enormously.
  - R5's "12/13 is a proof artefact" referred to Theorem A and is withdrawn with it. The value
    found numerically for max min(d_J, d_Jc) is 3 for n ≥ 30, and 2 on some smaller hosts (exact
    search below).
  - [checked; R5] Lemma 3 on 973 random one-sided structures (195 with L_S ≥ 7), every admissible
    θ: the identities of Lemma 2 hold, and the largest slack is −2, or −1 under a local search
    that maximises it. 12 perturbation runs of 1,200 steps from all-f2 sides (slack 0, L = ∞) never
    exceed 0. A local search maximising min(L_J, L_Jc) on random hosts (n = 60, 90, 150, 240, up to
    20,000 steps) never exceeded 4. This is not the maximum: on the hosts of KS's exact search
    (below), min(L_J, L_Jc) = 5 is attained on 20 of 26 hosts with n = 60 to 300, and 6 on none
    [checked; KS, re-checked by R11]. R5 concluded that a direct test of Theorem A was vacuous (it
    still is: min(L_J, L_Jc) ≤ 5 < 13 there); LK's explicit construction meets its hypothesis and
    violates its conclusion.

**Beyond peeling: Lemma 4 and Theorem B (KP)** [paper, refereed; the girth 20 and the random-host
verdict are R5's; (1), (2) and the 2-core-free case corrected by R7 after the erratum].
- **Lemma 4.** If I ⊆ S is stuck and its incidence graph is a tree, with cost c = |∂₁I|, then for
  every G and every b, proj_{∂₁I} Sat_b(S) ≠ G^{∂₁I}. So proj_{∂J} Unif Sat_b(S) is not c-wise
  uniform.
  - *Proof.* A tree peels from ∅, so |Sat(I)| = |G|^{|I|+1}, and a tree has c ≥ |I| + 2. So
    |Sat(I)| < |G|^c, and the support passes from I to S. ∎
  - The lemma uses no mechanism: no Nielsen move or cancellation makes such a tree uniform.
- **Theorem B.** Let H be 4-regular with incidence girth > 20, G any group, J a cut and b with
  Sat_b(J), Sat_b(J^c) ≠ ∅. If both boundary projections are k-wise uniform with k ≥ 12, then
  - (1) |∂J| ≤ n/3 + τ₅/12, hence |∂J| ≤ 5n/13, and
  - (2) t_J + t_Jc ≥ 2k − (|∂J| − n/3), hence t_J + t_Jc ≥ 2k − τ₅/12 and ≥ 2k − 2n/39.

  In particular, if both sides are 2-core-free, k ≤ max(11, n/39).
  - *Before the erratum* (KP, R5): (1) read |∂J| ≤ n/3, (2) read t_J + t_Jc ≥ 2k, and 2-core-free
    sides gave k ≤ 11. These forms used Theorem A and are now unproved (not refuted: in the
    counterexample to Theorem A, J^c has more constraints than variables, and no b was sought for
    which both projections are 12-wise uniform).
  - *Proof.* A stuck tree of the cover with cost ≤ 12 has at most 10 constraints, so its paths have
    length ≤ 20. With incidence girth > 20 it maps onto an isomorphic induced tree of the host:
    otherwise a closed non-backtracking walk of length ≤ 20 gives a cycle of length ≤ 20. By
    Lemma 4 that tree would kill 12-wise uniformity, so L_J, L_Jc ≥ 13, and the corrected
    Theorem A gives (1). For (2), k-wise uniformity gives |Sat_b(S)| ≥ |G|^k, so
    t_J + t_Jc ≥ 2k − (n + |∂J| − m) = 2k − (|∂J| − n/3), and (1). For 2-core-free sides t = 0,
    so 2k ≤ τ₅/12, with τ₅ ≤ n − |∂J| ≤ 2n/3 − 2k: k ≤ n/39. ∎
  - **The girth** (R5). KP asked for incidence girth > 62, then > 30. Girth > 20 suffices.
  - **Without girth** (R5). t_J + t_Jc ≥ 2k − (|∂J| − n/3) holds for every cut and every G (if
    |∂J| < k, replace k by |∂J|). Girth and k ≥ 12 serve only to bound |∂J| − n/3, now by τ₅/12
    instead of 0.
- **Random hosts, |G| even: the exact constant** [paper, refereed; R5].
  - **Lemma 4′.** If |G| is even and I ⊆ S is a connected stuck set whose incidence graph has
    cycle rank ≤ 1, then proj_{∂₁I} Sat_b(S) ≠ G^{∂₁I} for every b.
  - *Proof.* A unicyclic set has a private variable, so it peels from ∅ and |Sat(I)| = |G|^{|I|}.
    If |∂₁I| > |I|, counting suffices. If |∂₁I| = |I| (every degree ≤ 2), I is a cycle of
    constraints with pendant trees. Each tree delivers to the cycle a value that runs over G with
    its own private variables. KN's cycle count (below) vanishes for some values: squaring is not
    onto when |G| is even, and non-conjugate pairs always exist. ∎
  - The image of a cover stuck tree of cost ≤ 12 is a connected stuck set of at most 10
    constraints (Lemma 1). On random 4-regular hosts, w.h.p. every connected set of at most 10
    constraints has cycle rank ≤ 1: the expected number of connected configurations with rank ≥ 2
    is O(1/n) [recalled; a standard first moment].
  - So, when |G| is even, and in particular for A₅, Theorem B, the repaired Theorem C and
    Corollary B′ hold w.h.p. on random 4-regular hosts, with the same constants as under girth
    (after the erratum: 5n/13, max(11, n/39) and 0.1385).
  - [checked; R5] Random unicyclic stuck structures with random b, exact marginal on ∂₁I:
    non-surjective for S₃ (305 of 305), A₄ (225 of 225) and A₅ (150 of 150: 45 tight odd cycles, 68
    tight even ones, 37 not tight, each with a zero count as a certificate).
- **Random hosts, |G| odd: Lemma 4′ is false.** Over Z₃ and F₂₁ every tight odd cycle tested is
  surjective (151 of 151, 58 of 58), and every other structure tested is not [checked; R5]. So the
  proof genuinely needs a girth-type hypothesis there, or a loss.
- **Random hosts in general** [withdrawn after the erratum]. KP's sketch, completed by R5's
  bookkeeping, dropped the constraints near short cycles and gave |∂J| ≤ n/3 + (13/2)E and
  k ≤ max(11, (13/4)E), where E = O_P(1) counts the constraints within incidence distance 20 of a
  cycle of length ≤ 20. It applied Theorem A, in its general-degree form, to the host with those
  constraints dropped, and falls with it. The corrected Theorem A is proved for 4-regular hosts
  only, and the bookkeeping was not redone. So for |G| odd nothing beyond the counting bound is
  shown on random hosts.
- Whether Theorem B itself fails without girth for |G| odd is [open]; no counterexample was sought.

**Theorem C (KP): certificates valid for every b** [paper, refereed, repaired; its constant
corrected by R7 after the erratum].
- **Statement** (R5's repaired form). Let H be 4-regular with incidence girth > 20, or, when |G| is
  even, such that every connected set of at most 10 constraints has cycle rank ≤ 1 (true w.h.p. on
  random hosts, by the first moment recalled under Lemma 4′). Let J be a cut such that, **for every
  b ∈ G^m, Sat_b(J) and Sat_b(J^c) are both nonempty** and both boundary projections are k-wise
  uniform. Then k ≤ max(11, n/39), and k ≥ 12 needs τ₅ ≥ 24k.
  - *Before the erratum* the conclusion read k ≤ 11. That form used Theorem A; it now holds only
    on cuts with τ₅ < 288, or with 3τ_5 ≤ 2τ(5) [conditional], and is open in general.
  - *Proof.* Fix a side S and K ⊆ ∂J with |K| = k. Uniformity on K for every b gives
    |G|^k ≤ min_b |Sat_b(S)| ≤ avg_b |Sat_b(S)| = |G|^{|vars(S)| − |S|}, so |vars(S)| − |S| ≥ k,
    the count of a peeling. Summed over the two sides, |∂J| ≥ n/3 + 2k. But uniformity at one b
    with k ≥ 12 forbids stuck trees of cost ≤ 12 (Lemma 4, or Lemma 4′), so L_J, L_Jc ≥ 13 and
    the corrected Theorem A gives |∂J| ≤ n/3 + τ₅/12. So 24k ≤ τ₅ ≤ n − |∂J| ≤ 2n/3 − 2k. ∎
    Equivalently: Theorem B(2) at the b that minimises |Sat_b|.
- **What was repaired** (R5).
  - KP's hypothesis read "for every b, both projections are k-wise uniform". When sides can be
    unsatisfiable, the only meaningful reading is "for every b with Sat_b(S) ≠ ∅". The minimum then
    runs over a subset of the b, and the step min ≤ avg fails.
  - *Counterexample to the step* (any G). S is two constraints with the same scope (u, v, w), and
    K = {u, v}. Sat_b(S) ≠ ∅ iff b₁ = b₂, and then the projection on K is uniform. But
    |vars(S)| − |S| = 1 < 2 = |K|.
  - For Z_p uniformity does not depend on b. So the weak reading would turn Theorem C into a cap
    for every Z₃ cut ("k ≤ 11" before the erratum), a refutation of (K) for Z₃ even on cuts with
    internal dependencies. Neither Theorem B nor KA's Lemma 2 gives that.
  - The repair asks every b ∈ G^m to satisfy both sides: the word maps of both sides are surjective.
- **Covered.** Peeling; peeling after Nielsen moves or free-factor changes (KN and KL below);
  measure-preserving word maps. All of them make both sides satisfiable for every b.
- **Not covered in general.** Fourier-support (fusion) criteria (KN below) and the abelian
  implied-form criterion of 5.4. They certify uniformity for every b that satisfies the sides, not
  for every b.
  - *A connected toy example* (any G; R5). S is four copies of (u, v, w), plus (w, z, y) and
    (y, k₁, k₂), with K = {k₁, k₂}. S peels relative to K down to its 2-core, the four copies,
    which avoids K. It passes the fusion criterion and is uniform on K for every b with
    b₁ = b₂ = b₃ = b₄. But |vars(S)| − |S| = 7 − 6 = 1 < 2 = |K|.
  - More generally, a side that peels relative to K down to a 2-core disjoint from K passes the
    fusion criterion, and is uniform on K for every b that satisfies its 2-core. Theorem C does not
    cap it. Theorem B, with its excess condition, is what applies.
- **What remains** (R5's reformulation of KP's "only b-dependent uniformity remains", corrected by
  R7). For k > n/39, only cuts whose sides have 2-cores remain, so that their satisfiability
  depends on b, with excess t_J + t_Jc ≥ 2k − (|∂J| − n/3) > 0. For 12 ≤ k ≤ n/39, certificates
  valid for every b (peeling included) are excluded only on cuts with τ₅ < 24k. The uniformity
  itself may be b-independent once both sides are satisfiable.

**Corollary B′ (KP): a linear cap for random b** [paper, refereed; the scope of Theorem B; its
constant corrected by R7 after the erratum].
- For uniformly random b, Pr_b[some cut has both sides k-wise uniform, k ≥ 12]
  ≤ 2^m |G|^{2n/39 − 2k}. Before the erratum the bound read 2^m |G|^{−2k}.
- *Proof.* The cuts with L_J, L_Jc ≥ 13 form a set that does not depend on b, and only they can be
  k-uniform with k ≥ 12. On it, X_J := |Sat_b(J)|·|Sat_b(J^c)| has
  E_b X_J = |G|^{n + |∂J| − m} = |G|^{|∂J| − n/3} ≤ |G|^{2n/39}, by the corrected Theorem A
  (|∂J| ≤ 5n/13; KP had ≤ 1 from Theorem A), since the two factors depend on disjoint parts of b,
  while a k-uniform cut has X_J ≥ |G|^{2k}. Markov and a union bound over at most 2^m cuts. ∎ For
  A₅, cuts with |∂J| < k add at most 2^m·60^{−n/3} → 0 (R5).
- For A₅ the bound vanishes once k ≥ ((2/3)(ln 2/ln 60) + 1/39)·n + ω(1), and
  (2/3)(ln 2/ln 60) + 1/39 = 0.11286 + 0.02564 = 0.13850. So w.h.p. no cut is k-uniform with
  k > 0.1385·n (0.1129·n before the erratum). Since b is unsatisfiable w.h.p. (§1.3), the same
  holds for random unsatisfiable b.
- Scope as Theorem B: incidence girth > 20; on random hosts with the same constant for |G| even,
  through Lemma 4′. For |G| odd on random hosts KP and R5 had E_b X_J ≤ |G|^{O_P(1)} from the
  bookkeeping above, which is withdrawn; nothing is shown there.
- It does not touch k = n^{Ω(1)}. It caps at 0.1385 the constant of AC's expectation k = Θ(n).

**Exact search for two-sided peeling (KP; re-run by R5)** [checked].
- **The method** (KP). ∂₁I does not depend on the cut, and I is a stuck set of J iff I ⊆ J and
  every v ∈ ∂₁I has a constraint outside J. So "min(d_J, d_Jc) ≥ T" is a CNF in the m cut bits. KP
  generates it lazily (counterexample-guided refinement): a SAT solver proposes a cut, an optimiser
  finds a cheapest stuck set on each side, and a violated clause is added.
- **R5's audit.**
  - The encoding is sound and complete. Clauses come only from genuine stuck sets, so UNSAT answers
    are sound. A cut is reported only when both optimisations are proved optimal.
  - R5 wrote two independent methods: exhaustive enumeration of all 2^m subsets (m ≤ 24) with one
    SAT call, and a separate lazy search with other solvers (MaxSAT inside) and another encoding.
    Found cuts were re-verified from scratch.
  - Validation: R5's MaxSAT d_S against exhaustive search on 600 (host, cut, side) triples, and
    R5's lazy search against exhaustive search on 120 decisions (4-regular n = 12, 15; 3-regular
    n = 15, 18; T = 2, 3, 4). 0 mismatches.
- **4-regular hosts: no cut with T = 4 up to n = 90.** KP: 18 random hosts, 3 for each
  n ∈ {15, 21, 30, 45, 60, 90}. R5 reproduced KP's hosts by seed and re-ran n = 15 (3 hosts,
  exhaustive), 21 (2), 30 (2), 45 (1), 60 (2) and 90 (2), plus fresh hosts with n = 21, 30 (two),
  45, 60 and 90. All UNSAT. So on these hosts two-sided peeling gives at most 2-wise uniformity.
- **T = 3 is attained only for n ≥ 30.** It is attained on KP's hosts with n = 21 (1 of 3), 30 (3),
  45 (3) and 60 (one host), and on one R5 host with n = 30. It is not attained on two of KP's hosts
  with n = 15 (exhaustive) and two with n = 21, where the maximum is 2. KP's "3 is attained" holds
  for n ≥ 30 in every test, and fails on 4 of the 18 hosts (R5's correction).
- **n = 120** (an R5 host, T = 4): undecided after 50,000 iterations (1,844 s). The lazy method does
  not scale far beyond n = 90.
- **A mixed host** (half of the variables of degree 3, n = 45): no cut with T = 4, as KP found.
- **3-regular hosts**, where m = n and the counting bound gives no contradiction.
  - R5 found T = 5 UNSAT at n = 60 (one host), and a cut with T = 5 at n = 90 (d = L = 5,
    |∂J| = 36 > n/3).
  - KP's cuts were re-verified: at n = 120, T = 5, |J| = 58, |∂J| = 47 > n/3 and
    d_J = d_Jc = L_J = L_Jc = 5; at n = 90, |J| = 47, |∂J| = 35 and |J| = 42, |∂J| = 37 (two hosts),
    both with d = L = 5; every T = 4 cut for n = 45–90 has d = L = 4.
  - R5 noted that Theorem A, in its general-degree form, would force |∂J| ≤ n/3 there when
    min(d_J, d_Jc) ≥ 13. That form is false (the 4-regular counterexample is a case of it), and
    the corrected Theorem A is proved for 4-regular hosts only: nothing here bounds
    min(d_J, d_Jc) on 3-regular hosts.
  - **KP's claim that T = 6 is UNSAT on 3-regular hosts at n = 120 and n = 150 was not
    reproduced.** R5's rerun did not finish. The claim stands as KP's, unconfirmed.
- **Z₃, the exact abelian criterion** [checked; KA]. On 4 random 4-regular hosts (n = 45 and 60, two
  each), over all cuts, internal dependencies allowed, no cut has min(d^{Z₃}_J, d^{Z₃}_Jc) ≥ 4,
  where d^{Z₃}_S is the least boundary weight of a nonzero implied form (5.4); 3 is attained. So the
  exact two-sided k_max for Z₃ is 2 on these hosts. R5 notes that this agrees with KP's and R5's
  results.

**Exact search for tree and unicyclic obstructions (KS; re-checked by R11)** [checked].
- *The quantity.* For a cut J put M(J) := min(L_J, L_Jc, U_J, U_Jc), where U_S is the least |I|
  over the tight unicyclic stuck sets I ⊆ S (connected, cycle rank 1, every I-degree ≤ 2,
  ∂₁I ⊆ ∂J; then |∂₁I| = |I|), ∞ if there is none. For |G| even, A₅ included, a cut with
  M(J) ≤ c ≤ 4 has a side whose boundary projection is not c-wise uniform, for every b: a cover
  stuck tree of cost ≤ 4 has at most two constraints, so its image (Lemma 1) is a stuck tree
  (Lemma 4) or a tight 2-cycle (an even cycle: KN, every G ≠ 1); U_S ≤ c is Lemma 4′. For Z₃ the
  same holds with U_S restricted to even cycles (tight odd cycles are uniform when |G| is odd).
- *Method* (KS). "M(J) ≥ T" is a CNF in the cut bits, with one clause per side for each
  cut-independent pattern of cost ≤ T − 1 (cover closing trees, tight unicyclic sets). UNSAT means
  that no cut with J, J^c ≠ ∅ reaches T.
- *Re-check* (R11, independent code). Closing costs through integer certificates of the greatest
  fixed point, unicyclic sets by brute force, other solvers (glucose4, cadical195, kissat404).
  0 mismatches against exhaustive search over all cuts on 12 small hosts (216 decisions) and on
  3,639 fixed cuts. KS's pattern sets of cost ≤ 4 coincide with R11's on all 30 hosts. Every UNSAT
  below was re-proved (n = 300, seed 1: with R11's pattern encoding only, the same clauses as KS
  from another generator and solver), and every witness re-evaluated. No DRAT/LRAT proof was
  checked.
- *Results.* A₅: no cut with M(J) ≥ 5 on 26 hosts (n ∈ {60, 90, 120, 180, 240} × 5 seeds, and
  n = 300 seed 1), so on these hosts no non-trivial cut has both boundary projections 4-wise
  uniform, for any b. M(J) = 4 is attained on all 30 hosts, on 27 of them by a star (J the four
  constraints of one variable; J^c has n/3 − 3 more constraints than variables). One witness
  (n = 240, seed 3) has |∂J| − n/3 = 47, |vars(S)| − |S| = 15 and 32, and no 2-core with more
  constraints than variables: neither these obstructions nor the counting bound exclude 3-wise
  uniformity there. Trees only: max min(L_J, L_Jc) = 5 on 20 hosts and 4 on 6, never 6; every
  witness with min(L_J, L_Jc) = 5 has a tight unicyclic stuck set of cost 2 or 3. Z₃: no cut with
  M(J) ≥ 5 on the 25 hosts with n ≤ 240. n = 300, seeds 2–5: undecided after 600 s.
- *Forest lemma* (KS, proof checked by R11). If the incidence graph of a non-empty side S is a
  forest and every S-free variable has S-degree ≥ 3 (true on 4-regular hosts), then L_S ≤ 4: take
  a free variable of maximal depth, with two child constraints whose other variables are boundary
  (cost ≤ 4), or an f0 constraint (cost 3) if there is no free variable. The argument works per
  component: L_S ≥ 5 needs a cycle in every component of each side.
- *Scope.* These are facts about hosts with n ≤ 300. Tight unicyclic sets of cost ≤ 4 live on
  cycles of at most 4 constraints, whose number is asymptotically Poisson with mean 207 (192 to 248
  on the 30 hosts). On hosts without cycles of at most 3 constraints (n ≤ 120), trees alone exclude
  min(L_J, L_Jc) ≥ 5 on 5 of 6 hosts, so removing short cycles also removes the witnesses with
  L = 5; on hosts without cycles of at most 4 constraints (n = 180 to 300), "M(J) ≥ 5" is
  undecided after 600 s. These girth hosts come from switchings and are not uniform.
  Asymptotically, min(L_J, L_Jc) ≤ 5 w.h.p. (KM, next block); whether ≤ 4 holds asymptotically is
  open.

**First moment for two-sided closing costs: (K) is false w.h.p. (KM; refereed by R14)** [paper,
refereed; certified with interval arithmetic, twice; checked].
- **Theorem (KM).** On random 4-regular hosts (configuration model with rejection: m = 4n/3
  ordered triples of distinct variables, distinct scopes), with probability 1 − O(1/n), every cut
  with J, J^c ≠ ∅ has min(L_J, L_Jc) ≤ 5.
- **Corollary.** With probability 1 − O(1/n):
  - (a) min(d_J, d_Jc) ≤ 5 for every cut (Lemma 1). So two-sided peeling certifies at most 4-wise
    uniformity, for every G: the random-host form of Corollary A, with 5 for 12 (R14).
  - (b) If |G| is even, A₅ included, then for every b and every cut some side S has
    Sat_b(S) = ∅ or a boundary projection that is not 5-wise uniform. The obstruction is on
    supports. So k ≤ 4 for every cut and every b, and (K) is false (5.4); so are (K_supp) and
    (k, δ)-almost uniformity with δ < 1/4.
- *Local form* (KM) [paper; checked R14: 33,568 sides against the greatest fixed point, 0
  mismatches]. c(v, j) = 1 at boundary variables and c(v, j) ≥ 2 at free ones, with equality iff
  another constraint of v is an f1 whose free variable is v (f_i: a constraint of S with i free
  variables; an *f1-variable* is the free variable of an f1). Cost 3 means an f0; cost 4 means an
  f1 whose free variable lies in a second f1; cost 5 means a path f1–f2–f1 through an f2 with two
  f1-variables. So L_S ≥ 5 iff (i) S has no f0 and (ii) no free variable lies in two f1; L_S ≥ 6
  iff moreover (iii) no f2 has two f1-variables. A cover stuck tree of cost c has c − 2
  constraints.
- *Encoding* (KM) [paper; checked R14: labellings counted by backtracking on all 73,722 cuts of six
  hosts with n = 9 and 12, 0 mismatches]. Each half-edge is labelled by its side and by B (its
  variable is a boundary variable), F1 (the edge of an f1-variable into its f1), N1 (the three
  other edges of an f1-variable) or N0 (the edges of the other free variables). Allowed variables:
  mixed sides with all labels B, or one side with N0⁴ or F1 N1³. Allowed constraints: one side,
  with multiset {F1, B, B}, {N0, N0, B}, {N0, N1, B}, or any multiset in {N0, N1}³. An admissible
  labelling exists iff min(L_J, L_Jc) ≥ 6, and it is then unique. The sides interact only through
  the common boundary.
- *First moment* [paper]. E[number of cuts with min(L_J, L_Jc) ≥ 6] ≤ poly(n)·exp(n sup Φ₆), with
  Φ = H(q_v) + (4/3)H(q_c) − 4H(μ), from multinomial bounds alone; simple hosts have probability
  bounded below (about e^{−3}). Given σ = |J|/m and the shares (u₁, u₂, u₃) of f1, f2, f3 on each
  side, with 3u₁ ≤ u₂ + 3u₃, the inner maximisation is explicit. sup Φ₆ = −0.1226, −0.0952,
  −0.0588, −0.0453, −0.0166 and −0.0082 at σ = 1/2, 0.3, 0.1, 0.05, 0.01 and 1/256 [checked: KM;
  R14 by two methods].
- *Small sides* (KM; analytic bound R14). L_S ≥ 6 gives 3e₁ ≤ e₂ + 3e₃ and
  4|F_S| = e₁ + 2e₂ + 3e₃ (e_i the number of f_i), so |F_S| ≥ 7|S|/16, and all 4|F_S| half-edges of
  F_S lie in the 3|S| slots of S. Over |S| ≤ m/256 the union bound is
  Σ C(m,s)C(n,f)[3s]_{4f}/[4n]_{4f} = 1.25/n + O(n^{−1.4}), since t(s,f) ≤ (4.872·(s/n)^{5/16})^s
  and 4.872·192^{−5/16} = 0.942. The leading term (s = 2) vanishes on simple hosts.
- *Certification* [checked; KM, and independently R14]. Weak duality gives
  U(μ) := log Zv(λ) + (4/3) log Zc(ρ) − 4⟨λ + ρ, μ⟩ + 4Σ μ log μ ≥ Φ for all duals. U is convex and
  μ is multi-affine in the box coordinates, so the maximum over a box is at its 32 vertices.
  Vertices are re-evaluated with exact rationals and mpmath interval arithmetic; infeasible boxes
  are discarded by an exact test.
  - KM: 12,918 boxes; sup Φ₆ ≤ −0.0075 on [1/256, 0.1] and ≤ −0.0300 on [0.1, 1/2].
  - R14 (other coordinates, other duals, own code): 8,367 boxes; ≤ −0.0050 and ≤ −0.0200.
  - R14 re-verified KM's boxes: pairwise disjoint (KM's script assumed it), exact volume, all upper
    ends < 0.
  - J ↔ J^c covers σ > 1/2. Assumed: correct directed rounding in mpmath.
- *Images* [paper; checked R14]. W.h.p. no three constraints have cycle rank ≥ 2 (about 100/n
  expected). The image of a cover stuck tree of cost ≤ 5 is therefore a stuck tree (Lemma 4), a
  tight 2-cycle with at most one pendant constraint (KN's even cycle, every G ≠ 1), a tight
  3-cycle (KN's odd cycle: not surjective iff |G| is even), or a non-tight unicyclic set
  (counting). Checks: 2-cycles in all 36 slot patterns over Z₂, Z₃, S₃, A₄, A₅, never surjective;
  tight 3-cycles in all 216 patterns, never surjective over S₃ and A₅, always surjective over Z₃.
- *T = 5 is beyond the first moment.* sup Φ₅ ≥ 0.0202, certified at σ = 0.235 with sides
  (f1, f2, f3) = (0.081, 0.135, 0.019) and (0.123, 0.365, 0.277) and |∂J|/n = 0.303. This proves
  nothing about existence, and it agrees with KS (min(L_J, L_Jc) = 5 on 20 of 26 hosts).
  Exhaustive search (R14): no cut with min(L_J, L_Jc) ≥ 6 for n = 12, 15, 18 (11 hosts).
- *Scope.*
  - Asymptotic only: the failure probability is about 100/n, dominated by triples of constraints
    of cycle rank 2.
  - k ≤ 4, not k ≤ 3 (k ≤ 3 holds on KS's 26 hosts).
  - For |G| odd the argument fails exactly at tight 3-cycle images, and random hosts have about 36
    cycles of three constraints. It holds for every G ≠ 1 on hosts without them, for example
    random hosts conditioned on that event. A planted first moment should handle |G| odd on
    unconditioned hosts; this has not been done.
  - Only random 4-regular 3-uniform hosts are covered: nothing for 3-regular or mixed hosts, other
    degrees or arities, explicit families, or hosts whose girth grows with n.
  - Not touched: (TD), i.e. k-wise indistinguishability; Theorem 5.2 and the AC⁰ rung by other
    routes; (P_p); (SD_q).
  - The 2-cycle part is KN's even-cycle theorem at ℓ = 2. "Validated against the Lean fixed
    point" in KM's notes means against a Python reimplementation of `closeOp`.


**Fourier analysis, cycles, free factors and holonomy (KN)** [paper, refereed; checked].
- **Fourier peeling.** The Fourier coefficients of proj_K Unif Sat_b(J) are sums over labellings ρ
  of the constraints by irreducible representations of G, with labels σ on K. A non-K variable met
  by exactly one non-trivial label kills the term, so non-zero terms live on K-stuck sets. The
  *fusion criterion* asks that no labelling (ρ, σ) with σ ≠ 1 be *admissible*, that is, have
  invariants at every variable. It is b-independent and sufficient for uniformity on K. For abelian
  G it is the implied-form criterion of 5.4.
- **Proposition 2.** Suppose G has a non-trivial self-dual irreducible representation ρ with
  ρ ⊂ ρ ⊗ ρ. **If J peels from ∅**, an admissible labelling with σ ≠ 1 exists iff the K-core of J
  (what peeling relative to K leaves) is nonempty. So, on sides that peel from ∅, the fusion
  criterion certifies exactly what peeling certifies.
  - *Proof of ⇐.* Label the K-core by ρ and every other constraint by 1. A non-K variable of core
    degree d ∈ {2, 3, 4} sees Inv(ρ^{⊗d}) ≠ 0. Since J peels from ∅, the core has a variable of
    degree 1, necessarily in K; put σ_v = ρ on the K-variables of the core. ∎
  - The hypothesis that J peels from ∅ is needed, and KN states it.
  - A₅ qualifies with each of its four non-trivial irreducibles 3, 3′, 4 and 5; so do S₃ and A₄.
    Groups of odd order and Z_q do not.
  - [checked; R5] The character table of A₅ (orthogonality), Frobenius–Schur indicators all +1,
    and N(ρ, ρ, ρ) > 0 for ρ = 3, 3′, 4, 5. The only vanishing non-trivial fusion triples are
    (3, 3, 3′), (3, 3, 4), (3, 3′, 3′) and (3′, 3′, 4).
- **The cycle theorem.** A *cycle core* of length ℓ is j_1, …, j_ℓ, with u_t shared by j_t and
  j_{t+1} (indices mod ℓ) and one K-variable k_t in j_t, in any slots. Each j_t gives
  u_t = α_t u_{t−1}^{−1} β_t, with k_t a factor of exactly one of α_t, β_t. Around the cycle, the
  number of extensions of x_K is |C_G(A)|·1[A ∼ B^{−1}] if ℓ is even and r(A^{−1}B) if ℓ is odd,
  with r(g) := #{v : v² = g}. Here A and B are products over disjoint sets of K-variables. Hence:
  - **even cycles** are non-uniform for every b and every G ≠ 1;
  - **odd cycles** are uniform for every b iff |G| is odd (squaring is then a bijection); for |G|
    even, r(e) ≥ 2 exceeds the mean 1;
  - **A₅**: r = 16, 1, 0, 1, 1 on the classes e, (123), (12)(34), 5A, 5B. The total variation from
    uniform is exactly 1/4 for odd ℓ (no mass where the product lands among the 15 involutions;
    E|r − 1|/2 = (15 + 15)/120), and at least 2/3 for even ℓ. So it is ≥ 1/4 for every ℓ and
    every b, and 1/4 is attained by odd cycles. The deviation does not decay with the length:
    approximate uniformity does not rescue long cycles.
  - [checked; R5] The formula against direct propagation, with random slot orders and b:
    0 mismatches. Exhaustive over x_K for Z₃ (ℓ = 2–7), F₂₁ (ℓ = 2–4), S₃ (ℓ = 2–6), A₄ (ℓ = 2–5)
    and A₅ (ℓ = 2, 3; 1,296,000 values at ℓ = 3); sampled for A₅ at ℓ = 4–9 (120,000 values each).
    Uniform cases: exactly the odd cycles over Z₃ and F₂₁. Total variation for A₅: 0.2500 at ℓ = 3
    (exhaustive), 0.24–0.27 sampled at ℓ = 5, 7, 9, and 0.74–0.98 for even ℓ.
- **A linear free-factor example.** Scopes (0, 1, 2), (3, 4, 2), (5, 1, 6), (7, 1, 4), (3, 6, 0),
  with K = {5, 7}.
  - The system is linear (two constraints share at most one variable) and peels from ∅. It does
    not peel relative to K: every non-K variable has degree ≥ 2.
  - Yet (x₅, x₇) has exactly |G| extensions for every value, every b and every group. Solve the
    third constraint for x₆, the fourth for x₄, the first for x₂ and the second for x₃. The fifth
    then contains x₁x₁^{−1}, which cancels; x₁ occurs once and is fixed by (x₀, x₅, x₇).
    Equivalently, (x₀, …, x₇) ↦ (x₀, x₅, x₇, w₁, …, w₅), with w_j the constraint words, is a
    bijection.
  - So peeling is a strict special case of the free-factor property, also on linear systems.
  - [checked; R5] A₅: 60 extensions for all 3,600 pairs, at b = e and at 15 random b. S₃, A₄ and
    Z₃: |G| everywhere, for 25 values of b each.
- **b enters only through holonomy.** Write a constraint (u, v, w) as x_u c₁ x_v c₂ x_w c₃ = e,
  with c₁ = c₂ = e and c₃ = b_j^{−1} on the three edges of the port graph of
  `DEGREE-INVARIANTS.md` §6.7.
  - The substitution x_v ↦ α_v x_v β_v is a bijection in each coordinate, so it preserves
    uniformity on K (also for v ∈ K). It changes the constant c of an edge R_p → L_q into
    β_p c α_q.
  - The count on J is |G|^c times the count on the K-core, with c independent of x_K. So uniformity
    on K depends on b only through the gauge class of this G-valued connection on the port graph of
    the K-core: its holonomy homomorphism π₁ → G, up to **simultaneous** conjugation on each
    component. KN wrote "fundamental-cycle products up to conjugation per component"; R5 requires
    the simultaneous reading.
  - A forest port graph, or trivial holonomy, gives the same answer as b = e.
  - [checked; R5] R4's S₃ example of 5.2, run over A₅: the pair (0, 1) is uniform iff b₄ = e (all
    60 values of b₄, three random (b₁, b₂, b₃) each). Over S₃ (24 cases) and A₄ (48 cases): uniform
    iff the normal closure of b₄ is abelian, with no exception.

**Holonomy formula for 2-regular cores, annihilation, support (KX)** [paper, refereed by R10;
checked].
- **Proposition F** (KX; hypotheses and conventions repaired by R10). Let G be totally real (every
  irreducible representation is real orthogonal: A₅ and S₃ are, A₄ and Z₃ are not), the scopes
  injective, every unpinned variable in exactly two constraints of I, and the graph Γᵘ_I connected
  (vertices the constraints of I, one edge per unpinned variable; connectivity through pinned
  variables does not suffice, and R10 gives a counterexample). With V = |I|, E the number of
  unpinned variables and e = E − V,

    N(x_P) = |G|^e Σ_ρ d_ρ^{−e} Π_L χ_ρ(h_L),

  over the boundary loops L of the thickened graph, h_L the product of the labels in the order of
  travel (b_j^{−1} on the closing edge of each constraint, inverted when an edge is travelled
  backwards). For disconnected Γᵘ_I, N is the product over the components. It is a
  Frobenius–Mednykh-type formula [recalled; R10]: the thickened surface is orientable iff Γᵘ_I is
  bipartite, which explains the Z₃ criterion (an alternating form iff bipartite).
  - [checked; R10, independent code] A₅: 52 cores, 624 tests, maximum error 9·10⁻¹³; S₃: 1,248
    tests, exact.
- **With legs** (the K-variables of degree 1 in I, at least one). The core peels from ∅, so
  |Sat_b(I)| = |G|^{|K|+e} for every G and every b, and the side has no 2-core [R10]. Exact
  uniformity on K holds iff C_ρ := Π_l χ_ρ(c_l) = 0 for every ρ ≠ 1, over the legless loops l.
  - For A₅ this needs at least three legless loops; with exactly three, each carrying some b_j,
    it holds for 1/5 of b. Without legless loops, TV = (c_s/2)·3^{−e}(1 + o(1)) with c_s ≤ 1
    decreasing in the number s of legged loops. If e ≥ s + L₀ + 2, N > 0 everywhere (A₅).
  - For totally real G that is not perfect, a real linear character gives TV ≥ 1/2 for every b
    (KX's "S₃: TV = 1/2 for every e" is false as written). Exact uniformity for a given b where an
    abelian quotient has an implied form requires G perfect [proved for totally real G; sketched
    in general].
  - Example (CUBE: orientable, two legs, e = 4): A₅ is exactly uniform for ≈ 20% of b, while Z₃
    has TV = 2/3 for every b. On PRISM (not orientable) Z₃ is uniform too, and A₄ is uniform for
    ≈ 96% of b [checked; no formula for A₄].
  - This is the first explicit b-dependent uniformity, outside the fusion criterion and
    Theorem C. It lives on sides without 2-cores and does nothing against support obstructions.
- **Binary cores and local deficiency** [paper, refereed by R10; Lean: `lean/CoreDeficiency.lean`,
  LB]. If I peels relative to F_I,
  |Sat_b(I)| = |G|^{|F_I|} for every b, by (PEEL) (`card_extensions_eq`); a binary stuck set of
  rank ≥ 2 and cost ≤ k kills k-uniformity for every G and b (rank 1: TV = 1/4 for odd cycles,
  ≥ 2/3 for even ones). A stuck I that peels from ∅ with |∂₁I| > |vars(I)| − |I| is a support
  obstruction of cost |∂₁I|, independent of b. This extends Lemma 4 (trees) and Lemma 4′.
  - In Lean: `BinaryCore.card_solSet` and `BinaryCore.not_kWise` (rank ≥ 2 as |F_I| < |I|);
    `proj_mono`, `not_kWise_of_stuck` (the "peels from ∅" form); `peelsRel_empty_of_connected`
    and `connected_not_kWise` (a connected core of degree ≤ 2 with a leg peels from ∅);
    `sign_not_kWise` (a non-trivial homomorphism to an exponent-2 group and even degrees off the
    legs); `one_sub_le_tvUnif_marginal` (TV ≥ 1 − |Sat_b(I)|/|G|^{|K|} for every law supported
    on Sat_b(S)). Not in Lean: Proposition F, the rank-1 values (1/4, 2/3), general Lemma 4′.
- **(K_supp) and almost-uniformity** [paper, refereed by R10]. Theorem 5.2 uses only k-uniform
  laws supported on U_J and V_J, so (K_supp) suffices, and it implies (TD) at a fixed cut
  (`FORMULA-RUNGS.md` §4.3); every known obstruction and every counting cap applies to it. The
  AGM correction makes a (k, δ)-almost uniform law exactly k-uniform at distance ≤ 2δ(S_k − 1),
  so δ = n^{−c} buys only k ≈ c by this route.

**Lemma M, Z₃ cycles and free factors (KL)** [paper, refereed; Puder–Parzanchevski recalled].
- **Lemma M.** Suppose both sides satisfy (K_peel) with k ≥ 3, and let e_i, e_i′ be the numbers of
  f_i constraints of J and J^c. Then:
  - (i) no constraint is f0 (it would be a stuck set of cost 3);
  - (ii) both sides peel from ∅, |∂J| ≥ n/3 and e₁ + e₁′ ≥ e₃ + e₃′;
  - (iii) |F_J| + |F_Jc| ≥ n/3;
  - (iv) Γ_J and Γ_Jc have girth > k: a shortest cycle is a stuck set of cost at most its length;
  - (v), (vi) with the irregular Moore bound of Alon–Hoory–Linial [recalled],
    e₁ + e₁′ ≥ (1 − ε_k)n/6 with ε_k = O(log n/k): (K_peel) with k ≫ log n forces Θ(n) constraints
    with two boundary variables;
  - (vii) if every constraint has at most one boundary variable, k < 2 log₃ n + O(1).

  R5 checked every item ((v) is recalled), and sharpens (ii) to e₁ + e₁′ ≥ e₃ + e₃′ + 8k with the
  counting bound.
  - **Item (vii) is vacuous for k ≥ 1** (KP; confirmed by R5). At most one boundary variable per
    constraint gives 4|∂J| ≤ m, so |∂J| ≤ n/3, while (K_peel) with k ≥ 1 needs |∂J| ≥ n/3 + 2k.
    The hypothesis never holds. R5 wrote that Corollary A supersedes Lemma M; with Corollary A
    open after the erratum, items (iv)–(vi) are again the general constraints on (K_peel) for
    large k (girth > k for Γ_J and Γ_Jc, Θ(n) constraints with two boundary variables when
    k ≫ log n). Item (vii) does not use Theorem A and stays vacuous.
- **Z₃ and f2 cycles.** Over Z₃, a cycle of length ℓ of Γ_S supports a form λ with
  Σ_{j∋v} λ_j = 0 at its free variables iff λ alternates ±1 and ℓ is even.
  - For odd ℓ the cycle subsystem solves 2u₀ = (a linear function of the boundary) uniquely, so the
    cycle alone imposes no relation: its marginal is uniform, the odd-order case of KN's theorem
    [checked; R5: tight odd cycles over Z₃ surjective, 151 of 151].
  - The even-cycle form has boundary weight ≤ ℓ. It is nonzero unless boundary coincidences make it
    an internal dependency.
  - So over Z₃ only even f2 cycles obstruct, while every f2 cycle is a stuck set: abelian k can
    exceed the stopping distance.
  - **Caveat** (R5, from KA). This concerns isolated cycles. Two odd cycles joined by a path (a
    handcuff) carry a form (KA's Lemma 4(d) below).
- **Free factors** [recalled]. Puder–Parzanchevski ("Measure preserving words are primitive", JAMS
  2015, arXiv 1202.3269): a finitely generated subgroup of a free group is measure-preserving for
  every finite group iff it is a free factor. KL's reading: for b ≡ e and J peeling from ∅,
  Sat_e(J) = Hom(Γ_J, G) with Γ_J free, and proj_K Unif Sat_e(J) is uniform for every finite G iff
  the x_v, v ∈ K, freely generate a free factor of Γ_J. Peeling relative to K certifies this
  combinatorially; KN's example shows that it is not the only certificate. For a single group the
  condition is weaker: x ↦ x⁷ is a bijection of A₅.

**The abelian case (KA)** [paper, refereed].
- **Lemma 2 (a refined Singleton bound).** Let G = Z_p. For a side S with Sat_b(S) ≠ ∅, Sat_b(S)
  is a coset, and its projection on ∂J (U_J or V_J) is a coset of a subspace L_S ⊆ F_p^{∂J}. A
  k-wise uniform coset has at least p^k points, so k_S ≤ dim L_S, and
  dim L_S = |∂J| − |S| + t_S + rank A_S, with A_S the incidence matrix of S on F_S. Summing over
  the two sides, **for every cut, with no girth hypothesis and no condition on k**,

    k_J + k_Jc ≤ (|∂J| − n/3) + t_J + t_Jc − def_J − def_Jc,  with def_S := |F_S| − rank A_S ≥ 0.

  - It is the abelian form of KP's general step t_J + t_Jc ≥ k_J + k_Jc − (|∂J| − n/3) of
    Theorem B, refined through the size of the projection instead of |Sat_b(S)|.
  - It gives Theorem B(2) for Z_p in the form 2k ≤ (|∂J| − n/3) + t_J + t_Jc, for every cut. KP's
    form t_J + t_Jc ≥ 2k needed in addition |∂J| ≤ n/3, from Theorem A with girth and k ≥ 12;
    that form is unproved after the erratum, and with the corrected Theorem A the loss
    |∂J| − n/3 is at most τ₅/12 (at most 2n/39).
- **Lemma 4 (explicit forms).** On a side S, over any F_p:
  - (a) an f0 constraint gives a form of weight 3;
  - (b) a free variable in two f1 constraints j, j′ gives λ = e_j − e_{j′}, of weight ≤ 4;
  - (c) two f1 constraints whose free variables are at distance d in Γ_S give a form alternating
    ±1 along a shortest path, of weight ≤ d + 4;
  - (d) an even cycle of Γ_S, or a connected subgraph of Γ_S with cyclomatic number 2, carries a
    nonzero λ (more unknowns than equations), of weight at most its number of edges.

  In each case the boundary form is nonzero unless its support is an internal dependency.
- **A caveat** (R5). KA noted that Theorem A gives, for Z₃, "min(d^{Z₃}_J, d^{Z₃}_Jc) ≥ 13 ⇒
  |∂J| ≤ n/3" unconditionally. That needs each cover stuck tree to give a nonzero host Z₃ form of
  weight at most its cost. The push-forward of the alternating λ can cancel when the tree wraps
  around a short cycle. R5 found the implication valid under incidence girth > 20. After the
  erratum (R7), even there it gives only the corrected bound |∂J| ≤ n/3 + τ₅/12 (so
  |∂J| ≤ 5n/13); "|∂J| ≤ n/3" is unproved in every case.
- **Exact k_max for Z₃**: 2 on the hosts tested (exact search above).
- [not refereed] KA's notes also contain an obstruction theorem for Z_p on random hosts, which
  rests on recalled expansion facts, and a first-moment computation for "thin" cuts whose global
  maximum is not certified. R5 did not referee them, and they are not used here.

**Hamming separation and Barrington-type embeddings (KB)** [paper, refereed].
- **Lemma H (a fixed cut).** For any 3-uniform host, any G, any b and any J: if x⁰ ∈ U_J,
  x¹ ∈ V_J and D := {v ∈ ∂J : x⁰_v ≠ x¹_v}, then

    MinDel(b) ≤ Σ_{v∈D} min(deg_J v, deg_Jc v).

  So the Hamming distance between U_J and V_J is ≥ MinDel/⌊Δ/2⌋ on Δ-regular hosts, ≥ MinDel/2
  for Δ = 4.
  - *Proof.* Glue a J-solution extending x⁰ and a J^c-solution extending x¹, and give each v ∈ D
    the value of the side where it has at least as many constraints. A constraint can be violated
    only if it lies in J and meets a variable of D valued from x¹, or lies in J^c and meets one
    valued from x⁰. ∎
- **Lemma H′ (all cuts at once; needs |G| ≥ 3).** For every lived state a ∈ A_C and every
  complement w ∈ B_C, |a Δ w| ≥ MinDel(b).
  - It is the proof of D₀ ≥ MinDel (§1.3) applied to two packings. With w = [N] ∖ a′, |a Δ w|
    counts the ports that the packings of a and a′ together cover twice or never. Call a block bad
    if it contains such a port. Each other block holds one Con lesson and exactly one Var(v, ·)
    lesson per variable (two Var lessons of v overlap when |G| ≥ 3). So the values agree, they
    satisfy every constraint whose block is not bad, and MinDel ≤ #bad blocks ≤ |a Δ w|. With
    w = [N] it is D₀ ≥ MinDel.
- **H1 (projections).** Let a projection ρ (each port a constant or a literal of one input bit
  y_i) map a promise problem (Π₀, Π₁) into (A_C, B_C), and let c_i be the number of ports that read
  y_i. Then Σ_i c_i ≤ N, and Σ_{i : y⁰_i ≠ y¹_i} c_i ≥ MinDel for all y⁰ ∈ Π₀ and y¹ ∈ Π₁. So at
  most N/MinDel bits are *crossing-sensitive* (y ∈ Π₀ and y ⊕ e_i ∈ Π₁ for some y). For a fixed
  cut, with inputs x ∈ G^{∂J}, c_i ≥ MinDel/2 (Δ = 4) and at most 2n/MinDel bits are
  crossing-sensitive.
- **The constant δ*** [paper, refereed; recomputed by R5]. For uniform b on any host with
  m = 4n/3 and G = A₅, a first moment over pairs of an assignment and a set of deleted
  constraints gives MinDel ≥ δ*·m − o(m) w.h.p., where
  δ* = 0.147726 is the root of ln 60·(4δ/3 − 1/3) + (4/3)H(δ) = 0 (H the entropy in nats). So
  N/MinDel ≤ 1,232 and 2n/MinDel ≤ 10.15. For Z₃ the same computation gives 0.0553. This
  sharpens the value δ = 0.02 used in §1.3.
- **Consequence for Barrington-type embeddings.** In PARITY, in MOD_q with the promise "≡ 0 versus
  ≡ 1", and in the A₅ word problem, every relevant bit is crossing-sensitive. So on random b they
  project into (A_C, B_C) only with O(1) input bits: at most 1,232 through the ports (any J, P and
  x, J part of the input), at most 10 for a fixed cut. This holds for every host, every cut and
  every group. The embedding of §3 is consistent with this: H_L has MinDel = 1 (s_sat = m − 1).
- **Formulas.** Lemma H′ caps the positive-weight adversaries at (N/MinDel)² (the barrier of
  Høyer–Lee–Špalek), Karchmer–Wigderson covers and fooling sets at 2N/MinDel and, by R8,
  Nechiporuk's method at O(N). It does not cap hardness: coded parity has linear distance
  between its sides and quadratic formula size (`FORMULA-RUNGS.md` §3).
- **What survives** [open].
  - **MinDel = O(1).** Right-hand sides a bounded number of violations from satisfiable (the regime
    of (SD_q) in 6.7, and of H_L), where Lemma H says nothing. This is a different target from
    (K), which is about random b.
  - **Coded reductions.** An AC⁰[p] reduction can compute a good code, so that one input flip
    changes Θ(n) outputs; H1 does not limit it. No such reduction is known. Calibration (KB): for
    Z₃ at p = 3 it must fail, since the Gauss form separates in depth-2 AC⁰[3] (§7.1).

**What is left of (K)** (R5's verdict, corrected by R7 after the erratum; superseded on random
hosts by KM, refereed by R14).
- **Refuted w.h.p.: (K) as stated.** For A₅, and every G of even order, on random 4-regular hosts,
  with probability 1 − O(1/n), no cut has both boundary projections 5-wise uniform, for any b. This
  also excludes (K_supp) and (k, δ)-almost uniformity with δ < 1/4. Peeling certifies at most
  k = 4 there, for every G.
- **Open:** |G| odd on random hosts; other host families (3-regular, mixed, explicit, girth growing
  with n); k ≤ 3 asymptotically; (TD); Corollary A on every 4-regular host.
- The items below, written before KM's result, remain the best results off random hosts. Under
  incidence girth > 20 and on every 4-regular host they are unchanged, and the requirements listed
  under "Not refuted" now describe a witness only on such hosts.
- **Capped linearly, k ≤ 11 open: k-wise uniformity certified for every b.** Before the erratum
  each item read k ≤ 11; that came from Theorem A.
  - **Peeling**, on every 4-regular host with injective scopes, with no girth and no randomness:
    k ≤ max(11, n/39) (the peeling cap). Corollary A (min(d_J, d_Jc) ≤ 12) is open. On every host
    tested (n ≤ 90) min(d_J, d_Jc) is at most 3, so peeling gives at most 2-wise uniformity there.
  - **Surjective all-b uniformity** (the repaired Theorem C): if every b ∈ G^m satisfies both sides
    and gives k-wise uniform projections, then k ≤ max(11, n/39), and k ≥ 12 needs τ₅ ≥ 24k. This
    holds under incidence girth > 20, and w.h.p. on random 4-regular hosts when |G| is even, A₅
    included. It covers peeling after Nielsen moves or free-factor changes and measure-preserving
    word maps. For |G| odd on random hosts nothing is shown (R5's bookkeeping is withdrawn).
  - **2-core-free sides**, for every G and every b, in the scope of Theorem B: k ≤ max(11, n/39).
- **Not refuted: (K) for a fixed random b, with k = n^{Ω(1)}.** For A₅ on random 4-regular hosts,
  w.h.p. (Theorem B through Lemma 4′, and Corollary B′, as corrected), a witness cut J with
  k ≥ 12 must have:
  - **excess** t_J + t_Jc ≥ 2k − (|∂J| − n/3): |Sat_b(J)|·|Sat_b(J^c)| is at least
    |G|^{2k − (|∂J| − n/3)} times its average over b. For k > n/39 this forces **sides with
    2-cores**, so that their satisfiability depends on b; for 12 ≤ k ≤ n/39 it does not. (Before
    the erratum: excess ≥ 2k, and 2-cores for every k ≥ 12.)
  - **|∂J| ≤ n/3 + τ₅/12**, so |∂J| ≤ 5n/13 (n/3 before the erratum), and no stuck tree of cost
    ≤ k on either side (Lemma 4);
  - **k ≤ 0.1385n** (Corollary B′; 0.113n before the erratum).

  J must be chosen after seeing b: a fixed cut has an excess of 2k with probability
  ≤ |G|^{(|∂J| − n/3) − 2k}, but the union over the 2^m cuts closes only above 0.1385n. The
  uniformity of such a cut may still be b-independent once both sides are satisfiable (fusion or
  abelian criteria): Theorem C does not apply to it. b enters it only through the holonomy of the
  port graphs of its K-cores (KN).
- **Single cycles fail for A₅** (KN). A stuck cycle core is non-uniform on its K-variables for
  every b, at total variation ≥ 1/4, whatever its length. By Lemma 4′, for |G| even every connected
  stuck set of cycle rank ≤ 1 with at most k private variables kills k-wise uniformity, for every
  b.
- **Before KM's result neither direction was settled.** For A₅ on random 4-regular hosts (K) is
  now refuted (KM); a witness, if any, must be sought on other hosts or for odd |G|. No candidate
  witness is known. After the erratum even peeling is excluded by proof only above n/39. The
  exact searches for peeling stop at n = 90. Those for stuck trees and tight unicyclic sets (KS)
  hold for every b and reach n = 300: for A₅ they exclude 4-wise uniformity on every host tested,
  which says nothing about k = n^{Ω(1)}. A witness
  would still give AC⁰ bounds through Theorem 5.2. Nothing here bears on P versus NP directly.

## 6. AC⁰[p] on expanding hosts: the Razborov–Smolensky route

### 6.1 The target of the method [paper, refereed; Razborov–Smolensky recalled]

- A depth-h AC⁰[p] circuit of size S has a probabilistic F_p-polynomial of degree
  ((p − 1)⌈log(S/ε)⌉)^h with pointwise error ε [recalled].
- A polynomial P *errs* at w ∈ A_C ∪ B_C if P(1_w) ≠ 0 for w ∈ A_C, or P(1_w) ≠ 1 for w ∈ B_C.
- **Minimax** [paper, refereed]. The pair (A_C, B_C) has a probabilistic F_p-polynomial separator of
  degree D with pointwise error ε iff, for every distribution μ on A_C ∪ B_C, some polynomial of
  degree ≤ D errs on at most ε of μ. Let pdeg_ε^{(p)}(A_C, B_C) be the least such D.
- Every Razborov–Smolensky-type argument is a lower bound on pdeg, and conversely
  pdeg_{1/3}^{(p)} ≥ n^δ gives depth-h AC⁰[p] size exp(Ω(n^{δ/h})). (This is R4's wording; AC wrote
  that pdeg is "exactly" the target.)

### 6.2 Exact designs do not reach it [paper, refereed; asymptotically, for h ≥ 2]

A design of degree d over F_p (`DEGREE-INVARIANTS.md` §1.2) is a function c : A_C → F_p with
Σ_{w∈A_C} c_w P(w) = P([N]) for every P of degree ≤ d.
- **Use through the union bound.** Sample the probabilistic polynomial of a separator. The design
  identity contradicts the sample only if the sample is correct on all of supp(c) ∪ {[N]} at once.
  By the union bound this needs ε·(|supp c| + 1) < 1. This is the only use considered here; it is
  not a theorem about every possible use of designs (R4).
- **Supports are large** [paper, refereed; R4's constant]. |supp c| ≥ e^{dD₀/N}. Draw d ports Q
  independently and uniformly. For each w ∈ supp(c), |[N] ∖ w| ≥ D₀, so
  Pr[Q ⊆ w] ≤ (1 − D₀/N)^d ≤ e^{−dD₀/N}. If |supp c| < e^{dD₀/N}, some Q has Q ⊄ w for every
  w ∈ supp(c). Then the monomial x^Q, of degree ≤ d, vanishes on supp(c) and equals 1 at [N],
  against the design. (AC had the weaker bound exp((d − 1)D₀/N), also true.)
- **Consequence.** With D₀/N = Θ(1) (§1.3) the union bound needs ε < e^{−Ω(d)}, so the
  Razborov–Smolensky degree is at least (c_p·d)^h > d for h ≥ 2 and d large: no contradiction. At
  depth 1, or with the small constant D₀/N ≈ δ/182 for A₅, the comparison depends on constants;
  hence "asymptotically, for h ≥ 2" (R4).
- [heuristic] The gap is structural. Designs are a Nullstellensatz object: they kill degree-d
  Nullstellensatz refutations and exact degree-d zero sets. Turning them into AC⁰[p] lower bounds
  looks like the circuit analogue of the open AC⁰[p]-Frege problem [recalled].

### 6.3 What exact designs give: the exact-degree depth-2 slice [paper, refereed]

- Theorem A of `DEGREE-INVARIANTS.md` gives, for a prime q ∤ |G| and every b, a design over F_q of
  every degree d ≤ c·s_exp/(2(c + 3)): no polynomial of degree ≤ d vanishes on A_C and not at [N].
- A MOD_q gate with any accepting set R ⊆ Z_q, over ANDs of at most d literals, is the 0/1
  polynomial Σ_{r∈R} (1 − (s − r)^{q−1}), where s is the sum of the ANDs. Its degree is ≤ (q − 1)d.
  An AND, or any Boolean combination, of t such gates has degree ≤ t(q − 1)d.
- Such a circuit that separates (0 on A_C, 1 at [N] ∈ B_C) contradicts the design when
  t·d·(q − 1) ≤ c·s_exp/(2(c + 3)). Only the point [N] is used. The reverse orientation is covered
  by κ, or by complementing R.
- **Conclusion.** On expanding hosts, for a prime q ∤ |G|, no such separator with
  t·d·(q − 1) ≤ c·s_exp/(2(c + 3)) exists, of any size. On random hosts the threshold is about
  εn/8. For A₅ this covers q ≥ 7; for q ∈ {2, 3, 5} it would follow from Conjecture B. This is the
  exact-F_q-degree slice of AC⁰[q] (R4), the part of AC⁰[q] that exact designs control.

### 6.4 k-wise uniformity is not the right condition for AC⁰[p] [paper, refereed; recalled]

- k-wise uniform pins do not fool AC⁰[p]: for Z₃, a k-uniform cut, if it exists, is still separated
  by one MOD₃ gate, the interpolant of §2.
- The replacement is a robust low-degree condition, not a moment condition: a pair (μ_A, μ_B) on
  (A_C, B_C) such that every test [P = 0] with P of degree ≤ D over F_p has advantage < 1 − 4ε. If a
  separator agreed with P on a 1 − ε fraction of (μ_A + μ_B)/2, then Pr_{μ_A}[P = 0] ≥ 1 − 2ε and
  Pr_{μ_B}[P = 0] ≤ 2ε.
- The known pairs of this kind are of MOD_q type (Smolensky: dimension counting on the agreement
  set). Fooling AC⁰[p] with short seeds is itself open [recalled].

### 6.5 The open statement (P_p) [open; the statement is refereed]

**(P_p)** For a host family and right-hand sides b: pdeg_{1/3}^{(p)}(A_C, B_C) ≥ n^δ for some δ > 0.
- **Through pinned splits.** Up to constant factors in the degree and an additive O(log 1/ε) term,
  (P_p) is equivalent to the existence of a distribution on pinned splits (J, x) ∈ PS_A ∪ PS_B that
  makes every polynomial of degree n^δ err with probability ≥ 1/3. The losses (R4): the forward map
  of Corollary 2.2 is NC⁰, of degree ≤ 4; fail_A and fail_B are large ORs, of probabilistic degree
  O(log 1/ε). With δ free this is harmless.
- Such a distribution must be weight-matched (§1.3) and supported on doubly consistent states
  (§1.5).
- (P_p) gives depth-h AC⁰[p] size exp(n^{Ω(δ/h)}) for (Sep), hence for (Inv).
- **Status.** True on H_L for every p when G = A₅, and for every p ≠ 3 when G = Z₃ (Theorem 3.3,
  through Smolensky). False for Z₃ at p = 3 on every host: the Gauss separator is exact, of degree
  p − 1. Open for A₅ on random expanding hosts; R4 singles out p ∈ {2, 3, 5}.

### 6.6 (P_p) and Conjecture B: no implication is known [paper, refereed, repaired]

- Conjecture B (`DEGREE-INVARIANTS.md` §6.1) is an exact statement: for A₅ and q ∈ {2, 3, 5}, on
  random hosts, no polynomial of degree o(n) over F_q vanishes on A_C and not at [N]. (P_q) is an
  approximate one.
- Both imply that no exact F_q-separator of A_C from B_C has degree o(n^δ). [paper, refereed]
- **No implication is known in either direction** (R4). AC's notes said "neither implies the
  other", which is not proved. Heuristically, B is worst-case at the single point [N] with zero
  error, while (P_q) is average-case over B_C with constant error and blind to the single point [N]
  [heuristic].
- **In the abstract setting the two kinds of property are independent** [paper, refereed; R4]:
  - A = {0,1}^N ∖ {1^N} and B = {1^N}: every polynomial that vanishes on A and not at 1^N is
    c·Π_i x_i, of degree N, yet AND has probabilistic degree O(log 1/ε);
  - A = {w : w₁ = 0, ⊕_{i≥2} w_i = 0} and B = {1^N} ∪ {w : w₁ = 0, ⊕_{i≥2} w_i = 1}: x₁ is a
    degree-1 separator at 1^N, while the probabilistic degree over F₃ is Ω(√N) (Smolensky on the
    subcube w₁ = 0).

  Neither example has the κ-symmetry of curricula, so nothing follows for C_b.
- **A common strengthening** [heuristic] ("spread robust designs", AC). A distribution over pairs
  (β ∈ B_C, a design c_β fooling β against A_C) such that the identity Σ_w c_w P(w) = P(β) still
  forces a contradiction after an adversary corrupts an ε-fraction, in the induced measure, of the
  supports. Smolensky's MOD_q argument is of this robust type. The closure designs of Theorem A are
  not: their supports are exponentially large, and every point counts (6.2).
- At Z₃ over F₃ both fail through the Gauss functional: at the design level the normalisation
  |G|^e ≡ 0 fails, and at the circuit level one MOD₃ gate is an interpolant. That this is one
  mechanism is AC's reading [heuristic].

### 6.7 Sparse designs [paper, refereed; (SD_q) open]

- If C_b has a design of degree d over F_q with support of size M, every depth-h AC⁰[q] separator
  has size S ≥ 2^{d^{1/h}/(Cq)}/(2M + 2). Take the Razborov–Smolensky polynomial with
  ε = 1/(2M + 2), and the union bound over the M + 1 points of supp(c) ∪ {[N]}.
- This is useful iff log M ≪ d^{1/h}. By 6.2 that is impossible when D₀/N = Θ(1) (random b, far
  from satisfiable). It is not excluded when D₀ = O(1), that is, when b is a bounded number of
  violations away from satisfiable: Theorem A still gives designs of degree Ω(n) for q ∤ |G|, since
  it holds for every b, while 6.2 only gives log M ≥ dD₀/N = O(d/n).
- **(SD_q)** [open]: for b with D₀ = O(1) on expanding hosts, are there designs of degree n^{Ω(1)}
  with support exp(n^{o(1)})? A positive answer gives AC⁰[q] lower bounds: for q ∤ |G| through
  designs of the type of Theorem A, for q | |G| through a sparse form of Conjecture B.
- The closure designs of Theorem A have support ≥ |G|^{Ω(d)} (uniform measures on Sat(K)), so they
  are not sparse. Sparsity would need a new construction, for example a Carathéodory-type selection
  inside the span [heuristic].

## 7. Calibration

### 7.1 Z₃ [paper, refereed]

For every unsatisfiable b and every host, the F₃ Gauss certificate gives a separator and an
invariant computed by a depth-2 AC⁰[3] circuit: one MOD₃ gate on a linear form of the ports (the
Gauss functional, Proposition 3 of `LINEAR-INVARIANTS.md`). Cut by cut it restricts to the
interpolant of §2. So every AC⁰[3] lower-bound argument must fail for Z₃.

### 7.2 Random b with Hom(G, Z_p) ≠ 0 [paper, refereed; R4]

- Let φ : G → Z_p be onto. For b uniform and m ≥ n + ω(1), the abelianised system
  X_{W(j,1)} + X_{W(j,2)} + X_{W(j,3)} = φ(b_j) over F_p is unsolvable with probability
  ≥ 1 − p^{−(m − rank)} → 1.
- Then Proposition 3 of `LINEAR-INVARIANTS.md` applies with χ = φ. A dependency λ of the
  abelianised rows with Σ_j λ_j φ(b_j) ≠ 0 gives the linear form ℓ(c_j) = −λ_j φ(b_j), ℓ(σ_j) = 0,
  ℓ(e_{v,j,h}) = λ_j φ(h). It vanishes on every lesson and not at [N]; the term 3Φ·Σ_j λ_j, with
  Φ = Σ_h φ(h), vanishes for every p, since 3Σ_j λ_j = Σ_v Σ_{j∋v} λ_j = 0. So {w : ℓ(1_w) = 0} is
  an invariant computed by one MOD_p gate.
- [checked; R4] S₃ with the sign map, on five random 4-regular hosts with n = 24 and m = 32: on
  each, all 1,296 lessons have ℓ = 0, and ℓ([N]) = 1.
- So, on random b, the calibration condition at AC⁰[p] is Hom(G, F_p) = 0, as for S2 and
  Conjecture B. On worst-case pairs such as H_L, the sufficient condition of Theorem 3.3 is "G is
  not a p-group".

### 7.3 What each argument uses [paper, refereed, repaired; the methodological point is heuristic]

- **Theorem 3.3** (H_L) uses an element of prime order q ≠ p. For Z₃ at p = 3 there is nothing to
  embed, consistently with 7.1. It does not use perfection. It also gives AC⁰[3] bounds for S₃, A₄
  and Z₆ on H_L, consistently: their systems are NP-complete or need MOD₂.
- **The depth-2 slice** (6.3) uses q ∤ |G| (Theorem A), which implies Hom(G, F_q) = 0.
- **The necessary condition at fixed p is Hom(G, F_p) = 0** (R4). For G ≠ 1 it implies that G is
  not a p-group (a nontrivial p-group P has P/Φ(P) ≅ F_p^r with r ≥ 1), hence, by Cauchy, that G
  has an element of prime order q ≠ p. AC's draft asked for "perfection and an element of order
  prime to p" as two ingredients. That is one hypothesis, not two, and at a fixed p even perfection
  is more than needed: Z_q with q ≠ p satisfies Hom(Z_q, F_p) = 0, and an AC⁰[p] bound is expected
  for it.
- **The methodological thesis** [heuristic]. Conjecture B and Theorem A control exact degree (one
  point [N], zero error). An AC⁰[p] bound needs approximate degree (6.2), and the only known robust
  mechanism is Smolensky's. The AC⁰[p] rung does not follow from Conjecture B by any known
  implication: B gives the depth-2 slice of 6.3 for q ∈ {2, 3, 5}, and nothing more.
- On worst-case hosts "G is not a p-group" suffices (H_L). Its necessity there is not shown.

### 7.4 The twin test at AC⁰ [paper, sketch; R4]

No abelian twin lies in AC⁰. The twin test is still not vacuous there on random hosts. `TOPDOWN.md`
§5 Q lists the binary shadow as NC¹ on a fixed host. For its membership function g (not for C_b) on
random hosts, the BFS trees of the shadow graph have depth O(log n), so every fundamental cycle has
length O(log n), and g is an AND of DNFs of size poly(n): AC⁰. Theorem 5.2 passes this test: for the
shadow, two boundary variables joined inside J kill the 2-wise uniformity of the cut.

## 8. Numerical checks [checked]

**What these are.**
- Exact computations that detect reasoning errors; they do not replace the proofs.
- The instances for Theorem 2.1 are tiny (n = m = 5 for AC's check). H_L was run up to
  N = 3,640 ports.
- The scripts and raw outputs are in the working notes, not in the repository, except R7's
  `kp_theoremA_cex.py` (in this folder; `python3 kp_theoremA_cex.py`, deterministic, under a
  second).
- The checks of §5.5 decide two-sided peeling exactly up to n = 90 (n = 120 undecided), run local
  searches up to n = 240, and compute group marginals on small cores. R5's code is independent of
  the collaborators', except that R5 reproduced KP's hosts by seed. R7's code for the erratum is
  independent of LK's and of R5's (it reuses only LK's description of the host).

| by | what | result |
|---|---|---|
| AC, re-run by R4 | Theorem 2.1: 360 random pinned splits, Z₃ and S₃, n = m = 5, exact-cover search | 0 mismatches; only 85 positive memberships; (c) not tested |
| R4 | Theorem 2.1 (a), (b): Z₃, S₃, A₄, Z₅, 870 trials, SAT-based exact cover | 0 mismatches (594 positive memberships) |
| R4 | full enumeration of A_C on 5 tiny instances: soundness of the local tests, Theorem 2.1(c), exhaustive (a), (b) | 0 failures |
| AC | Lemma 3.1, brute force, Z₃, L = 4 | b unsatisfiable |
| AC, re-run by R4 | Lemma 3.2 on the full A₅ curriculum (q = 2, 3, 5) and the Z₃ control | 32 states, 0 mismatches |
| R4 | Lemma 3.2, every y: Z₃, Z₅, S₃, A₄, A₅ (q = 2, 3, 5), up to 3,640 ports and 73,740 lessons | 184 states, 0 mismatches; residues ∉ {0, 1} in neither set |
| R4 | H_L unsatisfiable, every m − 1 constraints satisfiable (Z₃, S₃, A₅ at L = 6; A₅ at L = 10) | confirmed |
| R4 | the Z₃ Gauss interpolant on 40 cuts | 0 violations |
| R4 | the S₃/F₂ linear invariant of 7.2, five random 4-regular hosts | ℓ = 0 on all 1,296 lessons of each, ℓ([N]) = 1 |
| R4 | promise-MOD_q reductions, all residue-level adversaries | AC's two-query formula: 0 / 4 / 32 errors for q = 3 / 5 / 7; (q − 1)-copy formula: 0 |
| R4 | the lift of 5.1, exact | λ exactly 2-wise independent on bits, not 4-wise |
| R4 | half-cuts of 4-regular hosts, n = 300 | 0.677 of the J-constraints all on ∂J; \|F\| < \|J\| in 20 of 20 |
| R4 | b-dependence of k-uniform cuts, S₃ | the example of 5.2 |
| R5 | 5.5, Lemma 3: 973 random one-sided structures, every admissible θ; 12 perturbation runs from all-f2 sides | largest slack −2 (−1 under local search); never above 0 |
| R5 | 5.5, local search maximising min(L_J, L_Jc), n = 60 to 240 | never above 4 (not the maximum: 5 by exact search, KS) |
| KS, re-checked by R11 | 5.5, exact SAT search over all cuts for stuck trees (closing costs) and tight unicyclic stuck sets of cost ≤ 4, 30 random 4-regular hosts (`reg.py`, n = 60 to 300, seeds 1–5) | A₅: no cut with M(J) ≥ 5 on 26 hosts (n ≤ 240, and n = 300 seed 1); M(J) = 4 on all 30 (27 by a star); trees only: max min(L_J, L_Jc) = 5 on 20 hosts, 4 on 6, never 6; Z₃ (even cycles only): no cut with M(J) ≥ 5 for n ≤ 240; hosts without cycles of ≤ 4 constraints: undecided |
| KM, re-checked by R14 | 5.5, first moment for min(L_J, L_Jc) ≥ 6: interval certificate of sup Φ₆ (12,918 boxes, exact vertex re-evaluation), and Φ₅ at σ = 0.235 | sup Φ₆ ≤ −0.0075 on [1/256, 1/2]; sup Φ₅ ≥ 0.0202 |
| R14 | 5.5, local form against the greatest fixed point (33,568 sides); coarse encoding against all 73,722 cuts of six hosts (n = 9, 12); 2- and 3-cycles over all slot patterns (Z₂, Z₃, S₃, A₄, A₅); independent certificate (8,367 boxes); disjointness of KM's boxes; exhaustive search, n = 12, 15, 18 (11 hosts) | 0 mismatches; 2-cycles never surjective, tight 3-cycles never surjective over S₃, A₅ and always over Z₃; sup Φ₆ ≤ −0.0050; boxes disjoint; no cut with min(L_J, L_Jc) ≥ 6 |
| LK, re-checked by R7 | 5.5, the counterexample to Theorem A, N = 4 and 8 (`kp_theoremA_cex.py`): closing costs by Knuth's algorithm and by plain iteration, Lemma 3 for θ = 3, 4, 5, the boundary identity, the Lean bounds, d_J and d_Jc | L_J = 13, L_Jc = ∞, 3\|∂J\| = n + 3N/4: Theorem A fails; Lemma 3 holds, with equality at θ = 3; 12\|∂J\| ≤ 4n + τ₅ holds; d_J = 4, d_Jc = 0 |
| R7 | 5.5, simulated annealing over 4-regular hosts and cuts maximising min(d_J, d_Jc), exact d_S by MILP, n = 30, 45 (two seeds), 60, about 26 minutes per run | min(d_J, d_Jc) = 3 in every run (reached within 901 steps), never 4 |
| R5 | 5.5, validation of the exact search: MaxSAT d_S against exhaustive search (600 triples), lazy search against exhaustive search (120 decisions) | 0 mismatches |
| KP, re-run by R5 | 5.5, exact two-sided peeling on 4-regular hosts, T = 4: KP's 18 hosts (n = 15 to 90); R5's reruns of 12 of them by seed and 6 fresh hosts | no cut; T = 3 attained only for n ≥ 30; n = 120 undecided |
| KP, re-verified by R5 | 5.5, 3-regular hosts | T = 5 cuts at n = 90 and 120 confirmed (d = L = 5); T = 6 UNSAT at n = 120, 150 not reproduced |
| KA | 5.5, exact Z₃ criterion over all cuts, n = 45 and 60 (4 hosts) | k_max = 2 |
| R5 | 5.5, Lemma 4′: random unicyclic stuck structures, random b | non-surjective for S₃ (305/305), A₄ (225/225), A₅ (150/150); Z₃, F₂₁: tight odd cycles surjective (151/151, 58/58) |
| R5 | 5.5, KN's cycle formula against direct counts (Z₃, F₂₁, S₃, A₄, A₅) | 0 mismatches; A₅ total variation 0.2500 at ℓ = 3 |
| R5 | 5.5, KN's free-factor example (A₅, S₃, A₄, Z₃) and R4's S₃ example under gauge (A₅, S₃, A₄) | \|G\| extensions everywhere; uniform iff b₄ = e (A₅), iff the normal closure of b₄ is abelian (S₃, A₄) |
| R5 | 5.5, A₅ fusion data; the constant δ* of KB | as stated in 5.5; δ* = 0.147726 |

## 9. Literature

R4 read the introduction of BIVW and the introduction and §2 of FPPR; the other items are
[recalled] (memory or abstracts).
- **Bounded depth.** Håstad's switching lemma: depth-h circuits for PARITY need size
  exp(Ω(n^{1/(h−1)})). Razborov (1987) and Smolensky (1987): MOD_q ∉ AC⁰[p] for distinct primes,
  with size exp(Ω(n^{1/(2h)})) at depth h, through probabilistic F_p-polynomials. [recalled]
- **Fooling AC⁰.** Braverman (ECCC TR09-011; JACM 2010): polylog-wise independence fools AC⁰. Tal,
  "Tight bounds on the Fourier spectrum of AC⁰" (ECCC TR14-174; CCC 2017): k = (log(S/ε))^{O(h)}
  suffices. AC's notes gave another ECCC number for Tal; R4 corrected it. Lifted to the alphabet G
  in 5.1. Alon–Goldreich–Mansour: additive almost k-wise independence. ECCC TR25-058 (Alekseev,
  Göös et al., "Generalised Linial–Nisan conjecture is false for DNFs"): a counterexample to
  Aaronson's conjecture, for the multiplicative notion of almost k-wise independence; it is not a
  statement about AC⁰ in general. [recalled]
- **Indistinguishability.** Bogdanov–Ishai–Viola–Williamson (BIVW; CRYPTO 2016, ECCC TR15-182)
  [read: introduction]. Bogdanov–Dinesh–Filmus–Ishai–Kaplan–Srinivasan (BDFIKS; ITCS 2022, ECCC
  TR21-093). Sherstov–Wu (arXiv 1901.00988): threshold degree Ω(n^{1−ε}) in AC⁰. Bun–Kothari–Thaler
  (BKT; SODA 2019 and Quantum 2021, arXiv 1809.02254): approximate degree Õ(n^{1−2^{−d}}) for
  linear-size depth-d AC⁰. The statements used are in 5.3. [recalled, except BIVW]
- **Random local functions** (R4's pointers) [recalled]. Applebaum's survey on random local
  functions: local functions whose outputs are k-wise independent fool AC⁰ by Braverman, the
  analogue for CSP images of §5. Applebaum–Lovett, algebraic attacks against random local functions
  (STOC 2016): exact-degree distinguishers, the analogue of 6.2–6.3.
- **Closure lemmas, free factors, the irregular Moore bound** (5.5) [recalled; KL read the first
  three, R5 did not]. Benabbas–Georgiou–Magen–Tulsiani (BGMT; ToC 2012, Lemma 3.2 / Claim 3.3) and
  Kothari–Mori–O'Donnell–Witmer (KMOW; arXiv 1701.04521, STOC 2017): the closure (peeling) lemma
  for CSPs with pairwise uniform predicates; (PEEL) is its case of arity 3. Puder–Parzanchevski
  ("Measure preserving words are primitive", JAMS 2015, arXiv 1202.3269): measure-preserving for
  every finite group iff a free factor. Alon–Hoory–Linial (2002): the irregular Moore bound, used
  in KL's Lemma M.
- **Interpolation.** Krajíček and Pudlák: feasible interpolation and disjoint NP pairs [recalled].
  FPPR (arXiv 1703.02469) [read by R4: introduction and §2], the closest antecedent of §2, is
  described and compared there; Hrubeš–Pudlák (FOCS 2017) is the split random-CNF version
  [recalled]. Bonet–Domingo–Gavaldà–Maciel–Pitassi: no feasible interpolation for bounded-depth
  Frege under a Diffie–Hellman assumption, that is, hardness of separating NP pairs for P/poly, not
  for AC⁰[p] [recalled]. Lower bounds for AC⁰[p]-Frege are open [recalled].
- **Group programs.** Barrington: the A₅ word problem and NC¹ (`TOPDOWN.md` §5 Q). Polynomial-length
  programs over p-groups (more generally over nilpotent groups) compute only functions of bounded
  F_p-degree and cannot compute AND (Barrington–Straubing–Thérien 1990); over solvable groups one
  gets ACC⁰, over non-solvable groups NC¹. [recalled] AC's notes attributed to Barrington–Thérien
  the statement that programs over p-groups compute exactly the AC⁰[p]-type functions; R4 notes that
  this is inexact. The mechanism of Theorem 3.3, an element of order q giving MOD_q, is right.
- **Inductive invariants.** Feldman–Immerman–Sagiv–Shoham (POPL 2020; arXiv 1910.12256): information
  lower bounds for inferring CNF and DNF invariants in the Hoare-query model [recalled]. They
  concern learning, not the circuit size of the invariants of a fixed system. No circuit-class lower
  bound for inductive invariants was found.
- **Prior work.** Neither AC nor R4 found work on the AC⁰[p] separation of NP pairs from random
  CSPs, or of cut group systems; R4 did not search systematically. "No prior work" is plausible for
  AC⁰[p] and for group systems, and false for monotone circuits (FPPR, Hrubeš–Pudlák). Since §3
  makes the AC⁰[p] question easy on handle hosts, any novelty claim must be restricted to expanding
  hosts, where everything beyond 6.3 is open.

## 10. Reading

- **The rung must be posed on expanding hosts without a channel.** On H_L, a host with maximal
  satisfiability width (s_sat = m − 1) and no expansion (s_exp = O(1)), MOD_q projects into the pair
  through pins. There the AC⁰ and AC⁰[p] rungs are provable now, by Håstad and Smolensky, for every
  G that is not a p-group, with nothing specific to A₅. H_L satisfies every host hypothesis of S2
  and none of Theorem A. So the rung means something only on expanding, channel-free hosts ((E2) of
  `TOPDOWN.md`, and the hosts without a channel of its §5 Q), not under a satisfiability-width
  hypothesis. On such hosts only the exact-degree depth-2 slice of 6.3 is proved.
  The doubled host H_ext of `HOST-MAP.md` §4 is the H_L template with expanders: it is expanding
  and has Θ(n)-uniform cuts, so the AC⁰ bound of Theorem 5.2 holds on its curricula, but it holds
  for Z₅ too, with nothing specific to A₅, and H_ext is not 3-uniform (arity 4, a degree-2 seam).
  It is not the rung of this section.
- **What the rung is.** By Theorem 2.1 and Corollary 2.2, separating the lived states from their
  complements is computing, uniformly in J, a Craig interpolant of b cut along ∂J. This places the
  rung next to interpolation in proof complexity (FPPR), with the constraints split instead of the
  variables.
- **Three precise open statements** (R4's assessment).
  - **(K)**: k-uniform cuts of (H, b) with k = n^{Ω(1)}, for A₅ on random 4-regular hosts with
    random unsatisfiable b. It would give the AC⁰ rung (Theorem 5.2). **It is false w.h.p.**
    (KM, refereed by R14; 5.5): every cut has min(L_J, L_Jc) ≤ 5, so k ≤ 4 for |G| even, for
    every b. What follows is the assessment before that result. After 5.5 and its erratum,
    certificates valid for every b, peeling included, stop at k ≤ max(11, n/39), which does not
    exclude k = n^{Ω(1)}; whether they stop at k ≤ 11 is open. A witness for a fixed random b needs
    |∂J| ≤ 5n/13, an excess t_J + t_Jc ≥ 2k − (|∂J| − n/3) (sides with 2-cores once k > n/39) and
    k ≤ 0.1385n. Before the erratum R5's verdict read: only the version for a fixed random b is
    open, with k ≤ 11 for every-b certificates, |∂J| ≤ n/3, excess ≥ 2k and k ≤ 0.113n.
  - **(P_p)**: pdeg_{1/3}^{(p)}(A_C, B_C) ≥ n^δ for A₅ on such hosts, p ∈ {2, 3, 5}. It gives the
    AC⁰[p] rung. It is false for Z₃ at p = 3, and no implication with Conjecture B is known.
  - **(SD_q)**: designs of degree n^{Ω(1)} with support exp(n^{o(1)}) when D₀ = O(1). It gives
    AC⁰[q] bounds through the union bound.
- **What the obstructions of 5.5 say** (corrected after the erratum to KP's Theorem A). Peeling
  is capped at k ≤ max(11, n/39) on every 4-regular host; that it stops at k ≤ 11 (Corollary A)
  is open, and the exact searches find min(d_J, d_Jc) ≤ 3 up to n = 90. Certificates that hold
  for every b with both sides satisfiable for every b are capped likewise (the repaired Theorem C,
  under incidence girth > 20, or w.h.p. for |G| even). So peeling-type certificates of (K) with
  12 ≤ k ≤ n/39 are not excluded by proof on every host, only made implausible by the searches; on
  random hosts KM's first moment excludes k ≥ 5 w.h.p. for every G (min(d_J, d_Jc) ≤ 5). Above n/39
  what is left is a statement for a fixed b, about cuts whose sides have 2-cores and a large
  excess. On random b, KB's Lemma H puts the two sides of every cut at Hamming distance
  ≥ MinDel/2 = Θ(n) (§1.3), so word-problem embeddings by projections, the mechanism of §3, carry
  O(1) bits there. They survive only for MinDel = O(1), or through coded AC⁰[p] reductions; both
  are open.
- **Calibration and the twin test.** (E8) applies at AC⁰[p] for every p, not only p = 3: AC⁰[p]
  contains the Z_p twin and, for random b, every G with Hom(G, Z_p) ≠ 0 (7.2). The phrasing of (E8),
  "a lower bound for a problem in P is wrong", does not transfer to AC⁰[p], where lower bounds for
  problems in P are legitimate. The test becomes: the argument must fail for the twins contained in
  AC⁰[p]. The Barrington and binary-shadow twins (word problems, NC¹-complete for A₅) are not in
  AC⁰[p]; on handle hosts they make the rung easy to prove, not wrong (R4). On random b the
  condition at fixed p is Hom(G, F_p) = 0.
- **No barrier.** Håstad and Razborov–Smolensky are natural, and AC⁰[p] has no strong PRFs (CIKK)
  [recalled; `TOPDOWN.md` §5ter]. That the rung is provable on H_L is consistent with this.
- **Separation, not closure.** The target (Sep) drops the closure that (E4) and (P1) ask for on the
  P/poly route. This is fine at a barrier-free level, but nothing here says how closure could be
  used.
- **What this is not.** AC⁰ and AC⁰[p] are weak classes, for which exponential lower bounds for
  explicit functions are classical. Nothing here is a lower bound against a strong class, and none
  of this bears on P versus NP directly. Nothing here proves NP ⊄ P/poly.
- **Formulas** (`FORMULA-RUNGS.md`, FR, refereed by R8). For A₅ C_b on random hosts only a linear
  formula bound is proved. The quadratic bounds on H_L and on the doubled host, and the cubic
  bound for general curricula, are transported, with nothing specific to A₅.

## 11. Open

- **(P_p)** and **(SD_q)** (§10). (K) is false w.h.p. on random 4-regular hosts for |G| even
  (5.5, KM). Open around it: |G| odd on random hosts (tight 3-cycles), k ≤ 3 asymptotically, other
  host families; off random hosts, certificates valid for every b with 12 ≤ k ≤ n/39, and, for a
  fixed b, cuts with |∂J| ≤ 5n/13, excess t_J + t_Jc ≥ 2k − (|∂J| − n/3) and k ≤ 0.1385n.
- **Long propagation chains** on random hosts (4.3).
- **k-uniform cuts beyond the partial result** (5.4): both sides of the cut, non-abelian G, and
  supports larger than s.
- **Back to 3-uniform hosts** (`HOST-MAP.md` §4.6): the doubled-host curricula have Θ(n)-uniform
  cuts thanks to a degree-2 seam and arity 4. Whether such cuts can be kept on 3-uniform 4-regular
  hosts is where they meet the obstructions of 5.5.
- **The peeling constant** (5.5): max min(d_J, d_Jc) is at most 3 on every 4-regular host tested,
  and at most 5 w.h.p. on random 4-regular hosts (KM's first moment, through Lemma 1).
  KP's Corollary A (≤ 12 on every 4-regular host) is open after the erratum beyond n < 612; what
  is proved is k ≤ max(11, n/51) and k = O(n^{0.387}) for two-sided peeling (Theorem A′).
  Whether min(d_J, d_Jc) is bounded at all, and whether ≤ 3 holds, are open. A counterexample to Corollary A must use the stopping distance on both sides (the
  lifted counterexample to Theorem A has d_J ≥ 13).
- **KP's Theorem A, corrected** (5.5): the largest |∂J| over cuts of 4-regular hosts with
  min(L_J, L_Jc) ≥ 13 lies between n/3 + n/2919 and 19n/51 (Theorem A′); on which cuts
  |∂J| ≤ n/3 holds beyond the scale condition of Lemma 3, and whether a finer charging improves
  19n/51, are open.
- **Theorem B without girth for |G| odd** (5.5): R5's bookkeeping, which gave k ≤ 11 + O_P(1) on
  random hosts, used Theorem A and is withdrawn; nothing beyond the counting bound is shown there,
  and whether Theorem B itself can fail there is open.
- **3-regular and mixed hosts** (5.5): whether min(d_J, d_Jc) grows without bound. KP's T = 6
  computation at n = 120 and 150 awaits reproduction, and n = 120 at Δ = 4 is undecided.
- **Embeddings that survive Lemma H** (5.5): right-hand sides with MinDel = O(1), and coded AC⁰[p]
  reductions.
- **H_L**: the necessity of "G is not a p-group" (7.3), and a full proof of the NC¹ upper bound (§3,
  a sketch).
- **(Sep) versus (Inv)**: a class in which C_b has a small separator but no small invariant, which
  would make the fallback of §1.2 necessary.
- **(TD)** with k ≥ N^{1/2+ε}, and the KKN partition LP of the pair (`FORMULA-RUNGS.md` §12).
- **Lean** (`lean/PinnedSplit.lean`). Formalised:
  - Theorem 2.1 (a)–(c) (`state_mem_arrowA_iff`, `state_mem_arrowB_iff`, `state_decode`,
    `doublyConsistent_mem_iff`), with |G| ≥ 2 instead of |G| ≥ 3; |G| ≥ 3 is used only for the
    correctness of the local tests (`passA_of_mem_arrowA`, `passB_of_mem_arrowB`);
  - Corollary 2.2 (1)–(3): the fixed-cut literal projection (`cutMap_literal`,
    `cutMap_mem_arrowA_iff`, `cutMap_mem_arrowB_iff`, `isSeparator_comp_cutMap`), the forward map
    with its locality and the backward separator (`isSeparator_comp_forwardState`,
    `isSeparator_backSep`);
  - the ladder host: Lemma 3.1 (`ladder_not_satisfiable`), Lemma 3.2 (`ladderState_mem_arrowA_iff`,
    `ladderState_mem_arrowB_iff`, `isLiteralProjection_ladderState`), the parity and q − 1 copy
    reductions (`ladder_parity`, `ladder_mod`), and Theorem 3.3 in conditional form, with the
    classical bounds as explicit hypotheses (`no_separator_of_parity_bound`,
    `no_separator_of_mod_bound`);
  - §1.3: MinDel ≤ D₀ ≤ 5·MinDel (`minDel_le_distFull_le`), no weight threshold separates
    (`not_isSeparator_threshold`), and the weights are dense (`weights_dense_arrowA`,
    `weights_dense_arrowB`).

  Not formalised: circuit size and depth (the AC⁰ cost of the local tests, the decoding and the
  reductions), Håstad and Razborov–Smolensky (hypotheses only), Corollary 2.2(4), the Z₃ interpolant,
  D₀ = Θ(N) for random b, s_sat and s_exp of H_L, and §§4–7, except for the following part of §5.5.
- **Lean, §5.5** (`lean/KUniform.lean`, LK). Formalised: (PEEL) (`card_extensions_eq`), the order
  independence of peeling (`peelsRel_iff`), k-wise uniformity as equal fibre counts
  (`boundary_kwise_uniform`, `bilateral_kwise_uniform`), the counting bound
  (`counting_bound_kPeel`: n + 6k ≤ 3|∂J| on 4-regular hosts with n ≥ 1), Lemma 1
  (`lt_Lside_of_kPeel`), Lemmas 2–3 for degree 4 and every θ ≥ 3 (`lemma3`), and the two-sided
  bounds `boundary_bound`, `three_mul_boundary_le_of_scale`, `boundary_bound_three`,
  `corollaryA_count` and `corollaryA_of_scale`. Not formalised here: KP's Theorem A (false),
  Corollary A (open), the general-degree case, Lemma 4, Theorems B and C and Corollary B′. The
  file is in the audited build (standard axioms only); R7 also elaborated it and checked the
  axioms of the theorems cited.
- **Lean, corrected Theorem A** (`lean/PeelCap.lean`, LK2, from LK's lemmas as they stand).
  Formalised: R7's corrected Theorem A, 12|∂J| ≤ 4n + τ₅ (`theoremA_corrected`), and
  13|∂J| ≤ 5n (`thirteen_mul_boundary_le`); the peeling cap, τ₅ ≥ 24k and 39k ≤ n for two-sided
  peeling with k ≥ 12 on hosts with n ≥ 1 (`peeling_cap`), hence k ≤ max(11, ⌊n/39⌋)
  (`le_max_of_kPeel`); the decomposition τ(5) = τ(3) + τ₅ and the identification of LK's τ₅ with
  R7's (`card_terminals_five`, `mem_scaleTerminals_five_iff`). Not formalised: the range k ≤ 11,
  the constants of Theorems B and C and Corollary B′, and R7's remark that one side is not enough.
  The file is in the audited build (standard axioms only).
- **Lean, Theorem A′** (`lean/PeelScale.lean`, LK3, on top of `PeelCap.lean`). Formalised: the
  scale decomposition `scaleTerminals_eq_sdiff` (injective scopes, L_S ≥ θ + ⌈θ/2⌉ − 1, degrees
  ≥ 2), the step `scale_step`, Theorem A′ (`theoremA_prime`: 51|∂J| ≤ 19n), its multiscale form
  (`multiscale_boundary_le`), and the peeling bounds `fiftyone_mul_le_of_kPeel` (51k ≤ n),
  `not_kPeel_twelve` (Corollary A for n < 612), `multiscale_peeling` and `kPeel_log_bound`. Not
  formalised: Corollary A for n ≥ 612, the range k ≤ 11, Theorems B and C and Corollary B′. The
  file is in the audited build (standard axioms only).

## Credits

- **Theory:** AC. The formulation and the choice of (Sep), the density, decision-tree and pattern
  analysis, the pinned-split reduction (Theorem 2.1, Corollary 2.2) and the Gauss interpolant, the
  host H_L and the MOD_q embedding, the overdetermination count and the core lemma, the lift of
  Braverman–Tal to the alphabet G and Theorem 5.2, the partial result on k-uniform cuts, the
  Razborov–Smolensky analysis (pdeg, exact designs, the depth-2 slice, (P_p), (SD_q)), the
  calibration, the literature, and the checks of Theorem 2.1 and Lemmas 3.1 and 3.2.
- **Refereeing:** R4. R4 validated each claim, re-ran AC's two checks, ran independent ones, and
  required the corrections included here:
  - Theorem 3.3(b): q a prime ≠ p (the Z₄ counterexample), and the (q − 1)-copy reduction in place
    of AC's two-query formula, which is correct only for q = 3;
  - "on some hosts" in place of "on arbitrary hosts", with s_sat = m − 1 and s_exp = O(1) for H_L;
  - Theorem 5.2: the hypothesis on the pair (H, b), not on H (the S₃ counterexample), and its
    b-independence for abelian G;
  - §7.3: Hom(G, F_p) = 0 as the necessary condition at fixed p, which already implies an element of
    order prime to p, and the methodological thesis as a heuristic;
  - "no implication is known" between (P_p) and Conjecture B, in place of "incomparable", with the
    abstract examples;
  - D′-dense weights in place of "every weight", and the proof of D₀ = Θ(N);
  - "sparse codes" in 4.1 as a heuristic;
  - the scope of the partial result of 5.4 (abelian G, one side of the cut);
  - "asymptotically, for h ≥ 2" in 6.2, and "up to constant factors in the degree" in 6.5;
  - the propagation of Lemma 3.2, and the |G|²-state transfer matrices of the NC¹ remark;
  - the literature: Tal's ECCC number, the content of TR25-058, FPPR as the closest antecedent,
    Barrington–Straubing–Thérien in place of the Barrington–Thérien remark, Sherstov–Wu in 5.3, the
    Applebaum and Applebaum–Lovett pointers, and the restriction of the novelty claim;
  - the amended AC⁰, AC⁰[p] row of the per-rung table of `TOPDOWN.md` §5ter.

  R4 also made "up to AC⁰" precise (Corollary 2.2), gave the explicit AC⁰[p] invariant of 7.2 and
  the twin-test remark of 7.4, and stated the open problems (K), (P_p) and (SD_q) in their final
  form.
- **Attack on (K) (§5.5):** KP, KN, KL, KA and KB.
  - **KP:** (PEEL) and the two-sided (K_peel) with the counting bound; the closing costs, Lemmas
    1–3, Theorem A (false as stated) and Corollary A (open); Lemma 4, Theorems B and C and
    Corollary B′; the exact searches on 4-regular, 3-regular and mixed hosts.
  - **KN:** the Fourier expansion of boundary marginals and Proposition 2; the cycle theorem and the
    total-variation bound for A₅; the linear free-factor example; the reduction of b-dependence to
    port-graph holonomy.
  - **KL:** the identification of (PEEL) with the closure lemmas of BGMT and KMOW; Lemma M; the Z₃
    cycle dichotomy; the Puder–Parzanchevski reading; the literature.
  - **KA:** the exact abelian criterion, Lemma 2 (the refined Singleton bound), Lemma 4 (explicit
    forms) and the exact Z₃ search.
  - **KB:** Lemmas H, H′ and H1, the constant δ*, and the consequence for Barrington-type
    embeddings.
  - **LK:** the Lean formalisation of (PEEL), the counting bound, Lemmas 1–3 and their two-sided
    consequences (`lean/KUniform.lean`); the discovery that Theorem A is false, the failing step,
    and the counterexample host.
  - **LK2:** the Lean formalisation of R7's corrected Theorem A and the peeling cap
    (`lean/PeelCap.lean`).
  - **KX:** Theorem A′ and its multiscale form, from LK's Lean bounds; the holonomy formula for
    2-regular cores (Proposition F), annihilating cores, binary cores, local deficiency, (K_supp)
    and the AGM correction.
  - **LK3:** the Lean formalisation of Theorem A′ (`lean/PeelScale.lean`).
  - **LB:** the Lean formalisation of binary cores and local deficiency
    (`lean/CoreDeficiency.lean`).
- **§2, moving one constraint across the cut:** statements and numerics by KC; Lean formalisation
  by LT (`lean/CutTransition.lean`).
- **Refereeing of KX's holonomy block:** R10, with independent code: the hypotheses (totally
  real G, Γᵘ_I connected) and conventions of Proposition F, its topological reading, the scope of
  the TV estimates and of the probability 1/5, TV ≥ 1/2 for non-perfect totally real G, the
  binary-core rank-1 correction, the AGM constant 2δ(S_k − 1).
- **Refereeing of §5.5:** R5. R5 checked every claim, re-ran most computations with independent
  code (reproducing KP's hosts by seed), and required the corrections included in §5.5:
  - Theorem B with incidence girth > 20 in place of 62 or 30; on random hosts, Lemma 4′ for |G|
    even (the exact constant), its failure for |G| odd (Z₃, F₂₁), and only k ≤ 11 + O_P(1)
    otherwise (withdrawn after the erratum: it used Theorem A);
  - Theorem C with both sides satisfiable for every b; the counterexample to the step min ≤ avg;
    the exclusion of fusion and abelian criteria, with the toy example; the reformulation of what
    remains (2-cored sides with excess ≥ 2k; ≥ 2k − (|∂J| − n/3) after the erratum);
  - the sharpness of Theorem A (n/3 optimal, 12/13 an artefact), withdrawn with Theorem A;
  - "3 is attained" for n ≥ 30 only, and the non-reproduction of KP's 3-regular T = 6 claim;
  - simultaneous conjugation in KN's holonomy statement;
  - item (vii) of KL's Lemma M as vacuous for k ≥ 1, and the handcuff caveat on KL's Z₃ claim;
  - the caveat on KA's "min d^{Z₃} ≥ 13 ⇒ |∂J| ≤ n/3";
  - the bookkeeping for random hosts (withdrawn after the erratum), and the small points
    (|∂J| ≥ k in Theorem B(2), cuts with |∂J| < k in Corollary B′).

  R5 also recomputed δ*, the A₅ fusion data and the cycle total variations, and tested Lemma 3
  adversarially. R5 missed the gap in Theorem A.
- **Exact search for tree and unicyclic obstructions (§5.5):** KS (encoding, searches, forest
  lemma). Refereed by R11 with independent code, who corrected two counts (27 stars, 20 hosts with
  max min(L) = 5), added the hosts without short cycles, and corrected "least fixed point" to
  "greatest fixed point" in the definition of closing costs.
- **First moment for two-sided closing costs (§5.5):** KM (the theorem, the local form, the coarse
  encoding, the first moment and the certificate). Refereed by R14 with independent code and an
  independent certificate (8,367 boxes), who also gave the analytic bound for small sides,
  checked the disjointness of KM's boxes, added the corollary on peeling, the images of cost-5
  trees (2- and 3-cycles over all slot patterns) and the exhaustive search for n ≤ 18, and
  delimited the scope (|G| odd, failure probability about 100/n).
- **Refereeing of the erratum to §5.5:** R7. R7 re-checked LK's counterexample with independent
  code (`kp_theoremA_cex.py`), located the failing step, and corrected the dependent statements:
  - the corrected Theorem A (|∂J| ≤ n/3 + τ₅/12, hence 5n/13) from LK's Lean bounds, and the
    reading of `boundary_bound_three` as the boundary identity with e₃ ≥ 0;
  - the peeling cap k ≤ max(11, n/39), and Corollary A as open;
  - Theorem B (1), (2) and its 2-core-free case, the repaired Theorem C (k ≤ max(11, n/39)) and
    Corollary B′ (0.1385 in place of 0.1129); the withdrawal of R5's bookkeeping for |G| odd;
  - the remark that one side is not enough (the lifted counterexample has d_J ≥ 13), and what a
    counterexample to Corollary A needs;
  - the annealing search of §8, and the updates of the header, §0, §5.4, §10, §11 and §8.

## Changelog

- 2026-12-10: first version. The formulation ((Sep) as target, (Inv) as fallback), the absence of
  an easy separator (D′-dense weights, D₀ = Θ(N), decision trees, local tests), Theorem 2.1 and
  Corollary 2.2 (pinned splits and uniform interpolants, compared with FPPR), the ladder host H_L
  with Lemmas 3.1, 3.2 and the repaired Theorem 3.3, expanding hosts (overdetermination, the core
  lemma, Braverman–Tal over G, the repaired Theorem 5.2, indistinguishability, the partial result
  with its scope), the Razborov–Smolensky route (pdeg, the support-size obstruction, the
  exact-degree depth-2 slice, (P_p), (SD_q), no known implication with Conjecture B), the
  calibration with the repaired §7.3, the literature, and a summary of AC's and R4's checks. All of
  R4's corrections are included.
- 2026-12-10: §5.5 added: obstructions to (K), by KP, KN, KL, KA and KB, refereed by R5. (PEEL) and
  the two-sided (K_peel) with the counting bound; Theorem A and Corollary A (min(d_J, d_Jc) ≤ 12 on
  every 4-regular host); Lemma 4, Theorem B (incidence girth > 20; w.h.p. for |G| even through R5's
  Lemma 4′), the repaired Theorem C and Corollary B′ (k ≤ 0.1129·n for A₅); the exact searches with
  R5's re-verification; KN's Proposition 2, cycle theorem, free-factor example and holonomy
  reduction; KL's Lemma M and Z₃ cycles; KA's Lemmas 2 and 4; KB's Lemmas H, H′, H1 and
  δ* = 0.147726; and what is left of (K). All of R5's corrections are included. Header, tags, §0,
  §5.4, §8, §9, §10, §11 and the credits updated.
- 2026-12-10: the deterministic core of §§1–3 in Lean (`lean/PinnedSplit.lean`): Theorem 2.1,
  Corollary 2.2 (1)–(3), Lemmas 3.1 and 3.2 with the reductions of Theorem 3.3 in conditional form,
  and the bounds of §1.3. Header, tags and §11 updated.
- 2026-12-10: erratum to §5.5. KP's Theorem A is false: LK found the gap (one τ used for two
  thresholds) and a 4-regular counterexample with min(L_J, L_Jc) = 13 and 3|∂J| = n + 3N/4 while
  formalising §5.5 in Lean (`lean/KUniform.lean`); R7 re-checked it with independent code
  (`kp_theoremA_cex.py`, added). Lemmas 1–3 stand, in Lean. R7's corrected Theorem A,
  |∂J| ≤ n/3 + τ₅/12 (hence 5n/13), takes its place, with the constants that follow: Theorem B,
  the repaired Theorem C and two-sided peeling give k ≤ max(11, n/39) instead of k ≤ 11, and
  Corollary B′ gives 0.1385·n instead of 0.1129·n. Corollary A is open; R5's bookkeeping for |G|
  odd on random hosts is withdrawn. Header, tags, §0, §5.4, §5.5, §8, §10, §11 and the credits
  updated.
- 2026-12-10: R7's corrected Theorem A and the peeling cap in Lean (`lean/PeelCap.lean`, LK2):
  12|∂J| ≤ 4n + τ₅, 13|∂J| ≤ 5n, and τ₅ ≥ 24k, 39k ≤ n for two-sided peeling with k ≥ 12. Header,
  tags, §5.5, §11 and the credits updated.
- 2026-12-10: cross-references to `FORMULA-RUNGS.md` (De Morgan formulas; FR, refereed by R8) in
  §§1.4, 3, 5.3, 5.5, 10 and 11.
- 2026-12-10: KX's Theorem A′ in §5.5, in Lean (`lean/PeelScale.lean`, LK3): 51|∂J| ≤ 19n when
  both closing costs are ≥ 13, two-sided peeling capped at k ≤ max(11, n/51), Corollary A on hosts
  with n < 612, and k = O(n^{0.387}) for two-sided peeling. Header, §0, §5.5, §11 and the credits
  updated.
- 2026-12-10: §5.5, KX's holonomy formula for 2-regular cores, annihilating cores, binary cores,
  local deficiency and (K_supp), refereed by R10 (two of KX's claims, "S₃: TV = 1/2 for every e"
  and "A₄ blocked", are false as written and corrected); credits updated.
- 2026-12-10: §5.5, binary cores and local deficiency in Lean (`lean/CoreDeficiency.lean`, LB).
- 2026-12-10: §2, moving one constraint across the cut (KC), in Lean (`lean/CutTransition.lean`,
  LT): normal form, transition, lived block, fusion, lesson commutation and freedom.
- 2026-12-10: §5.5 and §8, KS's exact search for tree and tight-unicyclic obstructions (A₅ and Z₃,
  n ≤ 300), re-checked by R11 with independent code; R5's local-search value 4 for min(L_J, L_Jc)
  is not the maximum (5 on 20 of 26 hosts); closing costs are a greatest fixed point (R11).
- 2026-12-10: §5.5, (K) is false w.h.p.: on random 4-regular hosts every cut has
  min(L_J, L_Jc) ≤ 5 with probability 1 − O(1/n) (KM's first moment over a coarse labelling,
  certified with interval arithmetic; refereed by R14 with an independent certificate). For |G|
  even, A₅ included, no cut has both boundary projections 5-wise uniform, for any b; two-sided
  peeling certifies at most 4-wise uniformity for every G. Header, §0, §5.4, KS's block, "What is
  left of (K)", §§10–11, credits updated.

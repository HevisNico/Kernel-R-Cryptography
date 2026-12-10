# Degree-d zero-set invariants of an instance curriculum (rung S3)

**Status: the reformulations, the Nullstellensatz inclusion, Theorem A, the upper bound and the
closure facts are [paper, refereed by a second collaborator]. Theorem A is classical in substance.
The modular case, which contains A₅ over F₂, F₃ and F₅, is open (Conjecture B). V3's reduction of
Conjecture B to a nilpotence condition is [paper, not refereed]. B2's second attack (§6.7: the
integer affine route, and Proposition B, a no-go for constructions with pairwise-independent
constraint laws) is [paper, refereed by R3], except the points marked as a sketch or a heuristic;
it neither proves nor refutes Conjecture B. The deterministic core is in Lean (`lean/DegreeDesign.lean`):
the design duality, Lemma 1(b), Theorem A for every field in which |G| is invertible, Proposition 3,
and steps (i), (ii), (iv) of Proposition B.** Written up on 2026-12-10.
The theory is collaborator V2's. Referee R2 checked every claim independently, re-ran the check of
the holed marginals with independent code, and required the corrections that are included below.
V3 attacked Conjecture B. B2 attacked it a second time, and referee R3 checked B2's notes line by
line, with independent code. Y ran the exact computations on tiny hosts. This file is rung S3 of
the ladder of restricted invariant classes in `TOPDOWN.md` §5ter. S1 is subspace invariants
(`lean/LinearInvariant.lean`), S2 is functions of r linear forms (`LINEAR-INVARIANTS.md`), and S3
is zero sets of polynomials of degree ≤ d.

Tags, as in `LINEAR-INVARIANTS.md`, with [heuristic] added:
- **[paper, refereed]**: proved on paper by V2 and checked step by step by R2, with R2's
  corrections included. In §6.7 and the items of §7 that cite it: proved on paper by B2 and checked
  step by step by R3, with R3's corrections and R3's own short arguments (marked R3) included.
- **[paper, not refereed]**: proved on paper by V3, or noted at write-up, and not checked by a
  second collaborator.
- **[paper, sketch]**: the argument is written down but not in full.
- **[heuristic]**: a guiding principle, stated without proof.
- **[checked]**: an exact or numerical computation run with the scripts of the working notes. Those
  scripts are not in the repository. **[checked, tiny host]**: on a host with at most 8
  constraints, outside the regime of every theorem below.
- **[recalled]**: a published statement recalled, or read in an abstract or HTML version only, and
  not re-checked.
- **[open]**, **[conjecture]**: not proved.
- **[Lean]**: machine-checked in `lean/DegreeDesign.lean` (standard axioms only). Only the items listed
  under "Lean" in §10 are; everything else here is on paper.

**Nothing here proves NP ⊄ P/poly, and nothing here is a circuit lower bound.** The degree of a
polynomial is not the size of a circuit (§9).

## 0. Results in brief

Fix a finite group G with |G| ≥ 3, a 3-uniform host H, a right-hand side b and a prime q. A
*degree-d zero-set invariant* is an invariant of the instance curriculum C_b of the form
{w : P₁(1_w) = ⋯ = P_k(1_w) = 0}, with polynomials P_i of degree ≤ d over F_q. A *design* of degree
d is an F_q-valued weighting of the lived states that every set of at most d ports sees with total
weight 1. A design exists iff no single polynomial of degree ≤ d separates the lived states from
the full state [N], and then there is no degree-d zero-set invariant.

- **Inside Nullstellensatz.** A degree-d separator gives a degree-d Nullstellensatz refutation of
  exact cover in the lesson encoding, so every NS degree lower bound there gives a design. The
  relation with the one-hot encoding is one-directional. [paper, refereed]
- **Theorem A (q ∤ |G|).** If every set I of at most s_exp constraints has at least c|I| variables
  that lie in exactly one constraint of I, then C_b has a design of degree ⌊c·s_exp/(2(c + 3))⌋
  over F_q. On random hosts this is about εn/8: there is no zero-set invariant, and no separator,
  of degree o(n). [paper, refereed; classical in substance]
- **Upper bounds.** A monomial separator of degree ≤ 4(s_sat + 1) exists over every field, where
  s_sat is the satisfiability width. It is not an invariant in general. [paper, refereed] The junta
  of S2 is a zero-set invariant of degree ≤ (2 + 3|G|)(s_sat + 1). [paper, not refereed; immediate]
- **Closure.** A degree-d zero-set invariant exists iff [N] lies outside Ind_d, the least closed
  degree-d variety that contains ∅. A design rules invariants out; at d = 1 the two conditions
  coincide (S1). [paper, refereed] At d = 2 the converse fails on a degenerate tiny host. [checked,
  tiny host]
- **Calibration.** For Z₃ over F₃ a degree-1 invariant exists (Gauss), and the proof of Theorem A
  breaks exactly at the normalisation by |Sat| = 3^e ≡ 0.
- **The modular case.** The same normalisation fails for A₅ over F₂, F₃ and F₅. **Conjecture B**:
  there too, designs of degree Ω(n) exist on random hosts. [conjecture] One strategy splits it into
  holed marginals (M1), which hold [checked], and a nilpotent decorrelation (M3), which is open.
  V3 shows that (M1) and (M3) would suffice [paper, not refereed], that (M3) is impossible for S₃
  over F₃ within this strategy, and that it fails for the natural symmetric tables of A₄ over F₂
  and A₅ over F₅ [checked].
- **The integer affine route (B2).** For k up to the level of Theorem A,
  Z-sol(k) ⇔ ∧_{q∈{2,3,5}} Z_(q)-sol(k) ⇒ ∧_q F_q-sol(k) ⇒ designs of degree ⌊k/3⌋ over F₂, F₃,
  F₅, where X-sol(k) means a solution over X of the level-k affine relaxation. Theorem A is itself
  a Sherali–Adams solution with values in Z[1/|G|]. The last two arrows are not reversible a
  priori, so the integer lift is stronger than Conjecture B; whether the integer affine relaxation
  refutes random latin CSPs at level o(n) appears open. [paper, refereed]
- **Proposition B (B2): a no-go for pairwise-independent constructions.** Over any integral domain
  in which 60 is not invertible (F₂, F₃, F₅, Z_(q) with q | 60, Z), a solution of the base affine
  system of an A₅ instance whose constraint laws are all pairwise independent has point-mass single
  marginals and constraint laws, at one assignment that satisfies every constraint. This holds on
  connected hosts whose "port graph" has cycles of holonomy of orders 3 and 5, which is the case
  w.h.p. on random instances (one step sketched). It excludes the transport to these rings of the
  uniform-measure constructions (Theorem A, Grigoriev, Tulsiani, Chan) and of the q′-local escape
  of Berkholz–Grohe and Lichter–Pago, not correlated constraint laws ((M1)/(M3)), combinations of
  solutions over different rings, or designs not built from local measures. A real but narrow
  no-go: it neither proves nor refutes Conjecture B. [paper, refereed, in R3's corrected form]
- **Literature.** The known "PC over every field" lower bounds for random CSPs assume lax
  templates, and a latin relation is never lax. Chan–Ng–Peng's AIP lower bound for random CSPs
  needs a neutrality that a latin relation cannot have (by step (i) of Proposition B). No linear NS
  or PC degree bound for random A₅ equations in characteristic 2, 3 or 5 is known to us. [recalled]
- **Reading.** Conjecture B is at once the calibrated S3 rung and an apparently open
  proof-complexity target. No barrier in the sense of `TOPDOWN.md` §5ter applies to S3;
  Proposition B is a no-go for one class of constructions, not a barrier of that kind.

## 1. Setting

### 1.1 The curriculum

C_b is the instance curriculum of `LINEAR-INVARIANTS.md` §1.1: ports c_j, σ_j and e_{v,j,h},
grouped in blocks block(j); lessons Var(v, g) and Con(j, a) with a ∈ R_{b_j}; N = (2 + 3|G|)m
ports. States, lived steps, the set A_C of packing unions (the lived states) and invariants are as
in §1.2 there. B_C is the set of complements of lived states. Every invariant contains A_C and
avoids B_C (`ArrowInvariant`).

Further notation.
- J is the set of all constraints. For a set T of ports, J(T) := {j : block(j) ∩ T ≠ ∅}, so
  |J(T)| ≤ |T|.
- For a set K of constraints, Sat(K) ⊆ G^{vars(K)} is the set of assignments of vars(K) that
  satisfy every constraint of K.
- For an assignment x of a set U of variables,

    π_x := {Var(v, x_v) : v ∈ U} ∪ {Con(j, x|_j) : vars(j) ⊆ U, x|_j ∈ R_{b_j}}.

  Its lessons are pairwise disjoint. If x satisfies a set K of constraints, then
  ∪π_x ⊇ blocks(K) (Lemma 1(b) of `LINEAR-INVARIANTS.md`).
- Throughout, |G| ≥ 3. The description of packings in §1.3 needs it (R2). Every group considered
  here (Z₃, Z₅, S₃, A₄, A₅) satisfies it.

### 1.2 Zero-set invariants, separators and designs

- **Polynomials on states.** A state w is identified with 1_w ∈ {0, 1}^N, and P(w) := P(1_w) for a
  polynomial P over F_q. On states every polynomial agrees with a multilinear one of no larger
  degree, and the monomial x^T takes the value [T ⊆ w].
- **Zero-set invariants.** A degree-d zero-set invariant over F_q is an invariant of C_b of the form

    Z(P₁, …, P_k) := {w : P₁(w) = ⋯ = P_k(w) = 0},  deg P_i ≤ d.

  The definition uses a family of polynomials, not a single one. Proposition 4(a) needs this (R2).
- **Separators.** A separator of degree d is one polynomial P of degree ≤ d with P(a) = 0 for every
  a ∈ A_C and P([N]) ≠ 0. A degree-d zero-set invariant contains A_C and excludes [N], so one of
  its P_i is a separator. [paper, refereed]
- **Designs.** Let ev_d(w) := ([T ⊆ w])_{|T|≤d}, a vector indexed by the sets of at most d ports. A
  design of degree d over F_q is a function ν : A_C → F_q with

    Σ_{a ∈ A_C, a ⊇ T} ν(a) = 1  for every T ⊆ [N] with |T| ≤ d,

  that is, ev_d([N]) = Σ_a ν(a)·ev_d(a).
  - T = ∅ gives Σ_a ν(a) = 1. A design is a signed F_q-valued measure of mass 1 on the lived states
    that looks like the full state to every test on at most d ports.
  - A design rules out every separator, since P([N]) = Σ_a ν(a)P(a) = 0. Conversely, if there is
    no design, some linear form on the coordinates of ev_d vanishes on every ev_d(a) and not on
    ev_d([N]), and that form is a separator. So **a design of degree d exists iff there is no
    separator of degree d**, and then there is no degree-d zero-set invariant.
- **Varieties.** cl_d(X) := {w : ev_d(w) ∈ span ev_d(X)} is the set of states on which every
  polynomial of degree ≤ d that vanishes on X also vanishes. So a design of degree d exists iff
  [N] ∈ cl_d(A_C).

### 1.3 Packings and the Cov reformulation

A packing is a set of pairwise disjoint lessons. A_C is the set of their unions.

**Packings are split partial assignments** [paper, refereed; needs |G| ≥ 3].
- Var(v, g) and Var(v, g′) with g ≠ g′ meet, since |G| ≥ 3. (For |G| = 2 they are disjoint, R2.)
- Con(j, a) and Con(j, a′) meet in c_j. Con lessons of distinct constraints are disjoint, and so
  are Var lessons of distinct variables.
- Var(v, g) and Con(j, a) are disjoint iff v ∉ j, or v = W(j, r) and a_r = g.

So a packing consists of values g_v on a set V′ of variables and local assignments a^j ∈ R_{b_j} on
a set J′ of constraints, consistent wherever a variable of V′ meets a constraint of J′. Two
constraints of J′ may disagree on a variable outside V′. A packing covers block(j) entirely iff it
contains Con(j, a) and the three lessons Var(W(j, r), a_r). On a fully covered block the state is
the whole block, whatever a is. So a polynomial in the ports sees an assignment only through the
blocks that have holes.

**Cov.** For a set T of ports, put

  Cov(T) := {R packing : T ⊆ ∪R and every L ∈ R meets T}

and χ_R(T) := [R ∈ Cov(T)]. Distinct lessons of R meet T in distinct ports, so |R| ≤ |T| for
R ∈ Cov(T).

**Lemma 1 (Cov reformulation, local dual)** [paper, refereed]. Fix d.
- (a) span{ev_d(a) : a ∈ A_C} = span{χ_R : R packing, |R| ≤ d}, as vectors indexed by the T with
  |T| ≤ d.
- (b) A design of degree d exists iff some f : {packings R : |R| ≤ d} → F_q satisfies

    Σ_{R ∈ Cov(T)} f(R) = 1  for every T with |T| ≤ d.

- (c) A polynomial P = Σ_{|T|≤d} α_T x^T vanishes on A_C iff Σ_{T : R ∈ Cov(T)} α_T = 0 for every
  packing R with |R| ≤ d. Only the T ⊆ ∪R enter, so the condition is local to each packing.

*Proof.*
- **Packing unions are sums of χ's.** Let π be a packing and |T| ≤ d. If T ⊆ ∪π, the lessons of π
  are disjoint, so the only R ⊆ π in Cov(T) is R₀ = {L ∈ π : L ∩ T ≠ ∅}, and |R₀| ≤ d. Otherwise no
  R ⊆ π is in Cov(T). So [T ⊆ ∪π] = Σ_{R⊆π, |R|≤d} χ_R(T).
- **Conversely.** Möbius inversion gives χ_R = Σ_{S⊆R} (−1)^{|R∖S|} ev_d(∪S), and ∪S ∈ A_C. If
  |R| > d, χ_R vanishes on every T with |T| ≤ d. This proves (a).
- (b) is (a) read on the target ev_d([N]), the all-ones vector. (c) is (a) read on the dual.
- **From f to ν.** Put ν_π := Σ_{R⊇π, |R|≤d} (−1)^{|R|−|π|} f(R) on packings, then
  ν(a) := Σ_{∪π=a} ν_π. The inversion is valid over Z. ∎

Y used (a) to make the span test exact (§8).

### 1.4 Two widths

- **Satisfiability width.** s_sat is the s of `LINEAR-INVARIANTS.md` §1.3: the largest t such that
  every set of at most t constraints is satisfiable.
- **Expansion threshold.** For a set I of constraints, ∂I is the set of variables that lie in
  exactly one constraint of I. For c > 0, s_exp = s_exp(c) is the largest s such that every set I
  of at most s constraints has |∂I| ≥ c|I| (unique-neighbour expansion).
- **Comparison.** s_sat ≥ s_exp: under expansion every set of at most s_exp constraints peels from
  ∅, hence is satisfiable on a latin host (§3, step (i)). Theorem A uses s_exp and the upper bound
  uses s_sat. V2's draft wrote both as s; R2 separated them.
- **From vertex expansion.** If |vars(I)| ≥ α|I| with α > 3/2, then c = 2α − 3 works, since
  3|I| = Σ_v deg_I(v) ≥ |∂I| + 2(|vars(I)| − |∂I|).
- **Random hosts** [recalled, standard; R2's first-moment sketch]. A random 3-uniform host of
  constant density (m = Δn/3, for example Δ = 4) has, w.h.p., |vars(I)| ≥ (2 − δ)|I| for every I
  with |I| ≤ εn, where ε = ε(δ, Δ) > 0. So c = 1 − 2δ and s_exp ≥ εn. The statement transfers to
  the 4-regular configuration model conditioned on being linear (two constraints share at most one
  variable), since that event has probability bounded below. This is the standard statement of
  Ben-Sasson–Wigderson, Alekhnovich–Razborov and Ben-Sasson–Impagliazzo. "Random hosts" below
  means hosts with this property.

## 2. S3 inside the Nullstellensatz

The **lesson encoding** of exact cover has a variable y_L for each lesson L and the axioms
y_L² = y_L, y_L y_{L′} = 0 when L ∩ L′ ≠ ∅, and Σ_{L∋p} y_L = 1 for every port p. The **one-hot
encoding** of the system has a Boolean variable for each pair (v, g), meaning x_v = g, and for each
constraint j the cubic indicator viol_j of its violated triples.

**Proposition 2** [paper, refereed].

**(a) Separators are NS refutations.** A separator of degree d gives a Nullstellensatz refutation
of degree d of the lesson encoding. Hence, if NS needs degree > D there, C_b has a design of
degree D.
- *Proof.* Telescoping gives P(x) − P(1) = Σ_p (x_p − 1)g_p(x) with deg g_p ≤ d − 1. Substitute
  x_p := Σ_{L∋p} y_L, so that each x_p − 1 is an axiom. Reduce P(x(y)) monomial by monomial, in
  degree ≤ d, by y_L² = y_L and y_L y_{L′} = 0: the result is Σ_R α_R y_R over packings R with
  |R| ≤ d. On a packing π this function equals P(∪π) = 0, since x_p(1_π) = [p ∈ ∪π]. The y_R are
  unitriangular on packings, so every α_R = 0. Divide by P(1). ∎
- Only the inclusion S3 ⊆ NS (lesson encoding) is established. V2's phrase "S3 is NS restricted to
  multipliers that are polynomials in the ports" is a description, not a proved equivalence (R2).

**(b) Global measures give designs.** Say that M(d) holds if there is a signed measure M on G^V with
values in F_q, of mass 1, whose marginal on vars(S) vanishes outside Sat(S) for every set S of at
most d constraints. Then f(R) := M[R ⊆ π_x] satisfies Lemma 1(b).
- *Proof.* Σ_{R∈Cov(T)} f(R) = Σ_x M(x)·[T ⊆ ∪π_x], since exactly one R ∈ Cov(T) lies in π_x when
  T ⊆ ∪π_x, and none otherwise. The bracket depends only on x restricted to vars(J(T)) and equals 1
  on Sat(J(T)), outside of which the marginal of M vanishes, since |J(T)| ≤ d. So the sum is the
  mass of a marginal, which is 1. ∎

**(c) One-hot NS, one direction only.** Write Ẽ(k) for the existence of a degree-k NS
pseudo-expectation of the one-hot encoding, that is, for the absence of an NS refutation of degree
k there. Then

  Ẽ(3d + 3) ⇒ M(d) ⇒ Ẽ(k) only for k ≈ d + 2.

This is not an equivalence. V2's draft said "M(d) ⇔ Ẽ of degree ≈ 3d"; R2 corrected it.
- First implication: extend Ẽ to all functions on G^V. For y ∉ Sat(S), with j ∈ S violated by y,
  1[x_{vars S} = y] = 1[x_{vars S} = y]·viol_j, of degree ≤ 3d + 3, so its pseudo-expectation is 0.
- Second: to get Ẽ[m·viol_j] = 0 from M, with m supported on a set U of variables, one needs a
  family of constraints containing j that covers U and has at most d members. Nothing provides one
  when U has 3d variables spread over more than d constraints.
- What is used below is the valid direction: deg_min(separator) ≳ degNS_onehot/3, and
  deg_min(separator) ≥ degNS_lessons.

**(d) The converse of (b) fails.** On K₄ any two constraints cover all four variables, so a measure
with M(2) would be supported on the solutions of the whole system, which is unsatisfiable, while
having mass 1. Yet designs of degree 2 exist on K₄ (§8): for Z₃ over F₂ and F₅ and for S₃ over F₂,
F₃ and F₅ by the exact span test, and for A₅ over F₂, F₃ and F₅ through dual2. So M(d) is strictly
stronger than a design of degree d. [paper, refereed; the designs are checked, tiny host]

## 3. Theorem A: the non-modular case q ∤ |G|

**Theorem A** [paper, refereed; classical in substance].
- **Hypotheses.**
  - G is any finite group, abelian or not, and q is a prime with q ∤ |G|.
  - H is 3-uniform, c > 0 and s := s_exp(c): every set I of at most s constraints has |∂I| ≥ c|I|.
  - b is arbitrary.
- **Conclusion.** C_b has a design of degree d over F_q for every d ≤ c·s/(2(c + 3)). Hence C_b has
  no separator and no zero-set invariant of degree ≤ c·s_exp/(2(c + 3)) over F_q.

The only property of the constraints that the proof uses is that they are latin: any two
coordinates of R_b fix the third. (The names Theorem A, Conjecture B and Proposition B (§6.7)
follow the working notes. This Theorem A is unrelated to the Theorem A of `TOPDOWN.md` §1.5, and
Proposition B to its Theorem B.)

*Proof.* For a set K of constraints with |Sat(K)| ≢ 0 mod q, put
Unif(K) := |Sat(K)|^{−1}·Σ_{x∈Sat(K)} δ_x, an F_q-valued measure on G^{vars(K)}.

**(i) Peeling.**
- A set I of constraints is *K-peelable* if it can be ordered j₁, …, j_t so that each j_i has at
  least one variable outside vars(K ∪ {j₁, …, j_{i−1}}) (a new variable).
- If j_i has n_i ≥ 1 new variables, latin gives |G|^{n_i−1} completions for any values of its old
  variables. So every element of Sat(K) has exactly |G|^{#new − |I|} extensions in Sat(K ∪ I), and

    marg_{vars(K)} Unif(K ∪ I) = Unif(K)

  whenever both sides are defined.
- If every nonempty subset of I has a variable that lies in exactly one of its constraints and
  outside vars(K), then I is K-peelable: put such a constraint last and induct. In particular every
  set of at most s constraints is ∅-peelable, so |Sat(K)| = |G|^{|vars(K)|−|K|} for |K| ≤ s.
- **This is the only use of q ∤ |G|.** It makes |Sat(K)|, a power of |G|, invertible in F_q.

**(ii) Closure.**
- Call K *closed* if no I ⊆ J ∖ K with 1 ≤ |I| ≤ s/2 has ∂I ⊆ vars(K). If K is closed, every
  I ⊆ J ∖ K with |I| ≤ s/2 is K-peelable, since every nonempty I′ ⊆ I has a variable of ∂I′
  outside vars(K).
- To close a set A with |A| ≤ c·s/6, start from K := A and, while some bad I exists, put
  K := K ∪ I. Let B be the union of the sets added.
- ∂B ⊆ vars(A). A boundary variable of B that lies in the i-th added set I_i is in
  ∂I_i ⊆ vars(A ∪ I₁ ∪ ⋯ ∪ I_{i−1}), and not in vars(I₁ ∪ ⋯ ∪ I_{i−1}), or it would have degree 2
  in B.
- By induction |B| ≤ 3|A|/c ≤ s/2 before each step, so |B ∪ I| ≤ s after it, expansion applies,
  and c|B ∪ I| ≤ 3|A| again.
- So Cl(A) := A ∪ B is closed, with |Cl(A)| ≤ (1 + 3/c)|A| =: k₀. No canonical choice is needed:
  by (iii) nothing below depends on it.

**(iii) Consistency.** Let K₁, K₂ be closed with |K_i| ≤ k₀ ≤ s/2. Then K₂ ∖ K₁ is K₁-peelable and
|K₁ ∪ K₂| ≤ s, so by (i) Unif(K₁) and Unif(K₂) are both marginals of Unif(K₁ ∪ K₂). In
particular they have the same marginal on vars(K₁) ∩ vars(K₂).

**(iv) The design.**
- For a packing R, let U(R) be the set of variables of its lessons (v for Var(v, g), vars(j) for
  Con(j, a)). The event R ⊆ π_x depends only on x restricted to U(R).
- Put f(R) := Unif(K)[R ⊆ π_x] for any closed K with |K| ≤ k₀ and U(R) ⊆ vars(K), and f(R) := 0
  if there is none. By (iii) this does not depend on K.
- Let |T| ≤ d and K_T := Cl(J(T)). The condition d ≤ c·s/(2(c + 3)) is (1 + 3/c)d ≤ s/2, so
  |K_T| ≤ k₀ ≤ s/2, and |J(T)| ≤ d ≤ c·s/6.
- Every R ∈ Cov(T) has U(R) ⊆ vars(J(T)) ⊆ vars(K_T), since each of its lessons meets
  T ⊆ blocks(J(T)).
- For x ∈ Sat(K_T) ⊆ Sat(J(T)), T ⊆ ∪π_x and exactly one R ∈ Cov(T) lies in π_x. So

    Σ_{R∈Cov(T)} f(R) = Unif(K_T)[T ⊆ ∪π_x] = 1,

  and Lemma 1(b) gives the design. ∎

**Random hosts** [paper, refereed, with the recalled expansion statement of §1.4]. With c = 1 − 2δ
and s_exp ≥ εn, Theorem A gives designs of degree ≥ (1 − 2δ)εn/8 ≈ εn/8. So, for q ∤ |G|, a random
host has w.h.p. no zero-set invariant and no separator of degree o(n) over F_q, for every b.

**Which cases.**
- q ∤ |G| implies Hom(G, F_q) = 0, so Theorem A lies inside the regime of the S2 theorems.
- It covers A₅ over F_q for every q ≥ 7, Z₃ over F₂, F₅, F₇, …, and S₃ over F₅, F₇, ….
- For A₅ the remaining fields are F₂, F₃ and F₅ (§6).

**Where it breaks: Z₃ over F₃** [paper, refereed]. |Sat(K)| = 3^e ≡ 0 for every nonempty K. The
unnormalised counting measures are still consistent, but they have mass 0. The failure is exactly
at the normalisation in (i), and it has to be somewhere: the Gauss functional
(`LINEAR-INVARIANTS.md`, Proposition 3) is a degree-1 invariant. The same normalisation fails for
A₅ over F₂, F₃ and F₅, since 60^e ≡ 0.

**Prior work** [recalled]. R2 identified the argument as classical in substance: a uniform measure
on the solutions of a closure, with peeling on a boundary expander. This is the argument of
Grigoriev (2001; Tseitin and knapsack, Positivstellensatz), Buss–Grigoriev–Impagliazzo–Pitassi
(2001; Tseitin mod p over F_q, q ≠ p), Ben-Sasson–Impagliazzo (random mod-p equations), Schoenebeck
(2008), Tulsiani (2009; CSPs whose solutions form a code of dual distance ≥ 3, that is,
pairwise-independent predicates) and Chan (2013; pairwise-independent subgroups), transposed to
signed measures with values in F_q. The word "design" comes from the Nullstellensatz degree bounds
for counting principles of Beame–Impagliazzo–Krajíček–Pitassi–Pudlák and Buss et al.; those
principles are exact-cover principles. What is new is only the reading as zero-set invariants of the
curriculum, and the remark that R_b is latin for every G, so that the uniform measure on R_b is
pairwise independent even for non-abelian G.

## 4. Upper bounds

**Proposition 3 (monomial separator)** [paper, refereed; constant 4 by R2]. Let T₀ be an
unsatisfiable set of constraints, and V_{≥2}(T₀) the set of variables of degree ≥ 2 in T₀. Let Q
consist of
- the ports c_j for j ∈ T₀, and
- for each v ∈ V_{≥2}(T₀), two cells e_{v,j,h} and e_{v,j,h′} (h ≠ h′) at one incidence (v, j) with
  j ∈ T₀.

No packing covers Q. So the monomial x^Q vanishes on A_C and x^Q([N]) = 1: it is a separator over
every field, of degree |T₀| + 2|V_{≥2}(T₀)| ≤ 4|T₀|. With |T₀| = s_sat + 1,
deg_min(separator) ≤ 4(s_sat + 1).

*Proof.*
- c_j lies only in the lessons Con(j, ·), so a covering packing contains one Con(j, a^j) for each
  j ∈ T₀.
- Con(j, a^j) holds one cell of v in block(j), and the other Con(j, ·) meet it in c_j. So a lesson
  Var(v, g_v) covers the second cell of Q at (v, j), and it is the only Var lesson of v in the
  packing (|G| ≥ 3).
- Disjointness from Var(v, g_v) gives a^{j′}_{r′} = g_v whenever v = W(j′, r′) with j′ ∈ T₀.
  Variables of degree 1 in T₀ are free. So T₀ would be satisfiable.
- Each variable of V_{≥2}(T₀) uses at least 2 of the 3|T₀| incidences, so |V_{≥2}(T₀)| ≤ 3|T₀|/2. ∎

V2's draft had 7|T₀|. R2 also confirmed by exhaustive search that no packing covers Q on Z₃ and S₃
over K₄, and that Q becomes coverable when one c_j is removed [checked, tiny host].

**Not an invariant.** Z(x^Q) is not closed under lived steps in general (V2). The separators Y
found on tiny hosts are not closed either (§8).

**An invariant of degree O(s_sat)** [paper, not refereed; immediate from `LINEAR-INVARIANTS.md`
Step 7, noted at write-up]. Let b be unsatisfiable. The junta I_T of Step 7 depends only on the
|B| = (2 + 3|G|)(s_sat + 1) coordinates of blocks(T). A set of states that depends on k coordinates
is the zero set of one polynomial of degree ≤ k in them. So C_b has a zero-set invariant of degree
≤ (2 + 3|G|)(s_sat + 1) over every field.

**Together.** For q ∤ |G|,

  ⌊c·s_exp/(2(c + 3))⌋ < deg_min(separator) ≤ 4(s_sat + 1).

On random hosts both widths are Θ(n) (s_sat ≤ m), so deg_min(separator) = Θ(n). At fixed G, the
least degree of a zero-set invariant is then Θ(n) as well, the upper bound coming from the junta
above.

**Small hosts.** On K₄ (s_sat = 3), Z₃ over F₅ has a design of degree 2 and none of degree 3 (§8),
so its least separator degree is 3 = s_sat. The reading "least degree ≈ size of the unsatisfiable
core" is heuristic: no theorem bounds deg_min(separator) from below by s_sat without expansion (R2).

## 5. Closure: invariants versus designs

**Proposition 4** [paper, refereed, with R2's two repairs].

**(a) The least closed variety.** Call a set of states a degree-d variety if it is the zero set of
a family of polynomials of degree ≤ d. The intersection of all degree-d varieties that contain ∅
and are closed under lived steps is again one: it is the zero set of the union of the families.
Call it Ind_d. It exists, since 2^{[N]} = Z(∅) is such a variety. **A degree-d zero-set invariant
exists iff [N] ∉ Ind_d.**
- This holds for the definition by families (§1.2). For a single polynomial, (⇒) still holds but
  (⇐) is not established: Ind_d = Z(P₁, …, P_k) being closed does not make any single Z(P_i)
  closed, and 1 − Π_i(1 − P_i^{q−1}) has a larger degree (R2). Designs rule out families anyway,
  since they rule out every separator.

**(b) Designs suffice, a priori they are not necessary.** Ind_d is a degree-d variety that
contains A_C, so cl_d(A_C) ⊆ Ind_d. Hence a design ([N] ∈ cl_d(A_C)) rules out every degree-d
zero-set invariant. A necessary condition for an invariant, stronger than "no design", is
cl_d(A_C) ∩ B_C = ∅: every such invariant contains Ind_d ⊇ cl_d(A_C) and avoids B_C.

**(c) Iteration.** Put steps(X) := {w ⊔ L : w ∈ X, L ∈ C_b, L ∩ w = ∅}, X₀ := cl_d(A_C) and
X_{i+1} := cl_d(X_i ∪ steps(X_i)). The sequence increases, so it becomes stationary. Its limit is a
degree-d variety that contains ∅ and is closed under lived steps, so it contains Ind_d. By
induction every X_i ⊆ Ind_d. So Ind_d is the limit. Y's forced-closure computations (§8) follow
this iteration on sampled states; reaching [N] proves that no degree-d zero-set invariant exists.

**(d) d = 1.** cl_1(A_C) is closed under lived steps: ev_1(w) = (1, 1_w), so

  ev_1(w ⊔ L) = ev_1(w) + ev_1(L) − ev_1(∅),

with L, ∅ ∈ A_C. So Ind_1 = cl_1(A_C): a degree-1 zero-set invariant exists iff there is no degree-1
design, and then a single affine form suffices. This is S1 (`lean/LinearInvariant.lean`). V2's
draft justified the closure by an argument that does not prove it; R2 supplied this one.

**(e) Degree shift.** Let Q have degree ≤ d and vanish on A_C, and let L be a lesson. Let Q′ be Q
with x_p := 1 for p ∈ L, multiplied by Π_{p∈L}(1 − x_p). Then deg Q′ ≤ d + |L|, and Q′ vanishes on
A_C: if a meets L the product is 0, and otherwise a ⊔ L ∈ A_C. Also Q′(w) = Q(w ⊔ L) when
w ∩ L = ∅. So w ∈ cl_{d+|L|}(A_C) and w ∩ L = ∅ give w ⊔ L ∈ cl_d(A_C). For d ≥ 2, cl_d(A_C) is not
closed in general.

**Strictness** [checked, tiny host]. On the TRI host of §8 at d = 2, Y finds [N] ∉ cl_2(A_C) but
[N] ∈ Ind_2: for S₃ over F₃ (by brute force, and again through dual2) and for A₅ over F₂ and F₅
(through dual2). So degree-2 separators exist there, yet no degree-2 zero-set invariant: the closure
of an invariant kills separators that designs do not. The TRI host is degenerate: its three
constraints share the same three variables (it is not linear), and it has an unsatisfiable pair of
constraints, so s_sat = 1. Strictness is established only there (R2).

**The naive gap bound is not proved** [open]. V2 suggested that closing a separator of degree D,
with factors Π_{p∈L}(1 − x_p), costs at most the size of a Var lesson, giving an invariant of
degree D + Δ(|G| − 1) (V2 wrote D + Δ|G|). This is not proved: the degree shift (e) lowers the
degree at each step and produces no closed set (R2). Whether some family has
deg_min(invariant) ≫ deg_min(separator) is open. For lower bounds a design suffices, and Theorem A
proves one.

## 6. The modular case q | |G|: Conjecture B

### 6.1 Statement and evidence

**Conjecture B** [conjecture; V2]. Let G = A₅ and q ∈ {2, 3, 5}. On random hosts, C_b has designs of
degree Ω(n) over F_q. V2 states the stronger form Ω(s_exp), as in Theorem A.

With Theorem A for q ≥ 7, Conjecture B would give: A₅ has no zero-set invariant (and no separator)
of degree o(n) over any prime field on random hosts, while Z₃ has one of degree 1 over F₃.

R2's assessment: plausible, weakly supported, open, and not covered by the literature known to us
(§7). V2's three reasons, with R2's comments:
- (a) The statement holds for q ≥ 7. This is weak evidence: Z₃ shows that the characteristic
  changes everything (degree Ω(n) over F₂, degree 1 over F₃).
- (b) A separator of degree d is found in time n^{O(d)} by linear algebra, so separators of low
  degree would give an n^{O(d)} algorithm that refutes random A₅ systems. Hom(A₅, F_q) = 0, since
  A₅ is perfect, rules out every Gauss-type functional, and systems of equations over a
  non-solvable group are NP-complete (Goldmann–Russell [recalled]). A reasonable belief, not an
  argument.
- (c) Y's tiny hosts: A₅ on K₄ has no zero-set invariant of degree ≤ 2 over F₂, F₃, F₅ (§8). No
  asymptotic information, since s_sat ≤ 3 there.

### 6.2 What local measures allow [paper, refereed]

- **Prescribed marginals.** A signed measure of mass 1 on R_b with any three prescribed single
  marginals of total 1 exists iff Hom(G, F_q) = 0 (`LINEAR-INVARIANTS.md`, Lemma 4, a Pexider
  argument).
- **Z₃ over F₃.** If μ has mass 1 on R_b and its three single marginals all equal β, then
  E_μ[a₁ + a₂ + a₃] = b, and also E_μ[a₁ + a₂ + a₃] = 3⟨id, β⟩ = 0. So b = 0. This is the Gauss
  functional, and it blocks every construction with identical marginals.
- **Pairwise-independent measures (correction).** A formulation in the working notes said that a
  pairwise-independent F_q-valued measure on R_b exists only if q ∤ |G|. This is false as written
  (R2):
  - a point mass at one a ∈ R_b is pairwise independent;
  - for A₅ over F₂ and b in a subgroup H ≅ Z₃, the indicator of R_b ∩ H³ (9 triples, mass 9 ≡ 1)
    has single marginals 1_H and pair marginals 1_{H×H}.

  The correct statement (R2): the pairwise-independent measures on R_b are the uniform measures on
  latin sub-squares R_b ∩ (S₁ × S₂ × S₃), whose sides are cosets of a subgroup H, with q ∤ |H|. A
  pairwise-independent measure with full support, or with uniform pair marginals, exists iff
  q ∤ |G|.
  - This is step (i) of Proposition B (§6.7), proved there over every integral domain, signed
    measures included. The exact form of the sides is Lemma 9: aK, Kc and K′d with K′ = c^{−1}Kc,
    cosets of one subgroup and of a conjugate.

### 6.3 Product measures and holed marginals

**A no-go for one class** [paper, refereed in the restricted form below]. Consider

  μ_K(x) ∝ Π_{v∈vars(K)} ψ(x_v) · Π_{j∈K} φ_j(x|_j),

with φ_j supported on R_{b_j}, one function ψ for all variables, and A := supp ψ.
- Peeling a constraint whose only private variable is at position r is consistent iff
  ψ(a_r)φ_j(a) = κ_r is constant on R_{b_j} ∩ {a_{r′}, a_{r″} ∈ A}.
- If some κ_r = 0, then μ_{{j}} ≡ 0. Otherwise ψ is constant on A and A³ ∩ R_{b_j} is a latin
  sub-square, so A = gH with g ∈ N(H) and g³ ∈ b_jH, for every constraint. Peeling steps with 2 or
  3 private variables then give factors |A| and |A|², so q ∤ |H| is needed.
- A = G requires q ∤ |G|. A ≠ G requires b to fit one fixed coset structure, which is not generic.

R2's restriction: what is proved is the no-go for product measures with a single ψ, defined on
every hyperforest K. V2 stated it as a no-go for the standard construction on random hosts; two
points are missing for that:
- the "iff" needs the marginal of μ_K on (x_{r′}, x_{r″}) to have full support A × A at the
  one-private step, and every position of every constraint to occur as a private one. This is
  plausible on random hosts but not proved for every notion of closure;
- with one ψ_v per variable one gets a coset structure per variable, that is, a solution of a
  quotient CSP (the coset CSP of §6.7). That this fails w.h.p. for random b is now proved in §6.7,
  up to the sketched giant component of the (H2) argument (R3): for 1 < h < 60 by the holonomy
  argument of Proposition B, step (iii); h = 1 is a satisfying assignment; h = 60 needs q ∤ |G|.
  The first point remains.

**Holed marginals (M1)** [paper, refereed, with R2's correction of one factor]. Take ψ = 1_A with
|A| ≢ 0 mod q, and tables φ_b on R_b ∩ A³ such that

  (M1)  Σ_{a ∈ R_b ∩ A³, a_r = u} φ_b(a) = 1  for every u ∈ A and every position r.

Then every peeling step with 2 private variables has factor exactly 1, and every step with 3
private variables has factor |A| (V2's draft said 1 for both). So Z_K = |A|^{#components} ≠ 0 on
hyperforests K. (M1) is a marginal problem with holes; its dual is a Pexider equation restricted
to A.

**(M1) holds** [checked; R2's independent table, which agrees with V2's runs]. Ranks of the holed
marginal system over F_q:

| G, q | A | right-hand sides b | solvable | rank |
|---|---|---|---|---|
| A₅, F₂ / F₃ / F₅ | G ∖ {e} | all 60 | yes | 175 = 3\|A\| − 2 |
| A₅, F₃ | G ∖ {two elements} | all 60 | yes | 172 = 3\|A\| − 2 |
| S₃, F₃ | G ∖ {e} | all 6 | yes | 13 |
| A₄, F₂ | G ∖ {e} | all 12 | yes | 31 |
| Z₃, F₃ (control) | {1, 2} | 0, 1, 2 | for b = 0 only | |

- R2's script uses its own tables and solver, and checks an explicit solution.
- The Z₃ control fails for b ≠ 0, also by hand, as §6.2 predicts.
- V2 removed two elements over F₃; this is unnecessary, since |G ∖ {e}| = 59 ≢ 0 mod 3.

**Bridges remain.** Products satisfying (M1) are consistent on hyperforests. A bridge is a chain of
constraints, each with one private variable, joining two variables of K. It induces between its ends
the correlation B₁D B₂D ⋯ B_ℓ (B a weighted pair kernel), which is not constant. A random host has
bridges everywhere.

### 6.4 Decorrelation of bridges: (M3)

**V2's sketch** [paper, sketch]. Write B^{(r,r′)}D = cE + N, with E = 1ψᵀ/Σψ, N1 = 0 and ψᵀN = 0;
under (M1), c = 1. Along a bridge of length ℓ,

  B₁D ⋯ B_ℓ = (c^{ℓ−1}E + N₁ ⋯ N_{ℓ−1})B_ℓ,

and EB_ℓ is constant on A × A by (M1). So if

  (M3)  every product of ℓ₀ operators N (over all constraints and all ordered pairs of positions)
        vanishes,

bridges longer than ℓ₀ correlate nothing, and a closure under bridges and cycles of length ≤ ℓ₀
has size O(|A₀|) on random hosts (V2 counts at most (1 + δ)|A₀|/(1 − δℓ₀) bridges). A natural
source of nilpotence in characteristic q is the augmentation ideal of a q-group (Jennings)
[recalled]. (M3) is proved for no modular pair (G, q). R2's remarks:
- (M3) for (r, r′) and for (r′, r) puts N and its transpose in one nilpotent algebra, since
  B^{(r′,r)} = (B^{(r,r′)})ᵀ. There is no immediate obstruction in characteristic q (isotropic
  vectors), and no construction either.
- (M3) is the lock of this strategy only (products plus decorrelation of bridges). Nothing shows
  that the strategy is the right one. V2's "the only remaining lock" was an overstatement.

**V3's formalisation** [paper, not refereed].
- **Data.** A ⊆ G; β : A → F_q^× with Σ_A β = 1; for each b ∈ G a measure μ_b on R_b ∩ A³ of mass
  1 whose three single marginals all equal β. This is the normalised form of (M1); V2's choice is
  β = 1_A/|A|.
- **Spaces.** f_b := μ_b/β^{⊗3}. On F_q^A put ⟨f, g⟩_β := Σ_A βfg, which is non-degenerate. Then
  F_q^A = F_q·1 ⊕ W₀ with W₀ := {f : Σ_A βf = 0}.
- **Operators.** For an ordered pair of positions (r, s), N̂_{b,(rs)} is the operator with matrix
  N̂[x, y] = μ_b^{(rs)}(x, y)/β(x) − β(y), where μ_b^{(rs)} is the pair marginal. By (M1), N̂1 = 0
  and N̂(F_q^A) ⊆ W₀, and N̂_{b,(sr)} is the β-adjoint of N̂_{b,(rs)}.
- **Measures.** μ_K(x) := Π_{v∈vars(K)} β(x_v) · Π_{j∈K} f_{b_j}(x|_j), with no normalising
  constant.
- **(M3, ℓ₀).** Every product of ℓ₀ operators from S := {N̂_{b,(rs)} : b ∈ G, r ≠ s} vanishes.
  Equivalently, the algebra generated by S is nilpotent; equivalently, some complete flag of F_q^A
  makes every N̂ strictly triangular (standard for matrix algebras [recalled]).
- **Necessity.** On a random host every word in S occurs along bridges. So, with tables that
  depend only on b, (M3) is necessary for this strategy, not only sufficient, barring cancellations
  between terms.

**Expansion of the marginals** [paper, not refereed]. Decompose each f_b along (1 ⊕ W₀)^{⊗3}. The
component 1⊗1⊗1 is 1; the components with one W₀ leg vanish by (M1); the components with two legs
are the kernels of the N̂; one component Φ_b ∈ W₀^{⊗3} has three legs. Summing out a variable
contracts its legs. For K ⊆ K′, the marginal of μ_{K′} on vars(K) is μ_K·(1 + Σ_Γ val_Γ), over
the nonempty W₀-labelled subgraphs Γ of K′ ∖ K whose internal nodes have W₀-degree 0, 2 or ≥ 3,
with leaves on vars(K). A segment of Γ, a maximal path through nodes of W₀-degree 2, contributes a
product N̂₁ ⋯ N̂_ℓ. So:
- a segment with at least ℓ₀ constraints makes val_Γ = 0 under (M3, ℓ₀), whatever the rest of Γ;
- a component of Γ that is a pure cycle contributes a trace of a product of N̂'s, which is 0 in a
  nilpotent algebra.

**Proposition 5 (branchings reduce to paths; V3)** [paper, not refereed]. Let (A, β, (μ_b)_b)
satisfy (M1) and (M3, ℓ₀). Let H be a 3-uniform host with |vars(S)| ≥ (2 − δ)|S| for every set S
of at most εn constraints, and (3ℓ₀ + 2)δ < 1. Then C_b has a design of degree ≥ c′·εn/ℓ₀ over
F_q, for an absolute constant c′.

*V3's argument, in outline.*
- Attaching a W₀-labelled Γ whose segments all have fewer than ℓ₀ constraints raises the potential
  2|S| − |vars(S)| by some inc ≥ 1/2, with |Γ| ≤ (3ℓ₀ + 2)·inc.
- (a) With K = ∅, a branched structure with short segments would violate expansion. With the trace
  remark, Z_K = 1 for every K with |K| ≤ εn.
- (b) The closure that adds such attached structures while any exists satisfies
  |Cl(A₀)| ≤ (3ℓ₀ + 3)|A₀|/(1 − (3ℓ₀ + 2)δ).
- (c) For K closed, every Γ in K′ ∖ K has a long segment or is excluded by the closure, so the
  marginals are consistent, and f(R) := μ_K[R ⊆ π_x] is defined as in Theorem A, step (iv).

So branchings ask nothing beyond nilpotence along paths: expansion excludes branched structures
whose segments are all short. On random hosts δ can be taken below 1/(3ℓ₀ + 2). With (M1), which
holds for A₅, a family of tables satisfying (M3) would prove Conjecture B.

### 6.5 Tests of (M3): negative results [checked, unless marked]

V3 searched for common flags. For a fixed flag, strict triangularity is linear in the tables, so a
depth-first search over flags with linear pruning decides (M3) for small A. Positive control: S₃
over F₅ (not modular), A = G, uniform β: a flag exists (N̂ = 0).

- **S₃ over F₃: impossible in this ansatz.** For every A ⊆ S₃ and every β : A → F₃^× with sum 1,
  either (M1) is unsolvable or no common flag exists (exhaustive search). For A = G ∖ {e}, even one
  right-hand side and the pair {N̂^{(12)}, N̂^{(21)}} cannot be jointly nilpotent, while N̂^{(12)}
  alone can.
  - *Mechanism for b = e, A = S₃ ∖ {e}, β uniform* [paper, not refereed; also checked]:
    tr N̂_{e,(rs)} = 1 on the whole (M1) family, so N̂_{e,(rs)} is never nilpotent. On R_e the signs
    multiply to 1, so a triple of A³ ∩ R_e has 1 or 3 rotations, and with t the indicator of the
    rotations, 1[all three are rotations] = (t(x) + t(y) + t(z) − 1)/2. With the three marginals
    equal to β, the mass of the all-rotation triples is (3Σβt − 1)/2 = −1/2 = 1 in F₃, and
    tr N̂ = −Σ_x μ(x, x, x^{−2}) − 1 = 1.
  - The ingredients are an abelian quotient (Z₂), the arity 3 ≡ 0 mod 3, and identical marginals at
    the three positions. A₅ is perfect, so it has no abelian quotient.
- **Z₃ over F₃ (control).** (M1) is unsolvable for every (A, β) once b ≠ 0 [paper, not refereed:
  Σ_a μ(a)(a₁ + a₂ + a₃) = b, but it also equals 3Σβ(x)x = 0], confirmed by a complete scan.
  Proposition 5 does not apply: the strategy fails where it must, at the Gauss functional.
- **A₄ over F₂.** For one b and the pair of positions {(12), (21)}, a common flag exists. For all
  six pairs the search did not conclude. Conjugation-invariant tables for b = e (a family of
  dimension 5, 32 tables): none makes the six N̂ jointly nilpotent.
- **A₅, A = G ∖ {e}, b = e, conjugation-invariant tables** (a family of dimension 54). These tables
  preserve the 4-dimensional space Fix of class functions, so nilpotence on Fix is necessary.
  - Over F₂ and F₃ it is possible. Over F₅ it is impossible.
  - Reason over F₅: on Fix each N̂_{e,(rs)} is block triangular, and its quotient block on the two
    classes of 5-cycles is a_{rs}·[[1, −1], [−1, 1]], with eigenvalue 2a_{rs}. Here a_{sr} = a_{rs},
    and the relation a₁₂ + a₁₃ + a₂₃ = −1/2 = 2 in F₅ is forced, so the a_{rs} cannot all vanish.
  - Computed exactly (linear and constant parts on a basis of the affine family). There is no
    conceptual proof.
  - This does not refute (M3) for A₅ over F₅: tables that are not conjugation-invariant need not
    preserve Fix, and in characteristic 5 one cannot average over G. It kills the natural symmetric
    ansatz.
- **A₅ with arbitrary tables: undecided.** W₀ has dimension 58 and the flag search is out of reach.
  Tests with tables invariant under the centraliser of b (b of order 2, 3 or 5, Fix of dimension
  about 20) were stopped before concluding.
- **Traces.** There is no forced nonzero trace for words of length ≤ 3 (A₄ over F₂; S₃ over F₃ with
  b ≠ e), and no forced linear trace for A₅ over F₂, F₃, F₅ (every b). The obstructions observed are
  joint conditions.
- **Holes and group algebras** [paper, sketch; V3]. With A = G ∖ {e} and β = −1_A (normalised, since
  59 ≡ −1 mod q for q | 60), ∫f dβ = f(e) − Σ_G f. A convolution kernel n(x, y) = h(x^{−1}y), the
  natural source of nilpotence (the augmentation ideal of F_q[P] for a q-subgroup P, inside the
  Jacobson radical of F_q[G]), would have to vanish on the column e. So the hole at e, which the
  product ansatz needs to make |A| ≢ 0 mod q, is incompatible with nilpotence of group-algebra type;
  and the latin twists between positions destroy invariance under the cosets of a single P.

**Conclusion** (V3). The ansatz "fixed local tables that depend only on b" is probably the wrong
lock. The obstructions found are specific to it, and for S₃ over F₃ they rest on an abelian quotient
that A₅ lacks. Conjecture B is neither proved nor refuted.

### 6.6 Routes

- **(a) Constraint-dependent tables, or a gauge per variable** [open; V3]. Self-dual flags F^v, one
  per variable, with N̂_j^{(rs)} F^{v_s}_i ⊆ F^{v_r}_{i+1} for each constraint j.
  - B2's remark [paper, sketch; not refereed]: a gauge x_v = α_v x′_v β_v turns x_u x_v x_w = b
    into x′_u c₁ x′_v c₂ x′_w = b′ with constants inserted, and the relations between neighbouring
    constraints are the edges of the port graph of §6.7. A frame per variable linked by elements of
    G must then be coherent around the cycles of that graph, whose holonomy is A₅ on random
    instances, which brings it back to V3's ansatz (tables that depend only on b) unless the flags
    are generic.
- **(b) The integer affine relaxation** [paper, refereed; §6.7]. R2's suggestion, carried out by B2
  and refereed by R3. An integer solution of the level-k affine system (Sherali–Adams of level k
  without positivity, over Z; affine k-consistency, BA^k in the sense of Berkholz–Grohe and
  Lichter–Pago [recalled]) reduces mod q to an F_q-solution, and an F_q-solution of level k gives a
  design of degree ⌊k/3⌋ directly (Lemma 8), without the −O(1) of the route through Proposition
  2(c). For k up to the level of Theorem A, integer solutions exist iff Z_(2)-, Z_(3)- and
  Z_(5)-solutions do (Lemma 6, Proposition 7). So Conjecture B would follow from a lower bound of
  level Ω(n) for the integer affine relaxation on random A₅ systems, a statement that is a priori
  stronger. It appears to be open, to the knowledge of R2, B2 and R3, for latin templates (§7).
- **(c) Non-product constructions** [open]: global measures as in Proposition 2(b), or designs not
  built from a measure at all. By Proposition B (§6.7), w.h.p., a construction that yields a
  solution of the base affine system over F₂, F₃ or F₅ on an unsatisfiable random A₅ instance must
  have at least one constraint law that is not pairwise independent. Constructions with correlated
  constraint laws, such as (M1)/(M3), are the route that Proposition B leaves open among
  constructions by local measures.

### 6.7 The integer affine route and a barrier for pairwise-independent constructions

This is B2's second attack on Conjecture B, refereed by R3. Here [paper, refereed] means proved on
paper by B2 and checked step by step by R3, with R3's corrections included; arguments marked R3 are
R3's own. Where B2 and R3 differ, R3's version is given. Route (b) of §6.6 becomes a chain of
validated implications, and a new no-go, Proposition B, excludes one natural class of
constructions. **Proposition B is a real but narrow no-go: it neither proves nor refutes
Conjecture B.** It gives no construction and no obstruction.

**The affine systems.** Fix the host, the right-hand side b and k ≥ 1.
- An assignment f : X → G of a set X of variables is *valid* if it satisfies every constraint whose
  scope lies in X.
- L_k, the level-k affine relaxation (BA^k, affine k-consistency, as in Berkholz–Grohe and
  Lichter–Pago [recalled]), has one unknown z(X, f) for each set X of at most k variables and each
  valid f on X, and the equations

    (L1)  Σ_{f′ valid on X, f′|_{X∖{v}} = f} z(X, f′) = z(X ∖ {v}, f)  for every v ∈ X,
    (L2)  z(∅, ∅) = 1.

  Its coefficients are 0 and ±1. A solution over a ring R is a family of consistent R-valued local
  measures of mass 1 that vanish on the assignments violating a constraint inside their domain.
  Over Q with nonnegative values it is a Sherali–Adams solution of level k. Lichter–Pago's variant
  ("Z-affine k-consistency") keeps only the unknowns of the largest k-consistent family of partial
  assignments. Everything below holds level by level and variant by variant. X-sol(k) means that
  L_k has a solution over the ring X.
- The *base system* keeps only the single marginals z({v}, ·) and the constraint laws
  μ_j := z(vars(j), ·), with the consistency equations between them (over Z, the AIP relaxation
  [recalled]). For k ≥ 3, a solution of L_k restricts to a solution of the base system.
- A constraint law μ_j is *pairwise independent* (PI) if each of its pair marginals is the product
  of its single marginals: μ_j^{(rs)} = β_r ⊗ β_s.

**Lemma 6 (local–global)** [paper, refereed]. A linear system Mz = c with integer coefficients has
a solution over Z iff it has one over Z_(p) for every prime p. Once it is solvable over Q, only the
primes that divide the invariant factors of M matter. Solvability over F_p does not imply
solvability over Z_(p).
- *Proof.* Smith normal form: M = UDV, with U and V unimodular and D = diag(d₁, …, d_r, 0, …). For
  Z ⊆ R ⊆ Q, U and V stay invertible over R, and Mz = c iff D(Vz) = U^{−1}c =: c′. So the system is
  solvable over R iff c′_i = 0 for i > r and c′_i/d_i ∈ R for i ≤ r. Since Z = ∩_p Z_(p) inside Q,
  the first claim follows. ∎
- Over Z_(p) one needs c′_i = 0 for i > r and v_p(d_i) ≤ v_p(c′_i); over F_p, only p | c′_i
  whenever p | d_i (with d_i := 0 for i > r). The smallest example is p²z = p: solvable over F_p
  (0 = 0), not over Z_(p) (z = 1/p). Reduction mod p gives Z_(p)-sol ⇒ F_p-sol.
- Berkholz–Grohe's Lemma 2.1 (Lichter–Pago's Lemma 2.2) is a constructive form: a p-solution and a
  q-solution (rational solutions with values in {0} ∪ {p^z}, resp. {0} ∪ {q^z}), p ≠ q, combine
  into the integer solution αp^z·x + βq^z·y, where αp^z + βq^z = 1 [recalled; checked in the text
  by R3].

**Proposition 7 (Theorem A is a Sherali–Adams solution)** [paper, refereed]. Take the hypotheses
of Theorem A without any condition on q, and put k_A := ⌊c·s/(2(c + 3))⌋ with s = s_exp(c). For
every k ≤ k_A, L_k has a solution with values in Z[1/|G|] ∩ [0, 1]: a Sherali–Adams solution of
level k whose support is a k-consistent family. For A₅ it is a Z_(p)-solution for every p ≥ 7.
- *Construction.* For |X| ≤ k, let A(X) consist of one constraint through each variable of X
  (every variable lies in a constraint), and K_X := Cl(A(X)), the closure of §3(ii). Since
  |A(X)| ≤ k ≤ c·s/6, the closure stays in the regime of expansion and |K_X| ≤ (1 + 3/c)k ≤ s/2.
  Put z(X, f) := Unif(K_X)[x_X = f].
- *(L1), (L2), and independence of the choices.* By §3(iii), two closed sets of size ≤ s/2 have the
  same marginal on their common variables, which contain X. K_∅ = ∅.
- *The constraints are respected.* If scope(j) ⊆ X and j ∉ K_X, then I = {j} has
  ∂I = scope(j) ⊆ vars(K_X) and 1 ≤ |I| ≤ s/2: a bad set, which contradicts the closedness of K_X.
  So j ∈ K_X, and z(X, ·) vanishes on the f that violate j.
- *Values.* |Sat(K)| = |G|^{|vars K| − |K|} (§3(i)), so z(X, f), a number of extensions divided by
  |Sat(K_X)|, lies in Z[1/|G|] ∩ [0, 1]. The support is closed under restriction (marginals) and
  has the forth property (positivity), so it lies in the largest k-consistent family, and
  Lichter–Pago's variant is solved as well.
- *Exactly uniform constraint laws when c > 3/5* (R3). Let K := K_{vars(j)}, which contains j. If a
  nonempty I ⊆ K ∖ {j} had ∂I ⊆ vars(j), then ∂(I ∪ {j}) ⊆ vars(j) ∖ vars(I) would have at most
  3 − |∂I| elements, and expansion would give c(|I| + 1) ≤ 3 − c|I|, that is c(2|I| + 1) ≤ 3.
  Linearity excludes |I| = 1, and |I| ≥ 2 needs c ≤ 3/5. So K ∖ {j} is {j}-peelable, and
  μ_j = Unif(R_{b_j}), a PI law. On random hosts c ≈ 1 − 2δ.
- Classical in substance: Sherali–Adams lower bounds of level Ω(n) for predicates that carry a
  pairwise-uniform law [recalled].

**Lemma 8 (level 3d gives degree d)** [paper, refereed]. An F_q-solution of L_k with k ≥ 3d gives a
design of degree d over F_q.
- *Proof.* For a packing R with |R| ≤ d, U(R) has at most 3|R| ≤ k variables; put
  f(R) := Σ_y z(U(R), y) over the valid y on U(R) with R ⊆ π_y. Let |T| ≤ d and X_T := vars(J(T)),
  so that |X_T| ≤ 3d ≤ k and U(R) ⊆ X_T for every R ∈ Cov(T). By induction on (L1), the marginal of
  z(X_T, ·) on Y ⊆ X_T is z(Y, ·) (Lichter–Pago, Lemma 2.3 [recalled]), and a valid assignment of
  X_T restricts to a valid one of Y. So

    Σ_{R∈Cov(T)} f(R) = Σ_{y valid on X_T} z(X_T, y)·#{R ∈ Cov(T) : R ⊆ π_y}.

  A valid y on X_T satisfies J(T), whose scopes lie in X_T, so ∪π_y ⊇ blocks(J(T)) ⊇ T and exactly
  one R ∈ Cov(T) lies in π_y. The sum is z(∅, ∅) = 1, and Lemma 1(b) gives the design. ∎
- This is Proposition 2(b) with a consistent local family in place of a global measure. Only the
  marginals on the sets vars(J) with |J| ≤ d, and on their subsets, are used.
- It is an implication without loss: d = ⌊k/3⌋, without the −O(1) of R2's route through one-hot
  Nullstellensatz (Proposition 2(c)). "Without loss" is not optimality: the implication is not an
  equivalence, and no bound in the other direction is known (compare §2(d)).

**The chain** [paper, refereed]. For A₅ and k ≤ k_A,

  Z-sol(k) ⇔ ∧_{q∈{2,3,5}} Z_(q)-sol(k) ⇒ ∧_{q∈{2,3,5}} F_q-sol(k)
           ⇒ ∧_{q∈{2,3,5}} (a design of degree ⌊k/3⌋ over F_q).

- The equivalence is Lemma 6 with Proposition 7, which supplies the Z_(p)-solutions for p ≥ 7; so
  it holds only for k ≤ k_A. The middle arrow is reduction mod q, the last one is Lemma 8.
- The last two arrows are not reversible a priori (Lemma 6, Lemma 8). So a lower bound of level
  Ω(n) for the integer affine relaxation on random A₅ systems, equivalently Z_(2)-, Z_(3)- and
  Z_(5)-solutions of level Ω(n), would prove Conjecture B, and is a priori a stronger statement.
- Whether the integer affine relaxation (affine k-consistency over Z, or AIP) refutes random latin
  CSPs at level o(n) is open, to the knowledge of B2 and R3. Lichter–Pago's Theorem 1.2 does not
  cover it (R_b is not a coset, §7). Neither do the "PC over every field" theorems (a latin relation
  is not lax) nor Chan–Ng–Peng's AIP theorem (a latin relation is not τ-neutral, §7).

**Lemma 9 (latin sub-squares are cosets)** [paper, refereed]. For A ⊆ G put Lt(A) := {g : gA = A}
and Rt(A) := {g : Ag = A}.
- (a) If |AB| = |A| = |B|, then A = aK and B = Kc with K = Rt(A) = Lt(B).
- (b) If R_b ∩ (A₁ × A₂ × A₃) is a latin sub-square (each of its three projections to a pair of
  coordinates is a bijection onto A_r × A_s), then |A₁| = |A₂| = |A₃| =: h, Rt(A₁) = Lt(A₂),
  Rt(A₂) = Lt(A₃) and Lt(A₁) = b·Rt(A₃)·b^{−1}. So the sides are cosets A₁ = aK, A₂ = Kc = cK′ and
  A₃ = K′d, with K′ = c^{−1}Kc.
- (c) Conversely, for cosets A₁ = aK, A₂ = Kc = cK′ and A₃ = K′d, R_b ∩ (A₁ × A₂ × A₃) is a latin
  sub-square iff b ∈ A₁A₂A₃. The third relation of (b) follows from the first two and
  b ∈ A₁A₂A₃.

*Proof (R3).*
- (a) For a ∈ A, aB ⊆ AB and |aB| = |AB|, so aB = AB, and A^{−1}A ⊆ K := Lt(B). K acts freely on
  B, so |K| ≤ |B|, and A ⊆ aK gives |A| ≤ |K|. So A = aK, B = Kc and K = Rt(A) = Lt(B).
- (b) If the sub-square is latin, its pair projections are bijections, so |A_r| = h for every r,
  and A₁A₂ ⊆ bA₃^{−1}, A₂A₃ ⊆ A₁^{−1}b, A₃b^{−1}A₁ ⊆ A₂^{−1}. So each of these products has size h,
  and (a) gives the relations.
- (c) With A₁ = aK, A₂ = Kc = cK′, A₃ = K′d and b ∈ aKcd, the three completions are checked
  directly. ∎

[checked] R3 tested "latin iff Rt(A₁) = Lt(A₂), Rt(A₂) = Lt(A₃) and b ∈ A₁A₂A₃" with independent
code on 6,372,212 quadruples (A₁, A₂, A₃, b) of cosets of the same size, with A₃ arbitrary (290,600
latin, 6,081,612 not): no exception, and the third relation was never independent. B2's own test
was correct but not discriminating (it took A₃ forced by A₁, A₂ and b, so both sides of the
equivalence always held), and the size-3 part of B2's second test was circular. The proof makes
both unnecessary.

**The port graph and the coset CSP** [paper, refereed, as statements about the coset CSP].
- *Port graph* (B2's term; its vertices are not ports of C_b). Two vertices L_v and R_v for each
  variable v. A constraint j with scope (u, v, w) and right-hand side b gives three edges: R_u — L_v
  and R_v — L_w without voltage, and R_w → L_u with voltage b. A *value* is an assignment p ↦ γ_p
  of subgroups of G with γ_p equal at the two ends of an edge without voltage, and
  γ_{L_u} = b·γ_{R_w}·b^{−1} along a voltage edge. By Lemma 9, sets S_v such that every
  R_{b_j} ∩ Π_r S_{W(j,r)} is a latin sub-square give the value γ_{L_v} := Lt(S_v),
  γ_{R_v} := Rt(S_v).
- *Holonomy.* The holonomy of a closed walk is the product of the voltages along it, with b^{−1}
  for a voltage edge traversed backwards. If γ is a value and a cycle based at p has holonomy x,
  then x normalises γ_p. Hol_p is the group of the holonomies of the closed walks at p.
- *Shape.* On a 4-regular host the port graph is bipartite (R against L) and 4-regular, with no
  edge L_v — R_v. A path R_a — L_b — R_c means that a and c both precede b, in two constraints, so
  the cycles of length 2ℓ are the Berge cycles of length 2ℓ of the host with alternating
  orientation. On a linear host the shortest have length 4. Each constraint has a single voltage
  edge, so when the b_j are random and independent of the host, the holonomy of a cycle with at
  least one voltage edge is uniform on G.
- *The coset CSP* (R3's definition). Fix a subgroup H. The variables are those of the instance; the
  domain D_H is the set of left cosets of the conjugates of H; constraint j allows
  (A_u, A_v, A_w) ∈ D_H³ iff R_{b_j} ∩ (A_u × A_v × A_w) is a latin sub-square. For H = 1 it is the
  instance itself.

The subgroups of A₅ [checked: B2's table, reproduced by R3 with independent code and the opposite
composition convention]. A₅ has one conjugacy class of subgroups of each order 1, 2, 3, 4, 5, 6,
10, 12, 60. For the proper nontrivial ones:

| H | [G : N(H)] (conjugates) | \|N(H)\| | [N(H) : H] | elements that normalise no conjugate of H | primes q \| 60 with q ∤ \|H\| |
|---|---|---|---|---|---|
| Z₂ | 15 | 4 | 2 | orders 3 and 5 | 3, 5 |
| Z₃ | 10 | 6 | 2 | order 5 | 2, 5 |
| V₄ | 5 | 12 | 3 | order 5 | 3, 5 |
| Z₅ | 6 | 10 | 2 | order 3 | 2, 3 |
| S₃ | 10 | 6 | 1 | order 5 | 5 |
| D₅ | 6 | 10 | 1 | order 3 | 3 |
| A₄ | 5 | 12 | 1 | order 5 | 5 |

**Proposition 10 (the coset CSP is refuted)** [paper, refereed]. Let H ≠ 1, G, and let R be a ring
in which [G : N(H)] is not invertible. If some vertex p has Hol_p transitive on the conjugates of H
(Hol_p = A₅ suffices), then the coset CSP has no R-solution of level 3. For R = F_q or Z_(q) it
suffices that every Hol_p-orbit on the conjugates of H has a size divisible by q.
- *Proof.* A solution gives consistent laws ζ_v on D_H and ζ_j on the allowed triples. Push ζ_v
  forward by Lt and Rt to laws on the conjugates of H at L_v and R_v. On the support of ζ_j the
  edge relations hold pointwise, so along each edge one law is the image of the other under the
  voltage, and the law at p is invariant under Hol_p. If Hol_p is transitive, the law at p is a
  constant c on the [G : N(H)] conjugates, and its mass c·[G : N(H)] cannot be 1. In the second
  case the law is constant on each orbit, and its mass lies in qR. ∎
- For A₅ over F_q or Z_(q), this covers every proper nontrivial H of order prime to q except
  (q, H) = (3, V₄), since [G : N(V₄)] = 5.
- Pointwise: a cycle whose holonomy normalises no conjugate of H carries no value. The constraints
  of a 4-cycle of the port graph involve at most 8 variables, so near a 4-cycle of bad holonomy the
  coset CSP is unsatisfiable on at most 8 variables.
- *Three layers* [heuristic; B2]. |G| = [G : N(H)]·[N(H) : H]·|H| splits a coset structure into a
  port layer (a value in the conjugates of H, the voltage CSP above), an internal layer (the choice
  of a coset in its N(H)-class, an N(H)/H-torsor, with the condition b ∈ A₁A₂A₃), and the uniform
  measure inside the coset. A measure uniform in every layer has denominator |G|, so when q | |G|
  one layer would have to be a genuine global choice. This guides the reading; it is not proved.

**Proposition B (pairwise-independent constraint laws are frozen; B2)** [paper, refereed, in R3's
corrected form]. Let G = A₅ and let R be an integral domain in which 60 is not invertible (for
instance F₂, F₃, F₅, Z_(2), Z_(3), Z_(5) or Z). Assume:
- (H1) the host is connected;
- (H2) the port graph has a cycle whose holonomy has order 5 and a cycle whose holonomy has order 3.

Let z be an R-solution of the base system whose constraint laws μ_j are all pairwise independent.
Then every single marginal is a point mass δ_{g_v}, every constraint law is μ_j = δ_{g|vars(j)},
and the assignment g satisfies every constraint. In particular an unsatisfiable instance has no
such solution.
- Positivity is never used, so signed measures are covered. A solution of L_k with k ≥ 3, or of its
  k-consistent variant, restricts to a solution of the base system, so "level ≥ 3" in B2's draft is
  more than is needed.
- (H2) is used only through this: for every order h of a proper nontrivial subgroup with h
  invertible in R, some cycle has a holonomy that normalises no subgroup of order h. Over F₅ and
  Z_(5) (h ∈ {2, 3, 4, 6, 12}) one cycle of order 5 suffices. Over F₂ and Z_(2) (h ∈ {3, 5}), and
  over F₃ and Z_(3) (h ∈ {2, 4, 5, 10}), both orders are needed. Over Z, step (i) alone gives h = 1.
- If 60 is invertible in R, the uniform law on R_b passes: for c > 3/5, Proposition 7 gives PI
  solutions, with h = 60, over Z[1/60] for k ≤ k_A.

*Proof.*
- (i) *A PI law is uniform on a latin sub-square of invertible side.* A measure on R_b is determined
  by any one of its pair marginals, so PI gives μ(a) = β₁(a₁)β₂(a₂) = β₁(a₁)β₃(a₃) = β₂(a₂)β₃(a₃)
  on R_b. The supports S_r of the β_r are nonempty, since Σβ_r = 1. For (a₁, a₂) ∈ S₁ × S₂,
  β₁(a₁)β₂(a₂) ≠ 0 because R is a domain, so the completion a₃ lies in S₃; likewise for the other
  pairs. So R_b ∩ ΠS_r is a latin sub-square, |S_r| = h, and Lemma 9 applies. Cancelling nonzero
  factors gives β₁(a₁) = β₂(a₂) = β₃(a₃) on every triple of the sub-square, so the three β_r equal
  one constant c on their supports. Then hc = 1, h is invertible in R, and μ = c²·1_{sub-square}.
  Only integrality is used.
- (ii) *h depends only on v, and is constant.* β_v = z({v}, ·) is the single marginal at v of every
  constraint law that contains v, so S_v and h depend only on v. The three sides of a sub-square
  have the same size, so h is constant on a connected host (H1).
- (iii) *1 < h < 60 is impossible.* h ≠ 60 since 60 is not invertible. Otherwise the S_v are cosets
  of conjugates of a subgroup of order h, Lemma 9 holds on every constraint with these global S_v,
  so (Lt(S_v), Rt(S_v))_v is a value of the port graph, and the holonomy of every cycle normalises
  the value at its base. By the table, an element of order 5 normalises no subgroup of order 2, 3,
  4, 6 or 12, and an element of order 3 none of order 2, 5 or 10. This contradicts (H2).
- (iv) *h = 1.* Then β_v = δ_{g_v}, and μ_j = δ_{g|vars(j)} is supported on R_{b_j}. So g
  satisfies every constraint. ∎

[checked] R3, exhaustively: the PI measures on R_b with values in F_m are exactly the uniform
measures on latin sub-squares of side invertible mod m, Σ_K [G : K]² of them over the subgroups K
of order invertible mod m. For Z₃ (m = 2, 3, 5), S₃ (m = 2, 3, 5), Z₆ (m = 3) and A₄ (m = 2) this
gives 10, 9, 10, 40, 63, 68, 45 and 208 measures.

**Two corrections** (R3).
- *Only the single marginals and the constraint laws are frozen.* B2's draft concluded that z itself
  is the indicator of g. This is false. R3's counterexample [paper, refereed; checked]: A₅,
  variables 0, …, 4, constraints (0, 1, 2) and (2, 3, 4), g a satisfying assignment, and

    z(X, ·) := δ_{g|X} + [{0, 3} ⊆ X]·ν ⊗ δ_{g|X∖{0,3}},  ν := (δ_x − δ_{x′}) ⊗ (δ_y − δ_{y′}),

  with ν a law on (x₀, x₃), x ≠ x′ and y ≠ y′. ν has zero single marginals, and at level 3 no set X
  that contains {0, 3} contains a scope, so z solves L₃ over Z, hence over every ring (1,002
  equations checked). Its single marginals and constraint laws are point masses, but z({0, 3}, ·)
  has 5 support points. A global signed measure on Sat with 5 support points does the same at every
  level. The correct conclusion is the one stated above, and it suffices for "an unsatisfiable
  instance has no PI solution".
- *Mixtures of latin sub-square laws are not covered.* B2's draft said that the barrier also covers
  mixtures of uniform laws on latin sub-squares. This is false as stated. Every R-valued law on R_b
  is a combination of point masses, which are uniform laws on latin sub-squares of side 1, so these
  mixtures are all laws, including those of a hypothetical solution proving Conjecture B; and a
  combination of PI laws is not PI, since Σ_i w_iβ_i^r ⊗ β_i^s ≠ (Σ_i w_iβ_i^r) ⊗ (Σ_i w_iβ_i^s) in
  general. What holds besides Proposition B concerns *lifted solutions*: solutions of the affine
  relaxation of the coset CSP for a proper nontrivial H of invertible order (h ≠ 1, 60), pushed onto
  the instance with the uniform law on each sub-square. They are refuted at level 8 near a 4-cycle
  of bad holonomy (on a given random instance, with probability ≥ 1 − e^{−Θ(1)}); at level O(log n)
  w.h.p. [paper, sketch: through the cycles of P₀ below, with, for q = 2, 3, a connected set that
  carries both kinds of cycles]; and at level 3 when q | [G : N(H)] (Proposition 10). Lifts that
  include h = 1 are as general as solutions of L_k themselves, and are not excluded.

**(H1) and (H2) on random instances.** Random host; b_j independent, uniform on A₅, and
independent of the host.
- (H1) holds w.h.p. [recalled]. The port graph was connected in every sample [checked].
- (H2) [paper, refereed, except the giant component, which is a sketch; R3]. Let P₀ be the subgraph
  of the port graph formed by the edges without voltage. Call the voltage edge of j *internal* if
  R_{W(j,3)} and L_{W(j,1)} lie in the same component of P₀. A path of P₀ closed by an internal
  voltage edge is a cycle with holonomy exactly b_j^{±1}. Given the host, with N internal voltage
  edges, (H2) fails with probability at most 0.6^N + (2/3)^N, and the cycle of order 5, which is
  all that is needed over F₅ and Z_(5), is missing with probability at most 0.6^N. Hol_p = A₅ as
  soon as the internal b_j generate A₅. It remains that N → ∞ w.h.p.: P₀ has mean degree 8/3
  and branching factor E[D(D − 1)]/E[D] = 2 > 1 (D ≈ Bin(4, 2/3)), so it has a giant component by
  a standard argument of Molloy–Reed type [paper, sketch; not written]. This replaces B2's sketch
  with cycles of length O(log n) and independent holonomies, which needed a family of cycles with
  disjoint voltage edges that was not constructed.
- *Numerics* [checked: B2's scripts rerun by R3, and R3's independent code, with another generator
  of linear hosts, exact enumeration of the 4-cycles and the opposite composition convention]. On 9
  instances (n = 300 three times, 3,000 three times, 30,000 once, and two planted instances): the
  port graph is connected and Hol = A₅; there are 17 to 26 four-cycles (expected 20.25 in the
  configuration model: 6⁴/8 Berge 4-cycles, a fraction 2/16 of them with alternating orientation);
  holonomies of orders 1, 2, 3 and 5 occur on 4-cycles in all 9. The expected proportions on
  4-cycles are about 21 %, 20 %, 27 % and 32 % for orders 1, 2, 3 and 5, and about 20 % of the
  4-cycles carry no voltage edge. (B2's draft gave about 40 % of order 5 and 1/3 of order 3 on
  4-cycles, slightly high; about 40 % and 33 % is what R3 measured among internal voltage edges, as
  the uniform law on A₅ predicts: 24/60 and 20/60.) The giant component of P₀ holds about 98 % of
  the vertices, and about 90 % of the voltage edges are internal. 4-cycles alone give (H2) only with
  probability 1 − e^{−Θ(1)}: there is no 4-cycle of order 5 with probability about e^{−6.4}.
- *Planted instances* (b_j = x_u x_v x_w for a random x). The holonomy has the same law [checked],
  and the only PI solution is the point mass at a solution. So Proposition B is about a class of
  constructions, not about satisfiability.

**Scope** [paper, refereed; R3].
- *What Proposition B excludes.* Every construction that yields an R-solution of the base system (a
  fortiori of L_k with k ≥ 3, or of its k-consistent variant), R a domain in which 60 is not
  invertible, in which every constraint law is PI, equivalently (step (i)) uniform on one latin
  sub-square. Under (H1) and (H2), so w.h.p. on random instances (one step sketched), such a
  solution exists only if the instance is satisfiable. This contains:
  - the uniform measures on the solutions of a closure: Theorem A, Grigoriev,
    Buss–Grigoriev–Impagliazzo–Pitassi, Schoenebeck, Tulsiani and Chan, whose constraint laws are
    uniform on R_b (exactly so for c > 3/5, Proposition 7);
  - the q′-local escape of Berkholz–Grohe and Lichter–Pago (below), whose laws are uniform on
    R_b ∩ ΠS_v.

  So these constructions do not transport to F₂, F₃, F₅, or to the Z_(q) lift, on random A₅
  instances. For constructions of this kind, Proposition B carries out the repair R2 asked for in
  §6.3: w.h.p. there is no coset structure per variable with 1 < h < 60.
- *What it does not exclude.*
  1. Constructions with correlated (non-PI) constraint laws, in particular the (M1)/(M3) ansatz of
     §6.3–§6.5.
  2. Affine or integer combinations of PI solutions over different rings. In the mechanism of
     Berkholz–Grohe's Lemma 2.1, a combination of Q-solutions with various denominators can be a
     Z_(q)-solution although none of them is, and its laws are not PI.
  3. Mixtures at the level of laws (above).
  4. Lifts of the coset CSP that include h = 1.
  5. Constructions that are PI on most constraints only. The local version (if all constraint laws
     of a connected sub-hypergraph are PI, and its port graph has a cycle of bad holonomy for every
     invertible h, then the solution is frozen there) freezes the PI region but contradicts
     nothing, since a frozen satisfiable region is allowed.
  6. Designs that come from no family of local measures. Conjecture B is about designs, which are
     weaker than F_q-solutions of L_{3d} (Lemma 8).
- *Consequence.* W.h.p., in characteristic 2, 3 or 5, a solution of the base system on an
  unsatisfiable random A₅ instance has at least one constraint law that is not PI. For A₅ the PI
  class fails in the port layer, which has the same law on planted instances, so the failure is not
  a refutation and signals no invariant of low degree.

**The Lichter–Pago and Berkholz–Grohe mechanism** [recalled, read in full text by B2 and R3; the
analysis for A₅ is paper, refereed].
- *What it does* (B2's reading). (a) Local–global, as in Lemma 6. (b) For Tseitin systems over an
  abelian group Γ on an expander, the uniform measure on the robustly consistent partial
  assignments, Ψ([ψ]) = |Γ|^{−rk(dom ψ)} (Berkholz–Grohe, Lemma 4.8): Theorem A in substance. (c) If
  all constants lie in a p-subgroup Δ ≤ Γ, restricting every variable to Δ gives a Tseitin system
  over Δ, whose solution (b) has powers of p as denominators (Berkholz–Grohe, Corollary 4.9;
  Lichter–Pago, Lemma 4.10, which they derive from Berkholz–Grohe's Lemmas 4.6 and 4.8 and
  Corollary 4.9). (d) An "or-construction": the instance contains, for each prime p_i, a global mode
  in which (c) applies (Lichter–Pago, Theorem 1.1 with Z₂ and Z₃; Theorem 1.2(2), the same coded in
  S₁₈). In short: for each q, a global escape to a structure of order prime to q, compatible with
  all the constants, inside which Theorem A applies.
- *Why it does not apply to random A₅.* The escape would be a solution of the coset CSP for some H
  of order prime to q: cosets S_v with every R_{b_j} ∩ ΠS_v latin, carrying uniform laws. Its
  constraint laws are PI, so Proposition B excludes it. As a solution of the coset CSP it fails near
  any 4-cycle of bad holonomy, and w.h.p. globally (by the (H2) argument, one step sketched); for
  q | [G : N(H)] even its affine relaxation is refuted at level 3 (Proposition 10). So step (c) has
  no analogue on random A₅ instances, for any H and any q ∈ {2, 3, 5}. Step (a) is not excluded as
  such (item 2 above).
- *When it does apply.* If all b_j lie in one subgroup of order prime to q, which is not generic.
  For instance, if all b_j lie in A₄, Proposition 7 for the group A₄ (on an expanding host),
  extended by 0, gives a Z[1/12]-solution, hence a Z_(5)-solution. This is Theorem A for A₄, not
  Berkholz–Grohe's Corollary 4.9, which is stated for abelian Γ (R3's correction of B2).

**Calibration: Z₃ over F₃** [paper, refereed]. The only subgroup of order prime to 3 is 1, so steps
(i), (ii) and (iv) of Proposition B, under (H1) only, freeze every PI solution: h ∈ {1, 3}, and 3 is
not invertible. No holonomy is involved, since Z₃ is abelian.
- This is consistent but nearly vacuous: for Z₃ over F₃ and an unsatisfiable b, the base system
  itself is refuted by Gauss. Take λ with λᵀM = 0 and λᵀb ≠ 0 for the linear system over Z₃, and
  apply it to the expectations E_{μ_j}[a₁ + a₂ + a₃] = b_j.
- For Z₆ over F₃ with H = Z₂, the construction fails in the internal layer, which is the quotient
  system over Z₃, refuted by Gauss through Z₆ → Z₃ (Hom(Z₆, F₃) ≠ 0).
- For A₅ it fails in the port layer, which is present on planted instances as well, so there the
  failure of the PI class is not a refutation. Over F₂, h = 3 is allowed for Z₃, and Theorem A
  applies.

**Lemma 11 (convolution; B2)** [paper, refereed; narrow scope]. In V3's formalisation (§6.4) take
A = G, so that β : G → F_q^×. Suppose N̂_{(12)} and N̂_{(21)} are both convolution operators:
N̂_{(12)}[x, y] = κ(x^{−1}y) and N̂_{(21)}[y, x] = κ′(y^{−1}x). Then supp κ ⊆ K := {g : β(xg) = β(x)
for all x}, a subgroup of order prime to q, so κ ∈ F_q[K]. If moreover κ lies in the Jacobson
radical J(F_q[G]), then κ = 0.
- *Proof.* β-adjointness gives β(x)κ(x^{−1}y) = β(y)κ′(y^{−1}x); with y = xg,
  β(x)κ(g) = β(xg)κ′(g^{−1}). For g ∈ supp κ, β(xg)/β(x) =: λ(g) does not depend on x, and summing
  β(xg) = λ(g)β(x) over x gives λ(g) = 1. β is constant on the cosets xK and has mass 1, so |K| is
  invertible in F_q. If α ∈ J(F_qG) ∩ F_qK and γ ∈ F_qK, then 1 − γα is invertible in F_qG; the
  F_qK-bilinear projection π_K : F_qG → F_qK gives π_K((1 − γα)^{−1})·(1 − γα) = 1, a left inverse
  in F_qK, hence an inverse. So α ∈ J(F_qK), which is 0 by Maschke. ∎
- So the most natural source of nilpotence that is robust to holonomy, the two-sided ideal
  J(F_q[A₅]), cannot be used in convolution form. For q = 2, K ∈ {1, Z₃, Z₅} and F₂[K] is
  commutative and semisimple, so every nilpotent correlation of convolution type vanishes. For
  q = 3 and q = 5 the non-abelian candidates, K = D₅, resp. S₃ and A₄, leave nilpotents of F_q[K]:
  not excluded, and not tested.
- Scope: the lemma needs A = G and both operators of convolution type. It does not cover
  A = G ∖ {e}, which §6.5 treats (holes and group algebras).

**Reading.**
- Route (b) of §6.6 is now a validated chain. The integer, or Z_(q), lift would prove Conjecture B
  and is a priori stronger; its status is that of an apparently open question on the integer affine
  relaxation of random latin CSPs.
- Proposition B is a real but narrow no-go. It formalises that neither the uniform construction of
  Theorem A nor the q′-local escape of Berkholz–Grohe and Lichter–Pago transports to
  characteristic 2, 3 or 5 for random A₅, and it explains why Chan–Ng–Peng's AIP neutrality fails
  for latin relations (§7).
- It neither proves nor refutes Conjecture B. Among constructions by local measures, those with
  correlated constraint laws, such as (M1)/(M3), are the route it leaves open; combinations of
  solutions over different rings, and designs not built from local measures, are not excluded
  either.

## 7. Literature [recalled]

R2 read abstracts and HTML versions only; V2's items are recalled. B2 and R3 read Lichter–Pago
and Berkholz–Grohe in full text, and R3 read §1 and §4 of Chan–Ng–Peng; what they report keeps the
tag [recalled], except the short arguments marked otherwise. To the best of the collaborators'
knowledge:
- **Real SoS and Sherali–Adams.** R_b carries a pairwise-uniform law (it is latin), so SoS needs
  degree Ω(n) on random instances (Benabbas–Georgiou–Magen–Tulsiani; Kothari–Mori–O'Donnell–Witmer
  2017). This is characteristic 0 only; Z₃ shows that it says nothing in a characteristic q with
  q | |G|.
- **PC over every field for random CSPs.** Conneryd–de Rezende–Nordström–Pang–Risse (FOCS 2023;
  3-colouring of random graphs), Chan–Ng (STOC 2025; ECCC TR25-026) and Conneryd–Ghannane–Pang
  (SODA 2026: PC degree Ω(n) over every field for random CSPs whose templates are "lax and
  null-constraining").
  - Lax means: for each coordinate, some values of the other coordinates make every value of that
    coordinate satisfying.
  - A latin relation is never lax, since two coordinates fix the third. So these theorems exclude
    group equations by construction, consistently with Gauss for Z₃. They do not cover
    Conjecture B.
- **Atserias–Ochremiak** ("Proof complexity meets algebra"): PC and NS degree bounds over every
  field for worst-case instances of NP-hard templates, through pp-interpretations and gadgets. They
  do not concern random instances on a 4-regular linear host.
- **Alekhnovich–Razborov immunity.** R_b has degree-2 consequences in the one-hot encoding, so the
  immunity argument does not apply as such (V2).
- **Chan–Ng–Peng** ("How random CSPs fool hierarchies", ECCC TR24-066). Their Theorem 1.1 gives
  AIP lower bounds of linear level on random instances, under "τ-neutrality for AIP" with τ ≥ 2
  (Definitions 4.1–4.3: for every a ∈ D^k, each relation carries a Z-valued measure whose marginals
  on every set T of at most τ coordinates are the point masses at a_T). A latin relation R_b is
  never τ-neutral for τ ≥ 2 [paper, refereed; R3]: for a ∉ R_b such a measure would be PI over Z,
  hence, by step (i) of Proposition B (Z^× = {±1}), a point mass at a point of R_b, whence a ∈ R_b.
  So the theorem does not cover latin CSPs, and step (i) is exactly what forbids it.
- **Lichter–Pago** (ICALP 2025; arXiv 2407.09097): limits of affine relaxations over Z (BA^k,
  affine k-consistency). Theorem 1.1 uses a 7-element Maltsev template and constructed instances;
  Theorem 1.2 concerns coset-CSPs, with an S₁₈ version in 1.2(2); there are no random instances.
  Their Lemma 2.4: a relation is a coset of a subgroup of Γ^r iff xy^{−1}z is a polymorphism. For A₅
  the relation R_e is not closed under it [paper, refereed; R3]: (a, a^{−1}, e), (e, e, e) and
  (c, c^{−1}, e) give (ac, a^{−1}c^{−1}, e), which lies in R_e only if a and c commute. So equations
  over A₅ are not a coset-CSP, and Theorem 1.2 does not apply. Lichter–Pago also recall that systems
  of equations over Γ are NP-complete iff Γ is non-abelian. Their Lemma 4.10, derived from
  Berkholz–Grohe, is the restriction step of the q′-local escape (§6.7).
- **Berkholz–Grohe** (arXiv 1607.04287): the local–global Lemma 2.1, Tseitin systems over abelian
  groups (Lemma 4.8, the uniform measure on robustly consistent assignments; Corollary 4.9, the
  restriction to a p-subgroup), and CFI structures. Nothing on random equations over A₅.
- **No linear NS or PC degree bound is known to us for random equations over A₅, or over any
  non-abelian group, in a characteristic dividing |G|** (a quick, non-exhaustive search). Conjecture
  B is weaker than such a bound (Proposition 2), and appears to be new and open. Nor is a lower
  bound of level Ω(n) for the integer affine relaxation, or AIP, on random latin CSPs known to B2
  and R3; it would give Conjecture B (§6.7).

## 8. Experiments on tiny hosts [checked, tiny host]

**What these are.**
- Exact computations, which detect reasoning errors; they do not replace proofs.
- The hosts have at most 8 constraints and s_sat ≤ 7. None lies in the regime of Theorem A.
- The scripts and raw logs are in the working notes, not in the repository.

**Hosts.**
- **K₄**: the four triples of {0, 1, 2, 3}. In the instances used every proper subsystem is
  satisfiable and the whole system is not, so s_sat = 3. Its expansion profile is
  min|∂I| = 3, 2, 0 for |I| = 1, 2, 3. So c = 1 up to s_exp = 2, and Theorem A guarantees only
  d ≤ 2/8 < 1.
- A host with 5 variables and 5 constraints (for Z₅), and a host with 6 variables and 4 constraints
  (for S₃ with a right-hand side refuted by the sign).
- **TRI**: the constraints (0, 1, 2), (1, 0, 2), (2, 1, 0) on the same three variables. It is not
  linear, and it has an unsatisfiable pair of constraints (every pair for S₃, one pair for A₅), so
  s_sat = 1.
- **Möbius–Kantor**: the constraints (i, i + 1, i + 3) mod 8. It is linear and 3-regular, with
  n = m = 8.

**Methods.**
- **Span test** (Y). By Lemma 1(a), whether ev_d([N]) lies in span ev_d(A_C) is decided exactly from
  the unions of at most d disjoint lessons. At d = 1 this is the F_q cover equations.
- **dual2** (Y): an exact test at d = 2 through a reduced dual system. It agrees with exact
  brute-force computations on 10 instances (the target, and 6,000 random states), on 7 more
  instances over TRI hosts (2,800 states) and on A₄ over F₂ (300 states). It is validated in these
  18 cases, but its reduction has not been proved line by line. The A₅ results at d = 2 rest on it.
- **Forced closure** (Y): the iteration of Proposition 4(c) on sampled candidate states. A state
  forced into every degree-d zero-set invariant is a rigorous certificate, and if [N] is forced, no
  such invariant exists. Finding nothing to force on samples proves nothing.

**Results at d ≤ 2.** Each cell gives d = 1 / d = 2. "in": ev_d([N]) is in the span, so a design
exists, and there is no separator and no invariant. "not": a separator exists. "*": through dual2.
"–": not run.

| G | host | F₂ | F₃ | F₅ |
|---|---|---|---|---|
| Z₃ | K₄ | in / in | not / not (Gauss) | in / in |
| Z₅ | 5 variables | in / in | in / in | not / not (linear) |
| S₃, b sign-consistent | K₄ | in / in | in / in | in / in |
| S₃, b sign-refuted | 6 variables | not / not (sign) | in / in | – |
| A₄ | K₄ | in / in* | not / not* (A₄ → Z₃) | – |
| A₅, two right-hand sides | K₄ | in / in* | in / in* | in / in* |
| S₃ | TRI | not / not (sign) | in / not | – / in* |
| A₅ | TRI | in / not* | in / in* | in / not* |

At d = 3, Z₃ on K₄ is "in" over F₂ and "not" over F₅.

**Readings.**
- **At d ≤ 2, S3 reduces to S1 on every instance measured.** A zero-set invariant of degree ≤ 2
  exists iff one of degree 1 does. Off TRI, d = 2 adds nothing to d = 1, even for separators.
- **TRI: separators that do not close.** The degree-2 separators on TRI (S₃ over F₃, A₅ over F₂ and
  F₅) are killed by the closure. [N] is forced into Ind_2: for S₃ over F₃ after 3 forced states by
  brute force and after 4 through dual2; for A₅ over F₂ after 8 forced states in two rounds, and
  over F₅ after 4, through dual2. The S₃ separator over F₃ (25 linear and 349 quadratic terms) has a
  zero set that is not closed (319 violations in 1,306 tests). This is the strictness of §5.
- **The guard.** Two unguarded controls. With overlapping unions allowed, [N] is reached trivially.
  With additive sums mod p (full monomials, squares included), every answer equals the d = 1 answer
  (S₃ over F₃ on K₄: in; Z₃ over F₃: not; S₃ sign-refuted over F₂: not; A₅ over F₂ at d = 1: in).
  On TRI, S₃ over F₃ at d = 2 is "in" without the guard and "not" with it. So the degree-2
  separator comes from the disjointness guard, as expected, but it does not close.
- **A₅ on K₄.** At d = 1 the exact span test finds ev_1([N]) in the span (rank 717 of 729) over F₂,
  F₃, F₅. At d = 2, dual2 finds ev_2([N]) in the span over F₂, F₃, F₅ for both right-hand sides. So
  there is no zero-set invariant of degree ≤ 2 over these fields. This is validated, not proved
  line by line.
- **Z₃ over F₅ at d = 3 on K₄: a small-host artefact.** ev_3([N]) is not in the span, although it
  is at d = 1, 2. The separator found has 27 linear, 315 quadratic and 1,113 cubic terms, and its
  zero set is not closed (126 violations in 218 tests). The forced closure found nothing to force
  (3 rounds of 1,000 candidates; then 20,000 diverse candidates, of which 2,125 lie in cl_3(A_C),
  none of them unlived). So cl_3(A_C) is a candidate degree-3 invariant; this is not established.
  - Reading (V2, validated by R2 as a statement that this does not scale): Z₃ over F₅ is not
    modular, but K₄ lies outside the regime of Theorem A (profile above). Every triple of the
    instance is satisfiable and the whole system is not, so s_sat = 3: the degree 3 is the size of
    the core, not a structure of Z₃.
  - On random hosts Theorem A excludes every separator of degree ≤ c·s_exp/(2(c + 3)) = Ω(n) for Z₃
    over F₅, so the phenomenon on K₄ cannot scale.
  - Whether cl_3(A_C) is an invariant on K₄ is open, and of no asymptotic interest.
- **The Möbius–Kantor host** (V2, with Y's dual2). S₃ with a right-hand side for which only the full
  system is unsatisfiable, so s_sat = 7 (R2, by brute force over 6⁸ assignments). ev_2([N]) is in
  the span over F₃ (modular, with Hom(S₃, F₃) = 0), F₅ and F₇: no difference between modular and
  non-modular fields at d = 2. But the host is outside the regime of Theorem A:
  min|∂I| = 3, 4, 3, 2, 0 for |I| = 1, …, 5, so s_exp = 4 with c = 1/2, and the guarantee
  c·s_exp/(2(c + 3)) = 2/7 is below 1 (R2). R2 did not rerun dual2 here.

**Other checks.**
- R2: the (M1) table of §6.3, with independent code; the exhaustive search for packings covering
  the set Q of Proposition 3; the expansion profiles of K₄ and of the Möbius–Kantor host.
- V3: the flag searches and the exact computation for A₅ over F₅ (§6.5).
- B2 and R3 (§6.7; these are not tiny-host computations): the subgroup table of A₅; the test of
  Lemma 9 (B2's not discriminating, R3's independent one on 6,372,212 quadruples); the holonomy of
  the port graph on random and planted instances up to n = 30,000 (B2's scripts rerun by R3, and
  R3's independent code); R3's exhaustive classification of PI measures for Z₃, S₃, Z₆ and A₄; and
  R3's check of the level-3 counterexample of §6.7 (1,002 equations of L₃).

## 9. Reading

- **Non-modular characteristic.** For q ∤ |G|, Theorem A, a classical argument, excludes every
  zero-set invariant of degree o(n) on random hosts, for every finite group, abelian or not.
  Non-commutativity plays no role there: Z₃ over F₂ is as hard as A₅ over F₇.
- **Modular characteristic.** Here the proof of Theorem A breaks, and S3 is open. Conjecture B is
  at once:
  - **the calibrated S3 rung.** It would separate A₅ from Z₃ in the same characteristic: over F₃,
    Z₃ has a degree-1 invariant and A₅ would have none of degree o(n). With Theorem A, A₅ would have
    no good field;
  - **an apparently open proof-complexity target.** It would follow from a linear NS degree bound
    for random A₅ equations in characteristic 2, 3 or 5, or from a lower bound of level Ω(n) for
    the integer affine relaxation (equivalently, Z_(2)-, Z_(3)- and Z_(5)-solutions of that level;
    §6.7), and neither is known (§7). Both are a priori stronger than Conjecture B.
- **A no-go for one class of constructions.** In characteristic 2, 3 or 5, and over Z_(2), Z_(3),
  Z_(5), Proposition B shows that the uniform-measure argument of Theorem A, and the q′-local escape
  of Berkholz–Grohe and Lichter–Pago, do not transport to random A₅ instances (w.h.p., with one step
  sketched): pairwise-independent constraint laws are frozen at a satisfying assignment. The
  obstruction sits in the holonomy of the port graph, which has the same law on planted instances;
  it signals no invariant of low degree. This is narrow: it says nothing about correlated
  constraint laws, combinations of solutions over different rings, or designs not built from local
  measures, and it neither proves nor refutes Conjecture B.
- **Closure.** At d ≥ 2 the closure of an invariant can do more than a design (§5). This is shown
  only on a degenerate tiny host. For lower bounds the design suffices, and that is what Theorem A
  proves.
- **No barrier.** By the table of `TOPDOWN.md` §5ter, "F_q-degree > d(q − 1)" is natural and useful
  for every d < N − 1, so no barrier applies to S3. That a degree argument (Theorem A) works in the
  non-modular case is consistent with this. Proposition B is not a barrier in this sense: it is a
  no-go for one class of constructions of designs (pairwise-independent constraint laws), internal
  to the S3 question, not an obstruction of the natural-proofs or relativization type.
- **Not a circuit bound.** The degree of a polynomial is not circuit size: a polynomial of degree
  Θ(n) can have a small circuit. Nothing here is a circuit lower bound, and nothing here proves
  NP ⊄ P/poly.

## 10. Open

- **Conjecture B**: A₅ over F₂, F₃ and F₅, on random hosts.
- **(M3)** for A₅ with arbitrary tables, not conjugation-invariant; tables that depend on the
  constraint, or a gauge per variable (§6.6(a)).
- **The Z_(q) lift (the Z-affine question)**: whether random A₅ systems have Z_(2)-, Z_(3)- and
  Z_(5)-solutions of the level-k affine relaxation for k = Ω(n), equivalently integer solutions.
  This would give Conjecture B and is a priori stronger (§6.7). It is the question "does the
  integer affine relaxation, or AIP, refute random latin CSPs at level o(n)?", open to the
  knowledge of R2, B2 and R3.
- **Constructions with correlated constraint laws**: the route that Proposition B leaves open among
  constructions by local measures (§6.7). B2's suggested next steps:
  - (M3) for A₅ with A = G ∖ {e} and non-symmetric tables that depend on b, through an ansatz
    equivariant under the centraliser C_G(b), or through rank computations on the algebra
    generated by the words, in place of the flag search;
  - decorrelation through nilpotents of F_q[K] for a non-abelian subgroup K of order prime to q
    that stabilises β: D₅ for q = 3, S₃ or A₄ for q = 5. This is what Lemma 11 leaves; untested.
- **(H2) w.h.p.**: a written proof that the voltage-free subgraph P₀ of the port graph has a giant
  component, with N → ∞ internal voltage edges (§6.7; sketched, and checked numerically).
- **A review of V3's material**: the expansion in W₀-labellings and Proposition 5.
- **Product measures with one ψ_v per variable**: the coset-structure part of the no-go is now
  given by Proposition B, up to the sketched giant component; the full-support condition of §6.3
  remains.
- **The other modular pairs with Hom(G, F_q) = 0**, S₃ over F₃ and A₄ over F₂: not covered by
  Theorem A. For S₃ over F₃ the fixed-table strategy is impossible (§6.5), which says nothing about
  designs as such.
- **Invariants versus separators**: a family with deg_min(invariant) ≫ deg_min(separator); the bound
  deg + Δ(|G| − 1) is not proved (§5).
- **Single polynomials**: whether [N] ∉ Ind_d gives an invariant cut out by one polynomial of degree
  ≤ d.
- **Without expansion**: a lower bound on deg_min(separator) in terms of s_sat alone (the heuristic
  of §4).
- **K₄**: whether cl_3(A_C) is an invariant for Z₃ over F₅ (no asymptotic interest).
- **Lean** (`lean/DegreeDesign.lean`). Formalised:
  - the duality of §1.2 (a design excludes every separator and every zero-set invariant of degree
    ≤ d, and a design exists iff no separator does: `exists_design_iff`) and Lemma 1(b)
    (`exists_design_iff_covSolution`, without Möbius inversion);
  - Theorem A with each step as a lemma (peeling, closures, consistency, the design): `theoremA`,
    `theoremA_not_isSeparator`, `theoremA_not_isZeroSetInvariant`, for every field in which |G| is
    invertible, and `theoremA_zmod` for F_q with q ∤ |G|. Injective scopes and the expansion
    `Expands W c s` are explicit hypotheses; `Expands.satisfiableOn` gives s_sat ≥ s_exp;
  - Proposition 3 and the two bounds of §4 (`exists_monomial_separator`, `exists_separator_satWidth`,
    `separator_degree_bounds`). The Lean proof needs only |G| ≥ 2, not |G| ≥ 3;
  - Proposition B, steps (i), (ii) and (iv), for every finite group over every integral domain in which
    no divisor h > 1 of |G| is a unit (`pi_law_uniform`, `BaseSolution.frozen`, `frozen_int`,
    `frozen_zmod`). For A₅ over F₂, F₃, F₅ this needs step (iii), which is not formalised.

  Not formalised: random expansion (§1.4) and the Θ(n) consequences, §2, Lemma 1(a) and the converse
  of Lemma 1(c), the junta invariant, Proposition 4(a), (c)–(e), §6.1–§6.6, the rest of §6.7 (step
  (iii) of Proposition B, Lemmas 6, 8, 9(b)(c), 11, Propositions 7, 10), and the experiments.

## Credits

- **Theory:** V2. The Cov reformulation, the Nullstellensatz inclusion, Theorem A, the monomial
  separator, the closure facts, the analysis of the modular case ((M1), (M3)) and Conjecture B.
- **Refereeing:** R2. R2 validated each claim and required the corrections included here:
  - the definition of zero-set invariants by families of polynomials, and a correct proof at d = 1;
  - the one-directional relation with one-hot Nullstellensatz, and the K₄ counterexample to the
    converse of "global measure ⇒ design";
  - the constant 4 in the monomial separator, and the distinction between s_exp and s_sat;
  - the restriction of the product no-go to one ψ on hyperforests, and the correct statement about
    pairwise-independent measures;
  - the factor |A| at peeling steps with 3 private variables;
  - "(M3) is the lock of one strategy", not the only lock;
  - the status of the strictness (a degenerate host) and of the naive gap bound (not proved).

  R2 also identified the prior work behind Theorem A, sketched the expansion statement for random
  hosts, re-ran and extended the (M1) check to every right-hand side with independent code, checked
  the monomial separator and the host profiles, read the literature on lax templates, and suggested
  the integer affine route.
- **Attack on Conjecture B:** V3. The formalisation of (M3), the expansion in W₀-labellings,
  Proposition 5, and the negative computations.
- **Second attack on Conjecture B:** B2. The integer affine chain (local–global, Theorem A as a
  Sherali–Adams solution, level 3d ⇒ degree d), latin sub-squares as cosets, the port graph and
  its holonomy, Proposition B, the analysis of the Lichter–Pago and Berkholz–Grohe mechanism, the
  calibration, the convolution lemma, the holonomy computations, and the full-text reading of
  Lichter–Pago and Berkholz–Grohe (with the attribution of Lemma 4.10 to Lichter–Pago, confirmed by
  R3).
- **Refereeing of the second attack:** R3. R3 validated B2's notes line by line and required the
  corrections included in §6.7:
  - the conclusion of Proposition B (point-mass single marginals and constraint laws, not an
    indicator), with a counterexample;
  - its hypotheses: integral domains in which 60 is not invertible, the base system in place of
    level 3, and (H2) stated per q;
  - the argument for (H2) w.h.p. through the voltage-free subgraph P₀, in place of B2's sketch;
  - the removal of the claim about mixtures, and the distinction between PI laws and lifted
    solutions of the coset CSP;
  - the scope as a class of constructions, with the list of what is not excluded;
  - "level 3d ⇒ degree d" as an implication without loss, not an equivalence;
  - the definition of the coset CSP, and the tag [heuristic] for the three layers;
  - the remark that B2's test of Lemma 9 is not discriminating, and the corrected holonomy
    proportions;
  - the attribution of the case b_j ∈ A₄ to Theorem A for A₄, not to Berkholz–Grohe's Corollary
    4.9.

  R3 also gave the short proof of Lemma 9, proved the exact uniformity of the constraint laws of
  Theorem A for c > 3/5 and the link with Chan–Ng–Peng's τ-neutrality, ran the independent test of
  Lemma 9, the exhaustive classification of PI measures on small groups and independent holonomy
  code, and read Chan–Ng–Peng (§1, §4).
- **Experiments:** Y. The exact span tests, dual2, the forced closure, the unguarded controls and
  the tiny-host instances.

## Changelog

- 2026-12-10: first version. The Cov reformulation, the Nullstellensatz inclusion, Theorem A
  (classical in substance), the upper bounds, the closure facts, Conjecture B with V2's strategy and
  V3's attack, the literature, and a summary of Y's, R2's and V3's computations.
- 2026-12-10: §6.7 added: B2's second attack on Conjecture B, refereed by R3. The integer affine
  chain (route (b) of §6.6, now validated, with degree ⌊k/3⌋), Theorem A as a Sherali–Adams
  solution, latin sub-squares as cosets, the port graph and the coset CSP, Proposition B (a no-go
  for pairwise-independent constructions, in R3's corrected form, with its scope), the
  Lichter–Pago and Berkholz–Grohe mechanism, the calibration and the convolution lemma. Header,
  tags, §0, §6.2, §6.3, §6.6, §7 (Chan–Ng–Peng, Lichter–Pago, Berkholz–Grohe), §8, §9, §10 and the
  credits updated.
- 2026-12-10: the deterministic core in Lean (`lean/DegreeDesign.lean`): the design duality, Lemma
  1(b), Theorem A over every field in which |G| is invertible, Proposition 3 and the bounds of §4,
  and steps (i), (ii), (iv) of Proposition B. Header, tags and §10 updated.

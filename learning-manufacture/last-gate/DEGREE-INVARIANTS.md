# Degree-d zero-set invariants of an instance curriculum (rung S3)

**Status: the reformulations, the Nullstellensatz inclusion, Theorem A, the upper bound and the
closure facts are [paper, refereed by a second collaborator]. Theorem A is classical in substance.
The modular case, which contains A₅ over F₂, F₃ and F₅, is open (Conjecture B). V3's reduction of
Conjecture B to a nilpotence condition is [paper, not refereed]. Nothing here is in Lean.** Written
up on 2026-12-10. The theory is collaborator V2's. Referee R2 checked every claim independently,
re-ran the check of the holed marginals with independent code, and required the corrections that
are included below. V3 attacked Conjecture B. Y ran the exact computations on tiny hosts. This file
is rung S3 of the ladder of restricted invariant classes in `TOPDOWN.md` §5ter. S1 is subspace
invariants (`lean/LinearInvariant.lean`), S2 is functions of r linear forms
(`LINEAR-INVARIANTS.md`), and S3 is zero sets of polynomials of degree ≤ d.

Tags, as in `LINEAR-INVARIANTS.md`:
- **[paper, refereed]**: proved on paper by V2 and checked step by step by R2, with R2's
  corrections included.
- **[paper, not refereed]**: proved on paper by V3, or noted at write-up, and not checked by a
  second collaborator.
- **[paper, sketch]**: the argument is written down but not in full.
- **[checked]**: an exact or numerical computation run with the scripts of the working notes. Those
  scripts are not in the repository. **[checked, tiny host]**: on a host with at most 8
  constraints, outside the regime of every theorem below.
- **[recalled]**: a published statement recalled, or read in an abstract or HTML version only, and
  not re-checked.
- **[open]**, **[conjecture]**: not proved.
- **[Lean]**: nothing in this file is in Lean.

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
- **Literature.** The known "PC over every field" lower bounds for random CSPs assume lax
  templates, and a latin relation is never lax. No linear NS or PC degree bound for random A₅
  equations in characteristic 2, 3 or 5 is known to us. [recalled]
- **Reading.** Conjecture B is at once the calibrated S3 rung and an apparently open
  proof-complexity target. No barrier applies to S3.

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
coordinates of R_b fix the third. (The names Theorem A and Conjecture B follow the working notes.
This Theorem A is unrelated to the Theorem A of `TOPDOWN.md` §1.5.)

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
  quotient CSP. This should fail w.h.p. for random b, but the argument is not written [open].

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
- **(b) The integer affine relaxation** [paper, R2's suggestion; not checked]. An integer solution
  of the level-k affine system (Sherali–Adams of level k without positivity, over Z; affine
  k-consistency, BA^k in the sense of Berkholz–Grohe and Lichter–Pago [recalled]) reduces mod q to a
  degree-k NS pseudo-expectation of the one-hot encoding over F_q, for every q at once. By
  Proposition 2(c), in its valid direction, this gives a design of degree ⌊k/3⌋ − O(1) over every
  F_q. So Conjecture B would follow from a lower bound of level Ω(n) for the integer affine
  relaxation on random A₅ systems. This is a natural question in the setting of Chan–Ng and
  Lichter–Pago, open to R2's knowledge for latin templates.
- **(c) Non-product constructions** [open]: global measures as in Proposition 2(b), or designs not
  built from a measure at all.

## 7. Literature [recalled]

R2 read abstracts and HTML versions only; V2's items are recalled. To the best of the collaborators'
knowledge:
- **Real SoS and Sherali–Adams.** R_b carries a pairwise-uniform law (it is latin), so SoS needs
  degree Ω(n) on random instances (Benabbas–Georgiou–Magen–Tulsiani; Kothari–Mori–O'Donnell–Witmer
  2017). This is characteristic 0 only; Z₃ shows that it says nothing in a characteristic q with
  q | |G|.
- **PC over every field for random CSPs.** Conneryd–de Rezende–Nordström–Pang–Risse (FOCS 2023;
  3-colouring of random graphs), Chan–Ng (STOC 2025) and Conneryd–Ghannane–Pang (SODA 2026: PC
  degree Ω(n) over every field for random CSPs whose templates are "lax and null-constraining").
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
- **Lichter–Pago** (ICALP 2025): limits of affine relaxations over Z (BA^k, affine k-consistency).
  A neighbouring object (signed local measures) and a different question.
- **No linear NS or PC degree bound is known to us for random equations over A₅, or over any
  non-abelian group, in a characteristic dividing |G|** (a quick, non-exhaustive search). Conjecture
  B is weaker than such a bound (Proposition 2), and appears to be new and open.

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
    for random A₅ equations in characteristic 2, 3 or 5, or from a linear lower bound for the
    integer affine relaxation, and neither is known (§7).
- **Closure.** At d ≥ 2 the closure of an invariant can do more than a design (§5). This is shown
  only on a degenerate tiny host. For lower bounds the design suffices, and that is what Theorem A
  proves.
- **No barrier.** By the table of `TOPDOWN.md` §5ter, "F_q-degree > d(q − 1)" is natural and useful
  for every d < N − 1, so no barrier applies to S3. That a degree argument (Theorem A) works in the
  non-modular case is consistent with this.
- **Not a circuit bound.** The degree of a polynomial is not circuit size: a polynomial of degree
  Θ(n) can have a small circuit. Nothing here is a circuit lower bound, and nothing here proves
  NP ⊄ P/poly.

## 10. Open

- **Conjecture B**: A₅ over F₂, F₃ and F₅, on random hosts.
- **(M3)** for A₅ with arbitrary tables, not conjugation-invariant; tables that depend on the
  constraint, or a gauge per variable (§6.6(a)).
- **The integer affine relaxation**: a lower bound of level Ω(n) on random A₅ systems, which would
  give Conjecture B (§6.6(b)).
- **A review of V3's material**: the expansion in W₀-labellings and Proposition 5.
- **Product measures with one ψ_v per variable**: the quotient-CSP argument for the no-go (§6.3).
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
- **Lean**: nothing is formalised. C_b, Lemma 1, Theorem A and the closure facts are candidates.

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
- **Experiments:** Y. The exact span tests, dual2, the forced closure, the unguarded controls and
  the tiny-host instances.

## Changelog

- 2026-12-10: first version. The Cov reformulation, the Nullstellensatz inclusion, Theorem A
  (classical in substance), the upper bounds, the closure facts, Conjecture B with V2's strategy and
  V3's attack, the literature, and a summary of Y's, R2's and V3's computations.

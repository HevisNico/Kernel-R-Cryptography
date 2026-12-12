# Kernel-R — increment 23: exact paired counting, quadratic-word elimination, and the obstruction to frozen-value exchange

11 December 2026. **Research note for arbitration. No general polynomial-time public inverter and no resolution of P versus NP.** The previous release-and-merge operation required a small peeling seed set or retained controls. This increment replaces the entire degree-two completion problem by an exact deterministic polynomial-time counting and reconstruction algorithm. It works for arbitrary targets, arbitrary degree-two components and arbitrary pinned edge values, not just the barbell skeleton. It also gives exact conditional sampling and a polynomial-delay enumeration procedure. These are useful public-only operations, but the tested greedy and frozen-value exchange rules do not reach full consensus. We do not infer a general progression theorem from the new counting oracle.

## 0. Setting and scope

Let G be a fixed finite group of order q; in the experiments and the quantitative controls, G=SL2(F4)≅A5 and q=60. Continue the paired-occurrence network of increment 21: the m public lines are vertices of a cubic multigraph D, its 2n edges are the two occurrence pairs at each of the n original vertices, and an edge letter occurs once in each of its two incident line products. The equality between the two edge letters belonging to the same original vertex is the remaining full-consensus condition. We use the definitions and explicit counterexample of increment 22. In particular, the latter permits old synchronized *values* to change; preserving an old equality is not the same as freezing its current letter.

The main exact counting result below is deterministic and does not use any random-host expansion, bounded fibre, typicality, or a known witness. When we invoke the bounded full-fibre theorem, it is the separate assumption of [HOST-MAP, merged PR #56, §3.7](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md#L2608-L2624), already used in increments 12 and 18–22. This note does not re-audit those asymptotic host estimates. The degree-two elimination is derived here explicitly; no bibliographic originality claim is made for quadratic-word normal forms or the counting algorithm.

We use a pin to mean a specified actual group value for an edge variable. Pinning both copies of v to the same g imposes their equality *and* their value. We cannot simply contract an arbitrary set of equalities without choosing values: the resulting variables may have four occurrences and the quadratic-word theorem no longer applies. This distinction is the main remaining difficulty.

## 1. Eliminate a spanning forest, not a set of guessed control letters

**Theorem 1 (exact degree-two completion).** Given a paired network, arbitrary public targets and any collection of pinned edge values, its number of compatible paired assignments can be computed exactly in deterministic polynomial time. One compatible assignment can be produced in polynomial time whenever the count is positive. The result holds for every fixed finite group and does not require the two-odd-cycle condition of increment 21.

Proof, first stage. Substitute pinned edge values as constants, retaining every line equation, even one whose letters are all pinned. Form the graph of the remaining free edges, keeping all line vertices. In each connected component choose a spanning tree and a root. Write each line equation as an ordered word equal to e by appending its inverse target. Eliminate tree edges in leaf-to-root order. If a child aggregate equation is

    L x^s R = e,   s in {+1,-1},

and x is its parent tree edge, solve uniquely

    x^s = L^-1 R^-1.

Substitute into the occurrence of x (or x^-1) in the parent aggregate equation, record the expression for reconstruction, and discard the child equation. Every tree edge has exactly one occurrence in the child aggregate and one in the parent at the moment it is eliminated: its original endpoints are on opposite sides of the contracted tree cut. Every non-tree free edge retains exactly two occurrences, possibly with different signs. No variable is duplicated by substitution. The total length of the active words never increases; inversion only reverses order and signs. At most a polynomial amount of expression data is recorded (quadratic length is sufficient).

After contracting the tree, the component is described by one equation w=e in its r=a-b+1 free non-tree edge variables, where a,b are the free edge and line counts in that component. Every such variable occurs exactly twice, in either sign. Constants may occur arbitrarily between the variables. If r=0, simply evaluate the remaining constant word. Each assignment of non-tree variables satisfying this equation gives exactly one assignment of the tree edges by reverse substitution. Thus it preserves the count, not just existence. Different connected components are independent after pin substitution; multiply their counts. It remains to give a polynomial exact algorithm for a single quadratic word. ∎ (continued in §2).

This works on disconnected graphs, trees, parallel-edge cycles, even cycles, and arbitrary fixed orderings. The graph of paired variables in this setting has no loops since each original line uses distinct original vertices. The same proof works with arbitrary line words provided each unpinned variable occurs exactly twice in total and the tree-edge occurrence is solvable by group multiplication and inversion; only the stated paired setting is needed here.

## 2. Quadratic words: extract squares, commutators and nested conjugations

Let a word contain group constants and variables, each variable occurring exactly twice with exponent +1 or -1. We need the number of assignments giving each possible product g∈G, not merely the identity product. All changes of variable below preserve this entire product distribution. Write [u,v]=uvu^-1v^-1. For a word A, use A^-1 to denote the reversed word with inverted tokens.

### 2.1. Same-sign extraction

If a variable occurs with the same sign at both positions, write the word as

    C X A X B,   X=x^s,

where C,A,B contain neither occurrence of x. Set u=C X A C^-1. Direct multiplication gives

    C X A X B = u² · C A^-1 B.                    (1)

For fixed values of all other variables, the change x↔u is bijective, with X=C^-1 u C A^-1. The residual word C A^-1 B has one fewer variable and every remaining variable still occurs exactly twice. Record the change of variables, extract the independent square factor u², and continue on the residual word. No assumption of commutation was used.

### 2.2. Interlaced opposite-sign extraction

Once no same-sign pair remains, if two pairs interlace, write the word as

    C X A Y B X^-1 D Y^-1 F,

where X=x^s, Y=y^t and C,A,B,D,F contain neither x nor y. Put

    u=X A,  v=Y B A,  K=D B A,  H=C K,
    U=H K^-1 u H^-1,   V=H v H^-1.

Then

    C X A Y B X^-1 D Y^-1 F
      = C u v u^-1 K v^-1 F
      = C K [K^-1 u,v] F
      = [U,V] · C D B A F.                         (2)

Given the remaining variables, (X,Y)↔(U,V) is bijective. Its inverse is

    X=K H^-1 U H A^-1,
    Y=H^-1 V H A^-1 B^-1.

Extract the independent commutator and continue on the residual word C D B A F. The other occurrences are neither lost nor duplicated. Two variables have been removed. The same-sign extraction in (1) can change other variables' signs; test again after each extraction, rather than assuming one global orientation in advance.

### 2.3. Noncrossing opposite-sign remainder

If neither extraction applies, every pair has opposite signs and the pairs are noncrossing in the linear word. Their intervals are nested or disjoint. Parse the word as a concatenation of constants and conjugations x^s A x^-s, with independent variables in disjoint subwords. An iterative stack suffices. For each subword compute a table of q nonnegative integer counts indexed by its attainable product. A constant has count one at its value, zero elsewhere. For independent product factors use convolution in the group. For a conjugation use

    count_out(g) = sum_(a in G) count_A(a) · |{x in G : x a x^-1=g}|.

The sign s does not change these multiplicities, since x↦x^-1 is bijective. This exactly counts the original assignments. For reconstruction record one choice at each positive table entry.

### 2.4. Counting and witness recovery

The square distribution counts |{u:u²=g}|; the commutator distribution counts |{(u,v):[u,v]=g}|. Both are fixed tables of size q, computed once. The extracted factors in (1)–(2) are independent new variables, because each extraction is bijective for fixed remaining variables. Thus combine their tables with the noncrossing remainder by group convolution. For fixed q a convolution uses at most q² integer products/additions. The word length decreases at every extraction; searching same-sign and interlaced pairs, reordering word segments, constructing the nested-product table and convolving the factors all have polynomial cost. Counts are at most q^r and have O(r log q) bits. For a positive entry choose compatible factor values and reconstruct variables by reversing (1)–(2), then reverse the graph contractions from §1. Every returned assignment can be checked in the original line equations. This completes the proof of Theorem 1. ∎

This gives a polynomial-time exact counting algorithm for this degree-two network, not for the degree-four full-consensus network. It uses no nonlinear master oracle, no fixed barbell, no enumeration of 60^(linear number of controls), and no assumed existence of a short peeling plan from a small number of guesses.

## 3. Exact conditional resampling and a stronger release operation

**Corollary 2 (sampling and enumeration).** Under any consistent fixed pins, exact uniform sampling of paired assignments is possible in randomized expected polynomial time. All assignments can also be enumerated with polynomial delay, and in polynomial total time whenever their count is polynomially bounded.

Proof. For the next free edge, compute the count under each of its q possible values using Theorem 1. Their sum is the current count. Draw a value with probability equal to its count divided by this sum, using exact integer sampling, and continue. The probabilities telescope to the inverse of the initial count for every complete assignment. Integer bit lengths are linear in the network size; rejection sampling of an integer below the count takes an expected constant number of trials. Alternatively visit only positive-count children in a deterministic depth-first tree. Depth is the number of free edges, q is fixed, and each count call is polynomial. When a branch has count one, reconstruct its unique completion directly. These give polynomial delay and the asserted total cost. ∎

One additional equality between two free edges can be imposed by summing q pinned-count queries over their common value. More generally, for r additional specified equality pairs, enumerate the q^r assignments to their common values and run the exact degree-two solver. In particular this is polynomial for r=O(log n), even if the free network has no short peeling plan. Existing pins may be released, not merely changed on the old skeleton.

**Corollary 3 (bounded frozen-value exchange).** Given a paired model z with p synchronized original vertices, choose at most a of those vertices to release, freeze the actual values of the retained synchronized vertices, and ask to synchronize a+1 additional vertices. Each chosen release set and target set is exactly testable by enumerating the q^(a+1) common values at the new vertices and applying Theorem 1. Trying every release/target choice costs at most n^(2a+1+O(1)) q^(a+1), polynomial for fixed a. This does not require retaining independent barbell controls. If the count with only the retained old pins is already small, Corollary 2 can instead enumerate all its paired completions and maximize the score without choosing new target sets. Both methods return an actual paired endpoint, if one is found. They are complete for their stated frozen-value neighbourhood (and for the latter method when no count cap interrupts enumeration).

This is strictly a different neighbourhood from the release-and-merge operation of increment 22. There, an old equality can be retained while its common value changes; here, every retained vertex is frozen at its actual old value. The algorithm therefore has a smaller set of possible endpoints but a stronger, unconditional polynomial completion subroutine. It does not give a polynomial algorithm for free-valued degree-four variables. An equality-constrained count for an arbitrary set P with common values not specified would require summing the pinned counts over g∈G^P; that sum is not supplied by Theorem 1 in polynomial time. This is exactly the global coupling that remains.

## 4. Why the paired counting oracle can be almost uninformative

### 4.1. Exact A5 finite distributions

The checker enumerates all 60 squares and all 3600 ordered commutators. The square image contains 45 elements: the identity has 16 square roots, and each of the 44 odd-order nonidentity elements has one. The commutator multiplicities, expressed by element order, are

| order | number of elements | multiplicity |
|---:|---:|---:|
| 1 | 1 | 300 |
| 2 | 15 | 32 |
| 3 | 20 | 63 |
| 5 | 24 | 65 |

Every group element is a commutator. Moreover the convolution of the square-count table with itself equals the commutator-count table *element by element*, not only in the histogram. This is verified by an exhaustive finite group table computation. It is not necessary to use any representation-theoretic formula for the result.

**Corollary 4 (universal component completion).** If the structural reduction of a component's quadratic word extracts at least one commutator, or at least two square factors, every group product is attainable for every choice of its constants. Indeed one such independent factor, or the product of two independent squares, has full support. Choose all remaining variables arbitrarily and use the full-support factor(s) to obtain the target product. Reverse substitution constructs a completion. Consequently a pinned count in this structural regime cannot reject any candidate values at the pins. This extends the two-odd-cycle sufficiency in increment 21; it is not asserted that every quadratic word has such a factorization with at least one full-support factor.

### 4.2. Flattening of exact counts

Let U be uniform on G and μ the distribution of a uniformly random commutator. The above finite table gives μ(g)≥32/3600 for every g, hence

    μ=(8/15) U + (7/15) ν

for a probability distribution ν. Uniformity absorbs convolution on either side. The distribution of two independent squares is μ as well. If the quadratic-word reduction extracts h commutators and k squares, let t=h+floor(k/2). The remaining distribution is arbitrary, but it is independent of the extracted factors. Thus the product distribution has a uniform component of mass at least 1-(7/15)^t. In particular, with r free non-tree variables,

    |count(g)/q^r - 1/q| ≤ (7/15)^t.               (3)

A sharper one-sided bound is count(g)/q^r≥[1-(7/15)^t]/q. Extracted factor counts h,k and r can be obtained from the occurrence pattern alone: normalizing adjacent constants does not change the order or signs of variable occurrences, and the reduction can choose its pairs by that structural order. Consequently the bound holds simultaneously over arbitrary choices of the constants for the same pattern.

For many extracted factors the completion count is almost independent of the pinned letters in relative terms. This is a deterministic statement about the relaxation and its factorization; we do **not** prove here that every typical random host, pairing and pin mask has linearly many such factors. Nor does a small relative bias imply that the exact integer counts contain no computationally useful information: the exact deviations are still available at polynomial bit complexity. Equation (3) is not a time lower bound or an impossibility result for extracting information from their signs, arithmetic, joint changes, or correlations. Its role is to explain why simply sampling or maximizing this broad relaxed count is not a justified extraction algorithm.

The old counting gap also remains: on a host/pairing with the certified barbell of increment 21, there are at least 60^(2n/3−1) paired assignments for every target. If the full synchronized fibre is bounded by K, a uniform paired sample is fully synchronized with probability at most K/60^(2n/3−1). The sampler in Corollary 2 is exact but is not a uniform sampler from true full witnesses.

## 5. Executed finite controls and the failure of greedy freezing

All arithmetic is exact on the group table (counts are arbitrary-precision integers). The input control from increment 22 uses the nine-variable, twelve-line host and its paired slots, targets and starting model. The same group indexing is used throughout. The known synchronized word is used only for the independent correctness controls and for the deliberately true-pin chain below. The greedy score and counted-exchange routines do not use that word.

### 5.1. Independent exact tests of the new oracle

`Kernel-R-increment-23-quadratic-word-check.py` executes 66 independently exhaustively enumerated quadratic words with 0–3 variables, random signs, variable orderings and group constants, checking the entire 60-valued count distribution and every reconstructed representative. It also executes 12 independent exhaustive three-edge network controls with two ordered product equations, comparing exact counts with enumeration of 60³ assignments. All tests agree. The finite convolution identity and multiplicities of §4 are also checked in this script.

For the explicit increment 22 target, the empty-pin paired count is exactly

    46,644,609,375.

An independently enumerated two-letter peeling set {0,1} for the original fully synchronized host checks all 3600 possibilities and finds exactly one witness, [0,27,16,56,47,43,0,15,54]. This uniqueness is a finite exhaustive control, not a new random-host guarantee. Pinning the first i original vertices to the values of this true word gives the following sequence of paired counts, for i=0,...,9:

    46644609375, 12909375, 3775, 4, 1, 1, 1, 1, 1, 1.

The four true pins make the paired completion unique on this particular instance, so exact degree-two counting and reconstruction would recover everything from those four values. No procedure for obtaining those pins from the public targets is assumed.

In contrast, choose the next original vertex in index order and evaluate all 60 candidate common values, using the exact conditional counts. Maximizing the positive count (breaking ties by the larger group index) pins vertices 0,1,2 at values 38,40,44, with respective counts 13,490,625; 7,620; 5. There is then no compatible paired model synchronizing vertex 3 while retaining those pins. Minimizing the positive count (ties by smaller index) also blocks after three pins. These are exact negative verdicts for the fixed pins on a planted YES target, not a rejection of the original instance. Merely having exact counts of the relaxed space does not supply an optimal sequence of synchronized values.

### 5.2. Marginals from public data alone

`Kernel-R-increment-23-pinned-marginals-check.py` generates four independently sampled simple regular hosts and uniform planted words at each of n=9,30,60,120. On each host choose a random pairing and two random original vertices. For each vertex compute the exact count under each of its 60 common-letter pins, with no other pin. Normalize these 60 counts by their sum and score whether the true letter attains the largest count, giving fractional credit 1/(number of maximizers) in a tie. This is a test of a particular proposed public predictor, not of all uses of the count oracle. All counts are stored as decimal integers. The following deviations are calculated from the exact integer ratios; displayed decimals are rounded.

| n | marginals tested | largest relative deviation from 1/60 | average tie-adjusted top accuracy |
|---:|---:|---:|---:|
| 9 | 8 | 0.135699 | 0.005682 |
| 30 | 8 | 4.5151e-8 | 0.005682 |
| 60 | 8 | 4.2196e-18 | 0.011111 |
| 120 | 8 | 2.1373e-36 | 0.005000 |

Two of the eight n=60 score vectors were exactly constant; the other 30 were not. Uniform random choice has expected accuracy 1/60≈0.016667. These small, paired samples provide no evidence that maximizing the counts is an effective predictor; they are not a statistical lower bound. The numerical flattening is compatible with (3), but the experiment does not independently establish a random-host theorem on factor counts. No floating-point rounding is used when ranking the integer scores. The raw JSON preserves all 32 score vectors and true-letter indices, so alternative scoring rules can be tested without inventing data.

### 5.3. Exact frozen-value exchange obstruction

On the starting model of increment 22, the five synchronized vertices are 0,1,2,4,8. All five of their common letters differ from the unique true witness. The exact paired count with these five actual values pinned is one. Try releasing zero or one old synchronized vertex and imposing respectively one or two new equalities, enumerating all their common values and preserving the actual values of every retained old vertex. All 108,240 count calls give zero. This includes every choice of new target vertices and all 60 or 60² common values, and permits arbitrary changes of every other edge letter. Thus no improvement of this frozen-value type exists, even with exact global degree-two completion and no restriction on control edges or involution paths.

The independent `Kernel-R-increment-23-counted-exchange-check.py` extends the release budget to two by using Corollary 2 to enumerate the *entire* paired space conditioned on each retained pin set. There are 16 choices of released sets of size 0,1,2. Their positive counts total 576 (with overlaps between choices), the largest individual count is 315, and the count cap 1000 is never reached. All 576 returned assignments are checked; none has more than five synchronized original vertices. This uses 9,112 exact count/reconstruction calls, including the initial count for each retained set. It is an exhaustive negative result for arbitrary endpoints retaining all but at most two of the five *values*, not just endpoints reachable by a particular number of physical moves. It does not contradict increment 22's successful release-and-merge: that operation changes retained common values.

A simple general accounting constraint clarifies this distinction. On a unique-witness input, suppose the initial state has p synchronized vertices, w of whose actual values disagree with the witness. If every accepted macro strictly increases the consensus score, freezes all but at most a previously synchronized values, and makes at most n-p successful macros, then necessarily w≤a(n-p) if it reaches the witness. Every initially wrong frozen value must be released or changed in at least one successful macro. For the explicit model, w=p=5,n=9, so a=1 fails this necessary condition even without the stronger exhaustive test. It is not a lower bound for moves that change values while preserving equalities or permit a temporary decline in score. The earlier finite obstruction shows that even a=2 does not provide a one-step escape on this model.

## 6. Consequence for the original goal

The degree-two part of the paired problem is now solved exactly, including counting and sampling, without the small-seed obstacle. This is a genuinely stronger subroutine than the old initializer or linear flow search. It permits arbitrary global reassignment of the free paired edges while preserving selected fixed values. Nevertheless, summing over the unknown common values at merged degree-four variables is still the nonlinear problem. The explicit example and exact marginal controls rule out an uncomplicated greedy freezing argument; the count-flattening estimate explains a structural loss of discrimination, not a general hardness theorem.

A potential further constructive target is to use the exact count formulas with the common values left symbolic, retaining or changing equalities *without freezing their letters*. Such formulas can be evaluated at any supplied common-value vector in polynomial time; no polynomial algorithm for summing or optimizing them over all those vectors is proved. Similarly, exact conditional resampling offers a well-defined operation for a nonmonotone global search, but no mixing-time or hitting-time bound is known here. A polynomial sequence of oracle calls is insufficient unless the remaining choice of common values is itself handled efficiently.

We have not obtained the uniform progression theorem or the polynomial public-only inverter. The constructed-host NP-complete case and the random-host problem remain distinct. No P=NP, P≠NP, NP⊄P/poly statement follows, no new Lean compilation, no GitHub commit, no independent re-audit of earlier asymptotic host results and no external novelty claim.

## Reproduction

All three scripts and their actual result JSON files are included in the bundle, along with the required increment 20/21 Python dependencies and the explicit increment 22 control JSON. Requires Python 3 and NumPy (the shared group table implementation uses NumPy; the new counting and word transformations use exact integer operations). Run from the extracted directory:

    python3 Kernel-R-increment-23-quadratic-word-check.py
    python3 Kernel-R-increment-23-pinned-marginals-check.py
    python3 Kernel-R-increment-23-counted-exchange-check.py

All three were executed. The count oracle, finite group tables, 66 word distributions, 12 small graph counts, unique-witness control, greedy obstruction, complete one-release and counted two-release tests, and 32 marginal computations are actual finite controls. The general polynomial algorithms, uniform sampling claim, and the flattening bound are justified separately by the paper proofs; no claim that the finite sample demonstrates a polynomial full-consensus algorithm is made.

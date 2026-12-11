# Kernel-R — increment 12: arbitrary backgrounds, the quotient of completions, and the limit of localized projections

11 December 2026. **Note for review; P versus NP remains open.** This note addresses Nicolas's proposed macroscopic encoding lemma: fix all outputs except those in a set S of size o(m) and seek 2^{Ω(|S|)} witnesses at pairwise distances greater than κn. This lemma is incompatible with the joint count in §3.7. We also obtain a decomposition into a constant number of exterior branches and an NC¹ decoder for every fixed background, even an atypical one without a closed region. None of these new deductions assumes a typical planted witness.

## 0. References, assumptions, and quantifiers

We use [HOST-MAP.md at commit 62b52ae of PR #56](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md#L2608-L2624), §3.7, “Exact decoding in a Hamming ball,” and the parallel peeling from increment 11. The repository gives the joint count; we do not repeat the review of its probabilistic argument here. The deductions below are deterministic under its explicit assumptions.

H is simple, 3-uniform, 4-regular, and ordered; G=A5, q=|G|=60, m=4n/3. For T⊆V, N(T) denotes the rows incident to T, and ∂₁T those meeting exactly one vertex of T. We distinguish Hamming distance on hidden letters from Hamming distance on public rows, writing d for both with the domain specified.

- (E) For every T of size ≤κ₀n, |N(T)|≥11|T|/4, hence |∂₁T|≥3|T|/2.
- (J) There are constants δ>0, ρ=κ₀/4, K independent of n such that, for **every** center y₀∈G^m, every family of witnesses at pairwise distances >ρn whose images belong to B(y₀,δn) has at most K members. This is the “Joint count” of §3.7, which gives a doubly exponential constant. The property holds simultaneously for all centers, including adversarial centers outside the image.

Both properties are reported to hold w.h.p. in the same host model used in the repository; we take their intersection. The constants are asymptotic and impractical. Fix S⊆[m], s=|S|≤min(δ,κ₀/2)n. For the closure proof, assume κ₀n≥4; this does not affect the asymptotic conclusion. Fix any background y°∈G^{[m]\S}, with no assumption about its origin. Define

    Z(S,y°)={z∈G^n : F_H(z)|_{[m]\S}=y°}.

The corresponding public subcube is C(S,y°)={y∈G^m : y|_{[m]\S}=y°}. It is contained in the ball of radius s around any extension y₀ of y°. Both S and y° may be chosen after H. For nonuniform circuits, H,S,y° are fixed before y|_S is read; this is essential.

## 1. Answer to the proposed encoding lemma

**Corollary 1 (immediate from J).** Every family of witnesses in Z(S,y°) at pairwise distances >ρn has cardinality ≤K. In particular, with κ₀ from (E), the claim of 2^{Ω(s)} witnesses at pairwise distances >κ₀n is false for s→∞, s=o(n). The same argument applies if the requested separation threshold is at least ρn. A smaller positive threshold requires a version of the joint count parameterized by that threshold; we do not silently change its constants.

Proof. All images are at distance ≤s≤δn from y₀; apply (J). ∎

This does not bound the total number of witnesses in Z(S,y°), which may be exponential in s owing to small changes. Nor does it bound the number of distinct possible atypical backgrounds. We do not use the exceptional mass of §3.8. Identity backgrounds and backgrounds with collisions are treated alike.

## 2. Geometric closure of S, independent of the witnesses

**Lemma 2.** From H,S alone one can compute a set C of variables and a set M of rows such that

    M=S∪N(C),     |C|≤4s/3,     |M|≤s+2|C|≤11s/3,

and every vertex outside C is incident to at most one row in M.

Proof. Initialize C=∅, M=S. As long as some vertex v outside C is incident to at least two rows in M, add v to C and all its rows to M. Each addition marks at most two new rows. Thus at every step M=S∪N(C) and |N(C)|≤|M|≤s+2|C|. As long as |C|≤κ₀n, (E) gives 11|C|/4≤s+2|C|, hence |C|≤4s/3. The process cannot leave the range of (E): at a step where |C|=⌊κ₀n⌋, the bound |C|≤4s/3≤2κ₀n/3 would be a contradiction for κ₀n≥4 (including the boundary case κ₀n=4). Since vertices are added one at a time, the bound holds at termination. The stopping condition gives the last property. ∎

A counter per vertex and a queue of vertices with two marked rows suffice, using O(n+m) operations. Marks are chosen independently of any error or witness. A deterministic choice rule (e.g., index order) makes the closure reproducible.

## 3. Exact quotient: a constant number of exterior configurations

**Theorem 3.** Under (E),(J), for every S,y° as above, the witnesses of Z(S,y°) have at most K distinct restrictions to V\C. If two restrictions differ, they differ on more than κ₀n coordinates. If the restrictions are equal, the two witnesses differ on at most min(|C|,2s/3) coordinates.

Proof. For z,z'∈Z(S,y°), set D={v∉C : z_v≠z'_v}. Suppose 0<|D|≤κ₀n. A row in ∂₁D\M does not meet C (N(C)⊆M), contains exactly one disagreement between the witnesses, and lies outside S (S⊆M). By the Latin property, its products must differ, contradicting the common background. Hence ∂₁D⊆M. But each v∈D meets at most one row of M, so |∂₁D|≤|D|, contradicting |∂₁D|≥3|D|/2. Consequently D=∅ or |D|>κ₀n.

Choose one representative in Z(S,y°) for each distinct exterior restriction. The representatives are at pairwise distances >κ₀n≥ρn, and their images lie in the ball of §0; (J) bounds their number by K. For a common restriction, the total distance between two witnesses is at most |C|≤4s/3≤κ₀n. Their products differ on at most s rows. Every row that meets the full disagreement set exactly once changes its product, so (E) gives s≥3d(z,z')/2. ∎

In particular, Z(S,y°) is the disjoint union of at most K exterior branches, each of diameter ≤2s/3, and the branches are separated by >κ₀n even on restriction to V\C. This gives more information about the structure than a fiber bound alone. The region C depends only on S, independently of y°, and S need not be a closed region. There is no assumption on holonomy, that the background is the identity, or that W is typical.

Each branch contains at most 60^{|C|} witnesses and at most 60^s, because for a complete public word y and a fixed exterior restriction, the peeling below gives at most one witness. Hence |Z(S,y°)|≤K·60^{min(s,|C|)}. This total bound allows exponential growth in s at small distances; the number of widely separated branches in the quotient is constant.

## 4. Decoder for an arbitrary fixed background, of size O(K(s+1))

**Theorem 4 (nonuniform).** Fix H,S,y° satisfying the preceding assumptions. Restricted to C(S,y°), membership in Im F_H has a fan-in-two Boolean circuit of size O(K(s+1)) and depth O(log(s+2)+log(K+1)). The same holds for Im F_H\E_H, where E_H consists of the words having a witness in a proper subgroup. The circuit can also compute the interior letters of a compatible witness or, on the promise of a unique completion of one row of S, the erased letter. The constants depend on G and K, not on n. If the entire witness of n letters must be written, also count its n outputs and the exterior constants.

Proof. If no witness is compatible with the background, take the constant 0 circuit. Otherwise, hardwire the k≤K exterior restrictions from §3. These are nonuniform constants; **no polynomial-time algorithm for finding them is claimed**.

For each restriction, take C as the initial set of unknown variables. At any round with D⊆C remaining, |∂₁D|≥3|D|/2, and each variable has four rows. At least 3|D|/8 variables can be computed simultaneously by an equation containing exactly one unknown. Solving for a variable uses constant-size, constant-depth group operations. Choose the determining rows and schedule from H,C alone: the number of rounds is O(log(|C|+1)), and each variable is computed once. All right-hand sides used are either inputs y_j for j∈S or background constants. No new closure depending on those inputs is computed.

Then check the rows of M=S∪N(C) and take a balanced OR over the k results. The other rows are satisfied by construction: they lie outside S, do not meet C, and the exterior letters come from a restriction actually compatible with the background. The number of rows checked is O(s+1), as is the number of peeling operations. If a solution exists on a branch, all its interior blocks are forced by induction on the schedule. Conversely, successful verification gives a genuine witness. This proves correctness and the size bound.

For E_H, precompute for each restriction and each maximal subgroup P whether every letter outside C belongs to P. Only the letters of C remain to be tested, using local tests and a balanced conjunction. A witness in a proper subgroup lies in one of the 21 maximal subgroups. Take the OR over the accepted branches passing this test, then compute Im F_H\E_H. For an erased row in S, evaluate all 60 candidate values, retain the accepted completions, and return the unique letter on the promise (or the set of completions). This incurs a constant-factor cost. ∎

This theorem is a localized strengthening of §3.7 (existence of nonuniform decoders in balls) and increment 11 (peeling on an identity background with a closed region). The gain is a common schedule and size proportional to s, with a constant-size list of exterior configurations for the entire subcube. This does not turn the decoder into a uniform algorithm taking y° as a variable input. Locating the right exterior configurations could account for the full difficulty of the problem.

## 5. Exact consequences for reductions

### 5.1. Projection with a fixed, possibly atypical background

For a fixed family of good hosts H_n of size polynomial in the SAT input length N, suppose that for each N a projection π_N maps all inputs to a single subcube C(S_N,y°_N), with s_N≤min(δ,κ₀/2)n. Theorem 4 and circuit composition give SAT∈NC¹ nonuniformly if π_N is an exact reduction from SAT. The same holds for a reduction to Im F_H\E_H. In particular, every s_N=o(n) is covered for large n.

This does not rule out such projections unconditionally: whether NP⊆NC¹ nonuniformly is unknown. It gives a precise conditional limit for this architecture. For a general polynomial-time reduction in place of a projection (or an NC¹ reduction), composition gives only P/poly, not NC¹.

A union of N^{O(1)} fixed subcubes of this size is also tractable in nonuniform NC¹: for each subcube, check that the coordinates outside S agree with its background, then apply that branch's circuit. Combine the results with a balanced OR. The size is polynomially bounded and the depth O(log N) for n≤poly(N). This variant requires the cover to contain the images of every input on which the decider is used; it makes no claim to produce the cover efficiently.

### 5.2. Localized randomized projections

Suppose there is a randomized one-sided-error reduction from SAT on a fixed host H_{n(N)}, with success ≥1/poly(N) on every YES instance and no false acceptance on NO instances. Suppose that for each seed r, π_{N,r} is a projection with range contained in a fixed subcube C(S_{N,r},y°_{N,r}) of the allowed size. The backgrounds may depend on r, but once r is fixed they are independent of the SAT input.

For each seed, Theorem 4 gives a nonuniform NC¹ circuit deciding image membership exactly on the projection's outputs. Draw T=poly(N) independent seeds to make the probability of failure on one YES input smaller than 2^{-N-1}. A union bound over at most 2^N inputs fixes a seed list valid for all inputs. The OR of the T associated circuits is still in nonuniform NC¹. No witness independence is assumed. The proof removes one-sided randomness nonuniformly; it does not require isolating a witness.

Thus randomizing the background without increasing the size of the variable support cannot by itself overcome this limit. If NP is not contained in nonuniform NC¹, a projection reduction of this form must leave this range (for example by varying a linear fraction of the rows) or change its architecture. This statement is conditional on that noncontainment, not an unconditional impossibility theorem. A macroscopic randomized isolating reduction without a subcube restriction remains open.

### 5.3. What Nicolas's proposed general reduction would imply

If there is a randomized reduction from SAT to the image of a fixed family of polynomial-size good hosts, with bounded error or inverse-polynomial one-sided success, and if these images are in P/poly, composition and amplification followed by a nonuniform choice of seeds imply NP⊆P/poly. The converse implication for the image lower bound follows from the language IMG∈NP by fixing H as polynomial advice. This concerns the specific host families targeted and the quantifiers of the reduction; a w.h.p. claim over all families requires a corresponding version of the reduction.

To obtain NP⊆BPP rather than P/poly, the reduction and solver must additionally be uniform and independent of any host family that is not polynomial-time computable (or there must be a uniform sampler with appropriate success). A host fixed for each length may constitute advice; without this qualification, NP⊆BPP does not follow.

The bounded number of witnesses gives a bounded-ambiguity class with a constant bound on good hosts. It does not prove that a deterministic reduction is impossible, nor does it prove a coAM or SZK upper bound. We use no result of Dell–Kabanets–van Melkebeek–Watanabe here and have not verified its exact statement. Any deduction of a uniform collapse of PH from classes with advice must specify the assumptions and the theorem used; this note proves no such deduction.

Even if a reduction is isolating, the guarantees for planted rigidity, isolation, and the direct product concern their own input distributions: witness uniqueness does not imply witness uniformity. Transferring them to adversarial SAT instances requires a separate distributional argument. The equivalence between the holonomy filter and solvability of a transport group concerns the group's labels, not general constraint solving; it does not force every reduction to use a holonomy group equal to A5.

## 6. The next open question

The proposal for many distant witnesses over the **same background fixed outside a sublinear set S** has a negative answer on good hosts (for a separation threshold covered by J and growing s). Even atypical backgrounds cannot evade the constant quotient or the local decoder. However, the exterior branches can change when the background itself varies over an exponential family of data; Theorem 3 for a single background does not bound this freedom.

Two distinct directions remain:

- Construction/completeness: find a global isolating reduction in which the variable data are not confined to a small collection of localized backgrounds and macroscopic consistency actually encodes the clauses. No such gadget is constructed here.
- Algorithms/upper bound: compute the exterior restrictions of §3 uniformly when the background is part of the input, or find a way to certify that their list is exhaustive. The theorem supplies no such method. Knowing that there are at most K does not give a procedure for enumerating them.

The variant “3-SAT with adversarial signs on a fixed random hypergraph” uses a non-Latin relation. The peeling proof and joint count in this note do not transfer automatically. Its status is not reexamined here.

**Status:** deductions on paper under (E),(J); the fixed-background decoders are nonuniform. No new simulation or Lean compilation and no GitHub changes in this round. The joint count is taken from #56 and is not claimed as a new result. No verdict on the existence of the general randomized reduction, coAM/SZK, NP⊄P/poly, or P=NP.

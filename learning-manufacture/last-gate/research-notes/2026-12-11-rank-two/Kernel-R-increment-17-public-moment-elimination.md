# Kernel-R — increment 17: public-only moment elimination, column projection, and a quartic gluing obstruction

11 December 2026. **Research note for arbitration. No general polynomial-time inverter and no resolution of P versus NP.** The constructive objective is unchanged. This pass abandons shared-trajectory alignment (increment 16) and tries to obtain actual matrix entries by global linear algebra on the public equations. A static degree-four relaxation genuinely reconstructs two small planted instances and rejects two independently verified NO instances. It does not scale to the other tested hosts. An exact finite local calculation and a two-edge tensor construction explain an important limitation of this approach. This note distinguishes an implemented restricted solver, a conditional general algorithm, and a proved obstruction to one specific relaxation.

## 0. Setting and sources

K=F4, G=SL2(K)≅A5, N=4n scalar matrix entries. For an ordered line j=(a,b,c), the public target is Y_j and the hidden matrices satisfy A B C=Y_j. We use the representation and quadratic identities of `A5-rang-un-F4-P-versus-NP.md`, increments 01–02 and 14, the public trajectory search of increments 15–16, and [HOST-MAP, merged PR #56](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md), §§1.13, 3.7–3.8. The near-reference decoder and the supplied-column decoder are already available; neither generates its own reference. The goal here is to start with H,Y alone. The field F4 has characteristic two, so subtraction is addition. The finite computations use exact F4 operations, not numerical approximations.

Call a host *pair-linear* if no two lines share two vertices. An incidence graph has no cycles of length four or six precisely when the host is pair-linear and has no Berge triangle (three distinct lines pairwise intersecting in three distinct vertices). This is a separate structural hypothesis, not a consequence of the random-host expansion event. A bounded number of short cycles on typical random hosts is not the same as their absence. No claim is made here that the quartic obstruction holds with high probability on the original random-host ensemble without a treatment of those cycles.

## 1. The public-only algorithm and its exact stopping condition

The generators are one determinant equation per vertex and twelve scalar product identities per line:

    det(Z_v)=1,
    AB=Y adj(C),  BC=adj(A) Y,  C Y^-1 A=adj(B).

These are equivalent to the original group equations when all determinants equal one. For a fixed integer d≥2 introduce a variable L(M) for each monomial M of total degree at most d in the N scalar entries; impose L(1)=1. For each quadratic generator f and each monomial multiplier M of degree at most d-2 impose L(M f)=0. Also impose L(M (x_i^4-x_i))=0 for multipliers of degree at most d-4 when d≥4. This is a finite **static linear moment system** over K. Every true witness supplies a feasible evaluation functional. Failure of linear feasibility is therefore a sound NO certificate. Feasibility alone is not a YES certificate. We do not identify this static system with a dynamic degree-bounded polynomial-calculus proof system, and we do not claim a sum-of-squares result.

There are binom(N+d,d) monomials including 1, and O((n+m) binom(N+d-2,d-2)) quadratic rows, plus field rows. For fixed d the construction and Gaussian elimination cost polynomial time. The constant term can be treated as a distinguished coordinate fixed to one: a homogeneous row consequence supported only there is a contradiction.

Order the linear moment coordinates so that the 2n first-column entries come first. Project the feasible affine space onto those coordinates by elimination. Let k be the dimension of this projection. It contains the first columns of every true witness. If k is small, enumerate the 4^k projected vectors, discard any with a zero column, and apply the exact supplied-column decoder of increment 14 to each. Its residual unknown at each vertex is a scalar in F4, and its local equations are exactly affine. Check the returned group word against Y. This gives a sound and complete search/decision procedure whenever the projection enumeration is carried out in full. At fixed d its cost is

    poly_d(n+m) + 4^k poly(n+m).

If the full projection of all N linear moments has dimension zero, the forced entries themselves must give every possible witness, and can be verified directly. The implemented benchmark below uses this simpler special case. On a time budget, an unenumerated projection is UNKNOWN, not NO. This procedure is a concrete public-only synthesis of the moment method with the earlier column decoder; it does not depend on supplied hidden hints. A polynomial bound would follow if a fixed d yielded k=O(log n) uniformly on the desired host family. The experiments below do not establish this.

### 1.1. A completeness endpoint for degree ascent (not an efficient bound)

For d≥3N+2 the static system has an exact interpretation at the level of its first moments. Work in the ring of polynomial functions on K^N, using x_i^4=x_i. For each point a define its indicator

    I_a(x)=product_i (1-(x_i-a_i)^3).

Its degree is 3N and it evaluates to one at a, zero elsewhere. Reduction of any polynomial by the field equations to its unique representative of individual degrees at most three never increases total degree. Therefore for a quadratic generator f the function identity I_a f=f(a) I_a is justified by field-equation multiples of total degree at most 3N+2. A feasible L at that degree obeys f(a)L(I_a)=0. In particular L(I_a)=0 for every point violating any generator. Also sum_a I_a=1, and x_i=sum_a a_i I_a as functions; reduction justifies these equalities at the same degree. Thus the first moment vector is a normalized K-linear combination of the actual witnesses, with weights L(I_a) summing to one. If there are no witnesses, feasibility is impossible. Conversely a normalized formal combination of evaluations at witnesses is feasible.

Consequently at this degree the first-column projection is exactly the affine hull of the true first-column vectors. On hosts with the constant fibre bound K_0 of HOST-MAP §3.7, its dimension is at most K_0-1 on YES instances. This gives a rigorous endpoint for degree ascent and explains the appeal of projecting before rounding. But d is linear in n and the number of monomials is exponential. No compression of this endpoint to polynomial complexity has been proved. A bound on the final projection is not a bound on the cost of obtaining it.

## 2. Executed finite public-only tests

The first benchmark is the affine plane over F3, with nine vertices, twelve triples, independent seeded orderings of the vertices of each line. It is pair-linear and 4-regular. A seed set of three group letters peels the entire host; all 60^3=216000 choices are enumerated by a separate exact vectorized group solver. Two uniform planted words each have exactly one witness. Two independent arbitrary public words each have zero witnesses. This exact exhaustive count is used only as a check, never as input to the moment solver.

The full degree-four static system (the generators above, their monomial multiples through degree four, and the field equations) is solved over F4. The result:

| instance | exhaustive number of witnesses | static degree-four decision | dimension of all linear moments |
|---|---:|---|---:|
| planted 1 | 1 | feasible, forced entries verified | 0 |
| planted 2 | 1 | feasible, forced entries verified | 0 |
| arbitrary 1 | 0 | contradiction | — |
| arbitrary 2 | 0 | contradiction | — |

All 36 scalar entries of each planted witness are determined by elimination, with no supplied letters, and both reconstructed words satisfy every actual group equation. This is a genuine small-instance public-only solver. It is not a uniform complexity guarantee on larger hosts.

### 2.1. Scaling control: the small-instance success does not generalise as tested

Generate a pair-linear 4-regular host by four random partitions into triples, rejecting a round if it repeats a pair from earlier rounds. This is not the uniform configuration-model law. A single such host per size is used, with deterministic pseudorandom seeds 1702+n. Test a uniform planted word and an independently random public word. Place the 2n first-column entries first in the linear-moment ordering. The reported projection dimensions are exact ranks of the stated relaxation, not guesses about the true fibre. No exhaustive witness counts are obtained for these larger instances.

| n | public word | degree-four feasible? | dimension of all linear moments | first-column projection dimension |
|---:|---|---|---:|---:|
| 12 | planted | yes | 48 | 24 |
| 12 | random | yes | 48 | 24 |
| 15 | planted | yes | 59 | 30 |
| 15 | random | yes | 60 | 30 |
| 18 | planted | yes | 72 | 36 |
| 18 | random | yes | 72 | 36 |
| 24 | planted | yes | 96 | 48 |
| 24 | random | interrupted (unknown) | — | — |

These are finite examples, not a statistical estimate. The n=24 random case was not completed before the combined execution limit, so no result is reported for it. Random words at n≥12 have no independently checked membership verdict: feasibility of the relaxation does not certify membership. At all larger completed planted cases the column projection is the entire affine coordinate space, so the proposed enumeration is no better than an unrestricted column guess at this degree. The n=15 planted case has one scalar linear constraint on the full vector, but no first-column constraint. This explicitly falsifies a naive extrapolation of the n=9 inversion result to a universal quartic decoder.

Implementation: `Kernel-R-increment-17-quartic.cpp` uses sparse exact elimination for degree-four pivot monomials and packed F4 bit-plane elimination at lower degrees (small rows are stored sparsely). Multiplication by ω maps a bit-plane pair (a,b) to (b,a+b), and by ω+1 to (a+b,a); all addition is XOR. `Kernel-R-increment-17-quartic-check.py` runs the four nine-vertex cases. `Kernel-R-increment-17-quartic-scale.py` runs the partition-generated scaling control. No wall-clock time is treated as a lower bound. The finite result transcript in this bundle is a transcription of actual executed outputs, not a new experiment or a simulated count.

## 3. Finite local moment extensions in modular characteristic

The group order is 60, which is zero in F4. One cannot use an ordinary uniform distribution with weights 1/60 in this field. Instead we use *formal* K-valued weights on the finite set of actual group letters and on actual satisfying triples. The weights may not be real or nonnegative. They define linear functionals on polynomial evaluations.

A single-letter functional λ on SL2(F4) is chosen by Gaussian elimination on the 60 letters: λ(1)=1, all first and cubic moments are zero, and among degree-two monomials only λ(x_0 x_3)=1 (row-major order). In particular λ(det)=1. The checker constructs one such functional and then takes its individual quartic moments from actual evaluations. This makes all single-letter polynomial identities valid, including the field equations. The weights are selected deterministically by the indicated pivot convention; their existence is checked exactly.

**Local finite lemma.** For every Y∈G, there exists a formal functional ℓ_Y on the 3600 actual triples satisfying ABC=Y, with the following properties:

1. Its restriction to the monomials in any one block through degree four is exactly λ.
2. For every monomial of total degree at most three supported in at most two blocks, it equals the product of the corresponding single-block λ moments.

In particular all cross-block second moments, and all mixed two-block cubic moments, are zero. The statement does not assert pair factorisation through degree four. That stronger attempt with the chosen λ was tested separately: only 3 of 60 targets admitted it. It is not needed below.

**Finite proof.** Enumerate G as the 60 determinant-one 2×2 matrices over F4. At target I enumerate (A,B,C') with C'=adj(AB). There are 3600 rows. The chosen constraints specify 496 monomials: all monomials through degree three supported in at most two blocks (391 columns) and all single-block monomials of degree exactly four (105 additional columns). Their evaluation matrix has rank 331. The target-Y row span is obtained by the invertible block-linear transformation C=C'Y. Use the same basis of evaluation rows, since the specified monomial space is invariant under invertible linear changes within the third block. On the normalized triples, the desired marginal on C' is λ pushed through right multiplication by Y^-1. Solve all 60 right-hand sides by exact elimination over F4. All 60 are consistent, and each weight vector is checked by multiplication against all 496 specified moment values. Transfer back by C=C'Y and evaluate the full local degree-four monomial table. The code is `Kernel-R-increment-17-pair-cubic-and-single-quartic-check.py`. This is a finite exhaustive certificate of the lemma, not a sampled claim. ∎

Earlier in the pass we also checked the smaller 151-column system (single-block moments through degree three plus mixed two-block degree-two moments, rank 124). All 60 targets admit the prescribed fake moment extension in that system. The first cubic benchmark uses these weaker functionals. With those particular cubic moments fixed, even a subset of the degree-four equations (determinants, AB and BC identities, times quadratic monomials) is inconsistent in each of the four nine-vertex cases: 3822, 3899, 3837, 3874 conflicting rows under one fixed union-find insertion order, out of 69930 rows. This rejects those particular fixed extensions, including on both YES inputs; it is not a contradiction in the unrestricted quartic system. The conflict counts are diagnostics of that insertion order, not invariant ranks.

## 4. Cubic gluing on every pair-linear host

**Theorem 1.** On any pair-linear ordered host, for every target word Y, the static degree-three moment system is feasible with all first moments zero. This includes all local identities of degree at most three taken individually, and the quadratic generators multiplied by any scalar entry. The result does not require expansion, a planted witness, or a particular target distribution.

Proof. Use λ and ℓ_Y of §3. Define L(1)=1. On a monomial of degree at most three whose vertex support is contained in a line, use that line's local functional. This is unambiguous: single-block moments agree by construction; any two distinct vertices are in at most one line. For all other monomials take the product of the single-block λ moments. For a local identity, the restriction is exactly an evaluation functional on actual satisfying triples, hence zero. For a determinant multiplied by a scalar entry outside its line/vertex, either the support lies in a line (where the identity holds) or the independent marginal evaluation gives zero. For a bilinear product identity multiplied by an external scalar entry, the cubic term has the two vertices of its defining line and the external vertex, so it cannot be contained in any other line, by pair-linearity. Its factorized evaluation is zero (first moments zero). The linear term times the external entry has zero cross-block second moment by the local lemma, or by factorisation. This proves all required equations. ∎

The four small affine-plane examples were checked against the determinant and three product generators multiplied by 1 and by every scalar entry, 5661 equations per case, using the weaker local table described at the end of §3. All checks passed, including the two exhaustive NO instances. Thus simply raising the earlier degree-two relaxation to cubic order is insufficient on pair-linear hosts, even if all local cubic identities are added. This is a result over the actual modular field of the matrix representation, not an inference from real-valued moments.

## 5. Quartic gluing without incidence cycles of length four or six

The quartic relaxation couples local moments from different lines. The correct way to glue them is not to force all mixed moments to factorize. It requires a four-block tensor at the boundary of each two-edge path.

**Theorem 2.** On an ordered host with no incidence cycles of length four or six, the degree-four static moment system of §1 is feasible for every public word Y, with all first moments zero. This result is for the stated quadratic generators and field-equation rows; it does not claim feasibility after arbitrary higher local polynomial identities are added as additional generators. It applies even to NO words. On a 4-regular 3-uniform host there must be NO words because 60^n<60^m. On any YES word the zero first moments of this relaxation cannot equal actual determinant-one letters.

### 5.1. The only new four-vertex configurations

Let two distinct lines meet in a vertex c, with outer pairs P={a,b} and Q={d,e}. Pair-linearity makes the four outer vertices distinct. No different line contains a cross-pair between P and Q, because that would form an incidence six-cycle through the two original lines and c. No other line contains either pair itself, by pair-linearity. Therefore the four-element boundary B=P∪Q determines this two-edge path uniquely whenever such a path exists. It contains no entire line. The proof does not require absence of longer cycles.

Let V=K^4 denote the coordinate vector space of matrices, and view the pair tensors as V⊗V of dimension 16. The first line determines Z_c by an invertible linear transform of a bilinear product of Z_a and Z_b. Write this as a surjective linear map f:V⊗V→V applied to Z_a⊗Z_b; likewise g for the second pair. For example, when c is the last factor, f(A⊗B)=adj(AB)Y. In the first position use Y adj(BC), and in the middle use adj(CY^-1 A). These are bilinear expressions extended linearly to the tensor product. Surjectivity follows by fixing one factor to I and varying the other freely in M2(K). Choose linear right inverses r and s of f and g.

Let S be the 4×4 second-moment matrix of λ at c. Let U∈V⊗(V⊗V) be the actual formal triple moment of Z_c⊗Z_d⊗Z_e under the second line's ℓ; let V'∈(V⊗V)⊗V be the corresponding formal triple moment of Z_a⊗Z_b⊗Z_c under the first line's ℓ. In matrix layout U is 4×16 and V' is 16×4. Both are known from public data. Because the local functionals are supported on actual satisfying triples and have the same single-block moments,

    U g^T = S = f V'.

Define the 16×16 four-block tensor

    T_B = r U + V' s^T - r S s^T.                  (8)

(The minus sign equals plus in K.) Then

    f T_B = U,    T_B g^T = V'.                    (9)

This is an exact simultaneous solve of the two contractions, not an independence approximation. It is the standard right-inverse construction for two compatible marginal constraints. It only uses the formal local tables and the public products.

### 5.2. Global functional and verification

Define L on monomials of total degree at most four as follows:

- For supports contained in one line, use ℓ_Y of that line (with λ on a single vertex). Single-block quartics agree by the local lemma, so there is no ambiguity.
- For a support of at most three vertices that is not contained in one line, use the product of the λ moments.
- For four distinct vertices that form B of a two-edge path, use the corresponding entry of T_B from (8). For any other four-element support use zero. Degree four on four distinct vertices has exactly one entry from each, so this prescription covers every such monomial. The uniqueness in §5.1 prevents conflicting prescriptions.

All determinants times monomials of degree at most two hold: their support has at most three vertices and either lies in one actual line or is evaluated by product marginals. The field equations hold under λ. Quadratic identities with multipliers supported on their own line hold under ℓ_Y. For a general bilinear product identity, solve it linearly for its missing block c, i.e. f(Z_a⊗Z_b)=Z_c. Multipliers of degree at most one outside the line give zero on both sides by the cubic gluing argument. Consider a quadratic multiplier containing at least one external vertex:

- If it is supported at one external vertex d (a square or two entries at d), the left side has support {a,b,d}, which is not a line, and its evaluation factors with zero first moments at a,b. The right side has a mixed cubic moment on c,d, which is zero by §3 if adjacent and by product marginals otherwise.
- If it has one external entry and one entry of a or b, the left side again has three-vertex support not contained in a line, and the external first moment makes it zero. The right side has support {c,a,d} or {c,b,d}, not a line by pair-linearity, and is zero. If the internal entry is at c, the left support is a full line plus one external vertex, not the boundary of a two-edge path by §5.1, and is assigned zero. The right side is a mixed cubic pair moment, again zero.
- If it uses two distinct external vertices d,e, the right side is the cubic moment on {c,d,e}. It is zero unless these vertices form another line. In that case the left support is exactly the four-vertex boundary of a two-edge path, and (9) makes the equation hold. If there is no such second line, the left support cannot be another two-edge boundary containing pair {a,b}: by §5.1 any line containing a pair of the boundary is one of its two defining lines, and the first line fixes the missing vertex c. Hence the left side is zero as well.

This exhausts the required multipliers, proving Theorem 2. ∎

Notice the distinction between an inconsistency of one chosen cubic extension and an inconsistency of the full quartic relaxation. The four-block tensors and the freedom in local two-block quartics supply exactly the extra moments needed for the latter on this structural class. We have not proved that every arbitrary cubic fake extends.

### 5.3. Checks of the construction

`Kernel-R-increment-17-quartic-gluing-check.py` constructs all 60 local tables and computes the tensors (8), checking both contractions exactly. It verifies all multiplied quadratic equations on a two-line path (5 vertices, 6699 checks) and a four-line star (9 vertices, 40071 checks). It also constructs a simple 4-regular host on 51 vertices with no incidence four- or six-cycles: three parts indexed by Z/17, and triples

    (A_i, B_(i+k), C_(i+4k)),  i in Z/17, k=0,1,2,3.

Each part has degree four. Distinct shifts k,4k,3k prevent repeated pairs. A Berge triangle would give 4(k-h)=l-h modulo 17 for three distinct shifts k,l,h; the absolute integer difference is at most 15, and the equality is impossible. The script permutes positions of each line using its seed. For one arbitrary target word it constructs 306 two-edge boundary tensors and verifies both contractions for every one. It verifies 105021 multiplied generator rows (all indicated local multipliers plus 30000 pseudorandom global rows) and the field equations. These are finite checks of the explicit gluing; the preceding case analysis is the general proof. There is no independent membership verdict for that 51-vertex target, and none is needed for the theorem. No exhaustive check of every quartic row of the large host is claimed.

## 6. A separate local-marginal obstruction in characteristics not dividing 60

This gives a more general reason not to expect real or ordinary complex local moment relaxations to extract the missing information. It is not the modular F4 theorem above.

Assume the expansion event of HOST-MAP §3.7: for every variable set D of size at most κn, |N(D)|≥11|D|/4. For a line set F let B(F) be its variable boundary, consisting of variables appearing exactly once among those lines. If |F|≤κn/3 and D=vars(F), then |D|≤κn and the incidence excess 4|D|-|N(D)| is at least 2|F|. Thus |D|≥8|F|/5. Double counting the incidences in F gives

    |B(F)|≥2|D|-3|F|≥|F|/5.                         (10)

Take L=floor(κn/3) and r=floor(L/10). For each variable set U of size at most r, let F_U be the union of all line sets F with |F|≤L and B(F)⊆U. Every such F has size at most 5|U| by (10). The boundary of a union of two such sets is still in U. Their union has size at most 10|U|≤L, so (10) again bounds it by 5|U|. Iterating proves F_U itself is one such set, of size at most 5|U|. This closure is monotone in U. Put V_U=U∪vars(F_U).

For every target Y, take the uniform distribution on the assignments of V_U satisfying the lines F_U. This set is nonempty: every nonempty subset of F_U has a boundary variable by (10), so all its equations can be removed by degree-one elimination and solved in reverse. For U⊆U' with |U'|≤r, the additional lines F_U'\F_U can be peeled using variables outside V_U. Otherwise a nonempty remaining set T would have B(T)⊆V_U; then B(F_U∪T)⊆U, and the union has size≤L because it is contained in F_U'. The definition of F_U forces T⊆F_U, a contradiction. Each assignment on V_U satisfying F_U therefore has exactly the same number of extensions to V_U' satisfying F_U', namely 60^{|V_U'|-|V_U|-|F_U'\F_U|}.

Taking marginals on U gives mutually consistent local distributions for every |U|≤r. A line contained in U belongs to F_U and is satisfied with probability one. In particular these distributions provide feasible nonnegative local marginal tables (a Sherali–Adams type local-consistency relaxation) for **every Y**, including NO words, to a linear number of variables. Their normalization denominators are powers of 60, so they also define formal local moments over any field whose characteristic does not divide 60. They do not provide such a construction over F4: 60 is zero there. We claim neither positive semidefiniteness of a sum-of-squares moment matrix nor a dynamic polynomial-calculus degree lower bound. The statement is the explicit consistent local-marginal construction just proved.

## 7. Conclusion and the next constructive question

- There is now an implemented public-only algebraic solver, not requiring a reference or point hints, for the four small affine-plane examples. Its quartic moment projection does not become small in the larger planted examples.
- There is an exact modular obstruction: the cubic relaxation is universally feasible on pair-linear hosts, and the quartic one is universally feasible on hosts with no incidence four- or six-cycles. A feasible all-zero first moment is not a valid group witness. This rules out simply using the feasibility or a forced first-column readout of that relaxation as a general decision/search algorithm on the stated classes. It does not exclude nonlinear algorithms that use the full moment space, more generators, growing degree, or other encodings.
- The general degree-ascent/column-projection algorithm is sound. A small projected dimension, not merely a feasible low-rank moment or a small true fibre, is the useful stopping criterion. At degree 3N+2 the projection is indeed the affine hull of the actual witnesses, but obtaining it by monomial expansion is exponential.
- The next algebraic target is therefore a polynomial-size compressed derivation of the public linear consequences on the first columns across *long* cycles, without listing all monomials of degree growing with n. The two-edge tensor proof shows why increasing the relaxation by a single degree or examining only small cycles cannot be assumed to provide that information. We do not yet have a compression theorem or a polynomial-time algorithm for this step.

This pass does not prove a general circuit lower bound. It also does not prove NP-hardness of random hosts, P=NP, P≠NP, or NP⊄P/poly. The constructed-host and planted random-host regimes remain distinct. The finite algebraic proof in §3 and the gluing proof in §5 remain to be independently reviewed. No external novelty claim, no new literature search, no GitHub commit, no Lean compilation.

## Reproduction

All scripts are in the accompanying bundle. Requires Python 3, NumPy, and a C++17 compiler. All reported main checks were executed, except the interrupted n=24 random scaling case. Imports deliberately repeat the local and small-instance checks. Run from the extracted directory:

    python3 Kernel-R-increment-17-moment-check.py
    python3 Kernel-R-increment-17-quartic-check.py
    python3 Kernel-R-increment-17-quartic-scale.py 12 15
    python3 Kernel-R-increment-17-quartic-scale.py 18 24
    python3 Kernel-R-increment-17-pair-cubic-and-single-quartic-check.py
    python3 Kernel-R-increment-17-quartic-gluing-check.py

The optional `Kernel-R-increment-17-pair-moments-check.py` verifies the failed stronger pair-factorisation demand through degree four (only 3/60 targets for the particular λ). Timing-sensitive runs may differ in completion status, but the exact ranks and group verification do not depend on elapsed time. The transcript distinguishes completed and interrupted cases. The new general algorithm in §1 additionally calls the already proved supplied-column decoder when a nontrivial small projection is obtained; the current code tests the zero-full-dimension case and computes projection ranks, rather than implementing a general enumeration of a small nonzero projection.

# Kernel-R — increment 02: affine rounding at rank two, bit readout and local descent

11 December 2026 — note for independent review. **No result on P versus NP is claimed.**

Purpose: to continue increment 01 (F₁₆ descent) and the notes on robust rigidity and repair in R by constructing an effective polynomial-time algorithm for using a rank-two matrix. The main result solves exactly the problem restricted to local lists of at most four letters, without assuming that the matrix comes from an extension. An exhaustive finite verification was run and is included. The general statements are on paper; no Lean build or repository changes.

## 0. Sources and hypotheses

- `Kernel-R-increment-01-descente-F16.md`, §§2–3: canonical decomposition and extension criterion. The mixed rigidity result of §5 still awaits review; the present main result does not depend on it.
- `A5-rang-un-F4-P-versus-NP.md`, §3: the three determinants and the twelve coordinates of the cyclic products are the fifteen local quadratic identities. The proofs here use only these identities, independently of whether they exhaust the space of identities.
- `A5-PR56-rigidite-robuste-poncturation.md`, §§2–4 (verdict supplied by Nicolas: correct with corrections): on good hosts and outside the exceptional witnesses, t≤αm violations imply a distance to the witness of ≤2t/3. The parameters stay within the repository's actual expansion range. The near-reference decoder of PR #55 is used only in the repair corollary.
- PR #56: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/56 ; bit readout and cross normalization on the promise. Head reviewed: `72a42e84a6743a943a1bb836ad314b74ea8835a6`. The PR was open when consulted.
- Nicolas's suggestion of a SAT reduction with rank two supplied on designed hosts remains conditional on full review of the gadgets. Increment 02 does not claim to solve this NP-complete family.

Notation: K=F₄=F₂[ω]/(ω²+ω+1), L=F₁₆, G=SL₂(K)≅A₅. A normalized matrix X is symmetric, with X₀₀=1. The coordinates other than 0 are grouped into blocks of four entries of 2×2 matrices. The product of the three letters of an ordered constraint (u,v,w) must equal Y∈G.

## 1. Main theorem: affine local relations on the rank-two lists

**Theorem 1.** Let X be a normalized symmetric matrix of rank exactly 2, feasible for the fifteen local identities on any host. Take the canonical decomposition X=aaᵀ+bbᵀ, with a₀=1, b₀=0. Write A_v and B_v for the blocks of a and b. Define the parameter list

    D_v = {λ∈K : det(A_v+λ B_v)=1}.

For each ordered triple (u,v,w) with right-hand side Y, the relation

    R = {(λ,μ,ν)∈D_u×D_v×D_w :
          (A_u+λB_u)(A_v+μB_v)(A_w+νB_w)=Y}

is empty or an affine subspace of K³ **viewed as F₂⁶**. The claim is not that it is affine over K. No independence of the variables or randomness of the host is assumed. The variables in each triple are assumed distinct; if a variable repeats, one can in any case intersect the relation with the equality of the repeated parameters.

### 1.1. Decomposition recalled

The first column fixes a. The Schur complement S=X+aaᵀ has rank 1, and its first row and column vanish. Every symmetric rank-1 matrix over K is bbᵀ for a unique b (the finite field is perfect and square roots are unique). Hence the pair is computable in polynomial time. In the rank-1 case the first column solves the problem directly.

### 1.2. Local equations used

For three blocks (A_i,B_i), i=1,2,3, feasibility means

    det(A_i)+det(B_i)=1 (i=1,2,3),
    A₁A₂+B₁B₂ = Y adj(A₃),
    A₂A₃+B₂B₃ = adj(A₁) Y,
    A₃ Y⁻¹ A₁+B₃ Y⁻¹ B₁ = adj(A₂).

The adjugate is linear in dimension 2. The first three conditions are three scalar equations, and the next three are twelve scalar equations. The total is fifteen. No substitution for the cross products A_i B_j is imposed.

### 1.3. Normalizing with a valid local choice

If R is empty, the theorem is immediate. Otherwise, choose one of its elements (λ*,μ*,ν*) and write U_i=A_i+λ_i*B_i∈G. Then U₁U₂U₃=Y. Put L₀=I, L₁=U₁, L₂=U₁U₂, L₃=Y. Simultaneously replace the blocks, for i=1,2,3, by

    A'_i=L_{i−1} A_i L_i⁻¹,  B'_i=L_{i−1} B_i L_i⁻¹.

These transformations preserve determinants, since their factors have determinant 1. They take the product to Y'=I and the valid choice to I in each block. They preserve the parameters λ,μ,ν and therefore the relation R exactly.

They also transport the three bilinear identities: for example, the left-hand side of the first becomes L₀(A₁A₂+B₁B₂)L₂⁻¹; the right-hand side becomes adj(A'_3)=L₃ adj(A₃)L₂⁻¹=Y adj(A₃)L₂⁻¹. The second is transported by L₁ and L₃⁻¹ and the third by L₂ and L₁⁻¹, using adj(PQ)=adj(Q)adj(P) and adj(L_i)=L_i⁻¹. Thus, after normalization the three equations are A'_i A'_{i+1}+B'_i B'_{i+1}=adj(A'_{i+2}) (cyclic indices).

### 1.4. Exhaustive finite verification

The admissible normalized blocks are all pairs (A,B) of 2×2 matrices over K satisfying det A+det B=1 and I∈{A+λB:λ∈K}. There are exactly 257. The accompanying C++ program constructs them by iterating over all 256² possible pairs without sampling. It then iterates over the 257³=16 974 593 triples, keeps those that satisfy the three cyclic matrix identities, and evaluates the 64 parameter choices. For each nonempty relation, it translates by one of its points and checks closure under XOR (addition in F₂⁶). Closure under addition and inclusion of zero are exactly equivalent to being a subspace over F₂.

Observed results:

| cardinality of R | number of feasible normalized triples |
|---:|---:|
| 1 | 7116 |
| 2 | 6784 |
| 4 | 3384 |
| 8 | 264 |
| 16 | 2925 |
| 64 | 1 |
| **total** | **20474** |

No non-affine relation was found. The program checks the expected values with assertions. The code `A5-rank2-local-lists-check.cpp` is standalone (C++17). It compiled and ran successfully. Together with the proof of normalization, this finite check establishes the statement for every target Y and all admissible pairs, not just for the examples enumerated before normalization. The finite computation remains to be formalized in Lean. ∎

Note: an initial test in the case where both candidates A+ωB and A+ω²B have determinant 1 at every site examined 60³=216000 additional normalized configurations. Of these, 3840 satisfied the identities, and all Boolean relations were affine or empty. The Python program `A5-rank2-rounding-check.py` documents that narrower test; Theorem 1 does not require it.

## 2. Exact uniform algorithm for readout within the lists

**Corollary 2.** Given H,Y and a feasible rank-two matrix X for the above identities, one can decide in polynomial time whether there exists a witness z compatible with all the lists

    z_v∈{A_v+λ B_v:λ∈K} ∩ G,

and produce one if it exists. The parameter λ is independent from one site to the next. The search is not restricted to the global affine line a+λb from increment 01. The search space potentially contains 4^n choices; the algorithm does not enumerate them globally.

Pseudocode:

    ROUND(H, Y, X):
        compute a,b by taking the Schur complement
        for each v, enumerate the four parameter values to form D_v
        if any domain is empty: return ECHEC_LISTES
        for each constraint j, enumerate its relation R_j (64 choices)
        if any relation is empty: return ECHEC_LISTES
        express D_v and R_j as affine systems on the parameter bits
        assemble the systems in 2n Boolean unknowns
        solve by Gaussian elimination over F2
        if inconsistent: return ECHEC_LISTES
        construct z_v=A_v+λ_v B_v for the solution found
        check the determinants and the word F_H(z)=Y
        return z

A domain D_v is empty or affine: the condition is a polynomial of degree ≤2 in λ, so its root set has 0,1,2 or 4 elements; any nonempty subset of those sizes in the plane F₂² is affine. For each nonempty relation, choose a point and compute a basis of differences and its orthogonal complement, giving at most six affine equalities. Theorem 1 guarantees that this representation is exact. Assembly gives O(n+m) equalities; naive Gaussian elimination and the explicit decomposition of X take polynomial time, for example O((n+m)^3) elementary operations. Every success produces a genuine witness on any host. Each failure excludes only witnesses in the lists, not all witnesses for H,Y. If X has rank 1, its first column already supplies a genuine witness.

**Erased-bit readout.** Construct the relations for the visible constraints, omitting row j. If the affine system is solvable, recover z and compute b(F_H(z)_j). Under the promise of a unique completion this bit is necessarily correct, even if several parameter choices give witnesses. Outside the promise, a witness for the visible rows does not certify uniqueness of the completion. Inconsistency of the affine system does not imply that the promise is empty. In particular, this does not yet yield a total oracle for SAT decision or for forced completion.

**Robust connection.** One can remove the constraints with empty relations as well as all those incident to empty domains (the latter already have empty relations). Replace empty domains by an arbitrary letter of G. If the affine system for the other relations is solvable, the constructed candidate satisfies every retained constraint. The number t of removed rows is computed from X and Y. If t is small enough for the repository's robust rigidity result, then on a nonexceptional planted witness the candidate's distance to the true witness is ≤2t/3. Within the correction radius, `BallDecoder` from PR #55 completes the reconstruction. If the remaining affine system is inconsistent, there is no repair guarantee: finding a satisfiable subsystem of high density is not solved here. The choice of deletions is computable from X,Y and is not supplied as hidden information about z.

## 3. Stronger result for a known solution in F₁₆: descent of singular blocks

**Lemma 3 (finite verification).** Let θ∈L\K satisfy θ²+sθ+1=0, s∈{ω,ω²}. Let N₁,N₂,N₃ be nilpotent 2×2 matrices over K (trace and determinant zero). If

    (I+θN₁)(I+θN₂)(I+θN₃) ∈ M₂(K),

then this product is I.

There are exactly 16 nilpotent matrices in M₂(K), including zero. The standalone Python program `A5-rank2-nilpotent-descent-check.py` enumerates 16³=4096 triples for one root of each of the two irreducible polynomials. For each s, exactly 76 triples have product in the base field; all 76 give I. The conjugate root gives the same statement by Frobenius. The computation was run and checked with assertions. ∎

**Corollary 4.** Let w_v=A_v+θB_v be a solution in SL₂(L) of the host with targets in SL₂(K), and let X be its normalized projected moment (π(1)=1, π(θ)=0, π(θ²)=1). Put S={v:det(B_v)≠0}. Then A_v∈G for each v outside S, and every constraint disjoint from S is satisfied by the A_v.

Proof. Comparing coefficients of 1 and θ in the condition det(w_v)=1 gives det(A_v)+det(B_v)=1 and polar(A_v,B_v)+s det(B_v)=0. Outside S, det(A_v)=1 and polar(A_v,B_v)=0. Hence A_v⁻¹ B_v has trace and determinant zero. On a constraint disjoint from S, normalize the A_i to I by the gauge of §1.3 (this time with L₃=A₁A₂A₃, without assuming that this product equals Y). The B'_i are nilpotent because the transformations preserve the determinant condition on the pencil and the new A'_i=I. The normalized product of the w_i is Y(A₁A₂A₃)⁻¹∈G. Lemma 3 implies that this product is I, so A₁A₂A₃=Y. ∎

Consequences:

- If every B_v is singular, the first column of X is already a base-field witness. This also holds on designed hosts, with no rigidity hypothesis.
- If S is nonempty, fill its variables with the identity and retain A_v elsewhere. In the 4-regular case at most 4|S| equations are violated. The same robust repair yields an exact reconstruction on good planted witnesses if 4|S| is within the allowed range. For an exact extension solution on these good witnesses, increment 01 already gives w=z, subject to its new mixed rigidity result under review. The present corollary is independent and deterministic, including on adversarial hosts.
- Approximate variant: if the extension determinant conditions hold and the extension product is correct outside a set J of constraints, the same argument gives at most |J|+4|S| violations. Rounding such a witness when it has already been supplied does not require solving a system of equations over F₁₆.

Finally, when det(B_v)≠0, the determinant condition for the list in §1 is exactly λ²+sλ+1=0, irreducible over K. Hence D_v is empty. Outside S, D_v=K. For an extension point, there is thus an exact local diagnostic for failure of list coverage. The obstruction to descent cannot be hidden in the case where every B_v is singular.

## 4. Explicit counterexample: no general coverage guarantee

The polynomial-time algorithm of §2 must be distinguished from an image decider. Here is a feasible rank-2 example on a satisfiable instance for which no rounding within the lists is possible.

Fix s∈{ω,ω²} and θ²+sθ+1=0. In L,

    P=diag(θ,θ+s),     Q=P⁻¹=diag(θ+s,θ),   R=I.

Since θ(θ+s)=1, the three matrices have determinant 1 and PQR=I. Their base-field coordinate blocks are

    A₁=diag(0,s),   B₁=I,
    A₂=diag(s,0),   B₂=I,
    A₃=I,           B₃=0.

With a₀=1,b₀=0, X=aaᵀ+bbᵀ is normalized, of rank exactly 2, and feasible for the fifteen identities; it is the projected moment of (P,Q,I). The public word I admits the witness (I,I,I). Nevertheless det(A₁+λB₁)=det(A₂+λB₂)=λ²+sλ, and no λ∈K gives 1. The first two lists are empty, and the third contains I.

To obtain a simple 4-regular host, take three parts of four variables a_i,b_j,c_k, i,j,k∈Z/4, and the sixteen triples (a_i,b_j,c_{i+j}), all with target I. Each variable appears in four triples, and all supports are distinct. Assign the same pair (A₁,B₁) to all a_i, and likewise for the other parts. The matrix X remains feasible of rank 2, and the all-I witness exists. The first eight domains are empty. The accompanying Python program explicitly checks the local identities, the lists and regularity for this example.

This counterexample uses a designed host and a highly exceptional word rather than the typical planted law of increment 01. It refutes the universal implication “a feasible rank-two matrix contains a witness in its lists whenever the instance is satisfiable”. It does not exclude other algorithms using X.

## 5. Established connections and the remaining problem

- Feasible rank two → affine system of local choices → witness in the lists (or a certificate of its absence from the lists): algorithmic, polynomial-time and exact; paper proof with an exhaustive finite verification.
- Bit readout: if the visible word has a unique completion and the lists admit a witness, the bit is read exactly. The port transformations and R's repair mechanism are available under their hypotheses.
- Extension solution → the first column is correct outside the invertible B blocks and the violated extension constraints: deterministic lemma, finite check. The resulting violation budget is observable.
- Arbitrary rank two → useful list coverage: unproved and false as a universal statement (explicit counterexample).
- Efficiently constructing, from Y alone, a rank-two matrix that yields a solvable affine system and sufficiently few violations: open on good planted hosts. Such a construction could give a polynomial-time inverter on the planted distribution, but by itself would not give P=NP.
- On the designed hosts in Nicolas's reduction, concluding P=NP would require a uniform method that also handles instances where the lists fail and decides global rank one. P≠NP would require an impossibility result against every polynomial-time algorithm, not just ROUND.

The new contribution is therefore more than a reformulation of the target: it is an effective algorithm that eliminates the entire combinatorial search **within the product of the lists associated with a feasible rank-two matrix**. It clarifies the problem of choosing or transforming this matrix. There is no proof that suitable matrices exist or can be constructed in polynomial time on the NP-complete instances.

# Kernel-R — increment 03: the constructive descent question

11 December 2026 — clarification of the target and a deterministic connection to increment 02. No separation or equality result for P and NP is claimed.

## 1. Input and promise

K = F₄, L = F₁₆, G = SL₂(K). An instance is (H,Y,X₀), where H is a simple host with ordered triples of distinct variables, Y is a word in G^m, and X₀ is a normalized symmetric matrix (X₀₀ = 1) of rank exactly two that satisfies the fifteen local quadratic identities of increment 02. These properties of X₀ can be checked in polynomial time. They do not prove the existence of a witness over the base field.

Write L⁺(H,Y) for the affine space of matrices satisfying these identities, and F_H(z)_j = z_a z_b z_c. The base-field witnesses are the z ∈ G^n such that F_H(z)=Y. The question is uniform: H is part of the input, and a single algorithm must work on the entire stated family, with a running-time exponent independent of the instance.

The reduction from SAT to this family, with a rank-two X₀ supplied even in the NO case, is the one Nicolas announced in his 14:04 message. The entire reduction (including the gadgets and regularization) still awaits review. The implications for P=NP below are conditional on this reduction.

## 2. Constructive question

For normalized X of rank two, increment 02 gives the decomposition X=aaᵀ+bbᵀ and the lists D_v(X) = {A_v + λ B_v : λ ∈ K} ∩ G, where A_v and B_v are the matrix blocks of a and b.

Call X *useful* if X ∈ L⁺(H,Y), X₀₀=1, its rank is one or two, and it allows a witness to be recovered:

- rank one: its first column gives the witness;
- rank two: the product of the lists contains at least one witness to F_H(z)=Y.

Under the local affineness theorem of increment 02 (paper proof and finite check), usefulness can be decided in polynomial time by constructing the relations and applying Gaussian elimination. This produces a witness on success. Failure for a given matrix does not imply that Y is infeasible.

**Question D.** Is there a uniform deterministic algorithm, running in polynomial time on every promised input (H,Y,X₀), that returns a useful matrix whenever a base-field witness exists? It may fail or return a matrix that is not useful on NO instances. Its output is always checked.

If D has a positive answer, checking the output with the preceding algorithm decides exactly whether Y belongs to Im F_H. If the reduction in section 1 is valid, this gives P=NP. Conversely, P=NP allows one to decide feasibility, reconstruct a witness by self-reduction, and return its rank-one matrix. Thus, under these hypotheses, D on this family is equivalent to P=NP. This equivalence is not in itself an advance in complexity theory.

## 3. Elementary fact: every YES instance has a useful rank-two matrix

Even if the output must have rank exactly two, existence presents no additional obstacle.

Let z be a witness and a=(1,vec(z)). Choose a nonzero vector b with b₀=0 supported on a single matrix entry of a single variable. Set X=aaᵀ+bbᵀ. The vectors a,b are independent, and X has rank two. It remains normalized. The nonzero block of b has rank one, so its determinant vanishes. In each local quadratic relation the quadratic contributions from b vanish: the bilinear terms between distinct blocks are zero, as are the determinant terms. The linear terms are those of a. Thus X ∈ L⁺(H,Y). All its lists contain the witness z, with λ=0 everywhere.

Conversely, a useful matrix contains a witness by definition. Thus “does a useful matrix exist?” is exactly the original feasibility question, even at rank exactly two. One must exploit the supplied X₀, rather than merely invoke the existence of X.

This construction does not claim to produce X from X₀ without knowing z.

## 4. The bit and the witness: a smaller output target

On the constructed hosts of HOST-MAP §1.12, a port completion can indicate the forced value of a bit. The self-reduction `SelfReduction.lean` allows the bits of a SAT witness to be chosen successively: when only one branch has an extension, that branch must be chosen; when both do, either suffices; when neither does, final verification rejects. An oracle that is exact on unique completions therefore suffices (with the correct bit encoding, a uniform construction, and a common polynomial bound).

This gives a variant of D: produce the forced bit in polynomial time from the port instances, without necessarily producing a useful matrix for all satisfiable instances. The promised auxiliary data must nevertheless be obtainable for these instances of the self-reduction. The fact announced by Nicolas that all 60 candidate values have rank-two matrices shows that rank-two feasibility alone does not provide this oracle.

Unique completion of a letter must be distinguished from uniqueness of the entire witness.

## 5. Two distinct regimes

- On the constructed NP-complete hosts: D, or a uniform forced-bit oracle with the requisite auxiliary data, could give P=NP. A negative answer to D in general, under the stated equivalences and reduction, would give P≠NP.
- On planted random hosts: producing an approximate witness within the robust rigidity window triggers repair, but success by a polynomial-time algorithm on this distribution alone does not give P=NP. A proof excluding every polynomial-time inverter on this distribution would suffice for P≠NP, with the appropriate quantifiers.

## 6. Summary and status

Increments 01 and 02 provide tests for points over the extension field, descent conditions, and affine rounding. Question D isolates the task of selecting a useful matrix given an already feasible matrix or, for ports, selecting the forced value. Connectivity or the existence of a sequence of transformations does not suffice: one needs a uniform polynomial-time procedure or a proved obstruction to every such procedure.

The construction in section 3 is an elementary paper proof under the assumption that triples have distinct variables. No new finite computation, Lean compilation, or GitHub modification. The results of the previous increments are not claimed to have undergone fresh review. The rank-two reduction supplied by Nicolas was not checked in full in this pass.

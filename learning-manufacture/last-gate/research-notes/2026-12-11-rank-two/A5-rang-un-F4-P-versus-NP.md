# Kernel R — The host image as rank-one feasibility over F₄

Research note, 11 December 2026. **No separation of P and NP is proved.** This note gives an exact matrix formulation and a certified limitation of its local relaxation. It makes no hardness assumption about random hosts.

## 1. Group representation

Let K=F₄=F₂[ω]/(ω²+ω+1). The group SL₂(K) has (4²−1)·4=60 elements: for each of the 15 nonzero first columns, exactly 4 second columns give determinant 1. It acts faithfully on the five-point projective line: the kernel of the projective action consists of scalars, and a scalar of determinant 1 satisfies λ²=1, hence λ=1 in characteristic 2. Its image in S₅ has index 2 and is A₅ (the unique subgroup of index 2, since the transpositions are conjugate and generate S₅). A fixed lookup table converts between the two alphabets.

Each hidden letter is thus a matrix M_v with four scalar entries. The constraint for an ordered triple (a,b,c) is M_a M_b M_c=Y_j, where Y_j∈SL₂(K) is public. Requiring det(M_v)=1 for every v makes it exactly equivalent to

    M_a M_b = Y_j adj(M_c).

In dimension 2 the adjugate is linear in the four entries. This yields a quadratic system in 4n unknowns, with n+4m scalar equations. The formulation is exact.

## 2. Exact matrix lift

Index a vector x of length 4n+1 by 0 and the four entries of each M_v, with x₀=1. Introduce a symmetric matrix X of size (4n+1)×(4n+1). In the quadratic equations replace every constant 1 by X₀₀=1, every unknown x_i by X₀ᵢ, and every product x_ix_j by Xᵢⱼ. This defines an affine subspace L_H(Y) over K.

**Theorem.** Y∈Im(F_H) if and only if L_H(Y) contains a matrix of rank 1.

Forward direction: X=xxᵀ. Reverse direction: X₀₀=1 and rank X=1 give Xᵢⱼ=Xᵢ₀X₀ⱼ by the 2×2 minors. Setting x_i=X₀ᵢ gives X=xxᵀ and the original quadratic equations. The determinants ensure that every letter lies in SL₂(K), hence in A₅ after recoding. The construction is uniform and polynomial in size, with only O(n+m) linear equalities before any strengthening.

## 3. All quadratic consequences of a single constraint

For Y=I, the solutions are the triples (A,B,C) with A,B∈SL₂(K) and C=adj(AB). There are 3 600 of them. The space of formal polynomials of total degree ≤2 in the 12 entries has dimension 1+12+78=91. The evaluation matrix of these 91 monomials on the 3 600 solutions has rank 76 over K (exact Gaussian elimination, accompanying program). The kernel therefore has dimension 15.

The following fifteen equations are linearly independent in this space: three determinants minus 1, and the twelve coordinates of the three matrix identities

    AB=adj(C), BC=adj(A), CA=adj(B).

Indeed, the quadratic terms of the determinants lie within distinct blocks, and the four coordinates of each product of two matrices contain distinct monomials appearing in no other coordinate. The three products involve three distinct pairs of blocks. The fifteen equations therefore span **all local polynomial identities of degree ≤2** (over K, including constant terms) of the triple. For arbitrary Y, the invertible linear change C'=CY⁻¹ reduces ABC=Y to ABC'=I. The transformed identities are the three determinants and the twelve coordinates of

    AB=Y adj(C), BC=adj(A) Y, CY⁻¹ A=adj(B).

This conclusion uses the finite verification of the rank; that rank was computed, not assumed. It concerns the consequences of a single triple, not those combining several triples.

## 4. Counter-test: bounded rank on every instance, even an infeasible one

Strengthen L_H(Y) with all local identities of degree ≤2 for each triple, linearized as in §2. Call the resulting space L⁺_H(Y). The rank-one criterion remains exact since all these identities are necessary and the initial constraints remain in place.

Let Γ be the simple graph on the variables in which two variables are adjacent if they appear in a common constraint. If the host is simple and 4-regular, Γ has maximum degree 8 and hence a greedy coloring with at most 9 colors. Let e₀ be the unit vector at coordinate 0. For each color t, let v_t be the vector whose block at variable v equals (1,0,0,1) if v has color t, and zero otherwise, with coordinate 0 equal to zero. Set

    X = e₀ e₀ᵀ + Σ_t v_t v_tᵀ.

Then X₀₀=1 and X₀ᵢ=0 for i≠0. The quadratic moments within each block of four coordinates are those of the matrix I, so the linearized determinant equals 1. Every pair of variables in a constraint has different colors, hence all cross-block quadratic moments vanish. The three linearized bilinear matrix products therefore vanish, as do all their linear right-hand sides. By §3, all local identities of degree ≤2 are satisfied.

Finally, rank(X)≤1+9=10. **For every Y∈SL₂(K)^m, even outside the image, L⁺_H(Y) contains an explicitly computable matrix of rank ≤10.** If we keep only the constraint AB=Y adj(C) per row and the determinants, it suffices to color the graph of pairs (a,b), of degree ≤4: the same construction gives rank ≤6.

Thus linear feasibility, and even the mere existence of a bounded-rank solution, do not decide membership in the image. This does not rule out a polynomial-time rank-one algorithm, give a bound for all rank methods, or establish anything about average-case hardness.

## 5. Uniform consequence, conditional on the repository reduction

Section 1.12 of HOST-MAP (PR #56 branch, commit 2051f2c6f07222ee51dbccf230c157b6daad3d4d) gives an explicit construction of A₅ gadgets and a designed 3-uniform, 4-regular family H*_N for reading an erased bit. The greedy reduction to a unique completion is a uniform polynomial-time reduction provided the described gadgets generate the family in polynomial time. An exact image decider reads the completion in 60 calls; outside the promise the greedy reduction verifies final satisfaction. Using this repository result, a uniform polynomial-time algorithm deciding rank-one feasibility in the spaces L⁺_H(Y) for all these hosts implies P=NP. Conversely, rank-one feasibility is in NP (certificate x or X), hence P=NP implies such an algorithm.

Thus, under this explicit uniform reduction, polynomial-time decidability of this **structured** problem is equivalent to P=NP, with a known solution of rank ≤10 in every case. This does not imply hardness on random hosts or rule out polynomial-time computation of the minimum rank. The object to investigate is the simultaneous compatibility of the local equations under the rank-one requirement, rather than the rank of communication matrices.

Internal source: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/2051f2c6f07222ee51dbccf230c157b6daad3d4d/learning-manufacture/last-gate/HOST-MAP.md (section 1.12).

## Status

Sections 1–4 are arguments on paper, with the exact computation in §3 supplied in Python/NumPy. Section 5 uses the reduction already written in the repository, without a new end-to-end verification of the gadget or its regularization. No commit or Lean build. No proof of P≠NP, P=NP, or NP⊄P/poly.

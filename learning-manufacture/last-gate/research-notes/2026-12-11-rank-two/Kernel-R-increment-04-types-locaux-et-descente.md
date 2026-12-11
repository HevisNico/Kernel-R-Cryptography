# Kernel-R — increment 04: local algebras, descent, and an obstruction to local moves

11 December 2026. **Note for review. No separation or equality result for P and NP.**

Purpose: to tackle the rank-two transformation in increment 03. The two new local lemmas have algebraic proofs, with no assumption that X comes from a point over an extension field. The two counterexamples are checked by `A5-rank2-types-check.py`, run in this pass. No commit or new Lean formalization.

## 0. Notation and dependencies

K=F₄, ω²+ω+1=0, G=SL₂(K). A normalized symmetric matrix X of rank at most 2 decomposes as X=aaᵀ+bbᵀ, with a₀=1 and b₀=0; rank 1 is the case b=0. The 2×2 blocks are A_v,B_v. We use the fifteen local identities of increment 02 for a triple (1,2,3) with target Y:

    det A_i+det B_i=1,
    A₁A₂+B₁B₂=Y adj A₃,
    A₂A₃+B₂B₃=adj A₁ Y,
    A₃Y⁻¹A₁+B₃Y⁻¹B₁=adj A₂.

The rank-two computation and the computation of the lists use increments 01 and 02; the uniform transformation question is defined in increment 03. The repair corollary uses the planted robust rigidity result reviewed by the team, with its actual asymptotic constants and the decoder's correction window. The main lemmas use no mixed rigidity assumption.

### Local gauge

For L₀=I and L₁,L₂,L₃∈G, replace A_i,B_i by L_{i−1} A_i L_i⁻¹,L_{i−1} B_i L_i⁻¹ and Y by Y L₃⁻¹. This preserves all the identities, the block determinants, and the existence of local parameters λ_i. This follows directly since adj is linear and adj(PQ)=adj(Q)adj(P). Thus we can take Y'=I with L₁=L₂=I,L₃=Y. If all the A_i are invertible with determinant 1, we can instead normalize them simultaneously to I by taking L_i=A₁⋯A_i.

## 1. Theorem: an invertible B block forces a local algebra

Suppose B₁ is invertible, after applying the gauge with target I and cyclically rotating the three identities if necessary. Set d₁=det B₁, p₁=det(A₁+B₁)+det A₁+det B₁ (polarization),

    s=p₁/d₁=tr(B₁⁻¹ A₁),
    R_s=K[t]/(t²+st+1), W_i=A_i+tB_i.

The ratio s is gauge-invariant (directly, B'⁻¹A' is conjugate to B⁻¹A). Then **det W_i=1 for every i and W₁W₂W₃=I in R_s**. Transporting back by the inverse gauge gives product Y in the original coordinates.

Proof. In R_s, t²=1+st. The constant coefficient of det W_i is 1. Its coefficient of t is e_i=p_i+s det B_i. By the choice of s, e₁=0: W₁ is invertible with inverse adj W₁. The constant coefficient of W₁W₂ is adj A₃. Write W₁W₂=adj A₃+tE. Taking the constant coefficient in adj W₁(W₁W₂)=W₂ gives

    adj A₁ adj A₃ + adj B₁ E = A₂.

Taking the adjugate of the third local identity (target I) gives

    adj A₁ adj A₃ + adj B₁ adj B₃ = A₂.

Since adj B₁ is invertible, E=adj B₃. Thus W₁W₂=adj W₃. Taking adjugates gives W₃=adj W₂ adj W₁. Hence

    W₂W₃=det(W₂) adj W₁=(1+te₂)(adj A₁+t adj B₁).

Its constant coefficient is adj A₁+e₂ adj B₁. The second identity requires this coefficient to be adj A₁, so e₂=0. We deduce det W₃=1 from W₁W₂=adj W₃ (for 2×2 matrices, det adj W₃=det W₃). This also proves W₁W₂W₃=I. The argument divides only by det B₁ in K and does not assume R_s is an integral domain. ∎

Local consequences:

- For every i with det B_i≠0, the coefficient s_i=tr(B_i⁻¹A_i) equals s. A singular block B_i in this constraint has p_i=0.
- R₀ is the dual-number algebra K[ε]/ε² (ε=t+1); R₁≅K×K, since the roots ω,ω² are distinct; R_ω and R_{ω²} are fields isomorphic to F₁₆ (both polynomials are irreducible).
- For det B_i≠0, the determinant condition for the list of increment 02 is λ²+sλ+1=0. Type 0: only λ=1; type 1: λ=ω or ω²; types ω,ω²: empty list. For det B_i=0 on a constraint with an invertible block, every λ∈K gives det=1 (the matrices may coincide if B_i=0).
- In the graph on vertices with invertible B, joining those that share a constraint, the type s is constant on each component. Singular vertices may be incident to several types.
- On a constraint of type 0 or 1, choosing the same root λ of the polynomial for all three blocks gives a local solution over K (evaluation R_s→K). On a constraint of irreducible type, choosing t gives a solution over the extension field, but there is no choice in the lists of its invertible blocks.

For these constraints, the proof replaces the simple test in increment 01 for whether a point comes from the extension field with a local algebraic necessity. It does not imply the existence of a global s.

## 2. Theorem: unconditional descent on fully singular triples

If det B₁=det B₂=det B₃=0, then **A₁A₂A₃=Y**. This does not assume that a point over the extension exists, and strengthens increment 02, §3.

Proof. The three A_i have determinant 1. Normalize them simultaneously to I using the gauge, and write D=Y(A₁A₂A₃)⁻¹ for the new target and C_i for the transformed B blocks. The C_i are singular. The identities become

    C₁C₂=C₂C₃=D+I=N,
    C₃D⁻¹C₁=I+D⁻¹.

If D≠I, then N is nonzero of rank 1. Since det D=1, det(D+I)=tr D in characteristic two, so tr D=0. Cayley–Hamilton gives D²=I and N²=0. The right-hand side of the third identity is therefore N. From the products C₁C₂=N and C₂C₃=N we deduce that C₂ and C₃ have rank 1, that ker C₂=ker N and im C₂=im N. The product C₃D⁻¹C₁=N forces im C₃=im N. Since N²=0 and N has rank 1, im N=ker N. It follows that C₂C₃=0, contradicting C₂C₃=N≠0. Hence D=I, as claimed. ∎

For every feasible X of rank at most two, let S={v:det B_v≠0}. Form a candidate by setting w_v=A_v off S and w_v=I on S. It belongs to G^n and satisfies all equations disjoint from S. On a 4-regular host, there are at most 4|S| violations. The algorithm is polynomial in the size of X. In particular, if S is empty, inversion is exact, with no call to ROUND or test over the extension field.

**Connection to robust rigidity.** On good hosts and for the nonexceptional witnesses of the reviewed robust rigidity result, if t, the actual number of violations by w, is ≤αm, then d(w,z)≤2t/3. If this distance is within the correction radius of the reference-based decoder in PR #55, that decoder finishes the recovery. For example, it suffices for 4|S| to be below both required budgets. The computation of S does not depend on the witness. This result takes X as given; it does not construct an X with small S from Y alone.

## 3. Global obstruction even when no list is empty

The types can indeed conflict. Let I be the identity, O the zero matrix, and N=E₁₂. Consider two patterns with target I sharing the third variable, whose block is (I,N):

    type 0: A=(O,N,I), B=(I,I,N),
    type 1: A=(diag(1,0), [[0,1],[0,1]], I),
            B=(I, [[1,1],[0,1]], N).

They satisfy the fifteen identities (by direct verification or the accompanying program). The exact local parameter relation of the first is {(1,1,1)}: the determinants force the first two parameters to be 1, and their product forces the third. The relation for the second is {(ω,ω,ω),(ω²,ω²,ω²)}: the determinants of the first two restrict them to the two roots of t²+t+1; comparing the diagonal entries of the product forces the two choices to agree, and the off-diagonal term fixes the third to the same parameter. The program tests exactly the 64 choices for each pattern. All three lists in each pattern are nonempty, and both relations are affine. Yet the two patterns impose disjoint sets of parameters at the shared vertex. The original instance is satisfiable (I everywhere).

Explicit simple 4-regular host: four centers c_0,...,c_3, four vertices a_{s,i}, and four vertices b_{s,j} for s,i,j∈{0,1}. For each s,i,j,k∈{0,1}, include a constraint (a_{s,i},b_{s,j},c_{(2i+j+k) mod 4}) with target I. The 16 supports are distinct, and each vertex has degree 4. Give the a and b vertices the blocks of the two patterns according to s, and the c vertices the shared block (I,N). The matrix X=aaᵀ+bbᵀ (with a₀=1,b₀=0) has rank exactly two. Each list and each local relation is nonempty, but no global choice in the product of the lists is possible. The accompanying program checks regularity, simplicity, the local identities, and incompatibility at each of the four centers.

This does not contradict ROUND: Gaussian elimination does detect the inconsistency. It refutes the hope that checking that every list, or even every local relation, is nonempty suffices to guarantee rounding on a YES instance. This is a constructed counterexample, with no claim about its frequency under the planted distribution.

## 4. Obstruction to rank-preserving descent by small moves

Lemma. Let (A,B) and (A',B') be two canonical pairs for feasible normalized matrices of rank ≤2 for the same word Y. Let D be the set of vertices where the pair of blocks differs. If a constraint meets D exactly at v and at least one of its two other B blocks is invertible, a contradiction follows.

Proof. In one of the three bilinear identities, the block at v occurs only on the right-hand side, via the adjugate and multiplication by Y or Y⁻¹. Since the other two block pairs have not changed, A'_v=A_v. In one of the two remaining identities, subtract the old identity from the new one; what remains is a product of B'_v+B_v with an invertible neighboring block, possibly with Y⁻¹ between them. The product vanishes, so B'_v=B_v. ∎

Suppose all B_v are invertible at the starting point. On a host in which every nonempty set D of size ≤κn is met exactly once by at least one constraint (for example, the 11/4 expansion used in robust rigidity implies this), every other feasible normalized matrix of rank ≤2 differs from the starting point on **more than κn canonical blocks**. No feasible first step of rank ≤2 can change o(n) blocks. This gives no bound on the number of operations of a general algorithm: a global change or a temporary increase in rank remains possible.

Explicit starting point, on any host with distinct variables in each triple, for Y_j=I everywhere:

    A=[[0,0],[ω,1]], B=[[0,1],[1,0]] at every vertex.

In R_ω, W=A+tB has determinant t(ω+t)=1 and trace 1. Cayley–Hamilton gives W²+W+I=0, hence W³=I. Projection onto the constant coefficient gives an X feasible for the fifteen identities. Alternatively, check directly that det A+det B=1 and A²+B²=adj A. All B blocks are invertible, and the lists are empty because λ²+ωλ+1 is irreducible over K. The all-I witness exists, so rank one is possible. On an expanding host, it is separated from the starting point by the block distance above. The word Y=I is exceptional: there is no contradiction with robust rigidity for typical witnesses or with an algorithm that would immediately recognize I.

## 5. Summary and status of Question D

- Two positive deterministic results: an exact local classification into quadratic algebras whenever a B block is invertible, and direct descent on constraints with all B blocks singular. They require no enumeration, supplied extension, or assumption on the host. They give a new approximation algorithm starting from an already feasible matrix when few B blocks are invertible.
- Two explicit obstacles to rank-two transformations: global incompatibility of types even though all local lists are nonempty, and isolation in the graph of modifications to small sets of blocks. They do not rule out a global transformation, a method that temporarily uses higher rank, or an entirely different approach.
- No uniform algorithm has been proved to take a supplied X₀ to a useful X, or one with sufficiently few invertible blocks, on every YES instance. On the constructed hosts in Nicolas's reduction, such a method (with verification) could give P=NP, subject to review of the full reduction. A bound on local moves does not prove P≠NP.

Exact check actually run: `A5-rank2-types-check.py`. The two algebraic proofs are on paper. The repository and Lean modules were not modified. The NP-completeness result with a supplied rank-two matrix, announced by Nicolas, was not rechecked in full here.

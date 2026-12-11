# Kernel-R — increment 05: the diagonal, exact Newton linearization and a lift to five directions

11 December 2026. Note for review. **No resolution of P versus NP.** This document continues increments 02–04 and follows up on Nicolas's feedback: the existence of a good rank-two certificate does not provide a way to compute it, and fixing a diagonal can exclude the witness. We identify a new computable subproblem with an exact criterion. Constructing the right diagonal remains open.

## 0. Setting and conventions

K=F₄, G=SL₂(K)≅A₅. H is a host of ordered triples (with distinct variables in each constraint), and Y_j∈G. An assignment U must satisfy U₁U₂U₃=Y_j at each triple. For symmetric moment matrices X normalized by X₀₀=1, the fifteen local identities are those of increment 02: the three determinant identities and the twelve coordinates of the matrix identities below,

    A₁A₂+B₁B₂ = Y adj(A₃),
    A₂A₃+B₂B₃ = adj(A₁) Y,
    A₃ Y⁻¹ A₁+B₃ Y⁻¹ B₁ = adj(A₂),
    det(A_i)+det(B_i)=1,

when X=aaᵀ+bbᵀ, a₀=1, b₀=0. The blocks of a,b are A_v,B_v. We allow rank at most two: at rank one, the witness is already available. The condition “rank exactly two at a fixed diagonal” is more restrictive. Our objective is to reconstruct a witness, for which there is no need to produce a certificate of rank exactly two. All proofs below concern the fifteen explicit identities. They assume neither that these exhaust the local degree-two identities nor that the host is random or expanding.

Internal references: `Kernel-R-increment-02-arrondi-affine-rang2.md` (ROUND), `Kernel-R-increment-03-question-de-descente.md` (existence of good certificates), `Kernel-R-increment-04-types-locaux-et-descente.md` (local types). Nicolas's announced result on constructed hosts with a supplied rank-two certificate remains subject to his review. Our deterministic theorems do not require it.

## 1. The diagonal encodes a Newton linearization exactly

For every i, set d_i=√X_ii (the unique square root in K). Thus d₀=1. For every feasible X of rank ≤2, its canonical decomposition (Schur complement) gives d=a+b. In characteristic two:

    X = ddᵀ + dbᵀ + bdᵀ,   b₀=0.                 (1)

Conversely, for each b with first coordinate zero, (1) has the prescribed diagonal d_i² and rank ≤2, since X=(d+b)(d+b)ᵀ+bbᵀ. Its rank is two if and only if b≠0, since d₀=1 and b₀=0 ensure independence in this case. One can recover b as X_{:0}+d.

For any polynomial F of degree ≤2 in the coordinates other than 0, evaluating its matrix linearization at X gives exactly

    F(d) + dF_d(b),                              (2)

where dF_d is the formal differential and coordinate 0 remains fixed. To prove this, consider the monomials: a product x_i x_j gives d_i d_j+d_i b_j+b_i d_j, a coordinate x_i gives d_i+b_i, and a constant stays unchanged. The differential of a square vanishes. This also proves that the set of b compatible with a fixed diagonal is affine and computable by Gaussian elimination. The diagonal therefore gives a point at which the first-order expansion of the system is consistent. It need not solve the system itself.

From here on, we impose the new hypothesis **D_v∈G at every vertex**, where D_v is the block of d. This restricts the diagonal and does not follow in general from rank-two feasibility. Set C_v=B_v D_v⁻¹. Linearizing the determinant imposes tr(C_v)=0. The space L=sl₂(K) of trace-zero matrices has dimension 3 over K.

## 2. Exact classification of one equation with diagonal in G

For a constraint j=(v₁,v₂,v₃), write D_i=D_{v_i}, P₀=I, P_i=D₁⋯D_i and T=Y_j P₃⁻¹. Normalize by M_i↦P_{i−1} M_i P_i⁻¹. The diagonal blocks become I, the target becomes T, and the correction blocks become

    C_i' = P_{i−1} C_{v_i} P_{i−1}⁻¹.

With A_i'=I+C_i' and B_i'=C_i', the fifteen identities become tr(C_i')=0 and, dropping primes,

    I+C₁+C₂ = T(I+C₃),
    I+C₂+C₃ = (I+C₁)T,
    T⁻¹+C₃T⁻¹+T⁻¹C₁ = I+C₂.                    (3)

In characteristic two, the adjugate of a trace-zero matrix is the matrix itself. The identities transform as in increment 02, §1.3, here with a diagonal that need not be a solution. Substituting Y=I before normalization would be incorrect.

**Theorem 1.** The solutions of (3) in L³ are exactly the following:

- T=I: C₁+C₂+C₃=0, with no further restriction.
- T≠I, T²=I: write N=T+I. Then C_i=c_i N, c_i∈K, with c₁+c₂+c₃=1.
- For every other T there is no solution.

Proof. The first case is immediate. In the second, N²=0 and N≠0. Equation (3) gives

    N C₃ = C₁ N = C₃ N + N C₁,
    C₁+C₂+C₃=N+NC₃.

Conjugate all matrices simultaneously to put N=E₁₂. Write C_i=[[a_i,b_i],[c_i,a_i]]. The equality NC₃=C₁N forces c₁=c₃=0 and a₁=a₃. Hence C₃N+NC₁=0 and NC₃=0, which gives a₁=a₃=0. The second equation gives C₂=N+C₁+C₃. This yields exactly the stated form, and substitution into (3) proves the converse.

In the last case, tr(T)≠0, so T has two distinct eigenvalues λ,λ⁻¹ in an extension of K. Diagonalize T and apply the same change of basis to the C_i, preserving their traces. Comparing the two diagonal entries in the first equation of (3) forces 1+a₃=0 and then a₁+a₂=1. The second equation forces a₁=1, a₂+a₃=1, hence a₂=0. Comparing diagonal entries in the third equation now gives T⁻¹=I, a contradiction. ∎

In particular, **a diagonal in G compatible with a rank-two certificate can violate a constraint only with an involutive residual**. This condition is necessary. For global feasibility, the C_v must also satisfy all transported equations of (3). Elimination on 3n unknowns over K tests this in polynomial time.

Independent check: the script `A5-diagonale-lift-check.py` enumerates 60·64²=245 760 choices of T,C₁,C₃. The first equation fixes C₂, and the script checks the trace and the other two equations. It finds 4 096 feasible configurations for T=I, 240 in total for the 15 involutions, and zero for the other targets. All agree exactly with Theorem 1.

## 3. Good certificates at a fixed diagonal and their equivalence to nilpotent corrections

Call a certificate of rank ≤2 “good” if its lists {A_v+λ B_v: λ∈K, det=1} contain a global witness. For a diagonal D in G, these lists are also {D_v+t B_v: t∈K, det=1}, with t=λ+1. Since tr(C_v)=0,

    det(D_v+t B_v)=1+t² det(C_v).

Thus a nonzero correction that yields a group element must be nilpotent. More precisely, if U_v is an element of the list, E_v=U_v D_v⁻¹+I=t_v C_v satisfies E_v²=0 (Cayley–Hamilton), and tr E_v=det E_v=0. This observation is local. It does not allow an arbitrary choice of U from the unions of lists obtained by varying b.

**Theorem 2.** For a diagonal D in G, the following conditions are equivalent:

(a) There exists a good certificate of rank ≤2 with diagonal d_i².

(b) There exists a solution of the linear equations of Theorem 1 (after transport on each triple) in which every C_v is nilpotent, including zero.

Proof of (a)⇒(b). Start with a good certificate and a witness U in its lists, and replace each C_v by E_v=t_v C_v. In the normalized coordinates of each triple, E_i'=P_{i−1} E_{v_i}P_{i−1}⁻¹ is nilpotent and the product (I+E₁')(I+E₂')(I+E₃')=T. If T≠I, Theorem 1 forces the C_i', and therefore the E_i', to be multiples of N. Their factors multiply to T exactly when their sum is N. If T=I, the three factors I+E_i' are involutions or I. The product of the first two is the inverse of the third, which is its own inverse, so the first two commute. Two commuting nonzero 2×2 nilpotents are proportional (put the first in the form E₁₂ and compute its centralizer). Thus the three E_i' lie on a common line, with zeros allowed, and their sum vanishes. The corrections E therefore satisfy the linear conditions of Theorem 1 and are all nilpotent.

Proof of (b)⇒(a). Construct B_v=C_v D_v, then construct the certificate (1). Theorem 1 gives feasibility. For a satisfied triple T=I, three nilpotents whose sum is zero lie on a common line: if C₁,C₂ are nonzero and nonproportional, put C₁ in the form E₁₂. The lower-left entry of C₂ is then nonzero, so det(C₁+C₂)=tr(C₁C₂)≠0, contradicting nilpotence of C₃. For a violated triple, (3) forces the common direction. All cross-products of the three nilpotents therefore vanish, and the product of the I+C_i' is I+ΣC_i'=T. The assignment U_v=(I+C_v)D_v=D_v+B_v is a genuine witness and belongs to the lists. ∎

The proof provides a way to select b from all linearly compatible b **if** one can choose a solution with nilpotent blocks. Without restrictions, this last problem goes beyond ordinary linear algebra.

## 4. Exact linear lift to the five nilpotent directions

L=sl₂(K) has 64 elements, exactly 16 of them nilpotent, including zero. For each nonzero nilpotent, im=ker is a line in K². For each of the |P¹(K)|=5 lines, exactly 3 nonzero nilpotents have this line as their image and kernel (the nonzero multiples of a representative). Thus choosing a nilpotent correction amounts to choosing at most one of five directions and a scalar in K.

Let W=K⁵ have basis e_ℓ indexed by the five lines, and choose a square-zero representative N_ℓ≠0 for each line. Define π:W→L by π(e_ℓ)=N_ℓ. Conjugation by g∈G sends N_ℓ to c(g,ℓ)N_{gℓ} for a unique c(g,ℓ)∈K*. This gives an exact monomial representation

    R(g)e_ℓ=c(g,ℓ)e_{gℓ},   π R(g)=Ad(g)π.

Introduce ξ_v∈W for each vertex. A nilpotent correction has a unique encoding ξ_v of support ≤1 (including zero). For each triple j, add the five linear equations

    Σ_{i=1}^3 R(P_{i−1}) ξ_{v_i}=s_j,           (4)

where s_j=0 if T_j=I, and s_j is the unique encoding of N_j=T_j+I if T_j is a nontrivial involution. In the latter case, add linear equations restricting the support of each of the three R(P_{i−1}) ξ_{v_i} to the direction of N_j. If T_j is neither I nor an involution, reject the diagonal immediately.

**Theorem 3.** The lifted linear system (4), with the linear restrictions above, has a solution with at most one nonzero coordinate in each block ξ_v if and only if the diagonal D admits a good certificate of rank ≤2.

Proof. By Theorem 2, the transported nilpotents lie on a common line on each satisfied triple, and on the line of N_j on each violated triple. Their encodings satisfy (4). Conversely, π projects any solution with support ≤1 per block to nilpotent corrections satisfying all conditions of Theorem 1 (for T≠I the direction restrictions are included). Apply Theorem 2. ∎

In W, the support constraint ≤1 is nonlinear. It is the only additional condition in this lift. Dropping it would give a relaxation rather than a general SAT algorithm.

## 5. Exact algorithm for a fixed diagonal and small nullity

Construct (4), check consistency by Gaussian elimination, and compute its nullity k after imposing the linear restrictions from the violated triples. If the system is inconsistent, the diagonal cannot support a good certificate. Otherwise, enumerate the 4^k points of the affine solution space and test the support of each block. For each point that passes, compute C_v=πξ_v and U_v=(I+C_v)D_v, then verify U. If no point passes, the diagonal admits no good certificate of rank ≤2. Theorem 3 justifies both answers. If k=0, only one point needs testing. If k=O(log n), the total running time is polynomial. For bounded-degree hosts with m=O(n), the naive dense cost is O(n³+4^k n²) operations in K (including computation of a particular solution and a kernel basis). In general, replace n³ by a polynomial in n+m.

In this regime, the test selects among **all** certificates at the fixed diagonal, extending beyond ROUND on the initial certificate. One can also apply it directly to a proposed candidate diagonal D, without X₀. It does not choose D.

The homogeneous system underlying (4) has a matrix with 5m rows and 5n columns, with monomial blocks at the incidence positions. If this matrix has full column rank, the complete system has nullity zero for every Y (for this H and D). For example, take D=I everywhere. Then R(P)=I and the matrix consists of five copies of the incidence matrix. If the latter has full column rank over K, the test is polynomial. This does not imply that D=I is a good choice for arbitrary targets. In particular, a target of order 3 or 5 causes immediate rejection of the diagonal.

## 6. Rank checks and exact scope

The accompanying script verifies the 18 000 composition equalities of R(g) on the five directions for g,h∈G. It also samples simple 3-uniform, 4-regular hosts using the configuration model with rejection, and samples D independently and uniformly from G^n (these are neither diagonals supplied by a YES instance nor diagonals chosen after observing Y). The pseudorandom generator is seeded with 20261211. Exact elimination over K gave the following results, without the additional constraints from involutive residuals:

| n | number of draws (H,D) | nullities |
|---:|---:|---|
| 30 | 6 | 0,0,0,0,0,0 |
| 60 | 6 | 0,0,0,0,0,0 |

These 12 trials provide **no** probabilistic proof of full rank, much less a uniform proof for D chosen as a function of Y. They test whether a small-nullity regime can occur in practice. The example sizes establish nothing about asymptotic expansion constants.

## 7. Connections and limitations

- The existence of a good certificate obtained by adding bbᵀ to a witness, noted by Nicolas and in increment 03, does not supply the diagonal. Our test handles a proposed diagonal in G even when several certificates incompatible with a witness are known for that same diagonal.
- If the lift returns a witness, direct computation gives the erased bit and the transports of R. If a diagonal search produces only an approximate witness, one would have to measure the violations and separately apply the robust rigidity and repair results for R under their own hypotheses. We claim no additional approximation theorem here.
- Theorems 1–3 do not cover general diagonals (blocks of determinant different from 1). Choosing a good diagonal in polynomial time, even in G^n, and bounding the nullity for diagonals computed from Y remain open. The support constraint ≤1 may itself be difficult when the nullity is large.
- The equivalence between P=NP and the general construction on NP-complete hosts with a supplied rank-two certificate depends on validation of the reduction Nicolas announced. This note provides neither that construction nor a lower bound. The fixed-diagonal result gives a test and an algorithmic reduction. It does not prove P=NP or P≠NP.

Algebraic proofs on paper, finite Python check executed, no commit or Lean build. No new literature search.

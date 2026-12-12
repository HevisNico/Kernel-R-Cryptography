# Kernel-R — increment 07: the exact two-direction boundary, projection, and regularization

11 December 2026. **Note for review; no resolution of P versus NP.** This increment addresses Nicolas's observation about NP-completeness with the identity diagonal and two nilpotent directions. It builds on increments 05 and 06, independently checks the reduction using explicit gadgets, and gives two deterministic algorithmic improvements. The general arguments are on paper. The accompanying checker was run. No commit or Lean build.

## 0. Precise setting and distinction between the problems

K=F₄, G=SL₂(K)≅A₅; H is a host of ordered triples on distinct vertices, and the word Y prescribes the product of each triple. Consider the system of fifteen local identities from increments 02–05: three determinants and the twelve coordinates of

    A_a A_b + B_a B_b = Y_j adj(A_c),
    A_b A_c + B_b B_c = adj(A_a) Y_j,
    A_c Y_j⁻¹ A_a + B_c Y_j⁻¹ B_a = adj(A_b),
    det(A_i) + det(B_i) = 1.

For a normalized matrix X=aaᵀ+bbᵀ with a₀=1 and b₀=0, the blocks of a,b are A_i,B_i. The identity diagonal means that d=a+b has block I at every vertex, and d₀=1. In this case B_i=C_i and A_i=I+C_i. Feasibility imposes tr(C_i)=0. Increment 05, §2, gives exactly the following conditions for the targets considered here:

- Y_j=I: C_a+C_b+C_c=0.
- Y_j=I+N with N²=0, N≠0: C_a,C_b,C_c lie in K N and their sum is N.

A “good certificate with the identity diagonal” means a feasible matrix of rank ≤2 whose lists {A_i+λ B_i : λ∈K, det=1} contain a global witness. Increment 05, Theorems 2–3, establishes equivalence with the existence of corrections C_i satisfying the above relations, all of them nilpotent, including zero. Indeed, if three trace-zero nilpotents sum to zero, the nonzero ones have the same direction, so the cross products vanish. A row with an involutory target already imposes this direction. Thus U_i=I+C_i is a witness and belongs to the list of the corresponding certificate. Conversely, any witness from the lists gives nilpotent corrections. On a row with target I the three involutions or identities have product I, so they commute and have the same direction when nontrivial. On an involutory row, the corrections of the initial certificate already lie in the direction of the residual, and the product determines their sum.

We fix **the diagonal of all the certificates sought**, not the first column or the column space of the supplied X₀. Rejecting the identity diagonal does not in general rule out satisfiability of the unrestricted group instance. The results here should therefore not be presented as a new reduction from SAT to membership in Im F_H alone, or as a proof of P≠NP.

Fix the two directions

    R = E₁₂,    B = E₂₁.

All targets used in the reduction are I, I+R or I+B, with coefficient 1. The matrices and the supplied certificate will even be defined over F₂⊂F₄.

## 1. Exact reduction to two binary affine spaces

A nonzero nilpotent correction belongs to a unique direction of P¹(K). For a good certificate, encode the corrections using the five-direction lift of increment 05. With the identity diagonal, all transports are the identity. In a row with target I, the encodings sum to zero. In a row with target I+R (respectively I+B), they are supported on R (respectively B) and sum to the vector of that direction.

Projection onto the two coordinates R,B preserves these equations and the support constraint ≤1 exactly. In particular, even though the definition of a good certificate allows all five directions, the other three are never needed for the targets in this subproblem. This projection should not be confused with an arbitrary projection of the nilpotent matrices in sl₂: it acts on the five-coordinate encodings, where it deletes entire coordinates.

In the two directions, a correction has the form C_v=r_v R+b_v B and det C_v=r_v b_v. Thus the equations are two independent linear systems

    M_R r = u,      M_B b = v,
    r_i b_i = 0 for each i.                              (1)

The matrices M_R and M_B include the incidence sums of the triples and the zero-coordinate restrictions for rows that impose the other direction. For example, a row with target I+R imposes r_a+r_b+r_c=1 and b_a=b_b=b_c=0. The blue case is symmetric. A row with target I imposes zero sum in both colors.

For binary right-hand sides, (1) has a solution over F₄ if and only if it has one over F₂. Indeed, choose the F₂-linear map p:F₄→F₂ defined by p(1)=1, p(ω)=0. Applying p to each coordinate of the two vectors preserves the equations (all coefficients and right-hand sides are binary) and does not enlarge the supports. It therefore introduces no conflict. Conversely, F₂⊂F₄. One must not use the trace F₄→F₂, which sends 1 to 0.

The argument works over any finite field of characteristic 2 by choosing an F₂-linear form fixing 1. In particular, the hardness proved below does not depend on the nonsolvability of A₅: the same identity-diagonal certificate problem is hard over SL₂(F₂)≅S₃. This is consistent with the repository's algorithms for random S₃ hosts.

## 2. A single axis: the supplied matrix directly yields a witness

**Theorem.** With the identity diagonal, if all targets are I or I+tN for a fixed nilpotent direction N≠0, t∈K, any supplied feasible matrix X₀ of rank ≤2 suffices to reconstruct a genuine witness in the lists of a good certificate with the same diagonal, without Gaussian elimination.

Proof. Read the corrections C_v from the first column of X₀: b=X₀e₀+d. They have trace zero. Choose a K-linear projection P:sl₂(K)→K N fixing K N (a linear form f with f(N)=1 gives P(C)=f(C)N). Replace C_v by P(C_v). On rows with target I, the zero sum is preserved. On the other rows, the original corrections already lie in K N and sum to tN, so they do not change. The projected corrections are nilpotent, and their pairwise products vanish. The letters U_v=I+P(C_v) belong to G and satisfy all public equations exactly. They give a good certificate by the Newton construction.

If a target differs from I, at least one correction is nonzero, so the new certificate has rank exactly two. If all targets are I, the constant witness I works. The projection may then yield a rank-one certificate; we do not claim that a good certificate of rank exactly two exists with this same diagonal in that case. Rank one suffices for reconstruction. ∎

Starting from the first column and the public word, the computation takes linear time in n+m with a factored representation or direct access to the entries. Reading an explicit dense matrix and checking its format can cost O(n²). Without X₀, Gaussian elimination suffices to find a solution of the one-axis system if one exists. This improvement complements Nicolas's observation: no small-nullity assumption is needed.

## 3. Two axes: an independent reduction from 3-SAT

**Theorem.** The following problem is NP-complete: given a simple, 3-uniform, 4-regular host, all targets among I,I+R,I+B, and a supplied normalized feasible matrix X₀ of rank exactly two with the identity diagonal, decide whether a good certificate exists with that same diagonal. The new certificate can be required to have rank exactly two. All entries of X₀ can be binary.

We give an explicit reduction without using Nicolas's regularization material, which was not supplied. Each variable of the instance is a correction encoded as red, blue, zero (or, for the linear relaxation only, red+blue). The three types of triples are those of §1. All values in the construction are binary, meaning coefficients 0 or 1 on R and B, not that the correction matrices are all invertible.

### 3.1. Elementary gadgets

**Forced zero.** Introduce a vertex o and four fresh vertices r₁,r₂,b₁,b₂. Add the two triples

    (o,r₁,r₂) : I+R,
    (o,b₁,b₂) : I+B.

The first forces o to be red or zero, the second blue or zero. Hence o=0 even in the relaxation. There is an explicit extension: r₁=R,r₂=0,b₁=B,b₂=0.

**Boolean variable.** For each x_i, take two vertices p_i,q_i. With the forced zero o, add

    (p_i,q_i,o) : I+R.

The two vertices are red or zero and their coefficients sum to 1. Over F₂ they encode exactly the indicators that the two literals are false: p_i=(1-x_i)R, q_i=x_i R.

**Clause.** For a clause with three literals ℓ₁,ℓ₂,ℓ₃, introduce three choice vertices b₁,b₂,b₃ and three fresh vertices h₁,h₂,h₃. Let r_{ℓ_i} be the vertex p_k or q_k associated with the literal. Add

    (b₁,b₂,b₃) : I+B,
    (r_{ℓ_i},b_i,h_i) : I,  for i=1,2,3.

The first row forces at least one blue choice (odd parity). The other three impose h_i=r_{ℓ_i}+b_i. The nilpotence condition at h_i forbids exactly the conflict r_{ℓ_i}=R and b_i=B. Consequently, every blue choice is associated with a true literal. The binary projection of §1 also justifies this reasoning if an initial solution uses ω and ω² or the other directions.

### 3.2. Correctness and supplied certificate

If the formula is satisfiable, choose p_i,q_i according to a satisfying assignment. In each clause choose a single true literal, set its vertex b_i to B and the other two to zero, and take h_i=r_{ℓ_i}+b_i. Every correction is nilpotent, and all triples are satisfied. Conversely, any solution with support ≤1 yields, after the projections of §1, a satisfying Boolean assignment: at least one literal of every clause is chosen and true.

**Without knowing whether the formula is satisfiable**, set x_i=0 for all i, choose the first literal of every clause, and compute h_i by the red+blue sum. This satisfies all the linear equations; some h_i may equal R+B, which has trace zero but is not nilpotent. This is a relaxation, not a genuine witness. Assignments for the zero gadgets are explicit. Define d=(1,I,...,I), b=(0,C₁,...,C_n) by vectorizing the blocks, and set

    X₀ = ddᵀ + dbᵀ + bdᵀ.

This gives X₀=(d+b)(d+b)ᵀ+bbᵀ. It is symmetric, X₀₀=1, its diagonal is d_i², and it has rank exactly two because b≠0 (the zero gadget has a row with target I+R or I+B) and b₀=0,d₀=1. The linear relations just verified imply the fifteen feasibility identities by Theorem 1 of increment 05 (or by direct substitution of A_i=I+C_i, B_i=C_i). All of this is computable in polynomial time, including explicitly writing the dense matrix. The certificate can also be supplied on NO instances.

The reduction remains correct if a clause contains repeated literals: the choice and h vertices are fresh and distinct. In any case one can start from 3-SAT with three distinct variables per clause. Every triple has three distinct vertices.

### 3.3. Degree reduction preserving both types of solution

The initial gadget may have high-degree vertices (notably o). For each vertex v, replace its occurrences by fresh vertices v₁,...,v_d. Impose successive equalities v_i=v_{i+1} using triples (v_i,v_{i+1},o_i) with target I, where the gadget of §3.1 forces o_i to zero, with fresh auxiliaries for each i.

These equalities are necessary both in the linear relaxation and for nilpotent solutions. An initial solution extends by copying each correction and taking the explicit extensions for the zeros. Conversely, the copies are equal and recover an initial solution. Each occurrence copy has degree at most three (one original occurrence and two equalities); each new zero has degree three; the four auxiliaries of each zero have degree one. The number of vertices and triples remains linear in the size of the initial gadget. The triples have distinct supports because the occurrences, zeros and auxiliaries in the chains are fresh.

### 3.4. Regularization to degree four

Let J be the new host of maximum degree three, on N vertices. Make four disjoint copies J^(1),...,J^(4). For each vertex v of J of degree d_v, and for each of its 4-d_v missing slots, introduce a fresh pair p,q and the four triples

    (v^(k),p,q) : I,  k=1,2,3,4.

Each copy of v reaches degree four and each vertex p,q has degree four. The supports are distinct; a fresh pair is shared only by its four triples. Each triple has three distinct variables. If J has a solution (nilpotent or relaxed), give the four copies the same correction and choose p=C_v, q=0. The four new rows sum to zero and, in the nilpotent case, all corrections remain nilpotent. Conversely, restriction to one copy of J gives a solution of the corresponding problem before regularization. In fact the four copies of v are forced to be equal, since v^(k)+p+q=0. The new targets are all I. The supplied certificate extends explicitly by the same procedure and retains rank two.

The number of vertices and triples is linear in that of J. This completes the general reduction, with simplicity and 4-regularity. The problem is in NP: the global nilpotent correction is a witness of size O(n), and the feasibility identities and rank of the supplied X₀ can be checked in polynomial time. Since a nontrivial target is always present, a nilpotent solution necessarily produces a certificate of rank exactly two. ∎

**Clarification.** The NP-complete problem here is the existence of a good certificate *with the prescribed diagonal*. We do not show that an instance obtained from an unsatisfiable formula has no group witness outside the lists of this diagonal. The reduction is not used to claim a new hardness result for Im F_H without the diagonal condition.

## 4. Two-axis algorithm: small nullity in one color suffices

With the identity diagonal, solve the two systems in (1) separately. If they are inconsistent, reject. Otherwise let A_R,A_B be their affine spaces, with dimensions k_R,k_B over the field of computation. Enumerate all elements of the lower-dimensional space. For each r∈A_R (if k_R≤k_B), impose b_i=0 for i∈supp(r), then solve the augmented blue system by Gaussian elimination. If this succeeds, r,b have disjoint supports and yield a genuine witness. If no r works, reject. The algorithm is exact: any global solution necessarily contains one of the enumerated r. Proceed symmetrically if k_B<k_R.

Cost: O(q^{min(k_R,k_B)} poly(n+m)), q=|K|. For binary targets, §1 allows computation over F₂, hence O(2^{min(k_R,k_B)} poly(n+m)), with dimensions computed over F₂. Logarithmic nullity in just one color suffices, even if the other's nullity is linear. More generally, one may fix the values of one candidate color and test compatibility by a single elimination, without enumerating the solutions for the second color. This result does not address searching for a general diagonal or transports that mix the colors.

## 5. Quantitative link with increment 06: why the constructed hosts fall outside the random-host theorem

In the regularization of §3.4, each pair p,q has exactly the same column in the incidence matrix M of the final host. Hence e_p+e_q∈ker M over every field of characteristic two. The vectors obtained from distinct pairs are independent (disjoint supports).

Let P be the number of regularization pairs. Since J has maximum degree three, P=Σ_v(4-d_v)≥N. The new host has n=4N+2P vertices, so P≥n/6. Thus

    dim ker M ≥ P ≥ n/6.

With the identity diagonal, the homogeneous five-direction lift of increment 06 consists of five copies of M. Its nullity is at least 5P≥5n/6. Moreover, vertices p,q meet only rows with target I, so the restrictions of the involutory rows do not eliminate any of these vectors. For each of the red and blue systems, the nullity itself is at least P. These are artificial degrees of freedom caused by the shared pairs; their presence alone does not prove computational hardness. In particular, removing them by a different regularization could change the algorithmic parameters.

The pairs {p,q} are also small stopping sets: every row that meets one vertex meets the other. They therefore violate the distance hypothesis of increment 06. The uniformly bounded nullity proof for good random hosts and NP-completeness on constructed hosts are entirely consistent. This explanation is deterministic and does not assume P≠NP.

## 6. Checks performed

The standalone script `Kernel-R-increment-07-deux-directions-check.py` was run. It contains the gadgets of §3, occurrence equality and regularization, and an exact binary solver that enumerates the lower-dimensional affine space and uses Gaussian elimination in the other.

It tests the 256 subsets of the eight signed clauses on three distinct variables (255 satisfiable and one unsatisfiable). It compares the solver on the initial gadget against exhaustive search over the formula's eight assignments. For **each** formula, it then constructs the regularized host and checks simplicity, degrees and all fifteen local identities of the supplied certificate, including on the NO instance. For the 255 YES cases, it separately constructs the nilpotent witness, extends it to the same regularized host, and checks all its public products and identities. Correctness of the reduction for NO cases after regularization rests on the restriction proof of §3, not on exhaustive search in the large hosts.

Actual output:

    256 formulas: 255 SAT, 1 UNSAT; disjoint binary solver agrees on all.
    All 256 supplied relaxations checked after regularization; 616448 total triples.
    Maximum regularized host: n=3294, m=4392.
    All SAT witnesses checked after regularization, including 15 local identities.
    Every regularized host simple, 4-regular; padding-pair count >= n/6.

The rank-two matrices are checked through their factorization and the local identities, without materializing dense matrices for each test. Their rank follows from b₀=0,d₀=1,b≠0. The binary matrix products are computed exactly; they agree with those over F₄ on the subfield F₂. These are finite checks, separate from the general proof. No claim of originality in the literature or of Lean verification.

## 7. Conclusion and status of P versus NP

- Nicolas's observation is confirmed by an independent reduction covering the gadgets and their regularization, under the deterministic equivalences of the framework in increment 05 (explained again in §0).
- With one axis, projecting a supplied matrix directly yields a genuine witness. Two axes suffice for NP-completeness of choosing nilpotent corrections with the identity diagonal, even with all data in F₂. This hardness is therefore not specific to A₅.
- The requested bit or witness is computable once a disjoint-support solution is found. We do not know how to produce such a solution in polynomial time in general. Small nullity in one color suffices, and the random-host theorem of increment 06 remains applicable within its own domain. Nothing justifies extending that domain to the hosts in this reduction.
- A polynomial-time algorithm solving the two-direction problem of §3 on all its inputs would give P=NP. A proof that no polynomial-time algorithm solves it would give P≠NP. We have neither such an algorithm nor such a lower bound. In particular, a counterexample to rounding a given matrix does not prove a lower bound for all algorithms, and the existence of a good matrix does not give a construction.

**Internal references:** `Kernel-R-increment-05-diagonale-newton-et-cinq-directions.md`, §§1–5; `Kernel-R-increment-06-nullite-uniforme.md`, §§1–3; red/blue observation supplied by Nicolas on 11 December 2026. No new literature search.

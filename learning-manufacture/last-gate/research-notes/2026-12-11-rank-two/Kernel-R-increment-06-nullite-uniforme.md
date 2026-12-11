# Kernel-R — increment 06: uniform nullity of the lift and a polynomial test for any diagonal

11 December 2026. **Proof on paper under the repository's random model. No resolution of P versus NP.** This increment establishes the small-nullity condition of increment 05 on good random hosts, simultaneously for all diagonals in A₅, including adversarial choices. It does not choose the diagonal or automatically apply to the constructed hosts of the SAT reduction with a supplied rank-two certificate.

## 1. Precise setting

K = F₄, G = SL₂(K), |G| = 60. H is a host with n vertices and m = 4n/3 ordered triples, drawn from the 4-regular configuration model conditioned on simplicity. Each triple has three distinct variables. We use the product convention of HOST-MAP: F_H(z)_j = z_a z_b z_c. Fix κ > 0 such that, with high probability, no nonempty set of at most κn variables is a stopping set (a set that each constraint meets either zero times or at least twice). For example, κ = 1/100 suffices by the count in §1.13, without using the numerical threshold in §1.7. The theorems below can also be read on the event that there are no small stopping sets.

By increment 05, §4, W = K⁵ has a basis e_l indexed by the five lines of K² and a monomial representation R : G → GL(W). It satisfies πR(g) = Ad(g)π, where π(e_l) = N_l is a nonzero representative of the nilpotent direction l. For a diagonal D ∈ G^n, introduce the linear map

    L_{H,D} : W^n → W^m,
    (L_{H,D} ξ)_j = ξ_a + R(D_a) ξ_b + R(D_a D_b) ξ_c.       (1)

Equation (1) omits the additional restrictions imposed by the involutive residuals in increment 05. Adding them can only reduce the nullity of the full system. The definition is independent of Y.

## 2. Uniformly bounded nullity theorem

Let h = 4 ln 60 + 1, ε = exp(-2h/κ), M = ceil(1/ε), and t = 5M + 1. All these quantities are constants fixed before n.

**Theorem.** With probability 1-o(1) over H, the following holds simultaneously for all diagonals D ∈ G^n:

    dim_K ker L_{H,D} ≤ t-1 = 5M.                           (2)

More precisely, in the configuration model, the probability that a diagonal of nullity ≥ t exists AND that no nonempty stopping set of size ≤ κn exists is at most exp(-n/3 + O_t(log n)). The O_t(log n) term is astronomical and also depends on K and G, which are fixed. The bound should not be read as useful at sizes accessible to simulation. Conditioning on simplicity does not change the asymptotic conclusion (as in §1.13, the probability of simplicity in this model is bounded below by a positive constant).

### 2.1. Kernel distance for every diagonal

If ξ ∈ ker L_{H,D} is nonzero, its block support S = {v : ξ_v ≠ 0} is a stopping set. Indeed, if a triple met S exactly once, the left-hand side of (1) would consist of a single nonzero term transformed by an invertible matrix and would therefore be nonzero.

Consequently, on a host without a small stopping set, every nonzero linear combination of independent kernel vectors is nonzero on more than κn blocks. This property is uniform in D and imposes no assumptions on its values or their dependence on H,Y.

### 2.2. A high-dimensional type forces high entropy

Suppose a diagonal D has t independent vectors ξ^(1),...,ξ^(t) in the kernel. For each vertex, set

    c_v = (D_v, ξ_v^(1), ..., ξ_v^(t)) ∈ A = G × W^t.

Let ν be the empirical distribution of the c_v. The alphabet A is finite, of size 60·4^(5t), independent of n. All entropies below use natural logarithms.

We show H(ν) > h. If H(ν) ≤ h, call the atoms of mass ≥ ε heavy. There are at most M. The light atoms have total mass ≤ H(ν)/ln(1/ε) ≤ κ/2. For each heavy type, requiring a combination Σ_i λ_i ξ^(i) to vanish on that type gives at most five linear equations on λ ∈ K^t. Since t > 5M, some combination with coefficients not all zero vanishes on all heavy types. The ξ^(i) are independent, so the combination is nonzero and has support of size ≤ κn/2. This contradicts §2.1. Hence H(ν) > 4 ln60 + 1.

### 2.3. The constraints impose an opposing entropy bound

Consider the colors c_v at the three positions of each constraint and their empirical type Q on A³. Write Q_1,Q_2,Q_3 for its marginals. Since H is 4-regular, (Q_1+Q_2+Q_3)/3 = ν.

Admissible triples satisfy (1) for each of the t vectors. They can be described in the semidirect product W^t ⋊ G:

    (x,g)(x',g') = (x + R(g)x', gg'),

with R acting diagonally on W^t (reverse the order of the two components of c_v). A triple is admissible exactly when the W^t component of its product vanishes. The G component remains unrestricted. Given two colors and the G component of the third color, its missing W^t component is uniquely determined. This holds for each of the three positions: when the three G components are fixed, equation (1) is affine and bijective in the missing vector block.

Thus for any two distinct positions i,j,

    H(Q) ≤ H(Q_i) + H(Q_j) + ln60.

Averaging over the three pairs and then using concavity of entropy gives

    H(Q) ≤ (2/3) Σ_i H(Q_i) + ln60 ≤ 2H(ν) + ln60.         (3)

This bound does not require the positions to have the same marginal. Including the D component in the alphabet avoids any assumption that D is random or independent of the host.

### 2.4. First moment over types, simultaneously for all diagonals

For a color assignment c_v of type ν, the 4n vertex half-edges carry 4nν(c) copies of color c. Matching them randomly to the 4n ordered positions of the m triples induces a color sequence uniform over sequences with these multiplicities. There are at most exp(nH(ν)) assignments of type ν to the vertices. At most exp(mH(Q)) position sequences have type Q, and the total number of position sequences is the multinomial (4n)!/∏_c(4nν(c))!, at least exp(4nH(ν) - O_A(log(n+1))). Consequently, the expected number of color assignments realizing ν,Q is at most

    exp[n((4/3)H(Q)-3H(ν)) + O_A(log(n+1))].

By (3), the coefficient of n in the exponent is at most

    (4/3)ln60 - (1/3)H(ν).

On the event of §2.2, it is strictly less than -1/3. For this fixed alphabet, the numbers of types ν and Q are polynomial in n (the degrees depend on A). The sum over all high-entropy types and admissible triples therefore remains ≤ exp(-n/3+O_A(log(n+1))). Markov's inequality rules out such colorings with high probability. Any counterexample to (2) on a host without a small stopping set would give such a coloring by choosing t independent vectors. This proves (2). ∎

**Scope.** This adapts the witness-family first moment of PR #55 to the kernel of a system of transported matrices. The dimension argument provides a linear combination vanishing on the heavy types, in place of a search for two witnesses that agree. The count includes all diagonals and all independent families simultaneously. There is no additional union-bound factor of 60^n after (3).

## 3. Application: polynomial testing and reconstruction for any diagonal D in G

On hosts satisfying (2), apply the algorithm of increment 05:

1. Compute T_j = Y_j(D_aD_bD_c)^(-1). If any T_j is neither I nor an involution, reject this diagonal.
2. Form (1) with right-hand side 0 if T_j=I and the encoding of T_j+I otherwise. Add the linear direction restrictions on the three blocks of each triple with an involutive residual.
3. Apply Gaussian elimination. If the system is consistent, compute a particular solution and a basis for its kernel, of dimension k ≤ t-1.
4. Enumerate the 4^k solutions. Check the support condition ≤1 per block and reconstruct U_v=(I+πξ_v)D_v from a point satisfying it. Verify all original constraints. If no point qualifies, reject D.

The deterministic equivalences in Theorems 2–3 of increment 05 justify this test. It returns a genuine witness whenever a good certificate at diagonal D exists, or certifies that there is no such good certificate. On 4-regular H the dense cost is O(n³+4^(t-1)n²), polynomial with a uniform exponent. The constants are enormous. Without probabilistic assumptions, the same program can cut off at k > t-1 and report “outside guarantee” to maintain polynomial running time on all inputs. This outcome must be distinguished from an exact rejection. The simultaneous correctness guarantee (2) depends only on the host. It is independent of the targets Y and of whether a witness exists or is unique.

On random hosts, this theorem establishes the rank condition observed empirically in increment 05 and allows an adaptive choice of D. The coverage condition remains. The theorem does not show that the same constant applies to the constructed NP-complete hosts.

## 4. The kernel need not be zero

One cannot strengthen (2) to full rank for every D. Let ω ∈ K* have order three and take D_v=g=diag(ω,ω²) for every v. For the line generated by the first basis vector of K², take N=E_12. Then g N g^(-1)=ω² N, so R(g)e_l=ω² e_l. The constant vector ξ_v=e_l belongs to the kernel, since 1+ω²+ω=0. The second line independently gives another constant kernel vector. Thus on any host with distinct triples, this diagonal gives nullity ≥2. No numerical test finding full rank on independent diagonals would have justified a universal full-rank guarantee.

## 5. Connection to the lived state: how many diagonals can be good?

Fix Y and write N_Y=|F_H^{-1}(Y)|. By increment 05, every good diagonal D ∈ G^n admits a genuine witness U such that, for every v, U_v D_v^(-1) is I or an involution. There are exactly 16 elements of this kind in A₅ (I and the 15 involutions). For each fixed U there are therefore at most 16^n candidate diagonals. Taking the union over witnesses gives

    |{D ∈ G^n : D good}| / 60^n ≤ min(1,N_Y (4/15)^n).    (4)

This bound makes no rank assumption on the lift. It is an upper bound: some candidate diagonals may fail to be good. For Y with a unique witness it is (4/15)^n. Under the uniform fiber bound of PR #55 it is at most K₀(4/15)^n for a constant K₀. Extending it to diagonals outside G^n would require a separate argument.

An independent uniform draw of D, even repeated polynomially many times, therefore has exponentially small probability of hitting a good diagonal when the fiber is bounded. This does not rule out an adaptive algorithm based on the coefficients of X₀ and Y. The problem is to produce a good diagonal. Rounding from a good diagonal on random hosts no longer requires a rank conjecture.

## 6. Status and remaining questions

- Good random hosts now have an exact polynomial test at fixed D ∈ G^n, uniform even if D depends on (H,Y,X₀). The test does not require the auxiliary input X₀.
- If a witness U exists, a good diagonal in G^n exists immediately: take D=U (rank one is allowed). This does not compute D. If one insists on rank exactly two, the existence result in increment 03 does not in general guarantee that the diagonal lies in G^n for the chosen b. Such a requirement is unnecessary for reconstructing U. One can in fact choose B supported on a vertex with B U_v^(-1) nonzero and nilpotent, preserving membership of the diagonal in G^n and rank-two feasibility.
- For constructed hosts, neither (2) nor a diagonal-selection algorithm has been proved. On random hosts, (2) does not give an inversion algorithm: the selection problem remains entirely open. Success on these hosts alone would not give P=NP. A uniform impossibility result for all inversion algorithms on the planted distribution could give P≠NP, but nothing of that kind is proved here.
- No bound against P/poly, no general SAT algorithm, no commit or new Lean build. No numerical experiment is claimed for this theorem. The proof is analytical. Earlier results and host assumptions retain the status assigned in their respective reviews.

Internal references: `Kernel-R-increment-05-diagonale-newton-et-cinq-directions.md` §§2–5; [PR #55](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/55), HOST-MAP §§1.13, 3.7 (small stopping sets, first moment over types, joint count, fibers). No new literature search.

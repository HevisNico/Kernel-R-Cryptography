# Kernel-R — increment 10: repairing one line through three Sylow lifts

11 December 2026. **Note for arbitration; no resolution of P versus NP.** Nicolas proposes starting from a complete old history W whose public word differs from the new word Y in exactly one line, without imposing a diagonal. His single-line reduction on simple 4-regular hosts was not supplied in detail; I do not review it again here. The algorithm below does not depend on that reduction. It extends increments 05–06 of [PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57) and explicitly distinguishes locally commuting reorganisation from general reorganisation.

## 0. Results

1. Given W, the transports of relative corrections are public. On an unchanged line, the product of the transported corrections is e. For A5, the condition "product e and pairwise commuting corrections" lifts **exactly** to three linear systems over F2, F3 and F5, with support in at most one Sylow subgroup per variable.
2. The counting argument of increment 06 applies to these three modules. On random hosts without small stopping sets, with high probability their nullities are bounded by constants simultaneously for all W. One can therefore enumerate in polynomial time all single-line repairs whose transported corrections commute on all other lines, even for adversarial W and corrections that are not involutions.
3. Repairs with at most b noncommuting unchanged lines can be searched for exactly by deleting those lines from the lifts. For fixed b the algorithm is polynomial on the same typical hosts. For variable b the explicit cost is given in §4. It always checks the actual group product.
4. A rank test, polynomial even when nullities are large, sometimes rules out every locally commuting repair. A simple 4-regular counterexample on six variables shows that this test is insufficient for general inversion: a single-line repair exists, but every repair of that port has seven noncommuting visible lines.

These results supply an effective algorithm and a counter-test of its scope. They do not provide a universal polynomial solver. The number of changed public lines (one here) does not bound the number of lines requiring noncommuting reorganisation.

## 1. Coordinates relative to the old history

G=A5, H a list of ordered triples (a,b,c) of distinct variables. Fix W∈G^n. Write P_j=F_H(W)_j, and suppose Y_i=P_i for i≠j*, Y_j*≠P_j*. For any candidate Z, write Z_v=h_v W_v. Then

    F_H(Z)_j P_j^(-1)
      = h_a Ad(W_a)(h_b) Ad(W_a W_b)(h_c),                (1)

with Ad(g)(x)=g x g^(-1). This follows by inserting the inverses of the prefixes of W. The transports do not depend on Z.

Call a visible line "commuting for repair Z" if the three factors on the right of (1) commute pairwise. On a satisfied visible line, it suffices to test whether the first two factors commute, since the third is the inverse of their product. A noncommuting visible line must have all three corrections nontrivial: if one factor is e, the other two are inverses and commute.

Every repair in which all h_v are involutions or e is commuting on the visible lines, without any assumption on the residue of the changed line. Indeed, if three elements a,b,c of order dividing two satisfy abc=e, then ab=c, (ab)^2=e, hence ab=ba and c commutes with them. The lift below thus covers the scope of increment 05 and more: it does not require an involutory residue on the changed line.

## 2. Exact Sylow lift

### 2.1. Modules

In A5, every nontrivial element has order 2, 3 or 5. Its centraliser is respectively V4, C3 or C5 (sizes 4, 3, 5), and is its unique Sylow subgroup. There are five Sylow 2-subgroups, ten Sylow 3-subgroups and six Sylow 5-subgroups. Two nontrivial elements commute if and only if they belong to the same Sylow subgroup. These facts can be checked by cycle types or by the accompanying finite computation.

For p∈{2,3,5}, define

    V_p = ⊕_{S ∈ Syl_p(G)} S,

each S regarded as a vector space over F_p (V4 is F2², C_p is F_p). The dimensions d_p are 10,10,6. Conjugation by g permutes the summands and acts on each by an F_p-linear isomorphism, giving a representation R_p:G→GL(V_p).

Encode h∈G by E_p(h): if h has order p, place h in the summand of its unique Sylow subgroup, zero elsewhere; otherwise E_p(h)=0. The identity is encoded by zero in all three modules. The map E=(E_2,E_3,E_5) is injective. Its image is exactly the set of vectors having at most one nonzero Sylow summand, across all characteristics. Note: support by summands is the important condition; for a Sylow 2-subgroup, two F2 coordinates of the same summand may be nonzero. For every g and h,

    E_p(Ad(g)(h))=R_p(g)E_p(h).

### 2.2. Exact local lemma

**Lemma.** For a,b,c∈A5,

    [∀p, E_p(a)+E_p(b)+E_p(c)=0]
      ⇔ [abc=e and a,b,c commute pairwise].           (2)

Proof. From right to left, all nontrivial elements belong to a common Sylow subgroup, where the law is additive. The sum there is therefore zero, and all other summands vanish. From left to right, a summand appearing exactly once could not have sum zero. Since there are only three terms in total, every nonzero term must lie in the same summand (or all terms are zero). In this Sylow subgroup the zero sum is equivalent to product e. ∎

This is not a linearisation valid for arbitrary products in A5. The proof uses arity three and the imposed support condition. With four or more terms, several distinct summands could each appear twice; the ordered group product would no longer necessarily be e.

### 2.3. Public systems

For each p, define

    (L_p(W) x)_j = x_a + R_p(W_a)x_b + R_p(W_a W_b)x_c,
    L_p(W): V_p^n → V_p^m.                              (3)

For a set T of visible lines allowed to be noncommuting, let E_T=T∪{j*}. Solve the three homogeneous systems L_p(W)|_{[m]\E_T} x=0. Then impose support in at most one Sylow subgroup per variable in (x_2,x_3,x_5), decode h, and verify F_H(hW)=Y on **all** lines, including E_T.

**Theorem 1 (exactness).** The candidates thus obtained and verified are exactly the repairs for which all visible lines outside T are commuting. The proof follows immediately from (1), (2) and equivariance of E. There is no need to know the support of the changed variables in advance. T refers to lines with noncommuting product, not to erroneous variables, and not to changed public lines.

## 3. Simultaneously bounded nullities on random hosts

This section adapts the proof of increment 06 to module V_p. Fix p, d=d_p and κ>0 such that the random 3-uniform 4-regular hosts of the repository have no nonempty stopping set of size ≤κn with high probability. This is the hypothesis/property of HOST-MAP §1.13 and increment 06. Conditioning on simplicity must be handled as in the repository. Neither uniform W nor independence of W and H is assumed.

**Theorem 2.** For a constant K_p independent of n, with probability 1-o(1) over H, simultaneously for every W∈A5^n,

    dim_Fp ker L_p(W) ≤ K_p.                             (4)

This holds simultaneously for the three p by a finite union bound.

Proof. A nonzero kernel vector has block support that is a stopping set: a single nonzero block on a line cannot vanish after an invertible transport. Every nonzero combination of independent vectors therefore has support of size >κn.

Fix h=4 ln60+1, ε=exp(-2h/κ), M=ceil(1/ε), t=dM+1. If nullity is ≥t, take t independent vectors x^(i) and colour the vertices by c_v=(W_v,x_v^(1),...,x_v^(t)). The alphabet is fixed, of size 60 p^(dt). If the entropy H(ν) of the empirical colour distribution is ≤h, the mass of atoms of frequency <ε is ≤H(ν)/ln(1/ε)≤κ/2. There are at most M heavy atoms. Requiring a combination of the t vectors to vanish on these atoms gives at most dM scalar equations. A nonzero combination exists and is supported on ≤κn/2 vertices. Contradiction. Thus H(ν)>h.

For an admissible triple of colours, two colours and the W component of the third uniquely determine the t missing blocks by (3). This holds for all three positions. If Q is the ordered type of the triples, with marginals Q_i, then

    H(Q) ≤ (2/3)∑_i H(Q_i) + ln60 ≤ 2H(ν)+ln60,

because the mean of the three marginals is ν in degree four. The first moment over types in the configuration model (increment 06, HOST-MAP §1.13) gives, for fixed ν,Q,

    E[#colourings of types ν,Q]
      ≤ exp(n[(4/3)H(Q)-3H(ν)] + O(log(n+1)))
      ≤ exp(-n/3 + O(log(n+1))).

The O(log(n+1)) term depends on the fixed alphabet. Summing over all types, polynomially many in n for this alphabet, preserves this bound. We counted W as part of the colours: no additional union bound over 60^n is required. On the event that there are no small stopping sets, a counterexample to (4) would supply such a colouring. Take K_p=dM. The configuration model argument and simplicity conclude the proof. ∎

As in increment 06, the constants are astronomical and the proof gives no practical guarantee at the simulated sizes. This is not a zero-nullity theorem. It does not automatically apply to the constructed hosts of the SAT reduction. It uses only the finite module, invertible transports and counting; it does not assume planted rigidity or non-solvability.

Deleting q lines can increase nullity by at most d_p q: d_p scalar rows per block are removed. In particular, if T has size b, the nullity of the punctured system is ≤K_p+d_p(b+1) on these hosts, **simultaneously for all T and W**. There is no additional probabilistic union bound over deletions.

## 4. Algorithm, cost and polynomial filter

### 4.1. Exact enumeration

Given H,Y,W,j* and a budget b, first verify F_H(W)_i=Y_i for i≠j*. For each T⊆[m]\{j*} of size ≤b:

- construct the three matrices of (3), omitting T and j*;
- compute their kernel bases by Gaussian elimination;
- enumerate their vectors, rejecting a candidate as soon as a vertex receives more than one nonzero Sylow summand, and decode h;
- verify all equations of Y and return an actual witness as soon as one exists.

If no candidate works, reject **the existence of a repair with at most b noncommuting visible lines**, and nothing more. By Theorem 1, the algorithm is exact for this question on every finite host. All corresponding witnesses can also be listed (deduplicating across T if necessary). Write k_p=dim ker L_p(W) before deletion and C=∏_p p^{d_p}=944784000000. A uniform upper bound on the cost is

    poly(n+m) · (∏_p p^{k_p}) · C
      · ∑_{q=0}^{min(b,m-1)} binom(m-1,q) C^q.            (5)

The cost includes dense Gaussian elimination and candidate verification. Enumeration can be streamed. On the good hosts of Theorem 2, the k_p are bounded by constants independent of W,Y. For fixed b, (5) is polynomial. For variable b, it gives cost n^{O(b+1)} on these hosts, not a general polynomial guarantee. If T is supplied with |T|=O(log n), solving the systems once suffices and the cost remains polynomial on good hosts. If b=m-1, the method covers all repairs, but the bound is no longer polynomial. A time cut-off on hosts outside the guarantee must return "unknown", not "impossible".

For b=0, the cost is that of three Gaussian eliminations, followed by a bounded number of candidates on typical hosts. The result holds for every old history W, even adversarially chosen. It is not a planted inversion algorithm from Y alone: the old history is essential input.

### 4.2. Rank filter without enumeration

**Corollary.** Fix T. If, for all three p,

    ker L_p(W)|_{[m]\(T∪{j*})} = ker L_p(W)|_{[m]\T},    (6)

no repair with T as the permitted set of noncommuting visible lines can change port j*. Equality can be tested by comparing ranks, even when nullities are large.

Proof. Every repair encoded by Theorem 1 then satisfies the three linear equations of port j*. Together with the support condition, lemma (2) forces the transported product at the port to be e. Thus F_H(Z)_j*=F_H(W)_j*, a contradiction. ∎

Failure of test (6) does not guarantee a repair: support selection in the kernels and products on T still need checking. The filter can be refined by trying the 60² triples of corrections at the port giving the requested residue (the third is determined by the other two and W). Pinning their encodings in the three systems and testing consistency by Gaussian elimination is polynomial, but a linear extension may still violate the support constraint at other vertices. Do not confuse this filter with the complete solver.

## 5. Two concrete hosts and finite verification

The standalone script `Kernel-R-increment-10-repair-lifts-check.py` was run. It uses A5 as permutations p(0),...,p(4) with right-to-left composition and no external dependencies. Local checks are exhaustive: 216000 ordered triples, exactly 300 satisfying all three zero sums, in agreement with commuting product e; 10800 equivariance tests (3600 pairs g,h for each of the three p).

### 5.1. A genuine order-five repair by Gaussian elimination

On nine vertices numbered 0,...,8, take

    (4,5,6), (1,2,6), (1,2,8), (0,1,4),
    (0,3,5), (2,3,7), (0,2,4), (5,7,8),
    (4,5,8), (3,6,8), (1,3,7), (0,6,7).

The host is simple and 4-regular. W=e^9; erase/change the last triple. The nullities of the three punctured lifts are (0,10,6). After support filtering in each module, respectively (1,21,25) candidates remain. Combining the three lists gives 45 visible witnesses and 25 possible port values: e and the 24 elements of order five. Thus there are genuine repairs that rounding restricted to involutions relative to the old history would not cover. In this example the punctured F2 lift is injective, so no repair by involutions alone changes the port.

Independent search: a set of two letters allows all others to be peeled from the visible lines. The 3600 choices of these letters were enumerated, all lines verified, and the set of 45 witnesses obtained agrees exactly with that of the three systems. All these witnesses are commuting on the visible lines. This checks this host, not a general theorem of exactness of the commuting class alone.

### 5.2. A genuine repair impossible by commutation alone

On six vertices, take the ordered triples

    (2,1,4), (2,0,3), (3,2,4), (3,0,5),
    (1,0,2), (1,0,5), (5,4,1), (4,5,3).

W=e^6. Change only the sixth triple (index 5, (1,0,5)) to target (0,4,3,2,1) in permutation notation (an involution). The other targets are e. An actual witness is

    ((0,2,1,4,3), (0,1,3,4,2), (0,2,3,1,4),
     (0,4,2,1,3), (0,2,1,4,3), (0,4,1,3,2)).

All products were checked exactly, as were simplicity and degree four. For W=e^6, each L_p(W) is d_p copies of the incidence matrix M over F_p. The rank of M is 4 in each of the three fields, and remains 4 after deleting the port. Filter (6) therefore rules out **every** commuting repair, without enumerating the large kernels. Yet the witness above exists. It has seven noncommuting visible lines.

An independent enumeration of the 3600 choices of two peeling letters found eight witnesses for this target, and the minimum number of noncommuting visible lines is exactly seven (all visible lines). These numbers are finite checks; nonexistence of a commuting repair also follows from the rank computation and lemma (2).

This example is important: even when the old history is completely known, a single involutory residue at the port does not imply that reorganisation can be achieved by involutions or, more generally, by commuting transports. There is no justification for imposing this property on a general solution.

## 6. Bridge to the latest passes and exact limitation

The lift constructs the old diagonal W directly from the problem data: it no longer searches for the good diagonal of increment 05. Increment 06 becomes a way to bound the candidate set for locally commuting reorganisation, and deletions treat exceptions without assuming planted robust rigidity. The two-support reduction of 07–09 remains a warning: support filtering may be difficult when nullities are large.

The initial algorithmic question remains universal exact repair of H,Y,W with one changed line. For this route to yield a general algorithm, one would have to control the relevant kernels and noncommuting visible lines, or obtain another mechanism that computes the latter without enumeration. Neither Theorem 2 (typical hosts), the finite counterexample, nor NP-completeness alone proves P=NP or P≠NP. An algorithm restricted to random hosts or commuting repairs is insufficient for the constructed-host reduction proposed by Nicolas. I have not reviewed his single-line gadget again.

No new commit or Lean compilation was performed in this original pass. The exactness and nullity proofs are on paper. The accompanying script was actually run; the outputs in §5 come from that run. No new literature search.

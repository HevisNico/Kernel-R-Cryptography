# Kernel-R — increment 16: public transport, cyclic-coset decoding and a two-track obstruction

11 December 2026. **Research note for arbitration. No general polynomial-time inverter, and no resolution of P versus NP.** This pass returns to the public word alone rather than assuming a reference, a good moment matrix, or supplied trajectories. It gives exact algorithms for two precisely defined public-transport subclasses, and shows why neither subclass suffices on typical planted random hosts. The negative result for balanced two-track transport allows the track pairing to be chosen adversarially, even with access to the witness. It is not a lower bound against all algorithms. All proofs below are on paper; the finite checks were run separately.

## 0. Review and setting

The main sources reviewed are the [last-gate README](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/README.md), [HOST-MAP at merged PR #56](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md), especially §§1.11–1.13, 3.7–3.8, and the [research checkpoint in PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/5ac79a3ea942953c10a124ca07f8559b1e246369/learning-manufacture/last-gate/research-notes/2026-12-11-rank-two), particularly increments 02, 05, 13–15. This is a review of the principal mathematical route, not a fresh audit of every Lean declaration or every prior finite computation.

The main gap is not another rounding rule: robust repair needs a reference; ROUND needs useful lists; the Sylow lifts need W; the column decoder needs compatible vector images; the sparse trajectory decoder needs sufficiently accurate intermediate predictions. None of these hypotheses is produced in polynomial time from arbitrary H,Y. The goal in this pass is to use the public products to produce the point information without assuming any of it. One natural attempt is to align trajectories across occurrences, reducing point recovery to a labelled graph instead of a ternary group CSP.

Let G=A5 act on X={0,1,2,3,4}, with rightmost-first composition. H has ordered triples j=(a,b,c) of distinct vertices, n variables and m=4n/3 lines; Y_j=Z_a Z_b Z_c. Random-host arguments use the configuration model conditioned on simplicity, the local fixed-radius tree property, the stopping-set property, and where explicitly indicated the bounded-fibre theorem of §3.7. These are assumptions/results of the repository, not new independent audits here. The degree and finite-alphabet counting estimates below are derived separately. A uniform planted W means W_v are independent uniform group elements, with Y=F_H(W).

## 1. A useful additional decoder: cyclic cosets of order three and five

Increment 14 handles arbitrary binary lists on typical hosts and cosets of Sylow 2-subgroups on all hosts. Two distinct projective input-output pairs at one vertex leave exactly three candidate letters, not one: the pointwise stabiliser of two points is C3. We can decode all such lists simultaneously on good random hosts, even though their local relations need not be affine.

### 1.1. Exact local hull property

Fix p=3 or 5. At every vertex suppose the allowed list is a coset of a cyclic subgroup of order p. Write Z_v(t)=g_v^t B_v, t in F_p, with g_v of order p. For each nonempty local relation, choose a satisfying baseline tuple t^0. The relative product expansion transports the three corrections to three cyclic subgroups of order p, and after translation of the local parameters the relation is

    R = {(r,s,t) in F_p^3 : A^r B^s C^t=e},

with A,B,C of order p. Replacing a generator by another generator of the same cyclic subgroup scales its exponent by a nonzero field scalar, preserving support and affine-hull dimension.

**Local lemma (finite exhaustive verification).** The linear span of every such normalised R contains no nonzero vector of support size one. The complete finite table, for one chosen generator per subgroup, is:

| p | Relation size | Hull size | Ordered triples of subgroups |
|---:|---:|---:|---:|
| 3 | 1 | 1 | 600 |
| 3 | 2 | 3 | 120 |
| 3 | 3 | 3 | 270 |
| 3 | 9 | 9 | 10 |
| 5 | 2 | 5 | 120 |
| 5 | 5 | 5 | 90 |
| 5 | 25 | 25 | 6 |

There are ten cyclic subgroups of order three and six of order five, so the table covers all 1000 and 216 normalised cases. The checker enumerates all p^3 exponent tuples and their spans and asserts the claimed support property, with exact finite-group multiplication. The table is a finite proof of the local property when coupled with the normalisation, not a probabilistic sample. It has not been formalised in Lean. In particular, two-element local relations can have larger hulls; using the hull without a final check would not be an exact decoder.

### 1.2. Uniform nullity lemma for finite sets of local hulls

**Lemma.** Let p be fixed and let L be a finite family of subspaces of F_p^3, none containing a nonzero vector of support one. With high probability over the random simple 4-regular 3-uniform host, the kernel of any system imposing x|_j in L_j with L_j in L is bounded in dimension by a constant depending on p,L and the stopping-set window, simultaneously for every choice of L_j.

Proof. Put D=max(1,|L|), h=4 ln D+1. Use the host event of no nonempty stopping set of size at most κn. Any nonzero kernel vector has a stopping-set support. If the dimension exceeds a large fixed integer M, take t=M+1 independent vectors and colour each vertex by their simultaneous values in F_p^t. Choose ε=exp(-2h/κ) and M=ceil(1/ε). If the empirical colour entropy H(ν) is at most h, the total mass of colours of frequency less than ε is at most κ/2. There are at most M other colours. A nonzero linear combination of the t vectors can vanish on all those colours, giving a nonzero vector of support at most κn/2, a contradiction. Thus H(ν)>h.

For each choice of L_j and two colours, there is at most one possible third colour: projection from L_j onto those two coordinates is injective by the no-singleton-support property. The same chosen subspace must hold in every coordinate of the colour vectors. Allowing all D local types, there are at most D possible third colours. Consequently the empirical ordered triple type Q satisfies H(Q)≤2H(ν)+ln D, by the conditional entropy bound for each of the three positions, averaged using the regular marginals. The configuration-model first-moment exponent for fixed ν,Q is (4/3)H(Q)-3H(ν), at most (4 ln D-H(ν))/3 < -1/3. The alphabet is fixed, so the polynomially many types and the multinomial prefactors do not affect exponential decay. Transfer to simple hosts costs the bounded simplicity factor. There is no separate union over local choices because their entire finite union was allowed in every triple. Intersect with the stopping-set event. ∎

**Theorem 1 (cyclic-coset decoder).** On those good hosts, for either fixed prime p=3 or p=5, supplied arbitrary cyclic p-coset lists at all vertices can be checked for a compatible witness in polynomial time, and all compatible witnesses can be listed. Singleton lists can be included by pinning a parameter in any such coset containing the given letter.

For each local relation, compute its affine hull, reject if empty, solve the global affine system over F_p, enumerate the bounded-dimensional solution space, and verify the actual products. The local lemma and the uniform nullity lemma justify the bound simultaneously over adversarial lists and targets. This does not apply to arbitrary mixtures of characteristics: taking an additive hull of a relation with different primary orders can introduce singleton support. The result is not a decoder for unrestricted lists of three or five group elements. It also does not generate its own lists from Y.

## 2. A public-only algorithm from one common trajectory per vertex

Introduce points p_v,q_v in X. Call a witness *one-track aligned* if there are such points with Z_v(p_v)=q_v and, on every line (a,b,c),

    q_c=p_b,   q_b=p_a,   q_a=Y_j(p_c).                 (1)

These are conditions on public data and the auxiliary point variables, independent of the unknown matrices. Given H,Y, construct the transport multigraph Γ on the 2n nodes P_v,Q_v. For each line put identity edges Q_c--P_b and Q_b--P_a, and a directed edge P_c→Q_a labelled Y_j (the reverse label is its inverse). The three edges from a line form a matching of its six endpoint nodes.

For each connected component, choose a spanning tree and propagate a root point along its permutation labels. A root point is allowed exactly when fixed by every fundamental-cycle holonomy. Testing all five root points is linear in graph size. Enumerate the allowed label assignments, independently over components. If a component has no allowed point, no one-track aligned witness exists, although Y may be a valid image word.

For a fixed label assignment choose A_v,B_v in A5 taking a common reference point 0 to p_v,q_v, respectively. Then Z_v=B_v h_v A_v^(-1), where h_v belongs to the reference stabiliser A4. For line j put

    C_j=A_a^(-1) B_b, D_j=A_b^(-1) B_c,
    T_j=B_a^(-1) Y_j A_c.

All three constants are in that same A4 by (1). The actual equation is equivalent to

    h_a C_j h_b D_j h_c=T_j.                          (2)

Write A4=V4 semidirect C3, with coordinates (t,s) in F2^2 × F3 and multiplication (t,s)(u,r)=(t+R(s)u,s+r). First quotient (2) to F3. The coefficient matrix of the resulting system is the host incidence matrix M, and the right-hand side at j is s(T_j)-s(C_j)-s(D_j). Enumerate the affine solutions for s. With s fixed, all transported translation variables t_v occur linearly over F2, including known terms from C_j,D_j. Solve by Gaussian elimination and verify the returned group word. Every aligned witness occurs in one of these branches, and every returned word is verified. For the decision/search problem there is no need to enumerate the potentially many translation solutions in an accepted branch.

**Theorem 2.** There is an exact public-only algorithm for existence of a one-track aligned witness, costing at most

    5^{c(Γ)} 3^{dim ker_F3 M} poly(n+m).

It is polynomial when c(Γ) and the F3 nullity are O(log n). The typical random-host nullity is one by HOST-MAP §1.13. Connectivity of Γ at all large sizes is not proved in this note; it can be checked directly, and all sample graphs were connected. Rejection is not an unrestricted image-membership decision. This algorithm requires no hidden letters, supplied point images or initial reference. It is a genuine restricted public-only solver, not a solution of general inversion.

## 3. Why one track cannot solve typical planted inversion

Let A be the identity-edge graph of Γ, keeping the 2m edges Q_c--P_b and Q_b--P_a and dropping all Y-labelled edges. This graph depends on H only. Write c0=c(A). Point labels obeying those identity edges are constant on each of its components; there are exactly 5^{c0} assignments. For any one such fixed assignment and uniform independent W, the probability of W_v(p_v)=q_v at every vertex is 5^{-n}, by transitivity. For a compatible W the third equation of (1) follows automatically from its actual public product. Thus

    Pr_W[W is one-track aligned] ≤ 5^{c0-n}.            (3)

This does not assume independence of the public output letters. It counts labels and then averages over the actual planted letters.

### 3.1. Component estimate used also below

With high probability over the ordered random host,

    c0 ≤ (10/81+o(1))n.                               (4)

Indeed, the degree of P_v counts incidences in positions a,b, and that of Q_v positions b,c. In the configuration model each is asymptotically Bin(4,2/3). The empirical counts of isolated nodes and degree-one nodes are respectively (2/81+o(1))n and (16/81+o(1))n: for a vertex the four positions are sampled without replacement from the fixed position slots, and for two distinct vertices the joint position distribution differs from independent draws by O(1/n). The sum of covariances is O(n), so concentration follows by Chebyshev and bounded-factor conditioning to simplicity.

Every nontrivial tree component has at least two degree-one nodes. The number of cyclic components of A is o(n): for fixed L, small components containing cycles are within a fixed-radius cyclic incidence neighbourhood of H, because successive identity edges in a cycle must come from distinct host lines (each line's links are disjoint), and each link connects distinct vertices. The projected closed walk is nonbacktracking and contains an incidence cycle of bounded length. The local fixed-radius tree property therefore excludes all but o(n) such small components. The number of components larger than L is at most 2n/L. Letting L be an arbitrarily large fixed constant establishes the o(n) estimate. Combining isolates, leaves/2 and cyclic components gives (4).

One-track aligned W are exponentially rare by (3)–(4). This statement concerns the planted W itself. On good hosts with the uniform constant fibre bound K from §3.7, the probability that F_H(W) has *any* one-track aligned witness is at most K times the relative count of aligned W, hence exponentially small as well. To see this, the number of outputs admitting such a witness is at most the number of aligned witnesses, and each output has at most K preimages. Thus even a public-only solver that finds an alternative witness rather than the planted one cannot avoid this counting obstruction.

The same argument is robust to a sufficiently small linear number of missing identity links: deleting r links increases the component count by at most r, and a union over at most sum_{i≤r} binom(2m,i) deletions still gives exponential rarity for sufficiently small r/n. This statement concerns approximate alignment of the points, not errors in the recovered group letters.

## 4. Two tracks per vertex: a public algorithm and a stronger obstruction

The next attempt is to use two distinct projective images at each vertex and then apply Theorem 1. Each vertex has four incident lines. Split those incidences into two unordered pairs, with a fixed labelling of the pairs 0,1 (e.g. the pair containing the first occurrence is track 0). There are three choices per vertex. A pairing π specifies for each occurrence its track. Give each track its own input/output points P_{v,k},Q_{v,k}, k=0,1, with the two inputs distinct and the two outputs distinct. Impose (1) on every line using its three designated tracks, and require W_v to map both of its input points to the respective outputs. Call this a *balanced two-track alignment*.

### 4.1. Exact algorithm for a fixed pairing

For fixed π, replace each endpoint in Γ by the corresponding track endpoint. The resulting public transport graph Γ_π has 4n nodes and 3m=4n edges, every node of degree two (parallel edges are allowed). Its components are cycles. Use the same holonomy/root-point algorithm, enumerate the at most five labels per component, and discard assignments violating distinctness at either end of any vertex. Each remaining assignment leaves exactly three candidate group letters at every vertex: the action of A5 is sharply 3-transitive, hence specifying two distinct input-output pairs leaves a C3 coset. Apply Theorem 1 and verify.

This is exact for the specified pairing, in time 5^{c(Γ_π)} poly(n) on the good hosts of Theorem 1. If c(Γ_π)=O(log n), the algorithm is polynomial. Neither a proof that a suitable pairing can be found from Y, nor a uniform logarithmic component bound over all pairings, is claimed. The degree-two graph is a useful public representation, but the choice of pairing is not part of the original input.

### 4.2. Exponential rarity even allowing every balanced pairing

**Theorem 3.** With high probability over the random simple ordered host, the relative number of W in A5^n admitting *any* balanced two-track alignment is at most

    exp((-0.0211789...+o(1)) n).

In particular, choosing π adaptively or with complete knowledge of W does not make this architecture cover typical planted inputs. With the constant fibre bound of §3.7 the same exponential-rarity conclusion holds for public words admitting any witness of this kind.

Proof. For fixed π, let A_π retain only the 2m identity links of Γ_π. It is a graph on 4n nodes of maximum degree two, with cyclomatic number β_π. Euler gives

    c_π=c(A_π)=4n-2m+β_π = 4n/3+β_π.                (5)

Uniformly over all pairings, β_π=o(n) with high probability. For fixed L, every short cycle of A_π projects to a nonbacktracking closed incidence walk of bounded length in H, by the same disjoint-link observation as in §3.1. Its constituent host lines lie in a bounded-radius cyclic incidence neighbourhood. The number of edges in all such neighbourhoods is o(n) for fixed L on typical hosts. Cycles in A_π are edge-disjoint (degree at most two), hence the number of short cycles is o(n), uniformly over pairings; the number of long cycles is at most 2m/L. Arbitrarily large fixed L gives the uniform o(n) bound. This proof includes two-edge multigraph cycles and does not union bound independently over the 3^n pairings.

Point labels satisfying the identity links are constant on the c_π components. To enforce distinctness of the two input points and of the two output points of each vertex, introduce an inequality edge between the corresponding components. If an inequality is a loop, there is no valid assignment. Otherwise the resulting inequality graph has exactly c0 connected components: joining P_{v,0} to P_{v,1}, and Q_{v,0} to Q_{v,1}, and contracting those joins recovers the original identity graph A. Passing to a spanning forest of the inequality graph bounds the number of proper 5-colourings by

    5^{c0} 4^{c_π-c0}.                                (6)

Indeed there are five choices per forest root and four per other vertex. Further inequality edges only reduce the count. This bound is valid for each π without any independence assumptions between neighbouring colours.

For each fixed valid pair-label assignment, a uniform group letter maps its two distinct inputs to the prescribed two distinct outputs with probability 1/(5·4)=1/20. The letters W_v are independent, so compatibility has probability 20^{-n}. Union bound over all labels and the three pairings per vertex gives

    Pr_W[there exists a balanced two-track alignment]
       ≤ 3^n · 4^{4n/3+o(n)} · (5/4)^{(10/81+o(1))n} · 20^{-n}
       = (0.9790437815...+o(1))^n.                    (7)

The strict gap is log(3)+(4/3)log(4)+(10/81)log(5/4)-log(20) = -0.0211789168.... The use of (4) and the uniform cycle count is valid on a common high-probability event of H. Formula (7) proves the stated exponential estimate; for example, on hosts with sufficiently small finite-size errors the bound is exp(-0.01 n). The fibre argument of §3 transfers it to existence of any aligned witness for a planted public word. ∎

The key saving over a naive union bound is (6): without enforcing distinctness through the inequality graph, the factor 3^n would make the simple count inconclusive. The proof does not apply to unbalanced splits into 3+1 occurrences, extra independent trajectories, or algorithms that extract point images without forcing their exact coincidence along every public line. It is not a complexity lower bound against arbitrary algorithms. It shows a natural public-only cycle-synchronisation architecture cannot solve typical inversion, despite an exact polynomial decoder when its remaining parameters are small.

## 5. Actual finite computations

The two supplied scripts use the Python standard library. The first enumerates the cyclic-coset table in §1 and implements the exact algorithm of §2. It also checks all 12² products in the explicit A4 semidirect coordinates, and verifies the linear translation map on all 64 choices of its local translations for every scale branch it uses. The second implements the fixed balanced-pairing solver of §4 and the C3 affine-hull decoder. Every reported returned word is independently checked by group multiplication on the actual H,Y. The solver receives H,Y (and a pairing for the two-track solver); it does not receive W or point hints. The generator uses W separately for planted instances.

### 5.1. One-track samples

Use 12 independent random simple hosts at each of n=30,60,120,300. On each host generate one deliberately aligned W: choose random component labels of the identity graph, then choose independently a uniform letter mapping each input point to its prescribed output point. Independently generate one uniform W. Both public words are passed to the same public-only solver.

| n | aligned solved | uniform solved | uniform failed public alignment test | mean c0/n |
|---:|---:|---:|---:|---:|
| 30 | 12/12 | 0/12 | 12/12 | 0.05833 |
| 60 | 12/12 | 0/12 | 12/12 | 0.04444 |
| 120 | 12/12 | 0/12 | 12/12 | 0.03958 |
| 300 | 12/12 | 0/12 | 12/12 | 0.03028 |

Totals: 48/48 aligned words decoded, all returned the planted W; 48/48 uniform words lacked a consistent assignment of public point labels. All 96 public transport graphs were connected. Every aligned solve had F3 nullity one. In 36 of the 48 aligned cases the returned letters generate A5 (the other 12 generate a subgroup of order 12). This last statistic does not certify that their public words lack an alternative proper-subgroup witness; E_H was not exhaustively tested. The aligned generator deliberately conditions on the alignment constraints, and must not be used to estimate planted success probabilities.

### 5.2. Balanced two-track samples

Use four random hosts at each n=9,30,60. For each host find a pairing and a proper colouring of its identity-component inequality graph, then generate one aligned W from its cyclic lists. This construction selects a compatible pairing on purpose. Test that word with the public-only fixed-pairing solver. Independently sample a uniform W and test ten random pairings on its word. The 120 uniform trials are paired across only 12 independently sampled words and are not 120 independent hosts.

| n | aligned solved | uniform pairing trials | no public alignment | no aligned witness after full checked search | unknown | found |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 4/4 | 40 | 24 | 16 | 0 | 0 |
| 30 | 4/4 | 40 | 26 | 14 | 0 | 0 |
| 60 | 4/4 | 40 | 32 | 8 | 0 | 0 |

All 12 aligned words decoded and all their planted words generate A5. The 120 uniform pairing trials found no aligned witness for the selected pairing. The solver uses explicit caps (20,000 public-label branches, 10,000 affine candidates per list solve); none of these trials ended as unknown. These results do not test all possible pairings on any of the larger examples, and do not establish the asymptotic gap; the counting proof of §4.2 establishes the latter under its host assumptions.

Run the two scripts from the same directory:

    python3 Kernel-R-increment-16-aligned-trajectories-check.py --out Kernel-R-increment-16-aligned-trajectories-results.json
    python3 Kernel-R-increment-16-two-track-check.py --out Kernel-R-increment-16-two-track-results.json

The two JSON files are the actual outputs of the executed runs. The finite checkers are not proofs of the random-host entropy and component estimates, or of any general lower bound. No Lean compilation was performed.

## 6. Consequence for the original goal

The public-only solver shows precisely how a genuine algorithm would be assembled if the point constraints could be aligned: public graph holonomy, low-dimensional enumeration, then Gaussian elimination. But the new counting theorem proves that requiring a common track, or even two balanced tracks at each vertex, forces exponentially rare structures on typical random hosts. This is a stronger diagnosis than merely failing to find good hints in finite tests. Replacing the aligned-label search with a faster graph algorithm would not fix the missing coverage.

A different route would have to extract globally informative point predictions without imposing these exact shared-trajectory identities on all occurrences, or choose more general unbalanced/multi-track relations whose coverage and computational cost are both proved. The no-singleton hull lemma supplies a further decoder for the two-point hints if obtained, but not the hints themselves. We have not found a polynomial-time general inversion algorithm. The restricted solver here is not a solution to P versus NP, even on the random hosts; a uniform NP-completeness reduction for those hosts remains open. Conversely the rarity of the two alignment architectures is not a general circuit or time lower bound.

**Status:** exact algorithms and deterministic counting lemmas on paper, finite local table and two public-only solver benchmarks executed; typical-host conclusions under the explicit random-host properties and the proved estimates above. No new literature search or novelty claim, no new GitHub commit, and no new Lean build. The main repository remains unchanged.

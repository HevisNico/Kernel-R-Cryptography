# Kernel-R — increment 18: star quotients and erasure decoding without enumerating the missing letters

11 December 2026. **Research note for arbitration. No polynomial-time inverter from public data alone, and no resolution of P versus NP.** The main new result is a composition of the bounded exterior-branch theorem (increment 12) with the exact column-list decoder (increment 14): a small *linear* number of known missing columns can be recovered in polynomial time, without guessing their values. This also applies when a moment computation or a quotient computation leaves an affine space with many locally supported free coordinates. We give an additional exact quotient decoder for arbitrary supplied projective point images, finite tests of both algorithms, and two limitations that prevent extrapolating the tests to a public-only inverter.

## 0. Dependencies and scope

Let G=SL₂(F₄)≅A₅ act on X=P¹(F₄), a set of five points. H is an ordered 3-uniform host with distinct variables in each line. For the random-host theorems assume H simple and 4-regular, n vertices, m=4n/3. Write F_H(z)_j=z_a z_b z_c. Composition in the permutation model is rightmost first. We distinguish a supplied projective image (five possible outputs for a fixed input), a supplied vector image (fifteen possible nonzero outputs for a fixed nonzero input vector), and a complete letter (sixty possibilities).

The random-host assumptions are precisely the expansion and joint-count hypotheses (E),(J) of [increment 12](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6b9d29df58c78706fbccd35cc3dcba2ccaf4d515/learning-manufacture/last-gate/research-notes/2026-12-11-rank-two/Kernel-R-increment-12-fonds-arbitraires-et-encodage.md), derived there from [HOST-MAP, merged PR #56, §3.7](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md#L2608-L2624). Namely, for fixed κ,δ>0 and K independent of n, small variable sets D of size at most κn satisfy |∂₁D|≥3|D|/2, by |N(D)|≥11|D|/4; every family of witnesses separated by more than (κ/4)n with images in a common δn output ball has size at most K. We use the two-mark closure and exterior-branch theorem of increment 12 under those hypotheses. The host estimates are not independently re-arbitrated here. Constants may be astronomically small or large; no finite numerical experiment below establishes those estimates.

The exact column-list result of [increment 14](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/00df845e17015648c1b955d8b3c3d3625fecbb5e/learning-manufacture/last-gate/research-notes/2026-12-11-rank-two/Kernel-R-increment-14-public-column-and-binary-lists.md) applies on all hosts: for every vertex, specifying a nonzero vector and its exact image leaves a coset of a Sylow 2-subgroup V₄; local product relations on these four-element lists are exactly affine, after taking any local satisfying baseline. Thus the compatible witnesses on these lists are parametrised bijectively by an affine space over F₄ (or over F₂ in two coordinates per letter). We use this result also on punctured hosts. The relative Sylow lifts, sparse trajectories and public moment elimination of increments 10, 13, 15, 17 are not assumed to produce a correct reference or column prediction.

## 1. Exact quotient of a projective-point list

A supplied projective pair p_v→q_v leaves twelve possible letters, a coset of A₄, the stabiliser of a point. Choose a deterministic base letter B_v mapping p_v to q_v and write the left relative correction g_v=z_v B_v⁻¹ in Stab(q_v). Its quotient s_v in A₄/V₄≅C₃ is a scalar in F₃ (fix a generator for each stabiliser). The four lifts of a prescribed s_v form a V₄ coset. Thus, if the vector of all s_v is known, increment 14 finishes by Gaussian elimination. The point of the present section is to extract linear equations on s_v from overlapping constraints, without assuming the shared-trajectory alignment of increment 16.

### 1.1. Exact local table

For one line, enumerate the 12² possibilities for its first two letters and determine the third by the public equation. If the relation is nonempty, use a satisfying local tuple as a baseline. Relative corrections, transported by the corresponding prefix products, lie in the point stabilisers A_x,A_y,A_z and have product e. The original quotient parameters differ from these transported quotients by a nonzero linear factor (±1 over F₃) and an affine shift at each position. The following table therefore applies to arbitrary point-list cosets after that change of coordinates.

| Distinct transported points | Number of group triples | Number of distinct F₃ quotient triples | Group triples per quotient triple |
|---:|---:|---:|---:|
| 1 | 144 | 9 | 16 |
| 2 | 36 | 9 | 4 |
| 3 | 27 | 27 | 1 |

For one distinct point, the common A₄ quotient gives one nonzero linear equation (sum of three quotients is zero). For two distinct points, the factor in the stabiliser occurring only once must lie in the intersection of the two stabilisers, a C₃. Its images in the two A₄ quotients are isomorphisms, so there is again one equation with all three coefficients nonzero. For each quotient triple the two factors in the repeated stabiliser have four compatible choices in total. This proves the first two rows.

Here is a direct matrix argument for the last row, also explaining the coupling used below. Choose determinant-one input/output frames P_v,Q_v for the prescribed projective points. Each letter is written as Q_v B_v P_v⁻¹, where in this paragraph B_v denotes the upper triangular matrix

    B_v = [[a_v, b_v], [0, a_v⁻¹]],    a_v∈F₄*, b_v∈F₄.

Put C=P_a⁻¹ Q_b, D=P_b⁻¹ Q_c, E=P_c⁻¹ Y_j⁻¹ Q_a. The line equation is

    B_a C B_b D B_c E = I.

The three transported points are distinct exactly when c=C₂₁, d=D₂₁, e=E₂₁ are all nonzero (each zero tests coincidence of one pair of consecutive projective points, using the public line to close the third pair). Taking the (2,1) entry in C B_b D=B_a⁻¹ E⁻¹ B_c⁻¹ gives

    b_b = (D₁₁/d) a_b + (C₂₂/c) a_b⁻¹ + (e/(cd)) a_a a_c⁻¹.       (1)

For any given nonzero scales a_a,a_b,a_c this uniquely determines b_b. The matrix M=C B_b D now has nonzero (2,1) entry. In B_a M B_c=E⁻¹, the (2,1) entry already agrees; the (1,1) and (2,2) entries uniquely determine b_a and b_c, respectively, since their coefficients contain nonzero M₂₁. Determinant one then forces the (1,2) entry to agree. Hence each of the 3³ scale triples has exactly one lift. Taking discrete logs of a_v gives the quotient parameter in F₃, up to the fixed generator and baseline conventions.

Consequently a line with three distinct transported points places no restriction on the scale triple by itself, even though its translations are uniquely determined by that triple. But the same translation at a vertex must satisfy all its occurrences of (1). This is information lost by projecting each line separately.

The checker exhausts all 125 ordered triples of transported point stabilisers: five have one distinct point, sixty have two, sixty have three. It verifies all counts in the table, and verifies the affine quotient plane with nonzero coefficients in both non-rainbow cases. This is independent of the above matrix proof.

### 1.2. Star quotient hulls

Given all projective pairs, define R_j to be the finite relation of twelve-letter choices on line j, computed from public Y_j. For a vertex v whose incident lines have pairwise disjoint other vertices, take the simultaneous relation of the entire star. It uses at most nine variables in a 4-regular host. Project this relation onto the F₃ quotients of these variables and take its affine hull. Add its affine equations to the global system in s∈F₃^n, together with the hulls of the individual line projections. If a star has repeated other vertices we may skip it: this merely discards necessary conditions. If a local relation or star projection is empty, the supplied-list problem is inconsistent.

The hull is constructed without enumerating all 12⁹ tuples. Fix one of the at most twelve centre letters. On each of the incident lines, list the quotient pairs of its other vertices which extend that centre letter. If every list is nonempty, the corresponding projected star is a Cartesian product of these pair lists, with the centre quotient fixed. Choose one base point, and take differences within each pair list, embedded in its two coordinates. These span the affine hull of that product. For the union over centre letters, also add the differences of their base points. The resulting subspace is exactly the affine hull of the star projection. Taking its annihilator gives the required affine equations. This is constant work per star for degree four, apart from global Gaussian elimination. The calculation does not assume that the true projected relation is affine.

**Theorem 1 (exact quotient-hull decoder).** On any such host, if the global affine scale system is consistent and has nullity k, deciding the existence of a compatible group witness, and finding one when it exists, takes 3^k poly(n+m) time. For each of its 3^k solutions, restrict each letter to the four-element V₄ coset of its chosen scale. Apply the exact column decoder (increment 14), and verify the full public products and prescribed point pairs. Every compatible witness has a scale vector in every local hull, hence in the enumerated affine space; the final decoder is exact for each scale vector. This establishes soundness and completeness. The nullity is observable from H,Y and the supplied pairs. No uniform bound k=O(log n) is asserted.

## 2. A positive experiment and its asymptotic counter-test

### 2.1. Executed tests

`Kernel-R-increment-18-projective-quotient-check.py` uses exact group multiplication and exact modular elimination over F₃ and F₂. It generates simple ordered 4-regular configuration-model hosts, uniform planted W, and independent uniform input points p_v. The correct q_v=W_v(p_v) are supplied to the solver. The solver is not given W, the correct quotient scales, or any of the translations. All final words are verified independently against the public group products. There are eight hosts per size, with reproducible random seeds 1800+n.

| n | Mean nullity, individual lines | Mean nullity, with star hulls | Verified reconstructions |
|---:|---:|---:|---:|
| 30 | 7.125 | 0.125 | 8/8 |
| 60 | 19.75 | 0 | 8/8 |
| 120 | 33.75 | 0 | 8/8 |
| 300 | 87.75 | 0 | 8/8 |

In 31 of the 32 cases the quotient-hull system has nullity zero; the remaining case has nullity one. All 32 returned words equal the planted word. The F₂ completion was actually performed; it was not inferred from the rank alone. On 36 further six-vertex cases, the solver agrees with independent exhaustive list search using a peeling schedule: all twelve planted cases accept, all twelve cases with one altered hint reject list compatibility, and all twelve independently random targets with publicly chosen locally consistent point images reject list compatibility. These rejections are not unrestricted NO verdicts unless independently proved; the latter test only checks whether the specific supplied lists contain a witness.

The data file contains the individual ranks, exact decisions and verification flags. These are small finite tests, not evidence of an asymptotic full-rank theorem. In fact the following exact counter-test rules out such a theorem for this uniterated star hull.

### 2.2. Rare local patterns force a linear nullity asymptotically

**Proposition 2.** On a typical random host, with uniform independent W and uniform independent input points at each vertex, the particular scale system of §1.2 has, with high probability as n→∞, nullity at least c n for some positive constant c. The constant obtained here is extremely small. The result is not a time lower bound for all decoders supplied with point images.

Proof. Consider a root v whose primal radius-two incidence exploration is a tree: four lines at v, eight neighbouring variables, three further lines at each of those eight variables, and forty-eight fresh variables there, 57 vertices in total. Fix the following local event. All 57 planted letters are e; choose p_v=0, and, in cyclic order with v first, choose projective points 1 and 2 at the other two vertices of each of the four root lines. At each of the three other lines of a first-level neighbour w, choose the points of the two fresh variables to be p_w. The correct q's equal these p's. All relevant public targets are e. This event is possible for arbitrary orderings because product e is invariant under cyclic rotation. It has a fixed positive probability at least (60·5)^(-57), conditional on H.

Use the identity letter as base for p=q (an arbitrary other base only translates the quotient coordinates). For each t∈F₃, the scale assignment s_v=t and s=0 at every other vertex belongs to the individual-line and star hull constraints around v, as a homogeneous difference from the planted assignment:

- In a root line, all three points are distinct. Its quotient relation is the full F₃³, with a unique lift for given scales. The three stabilisers, read cyclically from v, are identical across the four root lines, so these lifts choose exactly the same letter at v. Therefore the scale assignment is realised on the entire star centred at v.
- In a star centred at a first-level neighbour w, use the lift from its root line. Since s_w=0, its letter is in V₄. Every other line of this star uses the same point stabiliser at all three vertices. Assign the inverse of w's letter to one of the fresh vertices and the identity to the other. All three quotient values on that line are zero, and the product is e. Thus each such star admits the claimed scale vector locally.
- Every other star omits v, and hence sees the same scale vector as the planted assignment. Its hull constraints are unchanged.

It follows that the coordinate unit vector at v belongs to the homogeneous global star-hull kernel. The local solutions in the preceding bullets need not be mutually consistent as group letters across different stars; this is precisely why they can give an extra direction in the relaxation. This proof asserts a direction in the relaxed scale system, not an actual second witness.

On good random hosts all but o(n) roots have tree neighbourhoods to this fixed depth. Bounded primal degree eight gives a packing of Ω(n) such roots with pairwise disjoint radius-two neighbourhoods: greedily select a root and discard the vertices at primal distance at most four, of which there are at most a fixed constant. Conditional on H, the displayed local events for these roots are independent in W,p, each with fixed positive probability. Chernoff gives Ω(n) successful events with high probability. Their root coordinate unit vectors are distinct and linearly independent. This proves the proposition. ∎

The checker explicitly constructs the 57-vertex tree patch (28 lines, leaves not regularised) and confirms that the root unit vector satisfies every homogeneous equation of the star-hull system. The proof of the proposition embeds exactly this patch in genuine random regular hosts; regularisation of the test patch is not needed. The proposition applies to the simple, uniterated hull construction of §1.2. It does not apply to a solver that repeatedly conditions and shrinks local lists, adds larger region constraints, or removes locally supported modes by another method.

## 3. Main new composition: affine erasure decoding with a linear number of missing columns

Increment 14 allowed an obvious 15^r enumeration for r missing vector images, polynomial when r=O(log n). On good hosts this is unnecessary for *known erasures*, even when r is a small positive linear fraction of n. The key is to quotient the affine solution space before reconstructing the erased region.

Let U be a known set of vertices at which no list is supplied. At every vertex v outside U suppose given a four-letter coset L_v of a Sylow 2-subgroup (equivalently, a nonzero vector and its specified image). Write S=N(U), s=|S|. Assume

    s ≤ min(δ, κ/2)n,       κn≥4.                                (2)

It suffices that |U| ≤ η n with η=(1/4)min(δ,κ/2). No hypothesis about the true letters in U is made. We ask for a witness to Y compatible with the supplied lists elsewhere; they may themselves be inconsistent with Y.

**Theorem 3 (linear erasure decoder).** Under (E),(J) and (2), there is a uniform algorithm on the good-host family which decides compatibility and enumerates every compatible witness in polynomial time, with at most K exterior branches. In particular it need not enumerate any of the 15^|U| missing vector images.

Proof.

1. Omit every line in S, and omit the variables of U. For each remaining line all three lists are four-element V₄ cosets. Use the exact affine local relations of increment 14 and solve the resulting global system by Gaussian elimination. Let A be the solution space in the list parameters (one F₄ scalar, or two F₂ bits, per remaining vertex). If this is inconsistent, no compatible complete witness exists. Otherwise A is an affine space which parametrises *actual* group solutions to all visible equations. Its dimension may grow linearly with |U|.
2. Compute the two-mark closure C of S: start with the lines of S marked, then add any variable incident to two marked lines, and mark all its lines. At the end M=S∪N(C), U⊆C, |C|≤4s/3≤κn, and every vertex outside C meets at most one line of M. These are exactly the properties proved in increment 12. All vertices in U are eventually added because their four lines were marked initially.
3. Every element of A is a true partial group assignment on V\U satisfying all lines outside S. Extend it arbitrarily on U (e.g. by the identity); no line outside S is affected. Thus all these extensions belong to Z(S,Y_{-S}) of increment 12. That theorem says their restrictions to V\C can have at most K distinct values: if two differ outside C, their exterior disagreement exceeds κn, whereas their images all belong to the same output ball of radius s≤δn. This conclusion holds for arbitrary, possibly atypical public targets.
4. Project A onto the list parameters at V\C by linear algebra. Because each list parametrisation is bijective, this affine projection has at most K elements. In F₄ language its dimension is at most log₄ K; in F₂ language at most log₂ K. Compute a basis of the projection of the homogeneous kernel and a projected particular solution, and enumerate only that projected space, not A itself. Every exterior assignment in this projection can be decoded into group letters without choosing any of the eliminated parameters.
5. For each exterior candidate fix its letters on V\C. With all of the actual targets Y now available, reconstruct C by ordinary peeling: any nonempty unknown set D⊆C has a line meeting it exactly once by expansion, and that line determines its unique unknown letter. Choose a deterministic peeling schedule from H,C, independent of the candidate. Verify every public line and all supplied lists, including those at vertices in C\U. Accept and output exactly the verified candidates. If a compatible witness existed, its parameters outside U belong to A, its exterior restriction was enumerated, and peeling necessarily reconstructs it. Conversely every accepted word has the required compatibility. Thus the method is exact. ∎

This is a uniform polynomial-time algorithm on the stated good-host family because the exterior projection has constant cardinality. The closure and peeling are deterministic, and Gaussian elimination is polynomial. The constants are those of the joint count, not practical small constants. On hosts outside the guarantee the algorithm may have a large projection or a nonpeelable closure; a bounded implementation should return UNKNOWN if it cannot complete. It must not turn such a failure into an unrestricted NO verdict. Note that the proof uses the *exact* local affine relations for V₄ cosets. An arbitrary affine relaxation with spurious assignments (for example the star quotient hull itself) cannot be substituted in step 3 without justification.

This theorem differs from the earlier non-uniform fixed-background decoders: the exterior configurations are now **computed** from H,Y and the supplied cosets by Gaussian elimination, not incorporated as unknown advice. The supplied cosets are a new input promise, not information that we have extracted from Y alone. The result does not require W to be typical, nor the unknown witness to be close to a given word, and can reject an inconsistent collection of supplied cosets. It extends known-erasure handling from logarithmic to linear size in the stated window. It does not solve unknown locations of erroneous predictions. If a procedure can identify a set U containing all its erroneous columns, however, those columns may be discarded.

### 3.1. Hybrid with the star quotient and with public moment projections

Let A₃ be the affine scale space of §1.2. For any set U meeting (2), project A₃ onto the scales outside U; write k_out for the projected dimension. Enumerate at most 3^k_out exterior scale vectors. For each, the supplied projective pairs outside U and these scales determine four-letter cosets there. Apply Theorem 3 to recover the full word; test also the original prescribed point pairs in U. This is exact in time 3^k_out poly(n+m), regardless of the total nullity of A₃. In particular, if all nonconstant scale coordinates lie in U, one affine erasure solve suffices even if k=Θ(n). This can remove locally supported false directions like the unit directions of §2.2 if their support is within the allowed window. We have not proved that the union of ambiguous coordinates of the star relaxation is that small on random hosts. One need not assume it: the support of an affine space's nonconstant coordinates is observable by Gaussian elimination; if it is too large, the polynomial-time guarantee does not apply.

The same argument is a new stopping criterion for the public moment algorithm of increment 17. Project its affine first-column space further onto the columns outside U. If the projected dimension is k_out, enumerate at most 4^k_out candidate column assignments there, discard zero columns, and call Theorem 3. Any true witness appears in this projection. In particular, the moment solver can stop as soon as the undetermined first columns are confined to an allowed linear-size U, even if the remaining full column projection is exponentially large as a set. It need not prove every column or reduce the *total* rank to O(log n). The moment solver of increment 17 does not yet meet this weaker criterion in general; on the larger degree-four examples its uncertainty was spread over all vertices.

More generally, any public algorithm producing correct vector images at all but ηn *known* abstentions, or a polynomial list of such partial global predictions one of which is compatible with a true witness, can be finished in polynomial time. This is a weaker constructive target than requiring all columns, and the final erasure decoder is now proved. It does not supply the public prediction algorithm itself.

### 3.2. Finite erasure checks

The checker implements Theorem 3 in two-bit coordinates. The test deliberately erases vertices so that other vertices become entirely isolated in the punctured problem: each selected centre has one erased neighbour on each of its four lines. Its V₄ coset then gives two artificial free bits in the visible affine system. The test uses a single reproducible simple random host at n=600 and uniform W, with true four-element cosets supplied outside the erased set. The erased sets are nested; the selected centre stars are disjoint at their vertices.

| Erased vertices | Marked lines initially | Closure size | Full F₂ nullity | Exterior projected nullity | Result |
|---:|---:|---:|---:|---:|---|
| 4 | 16 | 7 | 2 | 0 | planted witness recovered |
| 8 | 32 | 14 | 4 | 0 | planted witness recovered |
| 16 | 64 | 600 | 8 | 0 | UNKNOWN: nonpeelable closure |
| 32 | 123 | 600 | 16 | 0 | UNKNOWN: nonpeelable closure |

The two successful cases remove all artificial degrees of freedom before attempting a group completion; no missing letter or missing scale is guessed. The two larger cases are important failures of the applicability condition at this finite size. Their closures grow to the entire host, where peeling cannot start. A zero-dimensional exterior projection there says nothing about inversion because the exterior is empty. The implementation correctly returns UNKNOWN, not NO. These four experiments are not a test of the conservative asymptotic bound (2); in particular they are not claimed to satisfy that bound. The script also has a cap on projected enumeration in the experimental decoder; the cap is not reached in these four trials. The theoretical algorithm enumerates the whole bounded projection under its hypotheses.

## 4. A public-only projection that is always feasible: why local point selection is not sufficient

There is a simple exact obstruction to the tempting idea of selecting projective images directly by local projected consistency, then trusting that they extend. It also explains why the star decoder, although useful, cannot be confused with a solution of public extraction.

Fix arbitrary input points p_v at all vertices. On a line (a,b,c), for any proposed outputs q_a,q_b,q_c, define the three link flags

    L₁=[q_c=p_b],     L₂=[q_b=p_a],     L₃=[q_a=Y_j(p_c)].

**Proposition 4.** The number of group triples compatible with the proposed point images and product Y_j is 27,36,0,144 when the number of true link flags is 0,1,2,3, respectively.

Proof. Put r=Y_j⁻¹(q_a). Choose letters c,b mapping p_c→q_c and p_b→q_b. The first letter a is then forced by the product, and a(p_a)=q_a holds precisely when b(c(r))=p_a. If r=p_c, the intermediate value is q_c; if q_c=p_b, compatibility is equivalent to q_b=p_a and there are 12² choices. If q_c≠p_b, compatibility requires q_b≠p_a; prescribing the second image of b leaves three choices, while c has twelve, giving 36. If r≠p_c, its image u under c can be any of the four values different from q_c, each with three lifts. When q_b=p_a, u must equal p_b, which is possible exactly when p_b≠q_c and then gives 3·12 choices. When q_b≠p_a, u must avoid p_b as well as q_c; there are four choices if p_b=q_c and three otherwise, and each has 3·3 lifts. This gives the table. The calculation uses only sharp 3-transitivity (and hence the three completions of two prescribed images). ∎

It follows that the single-line projected relation on the q's forbids exactly two true flags. This projected relation is globally feasible for **every** Y on every degree-at-most-four host, with distinct variables per line. At each vertex at most four values of q_v occur as distinguished values in its incident flags (one per line). Choose q_v avoiding all of them. There is always at least one of the five values left. This choice is computed from H,Y and the fixed inputs in linear time; every line has zero true flags and hence admits 27 local lifts. There is no guarantee of a common global lift. For a 4-regular host, |G|^n<|G|^m, so NO words exist, and even they admit this public locally consistent choice.

Thus the local projection onto single point images is not merely an incomplete relaxation; it can always be satisfied by a public, trivial construction. One must exploit global coupling of the quotient/translation equations to select useful point images. The checker verifies the table for all sixty Y_j and all 125 proposed image triples with p_a=p_b=p_c=0. The proof covers arbitrary p. In the twelve six-vertex tests of §2.1 on independent random Y, this public choice was locally compatible but rejected by the full supplied-list solver, as checked by an independent exhaustive list search. This is not a probability estimate or a claim that those twelve public words had no unrestricted witness.

## 5. Conclusion and direction

- The projective quotient has an exact local trichotomy. Distinct transported points give three independent scales but uniquely prescribed translations; these translations must agree across the four occurrences. The star hull captures some of this coupling by global Gaussian elimination. Its excellent small-instance ranks do not imply a uniform rank bound: the rare local pattern in §2.2 gives linearly many spurious unit directions asymptotically under the stated random-hint law.
- The bounded-branch theorem of Kernel R can be used constructively, not merely as a fibre-size statement. Exact affine coset systems with a small erased region can be solved and quotiented before group reconstruction; the erasure decoder finds every compatible witness without enumerating the missing columns. The ambiguity may have linear dimension, provided its support is localised in the permitted region. This is the new rigorous reduction in the required public information. It applies to arbitrary targets on the good hosts, not just typical planted words.
- For a genuinely public-only algorithm, a possible continuation is to compute the quotient/column information outside a detectable small set, rather than trying to make every intermediate algebraic space have small dimension. This can combine with the moment solver of increment 17. It must generate that partial information from H,Y themselves. The local choice of point images in §4 is not enough, and neither the star hull nor the erasure theorem supplies the missing extraction procedure.
- No general polynomial-time public inverter is claimed; no asymptotic bound on the ambiguity support of the new star hull is claimed. The two nonpeelable erasure tests explicitly record failure of the sufficient conditions. We do not infer a complexity lower bound from any of the failed methods. P versus NP and the global random-host completeness question remain open.

**Reproduction.** The standalone Python checker requires NumPy. Run from the directory containing the script:

    python3 Kernel-R-increment-18-projective-quotient-check.py --out Kernel-R-increment-18-projective-quotient-results.json

The accompanying JSON is the actual output of the completed run. The local tables, 32 planted supplied-point decodes, 36 exhaustive comparisons, local unit-direction patch, and four erasure trials were executed. An earlier unoptimised dense-elimination run timed out at the largest size; the final code updates only affected rows and completed. The code implements the star solver and the binary erasure decoder; the general hybrid enumeration over a projected F₃ or F₄ space in §3.1 is proved on paper, not separately benchmarked. No new Lean build, GitHub commit, independent re-audit of the host hypotheses, or literature novelty claim.

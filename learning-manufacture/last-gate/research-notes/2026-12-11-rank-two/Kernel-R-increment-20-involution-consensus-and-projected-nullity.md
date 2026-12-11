# Kernel-R — increment 20: involution consensus and uniform projected nullity under erasures

11 December 2026. **Research note for arbitration. No general polynomial-time public inverter and no resolution of P versus NP.** The dual-synchronization method of increment 19 still requires a nonlinear master. This pass replaces the master by exact linear algebra for a new, precisely specified one-step neighbourhood of an arbitrary local-copy model. It also gives a more general erasure theorem for linear systems with arbitrary invertible block coefficients, even when their solutions are not actual group witnesses. Neither result constructs a suitable local-copy model from the public word in general. The independent public initializer is tested and its limited coverage is proved.

## 0. Setting and dependencies

Let k=F4, G=SL2(k)≅A5, V=M2(k). Let H have n vertices and m=4n/3 ordered triples of distinct vertices, with degree four and no repeated unordered triples. The public targets are Y_j∈G. The model and good-host expansion event are those of [HOST-MAP, merged PR #56, §3.7](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md#L2608-L2624): for a fixed κ>0 in the proved window, |N(D)|≥11|D|/4 whenever |D|≤κn, hence |∂₁D|≥3|D|/2. Use the configuration-model type count with the bounded-factor conditioning to simple hosts in that source and §1.13. These asymptotic host estimates are assumed as stated in the repository; this note does not re-audit them.

The closure argument is from increment 12; the exact three-nilpotent identity is from increment 14. Increment 18 used the joint count for actual group witnesses to quotient an exact affine coset space. Here the homogeneous spaces may consist of arbitrary matrices, including singular matrices, so that group-witness joint count cannot directly be used. Section 2 proves the required replacement. References: [PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57), increments 06, 10, 12, 14, 16, 18, 19. The local-copy model is a choice B_{j,v}∈G at every occurrence of v on j, such that B_{j,a} B_{j,b} B_{j,c}=Y_j. Such models are trivial to construct line by line from Y alone. Their occurrences need not agree, and their columns need not agree. This freedom is important here.

## 1. Exact linearization of a simultaneous one-step synchronization

A one-step change of a line is a replacement of all three of its letters, preserving the public product, such that each new letter differs from the previous one by left multiplication by an involution or the identity. Write T={g∈G:g²=I}. In SL2(F4), trace zero is equivalent to membership in T: the characteristic polynomial of a determinant-one matrix is x²+tr(g)x+1, so tr(g)=0 implies (g+I)²=0 and conversely. |T|=16.

**Theorem 1 (exact affine one-step test).** Given H,Y and a local-copy model B, an assignment Z of matrices in M2(k) is a synchronized group witness that is at one step from B on every line if and only if

    det Z_v = 1 for every v,
    tr(Z_v B_{j,v}^-1) = 0 for every occurrence (j,v),
    Z_a B_{j,b} B_{j,c} + B_{j,a} Z_b B_{j,c}
      + B_{j,a} B_{j,b} Z_c = Y_j   for every j=(a,b,c).       (1)

Apart from the individual determinant tests, (1) is one affine linear system in 4n scalar entries over F4. There are four scalar product rows and three trace rows per line. It involves no master search over local choices and does not require common columns in B.

Proof. Fix a line and write its baseline letters as A,B,C. Put

    h₁=Z_a A^-1,
    h₂=A Z_b B^-1 A^-1,
    h₃=AB Z_c C^-1 (AB)^-1.

Their product equals Z_a Z_b Z_c Y_j^-1. The determinant and trace restrictions give h_i=I+N_i with N_i²=0. For three square-zero matrices in dimension two in characteristic two, the product of I+N_i is I if and only if their sum of N_i is zero (increment 14, Lemma 1). Briefly, a product of two involutions is an involution only if they commute; two commuting square-zero matrices in dimension two have product zero. Conversely a square-zero sum of two square-zero matrices forces commutation and then zero product. Thus the product condition on h is precisely h₁+h₂+h₃=I. Multiply this last identity on the right by Y_j=ABC to get the last equation of (1). All steps are equivalences once det and trace hold. ∎

The derivative-looking last row is therefore exact on this specified neighbourhood; it is not Newton iteration with an unproved error term. Without the trace restrictions and determinant tests it is only a linear relaxation. At a fixed arbitrary model B, every coefficient map in the four product rows, viewed as one block equation in V, is invertible: right multiplication by BC, left and right multiplication by A and C, and left multiplication by AB. No assumption of typicality of B is needed.

### 1.1. Exact intersections of two occurrence neighbourhoods

If a vertex has two distinct occurrence baselines, translate one to the identity and write g≠I for the other. The possible common new letters are the intersection T∩Tg, up to right translation. Its size depends only on the order of g:

| order of g | size of intersection | structure |
|---:|---:|---|
| 2 | 4 | V4 |
| 3 | 3 | reflection coset of C3 |
| 5 | 5 | reflection coset of C5 |

Indeed h and hg^-1 are involutions exactly when hgh=g^-1. For order two this says h is in C_G(g)=V4, all of whose elements are in T. For odd order p=3,5 the elements inverting g are the reflection coset of its cyclic Sylow subgroup in its dihedral normalizer. Additional occurrence baselines only shrink the allowed set. The point of (1) is that it treats such mixtures of different cyclic-coset types, and also the 16-element domains at already synchronized vertices, in one common F4 system. We do not infer a linearization of arbitrary products of mixed-order corrections.

A useful obstruction to using this step as a direct improvement of increment 19 is the following. If two distinct baselines have the same first column, they differ by a nonidentity element of the corresponding left Sylow-2 stabilizer of that column. Every one-step common replacement must differ from the first baseline by an element of this same V4, by the order-two case above. Therefore that common column cannot be changed in a single involution-consensus step at a vertex where the common-column occurrence parameters disagree. The step is not a way of correcting a wrong column merely by solving the old synchronization system.

## 2. New uniform projected-nullity theorem, without group-valued solutions

This section extends the entropy proof of uniform bounded nullity (increments 06, 10, 16). It allows arbitrary invertible block coefficients from a fixed finite collection, independently at every occurrence, and a small linear number of omitted lines. Its bounded object is the projection onto the exterior of the two-mark closure, not the entire kernel.

Let k0 be any fixed finite field, V0 a fixed nonzero finite-dimensional vector space over it, d=dim V0, and let T0 be a fixed nonempty finite collection of ordered triples of invertible linear maps V0→V0. Put D0=|T0|. For each line choose arbitrarily a type (A_1,A_2,A_3) in T0 and impose the homogeneous block equation

    A_1 x_a + A_2 x_b + A_3 x_c = 0.                 (2)

For an omitted set S of lines, let L_{-S} denote this system restricted to the other lines. For S define C=C(S) by initially marking S, then repeatedly adding a vertex with at least two marked incident lines to C and marking all its lines. Write M=S∪N(C) for the final marked lines.

**Theorem 2 (uniform projected nullity).** There exist constants λ>0 and K_lin independent of n, depending only on the finite alphabet, T0 and κ, such that with high probability over the random simple ordered host, simultaneously for every choice of local coefficient types and every S with

    |S|≤min(κn/2, λm),   κn≥4,

we have

    dim_{k0} proj_{V(H)\C} ker L_{-S} ≤ K_lin.       (3)

The same bound holds for every homogeneous subspace of that kernel and hence for the homogeneous directions of any consistent affine system adding more linear rows. Coefficients and S may depend on H and on arbitrary public data. The constants produced by the proof are very large/small respectively. There is no practical claim about their values.

### 2.1. Closure and exterior distance

Each addition to C introduces at most two new marked lines. At any stage with |C|≤κn, expansion and |N(C)|≤|S|+2|C| give |C|≤4|S|/3. A first-crossing argument using |S|≤κn/2 and κn≥4 prevents C from ever reaching floor(κn), so this bound applies at the end. Every exterior vertex meets at most one line of M. In particular |C|≤κn.

For x in ker L_{-S} put R={v outside C:x_v≠0}. If 0<|R|≤κn, then every line meeting R exactly once and outside M has exactly one nonzero block in the visible equation, since it avoids C. Invertibility of the coefficient at that block contradicts (2). Therefore ∂₁R⊆M. Each vertex of R meets at most one line of M, implying |∂₁R|≤|R|, contrary to expansion. Thus every nonzero vector in the projected kernel has block Hamming weight >κn. This uses only invertible coefficients, not that any matrix in the system has determinant one.

### 2.2. First moment, simultaneously over the masks and coefficients

Set h0=4 ln D0+2, ε=exp(-2h0/κ), J=ceil(1/ε), and t=dJ+1. Suppose the dimension in (3) is at least t. Choose vectors x^(1),...,x^(t) in the punctured kernel whose exterior projections are independent. Colour vertex v by c_v=(x_v^(1),...,x_v^(t))∈V0^t. Let ν be its empirical distribution.

If H(ν)≤h0, then the total mass of colours of frequency less than ε is at most h0/ln(1/ε)=κ/2. At most J colours remain. Requiring a combination of the t vectors to vanish on those heavy colours gives at most dJ scalar linear equations. A nonzero combination exists. It is supported on at most κn/2 vertices, and its exterior projection is nonzero by independence. This contradicts §2.1. Hence H(ν)>h0.

Call a colour triple allowed if it satisfies one common type from T0 in every one of its t coordinates. On every unomitted line, the colour triple is allowed. For any two of its colours, there are at most D0 choices for the third colour in an allowed triple: each type determines the missing colour uniquely by invertibility. In the full empirical ordered line distribution Q, let u be the mass of disallowed triples. We know u≤|S|/m≤λ. Condition on whether a triple is allowed, and use the conditional entropy bound for each of the three positions. The three marginals Q_i average to ν by regularity. For λ≤1/2 we obtain

    H(Q) ≤ (2/3)∑_i H(Q_i) + ln D0 + h_bin(λ) + λ t ln|V0|
         ≤ 2H(ν) + ln D0 + h_bin(λ) + λ t ln|V0|.     (4)

Choose λ>0 so small that h_bin(λ)+λ t ln|V0|≤1/4. This is possible because t and V0 are fixed. Here h_bin is binary entropy in natural logarithms, with h_bin(0)=0.

For fixed ν,Q the expected number of vertex colourings of these types in the ordered configuration model is exactly

    multinomial(n;nν) multinomial(m;mQ) / multinomial(4n;4nν).

Its exponent, up to O(log(n+1)) with the fixed alphabet V0^t, is

    Ψ=(4/3)H(Q)-3H(ν)
       ≤ [4ln D0+1-H(ν)]/3 < -1/3.

Summing over the polynomially many types gives probability o(1) of any such colouring. Conditioning on simplicity costs a bounded factor. Intersect with the expansion event. There is no separate union bound over the masks, or over the coefficient choices: the allowed union and the mass u of disallowed triples already permitted every one of them. A counterexample to (3) on the expansion event would produce exactly one of the counted colourings. Take K_lin=t-1. Additional homogeneous rows only shrink the space and its projection. ∎

This is different from the earlier estimate that removing s lines can increase nullity by at most d s. That estimate can grow linearly. Here all but a constant-dimensional part of the freedom is confined to a computed region of size at most 4s/3. It also differs from the exact-affine coset erasure theorem of increment 18: the affine space in this theorem need not consist of group assignments. A direct application of the group-witness joint count to such an affine space would not be justified.

## 3. Exact one-step consensus with known linear erasures

**Theorem 3.** On the good hosts of Theorem 2 for V0=M2(F4) and the finite type collection in (1), given H,Y, arbitrary local baselines satisfying the actual public products outside S, and a known S in the window of Theorem 2, one can decide and list all true witnesses Z whose relative occurrence corrections are in T outside S in polynomial time. No value of Z, no column, and no global reference is supplied. The local baseline compatibility is the additional input promise; it does not follow from the public word alone.

Algorithm and proof:

1. Construct the product and trace rows of (1) only on the visible lines. Solve this affine system over F4. Inconsistency rules out the specified one-step-reachable witnesses, not every possible witness.
2. Compute C(S) and project the affine solution space onto the 4|V(H)\C| exterior scalar entries. Every block coefficient in the homogeneous product equations belongs to one fixed finite collection: for (A,B,C)∈G³ use X↦XBC, X↦AXC, X↦ABX. All are invertible. There are at most 60³ types, so Theorem 2 bounds the exterior affine dimension by K_lin, irrespective of how large the full nullity is. The trace rows are extra linear constraints and cannot increase it.
3. Enumerate at most 4^K_lin exterior matrix vectors. Discard any with a nonunit determinant. Each remaining exterior assignment consists of actual letters in G. The interior C has size at most κn, so peeling by unique-neighbour lines with the **full** targets reconstructs at most one extension for each exterior candidate. Verify every public line and every required visible relative trace condition. This check is essential: the affine solutions may contain spurious matrices and the peeling must not be used as evidence of consistency without verification.
4. Return exactly the verified candidates. A true reachable witness satisfies all initial rows by Theorem 1, so its exterior appears in the enumeration, and its interior is forced by peeling. Conversely each returned candidate is checked to be a true witness with all required corrections. All work is polynomial, including the bounded enumeration, on the explicit good-host event.

With S empty this is already a one-shot polynomial test of simultaneous involution consensus. Unlike the master-oracle theorem in increment 19, there is no nonlinear solver hidden inside this restricted test. With S nonempty the interior determinant equations do not have to be solved by enumeration of arbitrary matrices; they are bypassed by reconstructing the true group letters via peeling. Outside the good-host guarantee the actual projected dimension and existence of a peeling schedule can be checked; a capped enumeration or nonpeelable closure returns UNKNOWN. A negative restricted verdict is never an unrestricted NO verdict for Y.

## 4. Three local moves suffice, but do not select a global path

For each target Y, consider the graph of its 3600 satisfying ordered triples, adjoining two triples if all three coordinatewise relative changes lie in T. Normalize a baseline triple to the identity triple by the same transported-relative map as in §1. This is a bijection to triples of product I, preserving adjacency (the relative quotient at each position is conjugated by a fixed prefix). Therefore the distance distribution from any baseline is the same. In the normalized graph the local neighbours, including self, correspond to the 76 triples in T³ of product I: any nontrivial ones lie in one V4, and there are five choices of V4, each providing 16 triples including the all-identity triple, hence 1+5(16-1)=76.

An exact breadth-first search on the 3600 states gives:

| distance from baseline | number of states |
|---:|---:|
| 0 | 1 |
| 1 | 75 |
| 2 | 2352 |
| 3 | 1172 |

The accompanying code enumerates all neighbours by the exact relative product formula and checks the third-coordinate condition. This proves diameter three for the finite graph. Thus any local-copy model B can be changed to any specified true synchronized witness in at most three simultaneous rounds of such moves, keeping all public products exact at intermediate stages (choose each line path independently, padding shorter paths with self moves). This is an existence result **given the final witness**. The first and second intermediate local models may depend on that witness, and choosing them is not supplied by Theorem 3. A bounded number of steps does not bound the cost of finding an appropriate sequence. One cannot conclude polynomial inversion by calling the one-step solver three times on arbitrary intermediate models.

### 4.1. Independent public baselines cannot supply the needed starting point

Fix H. For each line let a deterministic rule choose its local baseline from H and that line's target Y_j alone; independent external coins are also allowed, by conditioning on them. On the uniform planted law W∈G^n, conditional on Y_j, the planted triple is uniform on the 3600 satisfying triples. Exactly 76 are one-step reachable from the chosen local baseline. Thus the one-line compatibility probability is q0=76/3600=19/900.

Take a greedy matching of at least m/10 lines: each selected triple meets at most 9 other lines, since every vertex has degree four. These disjoint triples of W are independent, and so are their compatibility events for the conditioned local rule. If one-step compatibility holds except on an adaptively chosen set of at most s≤m/20 lines, at least half the matching must be compatible. Writing l for its size, the probability of this event is at most

    2^l q0^(l/2) = (2 sqrt(q0))^l = exp(-Ω(n)).       (5)

This uses only a union bound over subsets of the matching. It is valid even if the mask is chosen with knowledge of W. On hosts with the constant fibre bound K of §3.7, the probability of a planted output admitting *any* witness with this property is at most K times the relative count of compatible W: every output having one compatible witness has at most K preimages. Equation (5) then also rules out typical success by finding an alternative witness. This theorem concerns local initialization, not an initializer computed using globally coupled public data, and not arbitrary inversion algorithms. It explains why selecting independent satisfying triples and applying Theorem 3 does not provide the desired general inverter.

## 5. Executed finite checks

The standalone script `Kernel-R-increment-20-involution-consensus-check.py` uses exact F4 arithmetic, NumPy for packed-array Gaussian elimination, and no SMT solver. All determinants, products, traces and finite group transitions are checked exactly. The script does not check the random-host first moment; the proof of that theorem is separate.

- All 16³=4096 trace-zero determinant-one correction triples: product identity agrees with the affine sum condition in every case; 76 satisfying triples.
- All 59 nonidentity relative centres: the intersection sizes are 4,3,5 for orders 2,3,5 respectively, in 15,20,24 cases.
- Complete BFS of the normalized 3600-state line graph verifies the distance histogram in §4.
- Four simple random configuration-model hosts at each of n=30,60,120,300 (seeds 2020+n). On each, sample uniform W. In the compatible-baseline test use W only in the generator to make an independently sampled involution move on each line. Give the solver H,Y and the resulting occurrence baselines, not W. The solver receives no synchronized letter or column. All 16 recovered W exactly; the full affine nullity was zero in each case. This is a test of the restricted decoder, not a way of constructing its input.
- On the same 16 hosts and words, instead choose independent uniform local baselines by drawing two group letters on each line and solving for its third. All 16 were rejected by linear inconsistency. These are restricted NO verdicts on **planted YES words**, not errors of the group inversion verifier. The distinction is precisely the missing initializer.

A separate test at n=300 (seed 2042) chooses disjoint centre stars and erases their lines, replacing the ignored baselines arbitrarily there. This leaves entire variables unconstrained in the affine system. The exact projection solver produced:

| number of erased centres | erased lines | closure size | full affine nullity | exterior nullity | verified reconstruction |
|---:|---:|---:|---:|---:|---|
| 1 | 4 | 1 | 4 | 0 | yes |
| 2 | 8 | 2 | 8 | 0 | yes |
| 4 | 16 | 7 | 16 | 0 | yes |
| 8 | 32 | 17 | 32 | 0 | yes |

All four returned the planted witness. The last case removes a 32-dimensional affine kernel by projection without enumerating any of its 4^32 elements. These finite masks are illustrative, not asserted to lie inside the extremely conservative window of Theorem 2. The checker uses an explicit cap of eight exterior dimensions and verifies the existence of a peeling schedule before treating full enumeration as a complete restricted decision; neither cap nor schedule caused UNKNOWN in these runs.

Reproduce the actual runs with:

    python3 Kernel-R-increment-20-involution-consensus-check.py --out Kernel-R-increment-20-involution-consensus-results.json

The accompanying JSON is the actual output of the completed run. All finite tests are separate from the asymptotic proof, and no experimental full-rank theorem is claimed.

## 6. What remains

The important new reusable result is Theorem 2: it localizes the ambiguity of arbitrary block-linear systems under known erasures, even when their affine solutions contain fake matrices. Theorem 3 uses it to give an exact synchronization operation with no nonlinear master on a precisely specified one-round neighbourhood. Its input, however, must be compatible with a witness through involution corrections outside a small mask. Independent local initialization provably almost never achieves this on the planted law. The three-round diameter is not a method for selecting intermediate models. For the common-column model of increment 19, a disagreed vertex cannot even change its common column in one synchronizing involution move (§1.1).

A general algorithm would still have to compute globally informative local baselines from H,Y (or a polynomial list of them, including one meeting the one-step condition) or provide a different global update rule that produces such baselines efficiently. The exact decoder and robust projected-nullity theorem do not provide this extraction step. The random-host problem is not known to be NP-hard; the results here establish neither NP⊄P/poly, P≠NP, nor P=NP. No external novelty claim, no new literature search, no GitHub commit, no Lean compilation, and no independent re-audit of the earlier asymptotic host estimates.

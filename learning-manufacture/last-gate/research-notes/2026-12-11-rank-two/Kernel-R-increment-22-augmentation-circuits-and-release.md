# Kernel-R — increment 22: exact augmentation obstruction, elementary flow circuits, and release-and-merge escape

11 December 2026. **Research note for arbitration. No general polynomial-time public inverter and no resolution of P versus NP.** The proposed universal monotone augmentation property is false on the class of simple 4-regular ordered hosts. We strengthen the counterexample from increment 21 by enumerating every paired involution move, not just sampled direction assignments, and also exclude any improving paired endpoint within two such rounds. We then prove a direction-search reduction to elementary graph circuits and construct an actual nonmonotone escape, from public data, on that instance. The escape reaches full consensus, but its bounded peeling-seed search does not have a general success guarantee on large expanding hosts.

## 0. Setting and scope

Let k=F4, G=SL2(k)≅A5, T={g∈G:g²=I}, of size 16. H is an ordered simple 3-uniform 4-regular host, n original vertices, m=4n/3 public lines, with target word Y. Each vertex's four occurrences are paired into two edges of the cubic multigraph D on the m public lines. A paired model z has one letter z_e∈G per pair edge, and satisfies the actual ordered product on every line. Full consensus is z_(2v)=z_(2v+1) for every original vertex v. The two pair edges of a vertex are denoted 2v and 2v+1.

Define the score

    A(z) = #{v : z_(2v)=z_(2v+1)}.

A paired involution round changes the edge letters to z'_e such that z'_e z_e^-1∈T, while preserving all public products and the pairing. Identity moves are allowed. The exact description of these moves by Sylow directions and scalar homogeneous equations is increment 21, §4, following the three-nilpotent lemma of increment 14 and the one-step test of [increment 20](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cde60c3324d853d5dc90e8c88efdead4d669d6b9/learning-manufacture/last-gate/research-notes/2026-12-11-rank-two/Kernel-R-increment-20-involution-consensus-and-projected-nullity.md). We use the explicit nine-vertex control from increment 21 and its reproduction files. The good-host expansion assumption used only in §4 is that of [HOST-MAP, merged PR #56, §3.7](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md#L2608-L2624). We do not independently re-audit the random-host estimates.

The question is not whether short paths to a known synchronized witness exist: the diameter-three result on a single line already gives such paths if pairing is allowed to break at intermediate rounds. The question is whether useful endpoints and paths can be found from H,Y alone with a uniform polynomial bound. The results below distinguish existence, enumeration of moves, and finding their destinations.

## 1. An exact obstruction to monotone paired augmentation

**Proposition 1.** There is a planted YES word on a simple 4-regular ordered host, and a paired model z with A(z)=5<9, for which:

- every nonidentity paired involution round has A(z')≤3;
- the identity is the only paired involution move preserving all five existing equalities;
- no sequence of at most two paired involution rounds reaches a model with A>5, even allowing temporary losses;
- every nonidentity single paired round increases the sum of the pairwise involution-Cayley distances, where the distance is zero for equality, one for a nonidentity quotient in T, and two otherwise.

Thus an unconditional strict-ascent theorem for these rounds, or a theorem promising a strict improvement within two paired rounds on every YES word, would be false. This is a finite counterexample in the simple regular class; it is **not** a counterexample to a statement restricted to asymptotically typical random hosts.

### 1.1. Complete certificate

Use SL2(F4) as in increment 20. Represent field elements by 0,1,2=ω,3=ω+1, ω²+ω+1=0. The integer labels 0,...,59 of group letters are the lexicographic enumeration of row-major determinant-one matrices with entries 0,...,3. Group multiplication is matrix multiplication. The checker uses precisely this convention.

The host, paired edge slots and targets, in row order, are:

| j | original vertices | pair edges | Y_j |
|---:|---|---|---:|
| 0 | 6,7,4 | 13,14,9 | 23 |
| 1 | 5,7,6 | 11,15,12 | 46 |
| 2 | 1,2,6 | 2,4,12 | 32 |
| 3 | 7,3,2 | 15,6,5 | 46 |
| 4 | 1,8,4 | 3,17,8 | 12 |
| 5 | 0,8,1 | 1,17,3 | 11 |
| 6 | 7,2,5 | 14,5,10 | 16 |
| 7 | 0,4,2 | 0,9,4 | 51 |
| 8 | 3,6,0 | 7,13,1 | 56 |
| 9 | 3,5,4 | 6,10,8 | 1 |
| 10 | 0,5,8 | 0,11,16 | 12 |
| 11 | 1,8,3 | 2,16,7 | 18 |

Initial paired edge letters, in order 0,...,17:

    z = [31,31,51,51,2,2,20,50,7,7,56,59,49,23,55,17,16,16].

The word is YES, for example the following actual synchronized assignment satisfies every public product:

    W = [0,27,16,56,47,43,0,15,54].

All degree, distinctness, pairing, initial product and final witness checks are executed in the checker. The known W is a YES certificate only; it is not given to the move search or the escape solver. In particular the five initially synchronized vertices are 0,1,2,4,8 and their letters need not be the corresponding letters of W.

For each line, enumerate the 76 normalized trace-zero product-preserving triples (including identity), then transport them through its known baseline letters. The set of possible values at each edge is its 16-element involution neighbourhood. The algorithm `neighbours` in `Kernel-R-increment-22-all-moves-check.py` intersects edge domains with the projections of all remaining allowed local tuples; it repeats until stabilization, then branches on a smallest nonsingleton domain. These reductions preserve every possible solution. Every leaf has singleton edge domains and satisfies every local relation. Therefore a complete traversal enumerates exactly every paired involution round, with no direction-sampling restriction. This is an exhaustive finite proof, not a polynomial bound for the enumeration on arbitrary hosts.

The complete distribution is:

| A(z') | 0 | 1 | 2 | 3 | 4 | 5 | 6–9 |
|---|---:|---:|---:|---:|---:|---:|---:|
| number of paired successors | 74 | 46 | 24 | 6 | 0 | 1 | 0 |

The sole successor of score five is the starting model. The only initially unsynchronized vertex that can be synchronized by any one round is vertex 5, in four successors, all of score one. The initial sum of pairwise involution-Cayley distances is 7, and its complete successor histogram is

    {7:1, 8:1, 9:3, 10:7, 11:17, 12:27, 13:29, 14:35, 15:26, 16:5}.

For each of the 150 nonidentity successors, the checker additionally searches its entire next-round domain for a solution with A≥6. It safely prunes a branch whenever fewer than six edge pairs have intersecting domains. If exactly six pairs still have intersecting domains, their equalities are necessary and can be imposed. All 150 searches are negative; the identity first round is already covered by the first histogram. There is no untested choice of local directions in this two-round check. This proves the proposition by a finite exhaustive certificate. ∎

### 1.2. A separate exact two-control barrier

The barbell skeleton of the increment 21 example has free edge groups

    (2,3), (11), (12), (17),

where the first two free edge letters are kept equal, as in that experiment. The other edges are solved by the barbell fill algorithm. Keep the same skeleton, and permit a change of at most two of these four independent control groups. Enumerate all 60² choices for each of the six pairs of control groups, skipping the unchanged choice (the same unchanged model is handled separately). For every choice, the fill routine enumerates all compatible cycle-port branches and minimizes the defect count. Thus the endpoint test covers all fills, not just one extension of each control vector.

The checker executes 6·(60²−1)=21,594 block evaluations, including repeated one-group changes across different pairs. The smallest defect count is 4, equal to the initial value. No two-control change improves the consensus. This claim is only for the stated fixed skeleton and the convention tying the two free copies. It is not a bound for arbitrary skeleton changes, larger control blocks, or other algorithms. The finite check and its JSON are `Kernel-R-increment-22-two-controls-check.py` and `Kernel-R-increment-22-two-controls-results.json`.

## 2. A direction-search reduction: elementary Sylow-flow circuits

This section gives a genuine compression of the collective-move search of increment 21. It is deterministic and holds for arbitrary paired baselines; it does not depend on the special counterexample.

Choose one Sylow-2 direction P_j at each line. For an edge e=jj' with compatible transported directions, fix a nonzero nilpotent generator N_e, so its possible correction is I+t_e N_e with t_e∈k. The edges whose endpoint directions disagree are inactive and have t_e=0. At an active end (j,e), conjugating N_e by the baseline prefix gives c_(j,e) N_j for a nonzero c_(j,e)∈k. A valid paired involution move is exactly a solution of

    sum_(e incident to j) c_(j,e) t_e = 0.            (1)

Write A_P for this matrix on active edges. Every column has two nonzero entries, at its endpoints. This is a gain-weighted incidence matrix, not an ordinary unsigned binary incidence matrix. The exactness of (1) is the three-nilpotent lemma; if all nontrivial transported corrections at a line belong to one Sylow 2-subgroup, the group product condition is equivalent to their additive sum being zero. Conversely any actual paired involution move admits such a direction assignment.

### 2.1. Elementary supports

Call a set of columns a circuit if it is minimally linearly dependent. A circuit determines a one-dimensional kernel supported on exactly its edges; any nonzero vector in that kernel is an elementary flow. A cycle is balanced if its coefficient transports admit a nonzero scalar flow around that cycle.

**Lemma 2 (classification).** Every circuit of A_P is connected, and its graph is one of:

1. a balanced cycle (parallel edges can give a cycle of length two);
2. a theta graph, consisting of three internally disjoint paths joining two degree-three vertices, with no balanced cycle;
3. two vertex-disjoint unbalanced cycles connected by a path (a barbell).

Conversely these shapes with the indicated coefficient conditions are circuits.

Proof. Let a,b be the edge and vertex counts of a minimal dependent support. It is connected, since a dependence on disconnected components splits into dependencies. It has minimum degree at least two: a vertex with only one supported edge would force that edge's coefficient to vanish by its row equation. Its kernel is one-dimensional and every coordinate of its nonzero kernel vectors is nonzero, since otherwise there is a proper dependent subset. More explicitly, if there were two independent kernel vectors, a nonzero combination could cancel a chosen coordinate, contradicting minimality.

On any connected active graph the left-kernel equations along an edge determine one endpoint's row coefficient from the other by a nonzero scalar. The left-kernel dimension is thus at most one by a spanning tree, and the rank is b−1 or b. Consequently a is b or b+1. If a=b, every vertex has degree two and the cycle must be balanced. If a=b+1, cubic degree and the minimum degree condition give exactly two vertices of degree three and all other vertices of degree two. Suppressing degree-two paths gives a theta or barbell; the circuit cannot contain a balanced cycle because that would already be a dependent proper subset. For these latter two shapes any proper connected subgraph of minimum degree two is a single cycle, which by assumption is unbalanced; a disconnected proper support cannot give a dependence either. Rank at most b ensures a dependence on all b+1 edges. This proves both directions. ∎

The balance condition can be checked by transporting a scalar around a cycle, or just by elimination. In a connected bicyclic support a rank-one left kernel would imply that all cycles are balanced, so the circuit test can also use rank and the nonzero support of the unique kernel direction. The absence of loops follows from the original host's distinct variables on each line. Parallel edges cause no change in the proof.

### 2.2. Compress a targeted synchronization to two elementary circuits

**Theorem 3.** Suppose some paired involution move synchronizes a specified original pair v. There is a paired involution move synchronizing that pair which is the sum of at most two elementary flows, for a common choice of directions. In fact it attains the same new letters on edges 2v and 2v+1 as the original move. For r specified pair equalities (including protected equalities, if desired), at most 2r elementary flows suffice to reproduce their new edge letters.

Proof. Fix a direction assignment P for the successful move. Every kernel vector of A_P is a linear combination of elementary circuit vectors. For example, take any basis of the columns of A_P; each nonbasis column gives its fundamental dependence on the basis, with a unique nonbasis coordinate. The nonzero support of that dependence is minimal, and these dependencies span the kernel. Project this spanning set onto the at most 2r scalar parameters of the specified edges. Its image has dimension at most 2r. Choose a basis of projected circuit vectors and a linear combination giving the projection of the successful move. The same combination of the original circuit vectors solves (1) and agrees on all the specified coordinates. All corrections are in the same fixed allowed directions, so this sum is a valid involution move with the desired actual group letters. Inactive edges require no parameter and remain fixed. ∎

The theorem does not bound circuit length, nor preserve other pair agreements that are not included among the specified edges. In particular it does not contradict Proposition 1. It removes the need to try arbitrary global label assignments if the relevant circuits can be located.

### 2.3. An actual polynomial search for short elementary moves

Fix a length bound L=O(log n) with a fixed constant coefficient. Enumerate connected edge supports of size at most L in D. A traversal of the graph obtained by doubling each edge is a walk of length 2L visiting the entire support; starting at each vertex and enumerating such bounded-degree walks yields at most m·3^O(L) candidates (duplicates may be discarded). For each candidate support of a shape in Lemma 2:

- choose one of the five root Sylow directions;
- propagate its direction along a spanning tree of the support by the exact prefix conjugations;
- check the directions agree along every remaining edge;
- construct the scalar incidence matrix on that support, and test that it is a circuit;
- list its three nonzero scalar multiples.

The only required direction choices on a connected support are the five root choices, not 5^m independent labels. Enumerating all of these short circuit moves is polynomial for L=O(log n). On two candidate circuits, their common-line labels must agree; then their sum of actual nilpotent correction matrices is a valid flow. Test every compatible pair of circuit moves (including the zero move), and check the synchronization of the target pair. This is a polynomial exact search for the existence of a move with such a representation by at most two short compatible circuits. For fixed r, one may enumerate compatible combinations of up to 2r circuits. It is **not** complete for unrestricted long circuits or for a linearly growing set of protected pairs. No theorem that short circuits always provide improvement is claimed; in fact unrestricted circuits do not produce an improving round in Proposition 1.

### 2.4. Independent finite circuit check

`Kernel-R-increment-22-circuits-check.py` enumerates **all** connected support shapes on the explicit 18-edge graph (no length cut-off in this tiny example). It uses the above transport rule and exact F4 elimination, without using the exhaustive list of moves to generate the circuits. Results:

- 625 connected candidate shapes;
- 44 labelled circuits: 24 balanced cycles and 20 bicyclic supports;
- 132 nonzero elementary moves (three multiples each);
- 739 compatible pairs of elementary moves including zero, with 151 distinct resulting full edge assignments.

The last set agrees exactly with the independent exhaustive 151-successor search of §1, and all nine two-edge projections agree. Full equality of the move sets using two circuits is specific to this example; Theorem 3 guarantees equality of the specified pair projection, not full enumeration by two circuits on general graphs. This finite check confirms the circuit-search implementation and the compatibility rule, not a general short-circuit length bound.

## 3. A constructive escape: release old equalities, impose new ones, then peel

The preceding obstruction does not rule out nonmonotone paths. We use a different macro operation: contract desired equality pairs *before* selecting the new control values. This permits many dependent edge letters to change together. Unlike the independent single-round solver, this operation may break pair equalities in its intermediate physical states. It only requires pairing at the macro endpoints.

### 3.1. Exact bounded-release endpoint search

Given a current paired model z with score p, write P for its synchronized original vertices. Fix integers a,b,c≥0. Choose a set Q of p+1 required synchronized vertices such that |P\Q|≤a. Choose at most b control groups of the current barbell skeleton to release, retaining the actual values of the other controls. If required by the convention, keep the equality of the two copies in a tied free group. Form the new equation network by identifying the pair-edge variables of each original vertex in Q (and any additionally required equalities). There are no repeated original variables in a line, so the local equations remain Latin. Any contradictory fixed assignments are rejected.

With these pins, find a peeling plan, using at most c additional seed variables. One can try every seed set of size at most c, at cost O(n^c poly(n)), or use a supplied certified schedule. In a plan, each remaining unknown variable is determined by a line with just that unknown. If a plan exists, enumerate all 60^c or fewer seed assignments, solve along the schedule, and verify all actual equations and all requested equalities/pins. This is exact for each Q, pin set and seed plan: every compatible full assignment restricts to one enumerated seed assignment, and the Latin equations force the rest. If no such plan exists, return unknown for that choice rather than rejecting unrestricted feasibility.

There are at most

    sum_(i=0)^a binom(p,i) binom(n-p,i+1)

choices of Q, which can be enumerated directly by choosing removed and added vertices. There are O(n^b) choices of released control groups for fixed b. Thus the complete search of this specified macro class, including the peeling schedule test, has a polynomial cost for fixed a,b,c, namely at most

    n^(2a+1+b+c+O(1)) · 60^c.

This bound is conditional on the fixed search budgets, **not** a theorem that some successful choice exists. It is sound to accept only a verified endpoint with A>p. Repeating successful macro operations takes at most n improvements. Between any two verified endpoints, construct the physical path on each line by the exact local graph BFS of increment 20 (diameter at most three) and pad shorter paths by identity moves. All public products stay exact in each of at most three simultaneous rounds, but pair equalities can break during these rounds. The path uses the endpoint actually computed by the macro search, not an unknown desired witness.

For the explicit test below we try retaining one of the four original control groups, then allow no retained group; this is the bounded release class with b=4 on this instance. We use a=1 and c=3. In particular this experiment is not a uniform assertion about releasing only a constant number of controls on arbitrarily large hosts. The target sets are generated by the bounded remove/add rule, and the smallest available peeling seed size within the cap is found by enumeration. The search uses only the public targets, slots, current letters, and control specification.

### 3.2. Executed escape on the exact obstruction

On the instance in §1, start at A=5. The first successful macro operation releases the old equality at vertex 0, retains the other four, and imposes equalities at vertices 3 and 7. It keeps free group (2,3) fixed at 51; the other three free control groups change. The equality-contracted network needs only one additional peeled seed for this successful choice. The actual resulting paired letters are

    z' = [22,48,51,51,59,59,26,26,37,37,29,50,40,11,44,44,8,8].

All twelve actual group products hold, and A(z')=6. This is a genuine escape from the strict local maximum, without a planted letter as input. The first successful target/pin choice was found after 121 such choices, with 400,200 seed assignments checked in total across those choices; the successful one needed 60 assignments. In the fixed skeleton comparison, this changes three free control groups, whereas §1.2 excluded improvements by at most two.

Construct the physical path between z and z' by the independent line BFS. It has three rounds, with numbers of fully synchronized original vertices

    5, 1, 1, 6,

and numbers of preserved pair edges

    18, 6, 8, 18.

This explicitly confirms that the path is nonmonotone and leaves the paired model space at intermediate rounds. It is not a path of three paired involution moves. Every public product and every coordinatewise involution-change condition is checked at each physical round.

Apply the same release-and-merge search again. None of the tested one-group pins succeeds for the requested score seven; allowing no retained control group and enumerating two additional peeling seeds gives an endpoint of score nine. It is the synchronized group assignment

    W_found = [0,27,16,56,47,43,0,15,54].

All products are independently verified. The endpoint search took 85 target/pin attempts and checked 82,980 seed assignments across them, including 3,600 in the successful choice. The physical path of this second macro operation has fully synchronized counts 6,0,3,9 and paired-edge counts 18,4,9,18. The target/pin solver was never supplied W; equality to the earlier YES certificate is a verification result. The final macro releases all four original control groups, which is affordable here only because the small contracted network admits a two-seed peeling plan. The two successful endpoints, all path states and search statistics are in the JSON file `Kernel-R-increment-22-release-and-merge-results.json`.

This is a full verified public-only escape on one nine-vertex example. The example is not evidence that the bounded-release scheme will reach full consensus on every satisfiable random host. In particular the final step is effectively a small-instance exact search; one must not count it as a new polynomial general inversion algorithm.

## 4. A rigorous scaling limit on small-seed macro operations

The small seed counts in §3.2 cannot be extrapolated to arbitrary large expanders with few retained controls. This follows directly from Kernel-R's expansion and does not rely on any experiment.

**Lemma 4.** Assume |N(D)|≥11|D|/4 whenever |D|≤κn, as in HOST-MAP §3.7. Consider any network obtained by splitting each original vertex into its two paired variables, and optionally identifying its two copies at any set of vertices. Begin with pins and guessed seed variables, whose original vertex indices cover k_0 distinct vertices. Use only one-unknown Latin peeling (including identification of prescribed equal copies). If the peeling determines at least floor(κn) distinct original vertices, then

    k_0 ≥ (3/8) floor(κn),                         (2)

unless it already started beyond that size, in which case the same inequality is automatic.

Proof. Count an original vertex as known once at least one of its copies is determined. Consider the first moment when d=floor(κn) original vertices are known, and write D for that set. Every first discovery of an original vertex not originally seeded requires a public line whose other two original vertices are already known. Hence at least d−k_0 distinct public lines are wholly contained in D: a line can discover a new original vertex at most once, since after that discovery all its original vertices are already known. The incidence excess

    4d−|N(D)|

is at least 2(d−k_0), since a wholly contained line contributes three incidences and only one line to N(D). Expansion bounds this excess by (5/4)d. Therefore 2(d−k_0)≤(5/4)d, or k_0≥3d/8. ∎

This lower bound counts retained pinned controls as well as guesses. It is not a time lower bound for all algorithms, nor a lower bound on guesses when sufficiently many usable control values are retained. It does show why a purported universal macro solver that discards essentially all controls and then peels from a constant (or logarithmic) number of new letters cannot work on the asymptotic expanding family. The successful nine-vertex release of all four controls is not a solution to this scaling issue. A large-scale macro algorithm would need either to retain enough useful controls and prove an improving release is available, or to obtain information without this small-seed peeling mechanism.

## 5. Conclusion and exact status

The proposed strict paired-augmentation property fails even with exhaustive direction search; the example is an exact strict local maximum for two separate objectives and cannot be improved in two paired rounds. A fixed-skeleton two-control block does not help either. This rules out the corresponding universal monotonicity arguments, not all nonmonotone algorithms, and not a separately proved statement on typical random hosts.

The gain-graph circuit theorem is a real direction-search simplification: for one requested equality, two circuits suffice at a fixed compatible direction assignment, and short connected supports can be enumerated without trying all global direction labels. The finite circuit search recovers the complete neighbourhood of the example independently. The release-and-merge operation then gives a checked escape all the way to a true witness on the example, by permitting synchronized equalities to be released and pairing to break temporarily. Its polynomial cost for bounded search parameters is established; its universal success is not. Lemma 4 identifies a necessary amount of initial pinned/seed information for the peeling part on good large hosts.

The remaining assertion is a **uniform constructive progress theorem** on the desired large-host family: a way to choose informative releases, control pins, or another global update which succeeds until the small-erasure decoder applies. Neither a diameter bound nor a circuit decomposition proves such a theorem. We have no general polynomial inverter, no general lower bound for all algorithms, and no P=NP, P≠NP or NP⊄P/poly proof. Even inversion on typical random hosts would not alone imply P=NP without a suitable uniform completeness reduction. No literature novelty claim, no new GitHub commit, no Lean compilation, and no independent re-audit of earlier random-host results.

## Reproduction

The ZIP includes the four new scripts and their actual JSON outputs, the required increment 20/21 Python dependencies and the explicit increment 21 control data. Requires Python 3 and NumPy. Run from the extracted directory:

    python3 Kernel-R-increment-22-all-moves-check.py
    python3 Kernel-R-increment-22-two-controls-check.py
    python3 Kernel-R-increment-22-circuits-check.py
    python3 Kernel-R-increment-22-release-and-merge-check.py

All four scripts were executed, including the exhaustive two-round test, complete two-control block search, independent circuit enumeration, and verified physical paths for the release-and-merge escape. The experimental searches concern the one explicit nine-vertex YES instance only. The asymptotic statement of Lemma 4 and the elementary circuit results are paper proofs. The general bounded-budget macro algorithm is specified in §3.1; the code implements its concrete fixed-control-group test and bounded peeling search, not a proof of universal augmentation.

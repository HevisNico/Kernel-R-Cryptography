# Kernel-R — increment 15: sparse projective trajectories, faster exact search and noisy-hint decoding

11 December 2026. **Research note for arbitration. No polynomial-time inverter from public data alone, and no resolution of P versus NP.** Written in English for the next research PR. We change direction from extracting a complete first column at every vertex (increment 14) to obtaining a substantially smaller number of projective point images. There is a genuine improvement to the internal exponential search bound, and an exact reduction from sufficiently accurate public trajectory prediction to inversion. The prediction itself is not constructed here.

## 0. Setting, dependencies and claims

Let G=A5 act on a set X of five points, equivalently the projective line P¹(F4) in the defining SL2(F4) representation. Composition is rightmost first. H is an ordered simple 3-uniform 4-regular host, n vertices, m=4n/3 lines, F_H(W)_j=W_a W_b W_c for j=(a,b,c). Y is the public word. In probabilistic analyses fix any true witness W first; no independence or uniformity of W across vertices is required. The random seeds used below are independent of W once W is fixed.

Use the expansion event of [HOST-MAP, merged PR #56, 62b52ae](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md), §§3.7–3.8: for a fixed positive κ in the proved window, every set D of at most κn vertices has |N(D)|≥11|D|/4 and |∂₁D|≥3|D|/2. Use also the local tree property: for each fixed depth R, all but o(n) variable roots have acyclic incidence neighbourhoods to that depth with high probability. For completeness, in the configuration model the exploration of a fixed-depth neighbourhood exposes only a constant number of slots, and the chance of any collision is O_R(1/n). The expected number of bad roots is O_R(1); Markov gives o(n) bad roots with high probability. Transfer to simplicity by the bounded-factor conditioning of the repository. The required depth in this note is a fixed, potentially very large constant. No practical claim about that depth is made. We do not redo the expansion proof.

The precursor [A5-propagation-cinq-points.md](A5-propagation-cinq-points.md) in PR #57 already gives an algorithm from randomly supplied projective point images at 99% of vertices and an internal enumeration bound poly(n)·5^(0.995n). It uses general set-valued feasibility messages. We use a simpler monotone partial-permutation rule and a different exact recursion; the new seed fractions and the correlated *line trajectory* seeds are the improvements here. See also increment 14 (the all-host affine decoder given vector images), increment 12 (closure), and §3.7 (near-reference decoding). We do not claim a best-known bound in the external literature.

Main results, conditional on the explicit good-host properties:

1. Independently seed 48% of vertices in expectation, with one uniformly random input point and its correct image per seeded vertex. For each fixed W, partial-permutation propagation reconstructs W with probability 1-exp(-Ω(n)). The uniform randomized search algorithm guesses at most 0.49n five-valued images.
2. More efficiently, independently seed 14% of lines in expectation. At a seeded line, choose a uniform input point and guess two intermediate points of the public trajectory. These two guesses give three correct hints on the branch corresponding to W. With high probability the same decoder reconstructs W. Enforcing a budget of at most 0.19n seeded lines gives **poly(n)·5^(0.38n)** time (integer roundings absorbed in constants). This is a uniform one-sided randomized search/decision algorithm on the good hosts, with exponentially small failure for every fixed YES input. A constant number of seed masks and points can be fixed non-uniformly per good H to make search and decision exact on *all* Y.
3. A finite-depth local version of the decoder is robust to a sufficiently small positive constant fraction of erroneous seed trajectories, by the near-reference decoder. Thus a polynomial-time public predictor of two intermediate projective points with sufficiently small constant error would yield a polynomial-time inverter, without guessing the entire trajectory list. The permissible constant is not practical, and such a predictor remains open.
4. 480 finite runs (120 independently generated hosts, four seed schemes per host) and exact rounded-down rational recurrences were actually executed. These tests are separate from the asymptotic proofs. No new GitHub commit or Lean compilation in this pass.

## 1. Partial maps and projective trajectory seeds

### 1.1. Exact propagation

The group A5 acts sharply 3-transitively on X: any injective assignment of three distinct input points to three distinct output points extends to exactly one even permutation. There are exactly two completions as arbitrary permutations, which differ by the transposition of the remaining two output points; exactly one is even. Thus a partial permutation with at least three known images gives the entire group letter. Partial maps always have known-input set of size 0,1,2 or 5 after this completion rule.

For a line j=(a,b,c) and a point x, write its true trajectory as

    x --W_c--> u --W_b--> v --W_a--> Y_j(x).

Whenever two of the three maps on this trajectory can be determined from current partial maps, infer the third. More explicitly, if W_c(x)=u and W_b(u)=v are known, infer W_a(v)=Y_j(x). If the known maps give W_a^(-1)(Y_j(x))=v and W_b^(-1)(v)=u, infer W_c(x)=u. If the first step u and the last inverse step v are known, infer W_b(u)=v. Apply all these rules for all lines and all five points, plus completion from three images. Correct hints imply correct conclusions by induction. A partial map is rejected on contradictory or noninjective images; with three compatible pairs its unique completion is used. At the end, verify any complete assignment against the actual public word. A work queue of incident lines suffices: every new point image is added at most once, so the complete propagation process is linear time in n+m for this fixed alphabet and degree. On arbitrary incorrect guesses it may reject or stop without a witness; this never certifies that the original instance is NO.

If the set of vertices not fully determined at the end is D and 0<|D|≤κn, expansion provides a line with exactly one such vertex. Its other two letters are known, so all five images of the remaining one are determined by the rule. Contradiction. Consequently, it suffices to determine all but κn letters correctly to obtain complete decoding with correct hints. The queue also automatically implements this final ordinary peeling.

### 1.2. Two kinds of seeds

Vertex seeds: independently with probability λ choose a vertex to be seeded, choose p uniformly in X, and supply W_v(p). Each seed requires one five-valued answer.

Line seeds: independently with probability θ select a public line j=(a,b,c), choose x_j uniformly in X, and supply only the two intermediate points u_j=W_c(x_j), v_j=W_b(u_j). The last point Y_j(x_j) is public. Consequently the two five-valued answers give the three hints

    (c,x_j,u_j), (b,u_j,v_j), (a,v_j,Y_j(x_j)).        (1)

The saving is not merely numerical: these three hints are aligned along the same trajectory, so they already satisfy the local product. In an enumeration algorithm no hidden letter is used to create (1): the input point is sampled, the two intermediate values are guessed, and the last point is evaluated from Y_j. The correct branch uses the actual intermediate values. No entire A5 letter or SL2(F4) column needs to be guessed.

## 2. Exact tree recursion with arbitrary fixed W

### 2.1. Common coordinates for a line

For analysis only, fix W. Express the known-input sets of the three partial maps in common coordinates x at the beginning of the line trajectory. The changes of coordinates are the known-to-the-analysis permutations W_c and W_b W_c, or the identity, according to position. All valid maps on a given x correspond to membership in their transformed input sets. To infer the map for one vertex using the other two, take the intersection of those two transformed sets and carry it back to the destination's input coordinates. Thus a factor-to-variable message is an intersection of the other two input sets, while a variable-to-factor message is the union of the inputs known from its other three lines, completed to all five points if the union has at least three. In the vertex-seed case add its initial seed point as well. In the line-seed case, the variable-to-factor message excludes the seed on its parent line, which is treated at that factor.

On an incidence tree, with W fixed, the random seeds in the two child subtrees of a factor and the three child factor subtrees of a variable are independent. Conditional on size, each input set has the uniform law on subsets of X of that size. Prove this by induction: initial vertex seeds use uniform points; a line seed chooses a uniform common trajectory coordinate; fixed permutations preserve the uniform subset laws; intersections, unions and the completion rule are equivariant under relabelling of all five points. This proof works for arbitrary orderings of the variables in H and arbitrary W, because all changes of coordinates are bijections. It does not assert that the messages from overlapping neighbourhoods are independent.

Write C(A)=X for |A|≥3 and C(A)=A otherwise. Let d_r be the distribution of sizes of variable-to-parent messages after r levels of child constraints; it is supported on {0,1,2,5}. A root uses four child constraints, rather than three. All recursions below are exact for the stated local decoder on a tree, not heuristics about loopy belief propagation.

### 2.2. Vertex seeds

Initially d_0 has masses 1-λ at 0 and λ at 1. Given d_r, independently draw A,B with uniform subset laws of those sizes and set the factor message to A∩B. Draw three independent such factor messages at a variable, add the independent initial vertex seed (empty with probability 1-λ, a uniform singleton otherwise), take their union and apply C. This gives d_(r+1).

### 2.3. Line seeds (correlated trajectory version)

Initially d_0 is concentrated at 0. With probability 1-θ, the line message is the same A∩B. With probability θ, draw the uniform common trajectory point x and send

    C(A ∪ {x}) ∩ C(B ∪ {x}).                        (2)

Indeed the seed supplies the image on x at all three vertices. Each child can use its seed point along with its other known points and, when there are at least three, its complete letter. The destination receives the inferred map on the intersection; this intersection always contains x itself. This is a rule that can be performed without knowing W, using the three mappings (1) and the public inference rules. Draw three independent factor messages with this mixture law, take their union, and apply C to obtain d_(r+1). The root uses four factors. Although the seed correlates the two children's added points, (2) accounts for exactly that common point. Treating the three initial hints as independent vertex hints would not give the correct recursion.

### 2.4. Finite, certified probability calculation

For independent uniform subsets of sizes i,j, the law of their intersection size k is

    binom(i,k) binom(5-i,j-k) / binom(5,j),

and their union size is i+j-k. The seeded kernel of (2) is computed for each i,j∈{0,1,2,5} by enumerating the two subsets, fixing x=0 by symmetry. Its entries are rational. Each step is a polynomial with nonnegative rational coefficients in the previous size probabilities; the mixture weights are rational too. The script `Kernel-R-increment-15-projective-seeds-check.py` implements this recursion with integer lower bounds with denominator 10^40, rounding **down** at every convolution and mixture. Missing mass is not reassigned or renormalised. Therefore every computed component is rigorously at most the exact probability; this follows by monotonicity of the nonnegative formulas.

The executed assertions certify the following lower bounds (the exact rational numerators are saved in the JSON):

| scheme | rate | cavity rounds | certified lower bound for mass at 5 |
|---|---:|---:|---:|
| vertex | 12/25=0.48 | 16 | >0.951264431030035 |
| line | 7/50=0.14 | 29 | >0.953578120524662 |

Both exceed 0.9. These are sufficient rates, not optimal thresholds. No limiting real-number simulation or floating-point assertion is used in their certification.

If ε_r=1-d_r(5), any factor with both children complete sends the full set in either scheme. Hence, with three independent child factors,

    ε_(r+1) ≤ [1-(1-ε_r)^2]^3 ≤ 8 ε_r^3.            (3)

When ε_r≤0.1, this tends to zero (in particular ε_(r+1)≤0.08 ε_r). The root with four factors is at least as well determined as the three-factor cavity recursion. For any fixed η>0 there is thus a finite depth R(η) for which a tree root is complete with probability at least 1-η/4, uniformly over W fixed. The same bound holds for the actual propagation because the finite-depth recursion uses only its valid local rules.

## 3. From local probabilities to exact decoding and the new search exponent

Fix η≤κ and a sufficiently large good host H with at most ηn/4 bad roots at depth R(η). For a fixed witness W, let U be the number of roots not fully determined by the local depth-R computation (count all bad roots as failures). The preceding result gives E U≤ηn/2. Each root's result depends only on the independent seeds in its radius-R neighbourhood. Changing one vertex seed or one line seed can affect at most L_R roots, with e.g. L_R=3 Σ_(i=0)^(R+2) 8^i, a fixed constant for bounded primal degree eight. Bounded differences on at most n or m independent seed choices gives

    Pr[U>ηn] ≤ exp(-c_η n)                          (4)

for some c_η>0 depending on η and R, not on W or n. The explicit estimate exp(-2(η n/2)^2/(m L_R^2)) suffices for line seeds, and the corresponding n-denominator for vertex seeds. This proves an exponential tail for each W fixed; it does not directly say that one mask works simultaneously for every W. Since η≤κ, global exact propagation finishes by the stopping-set/expansion argument in §1.1. No independence of W and H is needed after fixing H and W. The good host event is independent of Y.

**Theorem 1 (public-only exponential search).** Use line seeds with θ=7/50. Reject masks containing more than floor(0.19n) selected lines. Since E|S|=(14/75)n≈0.1866667n, Chernoff gives an exponentially small rejection probability. For each retained mask, enumerate all 5^(2|S|) possible pairs of intermediate points. Construct hints from (1), propagate, and verify any returned word. On a YES input fix any one witness W; its correct branch succeeds except with probability exp(-c n) by (4) and the mask-size bound, for c>0 independent of W. On a NO input verification makes false acceptance impossible. Total cost is poly(n)·5^(0.38n)≈poly(n)·1.843354^n; polynomial storage is possible by streaming guesses. A constant number of trials yields one-sided error bounded away from 1, and repetition amplifies success. This is a randomized algorithm with a time bound on all inputs and correctness guarantees on the stated good hosts. It does not supply a polynomial-time inverter.

The corresponding vertex scheme at λ=0.48, cap floor(0.49n), has cost poly(n)·5^(0.49n)≈poly(n)·2.200368^n. The trajectory scheme is strictly better than that bound and the internal precursor 5^(0.995n). It also improves the older internal whole-letter enumeration cost 60^(0.51n). We do not claim optimal exponents. The cap adds slack to the expected seed number, and the proof is asymptotic.

**Corollary 2 (non-uniform exact version).** For each sufficiently large good H, sample a constant number L of independent masks and input-point choices. For every fixed W∈G^n the failure probability of all L choices is at most exp(-c L n), reducing c if necessary to absorb constant factors. Take L with cL>ln60 and union bound over the 60^n possible W. There exists a fixed collection for which every W is reconstructed by its correct guesses in at least one choice. Discard over-budget masks from the collection. Fix that collection as advice depending on H. Running the enumeration for every mask in it is a deterministic exact membership algorithm, and collecting verified witnesses lists the full fibre, in time poly(n)·5^(0.38n) on these hosts. The advice has O(n) size with an enormous fixed coefficient; its efficient uniform construction is not proved. This does not claim uniform deterministic exact inversion at that exponent. The randomised version does not require the advice or finding the good collection.

## 4. Robust reduction to public intermediate-point prediction

One must not require every predicted hint to be exactly right simultaneously. The finite-depth computation above gives a robust alternative to unrestricted propagation.

### 4.1. Local decoder with bad hints

Choose η=κ/32 and the depth R=R(η). For each root run the bottom-up local computation of §2 on its radius-R tree neighbourhood, with the supplied hints and public targets. Implement it by partial maps, returning an arbitrary group letter at a root if it is not complete or an inconsistency occurs; treat non-tree neighbourhoods as failures and output e there. Each root uses a bounded-size neighbourhood, so the entire local procedure is polynomial, indeed O(n) with a large constant for fixed R. This does not send arbitrary errors indefinitely through the whole graph. With all true hints, the resulting reference word W^0 differs from W in at most ηn letters except with probability exp(-c n), by (4). The local recursion used to prove (4) is implementable from (1) even when the messages disagree; the failure convention on inconsistent inputs makes it total.

Now suppose at most e_bad selected lines have one or both intermediate values corrupted; the corruptions can be adversarial and depend on all seed choices. A selected line's input point and its public endpoint are still known; only the guessed intermediate pair is changed. Each corruption affects at most L_R root computations. Comparing to the identical ideal seed choices with true intermediate values yields

    d(W',W) ≤ ηn + L_R e_bad.                       (5)

In particular, if e_bad≤ηn/L_R then d(W',W)≤κn/16 with the same probability over the ideal mask and points. This is a constant-fraction allowance, possibly astronomically small. It does not assume independent noise or use planted robust rigidity.

### 4.2. Repair from the reference, with no old true witness supplied

For completeness the near-reference argument is recalled explicitly, using only expansion. Given W',Y, mark all t lines with F_H(W')_j≠Y_j. If d=d(W',W)≤κn/16 then t≤4d≤κn/4. Compute the two-mark closure C as in increment 12: repeatedly add a vertex incident to two marked lines and mark all its lines. Each added vertex introduces at most two new marked lines. Expansion gives |C|≤4t/3≤κn/3 by the same first-crossing argument as increment 12 (κn≥4), and every vertex outside C touches at most one marked line. Let D' be the true disagreement set outside C. A line meeting D' exactly once and not marked would contain exactly one disagreement with W and would be violated by W', contradiction. Thus ∂₁D' is contained in the marked lines, and |∂₁D'|≤|D'|. Since |D'|≤d≤κn, expansion forces D'=∅. Fix the outside of C to the reference, solve C by peeling (every nonempty remaining set of size ≤κn has a unique-neighbour line), and verify Y. The true witness is recovered. With arbitrary reference inputs, failure of the size bound or verification can be reported as failure rather than a global NO decision. Under (5) with the stated error budget the repair always succeeds. The proof does not require typical W, and the verifier never accepts a wrong public word.

**Theorem 3 (noisy trajectory oracle).** On the same good hosts, given H,Y and predictions of the two intermediate projective values for independently selected 14% of lines and their uniformly random input points, with at most ηn/L_R corrupted selected pairs relative to one true witness, there is a uniform polynomial-time reconstruction algorithm succeeding with probability 1-exp(-Ω(n)) over the seed choices, whenever the error-budget condition holds. More precisely, the high-probability event about ideal seeds works for *every* corruption obeying that budget; the event that the budget holds can itself have lower probability. No independence of the errors is used. The result requires a common witness for the correctness of the predictions.

A concrete public-only prediction target is consequently the map

    (H,Y,j=(a,b,c),x) ↦ (W_c(x), W_b(W_c(x))) ∈ X².  (6)

If Y has several witnesses, compare predictions to one fixed witness compatible with Y; arbitrary mixtures of witnesses are not enough. Suppose a polynomial-time predictor for (6) has pair error at most ε_* over uniform (j,x) for each desired H,Y, relative to such a witness W. For line seed rate θ, the expected number of erroneous selected pairs is θm ε_*. For ε_*≤η/(4·θ·(4/3)·L_R), Markov gives probability at most 1/4 of exceeding ηn/L_R. Apply the robust decoder and verification, obtaining success at least 3/4-exp(-c n) for each such YES input. If the predictor guarantee is only on a planted distribution, the result is only a planted inverter with the corresponding success probability. Random predictor coins can also be included in this expectation. To obtain a worst-case decision algorithm, use polynomial clocks and verification; NO inputs never accept. Amplification is possible with independent repetitions. The threshold is a fixed positive but very small constant. Neither a predictor with tiny advantage over random guessing nor a predictor correct separately for incompatible witnesses meets the hypothesis.

This reduces the search target from n complete matrices or n correct vector columns to accurate prediction of sparse public trajectories, and replaces exponential precision in the *joint* hint list by a sufficiently small constant error on individual trajectory pairs. It is not a construction of the predictor itself. In the absence of all hints, the partial-map decoder starts empty and remains empty. Its progress cannot be attributed to Y alone.

## 5. Executed finite benchmark

The Python checker uses only the standard library, enumerates the 60 even permutations, verifies sharp 3-transitivity (600 possible three-input partial maps), uses the configuration model with rejection of nonsimple hosts, and samples uniform planted W. It runs 30 trials at each size n=30,120,600,3000, using the same H,W across four seed schemes within a trial. The seeds are generated independently with the specified rates (the scripts and raw JSON preserve the deterministic pseudorandom seeds). Correct hints are supplied from W; **no exponential enumeration is executed in this benchmark**. A complete returned assignment is independently verified against Y and W. A partial fixed point is counted as a failure to reconstruct, not a NO verdict. No timing lower bound is inferred. The reported counts include masks above the theoretical enumeration budget, which is not enforced during this illustrative decoder benchmark.

| n | vertex rate .48, successes/30 | line rate .14 | line rate .15 | line rate .18 |
|---:|---:|---:|---:|---:|
| 30 | 11 | 11 | 10 | 13 |
| 120 | 21 | 9 | 15 | 27 |
| 600 | 28 | 23 | 26 | 30 |
| 3000 | 30 | 23 | 30 | 30 |

At n=3000 the mean number of five-valued guesses divided by n was 0.477356, 0.366044, 0.398044 and 0.479956, respectively. The 14% line scheme therefore uses less information on average, with a lower empirical success rate at these sizes. Under the actual .38n guess cap, 19/30 of those 14% runs at n=3000 were both within budget and successful (26/30 were within budget). At 15%, with cap .41n, 21/30 were both within budget and successful. These figures are not used in the proof. In particular, 29 tree rounds do not fit acyclic neighbourhoods at the sample sizes; the finite global-queue decoder and the asymptotic local-tree argument must not be conflated.

Reproduce the exact rational certificate and all 480 finite runs:

    python3 Kernel-R-increment-15-projective-seeds-check.py --out Kernel-R-increment-15-projective-seeds-results.json

The JSON records each trial's size, scheme, rate, actual number of guesses, number of fully recovered letters and success flag; host and witness generation are reproducible from the script's seeds. The noisy-hint theorem is a paper proof and was not separately benchmarked. All code and data used for the reported counts are supplied. No Lean compilation.

## 6. Consequences and limits for the original objective

The new exact search bound shows that the projective action can make a substantial algorithmic difference beyond merely renaming the variables. It also makes the public intermediate trajectory an explicit, lower-information object worth studying. An exact polynomial-time algorithm for this prediction task (or one satisfying the robust error threshold) would break the inversion problem on the good random hosts, but would not alone imply P=NP without a suitable uniform completeness reduction. It would have the relevant consequences for the port-bit and planted inversion objectives under their separate hypotheses. The all-host supplied-column theorem of increment 14 remains useful in the constructed-host setting; the present random-host theorem does not automatically transfer there.

The target (6) has only 25 possible answers, but this alone says nothing about their computational accessibility. Our proof does not yield these answers from public data, establish a polynomial bound, or rule out any general circuit class. It does not prove that the exponentially smaller enumeration is necessary. A further constructive attack should exploit the public products to predict (6) with sufficient accuracy or avoid the remaining guesses altogether, rather than iterate linear systems that require a true reference to start. Existing local independence and the empty partial-map fixed point warn against pretending that a purely tree-local computation can supply the missing information.

**Status:** new deterministic local rules and trajectory recursion, certified rational lower bounds, asymptotic decoding/search and robustness arguments on paper under the explicit good-host hypotheses, and 480 finite supplied-hint trials actually run. No external novelty claim, no new literature search, no independent re-arbitration of the merged expansion estimates, no GitHub commit or Lean compilation. Public prediction, general random-host inversion, global isolating reductions and P versus NP remain open.

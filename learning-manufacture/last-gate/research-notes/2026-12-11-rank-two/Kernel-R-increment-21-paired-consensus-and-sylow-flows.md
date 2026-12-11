# Kernel-R — increment 21: a public paired-consensus initializer and collective Sylow-flow moves

11 December 2026. **Research note for arbitration. No general polynomial-time inverter and no resolution of P versus NP.** This increment constructs actual globally coupled intermediate occurrence models from the public targets. It then constructs collective involution moves between such models by Gaussian elimination, preserving every already synchronized pair. The experiments do not reach the final consensus decoder. In particular, the polynomial-time construction of the initial and subsequent partial models must not be confused with a polynomial-time construction of a fully synchronized witness.

## 0. Setting and dependencies

Let k=F4, G=SL2(k)≅A5, H an ordered simple 3-uniform 4-regular host, n vertices, m=4n/3 lines. The public targets are Y_j. An occurrence model consists of actual letters B_(j,v) satisfying the public product on every line, without necessarily agreeing across occurrences of v. Write T={g∈G:g²=e}, of size 16, including e.

This note continues [increment 20](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cde60c3324d853d5dc90e8c88efdead4d669d6b9/learning-manufacture/last-gate/research-notes/2026-12-11-rank-two/Kernel-R-increment-20-involution-consensus-and-projected-nullity.md), which gives the exact affine one-step test for a fully synchronized group word relative to a supplied occurrence model, and a projected-nullity theorem under small known erasures. We also use the three-nilpotent sum lemma of increment 14 and the three-round diameter of the local 3600-state graph of increment 20. The finite tests use the exact F4 arithmetic and one-step decoder of the increment 20 checker, included in the reproduction bundle. No true reference, projective hint, column or scale is supplied to the public initializers or move procedures below. Planted words are used only to generate the test targets.

The random-host model is that of [HOST-MAP, merged PR #56](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md), §1.13. In particular we use its bounded-factor transfer from the ordered configuration model to simple hosts. We do not re-audit the earlier host estimates. The paired-graph property needed in §1 is proved separately below, rather than assumed to follow from the expansion of H.

## 1. Public construction: synchronize the four occurrences in pairs

Pair the four occurrences of each original vertex into two pairs. Introduce one letter z_e for each pair, rather than one letter for each original vertex or four independent occurrence letters. Define a multigraph D with the public lines as its vertices. A pair of occurrences is an edge connecting its two lines. Because H has distinct variables on a line, D has no loops; parallel edges are possible. D has m vertices of degree three and 2n=3m/2 edges. Each line imposes an ordered product of its three incident edge letters equal to Y_j. At an original vertex v there are two edges e_v,f_v in D, and full synchronization would additionally require z_(e_v)=z_(f_v). The paired problem drops just these n equalities. It retains two occurrences of the same matrix on each pair edge, without aligning any projective point or imposing a common proper subgroup.

### 1.1. A universal public solver on a graph with two odd cycles

**Theorem 1 (paired initializer with free controls).** If D is connected and has two vertex-disjoint odd cycles, then for every target word Y one can construct a paired occurrence model in polynomial time. More precisely, there is a graph skeleton with m+1 edges such that every choice of group letters on the other 2n/3−1 edges extends to a paired occurrence model. Given these free controls, all extensions can be listed in polynomial time, with at most 60² extensions.

Proof. Choose two vertex-disjoint odd cycles and a simple shortest path joining them (one may choose the shortest path between the two vertex sets, so its interior avoids the cycles). Their union is a barbell: two cycles connected by a path. Attach the other graph vertices by a forest rooted on this union, with one new tree edge for each vertex attached. The resulting connected spanning skeleton has cyclomatic number two, hence m+1 edges. Fix the non-skeleton edge letters arbitrarily. Peel the attached trees inward; at each leaf the one unknown incident edge is determined by the Latin property of the ordered group product. This leaves only the cycles and their connecting path with unknown edges.

Consider one of the cycles, with its path attachment at vertex u. Fix its first edge letter x and propagate around the other cycle vertices. At each internal cycle vertex the third letter is already fixed, so the two unknown edge letters are related by a bijection of the form x↦L x^-1 R for known group constants L,R. Because the cycle has odd length, there are an even number of such substitutions before reaching u again. Thus the last cycle edge has the form A x B for fixed A,B. At u solve for the path-port letter. Depending on the ordering of the three slots, it is a function of the form C x^σ D x^σ E, σ=+1 or −1, with known constants. Its image has exactly the size of the square image in G: for any fixed D, x^σ D x^σ=(x^σ D)^2 D^-1. In A5, the squares are the identity and the elements of orders 3 and 5, so there are 1+20+24=45 distinct squares; the involutions are not squares because A5 has no element of order four. Therefore each cycle permits exactly 45 of the 60 possible port values, irrespective of Y or of the fixed external letters.

Every intermediate path vertex again relates its two path edges by a bijection. Transfer the permitted set from one cycle to the other port. Two subsets of a 60-element set, each of size 45, intersect in at least 30 elements. Hence a common port value exists and both cycles can be completed. Enumerating all 60 starting values at each cycle computes the two port tables; matching them along the path and retaining all compatible pairs enumerates at most 60² completions. All tree and path solves are forced. Verify every line. This proves existence, completeness for the fixed free controls, and the polynomial bound. The skeleton and the free positions depend only on D. ∎

Unlike the earlier one-track and two-track architectures, this construction has no restriction of projective alignment. It is an exact initializer for *paired* occurrence models, not for synchronized words. In fact it works on NO targets as well. If both pair edges of an original vertex lie outside the skeleton, their controls can be set equal to any desired common value; the theorem still applies. The implementation uses this to avoid creating a discrepancy at such vertices. It does not claim that most original vertices have both edges free.

### 1.2. The required graph property holds with high probability

**Theorem 2.** In the ordered configuration model, after an independent uniform pairing of the four occurrences of each vertex, the resulting graph D is connected and has two vertex-disjoint odd cycles with probability 1-o(1). The same holds after conditioning H on simplicity. A polynomial-time search can find the skeleton with that probability, simultaneously for every public target Y.

Proof. Distinguish the four occurrence tokens of every variable and fix a pairing of these tokens before shuffling them into the 3m line slots. The induced matching of the slots is uniform. Independently pairing after the shuffle gives the same distribution. Hence D is the cubic configuration model on m vertices. The event proved below has probability 1-o(1) in this model; conditioning on H being simple costs the bounded simplicity factor from the repository. No independent distribution of D given a particular H is assumed.

Connectivity: for a fixed subset of k vertices to have no crossing edges, 3k must be even. In that case the probability is

    (3k−1)!! (3(m−k)−1)!! / (3m−1)!!.

For k≤εm it is at most (k/m)^(3k/2), by exposing the pairings of its slots. Union over binom(m,k) subsets gives at most (e sqrt(k/m))^k. Split the sum at sqrt(m), and take ε small enough that e sqrt(ε)<1/2. The sum for 2≤k≤εm is o(1); k=1 is impossible by parity. For εm≤k≤m/2, Stirling's formula bounds the corresponding union summand by poly(m) exp(−m h(k/m)/2), where h is binary entropy in natural logarithms. Indeed the matching probability is the ratio binom(3m/2,3k/2)/binom(3m,3k). Summing establishes connectivity.

Now put M=3m/2. For any bipartition of the vertices, count configurations with b monochromatic edges: choose their 2b slots, pair these slots arbitrarily, and pair the remaining slots across the cut. The latter count is at most (M−b)!, also covering the case where the two sides have unequal remaining slot counts. Union over all bipartitions and b≤r bounds the probability by

    2^m ∑_(b≤r) binom(2M,2b)(2b−1)!!(M−b)!/(2M−1)!!
      = 2^m ∑_(b≤r) binom(M,b) 2^(M−b)/binom(2(M−b),M−b)
      ≤ (2M+1) 2^(m−M) ∑_(b≤r) binom(M,b) 2^b.

The convention (−1)!!=1 covers b=0. Take r=floor(0.02 M). The exponent is at most

    −(m/2) ln 2 + M[h(0.02)+0.02 ln 2] + O(log m),

which is strictly negative linear in m. With high probability every bipartition has more than 0.02 M−1 monochromatic edges. Deleting any set of at most 0.009m vertices therefore cannot leave a bipartite graph: extend its bipartition arbitrarily to the deleted vertices, creating at most 3·0.009m<0.02 M−1 monochromatic edges for large m.

For clarity, an elementary short-cycle consequence suffices here; there is no need to invoke a separate expansion or diameter theorem for D. Fix γ=0.002 and R=ceil(ln(m+1)/ln(1+γ)). In any remaining induced graph, start a ball at any vertex and grow it by layers. Some radius l<R has outer layer size at most γ times the size of the ball of radius l; otherwise the ball grows past m vertices. If every ball of radius ≤R is bipartite, remove the outer layer of each such chosen ball and partition off its interior, repeating in the remaining graph. The removed layers total at most γm vertices and the remaining graph is bipartite. A nonbipartite ball of radius ≤R yields an odd cycle of length at most 2R+1 by a BFS tree and an edge between vertices of equal depth parity. Thus, if there is no odd cycle of length ≤2R+1, the graph can be made bipartite by deleting at most γm vertices.

Apply this observation first to D, then to D with the vertices of the first short odd cycle removed. In the second application the additional deletion of O(log m) vertices plus γm vertices is still less than 0.009m for sufficiently large m. Both applications must find a short odd cycle, and the cycles are vertex-disjoint. Connectivity joins them by a path. Searching BFS from all roots finds a shortest odd cycle in polynomial time (or a sufficiently short one by the displayed construction). This gives the desired skeleton, and its existence is independent of Y. ∎

In particular, by Markov's inequality, for a 1−o(1) fraction of hosts a random pairing succeeds with probability 1−o(1). This gives a uniform randomized polynomial-time initializer on those hosts. It does not assert that every pairing is good. The finite implementation searches a first BFS odd cycle, then another disjoint one, and retries up to 16 pairings; the asymptotic search can instead explicitly minimize the first odd-cycle length as in the proof. Neither simplicity nor expansion alone on an arbitrary constructed host guarantees the barbell property. If a checked skeleton is not found, return unknown for this initialization method.

## 2. Feedback through the free controls

Once the skeleton is fixed, its free controls can be changed arbitrarily and the entire model recomputed from Y. This gives a genuinely global, exact partial-consensus update, with no nonlinear master oracle. The implementation chooses, among the at most 60² completions of the current controls, one minimizing

    D(z)=#{v : z_(e_v)≠z_(f_v)}.

It tries replacing a free edge letter by the present value of its partner, recomputes the skeleton, and accepts only strict reductions of D. If both edges are free, their equality is maintained. A stronger control enumerates all 60 values for each free coordinate (moving the two free copies together if both are free), and repeats until there is no strict improvement. Each fill costs polynomial time, and at most n strict improvements occur. The latter is a certified local optimum for this specific coordinate neighbourhood, not a global optimum or a proof that a synchronized word is unreachable.

The endpoint models are actual solutions of the paired problem. To turn an accepted endpoint change into physical involution moves, use the local 3600-state graph of increment 20: normalize each line by its old baseline, find a shortest path to its specified new triple, and undo the normalization. Both endpoints are computed from the public data, so this path construction does not use a hidden witness. At most three simultaneous rounds suffice, and every intermediate product is exact. Pair equality need not be preserved *between* these endpoint rounds. In §4 below we give a different collective move that preserves the pairing throughout each single round.

A limitation on independent choices of the controls is immediate. The 2n/3−1 free edges touch at least n/3−O(1) distinct original variables. If their letters are chosen independently of a uniform W (even using H), every witness one-step-reachable from the resulting model must satisfy W_v∈T z_e for each of those variables. Its probability is at most (16/60)^(n/3−O(1)), since the W_v are independent. This holds regardless of how the skeleton letters are completed from Y. A polynomial list of such independent control vectors still has exponentially small coverage; on good bounded-fibre hosts the same conclusion applies to outputs admitting any compatible witness, by the usual factor K. The argument does not apply to the feedback controls chosen using Y. In particular the exact initializer does not supply the desired one-step compatibility by itself.

## 3. Direct one-line descent and an exact obstruction

For an occurrence model B define the one-step domain at v by

    D_v(B)=∩_(j containing v) T B_(j,v).

These domains are public and each has at most 16 elements. A necessary local condition for the final decoder is that each D_v is nonempty and each line admits at least one triple from its three domains with product Y_j. Both conditions are checked by finite enumeration. The actual solver of increment 20 additionally requires a common group assignment, via its exact affine equations and determinant checks.

We test two sweeps over the lines. For each line enumerate its 76 allowed one-step successors; select a strict lexicographic improvement of (number of nonempty domains, number of locally feasible lines, number of equal occurrence pairs, sum of domain cardinalities). Evaluate the changes on all affected lines. Each sweep changes every line at most once, so it is one allowed simultaneous round (choices may be made sequentially during its construction). This does not claim that the best local score leads to a true witness.

There is a structural reason this rule can stall. At a paired endpoint every distinct occurrence value occurs at least twice. After changing just one line, every old centre at its three vertices still occurs elsewhere. Consequently the three affected D_v can only shrink, and the number of locally feasible lines cannot increase. If, in addition, all the two-copy disagreements are of odd order, no nonidentity involution change can turn an occurrence into its other copy. A nontrivial single-line move then strictly decreases the occurrence-pair agreement score (at already equal vertices it also decreases agreement). Thus no strict improvement is possible from such a model. This is an obstruction to this monotone *individual-line* rule, not to collective moves or arbitrary temporary losses of agreement.

Even when all domains and all their individual product relations are nonempty, the simultaneous one-step system can be inconsistent. The concrete nine-vertex control in §5 supplies an exact F4 dual certificate for that situation.

## 4. Collective one-round moves preserving the pairing: Sylow flows

A paired occurrence model gives the same baseline letter z_e at the two ends of every edge e of D. We now construct simultaneous moves which preserve this equality as well as all line products. The new letter at e will have the form

    z'_e=(I+t_e N_e) z_e,

where I+t_e N_e is an involution or identity and N_e²=0. Instead of changing one line, we choose directions at the line vertices of D and solve a graph-wide homogeneous system.

### 4.1. Exact linearization for a fixed direction assignment

For each line j choose one of the five Sylow 2-subgroups P_j of A5. These are precisely the sets I+k N_j for one-dimensional nilpotent directions in M2(k). Let p_(j,e) denote the ordered prefix product of baseline letters before the slot of edge e at j. Define the allowed correction subgroup at that end of e to be p_(j,e)^-1 P_j p_(j,e).

Call an edge active if the allowed subgroups at its two endpoints are equal. For each active edge choose a nonzero nilpotent generator N_e of that subgroup; at every inactive edge force t_e=0. Distinct Sylow 2-subgroups of A5 intersect only in the identity. At each line and active edge there is a unique c_(j,e)∈k* such that

    Ad(p_(j,e))(N_e)=c_(j,e) N_j.

The exact condition that the product is preserved at every line is now the scalar homogeneous system

    ∑_(e incident to j, active) c_(j,e) t_e=0.          (1)

Indeed, the three transported corrections are in the same V4, so their products are just their sums. All determinants equal one automatically. The change is the same letter at both occurrences of a paired edge. Conversely, every one-round paired move of this involution type is represented by at least one choice of the P_j: on a satisfied line the transported trace-zero relative corrections multiply to the identity and hence commute, by the three-nilpotent lemma of increment 14. All nontrivial ones belong to one Sylow 2-subgroup; on a line with only identity corrections choose any P_j. A common nontrivial correction at an edge forces equality of the two allowed subgroups. Thus (1) is exact for fixed labels, and the union over label assignments is exact for all paired involution moves. It is not asserted that the label assignment can be eliminated from that union by a single affine hull.

For an original pair (e,f), impose the additional affine matrix equation

    t_e N_e z_e + t_f N_f z_f = z_e+z_f,              (2)

with terms at inactive edges set to zero. This is precisely z'_e=z'_f in characteristic two. These four scalar rows are linear in the same unknowns as (1). We can therefore ask Gauss to preserve every already synchronized pair and to synchronize any additional specified set of pairs; a consistent solution constructs an actual collective move, not a spurious matrix relaxation. The preserved-pair equations are homogeneous, so they are always jointly consistent with the zero move. Test other pairs greedily by adding their four rows whenever consistency is maintained. The resulting move synchronizes every accepted pair and cannot break any protected pair. A strictly improving round increases the number of synchronized original vertices by at least one.

### 4.2. Constructing labels and understanding the number of available moves

A public way to choose the P_j is to take a spanning tree of the paired graph, choose a root subgroup, and transport it across each tree edge using

    P_(j')=Ad(p_(j',e) p_(j,e)^-1)(P_j).

This makes every tree edge active. The remaining edges are active exactly when the corresponding transported subgroups agree, which is an explicit holonomy test for each fundamental cycle. A different tree or root label can change the active subgraph. No independence of these holonomies is assumed.

There is also a simple exact rank formula for (1) on an active connected component with a edges and b vertices. A left-kernel vector l on its b rows satisfies

    l_j c_(j,e)+l_(j') c_(j',e)=0

for each edge e=jj'. All coefficients are nonzero. Its values are determined by one root scalar along the component's spanning tree; the remaining equations either allow all values of that scalar or force it to zero. Hence the row rank is b−1 or b, respectively, and the homogeneous nullity is a−b+1 or a−b. For a tree component only the first case is possible, with nullity zero. In the spanning-tree construction on connected D there is one active component. This gives a precise way to measure the available collective linear directions; it does not ensure that the desired synchronization equations (2) are feasible.

**Algorithm (sampled Sylow-flow descent).** Start with the public paired initializer. Sample a polynomial number of spanning trees and root subgroups, construct (1), solve its homogeneous kernel, impose all currently synchronized pairs, and greedily add other pair equations. Accept a move only if it strictly improves the number of synchronized pairs; repeat for at most n successful rounds. The polynomial bound counts all linear algebra and group checks. If no tested label assignment permits progress, return unknown, not NO. If all pairs are synchronized, the resulting word is a genuine witness; otherwise one may call the exact final one-step test of increment 20. Under its separate small-erasure hypotheses one may also omit a known localized region. We do not prove that the sampled labels produce a successful move before each stopping point.

### 4.3. Cycle moves as a useful special case

For a simple cycle of D, leave all other edges unchanged. At a line j on the cycle, the two nontrivial relative corrections must be inverses, and hence equal since they are involutions. The incoming correction h is transported to the outgoing edge by conjugation by p_(j,out)^-1 p_(j,in). Enumerate the 15 nonidentity involutions at one edge, propagate around the cycle and keep those fixed by the resulting conjugation holonomy. This yields exactly the allowed nontrivial involution moves supported on that cycle. All group products and pair equalities are preserved. For the finite cycle experiment we use one shortest cycle through every nonbridge edge and the fundamental cycles of six random spanning trees. The score is the sum of pairwise distances in the Cayley graph generated by T: distance zero for equality, one for a nonidentity involution quotient, and two otherwise (the product of two elements of T covers G, as checked exactly). Strictly decreasing this score gives at most 2n accepted moves. It can temporarily increase the number of unequal pairs. It is not a search over all possible cycle supports or all possible label choices in (1).

## 5. Executed finite controls and the remaining gap

All arithmetic is exact. The scripts use the group table and F4 decoder of increment 20, and NumPy for elimination. They run from H,Y and public random choices only; the true planted letters do not enter `Split`, the control updates, the cycle or flow constructors, or the final decoder. The tests use three independent hosts and planted words at each n=9,12,30,60,120, generated with seeds 2100+100n+trial. The different methods reuse these same 15 inputs and starting paired models; they are not independent samples. All 15 inputs are YES words. No performance guarantee is inferred from this small benchmark.

| Method | Executed cases | Initial unequal pairs / other score | Final unequal pairs / other score | One-step complete inversion |
|---|---:|---|---|---:|
| Paired initializer and simple free-control feedback | 15 | 581 unequal pairs | 491 unequal pairs | 0/15 |
| Exhaustive single-control descent to local optimum | 6 (n=9,12,30) | 83 unequal pairs | 66 unequal pairs | 0/6 |
| Collective cycle descent | 15 | total Cayley distance 1029 | total Cayley distance 851 | 0/15 |
| Collective affine Sylow flows with protected pairs | 15 | 581 unequal pairs | 518 unequal pairs | 0/15 |

Every paired initialization was successful; every returned intermediate model satisfies all public products and every required pair equality. The first experiment also executes two individual-line sweeps after feedback: 11 line changes across all 15 runs, with 835/924 locally feasible lines before and 836/924 after (the denominators count all lines over these hosts). The collective cycle method executes 69 accepted moves, reducing its declared potential but changing unequal-pair count from 581 to 589. The exact single-control test performs 7,257 fill calls, accepts 13 strict improvements, and certifies its own restricted local optima. Its two endpoint models on every tested line are connected by actual checked paths of length at most three. The Sylow-flow method samples 16 spanning-tree/root-label choices per round, accepts 29 collective moves total, improves 10/15 runs, and stops in every case because no improving sample is found. The recorded homogeneous nullities reach 26. The method maintains every previously synchronized pair exactly. No result that *all* label choices fail is claimed. Every one-step failure in the table is a linear inconsistency in the restricted decoder, not a rejection of the planted input.

Two exact controls on one of the nine-variable hosts are stored in the separate JSON, including the actual host, targets and occurrence models:

1. After exhaustive single-control descent, the paired model has five synchronized vertices and four remaining disagreements. All nine one-step domains are nonempty; all twelve individual lines have a compatible triple. Nevertheless the global one-step coefficient matrix in 36 unknowns has rank 36 and augmented rank 37. The checker carries the row-combination vectors through elimination and explicitly verifies a finite-field certificate whose left side is zero and right side is the field element encoded by 3. The two individual-line sweeps accept no move (each enumerates the 76 successors at every line). Thus local compatibility and monotonic control optimality are not sufficient conditions for the final decoder. This example does not exclude other multi-coordinate or label choices.
2. For a different target word on that host, an independent peeling set of two letters enumerates all 60²=3600 possibilities and finds zero true witnesses. The paired solver nevertheless constructs an actual model with all products correct (two odd cycles of length five and 33 matched port values). This checks explicitly the distinction between the public paired initialization and deciding image membership.

## 6. Consequences and next question

The new constructive point is that we no longer have to start from unrelated independent local triples: a genuine polynomial-time, globally coupled first stage synchronizes the copies in pairs on typical hosts, for every Y. Its freely adjustable coordinates have a completely explicit extension operation, and one can construct paths between chosen public endpoints. More importantly, the Sylow-flow equations (1)–(2) provide exact **single-round collective movements** which maintain those pair equalities and can add additional synchronization constraints by Gaussian elimination. They do not require a hidden reference, a good moment matrix, or a guessed final witness. These are actual preceding moves, not a use of the existence of a short path to a known witness.

However, the missing assertion is the existence of a polynomially findable sequence of direction choices and collective movements that reaches full synchronization or the small-erasure domain of increment 20. The tests show that the presently implemented scores and monotone protection rules are not sufficient, even on small YES instances. The paired initializer is deliberately feasible on NO words; its existence cannot decide membership. Fixed-label affine solvability is not solvability of the union over labels. A bounded number of local rounds between specified endpoints does not bound the cost of choosing the correct endpoints. A promising concrete further question is whether one can select the directions or use coordinated changes of directions to force a genuinely global decrease, without permanently freezing an incorrect synchronized letter or requiring the final witness to be known. No such theorem is claimed here.

No P=NP, P≠NP or NP⊄P/poly statement follows. Even a general polynomial inverter on typical random hosts would not by itself prove P=NP without a suitable uniform NP-completeness reduction. These are new paper proofs and implemented public-only partial synchronization algorithms; no literature novelty claim, no new Lean compilation, and no new GitHub commit in this research pass beyond the separate archival commit of increment 20.

## Reproduction

Run in the extracted directory, with Python 3 and NumPy. The bundle includes the exact increment 20 checker, the five new scripts, and their five actual JSON result files. Commands used:

    python3 Kernel-R-increment-21-pair-synchronization-check.py --sizes 9 12 30 60 120 --trials 3 --passes 1 --sweeps 2
    python3 Kernel-R-increment-21-control-descent-check.py
    python3 Kernel-R-increment-21-cycle-moves-check.py --sizes 9 12 30 60 120 --trials 3
    python3 Kernel-R-increment-21-sylow-flow-check.py --sizes 9 12 30 60 120 --trials 3 --tries 16 --rounds 20
    python3 Kernel-R-increment-21-exact-controls.py

The first, third and fourth scripts accept an output path; the second and fifth write their JSON files to /mnt/data in the executed environment. The bundle preserves these scripts and outputs unchanged. The random-host graph estimates in §1.2 are paper proofs, not established by these finite runs.

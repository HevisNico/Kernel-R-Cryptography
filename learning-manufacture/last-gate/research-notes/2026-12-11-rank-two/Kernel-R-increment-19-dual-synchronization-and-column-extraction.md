# Kernel-R — increment 19: dual synchronization cuts, public column extraction and an erasure stopping rule

11 December 2026. **Research note for arbitration. No polynomial-time inverter from public data alone, and no resolution of P versus NP.** This pass tests a genuinely public-only extraction procedure. It uses Gaussian elimination to give feedback to a nonlinear master, rather than assuming a correct column prediction. The number of feedback rounds is polynomial, but the master remains a nonlinear constraint problem. The finite benchmark does not establish a speed advantage over the fully synchronized encoding. The new erasure stopping rule is proved on paper, not implemented in the benchmark.

## 0. Dependencies and notation

Let k=F4, G=SL2(k)≅A5, H an ordered simple 3-uniform 4-regular host, n vertices, m=4n/3 lines. The public targets are Y_j and the group equations are Z_a Z_b Z_c=Y_j. The following argument about feedback works on arbitrary hosts of distinct-variable ordered triples, provided every variable occurs; the stated dimension 3n uses degree four. The erasure rule uses the expansion and joint-count hypotheses (E),(J) of increment 12, from [HOST-MAP, merged PR #56, §3.7](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md#L2608-L2624). We do not independently re-audit those random-host estimates.

Dependencies in [PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57): increment 14 (the exact affine decoder for specified vector images), increment 18 (projective rainbow triples and linear erasures), and increment 12 (closure and constant quotient of distant completions). These are used with their stated hypotheses. Unlike the earlier supplied-hint experiments, the solver below receives only H,Y. The planted witnesses in the JSON are used solely to generate test targets and to check the benchmark, not to choose columns, local lifts, or feedback cuts.

## 1. Split the translations, but keep the columns common

Let N=E12. For every nonzero column u in k^2, fix a determinant-one frame B(u) with first column u. There are fifteen possible u. Use the same parametrization at every occurrence of a vertex:

    Z(u,t)=B(u)(I+tN),    t in k.

All 60 group elements occur exactly once among these pairs. For example, for u=(a,b)^T choose second column (0,a^-1)^T if a is nonzero, and (b^-1,0)^T otherwise. Inverses of nonzero elements of k are their squares.

Let O={(j,v): v belongs to line j}, with |O|=3m. In a relaxed model, each vertex has one common column u_v, but each occurrence o=(j,v) has its own translation t_o. Require the exact local group equation on each line with its three occurrence-specific matrices. This is the nonlinear master. Its representation has polynomial size: two field coordinates per common column, one field parameter per occurrence, and the exact local matrix identities. It is not a linear system over k. Denote by P:k^n→k^O the repetition map (Pt)_(j,v)=t_v and by E=im P the synchronized subspace. P has rank n. Its annihilator is

    E^perp = {ell in k^O : sum_(j containing v) ell_(j,v)=0 for every v},
    dim E^perp = 3m-n = 3n.                           (1)

In characteristic two signs can be written as plus. A synchronization cut is an equation ell·t_occ=0 for ell in E^perp. Any real witness satisfies every such cut. The master may include a subspace B of these cuts and ask for an actual local-copy model with t_occ in B^perp. We always require genuine local group equations, not their affine hulls when the columns vary.

## 2. Gaussian elimination as feedback rather than a final decoder

**Theorem 1 (dual feedback).** Given any exact master model (u,t_occ) for cuts B⊆E^perp, either a true witness with these columns can be constructed by Gaussian elimination, or one can compute a cut ell in E^perp outside B which excludes every local-copy model having those same columns. All work other than solving the nonlinear master is polynomial in n+m. Consequently an exact nonlinear master oracle gives a complete inversion/decision algorithm with at most 3m-n+1 oracle calls, and polynomial additional work.

Proof. Fix the columns u of the returned master model. Each local translation relation is nonempty, and by increment 14 it is exactly affine. Construct its rows by taking any local satisfying baseline and using the nilpotent sum lemma. In occurrence variables, stack all of these local systems as

    D(u) t_occ=b(u).                                 (2)

D is block diagonal by lines; each block has three columns and at most four scalar rows. By the exact local lemma, (2) is equivalent to all local group products at these fixed columns. The returned model satisfies it.

Solve D(u)P t=b(u) by Gauss. If consistent, form Z_v=Z(u_v,t_v); the exact local lemma guarantees a true witness. Verify every public product independently.

Otherwise, Gaussian elimination gives a row combination lambda with

    lambda D(u) P=0,   lambda b(u)=c≠0.

Set ell=lambda D(u). The first equality proves ell∈E^perp, and every local lift for the current column tuple satisfies ell·t_occ=c. In particular ell is nonzero, and ell cannot belong to B: the returned master model satisfies the previous cuts B, but violates ell·t_occ=0. Thus the new cut holds for all global witnesses and excludes all local lifts of this candidate column tuple, not merely the specific returned translation choices. Add it to the master. Each unsuccessful affine solve increases dim B by at least one; (1) bounds their number. A master UNSAT result is a sound NO verdict, since every global witness satisfies the master and all cuts. After the entire cut space is imposed, any master model is already synchronized. ∎

The theorem is a polynomial-query reduction, not a polynomial-time inverter. The size of each master formula remains polynomial: at most 3m-n independent cuts, each with at most 3m terms, in addition to the local group equations. The remaining nonlinear search may require exponential time. Indeed one can add all synchronization equalities from the outset; the bound on the number of cuts by itself cannot imply a speedup.

### 2.1. Batch feedback

Eliminate D P while also carrying the coefficient vectors on occurrences. Every row that becomes zero in the shared variables gives a coefficient vector in E^perp. The row space of all such vectors is

    C(u)=row(D(u)) ∩ E^perp.

One may add a basis of B+C(u) instead of a single contradictory cut. Every added cut is universally valid, even if its RHS under the current fixed columns is zero. At least one new cut is violated when D P t=b is inconsistent. This is the batch variant used in most tests. It can force many synchronization equalities at once; it is not guaranteed to be faster than adding individual cuts or adding all equalities initially.

The checker tracks the coefficient vectors through exact F4 operations. For every generated cut it checks the zero sum at every original vertex, and verifies its RHS against the actual master occurrence tuple. Independence of added cuts is checked by a separate exact basis computation. Every returned word is verified by group multiplication on H,Y.

## 3. A public initial model, and why a naive one-pass batch is not a solution

This gives a precise mathematical control, using increment 18's rainbow-point calculation. Fix input projective point p=[e1] at each vertex. For a line (a,b,c) the three link flags of increment 18 are

    [q_c=p], [q_b=p], [q_a=Y_j(p)].

For every vertex v, exclude the distinguished value of q_v occurring in each of its incident flags. Degree four and the five-point alphabet ensure at least one permitted q_v. Choose such a q_v deterministically, and choose any nonzero vector u_v in this projective direction. All flags are false on every line. By the rainbow case of increment 18 (§1.1 and §4), every fixed choice of the nonzero scales has exactly one local lift at each line. Thus we can construct a master model for B=0 in polynomial time, for **every Y**, including NO words. No actual witness is used.

However, for this model every local affine relation in the translations is a singleton. Its coefficient row space is all of k^3. Therefore row(D)=k^O and C(u)=E^perp. If the columns are globally incompatible, batching all feedback cuts at this first model forces the entire original synchronization condition at once. If they happen to be compatible, the decoder has already found a witness. This shows why the polynomial initial construction plus one full batch does not solve general extraction: in the incompatible case, the second master has the full original difficulty. The checker verifies the unique local lifts and full 3n cut rank of this public initial model in every test. This is not a lower bound against every choice of cuts or every solver for the master.

## 4. A genuinely useful stopping criterion from Kernel-R's exterior quotient

The new observation is that a large cut rank is not the useful condition; the useful condition is which occurrences are forced to synchronize.

For each v choose a reference occurrence o_v. Let U(B) be the set of vertices for which at least one elementary difference e_o-e_(o_v) (o an occurrence of v) is not in B. Membership in B is tested by Gaussian elimination, so U(B) is explicitly computable in polynomial time. For every master model satisfying cuts B, all translations at vertices outside U(B) agree. In particular each such vertex has a well-defined full group letter, not merely a common column. This guarantee is simultaneous over all master models and is not based on comparing with the planted word.

**Theorem 2 (partial synchronization and exterior branches).** Assume (E),(J) of increment 12, and set U=U(B), S=N(U). Suppose |S|≤min(delta,kappa/2)n and kappa n≥4, with the constants in increment 12. Given an exact solver for the master at this fixed B, at most K+1 calls (with additional exterior blocking constraints) suffice to enumerate every witness of Y, and to decide whether there is a witness. The work between calls is polynomial. It is not necessary to learn the remaining synchronization cuts at U.

Proof. Compute the two-mark closure C of S from increment 12. It contains U, has size at most 4|S|/3≤kappa n, and depends only on H,S. On any master model, take the common group letter at each vertex outside U, and extend arbitrarily on U. This is a genuine group assignment satisfying every line outside S: each such line has three synchronized vertices, and the master checks the actual local product. Thus every extension lies in Z(S,Y_-S) of increment 12. Its restriction to V\C belongs to a family of at most K exterior configurations, by the exterior-branch theorem. The bound applies to all master models at B, regardless of their columns and local-copy choices.

For a returned master model, fix its letters on V\C and reconstruct C by deterministic peeling, using the full public word. Each nonempty remaining unknown set has a unique-neighbour line by (E). Verify the complete candidate. The peeling extension is unique if it exists. To find another branch, add to the master a clause excluding exactly the exterior configuration just tried: at least one of the pairs (u_v,t_(o_v)) for v outside C must differ. These pairs parametrize their group letters bijectively and all relevant occurrences are synchronized under B. Every witness belongs to one of these branches and satisfies the master; if peeling rejects its exterior candidate, no witness with that exterior exists. Continue until UNSAT or the at most K branches have all been visited. The number of calls, including a final UNSAT query, is at most K+1. ∎

This statement uses the same fixed mask for all these master calls. A small disagreement set of a *single* model does not itself justify bounding all further branches by K. It also requires exact master solutions; replacing the nonlinear master by an unconstrained affine relaxation would invalidate the proof.

**Planted variant.** Under the additional robust rigidity of merged #56, §3.8, suppose Y is the image of a nonexceptional planted W and |S|≤alpha m. Every extension of a master model as above differs in public outputs from Y on at most |S| lines, so its Hamming distance from W is at most 2|S|/3≤kappa n. The exterior separation theorem of increment 12 forces its exterior to equal W outside C. Hence one master model suffices: peel C and recover W. This does not make the master polynomial, and the tiny asymptotic erasure window is essential.

### 4.1. Why nearly full rank does not imply localization

Even dim B=3n-1 is not enough to conclude that U(B) is small. Choose a vector t* in k^O with nonconstant entries among the four occurrences of **every** vertex (for example one occurrence equals 1 and the other three equal 0). Let

    B=E^perp ∩ {ell:ell·t*=0}.

Because t* is not in E, B has codimension one in E^perp. Yet B^perp=E+span(t*), so every vertex can remain unsynchronized: U(B)=V. This is a statement about the cut subspaces, not a claim that such a B is necessarily generated by the feedback algorithm on a given Y. It explains why one should measure the support of residual synchronization modes, not only their dimension. The stopping rule of Theorem 2 is useful precisely when those modes are localized.

## 5. Executed finite public-only benchmark

The solver is in `Kernel-R-increment-19-dual-synchronization-check.py`. It uses exact group arithmetic and F4 Gaussian elimination. Its nonlinear master is QF_BV, solved by libz3 through the C API; the comparison uses the *same* local-copy representation with all elementary synchronization equalities imposed initially. The master uses actual local product identities and a canonical determinant-one frame; no group-valued or column hints are supplied. Every local model and every final returned witness is independently checked. Timeouts and interruptions are UNKNOWN. The comparison is a small illustrative benchmark, not a complexity result or statistically established performance claim.

The first batch experiment uses two random simple hosts at n=6,9,12, and one at n=15,18,24,30. The master has a per-call timeout of 1500 ms in the first six cases and 1200 ms in the last four. The feedback solver may use more than one call, so the per-call timeout is not an equal total runtime budget. All generated targets in this table are planted.

| n | cases | batch feedback solved | full synchronization solved | first batch cut ranks / (3n) | residual vertices after first batch |
|---:|---:|---:|---:|---|---|
| 6 | 2 | 2 | 2 | 13,15 / 18 | 5,5 |
| 9 | 2 | 2 | 2 | 22,24 / 27 | 6,3 |
| 12 | 2 | 1 | 2 | 33,33 / 36 | 5,5 |
| 15 | 1 | 1 | 1 | 39 / 45 | 9 |
| 18 | 1 | 0 | 0 | 43 / 54 | 11 |
| 24 | 1 | 0 | 1 | 59 / 72 | 13 |
| 30 | 1 | 0 | 0 | 70 / 90 | 23 |

Totals: feedback reconstructed 6/10, full synchronization 8/10. Every successful feedback run here used two master calls. All unsuccessful planted runs returned UNKNOWN, never UNSAT. The first batches were already high rank, but left many vertices unsynchronized. The observed ranks and supports do not meet the small-erasure asymptotic guarantee at these sample sizes. The exact initial public construction of §3 gave the full 3n cut span in every case. The tests do not demonstrate a speed advantage of the dual-cut method.

Three additional tests on the first hosts at n=6,9,12 used a single violated cut per unsuccessful master call (1000 ms per-call timeout). At n=6 and n=9 the solver succeeded after respectively 10 and 18 cuts (11 and 19 master calls). At n=12 it returned UNKNOWN after 23 cuts and 24 calls. The direct full-synchronization solver succeeded on all three. No general inference about comparative solver complexity is justified by this small control.

### 5.1. Independent exact YES/NO controls

`Kernel-R-increment-19-exact-controls.py` independently finds a two-letter peeling set on each of two new hosts, n=6 and n=9, and enumerates all 60^2 choices. It reconstructs the remaining letters and checks every line; this is a complete count for these hosts, not an SMT reference verdict. Each host has one planted target and one independently random target. The exact counts and feedback decisions are:

| n | target | exact number of witnesses | feedback result | master calls | final cut rank |
|---:|---|---:|---|---:|---:|
| 6 | planted | 1 | SAT, verified witness | 2 | 15 |
| 6 | random | 0 | UNSAT | 2 | 15 |
| 9 | planted | 1 | SAT, verified witness | 2 | 24 |
| 9 | random | 0 | UNSAT | 2 | 26 |

All four agree with independent exhaustive enumeration. These controls establish correctness on these instances only; the general correctness is the proof of Theorem 1.

## 6. Status and remaining target

This pass produces an exact way of turning failed column hypotheses into universal linear synchronization information, with a polynomial bound on the number of independent feedback cuts. It also gives a precise early stopping criterion using Kernel-R's constant exterior quotient: an exact partially synchronized master model can be finished without learning the synchronization constraints on a small localized erased region. The naive all-rainbow initialization and full-batch strategy does not solve the hard part, because it reconstructs the complete synchronization constraint space in one step. The finite benchmarks give no evidence of a polynomial nonlinear master, or even a reliable speed improvement over imposing full synchronization from the beginning.

The missing ingredient is still an efficient way to produce a sufficiently synchronized *actual local-copy model* from Y alone. One could try to maintain such models under selected low-dimensional updates rather than re-solving the whole master, but no polynomial construction of that operation is proved. A polynomial bound on feedback calls cannot be confused with a polynomial bound on total time. The erasure rule of Theorem 2 is a valid reduction of the required synchronization, not a proof of the existence of an efficient master for that reduced problem. There is no new lower bound on general algorithms, no proof of random-host NP-hardness, no P=NP or P≠NP result, and no claim of external originality. No Lean compilation or independent re-audit of the earlier asymptotic hypotheses was performed.

## Reproduction

Run in the directory containing the two scripts. Requires Python 3 and libz3; NumPy is used only in the independent exact-count controls. The following four JSON files are the actual outputs of the executed runs; the timing-dependent statuses may vary with machines and solver versions.

    python3 Kernel-R-increment-19-dual-synchronization-check.py --sizes 6 9 12 --trials 2 --timeout 1500 --total-timeout 8 --out Kernel-R-increment-19-dual-synchronization-results.json
    python3 Kernel-R-increment-19-dual-synchronization-check.py --sizes 15 18 24 30 --trials 1 --timeout 1200 --total-timeout 5 --out Kernel-R-increment-19-dual-synchronization-scale-results.json
    python3 Kernel-R-increment-19-dual-synchronization-check.py --sizes 6 9 12 --trials 1 --single --timeout 1000 --total-timeout 5 --out Kernel-R-increment-19-single-cut-results.json
    python3 Kernel-R-increment-19-exact-controls.py

Theorem 2 is a paper algorithm under the explicitly cited host hypotheses; the code benchmarks the feedback method, the cut-span localization diagnostic, and the public initial model, not the exterior-blocking algorithm. No new GitHub commit was made for increment 19 in this research pass.

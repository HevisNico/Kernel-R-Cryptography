# Kernel-R — increment 13: exact core decomposition, finite benchmark and robust injectivity of the linear lifts

11 December 2026. **Research note for arbitration. No resolution of P versus NP, no polynomial-time inverter.** Written in English for the repository. This note addresses Nicolas's proposed benchmark across 25% erasure and his suggestion of a global algebraic invariant. It separates exact counting identities, a new asymptotic paper argument and bounded finite solver experiments. The input of the relative-correction lifts is a *known* old witness W, not merely its public word. No new Lean compilation or GitHub commit was performed in this pass.

## 0. Setting and dependencies

G=A5, q=60, H an ordered simple 3-uniform 4-regular host, n variables and m=4n/3 lines. F_H(z)_j=z_a z_b z_c for an ordered triple j=(a,b,c). A planted W is uniform in G^n and independent of H. For an erased set S, s=|S|, retain the lines T=[m]\\S and their targets y°=F_H(W)|_T, and write

    Z(S,y°)={z : F_H(z)|_T=y°}.

References: [HOST-MAP.md, merged PR #56, 62b52ae](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md), §§1.13, 3.7, 3.8; [PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57), increments 06, 10, 11, 12 and the holonomy review. In the asymptotic argument we use the expansion event of §3.7: for all D with |D|≤κn, |N(D)|≥11|D|/4 and hence |∂₁D|≥3|D|/2. κ is a fixed positive constant in the proved expansion window (the conservative value in the repository is about 5·10⁻¹⁰). We also use the configuration-model type count and its bounded-factor transfer to simple hosts. The probabilistic host hypotheses are explicit; the finite experiments are not tests of these asymptotic constants.

At S=∅, the exterior configurations in increment 12 are the entire fibre. Uniformly finding them for arbitrary y° is indeed the full random-host inversion/listing problem. Bounded fibre size does not give a procedure for finding the fibre. The results here do not rely on a purported general lower bound for backtracking or a literature claim about a condensation threshold; those assertions have not been independently checked in this pass.

## 1. Exact elimination of local degrees of freedom

Use the visible hypergraph, initially T. Repeatedly do one of the following until all remaining variables have degree at least two:

- A degree-zero variable is removed and recorded as free.
- A degree-one variable is removed together with its unique remaining line. Record the variable and that line as a solved equation.

Let n_c,m_c be the numbers of variables and lines in the remaining 2-core; f the number of degree-zero removals; l the number of degree-one removals. Each remaining line has three remaining variables. The procedure and its order can be chosen from H,S alone, independently of W and the targets.

**Theorem 1 (exact fibre factorisation).** If N_c(y°) is the number of assignments satisfying the remaining core lines, then

    |Z(S,y°)| = q^f N_c(y°),
    n_c-m_c = n-(m-s)-f = s-n/3-f.                 (1)

Proof. Given any core assignment, undo the elimination steps in reverse order. A degree-zero removal permits any of q letters. A degree-one removal has a unique extension, because with the other two letters and the target given, the remaining letter is uniquely solved by group multiplication and inversion. The reverse order ensures that those other letters are already assigned. Conversely every original witness restricts to its core assignment and its f free letters, and all other letters are then forced. This is a bijection. The count of variables gives n=n_c+f+l, and that of lines gives m-s=m_c+l, proving (1). ∎

Thus an empty core has exactly q^f witnesses on every planted instance. It has one assignment to the empty core, not necessarily a unique full witness. The same proof applies to any fixed finite group, not just A5.

**Linear analogue.** For any finite-field module V of dimension d and any of the homogeneous relative-correction lifts in §3 below, degree-one elimination is an invertible block solve, and degree-zero elimination releases a block of d scalars. Thus

    dim ker L(W)|_T = d f + dim ker L(W)|_core.    (2)

This is an exact isomorphism of vector spaces, obtained by reverse substitution. It is not a factorisation of the *commuting group* witnesses: after support filtering, a recovered block may fail the condition of belonging to a single Sylow summand. In the experiments, commuting counts are computed only for the core, not asserted for all extensions through the eliminated lines.

### 1.1. Why 25% is a counting landmark rather than a proved condensation threshold

At s=m/4=n/3, equation (1) gives m_c-n_c=f. The core is overdetermined as soon as f>0. More precisely, for a uniformly sampled set of s lines on any fixed simple 4-regular host, each variable is initially isolated with probability

    (s)_4/(m)_4,

where (u)_4=u(u-1)(u-2)(u-3). For fixed τ=s/m in (0,1), the expectation is (τ⁴+o(1))n. The variance is O(n): pairs of vertices with disjoint incident-line sets have nonpositive covariance under sampling without replacement; at most 3m unordered pairs share an incident line, and each individual covariance is bounded. Chebyshev gives at least (τ⁴-o(1))n initially isolated vertices with high probability. All of these contribute to f.

Consequently

    m_c-n_c ≥ [τ⁴ - (4τ-1)/3 - o(1)] n.            (3)

At τ=1/4 this lower bound is (1/256-o(1))n. It stays strictly positive for τ between 1/4 and the first root above 1/4 of τ⁴=(4τ-1)/3, approximately 0.25307658654. Further peeling may increase f. This only bounds the earliest possible *core balance* in this range, not a phase-transition point or an algorithmic threshold. In particular, large fibres at 25% need not indicate many globally different core assignments.

### 1.2. A rigorous counting lower bound for genuinely underdetermined cores

For fixed H,S, W restricted to the core remains uniform on G^{n_c}. Its core targets are the image of this uniform assignment. For any a>0, the elementary counting inequality is

    Pr_W[N_c(Y_core) < q^(n_c-m_c) exp(-a)] ≤ exp(-a).   (4)

Indeed, there are at most q^{m_c} possible core targets, and each target in this event has fewer than q^{n_c-m_c} exp(-a) witnesses. Divide their total number of witnesses by q^{n_c}.

If n_c-m_c≥λn for fixed λ>0, set a=(λn/2) ln q. With probability at least 1-exp(-a), there are at least exp((λn/2) ln q) core witnesses. Greedily pack them at Hamming distance >ηn: a ball of radius floor(ηn) in G^{n_c} has at most Σ_{i≤ηn} binom(n,i)(q-1)^i points, whose exponential rate for small η is at most h(η)+η ln(q-1). Choose η>0 with that rate <(λ/2)ln q. The packing then has exp(Ω(n)) members. Their extensions remain separated on the core. This proves an abundance of distant witnesses in the regime of an extensive positive core deficit, independently of the solver. It makes no claim that finding any of them from the targets is easy or hard.

This does not contradict increment 12: its uniform constant quotient concerns only s≤δn for the tiny fixed joint-count radius δ and the expansion window, not the erasure fractions 0.15–0.35 tested below.

## 2. Finite benchmark on six random hosts

### 2.1. Protocol and reproducibility

Three sizes n=30,45,60, two seeds 1301 and 1302 per size. For each host, the configuration model shuffles four copies of each vertex, groups ordered triples, and rejects repeated vertices within a triple or repeated unordered triple supports. A uniform W is sampled, followed by one shuffled order of the m lines. Erasure masks are nested prefixes of this order, at fractions 0.15,0.20,0.25,0.30,0.35 (s=round(mτ)). No selection of hosts based on successful solver outcomes. These are small, illustrative finite samples, not a statistically powered experiment and not a test of the proved asymptotic expansion windows.

The self-contained script `Kernel-R-increment-13-core-bench.py` represents A5 as SL2(F4), with F4=F2[ω]/(ω²+ω+1). The solver uses libz3, version 4.13.3.0, via its C API; NumPy handles exact modular Gaussian elimination. The SMT encoding is over 2-bit field elements, with det=1 and the three equivalent quadratic matrix identities on each retained core line. The planted core assignment is known and blocked. Additional assignments are enumerated by blocking each entire core assignment; each returned model is independently checked by the finite group multiplication table. Timeout 750 ms per check-sat, cap five distinct core assignments including the planted one. The first combined run hit the execution limit after writing five completed hosts, and the final host was run separately with the same settings; the JSON combines these six completed runs. Solver time is not used as a lower bound. A count is exact only if the solver returns UNSAT after blocking all found assignments, or the core is empty. A timeout is recorded as `unknown`; hitting five is `cap`, a lower bound, never an exact count.

The script `Kernel-R-increment-13-core-analysis.py` computes exact commuting core counts when the product of the three kernel cardinalities is at most 200,000. It enumerates the lifted vectors, filters their supports, and checks their actual products as in increment 10. The holonomy script `Kernel-R-increment-13-holonomy.py` tests the full core support in all runs and re-runs the four capped cases with a 1000 ms per-check timeout to save explicit alternative witnesses and test their own supports. The latter is a diagnostic on these supports only. The final JSON includes raw host triples, the group-indexed planted letters, erasure order, counts, nullities, timings, status and the explicit alternative core witnesses from the retest. All three scripts were executed; no Lean check was run.

### 2.2. Results

The table aggregates six hosts at each fraction. “Extra core witnesses found” is the sum of the lower bounds from the first run, excluding the planted core assignment. “Exact commuting=1” counts cases in which the full enumeration of the lifted candidates (or a zero kernel) established that the planted core assignment is the only locally commuting one. Dash/unknown never means no other full witness.

| Erased fraction | Empty cores | Core with all three lift nullities zero | Exact commuting=1 | Sum of f | Extra core witnesses found | Full-core counting status (exact / capped / unknown) |
|---:|---:|---:|---:|---:|---:|---:|
| 0.15 | 0 | 6 | 6 | 0 | 0 | 0 / 0 / 6 |
| 0.20 | 0 | 6 | 6 | 1 | 0 | 0 / 0 / 6 |
| 0.25 | 0 | 3 | 6 | 3 | 0 | 0 / 0 / 6 |
| 0.30 | 0 | 0 | 0 (not enumerated) | 4 | 4 | 0 / 1 / 5 |
| 0.35 | 3 | 3 | 3 | 21 | 12 | 3 / 3 / 0 |

Across all 30 cases: 23 unknown, 4 capped, 3 exact (empty cores only). All six unpunctured hosts have lift nullities (0,0,0). At 25% the six core nullity triples, in order (30,1301), (30,1302), (45,1301), (45,1302), (60,1301), (60,1302), are (2,1,1), (0,0,0), (0,0,0), (4,0,0), (2,1,2), (0,0,0). Despite the nonzero nullities in three cases, exact support filtering leaves only the planted core assignment in all six. This does **not** prove uniqueness among all group witnesses. At 30% all cores have positive deficit, from 1 to 4 variables, and all three linear lifts have positive nullity. At 35%, half the cores vanish completely; the others have deficits 3,5,7 and many global assignments may remain.

The four capped cases and their alternative witnesses (the retest returned the same reported distance and noncommutation counts):

| n | seed | erasures | n_c,m_c | f | distinct core assignments found | distances of four alternatives from W_core | numbers of noncommuting core lines |
|---:|---:|---:|---|---:|---:|---|---|
| 30 | 1301 | 12/40 | 17,15 | 0 | ≥5 | 17,17,17,17 | 15,14,14,14 |
| 30 | 1302 | 14/40 | 22,19 | 1 | ≥5 | 22,22,22,22 | 18,15,18,17 |
| 45 | 1301 | 21/60 | 39,34 | 1 | ≥5 | 39,39,37,37 | 33,31,30,30 |
| 60 | 1301 | 28/80 | 32,25 | 1 | ≥5 | 31,29,32,32 | 21,18,24,24 |

All 27 nonempty cores in this sample are connected in the transport graph on their full support, and their computed holonomy group has order 60, hence is A5. The same is true of the support of each of the 16 verified alternative witnesses in the retest. This rules out a locally commuting correction with those **exact supports**, by the fixed-support criterion of the review of increment 10. It does not rule out commuting repairs on other supports; in particular this diagnostic is not a general counting theorem. Each counted noncommuting line is checked with the actual group product equal to e for the transported relative corrections.

The data support a separation between local freedoms, core rank loss, and genuinely noncommuting alternatives. They do not measure an exact asymptotic condensation threshold, certify uniqueness of the nonempty cores, or establish any solver lower bound. In particular, the 23 timeouts must not be interpreted as 23 unique fibres.

## 3. New paper theorem: typical full rank and robust rigidity for arbitrary finite linear lifts

This result strengthens the uniform bounded-nullity argument of increments 06 and 10 in the planted regime, and works for any fixed finite linear representation, not only the Sylow lifts. It concerns a representation of *relative corrections with known W*. It is not a linearisation of arbitrary group multiplication and does not compute W from its public word.

Fix a finite-dimensional vector space V over a fixed finite field k, and a representation R:G→GL(V). For the ordered triple j=(a,b,c) set

    (L_R(W)x)_j = x_a + R(W_a)x_b + R(W_a W_b)x_c.

Define

    I_R = {c∈V : 3c=0 and R(g)c=c for every g∈G},
    Const(I_R) = {(c,...,c) : c∈I_R}.

Every such constant is in the kernel for every W. Let d(x,Const(I_R))=min_{c∈I_R}|{v:x_v≠c}|, and t=|{j:(L_R(W)x)_j≠0}|, counting violated blocks, not scalar rows.

**Theorem 2 (mixed entropy rigidity for a linear representation).** Suppose the host expansion event of §0. For each fixed finite G,V,R and κ in that expansion window, there are positive constants α_R,c_R, independent of n, such that with high probability over the random simple host H there is a set B_H⊆G^n of relative mass ≤exp(-c_R n) for which, simultaneously for every W∉B_H and every x∈V^n,

    t ≤ α_R m  ==>  d(x,Const(I_R)) ≤ 2t/3.          (5)

In particular ker L_R(W)=Const(I_R) for these W. If I_R=0 then all kernels are trivial, and a vector with small syndrome weight has small support. The constants are obtained by compactness, not explicit numerical estimates. The exceptional set is in W, not in x, and the host event also requires the stated expansion. One can intersect finitely many such events and exceptional sets, reducing constants if necessary.

### 3.1. Equality case in the type count

A vertex colour is (g,u)∈G×V. Write ν for the empirical vertex distribution of (W_v,x_v), and Q for the empirical distribution of ordered triples of colours. The average of the three marginals Q_i is ν. Let H denote Shannon entropy in natural logarithms and write q=|G|.

At zero syndrome, for any two colours and the G-coordinate of the third there is exactly one possible missing vector coordinate: its coefficient in the equation is invertible. This statement holds for all three positions; the known G-coordinate of the third is included when that position occurs in a transport. Hence the chain rule gives, for each missing position, an upper bound by the sum of the entropies of the other two colours plus ln q. Averaging the three bounds and using concavity,

    H(Q) ≤ 2 H(ν)+ln q.

Independently, subadditivity and concavity give H(Q)≤3H(ν). The configuration-model exponent of the expected number of pairs of type (ν,Q) is

    Ψ=(4/3) H(Q)-3 H(ν)
      ≤ min{H(ν), (4/3)ln q-H(ν)/3} ≤ ln q.          (6)

The equality case Ψ=ln q forces H(ν)=ln q and H(Q)=3H(ν). Equality in the entropy inequalities forces all three marginals to equal ν and Q=ν⊗ν⊗ν. Equivalently, D_KL(Q||ν^⊗3)=3H(ν)-H(Q)=0.

Now impose that the G-marginal of ν is uniform. The equality H(ν)=ln q implies H(u|g)=0: u=f(g) for some deterministic map f:G→V. Every triple of G-letters has positive probability under the product type. The zero-syndrome relation therefore holds for all g,h,k∈G:

    f(g)+R(g) f(h)+R(gh) f(k)=0.                    (7)

For fixed g,h, vary k. Invertibility of R(gh) forces f(k) to be constant, say c. Taking g=h=e gives 3c=0. If the characteristic is not three, c=0. In characteristic three, taking h=e gives c+2R(g)c=0, hence R(g)c=c. Thus c∈I_R. Conversely any such constant has zero syndrome for all W. This proves that equality in (6) at the uniform G-marginal is possible only for the known constant invariant vectors.

### 3.2. From the equality case to a uniform entropy gap

Fix κ>0. Consider the closed compact set of probability distributions ν and Q on the fixed finite alphabets, with mean marginal ν, uniform G-marginal, zero syndrome, and

    ν({(g,u):u≠c}) ≥ κ for every c∈I_R.

By the equality characterisation no point can achieve Ψ=ln q. Thus either the set is empty or the continuous function Ψ attains a strictly smaller maximum. Compactness also implies that there exist α_R>0, η_R>0 and γ_R>0 such that Ψ≤ln q-γ_R still holds when the G-marginal is within η_R of uniform in total variation and the Q-mass of nonzero-syndrome triples is at most α_R, while retaining the same distance constraints. Otherwise a convergent sequence with both tolerances tending to zero and with exponent approaching ln q would give a forbidden equality case. This is a genuine gap for the fixed alphabet; it makes no claim of a bound uniform in module dimension or field size growing with n.

For completeness, at nonzero syndrome mass u≤α_R, the chain-rule bound has the error term h(u)+u ln(|V|-1) in addition to ln q (if |V|=1 the theorem is trivial). It follows by conditioning on the syndrome being zero, since with two colours and the third group letter there is one zero-syndrome vector and |V|-1 others. The compactness argument already suffices and does not require estimating this error term.

### 3.3. First moment and local expansion

For fixed rational empirical types ν,Q with the required marginal identity, the expected number of pairs (W,x) of those types in the configuration model is exactly

    multinomial(n;nν) multinomial(m;mQ) / multinomial(4n;4nν).

The finite alphabet is fixed, so the number of types and prefactors are polynomial in n (with enormous fixed exponents). The gap of §3.2 bounds the expected number of near-uniform W with at least one far x of syndrome weight at most α_R m by the number of such pairs, at most poly(n) exp(n(ln q-γ_R)). Divide by q^n. The fraction of W with non-near-uniform group marginal is exponentially small, by standard finite-alphabet concentration for independent uniform group letters, independently of H. Markov over H, the bounded-factor conditioning to simple hosts, and intersection with the expansion event give an exceptional fraction exp(-c_R n) for suitable c_R>0, with high probability. No union over arbitrary proposed x after seeing W is missing: all those proposals are already counted in the pairs.

For W outside this exceptional set and t≤α_R m, the global argument yields some c∈I_R with d=|{v:x_v≠c}|<κn. Subtract the constant vector c, which is exactly in the kernel. Every line meeting its nonzero support exactly once has a nonzero syndrome block, since the transport of that block is invertible. Expansion gives t≥|∂₁D|≥3d/2. This proves (5). ∎

### 3.4. Application to the three Sylow modules of increment 10

For p=2,3,5 take V_p the direct sum of the Sylow subgroups viewed additively over F_p, and R_p the conjugation representation; dimensions 10,10,6. For p=2 and p=5, 3 is invertible and I_R=0. For p=3, a vector invariant under G must have its component in each C3 summand fixed by the normaliser of that Sylow subgroup. The normaliser contains an element inducing inversion, acting by -1 on F3. The only fixed scalar is zero. Thus I_R=0 also in characteristic three.

**Corollary 3.** With high probability over H, for all but an exponentially small fraction of uniform W, all three full Sylow lifts have zero nullity, and for some α>0, simultaneously in p and x_p,

    |{j:(L_p(W)x_p)_j≠0}| ≤ αm
      ==> |supp_blocks(x_p)| ≤ (2/3)|{j:(L_p(W)x_p)_j≠0}|.

This is strictly stronger in the planted regime than the constant uniform-in-W nullity bound of increment 10; it is weaker in the quantifier over W. In particular W=e^n is not covered: its F3 lift has at least ten constant kernel dimensions, as explained in the review of increment 10. For finite fields other than these, Theorem 2 identifies the exact invariant-constant obstruction for any fixed representation. It does not identify a real or complex irreducible-representation algorithm for inversion; it is a robust statement about a specific linear transport operator.

## 4. Bridge to arbitrary masks and the closure from increment 12

For typical W as in Corollary 3 and any mask S with s≤αm and s≤κn/2, let C and M=S∪N(C) be the two-mark closure of increment 12 (each new variable touches at least two marked lines, and then all its lines are marked). For κn≥4 its proved properties are |C|≤4s/3≤κn and every vertex outside C touches at most one line of M. No independence of the mask from W is necessary.

**Corollary 4 (localisation of *every linear kernel vector*, not just group witnesses).** For each p, all vectors in ker L_p(W)|_{-S} are supported on C, and the punctured kernel is exactly the space obtained by solving its visible equations on C and setting all other blocks to zero. In particular its dimension is at most d_p |C|. If C is empty, the punctured lift remains injective.

Proof. A vector in that kernel has syndrome supported in S. Corollary 3 gives block support size ≤2s/3. Let D be its support outside C. Every line of ∂₁D outside M is visible, does not touch C, and has exactly one nonzero block. Such a line cannot have zero syndrome. Hence ∂₁D⊆M. Each vertex of D touches at most one line in M, implying |∂₁D|≤|D|, contrary to expansion if D is nonempty. The converse follows by setting the exterior blocks to zero and observing that all other lines then have zero syndrome. ∎

Once W is given, this is a genuine reduction in the linear algebra needed to handle small masks: only the O(s) blocks in C need to be considered. It also says that merely adding fixed finite linear representations to the relative-correction model cannot create distant linear-kernel branches in this planted small-mask window. It does not exclude arbitrary nonlinear algorithms, or solve the full noncommuting core relation.

## 5. What follows, and what remains open

- Exact core factorisation and counting identify two different contributions to the number of witnesses. The 25% original balance is not the core balance or an established condensation threshold.
- The benchmark finds four underdetermined nonempty cores with many verified, almost fully noncommuting alternatives. The fixed-support holonomy diagnostic detects A5 on each of the 16 alternative supports. The evidence is finite, and the unrestricted full count in every nonempty core remains unknown or capped. The exact commuting counts before/at 25% are useful but do not imply unrestricted uniqueness.
- The new robust linear-lift theorem concerns typical *known* W and all linear proposals, and generalises the former constant-nullity result in that quantifier regime. It provides no inversion from Y alone and has no guarantee at the macroscopic erasure fractions of the benchmark.
- A natural next algorithmic target is to compute a coarse description of W from the public targets without assuming a known W or a usable rank-two certificate. Any genuine representation-based approach must address the nonlinear coupling between the factors of different constraints. A full-rank relative linear system by itself only certifies uniqueness in its commuting model; it does not supply the missing reference. We have neither a polynomial algorithm nor a lower bound for all such algorithms.
- No inference to P=NP follows even from a successful planted inverter, without a uniform completeness reduction. A proof that a particular peeling/backtracking method takes exponential time would not exclude all algorithms. The general random-host inversion problem and the possible global isolating reduction remain open.

## Reproduction files

- `Kernel-R-increment-13-core-bench.py`: random host generation, exact core peeling, Sylow ranks, QF_BV model enumeration (libz3+NumPy).
- `Kernel-R-increment-13-core-analysis.py`: exact support-filtered counts for small lifted spaces, post-processing of the saved data.
- `Kernel-R-increment-13-holonomy.py`: full-core and alternative-support holonomies, finite retest and witness export.
- `Kernel-R-increment-13-core-results.json`, `Kernel-R-increment-13-core-results-annotated.json`, `Kernel-R-increment-13-core-holonomies.json`: data from the actual executions. The final file contains the annotations and the retest witnesses. Run from a directory containing all three scripts and the JSON files, with Python 3, NumPy and libz3 4.13.3.0. Default CLI timeout in the benchmark is 800 ms; the reported run used `--timeout 750 --cap 5 --sizes 30 45 60 --seeds 1301 1302`. Because of the bounded runtime of the execution environment, the last host was completed in a separate process and appended to the original five-host file. Timeout-sensitive model counts may vary with machines and solver versions; the exact combinatorial ranks and verified witnesses do not rely on the timings.

**Status:** deterministic lemmas and the new compactness/first-moment argument on paper, finite computations run and recorded, conditional on the explicit random-host assumptions. No new literature search, no independent re-arbitration of the earlier asymptotic host proofs, no Lean compilation, and no new commit in this pass. P versus NP remains open.

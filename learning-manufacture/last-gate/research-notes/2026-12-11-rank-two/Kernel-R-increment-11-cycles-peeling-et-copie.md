# Kernel-R — increment 11: cycles, copying, and the limit of the rigid background

11 December 2026. **Note for review; neither P=NP nor P≠NP has been proved.** This note addresses Nicolas's proposal to place word programs in cyclic regions of a good random host to obtain copy gates and a reduction from SAT. The main result is a deterministic obstruction to this particular extension: the rigid background of §3.3‴ and the expansion of §3.8 together yield an NC¹ circuit for every sublinear closed region. The complexity of membership in the full image remains open. No independence of holonomies is assumed.

## 0. References and assumptions

We use the repository results at the merge commit of PR #56:

- [HOST-MAP.md, commit 62b52ae](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md), §3.3‴, Theorem R (uniform rigidity), the definition of a closed region, and the word-program construction; §3.7, expansion (1); §3.8, robust rigidity; §§1.7 and 1.13, stopping sets and the definition of E_H.
- [PR #57, review 10](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1b0e3778e4955ea911b05f54c2faf002a77c2882/learning-manufacture/last-gate/research-notes/2026-12-11-rank-two/arbitrage-10-isolement-holonomie.md), the holonomy criterion for a fixed support and a fixed set of exceptions.

Let H be a simple, ordered, 3-uniform, 4-regular host with n variables and m=4n/3 rows. Let G=A5, of order 60. We assume the following properties, stated in the references for good random hosts:

(E) For every D of size at most κn, |N(D)|≥11|D|/4, with κ>0 fixed asymptotically. Hence |∂₁D|≥2|N(D)|−4|D|≥3|D|/2. Here ∂₁D is the set of rows with exactly one variable in D.

(R) For fixed ε>0 and each closed region U with at most n^(1−ε) rows, every assignment to the noninterior variables compatible with identity outputs outside U is constant g, with g³=e. There are 21 such constants in A5. This is the precise hypothesis of Theorem R. Neither average planted rigidity nor an assumption that U is acyclic serves as its hypothesis here.

A region U is closed when every variable incident to U has exactly one or four of its rows in U. The interior variables I(U) have all four rows in U. The remaining variables form V' (boundary and exterior). Rows of H\U do not meet I(U). All results in this note are deterministic under the stated assumptions. To transfer them w.h.p. to random hosts, we take the intersection of the repository's uniform events (E) and (R), with no further union bound over regions or program data. We do not repeat their first-moment calculations here.

## 1. Parallel reconstruction without a tree assumption

**Theorem 1.** Under (E), if |I(U)|≤κn, then for every fixed assignment to the variables V' there is a Boolean circuit of size O(n+m) and depth O(log(n+1)) that, given the right-hand sides of all rows, reconstructs the unique witness compatible with that assignment if one exists, and otherwise rejects. If the exterior is a fixed constant, the same circuit needs only the right-hand sides in U for reconstruction, and need only verify rows not already known to be satisfied. The circuit can be constructed from H,U in polynomial time. All costs use a fan-in-two Boolean basis and a fixed-size alphabet G, with either a one-hot encoding or a fixed binary encoding checked for validity.

Proof. Initialize D=I(U). As long as D is nonempty, each row in ∂₁D determines a single variable in D by the Latin property. For an ordered row (a,b,c) with right-hand side y, the three possibilities are, respectively,

    z_a = y z_c^(-1) z_b^(-1),
    z_b = z_a^(-1) y z_c^(-1),
    z_c = z_b^(-1) z_a^(-1) y.

All other variables in the row were determined in earlier rounds or are given on V'. Each variable in D has at most four rows that determine it. Thus the set P(D) of variables determinable in this round has size at least |∂₁D|/4≥3|D|/8. Define D_next=D\P(D). This gives

    |D_next|≤(5/8)|D|.

In parallel, compute one value per variable of P(D), choosing one of its determining rows (the choice is fixed from H,U independently of y). Repeat. At most O(log(n+1)) rounds suffice: D never grows, stays within the range of (E), and shrinks geometrically. Each interior variable is computed once; inversion and multiplication in the fixed finite group have constant-size, constant-depth circuits. With unrestricted fan-out, these computations take O(|I(U)|) gates in total. No intermediate consistency check is required. At the end, verify all rows with O(m) local gates and a balanced conjunction of depth O(log(m+1)). If a compatible witness existed, induction on the rounds shows that each of its letters would equal the computed letter, so verification would succeed. Conversely, if verification succeeds, the candidate is a witness. This proves both conditional uniqueness and correctness. ∎

The schedule is purely combinatorial and is the same for all right-hand sides. It can therefore be used in a nonuniform circuit for a fixed host or computed in polynomial time from the description of a host. We make no claim that constructing the schedule when H,U are inputs is itself in DLOGTIME-uniform NC¹. There is no need to enumerate holonomies, assume their independence, or test for solvable groups.

## 2. Consequence for all sublinear closed regions on the background of §3.3‴

**Corollary 2.** Under (E) and (R), for fixed ε>0 and all sufficiently large n, for every closed region U of size ≤n^(1−ε), membership in Im F_H restricted to words y with y_j=e outside U has a circuit of size O(n) and depth O(log n). The same holds for Im F_H\E_H, where E_H is the set of words with at least one witness contained entirely in a proper subgroup of A5.

Proof. The 4|I(U)| interior incidences are among the 3|U| incidences of U. Hence |I(U)|≤3|U|/4≤(3/4)n^(1−ε)≤κn for sufficiently large n. By (R), every solution outside U fixes all letters of V' to one of the 21 elements g satisfying g³=e. Evaluate the circuit of Theorem 1 for each g. The disjunction of the 21 success bits decides Im F_H exactly on the restriction. There are at most 21 full witnesses, one per g, and there may be fewer. No killer is needed for this decision: all 21 branches can be checked. Killers can be used to retain only g=e, as in the original construction.

For E_H, on each accepted branch, test whether all letters of the candidate belong to one of the 21 maximal subgroups. These are local tests followed by balanced conjunctions. Every proper subgroup lies in a maximal subgroup; the existence of an accepted branch passing this test characterizes E_H exactly. Combine the two decisions with AND/NOT to obtain Im F_H\E_H. All these additions have size O(n) and depth O(log n). ∎

**Consequence for projections.** For any projection π whose public words have the same identity background outside a sublinear closed region U (U may depend on the host and the problem being reduced, but not on the input x), the language x↦[π(x)∈Im F_H] belongs to nonuniform NC¹ if n is polynomial in the length of x. The same holds for Im F_H\E_H. This remains true if the inputs are spread across many regions whose union is a closed region of the stated size. Composing the projections with the circuit preserves logarithmic depth and polynomial size. Consequently, a reduction from 3-SAT of this form would imply NP⊆NC¹ (nonuniform), and hence NP⊆P/poly. A P-hardness reduction of this form would imply P⊆NC¹ nonuniformly. These are conditional consequences; they do not prove unconditionally that such reductions do not exist. In particular, the sublinear rigid-background method gives no proven advance beyond NC¹.

Peeling in this corollary does not specifically use A5. For any fixed finite group satisfying an analogue of (R), image membership on this background has the same bound. Excluding proper subgroups additionally uses only the fact that their number is constant. The argument generalizes to a background with a polynomial list of known exterior configurations (or configurations hardwired into the circuit): take one copy of the circuit of Theorem 1 per configuration and a balanced disjunction. The size stays polynomial and the depth O(log n). This generalization makes no claim that such a list can be produced from variable exterior data.

## 3. Two independent cycles: a combinatorial obstruction even without expansion

It is useful to distinguish “exactly two independent cycles” (cycle rank 2 for the incidence graph of U) from “at least two cycles.” Diameter O(log n) bounds neither the size of a region nor its cycle rank. On an expander, a macroscopic region can itself have logarithmic diameter.

Fix a closed region U with exterior values already given. Write β(U)=|E_inc|−|V_inc|+c for the cycle rank of its incidence graph, where c is the number of components. For D⊆I(U), its incidence subgraph J_D consists of the d=|D| variables, all |N(D)| incident rows, and exactly 4d edges. If D is nonempty, its cycle rank is

    β(J_D)=3d−|N(D)|+c_D ≤ β(U).

The inequality follows because J_D is a subgraph: its cycle space embeds in that of the graph.

**Lemma 3.** If β(U)≤2, every nonempty D contains a variable determinable by a row meeting D exactly once; peeling terminates, in fact in O(log(n+1)) parallel rounds, without using (E).

Proof. For d=1, all four rows of the sole variable determine it. For d≥2, c_D≥1 gives |N(D)|≥3d−1. By double counting, |∂₁D|≥2|N(D)|−4d≥2d−2≥d. At least d/4 variables are determinable. Repeating gives geometric shrinkage by a factor of (3/4). ∎

Another way to see this: if D is a stopping set, 4d≥2|N(D)|, so β(J_D)≥d+c_D. A region with two cycles cannot contain a stopping set of at least two variables, and a singleton is never a stopping set. Thus the region has no internal degree of freedom with the boundary fixed. The lemma holds even on a constructed simple host, provided the interior variables do have degree four in U and the other letters are fixed.

**Corollary 4 (few cycles).** With arbitrary β(U)=q and fixed exterior, the existence of a witness in U can be decided by a circuit of size O(60^q poly(n+m)) and depth O(log(n+m)+q). Choose a spanning tree in each component of the incidence graph of U. For each of the q nonforest edges, choose its variable endpoint; it is interior, since boundary variables have degree one and no nonforest edge meets a degree-one vertex. Pin (enumerate) the values of the at most q variables so chosen. After their removal from the incidence graph, every remaining subgraph is a forest, since all nonforest edges have been removed. For each residual set D of unknown variables, J_D is then a forest, β(J_D)=0, and |N(D)|=3d+c_D. Peeling shrinks the remaining set geometrically (at least d/2 variables are determinable per round). Check each candidate and combine the 60^q branches with a balanced OR. The peeling schedule is fixed independently of the pinned values. All witnesses can also be listed, removing duplicates if necessary. For q=O(log n), this is still in nonuniform NC¹. This corollary supplies neither a list of exterior configurations nor a rigid background for large regions.

## 4. Holonomy and copying: exactly what the filter proves

### 4.1. The 21 maximal subgroups

A5 has the 21 maximal subgroups listed in §1.13: the five normalizers of the V4 subgroups, the ten normalizers of the C3 subgroups, and the six normalizers of the C5 subgroups (types A4, S3, D5). Each is solvable; every proper subgroup lies in one of them. For the filter in review 10, with support D and exceptions T fixed, let K_C≤A5 be the group generated by the holonomies of the fundamental cycles of a component C of the transport graph. Consistent Sylow labels exist exactly when

    ∀C, ∃P Sylow in A5 : K_C⊆N_G(P)
    ⇔ ∀C, K_C is proper
    ⇔ ∀C, K_C is solvable.

This corollary of the transport criterion is exact. A single independent cycle generates a cyclic, hence proper, holonomy group; two cycles can generate A5, but their presence alone does not force this. The equivalence concerns the **labels** of locally commuting corrections. It does not assert the existence of nonzero corrections with the required sums and products. Even when labels exist, Gaussian elimination does not in general resolve how to assemble the supports or satisfy the nonvanishing conditions. E_H concerns witnesses contained entirely in a single proper subgroup of G. This is distinct from solvability of a holonomy group on a given support. Transferring the E_H algorithm to this problem requires a separate argument.

### 4.2. Nonsolvability does not give a copy gate for transport by conjugation

If the proposed copy mechanism transports a free letter x along edges by conjugation, each cycle imposes x=Ad(h)(x), with h its holonomy based at the root. Thus the allowed values of x form C_G(K_C). When two holonomies generate A5, C_G(K_C)=Z(A5)={e}. They eliminate every nontrivial choice of this letter instead of providing a copy gate. Likewise, in the Sylow filter, K_C=A5 rules out every label for commuting corrections.

This observation applies only to transport by conjugation or to the labels of review 10. General equations relating letters can induce transformations of the form x↦L x^{±1} R, or even relations among more than two free letters. Identifying their holonomies with those of the filter requires proof. Nonsolvability of the group generated by holonomies is therefore insufficient on its own as a condition for copying free letters.

### 4.3. A cycle can copy in an open gadget

Here is an elementary example outside the setting of a closed 4-regular region: four port variables x_0,...,x_3, four distinct auxiliaries already fixed to e, and the four triples (x_i,x_{i+1 mod 4},c_i) with target e. The incidence graph has exactly one independent cycle. Its solutions are x_0=x_2=g, x_1=x_3=g^(-1), for every g∈G. Thus the copy x_2=x_0 is exact and admits all 60 values. The variables x_i have only two of their rows in this gadget: the example makes no claim to fit the repository's rigid background without satisfying the other rows.

We must therefore distinguish (i) copying a value determined by the input bits; (ii) imposing a bijective relation between two ports left free by the region, without guaranteeing extension to the rest of H; (iii) creating an internal degree of freedom for witnesses with fixed right-hand sides and exterior. Case (i) is compatible with Theorem 1, (ii) can already occur with one cycle, and (iii) is excluded in a small closed region. The requested lemma, if it requires free ports of type (iii) and conjugation holonomies generating A5, is therefore impossible under these assumptions. If “copy” means only (i), the preceding arguments leave it possible; what they exclude is the proposed complexity gain on the sublinear rigid background.

## 5. Minimum size of a region admitting a genuine choice of history

Suppose the exterior is fixed and there are two distinct witnesses for the same complete public word. Their disagreement set D lies in I(U). Any row meeting D exactly once would necessarily change its product, so D is a stopping set. The same property characterizes every nonempty residual set at the end of peeling.

On good hosts satisfying the conservative bound of §1.13, there is no nonempty stopping set of size ≤0.45n. Such a D must therefore satisfy |D|>0.45n. Since the 4|D| incidences of D lie in U, we have

    |U|≥4|D|/3 > 0.45m.

Thus genuine nondeterminism **with fixed boundary** on these hosts requires a region covering more than 45% of the constraints. This conclusion is conditional on the repository's stopping-set bound; it uses no random model for holonomies. Even without this stronger bound, expansion (E) already yields a region of size linear in n. Two distinct witnesses are not necessary for every SAT reduction; this bound excludes gadgets that genuinely need multiple completions for fixed right-hand sides and boundary. It is not a bound for all possible reductions.

## 6. Scope and next target

- On random hosts, the R background of §3.3‴ neutralizes sublinear closed regions, whether trees or cyclic, in the precise sense of Corollary 2. The proof uses contraction in the number of undetermined variables, independently of the number of cycles.
- For exactly two independent cycles, Lemma 3 even removes the need for expansion once the exterior is given. A conjugation holonomy group equal to A5 eliminates free ports instead of copying them.
- A SAT reduction on random hosts might use a macroscopic region and a different background, or genuinely free, correlated boundary variables. The result leaves these possibilities open. The first precise constructive question is to obtain a macroscopic closed region with a nonempty peeling core and usable control of the rest, without the background already forcing every core variable; alternatively, construct a different background whose boundaries encode genuine choices. One must then prove the gadgets and the desired uniform or nonuniform projection. Local fan-out alone is insufficient for this program.
- NP-hardness under projections on random hosts, if proved with polynomial blowup and the correct quantifiers, would give an implication from NP not contained in P/poly to an image lower bound on this family; the other implication follows from image membership being in NP. It would not prove the separation itself or automatically transfer average-case guarantees on planted witnesses to the adversarial outputs of the reduction.

Status: new deterministic proofs on paper, conditional on the explicitly cited host properties from the repository; no new Lean compilation, simulation, or GitHub change. The conjecture of NP-hardness on random hosts and P versus NP remain open. No claim of novelty relative to the literature is intended for the main result.

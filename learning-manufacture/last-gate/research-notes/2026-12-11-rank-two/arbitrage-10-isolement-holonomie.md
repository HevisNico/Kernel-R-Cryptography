# Kernel-R — review of increment 10: isolation, holonomy, and the domain of repair

11 December 2026. Follow-up to the review forwarded by Nicolas. This text maintains the distinction between proved facts, checks, and conjectures. It supplements increments [09](Kernel-R-increment-09-commutateur-conflit-unique.md) and [10](Kernel-R-increment-10-reparation-sylow.md). No resolution of P versus NP.

## 1. Isolation at radius three — corrected proof

Source: [HOST-MAP, §§1.13, 3.7–3.8, merged PR #56](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md). Fix a simple 3-uniform, 4-regular host such that

    |N(D)| >= (11/4)|D| for |D| <= κn.

By double counting, |∂₁D| >= 2|N(D)| - 4|D| >= (3/2)|D|. The product necessarily changes on every row that meets exactly one modified variable, since the group operation is Latin.

**Deterministic lemma.** Suppose κn >= 2. For all W,Z, if 0 < d_H(F_H(W),F_H(Z)) <= 3, then d_H(W,Z) > κn.

Proof. If d=|D|=1, exactly four rows change. If d=2, |N(D)| is an integer at least 6, so |∂₁D| >= 2·6 - 8 = 4. If 3 <= d <= κn, then |∂₁D| >= 3d/2 >= 9/2 > 3. The three cases rule out small distance. ∎

Correction to the initial formulation: two letters can share two rows even on a simple host satisfying expansion, and there is no need to claim that six rows change. Four suffice. In particular, repairing a single row requires a global change for every original witness W, independently of the planted distribution.

**Planted corollary.** Assume in addition the hypotheses of the robust rigidity theorem of §3.8, and αm >= 3. On a good host, for W in the set G_H of mass at least 1-exp(-γn/2), every Z such that t=d_H(F_H(W),F_H(Z)) <= 3 satisfies

    d_H(W,Z) <= 2t/3 <= 2.

This is the **unpunctured** version of rigidity, stronger here than d<=2t. By the deterministic lemma, t cannot be 1, 2, or 3. For t=0, rigidity forces Z=W. Thus, on G_H,

    B_H(F_H(W),3) ∩ Im F_H = {F_H(W)}.

This is a deduction on paper from the reviewed rigidity result in #56. It is not a new proof of the counting argument for random hosts. The result is asymptotic: κ <= κ₀ ≈ 5·10⁻¹⁰ in the expansion used, α=κ³/100, γ=κ²/100; retain the explicit requirement αm>=3. In particular, it does not warrant a practical guarantee at small sizes.

**Scope.** For a typical planted W, every genuine modification of one, two, or three rows is a NO instance. The algorithm of increment 10 therefore does not achieve planted inversion by means of valid neighbors. Its nontrivial domain consists of atypical original witnesses on good hosts, and of constructed hosts; average-case rigidity does not settle these adversarial inputs. For example, the all-identity word has the 21 constant witnesses of order dividing three (and may have others).

## 2. Review of the Sylow lifts

The local facts noted by Nicolas are correct:

- The exact relative equation is F_H(hW)_j F_H(W)_j⁻¹ = h_a Ad(W_a)(h_b) Ad(W_aW_b)(h_c).
- The centralizers of nonidentity elements of A5 are V4, C3, and C5, precisely the unique corresponding Sylow subgroups containing those elements. Their counts are 5, 10, and 6, giving dimensions 10 over F2, 10 over F3, and 6 over F5.
- The order-two module identifies with the module of the five nilpotent directions of increment 05: each Sylow 2-subgroup is the additive group of a line of nilpotent matrices over F4. Conjugation by SL2(F4) permutes these lines by F4-linear isomorphisms. This is F4^5 viewed as the space F2^10, not an identification of fields.
- For three transported factors, all three sums vanish if and only if their product is e and they commute pairwise. The condition of at most one active Sylow summand per vertex remains essential.

Filtering by support is a constraint on 21 labels, not just linear elimination. The two colors of increments 07–09 give an obstruction to such elimination on the constructed families of high nullity. NP-completeness of the subproblem with prescribed support must not be stated as NP-completeness for an unrestricted repair solver without checking a separate reduction. The new single-port reduction on simple 4-regular hosts, proposed by Nicolas via the commutator, still requires separate review (full details were not supplied).

**Check on the uniform nullity theorem.** For W=e^n, L₃(W) is ten copies of the incidence matrix M over F3. Every constant x_v=c, with c in V₃, satisfies L₃(W)x=3c=0. Thus dim ker L₃(e^n)>=10 and necessarily K₃>=10. On hosts where ker_F3 M is exactly the space of constants (§1.13), this nullity is exactly 10. The constant vectors encoding elements of order 3 give the group twists; the other constant vectors are still linear solutions but need not pass the support filter. The uniform bound of increment 10 is not a zero-nullity bound.

## 3. Holonomy: exact condition for fixed support and exceptions

Nicolas proposes examining whether every nontrivial repair requires b=Θ(n) noncommuting visible rows, excluding original witnesses with degenerate holonomy. The deterministic part of this idea is as follows.

Fix W, a nonempty support D for the corrections, and a set T of visible rows allowed to be noncommuting. Omit T and the modified port j*. Among the remaining rows, a row that meets D exactly once makes the support impossible. For each row meeting D at least twice, the nonidentity transported factors must belong to the same Sylow subgroup. For vertex v in row j, let p_{j,v} denote the prefix of W before v (e, W_a, W_aW_b according to position). If P_v denotes the Sylow subgroup of the correction at v, the exact relation on the labels is

    Ad(p_{j,v})(P_v) = Ad(p_{j,w})(P_w),
    P_w = Ad(p_{j,w}⁻¹ p_{j,v})(P_v).

Construct a multigraph on D by joining the active variables of each retained row in a star (two edges if three variables are active). Edge v→w carries the transport g=p_{j,w}⁻¹ p_{j,v}, and the reverse edge carries g⁻¹. A path transports the Sylow subgroup by conjugation by the ordered product of the transports.

In each component, choose a root v₀ and a spanning tree. The labels of all vertices are determined by P_{v₀}. Each nontree edge requires P_{v₀} to be normalized by the holonomy of the corresponding fundamental cycle. Consequently, consistent labels exist if and only if in each component there is a Sylow subgroup P among the 21 that is normalized by all the fundamental cycle holonomies.

Proof: necessity follows by transport around cycles. For sufficiency at the level of labels, transport P along the tree paths; normalization on each fundamental cycle guarantees precisely the remaining edge conditions. This does not yet guarantee nonzero corrections whose sums vanish, or the prescribed product on T and j*. The coefficients and the product checks are still required.

For fixed D,T, the label filter can be computed in O(n+m) group operations: traverse the tree and test the 21 Sylow subgroups against the holonomies. It can also return the list of Sylow choices at the root of each component. This does not give a polynomial search over unknown D,T.

The normalizers have types A4, S3, D5, respectively, and indices 5, 10, 6. **Do not multiply the indices over cycles without a proof of the joint distribution of the holonomies.** The cycles share letters of W, and the support D and set T may depend on W and the new witness. Moreover, conditioning a uniform W on the existence of a repair at radius 1–3 selects precisely a rare event (see §1). Independence of the letters of W cannot be invoked after this conditioning. For W=e^n, all transports are the identity, and this label filter incurs no loss per cycle.

## 4. An exact parameter for noncommutation

For a repair Z=hW, encode x_p=E_p(h). Define the grouped syndrome S={j : there exists p with (L_p(W)x_p)_j≠0}. On a visible row, the product is e; the local lemma therefore says that j∈S if and only if the row is noncommuting. On the genuinely modified port, j*∈S because vanishing sums in all three modules would imply product e. Thus

    b = |S|-1.

The next goal can be stated in terms of syndrome weights of exact repairs, but the actual products on the rows of S must still be enforced. This identity alone is not a syndrome search algorithm.

## 5. Open questions and status

- **Established on paper under the expansion and rigidity of #56:** isolation at radius 3 for typical W; global distance for every repair of at most three rows, even for adversarial W.
- **Established locally:** transports, classification of the Sylow subgroups, lifts, and the holonomy condition for fixed support and exceptions; K₃>=10.
- **Awaiting review:** the uniform nullity count of increment 10, its general realization, and the single-port repair gadget announced by Nicolas. The finite checks are archived in the script for increment 10 and were not reproduced in full in this commit.
- **Open:** formulate a holonomy law appropriate for atypical repairable W and prove or refute a linear lower bound on b for a precisely quantified class. The typical absence of repairs does not prove such a conditional bound. If b and the nullities are bounded, the algorithm of increment 10 is complete for this class; if b is linear, its cost bound does not become a bound for all algorithms.

The universal constructive goal (repair a port whenever a solution exists) remains open. Nothing here proves P=NP, P≠NP, or NP⊄P/poly.

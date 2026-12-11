# Kernel-R — increment 08: repairing four conflicts, quotienting out nullities, and witness repair

11 December 2026. **Note for review; no resolution of P versus NP.** This increment continues §§3–5 of increment 07. It also addresses the pigeonhole countertest communicated by Nicolas: an exponential lower bound for his conflict-based solver is not a lower bound for every algorithm. The proof of the countertest and the solver code were not supplied this time, so I have not independently rechecked them. The three results below are deterministic, with proofs on paper. The accompanying standalone checker was run for the checks in §§1–3. No GitHub changes or Lean build.

## 0. Results and distinction between the problems

- Given two separately solvable binary affine spaces and a supplied pair of solutions whose supports meet **at a single index**, finding whether a pair with disjoint supports exists remains NP-complete. In the realization of increment 07 on a simple 4-regular host, one can supply a matrix certificate of rank exactly two with **four non-nilpotent correction blocks**, all other blocks nilpotent. Deciding whether there is a good certificate with the identity diagonal remains NP-complete. This statement concerns the prescribed diagonal, not inversion without this restriction.
- Nullities due to identical columns can be quotiented out exactly. The enumeration algorithm can be parameterized by the dimension of the projection of one color onto just the indices where exclusion is still needed, instead of its full nullity. This explains why the padding pairs of increment 07 contribute no intrinsic difficulty.
- Using the explicit clause-presence reduction in `HOST-MAP.md`, §1.12, the question **without a diagonal restriction** is also NP-complete, even when a group word is supplied that violates at most one equation on the unregularized host, or four on the simple 4-regular host. This last proof follows from the repository's reduction (I have not reassessed the clause-presence gadgets themselves). It is consistent with the rigidity and repair results for R, whose assumptions of proximity to a genuine witness or of expansion and a planted distribution are essential.

These statements prove neither P=NP nor P≠NP. In particular, “NP-complete with a single initial conflict” does not yield a time lower bound for all algorithms without resolving P versus NP.

## 1. Boolean switch: a single known false clause

Let φ be a 3-CNF formula, each clause using three distinct variables. Create a new variable s, and for each clause (l₁ ∨ l₂ ∨ l₃) create a fresh variable t_i. Replace the clause with

    (¬s ∨ l₁ ∨ t_i) ∧ (¬t_i ∨ l₂ ∨ l₃).                 (1)

Add the condition s=1. To retain exactly three distinct variables per clause, take two fresh variables p,q and add the four clauses

    (s ∨ p ∨ q), (s ∨ p ∨ ¬q),
    (s ∨ ¬p ∨ q), (s ∨ ¬p ∨ ¬q).                        (2)

Their conjunction is equivalent to s=1. Call the new formula ψ.

If s=1, the existence of t_i satisfying (1) is equivalent to l₁∨l₂∨l₃: if l₁ is true, choose t_i=0; otherwise t_i=1 is required, and l₂ or l₃ must be true. Thus ψ is satisfiable if and only if φ is. All clauses of ψ have size three with three distinct variables. The construction is uniform and linear in the size of φ.

Yet the assignment x⁰ setting **all** variables to 0 satisfies every clause in (1), thanks to ¬s and ¬t_i. It satisfies exactly three of the four clauses in (2). The only false clause is (s∨p∨q). This clause and assignment are known without solving φ.

## 2. Two disjoint supports: NP-completeness with one initial conflict

Recall the gadgets of increment 07, §§0 and 3, with R=E₁₂ and B=E₂₁, binary coefficients, and corrections C_v=r_v R+b_v B. The targets are I, I+R, I+B. A row with target I imposes zero sum on the three corrections; a row with target I+R (respectively I+B) requires all three corrections to lie on that axis, with sum R (respectively B). The solutions of this relaxation have trace zero and yield the fifteen matrix identities by substitution of A_v=I+C_v, B_v=C_v. Good solutions also require det(C_v)=r_v b_v=0 at every vertex. The link with the lists and ROUND is given in increment 05, §§2–4 and increment 07, §0. All the identities are also checked directly on the examples in the script.

Recall that a vertex o is forced to zero by two rows, one red (o,r,s), the other blue (o,t,u), with fresh auxiliaries. Neither red nor blue is possible at o because the two axes intersect only at zero. Take r=R,s=0,t=B,u=0. For every Boolean variable x, a red row (p_x,q_x,o) imposes p_x+q_x=R. The coefficients of p_x,q_x are then (1-x,x). For each clause l₁,l₂,l₃, a blue row (b₁,b₂,b₃) imposes sum B, and three rows with target I impose h_i=r_{l_i}+b_i. The vertex r_{l_i} is p_x for a positive literal and q_x for a negative literal. The support constraint ≤1 on h_i forbids selecting a false literal. Everything is binary; if necessary, one passes from F₄ by projecting the axis coordinates as in increment 07, §1. The projection preserves the exclusion condition and the binary right-hand sides.

Apply this to ψ. To construct the supplied corrections, take the assignment x⁰ from §1. In each satisfied clause, select a single true literal; in the only false clause, select any literal. Set its choice b_i to B and the other two to zero, and obtain h_i by summation. All linear equations are satisfied. Exactly one vertex h_i, that of the literal selected in the false clause, has correction R+B; all the others have correction 0,R or B. Thus the two binary affine systems are supplied with solutions r₀,b₀ whose supports meet at exactly one index. This witness for the relaxation is computable in polynomial time.

**Theorem 1.** Given two binary affine systems and a pair of solutions with exactly one conflict, deciding whether there is a pair of solutions with disjoint supports is NP-complete.

Proof. By the gadget of increment 07, the preceding reduction yields a disjoint pair if and only if ψ, and hence φ, is satisfiable. Binary solutions are NP certificates. The stated property of the supplied pair can be checked in polynomial time. ∎

Thus an algorithm with complexity f(c)poly(n), where c is the number of conflicts in the initial pair, does not by itself settle the problem: if such an algorithm were correct on all inputs, it would be polynomial for c=1 and would give P=NP. This is an implication, not a proof that such an algorithm is impossible.

### 2.1. Regularization without introducing new padding conflicts

Occurrence splitting from increment 07 §3.3 copies the corrections and forces equality using fresh zeros. The only mixed vertex h_i appears in just one row, so this step does not duplicate it. After splitting, the host J is simple, has maximum degree three, and still has exactly one conflict in its supplied correction.

Make four copies of J. For each vertex v and each missing degree slot, take two fresh vertices p,q and the four rows (v^(k),p,q), k=1,...,4, with target I. This is the regularization already proved in increment 07. For the supplied relaxation, this time choose

    C_p = r_v R,   C_q = b_v B.

Their sum is C_v, and they are both nilpotent, even when C_v=R+B. Thus only the four copies of vertex h_i are mixed. A good solution of J extends in exactly the same way, and a good solution of the regularized host restricts to J. The final host is simple and 4-regular: each copy of v receives its missing number of rows, p,q have degree four, the four triples of a pair have distinct supports, and the new pairs are fresh. This step is linear in the size of J.

The supplied matrix is

    d=(1,I,...,I),  b=(0,C₁,...,C_n),
    X₀=ddᵀ+dbᵀ+bdᵀ=(d+b)(d+b)ᵀ+bbᵀ.

It has diagonal d_i² and rank exactly two: b≠0 because of the rows with red or blue target; d,b are independent, and the 2×2 form [[1,1],[1,0]] in this factorization is invertible. The relaxation equations imply all fifteen local identities. At a mixed vertex, C_v=R+B is invertible and tr(C_v)=0, so det(I+tC_v)=1+t²; over F₄ the group list contains only the diagonal I. The other blocks are nilpotent.

**Corollary 2.** On the simple, 4-regular A₅ hosts constructed in this reduction, deciding whether the identity diagonal admits a good rank-two certificate remains NP-complete when the input includes a feasible certificate of rank exactly two in which only four correction blocks are non-nilpotent. Here “good” and “rank two” have the meanings from increments 05 and 07; a nilpotent solution cannot vanish everywhere because of the nontrivial targets. This corollary does not assert that the group instance without the diagonal restriction is a NO instance when φ is unsatisfiable.

Furthermore, replacing the four singular letters I+C_v by I and keeping I+C_v elsewhere yields a word U⁰∈A₅^n that violates at most 16 equations. Indeed, on any row disjoint from the four mixed vertices, the corrections are nilpotent. If three corrections in {0,R,B} sum to zero, the nonzero ones must lie on a common axis (the red or blue axis occurs an even number of times); a row with an involutory target already imposes the axis. The cross products vanish there, and the product equals the target. Only the four stars, of four rows each, can be violated. With the chosen padding, the four mixed vertices have disjoint stars and all 16 rows are indeed violated (also checked by the script). Caution: this last fact does not by itself give a reduction to unrestricted inversion. That question is treated separately in §4.

## 3. Exact quotient of the artificial degrees of freedom

Consider now the general affine systems M_R r=u, M_B b=v, over the same field K (F₂ suffices here), with the condition r_i b_i=0. Let a_i be column i of M_R and c_i column i of M_B. Group indices into classes C according to equality of the pair (a_i,c_i).

**Theorem 3.** Introduce two sums per class, R_C=Σ_{i∈C}r_i and B_C=Σ_{i∈C}b_i. The problem is equivalent to

    Σ_C a_C R_C=u,      Σ_C c_C B_C=v,
    R_C B_C=0 only for classes of size one.               (3)

Proof. An initial solution gives (3) by summation. Conversely, a singleton class receives R_C,B_C directly; they have disjoint supports. If |C|≥2, assign R_C to one index of the class for red, B_C to a different index for blue, and set all other coordinates to zero. This works for any sums and preserves both systems exactly, without conflicts. ∎

It is crucial to group by **both** columns, including all restriction rows (for example the zeros imposed by rows of the other color). Grouping by incidence alone is invalid if the additional constraints distinguish the indices.

Let I be the set of singleton classes. Use Gaussian elimination to eliminate the free variables of the non-singleton classes, separately in each color. Write P_R,P_B for the affine projections onto I of the two solution spaces in (3). If either space is empty, reject. Otherwise the projections and their dimensions e_R,e_B can be computed in polynomial time from a particular solution and a kernel basis by projecting the basis and performing elimination. One can also discard from I any coordinate that vanishes identically in one of the two projections, and then project again: exclusion holds automatically at such coordinates for every lift.

The exact algorithm enumerates the smaller projection and, for each point, tests by Gaussian elimination whether the other projection contains a point that vanishes on its support in I. Preimages of the two points are computed separately by Gaussian elimination, and then the procedure in the proof lifts the non-singleton classes. The cost is

    |K|^{min(e_R,e_B)} poly(input size),

instead of |K|^{min(k_R,k_B)} poly(size) for the original nullities. For binary systems the exponential factor is 2^{min(e_R,e_B)}. There is no guarantee that the projected dimensions are logarithmic on every instance of the NP-complete reduction.

### 3.1. Application to the padding pairs p,q

In the regularization of increment 07 (and §2.1), p,q have exactly the same columns in both systems, including the restrictions: they meet only rows with target I, and they meet them together. Thus both sums are free. Eliminating the sums of this pair leaves only the equality of the values of v in the four copies, for each color. After identifying the copies, the equations and exclusions are exactly those of J. The padding can be removed without any branching, even though its pairs account for the per-color nullity bound ≥n/6 of increment 07. Occurrence equality can then also be used to return to the initial gadgets.

This observation prevents confusion between “many free variables” and “many interactions that require a choice.” It does not remove the choice of literals in the original SAT gadgets. In particular, it neither refutes nor proves the bound for the conflict-based solver on the pigeonhole instances: that bound concerns a specific algorithm whose full code was not supplied this time.

## 4. A separate link to witness inversion without a diagonal restriction

Section 2 addresses only the existence of a good certificate with the prescribed diagonal. To make the repair obstruction apply to **membership in the image of the host map itself**, a different reduction is needed. One can use the repository's clause-presence gadgets exactly as given:

`HOST-MAP.md` §1.12, “On designed hosts the target is NP-complete”, version from PR #56 at commit `2051f2c6f07222ee51dbccf230c157b6daad3d4d`: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/2051f2c6f07222ee51dbccf230c157b6daad3d4d/learning-manufacture/last-gate/HOST-MAP.md#112-designed-hosts-magnification-locality

We use its explicit properties: a uniform simple host H_N for N variables; Boolean variables e,a; one constant-size gadget per potential clause with a single right-hand side switched between clause absent/present; and an extension of each satisfying Boolean assignment to a group witness. These gadgets and the link are described in the repository and partly in Lean (`ClauseGadget`, `DesignedGadgets`). I take their properties as hypotheses established by those proofs, without reassessing them here.

Construct ψ from §1, and ψ⁻ by deleting the only clause false under x⁰. The known assignment x⁰ satisfies ψ⁻. Construct the word Y⁻ of the reduction and its witness Z⁻. The latter is computable in polynomial time without a SAT oracle: fix the Boolean letters to the values of x⁰ and search for extensions of the constant-size gadgets, separately on their fresh auxiliaries; the constants and domains also extend locally. The presence constraints are thereby satisfied. The two words Y⁻ and Y⁺ (the latter encodes ψ) differ in exactly one right-hand side. Consequently

    d_H(F_H(Z⁻),Y⁺)=1,
    Y⁺∈Im F_H ⇔ ψ is satisfiable ⇔ φ is satisfiable.

The input contains the host H, the word Y⁺, and the approximate witness Z⁻. It is constructed uniformly in polynomial time. The NO case has no group witness, even if an arbitrary diagonal is allowed or the matrix relaxation is dropped entirely.

### 4.1. Degree four for group equations, independently of the linearized corrections

Regularization must be checked for **group products**; the additive equalities of §2.1 cannot simply be reused without justification. Start from a simple host of triples on distinct variables. For each vertex v, replace its occurrences by distinct copies v_i. Between two successive copies, impose equality using two rows (v_i,p_i,q_i) and (v_{i+1},p_i,q_i), both with target e, with fresh p_i,q_i. They force v_i=v_{i+1} by cancellation, and any common value extends with p_i=v_i^{-1}, q_i=e. The occurrence vertices have degree ≤3 and the two auxiliaries degree 2. The supports are distinct. Extending an exact or approximate group witness by this procedure preserves the number of violations on the original rows and introduces none on the new equalities. This construction is uniform and linear in the number of occurrences.

Make four copies of this host of degree ≤3 and fill each missing slot with the four rows (v^(k),p,q) with target e, k=1,...,4, and fresh p,q. As before, the host is simple and 4-regular. Every solution restricts to one of the copies, and an original solution extends by giving the four copies the same letters and setting p=v^{-1},q=e. Likewise extend Z⁻ to the four copies. The four outputs corresponding to the single changed row Y⁻→Y⁺ are the only violations; the new equalities and padding rows are satisfied exactly. The four copies of this row have distinct supports. The approximate certificate property and satisfiability are preserved, and the size remains polynomial. This proof assumes neither the identity diagonal nor a matrix certificate.

**Theorem 4 (given gadgets §1.12).** The following problem is NP-complete, even on constructed simple 3-uniform 4-regular A₅ hosts: given H,Y and an assignment W∈A₅^n with d_H(F_H(W),Y)≤4, decide whether Y belongs to Im F_H. Without regularity, the reduction has distance exactly one. The promise on W is verifiable in polynomial time, so one can define an ordinary language rejecting inputs that violate it. NP membership: an exact assignment is a certificate of size O(n), checkable in polynomial time in the size of H,Y. The reduction above proves hardness. ∎

**Corollary.** A uniform algorithm that finds a genuine witness on *all* satisfiable inputs of this class (H,Y,W) in polynomial time, even if it is not required to answer correctly on NO inputs, would imply P=NP. Indeed, one can stop it after the polynomial bound claimed for YES inputs and check any returned witness. On NO inputs, no witness is valid. Conversely, P=NP allows reconstruction by self-reduction, fixing the letters one by one. This equivalence gives an exact target for the universal repair question, but does not resolve it.

### 4.2. Why this is consistent with robust rigidity

An assignment violating four rows of a constructed host may be very far from any genuine witness. The switch s=0→s=1 is designed precisely to couple this global change to a single presence output. Moreover, the occurrence-splitting and padding constructions contain pairs and small stopping sets; they do not satisfy the 11/4 expansion assumptions of our robust rigidity theorem. The latter also concerns a large fraction of planted witnesses, rather than every adversarial word. Thus the repair mechanism for R on good hosts does not provide a universal repair algorithm in the regime of Theorem 4.

## 5. Checks performed

The standalone program `Kernel-R-increment-08-repair-check.py` was run. It contains the Boolean switch, the red/blue gadgets, occurrence splitting and colored padding, and checks the local matrix relations exactly over F₂⊂F₄. It tests the 256 subsets of the eight signed clauses on three distinct variables. For each formula, satisfiability of ψ is checked by Boolean enumeration (with no claim to an efficient general algorithm), and then the supplied certificate is checked on the regularized host; for SAT cases, an extension of a witness is also checked. The NO case after regularization is justified by the restriction proof, not by enumerating all corrections on the final host. Local checks are cached for identical local configurations. The script also compares the disjoint-support problem and its quotient by enumeration on 1,200 small random systems (seed 20261211).

Actual output:

```
256 switch formulas: 255 SAT, 1 UNSAT; all agree with original SAT.
All supplied certificates: 1 conflict before and after splitting, 4 after regularization.
1804288 regularized triples checked on supplied certificates; max n=8550.
Approximate group witnesses: violations histogram {16: 256}.
All SAT witnesses checked, including all 15 local identities.
1200 random small affine-system quotient equivalences checked by enumeration.
```

The proof in §4 using the clause-presence gadgets of section 1.12 is on paper. It is separate from the computational check of the identity-diagonal gadget; the script does not test the full `ClauseGadget` construction. No new Lean audit is claimed.

## 6. Conclusion: comparing the two approaches

The pigeonhole countertest communicated by Nicolas rules out one particular search strategy if validated. Our results rule out another generic justification: “it suffices to start with very few conflicts/violations” does not make the problem easy without an additional theorem about the host or the structure of the systems. Conversely, large nullities artificially created by pairs can be quotiented out exactly, so they should not be counted as choices the search necessarily has to make.

The remaining universal question can be stated very directly as repairing a group assignment that violates at most four equations on the constructed hosts of §4. Approximate inversion on random hosts remains a separate question: our rigidity, small-nullity and propagation properties yield algorithms within their domains of validity, but do not yet provide an algorithm that produces the required seeds or diagonals from Y. We have neither a proof of a lower bound for every polynomial-time algorithm nor a universal polynomial-time algorithm. No claim of originality in the literature.

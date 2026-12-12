# Kernel R — Propagating permutations from the image of one of five points

Paper note, 11 December 2026. **An algorithmic result, not a circuit lower bound.** We reverse the direction of the attack to examine the structure of the inverter for the A5 host. The finite computation is reproducible with `A5-point-propagation-check.py`, run with exact fractions and upward rational rounding. We make no claim of bibliographic novelty.

## 1. Statement

Let G=A5, viewed as the even permutations of five points. H is a simple, ordered, 3-uniform, 4-regular host. We use two properties already considered in the repository's HOST-MAP.md (section 1.7 and the local property of random hosts):

1. All but o(n) variables have a tree incidence neighborhood out to distance 8 (four constraint layers).
2. There is no nonempty stopping set of size <=0.45n. A stopping set is a set of variables that no constraint meets exactly once.

Fix **any** witness z and let y=F_H(z). Independently for each variable v, erase its observation with probability 1/100; otherwise choose P_v uniformly in {1,...,5} and provide S_v=z_v(P_v). The erasures and the points are independent of the witness. A present observation leaves exactly 12 candidates out of 60. The algorithm below receives no other hidden information.

**Theorem.** For each fixed z, four rounds of local feasibility messages followed by peeling reconstruct z with probability >=1-exp(-c n) over the observations, for sufficiently large n and c>0 independent of z and n. Operations on the constant-size alphabets cost O(n) in the RAM model with adjacency lists and a peeling queue. The algorithm can therefore be simulated by a polynomial-size circuit (we do not claim a linear-size circuit for peeling).

The conclusion requires neither Proposition P nor near-uniqueness. The observations let the algorithm reconstruct a particular witness even when the public word has several witnesses.

## 2. Algorithm: domains and messages

Set D_v={g∈A5:g(P_v)=S_v} if the observation is present and D_v=A5 otherwise. Initialize each variable-to-constraint message to D_v. A constraint-to-variable message retains exactly those values for which the other two variable messages contain values satisfying the public product. A new variable-to-constraint message intersects the initial domain with the three messages from the other constraints. At a root variable, intersect the initial domain with all four constraint messages. One round consists of a constraint pass followed by a variable pass. The root domain after r rounds uses the variable-to-constraint messages after r-1 rounds.

By induction, all domains and messages contain the true letter. After four rounds, fix each letter whose domain is a singleton. While some constraint contains only one unknown, determine it by the Latin property. If the residual size is <=0.45n, hypothesis 2 forces the process to finish.

## 3. Exact recentering at the true letter

For the analysis (not for the computation), write each candidate as z'_v=z_v h_v. A present observation imposes h_v(P_v)=P_v. At constraint (a,b,c), the equation z'_a z'_b z'_c=z_a z_b z_c becomes

    ((z_b z_c)^(-1) h_a (z_b z_c)) (z_c^(-1) h_b z_c) h_c = 1.

The three residual unknowns are thus conjugated by constants depending on z. Fix z throughout the proof. Conjugation preserves the number of points moved. In a tree neighborhood, the incoming messages come from disjoint subtrees and depend on independent draws of points and erasures. This independence is conditional on fixed z: no random-witness assumption is used.

For g∈A5, let t(g) be the number of points moved. The types t=0,3,4,5 have respectively 1,20,15,24 elements. For an element of type t, the probability of admission by the initial domain is

    p_t = eps + (1-eps)(5-t)/5, eps=1/100.

This formula is uniform over all choices of z.

## 4. First pass: exact computation

For a point x, write A_x=Stab_G(x). If x=y, then A_x A_y=A_x. If x≠y, then A_x A_y is exactly the set of g such that g(y)≠x: A_y fixes y and A_x acts transitively on the four points other than x. Conversely, if g(y)≠x, choose a∈A_x such that a(y)=g(y), and then a^{-1}g∈A_y.

For a fixed element h moving t points, there are exactly 2t point pairs (x,y) for which h does not belong to A_x A_y: t equal pairs at a moved point and t distinct pairs x=h(y) at a moved point. The result is the same for h^{-1}. If either observation is erased, one domain is G and the product is G. Thus the first constraint message admits h with probability

    q_0(t)=1-(1-eps)^2*2t/25.

In particular, a variable-to-constraint message after the first round admits h with probability at most

    a_1(t)=p_t q_0(t)^3.

The three factors are independent on the tree conditional on z; the conjugations do not change the type of h.

## 5. Recurrence for subsequent rounds

If a_l(t) uniformly bounds the probability that a type-t element survives in a variable-to-constraint message, set

    q_l(t(h)) = min(1, sum_{g∈G} a_l(t(g)) a_l(t(g^{-1}h^{-1}))).
    a_{l+1}(t)=p_t q_l(t)^3.

Proof: cyclically permute the product equal to 1 to put the destination variable first. For each value g of the first child, the second child's value is forced; take the union over the 60 values of g. The two child messages are independent, and conjugation preserves their types. The root has four constraints instead of three. By linearity of expectation, the expected number of incorrect letters remaining at the root after l+1 rounds is at most

    R_{l+1}= sum_{t!=0} N_t p_t q_l(t)^4,

where N_3=20,N_4=15,N_5=24. In particular, the probability of a nonsingleton domain is <=R_{l+1}. The calculation takes a union for each constraint message; it does not assume independence among candidate values within a message.

Here are the convolution matrices C_t(u,v)=#{g:t(g)=u,t(g^{-1}h^{-1})=v} for h of type t, in the order (0,3,4,5):

    C_3 = [[0,1,0,0],[1,7,6,6],[0,6,3,6],[0,6,6,12]]
    C_4 = [[0,0,1,0],[0,8,4,8],[1,4,2,8],[0,8,8,8]]
    C_5 = [[0,0,0,1],[0,5,5,10],[0,5,5,5],[1,10,5,8]]

They are independent of the choice of h within its type: this also follows by conjugation in S5, which preserves A5. The entries of each matrix sum to 60.

For eps=0.01, the following upper bounds were computed by rounding each recurrence value upwards to 10^(-9):

| Messages after l rounds | a_l(3) | a_l(4) | a_l(5) | Bound R_{l+1} |
|---|---:|---:|---:|---:|
| 1 | .181605412 | .067256524 | .002247114 | 2.943685835 |
| 2 | .178918724 | .028263079 | .000339710 | 1.463289857 |
| 3 | .109373061 | .009368773 | .000101639 | .080857544 |
| 4 | .012712615 | .000387094 | .000003570 | .000004076 |

Bounds R>1 are uninformative as probabilities but valid as bounds on expected cardinalities. The program checks the matrices for each of the 60 elements, verifies q_0 without erasure by enumeration, and certifies R_4<81/1000 using rationals. Thus after four rounds a root with a tree neighborhood is determined with probability >0.919.

## 6. Concentration and peeling

For fixed z, let U count the variables still undetermined after four rounds. The procedure is sound even on neighborhoods that are not trees, but we assign them failure probability 1. Thus E U <=.081n+o(n). Changing one draw (erasure,point) affects only roots at primal distance at most four, since their domain is a local function of four layers. The primal degree is at most eight. Hence the number of affected roots is <=D=1+8+8²+8³+8⁴, a constant. The n draws are independent. By bounded differences,

    Pr[U>0.45n] <= exp(-2(0.45n-E U)^2/(n D²)) <= exp(-c n).

For example, E U<=0.1n for sufficiently large n, giving c=2*.35²/D². This bound is uniform in fixed z. Singleton domains are always exact; the peeling residue is a stopping set contained in the <=0.45n unknowns. Hypothesis 2 rules out a nonempty residue. This proves the theorem.

## 7. Algorithmic consequence: enumerating five values instead of 60

We now receive no observations S_v and instead choose the mask and points ourselves. For each possible set of answers to these queries (five values per query), run the algorithm and verify its proposed witness. A good branch, the one with the true answers, succeeds with probability 1-exp(-c n) for each fixed witness. By Chernoff, the number of queries is <=.995n except with probability exp(-c' n). Discard masks that are too large.

For each H satisfying the two hypotheses, one can fix L independently sampled masks (including the points), where L is a sufficiently large constant that L min(c,c')>ln 60 after absorbing constant factors. A union bound over the 60^n witnesses guarantees the existence of such a collection for which **every witness** is reconstructed in at least one branch. This is a nonuniform fixing argument; it provides no polynomial-time algorithm for finding the collection. The randomized version is uniform given H.

Cost: O(poly(n) * 5^(.995n)) for the nonuniform version, with exact verification on all public words. No witness is accepted on an infeasible word. Collecting all verified assignments even enumerates the fiber. On these hosts the bound improves on the full-letter enumeration cost in section 1.8 of HOST-MAP, but remains exponential. It implies no polynomial-time speedup or separation of classes.

## 8. Connection to the A5 attack and status

Beyond being perfect, A5 acts on five points; a point stabilizer is A4, and the intersection of two distinct stabilizers has order 3. Constraints between these subgroups make the remainder of the computation quickly solvable once the appropriate point images are known. This is a constructive attack on the actual inverter, using the Latin property, the tree neighborhood, and the stopping-set threshold. Finding point images from Y alone remains open. Without any initial observations, the messages equal G and remain G indefinitely.

This does not prove that the point images are hard to find and is insufficient to demonstrate NP ⊄ P/poly. The number of branches in this enumeration must not be interpreted as a lower bound for arbitrary circuits. The result can help investigate actual decoding possibilities instead of assuming from the outset that they are impossible.

No further literature was consulted; the host assumptions are taken from section 1.7 and the results on neighborhoods in `HOST-MAP.md`, and the planting framework from PR #56. No repository changes or Lean rebuild. The finite computation was run in Python; the paper proof awaits review.

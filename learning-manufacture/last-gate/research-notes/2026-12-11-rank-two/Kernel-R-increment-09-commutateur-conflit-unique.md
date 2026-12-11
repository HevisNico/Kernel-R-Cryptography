# Kernel-R — increment 09: a linear switch and an augmentation barrier

11 December 2026. **Note for arbitration; P versus NP remains open.**

This text supplements increments 07 and 08, archived in [PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57). It deals only with the abstract problem of two binary affine spaces with disjoint supports. It does not claim new results on random hosts or a new regularisation of the group gadgets. The arguments are deterministic, on paper. No simulation or Lean compilation was performed in this pass.

## 1. Direct reduction of the general problem to a single initial conflict

Let A ∈ F₂^{p×n}, B ∈ F₂^{q×n}, u ∈ F₂^p, v ∈ F₂^q. We ask whether there exist r,b ∈ F₂^n such that

    A r = u,   B b = v,   r_i b_i = 0 for every i.             (1)

Suppose B b = v is solvable and compute b₀ by Gaussian elimination. Add one coordinate per colour, denoted s (red) and t (blue), at the same index n+1. Set

    A r + u s = u,
    B b = v,
    t = 1.                                                     (2)

The two new systems have known solutions: (0,1) and (b₀,1). Their supports intersect **exactly** at n+1. The blue coordinate t is even forced in every solution of the blue system.

Imposing disjoint supports for (r,s) and (b,t) imposes st=0. Since t=1, s=0, and systems (2) become precisely (1). Conversely, every solution (r,b) of (1) extends to ((r,0),(b,1)). There is therefore a bijection between the sets of compatible solutions, not merely preservation of existence.

The construction adds a column u to the red system, and a row and a column to the blue system. It requires only Gaussian elimination on B b=v. If B b=v is inconsistent, we can reject directly and, for a total many-one reduction, return the constant single-index instance r=t=1 with the two vectors (1) supplied, which has one conflict and no compatible pair.

**Corollary.** The problem with a supplied pair of solutions whose supports intersect at one index is polynomially equivalent to the problem without a supplied pair. This remains true when the supplied red vector has weight exactly one and the blue bit of the sole conflict is forced. A uniform procedure for repairing every single conflict would therefore be more than a heuristic for nearby instances: it would solve the general problem.

## 2. Abstract NP-completeness, independent of the matrix gadgets

To make the consequence independent of the arbitration of the A₅ parts of the preceding increments, here is a direct reduction from 3-SAT to (1).

For each Boolean variable x_k, introduce a coordinate k. For every occurrence j,l of a literal in clause j, introduce a distinct coordinate (j,l). Both colours use these same coordinates. In the red system set

    r_{j,l} = 1 + r_k   if the literal is x_k,
    r_{j,l} = r_k       if the literal is ¬x_k.

The red bit of an occurrence indicates its falsity. These relations are affine over F₂. In the blue system, impose b_k=0 on the variable coordinates and, for each clause of three literals,

    b_{j,1} + b_{j,2} + b_{j,3} = 1.

There is therefore at least one blue occurrence per clause. Disjointness r_{j,l} b_{j,l}=0 forces every selected occurrence to be true. Every compatible pair gives a satisfying assignment x_k=r_k. Conversely, every satisfying assignment supplies an r, and we obtain b by selecting exactly one true literal per clause.

The two systems are separately solvable, regardless of the SAT status of the formula. Apply the transformation of §1. The size is polynomial in the formula length. The problem with one initial conflict is in NP: the stated initial pair and a compatible certificate are checked by matrix multiplication and inspection of the supports. It is therefore NP-complete, even with the additional properties in the corollary of §1. This proof requires neither the local classification of rank-two matrices nor the realisation of the systems by group triples. The hardness of the latter realisations must still be reviewed separately.

## 3. An exact barrier to alternating augmentation

One may ask whether an analogue of an augmenting path, changing only one colour at a time but staying within the affine spaces, always removes the conflict without creating many others.

For every integer L≥2, take n=2L+1 indices: p, U={u₁,...,u_L}, V={v₁,...,v_L}. Write 1_S for the indicator vector of S. The two affine spaces are lines:

    R = { r₀=1_{p∪U}, r₁=1_V },
    B = { b₀=1_{p∪V}, b₁=1_U }.

Both differences r₁+r₀, b₁+b₀ are the all-ones vector. The two spaces thus have the same one-dimensional kernel. They can be realised by the same matrix M whose rows are e_p+e_i (i≠p), with right-hand sides M r₀ and M b₀ respectively. Each row has exactly two nonzero coefficients. The kernel of M is the line spanned by the all-ones vector.

The conflict counts are exactly

    |supp(r₀)∩supp(b₀)| = 1,
    |supp(r₀)∩supp(b₁)| = L,
    |supp(r₁)∩supp(b₀)| = L,
    |supp(r₁)∩supp(b₁)| = 0.

The initial pair therefore has one conflict, and a compatible pair exists. Yet every path from the initial pair to the compatible pair that changes only one colour per step while preserving its linear equations passes through at least L conflicts. In particular, a best-response policy accepting only moves that do not increase the number of conflicts is stuck at the first step.

This barrier is arbitrarily high, even with a common one-dimensional kernel and two-term rows. **It gives no general time lower bound**: enumerating the two points of either line solves the example immediately; a simultaneous change of both colours also suffices. It addresses only the idea of alternating repair with monotone energy. Nicolas's pigeonhole counter-test concerns another solver and is not re-examined here.

## 4. Exact consequence for the remaining question

Increment 08 did not merely isolate a particular class of single-conflict problems. The transformation of §1 shows that this promise can be added to any instance of the two affine systems. Knowing the conflict does not reduce the difficulty by itself, even when its blue bit is forced and the entire supplied red correction fits in one bit.

An affirmative answer by a universal polynomial-time algorithm would imply P=NP by §2. A proof that no such algorithm exists would imply P≠NP, since the language is in NP. Neither is proved here. NP-completeness does not prove a superpolynomial lower bound; the barrier of §3 constrains only a monotone alternating method. It would not be legitimate to interpret these two results as measurable progress towards a proof of either separation.

**Status:** self-contained proof for the abstract single-conflict problem; new obstruction to a monotone augmentation rule. The matrix bridges and the distinction between constructed and random hosts in PR #57 remain unchanged. No commit or PR modification was made for this original increment.

# Kernel-R — increment 14: public column recovery and exact list decoding

11 December 2026. **Research note for arbitration. No polynomial inverter from public data alone, no resolution of P versus NP.** Written in English for the next research PR. This note deliberately separates a new, exact constructive decoder from the unsolved task of producing its input. The supplied-column theorem holds on every ordered host with distinct variables in each triple. The arbitrary binary-list theorem uses the random-host model and a new uniform nullity argument. No change to GitHub or Lean has been made in this pass.

## 0. Target and scope

Let G=SL₂(F₄)≅A₅, and F_H(z)_j=z_a z_b z_c for an ordered triple j=(a,b,c). The field has four elements; its addition has characteristic two. The public data are H and Y. Earlier increments supplied efficient rounding under rank-two/list promises, relative linear systems when an old witness was already known, and decoding from a nearby reference. None produces a suitable reference from Y alone. See [HOST-MAP, merged #56](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md), §§3.7–3.8, and [PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57), especially increments 02, 05–06, 10 and 13.

We isolate a different possible source of public information. In the two-dimensional defining representation, a single nonzero vector and its image under a hidden group letter leave only four candidate matrices. **Those remaining choices form an exact affine system, for arbitrary prescribed vector images and arbitrary public targets.** No rank-two feasibility certificate, correct diagonal, known old witness, probabilistic typicality, or common subgroup for all vertices is needed.

The new public-only question is: can an algorithm, given H,Y, output nonzero vectors p_v,q_v∈F₄² such that there is a common witness Z of Y with Z_v p_v=q_v for every v? It is enough to output images of a fixed vector e₁ if that is easier. On a YES instance the pairs must be compatible with one common witness; correctness of isolated pairs for different witnesses is insufficient. We show exactly how to finish once these pairs are available. This is an equivalent search objective, not a proof that extracting the partial information is computationally easier.

## 1. Exact column decoder on all hosts

### 1.1. Four-element cosets

Fix a nonzero p∈F₄² and its prescribed nonzero image q. Complete p and q to determinant-one bases P and Q, respectively (choose a second column solving one nonzero linear determinant equation). With E=E₁₂, all determinant-one maps Z with Zp=q are exactly

    Z(t)=Q(I+tE)P⁻¹,   t∈F₄.                         (1)

Indeed ZP and Q have identical first columns and determinant one, so their second columns differ by a scalar multiple of the first column. Conversely every t in (1) gives a distinct allowed map. The set has four elements. In group language this is a coset of a Sylow 2-subgroup, the stabiliser of a nonzero vector. Fixing merely a projective point leaves twelve possibilities and is not the same promise.

For any two parameter values s,t,

    Z(t)Z(s)⁻¹ = I+(t-s)U,   U=Q E Q⁻¹,   U²=0.    (2)

This works with arbitrary p_v,q_v, and the Sylow subgroups can vary across vertices.

### 1.2. Exact nilpotent sum lemma

**Lemma 1.** If X₁,X₂,X₃ are 2×2 matrices over F₄ with X_i²=0, then

    (I+X₁)(I+X₂)(I+X₃)=I  ⇔  X₁+X₂+X₃=0.         (3)

Proof. Each I+X_i is an involution or the identity. If their product is I, then (I+X₁)(I+X₂) is an involution or the identity, so the first two factors commute. Hence X₁ and X₂ commute. Two commuting square-zero matrices in dimension two have product zero: if one is nonzero, put it in Jordan form E₁₂, whose matrix centraliser consists of aI+bE₁₂; square-zero forces a=0. If one is zero the conclusion is immediate. Expanding the product of the first two factors thus gives I+X₁+X₂=I+X₃, which is the claimed sum in characteristic two.

Conversely, if X₃=X₁+X₂, then X₃²=0 implies X₁X₂+X₂X₁=0. In characteristic two they commute, and the same centraliser argument gives X₁X₂=0. The product of the first two factors is I+X₃, whose square is I. ∎

Arity three matters. Arbitrary products of four or more involutions are not linearised by this lemma. The lemma does not treat arbitrary corrections in A₅.

### 1.3. Local baselines, not a global known witness

**Theorem 2 (column-list decoder).** Given H,Y and pairs of nonzero vectors (p_v,q_v), one can decide whether there exists Z with F_H(Z)=Y and Z_v p_v=q_v for all v, and construct such a Z, in uniform polynomial time, on every ordered host with distinct variables in each triple.

Proof. Construct (1) and (2) independently at every vertex, writing t_v for the unknown field parameter. On line j=(a,b,c), enumerate its 4³ possible local choices to find one satisfying triple of parameters t_a^j,t_b^j,t_c^j. If none exists, the global problem is inconsistent. Otherwise write B_a^j=Z_a(t_a^j), B_b^j=Z_b(t_b^j), B_c^j=Z_c(t_c^j); their ordered product is Y_j. These local baselines need not agree between lines. They are computed from the public targets and the supplied pairs, not from a global witness.

Using the exact relative product expansion, the equation on this line for arbitrary parameters is equivalent to

    [I+(t_a-t_a^j)U_a]
    [I+(t_b-t_b^j) Ad(B_a^j)(U_b)]
    [I+(t_c-t_c^j) Ad(B_a^j B_b^j)(U_c)] = I.

All three square-zero correction matrices meet the hypotheses of Lemma 1. Hence the local equation is **exactly** the affine matrix equation

    (t_a-t_a^j)U_a
      +(t_b-t_b^j) Ad(B_a^j)(U_b)
      +(t_c-t_c^j) Ad(B_a^j B_b^j)(U_c) = 0.         (4)

The known baseline shifts are allowed to depend on j. The unknown t_v is shared globally and uses the same parametrisation (1) at every occurrence. Thus (4) gives at most four scalar affine equations over F₄ per line in n global scalar unknowns. Solve all equations by Gaussian elimination. If inconsistent, reject the existence of a witness within these lists. If consistent, any solution gives a true group witness by (1), (3) and (4). An independent check of the public products is inexpensive. ∎

The construction cost is O(n+m) field operations apart from elimination, which is polynomial (for instance O((n+m)^3) for dense elimination). The exact affine solution space parametrises all compatible witnesses bijectively. Listing all may be exponential on constructed hosts with large fibres; finding one or deciding existence is polynomial. On the good hosts of the repository with bounded fibres, listing is polynomial too. A negative decision is only a negative decision for the supplied vector-image constraints, not necessarily for unrestricted image membership.

The theorem strengthens the rank-two rounding direction in a specific way: the four-element lists are structured cosets, not required to arise from any feasible global rank-two moment matrix, and the local affine identities follow from the elementary nilpotent-sum lemma. It also removes the need to know the diagonal/old history before constructing the local linear equations. It does not construct the lists themselves.

**Corollary 3 (known erasures).** If vector images are supplied for all but r vertices and the supplied pairs are compatible with some true witness, enumerate the fifteen possible images of a fixed nonzero vector at each of the r missing vertices and apply Theorem 2. This takes 15^r poly(n+m) time. For r=O(log n), it is polynomial; the same method decides consistency with the partial pairs. If at most a fixed number of the supplied pairs are incorrect but their locations are unknown, enumerate their locations and replacement images, again in polynomial time. This does not handle a linear number of unknown bad predictions, or O(log n) unknown bad locations with the same bound.

## 2. Arbitrary binary lists: exact rounding on typical random hosts

Unlike the preceding coset lists, arbitrary pairs of group letters do not always give affine local relations. There is nevertheless a useful exact decoder on good random 3-uniform 4-regular hosts. This section works with any fixed finite alphabet and ternary Latin relation per line, not just A₅ products. 'Latin' means that fixing two coordinates and the public target determines the third coordinate uniquely (or at most uniquely is enough).

### 2.1. Classification of the binary local relations

At each variable choose an ordered list of two distinct letters, encoded by one bit. A singleton list can be padded with a different letter and its bit pinned to zero; an empty list causes rejection. Each line yields a relation R⊆F₂³ by testing the eight triples. If R is empty, reject immediately. Two members of a nonempty R cannot differ in exactly one coordinate, by the Latin property.

**Lemma 4.** For a nonempty R⊆F₂³ with no pair at Hamming distance one, its affine hull is contained either in a coset of the even-parity plane or in an affine line of direction (1,1,1).

Proof. Two vectors of opposite parity have odd distance. Since distance one is forbidden, they must be antipodes, at distance three. If R contains such a pair, every other cube point has distance one from one of the two, so R consists exactly of the pair. Otherwise all elements have the same parity. Taking the affine hull preserves this parity equation. ∎

In particular the homogeneous part of the affine hull is contained either in the even-parity plane or in {000,111}. It contains none of the three coordinate unit vectors. Three-element relations are possible (for instance in a cyclic subgroup of order three); the affine hull of such a relation contains one extra tuple and does not preserve exact feasibility by itself.

### 2.2. Uniform nullity of the parity/equality choices

Let H be an ordered simple 3-uniform 4-regular host, n vertices, m=4n/3. For each line independently choose one of two types of homogeneous restrictions on scalar bits x:

    P: x_a+x_b+x_c=0;
    E: x_a=x_b=x_c.

Let K_H(τ) be the kernel for a complete choice τ of types. Every nonzero vector in K_H(τ) has a support that is a stopping set: exactly one nonzero coordinate on a line violates both allowed types. The same holds for any subspace defined by further linear restrictions.

Use the configuration-model type count and bounded-factor conditioning to simple hosts in [HOST-MAP §1.13](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md), as in increments 06, 10 and 13. Assume the typical host event that there is no nonempty stopping set of size ≤κn for some fixed κ>0 in the repository's proved window. The following counting proof is new here; the earlier host hypotheses are used without an independent probabilistic re-arbitration.

**Theorem 5.** With high probability over H, there is a constant K (depending only on κ and independent of n) such that simultaneously for every choice τ,

    dim_F₂ K_H(τ) ≤ K.                               (5)

Proof. Fix h=4 ln 2+1, ε=exp(-2h/κ), M=ceil(1/ε), and t=M+1. If a kernel has dimension at least t, select independent vectors x^(1),...,x^(t). Colour each vertex by c_v=(x_v^(1),...,x_v^(t))∈F₂^t. Let ν be the empirical distribution of colours. If H(ν)≤h, the mass of atoms of frequency less than ε is at most h/ln(1/ε)=κ/2. There are at most M other atoms. Since t>M, there is a nonzero linear functional on F₂^t vanishing on all these heavy atoms. Its evaluation on c_v gives a nonzero linear combination of the selected kernel vectors, with support size at most κn/2. This contradicts the stopping-set event. Thus H(ν)>h.

In each ordered line, the colour triple satisfies either a+b+c=0 or a=b=c; the chosen type holds simultaneously in all t coordinates. In the union of these two possibilities, fixing any two colours leaves at most two possibilities for the third. For the empirical ordered triple distribution Q, its three marginal distributions average to ν by regularity. The conditional entropy bound, averaged over the three choices of the missing position, gives

    H(Q) ≤ (2/3)∑_i H(Q_i) + ln 2 ≤ 2H(ν)+ln 2.

For fixed ν,Q, the expected number of colourings of these types in the configuration model is exactly

    multinomial(n;nν) multinomial(m;mQ) / multinomial(4n;4nν).

The alphabet F₂^t is fixed, so the exponent up to O(log(n+1)) is

    Ψ=(4/3)H(Q)-3H(ν)
      ≤ (4/3)ln 2 - H(ν)/3 < -1/3.

Summing over the polynomially many types and conditioning on simplicity gives probability o(1) of any such colouring. No factor 2^m for the choices of τ is needed: the union of the two possible local restrictions was already allowed in every triple of the counted colourings. On the stopping-set event, every counterexample to (5) would produce such a colouring. Taking K=M completes the proof. ∎

The constants are enormous, and no small numerical value of K is claimed. This is a uniform-in-types result, not a planted result and not an assertion that the kernel is zero. For example all equality rows always allow the all-ones vector.

### 2.3. Algorithm

**Theorem 6.** On the good hosts of Theorem 5, any supplied two-element lists and any public targets can be checked for a compatible witness, and all such witnesses can be listed, in uniform polynomial time. No assumption on how the lists were obtained is made.

Construct all local relations and replace each by its affine hull, adding pins for singletons. Solve the resulting affine binary system by Gaussian elimination. If inconsistent, no compatible witness exists. Its homogeneous space is contained in some K_H(τ) by Lemma 4, so its dimension is at most K. Enumerate at most 2^K candidates, decode letters and check the original products, not just their affine hull equations. Every true compatible witness is included, and every accepted candidate is a true witness. The algorithm is exact on every host if allowed to enumerate all candidates; its promised polynomial bound is on the good hosts. It takes O(2^k poly(n+m)) with the actual hull nullity k, observable by elimination, and can report unknown rather than NO if a time budget interrupts enumeration.

This decoder is distinct from ROUND in increment 02, which relies on feasible rank-two moment matrices and exact affineness of the original list relations. The binary-list algorithm here does not require that feasibility or exact affineness. It pays a bounded enumeration using the random host. It cannot be used to claim a polynomial algorithm on all constructed SAT hosts. For the structured four-element lists, Theorem 2 does not need this enumeration or the random host.

**Limitation of the binary argument.** A generic three-letter extension using one-hot F₂ encodings does not preserve the no-single-coordinate homogeneous-support property. In the cyclic group C₃ use additive notation, let the first list be {0,1,2} and the second and third {0,1}, and target zero. The four allowed triples are (0,0,0), (2,0,1), (2,1,0), (1,1,1). The XOR of their concatenated one-hot encodings is nonzero only in the first block (e₀+e₁); as a sum of an even number of points it belongs to the homogeneous part of their affine hull. Thus the stopping-set proof does not automatically generalise. This is not a hardness result for all three-list algorithms or other encodings.

## 3. Finite checks actually executed

The accompanying two Python scripts use only the standard library. The results below are from their actual runs, not forecasts or asymptotic simulations.

`Kernel-R-increment-14-two-list-check.py`:

- All 34 nonempty independent sets of the Boolean cube, classified by (size, affine hull size): (1,1):8; (2,2):16; (3,4):8; (4,4):2.
- All 59³=205379 normalised A₅ binary-list triples with identity as the first choice at every position and target identity. Distribution: (1,1):191676; (2,2):13556; (3,4):132; (4,4):15. Normalisation is valid for any nonempty local relation: choose one satisfying tuple as the zero choices and transport the nontrivial relative correction at each position by its known prefix, obtaining precisely an equation of the tested form. The combinatorial proof of Lemma 4 is independent of this normalisation and finite enumeration.
- 180 small-host cases at n=6,9,12, comparing the affine-hull solver with exhaustive list search: complete agreement. Hull nullities 0 in 84 cases, 1 in 51, early rejection or inconsistency in 45. The solver encountered 396 nonaffine local relations (including cases that may be rejected before all relations are built).
- 120 further planted cases at n=30,60,120,300, with supplied arbitrary random binary lists or cyclic order-three lists: every case decoded a true witness. Nullities 0 in 80 and 1 in 40; witness counts respectively 1 and 2. The 40 all-identity cyclic-list cases deliberately retain the constant order-three alternative. The solver encountered 5147 nonaffine local relations.
- The three-letter one-hot counterexample above was checked exactly.

`Kernel-R-increment-14-column-lists-check.py` (imports the host generator from the first script):

- All 16³=4096 square-zero matrix triples over F₄: product identity agrees exactly with zero sum.
- All 60³=216000 group triples, partitioned by their three first columns and product: 130140 nonempty local relations. Every one agrees exactly with (4), tested against all 64 parameter triples. Their sizes and multiplicities are 1:103680; 4:25920; 16:540. There are 72360 empty relations out of 15³·60 possible combinations.
- 60 planted simple regular hosts at n=6,9,30,60,120 with supplied true first columns: all decoded successfully, with affine nullity zero in each sample. This does not establish uniform zero nullity on all hosts or inputs.
- 36 six-variable cases (including planted and perturbed targets and random targets) checked against full four-list enumeration: complete agreement on feasibility.

All planted checks supply the lists using the planted witness. They do **not** show how to recover them from Y. The finite tests validate the decoder and local identities, not the asymptotic counting theorem. Run both scripts from the same directory with Python 3.

## 4. The next question, stated without a known witness

A particularly concrete public-only task is to extract the image of one nonzero vector for each hidden SL₂(F₄) matrix. The input vector may be chosen by the algorithm (or fixed to e₁). The output image has only fifteen possible values, and the residual four choices are eliminated exactly by (4). This is more structured than arbitrary two-list prediction and has the advantage that the final solver works even on constructed hosts. In the natural action on the five projective points, specifying the projective image alone leaves an additional order-three ambiguity; Theorem 2 needs the actual vector, including its nonzero scale. It does not resolve that additional ambiguity.

**Question C (public column extraction).** Is there a uniform polynomial-time algorithm on the desired host family which, given H,Y with at least one witness, produces compatible nonzero vector-image pairs for all vertices, or all but O(log n) known erasures? Alternatively can it give a polynomial list of such global partial predictions, at least one compatible with a witness? In that case run the decoder on each and verify the outputs. The algorithm must have a polynomial time bound even if Y is not an image word (a bound on YES instances followed by a clock and verification is sufficient).

An affirmative answer gives a polynomial-time exact inverter/decider on that family by Theorem 2 and Corollary 3. Conversely an inverter supplies the pairs. The equivalence is about polynomial time, not evidence that the extraction problem is easier or already solvable. A method working with high probability only on planted inputs yields a planted inverter with the corresponding success probability, not worst-case membership. The random-host family is not known NP-hard. On a family of constructed hosts implementing the proved uniform NP-completeness reduction, a universal extractor would imply P=NP. A superpolynomial lower bound for all polynomial-size extractors on good hosts would give the corresponding inversion lower bound, but no such lower bound is proved here.

The useful reduction in the objective is that the extraction algorithm need not determine the complete hidden group letters, find a global usable rank-two certificate, or solve the remaining choices coherently by itself. It must still supply correct global partial information. A locally uninformative predictor, arbitrary column guesses, or guesses correct only on each line separately do not suffice. Earlier k-wise uniformity, peeling and rigidity remain relevant obstacles and tools; none implies that public column extraction is possible. The new precise algebraic target is to compute these fifteen-valued nonzero vector images (or compatible vector-image pairs), with sufficient global coverage, directly from the public word.

**Status.** New deterministic proofs of exact column rounding on every host, and of exact arbitrary binary-list decoding under the explicit random-host hypotheses; two finite checkers run. No new literature search, no independent re-arbitration of the previously merged host estimates, no Lean compilation, no new GitHub commit. The general extractor, random-host inversion, possible global isolating reductions and P versus NP remain open.

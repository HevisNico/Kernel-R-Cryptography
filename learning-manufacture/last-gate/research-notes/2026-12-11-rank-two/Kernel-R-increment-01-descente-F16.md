# Kernel-R — increment 01: rank two, field descent and mixed rigidity

11 December 2026. **Note for independent review; no solution to P versus NP.**

Purpose: to connect the three most recent investigations (matrix rank, robust rigidity and the search for an initial approximation) with Nicolas's suggestion of a SAT reduction with a supplied rank-2 solution. This file adds results without replacing the earlier notes. The general proofs are on paper. The accompanying finite computation was run. No commit or Lean build.

## 0. Dependencies and scope corrections

- `A5-rang-un-F4-P-versus-NP.md`, §§1–3: SL₂(F₄) ≅ A₅, the equivalence between a witness and a normalized symmetric matrix of rank 1, and 15 local quadratic identities. For the local relaxation, the rank bound of 10 was subsequently improved to 3 in the discussion: X=e₀e₀ᵀ+uvᵀ+vuᵀ, where u,v carry E₁₁,E₂₂ respectively at each variable and both have zero in coordinate 0. The linearized determinants equal 1, and the bilinear products and linear right-hand sides vanish. This concerns the local relaxation, not the global rank-1 constraints.
- `A5-PR56-rigidite-robuste-poncturation.md`, §§1–4, reviewed by the team (verdict supplied by Nicolas): expansion, counting types and robust rigidity. Use κ within the repository's actual expansion range (the verdict cites the conservative value κ≤5·10⁻¹⁰); α=κ³/100, γ=κ²/100. The result holds for nonexceptional planted witnesses, simultaneously over all candidates; it is not a bound for all adversarial words. A puncturing used by a decoder must be fixed, or its encoding cost must be counted. This note does not choose any S as a function of the input for a decoder.
- `A5-inversion-approchee-contraction.md`: an obstruction to weakly biased local initialization; it does not apply to a general algorithm. The present investigation tests a global source of candidates: a solution of a system over a larger field.
- Nicolas's new suggestion: a reduction on designed, simple, 4-regular hosts that supplies a feasible rank-2 matrix obtained from a solution in SL₂(F₁₆). The full details of the reduction and regularization were not supplied in this round. The group facts and the rank-2 projection are checked independently here; NP-completeness of this particular family remains conditional on review of the full reduction.

Notation: K=F₄, L=F₁₆, G=SL₂(K) (order 60), J=SL₂(L) (order 4080). The group G is contained in J. F_H uses the same ordered triples and the same product in both groups. The base polynomial system requires the determinants to equal 1 and imposes the identities AB=Y adj(C), BC=adj(A)Y, CY⁻¹A=adj(B) for each triple. These identities hold over every extension when the determinants equal 1. The symmetric linearization imposes X₀₀=1. Logarithms are natural.

## 1. Checking Nicolas's mechanism

The algorithm `A5-descente-F16-check.py` represents F₁₆ as F₂[T]/(T⁴+T+1), and its subfield F₄ by the roots of x⁴=x. It enumerates both groups, the elements of order 17 and the ordered decompositions Y=P Q with P,Q of order 17.

Observed results:

- |G|=60, |J|=4080; 1920 elements of J have order 17.
- Of the 60 targets in G, 15 have 896 ordered decompositions, 44 have 960, and the identity has 1920. Every target is therefore a product of two elements of order 17.
- gcd(119,60)=1: P^119=I forces P=I in G. The elements of order 17 in J satisfy P^119=I since 17 divides 119.

These facts confirm the algebra of the proposed relaxation. They do not verify the occurrence gadgets, simplicity, regularization, size or erased port of the full reduction. In general, a solution in the extension does not prove that a solution exists over the base field.

## 2. Canonical decomposition of a rank-two matrix

**Lemma 1.** Let X be a symmetric matrix over K of rank exactly 2 with X₀₀=1. There are unique vectors a,b such that

    X = aaᵀ + bbᵀ,   a₀=1, b₀=0, b≠0.

Proof. The first column necessarily gives a=Xe₀. Eliminating the first row and column (pivot 1) gives the rank-1 Schur complement S=X+aaᵀ, with zero first row and column. Every nonzero symmetric matrix of rank 1 can be written as c uuᵀ, c≠0. Square roots in K are unique, so S=bbᵀ with b unique. One can compute b from a nonzero diagonal entry of S. This takes polynomially many operations, O(N²) for an explicit N×N matrix. ∎

For each polynomial equation F in the N−1 coordinates other than 0, write F=q+ℓ+c with q homogeneous of degree two, ℓ linear and c constant. Also write a,b for their vectors of non-normalizing coordinates. The linearization evaluated on X is exactly F(a)+q(b). Thus feasibility of X means

    F(a) = q(b)         (for all equations F).

The affine line of vectors with first coordinate 1 in the column space of X is exactly {a+λb : λ∈K}. The rank-one question **in this column space** is therefore easy: test the four values of λ. It is not equivalent to the global search for rank one in the original affine space.

## 3. Exact criterion for origin in the quadratic extension

**Lemma 2.** For a matrix X as in Lemma 1, feasible for the base system, define for each equation

    d_F = q(a+b)+q(a)+q(b)+ℓ(b),
    c_F = q(b).

Then X is the projected moment of a solution in L, for a K-linear projection π:L→K with π(1)=1, **if and only if** there is an s∈{ω,ω²}, where ω²+ω+1=0, satisfying

    d_F = s c_F         for all equations F.

In the forward direction, “projected moment” means Xᵢⱼ=π(xᵢ xⱼ) for a solution vector x∈Lᴺ, x₀=1, using the same projection π for all entries. The criterion does not assume that every rank-two matrix has this form.

Proof. If X is such a moment, choose a generator θ of ker π. Since π(1)=1, θ∉K, and its minimal polynomial is θ²+sθ+t=0 with s,t∈K*, hence π(θ²)=t. Multiply θ by t^{-1/2} (square root in K) to normalize π(θ²)=1. The minimal polynomial becomes θ²+s'θ+1. Over K, X²+X+1 has the two roots ω,ω²; the other two nonzero values s'=ω,ω² give the two irreducible polynomials of this form. The value s'=0 gives (X+1)², so it is impossible. The accompanying program checks these facts and the conjugation θ⁴=θ+s'.

Decompose x=a'+θb'. Then π(xᵢ xⱼ)=a'ᵢa'ⱼ+b'ᵢb'ⱼ, a'₀=1, b'₀=0. Lemma 1 identifies a'=a, b'=b. For each F, in characteristic 2,

    F(a+λb)=F(a)+λ d_F+λ² c_F
             =(1+λ²)c_F+λ d_F.

At λ=θ we have 1+θ²=s'θ, so F(a+θb)=θ(d_F+s'c_F). Simultaneous vanishing is equivalent to the criterion. Conversely, if the criterion holds, take a root θ∈L\K of the polynomial X²+sX+1 and let π(a+θb)=a. Then x=a+θb is a solution, and its projected moment is X. ∎

After decomposing X, the test takes O(number of terms in the equations): only two global values of s need to be tried. On success it explicitly reconstructs the solution in L. If s is admissible and c_F≠0 for at least one equation, then

    F(a+λb)=(λ²+sλ+1)c_F

and **no** λ∈K gives a solution on the affine line of Lemma 1. A solution may exist elsewhere. If all c_F vanish, feasibility already implies F(a)=0 for all equations, and a gives rank 1 (without having to test s). In the special case where the criterion also holds, d_F=0 for every F and all values of λ then give solutions.

The projected products must be checked globally: satisfying d_F=s c_F with a different s from one equation to another does not suffice. Likewise, knowing one rank-two moment does not justify restricting the solution search to its column space. This matters when interpreting the reduction Nicolas announced.

## 4. Descent and puncturing: a deterministic Frobenius obstruction

Let y∈G^m (not necessarily honest) and let w∈J^n be a candidate. Put σ(x)=x⁴ on each coefficient, and S={v:w_v∉G}. The disagreement set between w and σ(w) is exactly S. Indeed, w_v is fixed by σ if and only if all its coefficients belong to K. Since y is over K and the product is polynomial,

    F_H(σ(w)) = σ(F_H(w)).

A row satisfied by w is also satisfied by σ(w). Every row meeting S exactly once must be violated, by the Latin property of the product in J. Thus, if w violates t rows,

    |∂₁S| ≤ t.

Under expansion |N(S)|≥11|S|/4 for |S|≤κn, this gives |S|≤2t/3 whenever |S|≤κn. In particular, if t=0 then S is a stopping set. If the host has no nonempty stopping set of size ≤0.45n (the repository's hypothesis), an exact solution in the extension either lies entirely in G or lies outside G on more than 0.45n variables. This holds for every word y, including words impossible over G, and does not require Proposition P.

If w is already close to the base field, one can round it by retaining every letter in G and replacing the others by the identity. The number of additional violated rows is ≤4|S|. This base-field candidate can be checked and possibly repaired. For this operation to be useful one needs an upper bound on |S|; the Frobenius lemma does not generally provide one.

## 5. New theorem: mixed rigidity for G ⊂ J

**Statement.** Take 0<κ≤0.01 small enough that expansion by 11/4 on sets of size ≤κn holds with high probability in the (3,4) configuration model conditioned on simplicity. Put α=κ³/100, γ=κ²/100. With high probability over H, there is a set E_H⊆G^n of mass at most exp(-γn/2) such that

    for every z∈G^n\E_H and every w∈J^n,
    t=d_Ham(F_H(z),F_H(w))≤αm
       implies d_Ham(z,w)≤2t/3.

In particular, z is the unique witness in J^n for its word. This is neither a claim about all words nor a claim that F_H is injective on J^n. The asymptotic scale is at least as large as for the previous robust theorem (the polynomial factors from counting types have much higher degree here).

**Proof, global part.** In the entropy calculation of the robust rigidity note, replace G² by K₀=G×J and retain the diagonal Δ={(g,g):g∈G}. |K₀|=244800, |Δ|=60. For a pair (z,w) with vertex type ν on K₀ and ordered triple type Q, the mean of the three marginals of Q is ν. A violation is the event that the product of the three K₀ letters does not belong to Δ. Assume ν(K₀\Δ)≥κ, and e=Q[violation]≤α.

Entropy satisfies

    H(Q) ≤ 3H(ν),
    H(Q) ≤ 2H(ν)+ln60+f(α),
    f(α)=h(α)+α ln(4079).

Indeed, fixing two letters leaves exactly 60 possibilities for the third if the product is in Δ, and 244740=60·4079 otherwise, regardless of its position. Apply the chain rule, then average the three upper bounds. Here h is binary entropy. The function f is increasing over the range in question.

Put Ψ=(4/3)H(Q)−3H(ν). If Ψ≥ln60−γ, then as before

    ln60−γ ≤ H(ν) ≤ ln60+3γ+4f(α),
    D_KL(Q || ν^⊗3) ≤ 3(γ+f(α)).

For independent letters A,B,C of law ν, Pinsker's inequality gives

    Pr[ABC∉Δ] ≤ η=α+sqrt(3(γ+f(α))/2) < κ/2.

The same constants work: h(x)≤x(1+ln(1/x)), so f(α)≤γ for 0<κ≤0.01, since κ(1+ln4079+ln100+3ln(1/κ)) is increasing on this interval and is less than 0.28 at its upper endpoint. Thus η≤κ³/100+sqrt(3)κ/10<κ/2.

Fixing A,B and then B,C by averaging gives two cosets C_l=aΔ and C_r=Δa, each of mass ≥1−η (choose a in their nonempty intersection). Their intersection has mass >1−κ and cardinality |Δ∩a⁻¹Δa|. If this subgroup is proper, its order is at most 30 by Lagrange's theorem alone. Hence

    H(ν) ≤ ln30+h(κ)+κ ln244800 < ln60−γ,

a contradiction. For the last inequality, bound the left-hand side at κ=0.01: it is less than 3.582, whereas ln60−γ>4.094−0.000001.

It remains to consider the case where a=(g,h) normalizes Δ. This implies that h⁻¹g centralizes G in J. The centralizer of G in J is trivial: a matrix commuting with both unipotent matrices [[1,1],[0,1]] and [[1,0],[1,1]] must be scalar, and determinant 1 then forces the scalar to equal 1 in characteristic 2. Both unipotent matrices belong to G. The accompanying program confirms this centralizer by enumeration. Thus N_{K₀}(Δ)=Δ. Both cosets are therefore Δ, whose mass is ≥1−η, contradicting ν(K₀\Δ)≥κ. In conclusion Ψ<ln60−γ for all admissible distant types.

**Counting.** Exactly as in the reviewed note, the expected number of pairs of types ν,Q in the configuration model is

    multinomial(n;nν) · multinomial(m;mQ) / multinomial(4n;4nν).

The alphabet K₀ is fixed. The number of types is polynomial in n, as are the prefactors in the multinomial calculation. The expected number of distant, nearly satisfying pairs is therefore at most poly(n) exp(n(ln60−γ)). For sufficiently large n, Markov's inequality guarantees with probability ≥1−exp(-γn/4) that their number is ≤60^n exp(-γn/2). Conditioning on simplicity costs a bounded factor. The number of z with such a partner is at most the number of pairs. These z form the exceptional set E_H. Intersect with the expansion event.

**Local part.** For z outside E_H and t≤αm, the distance d=|D| is <κn. The product is Latin in J, so every row in ∂₁D is violated. By expansion, |∂₁D|≥2|N(D)|−4|D|≥3d/2. Hence d≤2t/3. ∎

The same mechanism works for SL₂(F_{4^d}) for every fixed d, with constants adjusted to the cardinality of the extension; the centralizer of the two unipotent matrices remains trivial. It does not give a uniform bound when d grows with n. More generally, the decisive condition in the entropy proof is N_{G×J}(Δ)=Δ, equivalent here to C_J(G)=1, not nonsolvability alone. One should therefore not infer a general distinction between solvable and nonsolvable groups.

## 6. Algorithmic connection to approximate inversion

Let z lie outside E_H, with y=F_H(z). Suppose a computation supplies a candidate w in J^n with t≤αm violations. Mixed rigidity gives d(w,z)≤2t/3. Produce w'∈G^n by retaining the letters of w in G and replacing the others by the identity. Every correct coordinate of w is retained, so d(w',z)≤2t/3. The near-reference decoder of PR #55 (`BallDecoder.lean`, under expansion and within the correction range) then finishes the reconstruction if this distance is within its radius. One may reduce α further if necessary. This gives an effective transfer, not just a distance comparison.

For a rank-2 matrix X, the test in §3 gives a polynomial-time extraction procedure **when** its origin in the extension is certified. More generally, if the same s satisfies the relations for the determinants and all necessary identities outside t constraints, one obtains a candidate w∈J^n with at most t violations, and the preceding transfer applies. The determinants must be satisfied at every variable for w to be a candidate in J; otherwise count them separately in the repair budget.

On a good planted word, an exact rank-2 matrix cannot pass the test in §3: b≠0 would force a coordinate of a+θb outside K, whereas mixed rigidity forces w=z∈G^n. This does not exclude rank-2 matrices that do not arise from the extension. For example, starting from a base witness x, adding bbᵀ to xxᵀ, with b₀=0 and a single nonzero block of matrix rank 1, preserves all the local quadratic identities: the determinant of that block vanishes and no cross product receives a contribution. The rank becomes 2, and the first column is already the witness. There is therefore no universal behavior for an arbitrary rank-2 matrix.

An exact non-base extension solution for a public word y certifies that y does not come from any nonexceptional base witness in the sense of §5. It does not certify y∉Im_G(F_H): exceptional base witnesses can coexist with it. On the designed hosts of the reduction, such extension solutions are precisely what is supplied; this does not contradict rigidity on random hosts.

## 7. What is new and what remains

| Connection | Result and status |
|---|---|
| rank 2 ↔ extension solution | Exact criterion for projected moments after taking a Schur complement; paper proof, finite field check |
| extension → base (random hosts, planted law) | robust mixed rigidity; paper proof by the same entropy count, with the centralizer taken in a different group |
| approximate extension solution → repair | rounding with no loss at correct positions; repository decoder under its hypotheses |
| extension on designed hosts → SAT | Nicolas's suggestion; finite facts verified here, full reduction not audited in this round |
| general polynomial time to find rank 1 | open |

The rank-two computation in the extension supplied on the designed hosts is instructive: if the full reduction is correct, there exists an NP-complete family for which rank one cannot be decided simply by the existence of a solution in L. Our mixed theorem shows that on random hosts, an algorithm that solves planted instances exactly in J already solves the inversion problem in G with probability 1−exp(-Ω(n)). Finding such an algorithm (or excluding every uniform polynomial-time algorithm) remains open; the theorem does neither. Success on random hosts does not suffice for P=NP: a uniform solution to the NP-complete problem on designed hosts or another complete reduction is needed. For P≠NP, impossibility of inversion even on this planted law would suffice if established against every polynomial-time algorithm.

### Checks and internal sources

- `A5-descente-F16-check.py`: enumeration of both groups, order-17 decompositions, the power 119, the centralizer, minimal polynomials and the projected product. Ran successfully.
- PR #55: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/55 (near-reference decoding, under its hypotheses).
- PR #56: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/56 (plantings, direct product, hosts and masks).
- Nicolas's verdict on robust rigidity was communicated in the discussion; it does not automatically settle the new mixed theorem.

No new literature search; no Lean file modified or rebuilt. This note is incremental: in the next investigation, distinguish finding an extension solution (already as informative as inversion on good planted hosts) from using an arbitrary rank-two matrix (whose origin in the extension can now be tested).

# Kernel-R — A constructive attempt at approximate inversion: propagation and contraction

11 December 2026. **A result about a specific algorithm, not a lower bound for P.** We test belief propagation (sum-product) as a mechanism for obtaining an initial approximate assignment from the public word and prove a uniform basin of contraction, even with arbitrarily strong seeds on a small set of variables. The argument is deterministic and holds even for an infeasible public word. It applies to every finite group. It establishes neither P=NP nor P≠NP.

## 1. Algorithm tested

Let H be a 3-uniform, 4-regular host and G=A5 (q=|G|=60). Each constraint is an ordered triple (a,b,c) and imposes z_a z_b z_c=y_e. For each incidence edge, let f_{v→e} be a nonnegative density on G, of mean 1 under the uniform measure. The constraint-to-a message is

    g_{e→a}(x) = E_h[f_{b→e}(h) f_{c→e}(h^{-1} x^{-1} y_e)].

It automatically has mean 1 since x↦h^{-1}x^{-1}y_e is bijective. The same holds for the other two positions: for a fixed destination value, the two remaining letters are related by a bijection; fixing one of them and varying the destination makes the other range over G.

Outside the vertices with a special prior, the new message f_{v→e} is the product of the three incoming messages g_{e'→v}, e'≠e, normalized by its mean. A vertex's final belief is the normalized product of all four incoming messages. A synchronous round updates all constraints and then all variables. Messages at strongly informed vertices may be chosen arbitrarily, even as a function of all Y and the previous messages, provided they remain normalized densities. This avoids any assumption about a possibly vanishing normalizing factor at these vertices for inconsistent data.

## 2. Two exact inequalities at a constraint

Write f_b=1+u, f_c=1+v. The two linear terms in the average vanish by bijectivity and the zero means. Thus

    ||g-1||∞ ≤ ||u||∞ ||v||∞.

Moreover, even when one density is arbitrary, positivity and normalization give

    ||g-1||∞ ≤ min(||u||∞, ||v||∞).

For example, g(x)-1=E_h f_b(h)(f_c(T_x(h))-1). This weighted average has absolute value ≤||v||∞. Symmetry under the bijective change of variables gives the other bound.

In particular, a factor with at least one uniform incoming message sends a uniform message, regardless of the other message or the public value. This follows from the Latin property of the product; perfectness plays no role.

## 3. Geometric closure of the strong seeds

Host hypothesis (X): |V(J)|≥7|J|/4 for every nonempty constraint set J of size at most k. This hypothesis was used in the previous note `A5-localisation-reutilisations.md`, §2; here it is isolated as a deterministic assumption.

Start with a set S of s vertices at which messages are arbitrary. Assume 4s+2≤k. Build K from S by applying two operations while possible:

- If a constraint meets K in two vertices, add the third.
- If two constraints each meet K in one vertex and share a vertex outside K, add all of their vertices.

At each operation, record the constraints used in J. They then lie entirely inside K and cannot be counted again. We have |K|≤s+3|J|/2 and V(J)⊆K. The first possible step with |J|>4s would give |J|≤4s+2≤k, hence 7|J|/4≤s+3|J|/2, a contradiction. Thus |J|≤4s and |K|≤7s.

At termination, a constraint meets K in 0, 1 or 3 vertices. Every vertex outside K belongs to at most one constraint meeting K. These two properties suffice for the following proof; no result about Berge cycles or free words is used.

We now allow arbitrary messages at all vertices of K, even if the actual seeds were only in S. Variables outside K have a uniform prior and use the updates of §1.

## 4. Theorem: two-round contraction

Let δ_t be the maximum of ||f_{v→e}^{(t)}−1||∞ over messages leaving v∉K at time t. If this set is empty, the result is vacuous; one may set δ_t=0. Assume δ_0≤1/128. Then for every l≥0,

    δ_{2l+1} ≤ 3 δ_{2l},
    δ_{2l+2} ≤ 63 δ_{2l}²,
    δ_{2l} ≤ (63 δ_0)^(2^l)/63.

The bound is independent of n, y, the duration of the computation and the behavior of messages in K.

**Proof.** Consider an even time and write δ=δ_t≤1/128. Constraints disjoint from K receive all their messages from outside: by §2 their outgoing messages have deviation ≤δ². A boundary constraint, meeting K once, has another exterior incoming message when sending to the exterior: its deviation is ≤δ, even if the message coming from K is arbitrary.

For incoming densities 1−η_i≤g_i≤1+η_i, the normalized product has uniform deviation at most

    ∏_i (1+η_i)/(1−η_i) − 1.

This follows from the same bounds on the product and its mean; all densities used outside K are strictly positive.

Each exterior vertex has at most one boundary factor. Thus in the first round the product of three factors has deviation at most

    ((1+δ)/(1−δ)) ((1+δ²)/(1−δ²))² − 1 ≤ 3δ.

The last inequality follows from the numerator identity 2δ+4δ²+2δ^5 and the lower bound on the denominator for δ≤1/128. An exterior message sent *towards its boundary factor* excludes that factor from the product. It therefore satisfies the tighter bound

    ((1+δ²)/(1−δ²))³ − 1 ≤ 7δ².

In the second round, interior factors transmit deviations ≤(3δ)². A boundary factor sending to the exterior receives another exterior message directed towards that factor, with deviation ≤7δ². Its own outgoing message to the exterior thus has deviation ≤7δ², irrespective of the contribution from K. All factors received outside finally have deviation ≤9δ². The normalized product of three factors gives

    δ_{t+2} ≤ ((1+9δ²)/(1−9δ²))³ − 1 ≤ 63δ².

To justify the constants, for 0≤η≤9/128²,

    (((1+η)/(1−η))³−1)/η = (6+2η²)/(1−η)³ < 7

(the formula extends to η=0 by continuity). Likewise the coefficient in the first bound is (2+4δ+2δ⁴)/((1−δ)(1−δ²)²)<3. These inequalities were checked using exact fractions at the endpoints, since all the upper bounds are increasing. Now 63δ≤63/128<1/2, preserving the condition on δ and allowing induction. The last formula follows by iterating 63δ_{t+2}≤(63δ_t)². ∎

In particular, with δ_0=0, all exterior messages remain exactly uniform, even if the seeds are perfectly correct and the interior messages have access to a global oracle. For S=∅, uniform initialization is a fixed point for every public word; small perturbations return to that fixed point. This does not imply the absence of nonuniform fixed points: in particular, an exact witness gives consistent point-mass messages on an honest word.

## 5. Consequence for a decoder that samples from its beliefs

The normalized belief at an exterior vertex is the product of four factors. At a time when the outgoing exterior messages have maximum deviation δ_t, all incoming factors outside K have deviation ≤δ_t (since δ_t≤3/128<1). The belief thus has deviation ≤10δ_t, since

    (((1+η)/(1−η))⁴−1)/η = (8+8η²)/(1−η)⁴ < 10

for 0≤η≤3/128. Consequently each value in G has probability at most (1+10δ_t)/q ≤(1+30/128)/60<0.021. The number of rounds may be chosen arbitrarily. For the algorithm that samples its letters independently from these beliefs, conditional on everything that produced the beliefs, the number of correct letters outside K is therefore dominated by a binomial with parameters n−|K| and 0.021. We even grant the decoder all the correct letters in K. If s=o(n), then |K|=o(n), and the probability of reconstructing at least 0.55n letters is exp(−Ω(n)) by Chernoff. This holds for every fixed witness and its associated honest public word. The repair in the note on robust rigidity requires a much better approximation.

Caution: this consequence concerns independent sampling from the beliefs, or the exact absence of signal in uniform messages. Contraction in the infinity norm does not bound decoders that exploit the signs of arbitrarily small perturbations with unlimited precision, or that use Y separately to choose their letters. Nor does it apply to strongly nonuniform global initializations, arbitrary updates, or algorithms that produce new priors from the whole of Y. No general complexity result follows.

## 6. Status for P versus NP

The precise problem remains: for every host in a relevant family and every honest word, find a witness in polynomial time or, on a family satisfying the robust rigidity lemma, find an assignment close enough for repair. Robust rigidity guarantees this repair only for nonexceptional witnesses within its range of validity. To refute P=NP it would suffice to rule out all uniform polynomial-time algorithms, even on the planted distribution of good hosts; ruling out the propagation algorithm above does not suffice. To establish P=NP, one would have to solve all instances of the NP-complete membership problem (or produce a witness in polynomial time for all satisfiable words in this class), not just random hosts.

This pass tests a specific algorithm and identifies a structural reason why a weak local initialization fails to provide the first reliable letters. Geometry controls the strong seeds, but the contraction mechanism also applies to solvable and abelian groups, which admit efficient global algorithms in the cases in the repository. It therefore gives no separation specific to A5. A global computation that exploits the particular structure of the equations still has to be found or ruled out. No repository changes or Lean build. The only checks run were the rational arithmetic bounds; the general proof is on paper.

Context sources: `A5-propagation-cinq-points.md` (propagation after observing a point image), `A5-localisation-reutilisations.md` §2 (closure), HOST-MAP.md §§1.12–1.13, 3.7–3.8, PR #56: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/56 . No new literature search.

# Two independent hosts: only constant collisions, and the two-host doubled host

**Status: Theorem 10 is [paper, refereed by R9]. It says that for every finite group G and every
Δ ≥ 7, two independent Layers hosts whose indices are identified block by block have, w.h.p., no
collisions other than the constant pairs (h·1, h′·1) with h³ = h′³. All its ingredients are
[paper, refereed by R9]: Lemmas 1–3, 6 and 8, Corollary 7, Propositions 4 and 9. So is the
two-host statement for A₅: for g of order 5 (or 2) and every g′ ≠ g, the pinned system is
unsatisfiable w.h.p., for every v* at once. Lemma 11 (peelability in the Layers model),
Proposition 12 (the first moment is exponentially large for Δ ≤ 5) and Proposition 5 (the
universal exponent bound, not used by Theorem 10) are [paper, refereed by R9]. The variational
formula behind Proposition 5 is a sketch, checked numerically by R9. The AC⁰ bound for the
two-host doubled host H_ext(H, H′) is unconditional for A₅ and for Z₅ (§8), given `HOST-MAP.md`
§§2.1, 4.2–4.3 and Theorem 5.2 of `CIRCUIT-RUNGS.md`. For Z₃ it needs two distinct pins, and its
uniformity part is R9's sketch. Open: Δ = 6 for A₅, the one-host statement (NC_5′) and the
configuration model.** Written up on 2026-12-10. The theory is collaborator K2's.
Referee R9 re-derived every step and required the corrections that are included below. Where K2
and R9 differ, R9's version is given, and the repair is said. This file carries out the two-host
variant of `HOST-MAP.md` §4.7: (T1)–(T3) there are proved here, in the Layers model.
Statement numbers (Lemmas 1–3, 6, 8, 11, Propositions 4, 5, 9, 12, Corollary 7, Theorem 10) follow
K2's working notes, so that they match R9's review.

Tags, as in `HOST-MAP.md`:
- **[paper, refereed by R9]**: proved on paper by K2 and re-derived step by step by R9. Where R9
  repaired a statement, the repaired form is the one given and the repair is said.
- **[sketch]**: K2's argument, written down but not in full; how it was checked is said.
- **[sketch, R9]**: R9's own argument, given in outline; no further referee checked it.
- **[heuristic]**: a count or a reading, not a proof.
- **[checked]**: an exact or sampled computation with K2's code, run to detect reasoning errors;
  it does not replace the proofs. **[checked by R9]**: R9's own computation. The scripts and logs
  are in the working notes, not in the repository. Summary in §9.
- **[read]**: K2 read the cited text in this repository.
- **[open]**: not proved.

The deterministic core is in Lean (`lean/TwoHost.lean`, collaborator L2H): Lemma 6, Corollary 7,
Theorem 10 under joint expansion and no far collision, Lemma 11 through `Expands3` (pinned
uniformity, with a probability bound for Layers hosts), Lemma 1 as a factorisation over the layers,
and the cube fact for A₅. The probability bounds (Lemma 8, Propositions 4, 5, 9, 12) are not in
Lean. Nothing here is a lower bound against a strong circuit class. The AC⁰ bound of §8 holds for
Z₅ too, and for Z₃ with two pins, so it uses nothing specific to A₅.

## 0. Results in brief

Fix a finite group G, Q = |G|, n = 3q and Δ ≥ 1. A Layers host H is the union of Δ independent
uniform partitions of [n] into ordered triples (§1.1). Its m = Δq constraints are indexed by
(k, i) ∈ [Δ] × [q], and its host map is F_H(z)_{(k,i)} = z_a z_b z_c. H′ is an independent copy
on the same index set, identified block by block. A collision is a pair (z, z′) ∈ G^n × G^n with
F_H(z) = F_{H′}(z′). With pins v* ∈ [n] and g ≠ g′, it must also satisfy z_{v*} = g and
z′_{v*} = g′.

- **Only constant collisions (Theorem 10)** [paper, refereed by R9]. For Δ ≥ 7, with probability
  1 − O_Δ(n^{2−Δ}) − e^{−Ω(n)}, the collisions of (H, H′) are exactly the constant pairs
  (h·1, h′·1) with h³ = h′³.
  - So for every v* and every pin pair with g³ ≠ g′³ the pinned system is unsatisfiable. If
    g³ = g′³ it is satisfiable on every pair of hosts.
  - G enters only through the fibres of x ↦ x³. For A₅ these are {e} ∪ C₃ (21 elements) and 39
    singletons, so pins g of order 5 (or 2) with any g′ ≠ g are covered.
- **Rates** [paper, refereed by R9]. The failure probability O(n^{2−Δ}) comes from t = 2: two
  variables that share their triple in every block. For Z₅ this rate is optimal up to a constant
  [sketch, R9]. In expectation, for a fixed v* and g³ ≠ g′³, E #Coll = O(n^{1−Δ}) + e^{−Ω(n)}.
- **The first moment and its threshold** [paper, refereed by R9].
  - E #Coll factorises exactly over the Δ blocks and depends only on the two marginal count
    vectors (Lemma 1).
  - Dropping one coordinate per triple bounds the far region (Lemma 2, Proposition 4). Its
    asymptotic shadow is Φ ≤ (2 − Δ/3)·max(H(α), H(α′)) (Proposition 5), with equality at every
    subgroup-uniform profile.
  - So Δ = 7 (m > 2n) is exactly the first-moment threshold. Every structured family dies for
    Δ ≥ 7: subgroups, cosets, conjugacy classes, near-constant profiles. For Δ ≤ 5 the first
    moment is exponentially large (Proposition 12).
- **The corner and the pins** [paper, refereed by R9]. Near a constant corner, a collision has
  three properties (Lemma 6).
  - It forces h³ = h′³.
  - It puts v* among the deviations: this is where the pins act.
  - It makes the deviations a stopping set of the joint 6-uniform hypergraph of the two hosts.
  - A joint expansion property JE(θ) excludes such sets up to size θ_Δ n w.h.p. (Lemma 8).
- **Peelability** [paper, refereed by R9]. In the Layers model, w.h.p. every set of at most c_Δ n
  constraints has two private variables, with c_Δ = 9/(32e⁶Δ²) (Lemma 11).
- **The two-host doubled host** [paper, refereed by R9, given `HOST-MAP.md` §§2.1, 4.2–4.3 and
  Theorem 5.2 of `CIRCUIT-RUNGS.md`]. W.h.p. over (H, H′), the following holds for every v*,
  every g of order 5 and every g′ ≠ g.
  - The A₅ curriculum of H_ext(H, H′) has b_{g,g′} unsatisfiable and a ⌊c_Δ n⌋-uniform cut.
  - So every depth-h AC⁰ separator has size ≥ exp((c_Δ n)^{Ω(1/h)}) − poly(N).
  - The same holds for Z₅, and for Z₃ with two distinct pins (the cut part is [sketch, R9]).
  - **This is not the A₅ rung of `CIRCUIT-RUNGS.md` §10.** H_ext is not 3-uniform (arity 4, a
    degree-2 seam). It is the H_L template with expanders, which `HOST-MAP.md` §4.6 classes
    outside the rung.
- **Calibration** [paper; checked].
  - Z₃: every pin pair has g³ = g′³, so collisions always exist. On samples, the collisions over
    F₃ are exactly the constants.
  - Z₂ and Z₅, Δ ≥ 7: on samples the only collisions are the diagonal constants, consistent with
    Theorem 10.
  - Δ = 6: the abelian twins have at least 5 kernel dimensions [paper]. Both satisfiable and
    unsatisfiable v* occur [checked; checked by R9].
- **Numerics** [checked].
  - The variational exponent for Δ = 7, 8, 9, on 4507 profile pairs, never exceeds the bound of
    Proposition 5 (maximum excess 5·10⁻¹⁴).
  - Exact searches were run at n = 6 and CP-SAT at n = 9 and 12. Small n does not test the
    asymptotics.
  - The explicit constants are crude: the bounds of Theorem 10 drop below 10⁻² only for
    n ≳ 3.1·10⁵ at Δ = 7.
- **Open.** Δ = 6 for A₅; the one-host version (NC_5′) of `HOST-MAP.md` §4.5; the configuration
  model of `HOST-MAP.md` §1.1.

## 1. Setting

### 1.1 Hosts, and the identification of the two index sets

- **The Layers model.** A host is H = (σ_1, …, σ_Δ), with σ_k ∈ Sym([n]) i.i.d. uniform (positions
  → variables).
  - This is the model `Layers d q` of `lean/RegularRandom.lean` [read, docstring]. It is not the
    configuration model conditioned on simplicity of `HOST-MAP.md` §1.1.
  - The constraint of H with index (k, i) ∈ [Δ] × [q] is the ordered triple
    (σ_k(3i), σ_k(3i+1), σ_k(3i+2)), and m = Δq = Δn/3. Then
    F_H(z)_{(k,i)} = z_{σ_k(3i)} z_{σ_k(3i+1)} z_{σ_k(3i+2)}.
  - The uniform permutation also makes the order inside each triple uniform.
  - Each block k partitions the variables, every variable has degree exactly Δ, and the three
    variables of a constraint are distinct. Constraints may repeat across blocks; this is harmless
    here.
- **Two hosts.** H′ = (σ′_1, …, σ′_Δ) is an independent copy, on the same index set [Δ] × [q].
  - **The two index sets are identified block by block**: index (k, i) of H is compared with
    index (k, i) of H′. Lemmas 1 and 8 use this identification, and H_ext(H, H′) (§8.2) must use
    the same one. For an identification that mixes blocks, Lemma 1 is false (§2, remark).
  - The v*-constraint of H in block k sits at i_k = ⌊σ_k^{−1}(v*)/3⌋, and that of H′ at
    i′_k = ⌊σ′_k^{−1}(v*)/3⌋. These are independent and uniform on [q].
- **Collisions and pins.** Fix v* ∈ [n] and g ≠ g′ ∈ G, and let
  Coll(H, H′) := {(z, z′) ∈ G^n × G^n : z_{v*} = g, z′_{v*} = g′, F_H(z) = F_{H′}(z′)}. The
  two-host statement is Coll(H, H′) = ∅ w.h.p. It is the unsatisfiability of the right-hand side
  b_{g,g′} of the two-host doubled host (`HOST-MAP.md` §4.7; §8.2 here).

### 1.2 Words, count vectors, cube fibres

- **Words.** A word is w ∈ G^n, indexed by positions p ∈ [n].
  - Triple i is {3i, 3i+1, 3i+2}, and class r ∈ {0, 1, 2} is {3i + r : i < q}.
  - Π(w) ∈ G^q is defined by Π(w)_i := w_{3i} w_{3i+1} w_{3i+2}.
  - The block-k part of F_H(z) is Π(z∘σ_k).
- **Count vectors.** c(z) ∈ ℕ^G, with c_x(z) = #{v : z_v = x}.
  - Arr(c) := {w ∈ G^n : c(w) = c}, so |Arr(c)| = n!/∏_x c_x!.
  - h(z) is a majority value (a most frequent value), and a(z) := n − max_x c_x(z) is the
    deviation number.
  - The deviation set is A(z) := {v : z_v ≠ h(z)}; it is well defined if a(z) < n/2.
  - N_g(c) := #{z : z_{v*} = g, c(z) = c} = |Arr(c)|·c_g/n ≤ |Arr(c)|.
- **One-block collision probability.** P₁(c, c′) := Pr[Π(w) = Π(w′)] for independent
  w ~ Unif Arr(c) and w′ ~ Unif Arr(c′).
- **Cube fibres of A₅** [checked: exhaustive over A₅].
  - x³ = e for x ∈ {e} ∪ C₃ (21 elements), and x³ = x for the 15 involutions.
  - x ↦ x³ is a bijection of the generators of each Z₅ (x = (x³)², since x⁶ = x).
  - So x³ = y³ with x ≠ y iff x, y ∈ {e} ∪ C₃. There are ρ = 21² + 39 = 480 ordered pairs
    (h, h′) with h³ = h′³.
  - For g of order 2 or 5, g³ ≠ g′³ for every g′ ≠ g.

## 2. Exact reduction of the first moment

**Lemma 1 (factorisation)** [paper, refereed by R9]. For fixed z, z′ ∈ G^n,
Pr_{H,H′}[F_H(z) = F_{H′}(z′)] = P₁(c(z), c(z′))^Δ. Hence

  E #Coll(H, H′) = Σ_{c, c′} N_g(c) N_{g′}(c′) P₁(c, c′)^Δ.

*Proof.* By the block-by-block identification, the event is ∩_k {Π(z∘σ_k) = Π(z′∘σ′_k)}, and the
pairs (σ_k, σ′_k) are independent over k. The map σ ↦ z∘σ from Sym([n]) onto Arr(c(z)) has all
fibres of size ∏_x c_x(z)!, so z∘σ_k is uniform on Arr(c(z)). Likewise z′∘σ′_k is uniform on
Arr(c(z′)), independently. ∎

*Remarks.*
- **Only the marginal counts matter.** Because the hosts are independent, the joint profile of
  (z, z′) plays no role: only the two marginal count vectors matter, and the pins enter only
  through N_g and N_{g′}. For one host the joint profile matters, and the first moment is a
  Bethe-type problem on G²-labels (`HOST-MAP.md` §8). This is what makes the two-host statement
  tractable.
- **The identification matters** (R9's remark; the example is K2's). For an identification of the
  two index sets that mixes blocks, the factorisation fails. Example [paper; checked by R9, exact
  enumeration]: G = Z₂ (written additively), n = 6, q = 2, Δ = 2, and z = z′ with exactly two
  coordinates equal to 1.
  - In one block both triple sums are 0 if the two 1s share a triple (probability 6/15 = 2/5),
    and both are 1 otherwise.
  - Block by block, the collision probability is P₁² = ((2/5)² + (3/5)²)² = 169/625.
  - Now, with indices written (block, triple) and 1-based, keep (1, 1) ↔ (1, 1) and
    (2, 1) ↔ (2, 1), but compare H-index (1, 2) with H′-index (2, 2), and H-index (2, 2) with
    H′-index (1, 2). Let a, b be the common outputs of the two blocks of H, and c, d those of H′.
    The event is (a, a, b, b) = (c, d, d, c), that is a = b = c = d, of probability
    (2/5)⁴ + (3/5)⁴ = 97/625.
  - Lemma 8 also uses the block structure: in block k, the deviation positions of both hosts are
    compared inside the same q triples.

[checked] Lemma 1 against Monte Carlo, for S₃ at n = 6 with two fixed distinct pins. The Monte
Carlo average uses exhaustive collision counts on random host pairs.

| Δ | exact E #Coll (Lemma 1) | Monte Carlo        | host pairs |
|---|-------------------------|--------------------|------------|
| 3 | 5641.8                  | 5667.8 ± 31.5      | 3000       |
| 4 | 347.03                  | 345.8 ± 3.2        | 3000       |
| 7 | 0.2254                  | 0.2500 ± 0.0116    | 3000       |
| 7 | 0.2254                  | 0.2336 ± 0.0081    | 10⁴        |

## 3. The far region: a universal bound

**Lemma 2 (drop one coordinate per triple)** [paper, refereed by R9]. For all count vectors c, c′,

  P₁(c, c′) ≤ S(c′)^{1/3} |Arr(c′)|^{−1/3}.

Here S(c′) is the number of split types e = (e⁰, e¹, e²) of words of Arr(c′), where e^r is the
count vector of the class-r letters. S(c′) ≤ C(q+Q−1, Q−1)² ≤ (q+1)^{2(Q−1)}. By symmetry,
P₁(c, c′) ≤ (q+1)^{2(Q−1)/3} · max(|Arr(c)|, |Arr(c′)|)^{−1/3}.

*Proof.*
- Let K := #{(w, w′) ∈ Arr(c) × Arr(c′) : Π(w) = Π(w′)}, so P₁ = K/(|Arr c||Arr c′|). For a count
  vector d with |d| = q, let M(d) = q!/∏ d_x!, the number of words of length q with counts d.
- Fix y ∈ G^q, a split type e and a class r₃, and let {r₁, r₂} be the two other classes. A word w′
  with Π(w′) = y is determined by its letters in classes r₁ and r₂: in each triple, the third
  letter is forced by y_i and latinity (for example w′_{3i+1} = w′_{3i}^{−1} y_i w′_{3i+2}^{−1}).
- Hence #{w′ : split type e, Π(w′) = y} ≤ M(e^{r₁}) M(e^{r₂}). Taking the best r₃, this is at most
  the minimum of the three products, which is ≤ (M(e⁰) M(e¹) M(e²))^{2/3}.
- Sum over w ∈ Arr(c) (with y = Π(w)) and over e, then apply Hölder
  (Σ_e x_e^{2/3} ≤ S^{1/3}(Σ_e x_e)^{2/3}):

    K ≤ |Arr(c)| Σ_e (∏_r M(e^r))^{2/3} ≤ |Arr(c)| S(c′)^{1/3} (Σ_e ∏_r M(e^r))^{2/3}
      = |Arr(c)| S(c′)^{1/3} |Arr(c′)|^{2/3}.

  The last step holds because every word of Arr(c′) has exactly one split type, so
  Σ_e ∏_r M(e^r) = |Arr(c′)|.
- A split type is fixed by (e⁰, e¹), each a count vector of sum q, and
  C(q+Q−1, Q−1) = ∏_{i=1}^{Q−1}(q+i)/i ≤ (q+1)^{Q−1}. ∎

**Lemma 3** [paper, refereed by R9]. |Arr(c)| ≥ C(n, a(c)): choose the positions of the majority
letter. For 1 ≤ s ≤ ⌈n/Q⌉ and a(c) ≥ s, |Arr(c)| ≥ C(n, s). Indeed max_x c_x ≥ ⌈n/Q⌉, so
s ≤ a(c) ≤ n − ⌈n/Q⌉ ≤ n − s, and C(n, ·) is unimodal.

**Proposition 4 (far region)** [paper, refereed by R9]. Let Δ ≥ 7 and 1 ≤ s ≤ ⌈n/Q⌉. Then

  E #{(z, z′) ∈ Coll : max(a(z), a(z′)) ≥ s} ≤ (n+1)^{2(Q−1)} (q+1)^{2(Q−1)Δ/3} C(n, s)^{−(Δ−6)/3}.

*Proof.*
- By Lemma 1 and Lemma 2, the left side is a sum over (c, c′) with max(a(c), a(c′)) ≥ s of
  N_g(c) N_{g′}(c′) P₁^Δ ≤ |Arr c||Arr c′| (q+1)^{2(Q−1)Δ/3} A^{−Δ/3}, where
  A := max(|Arr c|, |Arr c′|).
- Since |Arr c||Arr c′| ≤ A² and 2 − Δ/3 = −(Δ−6)/3 < 0, each term is at most
  (q+1)^{2(Q−1)Δ/3} A^{−(Δ−6)/3}. By Lemma 3 this is ≤ (q+1)^{2(Q−1)Δ/3} C(n, s)^{−(Δ−6)/3}.
- There are at most C(n+Q−1, Q−1)² ≤ (n+1)^{2(Q−1)} pairs (c, c′). ∎

The pins are not used: N_g(c) is bounded by |Arr(c)|, so the same bound holds for all pairs
(z, z′). For A₅, 2(Q−1) = 118. With s = ⌈θn/2⌉ the right side is
exp(−((Δ−6)/3) h(θ/2) n + O(log n)), where h is the binary entropy.

### 3.1 The variational form, and why every structured family dies

Theorem 10 does not use this subsection.

**The exponent** [sketch]. Let α, α′ be profiles (distributions on G), with c/n → α and
c′/n → α′. The method of types gives (1/n) log [N_g(c) N_{g′}(c′) P₁(c,c′)^Δ] → Φ(α, α′), where

  Φ(α, α′) = (1 − Δ)(H(α) + H(α′)) + (Δ/3) Ψ(α, α′),
  Ψ(α, α′) = max { H(τ) + H(τ′) − H(ν) : τ, τ′ ∈ 𝒫(G³), (τ₁+τ₂+τ₃)/3 = α,
                    (τ′₁+τ′₂+τ′₃)/3 = α′, π_*τ = π_*τ′ = ν },  π(x₁, x₂, x₃) = x₁x₂x₃.

- τ is the empirical law of the q ordered triples of w, and
  Pr[type τ] = (q!/∏(qτ_t)!)/|Arr(c)| ≈ e^{q(H(τ) − 3H(α))}.
- P₁ = Σ_ν (number of y of type ν)·p_c(y) p_{c′}(y).

Here Φ is the exponent that `HOST-MAP.md` §4.7 (T1) calls Ψ. Its Ψ is not the inner entropy
problem Ψ above.

**The dual** [sketch; R9 checked it numerically, primal–dual gap ≤ 3·10⁻⁷]. H(τ) and the
conditional entropy H(τ′) − H(π_*τ′) are concave and the constraints are linear, so minimax gives

  Ψ(α, α′) = min_{λ, λ′ ∈ ℝ^G} [ log Σ_{y∈G} A_λ(y) A_{λ′}(y) − 3⟨λ, α⟩ − 3⟨λ′, α′⟩ ],
  A_λ(y) := Σ_{x₁x₂x₃ = y} e^{λ(x₁)+λ(x₂)+λ(x₃)}.

For A₅ this is a convex problem in dimension 120, and any λ gives an upper bound on Ψ.

**Proposition 5 (universal exponent bound)** [paper, refereed by R9; not used by Theorem 10].
For all α, α′:

  Φ(α, α′) ≤ min(H(α), H(α′)) + (1 − Δ/3) max(H(α), H(α′)) ≤ (2 − Δ/3) · max(H(α), H(α′)).

Equality holds throughout at α = α′ = u_K (uniform on a subgroup K), and at α = α′ = u_{xK} for
x ∈ N_G(K) (normaliser cosets). There Φ = (2 − Δ/3) log|K|.

*Proof.*
- Let X ~ τ and X′ ~ τ′. By subadditivity and concavity, H(τ) ≤ Σ_i H(τ_i) ≤ 3H(α).
- X′ is a function of (X′_i, X′_j, π(X′)) for any two coordinates i ≠ j. So
  H(τ′) − H(ν) = H(X′ | π(X′)) ≤ H(X′_i, X′_j) ≤ H(τ′_i) + H(τ′_j). Averaging over the three
  pairs gives ≤ (2/3) Σ_i H(τ′_i) ≤ 2H(α′).
- So Ψ ≤ 3H(α) + 2H(α′), and symmetrically Ψ ≤ 2H(α) + 3H(α′). Hence
  Ψ ≤ 2(H + H′) + min(H, H′); insert this in Φ.
- Equality at u_K: τ = τ′ = u_{K³} and ν = u_K give Ψ = 5 log|K|.
- For x ∈ N(K), (xK)³ = x³K, so τ = τ′ = u_{(xK)³} and ν = u_{x³K} give the same. ∎

This is the asymptotic shadow of Lemma 2, and it is tight: the subgroup-uniform profiles attain
it. That is why Δ = 7 (m > 2n) is exactly the first-moment threshold. Given the formula for Φ,
Proposition 5 is the variational inequality (T2) of `HOST-MAP.md` §4.7 in the Layers model:
Φ < 0 away from the constant corners for Δ ≥ 7. Theorem 10 uses the finite-n bound of
Proposition 4 instead. Consequences:
- **Subgroups, the Z₃-twist, the A₄-family.** Profiles supported in or near a subgroup K
  contribute about |K|^{(2−Δ/3)n} → 0 for Δ ≥ 7, for every K ∈ {Z₂, Z₃, V₄, Z₅, S₃, D₅, A₄, A₅}.
  The Z₃-twist and the A₄-quotient family of `HOST-MAP.md` §§1.2 and 1.5 are one-host
  phenomena: they use the same σ for z and z′. Across two independent hosts no twist exists,
  since Lemma 1 sees only marginal counts.
- **Cosets and classes.** These are below the bound, numerically far below (§9.2).
- **Near-constant profiles.** As H(α), H(α′) → 0, Φ → 0. The only zero-exponent points are the
  corners (δ_h, δ_{h′}). Φ(δ_h, δ_{h′}) = 0 if h³ = h′³, and −∞ otherwise, since there is then no
  common product law. A sub-exponential analysis is needed there (§4).

## 4. The near-constant corner: pins and joint expansion

For A ⊆ [n], let T_H(A) := {indices j : vars_H(j) ∩ A ≠ ∅} ⊆ [Δ] × [q]. Define T_{H′}(A′) in the
same way, with the same index set.

**Lemma 6 (structure of near-constant collisions)** [paper, refereed by R9]. Let
(z, z′) ∈ G^n × G^n with F_H(z) = F_{H′}(z′) and t := a(z) + a(z′) < q. Put h = h(z), h′ = h(z′),
A = A(z) and A′ = A(z′); these are well defined since a < n/2.
1. h³ = h′³.
2. If moreover z_{v*} = g, z′_{v*} = g′ and g³ ≠ g′³, then v* ∈ A ∪ A′. In particular
   (A, A′) ≠ (∅, ∅) and t ≥ 1.
3. Every index j ∈ T_H(A) ∪ T_{H′}(A′) satisfies |A ∩ vars_H(j)| + |A′ ∩ vars_{H′}(j)| ≥ 2.
   Consequently 2 |T_H(A) ∪ T_{H′}(A′)| ≤ Δ t, and t ≠ 1.

Items 1 and 3 do not use the pins.

*Proof.*
- (1) |T_H(A) ∪ T_{H′}(A′)| ≤ Δt < Δq = m, so some index j meets neither A (in H) nor A′ (in H′).
  There F_H(z)_j = h³ and F_{H′}(z′)_j = h′³.
- (2) Otherwise z_{v*} = h and z′_{v*} = h′, that is h = g and h′ = g′, and (1) gives g³ = g′³.
- (3) Suppose j meets A in exactly one variable and A′ in none. Then F_H(z)_j is hhh with one
  factor replaced by some x ≠ h, which differs from h³ by latinity, while
  F_{H′}(z′)_j = h′³ = h³: a contradiction. The other case is symmetric.
- Every variable lies in exactly Δ constraints of each host, so the total number of incidences is
  Δ(|A| + |A′|) = Δt, and each touched index uses at least 2 of them. t = 1 would give a touched
  index with exactly one incidence. ∎

So a near-constant collision is supported on a **stopping set of the joint hypergraph**. Its
vertices are the 2n copies {z_v} ⊔ {z′_v}, and its hyperedges are the m index sets
vars_H(j) ⊔ vars_{H′}(j); it is 6-uniform and Δ-regular. With pins as in (2), the stopping set
contains a copy of v*. This is the precise form of "deviations on few coordinates must match
across two independent hosts" (`HOST-MAP.md` §4.7 (T3)).

**Definition (joint expansion JE(θ)).** For all A, A′ ⊆ [n] with 1 ≤ |A| + |A′| ≤ θn:
2 |T_H(A) ∪ T_{H′}(A′)| > Δ (|A| + |A′|).

**Corollary 7 (near region, deterministic)** [paper, refereed by R9]. If θ < 1/3 and (H, H′)
satisfies JE(θ), then every (z, z′) with F_H(z) = F_{H′}(z′) and a(z) + a(z′) ≤ θn is a constant
pair (h·1, h′·1) with h³ = h′³. In particular, if g³ ≠ g′³, no such pair lies in Coll(H, H′).
This is Lemma 6, applied with t ≤ θn < q.

*Reading.* The smallest instances are the picture of `HOST-MAP.md` §4.7 (T3). Take t = 2 with
A′ = {v*} and A = {u}. JE asks that the Δ indices of v* in H′ are not exactly the Δ indices of
some variable u in H; this fails with probability ≤ n q^{−Δ}. Cube injectivity on elements of
order 5 is item 2 of Lemma 6.

**Lemma 8 (JE holds w.h.p.)** [paper, refereed by R9; rate repaired by R9]. Let Δ ≥ 3,
γ_Δ := 2e(3e)^{Δ/2} and x_t := γ_Δ (t/n)^{Δ/2−1}. For θ ≤ 1/3,

  Pr[¬JE(θ)] ≤ Σ_{t=2}^{⌊θn⌋} t^Δ x_t^t.

With θ_Δ := min((4γ_Δ)^{−2/(Δ−2)}, 2/Q), this is O(n^{2−Δ}).

*Proof.*
- t = 1 never violates JE: a single vertex touches Δ indices, each once, and 2Δ > Δ.
- Fix (A, A′) with |A| = a, |A′| = a′ and t = a + a′ ≥ 2. In block k, D_k := σ_k^{−1}(A) is a
  uniform a-subset of [n] and D′_k := σ′_k^{−1}(A′) a uniform a′-subset. All of these are
  independent over k and between the hosts.
- Let U_k ⊆ [q] be the set of triples meeting D_k ∪ D′_k. By the block-by-block identification,
  |T_H(A) ∪ T_{H′}(A′)| = Σ_k |U_k|.
- For a fixed U ⊆ [q] with |U| = u,
  Pr[D_k, D′_k ⊆ positions of U] = (C(3u,a)/C(n,a))(C(3u,a′)/C(n,a′)) ≤ (3u/n)^t = (u/q)^t.
  So Pr[|U_k| = u] ≤ C(q,u)(u/q)^t ≤ (eq/u)^u (u/q)^t = e^u (u/q)^{t−u} ≤ e^u (t/q)^{t−u}.
- Take a tuple (u_1, …, u_Δ) ∈ [1,t]^Δ with Σu_k ≤ Δt/2. Since t ≤ q,
  ∏_k ≤ e^{Σu}(t/q)^{Δt − Σu} ≤ (et/q)^{Δt/2}. There are at most t^Δ tuples, so
  Pr[2 Σ_k |U_k| ≤ Δt] ≤ t^Δ (3et/n)^{Δt/2}.
- The number of pairs (A, A′) with |A| + |A′| = t is C(2n, t) ≤ (2en/t)^t. Multiply and sum over t,
  using (2en/t)^t (3et/n)^{Δt/2} = [2e(3e)^{Δ/2} (t/n)^{Δ/2−1}]^t = x_t^t.
- **The order.** For t ≤ θ_Δ n, x_t ≤ γ_Δ θ_Δ^{(Δ−2)/2} ≤ 1/4. Split the sum.
  - t = 2: 2^Δ x_2² = 2^Δ γ_Δ² (2/n)^{Δ−2} = O(n^{2−Δ}).
  - t = 3: 3^Δ γ_Δ³ (3/n)^{3(Δ−2)/2} = O(n^{−3(Δ−2)/2}).
  - 4 ≤ t ≤ √n: x_t ≤ ε_n := γ_Δ n^{−(Δ−2)/4}. Once ε_n ≤ 1/4,
    Σ t^Δ ε_n^t ≤ ε_n⁴ Σ_{t≥4} t^Δ 4^{−(t−4)} = O(ε_n⁴) = O(n^{2−Δ}).
  - √n < t ≤ θ_Δ n: each term is ≤ n^Δ 4^{−√n}, so these sum to ≤ n^{Δ+1} 4^{−√n}. ∎

*The order is sharp.* JE fails as soon as two variables u ≠ w lie in a common triple in every block
of H (A = {u, w}, A′ = ∅, |T_H(A)| = Δ). The expected number X of such pairs is C(n, 2)(2/(n−1))^Δ ≍
2^{Δ−1} n^{2−Δ}, and Pr[X ≥ 1] ≥ E X − E[X(X−1)]/2 = (1 − o(1)) E X: ordered pairs of disjoint pairs
contribute O(n^{4−2Δ}), and pairs sharing a variable (u, w, w′ in one triple in every block)
contribute O(n^{3−2Δ}). So Pr[¬JE(θ)] ≍ n^{2−Δ}. [checked] At Δ = 7, log₁₀ of the bound is −8.54,
−13.54 and −18.54 at n = 10⁴, 10⁵ and 10⁶: a slope of −5 per decade.

**Proposition 9 (near region in expectation)** [paper, refereed by R9; rate repaired by R9]. Let
θ′_Δ := min((4(Q−1)γ_Δ)^{−2/(Δ−2)}, 2/Q), and let ρ be the number of pairs (h, h′) with
h³ = h′³ (480 for A₅). If g³ ≠ g′³,

  E #{(z, z′) ∈ Coll : a(z) + a(z′) ≤ θ′_Δ n} ≤ (ρ/n) Σ_{t=2}^{⌊θ′n⌋} t^{Δ+1} ((Q−1)x_t)^t
                                               = O(n^{1−Δ}).

Without pins, the expected number of non-constant pairs with F_H(z) = F_{H′}(z′) and
a(z) + a(z′) ≤ θ′_Δ n is ≤ ρ Σ_{t=2}^{⌊θ′n⌋} t^Δ ((Q−1)x_t)^t = O(n^{2−Δ}).

*Proof.*
- For a near pair, the collision event is contained in {2|T_H(A) ∪ T_{H′}(A′)| ≤ Δt} by Lemma 6
  (3). If h³ ≠ h′³ its probability is 0, by Lemma 6 (1). A and A′ are fixed sets, so the
  probability is ≤ t^Δ (3et/n)^{Δt/2}, as in Lemma 8.
- Count pinned pairs with majorities (h, h′) and deviation numbers (a, a′). By Lemma 6 (2), v* is
  a deviation of z or of z′ with prescribed value. That costs a factor
  C(n−1, a−1)/C(n, a) = a/n ≤ t/n, so the count is ≤ (t/n) C(n,a) C(n,a′) (Q−1)^t.
- Σ_{a+a′=t} C(n,a)C(n,a′) = C(2n,t). Sum over the ρ pairs (h, h′) and over t ≥ 2. Without pins,
  drop the factor t/n.
- **The orders.** For t ≤ θ′_Δ n, (Q−1)x_t ≤ 1/4. Split the sum as in Lemma 8; R9 wrote out the
  unpinned case.
  - t = 2: (ρ/n) 2^{Δ+1} (Q−1)² γ_Δ² (2/n)^{Δ−2} = O(n^{1−Δ}), and without pins O(n^{2−Δ}).
  - t = 3: O(n^{−1−3(Δ−2)/2}), and without pins O(n^{−3(Δ−2)/2}).
  - 4 ≤ t ≤ √n: (Q−1)x_t ≤ (Q−1)ε_n ≤ 1/4 for large n, and the sum is
    O((1/n)((Q−1)ε_n)⁴) = O(n^{1−Δ}), and without pins O(n^{2−Δ}).
  - √n < t ≤ θ′_Δ n: at most ρ n^{Δ+2} 4^{−√n}. ∎

[checked] The one-block form of Lemma 6 (3) was compared with the exact P₁ on every near-constant
test pair at n = 6 and 9. Write T₁(D) for the triples met exactly once by the deviation positions
D of one side, and T(D′) for the triples met by those of the other side. The bound compared was
P₁ ≤ Pr[T₁(D) ⊆ T(D′), T₁(D′) ⊆ T(D)] ≤ C(q, ⌊t/2⌋)(⌊t/2⌋/q)^t, and it held in every case.

## 5. Main theorem

**Theorem 10 (two independent hosts have only constant collisions)** [paper, refereed by R9;
statement repaired by R9]. Let G be a finite group, Q = |G|, Δ ≥ 7 and n = 3q. Let H, H′ be
independent Layers hosts, with their indices identified block by block (§1.1). Put
γ_Δ = 2e(3e)^{Δ/2}, θ = θ_Δ = min((4γ_Δ)^{−2/(Δ−2)}, 2/Q), and θ′ = θ′_Δ (Proposition 9).

(a) With probability at least

  1 − O_Δ(n^{2−Δ}) − (n+1)^{2(Q−1)} (q+1)^{2(Q−1)Δ/3} C(n, ⌈θn/2⌉)^{−(Δ−6)/3},

  {(z, z′) ∈ G^n × G^n : F_H(z) = F_{H′}(z′)} = {(h·1, h′·1) : h³ = h′³}.

  On this event, the pinned system is unsatisfiable for every v* ∈ [n] and every (g, g′) with
  g³ ≠ g′³. If g³ = g′³, then (g·1, g′·1) ∈ Coll(H, H′) on every pair of hosts.

(b) For a fixed v* and g³ ≠ g′³:

  E #Coll(H, H′) ≤ O(n^{1−Δ}) + (n+1)^{2(Q−1)} (q+1)^{2(Q−1)Δ/3} C(n, ⌈θ′n/2⌉)^{−(Δ−6)/3} → 0.

  Without pins, the expected number of non-constant pairs with F_H(z) = F_{H′}(z′) is
  O(n^{2−Δ}) + e^{−Ω(n)}.

For A₅ the hypothesis g³ ≠ g′³ covers g of order 2 or 5 with any g′ ≠ g, and g ∈ {e} ∪ C₃ with
g′ of order 2 or 5. The far term is < 10⁻² only for n ≳ 3·10⁵ at Δ = 7 (§5.2).

*Proof.*
- **(a)** Let (z, z′) satisfy F_H(z) = F_{H′}(z′), and put t = a(z) + a(z′).
  - If t ≤ θn (< q), Lemma 6 (1) and (3), which do not use pins, give h³ = h′³. If moreover
    (A, A′) ≠ (∅, ∅), they give 2|T_H(A) ∪ T_{H′}(A′)| ≤ Δt, contradicting JE(θ). So A = A′ = ∅,
    and (z, z′) is the constant pair (h·1, h′·1) with h³ = h′³.
  - If t > θn, then max(a(z), a(z′)) ≥ ⌈θn/2⌉, and ⌈θn/2⌉ ≤ ⌈n/Q⌉ because θ ≤ 2/Q. The proof of
    Proposition 4 does not use the pins, so the expected number of all such pairs is at most the
    displayed far term. Apply Markov.
  - Lemma 8 bounds Pr[¬JE(θ)] by O(n^{2−Δ}).
  - The pinned statements follow: a constant pair (h·1, h′·1) has (z_{v*}, z′_{v*}) = (h, h′) with
    h³ = h′³. And F_H(g·1) = (g³, …, g³) = F_{H′}(g′·1) on every pair of hosts.
- **(b)** Use Proposition 9 for t ≤ θ′n, and Proposition 4 with s = ⌈θ′n/2⌉ for t > θ′n. ∎

*Remarks.*
- **All v* at once.** JE(θ) does not depend on v* or on the pins, and the far term was bounded
  for all pairs. So (a) is uniform: w.h.p. no v* and no pin pair with g³ ≠ g′³ admits a
  collision.
- **Every finite group.** G enters only through the fibres of x ↦ x³: Lemmas 2, 3, Proposition 4
  and Lemma 8 use only latinity, and Lemma 6 uses the cube map.
- **What was repaired** (R9).
  - The statement now names the Layers model, the block-by-block identification and every
    finite group.
  - (a) has the rate O(n^{2−Δ}); K2 had written O(n^{−(Δ−2)/2}). The bound x_t ≤ ε_n, used for
    every small t, lost a factor; splitting off t = 2 and t = 3 gives the sharp order.
  - (b) has O(n^{1−Δ}) in place of O(n^{−Δ/2}) for the pinned near region. The unpinned split
    into t = 2, t = 3 and 4 ≤ t ≤ √n is written out (Proposition 9).

### 5.1 The rate is optimal for Z₅ [sketch, R9]

Let G = Z₅, written additively, so that the cube map is x ↦ 3x, which is injective.
- With probability ≍ 2^{Δ−1} n^{2−Δ} (expectation and second moment, as after Lemma 8), two
  variables u ≠ w share their triple in all Δ blocks of H (§4, after Lemma 8).
- On that event, take z = h·1 except z_u = x and z_w = 2h − x (x ≠ h), and z′ = h·1. Every
  triple through u and w has sum x + (2h − x) + h = 3h, and every other triple also sums to 3h.
  So (z, z′) is a non-constant collision.
- With v* = u, g = x and g′ = h, it is a pinned collision with g ≠ g′, and hence g³ ≠ g′³.
- So the rate O(n^{2−Δ}) of (a) is optimal up to a constant, both for "only constant collisions"
  and for "unsatisfiable for every v*".
- For a fixed v*, the same event has probability ≍ 2^Δ n^{1−Δ}, which matches (b).

### 5.2 Explicit constants (A₅, Q = 60)

[checked: numerical evaluation of the bounds of Theorem 10; n₀ by bisection over multiples of 3.
R9's bisection gives the same six values.]

| Δ | θ_Δ (JE) | θ′_Δ (E) | far rate ((Δ−6)/3)h(θ_Δ/2) | n with bound ≤ 10⁻² (w.h.p. / E) |
|---|----------|----------|------------------------------|----------------------------------|
| 7 | 0.01545  | 0.00302  | 0.0151 n                     | 3.1·10⁵ / 1.39·10⁶               |
| 8 | 0.02183  | 0.00561  | 0.0401 n                     | 1.17·10⁵ / 4.08·10⁵              |
| 9 | 0.02793  | 0.00871  | 0.0735 n                     | 6.6·10⁴ / 1.91·10⁵               |

The failure probability of JE alone is already ≤ 10^{−8.5} at n = 10⁴ (Δ = 7). The large n₀
comes from the polynomial prefactor of Proposition 4 (n^{118}·q^{275} at Δ = 7). That prefactor
is an artefact of summing over all type pairs, and of Hölder over split types.

### 5.3 What exactly the pins do

- **Without pins**, the ρ constant pairs (h·1, h′·1) with h³ = h′³ (480 for A₅) collide on every
  host pair, so the first moment is ≥ ρ. These are the corners Φ = 0 of §3.1.
- **With pins** (g, g′) with g³ ≠ g′³:
  - Every collision near a corner has v* among its deviations (Lemma 6 (2)).
  - One deviation alone is visible at its Δ indices (latinity), so at least 2 deviations are
    needed. They must occupy common indices, in all Δ blocks, of both hosts (Lemma 6 (3)).
  - JE says that sets of up to θn vertices of the joint hypergraph never do this.
  - In expectation, the pin costs a factor t/n, and the matching costs (t/n)^{(Δ/2)t}.
- **The cube condition is sharp.** With g³ = g′³, the corner (g, g′) itself is a collision. For
  A₅ this happens exactly when g, g′ ∈ {e} ∪ C₃, the union of the Z₃ subgroups: the two-host
  shadow of the Z₃-twist.
- **Contrast with one host.** For one host, (NC_5) fails at every v* in the position classes
  P1 ∪ P3 of `HOST-MAP.md` §1.4. With two independent hosts, Theorem 10 gives unsatisfiability for
  every v*, since position classes of H and H′ do not align.

## 6. Below the threshold: Δ ≤ 6

**Proposition 12 (lower bound)** [paper, refereed by R9]. For every Δ and n ≥ n₁(Q),

  E #Coll(H, H′) ≥ Q^{(2−Δ/3)n} / (16 Q² (n+1)^{Q−1}).

*Proof.*
- For c = c′, Cauchy–Schwarz gives P₁(c, c) = Σ_y p_c(y)² ≥ 1/#supp(p_c) ≥ Q^{−q}.
- Restrict Lemma 1 to c = c′ with c_g, c_{g′} ≥ n/(2Q). Then N_g(c) = |Arr c|·c_g/n ≥ |Arr c|/(2Q),
  and the same holds for g′.
- By Chernoff, these c carry Σ|Arr c| ≥ Q^n/2 for n ≥ n₁. By Cauchy–Schwarz over at most
  (n+1)^{Q−1} vectors, Σ_c |Arr c|² ≥ Q^{2n}/(4(n+1)^{Q−1}).
- So E ≥ Q^{2n} Q^{−Δq}/(16Q²(n+1)^{Q−1}). ∎

- **Δ ≤ 5.** The first moment grows like Q^{(2−Δ/3)n}, so the first-moment method cannot work.
  Collisions are expected [heuristic: a second moment would be needed].
- **Δ = 6** [open].
  - Φ ≤ 0 everywhere, with equality at u_G and at every u_K.
  - Proposition 12 gives E ≥ 1/(16Q²(n+1)^{Q−1}), and the proof of Proposition 4 gives
    E ≤ n^{O(1)}. This is inconclusive.
  - For the abelian twins, see §7.3: Z₃ is always satisfiable, and Z₂ and Z₅ are satisfiable at a
    typical v* on samples.
  - A₅ is perfect, so the block-sum invariants of §7.3, which factor through G^{ab}, do not exist
    for it. If two-host unsatisfiability holds for A₅ at Δ = 6, it is not for a reason shared
    with the abelian twins.

## 7. Calibration

### 7.1 General finite groups [paper, refereed by R9]

Theorem 10 holds for every finite group. Lemmas 1–3 and Propositions 4 and 5 use only latinity of
the triple product, and the corner analysis uses the cube map. For Δ ≥ 7, the only first-moment
survivors are the constant pairs (h, h′) in a common cube fibre. The pins remove them iff
g³ ≠ g′³.

### 7.2 The Z₃ twin: the first moment fails, and collisions always exist [paper; checked]

- Over Z₃, written additively, x³ = 3x = 0 for every x. So every pin pair (g, g′) has g³ = g′³, and
  (g·1, g′·1) is a collision on every pair of hosts.
- In linear-algebra terms, the collisions are the kernel of the F₃-matrix [M | −M′], of size
  m × 2n.
- [checked] Kernel dimension and the projection on (z_{v*}, z′_{v*}), over 6 host pairs for each
  n ∈ {30, 60, 150} and Δ ∈ {7, 8, 9}.
  - The kernel has dimension exactly 2, spanned by (1, 0) and (0, 1), the two constant vectors.
    So the intersection of the two images is exactly what the constants give, as Theorem 10(a)
    predicts.
  - The projection has rank 2, so every pin pair is satisfiable.

### 7.3 Z₂ and Z₅, where the cube map is injective [checked; paper for the block sums]

- **Δ ≥ 7: consistent with Theorem 10 on samples.** [checked] The same computation over F₂ and
  F₅, on 2 × 3 × 3 × 6 = 108 host pairs.
  - The kernel has dimension exactly 1, spanned by the diagonal constant (1, 1): z ≡ z′ ≡ h, the
    corner h = h′.
  - The projection on the pinned coordinates has rank 1, so every pin pair with g ≠ g′ is
    unsatisfiable.
  - There is one exception: at n = 30, Δ = 7, a two-dimensional F₂-kernel occurred once, still
    with projection rank 1. This is small n.
- **Δ = 6: the block sums** [paper]. In each block the triples partition the variables. So for
  abelian G, Σ_{j ∈ block k} F_H(z)_j = Σ_v z_v for every k, and the Δ block sums of the rows of
  [M | −M′] coincide.
  - Hence rank [M | −M′] ≤ m − (Δ − 1) = 2n − 5 at Δ = 6, and dim ker [M | −M′] ≥ 5.
  - For Δ = 7 this only gives rank ≤ 7n/3 − 6, which is harmless.
  - Z₃ is always satisfiable, through the constants (§7.2).
- **Δ = 6: Z₂ and Z₅** [checked; checked by R9; heuristic].
  - [checked] For most sampled host pairs, at the tested v* = 0, the projection on (z_{v*},
    z′_{v*}) has rank 2, so every pin pair is satisfiable. But not for all: K2's sample contains a
    host pair (p = 2, n = 60) whose projection has rank 1 at the tested v*.
  - [checked by R9] About 1/16 of the v* are unsatisfiable for Z₂: between 1 and 8 such v* on
    each of 40 host pairs at n = 60. For Z₅ the fraction is about 1/625.
  - [heuristic] The fraction is p^{−4}. Generically the kernel has four dimensions beyond the
    constants, and v* is unsatisfiable iff z_{v*} − z′_{v*} vanishes on all of them.
  - **Repair** (R9). K2 had written that the abelian twins are always satisfiable at Δ = 6. That
    is false, and K2's own sample contains a counterexample. K2 had also called the Δ ≥ 7 checks
    "Theorem 10 for abelian G by linear algebra"; they are a consistency check on samples.
- For Δ ≤ 5 the kernel has dimension 2n − m + Δ − 1 on the samples, and all pins are
  satisfiable.

### 7.4 Where the first moment fails

- For Δ ≥ 7 the first moment fails exactly when g³ = g′³, that is when the two pins lie in one
  fibre of the cube map. The statement is then false, because of the constant pair.
- Examples:
  - Z₃: x³ = 0 for every x, so every pin pair fails.
  - S₃, A₄ or A₅ with both pins in {e} ∪ {elements of order 3}, the fibre of e. For A₄ this
    fibre is e and the 8 elements of order 3; for A₅ it is the 21 elements of {e} ∪ C₃.
  - Z₉ with pins that differ by an element of order 3.
- There is no other failure mode at the exponential scale (Proposition 5 is universal), and none
  at all on the event of Theorem 10(a).
- No structured family survives the first moment. The survivors are exactly the constant pairs in
  a cube fibre.

## 8. Peelability, and the two-host doubled host

### 8.1 Peelability in the Layers model

**Lemma 11 (peelability relative to {v*})** [paper, refereed by R9]. Fix Δ ≥ 2, and put
B_Δ := 2^{3/2} e³ Δ/3 and c_Δ := 1/(4B_Δ²) = 9/(32 e⁶ Δ²).
- In the Layers model, with probability 1 − O(n^{−1/2}), every nonempty set I of at most c_Δ n
  constraints has at least two private variables, that is, variables lying in exactly one
  constraint of I.
- Hence, for every v* simultaneously, every such I contains a constraint with a private variable
  other than v*. So every set of at most c_Δ n constraints is {v*}-peelable.

*Proof.*
- Suppose I (|I| = t) has at most one private variable, and let r := |vars(I)|. Then
  3t = Σ_v deg_I(v) ≥ 2(r − 1) + 1, so r ≤ r₀ := ⌊(3t+1)/2⌋. t = 1 is impossible, since one
  constraint has three distinct private variables.
- **Box bound.** This is `card_layerWiring_boxed3_le` of `lean/RegularRandom.lean` [read,
  docstring]. Directly: in block k, the 3t_k positions of the triples of I must be mapped into R,
  with probability (|R|)_{3t_k}/(n)_{3t_k} ≤ (|R|/n)^{3t_k}. So for fixed I and a fixed R of size
  r₀, Pr[vars(I) ⊆ R] ≤ (r₀/n)^{3t}.
- Take a union bound over the C(m, t) index sets and the C(n, r₀) sets R. Use C(m,t) ≤ (eΔn/(3t))^t,
  C(n,r₀)(r₀/n)^{3t} ≤ e^{r₀}(r₀/n)^{3t−r₀}, r₀ ≤ 2t and 3t − r₀ ≥ (3t−1)/2. Then

    E #{bad I, |I| = t} ≤ (e³Δ/3)^t (n/t)^t (2t/n)^{(3t−1)/2}
                        = 2^{−1/2} B_Δ [B_Δ (t/n)^{1/2}]^{t−1}.

- For 2 ≤ t ≤ c_Δ n the bracket is ≤ 1/2.
  - The t = 2 term is B_Δ² n^{−1/2}.
  - For 3 ≤ t ≤ n^{1/3} the bracket is ≤ B_Δ n^{−1/3} ≤ 1/2 for large n, so these terms sum to
    ≤ 2^{1/2} B_Δ (B_Δ n^{−1/3})² = O(n^{−2/3}).
  - For t > n^{1/3} the terms are ≤ 2^{−1/2} B_Δ 2^{−(t−1)}, summing to O(B_Δ 2^{−n^{1/3}}).
  - The total is O(n^{−1/2}). ∎

- c_7 ≈ 1.42·10⁻⁵, c_8 ≈ 1.09·10⁻⁵ and c_9 ≈ 8.6·10⁻⁶. These are lossy: the exact stuck sets of
  `HOST-MAP.md` §1.7 are far larger.
- The expected number of bad sets is in fact O(1/n), since the exponent of n in the t-term is
  r₀ − 2t ≤ −1 for t ≥ 2.
- In the Layers model, stuck pairs exist with probability Θ(1/n): two constraints in different
  blocks on the same three variables. So the failure probability cannot be o(1/n). This is why
  `HOST-MAP.md` §2.2 excludes t ≤ 2 by simplicity, which is not available here.

### 8.2 The two-host doubled host H_ext(H, H′)

**Construction.** This is KH's doubled host of `HOST-MAP.md` §4.2, with copy 1 built on H and copy
2 on H′, in the variant of `HOST-MAP.md` §4.7.
- Constraint (k, i) of copy 1 and constraint (k, i) of copy 2 share the boundary variable
  u_{(k,i)}, with the block-by-block identification of §1.1.
- The right-hand sides are b_{g,g′}: e, together with g^{−1} in copy 1 and g′^{−1} in copy 2
  after the substitution z¹_{v*} := g, z²_{v*} := g′ and the cyclic rotation of `HOST-MAP.md`
  §4.2.
- J is the set of copy-1 constraints, so ∂J = {u_j : j ∈ [m]}. The constraints have arities 3 and
  4, and each u_j has degree 2.
- Repeated triples across blocks are harmless: each u_j is private to its index, so the scopes
  stay injective and the variable sets distinct.

**Theorem (the AC⁰ bound for H_ext(H, H′))** [paper, refereed by R9, given `HOST-MAP.md` §§2.1,
4.2 and 4.3 and Theorem 5.2 of `CIRCUIT-RUNGS.md`]. Let G be a finite group with |G| ≥ 3, Δ ≥ 7,
and k := ⌊c_Δ n⌋. W.h.p. over (H, H′), the following holds for every v* ∈ [n] and every (g, g′)
with g³ ≠ g′³.
- b_{g,g′} is unsatisfiable.
- The cut J is k-uniform on both sides.
- So every depth-h AC⁰ separator of (A_C, B_C) for the curriculum C_{H_ext(H,H′,v*), g, g′} has
  size ≥ exp(k^{Ω(1/h)}) − poly(N).

For A₅ this covers g of order 5 with any g′ ≠ g.

*Proof.*
- **Unsatisfiability.** By claim (i) of `HOST-MAP.md` §4.2, with H′ in copy 2, b_{g,g′} is
  satisfiable iff Coll(H, H′) ≠ ∅: a solution is (z¹, z², u) with
  u_j = F_H(z¹)_j^{−1} = F_{H′}(z²)_j^{−1}. Apply Theorem 10(a).
- **The cut.** By claim (ii), proj_{∂J} Unif Sat(J) is the law of F_H(z)^{−1}, with z_{v*} = g
  and the other coordinates uniform. The pinned version of Lemma 2.1 (`HOST-MAP.md` §2.1) and
  Lemma 11 make it k-wise uniform. The same holds for J^c, with H′ and g′. Apply Lemma 11 to both
  hosts.
- **The bound.** Theorem 2.1 and Corollary 2.2(1) of `CIRCUIT-RUNGS.md` hold for this mixed-arity
  system. This is `HOST-MAP.md` §4.3 [paper, refereed by R6]. Theorem 5.2 of `CIRCUIT-RUNGS.md`
  then gives the bound.
- Every ingredient holds simultaneously for all v* and all pins, on an event of probability
  1 − o(1). ∎

**Repair** (R9). K2's notes stated this consequence as conditional on an arity extension still
being checked. That extension is `HOST-MAP.md` §4.3, so the condition is lifted.

### 8.3 Z₅, and Z₃ with two pins

- **Z₅** [paper, refereed by R9]. 3g = 3g′ forces g = g′, so the theorem of §8.2 applies to every
  pin pair g ≠ g′. The AC⁰ bound holds for the Z₅ twin of H_ext(H, H′), unconditionally. This is
  consistent with `HOST-MAP.md` §4.6.
- **Z₃, two pins: unsatisfiability** [paper; immediate corollary, R9]. Copy 1 gets two pins
  z_{v₁} = g₁ and z_{v₂} = g₂, and copy 2 gets z′_{v₁} = g′₁ and z′_{v₂} = g′₂, with g₁ ≠ g₂
  (one copy with distinct pins suffices).
  - On the event of Theorem 10(a), b is unsatisfiable for every G and all v₁ ≠ v₂: every
    collision is constant, and a constant z cannot take two values.
  - The constraints that contain both v₁ and v₂ get arity 2. `HOST-MAP.md` §4.3 allows every
    arity ≥ 1 and any relation (after rotation the two constants need not be adjacent).
- **Z₃, two pins: the cut** [sketch, R9]. For fixed (v₁, v₂), the cut stays Θ(n)-uniform w.h.p.
  - On the event of Lemma 11, a set I of at most c_Δ n constraints violates the hypothesis of the
    two-pin Lemma 2.1 only if its two private variables are exactly v₁ and v₂.
  - Then r := |vars(I)| ≤ ⌊(3t+2)/2⌋, and R must contain v₁ and v₂. That leaves C(n−2, r₀−2) sets
    R, each with box probability (r₀/n)^{3t}.
  - The exponent of n in the t-term is t + (r₀ − 2) − 3t ≤ −t/2 − 1 ≤ −2, and t = 1 is
    impossible. So the expected number of such sets is O(n^{−2}).
- So, given this sketch, for fixed (v₁, v₂) the two-pin Z₃ curriculum has b unsatisfiable and a
  Θ(n)-uniform cut w.h.p., and the AC⁰ bound holds for it. This is consistent with calibration:
  no abelian twin lies in AC⁰ (`CIRCUIT-RUNGS.md` §7.4).

### 8.4 What it is, and what it is not

- **It is not the A₅ rung of `CIRCUIT-RUNGS.md` §10.** That rung concerns random 3-uniform
  4-regular channel-free hosts with random unsatisfiable b ((K) of `CIRCUIT-RUNGS.md` §5.4).
  - H_ext(H, H′) is not 3-uniform: it has arity 4 and a degree-2 seam.
  - It is the A₅ instance of the H_L template with expanders, which `HOST-MAP.md` §4.6 already
    classes outside the rung.
  - The bound holds for Z₅, and for Z₃ with two pins (§8.3), with nothing specific to A₅.
- **What it adds for A₅.**
  - (T1)–(T3) of `HOST-MAP.md` §4.7 are proved in the Layers model. (T1) is Lemma 1, exact rather
    than asymptotic. (T2) is replaced by Proposition 4 at finite n, and its asymptotic form is
    Proposition 5. (T3) is Lemmas 6 and 8 with Proposition 9. (T4), conditioning on simplicity,
    is not needed for the Layers model.
  - For g of order 5, unsatisfiability holds for every v*. For one host, (NC_5) fails at P1 ∪ P3
    (`HOST-MAP.md` §1.4).
  - The H_ext rung is unconditional for A₅ with two independent hosts. The one-host version
    (`HOST-MAP.md` §4.5) still awaits (NC_5′).
- **The real question is untouched.** It is whether H_ext-type curricula, with their degree-2
  seam, can be brought back to 3-uniform 4-regular hosts without losing k-uniformity
  (`HOST-MAP.md` §4.6) [open].

## 9. Numerical checks [checked]

**What these are.** Computations with K2's code, run to detect reasoning errors; they do not
replace the proofs. Where R9 re-ran or extended a computation, this is said. KH's group tables and
preimage solver were reused, unmodified, inside K2's scripts. The scripts and logs are in the
working notes, not in the repository.

### 9.1 Ingredients

- **Exact P₁ against Lemma 2** for A₅: 60 random pairs of count vectors at n = 6 and 30 at n = 9
  (uniform, small-support and near-constant profiles). There were 0 violations of Lemma 2, and 0
  of the one-block bound of §4.
  - At n = 9, for the uniform profile, P₁ = 4.3·10⁻⁶ ≈ 60⁻³, against a bound of 0.167. The bound
    is loose at tiny n, but valid.
- **Lemma 1 against Monte Carlo** (S₃, n = 6): the table of §2. The Δ = 3 and Δ = 4 rows used 3000
  host pairs, and the last Δ = 7 row used 10⁴.
- **Cube fibres of A₅**: exhaustive (§1.2). No g′ ≠ g has g′³ = g³ for g of order 5.
- **R9's independent re-runs** [checked by R9] (R9's own code).
  - Lemma 1 against Monte Carlo (S₃, n = 6, 4000 host pairs per Δ): 5628.0 ± 24.1, 350.0 ± 2.9
    and 0.2245 ± 0.0095 for Δ = 3, 4, 7.
  - Exact P₁ against Lemma 2 for A₅ (120 pairs at n = 6, 60 at n = 9): 0 violations, equality
    only for |Arr| = 1.
  - Lemma 6 on every two-host collision with t ≤ 2 at n = 9 and t ≤ 3 at n = 12 (S₃, Z₅, A₄, Z₃,
    A₅; Δ = 2, 3; about 7.5·10⁵ collisions): 0 violations. No JE violation with t ≤ 3 at Δ = 7
    (n = 30, 90, 300).
  - The n = 6 exhaustive count, re-implemented: 18 of 18 agreements with pure Python and with
    K2's code; A₅ at Δ = 7: counts 1, 0, 0 (the first equal to K2's on the same hosts), at
    Δ = 9: 0.
  - The variational survey, re-implemented: maximum excess 6·10⁻¹⁴.
  - The six values of n₀ in §5.2.

### 9.2 The variational exponent (Δ = 7, 8, 9)

Ψ was computed by L-BFGS on the dual of §3.1 (120 variables), on 4507 profile pairs, for three
values of Δ each. Any returned value is an upper bound on the true minimum, so every comparison
with the bound of Proposition 5 is conservative. R9 checked the primal–dual gap (≤ 3·10⁻⁷).

- **The universal bound.** The maximum over all evaluated profiles of
  Φ − (2 − Δ/3)·max(H, H′) is 5·10⁻¹⁴ (Δ = 7), 4·10⁻¹⁴ (8) and 6·10⁻¹⁴ (9). This is numerical
  zero, attained at u_{A₅} (the equality case of Proposition 5). There is no violation.
- **Subgroups** (α = α′ = u_K): Φ = (2 − Δ/3) log|K| to 10⁻⁶, for every conjugacy class of
  subgroups. At Δ = 7, Φ is 0 for 1, −0.2310 for Z₂, −0.3662 for Z₃, −0.4621 for V₄, −0.5365
  for Z₅, −0.5973 for S₃, −0.7675 for D₅, −0.8283 for A₄ and −1.3648 for A₅. At Δ = 8 and 9 the
  values are twice and three times these.
- **Distinct subgroups** (α = u_K, α′ = u_L, K ≠ L, all 59 × 59 pairs; repaired by R9).
  - The maximum is Φ₇ = −0.924, at (1, Z₂), where the trivial subgroup is included.
  - With both subgroups non-trivial, the maximum is −1.155 at (Z₂, V₄). Then come −1.290 for
    (Z₃, S₃) and −1.461 for (Z₅, D₅).
  - All of these are far below the diagonal values.
- **Cosets** (α = α′ = u_{xK}). Normaliser cosets attain the bound: −0.231 for Z₂, −0.366 for
  Z₃, −0.462 for V₄ and −0.537 for Z₅. All other cosets are far below, with maximum Φ₇ of −1.85
  for Z₂, −3.54 for Z₃, −5.86 for V₄, −5.91 for Z₅, −4.68 for S₃, −4.93 for D₅ and −4.56 for A₄.
- **Conjugacy classes** (Δ = 7, bound in parentheses): C₅ (12 elements) −4.108 (−0.828), C₂
  −4.077 (−0.903) and C₃ −3.549 (−0.999). Unions of two classes are ≤ −2.44. Unions of three or
  more classes were evaluated inside the global check; the union of all five is u_{A₅}, at
  −1.365.
- **Near-constant profiles** (α = (1−ε)δ_h + ε·u_G, and α′ likewise with h′).
  - For h′ = h or h′³ = h³: Φ₇ = −0.341 at ε = 0.01 (bound −0.032), and −2.847 at ε = 0.2
    (bound −0.433).
  - For h′³ ≠ h³, the problem is infeasible for ε < 1/6, so Ψ = −∞ [paper: (h, h, h) has mass ≥ 1
    − 3ε under τ, so ν(h³) > 1/2, and likewise ν(h′³) > 1/2]. At ε = 0.2 (above 1/6, where this
    argument says nothing) the dual returns Φ₇ ≤ −81.6 for h of order 3 and Φ₇ ≤ −184 for h of order
    1, 2 or 5; these are upper bounds, since every λ bounds Ψ from above.
  - So near the corners Φ is far more negative than the universal bound. There the matching cost
    is governed by Δ/2 (Lemma 6), not Δ/3.
- **Random Dirichlet(β) profiles** (53 pairs per β). The maximum of Φ₇ − bound is −3.20 for
  β = 0.1, −1.71 for 0.3, −0.76 for 1 and −0.14 for 5, which is close to the uniform point.
- **Class-function grid** (weights on the 5 classes, step 1/6, 210 points, α = α′). The maximum of
  Φ₇ over non-constant points is −1.435, near the uniform weights. Over 400 random pairs of grid
  points it is ≤ −1.753.
- **Ascent** of the ratio Φ₇/max(H, H′), from 3 random starts with 120 moves each. The final ratios
  are −0.354, −0.357 and −0.354, all drifting to the uniform profile. Proposition 5 gives ≤ −1/3,
  with equality at u_K.
- **Away from the corners.** The maximum of Φ over evaluated profiles with max(H, H′) > 10⁻⁶ is
  −0.047 (Δ = 7), −0.057 (8) and −0.067 (9), at the ε = 0.001 near-constant profiles. The
  variational maximum is 0, attained only at the ρ corners.

### 9.3 Exact two-host searches at small n

- **Tools.**
  - An exhaustive count of pinned collisions at n = 6, by meet in the middle on the outputs of
    block 0, in two implementations. They were validated against a pure-Python
    enumeration (S₃, A₄ and Z₃ at Δ = 3, 4, 7: 27 of 27 identical counts) and against each other
    (18 of 18, every printed collision re-verified).
  - CP-SAT, with table constraints for the products, for n ≥ 9. It was not validated against the
    exhaustive count, but no conclusion rests on it: every CP-SAT run ended UNKNOWN.
- **Results** (A₅, v* = 0, g of order 5, g′ ≠ g drawn at random):

| n  | Δ | instances | with a pinned collision | counts / status                 |
|----|---|-----------|-------------------------|---------------------------------|
| 6  | 5 | 1         | 1                       | 10                              |
| 6  | 7 | 5         | 2                       | 25, 0, 0, 5, 0                  |
| 6  | 9 | 3         | 1                       | 0, 1, 0                         |
| 9  | 7 | 3         | ?                       | CP-SAT UNKNOWN (120 s each)     |
| 9  | 9 | 3         | ?                       | CP-SAT UNKNOWN (120 s each)     |
| 12 | 7 | 2         | ?                       | CP-SAT UNKNOWN (150 s, 139 s)   |

- **Every collision found at n = 6 is non-constant.**
  - It has t = a + a′ ≥ 2 = q and h³ ≠ h′³ for the majorities, and ⟨z, z′⟩ = A₅ for the printed
    examples.
  - Several of them (Δ = 7 and 9, g′ of order 3) have z′ = g′·1 constant. Then F_{H′}(z′) = e·1,
    and z is a pinned solution of the one-host system F_H(z) ≡ e.
  - They lie outside Lemma 6, which needs t < q: at n = 6 there is no near-constant regime.
- **Why n = 6 is not informative.**
  - [6] has only 10 partitions into two unordered triples, so the blocks of a host repeat. The
    expected number of distinct block partitions is 10(1 − 0.9^Δ): 5.2 at Δ = 7, 6.1 at Δ = 9.
  - A repeated triple in another order gives a dependent constraint:
    z_b z_c z_a = z_a^{−1}(z_a z_b z_c) z_a.
  - So the effective number of constraints is far below Δn/3. The heavy-tailed counts reflect
    these coincidences, not the exponent of §3.
  - Moreover θ_Δ n < 1 and c_Δ n < 1 for all n < 65 (Δ = 7).
- **n ≥ 9.** Exhaustive enumeration is out of reach: the meet in the middle still enumerates
  2·60⁸ ≈ 3·10¹⁴ pinned words. CP-SAT (1 worker) decided none of the 8 instances. No collision
  was found, and nothing was certified unsatisfiable.
- **Small n does not test the asymptotic statement.** The numerical support for Theorem 10 is the
  checks of its ingredients (§§9.1–9.2, 9.4, 7.2–7.3). The proof is what carries the theorem.

### 9.4 Joint stopping sets and peeling at moderate n

[checked: CP-SAT, 1 worker, 60 s per model. Runs were stopped early because the lower bounds
stayed at 0 or 1, so only the upper bounds below carry information.] Δ = 7, Layers host pairs:
- **n = 30** (2 pairs).
  - There are joint stopping sets (the supports of Lemma 6) of size ≤ 15 and ≤ 16, out of 2n = 60
    vertices, and ≤ 17 and 17 when they must contain a copy of v*.
  - Sets (A, A′) violating the JE inequality exist, with t = 9 and 8 (≈ 0.3n).
  - The minimum constraint set with at most one private variable has size 3 (optimal) on both
    hosts.
- **n = 60** (1 pair). There is a joint stopping set of size ≤ 37 (≤ 35 containing v*), and no JE
  violation was found in 60 s. The minimum set with at most one private variable has size 3
  (optimal).
- **Reading.**
  - At these sizes θ_Δ n < 1 and c_Δ n < 1, so Lemmas 8 and 11 say nothing.
  - The hosts are dense: at n = 30, Δ = 7 there are 70 triples on 30 variables. Three triples
    inside 5 variables are common; their expected number is about C(70,3)·C(30,5)·(5/30)⁹ ≈ 7·10².
  - The asymptotic constants θ_Δ and c_Δ are lossy. The smallest joint stopping sets found have
    about 0.25 to 0.3 of the 2n vertices, which is consistent with a linear threshold.

## 10. Open

- **Δ = 6 for A₅** (m = 2n). The exponent is 0. Does Coll(H, H′) = ∅ hold w.h.p., with constant
  probability, or never? For Z₂ and Z₅ it fails at a typical v* on samples, and Z₃ always fails
  (§7.3). A₅ needs a second-moment or sub-exponential analysis. [open]
- **The one-host statement (NC_5′)** of `HOST-MAP.md` §4.5. Lemma 1 fails for one host, where
  joint profiles matter. [open]
- **The configuration model** of `HOST-MAP.md` §1.1, with no block structure to identify, and
  identifications that mix blocks (for which Lemma 1 is false, §2). [open]
- **Effective constants.** The polynomial factors of Proposition 4 make n₀ ≈ 3.1·10⁵ at Δ = 7. A
  sharper count of types near the corners would lower it. Not attempted.
- **Δ ≤ 5.** Existence of collisions w.h.p., through a second moment. [open]
- **Back to 3-uniform hosts** (`HOST-MAP.md` §4.6). [open]

## Credits

- **Theory:** K2.
  - Lemma 1 and the reduction of the first moment.
  - Lemmas 2 and 3 and Proposition 4 (the far region).
  - The variational form, its dual (sketch) and Proposition 5.
  - Lemma 6, joint expansion, Corollary 7, Lemma 8, Proposition 9 and Theorem 10.
  - Proposition 12.
  - Lemma 11.
  - The calibration (Z₃, Z₂, Z₅, the block sums at Δ = 6).
  - The computations of the working notes (§9).
- **Refereeing:** R9. R9 re-derived every step of Theorem 10 and its ingredients, and checked
  Lemma 11, Proposition 12, Proposition 5 and the dual sketch. R9 required the corrections
  included here:
  - the statement of Theorem 10 names the Layers model, the block-by-block identification (which
    H_ext(H, H′) must use too) and every finite group;
  - rates: O(n^{2−Δ}) for (a), O(n^{1−Δ}) for the pinned (b), and the split into t = 2, t = 3 and
    4 ≤ t ≤ √n for the unpinned (b);
  - the withdrawal of "the abelian twins are always satisfiable at Δ = 6", which is false;
  - "consistent with Theorem 10 on samples" in place of "Theorem 10 for abelian G by linear
    algebra";
  - §8: the arity condition is lifted (`HOST-MAP.md` §4.3); the bound is stated for Z₅ and, with
    two pins, for Z₃; H_ext(H, H′) is not the rung of `CIRCUIT-RUNGS.md` §10; and what it adds
    for A₅;
  - the numerical reports: the pair counts of the Lemma 1 check, the trivial subgroup in the
    subgroup-pair maximum, and n₀ ≈ 3.1·10⁵ by bisection.
- **R9's own arguments:**
  - the optimality of the rate for Z₅ (§5.1);
  - the two-pin corollary for Z₃ and the O(n^{−2}) sketch for its cut (§8.3);
  - the Δ = 6 measurements for Z₂ and Z₅ and the p^{−4} heuristic (§7.3);
  - the primal–dual check of the dual formula;
  - the bisection of n₀;
  - the placement of H_ext(H, H′) relative to `CIRCUIT-RUNGS.md` §10 and `HOST-MAP.md` §4.6.
- **Background used:**
  - KH's doubled host H_ext and the two-host variant (`HOST-MAP.md` §§4.2 and 4.7), with R6's
    corrections and R6's outline (T1)–(T4);
  - R6's completion of Theorem 2.1 for mixed arities (`HOST-MAP.md` §4.3);
  - KH's Lemma 2.1 and its pinned version (`HOST-MAP.md` §2.1, refereed by R6);
  - Theorem 5.2 of `CIRCUIT-RUNGS.md` in its repaired form (refereed by R4);
  - the Layers model and the box bound of `lean/RegularRandom.lean`;
  - KH's group tables and preimage solver, reused unmodified in K2's checks.

## Changelog

- 2026-12-10: first version, with all of R9's corrections included: Theorem 10 (only constant
  collisions for two independent Layers hosts, every finite group, Δ ≥ 7, rate O(n^{2−Δ})), its
  ingredients, Propositions 5 and 12, Lemma 11, the AC⁰ bound for H_ext(H, H′) and its placement
  outside the rung of `CIRCUIT-RUNGS.md` §10, calibration and numerical checks.

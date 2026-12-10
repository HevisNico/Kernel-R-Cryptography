# De Morgan formula separators of an instance curriculum (formula rung)

**Status: the linear bound L_sep ≥ s_sat + 1 (Proposition 4.1), the absence of an essential port
(Proposition 4.2), the caps on positive-weight adversaries and on Karchmer–Wigderson covers and
fooling sets (Propositions 3.1 and 3.2), coded parity (Proposition 2.3), the polynomial route from
k-wise indistinguishable distributions to formula size (Proposition 2.2), restriction rigidity
(Proposition 3.4), Nechiporuk's method on the abelian twins and on the odd cycle, the cubic bound
for general curricula through the universal lemma, the odd-cycle separator, the quadratic bounds
on the ladder host H_L and on the doubled host H_ext (the latter conditional on
unsatisfiability), the upper bounds for the twins and the circuit remarks are [paper, refereed by
a second collaborator]. Among the referee's own results: Nechiporuk's method gives only O(N) on
random b, so FR's statement (NR_ε) is false (§3.4); and the odd-cycle pair has a separator with
at most 2N log₂ N + O(N) leaves (§6). Proposition 2.1 is the duality of `CIRCUIT-RUNGS.md` §5.3,
and Proposition 3.1 is the property-testing barrier of Høyer–Lee–Špalek: both are cited, not new.
The calibration test, the reading of shrinkage, the Andreev template for C_b and the
gate-elimination reading are [heuristic]. (TD), the KKN partition LP of the pair and (NC_5′) are
open. In Lean: Propositions 4.1 and 4.2 and the tightness of §2.2 (`lean/DeMorgan.lean`), and the
odd-cycle separator, its depth-2 form, R8's O(N log N) formula and the lower bound N (§6,
`lean/OddRun.lean`, `lean/OddRunFormula.lean`). Nothing here uses KP's Theorem A of
`CIRCUIT-RUNGS.md` §5.5, which has been found false (erratum there).**
Written up on 2026-12-10. The theory is collaborator FR's.
Referee R8 checked every claim step by step, ran independent code for every computation reported
here, and required the corrections that are included below; where FR and R8 differ, R8's version
is given, and the repair is said. This file sits next to the rungs AC⁰ / AC⁰[p] of
`CIRCUIT-RUNGS.md`: the same pair (A_C, B_C), measured by the size of De Morgan formulas.
Proposition numbers follow FR's working notes, so that they match R8's review.

Tags, as in `HOST-MAP.md`:
- **[paper, refereed]**: proved on paper by FR and checked step by step by R8. Where R8 repaired a
  statement, the repaired form is the one given and the repair is said. R8's own arguments are
  marked R8, as R6's are in `HOST-MAP.md`; no further referee checked them.
- **[paper, sketch]**: the argument is written down but not in full.
- **given recalled theorems**: the proof is complete once the recalled theorems named are granted.
- **[heuristic]**: a reading or a template, not a proof.
- **[checked]**: an exact computation with R8's code, independent of FR's. FR's own computations
  agree where both exist, and are not reported separately. The scripts and logs are in the
  working notes, not in the repository. Summary in §9.
- **[recalled]**: a published statement recalled, or read in an abstract only, and not re-checked.
  **[read]**: the text was read (by whom is said).
- **[open]**: not proved.
- **[Lean]**: for results cited from `lean/UniversalPair.lean` and `lean/LessonSwitch.lean`; for
  Propositions 4.1 and 4.2 and §2.2 (`lean/DeMorgan.lean`); for §§6.1–6.3 (`lean/OddRun.lean`,
  `lean/OddRunFormula.lean`). Nothing else proved in this file is in Lean.

**Nothing here proves NP ⊄ P/poly, and nothing here bears on P versus NP directly.** For A₅ C_b on
random hosts the only bound proved is linear. The quadratic and cubic bounds are transported from
PARITY, from the polynomial method and from Andreev's function, with nothing specific to A₅.

## 0. Results in brief

Fix a finite group G with |G| ≥ 3, a 3-uniform host H and an unsatisfiable right-hand side b, and
let A_C and B_C be the lived states of the instance curriculum C_b and their complements
(`CIRCUIT-RUNGS.md` §0). A *separator* is any F : {0,1}^N → {0,1} with F = 0 on A_C and F = 1 on
B_C, and L_sep is the least number of leaves of a De Morgan formula for a separator. Main case: A₅,
Δ = 4, uniform b on random hosts, where N = 182m and, w.h.p., MinDel ≥ 0.1477m, so
N/MinDel ≤ 1,232.

- **A linear bound, tight as a block count.** Every separator reads ports of at least s_sat + 1
  blocks, so L_sep ≥ s_sat + 1, and every fan-in-2 circuit separator has at least s_sat gates. On
  random hosts this is Ω(N) at fixed G, with the proved constant N/873,600 for A₅. It is the block
  form of `CIRCUIT-RUNGS.md` §1.4. The junta of `LINEAR-INVARIANTS.md` Step 7 reads exactly
  s_sat + 1 blocks, so counting blocks cannot give more. [paper, refereed]
- **Positive weights are capped by Lemma H′.** ADV⁺ ≤ N/MinDel (the property-testing barrier of
  Høyer–Lee–Špalek), so every Khrapchenko, Koutsoupias or Laplante–Lee–Szegedy bound is at most
  (N/MinDel)² ≤ 1.52·10⁶ for A₅, for the pair, for every projected promise and for every residual.
  Khrapchenko and Koutsoupias vanish when MinDel ≥ 2. Karchmer–Wigderson fractional covers and
  fooling sets are at most 2N/MinDel; rank and submodular measures are O(N) for every function.
  [paper, refereed; recalled where said]
- **Distance is not easiness.** A coded parity pair has its two sides at linear Hamming distance
  and still costs Θ(N²) leaves. Lemma H′ kills positive weights, not hardness. [paper, refereed]
- **Nechiporuk is O(N) on random b** (R8). The conflict graph of a block that meets fewer than
  MinDel constraint blocks is bipartite, so the Nechiporuk sum is at most N + N²/MinDel ≤ 1,233·N.
  FR's (NR_ε), proposed as the calibrated route to N^{1+ε}, is false w.h.p. and is withdrawn.
  [paper, refereed, R8; checked]
- **Shrinkage reduces the problem to itself.** A restriction that leaves both sides nonempty
  leaves at least MinDel live ports, and the residual satisfies Lemma H′ again, so shrinkage
  amplifies by at most (N/MinDel)^Γ = O(1) [paper, refereed]. The residual is a pair of the same
  kind, not an easy one [heuristic]. Andreev's template fails for C_b [heuristic].
- **The polynomial route is not capped.** k-wise indistinguishable distributions on A_C and B_C
  (the duality of `CIRCUIT-RUNGS.md` §5.3) give L_sep = Ω(k²), with ceiling N² [paper, refereed,
  given recalled theorems]. (K) of `CIRCUIT-RUNGS.md` §5.4 at k implies the weaker (TD) at k, and
  (TD) with k ≥ N^{1/2+ε} would give N^{1+2ε} [open]. Lemma H′ does not cap the KKN partition LP
  either [open].
- **Quadratic and cubic bounds, transported.** On H_L, L_sep ≥ N²/529,984 for A₅ (PARITY through
  pins). On the doubled host H_ext, L_sep = Ω(N²) whenever b_{g,g′} is unsatisfiable, in
  particular for v* ∉ P1 ∪ P3 under (NC_5) at v* ((NC_5′) is open, with low confidence); the same
  proof gives Ω(N²) for the Z₅ twin, which costs O(N^{log₂ 10}). Through the universal projection
  lemma, an explicit family of general curricula has L_sep = Ω(N³/(log² N·log log N)) (Andreev's
  function; Håstad, Tal). None of the three uses anything specific to A₅. [paper, refereed;
  conditional where said]
- **The odd cycle.** Its pair has no exact cover and every separator satisfies the lesson-switching
  identities, yet it is separated in depth-2 AC⁰ (in Lean, `lean/OddRun.lean`) and by a formula
  with at most 2N log₂ N + O(N)
  leaves (R8; FR's O(N log² N) first), against Θ(N²) for its parity witness. So an argument that
  uses only these two facts gives at most O(N log N). [paper, refereed; checked]
- **Circuits.** If MinDel ≥ 2, no port is read by every separator; the promise sensitivity is 0
  and the block sensitivity at most N/MinDel. Gate elimination starts only at block level.
  [paper, refereed; the gate-elimination reading heuristic]
- **Calibration** [heuristic]. In R8's repaired test, a calibrated bound on random hosts must, for
  each twin, use a hypothesis false for it or beat its cost; must not be a projection of a known
  hard function; and must use more than the odd cycle has. Nothing on random hosts is calibrated
  now: (NR_ε) is false and (TD) is undecided.

## 1. Setting

### 1.1 The pair, separators and formulas

- **The curriculum.** C_b is the instance curriculum of `LINEAR-INVARIANTS.md` §1.1: ports c_j, σ_j
  and e_{v,j,h}, grouped in blocks block(j); lessons Var(v, g) and Con(j, a) with a ∈ R_{b_j};
  N = (2 + 3|G|)m. A_C (the packing unions) and B_C (their complements) are as in
  `CIRCUIT-RUNGS.md` §1.1, with |G| ≥ 3 and b unsatisfiable; blocks(T), vars(T) and π_x are as
  there. For A₅, N = 182m; at Δ = 4, m = 4n/3, so N ≈ 242.7n.
- **Separators.** F : {0,1}^N → {0,1} is a separator if F = 0 on A_C and F = 1 on B_C, with any
  values elsewhere. This is the orientation of `CIRCUIT-RUNGS.md`; `lean/LessonSwitch.lean` uses
  the opposite one, and nothing depends on it. A separator of any disjoint pair (A, B) is 0 on A
  and 1 on B.
- **Formulas.** De Morgan formulas: fan-in-2 AND and OR gates, literals at the leaves. L(F) is the
  least number of leaves of a formula for F, L_sep(A, B) the least L(F) over the separators F of
  (A, B), and L_sep(C) := L_sep(A_C, B_C).
- **Widths.** s_sat is the satisfiability width (every s_sat constraints are satisfiable;
  `LINEAR-INVARIANTS.md` §1.3), and MinDel(b) the least number of constraints whose deletion makes
  b satisfiable (`CIRCUIT-RUNGS.md` §1.3).
- **(F1) Projections** [paper, trivial]. A literal projection sends each input to 0, 1, y_i or
  ¬y_i. If one maps a promise problem (Π₀, Π₁) into (A_C, B_C), then L_sep(C) ≥ L_sep(Π₀, Π₁):
  substituting into the leaves of a separator and simplifying constants adds no leaf.
- **(F2) Karchmer–Wigderson** [recalled, standard]. For a disjoint pair, L_sep(A, B) is the least
  number of leaves of a protocol for KW(A, B) = {(a, w, i) : a ∈ A, w ∈ B, a_i ≠ w_i}.

### 1.2 Lemma H′ and the constants

These are KB's statements in `CIRCUIT-RUNGS.md` §5.5, refereed by R5. They do not use KP's
Theorem A.
- **(H′_d)** for a disjoint pair (A, B): |a Δ w| ≥ d for all a ∈ A and w ∈ B.
- **Lemma H′** (needs |G| ≥ 3). C_b satisfies (H′_d) with d = MinDel(b). More precisely, the ports
  of a Δ w meet at least MinDel(b) distinct blocks (the "bad blocks" of its proof).
- **The constant δ*.** For uniform b, m = 4n/3 and G = A₅, MinDel ≥ δ*·m − o(m) w.h.p., with
  δ* = 0.147726. So N/MinDel ≤ 1,232 and (N/MinDel)² ≤ 1.52·10⁶. For Z₃ (N = 11m) the constant is
  0.0553, so N/MinDel ≤ 199 and (N/MinDel)² ≤ 4·10⁴.
- **H1 (projections).** If a literal projection maps (Π₀, Π₁) into (A_C, B_C) and c_i ports read
  the input bit y_i, then Σ_i c_i ≤ N, and Σ_{i : y⁰_i ≠ y¹_i} c_i ≥ MinDel for all y⁰ ∈ Π₀ and
  y¹ ∈ Π₁. So at most N/MinDel input bits are crossing-sensitive.

### 1.3 The comparison pairs

- **The Z₃ twin** is C_b over Z₃. For every host and every unsatisfiable b, one MOD₃ gate of the
  Gauss port functional separates (`CIRCUIT-RUNGS.md` §7.1).
- **The twins with Hom(G, Z_p) ≠ 0**, on random b: w.h.p. one MOD_p gate of a port functional
  separates (`CIRCUIT-RUNGS.md` §7.2). A₅ has no such twin, since it is perfect.
- **The odd cycle** (`lean/LessonSwitch.lean`, `cycleCurriculum`): ports Z_N with N odd, N ≥ 3,
  lessons the N edges {i, i + 1}. A is the set of matching unions and B the set of their
  complements. There is no exact cover.
- **The ladder host H_L** (`CIRCUIT-RUNGS.md` §3): L even, N = (2 + 3|G|)·2L, so N = 364L for A₅;
  s_sat = m − 1 and MinDel = 1.
- **The doubled host H_ext** (`HOST-MAP.md` §4.2): a pinned variable v*, pins g ≠ g′, right-hand
  sides b_{g,g′}, arities 3 and 4, and the curriculum C_{H_ext(v*), g, g′}; N = Θ(n) at fixed G and
  Δ. P1 and P3 are the sets of variables that occur only at position 1, or only at position 3, of
  their constraints (`HOST-MAP.md` §1.1).

## 2. The linear bound

### 2.1 Proposition 4.1: a separator reads an unsatisfiable set of blocks [paper, refereed; Lean]

**Proposition 4.1.** Let F be a separator and R the set of constraints whose block contains a port
read by F. Then R is unsatisfiable. Hence |R| ≥ s_sat + 1, L_sep ≥ s_sat + 1, and every fan-in-2
circuit separator has at least s_sat gates.
- *Proof.* If x satisfied R, then a := ∪π_x would be a lived state containing blocks(R) (Lemma 1(b)
  of `LINEAR-INVARIANTS.md`). It agrees with [N] ∈ B_C on every port that F reads, so
  F(a) = F([N]), a contradiction. Distinct blocks give distinct leaves. After pruning the gates
  that do not reach the output, a fan-in-2 circuit with r used inputs has at least r − 1 gates. ∎
- **Constants.** W.h.p. every set of at most n/3600 constraints peels, hence is satisfiable
  (`HOST-MAP.md` §2.2). So s_sat ≥ n/3600, and L_sep ≥ N/873,600 for A₅ at Δ = 4 (N = 182m =
  242.7n). It is Ω(N) at fixed G. In any case s_sat < m = N/182, so the constant per port is below
  1/182 on every host.
- The same holds verbatim for the Z₃ twin.
- [Lean] `lean/DeMorgan.lean` (LF), for every finite group and both orientations:
  `not_satisfiableOn_touched_vars` (R is unsatisfiable) and `succ_le_leaves` (L_sep ≥ s + 1 when
  every set of at most s constraints is satisfiable), in a De Morgan model whose size is the number
  of literal leaves. The circuit form (at least s_sat gates) and the constants are not formalised.
- It is the block form, for formulas, of `CIRCUIT-RUNGS.md` §1.4 ("a junta on at most s_sat ports
  fails").

### 2.2 Tightness as a block count (R8) [paper, refereed; Lean]

By `LINEAR-INVARIANTS.md` Step 7, for an unsatisfiable core T of s_sat + 1 constraints the set
I_T := {w : w ∩ blocks(T) is a disjoint union of traces of lessons} is an invariant. An invariant
contains A_C and avoids B_C (`CIRCUIT-RUNGS.md` §1.2), so ¬I_T is a separator, and it reads only
the ports of blocks(T). So "every separator reads ports of more than s_sat blocks" cannot be
improved by counting blocks: a superlinear bound must use how the ports are read. (¬I_T reads
(2 + 3|G|)(s_sat + 1) ports; its formula size is not bounded here.)
- [Lean] `exists_separator_card_touched`: if b is unsatisfiable, some formula separator touches
  exactly s + 1 constraints, where every set of at most s constraints is satisfiable; with
  Proposition 4.1 this forces s = s_sat.

### 2.3 Proposition 4.2: no essential port [paper, refereed; Lean]

**Proposition 4.2.** Let T be a set of constraints. If a ∈ A_C and w ∈ B_C agree outside
blocks(T), then MinDel ≤ |T|. So, for |T| < MinDel, the projections of A_C and B_C onto the ports
outside blocks(T) are disjoint, and some separator ignores blocks(T).
- *Proof.* a Δ w ⊆ blocks(T), so the bad blocks of Lemma H′ lie in T. For the separator, output 1
  iff the restriction of the state to the ports outside blocks(T) lies in the projection of
  B_C. ∎
- **Consequences.** If MinDel ≥ 2, take T = {j}: for every j some separator ignores block(j), so
  no port is read by every separator. The promise sensitivity is 0 (no pair at distance 1), and
  the block sensitivity is at most N/MinDel (disjoint flip blocks have size at least MinDel).
- [checked] On small Z₃ and S₃ instances with MinDel = 2 the outside projections are disjoint for
  every |T| ≤ 1 and meet for most |T| = 2 (§9), so the threshold MinDel is sharp there.
- [Lean] `minDel_le_of_agree`, `exists_separator_disjoint_blocks`, `exists_separator_not_mem`
  (LF). The Lean proof needs no |G| ≥ 3: if a ∈ A_C and w ∈ B_C agree on blocks(T), then T is
  satisfiable, for every finite group. The sensitivity remarks are not formalised.

## 3. Methods capped by Lemma H′

### 3.1 Positive-weight adversaries: Proposition 3.1 [paper, refereed; known: Høyer–Lee–Špalek]

**Proposition 3.1.** Let (A, B) satisfy (H′_d), and put D_i(a, w) := [a_i ≠ w_i]. For every
nonnegative matrix Γ ≠ 0 on A × B, ‖Γ‖ ≤ (N/d)·max_i ‖Γ ∘ D_i‖. Hence ADV⁺(A, B) ≤ N/d.
- *Proof.* Σ_i Γ ∘ D_i = Γ ∘ Dist with Dist(a, w) = |a Δ w| ≥ d, so Σ_i Γ ∘ D_i ≥ d·Γ ≥ 0
  entrywise. On nonnegative matrices the spectral norm is monotone under entrywise domination
  (‖M‖ = max uᵀMv over nonnegative unit vectors u, v). So
  d‖Γ‖ ≤ ‖Σ_i Γ ∘ D_i‖ ≤ N·max_i ‖Γ ∘ D_i‖. ∎
- **Known** (R8). This is the property-testing barrier of the positive-weight adversary: if every
  0-input differs from every 1-input in at least εN positions, then ADV⁺ ≤ 1/ε (Høyer–Lee–Špalek,
  STOC 2007) [recalled]. Here ε = MinDel/N. FR's proof is correct and self-contained.
- **Consequences** [paper, refereed; the formula bounds recalled].
  - Khrapchenko's measure |E|²/(|A′||B′|) (E the pairs at distance 1, A′ ⊆ A, B′ ⊆ B) and
    Koutsoupias' spectral measure vanish when d ≥ 2.
  - L ≥ ADV⁺(f)² holds for partial functions through KW (Laplante–Lee–Szegedy), Khrapchenko ≤
    Koutsoupias ≤ ADV⁺², and the positive-weight variants are equivalent (Špalek–Szegedy)
    [recalled]. So every such bound is at most (N/MinDel)²: at most 1.52·10⁶ for A₅ and 4·10⁴ for
    Z₃, constants.
  - **Projections.** A weighted version of Proposition 3.1, with the weights c_i of H1
    (Σ_i c_i ≤ N, weighted distance ≥ MinDel), gives ADV⁺ ≤ N/MinDel for every projected promise
    (R8). FR's Khrapchenko version (each promise point has at most N/MinDel crossing-sensitive
    neighbours) is also correct.
  - **Residuals.** After any restriction the residual pair satisfies (H′_MinDel) again (§3.5).
  - **Calibration.** On H_L (MinDel = 1) and on H_ext (MinDel ≤ Δ) nothing is capped, consistently
    with the quadratic bounds there (§5). Proposition 2.3 shows that what dies is the
    positive-weight family, not hardness.
- [checked, toy] On toy codes, max ‖Γ‖/max_i ‖Γ ∘ D_i‖ ≤ N/d over 200 matrices Γ per code.

### 3.2 Distance is not easiness: Proposition 2.3 [paper, refereed; checked on toy codes]

**Proposition 2.3 (coded parity).** Let E : F₂^K → F₂^N be a linear code of distance δN such that
every u ∈ F₂^N with Eᵀu = 1 (the all-ones vector of F₂^K) has weight at least δ′N. Put
A := {E(x) : ⊕x = 0} and B := {E(x) : ⊕x = 1}. Then |a Δ w| ≥ δN for all a ∈ A and w ∈ B, the
uniform distributions on A and B are (δ′N − 1)-wise indistinguishable, every separator has
L = Θ(N²) when δ′ is a constant, and ADV⁺(A, B) ≤ 1/δ.
- *Proof.*
  - a ⊕ w = E(x ⊕ x′) with ⊕(x ⊕ x′) = 1, so it is non-zero and has weight at least δN.
  - For |S| < δ′N, E_A χ_S − E_B χ_S = 2·E_x[(−1)^{⟨Eᵀ1_S + 1, x⟩}] = 0 unless Eᵀ1_S = 1, which
    needs |S| ≥ δ′N. AND-monomials of degree < δ′N span the same space as these characters.
  - Proposition 2.2 (§4.2) gives L = Ω(N²). For a minimum-weight u with Eᵀu = 1,
    ⟨u, E x⟩ = ⊕x, so the parity of at most N bits separates, and L = O(N²).
  - ADV⁺ ≤ N/(δN) = 1/δ by Proposition 3.1. ∎
- The hypothesis holds for random codes of constant rate: the coset {u : Eᵀu = 1} lies in a random
  linear code of rate 1 − (K − 1)/N, so its minimum weight is linear w.h.p. (a GV-type bound)
  [recalled, standard].
- **Reading.** Linear distance between the two sides, which is what Lemma H′ gives, is compatible
  with quadratic formula size. Lemma H′ caps positive weights, not hardness.
- [checked, toy] On toy codes the first AND-moment degree at which A and B differ equals the
  minimum coset weight in every case (for N = 20, K = 8: distance 5, coset weight 4, first
  difference at degree 4). Toy codes have small coset weights, so this tests the logic, not the
  asymptotics.

### 3.3 Karchmer–Wigderson measures: Proposition 3.2 [paper, refereed; recalled where said]

**Proposition 3.2.** Under (H′_d):
- (a) the 2N rectangles R_{i,β} := {a : a_i = β} × {w : w_i = 1 − β} are monochromatic for KW and
  cover every pair (a, w) at least d times, so the fractional cover number of KW is at most 2N/d;
- (b) every fooling set has at most 2N/d elements: two of its pairs cannot lie in a common
  R_{i,β} (the 2 × 2 rectangle would be monochromatic with output i), and each pair lies in at
  least d of them. ∎

- The fractional cover number is at most 2N for every function: covers are weak in any case.
- **Rank and submodular measures** [recalled: Razborov 1992]. Every submodular formal complexity
  measure is O(n) on every n-variable function, and the rank measure is submodular. A witness on
  A_C × B_C is one on f⁻¹(0) × f⁻¹(1) for any total extension f, so these measures are O(N) on the
  pair, independently of Lemma H′.
- **The KKN LP** [open for the pair; the cap recalled]. The LP of Karchmer–Kushilevitz–Nisan is the
  fractional *partition* of the KW matrix. Its dual has signed weights, and Khrapchenko's bound is
  a dual solution. Its value is O(N²) for every function [recalled; FR read the abstract]. For this
  pair it is [open]: Lemma H′ bounds only nonnegative duals, and Proposition 2.3 shows that linear
  distance does not exclude quadratic hardness. Even a value Θ(N²) would stay below the upper
  bound O(N^{log₂ 6}) of the Z₃ twin (§5.4), so its calibration would be undecided.
- **The partition number.** A formula with L leaves partitions KW into L monochromatic rectangles,
  so L_sep ≥ χ(KW). The converse is only quasi-polynomial for functions (Aho–Ullman–Yannakakis,
  with Spira), and no standard converse is known for relations [recalled]. FR's "partition number
  = L_sep up to the usual polynomial relation" is not a known fact (R8).

### 3.4 Nechiporuk: O(N) on random b (R8)

**The method** [recalled, standard; the adaptation to pairs is FR's, paper]. For a partition of the
ports into blocks Y, let G_Y be the conflict graph on the contexts z ∈ {0,1}^{Y^c}: z ~ z′ iff
some y has (y, z) and (y, z′) in A ∪ B with different labels. The subfunctions F(·, z) of any
separator colour G_Y, so

  L_sep ≥ (1/4)·Σ_Y log₂ χ(G_Y) − O(#blocks) ≥ (1/4)·Σ_Y log₂ ω(G_Y) − O(#blocks).

The generic ceiling is N²/log N.

**Lemma N1** (R8) [paper, R8; checked]. Let T be a set of constraints with |T| < MinDel(b), and Y
any set of ports inside blocks(T). Then G_Y is bipartite, so χ(G_Y) ≤ 2 and ω(G_Y) ≤ 2.
- *Proof.* By Proposition 4.2 the projections of A_C and B_C onto the ports outside blocks(T) are
  disjoint, hence so are their projections P_A and P_B onto Y^c, which contains those ports. An
  edge z ~ z′ with (y, z) ∈ A_C and (y, z′) ∈ B_C has z ∈ P_A and z′ ∈ P_B, so every edge joins
  P_A to P_B. ∎

**Consequence** [paper, R8]. Take any partition of the ports into Nechiporuk blocks Y_i.
- A block that meets fewer than MinDel constraint blocks has log₂ χ(G_{Y_i}) ≤ 1.
- A block that meets at least MinDel constraint blocks has at least MinDel ports, so there are at
  most N/MinDel such blocks, each with log₂ χ(G_{Y_i}) ≤ |Y_i^c| < N.
- So Σ_i log₂ χ(G_{Y_i}) ≤ N + N²/MinDel: at most 1,233·N for A₅ with uniform b on random
  4-regular hosts (w.h.p.), and at most 200·N for Z₃.

So the Nechiporuk bound, in the χ-form and a fortiori in the ω-form, is O(N) on random b.

**(NR_ε) is false** (R8). FR's statement (NR_ε) asked that, for a partition of [m] into blocks Q
of q = Θ(log n) constraints, log₂ ω(G_Y) ≥ q·N^ε for Y = blocks(Q); it would give
L_sep = Ω(N^{1+ε}). Since q < MinDel = Θ(n), Lemma N1 gives ω(G_Y) ≤ 2, so (NR_ε) is false w.h.p.
FR presented it as the calibrated route to N^{1+ε} and as the only route whose proof provably
fails on every twin; both claims, and the open problem built on them, are withdrawn. FR's
heuristic analysis of the contexts is consistent with the lemma: for |Q| < MinDel the outside
alone decides the label.

**What survives** [open]. Only a non-standard joint variant: the least, over separators F, of
Σ_i log c_i(F), where c_i(F) counts the subfunctions of the one separator F on Y_i. Proposition
4.2 gives each block its own separator that ignores it, but no single separator ignores every
block (Proposition 4.1). This is not Nechiporuk's method, and nothing is known about it.

**The calibrators: Proposition 3.3** (FR).
- [paper, refereed] If a pair has a separator of the form h(Σ_p φ_p(w_p)), with the φ_p valued in
  an abelian group K, the subfunction on Y depends on z only through Σ_{p∉Y} φ_p(z_p), so
  χ(G_Y) ≤ |K| and Nechiporuk gives O(N log|K|). This covers the Z₃ twin on every host and the
  twins with Hom(G, Z_p) ≠ 0 on random b.
- [paper, refereed] The odd cycle: the subfunction of the separator OddRun (§6) depends on at most
  4 bits per maximal outside arc (full, the parities of the prefix and suffix runs, an internal odd
  run), so log₂ χ ≤ 4|Y| and the sum is at most 4N.
- [paper, sketch] H_L: the outside of a block of q constraints is at most q + 1 ladder segments,
  each acting on the inside only through its two end bags, so log₂ χ = O(q) and the sum is O(N).
- [heuristic] H_ext: O(N), since the outside determines the context except on small local sets.
- [checked] The disjointness behind Lemma N1, and its sharpness, on small Z₃ and S₃ instances
  (§9).

### 3.5 Restrictions and shrinkage: Proposition 3.4 [paper, refereed; the reading heuristic]

**Proposition 3.4 (restriction rigidity).** Let (A, B) satisfy (H′_d), and let ρ fix a set of
ports to constants. If A|ρ and B|ρ are both nonempty, then ρ leaves at least d ports alive, and the
residual pair (A|ρ, B|ρ) satisfies (H′_d) again.
- *Proof.* Take a ∈ A and w ∈ B consistent with ρ. They agree on the fixed ports, so
  a Δ w ⊆ alive(ρ) and |a Δ w| ≥ d. ∎
- Below d alive ports one side is empty, and every separator restricts to a function that may be
  taken constant. For A₅ C_b a non-trivial residual keeps at least a fraction MinDel/N ≥ 1/1,232
  of the ports alive.
- **Lesson blocks.** Switching a family Λ of pairwise disjoint lessons on or off gives the residual
  curriculum C′ (the lessons disjoint from ∪Λ, on the ports outside ∪Λ), and every separator
  restricts to a separator of (A_{C′}, B_{C′}) (lesson switching: `RESULTS.md`, "Lesson
  switching"; `lean/LessonSwitch.lean`, `separator_family`) [Lean]. Let Λ_on be the union of the
  lessons switched on. The residual inherits Lemma H′ with the same MinDel(b), in the "at least
  MinDel blocks" form: for a ∈ A_{C′} and w ∈ B_{C′}, a ∪ Λ_on ∈ A_C and w ∪ Λ_on ∈ B_C differ
  exactly on a Δ w. A chain of block restrictions is a packing, so it has at most n + m steps (two
  Var lessons of one variable overlap when |G| ≥ 3, and the Con lessons of one block share c_j).
- **Shrinkage** [paper, refereed]. The shrinkage exponent of p-random restrictions is Γ = 2
  (Håstad; Tal) [recalled]. A non-trivial residual has at least MinDel alive ports, and for
  projections at least MinDel ports that read variables (H1). So shrinkage can only be applied with
  p ≥ MinDel/N, and its amplification factor is at most (N/MinDel)^Γ = O(1); with
  p ≤ MinDel/(2N) the residual is non-trivial with probability at most e^{−Ω(N)}.
- **Reading** [heuristic]. Shrinkage *reduces the problem to itself*: the residual is a pair of the
  same kind, with at least MinDel = Θ(N) live ports and Lemma H′ intact. It is not shown to be
  easy, and pairs of the type of Proposition 2.3 keep their hardness under such restrictions. "The
  residual is trivial" and "nothing is gained by shrinkage" are not theorems.

### 3.6 Andreev-type constructions for C_b [heuristic]

Andreev's construction needs residuals of size about log N whose hardness, about N, is selected
by the fixed part (a truth table). For C_b, (a) residuals are trivial below MinDel = Θ(N) alive
ports (Proposition 3.4) [paper, refereed], and (b) on a host of degree Δ the residual pair of a
block restriction depends on ρ only through the values fixed on variables adjacent to alive ones,
O(Δ) of them per alive variable, so the fixed part selects no input [paper, sketch]. So the
standard template fails. "Andreev is dead for C_b" is a statement about one template, not a
theorem.

## 4. The polynomial route

### 4.1 Duality (cited)

`CIRCUIT-RUNGS.md` §5.3, "Duality" [paper, refereed; for total functions, BIVW Corollary 1.3,
read by R4]. For k ≥ 0, exactly one of the following holds: some real polynomial of degree ≤ k in
the N port bits is negative on A_C and positive on B_C; or there are probability distributions μ_A
on A_C and μ_B on B_C with E_{μ_A}[∏_{i∈S} w_i] = E_{μ_B}[∏_{i∈S} w_i] for every |S| ≤ k (μ_A and
μ_B are *k-wise indistinguishable*). FR re-derived it by Gordan's alternative (Proposition 2.1 of
the notes, checked by R8); it is not new.

### 4.2 Proposition 2.2: formula size from moments [paper, refereed, given recalled theorems]

**Proposition 2.2.** If k-wise indistinguishable distributions μ_A on A and μ_B on B exist, every
separator F of (A, B) has L(F) = Ω(k²).
- *Proof.*
  - An approximation q of F within 1/3 has q − 1/2 < 0 on A and > 0 on B, so the approximate degree
    adeg_{1/3}(F) exceeds k (§4.1).
  - A T-query bounded-error quantum algorithm for a total F gives an approximating polynomial of
    degree ≤ 2T (Beals–Buhrman–Cleve–Mosca–de Wolf), so adeg_{1/3}(F) ≤ 2Q(F) [recalled].
  - A De Morgan formula with L leaves is a read-once AND-OR formula on L virtual inputs with
    variables identified, and Reichardt's algorithm evaluates it with Q = O(√L) queries
    [recalled]. The bound L^{1/2+o(1)} of Ambainis–Childs–Reichardt–Špalek–Zhang already gives
    k^{2−o(1)}.
  - So k < 2Q(F) = O(√L(F)). ∎
- **Ceiling.** Q ≤ N, so this route gives at most N².
- This is FR's new content beside the duality. Proposition 2.3 (§3.2) and the doubled host
  (§5.2) are instances.

### 4.3 (TD) and (K) [open; (K) ⇒ (TD) is paper, refereed]

**(TD) at k** [open]: there are k-wise indistinguishable distributions μ_A on A_C and μ_B on B_C.
They may mix cuts and pins, and need not be uniform on anything.
- **(K) ⇒ (TD).** (K) of `CIRCUIT-RUNGS.md` §5.4 asks for a cut J whose two boundary projections,
  of Unif Sat(J) and of Unif Sat(J^c), are k-wise uniform. Push them forward through the projection
  Φ_J of `CIRCUIT-RUNGS.md` Corollary 2.2(1). Each port of Φ_J(x) is a constant or a one-hot bit
  [x_v = h], so k ports read at most k symbols, and the push-forwards are k-wise indistinguishable
  distributions on A_C and B_C. [paper, refereed]
- So (K) with k = N^{1/2+ε} would already give the superlinear bound L_sep = Ω(N^{1+2ε})
  (Proposition 2.2), besides the AC⁰ bound of Theorem 5.2 there. (TD) asks less: no single cut
  and no uniformity (whether it is strictly weaker is not proved). (TD) with k ≥ N^{1/2+ε} is
  [open]; the ceiling is N², at k = Θ(N).
- **What does not bear on it** [a reading, confirmed by R8]. The obstructions of `CIRCUIT-RUNGS.md`
  §5.5 (see its erratum) concern certified uniformity of Unif Sat on cuts; they do not apply to
  (TD) as such. Lemma H′ does not cap this route either (Proposition 2.3).
- **Calibration of (TD)** [open]. Undecided: (TD) might hold for the Z₃ twin too, whose upper bound
  O(N^{log₂ 6}) lies above the ceiling N². The odd cycle passes automatically: its separator has
  L = O(N log N) (§6), so its threshold degree is O(√(N log N)) by Proposition 2.2.

## 5. Transported bounds

### 5.1 The ladder host H_L [paper, refereed; Khrapchenko recalled]

- **A₅.** Lemma 3.2 of `CIRCUIT-RUNGS.md` with a of order 2 gives a literal projection y ↦ w(y) of
  PARITY on L/2 bits (for q = 2 there is no promise). By (F1) and Khrapchenko, L_sep ≥ (L/2)², and
  with N = 364L, **L_sep ≥ N²/529,984**.
- **Z₃** (q = 3). The same lemma projects the promise "Σy ≡ 0 versus Σy ≡ 1 (mod 3)" on L/2 bits.
  Khrapchenko on the promise gives about (L/4)², so L_sep = Ω(N²).
- **Upper side.** On H_L the whole separation problem is in NC¹ (`CIRCUIT-RUNGS.md` §3, "Reading",
  [paper, sketch]), so L_sep is polynomial there.
- **Reading.** The lower bound is PARITY transported through pins; it uses nothing about A₅ beyond
  an involution. H_L has MinDel = 1, so Lemma H′ says nothing there, consistently with §3.

### 5.2 The doubled host H_ext (Proposition 4.3, repaired) [paper, refereed, conditional]

The setting is that of `HOST-MAP.md` §4.2: the curriculum C_{H_ext(v*), g, g′}, the cut J (the
copy-1 constraints) with ∂J = {u_j : j ∈ [m]}, and the projection y ↦ Φ_J(y^{−1}).

**Proposition 4.3** (repaired). If b_{g,g′} is unsatisfiable, every separator of
C_{H_ext(v*), g, g′} has L = Ω(k_H(v*)²). On random hosts, w.h.p. k_H(v*) ≥ n/3600 for every v*
(`HOST-MAP.md` §2.2), so L_sep = Ω(N²), with N = Θ(n) at fixed G and Δ, and poor constants.
- *Proof.* proj_{∂J} Unif Sat(J) is the law of F_H(z)^{−1} with z_{v*} = g and the other
  coordinates uniform, and it is k_H(v*)-wise uniform by the pinned version of Lemma 2.1 there;
  likewise with g′ for J^c (`HOST-MAP.md` §4.2(iv)). By Theorem 2.1 for mixed arities
  (`HOST-MAP.md` §4.3, completed by R6), Φ_J pushes these laws forward to distributions on A_C and
  B_C. A set of k ports reads at most k symbols, so the second alternative of §4.1 holds with
  k = k_H(v*), and Proposition 2.2 gives Ω(k²). ∎
- **Where unsatisfiability enters.** Only in making the pair disjoint. The implication "b_{g,g′}
  unsatisfiable ⇒ L_sep = Ω(N²)" needs nothing more, given the recalled theorems and
  k_H(v*) = Θ(n).
- **For A₅** (the repair; R8, after R6). (NC_5) is false at every v* ∈ P1 ∪ P3: there b_{g,g′} is
  satisfiable for every g′ ∈ g·{elements of order 3}, the two sides meet, and no separator exists
  (`HOST-MAP.md` §1.4). So the bound holds **for v* ∉ P1 ∪ P3 and g of order 5, under (NC_5) at
  v***, and **for any (v*, g, g′) whose b_{g,g′} is unsatisfiable**. Such v* exist, since
  |P1 ∪ P3| ≈ 2n·3^{−Δ}. (NC_5) at every v* ∉ P1 ∪ P3 is the hypothesis (NC_5′) of `HOST-MAP.md`
  §4.5, stated there for Δ ≥ 7: [open], with low confidence. FR's "Ω(N²) conditional on (NC_5)",
  without naming v*, is not used.
- MinDel(H_ext) ≤ Δ: deleting the copy-1 constraints that contained v* leaves a satisfiable system.
  So Lemma H′ says nothing there, consistently with §3.
- **Nothing specific to A₅: the Z₅ twin** [paper, refereed]. For G = Z₅, b_{g,g′} is unsatisfiable
  iff ker_{F₅} M has no vector with v*-coordinate g − g′ (`HOST-MAP.md` §4.4), so on every host
  with ker_{F₅} M = 0 (checkable per host, true on all hosts sampled there, w.h.p. only
  heuristically). Peeling holds for every group, so the proof above gives Ω(N²) verbatim. The Gauss
  port functional over F₅ (ℓ(c_j) = −λ_j b_j, ℓ(σ_j) = 0, ℓ(e_{v,j,h}) = λ_j h, any arity)
  separates the whole pair, and the recursion of §5.4 gives O(N^{log₂ 10}) = O(N^{3.33}). So
  Ω(N²) ≤ L_sep ≤ O(N^{log₂ 10}) for the Z₅ twin.
- **Nechiporuk on H_ext** is O(N) [heuristic] (§3.4): the doubled host does not help that route
  either.
- **Reading.** The H_ext bound is the polynomial method transported through a k-uniform cut, at
  the N² ceiling of the method, as the AC⁰ rung of `HOST-MAP.md` §4 is Braverman transported.

### 5.3 General curricula: a cubic bound [paper, refereed, given the universal lemma, Håstad, Tal]

- **The lemma** (`RESULTS.md`, "The native pair is universal"; `lean/UniversalPair.lean`,
  `state_literal_projection`, `separator_reads`) [Lean]. For CNFs φU(x, ·) and φV(x, ·) with
  disjoint projections there are one curriculum C and a literal projection s with s(x) ∈ A_C iff
  φU(x, ·) is satisfiable, and s(x) ∈ B_C iff φV(x, ·) is.
- **The CNFs.** φU and φV are the Tseitin CNFs of a circuit for Andreev's function A_n with the
  output asserted 1, resp. 0. The circuit has log n block parities (O(n) XOR gates) and a
  multiplexer on n entries (O(n) gates), so it has size O(n). Sol φU = A_n⁻¹(1) and
  Sol φV = A_n⁻¹(0) are disjoint.
- **Size.** 2·(2n) input ports (A_n has 2n inputs), and one port per variable, clause and
  occurrence of each CNF, so N = Θ(n). The linear size of the curriculum is [paper], not Lean (scope
  of the `RESULTS.md` entry).
- **Leaves.** For every separator F, F∘s = ¬A_n, so by (F1)

    **L_sep(C) ≥ L(A_n) = Ω(n³/(log² n·log log n)) = Ω(N³/(log² N·log log N))**

  (Håstad 1998; Tal 2014) [recalled].
- **Reading.** Nothing native is used: this is the cubic record transported. Every explicit formula
  lower bound for a function with linear-size circuits transfers the same way. A bound above N³
  for an explicit native pair would be a new explicit formula lower bound; none above cubic is
  known to FR or R8 [recalled].

### 5.4 The twins: upper bounds [paper, refereed]

- **The Z₃ twin, on every host and for every unsatisfiable b.** The Gauss functional ℓ over F₃
  (ℓ(c_j) = −λ_j b_j, ℓ(σ_j) = 0, ℓ(e_{v,j,h}) = λ_j h) vanishes on every lesson, and ℓ([N]) ≠ 0
  (`CIRCUIT-RUNGS.md` §7.1). So F(w) := [Σ_p ℓ_p w_p ≢ 0 (mod 3)] separates. Put
  R_r(X) := [Σ_{p∈X} ℓ_p w_p ≡ r (mod 3)]. For X = X₁ ⊔ X₂,

    R_r(X) = ∨_{a∈Z₃} (R_a(X₁) ∧ R_{r−a}(X₂)),

  so each indicator of X uses 6 indicators of the halves, and the base cases are literals or
  constants. So T(n) ≤ 6·T(n/2), and **L = O(N^{log₂ 6}) = O(N^{2.585})**.
- **The twins with Hom(G, Z_p) ≠ 0**, on random b: one MOD_p gate of a port functional separates
  (`CIRCUIT-RUNGS.md` §7.2), and the same recursion gives O(N^{log₂ 2p}): O(N²) for p = 2
  (parity), O(N^{log₂ 10}) for p = 5.
- **Lower bounds for the Z₃ twin.** Ω(N) on random hosts (Proposition 4.1; Lemma H′, with
  MinDel ≥ 0.0553m, caps the positive-weight methods there too), and Ω(N²) on H_L (§5.1). On
  random hosts its cost lies between Ω(N) and O(N^{2.585}) [open where].

## 6. The odd cycle: what "no exact cover" and lesson switching give

### 6.1 The pair and its separator [paper, refereed; checked]

Ports Z_N (N odd, N ≥ 3), lessons the N edges {i, i + 1}. A is the set of matching unions, that
is, of the states whose cyclic 1-runs all have even length, and B the set of their complements.
- **The parity witness.** |a| is even on A and |w| is odd on B (`lean/LessonSwitch.lean`,
  `parity_isSeparator`) [Lean]. Parity of N bits costs Θ(N²) leaves (Khrapchenko gives N², and
  x ⊕ y = (x ∧ ¬y) ∨ (¬x ∧ y) gives N² when N is a power of 2).
- **OddRun.** OddRun(w) := "w has a cyclic 1-run of odd length", where the all-ones state [N]
  counts as one run of length N. It separates the pair.
  - For a ∈ A every 1-run is a union of disjoint consecutive edges, hence even, and [N] ∉ A since
    N is odd. So OddRun(a) = 0.
  - For w ∈ B with w ≠ [N], the 0-runs of w are the 1-runs of a matching union, hence even, so
    |[N] ∖ w| is even, |w| is odd, and some 1-run of w is odd. OddRun([N]) = 1 by the convention,
    which is needed: [N] ∈ B has no run bounded by zeros. ∎
- [Lean] `lean/OddRun.lean` (LO): for N = 2k + 1 with k ≥ 1, A is exactly the set of states with
  no odd run (`arrowA_eq`), and OddRun separates the pair (`oddRun_isSeparator`); it differs from
  parity (`oddRun_ne_parity`).

### 6.2 Upper bounds [paper, refereed; checked]

- **Depth 2.** The DNF over the arcs of odd length ≤ N − 2 with zeros at both ends, plus the
  all-ones term, has N(N − 1)/2 terms and O(N³) leaves: OddRun is in depth-2 AC⁰. [Lean]
  `oddRunBits_hasAC`, `evenRunsBits_separates`: the DNF and its dual CNF, at most N³ + 2 entries.
- **FR's formula, O(N log² N).** A balanced recursion carries, for each segment, "all ones", the
  parities of its prefix and suffix 1-runs and "an odd 1-run touching neither end". The run
  parities cost O(n log n) per segment of length n.
- **R8's chain formula, O(N log N)** (R8). For a segment X put So(X) := "X is not all ones and its
  suffix 1-run is odd" and Se(X) := "X is not all ones and its suffix 1-run is even". Then

    So(X′x) = x ∧ Se(X′),  Se(X′x) = ¬x ∨ So(X′),  So(x) = 0,  Se(x) = ¬x,

  a chain with |X| leaves; Po and Pe are defined in the same way from the left. With
  Full(X) := "X is all ones" and Odd(X) := "X has an odd 1-run bounded by zeros of X",

    Odd(X₁X₂) = Odd(X₁) ∨ Odd(X₂) ∨ (So(X₁) ∧ Pe(X₂)) ∨ (Se(X₁) ∧ Po(X₂)),
    OddRun = Full ∨ Odd ∨ (So ∧ Pe) ∨ (Se ∧ Po),

  where the last line is taken on the cycle cut at any point, and its last two terms are the run
  that wraps around. So odd(n) = 2·odd(n/2) + 2n, and **L(OddRun) ≤ 2N log₂ N + O(N)**.
- [checked] Both formulas equal the semantic OddRun on all 2^N inputs for N = 3, 5, …, 21. R8's
  formula has 230 leaves at N = 21 (FR's: 1,108), 22,554 at N = 1,025 (FR's: 170,114) and 106,526
  at N = 4,097; leaves/(N log₂ N) decreases from 2.40 at N = 33 to 2.17 at N = 4,097.
- [Lean] `lean/OddRunFormula.lean` (LF): R8's chain formula, built from the empty segment and
  without propagating constants, computes OddRun (`eval_oddRunF`) with at most
  2N⌈log₂ N⌉ + 5N leaves (`leaves_oddRunF_le_clog`), or 2N⌊log₂ N⌋ + 7N (`leaves_oddRunF_le_log`);
  it separates the pair (`oddRunF_separates`, `exists_formula_separator`). Its leaf counts are
  above R8's (293 at N = 21), with the same leading term.

### 6.3 Lower bound [paper, refereed; checked]

- ∅ ∈ A and {v} ∈ B, since [N] ∖ {v} is a path with an even number of vertices, a matching union.
  So every port is essential, and every separator has at least N leaves. Equivalently,
  Khrapchenko's measure on {∅} × {singletons} is N. [Lean] `eq_univ_of_separates` (every
  separator depends on every port) and `le_leaves_of_separates` (at least N leaves; LF).
- The Khrapchenko measure of the whole rectangle A × B rises to 14.92 at N = 7 and then
  decreases, to 3.09 at N = 21 (9.0 at N = 3) [checked]. It is not the maximum over
  sub-rectangles.
- So the odd-cycle pair costs between N and O(N log N) leaves; whether it costs Θ(N) is [open].

### 6.4 What the odd cycle shows [paper, refereed]

- The odd-cycle pair has no exact cover, and every separator of it satisfies every lesson-switching
  identity (`RESULTS.md`, "Lesson switching"; `lean/LessonSwitch.lean`, `separator_switch`,
  `separator_family`, and `parity_switch` for parity) [Lean]. Yet the pair costs O(N log N) leaves
  and lies in depth-2 AC⁰. So **an argument whose only inputs are "no exact cover" and the
  lesson-switching identities gives at most O(N log N) for formulas**, and no superpolynomial
  bound for depth-2 AC⁰.
- This sharpens the calibration remark of the "Lesson switching" entry ("the identities alone give
  no lower bound"): at the formula level the parity witness, at Θ(N²), overstates the pair by a
  factor N/log N.
- The two sides are at Hamming distance 1 here, so every method that rests on Lemma H′ passes this
  test trivially; the test bites on the other methods.

## 7. The calibration test, repaired [heuristic]

**Calibrators.** Best known costs ("—": no upper bound is established here).

| pair | upper bound | lower bound | mechanism of the lower bound |
|---|---|---|---|
| Z₃ twin, any host | O(N^{log₂ 6}) | Ω(N); Ω(N²) on H_L | blocks; MOD₃ through pins |
| Hom(G, Z_p) ≠ 0, random b | O(N^{log₂ 2p}) | Ω(N) | blocks |
| odd cycle | O(N log N), depth-2 AC⁰ | N | essential ports |
| A₅ on H_L | polynomial (NC¹, sketch) | N²/529,984 | PARITY through pins |
| A₅ on H_ext, b_{g,g′} unsatisfiable | — | Ω(N²) | k-uniform cut, Prop. 2.2 |
| Z₅ twin of H_ext, ker_{F₅} M = 0 | O(N^{log₂ 10}) | Ω(N²) | the same proof |
| A₅ C_b, random host | — | Ω(N) | blocks (Prop. 4.1) |
| universal curriculum, Andreev | — | N^{3−o(1)} | Andreev through the lemma |

**The test** (FR's definitions, in R8's repaired form). A lower bound
L_sep(A₅ C_b, random host) ≥ f(N), obtained by a method 𝔐, is *calibrated* if:
- **(CT1)** for each twin T on the same host family (the Z₃ twin, and the twins with
  Hom(G, Z_p) ≠ 0), either 𝔐 uses a hypothesis that is false for T, or f = ω(U_T), with U_T the
  upper bound of the table (ω, not ">", against an O-bound);
- **(CT2)** f is not obtained by projecting a known hard function (PARITY, MOD_q, Andreev's
  function) into the pair. This is a nativeness filter, not a calibration. On random b, H1 caps
  such projections at N/MinDel ≤ 1,232 crossing-sensitive bits, since every relevant bit of
  PARITY, MOD_q and Andreev's function is crossing-sensitive. Coded projections, from a source pair
  at weighted distance ≥ MinDel (of the type of Proposition 2.3), pass H1; none is known, and
  (CT2) excludes them by fiat;
- **(CT3)** a method that claims ω(N log N) uses a hypothesis violated by the odd-cycle pair, that
  is, more than "no exact cover" and the lesson-switching identities (§6.4).

**What was repaired** (R8).
- FR's (CT1) had the single alternative "f > U_{Z₃}". That is too weak: the twins with
  Hom(G, Z_p) ≠ 0 have U = O(N^{log₂ 2p}), above U_{Z₃} for p ≥ 5, and a bound with
  N^{2.585} < f ≤ N^{3.32} is not shown to fail on a Z₅-quotient twin. The test is per twin.
- FR justified (CT2) by H1 alone, which misses coded projections.
- FR's (CT3), "𝔐 proves at most Õ(N) for the odd cycle", holds for every correct proof, since every
  correct bound is O(N log N) there; as stated it only detects errors. The form above is the
  useful one. The odd cycle has its sides at distance 1, so methods resting on Lemma H′ pass it
  trivially.

**Motivation and verdict.** As in `CIRCUIT-RUNGS.md` §§7.3–7.4. At the formula level every twin
has polynomial cost, so the test is about specificity to A₅, not about soundness. After the
repairs the test is coherent and well motivated (R8). Under it nothing on random hosts is
calibrated now: (NR_ε) is false (§3.4) and (TD) is undecided (§4.3). FR's reading that the
alternative f = ω(U_T) is closed in practice, because beyond N² only shrinkage is known and §3.5
blocks its amplification on random hosts, is [heuristic].

## 8. Circuits [paper, refereed; the gate-elimination reading heuristic]

- **Size.** Every fan-in-2 circuit separator has at least s_sat = Θ(n) = Θ(N/|G|) gates
  (Proposition 4.1). The only constant proved is s_sat ≥ n/3600, and since s_sat < m = N/182 the
  constant per port is below 1/182.
- **No essential port**, promise sensitivity 0 and block sensitivity at most N/MinDel
  (Proposition 4.2).
- **Gate elimination** [heuristic]. It needs a family of restrictions that preserves the class, a
  progress measure, and at least c gates killed per unit of progress.
  - Single-port restrictions leave the class: fixing p := 0 gives (A_{C−p}, {w ∈ B_C : p ∉ w}),
    which is not an arrow-of-time pair. Lesson restrictions preserve it (§3.5).
  - (i) No port is essential (Proposition 4.2), so the standard step "fix an essential variable of
    fan-out ≥ 2 or 3" has no starting point.
  - (ii) A chain of lesson restrictions is a packing, with at most n + m = N/104 steps (A₅, Δ = 4:
    N/(n + m) = 182m/(7m/4) = 104). A bound c·N then needs about 104c gates killed per step on
    average: gates fed by many of the up to 236 ports of a Var lesson must become constant, not
    pass-through. (FR wrote ≈ 78c, an arithmetic slip corrected by R8.)
  - (iii) Promise sensitivity 0 and block sensitivity ≤ N/MinDel make the usual non-degeneracy
    invariant ("the restricted function still depends on every remaining variable") unavailable.
  - So gate elimination starts only at block level and certifies Θ(n) = Θ(N/|G|), far below the
    records (3 + 1/86)n (Find–Golovnev–Hirsch–Kulikov, FOCS 2016) and 3.1n − o(n) (Li–Yang,
    STOC 2022) [recalled], in the input-length normalisation.

## 9. Numerical checks [checked]

**What these are.** Exact computations with R8's code, independent of FR's (FR's code was used
only to compare numbers), run to detect reasoning errors; they do not replace the proofs. The
instances are tiny. The scripts and logs are in the working notes, not in the repository.

- **The odd cycle** (§6), N = 3, 5, …, 21, on all 2^N inputs. A is generated from the edge
  matchings, and |A| is the Lucas number (4 to 24,476); A ∩ B = ∅. The semantic OddRun (the
  depth-2 DNF), FR's formula re-implemented from FR's notes, and R8's chain formula all separate.
  Leaves: FR's 57 to 1,108, R8's 16 to 230. The Khrapchenko measure of the whole pair goes from
  9.0 to 3.09, with the same numbers as FR's.
- **Odd-cycle leaf counts**, N = 33 to 4,097. FR's formula reproduces FR's counts (2,027, 30,316
  and 170,114 at N = 33, 257 and 1,025). R8's has 400 to 106,526 leaves, about 2.2·N log₂ N.
- **Proposition 4.2 and Lemma N1** (§§2.3, 3.4). Full enumeration of A_C (27,295 to 2,834,491
  lived states) on Z₃ instances with MinDel = 2 (one hand-made with repeated scopes, n = m = 4,
  N = 44; four random, n = 5, m = 6, N = 66) and on an S₃ instance with MinDel = 2 (n = m = 4,
  N = 80).
  - A_C ∩ B_C = ∅, and no pair is at distance 1 (promise sensitivity 0).
  - For every T with |T| ≤ 1 the outside projections are disjoint (4 of 4; 6 of 6 on each random
    instance; 4 of 4 for S₃).
  - For |T| = 2 = MinDel they meet for most T (4 of 6 on the hand-made Z₃ instance, 12 of 15 on
    each random one, 4 of 6 for S₃), so the threshold is sharp.
  - A first hand-made S₃ instance had MinDel = 1 and serves only as a sharpness check at |T| = 1
    (2 of 4 sets disjoint). A random S₃ search at n = m = 4 found no instance with MinDel ≥ 2.
- **Propositions 2.3 and 3.1** (§§3.1–3.2), on toy codes with N = 12 to 20 and K = 3 to 8. The
  first differing AND-moment degree equals the minimum coset weight in every case, and
  max ‖Γ‖/max_i ‖Γ ∘ D_i‖ ≤ N/d over 200 matrices Γ per code.

## 10. Literature

R8 recalled the published statements below, or relied on FR's reading of abstracts; none was
re-read for this file, except where marked.
- **Adversaries and Khrapchenko.** Khrapchenko (1971); Koutsoupias (1993); Laplante–Lee–Szegedy
  (CCC 2005; Computational Complexity 15, 2006): L ≥ ADV(f)², for partial functions through KW;
  Špalek–Szegedy (Theory of Computing 2, 2006): the positive-weight adversaries are equivalent;
  Høyer–Lee–Špalek, "Negative weights make adversaries stronger" (STOC 2007): the property-testing
  barrier. [recalled]
- **Karchmer–Wigderson and its LPs.** Karchmer–Wigderson [recalled, standard];
  Karchmer–Kushilevitz–Nisan (SIAM J. Discrete Math. 8, 1995): the LP bound, at most quadratic for
  every function [recalled; FR read the abstract]; Razborov, "On submodular complexity measures"
  (Boolean Function Complexity, LMS Lecture Note Series 169, 1992) [recalled];
  Aho–Ullman–Yannakakis, with Spira, for the partition number [recalled].
- **Nechiporuk's method** [recalled, standard].
- **The polynomial method.** Beals–Buhrman–Cleve–Mosca–de Wolf (J. ACM 48, 2001); Reichardt
  (SODA 2011); Ambainis–Childs–Reichardt–Špalek–Zhang (FOCS 2007; SICOMP 2010) [recalled];
  Bogdanov–Ishai–Viola–Williamson, Corollary 1.3, as in `CIRCUIT-RUNGS.md` §5.3 [read by R4].
- **Shrinkage and cubic bounds.** Andreev's function; Håstad (SICOMP 27, 1998); Tal (FOCS 2014):
  L(A_n) = Ω(n³/(log² n·log log n)) [recalled; Tal's form read by FR in a search snippet]. No
  explicit formula lower bound above cubic was found [recalled].
- **Codes.** The GV-type bound for random linear codes and their cosets [recalled, standard].
- **Circuits.** Find–Golovnev–Hirsch–Kulikov (FOCS 2016); Li–Yang (STOC 2022) [recalled].
- **Group equations.** Goldmann–Russell (2002): equations over a non-abelian group are
  NP-complete [recalled].

## 11. Reading

- **Random hosts.** For A₅ C_b only Ω(N) is proved, and it is tight as a block count. The classical
  methods are capped there: positive weights at (N/MinDel)², KW covers and fooling sets at
  2N/MinDel, rank and submodular measures at O(N), Nechiporuk at O(N) (R8), and shrinkage reduces
  the problem to itself. Two routes are not capped by Lemma H′: the polynomial route ((TD),
  ceiling N²) and the KKN partition LP (ceiling O(N²) for every function). Both are open for this
  pair, and Proposition 2.3 shows that linear distance does not exclude them.
- **Transported bounds.** The quadratic bounds on H_L (PARITY through pins) and on H_ext (the
  polynomial method on a k-uniform cut, which works for Z₅ too), and the cubic bound for general
  curricula (Andreev's function through the universal lemma), show that formula lower bounds land
  on native pairs through literal projections. None says anything specific to A₅.
- **The odd cycle.** "No exact cover" and the lesson-switching identities give at most O(N log N)
  for formulas. A superlinear bound must use more.
- **(TD) and (K).** (K) gives AC⁰ bounds through Braverman (`CIRCUIT-RUNGS.md` Theorem 5.2) and,
  at k ≥ N^{1/2+ε}, superlinear formula bounds through Proposition 2.2. k-wise
  indistinguishability does not suffice for AC⁰ (`CIRCUIT-RUNGS.md` §5.3), but it suffices for
  formulas: at this level the weaker (TD) can replace (K). [a reading]
- **What this is not.** De Morgan formula size is a weak measure at the polynomial scale: the best
  explicit lower bounds are cubic, and superpolynomial ones are open. The bound proved here for
  A₅ C_b on random hosts is linear, and the quadratic and cubic bounds are classical bounds
  transported. The caps of §3 concern methods, not the pair: they do not show that a superlinear
  bound is false. Nothing here proves NP ⊄ P/poly, and none of this bears on P versus NP
  directly.

## 12. Open

- **(TD)** for A₅ C_b on random hosts with k ≥ N^{1/2+ε} (it gives N^{1+2ε} through Proposition
  2.2); also for the Z₃ twin, to decide its calibration. (K) implies it.
- **The KKN partition LP** of KW for the pair: signed duals are not bounded by Lemma H′.
- **The joint Nechiporuk variant** (§3.4).
- **Exact costs.** The Z₃ twin on random hosts (between Ω(N) and O(N^{log₂ 6})), and the odd
  cycle (between N and O(N log N)).
- **(NC_5) at v* ∉ P1 ∪ P3** ((NC_5′) of `HOST-MAP.md` §4.5; low confidence), on which the A₅ case
  of §5.2 depends.
- **A₅ gadget encodings** [open; the consequences heuristic]. A linear-size encoding of arbitrary
  CNF pairs as fixed-cut pinned splits of A₅ C_b on designed hosts, as H_ext encodes the inversion
  pair (equations over a non-abelian group are NP-complete, Goldmann–Russell [recalled]), would
  give N^{3−o(1)} for A₅ C_b on designed hosts, above U_{Z₃}. It would be worst case
  (MinDel = O(1), like H_L), use only non-abelianness, and be Andreev transported.
- **A calibrated superlinear bound** for A₅ C_b on random hosts, in the sense of §7.
- **Above N³** for any explicit native pair: it would be a new explicit formula lower bound.
- **(NR_ε) is not open**: it is false (§3.4).

## Credits

- **Theory:** FR. Proposition 4.1 and its circuit form; Proposition 4.2 with the sensitivity
  remarks; Proposition 3.1 (re-derived; it is the barrier of Høyer–Lee–Špalek); Proposition 3.2;
  coded parity (Proposition 2.3); Proposition 2.2 (and Proposition 2.1, re-derived; it is the
  duality of `CIRCUIT-RUNGS.md` §5.3); restriction rigidity (Proposition 3.4) and its lesson-block
  form; Nechiporuk on the calibrators (Proposition 3.3); the bounds on H_L; the doubled-host bound
  (Proposition 4.3); the cubic bound through the universal lemma; the recursion for the twins; the
  odd-cycle separator (OddRun, depth 2, the O(N log² N) formula); the calibration test; the circuit
  remarks; the literature; and the odd-cycle computations of the working notes.
- **Refereeing:** R8. R8 checked every claim step by step, re-ran every computation reported here
  with independent code, and required the corrections included here:
  - (NR_ε) false, with the withdrawal of "the calibrated route to N^{1+ε}", of "the only route
    whose proof provably fails on every twin" and of FR's first open problem; and the remark that
    ε → 1 was not reachable there as stated;
  - H_ext stated for v* ∉ P1 ∪ P3 under (NC_5) at v*, or for b_{g,g′} unsatisfiable, in place of
    "conditional on (NC_5)";
  - O(N log N) in place of O(N log² N) as the best formula for the odd cycle, and "between N and
    O(N log N)" for its cost;
  - Proposition 2.1 cited as `CIRCUIT-RUNGS.md` §5.3, and Proposition 3.1 as the property-testing
    barrier;
  - "partition number = L_sep up to a polynomial" replaced by L_sep ≥ χ(KW);
  - for shrinkage, the inequality as proved and "reduces the problem to itself" as a reading;
    "Andreev is dead for C_b" as a reading;
  - Nechiporuk on the calibrators: a sketch for H_L and a heuristic for H_ext, not [paper]
    throughout;
  - the calibration test: (CT1) per twin and with ω, (CT2) as a nativeness filter that excludes
    coded projections by fiat, (CT3) in its useful form;
  - ≈ 104c in place of ≈ 78c.
- **R8's own arguments:** Lemma N1 and its consequence for Nechiporuk; the chain formula for the
  odd cycle; the identification of Propositions 2.1 and 3.1 as known; the tightness of
  Proposition 4.1 as a block count; the weighted form of Proposition 3.1 for projections; the
  joint Nechiporuk variant as the only survivor.
- **Background used:** KB's Lemmas H′ and H1 and the constant δ* (`CIRCUIT-RUNGS.md` §5.5,
  refereed by R5); KH's doubled host with R6's corrections (`HOST-MAP.md`); AC's pinned splits and
  ladder host (`CIRCUIT-RUNGS.md`, refereed by R4); the universal projection lemma and lesson
  switching (Lean).

## Changelog

- 2026-12-10: first version. The linear bound L_sep ≥ s_sat + 1 (Proposition 4.1), tight as a
  block count, and no essential port (Proposition 4.2); the caps from Lemma H′ on positive-weight
  adversaries (the barrier of Høyer–Lee–Špalek), Karchmer–Wigderson covers and fooling sets and,
  by R8, Nechiporuk's method, so FR's (NR_ε) is false; rank and the KKN LP; coded parity;
  restriction rigidity and shrinkage, with its reading; the polynomial route (Proposition 2.2;
  the duality is `CIRCUIT-RUNGS.md` §5.3) and (TD); the transported bounds on H_L, on H_ext in its
  repaired form and for general curricula through the universal lemma; the upper bounds for the
  twins; the odd cycle, with R8's O(N log N) formula; the repaired calibration test; the circuit
  remarks; a summary of R8's checks. All of R8's corrections are included. Nothing here relies on
  KP's Theorem A of `CIRCUIT-RUNGS.md` §5.5, which has been found false (erratum there).
- 2026-12-10: the odd-cycle separator and its depth-2 form are in Lean (`lean/OddRun.lean`, LO);
  §§0, 6 and the tags updated. "(TD) is strictly weaker" replaced by what is proved.
- 2026-12-10: Propositions 4.1 and 4.2, the tightness of §2.2, R8's O(N log N) formula and the
  lower bound N for the odd cycle in Lean (`lean/DeMorgan.lean`, `lean/OddRunFormula.lean`, LF);
  status, tags and §§2, 6 updated.

# The top-down route: slice, band, and a host without handles

**Status: a living document, started on 2026-12-09.** The route of `README.md` asks for a
curriculum whose lived states are hard to separate from the unlived ones. This file works on that
question top-down. It starts from the circuit (a general circuit for the lived states of one
slice), moves it to monotone functions (the slice, then the band), and asks what a lower bound for
those monotone functions would have to look like. The answer so far is a list of obstructions. Each
one rules out a family of techniques or hosts. Together they leave a narrow set of requirements,
(E1)–(E8) in §6.

Tags, as in `README.md`, with three more:
- **[Lean]**: proved in Lean, with no `sorry` and no `native_decide`. The four modules of this file
  (`lean/SliceBand.lean`, `lean/SliceCircuit.lean`, `lean/ForcingSwitch.lean`,
  `lean/LatinHost.lean`) are audited: `#audit_project` checks 9,424 declarations and finds only
  `propext`, `Classical.choice` and `Quot.sound`.
- **[paper]**: proved on paper. **[paper, sketch]**: the argument is written down but not in full.
- **[measured]**: measured with the scripts in `a5-killtest/` (commands in its README).
- **[checked]**: a brute-force or numerical check run with the scripts of the working notes. Those
  scripts are not in the repository.
- **[cited]**: a published statement whose text was read. **[recalled]**: a published statement
  recalled or read in an abstract only, not checked.
- **[open]**: not proved.

The letters A, C, D, E, F, G, H, I, J, K, L, M, Q, W, Z name the working notes each result came
from. They are kept so that later rounds can refer to them (for example "obstruction M" or
"requirement (E8)").

**Nothing here proves NP ⊄ P/poly.** A statement marked "(⇒ NP ⊄ P/poly)" would imply it if it
were proved.

## 0. Summary

- **The chain is exact up to N^b.** For fixed band width b, three sizes are polynomially related:
  the general circuit size of the slice separator, the monotone size of the slice function f₀ and
  the monotone size of the band function f_b. [Lean, `SliceCircuit`, `SliceBand`]
- **The line.** A monotone bound mon(f_b) ≥ 2^β gives NP ⊄ P/poly once
  β − b·log₂(eN/b) = ω(log N). [paper; the circuit part, with b·log₂N in place of b·log₂(eN/b),
  is in Lean]
- **Every known monotone bound is far below the line.** Their negatives are heavier than their
  positives by a constant fraction of N, or by a growing multiple of the witness weight. [§3]
- **The host must be latin, and latin is not enough.** Predicates with one-variable flips (all
  3-forcing predicates) make the gadget curriculum non-binding as soon as one variable is a
  sunflower centre (Lemma T, [Lean]). Latin predicates have
  no flips [Lean], but every rigidity fact proved for A₅ also holds for x + y + z = b over Z₃,
  which Gaussian elimination solves (obstruction M).
- **Every known technique reads a local handle, and a handle is an algorithm** (obstruction L).
  An argument for A₅ must be global, must use the circuit, and must see non-commutativity.
- **The line is the Razborov–Rudich line on the slice.** A natural proof of a band bound above the
  line would break pseudorandom functions, and pseudorandom slice functions are already monotone:
  monotonicity is not a refuge on the slice. [paper, sketch, conditional on PRFs; §5ter]

## 1. The chain

### 1.1 Lived states on a slice (A)

- **Weights.** [paper, from `lean/LawHub.lean`] If every option has exactly ν elements, every state
  reached after j ≥ 1 writes has weight t − 1 + jν. LawHub does not impose a uniform ν; the route
  assumes it, and the audit below shows it is cosmetic.
- **Lived = Reach ∧ Hit.** In the repo's sense a lived state is a reachable prefix state in which
  every option meets s ∖ H. Hit is a monotone CNF of size |K|·ν. Both Reach and Lived are in NP and
  are slice functions. Below, Reach stands for either.

### 1.2 Berkowitz on the slice

Notation: N ports; f_w = Reach_K ∧ [|s| = w]; Pos_w and Neg_w are the lived and unlived states of
weight w; sep_m(w) is the least monotone size of a g with g = 1 on Pos_w and g = 0 on Neg_w; L is
size over {∧, ∨, ¬}.

- [paper] (a) L(f_w) ≤ sep_m(w) + O(N·w). (b) sep_m(w) ≤ 2·L(f_w) + O(N²·w). (c)
  L(Reach_K) ≤ (N+1)·max_w L(f_w) + O(N²).
- [Lean] `SliceCircuit.not_eq_thrOut`: on the slice weight x = w, ¬x_q = T_w(x ∖ q).
  `SliceCircuit.dual_rail`: every program with NOT gates anywhere gets a positive and a negative
  copy of each entry, in a monotone program that also contains every T_w(x ∖ q).
  `SliceCircuit.berkowitz_slice` (Lemma B): a circuit of size s, with any number of NOT gates,
  agrees on the slice with a monotone circuit of size ≤ 2s + N(3 + 2N(w + 1)). Every gate is
  counted, inputs and constants included.
- **Audit remark.** [paper] (a)–(c) hold for every function cut into weight classes. The "native
  slice" of the learner adds nothing; the content is Berkowitz's.

### 1.3 One curriculum is enough (A)

[paper] The language {(s, K) : Reach_K(s)} is in NP (the witness is the order of writers). If
NP ⊆ P/poly, hard-wiring any polynomial-size family K_n, even random or non-constructive, gives
polynomial circuits for Reach_{K_n}. So a superpolynomial bound for one family K_n suffices.

### 1.4 The exact statement (A)

[paper] NP ⊄ P/poly ⇔ there are polynomial-size curricula K_n and weights w_n with sep_m(w_n)
superpolynomial in N_n.
- ⇐ is §1.3 then §1.2(b).
- ⇒ needs a fixed K_n that is universal *in the state*. `LawHub.lean` does not give one: in
  `hub_lived_iff_exactCover` the input is the curriculum, not the state. One is built with
  activators (template K_{H,2} over all triples, tokens e_{v,j,b}, activators a_{j,α}, dummy
  cells). SAT(φ) ⇔ Reach_K(s(φ)). [checked: 0 mismatches on 140 instances, 25 of them
  unsatisfiable] The map φ ↦ s(φ) is polynomial-time but not a monotone projection.

### 1.5 The monotone function M_j is not the bottleneck (A)

- **Theorem A.** [paper modulo GGKS, cited] For the activator template K_{H,M} over a hard wiring
  of `Statement.lean`, with M = n^C, C_m(M_{n+m}) ≥ n^{Ω(n/log n)} = exp(Ω(n)), on
  N = O(m·M⁵) ports. The reduction CSP-SAT_{H,M} = M_{n+m} ∘ (monotone projection) is checked.
  [checked: 0 mismatches on 300]
- **Theorem B.** [paper; checked: 0 mismatches on 400] On the same K_{H,M}, Reach_K is in P by
  peeling, in time O(N·M): the present activators name the constraint lessons (private pointers),
  then each variable has one consistent value. So sep_m(w) is polynomial for every w.
- **Reading.** For this K there is a proved exponential gap (modulo GGKS) between M_j and the slice
  separator. All of Theorem A's hardness comes from heavy negatives: Bob's 0-inputs carry about
  M⁵/O(1) times as many activators as the slice. On the slice the same game has an O(log n)-bit
  protocol.

### 1.6 The chain in one line

```
general circuit deciding Pos_w on the slice w, size s (NOT gates anywhere)
  ⇒ berkowitz_slice     monotone circuit agreeing on the slice, size 2s + N(3 + 2N(w + 1))
  ⇒ sep_to_band_zero    monotone circuit for f₀ on all inputs, + N + 4 + 2N(w + 2)
  ⇒ band_circuit        monotone circuit for f_b, size N^b·(previous + b(2 + 2N(N + 1)))
```

`SliceCircuit.slice_to_band` is the composition. Conversely `SliceCircuit.band_zero_circuit` turns
a monotone circuit for f_b into one for f₀ at N + 3 + 2N(w + 2) more gates. [Lean]

## 2. The band function and its recurrence

### 2.1 Definition (C)

States are sets x ⊆ [N]. Fix a family `pos` of positives, all of size w.

  f_b(x) = band pos w b x :⇔ w + b + 1 ≤ |x| ∨ x contains a positive.

- [Lean] `SliceBand.band`, `SliceBand.band_mono` (monotone), `SliceBand.band_zero_slice` (on
  |x| = w, f₀ is "x is a positive"), `SliceBand.band_zero_iff` (f₀ = f_b ∨ T_{w+1}).
  `SliceCircuit.bandFn` is the same function on `Fin N → Bool`; `SliceCircuit.bandFn_slice`: on the
  slice every f_b is the family of positives.
- A monotone circuit for f_b rejects every set of weight ≤ w + b without a positive: its negatives
  may be up to b ports heavier than its positives. f₀ is the goal; for b ≥ N − w, f_b = M_j.
- [paper] f₀ = f_b ∨ T_{w+1} gives mon(f₀) ≤ mon(f_b) + O(N·w): a smaller b is a harder lower
  bound. [checked: 520,192 cases, 0 mismatches]
- **Transfer.** [paper] Any distributional monotone bound for M_j whose negatives weigh ≤ w + b is
  a bound for f_b. **Free anchoring.** [paper] M_j restricted to any slice W is in NP, so the anchor
  need not be the least lived slice.

### 2.2 The recurrence (E)

- **Lemma.** For w + e + 1 ≤ N, f_{e+1}(x) holds iff at least N − (w + e) ports q satisfy
  f_e(x ∖ {q}). [paper; Lean, `SliceBand.band_succ`, and `SliceCircuit.bandFn_succ` as a threshold
  of the N restrictions x_q := 0]
- [checked: recurrence for e = 1..3 on every x, 0 mismatches]

  | families | points |
  |---|---|
  | 60 random families (N ≤ 11) | 91,744 |
  | LawHub curricula (positives = lived states, 1–2 hubs, ν = 2–3) | 168,064 |
  | matching in kernel-R form (ports = vertices, ν = 2) | 79,360 |

- **Circuit form.** [Lean] `SliceCircuit.band_succ_circuit`: a monotone circuit of size s for f_e
  gives one of size N·s + 2 + 2N(N + 1) for f_{e+1}. `SliceCircuit.band_circuit`: size
  N^b·(s + b(2 + 2N(N + 1))) for f_b from size s for f₀, whenever w + b ≤ N.
- **Sharper on paper.** [paper] Sharing restrictions by the set D of zeroed ports gives
  mon(f_b) ≤ Σ_{i≤b} C(N,i)·(mon(f₀) + O(N log N)) ≤ (eN/b)^b·(mon(f₀) + O(N log N)). The Lean
  threshold costs O(N²) instead of O(N log N); this changes nothing below.
- **b = 1 is the goal.** mon(f₁) ≤ N·mon(f₀) + O(N log N) and mon(f₀) ≤ mon(f₁) + O(N·w). The same
  holds for depth (+O(log N), monotone NC¹ threshold, AKS [recalled]) and for monotone formulas,
  up to poly(N).

### 2.3 Where the missing NOT comes from

- **Pseudo-negation.** [paper; checked, 0 mismatches] S_q(x) := f₀(x with x_q := 0) equals ¬x_q
  on Pos_w and on the negatives of weight w + 1. It is 0 on the negatives of weight w, which is
  harmless. This is Berkowitz's trick moved up one slice: the negation is no longer a fixed
  threshold but f₀ restricted. Each step of the band costs a factor N.
- **Inverter budget.** [paper + recalled] On a band of b + 1 slices it suffices to invert the b
  sorted bits T_{W+1..W+b}(x); Fischer's inverter does it with ⌈log₂(b + 1)⌉ NOTs. So monotone
  circuits on a band are ⌈log₂(b + 1)⌉ inverters short of full power. For b = 1, one NOT suffices
  [checked: explicit formula, 1,778 cases]. The recurrence pays this budget without NOTs, at a
  factor N^b.
- **DAG-game version.** [paper] For a positive P and a negative Q′ of weight w + 1: Bob finds
  q ∈ Q′ ∖ P by counting; the game of f₀ runs on (P, Q′ − q); its answer p ∈ P ∖ (Q′ − q) is not q,
  so p ∉ Q′. One copy per q.

### 2.4 The line

- **Budget.** B(b) := log₂ Σ_{i≤b} C(N,i) ≤ b·log₂(eN/b) (for b ≤ N/2).
- **Statement.** [paper] Take positives from a polynomial-size curriculum. A bound
  mon(f_b) ≥ 2^β with β − B(b) = ω(log N) (⇒ NP ⊄ P/poly) gives a superpolynomial general bound
  for the slice separator, hence NP ⊄ P/poly by §1.3 and free anchoring. By `slice_to_band`
  [Lean], the circuit part already holds with b·log₂N in place of B(b): N^b·(2s + O(N³)) ≥ 2^β
  forces s ≥ 2^{β − b·log₂N}/2 − O(N³).
- **Formulas.** Formula size gives β > C_f·b·log₂N + ω(log N), with C_f ≈ 5.3 the exponent of a
  monotone threshold formula (Valiant [recalled]).
- **Consequence.** A band bound says something only beyond 2^{b log N}. The window
  1 ≤ b < (witness weight) is not free: it sits under the line unless β grows faster
  than b·log N. [paper]
- **Test cases**, all easy at b = 0, hence at b = 1:

  | family | b = 0 | b = 1 |
  |---|---|---|
  | perfect matching in kernel-R form | P (Edmonds) [recalled] | polynomial [paper] |
  | K_⊕ (D) | P (Gauss over GF(2)) | polynomial [paper] |
  | K₃ (D) | P (Gauss over GF(3)) [paper; checked] | polynomial [paper] |
  | K_{H,M} (A, private pointers) | P (peeling, Theorem B) | f_b ≤ (eN/b)^b·poly |

  For K_{H,M} an exp(Ω(n)) bound can only hold at b ≥ Ω(n/log N) [paper]; the GGKS reduction uses
  negatives about c·M⁵ times the slice, so the crossover b* is O(M⁵·w). [open: b* ≈ w(F) =
  Θ(n/log n), where the GGKS bound n^{Ω(w(F))} meets N^b]

## 3. The (b, β) chart (H)

b is the weight of the negatives actually used minus that of the positives; β is the exponent of
the bound. A bound is useful only above the line β = B(b) + ω(log N). Since every monotone function
has mon ≤ O(2^N/N^{3/2}) [recalled], β < N − 1 for large N: **a method with b ≥ N/2 can never
cross the line**, whatever its exponent.

| bound | model | negatives used | b | β | status |
|---|---|---|---|---|---|
| Razborov 85, clique | circuits | (k−1)-partite complete graphs | ≈ 0.9N | Θ(log² N) | off the chart |
| Razborov 85, perfect matching | circuits | Hall violators | ≈ N/2 | Θ(log² N) | off the chart |
| Alon–Boppana 87, clique | circuits | colourings | ≈ N | N^{1/6} log N | off the chart |
| Andreev 85 / AB, POLY | circuits | density 1 − 1/M | ≈ N(1 − o(1)) | N^{1/8−ε} to N^{1/4}√log N | off the chart |
| CKR 20, Harnik–Raz | circuits | 1/2-biased | ≈ N/2 − √N | Ω(√N/log N) | off the chart |
| CKR 20, clique k = n^{1/3−δ} | circuits | G(n, p) | ≈ N(1 − O(log n/k)) | (δ²k/2) log n | off the chart |
| Rossman 10, k constant | circuits | clique-free at density 2p | ≈ pN = Θ(N^{1−1/(k−1)}) | (k/4) log n | far below the line |
| GGKS 18, GKRS 18, LMMPZ 20 | circuits | Bob's lifted inputs | ≈ (1 − 2^{−k})N | n^{Ω(w(F))}, exp(n^ε) | off the chart |
| Pitassi–Robere 17 | formulas | Bob heavy | ≈ c_k·N, c_k ≥ 1/2 | αN | below by ≈ C_f·log N/α |

Sources: the survey arXiv 2202.08909 and CKR arXiv 2012.03883 [cited]; Rossman, LMMPZ and PR17
from abstracts [recalled]. With all hidden constants set to 1, at N = 10⁶ every ratio β/B(b) lies
between 10⁻⁵ and 10⁻⁴ [checked].

- **Closest to the line.** For formulas, Pitassi–Robere 17: the ratio β/(C_f·b·log₂N) only decays
  like 1/log N, but b ≥ N/2 and the model gives NP ⊄ NC¹ at best. For circuits, CKR 20: the excess
  would have to drop from N/2 to about √N/log² N. The lightest negatives are Rossman's (b = o(N)),
  with a tiny β.
- **Correction.** [recalled, abstract] Rossman's *proved* average-case theorem uses two
  densities (p against 2p), so b = Θ(pN) = Θ(W). The single-density form, which would give
  b ≈ √(W log n), is a conjecture. Either way b·log N ≫ (k/4) log n.
- **Three mechanisms, each forcing the excess.** [paper]
  - **(O1) p-biased approximation with robust sunflowers** (Rossman, CKR). Positives on a slice w
    have spread r ≥ w/N, and the per-gate error 2^{−β} forces pN ≥ 2B·w·β, so b ≥ (2Bβ − 1)·w.
    This never crosses the line.
  - **(O2) dense negatives** (Razborov by colourings, Andreev, Alon–Boppana, `MonoPoly.lean`). A
    clause of width r must fail on ≤ M^{−r} of the negatives, so b ≥ N(1 − 1/M) − w ≥ N/2.
  - **(O3) projective lifting** (GGKS, GKRS, LMMPZ, dRMN+, PR17). Each lifted clause has its
    Y-part satisfied with probability 1 − 2^{−k}, so b ≈ (1 − 2^{−k})N; making Bob lighter is
    excluded by the density lemmas of §5, C.
- **No known method has a favourable trade-off.** In (O1) b grows linearly with β; in (O2) and (O3)
  b/N is bounded below. Crossing the line needs negatives within about β/log N of the positives,
  that is, a slice measure.

## 4. The A₅ host (G)

**Encoding.** Fix G = A₅ and a random 3-uniform d-regular hypergraph H on n variables, m = dn/3
constraints, injective scopes W(j, r).
- Ports: hubs; a constraint port c_j per constraint; selectors σ_{j,b}, b ∈ G; cells e_{v,j,h} for
  every incidence (v, j) and h ∈ G.
- Lessons (each with the hubs): Var(v, g) = {e_{v,j,h} : j ∋ v, h ≠ g}; Con(j, a) = {c_j,
  σ_{j,a₁a₂a₃}} ∪ {e_{W(j,r),j,a_r} : r = 1, 2, 3}, for a ∈ G³.
- **The selector cube D.** All hubs, constraint ports and cells, and exactly one selector σ_{j,b_j}
  per constraint. All states of D have weight t − 1 + 182m.
- [paper] On D, Reach ⇔ the system x_{W(j,1)}x_{W(j,2)}x_{W(j,3)} = b_j is solvable, and lived
  pasts ↔ solutions (a bijection). So a slice separator restricted to D decides planted against
  random right-hand sides.

**What the host has.**
- **NP-complete, no WNU.** [paper; pp-definitions measured, `a5-killtest/logs/ppdef.log`] The
  selector language Γ = {R_b} pp-defines multiplication by constants, the centre {1}, constants, the inverse
  and the multiplication graph. So Pol(Γ) is the projections for every finite simple non-abelian
  group: no WNU, no Taylor term, no Mal'tsev term. Goldmann–Russell [cited] gives NP-completeness
  of group equation systems directly. Without selectors the CSP is trivial (x ≡ 1).
- **Latin.** Any two coordinates of R_b fix the third. [Lean, `LatinHost.latin_A5`, §7]
- **Whole-curriculum switch lemma.** [paper; measured with S₃, `a5-killtest/logs/switch.log`] Two
  exact covers of any state differ on a nonempty set S of variables, and every constraint touching S is
  used by both and contains at least two variables of S. So every switch changes at least s(H)
  variables, linear on sparse random hypergraphs [paper, standard density lemma recalled]. Without
  c_j, 2-lesson switches appear: c_j kills them. Measured s(H) ≈ 0.5n–0.6n for d ≥ 4 (n ≤ 90); use
  d ∈ {4, 5} with H checked. Numbers in `../RESULTS.md`, "Kill test of the selector-cube targets".
- **No small presence certificate.** [paper] On D no set of O(log n) selectors forces a Var lesson
  into every past: the constraints of such a set form a hyperforest (girth), and latin propagation
  moves x_v. Up to εn this is expected from expansion [open]. Off D a missing cell leaks x_v, which
  does not matter since D lies in the slice.
- **Known hardness.** SoS: R_b is pairwise uniform but not 3-wise, so t = 2 and linear SoS degree
  for constant density [recalled, KMOW abstract]. Resolution width Ω(n) in every local Boolean
  encoding [paper, sketch, via unique-neighbour expansion and latin repair]. Res(⊕), PC and CP
  [open].
- **Known algorithms fail.** No abelian quotient, so no Gauss (A₅ is perfect; every element is a
  commutator [checked]). Collisions need m ≳ n^{3/2}. Guess-and-propagate needs a seed of about
  0.65n/d² variables, so 60^{Θ(n)} at constant d [measured, `a5-killtest/logs/percolate.log`].
  Treewidth is linear [recalled].
- **The gadget, built (I).** [measured, `a5-killtest/gadget/`; numbers in `../RESULTS.md`, block
  "Measured, A₅ gadget"]
  - Step 0 checks lived ⇔ exact cover ⇔ solution at the letter (K4 and n = 6, 18 states, 0
    mismatches).
  - The planted past is unique up to n = 30 at d = 4.
  - Statistics of degree 1 and 2 predict presence at exact chance [paper].
  - The LP, SA level 3 and the cover equations over every field never refute [paper + measured].
  - CDCL and guess-and-propagate are exponential, with small constants (2^{0.15n}–2^{0.34n} for
    guess-and-propagate).
  - Pair collisions kill only at m ≳ 0.8·n^{3/2}. Linear H is recommended.
- **Prior work: the host is BBKK's candidate (Z).** The host is not new as an object; what is new
  here is the curriculum reading and the measurements. Numbers in `../RESULTS.md`, blocks "Prior work"
  and "Measured, literature attacks".
  - [cited: BBKK, ECCC TR17-060 rev. 1, §1.1 and §7; ePrint 2017/312 abstract] It is the
    block-local PRG candidate of Barak–Brakerski–Komargodski–Kothari (EUROCRYPT 2018) over a
    non-abelian simple group, output x_i ∗ x_j ∗ x_k, with the index triples taken from a random
    d-regular (linear) hypergraph instead of uniformly, at m = Θ(n). They claim resistance to Gaussian
    elimination and SoS for m = n^{1.5−ε}. The SoS part follows from KMOW; the Gaussian-elimination
    part rests on evidence, and the authors say they have not studied the candidate extensively.
  - [recalled: CHVW, TCC 2019, ePrint 2019/1085, abstract read] A subclass of the candidate falls to
    a rank attack. As reconstructed, it needs a 2 × 2 rectangle of constraints (u_i, s, w_k),
    two of which share two vertices: it is built on pair collisions and is empty on every linear
    host [paper]. Measured: 0 rectangles on linear d = 4, 5 hosts with n ≤ 240 and on non-linear
    regular hosts; on uniform triples it fires from m ≈ 3–6·n^{3/2} at n = 40–60, with a constant
    that grows with n, later than the pair collisions [measured, `a5-killtest/attacks/`].
  - [cited: AOW, Theorem 2.4] R_b supports a pairwise-uniform but no 3-wise uniform distribution, so
    AOW refutes from m ≫ n^{3/2}. An AOW-style spectral test refutes nothing at m = Θ(n) on linear
    hosts with n ≤ 360; no threshold value is claimed [measured]. The Z₃ control is killed there:
    Gauss refutes 5 of 5 random b and keeps 5 of 5 planted b at m = 4n/3, n = 30–480 [measured].
  - The SoS and Sherali–Adams lower bounds (KMOW, BGMT [recalled, abstracts read]) hold for the Z₃
    twin as well, so they fail the twin test (E8).
  - [paper, refereed; `HOST-MAP.md`] The host map F_H, z ↦ (z_a z_b z_c)_j, is never injective when
    3 | |G| (the Z₃-twist), so never for A₅. Inverting it is hard for AC⁰ for every G, which is
    folklore in substance (Applebaum's Proposition 4.10 for latin predicates); at AC⁰[p] it is hard
    for A₅ at every p by coset projection (`HOST-MAP.md` §3.3″), with nothing specific to A₅ (S₃, D₅
    and A₄ alike); membership is NC¹-hard under projections (`HOST-MAP.md` §3.3‴).

What the host lacks: any unconditional lower bound, and NP-hardness for a *fixed* H. The latter is
a Goldreich-type average-case assumption; a bound for one K still suffices by §1.3.

## 5. Obstructions

| | obstruction | what it rules out | status |
|---|---|---|---|
| A | The native slice is cosmetic; the universal K of §1.4 needs activators, and activators make Reach easy (Theorem B) | slice bounds from M_j bounds; private pointers | [paper]; Lemma B [Lean]; reductions [checked]; Theorem A modulo GGKS [cited] |
| C | Projective lifting forces local presence and a heavy Bob; no theorem "resolution width ⇒ slice separator" | lifting on the slice | [paper] + [cited] |
| E | The band recurrence: b = 1 is the goal up to N; the line | "a band is easier than the slice" | [paper]; recurrence and circuit form [Lean]; [checked] |
| F | Product measures need b ≥ εw_t + ησ/φ(0) − 1; the precision needed already implies the goal | planted-versus-background measures | [paper]; F1 [checked] |
| H | Every known monotone bound is off the chart; (O1)–(O3) force the excess | the known monotone techniques | [cited] + [paper] |
| K | The host exists (ρ_W = 1/d), but crossing the line needs b < ρ_W·w_t, and sunflower plucking has slope ≥ β on slices too | local (per-gate) methods on any host | [paper]; T3 example [checked] |
| D | On the selector cube, linear templates fall to Gauss; 3-forcing predicates have one-variable switches (Lemma T) | linear templates; forcing predicates | [paper] + [measured]; Lemma T [Lean] |
| J | Forcing is excluded; on a sparse expander no pp-reduction fits; the dense host is easy | the pp / lifting route for A₅ | [paper, sketches]; J1 [paper modulo cited] |
| L | A tractable exact local handle is an algorithm (Theorem M); handle-free hosts are characterised | every technique that reads such a handle | [paper]; L1, L3, L4 [Lean]; converse of Theorem C [open] |
| M | The abelian twin: every rigidity fact holds for Z_p, which is in P | rigidity-based arguments | [paper] + [measured]; the non-commutation lemma [open] |
| Q | Four easy twins on the same hypergraph (abelian, Barrington, binary shadow, tree), one per channel W / C / A; hosts without a channel exist | measures of non-commutativity around cycles; host invariants | [paper + checked, unreviewed]; Goldreich literature partly checked (§4, Z) |
| W | Barriers: the line is the Razborov–Rudich line relative to slice functions; invariants are constructive but not large; bounded arithmetic exposes rather than shields (§5ter) | natural proofs above the line, monotone or not | [paper, sketch, conditional on PRFs]; literature [recalled] |

### A. The audit of the chain

See §1. Its open item: a universal or hard K *without private pointers on the witness part*, whose
slice separator is as hard as M_j. By §1.4 this is the whole problem.

### C. Lifting on the slice forces local presence

- **DAG game.** [paper + cited] The rectangle-DAG of the game LS_K (Alice holds a lived state and a
  canonical past, Bob an unlived state of the same weight, output a lesson of the past not inside
  Bob's state) equals that of mKW(Pos_w, Neg_w) up to O(k + Δ). Totality [checked] on 44,062
  pairs. Off-slice pairs cost O(N·w).
- **Projective reductions.** A reduction (α, β, cl) maps Alice to Pos_w, Bob to Neg_w, and each port
  to a clause falsified whenever the port is in α(x) ∖ β(y). [paper]
  - **Lemma 1** (local certification): every useful port of Alice's state certifies a k-local piece
    of her past. No decoy on Alice's side: a present port incompatible with x must be present for
    every Bob. Private activators are no accident.
  - **Lemma 2**: Bob is forced to include every useful port whose Y-part he does not falsify.
  - **Lemma 3**: |β(y) ∩ P*| ≤ |α(x) ∩ P*| (same weight).
  - **Density**: with q useful ports of disjoint Y-supports, Bob's side has density ≤ e^{−q/8}.
    For Ind_M lifting, q ≥ M per clause: a deficit of Ω(M) bits, far beyond the O(w log M) that the
    simulation lemmas tolerate [recalled].
- **At the level of measures.** [paper + cited] GKRS lift Tseitin to a monotone bound for 3Xor-Sat,
  and 3Xor-Sat ∈ NC², so the lifted function has an extension in P and every slice of it has
  polynomial monotone circuits. **No theorem "resolution width ⇒ slice separator bound" is
  possible**, whatever the gadget, the reduction or the encoding. A liftable measure must lower
  bound general complexity.
- **Product measures.** [paper] A threshold T_W already has advantage ≈ (planted weight)/σ, so any
  product-measure proof with weight-shifting planting needs b ≥ Ω(witness weight). Going below
  needs weight-preserving planting, which is a slice measure: monotone = general there.

### E. The band is the slice

See §2. Open: is the factor N^b necessary? A one-shot formula Th(f₀(x with D zeroed))_D fails in
general because the required thresholds depend on the weight [paper], but nothing excludes a better
simulation. If mon(f_b) ≤ poly(N)·mon(f₀) for b = ω(1), the line straightens; a separation with
mon(f_b) ≈ N^{Θ(b)} would make it exact. K_{H,M} is the natural test.

### F. Product measures need the goal's precision

Notation: σ = √(Np(1 − p)); w_t the witness weight; h_W = log₂(#witnesses);
ρ_W = h_W/(w_t·log₂N), the entropy rate per witness port.
- **The weight-preserving decoy pair exists.** [paper] On the activator gadget of §1.4 applied to
  clique as a CSP: μ⁺ = background X of weight W − w_t plus a planted k-clique, μ⁻ = X plus
  w_t + b uniform activators. Every band separator is correct except when X ∪ B contains a
  k-clique, which has probability ≤ n^{−1} slightly below the threshold. Decoys come from the
  background, so presence is not local and Lemma 1 of §5, C does not apply. Raw exact cover would
  not do: its witnesses are only balanced, and "at least t lessons inside s" detects them;
  average-case hardness needs strictly balanced witnesses.
- **F1 (advantage of a band separator).** [paper; checked, window mass within 0.5% of
  φ·(b + w_t + 1)/σ] Pr⁺[C = 1] − Pr⁻[C = 1] ≥ φ((W − Np)/σ)·(b + w_t + 1)/σ·(1 + o(1)) − λ. The
  best threshold has advantage φ(0)·w_t/σ.
- **F2.** [paper] A method certifying advantage ≤ (1 + ε)·(threshold advantage) + η refutes band
  separators only for b ≥ ε·w_t + η·σ/φ(0) − 1. The floor b ≥ Ω(w_t) of §5, C is the case ε = Θ(1);
  the floor is the method's precision, not a law.
- **Against the line.** [paper] Crossing needs ρ_W > ε to first order (ρ_W > 4ε with a Rossman-type
  exponent h_W/4). On the clique host ρ_W = 1/(k − 1), so the method must beat the threshold to
  within a factor 1 + O(1/k).
- **F3.** [paper] That precision gives mon(f₁) > s by F1, then mon(f₀) > s/N − O(N log N) by E,
  then a general bound s/poly(N) by Berkowitz: NP ⊄ P/poly for k = ω(1). Crossing the line with
  product measures *is* proving the goal. Analysing the weight-preserving pair directly is analysing
  f_b, which is f₀ up to N^b.
- **Low degree.** [paper for the computation, heuristic for the conclusion] Clique statistics on
  ≤ k − 3 vertices do no better than edge counting, so F3's precision would hold for circuits that
  only "see" small patterns. A circuit is not a low-degree polynomial.

### H. The chart

See §3.

### K. The host exists; the method is the bottleneck

- **The host.** [paper] The coloured subgraph problem for a d-regular expander motif H on k
  vertices (equivalently binary CSP-SAT on H with a polynomial alphabet, the K_{H,M} of §1.5) is
  succinct, strictly balanced, has ρ_W → 1/d, shows the Rossman phenomenon (w_t/σ between
  3.6·10⁻⁵ and 5.7·10⁻⁴ at the parameters checked [checked]), and has
  polymorphisms = projections. The earlier estimate ρ = O(1/k²) for activator CSPs is wrong once
  the alphabet is polynomial.

  | host | ρ_W |
  |---|---|
  | clique k (coloured) | 1/(k − 1) |
  | LawHub exact cover | ≈ μ/ν (0.42–0.45 checked), but not strictly balanced |
  | maj5 with selectors | 1/(Δ log₂ 2m) → 0 |
  | A₅ with selectors | Θ(1/(Δ log N)) → 0 |
  | K_{H,M}, M = n^C, arity 5 | 1/(5Δ) |
  | coloured subgraph, H d-regular | 1/d |

- **(T1)** [paper] mon(f_b) ≤ |𝒲|·w_t + O(N log N), so β ≤ h_W + log₂ w_t + O(1), and crossing the
  line needs b < ρ_W·w_t·log N/log(eN/b) ≈ ρ_W·w_t: **less than one witness of excess**, on any
  host.
- **(T2) Spread against entropy.** [paper] The uniform law on witnesses has spread
  r ≥ max(w_t/N, N^{−ρ_W}), so (O1) gives b ≥ (2Bβ − 1)·w_t at best: a deficit ≥ 2Bβ/ρ_W against
  (T1). A host with ρ = Θ(1) only removes the factor 1/ρ.
- **(T3) A robust sunflower lemma on the slice would not help.** [paper for the example; checked]
  For transversals of ℓ blocks, the factor log(ℓ/ε) is necessary on Johnson-scheme slices as in the
  p-biased cube (needed p/r = 11.45 against log(ℓ/ε) = 11.51; 27.25 against 27.63). With per-gate
  error 2^{−β}, any "pluck sunflowers + per-gate union bound" method has slope ≥ β + log ℓ − 1.
- **So the method must be global**: it must give up either the per-gate error 2^{−β} or
  approximators of the form "contains a member of a family".

### D. The selector cube

- **The cube.** One selector per constraint, all states on one slice; on it a state is lived iff
  its CSP has a solution.
- **Linear templates fall.** [paper; measured; checked] K_⊕ and K₃ (x + y + z = c over GF(3)) are
  solved by Gauss. On K₃ the GF(3) cover equations separate planted from random on 30 of 30
  (`a5-killtest/logs/control_k3.log`), and a further check found 0 mismatches on 1,748 states.
- **Lemma T.** 3-forcing predicates have one-variable switches, so their gadgets are not binding.
  Now in Lean (§7).
- **Correction.** The earlier claim that selector templates cannot be rigid on the whole curriculum
  is false once each Con(j, ·) carries the constraint port c_j (§4). The claimed "converse"
  (rigidity ⇒ affine) is a Boolean phenomenon; latin and non-abelian over an alphabet of size 60
  escapes it.

### J. A₅ on paper: forcing excluded, no pp-reduction fits

M_j(σ) = ∃x ∀j σ_{j,φ_j(x)} = 1. Its dual is UNSAT for the template Γ′ = {G³ ∖ R_b}, so
mon(M_j) = mon(CSP-SAT_{Γ′} on the scopes of H).
- **J1 (complete template).** [paper modulo Cavalar–Oliveira (cited) and a domain-free extension
  of their Lemma 5.4 (sketch)] On the complete hypergraph, mon(M_j) ≥ exp(N^{ε′}), with right-hand
  selectors only (each shared by 3,600 Con lessons): no activators, no private ports.
- **J1′.** [paper] But the slice of that hypergraph is easy: two constraints on the same pair give
  x′ = b′b⁻¹x, so fix x₁ and propagate. Overdetermination, not private ports, makes it easy.
- **J3 (sparse expander).** [paper, sketch] If every set T of ≤ γm constraints has ≥ δ|T|
  unique-neighbour variables and the girth exceeds k/δ, every gadget of ≤ γm constraints peels to a hyperforest with
  leaves in its interface, so every unary projection is all of G. No gadget defines a constant or a
  unary restriction, and the Jeavons / GKRS reductions need Θ(n′) of them. **On the sparse target
  the monotone bound on M_j is open, and the pp / lifting route cannot give it as such.** J3 holds
  for every latin predicate (§5, L).
- **J4 (hybrid).** [paper] Expander ⊔ gadget blocks has both hardnesses, at different weights: the
  hard inputs of J1 are heavy in the gadget part (b ≈ Θ(N_gad), β = N_gad^ε), below the line.
- **On the chart.** J1 composes (O3) with (O2): b ≳ N/4, B(b) ≈ 0.8N ≫ β. Off the chart.
- **Forcing is excluded.** [paper; Lean, `LatinHost.not_forcing`, `LatinHost.not_threeForcing`] A
  predicate with a proper forcing set has insensitive coordinates and hence, on a random wiring,
  one-variable switches. A latin relation has no proper forcing set, so the AffineDAG technique of
  the repo does not apply to A₅. The incompatibility "forcing / rigidity" is general.
- **What could replace forcing.** No linear consequence [paper; measured,
  `a5-killtest/logs/lincons.log`: kernel of dimension 3 over GF(2), GF(3), GF(5); the affine hull of
  the 6-bit encoding is all of GF(2)¹⁸]. Degree-2 consequences exist. Gowers mixing ("3-mixing" on a
  D-quasirandom group) is a candidate compatible with rigidity [paper, sketch; theorem recalled];
  A₅ has D = 3, PSL(2, q) has D = (q − 1)/2.
- **Proof systems for A₅.**

  | system | template (structured instances) | sparse random target |
  |---|---|---|
  | Resolution | hard [recalled, Atserias–Ochremiak] | width Ω(n) [paper, sketch] |
  | bounded-depth Frege | hard [recalled] | [open] |
  | PC, any field | hard [recalled] | [open]; no degree-1 consequence |
  | SoS | hard [recalled] | linear degree likely (2-uniform) [recalled] |
  | Res(⊕) | [open] | [open] |
  | Cutting Planes | [open] | [open], as for random 3-CNF |

- **J5 (presence and absence).** [paper, sketch] With x* the unique planted solution and
  s = φ(x*) ∈ D, every resolution refutation of EC(s) ∧ "Var(v, x*_v) unused" (presence) or of
  EC(s) ∧ "Var(v, g) used", g ≠ x*_v (absence), has width Ω(γδn) and size exp(Ω(n)). On D the 59
  wrong Var lessons and 3,599 wrong Con lessons are genuine decoys at the same weight. Uniqueness of
  the planted solution at d = 4 is [open].

### L. Handle = algorithm

- **Lemma B.** [paper; Lean, `SliceCircuit.berkowitz_slice`] If Lived restricted to a family 𝓕 ⊆ D
  has general circuits of size s, a monotone circuit of size 2s + poly(N) agrees with f₀ on 𝓕. So a
  monotone technique whose inputs lie in a family where Lived ∈ P/poly can give at most a polynomial
  bound.
- **Theorem M.** [paper] An *exact handle of tractable type* on 𝓕 is a family of gadgets (S_j, I_j),
  |S_j| ≤ r, |I_j| ≤ k, such that (a) SAT_H(b) ⇔ SAT(Λ(b)) for every b ∈ 𝓕, where Λ(b) adds the
  relations R_j(b), and (b) Λ's language is in a tractable class 𝒯. Then Lived|_𝓕 is decidable in
  time m^{O(1)}·|A|^{O(rk)} (average case for the "inversion" type), so by Lemma B no
  superpolynomial monotone bound is provable on 𝓕. The table of §5bis shows that every known
  technique forces such a handle.
- **Limits of the slogan.** [paper; checked] "Every local definition gives an algorithm" is false.
  (1) The Jeavons image of a hard 3-SAT family on A₅ has locally definable constants and is still
  NP-hard on a subcube of D. (2) Misaligned 2-cycles define conjugation-type relations, of size 14
  or 18 in S₃ and 900 to 1,200 in A₅; whether they give an algorithm is [open]. The theorem is about
  exact handles of *tractable* type.
- **Hosts without handles.**
  - **L1.** [paper; Lean, `LatinHost.exists_extend`, `LatinHost.latin_of_extend`] P is latin iff
    each constraint alone defines a free relation (all projections on k − 1 coordinates are full).
  - **L2 (relative peeling).** [paper] A vertex outside the interface, of degree 1 in S, is solved
    uniquely by latinity, so its constraint can be dropped without changing the defined relation.
  - **L3 (forests).** [paper; Lean, `LatinHost.card_sol_tree`; checked] A Berge-acyclic hypertree
    with c constraints has |A|^{1+(k−2)c} solutions for every b.
  - **L4 (local indistinguishability).** [paper; Lean, `LatinHost.card_sol_uniform`; checked, 216
    of 216 patterns with counts 1,296] If P is latin and S peels, the law of b_S under the planted
    distribution is uniform.
  - **Theorem C.** For latin P, (i) every relative core K(S, I) with |S| ≤ r, |I| ≤ k is
    Berge-acyclic implies (ii) every relation of arity ≤ k defined by ≤ r constraints is a
    conjunction of tree equations, so every definable relation of arity < k is full [paper]. The
    converse is false for latin predicates with orthogonal squares. For groups, a 2-cycle of the form
    (x, y) ↦ (xy, xcy) has fibres of size |C(c)| ≥ 2 and so defines a non-full binary relation
    [paper]; every tested form agrees (6 in S₃, 4 in A₅, and the 3-cycles of S₃) [checked]; the
    general case for groups is [open].
  - **Characterisation.** [paper] No handle among the eight of §5bis iff (H1) P is latin, (H2) P
    has no affine relaxation (for a group: G is perfect), (H3) the selector language has no Taylor
    polymorphism (for a group: a core as soon as Z(G) has no element of order 3, then
    Bulatov–Jeavons–Krokhin and Goldmann–Russell [recalled]), (H4) condition (i) on the host, and
    (H5) an exact slice. J3's expander gives (H4). Every perfect group whose centre has no element
    of order 3 qualifies (A_n for n ≥ 5, SL(2, 5), …). **S₃ fails (H2)**: the sign map to Z/2 is a
    one-sided affine handle.
- **Locality barrier.** [cited: CHOPRS 2020, Pich 2022; Yao 1989 through CHOPRS]
  - Our pattern is not a special case of CHOPRS; it is a dual and degenerate variant. CHOPRS need a
    magnification giving oracles of small fan-in and a technique robust to them. Here the handle
    itself gives an unconditional upper bound with fan-in O(1) oracles, which Lemma B turns into a
    refutation. The locality sits on the instance (gadgets), not on the circuit.
  - **The magnification of §5, E is not local.** [paper] Its contrapositive is a circuit with
    q = Σ_{i≤b} C(N,i) oracle gates f₀ of fan-in ≈ N, adaptivity 1, then a threshold. With fan-in
    ≈ N, the CHOPRS barrier as stated does not apply. The analogous obstruction is the quantity
    q = N^b: the slope barrier of §5, K (T2, T3).

### M. The abelian twin

- **The twin.** [paper; measured, `a5-killtest/logs/twin.log`] Every rigidity proof above (the
  switch lemma of §4, J3's peeling, J5's latin repair, the resolution width) uses only
  "latin, |G| ≥ 3". Z₃ and Z₅ are latin and pairwise uniform, so they satisfy all of it; and K₃ is
  in P by Gauss (§5, D). On random hypergraphs with n = 8–9, the least switch over S₃ and A₅ equals
  the hypergraph bound in every finished case, while over Z₃ it takes all n variables in 6 of 7
  cases: **the twin is more rigid.** Rigidity is not where the hardness lives. In the abelian case,
  cancelling means commuting (dual vectors, Gauss).
- **Collapse on D.** [paper] On D, ¬σ_{j,c} = ⋁_{c′≠c} σ_{j,c′}, so every circuit becomes monotone
  at cost |C| + O(60²·m). The NOT vector is empty and the last-inverter invariant is {C = 1}
  itself: circuit-side kernel-R structures carry no information on D beyond g = Lived|_D.
- **Closed objects.** [paper] The closed separating sets form the interval [Reach, Safe], where Safe
  is the set of states from which no sequence of steps reaches an unlived state of D. The measure
  μ_clos (least size of a closed separator) satisfies size(g) ≤ μ_clos ≤ size(Reach) + O(1), so
  aiming at μ_clos is aiming at Reach up to the margin Safe.
- **The pin obstruction.** [paper] A closed object must contain Reach on the lower slices, whose
  states are partial. A 59-cell incidence pins x_v. So lower slices are sub-instances *with unary
  constraints chosen by the input*, which by J3 are not pp-definable on the sparse expander.
  Completing a partial state into a state of D loses the pins. No polynomial extraction of a closed
  object from a circuit for g is known; unlike the gadget of `README.md` (`separator_lift_check.py`),
  closure is not free here. The band recurrence (cost N^b) meets the same pins.
- **Candidate measures.** [paper]
  - μ_clos: a valid target; whether it is large on A₅ is unknown, and it is polynomial on the twin
    (Reach_{K_p} ∈ P, Gauss with pins), so a proof by latinity alone would be false.
  - The index of a congruence compatible with all lessons (automata, OBDD): large on the twin too.
    **Killed.**
  - Size or width of a resolution proof of closure: hard for the twin too (Tseitin mod p). **Killed.**
  - Approximate degree over GF(p): bounds AC⁰[p] only, not P/poly; natural. Survives for AC⁰[p].
  - Rank and submodular measures: capped at O(N) (Razborov 1992 [recalled]). **Killed.**
  - Inv_Z of the last inverter: same verdict as μ_clos.
- **The missing lemma.** [open] *Non-commutation lemma*: a measure μ on functions of D with
  (1) μ(h) ≤ poly(circuit size of h), (2) μ(g_{K_p}) polynomial for the twins (else (1) contradicts
  Gauss), and (3) μ(g_{A₅}) superpolynomial (⇒ NP ⊄ P/poly). (2) and (3) force μ to see the
  commutator. The bet "errors cannot cancel" becomes "errors cannot commute". **Refined below (Q):**
  read as "errors cannot commute around host cycles", this is refuted by the binary shadow. The only
  model known where a global measure sees non-commutativity is Nisan's non-commutative ABPs (rank of partial-derivative
  matrices) [recalled], but there the *model* is non-commutative, and Boolean ∧, ∨ commute. No
  transfer is known.
- **Side product.** [open] Does no polynomial of degree ≤ n^ε over GF(p) agree with g_{A₅} on
  planted ∪ random with error < 1/3? Plausible since A₅ is perfect; that would be an AC⁰[p] bound.

### Q. Four easy twins on the same hypergraph, and three channels

Each proof in this subsection is written on paper in the working notes and backed by numerical
checks, but none has been independently reviewed and none is in Lean. The tag below is
**[paper + checked, unreviewed]**.

**Setting.** A ternary host H, a finite group G, φ(x)_e = x_{a1}x_{a2}x_{a3}, g_{G,H}(b) =
[b ∈ Im φ] on D. The presentation complex X_H has one loop per variable and one triangular 2-cell
per constraint (boundary φ_e); with ι : F(E) → F(V), e ↦ φ_e, b ∈ Im φ iff e ↦ b_e extends through
ι. The x-free tests are ι⁻¹(V_G(F(V))): a relation in F(V) (ker ι) or a law of G on constraint
words. Collapse is peeling: a private vertex is a free edge, and Nielsen moves give Im φ = G^E (L3
for every group). The outer graph B has vertices O_v (first vertex of a scope) and I_w (last
vertex), and an edge O_{a1(e)} → I_{a3(e)} per constraint, labelled by the middle vertex a2(e).

**The four easy twins.** [paper + checked, unreviewed] Each runs on the same hypergraph and uses
exactly one channel, or none.

| twin | channel | what it gives | complexity (fixed host) |
|---|---|---|---|
| abelian, x + y + z = b over Z_p | A | g(b) = [[b] = 0 in H²(X_H; Z_p)]: an AND of MOD_p tests on linear forms | AC⁰[p], depth 2 |
| Barrington: the A₅ word problem (binary constraints on a cycle) | W | the holonomy of the cycle | NC¹ |
| binary shadow: x_{a1}⁻¹x_{a3} = b_e on the same host | W | an AND of word problems, one per fundamental cycle | NC¹ |
| collapsible or tree host | none | g ≡ 1 | constant |

**Correction to the phrasing of obstruction M.** The binary shadow is non-commutative and has the
same expander cycles as the A₅ host, yet it is in NC¹. So "errors cannot commute around host cycles"
is **false as a criterion**: a measure that is large because of non-commutativity around cycles is
wrong. What the shadow lacks is the middle variable, that is, dimension 2.

**The three channels.** Tests on b that do not depend on x pass through three channels.
- **(W) word relations** among the φ_e. These need aligned overlaps.
- **(C) conjugacy or Wilson-loop class tests.** These need two parallel closed walks in B.
- **(A) relations modulo commutators.** These need G not perfect.

**The refined bet ("non-abelian Stokes").** An identity Π u_i φ_{e_i}^{±1} u_i⁻¹ = 1 gives an x-free
test only if the conjugators u_i(x) cancel (W) or merge into one per loop (C). In the abelian case
they always disappear (A). In slogan form, non-abelian curvature does not integrate: errors can
neither commute (A), nor close up (W), nor loop by conjugation (C). Where no channel exists, the
only x-free certificates are laws of A₅. [open]

**Lemmas.** [paper + checked, unreviewed]
- **Lemma F (free basis).** Suppose no two constraints share their positions (1, 2), and none share
  their positions (2, 3); every linear host satisfies this. Then {φ_e} is Nielsen-reduced and freely
  generates a subgroup of rank m. So ker ι = 1 and channel W is empty. Stallings folding checks it:
  - linear hosts with n = 60, m = 90 give rank 90 in 5 of 5;
  - misaligned 2-cycles alone give a free basis in 3 of 3;
  - a planted aligned prefix or suffix gives rank 89 in 3 of 3.
- **Lemma 2C (two constraints on {u, v, w}).** Measured over Z₃, Z₅, S₃ and A₅:
  - **aligned** (u,v,w) & (u,v,w): Im φ is {b₁ = b₂};
  - **transposed** (u,v,w) & (v,u,w), or & (u,w,v): the test is b₁b₂⁻¹ ∈ [G,G], which is the sign
    test for S₃ (18 of 36). For A₅ it is **empty** (3600 of 3600): by Ore, every element of A₅ is
    a commutator;
  - transposed (u,v,w) & (w,v,u): full for A₅;
  - **rotated** (u,v,w) & (v,w,u): b₁ ~ b₂ (conjugate), 914 of 3600 for A₅ (914 = Σ|C|²) and 14 of
    36 for S₃. These are the conjugation-type relations of §5, L.
- **Lemma C (conjugacy tests).** On a linear host, a conjugacy test exists iff B has two distinct
  reduced closed walks with the same cyclic sequence of signed labels that never meet. So if B is a
  forest, channel C is empty. The same holds if each vertex is the middle of at most one constraint.
  No collision up to 5 factors on the Fano plane (82,320 classes) or up to 4 on random linear hosts
  with n = 15, m = 20 (599,420 classes). A planted parallel double 4-cycle gives 2 collisions, and 0
  once its 8 constraints are reoriented into a B-forest. The A₅ class test holds on Im φ for 20,000
  of 20,000 samples and on uniform b with frequency 0.2566 (914/3600 = 0.2539). On random hosts
  m = Δn, a first-moment count [paper, sketch] leaves no class test of size ≤ n^{1/10} w.h.p.;
  larger tests are [open], except under a B-forest orientation.

**Hosts without a channel.** [paper + checked, unreviewed] Take a linear host, oriented so that B is
a forest, with n < m (so it is not collapsible), and G perfect (G = A₅). Then W, C and A are all
empty. The twins on the same hypergraph stay easy: Z_p keeps its dual vectors (m > n), and the
binary shadow keeps its cycles.
- Since B has 2n vertices, m ≤ 2n − 1 is necessary.
- A greedy B-forest orientation was found on 18 of 20 random linear hosts, with m/n between 1.17 and
  1.83 (5 of 5 at m/n = 1.17, 1.50 and 1.67; 3 of 5 at 1.83).

**Candidate measures, against the four twins.**

| candidate | fails on | verdict |
|---|---|---|
| prefix–suffix rank (Nisan), OBDD width, congruence index | abelian (width 82–243 at m = 12); binary shadow (\|G\|^{cut cycles}, 216–1296 on AG(9)) | killed (already by M) |
| Fourier weight on irreps of dimension ≥ 2 | Barrington (100% of the variance, A₅); binary shadow (91–97%, S₃) | killed: it sees non-commutativity, not dimension 2 |
| approximate degree over GF(p) | Barrington, binary shadow | AC⁰[p] only |
| Barrington–Thérien / Krohn–Rhodes (non-solvable divisors) | Barrington, binary shadow | killed; it measures the NC¹/ACC⁰ axis (S₃ is solvable yet NP-complete, on designed hosts; on random hosts its image is in P, `HOST-MAP.md` §1.11) |
| holonomy along cycles | abelian; degenerate on channel-free hosts | killed: a handle detector, not a measure |
| host invariants (dim H², rank of π₂) | blind: all twins share the host | killed |
| Nisan rank at model level (non-commutative ABPs) | does not transfer: ∧ and ∨ commute | killed |
| length of law certificates ("Stokes calculus") | passes all four twins; conjectured large on A₅ | best calibrated, but a formula-level measure (≈ programs over A₅, Barrington [recalled]): a bound would be an NC¹ bound |
| μ_clos (M) | passes | tautological (⇔ the goal) |

**The Goldreich link.** [paper, trivial] If φ_{A₅} is a PRG against size s (Im φ is
indistinguishable from uniform), then g ∉ SIZE(s). So the bet, g_{A₅,H} ∉ P/poly on channel-free
expander hosts, follows from the security of Goldreich's function with the product predicate over
A₅ on these hosts. The classical attacks on Goldreich's function match the twins [recalled]:
- linearisation (Gauss) ↔ A;
- locality-2 propagation ↔ W;
- no stretch (collapse) ↔ the tree host.

The map φ_{A₅} itself is studied in `HOST-MAP.md`: it is never injective (the Z₃-twist), its image
is k-wise uniform with k = Θ(n) on random hosts, so it fools AC⁰ (folklore in substance); membership
in its image and inverting it are hard for AC⁰[p], for A₅ at every p (§3.3″ there), membership is
NC¹-hard under projections (§3.3‴ there), degree-2 tests are fooled (§3.2‴D there), and fooling
AC⁰[p] is open.

The literature on Goldreich's function, or planted CSPs, over non-abelian groups is **partly
checked** (Z, §4): the A₅ host is the BBKK candidate, and CHVW's rank attack on it is built on pair
collisions. CHVW's full text has not been read.

**What remains.** (i) remains the wall: every calibrated candidate known is either a proof measure
(laws) or a formula measure (programs over A₅), and a circuit has no group structure to exploit
(the same obstacle as Nisan's). By Ore, and more generally by the surjectivity of words on A₅
[recalled], tests built from surjective words are empty, so law tests must use non-surjective words.
This is consistent with (E7). Whether "no channel", a property of the instance, can be read off the
truth table by a large property is [open].

## 5bis. The handle table (L)

Every known technique forces an exact handle of tractable type. [paper, with the sources listed]

| technique (what it needs) | exact handle | tractable type / algorithm on 𝓕 | source |
|---|---|---|---|
| private pointers / activators (K_{H,M}) | the activators name the lessons | singletons, peeling in O(N·M) | A, Theorem B |
| projective reduction by gadgets | useful ports = local certificates of Alice's past, no decoy | singletons and propagation; lifted Tseitin is a projection of 3XOR-SAT (Gauss, NC²) | C, Lemmas 1–3 |
| pp-definition of a constant or restriction (Jeavons, GKRS) | gadgets with fixed pattern; 𝓕 = image of the source | the source's language: Tseitin and XOR (affine), pebbling (Horn), all tractable; a random-CNF source needs all scopes, hence overdetermination | J1, J1′ |
| overdetermination (aligned 2-cycles) | x′ = b′b⁻¹x, a bijection | propagation, \|A\| trials per component, O(\|A\|·m) | L [checked: \|R\| = 6 in S₃, 60 in A₅] |
| proper forcing set | coordinates outside the set are insensitive | one-variable switches; Bogdanov–Qiao inversion (average case) | D, Lemma T; J; the census of 97,536 predicates (`a5-killtest/`) |
| WNU | closure of each R_b | Bulatov–Zhuk, P on every instance | Bulatov 2017, Zhuk 2020 [recalled] |
| linear consequences | constraint-by-constraint abelianisation | Gauss: exact if P is affine, else one-sided refutation | [paper] |
| product measure / spread | μ⁺ and μ⁻ of different weights | the threshold T_{w+1}; on D the weight is constant and the gap collapses | H (O1–O3), K (T1–T3) |

Two mechanisms cover all eight rows. **Transport** (rows 1–4): an exact local definition towards a
source whose hardness is specific to the model (monotone, resolution) but which is easy to compute.
**Intrinsic** (rows 5–8): an algebra or a measure read constraint by constraint. Both read an exact
local structure and aggregate it by a tractable rule. On the slice, monotone ≈ general (Lemma B), so
a hardness that is "only monotone" does not exist there.

## 5ter. Barriers (W)

Here W labels this section (obstruction W of §5), not the channel W of §5, Q. The per-rung table
cites results of paper sections: the S2 lower bound is refereed (`LINEAR-INVARIANTS.md`); the S3
statements come from `DEGREE-INVARIANTS.md` (its Theorem A, for q ∤ |G|, is refereed; its
Conjecture B, for A₅ over F₂, F₃ and F₅, is open); the AC⁰ and AC⁰[p] statements are refereed
(`CIRCUIT-RUNGS.md`); the De Morgan formula statements are refereed (`FORMULA-RUNGS.md`); so is the
magnification bullet, except where it says sketch (`HOST-MAP.md` §1.12). None of the other items of
this section, the closing block "Algorithmic doors" included, is in Lean or has been independently
reviewed. The literature items of this section are [recalled]: their abstracts
were read, and so was the CHOPRS text; those of the closing block are tagged there. (E7) of §6
already asked for a non-natural argument; this section says where the known barriers sit on the
route.

- **Invariants are constructive but not large.** [paper] For a fixed curriculum C, the property "σ
  is an invariant of C" has density at most 2^{−(|A_C|+|B_C|)}; for the A₅ gadget this is at most
  2^{−2·61^n}, far below the 2^{−O(N)} of Razborov–Rudich (RR) and below Chow's quasi-polynomial
  relaxation [recalled]. Closure can be checked on a truth table, so the property is constructive.
  RR therefore does not apply to it directly. But non-largeness is cheap (every explicit partial
  function is non-large); the question is whether the argument passes through a large property.
  The information in A_C is capped by |C| = poly(N), so a counting or compression step of the form
  "an invariant encodes many bits" gains at most poly(N) bits [paper].
- **The magnification line is the RR line relative to slice functions.** [paper, sketch; conditional
  on PRFs of polynomial size secure against 2^{O(N)}-time distinguishers, as in RR]
  - Take as positives {x on slice w : F_s(x) = 1} for a PRF F_s. By `slice_to_band` [Lean],
    mon(f_b) ≤ N^b·(2L(F_s) + O(N³)). With random positives, mon(f_b) is exponential (counting).
  - A property of positive families that is large for random families, 2^{O(N)}-constructive and
    useful against mon(f_b) ≤ N^b·p(N) for every polynomial p tells the two apart, so it breaks F.
    Hence a natural proof of mon(f_b) ≥ 2^β with β > b·log₂N + ω(log N), the line of §2.4, breaks
    PRFs.
  - **Monotonicity is not a refuge on the slice.** For any slice function g on slice k, the function
    that is 1 above slice k, g on slice k and 0 below is monotone, of monotone size L(g) + poly(N)
    (Lemma B). So slice PRFs are already monotone. The parameter of the barrier is the distance b to
    the slice, not the number of NOT gates.
  - This fits the chart (§3): the known monotone bounds are natural and still not blocked because
    they sit below the line, with negatives far off the slice.
- **The host powers the barrier.** [paper, sketch; GGM and RR recalled] The A₅ instances are the
  BBKK candidate (§4). If it is a PRG with subexponential security against circuits, GGM gives PRFs
  in P/poly, and RR rules out P/poly-natural properties useful against P/poly. A natural proof of the
  route's bound would then be, through these reductions, an attack on the A₅ candidate itself. This
  is the converse side of the Goldreich link of §5, Q.
- **Locality.** [paper, sketch] The CHOPRS barrier does not apply as stated (§5, L): the oracle form of
  slice → band has N^b oracle gates of fan-in ≈ N. A monotone oracle of fan-in k is simulable at size
  O(2^k/√k), so robustness to fan-in O(log N) oracles is vacuous. The barrier would bite only if an
  unconditional monotone circuit for f_b of size 2^{o(β)}, with oracles of fan-in ω(log N), existed;
  none is known. The operative obstructions are the slope of §5, K (T2, T3) and the RR line above.
- **Magnification for the image of the host map.** [paper, refereed; written in `HOST-MAP.md`
  §1.12] Membership in Im F_H is NP-complete on designed hosts for every non-abelian centreless G
  (with a Krull–Remak–Schmidt repair for decomposable G), so `ImageMissingLowerBound` is
  equivalent to NP ⊄ P/poly and the difficulty lies in the choice of hosts. Theorem M1 (sampling
  and Adleman) turns Gap lower bounds m^{1+γ}, for κ-ary hosts with n = m^δ and every δ, into
  NP ⊄ P/poly; it is vacuous in arity 3 (δ ≥ 1/3), and the k-uniformity, small-bias and degree
  arguments of the host map localise below its threshold [paper, sketch]. On random hosts the
  images of S₃ and D₅ are in P (`HOST-MAP.md` §1.11, modulo full F₂-rank), so a hardness proof
  there must use non-solvability.
- **Bounded arithmetic.** [paper, sketch; witnessing theorems and Razborov 1995 recalled]
  - "No invariant of size s" is ∀σ ∃(w, L) Viol(σ, w, L) with Viol polynomial-time: σ(∅) = 0, or
    σ([N]) = 1, or a lesson L ∈ C disjoint from w has σ(w) = 1 and σ(w ⊔ L) = 0. A proof in PV or S¹₂
    would give, by witnessing, a polynomial-time finder of counterexamples to induction. That is not
    known to be impossible; it is the analogue of the open refuter question for NP ⊄ P/poly.
  - S²₂(α). With the true universal axiom "C_b has no exact cover", a small search-SAT circuit α gives
    an invariant of size |α| + poly(N): the states in which α finds a packing. So an S²₂(α) proof of
    "no small invariant" would refute "α is a SAT circuit of size n^{log* n}", which Razborov 1995 rules
    out under strong PRGs. Two caveats: his theorem must survive the added universal axiom, and the
    formalisations (search or decision SAT) must match.
  - Both points are generic: Razborov's unprovability concerns every proof of NP ⊄ P/poly. Closure
    makes the matrix polynomial-time, which exposes the statement to witnessing rather than shielding
    it. The unprovability results of Pich–Santhanam (2019, 2021), Li–Oliveira (2023) and
    Chen–Li–Oliveira (2024) concern strong, average-case or co-nondeterministic bounds, not
    superpolynomial worst-case ones.
- **Per rung.** The invariant classes are named as in the working notes: S1, subspace invariants
  (`LinearInvariant.lean`); S2, functions of r ≤ εn linear forms over F_p; S3, zero sets of
  polynomials of degree ≤ d over F_q.

  | rung | barrier | status |
  |---|---|---|
  | S1 | none: linear algebra, provable in PV | [paper] |
  | S2 | none: the class is learnable in time p^{O(r)}·poly, so it holds no PRF; Fourier and rank arguments may be natural. A rank argument does work here: if Hom(G, F₂) = 0 and b is unsatisfiable, ⌊s/Δ⌋ + 1 ≤ r_min ≤ (2 + 3\|G\|)(s + 1) over F₂, with s the satisfiability width; an F_p version holds modulo Alon–Linial–Meshulam; one form suffices for Z₃ over F₃ ([`LINEAR-INVARIANTS.md`](LINEAR-INVARIANTS.md)) | barrier: [paper, sketch]; lower bound: [paper, refereed]; both bounds over F₂ and the self-contained F_p version, with the A₅ corollaries: [Lean] (`WalkInvariant.lean`, `GadgetCurriculum.lean`, `RankClosure.lean`, `RankBounds.lean`); ALM version: not in Lean |
  | S3 | none: "F_q-degree > d(q − 1)" is natural and useful for every d < N − 1. A degree argument does work when q ∤ \|G\|: then a design of degree Ω(n) exists on random hosts, so there is no zero-set invariant of degree o(n) (Theorem A of `DEGREE-INVARIANTS.md`, classical in substance). The modular case, which contains A₅ over F₂, F₃ and F₅, is open (its Conjecture B; its Proposition B, a narrow no-go for pairwise-independent constructions there, is not a barrier in this sense); for Z₃ over F₃ a degree-1 invariant exists (Gauss) | barrier: [paper, sketch]; q ∤ \|G\| (Theorem A there): [paper, refereed; classical in substance]; A₅ over F₂, F₃, F₅ (Conjecture B there): [conjecture]; Proposition B there: [paper, refereed] ([`DEGREE-INVARIANTS.md`](DEGREE-INVARIANTS.md)) |
  | AC⁰, AC⁰[p] | none: Håstad and Razborov–Smolensky are natural, and AC⁰[p] has no strong PRFs (CIKK). Provable on some hosts: on the ladder host H_L (s_sat = m − 1, s_exp = O(1)) MOD_q projects into the pair through pins, so every separator of A_C from B_C, hence every invariant, needs depth-h AC⁰ size exp(Ω(N^{1/(h−1)})) if G has an involution and AC⁰[p] size exp(Ω_{p,q}(N^{1/(2h)})) if G is not a p-group (q ≠ p prime), with nothing specific to A₅. So the rung must be stated on expanding hosts without a channel; there it is open: the exact-degree depth-2 slice (MOD_q over ANDs of small fan-in) follows from Theorem A of `DEGREE-INVARIANTS.md` (q ∤ \|G\|) and would follow from its Conjecture B (q \| 60), and AC⁰ would follow from a k-uniform cut of (H, b). (E8) applies at every p: AC⁰[p] contains the Z_p twin and, for random b, every G with Hom(G, Z_p) ≠ 0; since lower bounds for problems in P are legitimate here, the test is that the argument must fail for the twins contained in AC⁰[p] ([`CIRCUIT-RUNGS.md`](CIRCUIT-RUNGS.md)) | barrier: [recalled]; H_L, depth-2 slice, calibration: [paper, refereed]; k-uniform cuts: [conjecture]; expanding hosts: [open] |
  | ACC⁰, TC⁰ of depth 2–3 | grey: weak-PRF candidates in depth-2 ACC⁰ (BIPSW); depth-3 TC⁰ open | [recalled] |
  | TC⁰ of depth ≥ 4 | RR: Naor–Reingold PRFs under DDH (Krause–Lucks), BPR under LWE | [recalled] |
  | De Morgan formulas (size) | none recorded at the polynomial scale at stake (the best explicit lower bounds are cubic); a superpolynomial bound, that is NC¹, faces RR through the PRFs of the TC⁰ row, since TC⁰ ⊆ NC¹. On random hosts the classical methods are capped by Lemma H′ (positive-weight adversaries at (N/MinDel)², Karchmer–Wigderson covers, Nechiporuk at O(N)): a limit of methods, not a barrier in this sense. Proved for A₅ C_b on random hosts: only L_sep ≥ s_sat + 1 = Ω(N), tight as a block count. The quadratic bounds on H_L and H_ext and the cubic bound for general curricula are transported, with nothing specific to A₅; (TD), which (K) implies, would give N^{1+2ε} at k = N^{1/2+ε} and is open ([`FORMULA-RUNGS.md`](FORMULA-RUNGS.md)) | barrier: [recalled]; linear bound, caps, transported bounds: [paper, refereed]; Nechiporuk cap, odd cycle O(N log N): [paper, from the refereeing, not re-refereed]; (TD), KKN LP: [open]; odd-cycle depth-2 separator in Lean (`OddRun.lean`), nothing else |
  | band above the line | RR relative to slice functions | [paper, sketch, conditional on PRFs] |
  | P/poly | RR, also through the host; Razborov 1995-type unprovability (conditional transfer, two caveats); non-relativizing and non-algebrizing techniques needed (generic) | [recalled] + [paper, sketch] |

- **What an escaping argument needs.** [paper, sketch] It must:
  - (P1) use closure on superpolynomially many states, across layers (the pin obstruction of §5, M);
  - (P2) rest on a driving inequality that is false both for random slice families and for slice
    families built from PRFs;
  - (P3) fail on the four easy twins ((E8)–(E10));
  - (P4) not be formalisable in S²₂(α);
  - (P5) use the structure of fan-in-2 gates (non-relativizing);
  - (P6) not rest on a gate-by-gate union bound (a slope, as in K).

  The core is (P2), which forces the use of cross-layer closure (pins) and of non-commutativity.
  The conclusion: the closure property is constructive, useful and not large, which is the shape
  Williams shows to be unavoidable (NEXP ⊄ C iff some polynomial-time algorithm tells some function
  from all C-functions [recalled, abstract]). The only known non-natural technique compatible with
  it is Williams' algorithmic method, and it yields NEXP or NQP lower bounds, not NP ⊄ P/poly
  [recalled]. No known technique turns global closure into size without naturalizing.

**Algorithmic doors.** Three doors are examined here: the algorithmic method (satisfiability
algorithms ⇒ lower bounds), learning ⇒ lower bounds, and range avoidance. None of the items of
this block is in Lean or has been independently reviewed. The texts of Williams (SICOMP 2016) and
OS17 (Oliveira–Santhanam) were read, so they are [cited], and KKO13 and FK09 are cited through
OS17; every other paper below is [recalled]
(an abstract, a search snippet, or memory). Notation: 𝒮 is a circuit class; Inv_𝒮(C) is the least
size of an 𝒮-circuit computing an invariant of C (a set containing ∅, excluding [N], closed under
lived steps w → w ⊔ L); a CTI (counterexample to induction) of σ is a pair (w, L) with L ∈ C,
L ∩ w = ∅, σ(w) = 1 and σ(w ⊔ L) = 0.

- **INV-CHECK is satisfiability (R1, R2).** INV-CHECK_𝒮: given C and an 𝒮-circuit σ, decide
  whether {σ = 1} is an invariant of C.
  - (R1) [paper] {σ = 1} is not an invariant iff σ(∅) = 0, or σ([N]) = 1, or for some L ∈ C the
    circuit σ|_{L←0} ∧ ¬σ|_{L←1} is satisfiable (disjointness is automatic once w is 0 on L). So
    INV-CHECK_𝒮 takes |C| satisfiability calls for AND₂∘(𝒮, ¬𝒮) on at most N variables; savings
    are kept up to the factor |C|.
  - (R2) [paper] Conversely, for g on n variables take the ports [n] ∪ {p}, the one-lesson
    curriculum {{p}} and σ′(x, x_p) = [x ≠ 1ⁿ] ∧ (¬x_p ∨ ¬g(x)). Then σ′ is an invariant iff g has
    no satisfying assignment other than 1ⁿ, which is tested apart. Since N = n + 1, an INV-CHECK
    algorithm in time 2^N/N^{ω(1)} gives a SAT algorithm in time 2^n/n^{ω(1)}.
  - [paper] For classes closed under restriction, negation, and AND₂ or OR with a literal (ACC⁰,
    TC⁰, THR∘THR up to AND₂, P/poly), INV-CHECK_𝒮 ≡ SAT(AND₂∘𝒮) up to polynomial factors, with
    savings preserved. A single singleton lesson suffices in the hard direction, so the structure
    of the curriculum (locality, latin, A₅) is irrelevant to the complexity of the check.
  - Counting version. [paper; CW19 recalled] For closed classes, estimating the CTI density of an
    𝒮-candidate is at least CAPP for 𝒮 (by R2, the CTI density of σ′ is Pr_{x ≠ 1ⁿ}[g(x) = 1])
    and at most CAPP for AND₂∘𝒮 (by R1). With CW19 (Chen–Williams, CCC 2019), non-trivial
    CTI-density estimation for polynomial-size THR∘MAJ candidates would give NEXP ⊄ THR∘THR.
  - Search version. [paper; definitions] For a fixed curriculum C* with Inv_𝒮(C*) > s, INV-CHECK on
    𝒮-circuits of size s always answers no. The non-trivial task is CTI-REFUTE(C*, s): given such a
    σ, output an endpoint violation or a CTI. The output is checkable in polynomial time (closure is
    local), and the problem is total iff the lower bound holds: a TFNP-type problem, non-uniform in
    C*, the refuter of constructive separations (CJSW, FOCS 2021) for invariants.
- **Witness length: no rung of the curriculum ladder matches the algorithmic method.**
  - [paper] Dynamic programming over the subsets of w decides w ∈ A_C in time 2^{|w|}·|C|·N, so
    A_C ∈ DTIME[2^N·|C|]. For C computable in time T: if |C| = poly(N), A_C ∈ NP (a packing is a
    witness of ≤ N·log|C| bits), so a superpolynomial Inv_𝒮 gives NP ⊄ 𝒮 in pair form; if
    |C| = 2^{O(N)} and C is E-uniform, A_C ∈ E, and conversely, through the curricula C_f of Prop L
    below, E ⊄ 𝒮 iff some E-uniform curriculum family has superpolynomial 𝒮-invariants; in between,
    NTIME[T] with short (≤ N·log T) witnesses. Calibration: a superpolynomial Inv_ACC⁰ for the
    P-uniform A₅ family would give NP ⊄ ACC⁰, open and stronger than the known NQP ⊄ ACC⁰ (MW18
    [recalled]); a superpolynomial Inv_TC⁰ would give NP ⊄ TC⁰, open (even NEXP ⊄ THR∘THR is open).
  - [paper, sketch] Williams-type lower bounds (NEXP and NQP ⊄ ACC⁰; NE/1 ∩ coNE/1 without ACC⁰
    circuits of size n^{log n}) come from NTIME with witnesses much longer than the circuit bound:
    the instances are succinct and the satisfiability check runs over the index bits of the
    witness. In a curriculum the witness, a packing, lives in the state space (≤ N·log|C| bits).
    Encoding such a language into curricula forces N ≥ witness length, and the bound becomes
    N^{o(1)}. At exponential size nondeterminism disappears (A_C ∈ E by dynamic programming).
  - [cited + paper] Williams (SICOMP 2016, Theorems 1.1–1.2): NEXP ⊄ 𝒞 iff some polynomial-time
    property useful against 𝒞 exists, with no largeness condition. "σ is an invariant of C" is such
    a property (time 2^{O(N)}·|C| on the truth table), useful against 𝒮 iff Inv_𝒮(C) is
    superpolynomial, and not large: Williams' shape, as noted above. For a P-uniform C, usefulness
    already gives NP ⊄ 𝒮, far more than NEXP ⊄ 𝒮; the direction from NEXP ⊄ 𝒞 to a property builds
    the property from NEXP-hard functions, not from invariants of polynomial-size curricula.
  - [paper, sketch] The NOT budget. Satisfiability for circuits with Fisch(n) − 1 NOTs is
    savings-equivalent to general Circuit-SAT (Prop C of `README.md`, constructive once the non-hard
    case is forced: one dummy variable if n + 1 = 2^m, or g(0ⁿ) and g(1ⁿ) tested apart). At
    Fisch(n) − 2 an exponential bound for an explicit NP function is already in Lean
    (`lean/FischPoly.lean`), so NEXP ⊄ [Fisch(n) − 2 circuits] is known. The algorithmic method
    applied to the NOT budget gives nothing new on either side of the last gate.
- **Prop L: CTI inference is at least exact learning.** [paper] In the CTI model the learner may
  ask whether a set is a lesson, and may submit a candidate σ and receive an endpoint violation or a
  CTI (ICE-style learning). For a target f on n bits take N = n + 2 ports [n] ∪ {p, q} and the
  curriculum C_f with lessons S ∪ {p} for f(S) = 1 and T ∪ {q} for f([n] ∖ T) = 0. C_f has no exact
  cover; on R = {S ∪ {p}} every invariant restricted to R is f; an invariant of size 2|f| + O(n)
  exists; a CTI query is answered with one equivalence query on h(S) = σ(S ∪ {p}), and a lesson
  query with one membership query. So CTI inference for 𝒮-invariants in time T(N) gives exact
  MQ+EQ learning of any 𝒞 ⊆ 𝒮 (closed under AND, OR, NOT and projection) in time T(n + 2) + poly,
  and non-triviality is preserved.
  - [cited, through OS17] With KKO13, non-trivial deterministic CTI inference gives EXP ⊄ 𝒞; with
    FK09, polynomial-time CTI inference gives EXP^NP ⊄ 𝒞 (BPEXP ⊄ 𝒞 if randomized). An OS17-type
    consequence (randomized non-trivial ⇒ BPE ⊄ 𝒞) needs OS17's MQ+EQ version (not checked).
  - [recalled] FISS (POPL 2020): learning from CTIs is harder than exact learning, with an
    exponential query lower bound for polynomial-length invariants in the Hoare-query model.
  - Reading: correct but curriculum-free. The hardness already lives on the trivial curricula
    C_f, the A₅ instances play no role, and the payoff is exactly KKO, FK and OS for the class of
    invariants.
  - [paper] The route's natural learner is a fixed greedy dynamics (apply the lessons in order, skip
    on overlap). It has no hypothesis class, no accuracy notion and no queries, so it is not a
    learning algorithm for a circuit class, and nothing in FK, KKO, OS or CIKK applies to it as such.
  - [paper, sketch; CIKK recalled, OS17 cited] The closure property is not large (density bound
    above), so CIKK extracts no learner from a closure-based argument. Conversely, an invariant lower
    bound proved through a large property would give, by CIKK, a quasi-polynomial MQ learner for the
    invariant class: harmless for AC⁰[p] (already learnable), excluded for TC⁰ of depth 4 (DDH or
    LWE PRFs) and for P/poly. With the OS17 dichotomy, an exponentially secure BBKK A₅ candidate and
    GGM would make P/poly not non-trivially learnable, consistent with "The host powers the barrier"
    above.
- **Range avoidance: the door relativizes.**
  - [paper; standard] Relative to the oracle O = QBF, NP^O = P^O. So for every polynomial-size
    curriculum C, A_C ∈ NP ⊆ P^O/poly and Inv^O(C) ≤ poly(N), with Inv measured with O-gates. No
    relativizing technique therefore proves a superpolynomial Inv for polynomial-size curricula, nor
    a superpolynomial Fisch(n) − 1 jump for an NP family (Kardeş' equivalence, `README.md` §0, is
    combinatorial). The Avoid-based near-maximum lower bounds (CHR: S₂E/1 ⊄ SIZE[2^n/n]; Li:
    S₂E ⊄ i.o.-SIZE[2^n/n]) state that their proofs relativize [recalled].
  - [paper] No counting reason. Avoid is total by the dual weak pigeonhole principle. "Inv(C) >
    |C|^c" has no such reason (there are more small circuits than curricula, and A_C ∈ NP), and
    neither has a Fisch(n) − 1 gap: #{f : L(f) ≤ s} = 2^{Θ(s log s)} < #{f : L_{≤Fisch−1}(f) ≤ s^c},
    so no compression forces L_{≤Fisch−1} ≫ L.
  - [recalled] What Avoid does give is off target. Through the curricula C_f (N = n + 2, 2^{n+1}
    lessons) and Li's single-valued FS₂P algorithm for Avoid, there are S₂E-uniform exponential-size
    curricula with Inv ≥ 2^n/n, that is Inv ≈ |C|/log|C|: the wrong regime, since the route wants
    Inv ≫ |C|. To use fixed-polynomial bounds of Kannan–Cai type (S₂P ⊄ SIZE(n^k)), the route would
    need a disjoint NP pair that is not SIZE(n^k)-separable; none is known.
  - Verdict: closed for the route's target (relativization, no counting reason).
- **The only contact: §8bis read as a proof complexity generator.** [paper, sketch] The A₅ block
  map G_H : x ↦ (x_{W(j,1)} x_{W(j,2)} x_{W(j,3)})_j has linear stretch and is block-local (3 blocks
  per output, NC⁰ of locality 18 in bits). Avoid(G_H) asks for an unsatisfiable right-hand side b.
  An invariant of C_b with a short, p-checkable closure proof is a short proof that b ∉ Im G_H. So
  "proof lower bounds kill provably closed invariants" (§8bis of `README.md`) reads: G_H is a proof
  complexity generator in Krajíček's sense [recalled], a known framework. The payoff is in proof
  complexity, not circuits. Demi-bits make Avoid hard for nondeterministic algorithms and give such
  generators (arXiv 2511.14061 [recalled]). An FP^NP construction of a provably unsatisfiable b
  would matter only if A₅-Avoid were as hard as NC⁰₄-Avoid (RSW22, GLW22: NC⁰₄-Avoid in FP^NP
  would give rigid matrices [recalled]), which is unknown, and the route does not need an explicit
  b.
  - [recalled + paper, sketch] arXiv 2609.23228 (abstract): a random subset of the output bits of a
    demi-bits generator is a proof complexity generator with probability Ω(1). Read on the route,
    for a proof system P: if random A₅ systems with m = Θ(n) have no short P-refutation for a
    noticeable fraction of b, then a random sub-system has no b with a short P-proof of
    unsatisfiability, hence no P-provably closed small invariant for any b. This feeds §8bis, not
    circuits.
- **Verdict and recommendation.** Door 1 (algorithmic): INV-CHECK ≡ SAT or CAPP of AND₂∘𝒮,
  whose consequences are those of Williams' ACC⁰ bounds, MW18, Williams 2016 and CW19, with no
  curriculum content (single-lesson curricula suffice); for the route's target it is closed by the
  witness-length ladder (polynomial curricula give NP pairs, exponential ones give E), by the fact
  that invariants are coNP-type certificates (guess-and-check runs backwards), and by the NOT
  budget. Door 2 (learning): Prop L, correct but curriculum-free; the natural learner is not a
  learner; CIKK cannot use closure. Door 3 (range avoidance): closed by relativization and the
  absence of a counting reason; its only contact is the reading of §8bis above. The single step
  with a lower-bound payoff reachable through these doors is non-trivial CAPP (that is, CTI-density
  estimation) for polynomial-size THR∘MAJ, which gives NEXP ⊄ THR∘THR (CW19): curriculum-free, and
  an open frontier since 2018–19. The recommendation is to record these lemmas and to invest no
  further in these three doors.

## 6. Requirements on an argument that escapes

Each requirement comes from a statement above. Together they describe the goal itself; they are
recorded to prune attempts early.

- **(E1) Exact slice, typical inputs.** Positives and negatives in D, at exact weight, typical.
  Otherwise T_{w+1} is a handle, and Lemma B kills the argument on any subfamily where Lived ∈ P.
- **(E2) A host without handles** (H1–H4), and no exact tractable handle in the argument
  (Theorem M).
- **(E3) Global.** On a host with (H4), every statistic of ≤ γm peelable constraints has the same
  law under planted and uniform b (L4), and a uniform b is negative up to TV ≤ |A|^{n−m}. The
  argument must read Ω(n) constraints at once, consistent with J5's resolution width.
- **(E4) Structure from the circuit.** It must come from the circuit under the smallness
  assumption (the invariant σ of the Last-Gate Theorem, or the band recurrence), and use the
  *global* closure of σ. The true set P₀ of lived states is itself closed and separating, and
  satisfies every property checked on bounded neighbourhoods; a contradiction can only come from
  the *size* of σ, used globally (counting, compression, rank ladders).
- **(E5) No per-gate union bound with independent losses** (slope ≥ β, T2/T3 of §5, K). Losses
  must be amortised over the N^b restrictions, as the band recurrence shares them.
- **(E6) Not gate-by-gate approximation of σ.** σ is a general circuit, and Razborov's limitation
  caps such methods at ρ ≤ O(n·n₀) = O(n²) [cited, through Pich].
- **(E7) Non-natural.** On D the argument is a general bound (Lemma B), so Razborov–Rudich applies.
  The property must be specific to the curriculum, hence not large. Non-largeness alone is cheap,
  and on the band the natural line is the magnification line, monotone or not (§5ter).
- **(E8) The twin test.** An argument whose every step also holds for the abelian twin (x + y + z = b
  over Z_p) proves a lower bound for a problem in P, so it is wrong. The argument must use a
  property the twin lacks: non-commutativity (obstruction M). The test is extended to the four easy
  twins on the same hypergraph: the abelian twin, Barrington, the binary shadow and the
  collapsible hosts (§5, Q).
- **(E9) Beyond G^{ab} and beyond holonomy.** The argument must depend on G beyond its abelianisation
  and beyond one-dimensional holonomy. Invariants of the host alone are excluded, since every twin
  shares the host. (Q)
- **(E10) Laws, not channels.** The proof that the measure is large on A₅ must use law certificates
  (the finite quotient), not channels. On a channel-free host there are no channels to use. (Q)

**Does a handle extracted from the circuit escape?** [paper] It escapes Theorem M: σ exists only
under the hypothesis and is not locally definable from b; on a J3 host it is the only possible source
of structure. It falls back under (E3) if σ is used only through boundedly many local closures,
since P₀ satisfies those. It falls under CHOPRS only if the counting step is robust to small fan-in
oracles in σ *and* an unconditional separator with fan-in N^ε oracles exists; none is known for
Lived on a sparse host, and one would compress a sparse NP-hard instance to N^ε bits (unlikely,
Dell–van Melkebeek type [recalled]).

## 7. Lemma T and why its converse fails

**Lemma T.** [Lean, `lean/ForcingSwitch.lean`, on the gadget `gadgetCurr` of `lean/CspGadget.lean`;
binding as in `lean/SwitchFree.lean`]
- `ForcingSwitch.gadget_switch`: if some constraint reads v, and both z and z with v flipped satisfy
  every constraint through v, then the two *stars* (Var(v, z_v) followed by Con(j, z) for the
  constraints j through v, and the same for the flipped assignment) form a switch.
- `ForcingSwitch.gadget_not_binding`: under the same hypotheses the gadget curriculum is not binding
  (via `binding_iff_switchFree`).
- `ForcingSwitch.threeForcing_flip`: a 3-forcing predicate (`Statement.ThreeForcing`) on k ≥ 4
  inputs has, for every position i, output b and value c, an input with x_i = c and output b that
  keeps its output when position i is flipped.
- `ForcingSwitch.forcing_not_binding`: for the CSP P(x_{W j 0}, …, x_{W j 4}) = y_j of
  `Statement.lean` with P 3-forcing, any variable v whose constraints pairwise share only v
  (`Sunflower W v`) and that some constraint reads makes the gadget curriculum non-binding, for
  every right-hand side y. A variable read by a single constraint qualifies
  (`sunflower_of_unique`).

**Reading.** The 3-forcing predicates of the repo's affine and Res(⊕) bounds give non-binding
gadgets as soon as one variable is a sunflower centre. Rigidity, if wanted, must come from
predicates without one-variable flips. The kill test agrees: PA keeps its value under a one-bit flip
at 100 of 160 (input, position) pairs, and single-input vote + WalkSAT inverts planted right-hand
sides (`a5-killtest/`).

**The latin side.** [Lean, `lean/LatinHost.lean`]
- `LatinHost.Latin`: for every position i and every value of the others, x_i ↦ P x is a bijection.
  `latin_mul3`, `latin_mulList`, `latin_add3`: xyz, x₀x₁⋯x_{k−1} and x + y + z are latin over any
  group. `latin_A5` (xyz over A₅) and `latin_Z3` (x + y + z over ℤ₃, the twin) are instances.
- `LatinHost.existsUnique_completion` and `LatinHost.eq_of_flip`: a latin constraint has no
  one-coordinate flip. This is the opposite of `threeForcing_flip`.
- `LatinHost.exists_extend` (L1): every partial assignment missing a position extends to a solution
  of P x = b, for every b. `LatinHost.latin_of_extend`: the converse over a finite alphabet.
  `LatinHost.not_forcing`: no proper set of positions forces a value. `LatinHost.not_threeForcing`:
  a latin Boolean predicate on k ≥ 4 inputs is not 3-forcing.
- Counting under peeling. `LatinHost.Peels`: the first scope is injective and has a variable no
  later scope reads, and the rest peels. `LatinHost.card_sol_cons`: such a constraint in front
  divides the solution count by |A|. `LatinHost.card_sol_peel`: |Sol|·|A|^c = |A|^{|V|} for every
  right-hand side. `LatinHost.card_sol_tree` (L3): with k ≥ 2 and |V| = 1 + (k − 1)c (hypothesis
  `hV`), |Sol| = |A|^{1+(k−2)c}. `LatinHost.card_sol_uniform` (L4): with the scopes fixed, every
  right-hand side has the same number of solutions, so the planted right-hand side is uniform.

**The converse fails.** "No one-variable flip, hence rigid, hence hard" is false. `latin_Z3` places
the twin in the same file: every statement of `LatinHost.lean` holds for x + y + z = b over ℤ₃, and
the switch lemma of §4 and J5's repair hold for it on paper, yet Gaussian elimination solves it.
The twin is even more rigid than A₅ (§5, M). So no statement built from latinity, flips or peeling
counts can separate A₅ from ℤ₃: Lemma T says what a host must avoid, not what makes it hard. This
is requirement (E8).

## 8. Relation to PR #43 (`PresenceTypical.lean`)

[PR #43](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/43) is open at the time of
writing. It proves, for the indicator gadget of a planted maj5 instance plus any family R of lessons
that stick out of the gadget ports, that presence of a frozen lesson of the honest past is
exponentially hard to certify in Res(⊕), while every R lesson has a one-port absence certificate.

- **Per-state frozenness is the right notion, and it is consistent with Lemma T.**
  `undeniable_iff_frozen`: a lesson of the honest cover is undeniable iff every solution selects
  it. This is a property of one published state. Lemma T shows that global binding fails for
  3-forcing predicates (for the gadget of `CspGadget.lean`, as soon as one variable is a sunflower
  centre); #43 does not need global binding. Its data (`natural/receipts/frozen_lessons.txt`, exact
  enumeration): frozen lessons over all lessons of honest covers are 1,473 / 4,000 at Δ = 1,
  5,337 / 6,000 at Δ = 2 and 9,892 / 10,000 at Δ = 4 (n = 20), and 4,800 / 4,800 at n = 24, Δ = 4.
- **`lemmaGX` is hardness with one pin.** It is Lemma G with one exceptional constraint, a unit
  literal (`unit_hQ`) or a forbidden local pattern (`pattern_hQ`), under the same 2-stifledness
  hypothesis. That is exactly the shape of the pin obstruction of §5, M: the lower slices of Reach
  on the A₅ host are sub-instances with unary constraints chosen by the input. #43 shows that the
  PC degree bound survives one pin for maj5. Open: many pins at once, and any bound at all for A₅,
  where by J3 pins cannot come from pp-definitions.
- **Proof hardness, not circuit hardness.** The kill test shows that single-input vote + WalkSAT
  inverts planted maj5 right-hand sides (all but one at n = 1024). So #43's Res(⊕) bound is a gap
  between proofs and algorithms: presence is hard to certify, while a planted past is easy to find
  on average. It is a lever for unforgeable receipts, not for the top-down plan, which needs circuit
  hardness on the slice (requirement E1 and obstruction L).

## 9. The Lean modules

All four are audited: `#audit_project` checks 9,424 declarations and finds only `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`, zero warnings.

| module | main theorems | content |
|---|---|---|
| `lean/SliceBand.lean` | `band_succ`, `band_zero_iff`, `band_zero_slice`, `band_mono` | the band function on sets and its recurrence |
| `lean/SliceCircuit.lean` | `not_eq_thrOut`, `dual_rail`, `berkowitz_slice`, `sep_to_band_zero`, `bandFn_succ`, `band_succ_circuit`, `band_circuit`, `band_zero_circuit`, `slice_to_band` | Berkowitz on the slice and the band recurrence in circuit form, with explicit sizes |
| `lean/ForcingSwitch.lean` | `gadget_switch`, `gadget_not_binding`, `threeForcing_flip`, `forcing_not_binding` | Lemma T |
| `lean/LatinHost.lean` | `latin_mulList`, `latin_A5`, `latin_Z3`, `eq_of_flip`, `exists_extend`, `latin_of_extend`, `not_forcing`, `not_threeForcing`, `card_sol_tree`, `card_sol_uniform` | latin predicates: no flips, free projections, peeling counts (L1, L3, L4) |

Not in Lean: the sharper budget Σ C(N,i), the NP/poly remark of §1.3, every probabilistic
statement, Theorems A, B, M and C, and everything in §3–§6 that is not tagged [Lean].

## 10. Open items

- **The non-commutation lemma** (M): a measure polynomial in circuit size, polynomial on Z_p,
  superpolynomial on A₅. This is where the route now stands.
- **Is N^b necessary?** (E) A better simulation of f_b by f₀ moves the line.
- **A monotone bound on M_j on a sparse expander** (J). J3 blocks the pp / lifting route; an
  "intrinsic" lifting with correlated pointers of constant scope is unknown.
- **Res(⊕), PC and Cutting Planes for A₅** (J); a non-forcing technique (mixing) is to be built.
- **Theorem C's converse for groups** (L), and whether conjugation-type relations give an algorithm.
- **Presence certificates beyond O(log n)** on D (G). The rigorous peeling cores grow but are not
  yet visibly linear at n ≤ 96 (I).
- **Uniqueness of the planted solution at d = 4** (J). It is measured up to n = 30 (I). A
  first-moment argument at the right scale remains to be written.
- **The AC⁰[p] side product** (M).
- **The lemmas of §5, Q** (F, 2C, C and the hosts without a channel) need a review. Further
  questions: channel C beyond B-forest orientations, Lemma C without linearity, and whether law
  tests cut out Im φ. The Goldreich literature over non-abelian groups is partly checked (§4);
  CHVW's full text has not been read.
- **The A₅ gadget at scale** (I). It is built and kill-tested (`a5-killtest/gadget/`). Still open:
  CDCL on the gadget CNF beyond n = 12, SoS (untested), the worst case at fixed H, and the small
  exponential constants.
- **Barriers** (W). The RR line on the slice is a sketch conditional on PRFs; the transfer to
  Razborov 1995 has two caveats; no argument meeting (P1)–(P6) is known.

## Changelog

- 2026-12-09: first version. The chain (Berkowitz on the slice, the band recurrence, the line), the
  (b, β) chart, the A₅ host, obstructions A, C, E, F, H, K, D, J, L, M, the handle table,
  requirements (E1)–(E8), Lemma T and the abelian twin, the relation to PR #43. Lean modules
  `SliceBand`, `SliceCircuit`, `ForcingSwitch`, `LatinHost` (audited, 9,424 declarations).
- 2026-12-09: obstruction Q (unreviewed): four easy twins on the same hypergraph,
  the channels W / C / A and the refined bet "non-abelian Stokes", Lemmas F, 2C and C, hosts without
  a channel, the killed candidates, the Goldreich link, requirements (E9) and (E10). The binary
  shadow refutes the phrasing "errors cannot commute around host cycles".
- 2026-12-09: the A₅ gadget, built and kill-tested (I, `a5-killtest/gadget/`): a bullet in §4 and
  updated open items.
- 2026-12-09: prior work and literature attacks (Z, `a5-killtest/attacks/`): the host is the BBKK
  candidate; CHVW's rank attack, as reconstructed, is built on pair collisions and empty on linear
  hosts; an AOW-style spectral test refutes nothing at m = Θ(n). §5ter, barriers (W): the
  magnification line is the Razborov–Rudich line relative to slice functions, so monotonicity is not
  a refuge on the slice [sketch, conditional on PRFs]; invariants are constructive but not large;
  locality, bounded arithmetic and a per-rung table. Row W of §5, a summary bullet, (E7) and open
  items updated.
- 2026-12-09: rung S2 written up as a refereed paper section (not in Lean):
  `LINEAR-INVARIANTS.md`. Over F₂, if Hom(G, F₂) = 0 and b is unsatisfiable, the least number of
  linear forms of an invariant of C_b lies between ⌊s/Δ⌋ + 1 and (2 + 3|G|)(s + 1), with s the
  satisfiability width; an F_p version holds modulo Alon–Linial–Meshulam, with a weaker
  self-contained Fourier version; one form suffices for Z₃ over F₃. The S2 row of §5ter now points
  to it.
- 2026-12-10: rung S3 written up as a paper section (`DEGREE-INVARIANTS.md`; refereed,
  except the attack on Conjecture B; not in Lean). For q ∤ |G|, C_b has designs of
  degree Ω(n) on random hosts, so no zero-set invariant of degree o(n) exists over F_q (Theorem A
  of that file, classical in substance; not the Theorem A of §1.5). The modular case, which contains
  A₅ over F₂, F₃ and F₅, is open (its Conjecture B). The S3 row of §5ter and the opening sentence of
  §5ter now point to it. Later the same day, the S3 row also mentions that file's Proposition B, a
  refereed no-go for pairwise-independent constructions in the modular case.
- 2026-12-10: §5ter, block "Algorithmic doors" (not in Lean; not independently
  reviewed). Checking that a circuit is an invariant is satisfiability: R1 reduces
  INV-CHECK to |C| SAT calls for AND₂∘(𝒮, ¬𝒮), and R2 reduces SAT to INV-CHECK with one singleton
  lesson, so the structure of the curriculum plays no role [paper]; the CAPP and search versions.
  Prop L: CTI inference is at least exact MQ+EQ learning, already on curricula C_f without structure
  [paper]. The range-avoidance door relativizes (QBF oracle) and has no counting reason [paper]. The
  witness-length obstruction [paper, sketch]. §8bis of `README.md` read as "the A₅ map is a proof
  complexity generator" [paper, sketch]. The recommendation is to record these lemmas and
  to invest no further in these doors. The opening sentence of §5ter now names the block.
- 2026-12-10: rungs AC⁰ and AC⁰[p] written up as a refereed paper section (`CIRCUIT-RUNGS.md`;
  not in Lean). Separating the lived states of C_b from their complements is,
  up to small AC⁰ reductions, computing a Craig interpolant for every constraint cut. On a ladder
  host H_L with s_sat = m − 1 and s_exp = O(1), Håstad and Smolensky give AC⁰ and AC⁰[p] bounds for
  every G that is not a p-group, with nothing specific to A₅; on expanding hosts only the
  exact-degree depth-2 slice is proved, and (K), (P_p), (SD_q) are open. The AC⁰, AC⁰[p] row of
  §5ter is replaced following the refereeing: (E8) applies at every p, the twin test becomes
  "fail for the twins contained in AC⁰[p]", and the rung is stated on expanding hosts without a
  channel. The opening sentence of §5ter now points to the file.
- 2026-12-10: §5ter, a per-rung row for De Morgan formulas, from `FORMULA-RUNGS.md`
  (refereed). For A₅ on random hosts only a linear bound is proved; Lemma H′ caps the classical
  methods; the quadratic and cubic bounds are transported. The opening sentence of §5ter now points
  to the file.
- 2026-12-10: §5ter, a bullet on magnification for the image of the host map (NP-completeness on
  designed hosts, so `ImageMissingLowerBound` ⟺ NP ⊄ P/poly; Theorem M1; locality; the solvable
  twins S₃ and D₅ in P on random hosts), from `HOST-MAP.md` §§1.11–1.12 (refereed); the
  Krohn–Rhodes row of §5, Q says where S₃ is NP-complete. The opening sentence of §5ter updated.
- 2026-12-10: §4 and §5, Q updated from `HOST-MAP.md` §§1.13, 3.2‴D and 3.3″ (refereed): inverting
  the host map is AC⁰[p]-hard for A₅ at every p, by coset projection, with nothing specific to A₅;
  degree-2 tests are fooled when Hom(G, Z_p) = 0.
- 2026-12-10: §4, membership in the image of the host map is NC¹-hard under projections
  (`HOST-MAP.md` §3.3‴, refereed).

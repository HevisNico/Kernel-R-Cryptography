# The hard half: what is proved, under which assumptions

Package: `learning-manufacture/lean/`.
New files: `HardHalf.lean` (727 lines) and `OrderGoldreichL.lean` (844 lines; the Goldreich gadget with one predicate per output).
Build: `lake build` passes with `warningAsError`, and there is no `sorry`. `Audit.lean` now also audits `HardHalf` and `OrderGoldreichL`: 1,384 declarations checked, and they use only `propext`, `Classical.choice` and `Quot.sound`.

## Headline

> **Theorem (proved in Lean, plus three published results cited as black boxes).**
> 1. **Unconditional, against resolution and CDCL.** On the Goldreich-wired guarded learner with predicate x₀⊕x₁⊕x₂⊕x₃x₄, assume the wiring's linear positions expand. Then every resolution proof that a public state `post y` has *no* lived history contains a clause of linear width. The width bound is Lean-proved for every wiring that satisfies the expansion hypothesis. A random wiring with m = Δn satisfies it with high probability (paper: first moment). With the published Ben-Sasson–Wigderson size–width relation, such a proof needs size `exp(Ω(n))`. So does every CDCL run that certifies non-forgeability.
> 2. **Characterisation of one-way functions (Liu–Pass style).** One-way functions exist **iff** recovering a lived history of a guarded learner with competition is hard on average for some polynomial-time samplable distribution of instances. Both reductions are Lean-proved pointwise and as success-counting inequalities: every circuit compiles into a guarded network whose key breaking inverts the circuit, and every key-recovery hardness gives a one-way function. Only polynomial-time bookkeeping is on paper. The circuits need no Applebaum–Ishai–Kushilevitz (AIK) step.
> 3. **Worst case.** On one native cell of `OrderNecessity.Net` (threshold 1, cap 1), "the all-ports state is lived" is *literally* exact cover by 3-sets. The reduction from X3C is the identity, so the inverse problem is NP-hard.

**Next hedge:** hardness against *every* polynomial-time algorithm, with no assumption. We approach it the same way as the others: by widening the classes of algorithms covered unconditionally (resolution/CDCL now; SoS, low-degree and local algorithms next), and through the equivalence with one-way functions proved here.

## Part R: unconditional lower bound against resolution and CDCL

Lean, `HardHalf.lean` section `Resolution`. It is fully general, with no learning-specific assumption.

**Definitions.**
- Clauses, resolvents, and resolution derivations with weakening (`Derivation Ax l`, a list of lines).
- An abstract `CSP` of local constraints.
- `Sens i v`: flipping v always flips constraint i.
- `Boundary T v`: v is sensitive for some member of T and absent from every other member.

**Proved theorems.**
- `descent`: the BSW complexity-measure argument. If every axiom follows from one constraint, then every line follows from at most s constraints, or some line has medium complexity: it follows from at most s constraints but not from at most s/2.
- `boundary_mem`: if T is a smallest family implying a clause D, then every boundary variable of T occurs in D. This is the flipping argument.
- **`width_lower_bound`**: assume
  - every axiom follows from one constraint;
  - every s constraints are satisfiable;
  - every family of size in (s/2, s] has at least e boundary variables.

  Then *every* resolution refutation contains a clause of width at least e.
- `locallySat_of_peel`: local satisfiability follows by peeling from "every non-empty family of at most s constraints has a private sensitive variable".
- `width_lower_bound_of_expansion`: the two combined, needing only expansion.
- `derivation_sound`: soundness of resolution.

**Learner instance** (section `Gold`).
- `goldCSP P S y`: the constraints "f(x)_j = y_j" over the race bits.
- **`key_iff_sat`**: `post y` has a lived key (an admissible history containing E) **iff** `goldCSP P S y` is satisfiable. So certifying "this public state cannot be forged" in the race-bit encoding is exactly refuting `goldCSP`.
- `sens_of_xorAt` and `xorAnd_xorAt`: a race bit read in a linear position of x₀⊕x₁⊕x₂⊕x₃x₄ (and nowhere else in that output) is sensitive.
- **`gold_width_lower_bound`**: take injective tuples, and assume every non-empty set of at most s outputs has a private linear-position race bit, and every set of size in (s/2, s] has at least e of them. Then every resolution refutation of *any* clause set whose clauses each follow from one output constraint (the canonical CNF is one example) has a clause of width at least e.

**The size bound, now in Lean** (`HardHalfSize.lean`, `HardHalfExpansion.lean`). O1 and O2 below are formalised; O3 is recorded as a statement in `HardHalfScaffold.lean`.
- **`bsw_size_width`**, **`size_of_width`**: the DAG-like Ben-Sasson–Wigderson size–width relation for `Derivation`. If every refutation has a clause of width > W + b, every refutation has at least exp(W·b/(2N)) lines.
- **`gold_size_lower_bound`**: under the hypotheses of `gold_width_lower_bound`, every certificate of non-forgeability has at least exp(W·b/(2n)) lines whenever W + b < e.
- **`card_not_expands_le`**: first moment, as a counting statement over all wirings of m ≤ Δn injective 5-tuples. At most a 128K⁴/n fraction fails to expand, with K = 4e⁵Δ.
- **`hardness_exp_linear`**: for n ≥ 720·M (M = ⌈64K⁴⌉), all but a 128K⁴/n fraction of wirings satisfy `HardCert`. For them, every target y and every resolution certificate that `post y` has no lived history has size ≥ exp(n/(1152·M²)). No computational assumption is used.
- Constants are explicit and weak: n must be ≥ about 5.7·10¹⁵Δ⁴ and the exponent is about n/(7.3·10²⁸Δ⁸). The statement is a ratio of counts over the finite set of wirings.

**The paper steps behind them** (O1 and O2 now formalised, with weaker constants).
- **O1 (random wirings expand).** Take m = Δn uniformly random injective 5-tuples and fix η > 0.
  - First moment: P[∃ T with |T| = t ≤ εn and |N(T)| < (4−η)t] ≤ Σ_t [c_{Δ,η}·(t/n)^η]^t = o(1), where c = eΔ·e^{4−η}(4−η)^{1+η}. This holds once c·ε^η < 1/2.
  - Unique neighbours: U ≥ 2|N| − 5|T| ≥ (3−2η)|T|.
  - At most 2|T| of those sit in AND positions, so at least (1−2η)|T| are private linear-position bits.
  - This gives `hpeel`, and `hexp` with s = εn and e = (1−2η)εn/2.
- **O2 (Ben-Sasson–Wigderson 2001).** size ≥ exp((w − w₀)²/(16n)), with w₀ = 5. Hence size ≥ exp(Ω(n)).
- **O3 (Beame–Kautz–Sabharwal 2004).** A CDCL run that answers UNSAT yields a resolution refutation polynomial in its length.

**Consequences.**
- For random wirings with m = Δn and Δ > 1, a uniformly random target y lies outside the image with probability at least 1 − 2^{−(Δ−1)n}.
- On those public states, *every* CDCL solver, whatever its heuristics, restarts or learning scheme, needs 2^{Ω(n)} steps to certify that the state cannot be forged.

**Honest scope.**
- **Genuine keys.** On a genuine key (y = f(x), a satisfiable instance), no lower bound of this kind can hold for arbitrary CDCL heuristics, since a lucky run is short. The standard extension, by paper argument through restriction plus closure (Alekhnovich–Hirsch–Itsykson; Cook–Etesami–Miller–Trevisan 2009 for Goldreich's function itself), covers *myopic and drunken* DPLL: once such a solver holds a partial assignment that is inconsistent with every preimage, it must refute an expanding restricted formula, and that takes exponential time. Through `key_iff_sat` (keys correspond to preimages over the same race-bit variables), those published results apply to our learner verbatim. That transfer is a paper step.
- **Encoding.** Lower bounds are encoding-specific. They hold for the race-bit encoding, which `soundness` and `xOf` justify. A solver that encodes the timed history directly works over different variables. Linking that encoding to the race-bit one is open and small: restricting the history CNF to the race-bit projection.
- **Class, not general.** Resolution lower bounds also hold for problems in P (Tseitin, random XOR). This is a lower bound against a *class*, the class we measured (CaDiCaL), not intrinsic hardness.

## Part U and the converse: one-way functions characterised by hard history recovery

Lean, sections `Circuits` and `Converse`, on `OrderGoldreichL`.
- **`OrderGoldreichL`** is the gadget with an arbitrary predicate `P j` per output, so it handles every 5-local function. All of `OrderGoldreich`'s proofs carried over unchanged after replacing `P` with `P j`.
- `Circuit n G m` is a fan-in-2 circuit. `wire` gives its honest wire values and `eval` the function it computes.
- `chkS`/`chkP` define the check function. Output j < G checks gate j with locality 3. Output G + o reads output wire o.
- `wire_of_consistent`: a wire vector that satisfies every gate equation is the honest vector of its inputs.
- `chk_honest` / **`chk_inverts`**: any wire vector with the honest public pattern has inputs that map to the same circuit output.
- `circuit_keygen`: the honest life of `wire x` is a key for `pub (eval x)`.
- **`circuit_key_inverts`**: from any key for `pub y`, the input part of its race bits is a preimage of y.
- **`circuit_transfer`**: fix any adversary A from public states to histories. Let the inverter be B(y) = inputs(xOf(A(pub y))). Then #{x : A breaks the key of x} ≤ #{x : B inverts eval at eval x}, over uniform x. This is an exact average-case transfer.
- **`converse_transfer`**: fix any sampler D and any inverter I of the public map r ↦ post(f(D r)). Then #{r : I inverts} ≤ #{r : the honest life of D(I(·)) is a valid key}.

**Theorem (characterisation).** The following are equivalent:
- (a) One-way functions exist.
- (b) There is a polynomial-time samplable ensemble of guarded-network instances (the network, public state `post y`, and honest key distribution) on which every PPT algorithm recovers a lived history with negligible probability.
- (c) Statement (b) holds for the explicit circuit-learner ensemble `net(chkP_C, chkS_C)` of a poly-size circuit family C, with keys given by the honest lives of `wire_C(x)` for uniform x.

Proof sketch:
- (a)⇒(c): `circuit_transfer`, plus "a poly-time f has poly-size circuits".
- (c)⇒(b): trivial.
- (b)⇒(a): `converse_transfer`. The public map is computable in polynomial time, so hardness of recovery makes it one-way.

Network size is 2(n+G) + 35(G+m) cells. Every map is explicit and linear time; that running-time accounting is the only paper part.
- **Single explicit ensemble.** Take C to be Levin's universal function. Then (a) iff *this one* learner ensemble is weakly hard on average, and Yao amplification is explicit. This is a paper step (Goldreich, *Foundations of Cryptography*, Vol. 1, §2.4.1).
- **Uniform inputs.** The key is the honest life of a uniform x, and the wiring is Goldreich's. Getting from an arbitrary OWF there needs AIK, which applies to OWFs in ⊕L/poly. It is not known in general that every OWF yields an NC0 OWF. RESULTS.md's phrase "by AIK, any OWF suffices" should read "any OWF in ⊕L/poly (factoring, DLog, LWE, …)". With the circuit compiler above, the samplable-distribution version needs no AIK at all.
- **What it means for the dichotomy.** The competition side of the dichotomy is *complete*. Every one-way function, and every poly-time computation, is realised as history recovery in guarded networks with competition (the race cells, cf. `goldNet_competition`). So the hard half holds, in exactly the strength one-way functions exist: unconditionally impossible to prove, but equivalent to the central cryptographic assumption.

## Part X: NP-hardness (worst case)

- `lived_iff_exactCover` (greedy t = 1 learner, `Plurality` model): take non-empty lessons inside U. Then U is lived iff the curriculum contains an exact cover of U.
- **`oneCell_lived_iff_exactCover`**: the same on the native `OrderNecessity.Net`. One cell, threshold 1, cap 1, one port per line. `oneCell_step` shows one network step is the guarded greedy update. X3C ≤ inverse problem by the identity map, which settles (B) and the kernel-R instance of (C).
- Not formalised: Schaefer's NP-hard direction for general relations. It is not needed for the kernel-R rule, since X3C is NP-complete (Karp).

## Remaining work

| Item | Status | Effort |
|---|---|---|
| O1: expansion of random wirings | **done** (`card_not_expands_le`, counting form) | — |
| O2: BSW size–width | **done** (`bsw_size_width`, `size_of_width`) | — |
| Sharper constants in O1/O2 | next step | small |
| `CanonComplete` (resolution completeness for the canonical CNF; only says certificates exist) | stated in `HardHalfScaffold.lean` | small |
| O3: CDCL ⊆ resolution | published; shape stated as `CDCLSimulation` in `HardHalfScaffold.lean` | Lean needs a CDCL model |
| Myopic DPLL lower bounds on genuine keys (Cook et al. / Itsykson transfer) | published for Goldreich; transfer is a paper step | paper step; Lean is hard |
| Race-bit encoding ↔ timed-history encoding (resolution simulation) | open, small | small |
| O4: resolution lower bound for the *native* exact-cover encoding (natural keys, \|U\| ≢ 0 mod 3, expanding curricula) | open. Boundary flipping fails because exactly-one is not flip-sensitive, and any matching gives sets without private ports. Needs PM/counting-principle techniques (pseudo-width, closure). Known for perfect matching on graphs; hypergraph case not checked | months (paper proof) |
| O5: average-case hardness of the natural random key from a standard assumption | open; the RESULTS P3 obstruction (locally tree-like) | open |
| SoS/degree lower bounds | XOR-AND with linear-position expansion matches the known SoS lower bounds for pairwise-uniform predicates (O'Donnell–Witmer 2014 for Goldreich-type PRGs; Kothari–Mori–O'Donnell–Witmer 2017) at m = O(n) | paper transfer through `key_iff_sat` |
| Unconditional hardness against all algorithms | next hedge: built by extending the unconditional bounds class by class (resolution → SoS → low-degree → local), and through the OWF equivalence | in progress |

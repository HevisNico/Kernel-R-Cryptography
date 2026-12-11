# Rank-two descent and the two-direction frontier — research checkpoint

11 December 2026. **Draft research notes for arbitration. No claim of P = NP, P ≠ NP or NP ⊄ P/poly.**

This directory preserves the twenty-three incremental notes and their finite checkers from the discussion following PR #56. It is a standalone checkpoint, not a change to the established theorem statements in [HOST-MAP.md](../../HOST-MAP.md) or to the Lean audit. The notes appear in chronological order. The English translations preserve the statements, caveats, and reported finite computations of the French originals. The checkers and paper arguments still need independent review. This archival commit does not claim a new Lean build or a fresh complete replay of the checks.

## Baseline and prerequisites

The base is [PR #56](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/56), merged at [62b52ae](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/commit/62b52ae225b561595b601615ef25e30f9273440e). It already includes the deterministic Lean cores of planted reads, direct products, mask cubes, orbit pivots, cross normalisation, robust rigidity and independent root sampling. See HOST-MAP §§1.12–1.13, 3.7–3.8 and the hypotheses of the relevant Lean modules. The original robust-rigidity and random-roots notes are not duplicated here.

Three precursor notes:
- [Propagation from an image among five points](A5-propagation-cinq-points.md): recovery given partial witness information, not a way to compute that information.
- [Rank-one feasibility over F4](A5-rang-un-F4-P-versus-NP.md): the exact lift of the product equations, the 15 local quadratic identities and the constant-rank relaxation. **Later correction/strengthening:** the bound 10 in this historical note can be replaced by 3. Take X = e₀e₀ᵀ + uvᵀ + vuᵀ, with u and v carrying E₁₁ and E₂₂ respectively at each variable and zero in coordinate 0. The determinants linearise to 1 and every cross-product and linear right-hand side vanishes. This works even for NO instances. It does not construct rank one. The calculation is also recorded in increment 01.
- [Contraction of local messages](A5-inversion-approchee-contraction.md): a restriction on a specific sum-product iteration, under the stated expansion hypothesis; not a general time lower bound.

## Reading order and claims to arbitrate

| Increment | Main contribution | Exact scope / review priority |
|---|---|---|
| [01](Kernel-R-increment-01-descente-F16.md) | F4/F16 lift, canonical rank-two decomposition, extension compatibility test, mixed rigidity | Mixed rigidity is a new paper claim for typical planted witnesses on random hosts; check the type-count gap and constants. The supplied rank-two SAT reduction reported by Nicolas is not fully included or audited. |
| [02](Kernel-R-increment-02-arrondi-affine-rang2.md) | ROUND: affine local relations in two-bit lists | Finite normalized table and proof of normalization; polynomial recovery **only within the given lists**. |
| [03](Kernel-R-increment-03-question-de-descente.md) | Existence of a useful rank-two certificate from a true witness | Nonconstructive in the public word. The missing algorithm is certificate selection, not existence. |
| [04](Kernel-R-increment-04-types-locaux-et-descente.md) | Local quadratic algebras and singular-block descent | Paper lemmas; explicit obstructions to gluing local lists and to small rank-preserving moves. |
| [05](Kernel-R-increment-05-diagonale-newton-et-cinq-directions.md) | Exact Newton linearisation at a fixed group-valued diagonal; five nilpotent directions | Support-at-most-one constraint is essential; finite checks do not prove a global rank statement. |
| [06](Kernel-R-increment-06-nullite-uniforme.md) | Uniform nullity bound over all diagonals on random hosts | Paper proof using entropy and stopping sets; large constant, typical random hosts only. Does not select a diagonal. |
| [07](Kernel-R-increment-07-frontiere-deux-directions.md) | One-axis algorithm, two-axis NP-completeness with a supplied rank-two relaxation | Fixed identity diagonal; explicit gadgets and regularisation to audit. Smaller-color nullity parameter. Not a hardness result for arbitrary algorithms beyond NP-completeness. |
| [08](Kernel-R-increment-08-reparation-et-quotient.md) | Known near-solution with one conflict, quotient of identical columns, repair of a group word with at most four violated equations | Distinguish the fixed-diagonal problem from unrestricted image membership. The latter uses the clause-presence gadgets of HOST-MAP §1.12 as a dependency. |
| [09](Kernel-R-increment-09-commutateur-conflit-unique.md) | One extra coordinate gives exactly one known conflict | Autonomous abstract NP-completeness proof, independent of the group gadgets; monotone alternating repair can fail. |
| [10](Kernel-R-increment-10-reparation-sylow.md) | Repair from a known old witness using three Sylow lifts | Exact for locally commuting repairs, or a bounded number of specified exceptions; uniform nullity paper proof on typical hosts. |
| [Review 10](arbitrage-10-isolement-holonomie.md) | Radius-three isolation, correction to the local proof, holonomy filter and syndrome weight | Given merged #56 hypotheses, typical planted old words have no valid distinct neighbor at distance ≤3. No conditional holonomy counting theorem or universal repair algorithm. |
| [11](Kernel-R-increment-11-cycles-peeling-et-copie.md) | Parallel peeling in cyclic closed regions; fixed-background NC¹ ceiling; copy and holonomy distinctions | Deterministic under the stated expansion and rigidity hypotheses. Exactly two incidence cycles cannot sustain an internal stopping set. A SAT reduction with a different background or macroscopic region remains open; no unconditional lower bound or exclusion of all copy gadgets. |
| [12](Kernel-R-increment-12-fonds-arbitraires-et-encodage.md) | Arbitrary fixed backgrounds, constant quotient of distant completions, localized NC¹ decoding | Given expansion and joint counting of merged #56: at most K exterior branches, with diameter ≤2s/3 inside each; non-uniform circuits of size O(K(s+1)). Localized randomized projections imply non-uniform NC¹ containment, not an unconditional impossibility of general randomized isolation. Uniformly finding exterior branches remains open. |
| [13](Kernel-R-increment-13-core-condensation-and-linear-rigidity.md) | Core factorisation and robust relative linear lifts | Typical known witness; finite core timeouts are unknown, not uniqueness. |
| [14](Kernel-R-increment-14-public-column-and-binary-lists.md) | Exact decoding of vector-image cosets and arbitrary binary lists | Supplied information, not a public extractor. |
| [15](Kernel-R-increment-15-projective-trajectories-and-sparse-seeds.md) | Sparse projective hints and noisy-hint decoding | Exponential search and conditional polynomial inversion. |
| [16](Kernel-R-increment-16-public-transport-and-two-track-barrier.md) | Cyclic cosets and public transport | Restricted public solver and exponential rarity of balanced alignments. |
| [17](Kernel-R-increment-17-public-moment-elimination.md) | Public moment elimination | Small exact examples, quartic gluing obstruction; high-degree compression open. |
| [18](Kernel-R-increment-18-star-quotients-and-linear-erasures.md) | Star quotient hulls and known erasure decoding | Exact completion of supplied cosets with localized erasures, no public extraction. |
| [19](Kernel-R-increment-19-dual-synchronization-and-column-extraction.md) | Dual synchronization cuts | Polynomial number of nonlinear master calls, not polynomial total time. |
| [20](Kernel-R-increment-20-involution-consensus-and-projected-nullity.md) | One-step involution consensus and projected nullity | Exact restricted affine test; independent initialization insufficient. |
| [21](Kernel-R-increment-21-paired-consensus-and-sylow-flows.md) | Paired initializer and Sylow flows | Public partial models; no guaranteed progress to consensus. |
| [22](Kernel-R-increment-22-augmentation-circuits-and-release.md) | Exact augmentation obstruction and release-and-merge | Exhaustive small counterexample and nonmonotone escape; bounded release not proved sufficient in general. |
| [23](Kernel-R-increment-23-exact-paired-counting-and-pin-exchange.md) | Exact quadratic-word counting and pin exchange | Polynomial degree-two count with fixed pins; free-valued degree-four consensus remains open. |

Additional review material: [kernel-r-sc57-mesures.md](kernel-r-sc57-mesures.md) (added in the intervening branch commit; retained unchanged).

### Two routes must remain distinct

1. **Constructive route.** For the fixed-diagonal two-color problem, find solutions to two affine systems with disjoint supports. ROUND is efficient given appropriate lists; one direction is easy; two directions with arbitrary nullity encode SAT (increment 07, subject to arbitration). Identical-column padding can be quotiented away (increment 08). The number of initial conflicts alone does not measure difficulty.
2. **Lower-bound route.** Nicolas reported a pigeonhole family forcing a particular conflict-branching solver to visit at least 2^(h−2) nodes, regardless of its choice of conflicts; reported counts for h = 2,3,4,5 are 25,183,1467,13267. The proof and solver source were not supplied in that message and are **not independently verified or included here**. Even if correct, recognizing the pigeonhole family gives a polynomial shortcut: this is not a bound for all algorithms.

The random-host results and the constructed NP-complete families have different quantifiers and geometry. In particular, bounded nullity and planted robust rigidity cannot simply be transferred to the regularised SAT gadgets. Few violations need not mean Hamming proximity to a witness on a designed host. Conversely, success only on typical random hosts would not imply P = NP.

## Reproduce the finite checks

From this directory, Python 3 is sufficient except for the quadratic identity check (NumPy); the full rank-two list table uses C++17.

```sh
python3 A5-point-propagation-check.py
python3 A5-quadratiques-F4-check.py
python3 A5-descente-F16-check.py
python3 A5-rank2-rounding-check.py   # optional preliminary table
g++ -O3 -std=c++17 A5-rank2-local-lists-check.cpp -o /tmp/a5-rank2-lists
/tmp/a5-rank2-lists
python3 A5-rank2-nilpotent-descent-check.py
python3 A5-rank2-types-check.py
python3 A5-diagonale-lift-check.py
python3 Kernel-R-increment-07-deux-directions-check.py
python3 Kernel-R-increment-08-repair-check.py
python3 Kernel-R-increment-10-repair-lifts-check.py
python3 Kernel-R-increment-14-two-list-check.py
python3 Kernel-R-increment-14-column-lists-check.py
python3 Kernel-R-increment-15-projective-seeds-check.py --out Kernel-R-increment-15-projective-seeds-results.json
python3 Kernel-R-increment-18-projective-quotient-check.py --out Kernel-R-increment-18-projective-quotient-results.json
python3 Kernel-R-increment-20-involution-consensus-check.py --out Kernel-R-increment-20-involution-consensus-results.json
```

The notes describe the finite counts and what each computation checks. These programs are not proofs of the asymptotic host properties, nor a complete verification of every gadget in the existing repository. The checks for increments 07 and 08 verify supplied certificates and constructed witnesses; they do not enumerate all witnesses of the final regularised NO instances.

The standalone reproduction files for 14, 15, 18 and 20 are included here. The other recent notes refer to reproduction bundles archived in the research conversation; those bundles have not yet been imported into this branch. The newer scripts may require NumPy. No complete replay is claimed.

## Next review tasks

- Reconcile increments 01, 02, 04 and 05 with a single matrix-lift convention; formalise the local identities and affine-list table.
- Review the mixed-rigidity and uniform-nullity first moments independently, including constants, support and conditioning on simplicity.
- Audit the fixed-diagonal two-direction reductions separately from the unrestricted four-violation reduction; test the quotient of padding variables.
- Check the radius-three corollary under #56's hypotheses, and the holonomy filter at fixed support and exception set; do not assume independence of cycle holonomies after conditioning on repairability.
- Arbitrate increment 11's parallel peeling and cycle-count arguments; distinguish free internal completions from deterministic fan-out and from open-port copy relations. Study macroscopic regions or alternative backgrounds separately, without transferring planted guarantees to worst-case reductions.
- Arbitrate increment 12's closure and quotient argument, with the fixed-background quantifiers and the joint-count radius explicit. Study uniform discovery of the exterior branches or genuinely global randomized reductions separately; isolation alone does not give a planted distribution.
- Keep the uniform certificate-selection / repair algorithm and a lower bound for **all** polynomial-time algorithms explicitly open. Do not infer either from finite experiments, NP-completeness or a lower bound on one solver.

No changes to Lean files, the main paper, or the existing status table are proposed at this checkpoint.

# Erased-bit prediction in random non-abelian group product maps

**Nicolas Breuillaud — research draft, December 2026**

## Abstract

We study the image and inversion of a local map defined by ordered triple products over a fixed finite group, with particular attention to the alternating group A₅ and random 3-uniform, 4-regular hosts. The same map combines linear-order local uniformity, exponentially small bias against quadratic one-hot tests (under the host conditions specified below), and restricted circuit lower bounds. We isolate prediction of a fixed balanced bit of an erased output as a target for unrestricted circuit lower bounds. Under an explicit quasi-collision bound, exact image membership gives a predictor with exponentially small error. A finite conjugation code gives a complementary local decoding mechanism. Solvable groups provide controls: polynomial-time image recognition can coexist with lower bounds against constant-depth modular circuits. We distinguish deterministic lemmas, probabilistic host estimates proved in the accompanying working notes, and formalised components. No unrestricted superpolynomial circuit lower bound is claimed.

## 1. Model and questions

Let G be a fixed finite group of order N. A host H has n variables and m=4n/3 ordered triples of distinct variables, each variable occurring four times. The random ensemble is the regular configuration model conditioned on simplicity, with ordered slots. Define

$$F_H(z)_j=z_{a_j}z_{b_j}z_{c_j},\qquad z\in G^n.$$

Write Y=F_H(Z) for uniform Z, and encode each output by N one-hot bits. Image recognition asks whether a given y belongs to the range. Inversion asks for any preimage; planted recovery asks for Z itself. These are distinct tasks unless uniqueness holds. Erased-bit prediction receives j and Y with coordinate j removed, and predicts b(Y_j) for a fixed balanced b when N is even. Circuit size is non-uniform; H is fixed in each instance family. All asymptotics concern admissible n tending to infinity.

The general language of pairs (H,y) is in NP: a list of group labels is a polynomial-size certificate, and every triple product can be checked in constant time for fixed G. This observation does not establish hardness on random hosts.

## 2. Local uniformity

Call a nonempty constraint set peelable if it has a variable occurring exactly once in the set. Suppose every nonempty subset of at most k constraints has such a variable. Then Y is k-wise uniform.

**Proof.** Induct on the number of specified constraints. Remove a constraint with a private variable. Conditional on all other variables, the private uniform label makes its product uniform, because multiplication on either side by fixed elements is a bijection. The remaining constraints do not depend on that label. Induction gives probability N^{-t} for any t prescribed outputs. ∎

The random-host estimate in HOST-MAP §2.2 gives k ≥ n/3600 with probability tending to one. The counting argument bounds the expected number of nonpeelable sets of t constraints by [29.84 sqrt(t/n)]^t in the configuration model; conditioning on simplicity costs a constant factor. The detailed small-t exclusions and conditioning are in that source.

Consequently any balanced erased bit remains unbiased given fewer than k other outputs. This is a statistical statement about bounded observations, not a lower bound against unrestricted circuits. Applying bounded-independence fooling of AC⁰ to a circuit that verifies a proposed preimage gives the inversion bound of HOST-MAP §2.3. The verification accepts at most N^{n-m} of uniform output strings. This argument is classical in substance.

## 3. Quadratic tests

For prime p, let Q be a polynomial of degree at most two over F_p in the one-hot coordinates, and let U be uniform in G^m. The working-note Proposition 3.2‴D establishes, for bounded-degree simple hosts satisfying its peelability and exceptional-block hypotheses, and Hom(G,Z_p)=0,

$$|E\exp(2\pi iQ(Y)/p)-E\exp(2\pi iQ(U)/p)|\leq \exp(-\Omega(k)).$$

Here constants depend on G,p and the degree bound. More precisely, the proposition assumes k≤k_H and (D+1)|B*_H|≤k/2, where D=3(Δ−1)(2Δ−1), Δ is the maximum variable degree, and B*_H is the exceptional constraint set defined in HOST-MAP §3.2‴. Its proof splits according to spread cut rank. Large rank yields cancellation on independent variable blocks; small rank yields a bounded-interaction remainder plus a bounded number of products of linear forms. The characteristic-two argument uses phases over Z/4. The full proof and constants are in that section; the local algebraic components are formalised in AffineLocal, DegreeTwoLocal, MatchingLocal and BergeLocal. The complete probabilistic theorem is not claimed as a Lean theorem here.

A₅ is perfect, so the homomorphism condition holds for every prime. In particular, if the phase bound is η, any quadratic predictor P over F₂ of a balanced erased bit has success at most 1/2+η/2: multiply its phase by the linear one-hot phase of the missing bit, and use independence under U. This applies to the planted distribution, not just to worst-case inputs.

## 4. Exact recognition and modular circuits

The deterministic projection in ImageRung.lean starts with the incidence code C=Im M over F_q and a coordinate j. Suppose e_j is outside C and there are vectors a_i in e_j+C with pairwise disjoint supports. For binary x, the sum of x_i a_i belongs to C exactly when the Hamming weight of x is divisible by q. Disjoint supports make the one-hot representation a literal projection.

For an embedding of the cyclic group of prime order q in G, the same positive instances lie in Im F_H. To exclude negative instances, the source imposes a coset-rigidity count: for every nonzero b in F_q, fewer than |C|/2^L elements c of C give an image point after shifting by b e_j, where L is the number of representatives. A union bound fixes a common shift avoiding all negative inputs. This gives a projection of MOD_q into image recognition.

A ternary incidence tree supplies L=3·2^d disjoint representatives at depth d+1. The formal theorem rung_AC0p_tree assumes the tree, rigidity, and the classical Smolensky bound. HOST-MAP §3.3″ supplies the random-host estimates on paper, including the coset-rigidity step; for A₅ one chooses q in {3,5} different from p. Its stated conclusion is a stretched-exponential size lower bound at every fixed depth for each fixed prime p. The exact exponent and depth convention are given there. This is not a separation from ACC⁰ or NC¹.

The word-program construction in HOST-MAP §3.3‴ additionally gives NC¹-hardness under non-uniform projections using Barrington's theorem. Its uniform rigidity estimate and word gadgets are paper results, not consequences of the modular projection alone.

## 5. Erasure, rigidity and a fixed bit

For a fixed host define

$$\delta_H=\Pr_Z[\exists z'\ne Z:\ d_H(F_H(z'),F_H(Z))\leq1],$$

where d_H here denotes output Hamming distance. The working-note Proposition P (§1.13) asserts δ_H≤exp(−cn) on a set of hosts of probability tending to one for A₅. Its pair-rigidity argument was completed during internal review and is not independently re-reviewed. We retain δ_H explicitly in all deductions; the following reduction does not require the probabilistic estimate to be assumed silently.

**Proposition (decision to prediction).** For every fixed host and balanced b:G→{0,1}, an exact image recogniser of size s gives an erased-bit predictor of size O(Ns+poly(n)) with error at most δ_H, for every fixed erased coordinate and also for a uniform coordinate.

**Proof.** Try every completion g with b(g)=1 and OR the recogniser outputs. If the true bit is one, its completion is accepted. If the true bit is zero and the predictor accepts, an accepted completion differs from the true output at exactly one coordinate. Its preimage is necessarily distinct from Z. Thus every error lies in the event defining δ_H. The number of completions is N/2; selecting and replacing the erased coordinate costs polynomial overhead. ∎

For A₅ use the following table, indexed by even permutations of 01234 in lexicographic order:

```
010111011111000101100111000010011010010011101011011100001000
```

It has 30 ones. The working notes report that the words W_{y,s}(h)=b(y s^{-1}hs), indexed by h in A₅, have minimum pairwise Hamming distance 18 for each y, also for the opposite multiplication convention. This finite computation is separately reproducible by enumeration; it is not asserted to be formalised.

**Local decoding.** Suppose v occurs first in three constraints and last in one, j. Replace z_v by h z_v. The three known outputs become h y_i, while the erased output becomes y_j z_v^{-1}h z_v. Each modified witness is uniform for fixed h. Querying the bit predictor for all 60 h gives a noisy conjugation word. At most eight wrong bits permit unique nearest-word decoding of z_v. The reverse orientation uses right multiplication. This proves a local decoding statement, not by itself a global inverter.

The global reduction in HOST-MAP §1.13 uses density evolution, bounded-round propagation and Viderman-style repair. We refer to the repaired version there, rather than the earlier majority-repair argument, which the notes explicitly reject. Its probabilistic and algorithmic components require separate verification.

## 6. Solvable controls

The abelian case is a linear system over the group; for G=Z_q with q prime, Gaussian elimination recognises the image and recovers a preimage. This already shows that local uniformity and hardness against some modular circuit classes do not imply general circuit hardness.

For S₃ and D₅ the notes (§1.11) use a normal cyclic subgroup and a quotient of order two. First solve the quotient system. Given a quotient labelling, multiplication in the semidirect product gives linear equations for the cyclic coordinates, with coefficients determined by the quotient. On hosts with full binary incidence rank there is at most one quotient labelling. Thus image recognition is polynomial-time on these hosts. The rank estimate is on paper; DihedralTwin.lean formalises the layer linearisation. A₄ is another control treated in the notes. These comparisons motivate perfectness but do not prove that perfectness implies computational hardness.

## 7. The unrestricted target

Suppose there is a family of hosts with δ_H≤exp(−cn) for a fixed c>0. If for every constant a there are infinitely many sizes at which every predictor of size n^a has error at least exp(−sqrt(n)), then the general image language is outside P/poly.

Indeed a polynomial-size recogniser for the general language can have H hardwired, and Section 5 produces polynomial-size predictors with error at most exp(−cn), contradicting the assumed lower bound for sufficiently large n. Since the general language is in NP, this would imply NP ⊄ P/poly.

The hypothesis is open. The reduction is a sufficient target, not a proof of it. Restricted circuit bounds, proof-complexity bounds, and exact recognition lower bounds must not be conflated. The solvable controls show why a proof based only on local uniformity or modular projections cannot establish the unrestricted target.

## 8. Formalisation and scope

The repository contains Lean developments for the group map (HostMap), image transfer (ImageBridge), local algebraic lemmas (AffineLocal, DegreeTwoLocal, MatchingLocal, BergeLocal), slice degree (SliceDegree), modular projections (ImageRung), and inversion transfer (InversionRung). ImageRung explicitly assumes the classical circuit bound and host properties. The random-host estimates and full quadratic assembly are paper arguments. The repository's README also reports additional erased-bit threshold and resolution bounds; they are not included as main theorems in this draft pending inspection of their exact proof sources and hypotheses.

Reproduce the project build using the instructions in learning-manufacture/lean and Audit.lean. This editorial revision has not independently rebuilt Lean. The accompanying notes' internal review labels do not imply external peer-reviewed publication.

The learning-system motivation and analog model are preserved in [the archived manuscript](archive/PAPER-learning-systems.md). The last-negation and invariant-complexity route is a separate research direction, documented in learning-manufacture/last-gate/README.md.

## 9. Related work and references

Goldreich's random local functions are the natural antecedent. The present map uses a fixed finite-group alphabet and a regular host; its search-to-decision question concerns exact image membership on the same host, not generic distinguishing from uniform. In particular, Tan and Vasudevan's recent search-to-decision reduction for random local functions is relevant prior work, but has a different distinguishing task and output-length tradeoff. No priority claim is made without a fuller literature review.

- O. Goldreich, Candidate one-way functions based on expander graphs, ECCC TR00-090 (2000).
- B. Applebaum and S. Lovett, Algebraic attacks against random local functions and their countermeasures, DOI: 10.1137/16M1085942.
- K. Z. Tan and P. N. Vasudevan, Improved search-to-decision reduction for random local functions, ECCC TR25-139, revision 1 (2026), https://eccc.weizmann.ac.il/report/2025/139/.
- A. Razborov and R. Smolensky, classical polynomial approximation and modular circuit lower bounds (1987); precise uses and references in HOST-MAP §3.3″.
- D. Barrington, bounded-width branching programs and NC¹; used in HOST-MAP §3.3‴.
- Primary technical companion: [HOST-MAP.md](learning-manufacture/last-gate/HOST-MAP.md), §§1.11–1.13, 2.1–2.3, 3.2‴, 3.3″–3.3‴. This draft is a synthesis of those arguments; it is not yet a self-contained submission. Full proofs, constants and complete bibliographic entries must be incorporated before submission.

## Acknowledgements

Nicolas Breuillaud directs the research with assistance from Claude (Anthropic) on models, code, proofs and documentation, and ChatGPT (OpenAI) on manuscript restructuring and editorial review.

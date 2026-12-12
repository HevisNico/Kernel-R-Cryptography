# Kernel R · Witness search, hidden identity prediction and parity repair

**Research notes for review · 12 December 2026**

How much computation does it take to recover one bit of a hidden word when the circuit already knows the public host? The latest [parity argument](parity-repair.md) gives a linear lower bound on the number of intermediate AND gates for **exact** recovery. The [prediction reduction](section-7.md) asks what a uniform algorithm can do with a short list of weak predictions. The two questions impose different error guarantees.

These are paper arguments and finite checks for review. Unrestricted polynomial-time prediction and the existence of parity certificates for every polynomial-size computation remain open. No separation of complexity classes follows here.

## From weak prediction to exact recovery

For a fixed hidden position, the target bit records whether its letter is the identity of $A_5$. Production cost counts each AND feeding a later AND once. XOR, fan-out and the terminal quadratic readout are free. The first three manuscripts below develop the prediction bounds. The last two study the cost of computing and sharing intermediate values.

| Manuscript | Main point | Further arguments under review |
|---|---|---|
| [A shortcut in Section 7](section-7.md) | A polynomial list with a constant correlation guarantee suffices for inversion when one algorithm works for every eligible word on typical hosts. | [Shared samples and reconstruction](proofs/prediction.md) |
| [Global prediction](global-prediction.md) | Per-sign bounds for adaptive modular sums, exact counts and threshold queries. The cyclic group gives a control on the same host. | [Answer domains and covariance](proofs/prediction.md) |
| [Quadratic certificates](quadratic-certificates.md) | Comparison with independent public rows gives a worst-case certificate length bound and limits affine guesses for internal values. | [A separate extraction scale of order $n^{4/7}$](proofs/quadratic-certificates.md) |
| [State production](state-production.md) | A quadratic decoder characterizes production cost. On a fixed class a shared producer can be optimal, and the label cost differs from full recovery by at most $m$ gates. | [Linear outputs, unions of classes and the fair-prior $7/8$ bound](proofs/state-production.md) |
| [Parity repair](parity-repair.md) | A collision outside the promise yields an eligible parity witness, a deterministic bound for exact recovery and an adaptive preprocessing tradeoff. | [Disjoint certificates, residual costs and lists fixed in advance](proofs/parity-repair.md) |

Each manuscript defines its own label. The residual label in Section 7, the cubic construction in State production and the two parity classes use different functions of the public rows. In particular, the fair-prior approximation guarantee belongs to the cubic construction.

For the shortest route to the exact result, read §§1–3 of [Parity repair](parity-repair.md). With $a=\lceil n/120\rceil$ and $k=\lceil n/54000\rceil$, the proposed bound for all sufficiently large $n$ and every host of ordered nine-letter products is

$$
\Pi(f)\ge\left\lceil\frac{n-a-2k+1}{9}\right\rceil-2.
$$

Sections 4–5 explain how one gate can eliminate all witnesses on either fixed class while a certificate survives on the full promise. The [additional counting argument](proofs/parity-repair.md) shows that even exponentially many disjoint certificates can disappear together. Section 6 allows adaptive raw reads before the circuit starts. The exact bounds use interpolation directly. Only the optional comparison of the two classes uses the earlier distributional estimate.

## Earlier work on the nine-letter host

For $100n^2$ independent ordered rows of nine distinct indices, each public value is a product of hidden $A_5$ letters. In [Choosing the initial letters](choosing-initial-letters.md), the schedule uses the row indices alone. Rows with seven known and two unknown letters give edges of a graph. Guessing one letter per selected component allows recovery along its spanning tree. A fresh scan completes the word, and all products are checked.

| When the seed positions are chosen | Proposed order of the number of seed letters |
|---|---:|
| A prescribed set independent of the host draw | $\Theta(n^{6/7})$ |
| After seeing the host indices | $\Theta(n^{6/7}/\log n)$ |

The upper bounds use single-row propagation. The lower bounds allow any deduction of a single letter from the known letters and at most $c n^{5/7}$ raw rows per step, for sufficiently small absolute $c$. These are paper arguments on a typical host. The improved enumeration gives time $60^{O(n^{6/7}/\log n)}\operatorname{poly}(n)$ on every valid input there. A bound on the number of seeds does **not** bound the running time of an unrestricted solver from below.

[Checking the last implication](last-implication.md) explains the problem with extending local lower bounds. A class of hidden words can have the same local laws as the uniform cube and still admit uniform polynomial-time inversion. The class has vanishing mass. On the full cube, finding a polynomial list guaranteed to contain the residual label would suffice for polynomial-time recovery on the eligible promise. Whether such a procedure exists is open.

## Keep the observation models separate

| Manuscript | What the decoder receives | Result under review |
|---|---|---|
| [What row order costs a binary inverter](swap-price.md) | Rounded block sums from independent rows and tables, with one fair order bit per row | Bounds on description bits and native gates for decision, search and equality at two input indices. Once the signs are public the description argument has reached its limit. |
| [One fixed bit](one-fixed-bit.md) §§1–7 | An explicitly designed system of balanced tables and repeated product rows | A verifier encoded into one ratio bit under global separation. Variable descriptions lead to the zero-or-one-solution SAT promise. The universal claim about efficiently generated separating families is equivalent to P = UP. |
| [One fixed bit](one-fixed-bit.md) §8 | The independent swap experiment with a separate circuit for each ordered pair | Conditional on the swap estimates, a positive density of pairs need large circuits. A prescribed pair gets a constant-probability guarantee. |
| [Checking the last implication](last-implication.md) and [Choosing the initial letters](choosing-initial-letters.md) | All raw products on the iid nine-letter host | An obstruction to extending local reasoning, and a search upper bound with a matching seed count in the specified deduction model. |

The constructed verifier does not give a hardness reduction to a typical iid host. Conversely, an information bound on a list prepared before the swaps leaves open computation with known order.

## Background and proof dependencies

The [repository host map](../../HOST-MAP.md) is the reference for results already incorporated on the main branch. The following notes collect the subsequent paper arguments and their controls.

| Note | Role in the argument |
|---|---|
| [01 · M2 calibration](notes/01-m2-calibration.md) | Sample a separating core, search with extension queries, verify the full word. |
| [02 · Algebraic immunity and transport](notes/02-algebraic-immunity-and-transport.md) | Separate low-degree functions on a product fiber and locate a nonlocal return. |
| [03 · Restricted circuit bounds](notes/03-restricted-circuit-lower-bounds.md) | Identify where read restrictions or the cost of communication enter. |
| [04 · Completion and four gates](notes/04-completion-and-four-gate-threshold.md) | Account for shared predictions and state the extra private-region hypothesis. |
| [05 · Isolating witness search](notes/05-isolating-witness-search.md) | Compare minimum completion costs with and without a compatible witness. |
| [06 · Order-sensitive counting](notes/06-order-sensitive-counting.md) | Control probes conditional on success and compare $A_5$ with $C_{60}$. |
| [07 · Compressed oracle calls](notes/07-eliminating-compressed-oracle-calls.md) | Simulate narrow questions to the same host, including on rejected inputs. |
| [08 · Local extraction](notes/08-obstruction-to-local-extraction.md) | Hide inversion from short fixed lists of wire observations using rounded sums. |
| [09 · Research status](notes/09-research-status-and-next-steps.md) | Record sufficient targets, counterexamples and the proposed time–space direction. |
| [Additional proof details](notes/proof-details.md) | Expand the closure, dependence, counting and joint approximation arguments. |

## Increments 24–32 and overlap with earlier work

[PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57) tracks the earlier rank-two manuscripts. [PR #59](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/59) incorporated selected results into HOST-MAP and Lean. The links below preserve the manuscript-level derivations, experiments and caveats. Where the sources overlap, use the reviewed repository statement for its exact scope.

| Increment | Material in this collection | Earlier coverage |
|---|---|---|
| [24](increments/Kernel-R-increment-24-symbolic-boundaries-and-free-consensus.md) | Symbolic paired counts and free-valued consensus | Continues the paired model of #57. |
| [25](increments/Kernel-R-increment-25-one-sample-verification-magnification.md) | Sample magnification and verification experiments | #59, §1.12 and [OneSample](../../../lean/OneSample.lean) for selected lemmas. |
| [26](increments/Kernel-R-increment-26-circuit-counting-and-chunk-threshold.md) | Circuit counting, calibration, two-chunk decoder | #59, §1.12 and [ChunkThreshold](../../../lean/ChunkThreshold.lean). |
| [27](increments/Kernel-R-increment-27-derived-word-and-masked-verification.md) | Solvable controls and masking | #59, §1.12 and [DerivedWord](../../../lean/DerivedWord.lean). |
| [28](increments/Kernel-R-increment-28-linear-core-and-puncture.md) | Linear core, punctures and star reading | Additional manuscript and checks. |
| [29](increments/Kernel-R-increment-29-degree-four-annihilators-and-claw.md) | Degree four, exceptional cycles and the claw | #59, §3.2⁗ and [DegreeFourLocal](../../../lean/DegreeFourLocal.lean). The exact result uses $\operatorname{Hom}(G,K^+)=0$. Perfectness is sufficient but unnecessary. |
| [30](increments/Kernel-R-increment-30-high-stretch-immunity-and-easy-core-control.md) | High-stretch immunity and an easy decoding core | Additional manuscript and checks. |
| [31](increments/Kernel-R-increment-31-robust-transport-and-conditional-wires.md) | Robust transport and conditional approximations | Uses the hypotheses of Note 02. |
| [32](increments/Kernel-R-increment-32-exact-swap-norms-and-random-chain-contraction.md) | Exact swap norms and chain contraction | Local operator argument for Note 03. |

## Verification

Run the [finite checks](checks/README.md) from this directory with Python and NumPy.

~~~sh
python3 checks/run.py
~~~

The [source map](SOURCES.md) identifies the original sections, translations, missing companion programs and independent replacements. Twenty-one programs and seven regenerated JSON comparisons exercise finite claims. The notes have no new Lean certification. In particular, the host probabilities, asymptotic lower bounds, complexity reductions and uniformity arguments require mathematical review.

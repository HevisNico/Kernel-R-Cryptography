# Kernel R · Witness search and the cost of row order

**Research notes for review · 12 December 2026**

How much work remains when a circuit knows the host and has to recover something about a hidden word? These notes follow that question from the M2 verifier to a single bit, then test the inference from local prediction to general computation. They give no separation of P from NP or of NP from P/poly.

## Start with the nine-letter host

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

The [source map](SOURCES.md) identifies the original sections, translations, missing companion programs and independent replacements. Seventeen programs and seven regenerated JSON comparisons exercise finite claims. The notes have no new Lean certification. In particular, the host probabilities, asymptotic lower bounds, complexity reductions and uniformity arguments require mathematical review.

# Tree-like Res(⊕) lower bounds for Goldreich-learner non-forgeability

Five modules in `learning-manufacture/lean/`: `TreeResLin`, `TreeResLinBound`, `TreeResLinBarrier`, `TreeResLinMain` and `TreeResLinScaffold`. They are in `lakefile.toml` and in `Audit.lean`'s `auditedModules`. `lake build` passes with `warningAsError`, with no `sorry`, and the axiom audit admits only `propext`, `Classical.choice` and `Quot.sound`.

## Verdict

* **For `xorAnd` itself, the bound is not proved.** It is recorded as the named Prop `XorAndTreeResLinHard` in
  `TreeResLinScaffold.lean`. Two facts are proved:
  1. **`xorAnd` genuinely fails the property the proof needs** (`xorAnd_not_forcing`, `not_forcing3_xorAnd`). No
     set of 3 positions, with any pattern on it, fixes the output: every 3-set either misses a linear position,
     or it is {0,1,2} and leaves x₃x₄ free.
  2. **Barrier: private linear-position bits alone cannot give any tree-like Res(⊕) bound.** Take the parity
     predicate `xor5 = x₀⊕…⊕x₄`. Under the *same* linear-position expansion hypotheses, every resolution
     refutation has linear width and size `exp((s/12)²/(2n))` (`xor5_width_lower_bound`, `xor5_resolution_size`).
     Yet *every* unsatisfiable `xor5` instance has a PDT refutation of its canonical CNF with exactly `32m+1`
     leaves, which is Gaussian elimination run as a parity decision tree (`xor5_pdt_refutation`). By
     `PDT.Refutes.toTRes`, this is also a tree-like Res(⊕) refutation of the same size. So a proof for `xorAnd`
     must use the x₃x₄ term.
* **Minimal predicate change that restores the bound:** require **3-forcing** (`Forcing3`): any 3 positions can
  be set so that they force either output bit.
  * The threshold predicate **`maj5 = [x₀+…+x₄ ≥ 3]`** is 3-forcing (`forcing3_maj5`). It is a pure
    threshold-type readout.
  * Among symmetric predicates it is the only one, up to negation. Forcing both outputs needs a 000-window and a
    111-window of length 3 in the weight profile f(0..5), which forces f = 000111. This uniqueness argument is a
    paper remark only, not formalised.
  * Price of the change: maj5 is not resilient, since it correlates with each input, unlike xorAnd. This matters
    for cryptographic use, but not for this proof-complexity bound.
  * For maj5, and for every 3-forcing predicate, the full statement is proved.

## Statements (Lean)

**Model (`TreeResLin.lean`)**
* `lin c x = ∑ c_v x_v` over GF(2).
* `LinClause`: a disjunction of affine equations.
* `TRes Ax D`: tree-like Res(⊕). Its rules are axioms, resolution on an affine form
  `D∨(c=0), E∨(c=1) ⊢ D∨E`, and semantic weakening.
* `PDT`: parity decision trees.
* `PDT.Refutes Ax t`: t solves the false-clause search problem for Ax.
* Soundness: `TRes.sound`, `PDT.refutes_sound`.
* The two models are equivalent with equal size:
  * `TRes.toPDT`, `toPDT_size`, `toPDT_refutes` (tree-like Res(⊕) to PDT);
  * `PDT.toTRes`, `PDT.Refutes.toTRes` (PDT to tree-like Res(⊕), same number of leaves).
* **`pdt_delayer`** (Prover–Delayer). Fix a Delayer invariant. Suppose that below K points no leaf label is
  forced on the region, and that every query is answered either forced (score kept) or free (two successor
  states, score +1). Then every valid PDT has at least `2^(K − score)` leaves.

**Delayer argument (`TreeResLinBound.lean`)**
* **`pdt_lower_bound`.** Assume:
  * `Forcing3 P`;
  * `Expands S s`, the existing `HardHalfExpansion` notion: every T with 1 ≤ |T| ≤ s has 4|N(T)| > 15|T|;
  * `4K ≤ 3s`.

  Then for every target y, every clause set whose clauses each follow from one output constraint, and every PDT
  refutation t: `2^K ≤ t.size`.
* **The Delayer.** Its state has:
  * a linear system in reduced echelon form (pivots X);
  * fixed variables O with their values;
  * closed outputs J.

  It keeps these invariants:
  * closed outputs are satisfied by the fixed values alone;
  * `N(J) ⊆ X ∪ O` and `|O| ≤ 3|J|`;
  * **Hall slack:** every set B of open outputs has `|N(B) \ (X∪O)| ≥ 3|B|+1`.
* **A query.**
  * The Delayer reduces the query modulo the system (`Inv.step`). If nothing free remains, the answer is forced.
  * Otherwise a free variable of the reduced form becomes a new pivot, and the Prover gets to choose its value.
    That costs the Delayer one point.
  * Hall slack is then restored by `closure_step`. It closes a maximal tight set T*. Mathlib's Hall theorem gives
    each output of T* three private free inputs, which are fixed to a forcing pattern.
* **Counting.** Expansion with `N(J) ⊆ X∪O` gives `|J| < 4|X|/3` (`Inv.J_small`). Hence no leaf is reachable
  before `3s/4` points (`Inv.noleaf`).

**Combination (`TreeResLinMain.lean`)**, in the same format as `hardness_exp_linear`
* `HardCertLin P S c`: every PDT, or tree-like Res(⊕) proof (`HardCertLin.tres`), certifying non-forgeability
  has at least `2^c` leaves.
* `treeResLin_of_random_wiring`. Assume 3-forcing P, `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 5`, `64K⁴s ≤ n` and `4K' ≤ 3s`.
  Then the number of wirings without `HardCertLin P S K'` is at most `(128K⁴/n)·#wirings`.
* **`treeResLin_exp_linear`** / **`treeResLin_exp_linear_maj5`.** For `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 5`: all but a
  `128K⁴/n` fraction of the `(n)₅^m` wirings satisfy
  > every tree-like Res(⊕) certificate of non-forgeability has size `≥ 2^⌊n/(2M)⌋`.

  Here `K = 4e⁵Δ` and `M = ⌈64K⁴⌉`. The exceptional fraction tends to 0 (`exceptional_fraction_tendsto`).
* Non-vacuity:
  * `canonCNF_pdt_complete`: an unsatisfiable instance (by `key_iff_sat`, one with no lived key) has a PDT
    refutation of size `2^n`;
  * `card_sat_targets_le`: at most `2^n` of the `2^m` targets are satisfiable.

## Constants

* The structural bound is strong: `2^⌊3s/4⌋` for any wiring with `Expands S s`.
* All the loss is in the first-moment range `s = ⌊n/M⌋`. Here `M = ⌈64(4e⁵Δ)⁴⌉ ≈ 7.95·10¹²Δ⁴`, so the exponent
  is about `n/(1.6·10¹³Δ⁴)`. The exceptional fraction is about `1.6·10¹³Δ⁴/n`.
* The hypotheses are weaker than those of the resolution headline: `n ≥ 5`, against `n ≥ 720M`.
* Sanity check: these constants are far below the measured guess-and-determine rate for xorAnd,
  α ≈ 0.089–0.159. That rate does not apply to maj5, so the check is only a consistency check.

## What remains

1. **`XorAndTreeResLinHard`** (scaffold Prop).
   * **What is missing.** A Delayer whose consistency lemma uses the quadratic term. A parity query such as
     `Σ_{j∈B} ℓ_j`, the sum of the linear parts of a large set B, couples B with rank 1. Satisfying B
     afterwards needs the products x_d x_e of B. Linear-bit flips cannot do it (the xor5 barrier), and closing B
     costs |B| per point.
   * **What a proof needs.** A Hall-type lemma for affine subspaces against products of "bent" 2-variable blocks,
     together with degree and star control of the pair graph {d_j, e_j}. A single query x_v linearizes every
     output that has v in an AND position.
   * **Measured ceiling.** α ≈ 0.09 at Δ = 3.
2. **Regular / DAG-like Res(⊕)** for the 3-forcing predicate. This is the natural next system:
   * Efremenko–Garlík–Itsykson-style lifting and "safe" linear systems, and Alekseev–Itsykson games;
   * the Hall-slack invariant above is the natural candidate for the "safe" condition.

   The tree-like argument does not transfer directly, because DAG-like proofs reuse lines.
3. **Sharper constants.** The first-moment range s (`card_not_expands_le`) is the bottleneck. A direct first
   moment for "Hall slack 3|B|+1", which is weaker than 15/4 expansion, would improve M considerably.

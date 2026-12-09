# ArrowPair.lean: the arrow-of-time pair, decision trees and the separator dictionary

Build: `lake build ArrowPair` in this folder (Lean v4.35.0, Mathlib v4.35.0,
`warningAsError = true`). `ArrowPair` is added to `lakefile.toml` (lib + default target) and to
`Audit.lean` (import + `auditedModules`). The build has no `sorry`, and the full `lake build`
audit reports "8578 declarations checked; only propext, Classical.choice, Quot.sound".

The route this file serves is described in `../../last-gate/README.md`: the last NOT gate below
Fischer's bound pays for an inductive invariant, and the natural learner defines the pair that such
an invariant must separate.

## Setting

The model is the one of `Plurality.lean` (namespace `M2`): ports form a finite type `α`, lessons
are `Finset α`, a curriculum `c` is a `List (Finset α)`, and a packing is `P <+~ c` with pairwise
disjoint lessons and union `bigU P`.

New definitions:

- `arrowA c`: the packing unions, i.e. the states a lived past can produce
  (`w ∈ arrowA c ↔ ∃ P, ExactCover c w P`).
- `arrowB c`: their complements, i.e. the states from which the learner can still reach the full
  state.
- `DTree α`: decision trees on states. `node p t₀ t₁` queries port `p` and goes to `t₁` if `p ∈ w`.
  It comes with `eval`, `depth`, and `path` (the ports queried along the path of `w`).
- `Separates T c`: `T` is true on `arrowA c` and false on `arrowB c`.
- `Covered c S`: some packing union contains `S`. `kappaOne c` (κ₁) is the least size of an
  uncovered port set.

## Proved in Lean

| statement | Lean | hypotheses |
|---|---|---|
| the pair meets iff some packing covers every port | `arrow_inter_nonempty_iff`, `arrow_disjoint_iff` | none |
| two states agreeing on a path's queries get the same value | `DTree.eval_eq_of_agree` | none |
| a separating tree queries, on the full state, ≤ depth ports lying in no packing union | `exists_uncovered_of_separates` | none |
| depth ≥ κ₁; if every ≤ k ports are covered, depth > k | `kappaOne_le_depth`, `depth_gt_of_covered` | none |
| a port in no lesson is a depth-1 separator | `separates_of_free_port` | none |
| a weighting summing to 0 on every lesson is 0 on A and equal to its total on B | `linear_on_arrowA`, `linear_on_arrowB`, `linear_separates` | any commutative monoid |
| such a weighting with nonzero total excludes an exact cover | `no_exactCover_of_linear` | any commutative monoid |
| double counting: the cover equations force total 0 | `sum_eq_zero_of_cover_eq` | commutative ring |
| Fredholm: the cover equations are solvable iff no certificate exists | `exists_linear_of_no_cover_eq`, `cover_eq_solvable_iff` | field |
| weights with every packing union ≤ M and total > 2M give a threshold separator | `threshold_separates` | ordered field |

Two examples are checked `by decide`:
- the triangle on 3 ports has no exact cover, with an all-ones `ZMod 2` certificate;
- a free port separates.

## Proof routes

- **Meeting ⇔ exact cover.** Take packings P (union w) and Q (union univ ∖ w). Drop from Q the
  lessons that also occur in P: such a lesson lies in both w and univ ∖ w, so it is empty. The rest
  of Q shares no lesson with P, so `P ++ Q'` is still a sub-multiset of `c`
  (`subperm_append_of_disjoint`, by counting, with no distinctness hypothesis). It is a packing
  with union univ.
- **All-ones Delayer.** The full state lies in `arrowB c` (complement of the empty packing union),
  so its leaf is `false`. If the ports S queried on its path lie in some `bigU P`, then
  `bigU P ∈ arrowA c` answers 1 on all of S, follows the same path, and must reach a `true` leaf.
- **Fredholm.** If the cover equations have no solution, the all-ones vector is outside the span of
  the lesson indicators. Mathlib's `Submodule.exists_dual_map_eq_bot_of_notMem` gives a linear form
  that kills the span but not the all-ones vector; its coefficients are the certificate.
- **Threshold.** A complement of a packing union has weight total − (weight of the union), which is
  at least total − M > M.

## What is not covered

- **The forest criterion** (a Berge-acyclic sub-curriculum giving every port of S degree ≥ 2 makes
  S coverable). It is the paper step behind depth Ω(log n) on random regular curricula. It needs a
  leaf-peeling induction on the incidence forest, estimated at several hundred lines.
- **Converses of the threshold row** (LP duality) and the F₂ fact that every linear separator has
  the certificate form.
- **Probabilistic statements.** Random regular curricula, girth, expansion and Lemma 5 are not
  formalised.
- **The Last-Gate Theorem and the gadget** (`last-gate/README.md` §2–3). They are paper proofs
  checked by brute force. Formalising them needs Fischer's inverter and Kardeş's Lemma 5.1, neither
  of which is in the repository.

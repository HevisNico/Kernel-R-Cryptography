# PeelCover.lean: small port sets of an expanding curriculum are coverable (Lemma 5)

Build: `lake build PeelCover` in this folder (Lean v4.35.0, Mathlib v4.35.0,
`warningAsError = true`). `PeelCover` is added to `lakefile.toml` (lib + default target) and to
`Audit.lean` (import + `auditedModules`). The build has no `sorry`, and the full `lake build`
audit reports "8907 declarations checked; only propext, Classical.choice, Quot.sound".

It formalises round 8 of `../../last-gate/README.md` §6, the step that was open as "Lemma 5". It
imports `ForestCover` (for `deg`) and works in the model of `ArrowPair.lean` (namespace `M2`).

## Definitions

- `Expands74 c s`: every set X of 1..s distinct lessons of `c` has 7|X| < 4|N(X)|. This is δ = 1/4,
  the repo's `Expands3` / `SwitchRadius.LessonExpanding 3`. It is restated here because
  `SwitchRadius` is not on this branch.
- `MinObstruction c G`: G is not covered, but every G − u is.
- For a family C of lessons and a port set G: `fdeg C u` (lessons through u), `meeting C G` (F,
  lessons meeting G), `meetingOne` (F₁, meeting G once), `meetingTwo` (F₂, meeting G at least
  twice), `lessonNbhd X` (N(X)).
- `PeelBlocked C G`: every F₁ lesson has a port v ∉ G lying in another lesson of C that meets G.
- `Available Z OUT L` (L ∉ OUT and L misses Z = ∪IN), `availList c Z OUT`, and
  `CoveredAvoid c Z OUT S` (S is covered by a packing of available lessons).

## Proved in Lean

| statement | Lean |
|---|---|
| peel step: a lesson through u whose other ports avoid every lesson meeting G − u extends a cover of G − u | `covered_of_peel` |
| every uncovered set contains a minimal obstruction | `exists_minObstruction` |
| in a minimal obstruction no lesson is private | `MinObstruction.exists_blocker`, `MinObstruction.peelBlocked` |
| incidences: Σ_{L∈F} \|L∩G\| = Σ_{u∈G} a(u) | `sum_card_inter_meeting` |
| outside ports: 2\|N(F)∖G\| + \|F₁\| + 2Σa ≤ 6\|F\| (lessons of size ≤ 3) | `outside_bound` |
| Key Lemma: 4\|N(F)\| + Σa + \|F₂\| ≤ 7\|F\| + 4\|G\|; with expansion, Σa + \|F₂\| < 4\|G\| | `key_lemma`, `key_lemma_expanding` |
| Lemma 5: Nodup, lessons of size ≤ 3, `Expands74 c s`, degrees in [4, Δ] on S and Δ\|S\| ≤ s ⇒ S is covered | `covered_of_expanding` (sum form: `covered_of_expanding_sum`) |
| every separating decision tree has depth > ⌊s/Δ⌋; κ₁ > ⌊s/Δ⌋ when some set is uncovered | `depth_gt_of_expanding`, `div_lt_kappaOne_of_expanding`, `div_lt_card_of_not_covered_expanding` |
| corrected Lemma 5′: the same with IN/OUT, counting available lessons | `coveredAvoid_iff`, `coveredAvoid_of_expanding`, `coveredAvoid_of_expanding'`, `coveredAvoid_of_expanding_sum` |

Remarks:
- **No gap in the paper proof.** Every step went through as written. That includes L′ ≠ L for a
  lesson meeting G once: L′ meets G − u and L does not.
- **`c.Nodup` is necessary** when degrees count lessons with multiplicity. Counterexample, checked
  `by decide`: A = {1, 3, 4} and B = {2, 3, 5}, each repeated 4 times. Ports 1 and 2 have degree 4,
  Δ|S| = 8 ≤ s = 8, but {1, 2} is not covered.
- Lessons only need size ≤ 3, which includes the 3-uniform case. In Lemma 5′ the hypothesis
  S ∩ Z = ∅ follows from a(u) ≥ 1 and is not needed.
- The forest criterion of `ForestCover.lean` is a different special case of the peel step (a leaf
  lesson). It is not re-derived here.

## What is not covered

- **The probabilistic step** is now in Lean, in `RegularRandom.lean` (notes in
  `RegularRandom.md`), for one model: the union of d independent uniform partitions of n = 3q
  ports into triples. For d ≥ 4, `depth_linear_random_regular` shows that all but a 64K⁴/n
  fraction of these curricula (K = 2e³d/3) have no repeated lesson, all degrees d, `Expands74` up
  to s = ⌊n/M⌋ (M = ⌈32K⁴⌉), and separating depth > ⌊s/d⌋; `card_not_regHyps_le` states the
  hypotheses of Lemma 5 alone. The constants are tiny (M ≈ 2.6·10⁸ at d = 4). The configuration
  model and the filtered family of README §6 are not covered: no transfer between models is
  formalised.
- **The Res width bound for d ≥ 5** that the corrected Lemma 5′ gives (README §6) is not
  formalised.

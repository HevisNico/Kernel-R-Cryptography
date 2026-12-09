# SwitchRadius.lean: every switch is large in an expanding curriculum

Build: `lake build SwitchRadius` in this folder (Lean v4.35.0, Mathlib v4.35.0,
`warningAsError = true`). `SwitchRadius` is added to `lakefile.toml` (lib + default target) and
to `Audit.lean` (import + `auditedModules`). The build has no `sorry`, and the full `lake build`
audit reports "8031 declarations checked; only propext, Classical.choice, Quot.sound".

## Setting

The model of `Plurality.lean` and `SwitchFree.lean` (namespace `M2`). New definition:

- `LessonExpanding k c s`: every sub-family `X <+~ c` with `1 ≤ |X| ≤ s` satisfies
  `(4k − 5)·|X| < 4·|bigU X|`. This is the inequality of `Statement.Expanding`, stated on lessons.

## Proved in Lean

| statement | Lean | hypotheses |
|---|---|---|
| the union of two families is the union of their unions | `bigU_append` | none |
| a packing of k-port lessons covers k ports per lesson | `card_bigU_packing` | none |
| the two sides of a switch have the same length | `switch_balanced` | k-port lessons, k ≥ 1 |
| every switch has more than s lessons | `switch_radius` | k-port lessons, k ≥ 3, `LessonExpanding k c s` |
| two exact covers differ by one of two explicit candidate switches, or are equal | `perm_of_no_switch`, `perm_or_switch` | distinct lessons |
| two exact covers of one state are equal or each has more than s/2 lessons outside the other | `perm_or_far` | distinct k-port lessons, k ≥ 3, expansion |
| the same for two lived secrets | `secret_perm_or_far` | same |
| a denial of a lived lesson misses more than s/2 lessons of the lived secret | `denial_far` | same |

## Proof route

**`switch_radius`.** Let (M₁, M₂) be a switch with r = |M₁|.
1. Both sides are packings of k-port lessons with the same union, so
   `k·|M₁| = |bigU M₁| = |bigU M₂| = k·|M₂|` and `|M₂| = r` (`switch_balanced`).
2. `X = M₁ ++ M₂` is a sub-family of the curriculum with `|X| = 2r ≥ 1` and
   `bigU X = bigU M₁`, of size `k·r`.
3. If `2r ≤ s`, expansion gives `(4k − 5)·2r < 4k·r`, that is `4k < 10`, false for `k ≥ 3`.

**`perm_or_far`.** The two candidate switches are those of `exactCover_perm_of_switchFree`:
(P₁ ∖ P₂, P₂ ∖ P₁), or (P₂ ∖ P₁, []) when P₁ ⊆ P₂. `switch_radius` and `switch_balanced` give
more than s/2 lessons on each side. The second candidate has an empty side, so its size bound
is impossible and it never occurs.

## Not formalised

Expansion of random 3-port curricula (first moment, `ε(c)·n`). The existing count
`card_not_expands_le` is for 5-port wirings.

# SwitchFree.lean: a lived past is unique iff the curriculum has no switch

Build: `lake build SwitchFree` in this folder (Lean v4.35.0, Mathlib v4.35.0,
`warningAsError = true`). `SwitchFree` is added to `lakefile.toml` (lib + default target) and to
`Audit.lean` (import + `auditedModules`). The build has no `sorry`, and the full `lake build`
audit reports "8006 declarations checked; only propext, Classical.choice, Quot.sound".

## Setting

The model is the one of `Plurality.lean` (namespace `M2`).

- Lessons are `Finset α`, and a curriculum `c` is a `List (Finset α)`.
- The greedy t = 1 law keeps a lesson iff it is disjoint from the union kept so far.
- `ValidSecret c w P`: some reordering `c' ~ c` keeps exactly `P` and ends in the public state
  `w`.
- `ExactCover c w P`: `P <+~ c`, pairwise disjoint, with union `w`.

New definitions:

- `Switch c M₁ M₂`: `M₁ ++ M₂ <+~ c`, `M₁ ≠ []`, both pairwise disjoint, and
  `bigU M₁ = bigU M₂`. Two packings drawn from the curriculum as one sub-multiset, with the same
  union. When `c` has distinct lessons, `M₁` and `M₂` share no lesson.
- `SwitchFree c`: no `M₁ M₂` is a switch.
- `Binding c`: for every `w`, any two valid secrets of `w` are permutations of each other.

## Proved in Lean

| statement | Lean | hypotheses |
|---|---|---|
| a switch gives two lived orders with one public state and two different secrets | `switch_collision` | lessons nonempty, distinct |
| without a switch, two exact covers of one state are the same family | `exactCover_perm_of_switchFree` | lessons distinct |
| switch-free ⇒ binding | `binding_of_switchFree` | lessons distinct |
| binding ⇔ switch-free | `binding_iff_switchFree` | lessons nonempty, distinct |
| the curriculum of `plurality_example` has a switch and is not binding | `switch_example` | (`decide`) |
| presence is binding: a lesson of one lived secret of `w` is in every lived secret of `w` | `mem_of_binding` | `Binding c` |
| degree-one receipt: if `p ∈ w` and `T` is the only curriculum lesson inside `w` through `p`, then `T` is in every lived secret of `w` | `mem_of_degree_one` (`mem_of_degree_one_cover` for exact covers) | none |
| absence by a zero port: a lesson with a port outside `w` is in no lived secret of `w` | `not_mem_of_port` | none |
| a denial in the counter model (t = 1, C = 1, state = one dose on `w`) is an exact cover of `w` avoiding `T` | `exactCover_of_deniable` | lessons distinct |
| without a switch, a lesson of a lived secret is not deniable | `not_deniable_of_switchFree` | lessons distinct |
| a lesson with a degree-one port inside `w` is not deniable | `not_deniable_of_degree_one` | lessons distinct |
| a covering family of 3-port lessons has at least `|w|/3` lessons | `card_le_of_cover` | none |
| for 3-port curriculum lessons inside `w` that cover `w`: `|w| = 3·|X|` ⇔ `X` is an exact cover | `card_eq_iff_exactCover` | none |

`#print axioms` on each of these gives `[propext, Classical.choice, Quot.sound]`.

## Proof routes

**`switch_collision`.** Write `c ~ M₁ ++ M₂ ++ r`. Live the orders
`c₁ = M₁ ++ (M₂ ++ r)` and `c₂ = M₂ ++ (M₁ ++ r)`.

1. `kept_of_packing` keeps all of `M₁`, and the state becomes `bigU M₁`.
2. Every lesson of `M₂` is nonempty and lies inside `bigU M₂ = bigU M₁`, so `kept_of_blocked`
   blocks all of them and the state does not move.
3. `kept_append` glues the pieces: `kept ∅ c₁ = M₁ ++ G` and `W c₁ = final (bigU M₁) r`, with
   `G = kept (bigU M₁) r` (lemma `kept_packing_blocked_append`).
4. The same holds for `c₂` with `M₂` first. Since `bigU M₂ = bigU M₁`, the run on `r` is the
   same: `kept ∅ c₂ = M₂ ++ G` and `W c₂ = W c₁`.
5. If `M₁ ++ G ~ M₂ ++ G`, cancelling `G` gives `M₁ ~ M₂`. A lesson of `M₁ ≠ []` would then lie
   in `M₂`, but `M₁ ++ M₂` is a sub-multiset of a curriculum of distinct lessons, so the two
   share no lesson.

**`exactCover_perm_of_switchFree`.** Let `P₁`, `P₂` be exact covers of `w`. Both have distinct
lessons. Put `M₁ = P₁.filter (· ∉ P₂)` and `M₂ = P₂.filter (· ∉ P₁)`.

1. `bigU M₁ ⊆ bigU M₂` (`bigU_filter_subset`). Take `x ∈ L ∈ M₁`. Some `L' ∈ P₂` covers `x`.
   If `L' ∈ P₁`, then `L` and `L'` are two lessons of the packing `P₁` through `x`, so `L = L'`
   and `L ∈ P₂`, which is false. Hence `L' ∈ M₂`. The other inclusion is symmetric.
2. `M₁ ++ M₂` has distinct lessons and lies in `c`, so it is a sub-multiset of `c`
   (`List.Nodup.subperm`).
3. If `M₁ ≠ []`, `(M₁, M₂)` is a switch. If `M₁ = []` and `M₂ ≠ []`, then `bigU M₂ = ∅` and
   `(M₂, [])` is a switch. If both are empty, `P₁` and `P₂` have the same members and are
   permutations (`List.perm_ext_iff_of_nodup`).

No nonemptiness hypothesis is needed here: an empty curriculum lesson is itself the switch
`([∅], [])`.

`binding_of_switchFree` applies this to two valid secrets (`secret_is_cover`).
`binding_iff_switchFree` combines it with `switch_collision`. `mem_of_binding` is `Perm.subset`.

**`mem_of_degree_one`.** The secret is an exact cover of `w`, so some lesson `L` of it contains
`p`. `L` is a curriculum lesson inside `w` through `p`, hence `L = T`. The hypotheses `T ∈ c`,
`T ⊆ w` and `p ∈ T` of the plan are not needed, and the statement does not need binding.

**`not_mem_of_port`.** A lesson of the secret lies inside its union `w`.

**Deniability bridge.** `D1.Deniable 1 1 c (D1.ind w) T` gives a lived past `S` of `c.erase T`
with `D1.cnt S = D1.ind w` (`D1.lived_iff`). One writer per port of `w` and none elsewhere makes
`S` an exact cover of `w` (`exactCover_of_cnt`, `pairwise_disjoint_of_cnt`). With distinct
lessons, `T ∉ c.erase T`, so the cover avoids `T` (`exactCover_of_deniable`). Switch-freeness or
a degree-one port then puts `T` into that cover, which is a contradiction.

**Inverting is decoding.** `|bigU X| ≤ Σ |L|`, with equality iff `X` is pairwise disjoint
(`card_bigU_le`, `card_bigU_eq_iff`, by induction with `card_union_le` and
`card_union_eq_card_add_card`). With 3-port lessons, `Σ |L| = 3·|X|`. If the lessons lie inside
`w` and cover it, then `bigU X = w`.

## Changes from the plan

- `binding_of_switchFree` needs no `hne`: the degenerate case `M₁ = []`, `M₂ ≠ []` is the
  switch `(M₂, [])`.
- `mem_of_degree_one` drops the hypotheses `T ∈ c`, `T ⊆ w`, `p ∈ T`, which are not used. The
  statement is stronger.
- The uniqueness step is stated once for exact covers (`exactCover_perm_of_switchFree`), because
  the deniability bridge needs it for covers that do not come with a lived order.
- `card_le_of_cover` needs neither `X <+~ c` nor `L ⊆ w`.
- The file imports `Deniability` as well as `Plurality`, for the bridge.

## What is not covered

- **Probability.** Nothing here is probabilistic. Whether a random curriculum has a switch, and
  how large the smallest one is, is in `lived-commitment/binding/` (checked) and rests on a
  first-moment estimate. Binding against a committer who chooses the order is therefore
  collision resistance, which is a computational assumption, not a theorem.
- **Uniqueness at the honest state.** `Binding` asks for uniqueness at *every* public state.
  With an honest random order, uniqueness at the lived state is what "M2 on paper" proves with
  high probability for c below c₁ ≈ 3.645 (`natural/moments/`). It is proved on paper for the
  planted model, and the map to c uses a measured density. That statement is not formalised.
- **Receipt coverage.** How many lived lessons have a degree-one port is not proved. A session
  measured about 1 − (1 − e^(−3δ))³ of lived lessons, with δ the decoys inside W per port of W.
  This figure is not in the repository.
- **Other laws.** Only the greedy t = 1, cap 1 law is covered. The bridge to `D1.Deniable` is
  stated at threshold 1 and cap 1 only.
- **Complexity.** No claim about P vs NP or about the hardness of finding a switch.

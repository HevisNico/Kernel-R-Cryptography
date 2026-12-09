# RegularRandom.lean: Lemma 5 holds on random regular curricula

Build: `lake build RegularRandom` in this folder (Lean v4.35.0, Mathlib v4.35.0,
`warningAsError = true`). `RegularRandom` is added to `lakefile.toml` (lib + default target) and
to `Audit.lean` (import + `auditedModules`). The build has no `sorry`, and the full `lake build`
audit reports "9255 declarations checked; only propext, Classical.choice, Quot.sound".

## Setting

`PeelCover.lean` proves Lemma 5 (`depth_gt_of_expanding`) for a curriculum `c` with no repeated
lesson, lessons of at most 3 ports, `Expands74 c s` and all degrees in `[4, Δ]`: every decision
tree separating the arrow-of-time pair has depth greater than `⌊s/Δ⌋`. This file proves all four
hypotheses, with `s` linear in `n`, for almost every random `d`-regular curriculum, and so states
Lemma 5 without hypotheses on the curriculum.

**Model.** The ports are `Fin (3q)`, `n = 3q`. A random `d`-regular curriculum is a tuple of `d`
permutations `σ : Fin d → Equiv.Perm (Fin (3q))`, all `(n!)^d` tuples equally likely. Layer `k`
cuts the ports into the `q` lessons `{σ k (3i), σ k (3i+1), σ k (3i+2)}`. The curriculum lists
the `dq` lessons of all layers. So it is the union of `d` independent uniform partitions of the
ports into triples. Every port lies in exactly one lesson of each layer, so every degree is
exactly `d`. This is not the configuration model: the configuration model pairs `dn` port copies
into one uniform partition into triples, and does not split them into layers. Lessons of
different layers may coincide; the exceptional set below contains every tuple with a repeated
lesson.

New definitions (namespace `M2`):

- `Layers d q := Fin d → Equiv.Perm (Fin (3 * q))`: the sample space.
- `slotPos q : Fin q × Fin 3 ≃ Fin (3 * q)`: position `3i + a`; `blockEmb q i`: the three
  positions of block `i`.
- `layerWiring σ : Wiring3 (3 * q) (d * q)`: lesson `j ↔ (k, i)` (via `finProdFinEquiv`) reads
  `σ k (3i + a)`, `a < 3`. `regCurr σ := curr (layerWiring σ)`: the curriculum.
- `permRestrict P τ : P ↪ α`: a permutation restricted to a position set.
- `layerPos T k`: the positions read in layer `k` by the lessons of `T`.
- `RegHyps σ s`: `regCurr σ` has no repeated lesson, 3-port lessons, `Expands74 (regCurr σ) s`,
  and `deg (regCurr σ) p = d` for every port `p`.
- `DepthAbove σ k`: every decision tree separating the arrow-of-time pair of `regCurr σ` has
  depth greater than `k`.
- Constants (from `SwitchRandom.lean`, with `Δ = d/3`): `K = Kc3 (d/3) = 2e³d/3`,
  `M = Mc3 (d/3) = ⌈32K⁴⌉`.

## Proved in Lean

| statement | Lean | hypotheses |
|---|---|---|
| every embedding of `P` extends to a permutation | `permRestrict_surjective` | none |
| permutations mapping `P` into `R`: `#·(n)_{|P|} = (|R|)_{|P|}·n!` | `card_perm_box_mul` | none |
| the same is at most `(|R|/n)^{|P|}·n!` | `card_perm_box_le` | none |
| every port has degree `d` | `deg_regCurr` | none |
| `(n!)^d` tuples | `card_layers` | none |
| tuples putting the lessons of `T` inside `R`: at most `(|R|/n)^{3|T|}·(n!)^d` | `card_layerWiring_boxed3_le` | none |
| first moment for any random wiring with this box bound | `card_not_expands3_le_of_box` (`SwitchRandom.lean`) | `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 1`, `32K⁴s ≤ n` |
| at most `64K⁴/n·(n!)^d` tuples fail `Expands3` | `card_not_expands3_layerWiring_le` | `d ≥ 3`, `q ≥ 1`, `32K⁴s ≤ 3q` |
| `Expands3` gives `Expands74` of the curriculum | `expands74_curr` | `Expands3 S s`, `s ≥ 2` |
| `Expands3` gives the hypotheses of Lemma 5 | `regHyps_of_expands` | `Expands3`, `s ≥ 2` |
| Lemma 5 for `d` layers: depth `> ⌊s/d⌋` | `depthAbove_of_regHyps` | `d ≥ 4`, `RegHyps σ s` |
| all but `64K⁴/n·(n!)^d` tuples satisfy `RegHyps σ ⌊n/M⌋` | `card_not_regHyps_le` | `d ≥ 4`, `3q ≥ 2M` |
| all but `64K⁴/n·(n!)^d` tuples have depth `> ⌊⌊n/M⌋/d⌋` | `depth_linear_random_regular` | `d ≥ 4`, `3q ≥ 2M` |
| the fraction `64K⁴/(3q)` tends to 0 | `exceptional_fraction_regular_tendsto` | none |

`depth_linear_random_regular` in words: let `d ≥ 4`, `K = 2e³d/3`, `M = ⌈32K⁴⌉`, `n = 3q ≥ 2M`.
For all but a `64K⁴/n` fraction of the `(n!)^d` tuples of `d` permutations of the `n` ports,
every decision tree separating the arrow-of-time pair of the `d`-regular curriculum has depth
greater than `⌊⌊n/M⌋/d⌋`.

## Proof route

**One layer (`card_perm_box_mul`).** Restriction to the position set `P` maps permutations onto
the embeddings `P ↪ α` (`permRestrict_surjective`, from `Finset.exists_equiv_extend_of_card_eq`).
Left multiplication by a permutation extending `f` maps the fibre of the identity restriction
onto the fibre of `f`, so all fibres have the same size `c`, and `n! = (n)_{|P|}·c`. The
permutations mapping `P` into `R` are the union of the fibres over the `(|R|)_{|P|}` embeddings
into `R`. Then `descFactorial_mul_pow_le` (`HardHalfExpansion.lean`) turns the identity into the
bound `(|R|/n)^{|P|}`.

**Box bound (`card_layerWiring_boxed3_le`).** The tuples putting the lessons of `T` inside `R`
form a product over the layers (`filter_layerWiring_mem_boxed3`): layer `k` must map the
`3t_k` positions `layerPos T k` into `R`. The product of the one-layer bounds is
`(|R|/n)^{Σ 3t_k}·(n!)^d`, and `Σ t_k = |T|` (`sum_card_layerPos`). This is the bound of
`card_boxed3_le` for the layered model.

**First moment.** `card_not_expands3_le_of_box` is the proof of `card_not_expands3_le` with the
uniform wiring replaced by any random wiring satisfying the box bound; `card_not_expands3_le` is
now its case `W = id`. Here `m = dq = (d/3)·n`, so `Δ = d/3 ≥ 1` for `d ≥ 3`. The union bound
over `t ≤ s`, the `C(dq, t)` lesson sets and the `C(n, ⌊7t/4⌋)` port sets is `term3_le` as is.

**Bridge.** `curr_nodup` (`SwitchRandom.lean`) gives no repeated lesson when `s ≥ 2`. For
`Expands74`, a family `X` of distinct lessons is the image of the index set
`T = {j | lesson j ∈ X}`, and lessons are injective in `j`, so `|T| = |X|` and `N(T) = N(X)`
(`expands74_curr`). The degree is `d` because port `p` lies in lesson `(k, i)` exactly when
`σ k⁻¹ p` lies in block `i` (`mem_lesson_layerWiring`, `deg_regCurr`).

**Headline.** With `s = ⌊n/M⌋`, `M·s ≤ n` gives `32K⁴s ≤ n`, and `n ≥ 2M` gives `s ≥ 2`. Then
`depth_gt_of_expanding` applies with `Δ = d`.

## Not formalised

- **Model difference.** The Lean model is the union of `d` independent uniform triple
  partitions. The configuration model, uniform random `d`-regular 3-uniform hypergraphs, and the
  filtered family of `last-gate/README.md` §6 (curricula that pass GF(2), GF(3) and half-weight)
  are other distributions; no transfer is formalised. In particular nothing here says that the
  curricula that pass every filter have linear depth, beyond the trivial bound "exceptional
  fraction divided by the probability of passing the filters".
- **Constants.** `M = ⌈32·(2e³d/3)⁴⌉`: about `2.6·10⁸` at `d = 4` and `6.4·10⁸` at `d = 5`. The
  statement applies from `n ≈ 5·10⁸` (`d = 4`), and the depth bound is about `n/(1.1·10⁹)` at
  `d = 4`. The constants are not optimised. The theorem says nothing at the measured sizes
  (`last-gate/reg.py`, `dt2.c`: exact depth about `n/2` for `n ≤ 18`).
- **Res for `d ≥ 5`.** The resolution width bound that the corrected Lemma 5′ gives is not
  formalised.

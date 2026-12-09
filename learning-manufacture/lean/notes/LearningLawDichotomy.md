# Guarded learning laws on one cell: recovering the past is in P or NP-complete

Modules: `LawReduce.lean`, `LawCapped.lean`, `LawBands.lean`, `LawPreload.lean`, `LawGadget.lean`,
`LawHub.lean` (all in `lakefile.toml` and `Audit.lean`). Build: `lake build` in this folder
(Lean v4.35.0, Mathlib v4.35.0, `warningAsError = true`); no `sorry`, no `native_decide`; the audit
admits only `propext`, `Classical.choice`, `Quot.sound`. Brute-force checks:
[`dichotomy/learning-laws/`](../../dichotomy/learning-laws/).

## The question

A cell has ports with integer states `g_p ∈ {0..C}`. A curriculum is a multiset of lessons (sets
of at most `k` ports; repeats allowed); one pass presents every lesson once, in an order the
observer does not see. A lesson `T` writes iff its guard holds, and a write adds the dose `d` to
every port of `T`, capped at `C`. Guards: **sum** (`∑_{p∈T} g_p < t` and some port of `T` below
`C`), **max** (every port below `t`, some port below `C`), **veto** (every port has
`g_p + d ≤ C`), **none** (some port below `C`). *Recovering the past*: given the curriculum and a
final state, decide whether some order produces it (`LawDichotomy.Finals`). A proposed order is
checked by simulation, so the problem is in NP; the question is which laws make it NP-hard.

## Parameter reductions (Lean, `LawReduce.lean`)

| Law | Behaves as | Lean |
|---|---|---|
| sum guard, dose `d ≥ C ≥ 1` | `(⌈t/C⌉, 1, 1)`, states scaled by `C` | `finals_sum_dose_ge` |
| sum guard, `0 < d ∣ C` | `(⌈t/d⌉, C/d, 1)`, states scaled by `d` | `finals_sum_dvd` |
| max guard, `t ≤ C`, dose 1 | veto at cap `t` | `finals_max_eq_veto` |
| max guard, `t > C`, any dose | no guard | `finals_max_eq_none` |
| veto at cap 1, dose 1 | sum guard at `t = C = 1` | `finals_veto_one` |
| sum guard, dose 1 | the model of `OrderDegeneracy` (`D1.Lived`) | `finals_sum_one_eq_lived` |

All are equalities of the sets of final states, proved by a step-by-step simulation
(`run_sim`, `finals_sim`). A dose `1 < d < C` with `d ∤ C` is not reduced and not covered by the
table below.

## The table (sum guard, dose 1)

`k` = largest lesson, `t` = threshold, `C` = cap. The cells partition all `(k, t, C)` with
`k, t, C ≥ 1`.

| Cell | Complexity | Status | Where |
|---|---|---|---|
| `t ≥ kC`, or `k = 1` | P: the final state is unique | **Lean** | `orderFree_unique`, `finals_sum_large_unique`, `finals_singletons` |
| `t = 1`, `k ≤ 2` | P: perfect matching | **Lean** (reduction to exact cover by edges and singletons); algorithm cited (Edmonds) | `thresholdOne_lived_iff`; check A1 |
| `t = 1`, `k ≥ 3` | NP-complete | **Lean** | `thresholdOne_lived_iff` (any `C`), `oneCell_lived_iff_exactCover` (`C = 1`), `band_lived_iff` with `j = k` (`C ≥ 2`) |
| `k = 2`, `t = 2 ≤ C` | NP-complete (Hamiltonian path) | **Lean** | `twoPort_lived_iff_hamPath` |
| `k = 2`, `3 ≤ t ≤ C` | NP-complete (bipartite Hamiltonian path), **new** | **Lean** (reduction and gadgets); NP-hardness of the source problem cited | `preload_lived_iff`, `gadget_exists`, `bipartite_lived_iff_hamPath`; checks R3, G1–G2 |
| `k = 2`, `2 ≤ C < t < 2C` | **open** | counts in P, order bites | below |
| `k ≥ 3`, `C ≥ 2`, `2 ≤ t ≤ kC − 1` | NP-complete, **new for `t > k`** | **Lean** (gadget correctness, band cover); **paper** (SAT → band `j ∈ {1, 2}` problems) | `band_lived_iff`, `band_cover`, `padded_lived_iff`, `count_collapse`; check `check_bands.py` |
| `C = 1`, `k ≥ t + 2`, `t ≥ 2` | NP-complete (exact cover by `(k−t+1)`-sets) | **Lean** | `hub_lived_iff_exactCover` |
| `C = 1`, `k = t + 1`, `t ≥ 2` | **open** (`t = 2`: CHF3) | conjecture and evidence below | `chf3*.py` |

Other guards: no guard is P (`finals_none`, Lean). The max guard with `t > C` is no guard (Lean).
The max guard with `t ≤ C` is the veto at cap `t` (Lean), so both reduce to the veto guard. Veto
with `k ≤ 2` is an exact `f`-factor with forced edges, polynomial by Tutte's reduction to matching
(cited; check A2 on 6,411,926 targets). Veto with `k ≥ 3` is NP-complete: at cap 1 it is exact
cover (`finals_veto_one` with `thresholdOne_lived_iff`, Lean); at cap `C ≥ 2` give every element
`C − 1` forced dummy lessons with private ports, then a state with all elements at `C` is lived
iff the triples contain an exact cover (paper, one line; options written first, dummies after).

**Conjectured dichotomy.** Recovering the past is in P iff the order is irrelevant (`t ≥ kC` or
`k = 1`) or `t = 1, k ≤ 2`; otherwise it is NP-complete. The two open cells are the only gaps.
The sum guard is a CSP plus a degeneracy condition on the writers (`lived_iff`), so it is outside
the finite-template setting of Bulatov–Zhuk.

## What Lean proves, cell by cell

**Order-free cells.** Without a guard, every presentation of a lesson with a port below the cap
is a write, and a skipped lesson has all its ports at the cap, so the final state is
`min C (d · #lessons through p)` (`run_none`, `finals_none`). With the sum guard and `t ≥ kC`, a
lesson with a port below the cap has load `< |T| C ≤ t` (`finals_sum_large`). With one-port
lessons each port evolves alone (`run_singletons`), for every law.

**Threshold one.** `thresholdOne_lived_iff`: the indicator of `W` is lived iff every nonempty
lesson meets `W` and a sub-family of nonempty lessons covers `W` exactly; every lived state is
0/1-valued (`thresholdOne_le_one`). With lessons of at most two ports, exact cover of `W` by
edges and singletons of the curriculum is a perfect-matching problem (each vertex with a
singleton gets a twin; Edmonds' algorithm), which is cited, not formalised.

**`k = 2`, `3 ≤ t ≤ C` (`LawPreload.lean`, `LawGadget.lean`).** Graph vertices on one side `A` of
a bipartite multigraph are preloaded with `t − 2` doses, each the root edge of a private gadget.
`GadgetSpec t K` asks: two ports per lesson; root degree 2; *stuck*: every lesson `U` has
`t + |U| ≤ ∑_{p∈U} deg p + [root ∈ U]`; *release*: `K` has a write order at threshold `t`. Then
(`preload_lived_iff`) the target "`hamState s s'` on the vertices, plus `t − 2` on `A`, full
degree on every gadget port" is lived iff the graph has a Hamiltonian `s`–`s'` path.
* Only if: every gadget lesson is a writer (its private port is at full degree,
  `count_le_of_full`); the other writers are original edges `M₀` with path degrees. If a
  sub-family of `M₀` had no leaf, it and the gadgets at its `A`-vertices would form a writer
  sub-family of minimum degree `≥ t` (`load_erase` turns degrees into full counts): an original
  edge sees `≥ 4 + (t − 2)`, a root edge `≥ 1 + (t − 2) + 3`, a gadget lesson `t + |U|` by
  *stuck*. This contradicts degeneracy, so `M₀` is a forest and `path_of_degrees` gives the path.
* If: write all gadgets first (`validOrder_gadgets`, built from *release*, `validOrder_map` and
  `validOrder_congr`), then the path in order (`validOrder_pathPre`: each edge sees at most
  `(t − 2) + 1` doses). A non-writer edge has one end in `A`, so its load is `≥ 2 + (t − 2)`.

Gadgets (`gadget_exists`): `t = 3`, a double edge root–hub (`gadget3_spec`); `t ≥ 4`, two hubs
joined by `m = (t − 2) mod 3` parallel edges, the root joined once to each hub, and
`a = (t − 2) div 3` connectors per hub, each joined by a triple edge (`twoHub_spec`). Hubs have
degree `t − 1`, connectors 3, the root 2. The gadgets use repeated lessons (parallel edges),
which the model allows (a curriculum is a multiset); the source graph may be simple. Hamiltonian `s`–`t` path in bipartite graphs is
NP-complete: Hamiltonian cycle in bipartite graphs is NP-complete (Krishnamoorthy 1975), and a
cycle through `u` becomes an `s`–`t` path after splitting `u` into `u, u'` with pendant `s` at
`u` and `t` at `u'`, which keeps the graph bipartite.

**`k ≥ 3`, `C ≥ 2`, every `t ≤ kC − 1` (`LawCapped.lean`, `LawBands.lean`).**
* `lived_iff_cap`: for every `t` and `C`, a writer set is lived iff it is a sub-family, the state
  is its capped count, every non-writer is blocked, and it has a write order at capped states.
* `count_collapse`: options `O` plus dummies `D`; each dummy has an anchor port (below `t`, or
  below `C` and at most `t`) and at least one private port (target 1, in no other lesson); exact
  ports have target `< C` and one unit more than their dummies; every option meets the exact
  ports, has fewer than `t / C` other ports, and is blocked at the target. Then the target is
  lived iff some `O' ≤ O` gives the right capped counts: the order never matters (options
  first, dummies after).
* `padded_lived_iff`: an explicit construction (`padded`, `padTarget`, ports
  `β ⊕ (β × ℕ × Fin m)`) with exact ports, colours (target `C`, `C − 1` dummies: at least one
  option), free ports (target `C`, `C` dummies: no constraint).
* `band_lived_iff`, band `j ∈ [1, k]`: options with `j` exact and `k − j` colour or free ports,
  uniform exact target `max 1 ⌈(t − (k − j)C)/j⌉`, `k − 1` private ports per dummy (every
  lesson has exactly `k` ports). For `(k − j)C < t ≤ kC − j` the target is lived iff some
  sub-family puts exactly one option through every exact port and at least one through every
  colour.
* `band_cover`: for `C ≥ 2` every `1 ≤ t ≤ kC − 1` lies in a band.

Band `j ≥ 3` (no colours) is exact cover by `j`-sets, NP-complete for every `j ≥ 3`. Band 2 is a
perfect matching whose edges meet every colour; band 1 chooses one option per exact port so that
the chosen options meet every colour. Their NP-hardness is shown on paper from SAT and checked by
brute force (`check_bands.py`), not formalised:
* band 1: per variable, a cyclic chain of exact ports `x_{i,0..m−1}` and colours `ch_{i,0..m−1}`;
  `x_{i,j}` has a *true* option `{x_{i,j}, ch_{i,j−1}, clause if positive}` and a *false* option
  `{x_{i,j}, ch_{i,j}, clause if negative}`. The `m` chain colours need `m` distinct choosers, so
  all options of a variable agree; clause colours need a satisfied literal;
* band 2: per variable, an even cycle of exact ports whose two perfect matchings are the two
  values; positive occurrences ride on even edges, negative ones on odd edges, clause colours
  as above.

**Correction.** The three bands `j ∈ {k, 2, 1}` alone do not cover `1..kC − 1` (for `k = 5`,
`C = 2`, `t = 6` lies in none of them); all bands `j = 1..k` do (`band_cover`), and `t = 6`
there is band `j = 3` or `j = 4` (checked).

**`C = 1`, `k ≥ t + 2` (`LawHub.lean`).** Pad every option of an exact-cover instance with the
same `t − 1` hub ports. After the first write all hubs are set, so a later option writes iff none
of its elements is set (`cvalid_disjoint`); the all-ones target is lived iff the options contain
an exact cover (`hub_lived_iff_exactCover`). Options of `ν = k − t + 1 ≥ 3` elements give exact
cover by `ν`-sets.

## Open cells

### `C = 1`, `k = t + 1`, `t ≥ 2` (the CHF3 line)

At cap 1 a state is a set `W`. The non-writers are blocked iff every lesson not inside `W` meets
`W` in at least `t` ports (linear check); the rest is the question whether the lessons inside `W`
contain a sub-family covering `W` that can be ordered so that each lesson meets the union of the
earlier ones in at most `t − 1` ports (Lemma R; check C1, 1,600 instances). At `t = 2`, `k = 3`
this is **CHF3**: does a 3-uniform family on `W` contain a Berge-acyclic sub-family covering `W`?
(E1: equal to lived on 8,768 targets.) Hub padding does not apply (`ν = 2`), and the plain
embedding of exact cover is not faithful at `C = 1`, `t ≥ 2` (163 of 756 instances).

* **Conjectured Gallai-type identity (G1).** If some Berge-forest covers `W`, some *maximum*
  Berge-forest covers `W`. Equivalent form (G4): the least number of uncovered vertices over all
  Berge-forests equals the least over maximum ones. Evidence, 0 counterexamples:
  17,016 YES instances of three random families (`chf3_gallai.log`), 849 more (`chf3.log`), and
  16,730 YES instances visited by three adversarial hill-climbing runs maximising the share of
  maximum forests that miss a vertex (`chf3_search_*.log`; best score 0.997 < 1). About 34,600
  YES instances in all. Maximum Berge-forests of a 3-uniform family are computable by graphic
  matroid parity (Lovász), but G1 alone gives no algorithm: it leaves "does some maximum forest
  cover `W`", a constrained parity question.
* **The per-vertex shortcut is false (G3).** "Every vertex is covered by some maximum forest"
  does not imply a covering forest: `{012, 023, 024}` on `W = {0..4}` (every two triples share
  two vertices, so maximum forests have one triple, yet covering needs two). 598 failures in
  17,614 instances. The strong form "every maximum forest covers" (G2) fails 4,233 times.
* **Parity lemma blocks gadget encodings.** A natural route to P replaces each triple by a gadget
  so that covering forests become spanning hypertrees (polynomial by matroid parity). A Berge-tree
  with `e` triples has `2e + 1` ports, so a triple-only gadget would need an even number of
  private ports when unused and an odd number when used as a root: impossible. Mixed gadgets
  (2- and 3-port lessons) with up to 2 private ports and up to 5 lessons (4 with 2 private
  ports) realise no faithful pattern set (`chf3_gadget.log`).
* **Bounded treewidth.** CHF3 is expressible in MSO₂ on the incidence graph, so Courcelle's
  theorem gives P on bounded treewidth.

### `k = 2`, `2 ≤ C < t < 2C` (capped)

* **Counts are in P.** A port below the cap needs exactly `g_p` writers, a port at the cap at
  least `C`: a general factor with gaps at most 1 (Cornuéjols).
* **The order bites.** `K_{C+1,C}` with every target `C` is count-feasible and blocked but not
  lived, for `t = 2C − 1` and `C = 2, 3, 4` (`capped_k34.log`). On random multigraphs:
  4 of 1,323 count-feasible targets unlived at `(t, C) = (3, 2)`, 100 of 1,850 at `(4, 3)`
  (`capped_probe.log`).
* **Remaining question.** Choose a writer set with the right capped degrees that peels: an edge
  `uv` can be the last write iff `min(C, a) + min(C, b) ≤ t − 1`, where `a`, `b` are the other
  writers at `u`, `v`. For `(3, 2)` this means an end is a leaf or both ends have degree ≤ 2.
  The natural conjecture "lived iff some count-feasible witness is a pseudoforest" is **false**
  (5 counterexamples in 1,589 targets, `capped.log`).

## Evidence (`dichotomy/learning-laws/`)

| Check | Result |
|---|---|
| C0: order-free solver = brute force over all orders, all four guards | 24,000 / 24,000 |
| C1: dose and max-guard reductions, `lived_iff`, Lemma R, order-free cells | 20,050 / 20,050 |
| A1: `t = 1`, `k ≤ 2` = matching; A2: per-port guards, `k = 2` = `f`-factor | 89,232; 6,411,926 |
| R1: exact cover embedding, `C ≥ 2`, `k ≥ t` | 2,112 / 2,112 |
| R2, R3: Hamiltonian path, `t = 2..5`, `C ∈ {t, t+1}` (298 graphs each) | all agree; 360 replays |
| G1–G2: the Lean gadgets, `t = 3..15`; reduction at `t = 3..6` | all agree; 200 replays |
| bands `j = 1, 2, 3, 4, k`, 32 cells × 80 instances; band cover for 29 `(k, C, t)` | all agree; 1,355 replays |
| CHF3, capped: see above | |

Every YES answer of the reductions is replayed: an order is rebuilt from the witness by reverse
peeling and run through the simulator.

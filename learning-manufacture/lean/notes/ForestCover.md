# ForestCover.lean: the forest criterion and the girth corollary

Build: `lake build ForestCover` in this folder (Lean v4.35.0, Mathlib v4.35.0,
`warningAsError = true`). `ForestCover` is added to `lakefile.toml` (lib + default target) and to
`Audit.lean` (import + `auditedModules`). The build has no `sorry`, and the full `lake build`
audit reports "8620 declarations checked; only propext, Classical.choice, Quot.sound".

It continues `ArrowPair.lean` (the arrow-of-time pair, `Covered`, and depth ≥ κ₁). It turns the
paper step of `../../last-gate/README.md` §6 into Lean.

## Definitions

- `Peelable F`: the family can be built lesson by lesson, each new lesson meeting the union of the
  earlier ones in at most one port. The head of the list is the last lesson added. The docstring
  argues that this is exactly "the incidence graph is a forest": order each tree breadth-first from
  a root port, then reverse.
- `deg F p`: the number of lessons of `F` containing `p`, counted with multiplicity.
- `AcyclicUpTo c g`: every sub-family of `c` with at most `g` lessons is peelable in some order.
  With Berge girth g₀, this holds for g = g₀ − 1. `acyclicUpTo_iff_subperm` shows that quantifying
  over sublists or over sub-multisets gives the same notion.

## Proved in Lean

| statement | Lean |
|---|---|
| forest criterion: if `F` is peelable and every port of `S` has degree ≥ 2 in `F`, some packing `P <+ F` covers `S` | `forest_cover` |
| the same, inside a curriculum (`F <+~ c`, possibly after reordering) | `covered_of_peelable`, `covered_of_perm_peelable` |
| the lessons meeting `S` number at most `∑_{p∈S} deg c p` | `length_filter_meets_le` |
| girth corollary: with `AcyclicUpTo c g` and degrees in [2, d], every `S` with `d·|S| ≤ g` is covered | `covered_of_girth` |
| an uncovered set has more than ⌊g/d⌋ ports | `div_lt_card_of_not_covered` |
| every decision tree separating the arrow-of-time pair has depth greater than ⌊g/d⌋ | `depth_gt_of_girth`, `div_lt_depth_of_girth` |

Two examples are checked `by decide`:
- a path of three lessons covers its two middle ports;
- in the triangle every port has degree 2 but the three ports are not covered, so the acyclicity
  hypothesis cannot be dropped.

## Proof route

The proof is an induction on the peeling order, peeling the head L of L :: F.
1. Let S′ be the ports of S that keep degree ≥ 2 in F. By induction, a packing P′ ⊆ F covers S′.
2. If P′ misses some port q of S, then q lost a lesson when L was peeled, so q ∈ L ∩ bigU F.
3. Since |L ∩ bigU F| ≤ 1, every port that L shares with P′ would be q, which P′ misses. So L is
   disjoint from P′, and L :: P′ covers S.

This is simpler than the paper's case split: the case "L meets the rest in no port" needs no
separate treatment.

## What is not covered

- The incidence graph itself, and the equivalence of `Peelable` with "the incidence graph is a
  forest". It is argued in the docstring only.
- The probabilistic statement that random d-regular curricula are locally acyclic at scale
  Ω(log n), which gives depth Ω(log n) with high probability.
- Ω(n) depth. It is now proved, given 7/4 lesson expansion and degrees ≥ 4, in `PeelCover.lean`
  (round 8, `../../last-gate/README.md` §6).

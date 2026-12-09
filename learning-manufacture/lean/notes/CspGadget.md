# CspGadget.lean: the CSP-to-curriculum gadget

Build: `lake build CspGadget` in this folder (Lean v4.35.0, Mathlib v4.35.0,
`warningAsError = true`). `CspGadget` is added to `lakefile.toml` (lib + default target) and to
`Audit.lean` (import + `auditedModules`). The build has no `sorry`, and the full `lake build`
audit reports "8711 declarations checked; only propext, Classical.choice, Quot.sound".

It formalises the core of `../../last-gate/README.md` §8ter. It imports `ArrowPair` (the
arrow-of-time pair, `Covered`, depth ≥ κ₁) and `HardHalfExpansion` (the CSP structure of
`HardHalf.lean`, local satisfiability by peeling, and the expansion count for random wirings).

## Definitions

For `K : HardHalf.CSP V ι` (constraints `K.con j`, each depending only on `K.vars j`):
- `Port K := V ⊕ ι ⊕ (Σ j, K.vars j × Bool)`. Ports X v, C j and q j v b, for v ∈ vars j only, so
  every port is used.
- `varL K v b` is Var v b = {X v} ∪ {q j v b : v ∈ vars j}.
- `conL K j a` is Con j a = {C j} ∪ {q j v (!a v) : v ∈ vars j}, for `a : V → Bool`. It depends
  only on `a` on `vars j`, so assignments that agree there give the same lesson.
- `lessons K` holds every Var v b, and Con j a for every `a` with `K.con j a = true`.
  `gadgetCurr K := (lessons K).toList` lists each lesson once (`gadgetCurr_nodup`). It is
  noncomputable.
- `pack K z T` is Var v (z v) for every v, plus Con j z for j ∈ T. One lemma
  (`packing_of_finset`, `mem_bigU_pack`) shows it is a packing that covers every port whose
  constraint index lies in T. Theorems 1 and 3 both use it.

## Proved in Lean

| statement | Lean |
|---|---|
| the gadget curriculum has an exact cover of all ports iff the CSP is satisfiable | `exactCover_iff_sat` |
| its arrow-of-time pair is disjoint iff the CSP is unsatisfiable | `arrow_disjoint_iff_unsat` |
| if every ≤ s constraints are satisfiable, every set of ≤ s ports lies in a packing union | `covered_of_locallySat` |
| then every decision tree separating the pair has depth > s | `depth_gt_of_locallySat` |
| and, if the CSP is unsatisfiable, κ₁ > s | `kappaOne_gt_of_locallySat` |
| Goldreich's `xorAnd` CSP on an expanding wiring is s-locally satisfiable for every target y | `goldK_locallySat` |
| so, for every y, every separating tree of its gadget curriculum has depth > s (and κ₁ > s when y has no preimage) | `gadget_depth_of_expands`, `gadget_kappaOne_of_expands` |
| random wirings (m ≤ Δn, K = 4e⁵Δ): all but a 128K⁴/n fraction have, for every y, separating depth > s when 64K⁴s ≤ n | `gadget_depth_random` |
| the same with depth > ⌊n/M⌋, M = ⌈64K⁴⌉, for n ≥ 720M: linear in n | `gadget_depth_linear` |

Examples, checked through the theorems (the curriculum is noncomputable, so not `by decide`):
- `oneTrue` (one variable, constraint "v = true") has an exact cover;
- `contra` ("v = true" and "v = false") has a disjoint pair, and every separating tree for it
  has depth > 1.

## Proof route

1. **(⇐) of cover ⇔ sat.** Take `pack K z univ`. Two Var lessons for distinct variables share
   nothing. Var v (z v) carries q j v (z v), and Con j z carries q j v (!z v), so they are
   disjoint. Two Con lessons for distinct constraints share nothing.
2. **(⇒).** Exactly one lesson of the cover contains X v. It must be some Var v b: set z v := b.
   Exactly one lesson contains C j, some Con j a. It must avoid q j v (z v), which Var v (z v)
   already covers, so a agrees with z on vars j, and z satisfies constraint j.
3. **Small port sets.** Each port names at most one constraint (`cIdx`). So a set S′ of ≤ s ports
   names a set T of ≤ s constraints. Take z satisfying T; then `pack K z T` covers S′.
4. **Decision trees.** Apply `depth_gt_of_covered` from `ArrowPair.lean`. For κ₁, unsatisfiability
   makes the full port set uncovered, so the infimum is attained.
5. **Goldreich.** `locallySat_of_peel` with `expands_peel` and `sens_of_xorAt` gives local
   satisfiability. The count of non-expanding wirings is `card_not_expands_le`.

## What is not covered

- **MAJ5∘XOR₃.** Its extended CSP is already a `HardHalf.CSP` (`goldCSP (extP r m) (extS r S)
  (extY y)`, `ext_csp_iff`), but the repository has no `LocallySat` theorem for it. Its random-wiring
  results (`MajXorRandom`, `MajXorPC`) are PC-degree bounds through Lemma G and
  `PCExpander.Frame.locally_sat`. Three pieces are missing:
  - the 15-ary x-CSP as a `HardHalf.CSP`;
  - Lemma G's boundary-expansion bound, which it proves only internally, turned into
    `LocallySat`;
  - a local forcing step that sets the block-parity variables from x.
- **The filters.** The pull-back of the GF(q) and half-weight filters to the affine and basic LP
  relaxations (§8ter) is not formalised, so neither is "the gadget family passes every filter".
- **κ₁(C_F) ≥ μ(F)** for the smallest unsatisfiable sub-CSP μ(F) is not stated as such. Here
  local satisfiability plays its role.
- **Proof systems.** Only decision trees are covered. PC degree and Res(⊕) size for the gadget
  curriculum (§8ter, "What C_F inherits") stay on paper.
- **The 3-uniform version.** The padding by rigid gadgets on a cubic multigraph is not
  formalised.

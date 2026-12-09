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

## CspGadgetMajXor.lean: the MAJ5∘XOR₃ instantiation

Build: `lake build CspGadgetMajXor` (321 lines; imports `CspGadget` and `MajXorRandom`; added to
`lakefile.toml` and `Audit.lean` like `CspGadget`). With it, the full audit reports "8743
declarations checked; only propext, Classical.choice, Quot.sound".

| statement | Lean |
|---|---|
| `mxK S y`: the 15-ary CSP majXor 3 (x restricted to scope j) = y j, as a `HardHalf.CSP` | `mxK` |
| it is satisfiable iff y ∈ Im f, so the gadget's arrow pair is disjoint iff y ∉ Im f | `mxK_sat_iff`, `mx_arrow_disjoint_iff` |
| forcing peel: if every small nonempty family has a member that can be forced by changing only variables no other member uses, the CSP is locally satisfiable | `locallySat_of_force` (the old peel is `locallySat_of_peel'`) |
| MAJ5∘XOR_r: free bits in 3 distinct blocks force the output | `majXor_force`, `three_blocks`, `mxK_forcible` |
| expansion `Expands15` gives a member with ≥ 13 private positions, hence 3 private blocks | `exists_uniq13` (via `PCLower.uniq_count`) |
| so expanding wirings are s-locally satisfiable for every y | `mxK_locallySat` |
| decision trees: depth > s, κ₁ > s if y ∉ Im f; all but a 448K₁₅⁴/n fraction of wirings have depth > ⌊n/M₁₅⌋ for every y | `mx_gadget_depth_of_expands`, `mx_gadget_kappaOne_of_expands`, `mx_gadget_depth_random`, `mx_gadget_depth_linear` |

`mxK` is not tied to the learner's extended 5-ary CSP (`ext_csp_iff`); the link to f goes through
`mxF` directly.

## CspGadgetFilters.lean: the filters

Build: `lake build CspGadgetFilters` (787 lines; imports `CspGadget`; added to `lakefile.toml` and
`Audit.lean`). With it, the full audit reports "8845 declarations checked; only propext,
Classical.choice, Quot.sound".

Filter predicates for any curriculum `c` (namespace `CspGadgetFilters`):
- `CoverSolvable R c`: the cover equations Σ_{L∋p} x_L = 1 have a solution over R;
- `FracCover F c`: the same with x ≥ 0;
- `NoLinearCert R c`: no linear certificate (the GF(q) row of `ArrowPair.lean`);
- `HalfWeight F c`: for every weight y, some packing carries at least half of y(all);
- `NoThresholdCert F c`: the hypotheses of `threshold_separates` never hold;
- `PassesFilters c`: all of the above, over every field and every ordered field (in one universe).

| statement | Lean |
|---|---|
| solvable cover equations rule out a linear certificate; over a field, iff | `noLinearCert_of_coverSolvable`, `noLinearCert_iff_coverSolvable` |
| half-weight rules out a threshold certificate | `noThresholdCert_of_halfWeight` |
| pull-back: cover equations of C_F ⇔ basic affine relaxation of F, over any commutative ring | `coverSolvable_iff_affRelax` |
| pull-back: fractional cover of C_F ⇔ basic LP of F, over any ordered field | `fracCover_iff_basicLP` |
| balanced CSP (`BalancedCSP`: fibres nonempty, every marginal ½) ⇒ half-weight, hence no threshold certificate | `halfWeight_of_balanced`, `noThresholdCert_of_balanced` |
| balanced, 2 ≠ 0 and fibre sizes ≠ 0 ⇒ cover equations solvable (x = ½ on Var, 1/\|fib\| on Con) | `coverSolvable_of_balanced`, `noLinearCert_of_balanced` |
| characteristic 2: a common point of the fibres' affine hulls suffices | `coverSolvable_of_commonPoint` |
| xorAnd: balanced for every wiring and target; solvable over every field | `gold_balanced`, `gold_coverSolvable`, `gold_coverSolvable_two` |
| xorAnd gadget curricula pass every filter | `gold_passesFilters` |
| all but a 128K⁴/n fraction of wirings: for every y, every filter passes and separating depth > ⌊n/M⌋ | `gadget_filters_depth_linear` |

The half-weight proof uses no probability. The packing {Var v (better b)} and the packing
{Con j (best a)} carry at least the averages Σ y(X v) + ½ Σ y(q) and Σ y(C j) + ½ Σ y(q). By
balance these sum to y(all), so one of the two carries half. Collapsed lessons (Var v true = Var v
false when v is in no constraint) are handled by pushing weights forward to lessons (`xOf`).

## What is not covered

- **MAJ5∘XOR₃** is done in `CspGadgetMajXor.lean` (section below).
- **The filters** are done in `CspGadgetFilters.lean` (section below), for xorAnd; MAJ5∘XOR₃ is not
  instantiated there yet.
- **κ₁(C_F) ≥ μ(F)** for the smallest unsatisfiable sub-CSP μ(F) is not stated as such. Here
  local satisfiability plays its role.
- **Proof systems.** Only decision trees are covered. PC degree and Res(⊕) size for the gadget
  curriculum (§8ter, "What C_F inherits") stay on paper.
- **The 3-uniform version.** The padding by rigid gadgets on a cubic multigraph is not
  formalised.

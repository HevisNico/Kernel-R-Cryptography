# PresenceHard.lean: presence of a lesson is exponentially hard to certify in Res(⊕)

Build: `lake build PresenceHard` in this folder (Lean v4.35.0, Mathlib v4.35.0,
`warningAsError = true`). `PresenceHard` is added to `lakefile.toml` (lib + default target) and
to `Audit.lean` (import + `auditedModules`). The build has no `sorry`, no `axiom` and no
`native_decide`; the full `lake build` audit reports "8710 declarations checked; only propext,
Classical.choice, Quot.sound".

## Setting

`ReceiptFree.lean` shows that, on the witness gadget, presence of the full lesson `W` is the
absence of an exact cover of `W` by the rest of the curriculum (`witness_presence`), so certifying
presence is coNP-hard in the worst case. This file gives an unconditional lower bound for one
proof system: on a curriculum built from a random `maj5` instance, every Res(⊕) proof of presence
has exponential size.

New definitions (namespace `PresenceHard`), for a predicate `P : (Fin k → Bool) → Bool`, a wiring
`S : WiringK k n m` and a target `y : Fin m → Bool`:

- `Port k n m := Fin n ⊕ (Fin m ⊕ (Fin m × Fin k × Bool))`: the ports `u_v`, `q_j`, `(j, i, b)`.
- `Les n P y := (Fin n × Bool) ⊕ {(j, z) // P z = y j}`: the lessons.
- `lmem S L p`: port membership. The variable lesson `(v, c)` is
  `{u_v} ∪ {(j, i, c) : S j i = v}` (`c = false` is `A_v`, `c = true` is `B_v`); the constraint
  lesson `(j, z)` is `{q_j} ∪ {(j, i, z i) : i}`.
- `ecCNF mem`: the exact-cover CNF of a set system: for each port `p`, the clause `⋁_{L ∋ p} s_L`
  and, for each pair of distinct lessons through `p`, the clause `¬s_L ∨ ¬s_L'`.
- `gCNF P S y := ecCNF (gMem S)`: the exact-cover CNF `G` of the curriculum, on the variables
  `Fin (gN n P y)`, `gN n P y = |Les n P y|` (lessons indexed through `Fintype.equivFin`).
- `curr P S y`: the curriculum `E(S, y)` as a multiset of port sets; `Wstar := univ`: the
  full-port lesson `W*`.
- `psiL`, `betaL`: the substitution `s_{(v,false)} ↦ x_v`, `s_{(v,true)} ↦ 1 − x_v`,
  `s_{(j,z)} ↦ ∏_i [x_{S j i} = z i]` and its Boolean value at a point.

## Proved in Lean

| statement | Lean | hypotheses |
|---|---|---|
| a point satisfies the exact-cover CNF iff it selects exactly one lesson through every port | `ecCNF_sat_iff` | none |
| PC transfer: a degree-`D` refutation of `G` gives a degree-`k·max(D,2)` refutation of the canonical CNF of `P(x_{S j}) = y j` | `gadget_to_canon` | `k ≥ 1`, any field |
| width of `G` | `gCNF_width`, `gCNF_maj5_width` (`16` for `maj5`) | counts of `P⁻¹(b)` |
| number of variables of `G` | `gN_eq` (`2n + ∑_j |P⁻¹(y_j)|`), `gN_maj5` (`2n + 16m`) | none |
| PC hardness of the canonical CNF passes to `G` with the degree divided by 5 | `gadget_pcHard` | `PCHard maj5 S a`, `a ≥ 10` |
| Res(⊕) size of `G` on random wirings | `presence_hard_random` | `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 46080MΛ` |
| exact covers of `E(S,y)` = points exact at every port | `exactCover_iff` | none |
| `G` satisfiable iff `E(S,y)` has an exact cover | `gCNF_sat_iff` | none |
| `E(S,y)` has an exact cover iff `P(x_{S j}) = y j` has a solution | `exact_iff_sat` | none |
| `ind W*` is lived with `W*` as only writer; `W*` undeniable iff `G` unsatisfiable iff no solution | `undeniable_iff_unsat` | `n ≥ 1`, `C ≥ 1`, `t = 1` |
| a Res(⊕) refutation of `G` certifies that `W*` is undeniable | `refutation_certifies_presence` | `n ≥ 1`, `C ≥ 1` |
| at most `2^n` targets are satisfiable, for every wiring | `card_sat_targets_le` | none |
| the combination in learning language | `presence_receipt_random` | as `presence_hard_random` |

`presence_receipt_random` in words: let `m ≤ Δn`, `Δ ≥ 1`, `K = 4e⁵Δ`, `M = ⌈64K⁴⌉`,
`Λ = ⌈288eM + 20eΔ⌉ + 4` and `n ≥ 46080MΛ`. For all but a `(128K⁴ + 144MΛ)/n` fraction of the
`maj5` wirings `S`, for every target `y` and every cap `C ≥ 1` of the guarded learner at `t = 1`
on the curriculum `W* ::ₘ E(S, y)`:
1. the state "one dose on every port" is lived, with `W*` as its only writer;
2. `W*` is undeniable iff the `maj5` constraints `maj5(x_{S j}) = y j` have no solution;
3. every Res(⊕) refutation of `G` has at least `exp(⌊⌊n/(72MΛ)⌋/5⌋² / (2048(2n + 16m)))` lines.

A Res(⊕) refutation of `G` is a proof that `W*` is undeniable (`refutation_certifies_presence`),
and `W*` is undeniable for all but `2^n` of the `2^m` targets (`card_sat_targets_le`).

## Proof route

**Transfer (`gadget_to_canon`).** Apply `pc_subst` with `ψ = psiL` (degree `k`). Every clause of
`G` belongs to a port `p` (`ecCNF_port`): its variables are lessons through `p`, and it is
satisfied by every point that selects exactly one lesson through `p`. The substituted clause,
evaluated at `x`, is the clause evaluated at `betaL x` (`eval_psiL`). Three cases:
- `p = u_v`: exactly one of `A_v`, `B_v` is selected at every `x` (`exact_u`), so the substituted
  clause vanishes on the cube and `bool_complete` derives it.
- `p = q_j` or `p = (j, i, b)`: every lesson through `p` is selected according to `x_{S j}` only
  (`betaL_local`), and where constraint `j` holds exactly one lesson through `p` is selected
  (`exact_q`, `exact_e`). `local_complete` derives the substituted clause.
- The substituted Boolean axioms `ψ² − ψ` vanish on the cube (`bool_complete`).

Degrees: substituted clauses of a degree-`D` refutation have degree `≤ kD`, `ψ² − ψ` has degree
`≤ 2k`, and `local_complete` needs degree `≥ k`; `D' = k·max(D, 2)` covers all three. For
`maj5`, `D' = 5·max(D, 2)`.

**Combination (`presence_hard_random`).** `maj5_pc_hardness_random` gives, outside the exceptional
set, PC degree `> a = ⌊n/(72MΛ)⌋` for the canonical CNF, every field and every `y`. With
`a ≥ 10`, `gadget_pcHard` gives no refutation of `G` over `ZMod 2` in degree `⌊a/5⌋`. `G` has width
`16` (the clause of `q_j` has `|maj5⁻¹(y_j)| = 16` literals; the clause of `(j, i, b)` has at
most `1 + 11`, checked by `decide`) and `2n + 16m` variables. `pangDegreeSize_holds` applies with
`D = ⌊a/5⌋ ≥ max(32, 8·16) = 128`, which holds when `n ≥ 46080MΛ` (`a ≥ 640`).

**Learning side.** `D1.witness_presence` (with all lessons nonempty and inside `W*`) reduces
presence to "no exact cover of `W*` by `E(S, y)`". `exactCover_iff` turns a sub-multiset with
`cnt = ind W*` into a selection exact at every port (a sub-multiset of `map f univ` is the image of
a sub-multiset of `univ`, `le_map_exists`; lessons may coincide when a variable occurs in no
scope). `gCNF_sat_iff` and `exact_iff_sat` connect selections to `G` and to solutions of the
constraints. In `exact_iff_sat` the solution is `x_v = s_{A_v}`: the constraint lesson selected at
`q_j` is `(j, z)`; at `(j, i, z i)` it excludes the variable lesson `(S j i, z i)`, and exactness at
`u_{S j i}` then forces `x_{S j i} = z i`.

## Constants

At `Δ = 1`: `K ≈ 594`, `M ≈ 7.9·10¹²`, `Λ ≈ 6.2·10¹⁵`, `MΛ ≈ 4.9·10²⁸`. The statement applies
from `n ≈ 2.3·10³³`; the exceptional fraction is about `7.1·10³⁰/n`; the size bound is
`exp(c·n)` with `c ≈ 1/(360²·2048·(2 + 16Δ)·(MΛ)²) ≈ 8.6·10⁻⁶⁸` for large `n`. The constants are
far from any measurable size and are not optimised; the content is the asymptotic form
`exp(Ω(n))`.

## Not formalised

- **Encoding.** The lower bound is for Res(⊕) refutations of the stated exact-cover CNF `G`.
  Encodings with extension variables, and proof systems stronger than Res(⊕), are not covered.
  A general polynomial-time verifier of presence remains conditional (coNP-hardness).
- **Targets.** The size bound holds for every `y`; it is non-vacuous when `W*` is undeniable,
  i.e. when the constraints are unsatisfiable. `card_sat_targets_le` bounds the satisfiable
  targets by `2^n` of `2^m`, which is a vanishing fraction only for `m ≥ n + ω(1)` (e.g. `Δ ≥ 2`
  with `m = Δn`); the theorem is stated for all `y` and all `Δ ≥ 1`.
- **Absence side.** The one-port deletion certificate is `free_deletion_complete` and
  `zero_port_exact` (`ReceiptFree.lean`, `ZeroPort.lean`), stated for general curricula. In the
  state `ind W*` of this gadget every port carries one dose, so no lesson of `E(S, y)` has a zero
  port there; the gadget itself does not exhibit the deletion certificate.
- **Model.** Scopes are independent uniform injective 5-tuples (as in `LemmaGRandom.lean`).

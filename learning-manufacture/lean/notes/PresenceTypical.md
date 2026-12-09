# PresenceTypical.lean: presence of a typical lesson, with natural absent lessons

Build: `lake build PresenceTypical` in this folder (Lean v4.35.0, Mathlib v4.35.0,
`warningAsError = true`). `PresenceTypical` is added to `lakefile.toml` (lib + default target)
and to `Audit.lean` (import + `auditedModules`). No `sorry`, no `axiom`, no `native_decide`.

## What changes with respect to `PresenceHard.lean` and `PresenceAbsence.lean`

`PresenceHard.lean` proves the Res(⊕) bound for the presence of the full-port lesson `W*`, a
lesson added to the indicator-gadget curriculum `E(S, y)` that covers every port.
`PresenceAbsence.lean` adds decoys, copies of gadget lessons extended by a fresh port. Both the
hard lesson and the absent lessons are designed for the purpose.

Here neither is used:

- **No artificial lesson.** The curriculum is `E(S, y)` (plus further lessons, below), with `y`
  planted by a hidden point `x*`: `y_j = maj5(x*_{S j})`. The honest past writes the exact cover of
  `x*`: `A_v` (if `x*_v = 1`) or `B_v` (if `x*_v = 0`) for every variable `v`, and
  `L_{j, x*|S j}` for every constraint `j`. The published state is one dose on every gadget port.
  The hard lessons are the **frozen** lessons of that cover (every solution selects them), and
  these are exactly its undeniable lessons.
- **Natural absent lessons.** Add `r` extra ports and any family `R` of `q` further lessons, each
  meeting the gadget ports and at least one extra port (`SticksOut R`). In the honest run every
  such lesson meets the state and is blocked, so the state is unchanged, the extra ports read 0,
  and every further lesson has a one-port certificate of absence. These are the lessons the
  learner blocks, as in the natural keys of `natural/`, where every unlearned lesson meets the
  learned set `W` and the lessons that stick out of `W` have a zero port.

Route B of the plan is achieved (the hard lesson is a lesson of the honest lived cover), and the
point on natural absent lessons is achieved with it. Route A (a small hard lesson with a payload
lesson) was not needed.

## Proved in Lean

| statement | Lean | hypotheses |
|---|---|---|
| Claim 1 with one exceptional constraint: `|T| ≤ 12·|bd T|` | `PCLower.bd_card_geX` | `k ≥ 3`, `P` 2-stifled, `4|N(T)| > (4k−5)|T|`, `T ≠ ∅`, the condition `hQ` on `j0` |
| overlap of the exceptional frame: `|nb X| ≤ (C(k−1,2) + k − 1)·#occurrences` | `PCLower.nb_card_leX` | none |
| **Lemma G plus one clause**: no PC refutation of degree `≤ D` of the canonical CNF plus `C0` | `PCLower.lemmaGX` | as above for all `1 ≤ |T| ≤ s`, `C0` on the variables of `j0`, implied by `Q`; `24(C(k−1,2) + k − 1)·L ≤ s` for sets of `≤ max(D, k)` variables |
| the condition `hQ` for a unit literal `x_{S j0 p0} = c` and for a forbidden pattern `x_{S j} ≠ z` | `PCLower.unit_hQ`, `PCLower.pattern_hQ` | `P` 2-stifled |
| `unsel L`: the clause "lesson `L` is not selected" (`x_v = c` for `(v, c)`, `x_{S j} ≠ z` for `(j, z)`); `ψ(s_L)` is its clause polynomial | `unsel_sat_iff`, `psiL_eq_clausePoly` | none |
| canonical `maj5` CNF plus `unsel L` has PC degree `> a` | `pcHardX_of` | `Expands S s`, occurrence bound `HeavyOK S a ⌊s/240⌋`, `s ≥ 2`, `a ≥ 5` |
| the same on random wirings, `a = ⌊n/(240MΛ')⌋` | `pcHardX_random` | `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 1200MΛ'`; exceptional fraction `(128K⁴ + 480MΛ')/n` |
| an exact cover of `E(S, y)` is the cover of the solution `x_v = s_{A_v}` | `exact_var`, `exact_con`, `exact_eq_betaL`, `exact_sol` | none |
| deniability in `ind W` is an exact cover of the gadget ports avoiding the lesson, using no lesson with an extra port | `deniable_ind_iff`, `deniable_iff_coverX` | `t = 1`, `C ≥ 1`, `SticksOut R` |
| **presence is frozenness**: `L0` undeniable iff every solution selects it | `undeniable_iff_frozen` | `t = 1`, `C ≥ 1`, `SticksOut R` |
| presence iff the certificate CNF `presCNF` is unsatisfiable | `presCNF_sat_iff`, `undeniable_iff_presCNF_unsat` | same |
| the honest past (cover of `x*`, further lessons blocked) lives `ind W` | `lived_honest`, `lived_of_cover` | `x*` a solution |
| **transfer**: degree-`D` PC refutation of `presCNF` gives a degree-`k·max(D, 2)` PC refutation of the canonical CNF plus `unsel L0` | `pres_to_canon` | `k ≥ 1` |
| width `16 + r0` and `2n + 16m + q` variables for `maj5` | `presCNF_width`, `nX_maj5` | at most `r0` further lessons through each gadget port |
| absence of every further lesson: in the curriculum, the retraining without it lives the same state, an extra port reads 0 and certifies non-writing for every history | `absence_natural` | `SticksOut R`, `x*` a solution |
| the zero-port reader is exact and certifies exactly the further lessons | `zero_port_natural` | `C ≥ 1`, `SticksOut R` |
| **the combination on random wirings** | `presence_typical_random` | `m ≤ Δn`, `Δ ≥ 1`, `128 + 8r0 ≤ ⌊a/5⌋` |

`presence_typical_random` in words. Let `K = 4e⁵Δ`, `M = ⌈64K⁴⌉`, `Λ' = ⌈960eM + 20eΔ⌉ + 4`,
`a = ⌊n/(240MΛ')⌋`, and let `r0` satisfy `128 + 8r0 ≤ ⌊a/5⌋`. For all but a
`(128K⁴ + 480MΛ')/n` fraction of the `maj5` wirings `S` (independent uniform injective 5-scopes),
for every hidden point `x*`, every lesson `L0` of `E(S, y)` with `y = maj5(x*_{S j})`, every
family `R` of `q` further lessons on the gadget ports and `r` extra ports with `SticksOut R` and at
most `r0` of them through each gadget port, and every cap `C ≥ 1` of the guarded learner at
`t = 1`:
1. the honest past lives the state "one dose on every gadget port, extra ports at 0";
2. `L0` is undeniable iff it is frozen, iff `presCNF` is unsatisfiable;
3. every Res(⊕) refutation of `presCNF` (a Res(⊕) proof that `L0` is present) has at least
   `exp(⌊a/5⌋² / (2048(2n + 16m + q)))` lines;
4. every further lesson has the one-port absence certificate of `absence_natural`.

For a frozen `L0` the certificate CNF is unsatisfiable and item 3 is a genuine lower bound; for a
non-frozen `L0` the lesson is deniable and no presence certificate exists. With `q = 0` (no further
lessons) the statement is Route B on `E(S, y)` alone.

## Proof route

**The certificate CNF.** `presCNF S R L0` has one variable per lesson of `E(S, y) + R`; for every
gadget port the covering clause and the pairwise packing clauses over all lessons through it
(further lessons included); for every lesson with an extra port the unit clause `¬s_L` (that port
reads 0); and the unit clause `¬s_{L0}`. Its satisfying points are the exact covers of the state
that avoid `L0` (`presCNF_sat_iff`), which are the lived pasts of the curriculum without `L0`
(`deniable_iff_coverX`).

**Transfer (`pres_to_canon`).** Substitute `s_L ↦ ψ(L)` for gadget lessons (as in
`gadget_to_canon`) and `s_R ↦ 0` for further lessons. Gadget-port clauses are handled exactly as in
`gadget_to_canon` (`bool_complete` at `u_v`, `local_complete` at `q_j` and `(j, i, b)`), because a
point that selects no further lesson is exact at a gadget port iff its gadget part is
(`exactX_of_exact`). The unit clauses `¬s_R` become `0`-valued on the cube (`bool_complete`). The
unit clause `¬s_{L0}` becomes `ψ(L0)`, which is literally the clause polynomial of `unsel L0`
(`psiL_eq_clausePoly`), an axiom of the target system. This is the restriction `s_R := 0` of the
plan, carried out inside the PC transfer: the Res(⊕) bound is applied to the full certificate CNF,
further-lesson variables included.

**Lemma G plus one clause (`lemmaGX`).** The frame `gFrameX` strengthens constraint `j0` to
`P(x_{S j0}) = y_{j0} ∧ Q(x_{S j0})`. Its clusters fix four of the five positions of `j0`
(positions `i ≠ p0` left free) and three of the five positions of every other constraint. For a
unit literal on position `p0` of `j0`, fixing `x_v = c` and three positions to `y_{j0}` forces both
conditions (`unit_hQ`); for a forbidden pattern `z`, three positions set to `y_{j0}` and a fourth
set against `z` force both (`pattern_hQ`). In the counting of Claim 1 (`bd_card_geX`):
- a constraint with at least `k − 2` unique positions ("good") gives a boundary cluster as in
  `lemmaG`, except possibly `j0`, which needs `k − 1` unique positions including `p0`; at most one
  cluster is lost, and from `4|N(T)| ≥ (4k − 5)|T| + 1` the good constraints number at least
  `(|T| + 1)/6`;
- at least one cluster always exists: if not, every constraint other than `j0` has at most `k − 3`
  unique positions and `j0` at most `k − 1`, which forces `|T| ≤ 3`, then (by integrality)
  `|N(T)| ≥ (k − 1)|T|` and `|T| ≤ 2`; `|T| = 1` contradicts `uniq_single` and `|T| = 2`
  contradicts the symmetry `uniq_pair_card`.
Hence `|bd T| ≥ max(1, g − 1) ≥ g/2 ≥ |T|/12`. The criterion `mn_no_refutation` (unchanged) then
applies with `δ = 1/12` and overlap `C(4,2) + 4 = 10`.

The expansion hypothesis is the one of `lemmaG_forcing3` (`Expands`: `4|N(T)| > 15|T|`). The
obstruction one might expect (an additive loss in the boundary, which breaks local satisfiability
of small sets) does not occur: the exceptional constraint costs one cluster, and small sets are
handled exactly.

**Random wirings (`pcHardX_random`).** Same union bound as `pc_hardness_random`, with the
occurrence threshold `⌊s/240⌋` instead of `⌊s/72⌋` (the boundary constant halves and the overlap
grows from 6 to 10), hence `Λ' = ⌈960eM + 20eΔ⌉ + 4` and the fraction `(128K⁴ + 480MΛ')/n`.

**Combination.** Outside the exceptional set, a refutation of `presCNF` over `ZMod 2` in degree
`⌊a/5⌋` would give a refutation of the canonical CNF plus `unsel L0` in degree
`5·⌊a/5⌋ ≤ a`, contradicting `pcHardX_random`. `pangDegreeSize_holds` applies with width
`16 + r0` and `⌊a/5⌋ ≥ 8(16 + r0)`. A variable lesson whose variable lies in no scope is not frozen
(flip the variable); then `presCNF` is satisfiable and no refutation exists.

## Measured: how many lessons of the honest cover are frozen

`natural/receipts/frozen_lessons.py` (output `frozen_lessons.txt`): planted `maj5` instances with
`m = round(Δn)` independent uniform injective 5-scopes, exact solution sets by enumeration of all
`2^n` points. A cover lesson is frozen iff every solution agrees with `x*` on its variable (variable
lesson) or on its whole scope (constraint lesson). Counts of frozen lessons among all lessons of
the honest covers (`n + m` per instance):

| n | Δ | instances | frozen / cover lessons | instances with a unique solution |
|---|---|---|---|---|
| 16 | 1.0 | 200 | 2032 / 6400 | 6 |
| 16 | 1.5 | 200 | 5432 / 8000 | 78 |
| 16 | 2.0 | 200 | 8023 / 9600 | 128 |
| 16 | 3.0 | 200 | 11812 / 12800 | 176 |
| 16 | 4.0 | 200 | 15743 / 16000 | 195 |
| 20 | 1.0 | 100 | 1473 / 4000 | 5 |
| 20 | 1.5 | 100 | 3645 / 5000 | 25 |
| 20 | 2.0 | 100 | 5337 / 6000 | 58 |
| 20 | 3.0 | 100 | 7737 / 8000 | 90 |
| 20 | 4.0 | 100 | 9892 / 10000 | 97 |
| 24 | 1.0 | 40 | 560 / 1920 | 0 |
| 24 | 1.5 | 40 | 1741 / 2400 | 12 |
| 24 | 2.0 | 40 | 2425 / 2880 | 19 |
| 24 | 3.0 | 40 | 3789 / 3840 | 37 |
| 24 | 4.0 | 40 | 4800 / 4800 | 40 |

At `Δ ≥ 2` most lessons of the honest cover are frozen at these sizes, and at `Δ = 4` nearly all
are. At `Δ = 1` a minority is frozen (variables in no scope, or in few, are free).

## Constants

At `Δ = 1`: `M ≈ 7.9·10¹²`, `Λ' ≈ 2.1·10¹⁶`, `MΛ' ≈ 1.65·10²⁹`. The hypothesis
`128 + 8r0 ≤ ⌊a/5⌋` needs `n ≥ 153600·MΛ' ≈ 2.5·10³⁴` already for `r0 = 0`; the size bound is
`exp(c·n)` with `c ≈ 6.9·10⁻⁷⁰` for `m = n`, `q = 0`. As in `PresenceHard.lean` only the asymptotic
form `exp(Ω(n))` has content.

## Scope and what remains designed

- **Proof system.** The bound is for Res(⊕) refutations of the stated CNF `presCNF`. Extension
  variables and stronger systems are not covered.
- **Which lessons are hard.** Exactly the frozen lessons of the honest cover (the undeniable
  ones). The theorem does not prove that frozen lessons exist or are a majority for large `n`; the
  table above measures their share at `n ≤ 24` only.
- **Designed.** The curriculum is still the indicator-gadget curriculum of a planted `maj5`
  instance: its lessons and ports are built from the instance. The further lessons must stick out
  of the gadget ports (a lesson inside the gadget ports that is not a gadget lesson could create
  new exact covers and is excluded), and the bound needs at most `r0 ≤ ⌊a/5⌋/8 − 16` of them
  through each gadget port; the variable count `2n + 16m + q` enters the exponent, so `q` must be
  `O(n)` for an `exp(Ω(n))` statement.
- **Absent gadget lessons.** The gadget lessons outside the honest cover are unwritten too, but
  all their ports read 1: they have no zero port and no one-port certificate (`zero_port_natural`).
  The cheap absence certificates are those of the further lessons.
- **Targets.** `y` is planted, so the instance is satisfiable and presence is a statement about
  frozen lessons, not about unsatisfiability.
- **Model.** Scopes are independent uniform injective 5-tuples (as in `LemmaGRandom.lean`); the
  measurement uses the same model.

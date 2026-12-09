# SwitchRandom.lean: random 3-port curricula have a rigid past

Build: `lake build SwitchRandom` in this folder (Lean v4.35.0, Mathlib v4.35.0,
`warningAsError = true`). `SwitchRandom` is added to `lakefile.toml` (lib + default target) and
to `Audit.lean` (import + `auditedModules`). The build has no `sorry`, and the full `lake build`
audit reports "8093 declarations checked; only propext, Classical.choice, Quot.sound".

## Setting

`SwitchRadius.lean` assumes `LessonExpanding k c s`. This file proves that hypothesis, with
`k = 3` and `s` linear in `n`, for almost every random curriculum, and restates the conclusions
of `SwitchRadius.lean` without hypotheses on the curriculum.

New definitions (namespace `M2`):

- `Wiring3 n m := Fin m → (Fin 3 ↪ Fin n)`: `m` injective 3-tuples of ports, all equally likely.
- `lesson S j`: the three ports of tuple `j`; `curr S := List.ofFn (lesson S)`: the curriculum.
- `nbhd3 S T`: the ports covered by the lessons in `T`.
- `Expands3 S s`: every set `T` of `1 ≤ |T| ≤ s` lessons has `7|T| < 4|N(T)|`. This is
  `(4k − 5)|T| < 4|N(T)|` at `k = 3`, the inequality of `Statement.Expanding` and of
  `LessonExpanding 3`.
- `PastRigid S s`: the conclusions of `switch_radius`, `secret_perm_or_far` and `denial_far`
  for `curr S` at radius `s`.
- Constants: `Kc3 Δ = 2e³Δ`, `Mc3 Δ = ⌈32·Kc3(Δ)⁴⌉`.

## Proved in Lean

| statement | Lean | hypotheses |
|---|---|---|
| lessons have 3 ports | `card_lesson`, `curr_card` | none |
| number of wirings, of wirings inside a box | `card_wiring3`, `card_boxed3` | none |
| a box `T → R` has probability at most `(|R|/n)^{3|T|}` | `card_boxed3_le` | `n ≥ 1` |
| one union-bound term is at most `32K⁴/n · t/2^t` | `term3_le` | `m ≤ Δn`, `Δ ≥ 1`, `32K⁴t ≤ n` |
| at most `64K⁴/n · #wirings` wirings fail `Expands3 S s` | `card_not_expands3_le` | `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 1`, `32K⁴s ≤ n` |
| the same for any random wiring `W ω` whose boxes have probability `≤ (|R|/n)^{3|T|}` (used by `RegularRandom.lean`) | `card_not_expands3_le_of_box` | as above, plus the box bound |
| an expanding wiring has distinct lessons | `curr_nodup` | `Expands3 S s`, `s ≥ 2` |
| an expanding wiring gives an expanding curriculum | `lessonExpanding_curr` | `Expands3 S s` |
| an expanding wiring has a rigid past | `pastRigid_of_expands` | `Expands3 S s`, `s ≥ 2` |
| all but `64K⁴/n · #wirings` wirings have a rigid past at `s = ⌊n/M⌋` | `card_not_pastRigid_le` | `m ≤ Δn`, `Δ ≥ 1`, `n ≥ 2M` |
| the exceptional fraction `64K⁴/n` tends to 0 | `exceptional_fraction3_tendsto` | none |

`card_not_pastRigid_le` in words: let `m ≤ Δn`, `Δ ≥ 1`, `K = 2e³Δ`, `M = ⌈32K⁴⌉`, `n ≥ 2M`
and `s = ⌊n/M⌋`. For all but a `64K⁴/n` fraction of the `(n)₃^m` wirings:
1. every switch of the curriculum has more than `s` lessons;
2. for every state `w`, two lived secrets of `w` are the same family, or each has more than
   `s/2` lessons outside the other;
3. for every state `w`, every denial of a lesson `T` of a lived secret `P` of `w` (counter model
   of `Deniability.lean`, threshold 1, cap 1, one dose on `w`) is an exact cover `Q` of `w`
   without `T` such that more than `s/2` lessons of `P` are not in `Q`.

## Proof route

**First moment (`card_not_expands3_le`).** This is the count of `card_not_expands_le`
(`HardHalfExpansion.lean`) with 5 ports replaced by 3 and `15/4` by `7/4`. A wiring that fails
`Expands3 S s` has a set `T` of `t ≤ s` lessons with `|N(T)| ≤ ρ = ⌊7t/4⌋`, so it lies in a box
"lessons of `T` read only ports of `R`" for some `R` of size `ρ`. The union bound gives
`C(m,t)·C(n,ρ)·(ρ/n)^{3t}`. With `C(a,b) ≤ (a/b)^b e^b` and `3t = ρ + t + q`, `q = 2t − ρ ≥ t/4`,
the term is at most `(2e³Δ)^t (ρ/n)^q ≤ (K⁴·2t/n)^q`. When `32K⁴t ≤ n` the base is at most
`1/16`, so the term is at most `32K⁴t/(n·2^t)`, and `∑ t/2^t ≤ 2` gives `64K⁴/n`. The exponent
of the bad event is `3t − t − 7t/4 = t/4`, the same as `5t − t − 15t/4` in the 5-port count, so
the 5-port proof ports with new constants. The generic lemmas `descFactorial_mul_pow_le`,
`choose_le_exp` and `sum_Icc_div_two_pow_le` are reused from `HardHalfExpansion.lean`.

**Bridge (`curr_nodup`, `lessonExpanding_curr`).** Two equal lessons `i ≠ j` give
`T = {i, j}` with `|N(T)| = 3`, and `7·2 < 4·3` fails. A sub-multiset `X <+~ curr S` is a
permutation of `map lesson l` for a sublist `l` of `finRange m`. The list `l` has no duplicates,
so `T = l.toFinset` has `|T| = |X|` and `bigU X = N(T)`.

**Headline.** `pastRigid_of_expands` applies `switch_radius`, `secret_perm_or_far` and
`denial_far` with `k = 3`. With `s = ⌊n/M⌋`, `M·s ≤ n` gives `32K⁴s ≤ n`, and `n ≥ 2M` gives
`s ≥ 2`.

## Not formalised

- **Model difference.** The Lean model draws `m` independent uniform injective 3-tuples: two
  lessons may coincide, and the exceptional set contains every wiring with a repeated lesson
  (expansion excludes repeats). The experiments in `natural/` use `c·n` distinct random 3-sets.
  The two models differ by conditioning on distinct lessons; the transfer is not formalised.
- **Constants.** `M = ⌈32·(2e³Δ)⁴⌉ ≈ 8.3·10⁷·Δ⁴`, so the statement applies from
  `n ≈ 1.7·10⁸·Δ⁴` with radius `s ≈ n/(8.3·10⁷·Δ⁴)`. The theorem says nothing at the sizes of the measured
  radii (`natural/receipts/minrad.py`, n ≤ 90). The constants are not optimised.
- **Hardness.** The theorem bounds the size of every collision, not the time to find one.

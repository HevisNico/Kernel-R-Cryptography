# Pang's degree–size relation (p = 2, r = 1): proved, through Attia Ahmed's formalisation

Status: `PangDegreeSize` (the exact statement in `LemmaGScaffold.lean`) is a theorem,
`PCLower.pangDegreeSize_holds` in `PangBridge.lean`. The build passes with warnings as errors.
The audit checks 7329 declarations, including the imported `ResXor` modules, and finds only
`propext`, `Classical.choice` and `Quot.sound`.

## Source

Pang, *A degree–size relation for resolution over polynomials*, arXiv:2610.00837, Thm 1.1 (a
preprint, not refereed). Attia Ahmed proved it in Lean 4 at p = 2, r = 1:
github.com/Attia-Ahmed/resxor-degree-size, commit `108c04e`, Apache-2.0. The main theorem is
`ResXor.pangThm11_dag`. The repository also has `pangCor13_sharp_dag`, a sharper D²/(64n) form.

The dependency is pinned in `lakefile.toml` (`[[require]] name = "ResXor"`, rev
`108c04ea7b08d37238e356bbbbeb05ec39836fed`) and in `lake-manifest.json`. Its code is not copied
into this repository, so its licence and attribution stay with it. It builds unchanged against
this package's Mathlib (v4.35.0; Ahmed pins an earlier Mathlib commit on v4.35.0-rc4). The only
messages are two deprecation warnings, and `warningAsError` applies to this package only.

## The bridge (`PangBridge.lean`)

There are two mismatches. Ahmed's clauses are lists of `LinEq`, and his refutations are
`PangDag`/`PangSeq` sequences. His PC is `StdPCDerivable D (QF F)`, whose axioms are the
Boolean axioms and the multilinear clause polynomials.

1. **Proofs: size factor 1.** Ahmed's `PangDag` can remove a duplicate equation only one at a
   time (`contract`). Translating a set-based `lin` step would therefore cost up to the clause
   width in lines, and that width is not bounded by the proof size. The bridge avoids
   translating proofs. It runs Ahmed's simulation (Pang's Prop. 5.1) directly on `ResLin`,
   using his lemmas `transfer`, `good_axiom`, `good_of_sub` and `good_of_one_mem`.
   `good_lincomb'` is his `good_lincomb` with membership hypotheses in place of the list shapes
   `e :: C`, `r :: (C ++ C')`. The approximators of his `common_annihilator` are indexed by
   `l.map toL`, which has exactly `l.length` lines, so the bound holds for the `ResLin` size
   itself (`resLin_simulate`).
2. **PC.** `std_to_pc` shows that every `StdPCDerivable D (QF (axList Ax)) p` is a
   `PCDerivable (clausePoly _ '' Ax) D p`. Each clause axiom of Ahmed's equals our
   `clausePoly C` on the cube (`falsePoly_toL`), and `bool_complete` derives their difference.
   So `¬ PCRefutes (clausePoly _ '' Ax) D`, which is what Lemma G gives, implies
   `¬ StdPCDerivable D (QF F) 1`.
3. **The theorem.** `pangDegreeSize_holds` repeats Ahmed's `pang_lower_bound` with `ResLin`.
   It uses his parameters K = ⌊D/4⌋, t = ⌊D/8⌋, `param_bound`, `eta_ge`,
   `exists_pseudoIdeal` and `one_mem_of_unsat` (for D ≥ n + w).

## Unconditional corollaries

- `PCLower.resLin_hardness_random_unconditional`: for uniform random 5-wirings, every 3-forcing
  P (e.g. maj5) and every y, every Res(⊕) refutation has size ≥ exp(⌊n/(72MΛ)⌋²/(2048n)),
  except on a (128K⁴ + 144MΛ)/n fraction of wirings.
- `MajXor.resLin_ext_random_unconditional`: the same for the learner's extended CNF of MAJ5∘XOR₃
  on random 15-wirings, with bound exp(⌊n/(1092MΛ)⌋²/(2048(n+5m))).
- `MajXor.resLin_ext_expanding_unconditional`: the fixed-expander form.

On bounded-degree expanders, exp(Ω(n)) also has an independent second proof by Braun's
criterion (`resLin_braun_expanding_lin`, `ReslinUnconditional.md`).

## Note on a direct re-proof (not pursued)

Before Ahmed's formalisation was known, we planned a direct formalisation. For p = 2, Pang's
rank-retention step (Lemma 3.1 with Cor. 3.5, the only place where Schwartz–Zippel with
multiplicities, Frobenius descent and base change appear) has an elementary proof by induction
on the number of generators g₁, …, g_s. Write Y(q) = {f ∈ X : P·q·f ∈ C_D} and
X₀ = X ∩ Y(g_s). Then

- dim X − dim(X ∩ Y(q)) ≥ [dim X₀ − dim(X₀ ∩ Y(q′))] + [dim X − dim(X ∩ Y(g_s q))],
  using Y(q) + Y(g_s) ⊆ Y(g_s q);
- Y(g_s q′) ∩ Y(g_s(q′ + g_s)) ⊆ Y(g_s²) = Y(g_s), so one of q′, q′ + g_s retains half.

This gives ∃ q ∈ span(g) with codim Y(q) ≥ ½ codim ∩ᵢ Y(gᵢ), using only absorption within
degree a + K + 2 ≤ D. It was not needed and is not formalised here.

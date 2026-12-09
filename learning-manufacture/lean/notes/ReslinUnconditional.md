# DAG-like Res(⊕) without Pang's relation (Braun's method)

Date: 2026-12-09. Lean, no `sorry`, standard axioms only (`Audit.lean`). No named hypothesis.

## What is proved

| Theorem | Formula | Wirings | Bound |
|---|---|---|---|
| `resLin_braun_expanding` (`BraunMain.lean`) | canonical CNF, every 3-forcing P (maj5) | fixed wiring, `Expands S s`, variable degree ≤ d₀ | exp((h−1)k²/n) ≤ 2(3·size + 32m) |
| `resLin_braun_random` (`BraunMain.lean`) | same | uniform `(n)₅^m` wirings, all but a 128K⁴/n + e·n·2^−(d₀+1) fraction | same |
| `resLin_ext_braun_expanding` (`BraunMajXor.lean`) | learner's extended CNF of MAJ5∘XOR₃ | fixed 15-wiring, \|N(T)\| ≥ 55\|T\|/4, degree ≤ d₀ | same |
| `resLin_ext_braun_random` (`BraunMajXor.lean`) | same | uniform `(n)₁₅^m` wirings, all but 448K₁₅⁴/n + e·n·2^−(d₀+1) | same |

The parameters h, k ≥ 1 must satisfy: 72d₀·k(max(2h+5, 4h+1)+1) ≤ s (1092d₀ at arity 15), 360d₀ ≤ s
(16380d₀), h(k+1)+1 ≤ n, and with ρ = 4^ar·(ar·d₀)² (ar = 5 or 15), z = ρ²k/n ≤ 1/4 and 64mz² ≤ 1.

**Exponents.** With d₀ = O(1), s = Θ(n), m = Θ(n): k = Θ(√n), h = Θ(√n), so every refutation has
size **exp(Ω(√n))** (deterministic theorems). For uniform random wirings the maximum degree is not
bounded; d₀ = 2log₂n + O(1) makes the exceptional fraction O(1/n), and the size is
**exp(Ω(√n / log⁵ n))**. The exp(Ω(n)) bounds `resLin_hardness_random` and `resLin_ext_random` still
assume `PangDegreeSize`.

## The chain

1. **Braun's criterion** (`BraunPort/`, vendored MIT code of K. Braun, arXiv:2609.23015, Thm 7.1):
   a degree-k space U meeting the degree-B consequences of the CNF only in 0, B = k(max(2h+w,4h+1)+1),
   gives dim U ≤ (3S+|J|)·C(n−h(k+1)−1+k, k) for every Res(⊕) DAG with S lines.
2. **Separation** (`BraunSep.lean`): Mikša–Nordström's operator R fixes every multilinear monomial
   with empty MN support and kills every derivable line, so good monomials span such a U
   (`Frame.mn_separated`, `braun_mn_bound`).
3. **L1, L2** (`BraunResLin.lean`): `ResLin` refutations are Braun `AffineDAG`s with the same number
   of lines (`resLin_affineDAG`); the canonical clause polynomials are frame-local (`canon_hAx`).
4. **L3** (`BraunMajXor.lean`): for the extended CNF, the block parities z are substituted by
   x-parities at the Res(⊕) level (`resLin_ext_pullback`); check clauses become tautologies, main
   clauses become width-5 parity clauses on 15 x-variables (`extA_hAx`).
5. **L4, union bound** (`BraunDensity.lean`): a k-set with nonempty MN support contains ≥ max(2, ⌈r/2⌉)
   variables of a connected constraint set of size r (`bad_subset`); connected sets are counted by
   covering walks (`walk_of_conn`, `card_walks`); at most 32mz²·C(n,k) k-sets are bad (`card_bad_le`).
6. **L5**: C(N',k)·n^k ≤ C(n,k)·N'^k turns the criterion into exp((h−1)k²/n).

## What remains

- **exp(Ω(n)) unconditionally**: the full density lemma (Harris/FKG for the decreasing event
  "no constraint covered", then local LYM and Chernoff) would allow k = Θ(n). Not done.
- The union bound loses because pairs of constraints sharing variables can be covered by two hits,
  which forces k = O(√n).

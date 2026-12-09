# DAG-like Res(⊕) without Pang's relation (Braun's method)

Date: 2026-12-09. Lean, no `sorry`, standard axioms only (`Audit.lean`, 6689 declarations). No named hypothesis.

## What is proved

Let a = ρ², ρ = 4^ar·(ar·d₀)² (a = (1024(5d₀)²)² at ar = 5, a = (4^15(15d₀)²)² at ar = 15).

| Theorem | Formula | Wirings | Bound |
|---|---|---|---|
| `resLin_braun_expanding_lin` (`BraunLinearMain.lean`) | canonical CNF, every 3-forcing P (maj5) | fixed wiring, `Expands S s`, variable degree ≤ d₀, m ≤ Δn | exp(n/(128Δa²M²)) ≤ 2(3·size + 32m) |
| `resLin_braun_random_lin` (`BraunLinearRandom.lean`) | same | uniform `(n)₅^m` wirings, all but a 128K⁴/n + e·n·2^−(d₀+1) fraction | same |
| `resLin_ext_braun_expanding_lin` (`BraunLinearRandom.lean`) | learner's extended CNF of MAJ5∘XOR₃ | fixed 15-wiring, \|N(T)\| ≥ 55\|T\|/4, degree ≤ d₀ | same |
| `resLin_ext_braun_random_lin` (`BraunLinearRandom.lean`) | same | uniform `(n)₁₅^m` wirings, all but 448K₁₅⁴/n + e·n·2^−(d₀+1) | same |
| `resLin_braun_linear`, `resLin_ext_braun_linear` | parametric | fixed | exp((h−1)(k−w)²/n) ≤ 2C(k,w)(3·size + 32m) |
| `resLin_braun_expanding`, `resLin_braun_random`, `resLin_ext_braun_*` (`BraunMain.lean`, `BraunMajXor.lean`) | earlier, union-bound density | | exp((h−1)k²/n) ≤ 2(3·size + 32m), k = O(√n) |

Conditions of the `_lin` theorems: naturals M, h ≥ 2 with h − 1 ≥ 1024Δa²(1 + ln M),
c₁d₀(4h+2)·n ≤ 64Δa²M·s (c₁ = 72 at arity 5, 1092 at arity 15), c₂d₀ ≤ s ≤ n (c₂ = 360, 16380), n ≥ 64Δa²M².

**Exponents.**
- Deterministic: with d₀ = O(1), m ≤ Δn and s ≥ n/σ, the conditions on M and h do not depend on n
  (M/(1+ln M) ≥ c·d₀σ with c slightly above 72·4096/64 = 4608 at arity 5, and h = ⌈1024Δa²(1+ln M)⌉ + 1), so every refutation has
  size **exp(n/(128Δa²M²)) = exp(Ω(n))**.
- Uniform random wirings: s = ⌊n/(64K⁴)⌋ (σ = 64K⁴, K = 4e⁵Δ) and d₀ = 2log₂n + O(1), which makes
  the exceptional fraction O(1/n). Then M = Θ(d₀ log d₀) and a² = Θ(d₀⁸), so the size is
  **exp(Ω(n / (d₀¹⁰ log² d₀))) = exp(Ω(n / (log¹⁰ n · (log log n)²)))** (Δ fixed). Same at arity 15.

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
5. **L4 at linear size** (`BraunLinear.lean`), by alteration:
   - a set with nonempty MN support contains a *witness*: max(2, ⌈r/2⌉) variables of N(T) for a
     connected constraint set T of size r ≤ s, given as a covering walk (`bad_has_wit`, reusing
     `exists_component`, `hits_of_contained`, `need_le_hits`, `walk_of_conn` from `BraunDensity.lean`);
   - double counting over covering walks: the k-sets contain at most 32mz²·C(n,k) witnesses in total,
     z = ρ²k/n ≤ 1/4 (`sum_wcount_le`);
   - Markov: at least half of the k-sets contain ≤ w witnesses when 64mz² ≤ w+1; deleting a hitting
     set of the witnesses (`exists_hitting`) leaves a good (k−w)-set, and each good (k−w)-set lies in
     C(n−k+w, w) k-sets; with C(n,k)C(k,w) = C(n,k−w)C(n−k+w,w) this gives
     **`card_good_ge`: C(n, k−w) ≤ 2·C(k,w)·#{good (k−w)-sets}**;
   - `choose_le_exp`: C(k,w) ≤ e^{w(1 + ln(k/w))}. With w = Θ(k²/n) the density is
     C(n,k')·e^{−O((k²/n)·log(n/k))}, i.e. e^{−A k²/n} at k = Θ(n) with A depending on k/n.
   This replaces the planned Harris/FKG + local LYM + Chernoff route; it is weaker by the factor
   log(n/k) in the exponent, which is a constant at k = Θ(n).
6. **L5** (`BraunLinearMain.lean`): `exp_bound_of_good'` turns the criterion into
   exp((h−1)k'²/n) ≤ 2C(k,w)·Lc; `lin_params` chooses w = ⌊n/(64Δa²M²)⌋, k = Mw and checks all
   hypotheses; `exp_pay` pays C(k,w) out of the exponent.

## What remains

- **exp(Ω(n)) on uniform random wirings** without the polylog loss: the loss comes from the maximum
  variable degree d₀ = Θ(log n), which enters Braun's occurrence condition (|nb X| ≤ 6d₀|X|) and the
  neighbour count ρ. A version tolerating a few high-degree variables (or a bounded-degree random
  model) would give exp(Ω(n)) there; until then exp(Ω(n)) for uniform wirings comes only through Pang's relation, now
  machine-checked (`resLin_hardness_random_unconditional`, `PangBridge.lean`).
- Constants are astronomical (a² ≈ 4.3·10¹⁷·d₀⁸ at arity 5).

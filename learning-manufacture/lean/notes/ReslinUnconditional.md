# DAG-like Res(⊕) without Pang's relation (Braun's method)

Date: 2026-12-09. Lean, no `sorry`, standard axioms only (`Audit.lean`, 7015 declarations). No named hypothesis.

## The statement file (`Statement.lean`, proofs in `StatementProof.lean`)

`Statement.lean` is the file a referee should read. It contains only textbook definitions,
the explicit constants, and theorem statements whose proofs are one line, `by exact` a theorem
of `StatementProof.lean`. The definitions of `Statement.lean` unfold to exactly the hypotheses
of those theorems, so the kernel checks that the two match. Both files are in `Audit.lean`.

**Definitions.** A clause is a finite set of literals `(v, b)`, read as `x_v = b`, and a CNF is
a set of clauses. A wiring `W : Fin m → (Fin k ↪ Fin n)` has `m` constraints, each an injective
map. `cspCNF P W b` is the canonical CNF of the CSP `P(x_{W j}) = b_j`: one clause per constraint
`j` and per local assignment `z` with `P z ≠ b_j`. `cspCNF_sat_iff` proves that it encodes the CSP.
The other definitions are `nbr W T` = N(T), `Expanding W s` (every T with 1 ≤ |T| ≤ s has
4|N(T)| > (4k−5)|T|, i.e. |N(T)| > 3.75|T| at k = 5), `DegreeLE W d`, and `ThreeForcing P` (any
3 positions can be fixed so as to force either output value).

**Proof system.** `IsAffineRefutation F L` is defined over lines `L i`, which are linear clauses:
finite sets of affine forms g : 𝔽₂ⁿ → 𝔽₂, read as ∨ (g(x) = 1). Each line must be either
(i) implied on 𝔽₂ⁿ by a single clause of `F`, or (ii) implied by the conjunction of two earlier
lines, and some line must be empty. Braun's `AffineDAG` (`BraunPort/AffineDAGRegistry.lean`) has
four rules: initial, semantic weakening, resolution on an affine form, and the binary semantic
rule. Each of them is an instance of (i) or (ii). Conversely, an `IsAffineRefutation` is an
`AffineDAG` whose initial clauses are implied by clauses of `F`, and Braun's criterion accepts
exactly such initial clauses (the `cover` hypothesis of `braun_mn_bound`). So the system is
Braun's AffineDAG (`affineDAG_isRefutation` gives one direction, `StatementProof.affRef_dag`
the other). It contains DAG-like Res(⊕) without loss of size: `resLin_isRefutation` turns every
`PCLower.ResLin` refutation into an affine refutation with the same number of lines.

**Constants** (σ ≥ 1 with n ≤ σ s, d = degree bound, m ≤ Δn):

- A = Δ(1024(5d)²)⁴
- B = 4620 dσ
- M = ⌈2B ln(2B)⌉ + 2
- `rate` c = 1/(128AM²)
- `N0` = 64AM²
- K = 4e⁵Δ

Inside the proof, h = ⌈1024A(1 + ln M)⌉ + 1, and the tangent bound ln M ≤ M/(2B) + ln(2B) − 1
gives B(1 + ln M) ≤ M, which is the condition of `lin_params`.

| Theorem | Statement |
|---|---|
| `affine_lower_bound` | 3-forcing P, 1 ≤ m ≤ Δn, degree ≤ d, `Expanding W s`, n ≤ σs, n ≥ N₀(d,Δ,σ): every refutation of size S has exp(c·n) ≤ 6S + 64m |
| `affine_lower_bound_random` | uniform wirings, d + 1 ≥ 20eΔ, n ≥ N₀(d,Δ,128K⁴): all but a 128K⁴/n + e·n·2^−(d+1) fraction are `HardWiring` with rate c(d,Δ,128K⁴) |
| `affine_size_expander` / `_asymp` | **(a)** for n ≥ `NExp d Δ σ` = ⌈max(N₀, 2(ln(256Δ/c)+5)/c)⌉, every refutation has size ≥ exp(c·n/2), so ∃ c > 0, ∃ N, ∀ n ≥ N, size ≥ exp(c·n) |
| `affine_size_random` / `_asymp` | **(b)** for n ≥ `NRand Δ`, 1 ≤ m ≤ Δn: at most a (128K⁴+3)/n ≤ 1/2 fraction of wirings have a refutation of size < exp(c_R·n/ln¹²n), c_R = 1/(2Γ) |

In (b) the degree cut-off d₀ = 2(⌊log₂ n⌋ + 1) + ⌈55Δ⌉ is chosen inside the proof, so the only
hypothesis is n ≥ N. With it, n·e·2^−(d₀+1) ≤ e/n ≤ 3/n (`frac_le`), and d₀ ≤ 4 ln n once
ln n ≥ 3 + 50Δ (`d0_le`). Further constants:

- μ = 36960σ(ln(36960σ) + 1) + 3 with σ = 128K⁴
- Γ = 128Δ·25600⁴·4⁸·μ², so that 128AM² ≤ Γ ln¹²n (`rate_le`)
- `NRand Δ` = max(⌈(Γ(ln(128Δ)+7)·260¹³)^{20/19}⌉, ⌈e^{3+50Δ}⌉, ⌈2(128K⁴+3)⌉)

The first term of `NRand` comes from ln n ≤ 260·n^{1/260}.

**From which n the bounds bite (Δ = 1, so m ≤ n).** σ = 128K⁴ ≈ 1.59·10¹³.

- `NRand 1` ≈ **10^100.9**. This is the N proved in Lean for (b), with Γ ≈ 10^63.3 and
  c_R ≈ 10^−63.6.
- The non-asymptotic theorem `affine_lower_bound_random` is sharper. Its hypothesis
  n ≥ N₀(d₀(n), 1, σ) holds from n = 2^283 ≈ **10^85.2** (d₀ = 623). There the rate is
  ≈ 4.5·10⁻⁸⁶, so exp(c·n) is still trivial. The conclusion forces size ≥ exp(c·n/2) ≥ e^100
  only from n ≈ 2^292 ≈ **10^87.9**.
- The estimate of 10^50 we were given is therefore too optimistic by more than 35 orders of
  magnitude for these constants.
- Expanders, for example d = 5 and σ = 10: N₀ ≈ 10^38.6 and `NExp` ≈ 10^41.2. Other values:
  N₀ = 64AM², which grows like d¹⁰σ² log²(dσ).

**Task 3 (exp(Ω(n)) on uniform wirings): not closed.** The loss comes only from the density
lemma. In Braun's occurrence conditions (`hD`, `hvars`), the degree bound can already be replaced
by `HeavyOK S B (ΛB)` at the linear scale B = k′(4h+2), with Λ constant (`card_not_heavy_le`,
`heavy_term` give a failure probability (ne/B·2^−Λ)^B there). The density lemma is different:
`sum_wcount_le` counts witnesses through covering walks, and #walks ≤ m·D^{2r−2} needs the
maximum degree D of the constraint graph. Averaging over the wiring does not help, because
E_S[#walks of length ℓ] grows superexponentially (backtracking walks at a vertex of degree D
contribute D^{ℓ/2}, and the Poisson moments E[D^{ℓ/2}] are of order (ℓ/log ℓ)^{ℓ/2}). The fix is
to count witnesses by *connected constraint sets* instead of walks, and to bound the expected
number of connected r-sets containing a given constraint by spanning trees:
C(m,r−1)·r^{r−1}·(25/(n−4))^{r−1} ≤ (25eΔ′)^r, revealing constraints from the root (the uniform
model is a product over constraints). Markov over S then makes the density hold for all but a
constant fraction of the wirings, with ρ independent of d₀. This needs a spanning-tree / Cayley
union bound over random wirings, which the repository does not have. It was not attempted within
this change.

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

1. **Braun's criterion** (`BraunPort/`, vendored MIT code of K. Braun, arXiv:2609.23015 v2, Theorem 9.1):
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

- **exp(Ω(n)) on uniform random wirings** (see "Task 3" above for the precise obstruction and plan) without the polylog loss: the loss comes from the maximum
  variable degree d₀ = Θ(log n), which enters Braun's occurrence condition (|nb X| ≤ 6d₀|X|) and the
  neighbour count ρ. A version tolerating a few high-degree variables (or a bounded-degree random
  model) would give exp(Ω(n)) there; until then exp(Ω(n)) for uniform wirings comes only through Pang's relation, now
  machine-checked (`resLin_hardness_random_unconditional`, `PangBridge.lean`).
- Constants are astronomical (a² ≈ 4.3·10¹⁷·d₀⁸ at arity 5).

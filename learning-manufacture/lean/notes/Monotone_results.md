# B2: an unconditional monotone circuit lower bound for inverter-free guarded networks

**Status: proved.** Nothing is left as a `sorry` and no hypothesis is left open. The four modules `MonoSwitch.lean`, `MonoClique.lean`, `MonoNet.lean` and `MonoPoly.lean` build with `warningAsError = true` and are covered by `Audit.lean`'s `#audit_project` (6943 declarations in all; `MonoPoly.lean` adds 76; only `propext`, `Classical.choice`, `Quot.sound`).

**Exponential bound (`MonoPoly.lean`).** The same switching-lemma method, unchanged, gives an exponential bound once the clique is replaced by Andreev's polynomial function: inverter-free guarded networks computing it need `2^Ω(N^(1/4) / √(log N))` cells (§5). The bound itself is classical (Andreev 1985, Alon–Boppana 1987); what is new is the machine-checked proof without the sunflower lemma and its transfer to kernel-R networks.

As far as we know this is the first monotone circuit lower bound formalised in Lean. Thiemann's Isabelle development (AFP `Clique_and_Monotone_Circuits`, 2022) formalises Razborov's approximation method for `CLIQUE` with the Erdős–Rado sunflower lemma. The proof here is different and shorter: Jukna's **monotone switching lemma** replaces the sunflower lemma, and the approximators are monotone CNFs of bounded clause size. The bound is weaker than Alon–Boppana (quasi-polynomial `N^Ω(log N / log log N)` instead of `2^{N^Ω(1)}`), but superpolynomial and unconditional.

| File | Content |
|---|---|
| `MonoSwitch.lean` | Monotone straight-line programs (`MonoSeq`, `HasMonoCircuit`), their monotonicity, the switching lemma and its dual, the OR-gate approximation, the approximation theorem and the lower-bound criterion. |
| `MonoClique.lean` | Transversal `k`-clique (`cliqueFn`), positive and negative tests, the counting lemmas (stars, greedy matchings), `clique_lower_bound` and the superpolynomial instance `clique_superpoly`. |
| `MonoNet.lean` | Inverter-free guarded networks (`OrderNecessity.Net`) are monotone and are simulated by monotone circuits of size polynomial in fan-in and cap; the lower bound transfers to them. |
| `MonoPoly.lean` | Andreev's polynomial function (`polyFn`), its tests and counting lemmas, `poly_lower_bound`, the exponential instances `poly_exp`, `poly_exp_sharp`, `poly_exponential_sharp` and the network corollaries `net_poly_lower_bound`, `native_poly_exp`. |

## 1. Model

`OrderNecessity.Net` is the guarded network without inverter cells: every cell is a guarded threshold cell that fires iff its pulsed set is non-empty and the doses on it reach `θ_c`. With the state `g` frozen (the trained network), cell `c` computes `netFn N g c : (Line → Bool) → Bool`, the lesson being the set of true lines. kernel-R's inverter cells (`every_function_with_inverters` and the layered versions) are the only non-monotone element; without them every function is monotone:

- `fires_mono`, `netFn_mono`: activating more lines never silences a cell, for every state.

Monotone circuits are straight-line programs listed newest first (`MonoSeq`): each entry is a variable, a constant, or the AND / OR of two earlier entries; `HasMonoCircuit f s` means `f` occurs in such a list of length `≤ s` (sharing allowed, every gate counted). `MonoSeq.monotone`: every entry is monotone.

## 2. Simulation (`MonoNet.lean`)

- `thr_seq`: for functions `y₁ … y_d` of a program and weights `w_j`, all thresholds `v ≤ Σ w_j y_j` with `v ≤ V` cost `2 + 2 d (V + 1)` further gates (dynamic programming over prefixes: `S_{j+1,v} = S_{j,v} ∨ (y_{j+1} ∧ S_{j,v−w})`).
- `netFn_eq`: a cell is `[1 ≤ Σ y_p] ∧ [θ_c ≤ Σ g_p y_p]`, `y_p` the activity of port `p`.
- `cell_seq`: one cell costs at most `cellCost Δ V = 5 + 4Δ + 2Δ(V+1)` gates when it has `≤ Δ` ports, the state is below the cap `C` and `min θ_c (CΔ) ≤ V`. A threshold above `C · fan-in` is never reached; the cell is then the constant `false`.
- `net_circuit`: every cell of an `n`-cell network has a monotone circuit with `|Line| + n · cellCost Δ V` gates. With `V = CΔ` this is `|Line| + n · O(Δ² C)`. In the native fragment (`NativeCells`: `Δ = 3`, `θ ≤ 1`) it is `|Line| + 29 n`.

## 3. The lower bound (`MonoSwitch.lean`, `MonoClique.lean`)

**Function.** `k` parts of `m` vertices; the variables are the edges between different parts (`Edge k m`, `N ≤ (km)²` of them). `cliqueFn k m x` is true iff `x` contains a transversal `k`-clique (one vertex per part, pairwise adjacent): the `k`-partite form of `CLIQUE`.

**Switching lemma** (`switch_cnf_dnf`). A monotone CNF with clauses of size `≤ s` lies, for every depth `d`, between a monotone DNF `G` with monomials of size `< d` and `G ∨ M`, where `M` has at most `s^d` monomials of size `≥ d`. Proof: branch on the variables of one clause, depth `d`. `switch_dnf_cnf` is the dual, by complementing the input. `or_approx` composes them: the OR of two CNFs of clause size `≤ r` is replaced by a CNF of clause size `≤ r`, erring on the accepting side only where one of `(2r)^(r+1)` monomials of size `≥ r+1` holds, and on the rejecting side only where one of `r^(r+1)` clauses of size `≥ r+1` fails.

**Approximation** (`approx`, `criterion`). Positive tests `a : P → input`, negative tests `b : Q → input`. If every monomial of size `≥ r+1` holds on `≤ α` positive tests, every clause of size `≥ r+1` fails on `≤ β` negative tests, and every clause of size `≤ r` holds on at most half the positive tests, then a monotone circuit with `s` gates that separates them has `|Q| ≤ s r^(r+1) β` or `|P| ≤ 2 s (2r)^(r+1) α`. AND gates are exact (union of clause sets); only OR gates err; the error sets are global, so they add up over gates.

**Tests and counting.**
- positive: the `m^k` transversal cliques; `pos_monomial`: `2t² ≤ |S|` edges touch `≥ t` parts, so lie in `≤ m^(k−t)` of them; `pos_clause`: `r` edges meet `≤ r m^(k−2)`.
- negative: the `(k−1)^(km)` complete `(k−1)`-partite graphs of colourings (`cliqueFn_cpart`, pigeonhole); `neg_clause`: `2t² ≤ |S|` edges are all monochromatic in `≤ (k−1)^(km−t)` colourings. `star_or_matching`: such an `S` has `t` vertices, each joined by an edge of `S` to a partner outside the set (a star of degree `t`, or by `greedy_matching` a matching of size `t`); a colouring with all of `S` monochromatic is determined off that set (`card_le_of_determined`).

**Theorems.**
- `clique_lower_bound`: a monotone circuit with `s` gates for `cliqueFn k m` has `(k−1)^t ≤ s r^(r+1)` or `m^t ≤ 2 s (2r)^(r+1)` whenever `2 ≤ k`, `1 ≤ m`, `t ≤ k`, `1 ≤ r`, `2t² ≤ r+1`, `2r ≤ m²`.
- `clique_superpoly`: with `m = (2t)^(8t)`, `k = m+1`: `(2t)^(4t²−2) ≤ 2s`, `N ≤ (2t)^(48t)` and `N^(t/13) ≤ 2s`. Since `t ≈ log N / log log N`, `s ≥ N^Ω(log N / log log N)`: superpolynomial.

## 4. Corollaries for kernel-R networks

- `net_clique_lower_bound`: a network with fan-in `≤ Δ`, state below the cap `C` and a cell computing transversal `k`-clique satisfies the bound of `clique_lower_bound` with `s = |Edge| + n (5 + 4Δ + 2Δ(CΔ+1))`. So `n ≥ (bound − |Edge|) / (5 + 4Δ + 2Δ(CΔ+1))`.
- `native_clique_superpoly`: in the native fragment, `(2t)^(4t²−2) ≤ 2 (N + 29 n)` and `N^(t/13) ≤ 2(N + 29n)`. Native networks without inverter cells need superpolynomially many cells for transversal `k`-clique, while with inverter cells kernel-R networks express every Boolean function.

## 5. Exponential: Andreev's polynomial function (`MonoPoly.lean`)

**Why clique stays quasi-polynomial.** In `criterion` a monomial of `r + 1` edges must hold on few positive tests. For cliques, `r` edges only force about `√(2r)` vertices, so the positive side gains `m^√(2r)` against an error factor `(2r)^(r+1)`. This caps the method at `N^Ω(log N / log log N)` for clique, whatever the parameters.

**Function.** `p` prime; the variables are the `p²` entries `(x, y) ∈ ZMod p × ZMod p` (`Ent p`). `polyFn p s Y` is true iff `Y` contains the graph `{(x, ev c x)}` of a polynomial of degree `< s` (coefficient vector `c : Fin s → ZMod p`). The function is monotone and in NP. Here `r` entries force `r` independent linear conditions on `c`.

**Tests and counting.**
- positive: the `p^s` graphs `graphT c`; `pos_monomial_poly`: `s` entries lie on at most one graph (`graph_unique`, by Vandermonde: `Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero`); `pos_clause_poly`: a set `C` of entries meets at most `|C| p^(s−1)` graphs (`pos_point`: the constant coefficient is determined by the others).
- negative: maps `φ : Ent p → Fin M`, the entry `e` being absent iff `φ e = 0` (`negT`), kept when they contain no graph. `neg_clause_poly`: at most `M^(p² − |S|)` maps vanish on `S`; `bad_card`: at most `p^s (M−1)^p M^(p² − p)` maps contain a graph (`avoid_card` for one graph, union bound), so at least half of the `M^(p²)` maps are negative tests when `2 p^s (M−1)^p ≤ M^p`.
- arithmetic: `two_mul_pred_pow_le`: `2 (M−1)^M ≤ M^M`; `pow_pred_le`: `2^j (M−1)^q ≤ M^q` when `M j ≤ q`.

**Theorems.**
- `poly_lower_bound`: `criterion` with `r = s − 1`, `α = 1`, `β = M^(p² − s)`. If `2 ≤ s`, `2(s−1) ≤ p`, `1 ≤ M` and `2 p^s (M−1)^p ≤ M^p`, a monotone circuit with `sc` gates for `polyFn p s` has `M^s ≤ 2 sc (s−1)^s` or `p^s ≤ 2 sc (2(s−1))^s`.
- `poly_exp`: `s = t`, `M = t²`, a prime `9t⁴ < p ≤ 18t⁴` (`exists_poly_prime`, Bertrand): `t^t ≤ 2 sc`, so `2^Ω(N^(1/8) log N)`.
- `poly_exp_sharp`: `s = t`, `M = 8t`, `t ≤ 2^L`, `2 ≤ L`, a prime `64t²L < p ≤ 128t²L`: `8^t ≤ 2 sc`. `poly_exponential_sharp` packages it with `L = log₂ t + 1`: a prime `p ≤ 128 t² (log₂ t + 1)` exists, so with `N = p²` variables `sc ≥ 2^Ω(N^(1/4) / √(log N))`.
- `net_poly_lower_bound`: a network with fan-in `≤ Δ`, state below the cap `C`, whose cell `o` computes `polyFn p t`, has `8^t ≤ 2 (p² + n (5 + 4Δ + 2Δ(CΔ+1)))`. `native_poly_exp`: in the native fragment, `8^t ≤ 2 (p² + 29 n)`.

**Comparison.** Andreev (1985) proved `2^Ω(N^(1/8 − o(1)))` for this function, Alon–Boppana (1987) `2^Ω(N^(1/4) √(log N))`. The gap of `log N` in the exponent comes from `criterion` tying the DNF width to the CNF width (`r` for both); decoupling them would recover Alon–Boppana.

## Scope

- The bound is for one fixed state `g` (the network after training), not for the training process; reachable states are below the cap (`reach_le_cap`), as the theorems require.
- It is a lower bound for an explicit NP-complete function; it says nothing about networks with inverter cells, where only general circuit lower bounds would apply.
- For clique the exponent is quasi-polynomial; it is exponential for Andreev's polynomial function (§5), with no sunflower lemma. An exponential bound for clique needs approximators measured in vertices rather than edges (as in Berg–Ulfberg's symmetric approximations) or the sunflower lemma, which is not in Mathlib.

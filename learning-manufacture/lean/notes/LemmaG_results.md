# Lemma G in Lean: linear PC degree lower bounds for 2-stifled predicates

The modules are in `learning-manufacture/lean/`.

Build: `lake build` in `learning-manufacture/lean`. The build runs with warnings as errors. All new modules are listed in `lakefile.toml` and in the `auditedModules` of `Audit.lean`, so `#audit_project` checks them. Only `propext`, `Classical.choice` and `Quot.sound` are used. There is no `sorry`.

## New modules

| file | content |
|---|---|
| `PCBasic.lean` | The PC proof system, soundness, clause polynomials, multilinearisation, and Razborov's criterion |
| `PCReduce.lean` | A graded monomial order, normal forms modulo vanishing ideals, and restrictions |
| `PCExpander.lean` | **The Mikša–Nordström criterion** (MN Thm 3.8 with E = ∅, ξ = 0), proved in full |
| `LemmaG.lean` | **Lemma G**, for general arity k (deterministic form), plus the k = 5 / `Forcing3` / `Expands` form |
| `LemmaGRandom.lean` | **Lemma G for random wirings**: all but an O(1/n) fraction of wirings, for any 3-forcing P (`maj5` in particular) |
| `LemmaGScaffold.lean` | DAG-like Res(⊕), the Prop `PangDegreeSize`, and the composed corollary for the learner |
| `PangBridge.lean` | `pangDegreeSize_holds`, from Ahmed's Lean proof of Pang's theorem; the unconditional corollaries |

## Statements

**PC (`PCBasic`).**
- `PCDerivable Ax D p`: lines are `MvPolynomial σ F` over any field `F`. The rules are:
  - the axioms (each of total degree ≤ D);
  - the Boolean axioms `X i ^ 2 - X i` (when D ≥ 2);
  - linear combinations `a • p + b • q`;
  - multiplication `X i * p` when `totalDegree (X i * p) ≤ D`.
- `PCRefutes Ax D := PCDerivable Ax D 1`.
- `pc_sound`: if a Boolean point zeroes every axiom, there is no refutation.
- `clausePoly F C = ∏_{l∈C} (l.2 ? 1 − x : x)`. `eval_clausePoly` shows it vanishes exactly at the points satisfying C. This is Pang's `Q(F)` encoding.
- `no_refutation_of_R` (MN Lemma 3.15): a linear R on multilinear polynomials with:
  - `R 1 ≠ 0`;
  - `R (ML f) = 0` for every axiom f of degree ≤ D;
  - `R(x·t) = R(x·R t)` for every monomial t with `|t| < D`.

  Such an R rules out every degree-D refutation.

**Normal forms (`PCReduce`).**
- `rk` is a degree-graded injective rank. This is the only property of the order the proof uses.
- `NF I f` is the normal form, and `nf_eq_of` gives its uniqueness (MN Fact 3.11).
- `nf_mulVar_nf` is MN Obs. 3.13.
- `restrict`, `ev_restrict` and `restrict_lead` give restrictions that keep the leading monomial.

**MN criterion (`PCExpander`, `Frame.mn_no_refutation`).** A `Frame` has:
- constraints `con j`, each depending only on `vars j`;
- clusters `vset c`.

Define:
- `bd T`, the respectful boundary: clusters c such that some assignment to `vset c` alone satisfies some `j ∈ T`, and `vset c` meets no other `vars j'` with `j' ∈ T`;
- `nb X`, the clusters meeting X.

Suppose `δ > 0`, `s ≥ 2`, and:
- `δ|T| ≤ |bd T|` for every `|T| ≤ s`;
- `2|nb X| ≤ δs` for every `|X| ≤ D`;
- `2|nb(vars j)| ≤ δs` for every j.

Then no axiom set has a PC refutation of degree ≤ D, over any field. Here an axiom is a polynomial that uses only `vars j` and vanishes on the solutions of j. With overlap d, this is MN's "degree > δs/(2d)".

The proof follows MN §3.3–3.5:
- support `Sup` (3.17);
- Lemmas 3.21 and 3.22 (`Sup_contained`);
- 3.23 (`reducible_peel`), 3.24 (`nf_vars`), 3.25 (`nf_Sup_eq`), 3.27 (`Sup_insert_subset`);
- 3.28 (`locally_sat`), which gives local satisfiability from expansion.

**Lemma G (`LemmaG`).**
- `Stifled2 k P`: every 2-set B and bit b admit a pattern on the other k−2 positions that forces `P ≡ b`.
  - `stifled2_of_forcing3` shows this follows from `Forcing3` at k = 5.
  - `stifled2_maj5` is the `maj5` case.
- Clusters are `(j, B)` with `|B| = 2`, whose cluster is `S_j(B^c)`.
- `bd_card_ge` (Claim 1): `|N(T)| ≥ (k−1−ε)|T|` implies `|bd T| ≥ (1−2ε)|T|/3`.
- `nb_card_le` (overlap): `|nb X| ≤ C(k−1,2) · #occurrences(X)`.
- `lemmaG`: assume
  - k ≥ 3, P 2-stifled, ε < 1/2, s ≥ 2;
  - `|N(T)| ≥ (k−1−ε)|T|` for every `|T| ≤ s`;
  - `6·C(k−1,2)·#occ(X) ≤ (1−2ε)s` for every `|X| ≤ max D k`.

  Then `¬ PCRefutes (clausePoly F '' canonCNFk P S y) D`, for every field F and every y.
- **`lemmaG_degree`** (every variable occurs ≤ d₀ times, d₀ ≥ 1, and `k ≤` the bound): every PC refutation has degree **`> (1−2ε)s / (6·d₀·C(k−1,2))`**. This is exactly the constant of the paper proof.
- **`lemmaG_forcing3`** (k = 5, any `Forcing3` P such as `maj5`): `Expands S s` gives ε = 1/4. With d₀ ≥ 1 and `360 d₀ ≤ s`, every refutation of `canonCNF (fun _ => P) S y` has degree **`> s/(72 d₀)`**.

**Random wirings (`LemmaGRandom`, `pc_hardness_random`).** Uniform random wirings do **not** have bounded maximum degree; it grows like log n / log log n. So (W1) is replaced by the occurrence bound `HeavyOK S a L`: every set of ≤ a variables has ≤ L occurrences. This is proved by a union bound over heavy boxes (`card_not_heavy_le`, `heavy_term`).

Constants:
- K = 4e⁵Δ;
- M = ⌈64K⁴⌉ (as in `hardness_exp_linear`);
- Λ = ⌈288eM + 20eΔ⌉ + 4.

Assume Δ ≥ 1, m ≤ Δn and n ≥ 360MΛ. Then all but a **(128K⁴ + 144MΛ)/n** fraction of the (n)₅^m wirings satisfy the following. For every 3-forcing P, every field (`Type`) and every y, every PC refutation of the canonical CNF has degree **> ⌊n/(72MΛ)⌋**. The internal parameters are s = ⌊n/M⌋, L = ⌊s/72⌋ and a = ⌊L/Λ⌋. `maj5_pc_hardness_random` is the `maj5` instance.

**Pang and the learner (`LemmaGScaffold`).**
- `ResLin Ax l` is DAG-like Res(⊕). It uses Pang's syntactic rules: axioms `toLin C`, `(xᵢ=0)∨(xᵢ=1)`, `(0=0)`, linear combination, weakening, and deletion of `0=1`. Its size is the number of lines. `resLin_sound` is proved.
- **`PangDegreeSize`** is now **proved** (`pangDegreeSize_holds`, `PangBridge.lean`, see `PangBridge.md`). It states arXiv 2610.00837 Thm 1.1 with p = 2, r = 1. If the CNF has width ≤ w, `max 32 (8w) ≤ D`, and there is no F₂ PC refutation of degree D, then every Res(⊕) refutation has `exp(D²/(2048n)) ≤ size`.
- `resLin_hardness_random` (from `PangDegreeSize`; unconditional as `resLin_hardness_random_unconditional`): assume m ≤ Δn and n ≥ 2880MΛ. Then all but a (128K⁴ + 144MΛ)/n fraction of wirings satisfy the following. For every 3-forcing P (e.g. `maj5`) and every y, every Res(⊕) refutation of the canonical CNF has size ≥ **exp(⌊n/(72MΛ)⌋²/(2048n)) = exp(Ω(n))**.
- `resLin_certifies_no_key`: such a refutation certifies that `post y` has no lived key, via `key_iff_sat`. So these are lower bounds on non-forgeability certificates for the learner with output predicate P.

## What remains

1. **Pang's degree–size theorem.** Done: `PangDegreeSize` follows from Ahmed's machine-checked proof (`PangBridge.lean`). The paper itself is a preprint, not refereed. The PC-degree results do not depend on it.
2. **The constants are astronomically small.** M ≈ 64(4e⁵Δ)⁴ ≈ 5·10¹⁰Δ⁴ and Λ ≈ 288eM. So the degree bound n/(72MΛ) is meaningful only at astronomically large n. This matches the paper's c ≈ 10⁻¹¹ scale (§6 item 3).
3. **Scope of the random version.** It is formalised only for k = 5 (3-forcing P: `maj5`, and also P5* once its `Forcing3` is checked; that check is not done here). Lemma G itself is proved for general k.
4. **Encoding.** Lemma G concerns `canonCNF(goldCSP)`. Transfer to a history encoding (§6 item 2 of the paper) is not addressed.
5. **xorAnd.** Not covered: it is not 2-stifled (`not_forcing3_xorAnd`). Lemma X of the paper (§5) remains open.

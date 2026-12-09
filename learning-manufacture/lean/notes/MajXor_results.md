# MAJ5∘XOR_r in the Lean development

Five modules in `learning-manufacture/lean/`, on top of the Lemma G modules.

Build: `lake build` in `learning-manufacture/lean`.
- Warnings are errors.
- The new modules are in `lakefile.toml` and in `auditedModules` of `Audit.lean`.
- `#audit_project` passes: only `propext`, `Classical.choice` and `Quot.sound` are used, and there is no `sorry`.

## New modules

| file | content |
|---|---|
| `MajXor.lean` | The predicate, the extended CSP, the forcing lemma, and the learner (native gadget) |
| `PCSubst.lean` | Generic PC toolkit: Boolean completeness, local completeness, substitution |
| `MajXorPC.lean` | 2-stifling, Lemma G at k = 5r, and the transfer to the extended CNF |
| `MajXorRandom.lean` | First-moment expansion and occurrence bounds at arity 15, and the random-wiring theorem |
| `MajXorScaffold.lean` | Res(⊕) corollaries from `PangDegreeSize` (proved in `PangBridge.lean`) |

## 1. Predicate, extended CSP, learner (`MajXor.lean`)

**The predicate.**
- `par w` is the parity of r bits.
- `majXor r x = maj5 (blk r x)`, where `blk r x t = par (x ∘ bpos r t)`.
- Block t is the set of positions `finProdFinEquiv (t, i)` = t·r + i.
- `mxF r S x j = majXor r (x ∘ S j)` is Goldreich's function. Here `S : Fin m → Fin (5r) → Fin n` is arbitrary; it need not be injective.

**The extended CSP.**
- It has n + 5m race bits:
  - `xv i` for the inputs x_i;
  - `zv j t` for the parity bits z_{j,t}.
- It has m·5 + m outputs:
  - **Check outputs** `cOut j t`. The predicate is `chkP r w = w₀ ⊕ par(w₁..w_r)`. The wiring `chkW` is (z_{j,t}, block t of S j), padded with z_{j,t} as `Circuit.chkS` does. The public value is 0.
  - **Main outputs** `mOut j`. The predicate is `maj5`, wired to (z_{j,0..4}). The public value is y_j.
- Packaged as `extP r m`, `extS r S`, `extY y`. The honest witness is `extend r S x`, i.e. x together with its block parities.

**The forcing lemma (`ext_sat_iff`, r ≤ 4).** An assignment w satisfies every output if and only if both of the following hold:
- `w (zv j t) = blk r (xPart w ∘ S j) t` for all j and t;
- `mxF r S (xPart w) = y`.

`ext_csp_iff`: `goldCSP extP extS (extY y)` is satisfiable ⇔ ∃ x, `mxF r S x = y`.

**The learner.** The network is `mxNet r S := NativeGold.net (extP r m) (extS r S)`, used verbatim. The public state is `post (extY y)`.
- `mx_key_iff_sat`: a lived key exists ⇔ ∃ x, `mxF r S x = y`.
- `mx_keys_iff_preimage`: (∃ key h with `xPart (xOf h) = x`) ⇔ `mxF r S x = y`.
  - The extractor is the first n race bits of `xOf`.
  - The encoder is `honest ∘ extend`.
  - `mx_key_gives_preimage` also shows that the parity part of `xOf h` is forced.
- `mx_pub_inj`: the public state determines y.
- `mx_nativeCells`: the network is in the native fragment (≤ 3 ports per cell, θ ∈ {0, 1}, cap 1).
- **`mx_size`**:
  - **2n + 964m cells**;
  - `#ports ≤ 3(2n + 964m)`;
  - honest keys have length **2n + 10m + 3**.

## 2. PC degree (`PCSubst.lean`, `MajXorPC.lean`)

**Toolkit (`PCSubst`, any field).**
- `bool_complete`: every polynomial of degree ≤ D (D ≥ 2) that vanishes on {0,1}^σ is derivable in degree D from the Boolean axioms. The proof goes through `pol_unique` (multilinear uniqueness) and `mono_reduce`.
- `local_complete`: suppose g has degree ≤ D with D ≥ k, its Boolean values depend only on x_{S j}, and it vanishes wherever constraint j holds. Then g is derivable in degree D from the canonical clauses of j.
- **`pc_subst`**: substitute each variable v by ψ v, of degree ≤ e. Then a degree-D derivation becomes a degree-D′ derivation, provided:
  - e·D ≤ D′;
  - the substituted axioms are derivable in degree D′;
  - the substituted Boolean axioms are derivable in degree D′.

**Stifling.** `stifled2_majXor` (every r ≥ 1) is proved structurally, not by `decide`. Two positions touch at most 2 blocks. Each of the ≥ 3 untouched blocks gets the pattern (b, 0, …, 0), and `maj5_of_three` finishes.

**Lemma G at k = 5r (`majXor_pc_degree`).** The hypotheses are those of `lemmaG_degree`:
- |N(T)| ≥ (5r−1−ε)|T| for |T| ≤ s;
- variable degree ≤ d₀;
- 5r ≤ B.

Then every PC refutation (any field) of `canonCNFk (majXor r) S y` has degree > **B = (1−2ε)s / (6 d₀ C(5r−1, 2))**.
- `majXor3_pc_degree` is the case r = 3, ε = 1/4, assuming |N(T)| ≥ 55|T|/4 and 16380 d₀ ≤ s. It gives degree **> s/(1092 d₀)** (C(14,2) = 91), both for the canonical CNF and for char-2 refutations of the extended CNF.

**Transfer to the extended CNF.** `extCNF r S y = canonCNF extP extS (extY y)`, the learner's CNF over n + 5m variables.
- The substitution is `psi`: x_i ↦ X_i and z_{j,t} ↦ `parPoly`(block t of S j). In `parPoly`, a ⊕ b = a + b − 2ab.
  - `ext_to_x_field` (any field, r ≥ 1): a degree-D refutation of the extended CNF gives a degree **r·max(D, 5)** refutation of the canonical CNF.
  - `ext_to_x_char2` (2 = 0): the substitution is linear, so the result has degree **max(D, 5r)**.
- `ext_pc_degree_char2`: under the Lemma G hypotheses, every char-2 refutation of the extended CNF has degree > B.
- `ext_pc_degree_field`: over any field, r·max(D, 5) > B.

## Random wirings (`MajXorRandom.lean`, arity 15)

The first-moment machinery was redone at arity 15, as concrete copies of the k = 5 proofs.

**Expansion.**
- `Expands15 S s` means 4|N(T)| > 55|T| for 1 ≤ |T| ≤ s. This is ε = 1/4.
- `card_not_expands15_le`: assume m ≤ Δn, K = 14e¹⁵Δ and 224K⁴s ≤ n. Then at most a 448K⁴/n fraction of the (n)₁₅^m wirings fail `Expands15 S s`.

**Occurrence bounds.**
- `HeavyOK15` is the occurrence condition. `card_not_heavy15_le` and `heavy_term15` (with Λ ≥ 60eΔ) bound the failures.
- `pow15_le` (n ≥ 350) gives n¹⁵ ≤ 2·(n)₁₅.

**Main theorem: `pc_hardness_random15`.** Take M = ⌈224K⁴⌉, Λ = ⌈4368eM + 60eΔ⌉ + 4 and n ≥ 16380MΛ. Then all but a **(448K⁴ + 2184MΛ)/n** fraction of the wirings satisfy: for every 2-stifled 15-ary P, every field and every y, every PC refutation of the canonical CNF has degree **> ⌊n/(1092MΛ)⌋**.

**Corollary: `ext_pc_hardness_random`.** The same holds for `majXor 3`, together with every char-2 refutation of the learner's extended CNF.

## 3. Res(⊕) (`MajXorScaffold.lean` from `PangDegreeSize`; unconditional in `PangBridge.lean`)

- `extCNF_width`: the extended CNF has width ≤ 5.
- `resLin_certifies_no_mxkey`: a Res(⊕) refutation of `extCNF r S y` certifies that the learner has no lived key for y.
- `resLin_ext_expanding`: fixed wiring, with the hypotheses of `majXor3_pc_degree` and 40 ≤ D₀ ≤ s/(1092 d₀). Every Res(⊕) refutation of the extended CNF has size ≥ exp(D₀²/(2048(n+5m))).
- **`resLin_ext_random`**: assume m ≤ Δn and n ≥ 43680MΛ. Then all but a (448K⁴ + 2184MΛ)/n fraction of the wirings satisfy: for every y, every Res(⊕) refutation of the extended CNF has size **≥ exp(⌊n/(1092MΛ)⌋² / (2048(n + 5m)))**. For m = O(n) this is exp(Ω(n)). Unconditional: `resLin_ext_random_unconditional` and `resLin_ext_expanding_unconditional` (`PangBridge.lean`).

## Constants

| quantity | value |
|---|---|
| learner size | 2n + 964m cells, keys 2n + 10m + 3 |
| Lemma G constant, r = 3 | 6·C(14,2) = 546; with ε = 1/4, degree > s/(1092 d₀) |
| K | 14e¹⁵Δ ≈ 4.6·10⁷ Δ |
| M | ⌈224K⁴⌉ ≈ 10³³ Δ⁴ |
| Λ | ≈ 4368eM |
| degree bound | ⌊n/(1092MΛ)⌋ |

These are astronomically worse than the k = 5 constants, through e^{4(k+1)}. As before, the bound is meaningful only asymptotically.

## What remains

1. **`PangDegreeSize`** is proved (`pangDegreeSize_holds`, from Ahmed's Lean proof of Pang's theorem; the paper is a preprint). The PC results do not depend on it.
2. **Scope of the random version.** It is formalised only for arity 15 (r = 3), by copying the k = 5 first-moment proofs. A parametric-k version was not written. The deterministic statements, the gadget and the transfer all hold for every r with 1 ≤ r ≤ 4.
3. **The general-field transfer loses a factor r.** The substitution then has degree r. In characteristic 2 there is no loss beyond max(D, 5r), and characteristic 2 is what Pang needs.
4. **Not addressed:**
   - the history encoding (as for Lemma G);
   - better constants;
   - the noisy-quadratic structure of MAJ5 (majxor/results.md §0).
5. No named Props were added. Everything listed above is proved.

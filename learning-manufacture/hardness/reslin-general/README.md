# Lemma G: a route to an exponential DAG-like Res(⊕) lower bound for the learner

Date: 2026-12-07. Status: Lemma G is now proved in Lean (`lean/PCBasic.lean`, `PCReduce.lean`, `PCExpander.lean`, `LemmaG.lean`, `LemmaGRandom.lean`; see `lean/notes/LemmaG_results.md`). Pang's degree–size relation (arXiv 2610.00837, an unrefereed preprint) is stated as `PangDegreeSize` in `LemmaGScaffold.lean` and is now proved (`pangDegreeSize_holds`, `lean/PangBridge.lean`) from Attia Ahmed's machine-checked Lean proof of Pang's Theorem 1.1 at p = 2, r = 1 (github.com/Attia-Ahmed/resxor-degree-size, Apache-2.0, a Lake dependency pinned to commit 108c04e); with Lemma G it gives Res(⊕) size exp(Ω(n)) on uniform random wirings, unconditionally (`resLin_hardness_random_unconditional`, `resLin_ext_random_unconditional`). Independently of Pang, Braun's method (arXiv 2609.23015, Lean code vendored in `lean/BraunPort/`) gives Res(⊕) size exp(Ω(n)) on bounded-degree expanders and exp(Ω(n/(log¹⁰n·(log log n)²))) on random wirings (`resLin_braun_expanding_lin`, `resLin_braun_random_lin`, and `resLin_ext_*_lin` for MAJ5∘XOR₃; `lean/notes/ReslinUnconditional.md`). Scripts and logs are in this folder.

## 0. Bottom line

1. **The object.** Use a *2-stifled* predicate in place of xorAnd. P: {0,1}^k → {0,1} is 2-stifled if, for every pair of positions and every bit b, the other k−2 positions can be fixed so that P ≡ b. For k = 5 this is exactly the `Forcing3` property of `lean/TreeResLin*.lean`. Use it on any wiring with |N(T)| ≥ (k−1−ε)|T| for all |T| ≤ s, with ε < 1/2 and bounded variable degree d₀. A random near-regular wiring has this property with s = Ω(n).
2. **Lemma G is proved for this object.** It is a short reduction to Mikša–Nordström, Thm 3.8 (CCC'15 / arXiv 1505.01358, the AR03 method for CNFs). For every y, PC over **every** field, GF(2) included, needs degree **> (1−2ε)s / (6 d₀ C(k−1,2)) = Ω(n)** to refute canonCNF(goldCSP(P,S,y)). Pang then gives Res(⊕) size exp(Ω(n)).
3. **The learner side needs no new Lean for k = 5.** The M3 gadget's `key_iff_sat` is proved for an arbitrary 5-input predicate on each output. Two good choices: `P5* = 0x018fb3ab` (degree 3, algebraic immunity 3, maximum correlation with one input 1/4) and `maj5`.
4. **For xorAnd itself, no "repair" argument can work.** On random wirings I measured zero repair boundary for sets of every size up to 200, for each of three repair types: constant (MN), affine with deglex order, and polynomial with lex order. So Lemma G for xorAnd needs a non-substitutional reducibility argument; this is open (§5). The AND-pair geometry is not enough, because chains of constraints that share linear variables block every local repair.
5. **The price is cryptographic.** Stifling and resilience pull against each other. Exhaustively over k = 5: all 97,536 2-stifled predicates correlate with a single input (≥ 1/4). By SAT search at k = 6: 2-stifled and 1-resilient exists, 2-resilient is UNSAT. Composing gives MAJ5∘XOR_r, which is 2-stifled and (r−1)-resilient, at arity 5r.
6. **Constants.** The provable constants are tiny: c ≈ 4·10⁻¹¹ at k = 5, Δ = 1.5 via the first-moment expansion bound. Measured expansion is far better (§4). The bound is asymptotically exponential but means nothing at practical n.

## 1. The object (precise)

- **Predicate.** P is 2-stifled (equivalently, for k = 5, `Forcing3`). Recommended instances:
  - k = 5: `P5* = 0x018fb3ab` (truth table, bit x = P(x)). Its ANF is 1+x1+x0x1+x2+x0x2+x1x2+x0x1x2+x0x1x3+x2x3+x0x2x3+x1x2x3+x1x4+x0x1x4+x0x2x4+x1x2x4+x0x3x4+x1x3x4+x2x3x4. It is balanced, has degree 3, AI 3 for both outputs, and maximum correlation 1/4 with a single input. It is one of only 384 such functions out of 97,536.
  - Also `maj5`.
  - k = 6: `P6 = 0x220ef2de774f52c0`. It is 1-resilient (no single-input correlation), has AI 3, and correlation 3/8 with a weight-2 form.
- **Wiring.** S_1, …, S_m ∈ [n]^k are injective scopes, with m = Δn and Δ > 1 so that random y lies outside the image. Two properties are needed:
  - (W1) Every variable has degree ≤ d₀ = ⌈kΔ⌉. Use the configuration model, re-matching scopes that contain a repeated variable.
  - (W2) **(s, ε)-expansion:** |N(T)| ≥ (k−1−ε)|T| for all |T| ≤ s, with ε < 1/2.
  - The treereslin `Expands S s` (4|N| > 15|T|) implies (W2) with ε = 1/4.
- AND-pair distinctness plays no role. The lever is stifling, not the AND geometry (§5).

## 2. Lemma G and its proof

**Theorem G.** Let P be 2-stifled and let S satisfy (W1) and (W2). Then for every y ∈ {0,1}^m, every PC refutation of canonCNF(goldCSP(P,S,y)) over any field has degree > δs/(2d), where δ = (1−2ε)/3 and d = d₀·C(k−1,2).

*Proof.* Apply MN Thm 3.8 with these choices:
- E = ∅.
- U = {F_j}, where F_j is the set of canonical clauses of constraint j.
- V = {A ⊆ S_j : |A| = k−2, j ∈ [m]}. Its overlap is ≤ d₀·C(k−1,k−3) = d.

*Claim 1 (respectful boundary).* For |T| ≤ s, |∂(T)| ≥ δ|T|.
- Let u_j be the number of positions of j whose variable is unique to j within T.
- Since k|T| ≥ |∂T| + 2(|N(T)| − |∂T|), we get Σu_j = |∂T| ≥ 2|N(T)| − k|T| ≥ (k−2−2ε)|T|.
- So Σ(k−u_j) ≤ (2+2ε)|T|, and at least (1−2ε)|T|/3 constraints have k−u_j ≤ 2.
- Each such j has a (k−2)-set A_j of unique positions. A_j is in V, meets no other F_{j'} with j' ∈ T, and by 2-stifling some assignment to A_j alone satisfies F_j. That is a respectful boundary element, and the A_j are pairwise disjoint.

*Claim 2 (local satisfiability).* Every T with |T| ≤ s is satisfiable.
- Peel some j with k−u_j ≤ 2 (one exists because ε < 1/2).
- Satisfy T∖j by induction.
- Then reset A_j. This changes no other constraint in T.

MN Thm 3.8 then gives degree > (δs − 0)/(2d). ∎

**Self-contained core (Lemma R, constant repair).**
- *Statement.* Let W ⊆ U be constraint sets and J ⊇ vars(W) ∪ vars(m). Suppose some α on vars(U)∖J satisfies every constraint of U∖W for every value of the J-variables. Then, for any admissible order: if m is reducible modulo I(U), it is reducible modulo I(W).
- *Proof.* Take q ∈ I(U) with LM(q) = m. Then q|_α lies in I(W), because α extends every solution of W to a solution of U. Moreover q|_α still has leading monomial m, because restriction only deletes monomials or replaces them by divisors.
- *Exact test (`rlemma.py`).* Boolean-ring reducibility in deglex is computed by evaluation-span ranks, over all monomials of degree ≤ 3 on J.
  - Clusters where the repair exists: 59 (maj5 and P6). Violations: **0**.
  - Clusters without repair: 151, of which 135 have a violation.
  - xorAnd: 0 of 120 clusters admit a repair, and 91 of 120 have a violation.
- This is exactly the step that failed for xorAnd as Lemma C in the previous study.

## 3. Wiring: expansion with s = Ω(n) (standard; proved by first moment)

For a uniform random k-scope:

  log[C(m,t)·C(n,r)·(r/n)^{kt}] / t → K + ε·log(t/n), where K = 1 + log Δ + (k−1−ε) + (1+ε)·log(k−1−ε) and r = (k−1−ε)t.

So (W2) holds w.h.p. with γ < e^{−K/ε−1}, where s = γn. The configuration model gives the same bound up to constants. `firstmoment.py` optimises over ε:

| k | Δ | γ | c in D > cn | c²/2048 in ln S > (·)n |
|---|---|---|---|---|
| 5 | 1.2 | 3.2e−7 | 8.8e−11 | 3.7e−24 |
| 5 | 1.5 | 2.0e−7 | 4.1e−11 | 8.1e−25 |
| 5 | 3 | 4.5e−8 | 5.0e−12 | 1.2e−26 |
| 6 | 1.5 | 1.1e−8 | 1.2e−12 | 6.9e−28 |

## 4. Measurements

**Adversarial boundary search** (`bndc.cpp`, logs `bsweep.log`). A greedy grows sets that minimise the stifled boundary (≤ 600 candidates per step, 10 restarts), with near-regular wiring at Δ = 1.5. For every 2-stifled 5-ary predicate the boundary depends only on u_j ≥ 3, so the table holds for all of them.

s* is the smallest set found with boundary 0; each cell gives s*_min / s*_mean over 10 restarts:

| predicate, Δ | n = 1000 | 2000 | 4000 | 8000 |
|---|---|---|---|---|
| any 2-stifled 5-ary, Δ = 1.5 | 14 / 27 | 42 / 76 | 135 / 374 | 470 / 824 |
| any 2-stifled 5-ary, Δ = 2 | 17 / 25 | 29 / 75 | 85 / 228 | 382 / 740 |
| any 2-stifled 5-ary, Δ = 3 | 5 / 13 | 14 / 29 | 27 / 120 | 339 / 477 |
| P6 (k = 6), Δ = 1.5 | 8 / 13 | 12 / 21 | 12 / 51 | 210 / 271 |
| P6 (k = 6), Δ = 2 | 6 / 11 | 11 / 23 | 20 / 40 | — |

At n = 8000 (Python run, Δ = 2) the profile is:

| set size | 40 | 100 | 200 |
|---|---|---|---|
| min boundary / size | 0.48 | 0.30 | 0.13 |

So s* grows at least linearly over the measured range, faster than linear at these sizes because of density effects at small n. This is evidence only: a greedy can miss worse sets.

**The same search for xorAnd** gives s* = 2 for every n, for each repair notion:
- MN/constant repair: two constraints sharing a linear variable already have boundary 0;
- affine repair in deglex;
- polynomial repair in lex (`AFF=1`, `LEX=1`).

The boundary is 0 for every size up to 200. The paired-AND control is likewise 0.

**PC over GF(2), exact minimal refutation degree** (`pcdrv.py` + `kill_pc/pc`, Δ = 1.5, random unsat y). Results are in `sweep2.log`, `sweep.log` and the earlier kill_pc tables.

| predicate (axiom degree) | n = 12 | 16 | 20 | 24 |
|---|---|---|---|---|
| xorAnd (2) | 3 | 3 | 3 | 3 (flat to n = 62) |
| P5* (3) | 4,4,3 | 4,4,4 | 4,4,4 | 4,4,4 |
| maj5 (4) | 5,5,4 | 5,5,5 | 5,5,5 | 5,5,5 (`hardness/pc-degree`: 5 up to n = 26) |

Every predicate sits at axiom degree + 1 throughout the feasible range (≤ 160k columns). **At these sizes the data cannot show growth for any predicate.** The theorem's expansion regime starts far beyond them. On planted instances the closure just above axiom degree solves these sizes almost completely:
- maj5 at d = 5 for n ≤ 24;
- P5* at d = 4: 15/16, 18/20, 24/24 and 27/30 variables determined at n = 16, 20, 24 and 30.

This is the same picture as xorAnd at d = 3. So finite-n data are not a hardness signal either way. The degree claim rests on the proof, not on these numbers.

## 5. Why not xorAnd, and the exact remaining lemma for it

Every known route to PC degree bounds (AR03, MN, the colouring framework of arXiv 2503.17022, Lemma 4.6 there) proves reducibility by a *decreasing substitution*: each variable is sent to a polynomial in smaller monomials, so that every solution of W extends to a solution of U.

For xorAnd a constraint can only be repaired through a unique linear variable that dominates all of the constraint's non-constant inputs:
- in deglex, this also needs a unique AND variable set to 0;
- in a lex-type order, the polynomial x3x4 may appear in the repair.

Chains of constraints that share linear variables defeat this for **every** variable order. The greedy finds zero-boundary sets of every size measured. This is the GF(2) face of `xorAnd_not_forcing` and `xor5_pdt_refutation`.

**Remaining Lemma X (open, sharply stated).** For random wirings at fixed Δ in the unsatisfiable regime, the following must hold for some support S satisfying Def. 4.1 of 2503.17022: for all S(m') ⊆ S(m) with deg m ≤ εn, m' reducible mod ⟨S(m)⟩ ⇒ m' reducible mod ⟨S(m')⟩. And this must hold **without** a substitution witness. Such a witness provably does not exist on the zero-boundary chains found.

I know of no technique for that. Lemma C's violations, which the earlier study found on tree-like clusters, suggest it may even be false at small degree.

## 6. Statement chain and status

| step | statement | status |
|---|---|---|
| object | P 2-stifled (P5*, maj5, P6, MAJ5∘XOR_r), wiring (W1)+(W2) | defined; P5* and P6 verified by exhaustive / SAT computation (`stifle5.c`, `satsearch.py`, `boolprops.py`) |
| wiring | random near-regular wiring satisfies (W2) with s = γn | proved (first moment, §3); measured s* in §4 |
| Lemma G | PC_F (any field) degree > (1−2ε)s / (6d₀C(k−1,2)) = Ω(n) for every y | **proved** (MN Thm 3.8 + Claims 1–2); core Lemma R tested exactly (0 violations) |
| Pang | Res(⊕) size ≥ exp(D²/(2048n)) = exp(c²n/2048) once D ≥ max(32, 8k) | machine-checked by Ahmed (resxor-degree-size, `pangThm11_dag`), bridged to `ResLin` in `lean/PangBridge.lean` (`pangDegreeSize_holds`); the paper is a preprint, not refereed |
| learner | `key_iff_sat`: post y has a key ⇔ goldCSP(P,S,y) is satisfiable; M3 gadget native (≤ 3 ports, θ ∈ {0,1}, cap 1), arbitrary 5-input P | proved in Lean (m3/results.md, modulo the named `M2CellMatch` / `M4Coincidence` hypotheses) |
| conclusion | every Res(⊕) certificate that a post-state y outside the image has no key, written as canonCNF(goldCSP), has size exp(Ω(n)) | follows (k = 5 today) |

**Open items for the chosen object:**
1. A k = 6 gadget (`Fin 64`) for the resilient P6. This is a parameter generalisation of M3 and is not in Lean.
2. Transfer to a CNF encoding of histories rather than the CSP. The extractor `xOf` is a projection, but the encoding still has to be checked as a Res(⊕)-friendly substitution.
3. Usable constants. This needs better expansion than the first moment gives, and Pang's 2048.
4. Cryptographic soundness at Δ ≈ 1.5–3 for predicates with correlation 1/4–3/8. The Bogdanov–Qiao-type attacks need m ≥ Cn with large C. This has not been checked.

## 7. Files

- `boolprops.py`: computes Walsh spectra, resilience, degree, AR immunity and stifle level for predicates.
- `stifle5.c` and `stifle5.txt`: exhaustive enumeration of all 2³² 5-ary functions; 97,536 are 2-stifled, all balanced, none 1-resilient.
- `k5all.py`: correlation distribution over those 97,536 functions.
- `satsearch.py`: SAT search for predicates that are s-stifled and t-resilient. Results: (6,2,1) is SAT; (6,2,2) and (6,2,3) are UNSAT; (7,2,2) is undecided after 28 min (`sat72.log`).
- `rlemma.py`: exact test of Lemma R.
- `bnd.py` and `bndc.cpp`: adversarial boundary search. Modes: `AFF`, `LEX`, `PAIRED`.
- `firstmoment.py`: expansion constants.
- `pcdrv.py`, `sweep*.sh`, `sweep*.log`: PC degree runs.

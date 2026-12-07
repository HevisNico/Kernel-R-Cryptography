# MAJ5∘XOR_r as the learner's predicate

Date: 2026-12-07. The harnesses are adapted from `../pc-degree/` and `../parity-solvers/`. The noisy-quadratic attacks are in `noisy-quadratic/`, and the Lean statements in `lean/MajXor*.lean` and `lean/PCSubst.lean`.

P_r(x) = MAJ5(z_1, …, z_5), where z_t = XOR of the r inputs in block t, and positions t·r … t·r+r−1 form block t. The arity is k = 5r.

## 0. Verdict

- **Adopt r = 3** (arity 15). It is the smallest r that is 2-resilient, and r = 2 is broken in practice:
  - On planted MAJ5∘XOR_2, a polynomial-time spectral attack followed by greedy clean-up finds a preimage at n = 5000–50000 with Δ = 3, and at n = 5000 with Δ = 2. At n = 20000, Δ = 2, it satisfies all but 2–6 outputs. At Δ = 1.5 it gets 92 % of the outputs (§3d).
  - On the same instances with r = 3, the attack gets overlap 0.
- **Cost.** Use the existing Lean gadget unchanged on an extended CSP (§2B): 2n + 964m cells, against 2n + 159m for xorAnd. Fan-in stays ≤ 3, θ ≤ 1 and cap 1. The depth is unchanged (2 in E, 5 in R), so M4's obligation does not grow. The key length is 2n + 10m + 3.
  - By contrast, the naive minterm gadget at arity 15 needs 327,679 cells per output and depth 15 in R.
- **Hardness at small n strongly supports it.** Every attack scales far worse than on xorAnd:
  - CDCL and CMS+Gauss–Jordan: log2(time) ≈ (0.32–0.42)·n at r = 3, against 0.05–0.09 for xorAnd. At equal wall-clock (~60 s), the solvers reach n ≈ 45–50 for r = 3, n ≈ 80–100 for r = 2 and n ≈ 200–300 for xorAnd.
  - Gauss–Jordan never helps.
  - Guess-and-determine with linear propagation: 2^(0.60–0.62 n) nodes at r = 3 and 2^(0.32–0.39 n) at r = 2. xorAnd's linearisation attack is 2^(0.09–0.16 n).
  - All of these are small-n fits (n ≤ 50), not asymptotics.
- **Two caveats.**
  1. MAJ5 equals the quadratic 1 + e1 + e2 everywhere except at 00000 and 11111. So every output is a degree-2 equation in x that holds with probability 15/16. The correlation with degree-2 polynomials is 7/8 for every r. No attack at m = Θ(n) is known that uses this.
  2. PC degree at n ≤ 24 is 5, i.e. axiom degree + 1. This is the same small-n plateau as P5* and maj5, and says nothing either way.

## 1. Exact properties (`props.py`, `lowdeg.c`)

| property | r = 1 (maj5) | r = 2 | r = 3 |
|---|---|---|---|
| arity | 5 | 10 | 15 |
| balanced | yes | yes | yes |
| 2-stifled (exact stifle level) | yes (2) | yes (2) | yes (2) |
| resiliency | 0 | 1 | **2** |
| nonzero Walsh weights, max \|corr\| | w=1: 3/8; w=3: 1/8; w=5: 3/8 | w=2: 3/8; w=6: 1/8; w=10: 3/8 | w=3: 3/8; w=9: 1/8; w=15: 3/8 |
| ANF degree | 4 | 4 | 4 |
| algebraic immunity (f, 1+f) | 3, 3 | 3, 3 | 3, 3 |
| best corr. with degree ≤ 1 | 3/8 | 3/8 | 3/8 |
| best corr. with degree ≤ 2 | 7/8 (exact) | ≥ 7/8 | ≥ 7/8 |
| best corr. with degree ≤ 3 | 7/8 (exact) | ≥ 7/8 | ≥ 7/8 |

**Why these values.**
- *Resiliency and Walsh weights.* Ŵ(P_r)(S) ≠ 0 only when S is a union of whole blocks, and then it equals Ŵ(MAJ5) on the block set. So the resiliency is r·1 − 1 = r − 1, and the smallest nonzero weight is r.
- *Degree and AI.* Substituting linear forms cannot raise the degree, so the degree is 4 and AI ≤ 3. The computation gives exactly 3.
- *Stifling.* Two positions touch at most 2 blocks, and fixing 3 untouched blocks to b forces the output. Three positions in three different blocks cannot be stifled.
- *Low-degree correlation.* For r > 1, the lower bound comes from q(z) with z the block parities. The z are uniform and independent, so the correlation is preserved. `lowdeg.c` (exhaustive over all 2^26 cubics) shows MAJ5 ⊕ (1 + e1 + e2) = [z = 00000] + [z = 11111].
- *Symmetry under complementing x.* For r = 2, f(x̄) = f(x), so every image has ≥ 2 preimages. For r = 3, f(x̄) = ¬f(x).

**Attack regimes.**
- **Bogdanov–Qiao** (correlation with one input, m ≥ C·n): applies only to r = 1. For r = 2, the analogous attack on 2-sparse correlations (noisy 2-XOR / Z₂-synchronisation on a sparse graph) works at linear m:
  - Each output gives 5 pair equations, each correct with probability 11/16, so the mean degree is 10Δ.
  - The Kesten–Stigum condition (3/8)²·10Δ > 1 holds for Δ > 0.71.
  - So Δ ∈ {1.5, 2, 3} lies inside the poly-time regime, and §3d confirms it in practice.
- **2-resilient (r = 3).** Correlations live on 3-sparse parities. Known spectral, SoS and low-degree attacks need m ≳ n^{(t+1)/2} = n^{1.5} (Allen–O'Donnell–Witmer; Kothari–Mori–O'Donnell–Witmer give matching SoS lower bounds for 2-wise-uniform predicates). This is the standard reason Goldreich-type candidates at linear stretch need resiliency ≥ 2. **r = 3 is therefore the smallest admissible r.**
- **Applebaum–Lovett** (rational degree / AI e = 3): linearisation-type attacks need m ≈ n^{e} or so (at least ≫ n). They are irrelevant at m = Θ(n).
- **Noisy quadratic structure** (7/8 correlation with degree 2): linearising a noisy quadratic system needs ~n²/2 equations. I know of no attack at m = Θ(n), but it is a structural weakness that xorAnd does not share in this form.

## 2. Gadget (`gadget_count.py`)

**(A) NativeGadget's own construction at arity 5r** (not covered in Lean: the gadget fixes `Fin 32` / 5-bit words):
- Per output: 2^k minterm detectors.
- Each detector has a mismatch OR of k literals built from 3-input θ = 0 cells, using ⌈(k−1)/2⌉ cells.
- Two binary OR trees of 2^k − 1 nodes, and 1 readout.

| r | k | cells / output | depth E | depth R |
|---|---|---|---|---|
| 1 | 5 | 159 (matches `size_bound`) | 2 | 5 |
| 2 | 10 | 8,191 | 3 | 10 |
| 3 | 15 | 327,679 | 3 | 15 (10 with 3-input tree cells) |

This is useless at r = 3: 2000× larger than xorAnd per output, and R-depth 15 against the 4 that was checked.

**(B) Structured construction: the existing Lean gadget on an extended CSP (recommended).** The witness supplies the block parities as extra race bits, so no logic depth is added.
- Variables: n' = n + 5m, namely x_1..x_n and z_{j,t} for j ∈ [m], t ∈ [5].
- Outputs: m' = 6m.
  - **Check outputs** (j, t): predicate C_r(w) = w_0 ⊕ w_1 ⊕ … ⊕ w_r (arity r + 1 ≤ 5), wired to (z_{j,t}, block t of S_j). Pad to 5 positions by repeating a position, as `Circuit.chkS` does; the predicate ignores the padding. The public value is 0.
  - **Main outputs** j: predicate MAJ5, wired to (z_{j,1}, …, z_{j,5}). The public value is y_j.
- The network is `NativeGold.net P' S'` verbatim. NativeGadget proves `key_iff_sat`, `keys_iff_preimage` and `nativeCells` for **arbitrary per-output 5-input predicates and arbitrary wiring (no hypothesis on S, repeats allowed)**. So:
  - a key for post(0^{5m}, y) exists ⇔ goldCSP(P', S', (0, y)) is satisfiable ⇔ ∃x: MAJ5∘XOR_r(x_{S_j}) = y_j for all j.
  - The last step is the elementary lemma "z is forced to the block parities", the analogue of `Circuit.chk_inverts`, about 20 lines of Lean. That lemma is not written yet.
  - The extractor is xOf restricted to the first n race bits (linear). The encoder is `honest` with z set to the true parities.
- **Size.** 2n' + 159m' = **2n + 964m cells**. Fan-in ≤ 3, θ ∈ {0, 1}, cap 1. Depth 2 in E and 5 in R, i.e. exactly xorAnd's M4 obligation. Key length 2n + 10m + 3.
  - With a specialised arity-4 check gadget (`Fin 16`; 79 cells; not in Lean) it would be 2n + 564m.
- **Proof-complexity transfer to the extended CSP.**
  - Res(⊕) is closed under affine substitution. Apply z_{j,t} := XOR(block) to a refutation of canonCNF(ext):
    - the check clauses become tautological linear clauses, each derivable in O(1) size;
    - the MAJ clauses become linear clauses, each derivable from canonCNF(P_r) in 2^{O(r)} size.
  - So size(P_r) ≤ O(size(ext)) + m·2^{O(r)}, and Lemma G + Pang's lower bound transfers.
  - The same substitution maps a degree-d PC refutation of ext to a degree-max(d, 5r) refutation of canonCNF(P_r), so Lemma G's degree bound transfers too.
  - Lemma G itself applies to P_r because it is 2-stifled. Its constant uses C(k−1, 2) = 91 at k = 15, against 6 at k = 5. It needs expansion (k−1−ε) = 14−ε, which holds for random 15-scopes with s = Ω(n) by the same first-moment argument as `../reslin-general/README.md` §3, with worse γ.

## 3. Kill tests

**Instances (`gen.py`).** n variables, m = round(Δn) outputs, scopes `random.sample(range(n), 5r)` (uniform injective), y uniform. Every solved run was UNSAT (random y lies outside the image).
- **Encoding for the solvers.** Tseitin-style auxiliary block variables b_{j,t}:
  - plain CNF: 2^r clauses per block for b ↔ XOR, plus 16 MAJ5 clauses on b;
  - the canonical CNF over x alone has 2^{14} clauses of width 15 per output at r = 3 and is not used.

**Solvers (`run1.py`, `sweep.py`).** 5 seeds per point, 3 parallel workers, so timings carry concurrency noise from the G&D and PC jobs.
- `cms_plain`: CryptoMiniSat 5.18.1 with xor = 0.
- `cadical`: CaDiCaL 1.5.3.
- `cms_gj_xor`: native XOR clauses b ⊕ x… = 0, plus the MAJ clauses, with Gauss–Jordan on. 1–10 matrices are built.
- r = 3 Δ = 1.5 and r = 3 Δ = 2 `cms_plain`: cap 200 s, stop once the median exceeds 40 s. All other ladders: cap 150 s, stop at 20 s.
- `cadical` was not run at r = 2.

### (a) Solver scaling. Fits of log2(median time) = b·n + c

Fits use points with no timeouts. See the appendix for every point.

| Δ | r = 3: cms_plain / cadical / cms_gj_xor | r = 2: cms_plain / cms_gj_xor | xorAnd (parity-solvers): cms_plain / cadical / cms_gj_xor |
|---|---|---|---|
| 1.5 | 0.399 / 0.370 / 0.423 (n 20–45) | 0.214 / 0.216 (n 40–80) | 0.068 / 0.091 / 0.069 (n 40–200) |
| 2 | 0.329 / 0.349 / 0.384 (n 20–45) | 0.189 / 0.166 (n 40–80) | 0.077 / 0.068 / 0.072 |
| 3 | 0.319 / 0.331 / 0.358 (n 20–50) | 0.157 / 0.168 (n 40–100) | 0.056 / 0.048 / 0.056 |

Conflicts grow at 0.27–0.37 n for r = 3 and 0.14–0.18 n for r = 2. R²_exp is 0.98–1.00, and it beats the polynomial fit everywhere.

**Equal-time comparison** (median ≈ 20–90 s):

| | n reached |
|---|---|
| r = 3 | 45 (Δ = 1.5, 2), 50 (Δ = 3) |
| r = 2 | 80 (Δ = 1.5), 80–100 (Δ = 2, 3) |
| xorAnd | 200 / 250 / 300 |

At n = 40, Δ = 1.5: xorAnd takes 0.07 s, r = 3 takes 12 s.

Gauss–Jordan is never better than plain CDCL; at r = 3 it is 1.2–2× slower. The native-XOR view gains nothing, because each output is non-linear in its 5 forms and the linear parts never close up.

### (b) Guess-and-determine (`gdtree.cpp`, `gd_run.py`, `gd_sweep.py`)

xorAnd's linearisation (guess AND inputs) has no analogue here: no restriction of a few variables makes MAJ5∘XOR affine unless 4 whole block values are fixed with a 2–2 split. So I used the natural parity-decision-tree attack, which is a tree-like Res(⊕) refutation:
- **State.** An affine system A in echelon form.
- **Propagation.** For each output, count its forms determined equal to y_j (a) and not equal to y_j (b):
  - b ≥ 3: conflict;
  - a ≥ 3: satisfied;
  - b = 2: every undetermined form := y_j (new linear equations).
  - Iterate to a fixpoint.
- **Branching.** On an undetermined form of the output with the largest b (ties broken by smaller a).
- **Measure.** Tree nodes, with a cap of 10^7 nodes.

Fits of log2(median nodes) = b·n:

| Δ | r = 3 (n 16–36) | r = 2 (n 20–55) | xorAnd linearisation α (n = 10³–1.6·10⁴) |
|---|---|---|---|
| 1.5 | 0.602 (n = 40: all 5 runs hit the 10⁷ cap) | 0.392 | 0.159 |
| 2 | 0.624 | 0.358 | 0.124 |
| 3 | 0.618 | 0.319 | 0.089 |

R² is 0.993–1.000 for every row.

At these sizes this G&D is weaker than CDCL. Its exponent at r = 3 is 4–7× xorAnd's linearisation exponent. A better branching rule could lower it. The point is that the cheap linearisation that gives xorAnd its 2^{0.09n} upper bound does not exist for P_r.

### (c) PC degree over GF(2) (`pcdrv.py` + `pc.cpp` from pc-degree)

- **Axioms.** The multilinear violation indicator of each constraint over x (degree 4).
- **Instances.** Unsatisfiable instances only, decided by exhaustive check. Minimal refutation degree, ≤ 130k columns.

Each cell lists the minimal degree for each of 3 instances.

| r | Δ | n = 12 | 16 | 20 | 24 |
|---|---|---|---|---|---|
| 2 | 1.5 | 5,5,5 | 5,5,5 | 5,5,5 | 5,5,5 |
| 2 | 2 | 5,5,5 | 5,5,5 | 5,5,5 | – |
| 2 | 3 | 5,5,5 | 5,5,5 | 5,5,5 | – |
| 3 | 1.5 | – | 5,5,5 | 5,5,5 | 5,5,5 |
| 3 | 2 | – | 5,5,5 | 5,5,5 | 5,5,5 |
| 3 | 3 | – | 5,5,5 | 5,5,5 | 5,5,5 |

Degree 4 never refutes.

Throughout, the minimal degree is axiom degree + 1 = 5, for both r. This is the same plateau `../reslin-general/` found for P5* (4) and maj5 (5); it is not a hardness signal. Degree 5 at n = 24 costs 2–8 min, and degree 6 at n = 24 (190k columns) is out of reach.

### (d) Correlation attack on planted instances (`spectral.py`)

The attack uses the 1-resilience gap of r = 2:
- Build a signed graph on pairs inside each block, with weight (−1)^{y_j}.
- Take the bottom eigenvector of the Bethe–Hessian.
- Run parallel greedy flips that maximise the number of satisfied outputs.

Overlap is |⟨sign v, σ⟩|/n. "Solved" means f(x̂) = y, i.e. a preimage was found (x̂ = x, x̄ or another preimage).

| r | Δ | n | overlap (seeds 0, 1, 2) | outputs satisfied after clean-up |
|---|---|---|---|---|
| 2 | 1.5 | 5000 / 20000 / 50000 | 0.70–0.73 | 91.7–92.9 % |
| 2 | 2 | 5000 | 0.82–0.84 | **100 % (3/3 solved)** |
| 2 | 2 | 20000 | 0.83–0.84 | 99.985–99.995 % (2–6 outputs left) |
| 2 | 3 | 5000 / 20000 / 50000 | 0.93–0.95 | **100 % (all solved)** |
| 3 | 1.5 / 2 / 3 | 20000 | 0.0006–0.007 | – (no 2-sparse correlation) |

So **r = 2 is invertible in polynomial time at Δ ≥ 2**. At Δ = 1.5, a weak-recovery estimate with about 86 % correct bits is obtained. That r = 3 resists this attack is expected, since it is 2-resilient. It is not evidence of security on its own.

## 4. Recommendation and costs

| | xorAnd | MAJ5∘XOR_2 | **MAJ5∘XOR_3** |
|---|---|---|---|
| arity | 5 | 10 | **15** |
| 2-stifled (Lemma G applies) | no | yes | **yes** |
| resiliency | 2 (correlation 1/2 with x_0 ⊕ x_1 ⊕ x_2) | 1 | **2** |
| poly-time attack at m = Θ(n) | linear G&D 2^{0.09–0.16n} (exponential) | **yes: spectral + clean-up, Δ ≥ 2** | none known |
| gadget cells (native, Lean-covered) | 2n + 159m | 2n + 964m | **2n + 964m** |
| depth E / R for M4 | 2 / 5 | 2 / 5 | **2 / 5** |
| key length | 2n + 3 | 2n + 10m + 3 | **2n + 10m + 3** |
| CDCL exponent (small n) | 0.05–0.09 | 0.16–0.22 | **0.32–0.42** |

**Adopt r = 3.**
- Lean work needed: the ~20-line extended-CSP lemma (z forced). The gadget, `key_iff_sat` and `nativeCells` are reused verbatim. The proof-complexity side follows from Lemma G + Pang via the affine substitution of §2B.
- Open:
  1. the extension lemma in Lean;
  2. Lemma G's constant at k = 15, which is worse because of C(14, 2) = 91 and weaker first-moment expansion;
  3. the noisy-quadratic structure of MAJ5. For a margin against it, a different 5-ary outer predicate that is 2-stifled with low degree-2 correlation could replace MAJ5; P5* has AI 3 and degree 3, but it is not symmetric, so its composition needs the same check.

## Files

- `props.py`: exact properties. `lowdeg.c`: exhaustive low-degree approximation of MAJ5.
- `gen.py`, `run1.py`, `sweep.py`: solver sweeps; `results.jsonl`, `sweep.log`, `sweep2.log`.
- `gdtree.cpp`, `gd_run.py`, `gd_sweep.py`: G&D; `gd.jsonl`, `gd_sweep*.log`.
- `pc.cpp` (copied verbatim), `pcdrv.py`: PC degree; `pc.jsonl`, `pc.log`, `pc2.log`.
- `spectral.py`: correlation attack; `spectral.log`.
- `gadget_count.py`: cell counts and depths.
- `fit.py`: all tables in the appendix.

## Appendix: all points (output of `fit.py`)

| cfg | r | Δ | n | answers | median time (s) | median conflicts |
|---|---|---|---|---|---|---|
| cadical | 3 | 1.5 | 20 | {'UNSAT': 5} | 0.129 | 3100 |
| cadical | 3 | 1.5 | 25 | {'UNSAT': 5} | 0.557 | 10047 |
| cadical | 3 | 1.5 | 30 | {'UNSAT': 5} | 1.77 | 33194 |
| cadical | 3 | 1.5 | 35 | {'UNSAT': 5} | 4.39 | 82856 |
| cadical | 3 | 1.5 | 40 | {'UNSAT': 5} | 24.5 | 265276 |
| cadical | 3 | 1.5 | 45 | {'UNSAT': 5} | 88.5 | 876065 |
| cadical | 3 | 2.0 | 20 | {'UNSAT': 5} | 0.043 | 3010 |
| cadical | 3 | 2.0 | 25 | {'UNSAT': 5} | 0.167 | 9065 |
| cadical | 3 | 2.0 | 30 | {'UNSAT': 5} | 0.468 | 26727 |
| cadical | 3 | 2.0 | 35 | {'UNSAT': 5} | 1.24 | 55702 |
| cadical | 3 | 2.0 | 40 | {'UNSAT': 5} | 5.07 | 180810 |
| cadical | 3 | 2.0 | 45 | {'UNSAT': 5} | 21.7 | 583068 |
| cadical | 3 | 3.0 | 20 | {'UNSAT': 5} | 0.05 | 2668 |
| cadical | 3 | 3.0 | 25 | {'UNSAT': 5} | 0.153 | 7221 |
| cadical | 3 | 3.0 | 30 | {'UNSAT': 5} | 0.404 | 16897 |
| cadical | 3 | 3.0 | 35 | {'UNSAT': 5} | 1.1 | 44623 |
| cadical | 3 | 3.0 | 40 | {'UNSAT': 5} | 3.02 | 113092 |
| cadical | 3 | 3.0 | 45 | {'UNSAT': 5} | 15.1 | 337746 |
| cadical | 3 | 3.0 | 50 | {'UNSAT': 5} | 54.1 | 810024 |
| cms_gj_xor | 2 | 1.5 | 40 | {'UNSAT': 5} | 0.163 | 6202 |
| cms_gj_xor | 2 | 1.5 | 60 | {'UNSAT': 5} | 2.91 | 71170 |
| cms_gj_xor | 2 | 1.5 | 80 | {'UNSAT': 5} | 65.9 | 757163 |
| cms_gj_xor | 2 | 2.0 | 40 | {'UNSAT': 5} | 0.296 | 3889 |
| cms_gj_xor | 2 | 2.0 | 60 | {'UNSAT': 5} | 1.57 | 37215 |
| cms_gj_xor | 2 | 2.0 | 80 | {'UNSAT': 5} | 29.9 | 260019 |
| cms_gj_xor | 2 | 3.0 | 40 | {'UNSAT': 5} | 0.178 | 2357 |
| cms_gj_xor | 2 | 3.0 | 60 | {'UNSAT': 5} | 1.36 | 16060 |
| cms_gj_xor | 2 | 3.0 | 80 | {'UNSAT': 5} | 18.7 | 153502 |
| cms_gj_xor | 2 | 3.0 | 100 | {'TIMEOUT': 3, 'UNSAT': 2} | inf | 757399.0 |
| cms_gj_xor | 3 | 1.5 | 20 | {'UNSAT': 5} | 0.107 | 4143 |
| cms_gj_xor | 3 | 1.5 | 25 | {'UNSAT': 5} | 0.728 | 25133 |
| cms_gj_xor | 3 | 1.5 | 30 | {'UNSAT': 5} | 3.27 | 92676 |
| cms_gj_xor | 3 | 1.5 | 35 | {'UNSAT': 5} | 7.66 | 229975 |
| cms_gj_xor | 3 | 1.5 | 40 | {'UNSAT': 5} | 50.8 | 785967 |
| cms_gj_xor | 3 | 2.0 | 20 | {'UNSAT': 5} | 0.114 | 4765 |
| cms_gj_xor | 3 | 2.0 | 25 | {'UNSAT': 5} | 0.401 | 17394 |
| cms_gj_xor | 3 | 2.0 | 30 | {'UNSAT': 5} | 1.67 | 65737 |
| cms_gj_xor | 3 | 2.0 | 35 | {'UNSAT': 5} | 4.13 | 145188 |
| cms_gj_xor | 3 | 2.0 | 40 | {'UNSAT': 5} | 27.3 | 719046 |
| cms_gj_xor | 3 | 3.0 | 20 | {'UNSAT': 5} | 0.155 | 3844 |
| cms_gj_xor | 3 | 3.0 | 25 | {'UNSAT': 5} | 0.522 | 12492 |
| cms_gj_xor | 3 | 3.0 | 30 | {'UNSAT': 5} | 2.45 | 45909 |
| cms_gj_xor | 3 | 3.0 | 35 | {'UNSAT': 5} | 7.43 | 116717 |
| cms_gj_xor | 3 | 3.0 | 40 | {'UNSAT': 5} | 20.2 | 375360 |
| cms_plain | 2 | 1.5 | 40 | {'UNSAT': 5} | 0.175 | 5536 |
| cms_plain | 2 | 1.5 | 60 | {'UNSAT': 5} | 2.73 | 68465 |
| cms_plain | 2 | 1.5 | 80 | {'UNSAT': 5} | 65.3 | 819524 |
| cms_plain | 2 | 2.0 | 40 | {'UNSAT': 5} | 0.105 | 4389 |
| cms_plain | 2 | 2.0 | 60 | {'UNSAT': 5} | 1.5 | 41220 |
| cms_plain | 2 | 2.0 | 80 | {'UNSAT': 5} | 19.7 | 285401 |
| cms_plain | 2 | 2.0 | 100 | {'TIMEOUT': 5} | inf | None |
| cms_plain | 2 | 3.0 | 40 | {'UNSAT': 5} | 0.141 | 2959 |
| cms_plain | 2 | 3.0 | 60 | {'UNSAT': 5} | 0.643 | 17229 |
| cms_plain | 2 | 3.0 | 80 | {'UNSAT': 5} | 5.63 | 102761 |
| cms_plain | 2 | 3.0 | 100 | {'UNSAT': 5} | 97.7 | 940190 |
| cms_plain | 3 | 1.5 | 20 | {'UNSAT': 5} | 0.0616 | 3187 |
| cms_plain | 3 | 1.5 | 25 | {'UNSAT': 5} | 0.245 | 11881 |
| cms_plain | 3 | 1.5 | 30 | {'UNSAT': 5} | 0.646 | 33490 |
| cms_plain | 3 | 1.5 | 35 | {'UNSAT': 5} | 2.12 | 83932 |
| cms_plain | 3 | 1.5 | 40 | {'UNSAT': 5} | 12.1 | 259792 |
| cms_plain | 3 | 1.5 | 45 | {'UNSAT': 5} | 74.1 | 1289398 |
| cms_plain | 3 | 2.0 | 20 | {'UNSAT': 5} | 0.147 | 3102 |
| cms_plain | 3 | 2.0 | 25 | {'UNSAT': 5} | 0.634 | 8942 |
| cms_plain | 3 | 2.0 | 30 | {'UNSAT': 5} | 1.62 | 28817 |
| cms_plain | 3 | 2.0 | 35 | {'UNSAT': 5} | 5.29 | 51194 |
| cms_plain | 3 | 2.0 | 40 | {'UNSAT': 5} | 22.4 | 207606 |
| cms_plain | 3 | 2.0 | 45 | {'UNSAT': 5} | 39.5 | 651793 |
| cms_plain | 3 | 3.0 | 20 | {'UNSAT': 5} | 0.0678 | 3306 |
| cms_plain | 3 | 3.0 | 25 | {'UNSAT': 5} | 0.196 | 7341 |
| cms_plain | 3 | 3.0 | 30 | {'UNSAT': 5} | 0.655 | 17422 |
| cms_plain | 3 | 3.0 | 35 | {'UNSAT': 5} | 1.47 | 50178 |
| cms_plain | 3 | 3.0 | 40 | {'UNSAT': 5} | 4.15 | 119698 |
| cms_plain | 3 | 3.0 | 45 | {'UNSAT': 5} | 14 | 360727 |
| cms_plain | 3 | 3.0 | 50 | {'UNSAT': 5} | 64.9 | 887699 |

| cfg | r | Δ | n range | time 2^{bn}: b | R² | time n^k: k | R² | confl b | R² |
|---|---|---|---|---|---|---|---|---|---|
| cadical | 3 | 1.5 | 20–45 | 0.370 | 0.994 | 7.86 | 0.976 | 0.321 | 0.999 |
| cadical | 3 | 2.0 | 25–45 | 0.349 | 0.991 | 8.15 | 0.969 | 0.295 | 0.994 |
| cadical | 3 | 3.0 | 20–50 | 0.331 | 0.993 | 7.44 | 0.959 | 0.276 | 0.999 |
| cms_gj_xor | 2 | 1.5 | 40–80 | 0.216 | 0.999 | 8.56 | 0.986 | 0.173 | 1.000 |
| cms_gj_xor | 2 | 2.0 | 40–80 | 0.166 | 0.975 | 6.49 | 0.936 | 0.152 | 0.998 |
| cms_gj_xor | 2 | 3.0 | 40–80 | 0.168 | 0.995 | 6.60 | 0.971 | 0.151 | 0.998 |
| cms_gj_xor | 3 | 1.5 | 20–40 | 0.423 | 0.986 | 8.47 | 0.986 | 0.367 | 0.985 |
| cms_gj_xor | 3 | 2.0 | 20–40 | 0.384 | 0.990 | 7.60 | 0.972 | 0.351 | 0.992 |
| cms_gj_xor | 3 | 3.0 | 20–40 | 0.358 | 0.994 | 7.16 | 0.995 | 0.329 | 0.998 |
| cms_plain | 2 | 1.5 | 40–80 | 0.214 | 0.998 | 8.43 | 0.981 | 0.180 | 1.000 |
| cms_plain | 2 | 2.0 | 40–80 | 0.189 | 1.000 | 7.48 | 0.992 | 0.151 | 0.998 |
| cms_plain | 2 | 3.0 | 40–100 | 0.157 | 0.981 | 6.92 | 0.929 | 0.138 | 0.997 |
| cms_plain | 3 | 1.5 | 20–45 | 0.399 | 0.987 | 8.39 | 0.952 | 0.331 | 0.993 |
| cms_plain | 3 | 2.0 | 20–45 | 0.329 | 0.990 | 7.04 | 0.989 | 0.303 | 0.993 |
| cms_plain | 3 | 3.0 | 20–50 | 0.319 | 0.994 | 7.18 | 0.965 | 0.273 | 0.998 |

| r | Δ | n | answers | median nodes |
|---|---|---|---|---|
| 2 | 1.5 | 20 | {'UNSAT': 5} | 319 |
| 2 | 1.5 | 25 | {'UNSAT': 5} | 1.1e+03 |
| 2 | 1.5 | 30 | {'UNSAT': 5} | 4.4e+03 |
| 2 | 1.5 | 35 | {'UNSAT': 5} | 1.7e+04 |
| 2 | 1.5 | 40 | {'UNSAT': 5} | 7.21e+04 |
| 2 | 1.5 | 45 | {'UNSAT': 5} | 2.85e+05 |
| 2 | 1.5 | 50 | {'UNSAT': 5} | 9.6e+05 |
| 2 | 1.5 | 55 | {'UNSAT': 5} | 4.13e+06 |
| 2 | 2.0 | 20 | {'UNSAT': 5} | 297 |
| 2 | 2.0 | 25 | {'UNSAT': 5} | 769 |
| 2 | 2.0 | 30 | {'UNSAT': 5} | 2.02e+03 |
| 2 | 2.0 | 35 | {'UNSAT': 5} | 5.96e+03 |
| 2 | 2.0 | 40 | {'UNSAT': 5} | 2.5e+04 |
| 2 | 2.0 | 45 | {'UNSAT': 5} | 1.36e+05 |
| 2 | 2.0 | 50 | {'UNSAT': 5} | 3.97e+05 |
| 2 | 2.0 | 55 | {'UNSAT': 5} | 1.33e+06 |
| 2 | 3.0 | 20 | {'UNSAT': 5} | 183 |
| 2 | 3.0 | 25 | {'UNSAT': 5} | 469 |
| 2 | 3.0 | 30 | {'UNSAT': 5} | 1.12e+03 |
| 2 | 3.0 | 35 | {'UNSAT': 5} | 3.92e+03 |
| 2 | 3.0 | 40 | {'UNSAT': 5} | 9.26e+03 |
| 2 | 3.0 | 45 | {'UNSAT': 5} | 4.53e+04 |
| 2 | 3.0 | 50 | {'UNSAT': 5} | 1.52e+05 |
| 2 | 3.0 | 55 | {'UNSAT': 5} | 3.12e+05 |
| 3 | 1.5 | 16 | {'UNSAT': 5} | 989 |
| 3 | 1.5 | 20 | {'UNSAT': 5} | 7.43e+03 |
| 3 | 1.5 | 24 | {'UNSAT': 5} | 3.68e+04 |
| 3 | 1.5 | 28 | {'UNSAT': 5} | 1.93e+05 |
| 3 | 1.5 | 32 | {'UNSAT': 5} | 1e+06 |
| 3 | 1.5 | 36 | {'UNSAT': 5} | 4.43e+06 |
| 3 | 1.5 | 40 | {'LIMIT': 5} | 1e+07 |
| 3 | 2.0 | 16 | {'UNSAT': 5} | 731 |
| 3 | 2.0 | 20 | {'UNSAT': 5} | 5.15e+03 |
| 3 | 2.0 | 24 | {'UNSAT': 5} | 1.96e+04 |
| 3 | 2.0 | 28 | {'UNSAT': 5} | 1.51e+05 |
| 3 | 2.0 | 32 | {'UNSAT': 5} | 5.64e+05 |
| 3 | 2.0 | 36 | {'UNSAT': 5} | 5.27e+06 |
| 3 | 3.0 | 16 | {'UNSAT': 5} | 609 |
| 3 | 3.0 | 20 | {'UNSAT': 5} | 2.88e+03 |
| 3 | 3.0 | 24 | {'UNSAT': 5} | 1.77e+04 |
| 3 | 3.0 | 28 | {'UNSAT': 5} | 6.94e+04 |
| 3 | 3.0 | 32 | {'UNSAT': 5} | 4.97e+05 |
| 3 | 3.0 | 36 | {'UNSAT': 5} | 3.38e+06 |

| r | Δ | n range | nodes 2^{bn}: b | R² |
|---|---|---|---|---|
| 2 | 1.5 | 20–55 | 0.392 | 1.000 |
| 2 | 2.0 | 20–55 | 0.358 | 0.993 |
| 2 | 3.0 | 20–55 | 0.319 | 0.994 |
| 3 | 1.5 | 16–36 | 0.602 | 0.998 |
| 3 | 2.0 | 16–36 | 0.624 | 0.996 |
| 3 | 3.0 | 16–36 | 0.618 | 0.997 |

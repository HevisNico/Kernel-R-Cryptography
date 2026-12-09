# Rung 2: circuits (and guarded networks) with few negations

**Status: proved in Lean, no `sorry`, no open hypothesis.** File `NegPoly.lean` (1216 lines),
built by `lake build` with `warningAsError = true` and covered by `Audit.lean`'s
`#audit_project` (only `propext`, `Classical.choice`, `Quot.sound`).

## 0. Result

Negation gates are the circuit counterpart of kernel-R's inverter cells ("erasures").
`n` = number of input bits.

> **Theorem (`recMaj_poly_exponential`).** For all `t ≥ 2` and `j ≥ 0` there is a prime
> `p ≤ 128 t² (log₂ t + 1)` such that the monotone function `f = recMaj (polyFn p t) j` on
> `n = (2^(j+1) − 1) p²` inputs (`card_blk`) satisfies: every circuit with at most `j` NOT
> gates computing `f` has at least `8^t / 2` gates.

`f` is monotone (`recMaj_mono`) and in NP (a witness is a polynomial for each of the
`≤ 2^(j+1) − 1` active copies of Andreev's function and a choice of two children at each
majority gate).

**Asymptotics.** `j + 1 = ⌊log₂(n/p² + 1)⌋ ≥ log₂ n − 2 log₂ p − 1` (pad unused inputs).
* `t = log₂ n · log₂ log₂ n`: size `≥ n^(3 log₂ log₂ n) / 2` (superpolynomial) for every circuit
  with `j ≥ log₂ n − 4 log₂ log₂ n − 6 log₂ log₂ log₂ n − O(1)` NOT gates.
* trade-off: `j` NOT gates force size `2^Ω((n / 2^j)^(1/4) / √(log n))`; `j = 0` is the
  monotone bound of `MonoPoly.lean`.
* Fischer (1975): `⌈log₂(n+1)⌉` NOT gates suffice to compute any function with polynomial
  overhead, so for functions in P the count `log₂ n − O(log log n)` is within `O(log log n)` of
  optimal; a superpolynomial bound at `log₂ n + O(1)` NOTs for a function in NP would separate
  NP from P/poly. (POLY is not known to be in P, so there is no contradiction either way.)

**Networks (`netInv_recMaj_lower`, `nativeInv_recMaj_lower`).** A guarded network
(`OrderNecessity.Net`) with inverter cells anywhere in the DAG (`NetInv`), fan-in `≤ Δ`, state
below the cap `C`, at most `j` inverter cells, one of whose cells computes `f`, satisfies
`8^t ≤ 2 ((2^(j+1) − 1) p² + n (Δ + 1 + cellCost Δ (C Δ)))`; in the native fragment
`8^t ≤ 2 ((2^(j+1) − 1) p² + 33 n)`.

**Comparison.**
| | function | NOT gates | size |
|---|---|---|---|
| Amano–Maruoka 2005 (SIAM J. Comput. 35) | CLIQUE | `⌊(1/6) log log m⌋` | `2^Ω((log m)^√log m)` |
| Andrades 2026 (arXiv 2611.41792) | HALF-CLIQUE | `(1/2) log n − log log n − O(1)` | superpoly |
| Kardeş 2026 (arXiv 2612.00464), Thm 2.3 | recMaj(bipartite PM), in P | `log n − (4+ε) log log n` | `2^Ω((log n)^(1+ε/4))` |
| Kardeş 2026, Thm 1.2(i) | recMaj(Harnik–Raz) + HALF-CLIQUE root, NP-complete | `log n − (2+o(1)) log log n` | superpoly |
| **this file** | recMaj(Andreev POLY), in NP | `log n − 4 log log n − O(log log log n)` | `n^Ω(log log n)` (any `2^ω(log n)` by choice of `t`) |

So we get Kardeş's `log n − (4 + o(1)) log log n` count, machine-checked, with the seed's
monotone bound also machine-checked (`poly_exp_sharp`; Kardeş uses Rao 2026 for perfect
matching, not formalized anywhere). We do not get his NP-complete `2 + o(1)` version (needs a
`2^Ω(√m)`-type seed: Harnik–Raz / Cavalar–Kumar–Rossman). A root `H = cliqueFn` (Kardeş
Lemma 3.1) would make the function NP-complete with our quasi-polynomial clique bound; not
done.

## 1. Model (`NSeq`, `HasNegCircuit`)

`NSeq l k`: `l` (newest first) is a straight-line program whose entries are variables,
constants, AND/OR of two earlier entries, or NOT of one earlier entry, with exactly `k` NOT
entries. `HasNegCircuit f s t := ∃ l k, NSeq l k ∧ f ∈ l ∧ |l| ≤ s ∧ k ≤ t`. Every gate counts.
`MonoSeq.nseq`, `nseq_zero_iff`: monotone programs are exactly the `k = 0` programs.

## 2. Kardeş's Lemma 2.1 (checked; the preprint's proof is correct)

`T_0 = h`, `T_{j+1}(X, Y, Z) = Maj3(T_j(X), T_j(Y), h(Z))` on disjoint blocks
(`Blk Y (j+1) = (Blk Y j ⊕ Blk Y j) ⊕ Y`, `recMaj`).

**Lemma (`recMaj_lower`).** If `h 0 = 0`, `h 1 = 1` and every monotone circuit for `h` has
`≥ S` gates, every circuit for `T_j` with `≤ j` NOTs has `≥ S` gates. (Monotonicity of `h` is
not needed for the lemma; only `T_j(1) = 1`, `T_j(0) = 0`, `recMaj_true/false`.)

*Proof.* Induction on `j`; `j = 0`: a circuit with no NOT is monotone. Step: circuit `C` of
size `s` for `T_{j+1}` with `k ≤ j+1` NOTs.
* `k = 0`: substitute `X := 1`, `Y := 0` (`σ₀`): a monotone circuit of size `s` for
  `Maj3(1, 0, h(Z)) = h(Z)` (`recMaj_σ₀`), so `S ≤ s`.
* `k ≥ 1`: let `g` be the input of the oldest NOT gate; it is computed by a strictly shorter
  monotone program (`NSeq.first_neg`). If `S ≤ |that program|` we are done. Otherwise
  `q(z) = g(1, 0, z)` has a monotone circuit of size `< S` (`HasMonoCircuit.subst`), so `q ≠ h`;
  pick `z` with `q z ≠ h z`.
  - `q z = 1, h z = 0`: substitute `X := 1, Z := z` (`σ₁`). By monotonicity
    `g(1, Y, z) ≥ g(1, 0, z) = 1` (`le_σ₀_σ₁`), so the NOT gate is constant; the circuit computes
    `Maj3(1, T_j(Y), 0) = T_j(Y)` (`recMaj_σ₁`).
  - `q z = 0, h z = 1`: substitute `Y := 0, Z := z` (`σ₂`): `g(X, 0, z) ≤ g(1, 0, z) = 0`
    (`le_σ₂_σ₀`); the circuit computes `Maj3(T_j(X), 0, 1) = T_j(X)` (`recMaj_σ₂`).
  In both cases the substituted program (`NSeq.subst`, same length) with the constant NOT
  replaced by a constant has `k − 1 ≤ j` NOTs (`NSeq.first_neg`), and the IH gives `S ≤ s`. ∎

Formal ingredients: `Subst X Y := X → Y ⊕ Bool`, `Subst.apply`; `NSeq.subst` (substituted
variables become variables or constants); `NSeq.first_neg` (induction on the program: the
oldest NOT is the one whose prefix has `0` NOTs; after a substitution making its input the
constant `b` it is the constant `!b`).

## 3. Instance (`recMaj_poly_sharp`)

`polyFn_mono`, `polyFn_false`, `polyFn_true`; `S = ⌈8^t / 2⌉` from `poly_exp_sharp`
(prime `64 t² L < p ≤ 128 t² L`, `t ≤ 2^L`). `recMaj_poly_exponential` packages it with
`poly_exponential_sharp` (Bertrand).

## 4. Guarded networks with inverter cells (`NetInv`)

`NetInv n Port Line extends Net n Port Line` with `inv : Finset (Fin n)`. Semantics
(`NetInv.fires`, frozen state `g`): a cell computes the guarded rule of `Net` on its ports
(`firesWith`), negated if it is in `inv`. With one port and `θ = 0` an inverter cell is a plain
NOT of its source; the model allows more (negated thresholds), so the lower bound holds a
fortiori for single-port inverters. `fires_of_inv_empty`: with `inv = ∅` it is exactly
`OrderNecessity.Net.fires`.

* `NSeq.compose`: a monotone program over variables `Z` fed with entries of an `NSeq` program
  costs its length and no NOT.
* `cellNet`, `netInvFn_eq`: a cell is `[c ∈ inv] xor Φ_c(port activities)`, `Φ_c` the
  single-cell guarded function; `Φ_c` has a monotone program of `≤ Δ + cellCost Δ V` gates
  (`MonoNet.cell_seq` applied to the one-cell network `cellNet`).
* `cellInv_step`, `netInv_circuit`: every cell has a circuit with
  `|Line| + n (Δ + 1 + cellCost Δ V)` gates and `≤ |inv|` NOTs.
* `netInv_recMaj_lower`, `nativeInv_recMaj_lower`: combine with `recMaj_poly_sharp`.

Scope: this is the frozen-state Boolean semantics of `OrderNecessity.Net`. kernel-R's actual
inverter cells (`research/learned-coincidence/Inverters.lean`) are timing-based front-end
cells; `NetInv` is an abstraction of "an inverter cell anywhere", not a formal link to that
timing model. For a front end that only inverts input lines, restricting the inverted inputs to
constants already gives a monotone circuit (sketch in the coordinator's `RecMajSketch.lean`,
not formalized here).

## 5. By-products of the first approach (Amano–Maruoka style; superseded)

Before the switch to Kardeş's construction, an AM-type proof for plain `polyFn` was worked out.
Proved in Lean and kept (independently useful):

* `boundary_cover` (Amano–Maruoka Thm 3.2, generalized to arbitrary comparable pairs): if
  `HasNegCircuit f s t`, there are `≤ 2^(t+1) − 1` functions with monotone circuits of size
  `≤ s` such that every pair `x ≤ y` with `f x = 0`, `f y = 1` is separated by one of them.
  Proof: worlds (NOT gates replaced by guessed constants) and separators, `cover_aux`.
* `approx_dichotomy`: `approx` without any correctness assumption (either few rejected
  negatives or few accepted positives off a small clause).
* `poly_adv`: for `h` with a monotone circuit of size `s`, `d ≤ p²`:
  `E_c h(graph c) − E_ψ h(negT ψ) ≤ polyDelta = max(s(d−1)^d / M^d, (s(2(d−1))^d + (d−1)p^(d−1)) / p^d)`.
* `MonoSeq.orRestrict`: setting variables to `1` keeps monotone size.

**Paper proof, not formalized (superseded):** levels `Y_i = negT φ`, `φ : Ent → Fin (M^i)`
(absent density `M^{-i}`), `Y_i⁺ = Y_i ∪ graph(c)`; merge bijection
`(Fin M^i) × (Fin M) ≃ Fin M^(i+1)` gives `E g(Y_{i+1}) = E g(Y_i ∪ negT ψ)`; with
`h_φ = g(Y_i ∨ ·)` (`orRestrict`) and `poly_adv`, `E g(Y_i⁺) − E g(Y_{i+1}) ≤ δ`; telescoping
(Andrades' Claim 3.2) and `boundary_cover` give `m/2 ≤ (2^(t+1) − 1)(mδ + 1)` when
`2p^d(M^i − 1)^p ≤ (M^i)^p` for `i < m` (`bad_card`). With `M = 2d`: `2^(t+3) ≤ m` forces
`2^d ≤ 2ms` (`p ≥ 4d`, `p ≥ 2md`, `(2d)^(m−1)(dL+1) ≤ p ≤ 2^L`), i.e. superpolynomial size
for `t ≤ log log N − log log log N − O(1)` and `2^(N^Ω(2^−t))` for constant `t` — for `polyFn`
itself, but far weaker than §0 in the number of negations. The levels are limited because each
must shrink the absent density by `M ≳ d` while `Y_{m−1}` stays POLY-negative.

## 6. What reuses what

| step | existing lemma |
|---|---|
| seed bound | `poly_exp_sharp`, `poly_exponential_sharp` (MonoPoly) |
| monotonicity of sub-programs | `MonoSeq.monotone` (MonoSwitch) |
| one guarded cell as a monotone program | `cell_seq`, `vars_seq`, `cellCost` (MonoNet) |
| cell semantics | `Net.fires_eq`, `Net.firesWith`, `Net.portsOf`, `NativeCells` |
| §5 | `approx`, `pos_monomial_poly`, `pos_clause_poly`, `neg_clause_poly` |

## 7. Main Lean statements

```lean
theorem recMaj_lower (h : (Y → Bool) → Bool) (h0 : h (fun _ => false) = false)
    (h1 : h (fun _ => true) = true) (S : ℕ) (hS : ∀ s, HasMonoCircuit h s → S ≤ s) :
    ∀ j s, HasNegCircuit (recMaj h j) s j → S ≤ s

theorem recMaj_poly_exponential (t j : ℕ) (ht : 2 ≤ t) :
    ∃ p, ∃ _ : Fact p.Prime, p ≤ 128 * t ^ 2 * (Nat.log 2 t + 1) ∧
      Fintype.card (Blk (Ent p) j) = (2 ^ (j + 1) - 1) * p ^ 2 ∧
      Mono (recMaj (polyFn p t) j) ∧
      ∀ s, HasNegCircuit (recMaj (polyFn p t) j) s j → 8 ^ t ≤ 2 * s

theorem netInv_circuit (N : NetInv n Port Line) (g : State Port) (hg : ∀ p, g p ≤ N.cap)
    (Δ V : ℕ) (hΔ : ∀ c, (N.portsOf c).card ≤ Δ)
    (hV : ∀ c, min (N.threshold c) (N.cap * Δ) ≤ V) (c : Fin n) :
    HasNegCircuit (netInvFn N g c) (Fintype.card Line + n * (Δ + 1 + cellCost Δ V)) N.inv.card

theorem nativeInv_recMaj_lower ... (N : NetInv n Port' (Blk (Ent p) j)) (hN : N.toNet.NativeCells)
    (hg : ∀ q, g q ≤ N.cap) (hinv : N.inv.card ≤ j) (o : Fin n)
    (hcomp : ∀ x, netInvFn N g o x = recMaj (polyFn p t) j x) :
    8 ^ t ≤ 2 * ((2 ^ (j + 1) - 1) * p ^ 2 + 33 * n)

theorem boundary_cover {f : (X → Bool) → Bool} {s t : ℕ} (hf : HasNegCircuit f s t) :
    ∃ 𝓕 : List ((X → Bool) → Bool), 𝓕.length + 1 ≤ 2 ^ (t + 1) ∧
      (∀ F ∈ 𝓕, HasMonoCircuit F s) ∧
      ∀ x y, Le x y → f x = false → f y = true → ∃ F ∈ 𝓕, F x = false ∧ F y = true
```

## 8. Not done

* Registering `NegPoly` in `lakefile.toml` / `Audit.lean` (forbidden for this task).
* The NP-complete root (Kardeş Lemma 3.1 with `cliqueFn`) and the CLIQUE projection (Kardeş §4).
* The §5 telescoping assembly (superseded).
* A formal link between `NetInv` and kernel-R's timing-based inverter cells.

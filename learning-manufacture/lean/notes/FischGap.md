# Rung 3: a superpolynomial lower bound at `Fisch(n) − 2` NOT gates

**Status: proved in Lean, no `sorry`, no open hypothesis.** File `FischPoly.lean` (824 lines,
`import NegPoly`), built by `lake build` with `warningAsError = true` and covered by
`Audit.lean`'s `#audit_project` (only `propext`, `Classical.choice`, `Quot.sound`).

## 0. Result

`n` = number of input bits, `Fisch(n) = ⌈log₂(n + 1)⌉` (Fischer's negation count). With
`Fisch(n)` NOT gates every function has a circuit whose size is polynomial in its unrestricted
circuit size (Fischer 1975; not formalized here).

> **Theorem (`fisch_poly_exponential`).** For every `t ≥ 2` there are a prime
> `p ≤ 128 t² (log₂ t + 1)` and `m ≥ 3` such that the function `F = fischFn p t m` on
> `n = 2^m − 1 ≤ 2^16 t⁴ (log₂ t + 1)²` inputs satisfies:
> * `⌈log₂(n + 1)⌉ = m` (`Nat.clog 2 (n + 1) = m`);
> * `F` has a circuit with `m − 2` NOT gates, and every circuit for `F` has `≥ m − 2` NOT gates
>   (`I(F) = Fisch(n) − 2`; so the bound below is not vacuous);
> * every circuit for `F` with at most `Fisch(n) − 2` NOT gates has at least `8^t / 2` gates.

Since `t ≥ n^(1/4) / (16 √(log₂ n + 1))`, the size bound is
`2^(3t − 1) ≥ 2^((3/16) n^(1/4) / √(log₂ n + 1) − 1) = 2^Ω(n^(1/4) / √(log n))`.

Lean statement:

```lean
theorem fisch_poly_exponential (t : ℕ) (ht : 2 ≤ t) :
    ∃ p m, ∃ _ : Fact p.Prime,
      p ≤ 128 * t ^ 2 * (Nat.log 2 t + 1) ∧ 3 ≤ m ∧
      Fintype.card (FischIn p m) = 2 ^ m - 1 ∧
      2 ^ m - 1 ≤ 65536 * t ^ 4 * (Nat.log 2 t + 1) ^ 2 ∧
      Nat.clog 2 (Fintype.card (FischIn p m) + 1) = m ∧
      (∃ s, HasNegCircuit (fischFn p t m) s (m - 2)) ∧
      (∀ s k, HasNegCircuit (fischFn p t m) s k → m - 2 ≤ k) ∧
      ∀ s, HasNegCircuit (fischFn p t m) s (Nat.clog 2 (Fintype.card (FischIn p m) + 1) - 2) →
        8 ^ t ≤ 2 * s
```

**The function.** `FischIn p m = Ent p ⊕ Fin (2^m − 1 − p²)`: the `p²` entries of Andreev's
`p × p` matrix plus padding coordinates, which only add weight. With `a = 2^(m−1) − 3`,

    F(x) = [|x| even]                  if |x| ≤ a,
    F(x) = polyFn p t (matrix part of x)  if |x| > a,

where `polyFn p t Y` = "`Y` contains the graph of a polynomial of degree `< t` over `ZMod p`"
(`MonoPoly.lean`). (`fischFn p t m = kardesFn (2^(m−1) − 3) (fun x => polyFn p t (x ∘ inl))`.)

**NP membership (informal; not formalized).** Computing `|x|` and its parity is easy; above
weight `a` a witness is the coefficient vector `c ∈ ZMod p ^ t` (`t ⌈log₂ p⌉` bits), checked
by evaluating `c` at the `p` points. The parameters `p, t` are computable from `n` in
polynomial time (take the least prime in Bertrand's interval; for a family indexed by every
`n = 2^m − 1`, take the largest `t` whose `m(t) ≤ m`, since the lower bound only needs
`p² ≤ 2^(m−1) + 1`). Unlike Kardeş's clique version, we do not claim NP-completeness.

**Comparison.**

| | function | NOT gates | size | seed bound |
|---|---|---|---|---|
| Tanaka–Nishino 1996 | parity ⊕ Tardos (in P) | `Fisch(n) − 2` | `2^Ω(n^(1/6−o(1)))` | paper |
| Kardeş 2026, Thm 6.1 | parity / clique, NP-complete | `Fisch(n) − 2` | `2^Ω̃(n^(1/4))` | Błasiok–Meierhöfer (paper) |
| `NegPoly.lean` (`recMaj_poly_exponential`) | recMaj(POLY), monotone, in NP | `log n − 4 log log n − O(log log log n)` | `n^Ω(log log n)` | machine-checked |
| **this file** | parity / POLY, in NP | **`Fisch(n) − 2`** | **`2^Ω(n^(1/4)/√log n)`** | machine-checked (`poly_exp_sharp`) |

## 1. The paper proof (Kardeş, arXiv 2612.00464, §6)

*Lexicographic NOT vector.* Let `C` have NOT gates `z₁, …, z_r` in topological order. For
`x ≤ y`, `z(x) ≥_lex z(y)`, strictly if `C(x) = 1`, `C(y) = 0`: at the first index `i` where the
vectors differ, the earlier NOTs agree, so the input of `z_i` is a monotone function of the
input (given those values) and `z_i(x) = 1`, `z_i(y) = 0`; if all agree, the whole circuit is
monotone between `x` and `y`. Along a chain the NOT vector can drop at most `2^r − 1` times.

*Lemma 6.2.* `h` monotone, `r ≥ 1`, `a = 2^(r+1) − 3 < n`, `F = [|x| even]` on `|x| ≤ a`,
`F = h` above. (1) `I(F) = r` (Markov: `d(F) = 2^r − 1` decreases). (2) In a circuit for `F`
with `≤ r` NOTs every NOT output is `0` on `|x| ≥ a`: along a maximal chain through `x`, by
weight `a` the function has dropped `(a+1)/2 = 2^r − 1` times, so the NOT vector has made
`2^r − 1` strict lexicographic drops among `2^r` states and is `0^r` at weight `a`, hence at `x`.
(3) For a subcube `Q ⊆ {|x| > a}`, restricting the circuit to `Q` and replacing NOT outputs by
`0` gives a monotone circuit of no larger size for `h|Q`: `L_{≤r}(F) ≥ L_{≤0}(h|Q)`.

*Theorem 6.1.* `n = 2^m − 1`, `r = m − 2`, `a = 2^(m−1) − 3 = (n − 5)/2`. Kardeş puts a clique
predicate on `C(w, 2) ≤ n` coordinates and takes `Q` = "everything outside the edges inside a
`v`-set `V` is `1`"; then `F|Q` is a clique function on `v = Θ(√n)` vertices and the monotone
bound `2^Ω̃(√v)` (Błasiok–Meierhöfer) gives `2^Ω̃(n^(1/4))`.

## 2. The Lean proof

* **NOT vector** (`NSeqZ`, `notVal`). `NSeqZ l zs` is `NSeq` with the list `zs` of NOT outputs
  (newest first); `NSeq.nseqZ` / `NSeqZ.nseq` convert. `notVal zs x` reads the NOT vector as a
  binary number with `z₁` (oldest) most significant, so numeric order = lex order.
  - `NSeqZ.lex`: `x ≤ y → notVal zs y ≤ notVal zs x`, and every entry `f` of the program is
    monotone on pairs `x ≤ y` with `notVal zs x = notVal zs y`. One induction over the program:
    a new NOT gate `!f` appends a least significant bit; if the old value drops, the new one
    drops; if it is equal, `f` is monotone there, so `!f` does not rise.
  - `NSeqZ.lex_lt`: if an entry drops (`f x = 1`, `f y = 0`, `x ≤ y`), `notVal` drops strictly.
  - `notVal_lt`: `notVal zs x < 2^|zs|`; `notVal_eq_zero`: `= 0` iff all NOT outputs are `0`.
  - `NSeqZ.zeroWorld`: a monotone program of the same length (NOT gates replaced by the constant
    `0`) agreeing with every entry wherever all NOT outputs are `0`.
* **Lemma 6.2 (2)** (`NSeqZ.parity_potential`, `NSeqZ.kardes_not_zero`). Instead of maximal
  chains: by induction on the weight (`exists_le_weight_pred` turns one coordinate off),
  `notVal zs x + min ⌈|x|/2⌉ ⌈a/2⌉ < 2^|zs|`. A step from even weight `i < a` to `i + 1` is a
  drop of `F`, hence of `notVal`. With `|zs| ≤ r` and `a = 2^(r+1) − 3`, `⌈a/2⌉ = 2^r − 1`, so
  `notVal zs x = 0` for `|x| ≥ a`. (`r = 0` is handled separately; no hypothesis `r ≥ 1`.)
* **Lemma 6.2 (3)** (`kardes_restrict`). For a substitution `σ : Subst X Y` with every
  `σ.apply y` of weight `> a`: `h ∘ σ.apply = F' ∘ σ.apply` for the zeroed program's entry `F'`,
  and `HasMonoCircuit.subst` keeps the size. Monotonicity of `h` is not used. `kardesFn_restrict`
  is the instance for `kardesFn`.
* **Lemma 6.2 (1)** (`kardesFn_inversion`: `I(F) = r` exactly, for monotone `h`, `r ≥ 1`,
  `a ≤ n`).
  - `≥ r` (`kardesFn_not_count`): at an input of weight `a` (`exists_weight_eq`) the potential
    gives `2^r − 1 < 2^k`.
  - `≤ r` (`kardesFn_circuit`) via **Markov's theorem, potential form** (`markov_construct`,
    `markov_potential_iff`): `φ` has a circuit with `≤ r` NOTs iff there is a monotone
    `D : inputs → [0, 2^r)` on whose level sets `φ` is monotone (`⇒`: `D = 2^k − 1 − notVal`).
    `⇐`: compute the bits of `D` from the top; bit `j` is monotone in the inputs and the negated
    higher bits (`div_eq_of_bits`), so it is added by monotone gates (`NSeq.extend`: monotone
    extension through `Mono.inMono` (every monotone function has a DNF program) and
    `NSeq.compose`), then negated; finally `φ` is monotone in the inputs and all negated bits.
    For `kardesFn`: `D x = min ⌈|x|/2⌉ (2^r − 1)`.
* **Instance** (`fisch_poly_lower`, `fisch_poly_sharp`). `padSubst`: padding := `1`, matrix
  entries free; weight `≥ 2^m − 1 − p² ≥ 2^(m−1) − 2 > a` (`weight_padSubst`), and the
  restriction is exactly `polyFn p t` (`polyFn_padSubst`). Then `poly_exp_sharp`.

## 3. Parameters

* `n = 2^m − 1`, `r = m − 2 = Fisch(n) − 2`, `a = 2^(r+1) − 3 = 2^(m−1) − 3`.
* Subcube condition: `n − p² > a` iff `p² ≤ 2^(m−1) + 1`; the Lean hypothesis is exactly
  `hpm : p ^ 2 ≤ 2 ^ (m - 1) + 1` (it forces `m ≥ 3`, `three_le_of_sq_le`).
* Andreev's parameters (`poly_exp_sharp`): `t ≥ 2`, `L = log₂ t + 1`, prime
  `64 t² L < p ≤ 128 t² L` (Bertrand).
* Packaged choice: `m = log₂(p²) + 2`, so `p² < 2^(m−1)` and `2^m ≤ 4 p²`, hence
  `n < 4 p² ≤ 2^16 t⁴ (log₂ t + 1)²`.

## 4. The remaining gate

Kardeş's Theorem 6.3: if `NP ⊆ P/poly`, then every NP family `(f_n)` has circuits of polynomial
size with `Fisch(n) − 1` NOT gates at every length with `I(f_n) ≤ Fisch(n) − 1` (automatic unless
`n + 1` is a power of two; for `n = 2^m − 1` it excludes only functions alternating along a
maximal chain starting at `1`). Our `F` has `I(F) = Fisch(n) − 2`, so a superpolynomial lower bound
for this `F` at `Fisch(n) − 1` NOT gates would prove `NP ⊄ P/poly`. Conversely, if
`NP ⊄ P/poly`, some NP family (e.g. an NP-complete one such as Kardeş's clique-based `F_n`)
needs superpolynomial size with any number of NOTs, in particular `Fisch(n) − 1`. So "a
superpolynomial bound at `Fisch(n) − 1` NOTs for some NP function (with `I ≤ Fisch(n) − 1`)" is
equivalent to `NP ⊄ P/poly` (Kardeş Cor. 6.4); this file proves the unconditional statement one
gate below. Not shown for our `F` specifically: the converse direction would need `F` (that is,
POLY) to be NP-hard. The lower bound is "cheap" in Kardeş's sense: the parity on the low layers
uses up all NOT gates, which are then constant on the upper layers, so the bound is a monotone
bound in disguise. Pushing any NP lower bound one gate further would separate NP from P/poly
(Thm 6.3).

## 5. Not formalized

* Fischer's theorem (`Fisch(n)` NOTs with polynomial overhead) and Kardeş's Thm 6.3: cited only.
* NP membership of `F` (no Lean NP framework); argued above.
* Markov's theorem in the decrease-count form `I(f) = ⌈log₂(d(f) + 1)⌉`; we prove the potential
  form `markov_potential_iff`, which is enough for `I(F) = r`.
* A family indexed by every `n = 2^m − 1` rather than by `t` (choose the largest admissible `t`);
  the size bound as a function of `n` is the arithmetic in §0, not a Lean statement.

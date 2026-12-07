import TreeResLinMain

/-! # Scaffold: what remains open after `TreeResLinMain`

Statements only (as `Prop`s, no proofs, no `sorry`). None of them is used by a proved theorem.

* `XorAndTreeResLinHard Δ` — the tree-like Res(⊕) analogue of `hardness_exp_linear` for the
  predicate `xorAnd = x₀⊕x₁⊕x₂⊕x₃x₄` itself. Not proved here: `xorAnd` is not 3-forcing
  (`xorAnd_not_forcing`, so `pdt_lower_bound` does not apply), and arguments that only use
  private linear-position bits cannot prove it (`xor5_pdt_refutation` versus
  `xor5_width_lower_bound`). A proof must use the `x₃x₄` term, e.g. a Delayer whose
  consistency lemma solves the quadratic systems `Σ_{j∈B} (ℓ_j + x_{d_j}x_{e_j}) = const`
  left by a parity query over many outputs. Measured upper bound (guess-and-determine, branch
  research/parity-solvers): `2^(αn)` with `α ≈ 0.159 / 0.124 / 0.089` for `Δ = 1.5 / 2 / 3`, so
  any constant `c` here satisfies `c ≲ 0.09` at `Δ = 3`.
-/

namespace HardHalf

open Finset

open Classical in
/-- Open: tree-like Res(⊕) hardness of non-forgeability for `xorAnd`, for almost all wirings. -/
def XorAndTreeResLinHard (Δ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ n m : ℕ, (m : ℝ) ≤ Δ * n →
    ((univ.filter fun S : Wiring n m => ¬ HardCertLin xorAnd S ⌊c * n⌋₊).card : ℝ) ≤
      C / n * Fintype.card (Wiring n m)

end HardHalf

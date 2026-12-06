import HardHalfExpansion

/-! # Scaffold: what remains open after `HardHalfSize` / `HardHalfExpansion`

Statements only (as `Prop`s, no proofs, no `sorry`). None of them is used by a proved theorem.

* `CanonComplete` — completeness of resolution for the canonical CNF: if `post y` has no lived
  key, the canonical CNF has a refutation. Standard; needed only to say that certificates *exist*
  (the lower bounds hold vacuously otherwise).
* `CDCLSimulation` (Beame–Kautz–Sabharwal / Pipatsrisawat–Darwiche) needs a CDCL model; only its
  shape is recorded: an UNSAT run of length `t` yields a resolution refutation of length `≤ poly(t)`.
-/

namespace HardHalf

open Finset OrderNecessity OrderNecessity.GoldLocal

/-- Completeness of resolution on the canonical CNF. -/
def CanonComplete (n m : ℕ) : Prop :=
  ∀ (S : Fin m → Fin 5 → Fin n) (y : Fin m → Bool),
    (¬ ∃ x : Fin n → Bool, ∀ j, (goldCSP (fun _ => xorAnd) S y).con j x = true) →
    ∃ l, Derivation (canonCNF (fun _ => xorAnd) S y) l ∧ (∅ : Clause (Fin n)) ∈ l

/-- Shape of the CDCL ⊆ resolution simulation for an abstract solver `run`, whose UNSAT answers
on a clause set come with a length; `p` is the simulation polynomial. -/
def CDCLSimulation {V : Type*} [DecidableEq V]
    (run : Set (Clause V) → Option ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ Ax t, run Ax = some t → ∃ l, Derivation Ax l ∧ (∅ : Clause V) ∈ l ∧ l.length ≤ p t

end HardHalf

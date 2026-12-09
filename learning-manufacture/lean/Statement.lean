import StatementProof

/-! # The statement: AffineDAG (⊇ DAG-like Res(⊕)) lower bounds for random-like CSPs

Textbook definitions and the final theorems only; every proof is one line, `by exact` a theorem
of `StatementProof.lean` (whose hypotheses are these definitions unfolded).
No `sorry`, no extra axiom (`Audit.lean`).
-/

namespace Statement

open Finset

variable {n m k : ℕ}

/-! ## CNF formulas over Boolean variables `x : Fin n → Bool` -/

/-- A clause: a finite set of literals `(v, b)`, read as `x_v = b`, joined by `∨`. -/
abbrev Clause (n : ℕ) := Finset (Fin n × Bool)

/-- `x` satisfies the clause `C`. -/
def Clause.Sat (C : Clause n) (x : Fin n → Bool) : Prop := ∃ l ∈ C, x l.1 = l.2

/-- A CNF: a set of clauses, joined by `∧`. -/
abbrev CNF (n : ℕ) := Set (Clause n)

/-! ## Constraint satisfaction problems -/

/-- A wiring: `m` constraints, constraint `j` reading the variables `W j 0, …, W j (k−1)`
(an injective map `Fin k → Fin n`). -/
abbrev Wiring (k n m : ℕ) := Fin m → (Fin k ↪ Fin n)

/-- The CSP `P(x_{W j 0}, …, x_{W j (k−1)}) = b_j` for all `j`, as its canonical CNF: for each
constraint `j` and each local assignment `z` with `P z ≠ b_j`, the clause excluding `z`. -/
def cspCNF (P : (Fin k → Bool) → Bool) (W : Wiring k n m) (b : Fin m → Bool) : CNF n :=
  {C | ∃ (j : Fin m) (z : Fin k → Bool), P z ≠ b j ∧ C = univ.image fun i => (W j i, !z i)}

/-- The neighbourhood `N(T)`: the variables read by the constraints in `T`. -/
def nbr (W : Wiring k n m) (T : Finset (Fin m)) : Finset (Fin n) :=
  T.biUnion fun j => univ.image fun i => W j i

/-- Expansion up to size `s`: every set of `1 ≤ t ≤ s` constraints reads more than
`(k − 5/4) t` variables. (For `k = 5`: `|N(T)| > 3.75 |T|`.) -/
def Expanding (W : Wiring k n m) (s : ℕ) : Prop :=
  ∀ T : Finset (Fin m), 1 ≤ T.card → T.card ≤ s → (4 * k - 5) * T.card < 4 * (nbr W T).card

/-- Every variable occurs at most `d` times (counting constraint–position pairs). -/
def DegreeLE (W : Wiring k n m) (d : ℕ) : Prop :=
  ∀ v : Fin n, (univ.filter fun q : Fin m × Fin k => W q.1 q.2 = v).card ≤ d

/-- `P` is 3-forcing: fixing any three inputs suitably forces either output value. -/
def ThreeForcing (P : (Fin k → Bool) → Bool) : Prop :=
  ∀ A : Finset (Fin k), A.card = 3 → ∀ b : Bool, ∃ z : Fin k → Bool,
    ∀ x : Fin k → Bool, (∀ i ∈ A, x i = z i) → P x = b

/-! ## Braun's AffineDAG proof system -/

/-- An affine form `𝔽₂ⁿ → 𝔽₂`. -/
abbrev AffForm (n : ℕ) := (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2

/-- A linear clause: the disjunction of the equations `g(x) = 1`, `g ∈ D`. -/
abbrev LinClause (n : ℕ) := Finset (AffForm n)

/-- The linear clause `D` holds at `x ∈ 𝔽₂ⁿ`. -/
def LinClause.Holds (D : LinClause n) (x : Fin n → ZMod 2) : Prop := ∃ g ∈ D, g x = 1

/-- **A refutation of `F` of size `S`** in Braun's `AffineDAG` system
(`MathResearch.PolynomialCalculus.AffineDAG`, `BraunPort/AffineDAGRegistry.lean`): lines
`L 0, …, L (S−1)`, each (i) implied on `𝔽₂ⁿ` by one clause of `F` (Boolean `x_v = 1` read as
`x_v = 1 ∈ 𝔽₂`), or (ii) implied on all of `𝔽₂ⁿ` by the conjunction of two earlier lines; some
line is the empty clause.

Braun's rules are *initial*, *semantic weakening*, *resolution on an affine form*
(`u = 1 ∨ A`, `u = 0 ∨ B` ⊢ `A ∨ B`) and his *binary semantic rule*; the first two and the last two
are instances of (i) and (ii), so this is exactly an `AffineDAG` whose initial clauses are
implied by clauses of `F` (`affineDAG_isRefutation`, and conversely in the proof). It is at least
as strong as DAG-like Res(⊕): every Res(⊕) step (axiom, Boolean axiom, linear combination of two
lines, weakening, deletion of `0 = 1`) is sound, hence an instance of (i) or (ii)
(`resLin_isRefutation`). -/
def IsAffineRefutation (F : CNF n) {S : ℕ} (L : Fin S → LinClause n) : Prop :=
  (∀ i, (∃ C ∈ F, ∀ x : Fin n → ZMod 2, C.Sat (fun v => decide (x v = 1)) → (L i).Holds x) ∨
    ∃ a b : Fin S, a < i ∧ b < i ∧ ∀ x, (L a).Holds x → (L b).Holds x → (L i).Holds x) ∧
  ∃ i, L i = ∅

/-! ## Explicit constants -/

/-- `A(d, Δ) = Δ · (1024 (5d)²)⁴`. -/
noncomputable def cA (d : ℕ) (Δ : ℝ) : ℝ := Δ * (((1024 * (5 * d) ^ 2 : ℕ) : ℝ) ^ 2) ^ 2

/-- `B(d, σ) = 4620 d σ`. -/
noncomputable def cB (d : ℕ) (σ : ℝ) : ℝ := 4620 * d * σ

/-- `M(d, σ) = ⌈2B ln(2B)⌉ + 2`. -/
noncomputable def cM (d : ℕ) (σ : ℝ) : ℕ := ⌈2 * cB d σ * Real.log (2 * cB d σ)⌉₊ + 2

/-- The rate `c(d, Δ, σ) = 1 / (128 A M²)`. -/
noncomputable def rate (d : ℕ) (Δ σ : ℝ) : ℝ := 1 / (128 * cA d Δ * (cM d σ : ℝ) ^ 2)

/-- The threshold `N₀(d, Δ, σ) = 64 A M²`. -/
noncomputable def N0 (d : ℕ) (Δ σ : ℝ) : ℝ := 64 * cA d Δ * (cM d σ : ℝ) ^ 2

/-- `K(Δ) = 4e⁵Δ`; random wirings expand up to size `n / (64 K⁴)`. -/
noncomputable def K (Δ : ℝ) : ℝ := 4 * Real.exp 5 * Δ

/-! ## The theorems -/

/-- The CNF encodes the CSP. -/
theorem cspCNF_sat_iff (P : (Fin 5 → Bool) → Bool) (W : Wiring 5 n m) (b : Fin m → Bool)
    (x : Fin n → Bool) :
    (∀ C ∈ cspCNF P W b, C.Sat x) ↔ ∀ j, P (fun i => x (W j i)) = b j := by
  exact StatementProof.canonCNF_sat_iff P W b x

/-- Braun's `AffineDAG`s with initial clauses implied by clauses of `F` are refutations. -/
theorem affineDAG_isRefutation {F : CNF n} {I : Set (LinClause n)} {S : ℕ}
    {L : Fin S → LinClause n} (dag : MathResearch.PolynomialCalculus.AffineDAG I L)
    (hI : ∀ D ∈ I, ∃ C ∈ F, ∀ x : Fin n → ZMod 2, C.Sat (fun v => decide (x v = 1)) → D.Holds x)
    (hbot : ∃ i, L i = ∅) : IsAffineRefutation F L := by
  exact StatementProof.dag_affRef dag hI hbot

/-- DAG-like Res(⊕) refutations (`PCLower.ResLin`, lines are lists of affine equations) are
refutations of the same size. -/
theorem resLin_isRefutation {F : CNF n} {l : List (HardHalf.LinClause n)} (h : PCLower.ResLin F l)
    (hbot : (∅ : HardHalf.LinClause n) ∈ l) :
    ∃ L : Fin l.length → LinClause n, IsAffineRefutation F L := by
  exact StatementProof.resLin_affRef h hbot

/-- **Main theorem (expanders, explicit constants).** Let `P` be a 3-forcing 5-ary predicate,
`W` a wiring with `1 ≤ m ≤ Δn` constraints, variable degree `≤ d`, expanding up to size `s` with
`n ≤ σ s` (`d, Δ, σ ≥ 1`). If `n ≥ N₀(d, Δ, σ)`, then for every `b`, every AffineDAG refutation
of `F(P, W, b)` of size `S` has `exp(c n) ≤ 6S + 64m`, `c = rate d Δ σ`. -/
theorem affine_lower_bound {P : (Fin 5 → Bool) → Bool} (hP : ThreeForcing P)
    (W : Wiring 5 n m) (b : Fin m → Bool) {d s : ℕ} {Δ σ : ℝ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ)
    (hσ : 1 ≤ σ) (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ Δ * n) (hdeg : DegreeLE W d)
    (hexp : Expanding W s) (hs : (n : ℝ) ≤ σ * s) (hn : N0 d Δ σ ≤ n) {S : ℕ}
    (L : Fin S → LinClause n) (hL : IsAffineRefutation (cspCNF P W b) L) :
    Real.exp (rate d Δ σ * n) ≤ 6 * S + 64 * m := by
  exact StatementProof.affine_expander hP W b hd hΔ hσ hm1 hm hdeg hexp hs hn L hL

/-- Every AffineDAG refutation of `F(P, W, b)` (every 3-forcing `P`, every `b`) of size `S` has
`exp(c n) ≤ 6S + 64m`. -/
def HardWiring (W : Wiring 5 n m) (c : ℝ) : Prop :=
  ∀ P : (Fin 5 → Bool) → Bool, ThreeForcing P → ∀ (b : Fin m → Bool) (S : ℕ)
    (L : Fin S → LinClause n), IsAffineRefutation (cspCNF P W b) L →
      Real.exp (c * n) ≤ 6 * S + 64 * m

open Classical in
/-- **Main theorem (uniform random wirings, explicit constants).** With `1 ≤ m ≤ Δn`,
`d + 1 ≥ 20eΔ` and `n ≥ N₀(d, Δ, 128 K⁴)`, all but a `128K⁴/n + e n 2^{−(d+1)}` fraction of the
`(n)₅^m` wirings are `HardWiring` with rate `c = rate d Δ (128 K⁴)`. -/
theorem affine_lower_bound_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hm : (m : ℝ) ≤ Δ * n) (hm1 : 1 ≤ m)
    {d : ℕ} (hd : 20 * Real.exp 1 * Δ ≤ d + 1) (hn : N0 d Δ (128 * K Δ ^ 4) ≤ n) :
    ((univ.filter fun W : Wiring 5 n m => ¬ HardWiring W (rate d Δ (128 * K Δ ^ 4))).card : ℝ) ≤
      (128 * K Δ ^ 4 / n + n * Real.exp 1 * (1 / 2) ^ (d + 1)) *
        Fintype.card (Wiring 5 n m) := by
  exact StatementProof.affine_random hΔ hm hm1 hd hn

/-! ## Asymptotic forms -/

/-- Every AffineDAG refutation of `F(P, W, b)` (every 3-forcing `P`, every `b`) has size
at least `exp(e)`. -/
def SizeAtLeast (W : Wiring 5 n m) (e : ℝ) : Prop :=
  ∀ P : (Fin 5 → Bool) → Bool, ThreeForcing P → ∀ (b : Fin m → Bool) (S : ℕ)
    (L : Fin S → LinClause n), IsAffineRefutation (cspCNF P W b) L → Real.exp e ≤ S

/-- The threshold of the expander corollary:
`⌈max(N₀, 2(ln(256Δ/c) + 5)/c)⌉`, `c = rate d Δ σ`. -/
noncomputable def NExp (d : ℕ) (Δ σ : ℝ) : ℕ :=
  ⌈max (N0 d Δ σ) (2 * (Real.log (256 * Δ / rate d Δ σ) + 5) / rate d Δ σ)⌉₊

/-- **(a) Expanders, explicit.** For `n ≥ NExp d Δ σ`, under the hypotheses of
`affine_lower_bound`, every AffineDAG refutation has size `≥ exp(c n / 2)`, `c = rate d Δ σ`. -/
theorem affine_size_expander {P : (Fin 5 → Bool) → Bool} (hP : ThreeForcing P)
    (W : Wiring 5 n m) (b : Fin m → Bool) {d s : ℕ} {Δ σ : ℝ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ)
    (hσ : 1 ≤ σ) (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ Δ * n) (hdeg : DegreeLE W d)
    (hexp : Expanding W s) (hs : (n : ℝ) ≤ σ * s) (hn : NExp d Δ σ ≤ n) {S : ℕ}
    (L : Fin S → LinClause n) (hL : IsAffineRefutation (cspCNF P W b) L) :
    Real.exp (rate d Δ σ / 2 * n) ≤ S := by
  exact StatementProof.affine_expander_asymp hP W b hd hΔ hσ hm1 hm hdeg hexp hs hn L hL

/-- **(a) Expanders, asymptotic.** For fixed `d, Δ, σ ≥ 1`: `∃ c > 0, ∃ N, ∀ n ≥ N`, every
wiring with `1 ≤ m ≤ Δn` constraints, variable degree `≤ d`, expanding up to size `s ≥ n/σ`, has
every AffineDAG refutation of size `≥ exp(c n)` (`c = rate d Δ σ / 2`, `N = NExp d Δ σ`). -/
theorem affine_size_expander_asymp {d : ℕ} {Δ σ : ℝ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hσ : 1 ≤ σ) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ (m : ℕ) (W : Wiring 5 n m) (s : ℕ), 1 ≤ m →
      (m : ℝ) ≤ Δ * n → DegreeLE W d → Expanding W s → (n : ℝ) ≤ σ * s →
        SizeAtLeast W (c * n) := by
  exact StatementProof.expander_exists hd hΔ hσ

/-- `μ(Δ) = 36960 σ (ln(36960 σ) + 1) + 3`, `σ = 128 K⁴`. -/
noncomputable def muR (Δ : ℝ) : ℝ :=
  36960 * (128 * K Δ ^ 4) * (Real.log (36960 * (128 * K Δ ^ 4)) + 1) + 3

/-- `Γ(Δ) = 128 Δ · 25600⁴ · 4⁸ · μ²`. -/
noncomputable def GamR (Δ : ℝ) : ℝ := 128 * Δ * 25600 ^ 4 * 4 ^ 8 * muR Δ ^ 2

/-- The rate of the random corollary, `1 / (2Γ)`. -/
noncomputable def cRand (Δ : ℝ) : ℝ := 1 / (2 * GamR Δ)

/-- The threshold of the random corollary:
`max(⌈(Γ (ln(128Δ) + 7) 260¹³)^{20/19}⌉, ⌈e^{3+50Δ}⌉, ⌈2(128K⁴ + 3)⌉)`. -/
noncomputable def NRand (Δ : ℝ) : ℕ :=
  max (max ⌈(GamR Δ * (Real.log (128 * Δ) + 7) * 260 ^ 13) ^ ((20 : ℝ) / 19)⌉₊
    ⌈Real.exp (3 + 50 * Δ)⌉₊) ⌈2 * (128 * K Δ ^ 4 + 3)⌉₊

open Classical in
/-- **(b) Uniform random wirings, explicit.** For `n ≥ NRand Δ` and `1 ≤ m ≤ Δn`, at most a
`(128K⁴ + 3)/n ≤ 1/2` fraction of the `(n)₅^m` wirings have some AffineDAG refutation (some
3-forcing `P`, some `b`) of size `< exp(c n / ln¹² n)`, `c = cRand Δ`. (Inside the proof, the
degree cut-off is `d₀ = 2(⌊log₂ n⌋ + 1) + ⌈55Δ⌉`, so that `n e 2^{−(d₀+1)} ≤ 3/n`.) -/
theorem affine_size_random {Δ : ℝ} (hΔ : 1 ≤ Δ) (hn : NRand Δ ≤ n) (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ Δ * n) :
    ((univ.filter fun W : Wiring 5 n m =>
        ¬ SizeAtLeast W (cRand Δ * n / Real.log n ^ 12)).card : ℝ) ≤
      (128 * K Δ ^ 4 + 3) / n * Fintype.card (Wiring 5 n m) ∧
      (128 * K Δ ^ 4 + 3) / n ≤ 1 / 2 := by
  exact StatementProof.affine_random_asymp hΔ hn hm1 hm

open Classical in
/-- **(b) Uniform random wirings, asymptotic.** For fixed `Δ ≥ 1`: `∃ c > 0, ∃ N, ∀ n ≥ N`,
for `1 ≤ m ≤ Δn`, at most half of the wirings have an AffineDAG refutation of size
`< exp(c n / ln¹² n)` (`c = cRand Δ`, `N = NRand Δ`). -/
theorem affine_size_random_asymp {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Δ * n →
      ((univ.filter fun W : Wiring 5 n m =>
        ¬ SizeAtLeast W (c * n / Real.log n ^ 12)).card : ℝ) ≤
        1 / 2 * Fintype.card (Wiring 5 n m) := by
  exact StatementProof.random_exists hΔ

end Statement

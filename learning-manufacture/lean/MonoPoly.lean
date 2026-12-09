import MonoNet
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand

/-! # An exponential monotone circuit lower bound: Andreev's polynomial function

The input is a `p × p` Boolean matrix `Y : ZMod p × ZMod p → Bool` (`p` prime, `p²` variables).
`polyFn p s Y` is true iff `Y` contains the graph of a polynomial of degree `< s` over `ZMod p`:
some coefficient vector `c : Fin s → ZMod p` with `Y (x, ev c x)` for every `x`. The function is
monotone and in NP.

The lower bound is the same approximation method as for `cliqueFn` (`MonoCircuit.criterion`,
monotone switching lemma, CNF approximators, no sunflower lemma); only the tests change. For
`CLIQUE`, `r` edges only force about `√(2r)` vertices, which caps the bound at
`N ^ Ω(log N / log log N)`. Here `r` entries force `r` independent conditions, and the bound
becomes exponential.

* positive tests: the `p ^ s` graphs `graphT c`;
  - `pos_monomial_poly`: `s` entries lie on at most one graph (Vandermonde,
    `Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero`);
  - `pos_clause_poly`: at most `|C| p ^ (s - 1)` graphs meet a set `C` of entries;
* negative tests: the maps `φ : entry → Fin M` with `polyFn p s (negT φ) = false`, where
  `negT φ e` holds iff `φ e ≠ 0` (each entry is `0` with "probability" `1/M`);
  - `neg_clause_poly`: at most `M ^ (p² - |S|)` maps vanish on `S`;
  - `bad_card`: at most `p ^ s (M-1) ^ p M ^ (p² - p)` maps are not negative tests.

Main results:
* `poly_lower_bound`: if `2 ≤ s`, `2(s-1) ≤ p`, `1 ≤ M` and `2 p^s (M-1)^p ≤ M^p`, a monotone
  circuit with `sc` gates for `polyFn p s` satisfies `M^s ≤ 2 sc (s-1)^s` or
  `p^s ≤ 2 sc (2(s-1))^s`.
* `poly_exp`: for `2 ≤ t` and a prime `9 t⁴ < p ≤ 18 t⁴` (one exists by Bertrand,
  `exists_poly_prime`), every monotone circuit for `polyFn p t` has `t ^ t ≤ 2 sc`. With
  `N = p² ≤ 324 t⁸` variables, `sc ≥ t^t / 2 = 2 ^ Ω(N^(1/8) log N)`: exponential.
* `poly_exp_sharp`, `poly_exponential_sharp`: with a prime `64 t² L < p ≤ 128 t² L`,
  `t ≤ 2 ^ L` (take `L = log₂ t + 1`), `sc ≥ 8 ^ t / 2 = 2 ^ Ω(N^(1/4) / √(log N))`. Andreev
  (1985) proved `2 ^ Ω(N^(1/8 - ε))`; Alon–Boppana (1987) `2 ^ Ω(N^(1/4) √(log N))`, which needs
  decoupled DNF/CNF widths in `criterion`.
* `net_poly_lower_bound`, `native_poly_exp`: the same bound for kernel-R's inverter-free guarded
  networks (`net_circuit`); a native network computing `polyFn p t` has `8 ^ t ≤ 2 (p² + 29 n)`.
  For `cliqueFn` the method only gives `N ^ Ω(log N / log log N)` (`native_clique_superpoly`). -/

namespace MonoCircuit

open Finset OrderNecessity

set_option linter.unusedSectionVars false

section Poly

variable {p : ℕ} [Fact p.Prime]

/-- Entries `(x, y)` of a `p × p` matrix. -/
abbrev Ent (p : ℕ) := ZMod p × ZMod p

/-- The value at `x` of the polynomial with coefficient vector `c` (degree `< s`). -/
def ev {s : ℕ} (c : Fin s → ZMod p) (x : ZMod p) : ZMod p := ∑ i, c i * x ^ (i : ℕ)

/-- **Positive test**: the graph `{(x, ev c x)}` of the polynomial `c`. -/
def graphT {s : ℕ} (c : Fin s → ZMod p) : Ent p → Bool := fun e => decide (e.2 = ev c e.1)

/-- **Andreev's polynomial function**: the matrix contains the graph of a polynomial of
degree `< s`. -/
def polyFn (p s : ℕ) [Fact p.Prime] (Y : Ent p → Bool) : Bool :=
  decide (∃ c : Fin s → ZMod p, ∀ x, Y (x, ev c x) = true)

theorem polyFn_graphT {s : ℕ} (c : Fin s → ZMod p) : polyFn p s (graphT c) = true := by
  simp only [polyFn, graphT, decide_eq_true_eq]
  exact ⟨c, fun x => by simp⟩

theorem ev_sub {s : ℕ} (c c' : Fin s → ZMod p) (x : ZMod p) :
    ev c x - ev c' x = ∑ i, (c - c') i * x ^ (i : ℕ) := by
  simp only [ev, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `s` entries lie on at most one graph of degree `< s`. -/
theorem graph_unique {s : ℕ} (S : Finset (Ent p)) (hS : s ≤ S.card) {c c' : Fin s → ZMod p}
    (hc : ∀ e ∈ S, graphT c e = true) (hc' : ∀ e ∈ S, graphT c' e = true) : c = c' := by
  classical
  have hinj : Set.InjOn Prod.fst (S : Set (Ent p)) := by
    intro e he e' he' h
    have h1 := hc e he
    have h2 := hc e' he'
    simp only [graphT, decide_eq_true_eq] at h1 h2
    exact Prod.ext h (by rw [h1, h2, h])
  set T := S.image Prod.fst with hTdef
  have hT : s ≤ T.card := by rw [card_image_of_injOn hinj]; exact hS
  let f : Fin s → ZMod p := fun j => (T.equivFin.symm (Fin.castLE hT j) : ZMod p)
  have hf : Function.Injective f := by
    intro i j hij
    have := Subtype.val_injective hij
    exact Fin.castLE_injective hT (T.equivFin.symm.injective this)
  have key : c - c' = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hf
    intro j
    obtain ⟨e, he, hej⟩ := mem_image.1 (T.equivFin.symm (Fin.castLE hT j)).2
    have h1 := hc e he
    have h2 := hc' e he
    simp only [graphT, decide_eq_true_eq] at h1 h2
    have hfj : f j = e.1 := hej.symm
    rw [← ev_sub, hfj, ← h1, ← h2, sub_self]
  exact sub_eq_zero.1 key

/-- **Positive monomials**: a set of at least `s` entries lies on at most one graph. -/
theorem pos_monomial_poly {s : ℕ} (S : Finset (Ent p)) (hS : s ≤ S.card) :
    (univ.filter fun c : Fin s → ZMod p => ∀ e ∈ S, graphT c e = true).card ≤ 1 :=
  card_le_one.2 fun _ hc _ hc' => graph_unique S hS (mem_filter.1 hc).2 (mem_filter.1 hc').2

/-- A single entry lies on at most `p ^ (s - 1)` graphs: the constant coefficient is
determined by the others. -/
theorem pos_point {s : ℕ} (hs : 1 ≤ s) (e : Ent p) :
    (univ.filter fun c : Fin s → ZMod p => graphT c e = true).card ≤ p ^ (s - 1) := by
  have h := card_le_of_determined ({⟨0, hs⟩} : Finset (Fin s))
    (univ.filter fun c : Fin s → ZMod p => graphT c e = true) ?_
  · simpa [ZMod.card] using h
  intro c hc c' hc' hoff
  simp only [mem_filter, mem_univ, true_and, graphT, decide_eq_true_eq] at hc hc'
  have h0 : c ⟨0, hs⟩ = c' ⟨0, hs⟩ := by
    have hsum : ev c e.1 - ev c' e.1 = (c - c') ⟨0, hs⟩ := by
      rw [ev_sub, Finset.sum_eq_single ⟨0, hs⟩]
      · simp
      · intro i _ hi
        rw [Pi.sub_apply, hoff i (by simpa using hi), sub_self, zero_mul]
      · simp
    rw [← hc, ← hc', sub_self, Pi.sub_apply] at hsum
    exact (sub_eq_zero.1 hsum.symm)
  funext i
  by_cases hi : i = ⟨0, hs⟩
  · subst hi; exact h0
  · exact hoff i (by simpa using hi)

/-- **Positive clauses**: at most `|C| p ^ (s - 1)` graphs meet a set `C` of entries. -/
theorem pos_clause_poly {s : ℕ} (hs : 1 ≤ s) (C : Finset (Ent p)) :
    (univ.filter fun c : Fin s → ZMod p => ∃ e ∈ C, graphT c e = true).card ≤
      C.card * p ^ (s - 1) := by
  calc _ ≤ (C.biUnion fun e => univ.filter fun c : Fin s → ZMod p => graphT c e = true).card := by
        apply card_le_card
        intro c hc
        obtain ⟨e, he, hce⟩ := (mem_filter.1 hc).2
        exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, hce⟩⟩
    _ ≤ ∑ e ∈ C, (univ.filter fun c : Fin s → ZMod p => graphT c e = true).card :=
        card_biUnion_le
    _ ≤ ∑ _e ∈ C, p ^ (s - 1) := sum_le_sum fun e _ => pos_point hs e
    _ = _ := by rw [sum_const, smul_eq_mul]

/-! ## Negative tests -/

variable {M : ℕ}

/-- **Negative test** of `φ : entry → Fin M`: the entries with `φ e ≠ 0`. -/
def negT (φ : Ent p → Fin M) : Ent p → Bool := fun e => decide ((φ e : ℕ) ≠ 0)

theorem card_ent : Fintype.card (Ent p) = p ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- **Negative clauses**: at most `M ^ (p² - |S|)` maps vanish on `S`. -/
theorem neg_clause_poly (S : Finset (Ent p)) :
    (univ.filter fun φ : Ent p → Fin M => ∀ e ∈ S, negT φ e = false).card ≤
      M ^ (p ^ 2 - S.card) := by
  have h := card_le_of_agree S
    (univ.filter fun φ : Ent p → Fin M => ∀ e ∈ S, negT φ e = false) ?_
  · rwa [Fintype.card_fin, card_ent] at h
  intro φ hφ ψ hψ e he
  simp only [mem_filter, mem_univ, true_and, negT, decide_eq_false_iff_not, not_not] at hφ hψ
  exact Fin.ext ((hφ e he).trans (hψ e he).symm)

/-- The maps avoiding `0` on the graph of `c`. -/
theorem avoid_card {s : ℕ} (c : Fin s → ZMod p) :
    (univ.filter fun φ : Ent p → Fin M => ∀ x, negT φ (x, ev c x) = true).card ≤
      (M - 1) ^ p * M ^ (p ^ 2 - p) := by
  classical
  set G : Finset (Ent p) := univ.image fun x => (x, ev c x) with hG
  have hGc : G.card = p := by
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), card_univ, ZMod.card]
  set A : Finset (Fin M) := univ.filter fun v => (v : ℕ) ≠ 0 with hA
  have hAc : A.card ≤ M - 1 := by
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp [hA]
    · have h1 : A ⊆ univ.erase ⟨0, hM⟩ := by
        intro v hv
        refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
        subst h
        simp [hA] at hv
      calc A.card ≤ (univ.erase (⟨0, hM⟩ : Fin M)).card := card_le_card h1
        _ = M - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let F : (Ent p → Fin M) → (ZMod p → Fin M) × ({e // e ∉ G} → Fin M) :=
    fun φ => (fun x => φ (x, ev c x), fun e => φ e.1)
  have hinj : Set.InjOn F
      (univ.filter fun φ : Ent p → Fin M => ∀ x, negT φ (x, ev c x) = true : Set _) := by
    intro φ _ ψ _ h
    simp only [F, Prod.mk.injEq] at h
    funext e
    by_cases he : e ∈ G
    · obtain ⟨x, -, rfl⟩ := mem_image.1 he
      exact congrFun h.1 x
    · exact congrFun h.2 ⟨e, he⟩
  have hmaps : ∀ φ ∈ (univ.filter fun φ : Ent p → Fin M => ∀ x, negT φ (x, ev c x) = true),
      F φ ∈ (Fintype.piFinset fun _ : ZMod p => A) ×ˢ (univ : Finset ({e // e ∉ G} → Fin M)) := by
    intro φ hφ
    simp only [mem_filter, mem_univ, true_and, negT, decide_eq_true_eq] at hφ
    refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, mem_univ _⟩
    simp only [hA, mem_filter, mem_univ, true_and, F]
    exact hφ x
  refine (card_le_card_of_injOn F hmaps hinj).trans ?_
  rw [card_product, Fintype.card_piFinset, prod_const, card_univ, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, hGc, card_ent, ZMod.card]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hAc _)

/-- **Bad maps**: at most `p ^ s (M-1)^p M^(p²-p)` maps `φ` have `polyFn p s (negT φ)`. -/
theorem bad_card (s : ℕ) :
    (univ.filter fun φ : Ent p → Fin M => polyFn p s (negT φ) = true).card ≤
      p ^ s * ((M - 1) ^ p * M ^ (p ^ 2 - p)) := by
  calc _ ≤ (univ.biUnion fun c : Fin s → ZMod p =>
        univ.filter fun φ : Ent p → Fin M => ∀ x, negT φ (x, ev c x) = true).card := by
        apply card_le_card
        intro φ hφ
        simp only [mem_filter, mem_univ, true_and, polyFn, decide_eq_true_eq] at hφ
        obtain ⟨c, hc⟩ := hφ
        exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨mem_univ _, hc⟩⟩
    _ ≤ ∑ c : Fin s → ZMod p,
        (univ.filter fun φ : Ent p → Fin M => ∀ x, negT φ (x, ev c x) = true).card :=
        card_biUnion_le
    _ ≤ ∑ _c : Fin s → ZMod p, (M - 1) ^ p * M ^ (p ^ 2 - p) :=
        sum_le_sum fun c _ => avoid_card c
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        smul_eq_mul]

/-! ## The lower bound -/

/-- **Lower bound for Andreev's function.** If `2 ≤ s`, `2(s-1) ≤ p`, `1 ≤ M` and
`2 p^s (M-1)^p ≤ M^p`, a monotone circuit with `sc` gates for `polyFn p s` satisfies
`M^s ≤ 2 sc (s-1)^s` or `p^s ≤ 2 sc (2(s-1))^s`. -/
theorem poly_lower_bound (s M sc : ℕ) (hs : 2 ≤ s) (hsp : 2 * (s - 1) ≤ p) (hM : 1 ≤ M)
    (hQ : 2 * (p ^ s * (M - 1) ^ p) ≤ M ^ p) (hc : HasMonoCircuit (polyFn p s) sc) :
    M ^ s ≤ 2 * (sc * (s - 1) ^ s) ∨ p ^ s ≤ 2 * (sc * (2 * (s - 1)) ^ s) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpN : p ≤ p ^ 2 := by nlinarith
  have hsN : s ≤ p ^ 2 := by omega
  have hr1 : 1 ≤ s - 1 := by omega
  have hrs : s - 1 + 1 = s := by omega
  let Q := {φ : Ent p → Fin M // polyFn p s (negT φ) = false}
  have hcrit := criterion (X := Ent p) (P := Fin s → ZMod p) (Q := Q) (s - 1) 1
    (M ^ (p ^ 2 - s)) hr1 graphT (fun q => negT q.1)
    (fun S hS => by
      have h := pos_monomial_poly (p := p) (s := s) S (by omega)
      convert h using 3)
    (fun S hS => by
      have h1 : (univ.filter fun q : Q => ∀ i ∈ S, negT q.1 i = false).card
          ≤ (univ.filter fun φ : Ent p → Fin M => ∀ e ∈ S, negT φ e = false).card := by
        refine card_le_card_of_injOn Subtype.val (fun q hq => ?_)
          (fun a _ b _ h => Subtype.val_injective h)
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hq ⊢
        exact hq
      have h2 := neg_clause_poly (p := p) (M := M) S
      have h3 : M ^ (p ^ 2 - S.card) ≤ M ^ (p ^ 2 - s) := Nat.pow_le_pow_right hM (by omega)
      convert h1.trans (h2.trans h3) using 3)
    (fun C hC => by
      have h := pos_clause_poly (p := p) (by omega : 1 ≤ s) C
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hps : p ^ s = p * p ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
      rw [hps]
      calc 2 * _ ≤ 2 * (C.card * p ^ (s - 1)) := Nat.mul_le_mul_left 2 h
        _ = (2 * C.card) * p ^ (s - 1) := by ring
        _ ≤ p * p ^ (s - 1) := Nat.mul_le_mul_right _ (by omega))
    hc polyFn_graphT (fun q => q.2)
  -- at least half of the maps are negative tests
  have hcardQ : M ^ (p ^ 2) ≤ 2 * Fintype.card Q := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Ent p → Fin M)))
      (fun φ => polyFn p s (negT φ) = true)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, card_ent] at h1
    have h2 : Fintype.card Q =
        (univ.filter fun φ : Ent p → Fin M => ¬ polyFn p s (negT φ) = true).card := by
      rw [Fintype.card_subtype]
      congr 1
    have h3 := bad_card (p := p) (M := M) s
    have h4 : 2 * (p ^ s * ((M - 1) ^ p * M ^ (p ^ 2 - p))) ≤ M ^ (p ^ 2) := by
      have : M ^ (p ^ 2) = M ^ p * M ^ (p ^ 2 - p) := by rw [← pow_add]; congr 1; omega
      rw [this]
      calc 2 * (p ^ s * ((M - 1) ^ p * M ^ (p ^ 2 - p)))
          = (2 * (p ^ s * (M - 1) ^ p)) * M ^ (p ^ 2 - p) := by ring
        _ ≤ M ^ p * M ^ (p ^ 2 - p) := Nat.mul_le_mul_right _ hQ
    rw [h2]
    linarith
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, hrs, mul_one] at hcrit
  rcases hcrit with h | h
  · left
    have hpos : 0 < M ^ (p ^ 2 - s) := Nat.pow_pos (by omega)
    have hsplit : M ^ (p ^ 2) = M ^ s * M ^ (p ^ 2 - s) := by rw [← pow_add]; congr 1; omega
    have h' : M ^ s * M ^ (p ^ 2 - s) ≤ (2 * (sc * (s - 1) ^ s)) * M ^ (p ^ 2 - s) := by
      calc M ^ s * M ^ (p ^ 2 - s) = M ^ (p ^ 2) := hsplit.symm
        _ ≤ 2 * Fintype.card Q := hcardQ
        _ ≤ 2 * (sc * ((s - 1) ^ s * M ^ (p ^ 2 - s))) := Nat.mul_le_mul_left 2 h
        _ = (2 * (sc * (s - 1) ^ s)) * M ^ (p ^ 2 - s) := by ring
    exact Nat.le_of_mul_le_mul_right h' hpos
  · right
    have h2r : s - 1 + (s - 1) = 2 * (s - 1) := by ring
    rwa [h2r] at h

/-- `2 (M-1)^M ≤ M^M`, i.e. `(1 - 1/M)^M ≤ 1/2`. -/
theorem two_mul_pred_pow_le (M : ℕ) (hM : 1 ≤ M) : 2 * (M - 1) ^ M ≤ M ^ M := by
  obtain ⟨a, rfl⟩ : ∃ a, M = a + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have L : ∀ k, a ^ k * (a + k) ≤ a * (a + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : a ^ k ≤ (a + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ a) k
      calc a ^ (k + 1) * (a + (k + 1)) = a * (a ^ k * (a + k)) + a * a ^ k := by ring
        _ ≤ a * (a * (a + 1) ^ k) + a * (a + 1) ^ k :=
            Nat.add_le_add (Nat.mul_le_mul_left a ih) (Nat.mul_le_mul_left a h1)
        _ = a * (a + 1) ^ (k + 1) := by ring
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  · have h2 : a * (a ^ a * (2 * a + 1)) ≤ a * (a + 1) ^ (a + 1) := by
      have := L (a + 1)
      calc a * (a ^ a * (2 * a + 1)) = a ^ (a + 1) * (a + (a + 1)) := by ring
        _ ≤ _ := this
    have h3 := Nat.le_of_mul_le_mul_left h2 ha
    calc 2 * a ^ (a + 1) = a ^ a * (2 * a) := by ring
      _ ≤ a ^ a * (2 * a + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := h3

/-- With `M j ≤ p`: `2^j (M-1)^p ≤ M^p`. -/
theorem pow_pred_le (M j q : ℕ) (hM : 1 ≤ M) (hq : M * j ≤ q) : 2 ^ j * (M - 1) ^ q ≤ M ^ q := by
  have h1 : 2 ^ j * (M - 1) ^ (M * j) ≤ M ^ (M * j) := by
    have := Nat.pow_le_pow_left (two_mul_pred_pow_le M hM) j
    rwa [mul_pow, ← pow_mul, ← pow_mul] at this
  obtain ⟨e, rfl⟩ : ∃ e, q = M * j + e := ⟨q - M * j, by omega⟩
  have h2 : (M - 1) ^ e ≤ M ^ e := Nat.pow_le_pow_left (Nat.sub_le M 1) e
  rw [pow_add, pow_add]
  calc 2 ^ j * ((M - 1) ^ (M * j) * (M - 1) ^ e)
      = (2 ^ j * (M - 1) ^ (M * j)) * (M - 1) ^ e := by ring
    _ ≤ M ^ (M * j) * M ^ e := Nat.mul_le_mul h1 h2

/-- **Exponential bound.** For `2 ≤ t` and a prime `9 t⁴ < p ≤ 18 t⁴`, every monotone circuit
for `polyFn p t` has at least `t ^ t / 2` gates. -/
theorem poly_exp (t sc : ℕ) (ht : 2 ≤ t) (hp1 : 9 * t ^ 4 < p) (hp2 : p ≤ 18 * t ^ 4)
    (hc : HasMonoCircuit (polyFn p t) sc) : t ^ t ≤ 2 * sc := by
  have hM1 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hpt : 2 * p ^ t ≤ 2 ^ (9 * t ^ 2) := by
    have ht2 : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
    have h18 : p ≤ 2 ^ (5 + 4 * t) := by
      calc p ≤ 18 * t ^ 4 := hp2
        _ ≤ 2 ^ 5 * (2 ^ t) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ht2 4)
        _ = 2 ^ (5 + 4 * t) := by rw [← pow_mul, ← pow_add]; ring_nf
    calc 2 * p ^ t ≤ 2 * (2 ^ (5 + 4 * t)) ^ t :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h18 t)
      _ = 2 ^ (1 + (5 + 4 * t) * t) := by rw [← pow_mul, pow_add, pow_one]
      _ ≤ 2 ^ (9 * t ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hQ : 2 * (p ^ t * (t ^ 2 - 1) ^ p) ≤ (t ^ 2) ^ p := by
    have := pow_pred_le (t ^ 2) (9 * t ^ 2) p hM1 (by nlinarith)
    calc 2 * (p ^ t * (t ^ 2 - 1) ^ p) = (2 * p ^ t) * (t ^ 2 - 1) ^ p := by ring
      _ ≤ 2 ^ (9 * t ^ 2) * (t ^ 2 - 1) ^ p := Nat.mul_le_mul_right _ hpt
      _ ≤ _ := this
  have ht4 : t ≤ t ^ 4 := Nat.le_self_pow (by norm_num) t
  have hsp : 2 * (t - 1) ≤ p := by omega
  have htpos : 0 < t ^ t := Nat.pow_pos (by omega)
  rcases poly_lower_bound t (t ^ 2) sc ht hsp hM1 hQ hc with h | h
  · have h1 : t ^ t * t ^ t ≤ (2 * sc) * t ^ t := by
      calc t ^ t * t ^ t = (t ^ 2) ^ t := by ring
        _ ≤ 2 * (sc * (t - 1) ^ t) := h
        _ ≤ 2 * (sc * t ^ t) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (Nat.sub_le t 1) t))
        _ = (2 * sc) * t ^ t := by ring
    exact Nat.le_of_mul_le_mul_right h1 htpos
  · have hq : t * (2 * (t - 1)) ≤ p := by
      have : t * (2 * (t - 1)) ≤ 2 * t ^ 2 := by
        have : t * (2 * (t - 1)) ≤ t * (2 * t) := Nat.mul_le_mul_left t (by omega)
        nlinarith
      have h22 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hpos2 : 0 < (2 * (t - 1)) ^ t := Nat.pow_pos (by omega)
    have h1 : t ^ t * (2 * (t - 1)) ^ t ≤ (2 * sc) * (2 * (t - 1)) ^ t := by
      calc t ^ t * (2 * (t - 1)) ^ t = (t * (2 * (t - 1))) ^ t := (mul_pow _ _ _).symm
        _ ≤ p ^ t := Nat.pow_le_pow_left hq t
        _ ≤ 2 * (sc * (2 * (t - 1)) ^ t) := h
        _ = (2 * sc) * (2 * (t - 1)) ^ t := by ring
    exact Nat.le_of_mul_le_mul_right h1 hpos2

/-- **Sharper parameters.** For `2 ≤ t`, `2 ≤ L` with `t ≤ 2 ^ L` and a prime
`64 t² L < p ≤ 128 t² L`, every monotone circuit for `polyFn p t` has at least `8 ^ t / 2`
gates. With `L = log₂ t + 1` (`poly_exponential_sharp`) and `N = p²` variables this is
`2 ^ Ω(N^(1/4) / √(log N))`. -/
theorem poly_exp_sharp (t L sc : ℕ) (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (hc : HasMonoCircuit (polyFn p t) sc) : 8 ^ t ≤ 2 * sc := by
  have hM1 : 1 ≤ 8 * t := by omega
  have htt : t ≤ t ^ 2 := Nat.le_self_pow (by norm_num) t
  have htL2 : t ^ 2 ≤ t ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have hp1' : 64 * (t ^ 2 * L) < p := by rw [← mul_assoc]; exact hp1
  have hpt : 2 * p ^ t ≤ 2 ^ (t * (3 * L + 8)) := by
    have hL2 : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    have h1 : p ≤ 2 ^ (7 + 3 * L) := by
      calc p ≤ 128 * t ^ 2 * L := hp2
        _ ≤ 2 ^ 7 * (2 ^ L) ^ 2 * 2 ^ L :=
            Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left htL 2)) hL2
        _ = 2 ^ (7 + 3 * L) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    calc 2 * p ^ t ≤ 2 * (2 ^ (7 + 3 * L)) ^ t :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 t)
      _ = 2 ^ (1 + (7 + 3 * L) * t) := by rw [← pow_mul, pow_add, pow_one]
      _ ≤ 2 ^ (t * (3 * L + 8)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hMj : 8 * t * (t * (3 * L + 8)) ≤ p := by
    have h1 : 8 * t * (t * (3 * L + 8)) = t ^ 2 * (24 * L + 64) := by ring
    have h2 : t ^ 2 * (24 * L + 64) ≤ t ^ 2 * (64 * L) := Nat.mul_le_mul_left _ (by omega)
    have h3 : t ^ 2 * (64 * L) = 64 * (t ^ 2 * L) := by ring
    omega
  have hQ : 2 * (p ^ t * (8 * t - 1) ^ p) ≤ (8 * t) ^ p := by
    have := pow_pred_le (8 * t) (t * (3 * L + 8)) p hM1 hMj
    calc 2 * (p ^ t * (8 * t - 1) ^ p) = (2 * p ^ t) * (8 * t - 1) ^ p := by ring
      _ ≤ 2 ^ (t * (3 * L + 8)) * (8 * t - 1) ^ p := Nat.mul_le_mul_right _ hpt
      _ ≤ _ := this
  have hsp : 2 * (t - 1) ≤ p := by omega
  rcases poly_lower_bound t (8 * t) sc ht hsp hM1 hQ hc with h | h
  · have htpos : 0 < t ^ t := Nat.pow_pos (by omega)
    have h1 : 8 ^ t * t ^ t ≤ (2 * sc) * t ^ t := by
      calc 8 ^ t * t ^ t = (8 * t) ^ t := (mul_pow _ _ _).symm
        _ ≤ 2 * (sc * (t - 1) ^ t) := h
        _ ≤ 2 * (sc * t ^ t) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (Nat.sub_le t 1) t))
        _ = (2 * sc) * t ^ t := by ring
    exact Nat.le_of_mul_le_mul_right h1 htpos
  · have hq : 8 * (2 * (t - 1)) ≤ p := by omega
    have hpos2 : 0 < (2 * (t - 1)) ^ t := Nat.pow_pos (by omega)
    have h1 : 8 ^ t * (2 * (t - 1)) ^ t ≤ (2 * sc) * (2 * (t - 1)) ^ t := by
      calc 8 ^ t * (2 * (t - 1)) ^ t = (8 * (2 * (t - 1))) ^ t := (mul_pow _ _ _).symm
        _ ≤ p ^ t := Nat.pow_le_pow_left hq t
        _ ≤ 2 * (sc * (2 * (t - 1)) ^ t) := h
        _ = (2 * sc) * (2 * (t - 1)) ^ t := by ring
    exact Nat.le_of_mul_le_mul_right h1 hpos2

end Poly

/-- A prime for `poly_exp` exists (Bertrand). -/
theorem exists_poly_prime (t : ℕ) (ht : 1 ≤ t) :
    ∃ p, p.Prime ∧ 9 * t ^ 4 < p ∧ p ≤ 18 * t ^ 4 := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (9 * t ^ 4) (by positivity)
  exact ⟨p, hp, h1, by linarith⟩

/-- **Exponential monotone lower bound, packaged.** For every `t ≥ 2` there is a prime `p` with
`p² ≤ 324 t⁸` such that every monotone circuit for Andreev's function `polyFn p t` on the `p²`
entries has at least `t ^ t / 2` gates: `2 ^ Ω(N^(1/8) log N)` for `N = p²` variables. -/
theorem poly_exponential (t : ℕ) (ht : 2 ≤ t) :
    ∃ p, ∃ _ : Fact p.Prime, Fintype.card (Ent p) ≤ 324 * t ^ 8 ∧
      ∀ sc, HasMonoCircuit (polyFn p t) sc → t ^ t ≤ 2 * sc := by
  obtain ⟨p, hp, h1, h2⟩ := exists_poly_prime t (by omega)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, this, ?_, fun sc hc => poly_exp t sc ht h1 h2 hc⟩
  rw [card_ent]
  calc p ^ 2 ≤ (18 * t ^ 4) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 324 * t ^ 8 := by ring

/-- **Sharp exponential monotone lower bound, packaged.** For every `t ≥ 2` there is a prime `p`
with `p ≤ 128 t² (log₂ t + 1)` such that every monotone circuit for `polyFn p t` (on `N = p²`
variables) has at least `8 ^ t / 2` gates: `2 ^ Ω(N^(1/4) / √(log N))`. -/
theorem poly_exponential_sharp (t : ℕ) (ht : 2 ≤ t) :
    ∃ p, ∃ _ : Fact p.Prime, p ≤ 128 * t ^ 2 * (Nat.log 2 t + 1) ∧
      Fintype.card (Ent p) = p ^ 2 ∧
      ∀ sc, HasMonoCircuit (polyFn p t) sc → 8 ^ t ≤ 2 * sc := by
  have hL : 2 ≤ Nat.log 2 t + 1 := by
    have := Nat.log_pos (by norm_num : 1 < 2) ht
    omega
  have htL : t ≤ 2 ^ (Nat.log 2 t + 1) := (Nat.lt_pow_succ_log_self (by norm_num) t).le
  obtain ⟨p, hp, h1, h2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (64 * t ^ 2 * (Nat.log 2 t + 1)) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, this, by linarith, card_ent, fun sc hc =>
    poly_exp_sharp t _ sc ht hL htL h1 (by linarith) hc⟩

/-! ## Guarded networks

An inverter-free guarded network (`OrderNecessity.Net`) whose input lines are the `p²` entries
and whose cell `o` computes `polyFn p t` is a monotone circuit (`net_circuit`), so it inherits
the exponential bound. -/

/-- **Guarded networks, exponential.** A network with fan-in at most `Δ`, in a state below the
cap, whose cell `o` computes `polyFn p t` (parameters as in `poly_exp_sharp`) satisfies
`8 ^ t ≤ 2 (p² + n · cellCost Δ (cap · Δ))`. -/
theorem net_poly_lower_bound {n : ℕ} {Port : Type} [Fintype Port] [DecidableEq Port]
    {p : ℕ} [Fact p.Prime] (t L : ℕ) (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (N : Net n Port (Ent p)) (g : State Port) (hg : ∀ q, g q ≤ N.cap) (Δ : ℕ)
    (hΔ : ∀ c, (N.portsOf c).card ≤ Δ) (o : Fin n)
    (hcomp : ∀ x, netFn N g o x = polyFn p t x) :
    8 ^ t ≤ 2 * (p ^ 2 + n * cellCost Δ (N.cap * Δ)) := by
  have hc := net_circuit N g hg Δ (N.cap * Δ) hΔ (fun _ => min_le_right _ _) o
  have : netFn N g o = polyFn p t := funext hcomp
  rw [this, card_ent] at hc
  exact poly_exp_sharp t L _ ht hL htL hp1 hp2 hc

/-- **Native fragment, exponential.** A network of native cells (`NativeCells`) in a state
below the cap whose cell `o` computes `polyFn p t` (parameters as in `poly_exp_sharp`) has `n`
cells with `8 ^ t ≤ 2 (p² + 29 n)`: exponentially many cells in `N^(1/4) / √(log N)`, for
`N = p²` input lines. -/
theorem native_poly_exp {n : ℕ} {Port : Type} [Fintype Port] [DecidableEq Port]
    {p : ℕ} [Fact p.Prime] (t L : ℕ) (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (N : Net n Port (Ent p)) (hN : N.NativeCells) (g : State Port) (hg : ∀ q, g q ≤ N.cap)
    (o : Fin n) (hcomp : ∀ x, netFn N g o x = polyFn p t x) :
    8 ^ t ≤ 2 * (p ^ 2 + 29 * n) := by
  have hc := net_circuit N g hg 3 1 (fun c => (hN c).1) (fun c => by
    rcases (hN c).2 with h | h
    · rw [h]; omega
    · rw [h.1]; omega) o
  have : netFn N g o = polyFn p t := funext hcomp
  rw [this, card_ent] at hc
  have h29 : n * cellCost 3 1 = 29 * n := by simp [cellCost]; ring
  rw [h29] at hc
  exact poly_exp_sharp t L _ ht hL htL hp1 hp2 hc

end MonoCircuit

import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Group

/-! # One-sample witness magnification and exact membership: the deterministic cores

Formalises the finite and deterministic parts of the note on one-sample witness magnification
and exact high-stretch membership. The host map `F_H : G^n → G^m` is replaced by an arbitrary
map `F` into words `Fin m → Γ`, and distances are Hamming distances (`hammingDist`) between
output words. A single sample `T` of `t` output positions, fixed once for all, separates every
pair of image words at distance at least `η m` (Lemma 1): at most `|P| (m - k)^t < m^t` samples
fail, by a union bound over the at most `q^{2n}` pairs, with `(1 - η)^t ≤ e^{-η t}` and
`t ≥ (2 n ln q + 1)/η`. A witness `w` matching `y` on the sample is then verified on all outputs
(Theorem 2): the verifier accepts every image word and rejects every word at distance at least
`ε m` from the image, for `η ≤ ε`. When distinct image words are far apart (the note's (4)),
agreement on the sample is equality, and the exact comparison `F w = y` decides image membership
(§4.3). The algebraic core (§4.1) is the single-replacement identity in any group with a subgroup
`Δ`, applied to `G × G` and its diagonal. From §3 come the chunk decomposition of a scope and the
size `∑_{k ≤ r} n^k ≤ 2 n^r` of the table of short products; from §4.2 a most frequent pair type
and the bound `(2q²)^{-κ}` on the fraction of injective `κ`-tuples of indices inside a set of
size at least `n/q²`.

Setting.
- Groups and words (§4.1). `M` is any group, `Δ` any subgroup, `a ∈ M` and `B ⊆ M`; words are
  lists, with product `List.prod`. For assignments `z, w : V → G` (any index type `V`, any group
  `G`) a scope is an index list `l : List V`, with products `(l.map z).prod` and
  `(l.map w).prod`. The pair letter of `i` is `(z i, w i) ∈ G × G`, `diag G` is the diagonal
  `Δ = {(g, g)}`, and `probe i₀ i κ p` is the index list `i₀^p i i₀^{κ-1-p}`, that is
  `List.replicate p i₀ ++ i :: List.replicate (κ - 1 - p) i₀`.
- Samples (Lemma 1). Positions are `Fin m`; a sample is a sequence `T : Fin t → Fin m` (the
  note's ordered multiset of `t` positions, repetitions allowed), and the uniform draw of the
  note is the uniform counting measure on these sequences. `AgreeOn T u v` says that the words
  `u, v : Fin m → Γ` agree at every sampled position. Sets of pairs of words are finsets of
  `(Fin m → Γ) × (Fin m → Γ)`. Witnesses are `Fin n → G` with `G` a finite nonempty type (a
  finite group) of cardinality `q = Fintype.card G`; the output alphabet `Γ` is any type with
  decidable equality (the note has `Γ = G`).
- Verifiers (Theorem 2, §4.3). `Separates F T θ`: for all `z, w`, `AgreeOn T (F z) (F w)`
  implies `d(F z, F w) < θ`; this is the conclusion (1) of Lemma 1 for `θ = η m`.
  `Accepts F T θ y w`: `AgreeOn T (F w) y` and `d(F w, y) < θ`. `AcceptsExact F T y w`:
  `AgreeOn T (F w) y` and `F w = y`. The note's search (search-to-decision with the universal
  language `EXT`) is any function `search` that returns a sample witness of `y` whenever one
  exists; when none exists, `Accepts` and `AcceptsExact` fail on any candidate, which is the
  rejection of an inconsistent sample.

Main results
1. §4.1. `shifted_mem`, `pow_mul_prod_mul_inv_mem` (the telescoping product);
   **`list_prod_mem`**: if `a^κ ∈ Δ` and `a^p b a^{κ-1-p} ∈ Δ` for all `b ∈ B` and `p < κ`,
   every product of `κ` letters of `B` lies in `Δ`. `diag`, `mem_diag`, `prod_pair`, `probe`,
   `length_probe`, `prod_probe`; **`prod_eq_of_probes`** (contrapositive form for two
   assignments: agreement on the all-`i₀` word and on the probes forces agreement on every scope
   of length `κ`); **`exists_differing_probe`**: if some index list of length `κ` has different
   products under `z` and `w`, then for every index `i₀` either the all-`i₀` word differs, or
   some probe `i₀^p i i₀^{κ-1-p}` differs, with `i` an index of the list whose pair letter is not
   `a = (z i₀, w i₀)`; `prod_eq_of_map_pair_eq` (the products depend only on the sequence of
   pair letters).
2. Lemma 1. `AgreeOn`, `card_agreeOn` (a pair at distance `d` agrees on exactly `(m - d)^t`
   samples); **`card_bad_le`**: if every pair of `P` is at distance at least `k`, at most
   `|P| (m - k)^t` samples have some pair of `P` agreeing on them; **`exists_separating`**: if
   `|P| (m - k)^t < m^t`, some sample separates every pair of `P`; **`mul_pow_lt`**: the
   numerical condition `p (m - k)^t < m^t` from `m > 0`, `q > 0`, `0 < η ≤ 1`, `k ≥ η m`,
   `p ≤ q^{2n}` and `t ≥ (2 n ln q + 1)/η`; **`exists_sample`**: the note's Lemma 1, a sample
   `T : Fin t → Fin m` with `F z|_T = F w|_T ⇒ d(F z, F w) < η m` for all `z, w`.
3. Theorem 2. `Separates`, `Accepts`, `exists_sample_witness`; **`accepts_of_agreeOn`**
   (completeness: for `y = F z`, every sample witness of `y` is accepted, and `z` is one);
   **`not_accepts_of_far`** (soundness: if `d(y, F z) ≥ ε m` for every `z` and `η ≤ ε`, no
   candidate is accepted at threshold `η m`); **`gap_verifier`** (both, for any sample-witness
   search); **`exists_gap_verifier`** (the same with the sample of Lemma 1).
4. §4.3. **`eq_of_agreeOn`**: if distinct image words are at distance at least `D` and the
   sample property holds at a threshold `θ ≤ D`, image words that agree on the sample are equal;
   `AcceptsExact`; **`exact_verifier`**: for any sample-witness search, the exact procedure
   accepts `y` iff `y ∈ Set.range F`; **`exists_exact_verifier`**: with Lemma 1, when distinct
   image words are at distance at least `η m` (the note's `η = σ/(2n)`).
5. §3. `exists_chunks_of_le_mul`, `le_ceilDiv_mul`; **`exists_chunks`**: a list of length at
   most `κ` is the concatenation of at most `⌈κ/r⌉ = (κ + r - 1)/r` chunks of length at most
   `r ≥ 1`, and the product of the chunk products is the product of the list; `ceilDiv_le`,
   **`ceilDiv_le_ceil`** (`κ ≤ A/δ` and `r ≥ 1/(4δ)` give at most `⌈4A⌉` chunks),
   `quarter_le_floor` (`r = ⌊1/(2δ)⌋ ≥ 1/(4δ) ≥ 1` for `0 < δ ≤ 1/4`),
   **`exists_chunks_regime`** (the two combined); **`sum_pow_le`**: `∑_{k ≤ r} n^k ≤ 2 n^r` for
   `n ≥ 2`; `card_words`, **`card_words_le`** (the words of length at most `r` over `n`
   letters, empty word included, as a sigma type).
6. §4.2, finite part. **`exists_frequent`**: some value `a` of `f : V → K` has
   `|V| ≤ |K| · |f⁻¹(a)|` (with `K = G × G`, a pair type on at least `n/q²` indices);
   `le_two_mul_sub`, `descFactorial_le_mul`; **`frac_injective_in`**: for `A ⊆ Fin n` with
   `n ≤ q² |A|`, `n ≥ 2 κ q²` and `q ≥ 1`, the fraction of the injective `κ`-tuples of indices
   that lie entirely in `A` is at least `(1/(2q²))^κ`, the note's bound on the all-`a` event.

Comparison with the note
- §4.1 holds in any group, for any subgroup and any set `B`. The corollary is slightly sharper
  than the note's: the replaced index can be chosen among the indices of the distinguishing
  scope, with a pair letter `b ≠ a`, the case used in §4.2. The probe words repeat the index
  `i₀`; by `prod_eq_of_map_pair_eq` the conclusion transfers to every index list with the same
  sequence of pair letters, for instance a realisation by distinct indices of type `a`.
- Lemma 1 is proved by counting: the probability of the note is the proportion of samples, and
  the union bound is `card_biUnion_le_card_mul`. It needs `m > 0`, which the note leaves
  implicit (for `m = 0` and `t ≥ 1` there is no sample at all), and only `q > 0` instead of
  `q ≥ 2`. It holds for every `t ≥ (2 n ln q + 1)/η`, in particular for the note's
  `t = ⌈(2 n ln q + 1)/η⌉` (`Nat.le_ceil`). The output alphabet may differ from `G`. The remark
  that every position can be used when `t > m` is not needed.
- Theorem 2: completeness uses only the sample property, and soundness only `η ≤ ε` (the note
  takes `η = ε/2 < ε`); soundness holds for every candidate `w`, which is why the verification
  on all outputs is essential. Neither direction assumes unique witnesses.
- §3: the note bounds the table by `2 n^r + 1` entries; `2 n^r` already counts the empty word.
- No statement of the note had to be corrected.

Not formalised
- Circuits: the hypothesis `NP ⊆ P/poly`, the universal language `EXT`, its encoding and the
  search-to-decision reduction (abstracted as the function `search` above), the circuit
  evaluation of the products, the mismatch counter, the size bounds (2), (3), (5) and
  Corollary 3.
- §4.2 beyond the finite counts above: the one-replacement event of probability at least
  `(1/n)(2q²)^{-(κ-1)}`, the Chernoff bound, the union over the `q^{2n}` pairs, and the
  conditioning on distinct unordered supports. The distance property (4) enters only as the
  hypothesis `hD` of `eq_of_agreeOn`, `exact_verifier` and `exists_exact_verifier`.
- §5, the executed finite check.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The probabilistic facts about random hosts are not used; the distance property of §4.3 is an
explicit hypothesis.
-/

namespace OneSample

open Finset

/-! ## Part 1. The single-replacement identity (§4.1) -/

section Replacement

variable {M : Type*} [Group M]

/-- A single-replacement condition, multiplied on the right by `a^{-κ}`, gives the shifted
condition `a^p b a^{-(p+1)} ∈ Δ`. -/
theorem shifted_mem {Δ : Subgroup M} {a b : M} {κ p : ℕ} (hpow : a ^ κ ∈ Δ)
    (hb : a ^ p * b * a ^ (κ - 1 - p) ∈ Δ) (hp : p < κ) : a ^ p * b * (a ^ (p + 1))⁻¹ ∈ Δ := by
  obtain ⟨j, rfl⟩ : ∃ j, κ = j + (p + 1) := ⟨κ - (p + 1), by omega⟩
  have hj : j + (p + 1) - 1 - p = j := by omega
  rw [hj] at hb
  have h := Δ.mul_mem hb (Δ.inv_mem hpow)
  convert h using 1
  rw [pow_add]
  group

/-- **Telescoping.** Under the hypotheses of §4.1, for every list `l` of letters of `B` and every
offset `s` with `s + |l| ≤ κ`, `a^s (∏ l) a^{-(s + |l|)} ∈ Δ`. -/
theorem pow_mul_prod_mul_inv_mem {Δ : Subgroup M} {a : M} {B : Set M} {κ : ℕ}
    (hpow : a ^ κ ∈ Δ) (hrep : ∀ b ∈ B, ∀ p < κ, a ^ p * b * a ^ (κ - 1 - p) ∈ Δ) :
    ∀ (l : List M) (s : ℕ), (∀ b ∈ l, b ∈ B) → s + l.length ≤ κ →
      a ^ s * l.prod * (a ^ (s + l.length))⁻¹ ∈ Δ
  | [], s, _, _ => by simp
  | b :: l, s, hl, hs => by
    simp only [List.length_cons] at hs
    have h1 := shifted_mem hpow (hrep b (hl b List.mem_cons_self) s (by omega)) (by omega)
    have h2 := pow_mul_prod_mul_inv_mem hpow hrep l (s + 1)
      (fun c hc => hl c (List.mem_cons_of_mem b hc)) (by omega)
    convert Δ.mul_mem h1 h2 using 1
    simp only [List.prod_cons, List.length_cons]
    group

/-- **The single-replacement identity (§4.1).** In any group `M`, with a subgroup `Δ`, an
element `a` and a set `B`: if `a^κ ∈ Δ` and `a^p b a^{κ-1-p} ∈ Δ` for every `b ∈ B` and `p < κ`,
then the product of every list of length `κ` with entries in `B` lies in `Δ`. -/
theorem list_prod_mem {Δ : Subgroup M} {a : M} {B : Set M} {κ : ℕ} (hpow : a ^ κ ∈ Δ)
    (hrep : ∀ b ∈ B, ∀ p < κ, a ^ p * b * a ^ (κ - 1 - p) ∈ Δ) {l : List M}
    (hl : l.length = κ) (hB : ∀ b ∈ l, b ∈ B) : l.prod ∈ Δ := by
  have h := pow_mul_prod_mul_inv_mem hpow hrep l 0 hB (by omega)
  rw [zero_add, hl, pow_zero, one_mul] at h
  simpa using Δ.mul_mem h hpow

end Replacement

section Pairs

variable {G : Type*} [Group G]

/-- The diagonal subgroup `Δ = {(g, g) | g ∈ G}` of `G × G`. -/
def diag (G : Type*) [Group G] : Subgroup (G × G) where
  carrier := {x | x.1 = x.2}
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ (h1 : a = b) (h2 : c = d)
    show a * c = b * d
    rw [h1, h2]
  one_mem' := rfl
  inv_mem' := by
    rintro ⟨a, b⟩ (h : a = b)
    show a⁻¹ = b⁻¹
    rw [h]

/-- Membership in the diagonal. -/
theorem mem_diag {x : G × G} : x ∈ diag G ↔ x.1 = x.2 := Iff.rfl

variable {V : Type*}

/-- The product of the pair letters `(z i, w i)` along an index list is the pair of products. -/
theorem prod_pair (z w : V → G) (l : List V) :
    (l.map fun i => (z i, w i)).prod = ((l.map z).prod, (l.map w).prod) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

/-- The single-replacement probe word `i₀^p i i₀^{κ-1-p}`, as a list of indices. -/
def probe (i₀ i : V) (κ p : ℕ) : List V :=
  List.replicate p i₀ ++ i :: List.replicate (κ - 1 - p) i₀

/-- A probe word has length `κ`. -/
theorem length_probe (i₀ i : V) {κ p : ℕ} (hp : p < κ) : (probe i₀ i κ p).length = κ := by
  simp [probe]; omega

/-- The product of a probe word. -/
theorem prod_probe (z : V → G) (i₀ i : V) (κ p : ℕ) :
    ((probe i₀ i κ p).map z).prod = z i₀ ^ p * z i * z i₀ ^ (κ - 1 - p) := by
  simp [probe, List.prod_replicate, mul_assoc]

/-- **Probes determine the words (§4.1, contrapositive form).** Let `z, w : V → G` and an
index `i₀`. If `z` and `w` give the same product on the all-`i₀` word of length `κ` and on every
probe `i₀^p i i₀^{κ-1-p}` with `i ∈ S`, `p < κ`, then they give the same product on every index
list of length `κ` with entries in `S`. -/
theorem prod_eq_of_probes (z w : V → G) {κ : ℕ} (i₀ : V) (S : Set V)
    (hall : ((List.replicate κ i₀).map z).prod = ((List.replicate κ i₀).map w).prod)
    (hprobe : ∀ i ∈ S, ∀ p < κ, ((probe i₀ i κ p).map z).prod = ((probe i₀ i κ p).map w).prod)
    {l : List V} (hl : l.length = κ) (hS : ∀ i ∈ l, i ∈ S) :
    (l.map z).prod = (l.map w).prod := by
  have key : (l.map fun i => (z i, w i)).prod ∈ diag G := by
    refine list_prod_mem (κ := κ) (a := (z i₀, w i₀)) (B := (fun i => (z i, w i)) '' S)
      (l := l.map fun i => (z i, w i)) ?_ ?_ (by simp [hl]) ?_
    · rw [mem_diag]
      simpa [List.prod_replicate] using hall
    · rintro _ ⟨i, hi, rfl⟩ p hp
      rw [mem_diag]
      have := hprobe i hi p hp
      rw [prod_probe, prod_probe] at this
      simpa using this
    · intro b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      exact ⟨i, hS i hi, rfl⟩
  rw [prod_pair, mem_diag] at key
  exact key

/-- **The single-replacement dichotomy (§4.1).** If some index list `l` of length `κ` has
different products under `z` and `w`, then for every index `i₀` (pair letter `a = (z i₀, w i₀)`)
either the all-`i₀` word of length `κ` has different products, or some single-replacement word
`i₀^p i i₀^{κ-1-p}`, with `p < κ` and `i` an index of `l` whose pair letter differs from `a`,
has different products. -/
theorem exists_differing_probe (z w : V → G) {κ : ℕ} {l : List V} (hl : l.length = κ)
    (hne : (l.map z).prod ≠ (l.map w).prod) (i₀ : V) :
    ((List.replicate κ i₀).map z).prod ≠ ((List.replicate κ i₀).map w).prod ∨
      ∃ i ∈ l, (z i, w i) ≠ (z i₀, w i₀) ∧
        ∃ p < κ, ((probe i₀ i κ p).map z).prod ≠ ((probe i₀ i κ p).map w).prod := by
  by_contra h
  push Not at h
  obtain ⟨hall, hprobe⟩ := h
  refine hne (prod_eq_of_probes z w i₀ {i | i ∈ l} hall (fun i hi p hp => ?_) hl
    (fun i hi => hi))
  by_cases hi' : (z i, w i) = (z i₀, w i₀)
  · simp only [Prod.mk.injEq] at hi'
    have hp' : p + 1 + (κ - 1 - p) = κ := by omega
    rw [prod_probe, prod_probe, hi'.1, hi'.2, ← pow_succ, ← pow_succ, ← pow_add, ← pow_add, hp']
    simpa [List.prod_replicate] using hall
  · exact hprobe i hi hi' p hp

/-- The products under `z` and `w` depend only on the sequence of pair letters: two index lists
with the same pair-letter sequence (for instance a probe word and a realisation of its pattern
by distinct indices) have the same products under `z` and under `w`. -/
theorem prod_eq_of_map_pair_eq (z w : V → G) {l₁ l₂ : List V}
    (h : (l₁.map fun i => (z i, w i)) = l₂.map fun i => (z i, w i)) :
    (l₁.map z).prod = (l₂.map z).prod ∧ (l₁.map w).prod = (l₂.map w).prod := by
  have := congrArg List.prod h
  rw [prod_pair, prod_pair, Prod.mk.injEq] at this
  exact this

end Pairs

/-! ## Part 2. The pair-hitting sample (Lemma 1) -/

section Counting

variable {Γ : Type*} [DecidableEq Γ] {m t : ℕ}

/-- Two words agree on every sampled position. -/
def AgreeOn (T : Fin t → Fin m) (u v : Fin m → Γ) : Prop :=
  ∀ s, u (T s) = v (T s)

instance (T : Fin t → Fin m) (u v : Fin m → Γ) : Decidable (AgreeOn T u v) :=
  inferInstanceAs (Decidable (∀ s, u (T s) = v (T s)))

/-- The samples on which a fixed pair agrees are the sequences in its agreement set: there are
`(m - d(u, v))^t` of them. -/
theorem card_agreeOn (u v : Fin m → Γ) :
    #{T : Fin t → Fin m | AgreeOn T u v} = (m - hammingDist u v) ^ t := by
  have h1 : ({T : Fin t → Fin m | AgreeOn T u v} : Finset _) =
      Fintype.piFinset fun _ => ({j | u j = v j} : Finset (Fin m)) := by
    ext T
    rw [mem_filter, Fintype.mem_piFinset]
    simp [AgreeOn]
  have h2 : #({j | u j = v j} : Finset (Fin m)) = m - hammingDist u v := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun j => u j = v j)
    simp only [card_univ, Fintype.card_fin] at this
    have hd : hammingDist u v = #({j | ¬ u j = v j} : Finset (Fin m)) := rfl
    omega
  rw [h1, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, h2]

/-- **Lemma 1, counting core.** If every pair of `P` disagrees on at least `k` of the `m`
positions, at most `|P| (m - k)^t` sequences `T : Fin t → Fin m` have a pair of `P` agreeing at
every sampled position (union bound). -/
theorem card_bad_le (P : Finset ((Fin m → Γ) × (Fin m → Γ))) {k : ℕ}
    (hP : ∀ x ∈ P, k ≤ hammingDist x.1 x.2) :
    #{T : Fin t → Fin m | ∃ x ∈ P, AgreeOn T x.1 x.2} ≤ #P * (m - k) ^ t := by
  have h : ({T : Fin t → Fin m | ∃ x ∈ P, AgreeOn T x.1 x.2} : Finset _) =
      P.biUnion fun x => {T : Fin t → Fin m | AgreeOn T x.1 x.2} := by
    ext T; simp
  rw [h]
  refine card_biUnion_le_card_mul _ _ _ fun x hx => ?_
  rw [card_agreeOn]
  exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (hP x hx) m) t

/-- **Lemma 1, existence.** If `|P| (m - k)^t < m^t`, some sample `T` separates every pair of
`P`: each pair disagrees at some sampled position. -/
theorem exists_separating (P : Finset ((Fin m → Γ) × (Fin m → Γ))) {k : ℕ}
    (hP : ∀ x ∈ P, k ≤ hammingDist x.1 x.2) (hlt : #P * (m - k) ^ t < m ^ t) :
    ∃ T : Fin t → Fin m, ∀ x ∈ P, ¬ AgreeOn T x.1 x.2 := by
  by_contra h
  push Not at h
  have h1 : ({T : Fin t → Fin m | ∃ x ∈ P, AgreeOn T x.1 x.2} : Finset _) = univ := by
    ext T; simpa using h T
  have h2 := card_bad_le (t := t) P hP
  rw [h1, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
  omega

/-- **Lemma 1, the numerical condition.** With `q > 0` (the note has `q ≥ 2`), `0 < η ≤ 1`,
`k ≥ η m`, `p ≤ q^{2n}` and `t ≥ (2 n ln q + 1)/η`, one has `p (m - k)^t < m^t` for `m > 0`:
`(m - k)^t ≤ ((1 - η) m)^t ≤ e^{-η t} m^t` and `q^{2n} e^{-η t} ≤ e^{-1} < 1`. -/
theorem mul_pow_lt {n k : ℕ} {p q η : ℝ} (hm : 0 < m) (hq : 0 < q) (hη : 0 < η) (hη1 : η ≤ 1)
    (hk : η * m ≤ k) (hp : p ≤ q ^ (2 * n))
    (ht : (2 * n * Real.log q + 1) / η ≤ t) :
    p * ((m - k : ℕ) : ℝ) ^ t < (m : ℝ) ^ t := by
  have hmk : ((m - k : ℕ) : ℝ) ≤ (1 - η) * m := by
    rcases le_or_gt k m with h | h
    · rw [Nat.cast_sub h]; linarith
    · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg m)
  have hexp : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hpow : ((m - k : ℕ) : ℝ) ^ t ≤ Real.exp (-η) ^ t * (m : ℝ) ^ t := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (hmk.trans (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg m))) t
  have hq' : q ^ (2 * n) = Real.exp (2 * n * Real.log q) := by
    rw [show (2 * n * Real.log q) = ((2 * n : ℕ) : ℝ) * Real.log q by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hq]
  have hη' : 2 * n * Real.log q + 1 ≤ t * η := (div_le_iff₀ hη).mp ht
  have hmt : (0 : ℝ) < (m : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hm) t
  calc p * ((m - k : ℕ) : ℝ) ^ t ≤ q ^ (2 * n) * (Real.exp (-η) ^ t * (m : ℝ) ^ t) :=
        mul_le_mul hp hpow (by positivity) (by positivity)
    _ = Real.exp (2 * n * Real.log q + t * (-η)) * (m : ℝ) ^ t := by
        rw [hq', ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    _ ≤ Real.exp (-1) * (m : ℝ) ^ t := by gcongr; linarith
    _ < 1 * (m : ℝ) ^ t := by
        refine mul_lt_mul_of_pos_right ?_ hmt
        exact Real.exp_lt_one_iff.mpr (by norm_num)
    _ = (m : ℝ) ^ t := one_mul _

/-- **Lemma 1 (pair-hitting sample).** Let `G` be a finite nonempty type of cardinality `q`
(a finite group), `F : (Fin n → G) → (Fin m → Γ)` any map, `m > 0`, `0 < η ≤ 1` and
`t ≥ (2 n ln q + 1)/η`. There is a sequence `T : Fin t → Fin m` of sampled positions such that
whenever `F z` and `F w` agree on every sampled position, `d(F z, F w) < η m`. -/
theorem exists_sample {G : Type*} [Fintype G] [Nonempty G] {n : ℕ} (hm : 0 < m)
    (F : (Fin n → G) → Fin m → Γ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (ht : (2 * n * Real.log (Fintype.card G) + 1) / η ≤ t) :
    ∃ T : Fin t → Fin m, ∀ z w, AgreeOn T (F z) (F w) →
      (hammingDist (F z) (F w) : ℝ) < η * m := by
  classical
  set k := ⌈η * m⌉₊
  set P := ({x : (Fin n → G) × (Fin n → G) | k ≤ hammingDist (F x.1) (F x.2)} :
    Finset _).image fun x => (F x.1, F x.2)
  have hP : ∀ x ∈ P, k ≤ hammingDist x.1 x.2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have hcard : (#P : ℝ) ≤ (Fintype.card G : ℝ) ^ (2 * n) := by
    have : #P ≤ Fintype.card G ^ (2 * n) := by
      calc #P ≤ #({x : (Fin n → G) × (Fin n → G) | k ≤ hammingDist (F x.1) (F x.2)} :
              Finset _) := card_image_le
        _ ≤ #(univ : Finset ((Fin n → G) × (Fin n → G))) := card_filter_le _ _
        _ = Fintype.card G ^ (2 * n) := by
          rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add,
            two_mul]
    exact_mod_cast this
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hlt := mul_pow_lt (k := k) hm hq hη hη1 (Nat.le_ceil _) hcard ht
  obtain ⟨T, hT⟩ := exists_separating P hP (by exact_mod_cast hlt)
  refine ⟨T, fun z w hzw => ?_⟩
  by_contra hge
  push Not at hge
  exact hT (F z, F w) (mem_image.mpr ⟨(z, w), mem_filter.mpr ⟨mem_univ _, Nat.ceil_le.mpr hge⟩,
    rfl⟩) hzw

end Counting

/-! ## Part 3. The verifier (Theorem 2) -/

section Verifier

variable {X Γ : Type*} [DecidableEq Γ] {m t : ℕ}

/-- The sample property of Lemma 1 at threshold `θ`: agreement of two image words on the sample
forces their distance below `θ`. -/
def Separates (F : X → Fin m → Γ) (T : Fin t → Fin m) (θ : ℝ) : Prop :=
  ∀ z w, AgreeOn T (F z) (F w) → (hammingDist (F z) (F w) : ℝ) < θ

/-- Acceptance of `(y, w)` by the verifier of Theorem 2: `F w` agrees with `y` on every sampled
position, and `d(F w, y) < θ` (the note's threshold `θ = η m`). -/
def Accepts (F : X → Fin m → Γ) (T : Fin t → Fin m) (θ : ℝ) (y : Fin m → Γ) (w : X) : Prop :=
  AgreeOn T (F w) y ∧ (hammingDist (F w) y : ℝ) < θ

variable {F : X → Fin m → Γ} {T : Fin t → Fin m}

omit [DecidableEq Γ] in
/-- An image word has a sample witness, namely its preimage. -/
theorem exists_sample_witness (z : X) : ∃ w, AgreeOn T (F w) (F z) :=
  ⟨z, fun _ => rfl⟩

/-- **Theorem 2, completeness.** If `y = F z`, every sample witness `w` of `y` is accepted. -/
theorem accepts_of_agreeOn {θ : ℝ} (hT : Separates F T θ) {z w : X}
    (hw : AgreeOn T (F w) (F z)) : Accepts F T θ (F z) w :=
  ⟨hw, hT w z hw⟩

/-- **Theorem 2, soundness.** If `d(y, F z) ≥ ε m` for every `z` and `η ≤ ε`, no `w` is
accepted at threshold `η m`. (The sample property is not needed here.) -/
theorem not_accepts_of_far {η ε : ℝ} (hηε : η ≤ ε) {y : Fin m → Γ}
    (hfar : ∀ z, ε * m ≤ hammingDist y (F z)) (w : X) : ¬ Accepts F T (η * m) y w := by
  rintro ⟨-, h⟩
  have h1 := hfar w
  have h2 : η * m ≤ ε * m := mul_le_mul_of_nonneg_right hηε (Nat.cast_nonneg m)
  rw [hammingDist_comm] at h
  linarith

/-- **Theorem 2 (the verifier decides the gap promise).** Let `T` have the sample property at
threshold `η m`, `η ≤ ε`, and let `search` return a sample witness of `y` whenever one exists (the
search-to-decision step). Then the verifier accepts every image word, and rejects every word at
distance at least `ε m` from the image. -/
theorem gap_verifier {η ε : ℝ} (hηε : η ≤ ε) (hT : Separates F T (η * m))
    (search : (Fin m → Γ) → X)
    (hsearch : ∀ y, (∃ w, AgreeOn T (F w) y) → AgreeOn T (F (search y)) y) :
    (∀ z, Accepts F T (η * m) (F z) (search (F z))) ∧
      ∀ y, (∀ z, ε * m ≤ hammingDist y (F z)) → ¬ Accepts F T (η * m) y (search y) :=
  ⟨fun z => accepts_of_agreeOn hT (hsearch _ (exists_sample_witness z)),
    fun _ hfar => not_accepts_of_far hηε hfar _⟩

/-- **Theorem 2 with Lemma 1.** For any `F : (Fin n → G) → (Fin m → Γ)`, `m > 0`,
`0 < η ≤ 1`, `η ≤ ε` and `t ≥ (2 n ln q + 1)/η`, there is a sample `T : Fin t → Fin m` such that
for every sample-witness search the verifier is complete on the image and sound on the words at
distance at least `ε m` from the image. -/
theorem exists_gap_verifier {G : Type*} [Fintype G] [Nonempty G] {n : ℕ} (hm : 0 < m)
    (F : (Fin n → G) → Fin m → Γ) {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hηε : η ≤ ε)
    (ht : (2 * n * Real.log (Fintype.card G) + 1) / η ≤ t) :
    ∃ T : Fin t → Fin m, ∀ search : (Fin m → Γ) → (Fin n → G),
      (∀ y, (∃ w, AgreeOn T (F w) y) → AgreeOn T (F (search y)) y) →
      (∀ z, Accepts F T (η * m) (F z) (search (F z))) ∧
        ∀ y, (∀ z, ε * m ≤ hammingDist y (F z)) → ¬ Accepts F T (η * m) y (search y) := by
  obtain ⟨T, hT⟩ := exists_sample hm F hη hη1 ht
  exact ⟨T, fun search hsearch => gap_verifier hηε hT search hsearch⟩

end Verifier

/-! ## Part 4. Exact membership (§4.3) -/

section Exact

variable {X Γ : Type*} [DecidableEq Γ] {m t : ℕ} {F : X → Fin m → Γ} {T : Fin t → Fin m}

/-- **Distance plus sample gives exact agreement (§4.3).** If distinct image words are at
distance at least `D` and the sample property holds at a threshold `θ ≤ D`, agreement of two image
words on the sample implies their equality. -/
theorem eq_of_agreeOn {D θ : ℝ} (hD : ∀ z w, F z ≠ F w → D ≤ hammingDist (F z) (F w))
    (hT : Separates F T θ) (hθ : θ ≤ D) {z w : X} (h : AgreeOn T (F z) (F w)) : F z = F w := by
  by_contra hne
  have h1 := hD z w hne
  have h2 := hT z w h
  linarith

/-- Acceptance of `(y, w)` by the exact procedure: `F w` agrees with `y` on the sample, and
`F w = y`. -/
def AcceptsExact (F : X → Fin m → Γ) (T : Fin t → Fin m) (y : Fin m → Γ) (w : X) : Prop :=
  AgreeOn T (F w) y ∧ F w = y

/-- **Exact membership (§4.3), completeness and soundness.** Under the hypotheses of
`eq_of_agreeOn`, for every sample-witness search the exact procedure accepts `y` iff `y` is an
image word. -/
theorem exact_verifier {D θ : ℝ} (hD : ∀ z w, F z ≠ F w → D ≤ hammingDist (F z) (F w))
    (hT : Separates F T θ) (hθ : θ ≤ D) (search : (Fin m → Γ) → X)
    (hsearch : ∀ y, (∃ w, AgreeOn T (F w) y) → AgreeOn T (F (search y)) y) (y : Fin m → Γ) :
    AcceptsExact F T y (search y) ↔ y ∈ Set.range F := by
  constructor
  · rintro ⟨-, h⟩
    exact ⟨search y, h⟩
  · rintro ⟨z, rfl⟩
    have h := hsearch _ (exists_sample_witness z)
    exact ⟨h, eq_of_agreeOn hD hT hθ h⟩

/-- **§4.3 with Lemma 1.** If distinct image words of `F : (Fin n → G) → (Fin m → Γ)` are at
distance at least `η m` (the note's (4) with `η = σ/(2n)`), with `m > 0`, `0 < η ≤ 1` and
`t ≥ (2 n ln q + 1)/η`, there is a sample `T : Fin t → Fin m` on which agreement of image words
is equality, and the exact procedure decides image membership for every sample-witness search. -/
theorem exists_exact_verifier {G : Type*} [Fintype G] [Nonempty G] {n : ℕ} (hm : 0 < m)
    (F : (Fin n → G) → Fin m → Γ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hD : ∀ z w, F z ≠ F w → η * m ≤ hammingDist (F z) (F w))
    (ht : (2 * n * Real.log (Fintype.card G) + 1) / η ≤ t) :
    ∃ T : Fin t → Fin m, (∀ z w, AgreeOn T (F z) (F w) → F z = F w) ∧
      ∀ search : (Fin m → Γ) → (Fin n → G),
        (∀ y, (∃ w, AgreeOn T (F w) y) → AgreeOn T (F (search y)) y) →
        ∀ y, AcceptsExact F T y (search y) ↔ y ∈ Set.range F := by
  obtain ⟨T, hT⟩ := exists_sample hm F hη hη1 ht
  exact ⟨T, fun z w h => eq_of_agreeOn hD hT le_rfl h,
    fun search hsearch => exact_verifier hD hT le_rfl search hsearch⟩

end Exact

/-! ## Part 5. Chunks (§3) -/

section Chunks

/-- A list of length at most `k r` is the concatenation of at most `k` consecutive chunks of
length at most `r`. -/
theorem exists_chunks_of_le_mul {α : Type*} {r : ℕ} :
    ∀ (k : ℕ) (l : List α), l.length ≤ k * r →
      ∃ L : List (List α), L.flatten = l ∧ L.length ≤ k ∧ ∀ c ∈ L, c.length ≤ r
  | 0, l, hl => ⟨[], by simpa using hl, le_rfl, by simp⟩
  | k + 1, l, hl => by
    obtain ⟨L, h1, h2, h3⟩ := exists_chunks_of_le_mul (r := r) k (l.drop r)
      (by rw [List.length_drop]; rw [add_mul, one_mul] at hl; omega)
    refine ⟨l.take r :: L, by simp [h1], by simp [h2], ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · exact h3 c hc

/-- `⌈κ / r⌉ = (κ + r - 1) / r` chunks of length `r` cover `κ`. -/
theorem le_ceilDiv_mul {κ r : ℕ} (hr : 0 < r) : κ ≤ (κ + r - 1) / r * r := by
  have h1 := Nat.div_add_mod (κ + r - 1) r
  have h2 := Nat.mod_lt (κ + r - 1) hr
  rw [mul_comm] at h1
  omega

/-- **Chunks (§3).** A list of length at most `κ` splits into at most `⌈κ / r⌉ = (κ + r - 1)/r`
consecutive chunks (`r ≥ 1`), each of length at most `r`, whose products multiply to the
product of the list. -/
theorem exists_chunks {M : Type*} [Monoid M] {κ r : ℕ} (hr : 0 < r) (l : List M)
    (hl : l.length ≤ κ) :
    ∃ L : List (List M), L.flatten = l ∧ L.length ≤ (κ + r - 1) / r ∧
      (∀ c ∈ L, c.length ≤ r) ∧ (L.map List.prod).prod = l.prod := by
  obtain ⟨L, h1, h2, h3⟩ :=
    exists_chunks_of_le_mul ((κ + r - 1) / r) l (hl.trans (le_ceilDiv_mul hr))
  exact ⟨L, h1, h2, h3, by rw [← h1, List.prod_flatten]⟩

/-- `⌈κ / r⌉ ≤ c` as soon as `κ ≤ c r`. -/
theorem ceilDiv_le {κ r c : ℕ} (hr : 0 < r) (h : κ ≤ c * r) : (κ + r - 1) / r ≤ c := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hr, Nat.succ_mul]
  omega

/-- **The arity regime of §3.** With `δ > 0`, `κ ≤ A/δ` and `r ≥ 1/(4δ)` (as for
`r = ⌊1/(2δ)⌋`, `δ ≤ 1/4`), the number `⌈κ / r⌉` of chunks is at most `⌈4A⌉`. -/
theorem ceilDiv_le_ceil {κ r : ℕ} {A δ : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hκ : (κ : ℝ) ≤ A / δ)
    (hrδ : 1 / (4 * δ) ≤ r) : (κ + r - 1) / r ≤ ⌈4 * A⌉₊ := by
  refine ceilDiv_le hr ?_
  have hA : 0 ≤ A := by
    have : 0 ≤ A / δ := (Nat.cast_nonneg κ).trans hκ
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hδ))
  have h1 : (κ : ℝ) ≤ 4 * A * r := by
    calc (κ : ℝ) ≤ A / δ := hκ
      _ = 4 * A * (1 / (4 * δ)) := by field_simp
      _ ≤ 4 * A * r := mul_le_mul_of_nonneg_left hrδ (by linarith)
  have h2 : 4 * A * (r : ℝ) ≤ (⌈4 * A⌉₊ : ℝ) * r :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg r)
  exact_mod_cast h1.trans h2

/-- With `0 < δ ≤ 1/4`, the note's `r = ⌊1/(2δ)⌋` satisfies `1 ≤ 1/(4δ) ≤ r`. -/
theorem quarter_le_floor {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    1 ≤ 1 / (4 * δ) ∧ 1 / (4 * δ) ≤ ⌊1 / (2 * δ)⌋₊ := by
  have h1 : 1 ≤ 1 / (4 * δ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h2 := Nat.lt_floor_add_one (1 / (2 * δ))
  have h3 : 1 / (2 * δ) = 2 * (1 / (4 * δ)) := by
    field_simp
    ring
  exact ⟨h1, by linarith⟩

/-- **Chunks in the arity regime of §3.** With `0 < δ ≤ 1/4`, `κ ≤ A/δ` and
`r = ⌊1/(2δ)⌋`, every list of length at most `κ` splits into at most `⌈4A⌉` consecutive chunks
of length at most `r`, whose products multiply to the product of the list. -/
theorem exists_chunks_regime {M : Type*} [Monoid M] {κ : ℕ} {A δ : ℝ} (hδ : 0 < δ)
    (hδ4 : δ ≤ 1 / 4) (hκ : (κ : ℝ) ≤ A / δ) (l : List M) (hl : l.length ≤ κ) :
    ∃ L : List (List M), L.flatten = l ∧ L.length ≤ ⌈4 * A⌉₊ ∧
      (∀ c ∈ L, c.length ≤ ⌊1 / (2 * δ)⌋₊) ∧ (L.map List.prod).prod = l.prod := by
  obtain ⟨h1, hr⟩ := quarter_le_floor hδ hδ4
  have hr0 : 0 < ⌊1 / (2 * δ)⌋₊ := by
    have : (0 : ℝ) < ⌊1 / (2 * δ)⌋₊ := by linarith
    exact_mod_cast this
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := exists_chunks hr0 l hl
  exact ⟨L, hL1, hL2.trans (ceilDiv_le_ceil hδ hr0 hκ hr), hL3, hL4⟩

/-- **The table size (§3).** For `n ≥ 2`, `∑_{k ≤ r} n^k ≤ 2 n^r`. -/
theorem sum_pow_le {n : ℕ} (hn : 2 ≤ n) (r : ℕ) : ∑ k ∈ range (r + 1), n ^ k ≤ 2 * n ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [Nat.zero_le (n ^ r)]

/-- The number of words of length at most `r` over `n` letters is `∑_{k ≤ r} n^k`. -/
theorem card_words (n r : ℕ) :
    Fintype.card (Σ k : Fin (r + 1), Fin k → Fin n) = ∑ k ∈ range (r + 1), n ^ k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun k => n ^ k) (r + 1)

/-- **The table size (§3), words.** For `n ≥ 2` there are at most `2 n^r` words of length at
most `r` over `n` letters, the empty word included. -/
theorem card_words_le {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    Fintype.card (Σ k : Fin (r + 1), Fin k → Fin n) ≤ 2 * n ^ r :=
  (card_words n r).le.trans (sum_pow_le hn r)

end Chunks

/-! ## Part 6. A frequent pair type and injective tuples (§4.2, finite part) -/

section Frequent

/-- **A most frequent type (§4.2).** Some value `a` of `f : V → K` is taken on at least
`|V| / |K|` indices: `|V| ≤ |K| · |f⁻¹(a)|`. With `K = G × G` and `f i = (z i, w i)`, a most
frequent pair-letter type occurs on at least `n / q²` indices. -/
theorem exists_frequent {V K : Type*} [Fintype V] [Fintype K] [Nonempty K] [DecidableEq K]
    (f : V → K) : ∃ a, Fintype.card V ≤ Fintype.card K * #{i | f i = a} := by
  by_contra h
  push Not at h
  have h1 : #(univ : Finset V) = ∑ a : K, #{i | f i = a} :=
    card_eq_sum_card_fiberwise fun i _ => mem_univ (f i)
  have h2 : ∑ a : K, Fintype.card K * #{i | f i = a} < ∑ _a : K, Fintype.card V :=
    sum_lt_sum_of_nonempty univ_nonempty fun a _ => h a
  rw [← mul_sum, ← h1, sum_const, card_univ, card_univ, smul_eq_mul, mul_comm] at h2
  exact lt_irrefl _ h2

/-- The arithmetic of §4.2: from `n ≤ Q a` and `2 κ Q ≤ n`, `n ≤ 2 Q (a + 1 - κ)`. -/
theorem le_two_mul_sub {n a κ Q : ℕ} (hA : n ≤ Q * a) (hn : 2 * κ * Q ≤ n) :
    n ≤ 2 * Q * (a + 1 - κ) := by
  rcases le_or_gt κ (a + 1) with h | h
  · obtain ⟨j, hj⟩ : ∃ j, a + 1 = κ + j := ⟨a + 1 - κ, by omega⟩
    have hj' : a + 1 - κ = j := by omega
    have e : Q * (a + 1) = Q * (κ + j) := by rw [hj]
    rw [hj']
    nlinarith
  · have h1 : Q * a ≤ Q * κ := Nat.mul_le_mul_left Q (by omega)
    rw [Nat.sub_eq_zero_of_le h.le]
    nlinarith

/-- `n (n - 1) ⋯ (n - κ + 1) ≤ (2Q)^κ a (a - 1) ⋯ (a - κ + 1)` when `n ≤ Q a` and
`2 κ Q ≤ n`. -/
theorem descFactorial_le_mul {n a κ Q : ℕ} (hA : n ≤ Q * a) (hn : 2 * κ * Q ≤ n) :
    n.descFactorial κ ≤ (2 * Q) ^ κ * a.descFactorial κ :=
  calc n.descFactorial κ ≤ n ^ κ := Nat.descFactorial_le_pow n κ
    _ ≤ (2 * Q * (a + 1 - κ)) ^ κ := Nat.pow_le_pow_left (le_two_mul_sub hA hn) κ
    _ = (2 * Q) ^ κ * (a + 1 - κ) ^ κ := mul_pow _ _ _
    _ ≤ (2 * Q) ^ κ * a.descFactorial κ :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial a κ)

/-- **The all-`a` event (§4.2), finite form.** Let `A ⊆ Fin n` with `n ≤ q² |A|` (the indices
of a most frequent type) and `n ≥ 2 κ q²`, `q ≥ 1`. The fraction of the injective `κ`-tuples of
indices that lie entirely in `A` is at least `(1/(2q²))^κ`. -/
theorem frac_injective_in {n κ q : ℕ} (hq : 0 < q) (A : Finset (Fin n)) (hA : n ≤ q ^ 2 * #A)
    (hn : 2 * κ * q ^ 2 ≤ n) :
    ((1 : ℝ) / (2 * q ^ 2)) ^ κ ≤
      (#{f : Fin κ ↪ Fin n | ∀ i, f i ∈ A} : ℝ) / Fintype.card (Fin κ ↪ Fin n) := by
  have hcount : (#A).descFactorial κ ≤ #{f : Fin κ ↪ Fin n | ∀ i, f i ∈ A} := by
    have h1 : Fintype.card (Fin κ ↪ A) = (#A).descFactorial κ := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
    rw [← h1, ← card_univ]
    refine card_le_card_of_injOn (fun f => f.trans (Function.Embedding.subtype _)) ?_ ?_
    · intro f _
      simp
    · intro f _ g _ h
      ext i
      exact congrArg Fin.val (DFunLike.congr_fun h i)
  have hden : Fintype.card (Fin κ ↪ Fin n) = n.descFactorial κ := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hκn : κ ≤ n := by
    have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    nlinarith
  have hpos : (0 : ℝ) < n.descFactorial κ := by exact_mod_cast Nat.descFactorial_pos.mpr hκn
  have hmain : (n.descFactorial κ : ℝ) ≤ (2 * q ^ 2) ^ κ * (#A).descFactorial κ := by
    exact_mod_cast descFactorial_le_mul hA hn
  have hc : ((#A).descFactorial κ : ℝ) ≤ #{f : Fin κ ↪ Fin n | ∀ i, f i ∈ A} := by
    exact_mod_cast hcount
  have hq2 : (0 : ℝ) < (2 * q ^ 2) ^ κ := by positivity
  rw [hden, div_pow, one_pow, div_le_div_iff₀ hq2 hpos, one_mul]
  calc (n.descFactorial κ : ℝ) ≤ (2 * q ^ 2) ^ κ * (#A).descFactorial κ := hmain
    _ ≤ (2 * q ^ 2) ^ κ * #{f : Fin κ ↪ Fin n | ∀ i, f i ∈ A} :=
      mul_le_mul_of_nonneg_left hc hq2.le
    _ = _ := mul_comm _ _

end Frequent

end OneSample

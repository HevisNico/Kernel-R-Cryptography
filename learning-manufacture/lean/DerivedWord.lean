import Mathlib

/-! # Derived words: solvable twins of order 60, a separating word on `A₅`, masked gates

Formalises the finite cores of the note on the twin ceiling, masked verification and the
non-solvability-specific control (§1, §2, §3.1–3.2). The derived words `D_d` lie in the `d`-th
derived subgroup, so `D_6` is identically `1` on every solvable group of order `60`: each strict
step of the derived series of a finite solvable group at least halves the order, and a
non-strict step before `⊥` contradicts solvability. On `A₅`, explicit letters `u`, `v` and 63
probes give a fixed unary map `Φ(x) = D_6(x, p)` with `Φ(uv) ≠ Φ(vu)` and `Φ(1) = 1`
(Lemma 3); `Φ` turns out to be the sixfold commutator with `u`. With any such `Φ`, equal
wrapped scope functions `z ↦ Φ(∏_{i ∈ s} z_i)` force equal lists of distinct indices. For the
masked verifier of Lemma 2, the aggregated flag of any tree of packed gates is the conjunction
of the leaf flags on arbitrary inputs, and the on-image mask table `(b, c) ↦ b XOR c` is not
unary. Finally a fan-in-two circuit whose output depends essentially on `N` sources has at least
`N - 1` gates, which gives the comparator count `2L - 1` of Proposition 1.

Setting.
- Derived words. For a binary operation `br`, `word br d x` is the complete binary bracket word
  of depth `d` on `x : Fin (2^d) → α`, with halves `lft x` (first `2^d` entries) and `rgt x`
  (last `2^d`). In a group `D d x = word (⁅·, ·⁆) d x`, with Mathlib's commutator
  `⁅a, b⁆ = a b a⁻¹ b⁻¹`, the note's `[u, v]` (`commutator_eq`). `phiOf p x = D 6 (Fin.cons x p)`
  is the note's `Φ(x) = D_6(x, p)`: first input `x`, then the probes `p : Fin 63 → G` in leaf
  order. `blk p k` (`k < 6`) is the side branch of stage `k + 1`, the probes
  `p_(2^k), …, p_(2^(k+1) - 1)` (numbered from `1`); `pre c k` is the first `2^k` leaves.
- `A₅`. `A5 = alternatingGroup (Fin 5)` with the product of `Equiv.Perm`,
  `(σ τ)(i) = σ(τ(i))`; `mk5` makes an element from an even permutation in cycle notation.
  `lN` is the element of label `N`, the `N`-th even permutation of `0, …, 4` in the
  lexicographic order of the one-line notation (from `0`); `u = l1 = (2 3 4)`,
  `v = l3 = (1 2)(3 4)`, `probes` is the list of the 63 probe labels and `Φ = phiOf probes`.
  `Φ₂(x) = D_2(x, l1, l2, l12)` is a depth-two variant. Codes: `enc σ = ∑ σ(i) 5^i`, with
  `dig c k` the digit of weight `5^k` and `mulC`, `invC`, `commC` the product, inverse and
  commutator computed digit by digit on codes; `encA` is the code of an element of `A₅`.
- Wrapped scope functions. Indices form any type `ι` with decidable equality, a scope is a list
  `s : List ι` (distinct indices: `s.Nodup`) and its wrapped function is
  `z ↦ Φ((s.map z).prod)`.
- Masked verification. `Packed = Bool × Bool` stands for the four packed symbols `(f, b)`
  (validity flag, mask bit). `cmp χ p y = ([p = y], χ(y))` is the comparison gate, `agg ρ` the
  aggregation gate `(f, b), (g, c) ↦ (f ∧ g, ρ(b, c))` with the mask rule `ρ = xor` (inside a
  block) or `ρ = left` (above the block roots). `Tree ι` are the binary trees of aggregation
  gates with leaves in `ι`, `Tree.eval w t` the packed output for leaf values `w`,
  `Tree.leaves`, and `Tree.AllXor` says that every gate uses `xor`.
- Circuits. `Circuit α N` has sources `0, …, N - 1` (inputs or constants); gate `j` is the wire
  `N + j` and applies an arbitrary `op j : α → α → α` to two earlier wires `pl j`, `pr j`;
  fan-out is free. `val x w` is the value of wire `w` for source values `x : ℕ → α`, `supp w`
  the set of sources below `w`, `anc w` the set of gates below `w` (`w` included). Wire `o`
  depends essentially on source `i` if `val x o ≠ val (update x i a) o` for some `x`, `a`.

Main results
1. Derived words. `word_map`, `commutator_eq`, `D_zero`, `D_succ`; **`D_mem`**:
   `D_d(x) ∈ G^(d)` for every `x`; `map_D`; **`D_eq_one_of_eq_one`**: `D_d(x) = 1` as soon as
   one letter is `1`; `D_eq_one_of_head`, `D_one`, `phiOf_one` (`Φ_p(1) = 1` for all probes).
   The path: `cons_apply_of_pos`, `two_pow_le_32`, `D_pre_succ`; **`phiOf_path`**:
   `Φ_p(x) = [[[[[[x, h₁], h₂], h₃], h₄], h₅], h₆]` with `h_(k+1) = D_k(blk p k)`.
2. Solvable groups. `two_mul_card_le_of_lt` (a strict inclusion of subgroups at least halves
   the order), `derivedSeries_bot_or` (`G^(i) = ⊥` or `2^i |G^(i)| ≤ |G|`),
   `D_eq_one_of_derivedSeries`; **`derivedSeries_eq_bot_of_card_lt`**: a finite solvable group
   of order `< 2^k` has `G^(k) = ⊥`; `D_eq_one_of_card_lt`; **`D_six_eq_one`**: `D_6 ≡ 1` on
   every solvable group of order `60`; **`phiOf_solvable`**: there `Φ_p ≡ 1` for all probes.
3. `A₅`. Codes: `dig_enc`, `dig_enc'`, `enc_injective`, `enc_mul`, `pos_enc`, `enc_inv`,
   `encA_injective`, `encA_comm`, `encA_D` (derived words on `A₅` are computed on codes).
   **`stage_eq`**: every stage value `D_k(blk probes k)` equals `u`; **`phi_eq`**:
   `Φ(x) = [[[[[[x, u], u], u], u], u], u]`; `u_mul_v_ne`; `encA_phi_uv`, `encA_phi_vu`;
   **`phi_ne`** (Lemma 3): `Φ(uv) ≠ Φ(vu)`; `phi_one`: `Φ(1) = 1`; **`phi_uv_ne_phi_one`**:
   `Φ(uv) ≠ Φ(1)`, so `Φ` is not constant; `phi_uv_vu`: `Φ(uv) = (1 3)(2 4)` and
   `Φ(vu) = (1 2)(3 4) = v`; `card_image_phi`: `Φ` takes exactly `7` values. Depth two:
   `phi2_eq`, **`phi2_ne`**: `Φ₂(uv) ≠ Φ₂(vu)` and `Φ₂(1) = 1`.
4. Wrapped scope functions. `prod_map_eq_one`, `prod_map_single`, `prod_map_pair`,
   `eq_of_perm_of_no_inversion` (two permutations of each other without a pair in opposite
   orders are equal), `mem_of_wrapped`; **`eq_of_wrapped`**: if `Φ(uv) ≠ Φ(vu)` and
   `Φ(g) ≠ Φ(1)`, equal wrapped functions of two lists of distinct indices force equal lists;
   **`wrapped_ne_A5`**: on `A₅` distinct lists of distinct indices have distinct wrapped
   functions of the one fixed `Φ`; `wrapped_solvable`: on the solvable twins they are all `1`.
5. Masked verification. **`Tree.eval_flag`**: the aggregated flag of any tree, with any mask
   rules, is the conjunction of the leaf flags; `Tree.eval_mask`: in an exclusive-or tree the
   output mask is the exclusive or of the leaf masks; **`accept_iff`**: the verifier accepts iff
   `p_j = y_j` at every leaf, on arbitrary predicted and public inputs; `cmp_self`: on the image
   the comparison outputs `(1, χ(y))`; **`xor_table`**: `(b, c) ↦ b XOR c` is not constant and
   not a function of `b` alone nor of `c` alone; `Tree.foldr_xor_eq_false`,
   `Tree.foldr_xor_single`, `Tree.exists_masks`; **`Tree.node_mask_not_unary`**: for a gate
   whose subtrees have disjoint nonempty sets of distinct leaves, the on-image output mask, as a
   function of the leaf masks, is not constant and not a function of either input mask alone.
6. Circuits (namespace `Circuit`). `val_of_lt`, `val_of_ge`, `supp_of_lt`, `supp_of_ge`,
   `anc_of_lt`, `anc_of_ge`, `val_congr`, `mem_supp_of_ne`, `le_of_mem_anc`, `mem_anc_self`;
   **`card_supp_le`**: for every
   finite set `S` of wires, (sources below `S`) `≤` (gates below `S`) `+ |S|`;
   **`card_le_card_anc_add_one`**: an output depending essentially on every source of `E` has
   at least `|E| - 1` gates below it; `card_anc_le`; **`card_le_gates_add_one`**: a circuit of
   `r` gates has `r ≥ |E| - 1`; **`comparator_gates`**: a circuit whose output is a fixed symbol
   exactly when two `L`-symbol vectors are equal has at least `2L - 1` gates.

Comparison with the note
- §3.1. `D_d` and `[u, v] = u v u⁻¹ v⁻¹` are as in the note (`commutator_eq` checks Mathlib's
  convention). The probes are given in leaf order; `phiOf_path` proves that this is the order
  of the side branches along the path from the first input to the root, stage by stage.
- The vanishing of `D_6` on the solvable twins is proved for every finite solvable group of
  order `< 2^k`; order `60` is `k = 6`, `60 < 64`. The step "a non-strict step before `⊥`
  contradicts solvability" is Mathlib's `Group.IsSolvable.commutator_lt_of_ne_bot`. The
  vanishing of second-derived words on solvable subgroups of `A₅` in the module `Compilation`
  (free-group words on non-generating tuples) is related; here the statement is for any group,
  any depth and any letters. `Φ(e) = e` is strengthened to `D_eq_one_of_eq_one`: a derived word
  with any letter equal to `1` is `1`.
- Lemma 3 is proved by computation, not by the note's existence argument (centreless `A₅`,
  surjective commutator map, full image of `D_d`). The note's own probe list is not
  reproduced; the probes here are those of an independent recomputation with the same `u`,
  `v` (labels as in the note's checker): at each stage the least separating letter, realised by
  least commutator pairs. With them every stage value is `u` (`stage_eq`), which the note does
  not state. The image size `7` agrees with the note (`card_image_phi`). The products are those
  of `Equiv.Perm`; the depth-six words are evaluated on codes (`encA_D`), whose operations are
  proved equal to those of `Equiv.Perm` (`enc_mul`, `enc_inv`).
- Wrapped scope functions: the note's proof (an assignment `g` on the symmetric difference of
  the supports, `u`, `v` on a reversed pair) is followed, for lists of any lengths over any
  index type; the reversed pair comes from `eq_of_perm_of_no_inversion`.
- Lemma 2: only the gate-level part is formalised. The flags are exact on arbitrary inputs
  (`accept_iff`), for any tree shape and any mix of mask rules, so in particular for the blocks
  of the note with left propagation above the block roots. The probabilistic step (on the image
  the masks of disjoint leaf sets are independent fair bits under `k`-wise uniformity) enters
  `node_mask_not_unary` through its finite consequence: all leaf mask assignments are considered,
  and every pair of child masks occurs (`exists_masks`).
- Proposition 1, comparator count: the note uses the connectivity of the ancestor subgraph
  (`≥ 2L + s - 1` edges, `≤ 2s` gate inputs); here the bound is proved by removing the largest
  gate below a set of wires (`card_supp_le`), with the same result `s ≥ 2L - 1`, also when some
  sources are constants and with free fan-out.
- Depth two: `Φ₂` separates `uv` from `vu` on `A₅` (`phi2_ne`); that it vanishes on all solvable
  groups of order `60` would need their derived length to be at most `2`, which is not proved
  here (`D_eq_one_of_derivedSeries` reduces it to that fact).

Not formalised
- The counting of predictor circuits in Proposition 1 (labelled counts, the division by `r!`,
  the probability over the suffix) and the asymptotic statements (1), (2), Theorems 4 and 5.
- The normalisation of §2, the `k`-wise uniform law and the fairness of the masks in Lemma 2,
  the block gate count `⌈m/k⌉ - 1`.
- The full image of `D_d` on `A₅`, the classification of the groups of order `60` and their
  derived lengths, the positive-word expansion of §3.2 (inverses as 59th powers) and the host
  families.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The finite checks on `A₅` are `decide` and `decide +kernel`; the depth-six words are evaluated
on natural-number codes, the agreement of the codes with `Equiv.Perm` being proved.
-/

namespace DerivedWord

open Equiv Finset
open scoped commutatorElement

/-! ## Part 1. Derived words in any group -/

section Words

variable {α β : Type*}

/-- The left half of a tuple of length `2 ^ (d + 1)`: its first `2 ^ d` entries. -/
def lft {d : ℕ} (x : Fin (2 ^ (d + 1)) → α) : Fin (2 ^ d) → α :=
  fun i => x ⟨i, by have := i.2; rw [Nat.pow_succ]; omega⟩

/-- The right half of a tuple of length `2 ^ (d + 1)`: its last `2 ^ d` entries. -/
def rgt {d : ℕ} (x : Fin (2 ^ (d + 1)) → α) : Fin (2 ^ d) → α :=
  fun i => x ⟨i + 2 ^ d, by have := i.2; rw [Nat.pow_succ]; omega⟩

/-- The complete binary bracket word of depth `d` for a binary operation `br`: the only entry
for `d = 0`, and `br` of the words of the two halves for `d + 1`. -/
def word (br : α → α → α) : (d : ℕ) → (Fin (2 ^ d) → α) → α
  | 0, x => x ⟨0, Nat.two_pow_pos 0⟩
  | d + 1, x => br (word br d (lft x)) (word br d (rgt x))

/-- A map compatible with the two operations carries bracket words to bracket words. -/
theorem word_map {br : α → α → α} {br' : β → β → β} (f : α → β)
    (hf : ∀ a b, f (br a b) = br' (f a) (f b)) :
    ∀ (d : ℕ) (x : Fin (2 ^ d) → α), f (word br d x) = word br' d (f ∘ x)
  | 0, _ => rfl
  | d + 1, x => by rw [word, word, hf, word_map f hf d, word_map f hf d]; rfl

end Words

section Group

variable {G H : Type*} [Group G] [Group H]

/-- The derived word `D_d` of the note on `2 ^ d` letters: `D_0(x) = x` and `D_(d+1)` is the
commutator `⁅u, v⁆ = u v u⁻¹ v⁻¹` of `D_d` of the two halves. -/
def D (d : ℕ) (x : Fin (2 ^ d) → G) : G := word (fun a b => ⁅a, b⁆) d x

/-- Mathlib's commutator is the note's `[u, v] = u v u⁻¹ v⁻¹`. -/
theorem commutator_eq (a b : G) : ⁅a, b⁆ = a * b * a⁻¹ * b⁻¹ := commutatorElement_def a b

/-- `D_0(x) = x`. -/
theorem D_zero (x : Fin (2 ^ 0) → G) : D 0 x = x ⟨0, Nat.two_pow_pos 0⟩ := rfl

/-- `D_(d+1)(x) = [D_d(first half), D_d(second half)]`. -/
theorem D_succ (d : ℕ) (x : Fin (2 ^ (d + 1)) → G) :
    D (d + 1) x = ⁅D d (lft x), D d (rgt x)⁆ := rfl

/-- **Derived words lie in the derived series**: `D_d(x) ∈ G^(d)` for every `x`. -/
theorem D_mem : ∀ (d : ℕ) (x : Fin (2 ^ d) → G), D d x ∈ derivedSeries G d
  | 0, _ => Subgroup.mem_top _
  | d + 1, x => by
    rw [D_succ, derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator (D_mem d _) (D_mem d _)

/-- Homomorphisms commute with derived words. -/
theorem map_D (f : G →* H) (d : ℕ) (x : Fin (2 ^ d) → G) : f (D d x) = D d (f ∘ x) :=
  word_map f (fun a b => map_commutatorElement f a b) d x

/-- **A derived word with one letter equal to `1` is `1`**, whatever the other letters. -/
theorem D_eq_one_of_eq_one :
    ∀ (d : ℕ) (x : Fin (2 ^ d) → G) (i : Fin (2 ^ d)), x i = 1 → D d x = 1
  | 0, x, i, h => by
    have hi : i = ⟨0, Nat.two_pow_pos 0⟩ := Fin.ext (by have := i.2; simp at this; omega)
    subst hi
    exact h
  | d + 1, x, i, h => by
    rw [D_succ]
    by_cases hi : (i : ℕ) < 2 ^ d
    · rw [D_eq_one_of_eq_one d (lft x) ⟨i, hi⟩ h, commutatorElement_one_left]
    · have e : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
      have h2 : (i : ℕ) - 2 ^ d < 2 ^ d := by have := i.2; omega
      refine (congrArg _ (D_eq_one_of_eq_one d (rgt x) ⟨i - 2 ^ d, h2⟩ ?_)).trans
        (commutatorElement_one_right _)
      have hx : (⟨i - 2 ^ d + 2 ^ d, by have := i.2; omega⟩ : Fin (2 ^ (d + 1))) = i :=
        Fin.ext (by simp only; omega)
      simp only [rgt, hx, h]

/-- `D_d(x) = 1` when the first letter is `1`. -/
theorem D_eq_one_of_head {d : ℕ} (x : Fin (2 ^ d) → G) (h : x ⟨0, Nat.two_pow_pos d⟩ = 1) :
    D d x = 1 :=
  D_eq_one_of_eq_one d x _ h

/-- `D_d(1, …, 1) = 1`. -/
theorem D_one (d : ℕ) : D d (fun _ => (1 : G)) = 1 :=
  D_eq_one_of_head _ rfl

/-- The unary word map of the note with probe letters `p`: `Φ_p(x) = D_6(x, p_1, …, p_63)`,
the first letter `x` and then the probes in leaf order. -/
def phiOf (p : Fin 63 → G) (x : G) : G := D 6 (Fin.cons x p)

/-- `Φ_p(1) = 1` for all probes. -/
theorem phiOf_one (p : Fin 63 → G) : phiOf p 1 = 1 :=
  D_eq_one_of_head _ rfl

/-- A nonzero index of `Fin.cons x p` reads `p` one place earlier. -/
theorem cons_apply_of_pos {α : Type*} {n : ℕ} (x : α) (p : Fin n → α) (m : ℕ) (hm : m < n + 1)
    (h0 : 0 < m) : (Fin.cons x p : Fin (n + 1) → α) ⟨m, hm⟩ = p ⟨m - 1, by omega⟩ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl

/-- `2^k ≤ 32` for `k < 6`. -/
theorem two_pow_le_32 {k : ℕ} (hk : k < 6) : 2 ^ k ≤ 32 :=
  (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 5)).trans (by norm_num)

/-- The side branch of stage `k + 1` (`k < 6`): the probes `p_(2^k), …, p_(2^(k+1) - 1)`
(numbered from `1`), i.e. the leaves `2^k + 1, …, 2^(k+1)` of `D_6(x, p)`. -/
def blk (p : Fin 63 → G) (k : ℕ) (hk : k < 6 := by decide) : Fin (2 ^ k) → G :=
  fun i => p ⟨i + (2 ^ k - 1), by have := i.2; have := two_pow_le_32 hk; omega⟩

/-- The first `2^k` leaves of a tuple of `64` leaves. -/
def pre (c : Fin 64 → G) (k : ℕ) (hk : k ≤ 6) : Fin (2 ^ k) → G :=
  fun i => c ⟨i, lt_of_lt_of_le i.2
    ((Nat.pow_le_pow_right (by norm_num) hk).trans (by norm_num))⟩

/-- One step along the path from the first leaf. -/
theorem D_pre_succ (p : Fin 63 → G) (x : G) (k : ℕ) (hk : k < 6) :
    D (k + 1) (pre (Fin.cons x p) (k + 1) hk) =
      ⁅D k (pre (Fin.cons x p) k hk.le), D k (blk p k hk)⁆ := by
  rw [D_succ]
  congr 2
  funext i
  simp only [rgt, blk, pre]
  rw [cons_apply_of_pos _ _ _ _ (by positivity)]
  congr 2
  have := Nat.one_le_two_pow (n := k)
  omega

/-- **The path form**: `Φ_p(x) = [[[[[[x, h₁], h₂], h₃], h₄], h₅], h₆]` with
`h_(k+1) = D_k(side branch k + 1)`; the probes are the side branches along the path from the
first input to the root, in order. -/
theorem phiOf_path (p : Fin 63 → G) (x : G) :
    phiOf p x = ⁅⁅⁅⁅⁅⁅x, D 0 (blk p 0)⁆, D 1 (blk p 1)⁆, D 2 (blk p 2)⁆, D 3 (blk p 3)⁆,
      D 4 (blk p 4)⁆, D 5 (blk p 5)⁆ := by
  have e : phiOf p x = D 6 (pre (Fin.cons x p) 6 le_rfl) := rfl
  rw [e, D_pre_succ p x 5 (by norm_num), D_pre_succ p x 4 (by norm_num),
    D_pre_succ p x 3 (by norm_num), D_pre_succ p x 2 (by norm_num),
    D_pre_succ p x 1 (by norm_num), D_pre_succ p x 0 (by norm_num)]
  rfl

end Group

/-! ## Part 2. Solvable groups of small order -/

section Solvable

variable {G : Type*} [Group G]

/-- A strict inclusion of subgroups of a finite group at least halves the order. -/
theorem two_mul_card_le_of_lt [Finite G] {H K : Subgroup G} (h : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le h.le
  have hlt := Subgroup.card_lt_of_lt h
  have hpos : 0 < Nat.card H := Nat.card_pos
  rcases m with _ | _ | m
  · rw [hm] at hlt; omega
  · rw [hm] at hlt; omega
  · rw [hm]; nlinarith

/-- In a finite solvable group each step of the derived series before `⊥` at least halves the
order: `G^(i) = ⊥` or `2^i |G^(i)| ≤ |G|`. -/
theorem derivedSeries_bot_or [Finite G] [Group.IsSolvable G] :
    ∀ i : ℕ, derivedSeries G i = ⊥ ∨ 2 ^ i * Nat.card (derivedSeries G i) ≤ Nat.card G
  | 0 => Or.inr (by simp)
  | i + 1 => by
    by_cases hb : derivedSeries G i = ⊥
    · left
      exact le_bot_iff.mp (hb ▸ derivedSeries_antitone G (Nat.le_succ i))
    · right
      have ih := (derivedSeries_bot_or i).resolve_left hb
      have h2 := two_mul_card_le_of_lt (Group.IsSolvable.commutator_lt_of_ne_bot hb)
      rw [← derivedSeries_succ] at h2
      calc 2 ^ (i + 1) * Nat.card (derivedSeries G (i + 1))
          = 2 ^ i * (2 * Nat.card (derivedSeries G (i + 1))) := by rw [pow_succ, mul_assoc]
        _ ≤ 2 ^ i * Nat.card (derivedSeries G i) := Nat.mul_le_mul_left _ h2
        _ ≤ Nat.card G := ih

/-- `D_d` vanishes on a group with `G^(d) = ⊥` (derived length at most `d`). -/
theorem D_eq_one_of_derivedSeries {d : ℕ} (h : derivedSeries G d = ⊥) (x : Fin (2 ^ d) → G) :
    D d x = 1 := by
  have hx := D_mem d x
  rwa [h, Subgroup.mem_bot] at hx

/-- **A finite solvable group of order `< 2^k` has `G^(k) = ⊥`.** -/
theorem derivedSeries_eq_bot_of_card_lt [Finite G] [Group.IsSolvable G] {k : ℕ}
    (hk : Nat.card G < 2 ^ k) : derivedSeries G k = ⊥ := by
  rcases derivedSeries_bot_or (G := G) k with h | h
  · exact h
  · have : 0 < Nat.card (derivedSeries G k) := Nat.card_pos
    nlinarith

/-- In a finite solvable group of order `< 2^d`, the derived word `D_d` is identically `1`. -/
theorem D_eq_one_of_card_lt [Finite G] [Group.IsSolvable G] {d : ℕ} (hd : Nat.card G < 2 ^ d)
    (x : Fin (2 ^ d) → G) : D d x = 1 :=
  D_eq_one_of_derivedSeries (derivedSeries_eq_bot_of_card_lt hd) x

/-- **In every solvable group of order `60`, `D_6` is identically `1`.** -/
theorem D_six_eq_one [Group.IsSolvable G] (hG : Nat.card G = 60) (x : Fin (2 ^ 6) → G) :
    D 6 x = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  exact D_eq_one_of_card_lt (by rw [hG]; norm_num) x

/-- **The solvable twins**: in a solvable group of order `60`, `Φ_p` is identically `1`,
whatever the probes `p`. -/
theorem phiOf_solvable [Group.IsSolvable G] (hG : Nat.card G = 60) (p : Fin 63 → G) (x : G) :
    phiOf p x = 1 :=
  D_six_eq_one hG _

end Solvable

/-! ## Part 3. The separating word on `A₅` -/

section Codes

/-- The digit of weight `5 ^ k` of `c`. -/
def dig (c k : ℕ) : ℕ := c / 5 ^ k % 5

/-- The code of a permutation of `Fin 5`: `∑ σ(i) 5^i`. -/
def enc (σ : Perm (Fin 5)) : ℕ :=
  (σ 0 : ℕ) + 5 * σ 1 + 25 * σ 2 + 125 * σ 3 + 625 * σ 4

/-- The product of codes, read digit by digit: `(σ τ)(i) = σ(τ(i))`. -/
def mulC (c e : ℕ) : ℕ :=
  dig c (dig e 0) + 5 * dig c (dig e 1) + 25 * dig c (dig e 2) + 125 * dig c (dig e 3) +
    625 * dig c (dig e 4)

/-- The position of the digit `j` in the code `c` (`4` if it is none of the first four). -/
def pos (c j : ℕ) : ℕ :=
  if dig c 0 = j then 0 else if dig c 1 = j then 1 else if dig c 2 = j then 2 else
    if dig c 3 = j then 3 else 4

/-- The inverse of a code. -/
def invC (c : ℕ) : ℕ := pos c 0 + 5 * pos c 1 + 25 * pos c 2 + 125 * pos c 3 + 625 * pos c 4

/-- The commutator of codes. -/
def commC (c e : ℕ) : ℕ := mulC (mulC (mulC c e) (invC c)) (invC e)

/-- The digits of a code are the values of the permutation. -/
theorem dig_enc (σ : Perm (Fin 5)) (i : Fin 5) : dig (enc σ) i = σ i := by
  have h0 := (σ 0).isLt; have h1 := (σ 1).isLt; have h2 := (σ 2).isLt
  have h3 := (σ 3).isLt; have h4 := (σ 4).isLt
  fin_cases i <;> simp [dig, enc] <;> omega

/-- `dig_enc` at a natural-number index. -/
theorem dig_enc' (σ : Perm (Fin 5)) (k : ℕ) (hk : k < 5) : dig (enc σ) k = σ ⟨k, hk⟩ :=
  dig_enc σ ⟨k, hk⟩

/-- The code is injective. -/
theorem enc_injective : Function.Injective enc := by
  intro σ τ h
  ext i
  have := dig_enc σ i
  rw [h, dig_enc] at this
  exact this.symm

/-- The code of a product. -/
theorem enc_mul (σ τ : Perm (Fin 5)) : enc (σ * τ) = mulC (enc σ) (enc τ) := by
  rw [mulC, dig_enc' τ 0 (by norm_num), dig_enc' τ 1 (by norm_num), dig_enc' τ 2 (by norm_num),
    dig_enc' τ 3 (by norm_num), dig_enc' τ 4 (by norm_num), dig_enc, dig_enc, dig_enc, dig_enc,
    dig_enc]
  rfl

/-- The position of `j` in the code of `σ` is `σ⁻¹(j)`. -/
theorem pos_enc (σ : Perm (Fin 5)) (j : Fin 5) : pos (enc σ) j = (σ⁻¹ j : ℕ) := by
  obtain ⟨k, rfl⟩ := σ.surjective j
  rw [show σ⁻¹ (σ k) = k from σ.symm_apply_apply k, pos, dig_enc' σ 0 (by norm_num),
    dig_enc' σ 1 (by norm_num), dig_enc' σ 2 (by norm_num), dig_enc' σ 3 (by norm_num)]
  simp only [Fin.val_inj, σ.injective.eq_iff]
  fin_cases k <;> decide

/-- The code of an inverse. -/
theorem enc_inv (σ : Perm (Fin 5)) : enc σ⁻¹ = invC (enc σ) := by
  have h : ∀ (k : ℕ) (hk : k < 5), pos (enc σ) k = (σ⁻¹ ⟨k, hk⟩ : ℕ) :=
    fun k hk => pos_enc σ ⟨k, hk⟩
  rw [invC, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num)]
  rfl

end Codes

section A5

/-- The alternating group `A₅`, with the product of `Equiv.Perm`: `(σ τ)(i) = σ(τ(i))`. -/
abbrev A5 := alternatingGroup (Fin 5)

/-- An even permutation as an element of `A₅`; its sign is checked by `decide`. -/
def mk5 (σ : Perm (Fin 5)) (h : Perm.sign σ = 1 := by decide) : A5 :=
  ⟨σ, Perm.mem_alternatingGroup.mpr h⟩

/-- The code of an element of `A₅`. -/
def encA (x : A5) : ℕ := enc x.1

/-- The code is injective on `A₅`. -/
theorem encA_injective : Function.Injective encA :=
  fun _ _ h => Subtype.ext (enc_injective h)

/-- The code of a commutator. -/
theorem encA_comm (x y : A5) : encA ⁅x, y⁆ = commC (encA x) (encA y) := by
  simp only [encA, commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, enc_mul, enc_inv,
    commC]

/-- Derived words on `A₅` are computed on codes. -/
theorem encA_D (d : ℕ) (x : Fin (2 ^ d) → A5) : encA (D d x) = word commC d (encA ∘ x) :=
  word_map encA encA_comm d x

/-! The letters: `lN` is the element of label `N`, the `N`-th even permutation of `0, …, 4` in
lexicographic order of the one-line notation (from `0`). -/

/-- Label 1: `(2 3 4)`. -/
def l1 : A5 := mk5 c[2, 3, 4]
/-- Label 2: `(2 4 3)`. -/
def l2 : A5 := mk5 c[2, 4, 3]
/-- Label 3: `(1 2)(3 4)`. -/
def l3 : A5 := mk5 (c[1, 2] * c[3, 4])
/-- Label 4: `(1 2 3)`. -/
def l4 : A5 := mk5 c[1, 2, 3]
/-- Label 6: `(1 3 2)`. -/
def l6 : A5 := mk5 c[1, 3, 2]
/-- Label 7: `(1 3 4)`. -/
def l7 : A5 := mk5 c[1, 3, 4]
/-- Label 9: `(1 4 2)`. -/
def l9 : A5 := mk5 c[1, 4, 2]
/-- Label 12: `(0 1)(3 4)`. -/
def l12 : A5 := mk5 (c[0, 1] * c[3, 4])
/-- Label 24: `(0 2 1)`. -/
def l24 : A5 := mk5 c[0, 2, 1]
/-- Label 36: `(0 3 4 2 1)`. -/
def l36 : A5 := mk5 c[0, 3, 4, 2, 1]
/-- Label 37: `(0 3 1)`. -/
def l37 : A5 := mk5 c[0, 3, 1]
/-- Label 38: `(0 3 2 4 1)`. -/
def l38 : A5 := mk5 c[0, 3, 2, 4, 1]
/-- Label 45: `(0 3 1 4 2)`. -/
def l45 : A5 := mk5 c[0, 3, 1, 4, 2]
/-- Label 48: `(0 4 3 2 1)`. -/
def l48 : A5 := mk5 c[0, 4, 3, 2, 1]
/-- Label 50: `(0 4 2 3 1)`. -/
def l50 : A5 := mk5 c[0, 4, 2, 3, 1]
/-- Label 57: `(0 4 1 3 2)`. -/
def l57 : A5 := mk5 c[0, 4, 1, 3, 2]

/-- `u = (2 3 4)` (label 1). -/
def u : A5 := l1
/-- `v = (1 2)(3 4)` (label 3). -/
def v : A5 := l3

/-- The 63 probe letters, in leaf order: the side branches of stages `1, …, 6` (lengths
`1, 2, 4, 8, 16, 32`) along the path from the first input. -/
def probes : Fin 63 → A5 :=
  ![l1, l2, l12, l1, l12, l7, l37, l2, l12, l7, l37, l1, l36, l4, l48, l1, l12, l7, l37, l1,
    l36, l4, l48, l2, l12, l1, l45, l1, l24, l2, l57, l2, l12, l7, l37, l1, l36, l4, l48, l2,
    l12, l1, l45, l1, l24, l2, l57, l1, l12, l7, l37, l2, l12, l9, l50, l2, l12, l3, l24, l1,
    l12, l6, l38]

/-- The note's `Φ(x) = D_6(x, p)` on `A₅`. -/
def Φ (x : A5) : A5 := phiOf probes x

/-- **Every stage value is `u = (2 3 4)`**: `D_k(side branch k + 1) = u` for `k < 6`. -/
theorem stage_eq (k : ℕ) (hk : k < 6) : D k (blk probes k hk) = u := by
  apply encA_injective
  rw [encA_D]
  interval_cases k <;> revert hk <;> decide +kernel

/-- **`Φ` is the sixfold commutator with `u`**: `Φ(x) = [[[[[[x, u], u], u], u], u], u]`. -/
theorem phi_eq (x : A5) : Φ x = ⁅⁅⁅⁅⁅⁅x, u⁆, u⁆, u⁆, u⁆, u⁆, u⁆ := by
  rw [Φ, phiOf_path]
  simp only [stage_eq]

/-- `u` and `v` do not commute. -/
theorem u_mul_v_ne : u * v ≠ v * u := by decide

/-- The code of `Φ(uv)` (that of `(1 3)(2 4)`). -/
theorem encA_phi_uv : encA (Φ (u * v)) = 1490 := by
  rw [Φ, phiOf, encA_D]; decide +kernel

/-- The code of `Φ(vu)` (that of `(1 2)(3 4)`). -/
theorem encA_phi_vu : encA (Φ (v * u)) = 2410 := by
  rw [Φ, phiOf, encA_D]; decide +kernel

/-- **Lemma 3**: `Φ(uv) ≠ Φ(vu)`. -/
theorem phi_ne : Φ (u * v) ≠ Φ (v * u) := by
  intro h
  have := congrArg encA h
  rw [encA_phi_uv, encA_phi_vu] at this
  exact absurd this (by decide)

/-- `Φ(1) = 1`. -/
theorem phi_one : Φ 1 = 1 := phiOf_one probes

/-- `Φ` is not constant: `Φ(uv) ≠ Φ(1)`. -/
theorem phi_uv_ne_phi_one : Φ (u * v) ≠ Φ 1 := by
  rw [phi_one]
  intro h
  have := congrArg encA h
  rw [encA_phi_uv] at this
  exact absurd this (by decide)

/-- The values: `Φ(uv) = (1 3)(2 4)` and `Φ(vu) = (1 2)(3 4) = v`. -/
theorem phi_uv_vu : Φ (u * v) = mk5 (c[1, 3] * c[2, 4]) ∧ Φ (v * u) = v := by
  constructor
  · apply encA_injective; rw [encA_phi_uv]; decide
  · apply encA_injective; rw [encA_phi_vu]; decide

/-- The image of `Φ` has seven elements. -/
theorem card_image_phi : (univ.image Φ).card = 7 := by
  have h : ∀ x : A5, encA (Φ x) =
      commC (commC (commC (commC (commC (commC (encA x) 1830) 1830) 1830) 1830) 1830) 1830 := by
    intro x
    have hu : encA u = 1830 := by decide
    rw [phi_eq]
    simp only [encA_comm, hu]
  rw [← card_image_of_injective _ encA_injective, image_image]
  simp only [Function.comp_def, h]
  decide +kernel

/-- The depth-two variant: `Φ₂(x) = D_2(x, q₁, q₂, q₃) = [[x, q₁], [q₂, q₃]]` with the probes
`(2 3 4)`, `(2 4 3)`, `(0 1)(3 4)`. -/
def Φ₂ (x : A5) : A5 := D 2 ![x, l1, l2, l12]

/-- `Φ₂(x) = [[x, (2 3 4)], [(2 4 3), (0 1)(3 4)]]`. -/
theorem phi2_eq (x : A5) : Φ₂ x = ⁅⁅x, l1⁆, ⁅l2, l12⁆⁆ := rfl

/-- **`Φ₂(uv) ≠ Φ₂(vu)`** on `A₅`, and `Φ₂(1) = 1`. -/
theorem phi2_ne : Φ₂ (u * v) ≠ Φ₂ (v * u) ∧ Φ₂ 1 = 1 := by
  refine ⟨?_, D_eq_one_of_head _ rfl⟩
  rw [phi2_eq, phi2_eq]
  decide +kernel

end A5

/-! ## Part 4. Wrapped scope functions -/

section Wrapped

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- A product over a list whose letters are all `1` is `1`. -/
theorem prod_map_eq_one {l : List ι} {z : ι → G} (h : ∀ k ∈ l, z k = 1) : (l.map z).prod = 1 :=
  List.prod_eq_one (by simpa using h)

/-- On a list of distinct indices containing `i`, a word equal to `1` off `i` has product
`z i`. -/
theorem prod_map_single {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) {z : ι → G}
    (h : ∀ k ∈ l, k ≠ i → z k = 1) : (l.map z).prod = z i := by
  induction l with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    by_cases ha : a = i
    · subst ha
      rw [prod_map_eq_one (fun k hk => h k (List.mem_cons_of_mem _ hk)
        (by rintro rfl; exact hl.1 hk)), mul_one]
    · rw [h a List.mem_cons_self ha, one_mul]
      exact ih hl.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm ha))
        (fun k hk => h k (List.mem_cons_of_mem _ hk))

/-- On a list of distinct indices in which `i` comes before `j`, a word equal to `1` off
`{i, j}` has product `z i * z j`. -/
theorem prod_map_pair {l : List ι} (hl : l.Nodup) {i j : ι} (hij : List.Sublist [i, j] l)
    {z : ι → G} (h : ∀ k ∈ l, k ≠ i → k ≠ j → z k = 1) : (l.map z).prod = z i * z j := by
  induction l with
  | nil => simp at hij
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    rcases List.sublist_cons_iff.mp hij with hs | ⟨r, hr, hs⟩
    · have hi : i ∈ t := hs.subset List.mem_cons_self
      have hj : j ∈ t := hs.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [h a List.mem_cons_self (by rintro rfl; exact hl.1 hi) (by rintro rfl; exact hl.1 hj),
        one_mul]
      exact ih hl.2 hs (fun k hk => h k (List.mem_cons_of_mem _ hk))
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hr
      have hj : j ∈ t := hs.subset List.mem_cons_self
      rw [prod_map_single hl.2 hj (fun k hk hkj => h k (List.mem_cons_of_mem _ hk)
        (by rintro rfl; exact hl.1 hk) hkj)]

/-- Two permutations of each other with no pair of letters in opposite orders are equal. -/
theorem eq_of_perm_of_no_inversion {α : Type*} :
    ∀ {s s' : List α}, s.Perm s' →
      (∀ i j, List.Sublist [i, j] s → List.Sublist [j, i] s' → False) → s = s'
  | [], s', hp, _ => (List.nil_perm.mp hp).symm
  | a :: t, [], hp, _ => absurd hp (by simp)
  | a :: t, b :: t', hp, hinv => by
    by_cases hab : a = b
    · subst hab
      rw [eq_of_perm_of_no_inversion hp.cons_inv (fun i j h₁ h₂ =>
        hinv i j (h₁.cons a) (h₂.cons a))]
    · exfalso
      have hb : b ∈ t := by
        have := hp.symm.subset List.mem_cons_self
        exact (List.mem_cons.mp this).resolve_left (Ne.symm hab)
      have ha : a ∈ t' := by
        have := hp.subset List.mem_cons_self
        exact (List.mem_cons.mp this).resolve_left hab
      exact hinv a b ((List.singleton_sublist.mpr hb).cons_cons a)
        ((List.singleton_sublist.mpr ha).cons_cons b)

/-- If the wrapped product functions agree, every index of `s` lies in `s'`. -/
theorem mem_of_wrapped {Φ : G → G} {g : G} (hg : Φ g ≠ Φ 1) {s s' : List ι} (hs : s.Nodup)
    (h : ∀ z : ι → G, Φ (s.map z).prod = Φ (s'.map z).prod) {i : ι} (hi : i ∈ s) : i ∈ s' := by
  by_contra hi'
  apply hg
  have h1 := h fun k => if k = i then g else 1
  rwa [prod_map_single hs hi (fun k _ hk => ite_eq_right hk), ite_eq_left rfl,
    prod_map_eq_one (fun k hk => ite_eq_right (by rintro rfl; exact hi' hk))] at h1

/-- **Distinct wrapped scope functions** (§3.1). Let `Φ : G → G` satisfy `Φ(uv) ≠ Φ(vu)` and
`Φ(g) ≠ Φ(1)`. For two lists `s, s'` of distinct indices, if `z ↦ Φ(∏_{i ∈ s} z_i)` and
`z ↦ Φ(∏_{i ∈ s'} z_i)` agree for every `z`, then `s = s'`. -/
theorem eq_of_wrapped {Φ : G → G} {u v g : G} (huv : Φ (u * v) ≠ Φ (v * u)) (hg : Φ g ≠ Φ 1)
    {s s' : List ι} (hs : s.Nodup) (hs' : s'.Nodup)
    (h : ∀ z : ι → G, Φ (s.map z).prod = Φ (s'.map z).prod) : s = s' := by
  have hp : s.Perm s' := (List.perm_ext_iff_of_nodup hs hs').mpr fun i =>
    ⟨mem_of_wrapped hg hs h, mem_of_wrapped hg hs' (fun z => (h z).symm)⟩
  refine eq_of_perm_of_no_inversion hp fun i j h₁ h₂ => huv ?_
  have hij : i ≠ j := by
    have := h₁.nodup hs
    simpa using this
  have hz := h fun k => if k = i then u else if k = j then v else 1
  have e1 := prod_map_pair hs h₁ (z := fun k => if k = i then u else if k = j then v else 1)
    (fun k _ hki hkj => by simp [hki, hkj])
  have e2 := prod_map_pair hs' h₂ (z := fun k => if k = i then u else if k = j then v else 1)
    (fun k _ hkj hki => by simp [hki, hkj])
  rw [e1, e2] at hz
  simpa [hij, Ne.symm hij] using hz

/-- **On `A₅` the wrapped scope functions of distinct lists of distinct indices differ.** -/
theorem wrapped_ne_A5 {s s' : List ι} (hs : s.Nodup) (hs' : s'.Nodup) (hne : s ≠ s') :
    ∃ z : ι → A5, Φ (s.map z).prod ≠ Φ (s'.map z).prod := by
  by_contra h
  exact hne (eq_of_wrapped phi_ne phi_uv_ne_phi_one hs hs' fun z => not_not.mp fun hz => h ⟨z, hz⟩)

omit [DecidableEq ι] in
/-- On a solvable group of order `60` every wrapped scope function is constant. -/
theorem wrapped_solvable [Group.IsSolvable G] (hG : Nat.card G = 60) (p : Fin 63 → G)
    (s : List ι) (z : ι → G) : phiOf p (s.map z).prod = 1 :=
  phiOf_solvable hG p _

end Wrapped

/-! ## Part 5. Masked verification (Lemma 2, finite part) -/

section Masked

/-- A packed symbol `(f, b)`: a validity flag and a mask bit (four alphabet symbols). -/
abbrev Packed := Bool × Bool

/-- The masked comparison gate `(p, y) ↦ ([p = y], χ(y))`. -/
def cmp {α : Type*} [DecidableEq α] (χ : α → Bool) (p y : α) : Packed := (decide (p = y), χ y)

/-- The mask rule of an aggregation gate: the exclusive or of the two masks (inside a block),
or the left mask (above the block roots). -/
inductive MaskOp
  | xor
  | left

/-- The mask rule as a function of the two masks. -/
def MaskOp.apply : MaskOp → Bool → Bool → Bool
  | .xor, b, c => Bool.xor b c
  | .left, b, _ => b

/-- The aggregation gate `(f, b), (g, c) ↦ (f ∧ g, ρ(b, c))`; for `ρ = xor` it is the gate
`(f, b), (g, c) ↦ (f AND g, b XOR c)` of the note. -/
def agg (ρ : MaskOp) (s t : Packed) : Packed := (s.1 && t.1, ρ.apply s.2 t.2)

/-- Binary trees of aggregation gates over leaves indexed by `ι`. -/
inductive Tree (ι : Type*)
  | leaf : ι → Tree ι
  | node : MaskOp → Tree ι → Tree ι → Tree ι

namespace Tree

variable {ι : Type*}

/-- The leaves of a tree, from left to right. -/
def leaves : Tree ι → List ι
  | leaf j => [j]
  | node _ l r => l.leaves ++ r.leaves

/-- The packed output of a tree of aggregation gates with leaf values `w`. -/
def eval (w : ι → Packed) : Tree ι → Packed
  | leaf j => w j
  | node ρ l r => agg ρ (l.eval w) (r.eval w)

/-- All gates of the tree use the exclusive or of the masks. -/
def AllXor : Tree ι → Prop
  | leaf _ => True
  | node ρ l r => ρ = .xor ∧ l.AllXor ∧ r.AllXor

/-- **The aggregated flag is the conjunction of the leaf flags**, for every tree and every
mask rule. -/
theorem eval_flag (w : ι → Packed) :
    ∀ t : Tree ι, (t.eval w).1 = true ↔ ∀ j ∈ t.leaves, (w j).1 = true
  | leaf j => by simp [eval, leaves]
  | node ρ l r => by
    simp only [eval, agg, Bool.and_eq_true, eval_flag w l, eval_flag w r, leaves,
      List.mem_append]
    constructor
    · rintro ⟨h₁, h₂⟩ j (hj | hj)
      exacts [h₁ j hj, h₂ j hj]
    · intro h
      exact ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩

/-- In an exclusive-or tree the output mask is the exclusive or of the leaf masks. -/
theorem eval_mask (w : ι → Packed) :
    ∀ t : Tree ι, t.AllXor → (t.eval w).2 = (t.leaves.map fun j => (w j).2).foldr Bool.xor false
  | leaf j, _ => by simp [eval, leaves]
  | node ρ l r, ⟨hρ, hl, hr⟩ => by
    subst hρ
    simp only [eval, agg, MaskOp.apply, eval_mask w l hl, eval_mask w r hr, leaves,
      List.map_append, List.foldr_append]
    generalize (r.leaves.map fun j => (w j).2).foldr Bool.xor false = c
    induction (l.leaves.map fun j => (w j).2) with
    | nil => simp
    | cons b L ih => simp [ih]

end Tree

/-- **Masked verification accepts iff all comparisons hold**, on arbitrary predicted and public
symbols, for every tree of aggregation gates and every mask map `χ`. -/
theorem accept_iff {α ι : Type*} [DecidableEq α] (χ : α → Bool) (p y : ι → α) (t : Tree ι) :
    (t.eval fun j => cmp χ (p j) (y j)).1 = true ↔ ∀ j ∈ t.leaves, p j = y j := by
  simp [Tree.eval_flag, cmp]

/-- On the image (`p = y`) the comparison gate outputs the flag `1` and the mask `χ(y)`. -/
theorem cmp_self {α : Type*} [DecidableEq α] (χ : α → Bool) (y : α) : cmp χ y y = (true, χ y) := by
  simp [cmp]

/-- **The on-image mask table `(b, c) ↦ b XOR c`** is not constant, not a function of `b`
alone and not a function of `c` alone. -/
theorem xor_table :
    (¬ ∃ k : Bool, ∀ b c : Bool, Bool.xor b c = k) ∧
      (¬ ∃ f : Bool → Bool, ∀ b c : Bool, Bool.xor b c = f b) ∧
      (¬ ∃ f : Bool → Bool, ∀ b c : Bool, Bool.xor b c = f c) := by
  decide

namespace Tree

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- The exclusive or of bits that are all `0` is `0`. -/
theorem foldr_xor_eq_false {L : List ι} {m : ι → Bool} (h : ∀ k ∈ L, m k = false) :
    (L.map m).foldr Bool.xor false = false := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp [h a List.mem_cons_self, ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

/-- On distinct leaves, the exclusive or of bits that are `0` off `i` is the bit at `i`. -/
theorem foldr_xor_single {L : List ι} (hL : L.Nodup) {i : ι} (hi : i ∈ L) {m : ι → Bool}
    (h : ∀ k ∈ L, k ≠ i → m k = false) : (L.map m).foldr Bool.xor false = m i := by
  induction L with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.foldr_cons]
    by_cases ha : a = i
    · subst ha
      rw [foldr_xor_eq_false fun k hk => h k (List.mem_cons_of_mem _ hk)
        (by rintro rfl; exact hL.1 hk)]
      simp
    · rw [h a List.mem_cons_self ha, ih hL.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm ha))
        (fun k hk => h k (List.mem_cons_of_mem _ hk))]
      simp

/-- Two disjoint nonempty sets of distinct leaves: their masks take every pair of values
`(b, c)` for a suitable assignment of the leaf masks. -/
theorem exists_masks (l r : Tree ι) (hnd : (l.leaves ++ r.leaves).Nodup) (hl0 : l.leaves ≠ [])
    (hr0 : r.leaves ≠ []) (b c : Bool) :
    ∃ m : ι → Bool, (l.leaves.map m).foldr Bool.xor false = b ∧
      (r.leaves.map m).foldr Bool.xor false = c := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hl0
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hr0
  rw [List.nodup_append] at hnd
  have hij : i ≠ j := hnd.2.2 i hi j hj
  refine ⟨fun k => if k = i then b else if k = j then c else false, ?_, ?_⟩
  · rw [foldr_xor_single hnd.1 hi fun k hk hki => by
      simp [hki, show k ≠ j from hnd.2.2 k hk j hj]]
    simp
  · rw [foldr_xor_single hnd.2.1 hj fun k hk hkj => by
      simp [hkj, show k ≠ i from fun e => hnd.2.2 i hi k hk e.symm]]
    simp [Ne.symm hij]

/-- **The on-image mask of an inner exclusive-or gate is not unary.** On the image every leaf
flag is `1` and the leaf masks are `m j = χ(y_j)`. For a gate whose two subtrees have disjoint
nonempty sets of distinct leaves, the output mask, as a function of the leaf masks, is not
constant and is not a function of the left input mask alone nor of the right input mask alone. -/
theorem node_mask_not_unary (l r : Tree ι) (hl : l.AllXor) (hr : r.AllXor)
    (hnd : (l.leaves ++ r.leaves).Nodup) (hl0 : l.leaves ≠ []) (hr0 : r.leaves ≠ []) :
    let M : Tree ι → (ι → Bool) → Bool := fun t m => (t.eval fun j => (true, m j)).2
    (¬ ∃ k : Bool, ∀ m, M (.node .xor l r) m = k) ∧
      (¬ ∃ f : Bool → Bool, ∀ m, M (.node .xor l r) m = f (M l m)) ∧
      (¬ ∃ f : Bool → Bool, ∀ m, M (.node .xor l r) m = f (M r m)) := by
  intro M
  have hM : ∀ m, M (.node .xor l r) m = Bool.xor (M l m) (M r m) := fun _ => rfl
  have hsurj : ∀ b c : Bool, ∃ m, M l m = b ∧ M r m = c := by
    intro b c
    obtain ⟨m, hb, hc⟩ := exists_masks l r hnd hl0 hr0 b c
    refine ⟨m, ?_, ?_⟩
    · simp only [M, eval_mask _ l hl]; exact hb
    · simp only [M, eval_mask _ r hr]; exact hc
  obtain ⟨t1, t2, t3⟩ := xor_table
  refine ⟨fun ⟨k, hk⟩ => t1 ⟨k, fun b c => ?_⟩, fun ⟨f, hf⟩ => t2 ⟨f, fun b c => ?_⟩,
    fun ⟨f, hf⟩ => t3 ⟨f, fun b c => ?_⟩⟩ <;>
  · obtain ⟨m, hb, hc⟩ := hsurj b c
    subst hb hc
    rw [← hM]
    first | exact hk m | exact hf m

end Tree

end Masked

/-! ## Part 6. Fan-in-two circuits -/

/-- A circuit of binary gates over the alphabet `α` with `N` sources. Wire `w < N` is the source
`w`; wire `N + j` is gate `j`, which applies `op j` to the wires `pl j` and `pr j`, both earlier
than `N + j`. Sources may carry inputs or constants; fan-out is unrestricted. -/
structure Circuit (α : Type*) (N : ℕ) where
  /-- The function of gate `j`. -/
  op : ℕ → α → α → α
  /-- The left predecessor of gate `j`. -/
  pl : ℕ → ℕ
  /-- The right predecessor of gate `j`. -/
  pr : ℕ → ℕ
  pl_lt : ∀ j, pl j < N + j
  pr_lt : ∀ j, pr j < N + j

namespace Circuit

variable {α : Type*} {N : ℕ} (C : Circuit α N)

/-- The value of wire `w` on the source values `x`. -/
def val (x : ℕ → α) (w : ℕ) : α :=
  if _ : w < N then x w else C.op (w - N) (val x (C.pl (w - N))) (val x (C.pr (w - N)))
termination_by w
decreasing_by
  all_goals have := C.pl_lt (w - N); have := C.pr_lt (w - N); omega

/-- The sources below wire `w`. -/
def supp (w : ℕ) : Finset ℕ :=
  if _ : w < N then {w} else supp (C.pl (w - N)) ∪ supp (C.pr (w - N))
termination_by w
decreasing_by
  all_goals have := C.pl_lt (w - N); have := C.pr_lt (w - N); omega

/-- The gates below wire `w`, `w` itself included (as wire numbers). -/
def anc (w : ℕ) : Finset ℕ :=
  if _ : w < N then ∅ else insert w (anc (C.pl (w - N)) ∪ anc (C.pr (w - N)))
termination_by w
decreasing_by
  all_goals have := C.pl_lt (w - N); have := C.pr_lt (w - N); omega

/-- The value of a source. -/
theorem val_of_lt (x : ℕ → α) {w : ℕ} (hw : w < N) : C.val x w = x w := by
  rw [val, dite_eq_left hw]

/-- The value of a gate. -/
theorem val_of_ge (x : ℕ → α) {w : ℕ} (hw : N ≤ w) :
    C.val x w = C.op (w - N) (C.val x (C.pl (w - N))) (C.val x (C.pr (w - N))) := by
  rw [val, dite_eq_right (by omega)]

/-- Below a source lies only itself. -/
theorem supp_of_lt {w : ℕ} (hw : w < N) : C.supp w = {w} := by
  rw [supp, dite_eq_left hw]

/-- The sources below a gate are those below its two inputs. -/
theorem supp_of_ge {w : ℕ} (hw : N ≤ w) :
    C.supp w = C.supp (C.pl (w - N)) ∪ C.supp (C.pr (w - N)) := by
  rw [supp, dite_eq_right (by omega)]

/-- No gate lies below a source. -/
theorem anc_of_lt {w : ℕ} (hw : w < N) : C.anc w = ∅ := by
  rw [anc, dite_eq_left hw]

/-- The gates below a gate: itself and those below its two inputs. -/
theorem anc_of_ge {w : ℕ} (hw : N ≤ w) :
    C.anc w = insert w (C.anc (C.pl (w - N)) ∪ C.anc (C.pr (w - N))) := by
  rw [anc, dite_eq_right (by omega)]

/-- The value of a wire depends only on the sources below it. -/
theorem val_congr {x y : ℕ → α} :
    ∀ w, (∀ i ∈ C.supp w, x i = y i) → C.val x w = C.val y w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro h
    by_cases hw : w < N
    · rw [C.val_of_lt x hw, C.val_of_lt y hw]
      exact h w (by rw [C.supp_of_lt hw]; exact Finset.mem_singleton_self w)
    · have hw' : N ≤ w := by omega
      rw [C.supp_of_ge hw'] at h
      have h1 := C.pl_lt (w - N); have h2 := C.pr_lt (w - N)
      rw [C.val_of_ge x hw', C.val_of_ge y hw',
        ih _ (by omega) (fun i hi => h i (Finset.mem_union_left _ hi)),
        ih _ (by omega) (fun i hi => h i (Finset.mem_union_right _ hi))]

/-- A source on which wire `w` depends essentially lies below `w`. -/
theorem mem_supp_of_ne {x : ℕ → α} {i w : ℕ} {a : α}
    (h : C.val x w ≠ C.val (Function.update x i a) w) : i ∈ C.supp w := by
  by_contra hi
  refine h (C.val_congr w fun k hk => ?_)
  rw [Function.update_of_ne (by rintro rfl; exact hi hk)]

/-- Gates below `w` are gate wires at most `w`. -/
theorem le_of_mem_anc : ∀ w, ∀ v ∈ C.anc w, N ≤ v ∧ v ≤ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro v hv
    by_cases hw : w < N
    · rw [C.anc_of_lt hw] at hv
      simp at hv
    · rw [C.anc_of_ge (by omega)] at hv
      have h1 := C.pl_lt (w - N); have h2 := C.pr_lt (w - N)
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨by omega, le_rfl⟩
      rcases Finset.mem_union.mp hv with hv | hv
      · have := ih _ (by omega) v hv; omega
      · have := ih _ (by omega) v hv; omega

/-- A gate wire is below itself. -/
theorem mem_anc_self {w : ℕ} (hw : N ≤ w) : w ∈ C.anc w := by
  rw [C.anc_of_ge hw]
  exact Finset.mem_insert_self _ _

/-- **The counting lemma**: for every finite set `S` of wires, the number of sources below `S`
is at most the number of gates below `S` plus `|S|`. -/
theorem card_supp_le (S : Finset ℕ) :
    (S.biUnion C.supp).card ≤ (S.biUnion C.anc).card + S.card := by
  induction hn : (S.biUnion C.anc).card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases (S.biUnion C.anc).eq_empty_or_nonempty with he | hne
    · -- only sources
      have hsrc : ∀ w ∈ S, w < N := by
        intro w hw
        by_contra hw'
        have : w ∈ S.biUnion C.anc := Finset.mem_biUnion.mpr ⟨w, hw, C.mem_anc_self (by omega)⟩
        rw [he] at this
        simp at this
      have hsub : S.biUnion C.supp ⊆ S := by
        intro i hi
        obtain ⟨w, hw, hi⟩ := Finset.mem_biUnion.mp hi
        rw [C.supp_of_lt (hsrc w hw), Finset.mem_singleton] at hi
        exact hi ▸ hw
      exact (Finset.card_le_card hsub).trans (Nat.le_add_left _ _)
    · set g := (S.biUnion C.anc).max' hne with hg
      have hgmem : g ∈ S.biUnion C.anc := Finset.max'_mem _ hne
      obtain ⟨w, hwS, hgw⟩ := Finset.mem_biUnion.mp hgmem
      have hNg := (C.le_of_mem_anc w g hgw)
      have hwmem : w ∈ S.biUnion C.anc :=
        Finset.mem_biUnion.mpr ⟨w, hwS, C.mem_anc_self (by omega)⟩
      have hwg : w ≤ g := Finset.le_max' _ _ hwmem
      have hgS : g ∈ S := by rwa [show g = w by omega]
      have hNg' : N ≤ g := hNg.1
      have hl := C.pl_lt (g - N)
      have hr := C.pr_lt (g - N)
      set S' := insert (C.pl (g - N)) (insert (C.pr (g - N)) (S.erase g)) with hS'
      -- every gate below `S'` is below `S` and differs from `g`
      have hanc : S'.biUnion C.anc ⊆ (S.biUnion C.anc).erase g := by
        intro v hv
        obtain ⟨w', hw', hv⟩ := Finset.mem_biUnion.mp hv
        have hvw' := C.le_of_mem_anc w' v hv
        rw [Finset.mem_erase]
        rcases Finset.mem_insert.mp hw' with rfl | hw'
        · refine ⟨by omega, Finset.mem_biUnion.mpr ⟨g, hgS, ?_⟩⟩
          rw [C.anc_of_ge hNg']
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)
        rcases Finset.mem_insert.mp hw' with rfl | hw'
        · refine ⟨by omega, Finset.mem_biUnion.mpr ⟨g, hgS, ?_⟩⟩
          rw [C.anc_of_ge hNg']
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)
        · obtain ⟨hw'g, hw'S⟩ := Finset.mem_erase.mp hw'
          have hw'mem : w' ∈ S.biUnion C.anc :=
            Finset.mem_biUnion.mpr ⟨w', hw'S, C.mem_anc_self (hvw'.1.trans hvw'.2)⟩
          have := Finset.le_max' _ _ hw'mem
          exact ⟨by omega, Finset.mem_biUnion.mpr ⟨w', hw'S, hv⟩⟩
      have hsupp : S.biUnion C.supp ⊆ S'.biUnion C.supp := by
        intro i hi
        obtain ⟨w', hw', hi⟩ := Finset.mem_biUnion.mp hi
        by_cases hw'g : w' = g
        · subst hw'g
          rw [C.supp_of_ge hNg'] at hi
          rcases Finset.mem_union.mp hi with hi | hi
          · exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_insert_self _ _, hi⟩
          · exact Finset.mem_biUnion.mpr
              ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hi⟩
        · exact Finset.mem_biUnion.mpr ⟨w', Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw'g, hw'⟩)), hi⟩
      have hcardS' : S'.card ≤ S.card + 1 := by
        rw [hS']
        have h1 := Finset.card_insert_le (C.pl (g - N)) (insert (C.pr (g - N)) (S.erase g))
        have h2 := Finset.card_insert_le (C.pr (g - N)) (S.erase g)
        have h3 := Finset.card_erase_of_mem hgS
        have h4 := Finset.card_pos.mpr ⟨g, hgS⟩
        omega
      have hcardA : (S'.biUnion C.anc).card + 1 ≤ n := by
        have h1 := Finset.card_le_card hanc
        have h2 := Finset.card_erase_of_mem hgmem
        have h3 := Finset.card_pos.mpr ⟨g, hgmem⟩
        omega
      have := ih _ (by omega) S' rfl
      have h5 := Finset.card_le_card hsupp
      omega

/-- **Fan-in two lower bound**: if the wire `o` depends essentially on every source in `E`,
then `|E| ≤ (number of gates below o) + 1`. -/
theorem card_le_card_anc_add_one {o : ℕ} (E : Finset ℕ)
    (hE : ∀ i ∈ E, ∃ (x : ℕ → α) (a : α), C.val x o ≠ C.val (Function.update x i a) o) :
    E.card ≤ (C.anc o).card + 1 := by
  have hsub : E ⊆ C.supp o := by
    intro i hi
    obtain ⟨x, a, h⟩ := hE i hi
    exact C.mem_supp_of_ne h
  have := C.card_supp_le {o}
  simp only [Finset.singleton_biUnion, Finset.card_singleton] at this
  exact (Finset.card_le_card hsub).trans this

/-- There are at most `r` gates below an output among the first `r` gates. -/
theorem card_anc_le {o r : ℕ} (ho : o < N + r) : (C.anc o).card ≤ r := by
  have hsub : C.anc o ⊆ Finset.Ico N (N + r) := by
    intro v hv
    have := C.le_of_mem_anc o v hv
    rw [Finset.mem_Ico]
    omega
  simpa using Finset.card_le_card hsub

/-- **A circuit of `r` gates whose output depends essentially on `|E|` sources has
`r ≥ |E| - 1`.** -/
theorem card_le_gates_add_one {o r : ℕ} (ho : o < N + r) (E : Finset ℕ)
    (hE : ∀ i ∈ E, ∃ (x : ℕ → α) (a : α), C.val x o ≠ C.val (Function.update x i a) o) :
    E.card ≤ r + 1 :=
  (C.card_le_card_anc_add_one E hE).trans (Nat.add_le_add_right (C.card_anc_le ho) 1)

/-- **The comparator count** of Proposition 1: a circuit whose output equals a fixed symbol
`yes` exactly when `x_i = x_(L+i)` for all `i < L` (sources `0, …, 2L - 1`, the further sources
holding fixed constants `κ`) has `r ≥ 2L - 1` gates, for an alphabet with two distinct letters. -/
theorem comparator_gates {o r L : ℕ} (ho : o < N + r) {yes : α} (κ : ℕ → α) {a b : α}
    (hab : a ≠ b)
    (hC : ∀ x : ℕ → α, (∀ k, 2 * L ≤ k → x k = κ k) →
      (C.val x o = yes ↔ ∀ i < L, x i = x (L + i))) :
    2 * L ≤ r + 1 := by
  have := C.card_le_gates_add_one ho (Finset.range (2 * L)) ?_
  · simpa using this
  intro i hi
  rw [Finset.mem_range] at hi
  let x : ℕ → α := fun k => if k < 2 * L then a else κ k
  have hx : ∀ k, 2 * L ≤ k → x k = κ k := fun k hk => ite_eq_right (by omega)
  have hx' : ∀ k, 2 * L ≤ k → Function.update x i b k = κ k := fun k hk => by
    rw [Function.update_of_ne (by omega)]; exact hx k hk
  refine ⟨x, b, fun h => ?_⟩
  have h1 : C.val x o = yes :=
    (hC x hx).mpr fun j hj => by simp only [x, ite_eq_left (show j < 2 * L by omega),
      ite_eq_left (show L + j < 2 * L by omega)]
  have h2 := (hC _ hx').mp (h ▸ h1)
  by_cases hiL : i < L
  · have := h2 i hiL
    rw [Function.update_self, Function.update_of_ne (by omega)] at this
    simp only [x, ite_eq_left (show L + i < 2 * L by omega)] at this
    exact hab this.symm
  · have := h2 (i - L) (by omega)
    rw [show L + (i - L) = i by omega, Function.update_self,
      Function.update_of_ne (by omega)] at this
    simp only [x, ite_eq_left (show i - L < 2 * L by omega)] at this
    exact hab this

end Circuit

end DerivedWord

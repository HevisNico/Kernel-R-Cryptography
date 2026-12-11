import RepairBound
import Mathlib.InformationTheory.Hamming

/-! # Ball decoder: closure, peeling and exact decoding in a Hamming ball

Formalises the deterministic part of the note on exact decoding in Hamming balls of linear
radius, for the host map `F_H = hostMap W` (`HostMap.lean`). The note's result: on a random host
with `n` variables of degree `4` and `m = 4n/3` ordered lines of three positions, with
probability `1 - o(1)`, for every centre `y₀` some `K` reference seeds, `K` independent of `n`,
let one circuit return the whole fibre `F_H⁻¹(y)` of every `y` within `δ n` of `y₀`
(Theorem 1). Consequences follow for the bit of the erased root (Corollaries 2 and 3) and for
lists of approximate seeds (Proposition 4 and §6). Two properties of the random host enter the
proof: the expansion (1) of small sets of variables (§2) and the bound on separated seeds whose
images share an output ball (§3). Both come from probabilistic counts, which stay on paper; here
they are hypotheses (`NbhdExp`, `OneTouchExp`, `SepBound`), and what follows from them is
proved.

Setting. `G` is a group with decidable equality and `W : Fin m → Fin 3 → Fin n` are the scopes
of a host, with positions `0, 1, 2`. Distances are Hamming distances (`hammingDist`), `d_V` on
`G^n` and `d_E` on `G^m`. For `S : Finset (Fin n)`, `nbhd W S` is `N(S)`, the lines with a
position in `S`, and `bdry1 W S` is `∂₁S`, the lines with exactly one position in `S`.
`posDeg W v` counts the positions filled by `v`, `DegLE W 4` says that it is at most `4` for
every `v`, and `RepairBound.incident W v` is the set of lines through `v`. On the host:
`OneTouchExp W κ` (`|∂₁U| > |U|` for `1 ≤ |U| ≤ κ`) and `NbhdExp W κ` (`4 |N(U)| > 11 |U|` for
`1 ≤ |U| ≤ κ`, the note's `a = 11/4`). For a reference `w` and a target `y`, `marks W w y` is
the set `D = {c | F_H(w)_c ≠ y_c}` of marked lines, and `diffSet z w = {i | z i ≠ w i}`. A set
`T` of variables is closed for `D` (`MarkClosed W D T`) if every variable lying in at least two
lines of `D ∪ N(T)` belongs to `T`. `Reach W D T` says that `T` is reached from `∅` by adding,
one at a time, a variable lying in at least two lines of `D ∪ N(T)`; `markClosure W D` is the
least closed set, where every complete run ends. `decodeSet W w y`, the output of the decoder
from `w`, is the set of the `z` with `F_H(z) = y` and `z = w` off `markClosure W (marks W w y)`.
`Separated κ R`: distinct elements of `R` differ on more than `κ` variables. `Covers κ R A`:
every element of `A` is within `κ` of an element of `R`. `seeds W y₀ ρ` is
`{z | d_E(F_H(z), y₀) ≤ ρ}`, and `SepBound W G κ ρ K` is the bound of §3: a separated family
whose images all lie in one output ball of radius `ρ` has at most `K` elements. For the erased
root `j`, `TwoWorlds.extRoot`, `TwoWorlds.visible`, the promise `Π = UniqueBit.uniquePromise`
and `UniqueBit.completion` are those of `UniqueBit.lean`.

Positions. As in `RepairBound.lean`, "meets `S` exactly once" is read on positions; with
injective scopes, positions and variables agree (`posDeg_eq_card_incident`).

Main results
1. Neighbourhoods (§2). `two_mul_card_nbhd_le_sum` : `2 |N(S)| ≤ |∂₁S| + ∑_{v ∈ S} posDeg v`;
   **`two_mul_card_nbhd_le`** : `|∂₁S| ≥ 2 |N(S)| - 4 |S|` when every variable of `S` fills at
   most `4` positions; `two_mul_card_nbhd_le_of_injective` : the same for injective scopes and
   at most `4` lines per variable. `NbhdExp.oneTouchExp` : with `DegLE W 4`, neighbourhood
   expansion gives one-touch expansion (`2 |∂₁U| > 3 |U|`).
2. Closure (§4). **`diffSet_subset_of_markClosed`** (containment) : under `OneTouchExp W κ`, if
   `F_H(z) = y`, `D` contains every line where `F_H(w) ≠ y`, and `d_V(z, w) ≤ κ`, then every
   closed `T` contains `diffSet z w`; `eq_off_of_markClosed` : `z = w` off `T`. Runs:
   `Reach.subset` (a run stays inside every closed set), `exists_reach_markClosed`,
   `markClosure_closed`, **`markClosure_subset`** (the closure is the least closed set),
   `Reach.eq_markClosure`, `MarkClosed.inter`. Size: `Reach.card_union_nbhd_le`
   (`|D ∪ N(T)| ≤ |D| + 2 |T|` along a run); **`card_markClosure_lt`** : with `DegLE W 4`,
   `NbhdExp W κ` and `4 |D| ≤ 3 κ`, the closure is empty or `3 |T| < 4 |D|`;
   `card_markClosure_le` : `|T| ≤ κ`; `markClosure_empty`.
3. Peeling (§4). `eq_at_of_oneTouch` : the peeling step (the target product of a line forces
   its missing letter). `PeelExp W T` (every nonempty `U ⊆ T` meets some line exactly once)
   follows from one-touch expansion when `|T| ≤ κ` (`OneTouchExp.peelExp`).
   **`eq_of_peelExp`** : under `PeelExp W T`, if `z` and `z'` agree off `T` and
   `F_H(z) = F_H(z')`, then `z = z'`; `witness_unique` : one reference yields at most one
   witness.
4. Fibres and the decoder (§§3, 4). **`lt_hammingDist_of_hostMap_eq`** : under
   `OneTouchExp W κ`, two distinct elements of one fibre differ on more than `κ` variables;
   `card_le_of_hostMap_eq`, **`card_fibre_le`** : under `SepBound W G κ ρ K` as well, every
   fibre has at most `K` elements. `exists_separated_covers` : every finite set contains a
   separated family that covers it (greedy choice of a maximal one). `mem_decodeSet` : every
   preimage within `κ` of the reference is an output; `decodeSet_subsingleton` : at most one
   output when `4 d_E(F_H(w), y) ≤ 3 κ`; `fibre_eq_iUnion` : the fibre is the union of the
   outputs over a covering family; **`exists_ref_of_hostMap_eq`** (list-decoding form) : every
   preimage agrees with some reference off its closure, and is the only preimage that does;
   **`ballDecoder`** (Theorem 1, deterministic part) : for every centre, at most `K` references
   whose outputs make up the fibre of every word of the ball, with at most one output each.
5. Threshold averaging (Corollary 3). `Splits t a b` : exactly one of `a`, `b` is `≤ t`;
   `card_splits_le` : at most `c` thresholds split `a` and `b` when `|a - b| ≤ c`;
   **`sum_flipMass_le`** : `∑_{t < T} ν(flip_t) ≤ c · ν(P)`; **`exists_flipMass_le`** : some
   `t < T` has `ν(flip_t) ≤ c / T`; `hammingDist_anchor_close` : a pair at distance `≤ c` has
   distances to an anchor within `c`. `thresholdRule d dec t` answers `dec` within distance `t`
   of the anchor and `false` beyond; `thresholdRule_anchor_one`, `thresholdRule_anchor_zero`,
   `splits_of_thresholdRule_ne` (a flip needs a split); **`exists_threshold`** : for a decoder
   exact on the promised inputs of the ball of radius `R` and `0 < T ≤ R + 1`, some `t < T`
   gives a rule correct at both anchors whose flip probability is at most `c / T`.
6. The erased letter (Corollary 2, Proposition 4). `hammingDist_extRoot_le` :
   `d_E((u, g), (u₀, g₀)) ≤ d(u, u₀) + 1`; **`exists_decodeSet_iff`** (Corollary 2) : for
   `u ∈ Π` with `d(u, u₀) + 1 ≤ ρ`, the letters with an output are exactly the completion.
   `hammingDist_hostMap_le` : `d_E(F_H(w), F_H(z)) ≤ 4 d_V(w, z)`. `Trial W j τ u w g` : the
   gate `d_E(F_H(w), (u, g)) ≤ 4 τ` and an output of the decoder from `w`;
   **`trial_of_near`** : a seed within `τ ≤ κ` of a witness of `(u, g)` gives a successful
   trial; `Trial.subsingleton` : one output when `16 τ ≤ 3 κ`; **`Trial.eq_completion`** : on
   `Π`, every successful letter is the completion; `exists_trial_iff`,
   **`exists_trial_bit_iff`** : with one good seed in the list, the successful letters are
   exactly the completion, and the bit is read off them.
7. Lists through a summary (§6). `ball c τ`; `card_ball` : the size does not depend on the
   centre; `card_le_of_list_cover`; `injOn_witness` : a witness determines its visible outputs;
   **`card_visible_le`** : if every visible tuple of `P` has a witness within `τ` of a seed of
   its list, of length at most `L` and computed from a summary with at most `2^r` values, then
   `|P| ≤ 2^r · L · |Ball(τ)|`.

Comparison with the note
- (1) is split: `|∂₁S| ≥ 2 |N(S)| - 4 |S|` is proved, from position degree at most `4` ("at
  most" suffices), and `|N(S)| > a |S|` is the hypothesis `NbhdExp`, with `a = 11/4` written
  `4 |N(S)| > 11 |S|`. The `κ` here is `κ₀ n` there.
- The closure is the least closed set, where every complete run ends. The note's bound
  `|T| < d/(a - 2)` for `T ≠ ∅` is `3 |T| < 4 d`, and the condition that a run never leaves the
  range of the expansion is `4 d ≤ 3 κ`. Containment holds for every closed set, whatever its
  size; the size matters only for the uniqueness of the output.
- Reconstruction is stated as uniqueness. `decodeSet W w y` is the set of the preimages of `y`
  that agree with `w` off the closure; peeling uniqueness (`eq_of_peelExp`) says that it has at
  most one element, the one the peeling computes (`eq_at_of_oneTouch` is its step). Peeling
  needs only that every nonempty `U ⊆ T` meets some line exactly once (`PeelExp`).
- In Theorem 1 the separation threshold and the covering radius are `κ'` (`ρ n` there, with a
  strict covering radius) and the ball radius is `ρ` (`δ n` there), under `κ' ≤ κ` and
  `8 ρ ≤ 3 κ` (the note asks `2 δ/(a - 2) < κ₀/2`, i.e. `16 δ < 3 κ₀`). The references are
  chosen once for the whole ball, and `|R| ≤ K` comes from `SepBound`.
- Corollary 3 is stated for functions, not circuits: the exact decoder on the ball is a
  hypothesis, the thresholds are `t < T ≤ R + 1` (`T = ⌊δ n⌋` and `R = ⌊δ n⌋ - 1` there, with
  `c = 6`), and the distance `d` to the anchor of bit `true` is any function with `d x₁ = 0`;
  `hammingDist_anchor_close` derives the hypothesis on `d` from the visible distance of a pair.
- Proposition 4 needs `τ ≤ κ` for the good trial to succeed and `16 τ ≤ 3 κ` for one output per
  trial (the note takes `τ < min(κ₀/4, (a - 2) κ₀/8)`).
- The count of §6 holds for any finite set of visible tuples; the note applies it to at least
  `γ q^n / K` promised tuples and takes logarithms, which is not done here.

Not formalised
- The random-host counts: the union bound behind (1) (§2), the simplicity conditioning of the
  random model (§1), the first moment over types, the entropy bound (2) and the hidden
  separation that give `SepBound` with `K` independent of `n` (§3).
- Every statement on circuits or running time: the size of the decoder circuit, the
  polynomial-time peeling and closure, the search for references, the minimax and Chernoff
  argument of §5 with its path hypothesis, the size of the threshold circuits.
- The ball volume `V_q(n, t)` and its entropy estimate, the obstruction to fixed lists (§6), and
  the logarithmic form of the summary bound.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
`NbhdExp`, `OneTouchExp`, `PeelExp`, `SepBound` and `DegLE` are hypotheses (definitions of
propositions, never postulated).
-/

namespace BallDecoder

open Finset HostMap TwoWorlds UniqueBit RepairBound

/-! ## Part A. Neighbourhoods and the one-touch boundary -/

section Nbhd

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- The number of positions of line `c` that lie in `S`. -/
def touches (W : Fin m → Fin 3 → Fin n) (S : Finset (Fin n)) (c : Fin m) : ℕ :=
  #(univ.filter fun r => W c r ∈ S)

/-- The neighbourhood `N(S)`: the lines with at least one position in `S`. -/
def nbhd (W : Fin m → Fin 3 → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun c => ∃ r, W c r ∈ S

/-- The one-touch boundary `∂₁S`: the lines with exactly one position in `S`. -/
def bdry1 (W : Fin m → Fin 3 → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun c => touches W S c = 1

/-- The position degree of `v`: the number of positions `(c, r)` filled by `v`. -/
def posDeg (W : Fin m → Fin 3 → Fin n) (v : Fin n) : ℕ :=
  #(univ.filter fun p : Fin m × Fin 3 => W p.1 p.2 = v)

theorem mem_nbhd {S : Finset (Fin n)} {c : Fin m} : c ∈ nbhd W S ↔ ∃ r, W c r ∈ S := by
  simp [nbhd]

theorem touches_pos_iff {S : Finset (Fin n)} {c : Fin m} :
    0 < touches W S c ↔ ∃ r, W c r ∈ S := by
  simp [touches, card_pos, filter_nonempty_iff]

theorem touches_eq_one_iff {S : Finset (Fin n)} {c : Fin m} :
    touches W S c = 1 ↔ ∃! r, W c r ∈ S := by
  rw [touches, card_eq_one]
  constructor
  · rintro ⟨r, hr⟩
    have hmem : ∀ s, W c s ∈ S ↔ s = r := fun s => by
      rw [← mem_singleton, ← hr, mem_filter]
      simp
    exact ⟨r, (hmem r).2 rfl, fun s hs => (hmem s).1 hs⟩
  · rintro ⟨r, hr, hu⟩
    refine ⟨r, ?_⟩
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hu s, fun h => h ▸ hr⟩

theorem mem_bdry1 {S : Finset (Fin n)} {c : Fin m} : c ∈ bdry1 W S ↔ ∃! r, W c r ∈ S := by
  rw [bdry1, mem_filter, touches_eq_one_iff]
  simp

theorem bdry1_subset_nbhd (S : Finset (Fin n)) : bdry1 W S ⊆ nbhd W S := by
  intro c hc
  obtain ⟨r, hr, -⟩ := mem_bdry1.1 hc
  exact mem_nbhd.2 ⟨r, hr⟩

theorem nbhd_mono {S S' : Finset (Fin n)} (h : S ⊆ S') : nbhd W S ⊆ nbhd W S' := by
  intro c hc
  obtain ⟨r, hr⟩ := mem_nbhd.1 hc
  exact mem_nbhd.2 ⟨r, h hr⟩

@[simp] theorem nbhd_empty : nbhd W (∅ : Finset (Fin n)) = ∅ := by
  ext c
  simp [nbhd]

theorem nbhd_insert (u : Fin n) (S : Finset (Fin n)) :
    nbhd W (insert u S) = nbhd W S ∪ incident W u := by
  ext c
  simp only [mem_nbhd, mem_union, mem_incident, mem_insert]
  constructor
  · rintro ⟨r, hr | hr⟩
    · exact Or.inr ⟨r, hr⟩
    · exact Or.inl ⟨r, hr⟩
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · exact ⟨r, Or.inr hr⟩
    · exact ⟨r, Or.inl hr⟩

/-- **Double count.** The incidences between `S` and the lines, counted by lines and by
variables. -/
theorem sum_touches (S : Finset (Fin n)) : ∑ c, touches W S c = ∑ v ∈ S, posDeg W v := by
  have h1 : ∑ c, touches W S c = #(univ.filter fun p : Fin m × Fin 3 => W p.1 p.2 ∈ S) := by
    rw [card_filter, Fintype.sum_prod_type]
    simp only [touches, card_filter]
  rw [h1, card_eq_sum_card_fiberwise (f := fun p : Fin m × Fin 3 => W p.1 p.2) (t := S)
    (s := univ.filter fun p : Fin m × Fin 3 => W p.1 p.2 ∈ S)
    (fun p hp => (mem_filter.1 (mem_coe.1 hp)).2)]
  refine sum_congr rfl fun v hv => ?_
  rw [posDeg, filter_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩

/-- **Neighbourhood and one-touch boundary, general degrees.**
`2 |N(S)| ≤ |∂₁S| + ∑_{v ∈ S} deg v`: a line of `∂₁S` carries one incidence with `S`, every
other line of `N(S)` at least two. -/
theorem two_mul_card_nbhd_le_sum (S : Finset (Fin n)) :
    2 * #(nbhd W S) ≤ #(bdry1 W S) + ∑ v ∈ S, posDeg W v := by
  rw [← sum_touches, nbhd, bdry1, card_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  by_cases h : ∃ r, W c r ∈ S
  · have hpos := touches_pos_iff.2 h
    split_ifs with h1 <;> omega
  · simp only [h, ↓reduceIte]
    omega

/-- **Neighbourhood and one-touch boundary** (§2, inequality (1), right part):
if every variable of `S` fills at most `4` positions, `|∂₁S| ≥ 2 |N(S)| - 4 |S|`. -/
theorem two_mul_card_nbhd_le {S : Finset (Fin n)} (hdeg : ∀ v ∈ S, posDeg W v ≤ 4) :
    2 * #(nbhd W S) ≤ #(bdry1 W S) + 4 * #S := by
  have h := two_mul_card_nbhd_le_sum (W := W) S
  have h4 : ∑ v ∈ S, posDeg W v ≤ ∑ _v ∈ S, 4 := sum_le_sum hdeg
  rw [sum_const, smul_eq_mul, mul_comm] at h4
  omega

/-- A variable lies in at most as many lines as it fills positions. -/
theorem card_incident_le_posDeg (v : Fin n) : #(incident W v) ≤ posDeg W v := by
  have : incident W v = (univ.filter fun p : Fin m × Fin 3 => W p.1 p.2 = v).image Prod.fst := by
    ext c
    simp [mem_incident]
  rw [this]
  exact card_image_le

/-- With injective scopes, the position degree is the number of lines through `v`. -/
theorem posDeg_eq_card_incident (hinj : ∀ c, Function.Injective (W c)) (v : Fin n) :
    posDeg W v = #(incident W v) := by
  refine le_antisymm ?_ (card_incident_le_posDeg v)
  rw [posDeg]
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq hpq => ?_)
  · rw [mem_coe, mem_filter] at hp
    exact mem_incident.2 ⟨p.2, hp.2⟩
  · rw [mem_coe, mem_filter] at hp hq
    have h2 : p.2 = q.2 := by
      apply hinj p.1
      rw [hp.2, hpq, hq.2]
    exact Prod.ext hpq h2

/-- **The same with injective scopes**: if every variable of `S` lies in at most `4` lines,
`|∂₁S| ≥ 2 |N(S)| - 4 |S|`. -/
theorem two_mul_card_nbhd_le_of_injective (hinj : ∀ c, Function.Injective (W c))
    {S : Finset (Fin n)} (hdeg : ∀ v ∈ S, #(incident W v) ≤ 4) :
    2 * #(nbhd W S) ≤ #(bdry1 W S) + 4 * #S :=
  two_mul_card_nbhd_le fun v hv => (posDeg_eq_card_incident hinj v).trans_le (hdeg v hv)

end Nbhd

/-! ## Part B. Expansion hypotheses -/

section Expansion

variable {n m : ℕ}

/-- Every variable fills at most `d` positions. -/
def DegLE (W : Fin m → Fin 3 → Fin n) (d : ℕ) : Prop :=
  ∀ v, posDeg W v ≤ d

/-- **One-touch expansion up to `κ`**: `|∂₁U| > |U|` for every nonempty `U` with `|U| ≤ κ`. -/
def OneTouchExp (W : Fin m → Fin 3 → Fin n) (κ : ℕ) : Prop :=
  ∀ U : Finset (Fin n), U.Nonempty → #U ≤ κ → #U < #(bdry1 W U)

/-- **Neighbourhood expansion up to `κ`, with `a = 11/4`**: `4 |N(U)| > 11 |U|` for every
nonempty `U` with `|U| ≤ κ`. -/
def NbhdExp (W : Fin m → Fin 3 → Fin n) (κ : ℕ) : Prop :=
  ∀ U : Finset (Fin n), U.Nonempty → #U ≤ κ → 11 * #U < 4 * #(nbhd W U)

variable {W : Fin m → Fin 3 → Fin n}

theorem DegLE.card_incident_le {d : ℕ} (h : DegLE W d) (v : Fin n) : #(incident W v) ≤ d :=
  (card_incident_le_posDeg v).trans (h v)

/-- **Neighbourhood expansion gives one-touch expansion** (§2, (1)): with position degree at
most `4`, `4 |N(U)| > 11 |U|` and `|∂₁U| ≥ 2 |N(U)| - 4 |U|` give `2 |∂₁U| > 3 |U|`. -/
theorem NbhdExp.oneTouchExp {κ : ℕ} (hdeg : DegLE W 4) (h : NbhdExp W κ) : OneTouchExp W κ := by
  intro U hU hUκ
  have h1 := h U hU hUκ
  have h2 := two_mul_card_nbhd_le (W := W) (S := U) fun v _ => hdeg v
  have h3 := hU.card_pos
  omega

/-- One-touch expansion is monotone in `κ`. -/
theorem OneTouchExp.mono {κ κ' : ℕ} (h : OneTouchExp W κ) (hκ : κ' ≤ κ) : OneTouchExp W κ' :=
  fun U hU hUκ => h U hU (hUκ.trans hκ)

end Expansion

/-! ## Part C. Marked lines, closed sets and containment -/

section Diff

variable {G : Type*} [DecidableEq G] {n : ℕ}

/-- The set `{i | z i ≠ w i}` of the variables where `z` and `w` differ. Its size is the Hamming
distance (`card_diffSet`). -/
def diffSet (z w : Fin n → G) : Finset (Fin n) :=
  univ.filter fun i => z i ≠ w i

@[simp] theorem mem_diffSet {z w : Fin n → G} {i : Fin n} : i ∈ diffSet z w ↔ z i ≠ w i := by
  simp [diffSet]

theorem card_diffSet (z w : Fin n → G) : #(diffSet z w) = hammingDist z w :=
  rfl

theorem diffSet_comm (z w : Fin n → G) : diffSet z w = diffSet w z := by
  ext i
  simp [ne_comm]

end Diff

section Closure

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **Closed sets.** Given the marked lines `D`, a set `T` of variables is closed if every
variable lying in at least two lines of `D ∪ N(T)` belongs to `T`. -/
def MarkClosed (W : Fin m → Fin 3 → Fin n) (D : Finset (Fin m)) (T : Finset (Fin n)) : Prop :=
  ∀ u, 2 ≤ #((D ∪ nbhd W T) ∩ incident W u) → u ∈ T

theorem markClosed_univ (D : Finset (Fin m)) : MarkClosed W D univ :=
  fun u _ => mem_univ u

/-- Closed sets are stable under intersection. -/
theorem MarkClosed.inter {D : Finset (Fin m)} {T T' : Finset (Fin n)} (hT : MarkClosed W D T)
    (hT' : MarkClosed W D T') : MarkClosed W D (T ∩ T') := by
  intro u hu
  refine mem_inter.2 ⟨hT u (hu.trans (card_le_card ?_)), hT' u (hu.trans (card_le_card ?_))⟩
  · exact inter_subset_inter (union_subset_union subset_rfl (nbhd_mono inter_subset_left))
      subset_rfl
  · exact inter_subset_inter (union_subset_union subset_rfl (nbhd_mono inter_subset_right))
      subset_rfl

/-- A position of `c` in `U`, if there is one (the first, `0`, `1` or `2`). -/
def firstPos (W : Fin m → Fin 3 → Fin n) (U : Finset (Fin n)) (c : Fin m) : Fin 3 :=
  if W c 0 ∈ U then 0 else if W c 1 ∈ U then 1 else 2

theorem firstPos_mem {U : Finset (Fin n)} {c : Fin m} (h : ∃ r, W c r ∈ U) :
    W c (firstPos W U c) ∈ U := by
  obtain ⟨r, hr⟩ := h
  unfold firstPos
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · fin_cases r
    · exact absurd hr h0
    · exact absurd hr h1
    · exact hr

/-- **Pigeonhole on the one-touch boundary.** If `∂₁U` has more lines than `U` has variables
and every line of `∂₁U` lies in `M`, some variable of `U` lies in two lines of `M`. -/
theorem exists_two_lines {U : Finset (Fin n)} {M : Finset (Fin m)} (hlt : #U < #(bdry1 W U))
    (hM : bdry1 W U ⊆ M) : ∃ u ∈ U, 2 ≤ #(M ∩ incident W u) := by
  have hmaps : Set.MapsTo (fun c => W c (firstPos W U c)) (bdry1 W U) U := by
    intro c hc
    obtain ⟨r, hr, -⟩ := mem_bdry1.1 (mem_coe.1 hc)
    exact firstPos_mem ⟨r, hr⟩
  obtain ⟨c, hc, c', hc', hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  refine ⟨_, hmaps hc, one_lt_card.2 ⟨c, ?_, c', ?_, hne⟩⟩
  · exact mem_inter.2 ⟨hM hc, mem_incident.2 ⟨_, rfl⟩⟩
  · exact mem_inter.2 ⟨hM hc', mem_incident.2 ⟨_, heq.symm⟩⟩

variable {G : Type*} [Group G] [DecidableEq G]

/-- The marked lines of a reference `w` for a target `y`: `{c | F_H(w)_c ≠ y_c}`. Its size is
`d_E(F_H(w), y)` (`card_marks`). -/
def marks (W : Fin m → Fin 3 → Fin n) (w : Fin n → G) (y : Fin m → G) : Finset (Fin m) :=
  univ.filter fun c => hostMap W w c ≠ y c

theorem mem_marks {w : Fin n → G} {y : Fin m → G} {c : Fin m} :
    c ∈ marks W w y ↔ hostMap W w c ≠ y c := by
  simp only [marks, mem_filter, mem_univ, true_and]

theorem card_marks (w : Fin n → G) (y : Fin m → G) :
    #(marks W w y) = hammingDist (hostMap W w) y :=
  rfl

/-- **One-touch lines of a correction are marked.** If `F_H(z) = y` and a line `c` has exactly
one position in `diffSet z w`, then `F_H(w)_c ≠ y_c`. -/
theorem hostMap_ne_of_mem_bdry1 {y : Fin m → G} {z w : Fin n → G} (hz : hostMap W z = y)
    {c : Fin m} (hc : c ∈ bdry1 W (diffSet z w)) : hostMap W w c ≠ y c := by
  obtain ⟨r, hr, hu⟩ := mem_bdry1.1 hc
  rw [← hz]
  refine hostMap_ne_of_oneTouch (r := r) (Ne.symm (mem_diffSet.1 hr)) fun s hs => ?_
  by_contra hne
  exact hs (hu s (mem_diffSet.2 (Ne.symm hne)))

/-- **Containment** (§4, "pourquoi la fermeture contient la correction"). Assume one-touch
expansion up to `κ`. Let `F_H(z) = y`, let `D` contain every line where `F_H(w) ≠ y`, and let
`z` and `w` differ on at most `κ` variables. Then every closed `T` contains `diffSet z w`. -/
theorem diffSet_subset_of_markClosed {κ : ℕ} (hexp : OneTouchExp W κ) {y : Fin m → G}
    {z w : Fin n → G} (hz : hostMap W z = y) {D : Finset (Fin m)}
    (hD : ∀ c, hostMap W w c ≠ y c → c ∈ D) (hS : hammingDist z w ≤ κ) {T : Finset (Fin n)}
    (hT : MarkClosed W D T) : diffSet z w ⊆ T := by
  by_contra hsub
  set U := diffSet z w \ T with hUdef
  have hU : U.Nonempty := sdiff_nonempty.2 hsub
  have hlt := hexp U hU ((card_le_card sdiff_subset).trans hS)
  have hmark : bdry1 W U ⊆ D ∪ nbhd W T := by
    intro c hc
    obtain ⟨r, hr, hu⟩ := mem_bdry1.1 hc
    by_cases hTc : ∃ s, W c s ∈ T
    · exact mem_union_right _ (mem_nbhd.2 hTc)
    · push Not at hTc
      refine mem_union_left _ (hD c (hostMap_ne_of_mem_bdry1 hz (mem_bdry1.2 ⟨r, ?_, ?_⟩)))
      · exact (mem_sdiff.1 hr).1
      · intro s hs
        exact hu s (mem_sdiff.2 ⟨hs, hTc s⟩)
  obtain ⟨u, huU, hu2⟩ := exists_two_lines hlt hmark
  exact (mem_sdiff.1 huU).2 (hT u hu2)

/-- Containment with `D` the marked lines of `w` for `y`. -/
theorem diffSet_subset_of_markClosed_marks {κ : ℕ} (hexp : OneTouchExp W κ) {y : Fin m → G}
    {z w : Fin n → G} (hz : hostMap W z = y) (hS : hammingDist z w ≤ κ) {T : Finset (Fin n)}
    (hT : MarkClosed W (marks W w y) T) : diffSet z w ⊆ T :=
  diffSet_subset_of_markClosed hexp hz (fun _ hc => mem_marks.2 hc) hS hT

/-- The same, read as agreement: `z = w` off every closed `T`. -/
theorem eq_off_of_markClosed {κ : ℕ} (hexp : OneTouchExp W κ) {y : Fin m → G}
    {z w : Fin n → G} (hz : hostMap W z = y) (hS : hammingDist z w ≤ κ) {T : Finset (Fin n)}
    (hT : MarkClosed W (marks W w y) T) : ∀ i ∉ T, z i = w i := by
  intro i hi
  by_contra hne
  exact hi (diffSet_subset_of_markClosed_marks hexp hz hS hT (mem_diffSet.2 hne))

end Closure

/-! ## Part D. The incremental closure and its size -/

section Incremental

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **The incremental closure** (§4, "Fermeture"). Starting from `T = ∅`, add one variable at a
time, provided it lies in at least two lines of `D ∪ N(T)`. `Reach W D T` says that `T` is
reached by such a run. -/
inductive Reach (W : Fin m → Fin 3 → Fin n) (D : Finset (Fin m)) : Finset (Fin n) → Prop
  | nil : Reach W D ∅
  | step {T : Finset (Fin n)} {u : Fin n} : Reach W D T → u ∉ T →
      2 ≤ #((D ∪ nbhd W T) ∩ incident W u) → Reach W D (insert u T)

/-- Every variable added by a run lies in every closed set. -/
theorem Reach.subset {D : Finset (Fin m)} {T T' : Finset (Fin n)} (h : Reach W D T)
    (hT' : MarkClosed W D T') : T ⊆ T' := by
  induction h with
  | nil => exact empty_subset _
  | step _ _ h2 ih =>
    refine insert_subset (hT' _ (h2.trans (card_le_card ?_))) ih
    exact inter_subset_inter (union_subset_union subset_rfl (nbhd_mono ih)) subset_rfl

/-- Each step marks at most two new lines: `|D ∪ N(T)| ≤ |D| + 2 |T|` along a run, when every
variable lies in at most `4` lines. -/
theorem Reach.card_union_nbhd_le {D : Finset (Fin m)} {T : Finset (Fin n)} (h : Reach W D T)
    (hdeg : ∀ v, #(incident W v) ≤ 4) : #(D ∪ nbhd W T) ≤ #D + 2 * #T := by
  induction h with
  | nil => simp
  | @step T u _ hu h2 ih =>
    rw [nbhd_insert, ← union_assoc, card_insert_of_notMem hu]
    have h3 := card_union_add_card_inter (D ∪ nbhd W T) (incident W u)
    have h4 := hdeg u
    omega

/-- **Size of a run** (§4, with `a = 11/4`). Under neighbourhood expansion up to `κ` and
`4 |D| ≤ 3 κ`, every set reached by a run is empty or has `3 |T| < 4 |D|`: after `k` steps
`|N(T)| ≤ |D| + 2k`, while `4 |N(T)| > 11 k` as long as `k ≤ κ`; and the run cannot leave the
range of the expansion, since it grows one variable at a time. -/
theorem Reach.card_lt {κ : ℕ} (hdeg : ∀ v, #(incident W v) ≤ 4) (hexp : NbhdExp W κ)
    {D : Finset (Fin m)} (hD : 4 * #D ≤ 3 * κ) {T : Finset (Fin n)} (h : Reach W D T) :
    T = ∅ ∨ 3 * #T < 4 * #D := by
  induction h with
  | nil => exact Or.inl rfl
  | @step T u hT hu h2 ih =>
    right
    have hc := (Reach.step hT hu h2).card_union_nbhd_le hdeg
    have hN : #(nbhd W (insert u T)) ≤ #(D ∪ nbhd W (insert u T)) :=
      card_le_card subset_union_right
    have hk : #(insert u T) ≤ κ := by
      rw [card_insert_of_notMem hu]
      rcases ih with rfl | ih
      · have : 2 ≤ #D := by
          refine h2.trans (card_le_card ?_)
          simp only [nbhd_empty, union_empty]
          exact inter_subset_left
        simp only [card_empty]
        omega
      · omega
    have he := hexp _ (insert_nonempty u T) hk
    have hcard := card_insert_of_notMem hu
    omega

/-- Some run ends at a closed set: take a reached set of largest size. -/
theorem exists_reach_markClosed (W : Fin m → Fin 3 → Fin n) (D : Finset (Fin m)) :
    ∃ T, Reach W D T ∧ MarkClosed W D T := by
  classical
  obtain ⟨T, hT, hmax⟩ := exists_max_image (univ.filter (Reach W D)) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, Reach.nil⟩⟩
  have hTr := (mem_filter.1 hT).2
  refine ⟨T, hTr, fun u hu => ?_⟩
  by_contra huT
  have := hmax _ (mem_filter.2 ⟨mem_univ _, hTr.step huT hu⟩)
  rw [card_insert_of_notMem huT] at this
  omega

/-- **The closure** of the marked lines `D`: the end of a run that is closed. It is the least
closed set (`markClosure_subset`), so it does not depend on the run. -/
noncomputable def markClosure (W : Fin m → Fin 3 → Fin n) (D : Finset (Fin m)) :
    Finset (Fin n) :=
  Classical.choose (exists_reach_markClosed W D)

theorem markClosure_reach (D : Finset (Fin m)) : Reach W D (markClosure W D) :=
  (Classical.choose_spec (exists_reach_markClosed W D)).1

theorem markClosure_closed (D : Finset (Fin m)) : MarkClosed W D (markClosure W D) :=
  (Classical.choose_spec (exists_reach_markClosed W D)).2

/-- **The closure is the least closed set.** -/
theorem markClosure_subset {D : Finset (Fin m)} {T : Finset (Fin n)} (hT : MarkClosed W D T) :
    markClosure W D ⊆ T :=
  (markClosure_reach D).subset hT

/-- Every run that ends at a closed set ends at the closure. -/
theorem Reach.eq_markClosure {D : Finset (Fin m)} {T : Finset (Fin n)} (h : Reach W D T)
    (hT : MarkClosed W D T) : T = markClosure W D :=
  subset_antisymm (h.subset (markClosure_closed D)) (markClosure_subset hT)

/-- **Size of the closure** (§4): under position degree at most `4`, neighbourhood expansion up
to `κ` with `a = 11/4`, and `4 |D| ≤ 3 κ`, the closure is empty or `3 |T| < 4 |D|`. -/
theorem card_markClosure_lt {κ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ)
    {D : Finset (Fin m)} (hD : 4 * #D ≤ 3 * κ) :
    markClosure W D = ∅ ∨ 3 * #(markClosure W D) < 4 * #D :=
  (markClosure_reach D).card_lt hdeg.card_incident_le hexp hD

/-- The closure has at most `κ` variables when `4 |D| ≤ 3 κ`. -/
theorem card_markClosure_le {κ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ)
    {D : Finset (Fin m)} (hD : 4 * #D ≤ 3 * κ) : #(markClosure W D) ≤ κ := by
  rcases card_markClosure_lt hdeg hexp hD with h | h
  · rw [h, card_empty]
    exact Nat.zero_le _
  · omega

/-- With no marked line the closure is empty. -/
theorem markClosure_empty : markClosure W (∅ : Finset (Fin m)) = ∅ := by
  refine subset_empty.1 (markClosure_subset fun u hu => ?_)
  simp at hu

end Incremental

/-! ## Part E. Peeling -/

section Peel

variable {G : Type*} [Group G] [DecidableEq G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **Peeling expansion on `T`**: every nonempty `U ⊆ T` has a line with exactly one position
in `U`. -/
def PeelExp (W : Fin m → Fin 3 → Fin n) (T : Finset (Fin n)) : Prop :=
  ∀ U ⊆ T, U.Nonempty → (bdry1 W U).Nonempty

/-- One-touch expansion up to `κ` gives peeling expansion on every `T` with `|T| ≤ κ`. -/
theorem OneTouchExp.peelExp {κ : ℕ} (h : OneTouchExp W κ) {T : Finset (Fin n)} (hT : #T ≤ κ) :
    PeelExp W T := by
  intro U hUT hU
  rw [← card_pos]
  have := h U hU ((card_le_card hUT).trans hT)
  omega

/-- **The peeling step** (§4, "Reconstruction"): on a line whose other two positions are known,
the target product forces the missing letter. -/
theorem eq_at_of_oneTouch {z z' : Fin n → G} {c : Fin m} {r : Fin 3}
    (hs : ∀ s, s ≠ r → z (W c s) = z' (W c s)) (h : hostMap W z c = hostMap W z' c) :
    z (W c r) = z' (W c r) := by
  by_contra hne
  exact hostMap_ne_of_oneTouch hne hs h

/-- **Peeling uniqueness.** Under peeling expansion on `T`, if `z` and `z'` agree off `T` and
have the same image, then `z = z'`. -/
theorem eq_of_peelExp {T : Finset (Fin n)} (hT : PeelExp W T) {z z' : Fin n → G}
    (hzz' : ∀ i ∉ T, z i = z' i) (h : hostMap W z = hostMap W z') : z = z' := by
  by_contra hne
  have hsub : diffSet z z' ⊆ T := by
    intro i hi
    by_contra hiT
    exact mem_diffSet.1 hi (hzz' i hiT)
  have hne' : (diffSet z z').Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact ⟨i, mem_diffSet.2 hi⟩
  obtain ⟨c, hc⟩ := hT _ hsub hne'
  exact hostMap_ne_of_mem_bdry1 rfl hc (congrFun h c).symm

/-- **One reference, at most one witness.** Under peeling expansion on `T`, two preimages of `y`
that agree with `w` off `T` are equal. -/
theorem witness_unique {T : Finset (Fin n)} (hT : PeelExp W T) {w z z' : Fin n → G}
    {y : Fin m → G} (hz : hostMap W z = y) (hz' : hostMap W z' = y) (hzw : ∀ i ∉ T, z i = w i)
    (hz'w : ∀ i ∉ T, z' i = w i) : z = z' :=
  eq_of_peelExp hT (fun i hi => (hzw i hi).trans (hz'w i hi).symm) (hz.trans hz'.symm)

end Peel

/-! ## Part F. Separated fibres -/

section Fibre

variable {G : Type*} [Group G] [DecidableEq G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **Fibres are separated.** Under one-touch expansion up to `κ`, two distinct elements of one
fibre differ on more than `κ` variables. -/
theorem lt_hammingDist_of_hostMap_eq {κ : ℕ} (hexp : OneTouchExp W κ) {z z' : Fin n → G}
    (hne : z ≠ z') (h : hostMap W z = hostMap W z') : κ < hammingDist z z' := by
  by_contra hle
  push Not at hle
  refine hne (eq_of_peelExp (hexp.peelExp (T := diffSet z z') hle) (fun i hi => ?_) h)
  by_contra hne'
  exact hi (mem_diffSet.2 hne')

/-- A family of assignments pairwise differing on more than `κ` variables. -/
def Separated (κ : ℕ) (R : Finset (Fin n → G)) : Prop :=
  ∀ z ∈ R, ∀ z' ∈ R, z ≠ z' → κ < hammingDist z z'

/-- **The separated-family bound** (§3, a hypothesis here): every family of seeds pairwise
differing on more than `κ` variables, whose images all lie in one output ball of radius `ρ`,
has at most `K` elements. -/
def SepBound (W : Fin m → Fin 3 → Fin n) (G : Type*) [Group G] [DecidableEq G]
    (κ ρ K : ℕ) : Prop :=
  ∀ (y₀ : Fin m → G) (R : Finset (Fin n → G)), Separated κ R →
    (∀ z ∈ R, hammingDist (hostMap W z) y₀ ≤ ρ) → #R ≤ K

/-- A finite part of one fibre is separated. -/
theorem separated_of_hostMap_eq {κ : ℕ} (hexp : OneTouchExp W κ) {y : Fin m → G}
    {R : Finset (Fin n → G)} (hR : ∀ z ∈ R, hostMap W z = y) : Separated κ R :=
  fun z hz z' hz' hne => lt_hammingDist_of_hostMap_eq hexp hne ((hR z hz).trans (hR z' hz').symm)

/-- **Fibres are bounded**: under one-touch expansion up to `κ` and the separated-family bound,
every finite part of a fibre has at most `K` elements. -/
theorem card_le_of_hostMap_eq {κ ρ K : ℕ} (hexp : OneTouchExp W κ) (hK : SepBound W G κ ρ K)
    {y : Fin m → G} {R : Finset (Fin n → G)} (hR : ∀ z ∈ R, hostMap W z = y) : #R ≤ K :=
  hK y R (separated_of_hostMap_eq hexp hR) fun z hz => by
    rw [hR z hz, hammingDist_self]
    exact Nat.zero_le _

/-- The fibre `F_H⁻¹(y)`, for a finite group. -/
def fibre [Fintype G] (W : Fin m → Fin 3 → Fin n) (y : Fin m → G) : Finset (Fin n → G) :=
  univ.filter fun z => hostMap W z = y

theorem mem_fibre [Fintype G] {y : Fin m → G} {z : Fin n → G} :
    z ∈ fibre W y ↔ hostMap W z = y := by
  simp [fibre]

/-- **Every fibre has at most `K` elements.** -/
theorem card_fibre_le [Fintype G] {κ ρ K : ℕ} (hexp : OneTouchExp W κ)
    (hK : SepBound W G κ ρ K) (y : Fin m → G) : #(fibre W y) ≤ K :=
  card_le_of_hostMap_eq hexp hK fun _ hz => mem_fibre.1 hz

/-- `R` covers `A` at radius `κ`: every element of `A` is within `κ` of some element of `R`. -/
def Covers (κ : ℕ) (R : Finset (Fin n → G)) (A : Set (Fin n → G)) : Prop :=
  ∀ z ∈ A, ∃ w ∈ R, hammingDist z w ≤ κ

omit [Group G] in
/-- **Maximal separated families cover.** Every finite `A` contains a family `R`, pairwise more
than `κ` apart, that covers `A` at radius `κ` (greedy choice). -/
theorem exists_separated_covers (κ : ℕ) (A : Finset (Fin n → G)) :
    ∃ R ⊆ A, Separated κ R ∧ Covers κ R A := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h
      (notMem_empty _)⟩
  | @insert a A _ ih =>
    obtain ⟨R, hRA, hsep, hcov⟩ := ih
    by_cases hnear : ∃ w ∈ R, hammingDist a w ≤ κ
    · refine ⟨R, hRA.trans (subset_insert _ _), hsep, fun z hz => ?_⟩
      rcases mem_insert.1 (mem_coe.1 hz) with rfl | hz
      · exact hnear
      · exact hcov z hz
    · push Not at hnear
      refine ⟨insert a R, insert_subset_insert _ hRA, ?_, fun z hz => ?_⟩
      · intro z hz z' hz' hne
        rcases mem_insert.1 hz with h1 | h1
        · rcases mem_insert.1 hz' with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · rw [h1]
            exact hnear z' h2
        · rcases mem_insert.1 hz' with h2 | h2
          · rw [h2, hammingDist_comm]
            exact hnear z h1
          · exact hsep z h1 z' h2 hne
      · rcases mem_insert.1 (mem_coe.1 hz) with rfl | hz
        · exact ⟨z, mem_insert_self _ _, by rw [hammingDist_self]; exact Nat.zero_le _⟩
        · obtain ⟨w, hw, hzw⟩ := hcov z hz
          exact ⟨w, mem_insert_of_mem hw, hzw⟩

end Fibre

/-! ## Part G. The decoder from a reference, and the whole fibre -/

section Decoder

variable {G : Type*} [Group G] [DecidableEq G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **The output of the decoder from one reference** (§4). From a reference `w` and a target `y`,
the preimages of `y` that agree with `w` off the closure of the marked lines `marks W w y`. The
peeling of Part E computes its element when there is one, and the final check against every
line is the condition `F_H(z) = y`. -/
def decodeSet (W : Fin m → Fin 3 → Fin n) (w : Fin n → G) (y : Fin m → G) : Set (Fin n → G) :=
  {z | hostMap W z = y ∧ ∀ i ∉ markClosure W (marks W w y), z i = w i}

/-- Every output is a true witness. -/
theorem hostMap_of_mem_decodeSet {w z : Fin n → G} {y : Fin m → G} (hz : z ∈ decodeSet W w y) :
    hostMap W z = y :=
  hz.1

/-- **Every witness near the reference is found** (§4): under one-touch expansion up to `κ`, a
preimage of `y` within `κ` of `w` is an output of the decoder from `w`. -/
theorem mem_decodeSet {κ : ℕ} (hexp : OneTouchExp W κ) {w z : Fin n → G} {y : Fin m → G}
    (hz : hostMap W z = y) (hzw : hammingDist z w ≤ κ) : z ∈ decodeSet W w y :=
  ⟨hz, eq_off_of_markClosed hexp hz hzw (markClosure_closed _)⟩

/-- **One reference, at most one output** (§4): with position degree at most `4`, neighbourhood
expansion up to `κ`, and `4 d_E(F_H(w), y) ≤ 3 κ`, the closure has at most `κ` variables and
peeling uniqueness applies. -/
theorem decodeSet_subsingleton {κ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ)
    {w : Fin n → G} {y : Fin m → G} (hw : 4 * hammingDist (hostMap W w) y ≤ 3 * κ) :
    (decodeSet W w y).Subsingleton := by
  intro z hz z' hz'
  have hT := (hexp.oneTouchExp hdeg).peelExp
    (card_markClosure_le hdeg hexp (D := marks W w y) (by rwa [card_marks]))
  exact witness_unique hT hz.1 hz'.1 hz.2 hz'.2

/-- The seeds whose images lie in the output ball of radius `ρ` around `y₀`. -/
def seeds (W : Fin m → Fin 3 → Fin n) (y₀ : Fin m → G) (ρ : ℕ) : Set (Fin n → G) :=
  {z | hammingDist (hostMap W z) y₀ ≤ ρ}

/-- **The fibre is the union of the outputs** (Theorem 1, deterministic part). If `R` covers the
seeds of the ball of radius `ρ` around `y₀` at radius `κ' ≤ κ`, then for every `y` in that
ball, `F_H⁻¹(y)` is the union over `w ∈ R` of the outputs of the decoder from `w`. -/
theorem fibre_eq_iUnion {κ κ' ρ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ) (hκ' : κ' ≤ κ)
    {y₀ : Fin m → G} {R : Finset (Fin n → G)} (hcov : Covers κ' R (seeds W y₀ ρ))
    {y : Fin m → G} (hy : hammingDist y y₀ ≤ ρ) :
    {z | hostMap W z = y} = ⋃ w ∈ R, decodeSet W w y := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hz
    obtain ⟨w, hw, hzw⟩ := hcov z (show hammingDist (hostMap W z) y₀ ≤ ρ by rw [hz]; exact hy)
    exact ⟨w, hw, mem_decodeSet ((hexp.oneTouchExp hdeg).mono hκ') hz hzw⟩
  · rintro ⟨w, -, hz⟩
    exact hz.1

/-- The marks of a reference of the ball for a target of the ball: at most `2 ρ` lines. -/
theorem hammingDist_le_two_mul {ρ : ℕ} {y₀ y : Fin m → G} {w : Fin n → G}
    (hw : hammingDist (hostMap W w) y₀ ≤ ρ) (hy : hammingDist y y₀ ≤ ρ) :
    hammingDist (hostMap W w) y ≤ 2 * ρ := by
  have := hammingDist_triangle (hostMap W w) y₀ y
  rw [hammingDist_comm y₀ y] at this
  omega

/-- **List decoding from references** (§4). Let `R` be a family of references in the ball of
radius `ρ` around `y₀` that covers its seeds at radius `κ' ≤ κ`, with `8 ρ ≤ 3 κ`. Every
`z ∈ F_H⁻¹(y)`, `y` in the ball, agrees with some reference `w ∈ R` off the closure of the marks
of `w`, and is the only preimage of `y` that does. -/
theorem exists_ref_of_hostMap_eq {κ κ' ρ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ)
    (hκ' : κ' ≤ κ) (hρ : 8 * ρ ≤ 3 * κ) {y₀ : Fin m → G} {R : Finset (Fin n → G)}
    (hR : ∀ w ∈ R, hammingDist (hostMap W w) y₀ ≤ ρ) (hcov : Covers κ' R (seeds W y₀ ρ))
    {y : Fin m → G} (hy : hammingDist y y₀ ≤ ρ) {z : Fin n → G} (hz : hostMap W z = y) :
    ∃ w ∈ R, (∀ i ∉ markClosure W (marks W w y), z i = w i) ∧
      ∀ z', hostMap W z' = y → (∀ i ∉ markClosure W (marks W w y), z' i = w i) → z' = z := by
  obtain ⟨w, hw, hzw⟩ := hcov z (show hammingDist (hostMap W z) y₀ ≤ ρ by rw [hz]; exact hy)
  have hmem := mem_decodeSet ((hexp.oneTouchExp hdeg).mono hκ') hz hzw
  have hsub := decodeSet_subsingleton hdeg hexp (w := w) (y := y)
    (by have := hammingDist_le_two_mul (hR w hw) hy; omega)
  exact ⟨w, hw, hmem.2, fun z' hz' hz'w => hsub ⟨hz', hz'w⟩ hmem⟩

/-- **The ball decoder** (Theorem 1, deterministic part). Assume position degree at most `4`,
neighbourhood expansion up to `κ` with `a = 11/4`, the separated-family bound
`SepBound W G κ' ρ K` with `κ' ≤ κ`, and `8 ρ ≤ 3 κ`. For every centre `y₀` some family `R` of
at most `K` references in the ball of radius `ρ` around `y₀` has the following property: for
every `y` in that ball, `F_H⁻¹(y)` is the union over `w ∈ R` of the outputs of the decoder from
`w`, and each reference has at most one output. -/
theorem ballDecoder [Fintype G] {κ κ' ρ K : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ)
    (hκ' : κ' ≤ κ) (hρ : 8 * ρ ≤ 3 * κ) (hK : SepBound W G κ' ρ K) (y₀ : Fin m → G) :
    ∃ R : Finset (Fin n → G), #R ≤ K ∧ (∀ w ∈ R, hammingDist (hostMap W w) y₀ ≤ ρ) ∧
      ∀ y, hammingDist y y₀ ≤ ρ →
        {z | hostMap W z = y} = (⋃ w ∈ R, decodeSet W w y) ∧
          ∀ w ∈ R, (decodeSet W w y).Subsingleton := by
  classical
  obtain ⟨R, hRA, hsep, hcov⟩ :=
    exists_separated_covers κ' (univ.filter fun z => hammingDist (hostMap W z) y₀ ≤ ρ)
  have hR : ∀ w ∈ R, hammingDist (hostMap W w) y₀ ≤ ρ := fun w hw => (mem_filter.1 (hRA hw)).2
  have hcov' : Covers κ' R (seeds W y₀ ρ) := fun z hz =>
    hcov z (mem_coe.2 (mem_filter.2 ⟨mem_univ _, hz⟩))
  refine ⟨R, hK y₀ R hsep hR, hR, fun y hy => ⟨fibre_eq_iUnion hdeg hexp hκ' hcov' hy,
    fun w hw => decodeSet_subsingleton hdeg hexp ?_⟩⟩
  have := hammingDist_le_two_mul (hR w hw) hy
  omega

end Decoder

/-! ## Part H. Threshold averaging (Corollary 3) -/

section Threshold

/-- The threshold `t` splits `a` and `b`: exactly one of them is at most `t`. -/
def Splits (t a b : ℕ) : Prop :=
  (a ≤ t ∧ t < b) ∨ (b ≤ t ∧ t < a)

instance (t a b : ℕ) : Decidable (Splits t a b) :=
  inferInstanceAs (Decidable ((a ≤ t ∧ t < b) ∨ (b ≤ t ∧ t < a)))

/-- **Few thresholds split a close pair**: if `|a - b| ≤ c`, at most `c` thresholds split them. -/
theorem card_splits_le {a b c : ℕ} (h1 : a ≤ b + c) (h2 : b ≤ a + c) (T : ℕ) :
    #((range T).filter fun t => Splits t a b) ≤ c := by
  have hsub : (range T).filter (fun t => Splits t a b) ⊆ Ico a b ∪ Ico b a := by
    intro t ht
    rw [mem_filter] at ht
    rw [mem_union, mem_Ico, mem_Ico]
    unfold Splits at ht
    omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico, Nat.card_Ico]
  omega

variable {α : Type*}

/-- The `ν`-mass of the pairs split by the threshold `t`, for the distance `d` to the anchor. -/
def flipMass (P : Finset (α × α)) (ν : α × α → ℝ) (d : α → ℕ) (t : ℕ) : ℝ :=
  ∑ x ∈ P.filter (fun x => Splits t (d x.1) (d x.2)), ν x

/-- **Summing over the thresholds** (§5): if `|d u - d v| ≤ c` on the support of `ν ≥ 0`,
`∑_{t < T} ν(flip_t) ≤ c · ν(P)`. -/
theorem sum_flipMass_le {P : Finset (α × α)} {ν : α × α → ℝ} {d : α → ℕ} {c : ℕ}
    (hν : ∀ x ∈ P, 0 ≤ ν x) (hc : ∀ x ∈ P, d x.1 ≤ d x.2 + c ∧ d x.2 ≤ d x.1 + c) (T : ℕ) :
    ∑ t ∈ range T, flipMass P ν d t ≤ c * ∑ x ∈ P, ν x := by
  unfold flipMass
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have := card_splits_le (hc x hx).1 (hc x hx).2 T
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (hν x hx)

/-- **Some threshold flips little** (§5): for a probability `ν` and `T > 0` thresholds, some
`t < T` has `ν(flip_t) ≤ c / T`. -/
theorem exists_flipMass_le {P : Finset (α × α)} {ν : α × α → ℝ} {d : α → ℕ} {c : ℕ}
    (hν : ∀ x ∈ P, 0 ≤ ν x) (hsum : ∑ x ∈ P, ν x = 1)
    (hc : ∀ x ∈ P, d x.1 ≤ d x.2 + c ∧ d x.2 ≤ d x.1 + c) {T : ℕ} (hT : 0 < T) :
    ∃ t < T, flipMass P ν d t ≤ c / T := by
  by_contra h
  push Not at h
  have hlt : ∑ _t ∈ range T, ((c : ℝ) / T) < ∑ t ∈ range T, flipMass P ν d t :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hT.ne') fun t ht => h t (mem_range.1 ht)
  have hT' : (T : ℝ) ≠ 0 := by positivity
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hT'] at hlt
  have := sum_flipMass_le hν hc T
  rw [hsum, mul_one] at this
  linarith

/-- Pairs at Hamming distance at most `c` have distances to an anchor within `c`. -/
theorem hammingDist_anchor_close {ι β : Type*} [Fintype ι] [DecidableEq β] {u v : ι → β}
    {c : ℕ} (a : ι → β) (h : hammingDist u v ≤ c) :
    hammingDist u a ≤ hammingDist v a + c ∧ hammingDist v a ≤ hammingDist u a + c := by
  have h1 := hammingDist_triangle u v a
  have h2 := hammingDist_triangle v u a
  rw [hammingDist_comm v u] at h2
  constructor <;> omega

/-- **The threshold rule** (§5): within distance `t` of the anchor, the answer of the decoder;
beyond, `false`. -/
def thresholdRule (d : α → ℕ) (dec : α → Bool) (t : ℕ) (x : α) : Bool :=
  if d x ≤ t then dec x else false

variable {Pr : Set α} {bit : α → Bool} {d : α → ℕ} {dec : α → Bool} {R : ℕ}

/-- The rule is correct at the anchor of the ball (distance `0`). -/
theorem thresholdRule_anchor_one (hdec : ∀ x ∈ Pr, d x ≤ R → dec x = bit x) {x₁ : α}
    (hx₁ : x₁ ∈ Pr) (hd₁ : d x₁ = 0) (t : ℕ) : thresholdRule d dec t x₁ = bit x₁ := by
  have h0 : d x₁ ≤ t := by omega
  simp only [thresholdRule, h0, ↓reduceIte]
  exact hdec x₁ hx₁ (by omega)

/-- The rule is correct at a promised anchor of bit `false`, inside or outside the ball. -/
theorem thresholdRule_anchor_zero (hdec : ∀ x ∈ Pr, d x ≤ R → dec x = bit x) {x₀ : α}
    (hx₀ : x₀ ∈ Pr) (hb₀ : bit x₀ = false) {t : ℕ} (ht : t ≤ R) :
    thresholdRule d dec t x₀ = bit x₀ := by
  unfold thresholdRule
  split_ifs with h
  · exact hdec x₀ hx₀ (h.trans ht)
  · exact hb₀.symm

/-- **A flip needs a split** (§5): on two promised inputs of the same bit, the rule differs only
if the threshold splits their distances to the anchor. -/
theorem splits_of_thresholdRule_ne (hdec : ∀ x ∈ Pr, d x ≤ R → dec x = bit x) {u v : α}
    (hu : u ∈ Pr) (hv : v ∈ Pr) (hb : bit u = bit v) {t : ℕ} (ht : t ≤ R)
    (hne : thresholdRule d dec t u ≠ thresholdRule d dec t v) : Splits t (d u) (d v) := by
  unfold thresholdRule at hne
  unfold Splits
  by_contra hs
  split_ifs at hne with h1 h2 h2
  · rw [hdec u hu (h1.trans ht), hdec v hv (h2.trans ht), hb] at hne
    exact hne rfl
  · omega
  · omega
  · exact hne rfl

/-- **Corollary 3, deterministic part.** Let `dec` be exact on the promised inputs at distance
at most `R` from the anchor `x₁` of bit `true`, and let `x₀` be a promised anchor of bit
`false`. Let `ν` be a probability on pairs of promised inputs of the same bit whose distances to
`x₁` differ by at most `c`. For `0 < T ≤ R + 1` some threshold `t < T` gives a rule that is
correct at both anchors and flips on a pair with `ν`-probability at most `c / T`. -/
theorem exists_threshold (hdec : ∀ x ∈ Pr, d x ≤ R → dec x = bit x) {x₀ x₁ : α}
    (hx₀ : x₀ ∈ Pr) (hb₀ : bit x₀ = false) (hx₁ : x₁ ∈ Pr) (hd₁ : d x₁ = 0)
    {P : Finset (α × α)} {ν : α × α → ℝ} {c : ℕ}
    (hP : ∀ x ∈ P, x.1 ∈ Pr ∧ x.2 ∈ Pr ∧ bit x.1 = bit x.2) (hν : ∀ x ∈ P, 0 ≤ ν x)
    (hsum : ∑ x ∈ P, ν x = 1) (hc : ∀ x ∈ P, d x.1 ≤ d x.2 + c ∧ d x.2 ≤ d x.1 + c)
    {T : ℕ} (hT : 0 < T) (hTR : T ≤ R + 1) :
    ∃ t < T, thresholdRule d dec t x₀ = bit x₀ ∧ thresholdRule d dec t x₁ = bit x₁ ∧
      ∑ x ∈ P.filter (fun x => thresholdRule d dec t x.1 ≠ thresholdRule d dec t x.2), ν x
        ≤ c / T := by
  obtain ⟨t, htT, ht⟩ := exists_flipMass_le hν hsum hc hT
  have htR : t ≤ R := by omega
  refine ⟨t, htT, thresholdRule_anchor_zero hdec hx₀ hb₀ htR,
    thresholdRule_anchor_one hdec hx₁ hd₁ t, le_trans ?_ ht⟩
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => hν x (mem_filter.1 hx).1
  rw [mem_filter] at hx ⊢
  obtain ⟨h1, h2, h3⟩ := hP x hx.1
  exact ⟨hx.1, splits_of_thresholdRule_ne hdec h1 h2 h3 htR hx.2⟩

end Threshold

/-! ## Part I. From an approximate seed to the exact letter (Proposition 4) -/

section Proposition4

variable {G : Type} [Group G] [DecidableEq G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}
  {j : Fin m}

/-- **Four outputs per changed variable** (§6): if every variable lies in at most `4` lines,
`d_E(F_H(w), F_H(z)) ≤ 4 d_V(w, z)`. -/
theorem hammingDist_hostMap_le (hdeg : ∀ v, #(incident W v) ≤ 4) (w z : Fin n → G) :
    hammingDist (hostMap W w) (hostMap W z) ≤ 4 * hammingDist w z := by
  have hsub : marks W w (hostMap W z) ⊆ (diffSet w z).biUnion (incident W) := by
    intro c hc
    rw [mem_marks] at hc
    rw [mem_biUnion]
    by_contra hno
    push Not at hno
    refine hc (hostMap_eq_of_scope fun r => ?_)
    by_contra hne
    exact hno (W c r) (mem_diffSet.2 hne) (mem_incident.2 ⟨r, rfl⟩)
  rw [← card_marks]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ v ∈ diffSet w z, #(incident W v) ≤ ∑ _v ∈ diffSet w z, 4 := sum_le_sum fun v _ => hdeg v
    _ = 4 * hammingDist w z := by rw [sum_const, smul_eq_mul, card_diffSet, mul_comm]

omit [Group G] in
/-- **The visible ball sits in the full ball** (§5): completing two visible tuples at the root
adds at most one differing output. -/
theorem hammingDist_extRoot_le (u u₀ : {i // i ≠ j} → G) (g g₀ : G) :
    hammingDist (extRoot j u g) (extRoot j u₀ g₀) ≤ hammingDist u u₀ + 1 := by
  unfold hammingDist
  have hsub : (univ.filter fun i => extRoot j u g i ≠ extRoot j u₀ g₀ i) ⊆
      insert j ((univ.filter fun i : {i // i ≠ j} => u i ≠ u₀ i).map
        (Function.Embedding.subtype _)) := by
    intro i hi
    rw [mem_insert, mem_map]
    by_cases h : i = j
    · exact Or.inl h
    · right
      refine ⟨⟨i, h⟩, ?_, rfl⟩
      rw [mem_filter] at hi ⊢
      rw [extRoot_of_ne _ _ h, extRoot_of_ne _ _ h] at hi
      exact ⟨mem_univ _, hi.2⟩
  refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
  rw [card_map]

/-- **Corollary 2, deterministic part.** Let the references `R` cover the seeds of the ball of
radius `ρ` around a completion `extRoot j u₀ g₀` of the visible centre `u₀`, at radius `κ' ≤ κ`.
For `u ∈ Π` with `d(u, u₀) + 1 ≤ ρ`, the letters `g` for which some reference has an output
for `(u, g)` are exactly the completion of `u`; so the decoder gives the bit of `u`. -/
theorem exists_decodeSet_iff {κ κ' ρ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ)
    (hκ' : κ' ≤ κ) {u₀ : {i // i ≠ j} → G} {g₀ : G} {R : Finset (Fin n → G)}
    (hcov : Covers κ' R (seeds W (extRoot j u₀ g₀) ρ)) {u : {i // i ≠ j} → G}
    (hu : u ∈ uniquePromise W j) (huρ : hammingDist u u₀ + 1 ≤ ρ) (g : G) :
    (∃ w ∈ R, (decodeSet W w (extRoot j u g)).Nonempty) ↔ g = completion hu := by
  constructor
  · rintro ⟨w, -, z, hz, -⟩
    exact completion_unique hu ⟨z, hz⟩
  · rintro rfl
    obtain ⟨z, hz⟩ := completion_spec hu
    have hy := (hammingDist_extRoot_le u u₀ (completion hu) g₀).trans huρ
    have hmem : z ∈ {z | hostMap W z = extRoot j u (completion hu)} := hz
    rw [fibre_eq_iUnion hdeg hexp hκ' hcov hy, Set.mem_iUnion₂] at hmem
    obtain ⟨w, hw, hzw⟩ := hmem
    exact ⟨w, hw, z, hzw⟩

/-- **A trial** (§6, Proposition 4): the seed `w` and the letter `g` at the erased root `j`, for
the visible tuple `u`. It passes the gate `d_E(F_H(w), (u, g)) ≤ 4 τ`, and the decoder from `w`
returns a preimage of the completed word `(u, g) = extRoot j u g`. -/
def Trial (W : Fin m → Fin 3 → Fin n) (j : Fin m) (τ : ℕ) (u : {i // i ≠ j} → G)
    (w : Fin n → G) (g : G) : Prop :=
  hammingDist (hostMap W w) (extRoot j u g) ≤ 4 * τ ∧ (decodeSet W w (extRoot j u g)).Nonempty

/-- **The good trial succeeds** (Proposition 4): if `w` is within `τ ≤ κ` of a witness `z` of
`(u, g)`, the trial `(w, g)` passes the gate and the decoder from `w` returns `z`. -/
theorem trial_of_near {κ τ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ) (hτ : τ ≤ κ)
    {u : {i // i ≠ j} → G} {g : G} {z w : Fin n → G} (hz : hostMap W z = extRoot j u g)
    (hzw : hammingDist w z ≤ τ) : Trial W j τ u w g := by
  refine ⟨?_, z, mem_decodeSet (hexp.oneTouchExp hdeg) hz ?_⟩
  · rw [← hz]
    have := hammingDist_hostMap_le hdeg.card_incident_le w z
    omega
  · rw [hammingDist_comm]
    omega

/-- A trial that passes the gate has at most one output when `16 τ ≤ 3 κ`. -/
theorem Trial.subsingleton {κ τ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ)
    (hτ : 16 * τ ≤ 3 * κ) {u : {i // i ≠ j} → G} {w : Fin n → G} {g : G}
    (h : Trial W j τ u w g) : (decodeSet W w (extRoot j u g)).Subsingleton :=
  decodeSet_subsingleton hdeg hexp (by have := h.1; omega)

/-- **Every success is the promised letter** (Proposition 4): on the unique-completion promise,
a letter whose trial succeeds is the completion, since the output is a verified witness. -/
theorem Trial.eq_completion {τ : ℕ} {u : {i // i ≠ j} → G} (hu : u ∈ uniquePromise W j)
    {w : Fin n → G} {g : G} (h : Trial W j τ u w g) : g = completion hu := by
  obtain ⟨z, hz, -⟩ := h.2
  exact completion_unique hu ⟨z, hz⟩

/-- **Proposition 4, the letter.** Let `u ∈ Π`, `z` a witness of `u` (`visible W j z = u`), and
`L` a list of seeds one of which is within `τ ≤ κ` of `z`. Then the letters `g` for which some
trial `(w, g)`, `w ∈ L`, succeeds are exactly the completion of `u`. -/
theorem exists_trial_iff {κ τ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ) (hτ : τ ≤ κ)
    {u : {i // i ≠ j} → G} (hu : u ∈ uniquePromise W j) {z : Fin n → G}
    (hzu : visible W j z = u) {L : Finset (Fin n → G)} (hL : ∃ w ∈ L, hammingDist w z ≤ τ)
    (g : G) : (∃ w ∈ L, Trial W j τ u w g) ↔ g = completion hu := by
  constructor
  · rintro ⟨w, -, h⟩
    exact h.eq_completion hu
  · rintro rfl
    obtain ⟨w, hw, hwz⟩ := hL
    refine ⟨w, hw, trial_of_near hdeg hexp hτ ?_ hwz⟩
    subst hzu
    rw [completion_visible hu]
    exact (extRoot_visible W j z).symm

/-- **Proposition 4, the bit.** Under the same hypotheses, for every bit `b : G → Bool`, some
trial with `b g = true` succeeds iff the bit of the completion is `true`: the circuit needs
neither the index of the good seed nor the positions to correct. -/
theorem exists_trial_bit_iff {κ τ : ℕ} (hdeg : DegLE W 4) (hexp : NbhdExp W κ) (hτ : τ ≤ κ)
    {u : {i // i ≠ j} → G} (hu : u ∈ uniquePromise W j) {z : Fin n → G}
    (hzu : visible W j z = u) {L : Finset (Fin n → G)} (hL : ∃ w ∈ L, hammingDist w z ≤ τ)
    (b : G → Bool) :
    (∃ w ∈ L, ∃ g, Trial W j τ u w g ∧ b g = true) ↔ b (completion hu) = true := by
  constructor
  · rintro ⟨w, hw, g, hg, hb⟩
    rw [← (exists_trial_iff hdeg hexp hτ hu hzu hL g).1 ⟨w, hw, hg⟩]
    exact hb
  · intro hb
    obtain ⟨w, hw, hg⟩ := (exists_trial_iff hdeg hexp hτ hu hzu hL (completion hu)).2 rfl
    exact ⟨w, hw, _, hg, hb⟩

end Proposition4

/-! ## Part J. How much a computed list must remember (§6) -/

section Count

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- The Hamming ball of radius `τ` around `c` in `G^n`. -/
def ball (c : Fin n → G) (τ : ℕ) : Finset (Fin n → G) :=
  univ.filter fun z => hammingDist z c ≤ τ

omit [Group G] in
theorem mem_ball {c z : Fin n → G} {τ : ℕ} : z ∈ ball c τ ↔ hammingDist z c ≤ τ := by
  simp [ball]

omit [Fintype G] in
/-- Right translation by `c⁻¹` moves the ball around `c` to the ball around `1`. -/
theorem hammingDist_mul_inv (z c : Fin n → G) : hammingDist (z * c⁻¹) 1 = hammingDist z c := by
  unfold hammingDist
  congr 1
  ext i
  simp [mul_inv_eq_one]

/-- All balls of the same radius have the same size. -/
theorem card_ball (c : Fin n → G) (τ : ℕ) : #(ball c τ) = #(ball (1 : Fin n → G) τ) := by
  have : ball c τ = (ball 1 τ).map (Equiv.mulRight c).toEmbedding := by
    ext z
    rw [mem_map_equiv, mem_ball, mem_ball, Equiv.mulRight_symm, Equiv.coe_mulRight,
      hammingDist_mul_inv]
  rw [this, card_map]

/-- **Counting through a summary** (§6). Let `P` be a finite set of inputs with injective
witnesses `wit`, a summary `σ` with values in a finite type `S`, and lists of length at most `L`.
If every `u ∈ P` has its witness within `τ` of a seed of the list of its summary, then
`|P| ≤ |S| · L · |Ball(τ)|`. -/
theorem card_le_of_list_cover {X S : Type*} [Fintype S] (P : Finset X) (wit : X → Fin n → G)
    (hinj : Set.InjOn wit P) (σ : X → S) (list : S → Finset (Fin n → G)) {L τ : ℕ}
    (hL : ∀ s, #(list s) ≤ L) (hnear : ∀ u ∈ P, ∃ w ∈ list (σ u), hammingDist (wit u) w ≤ τ) :
    #P ≤ Fintype.card S * L * #(ball (1 : Fin n → G) τ) := by
  classical
  have hmaps : Set.MapsTo wit P (univ.biUnion fun s => (list s).biUnion fun w => ball w τ) := by
    intro u hu
    obtain ⟨w, hw, hd⟩ := hnear u (mem_coe.1 hu)
    exact mem_coe.2 (mem_biUnion.2 ⟨σ u, mem_univ _, mem_biUnion.2 ⟨w, hw, mem_ball.2 hd⟩⟩)
  refine (card_le_card_of_injOn wit hmaps hinj).trans (card_biUnion_le.trans ?_)
  calc ∑ s, #((list s).biUnion fun w => ball w τ)
      ≤ ∑ _s : S, L * #(ball (1 : Fin n → G) τ) := by
        refine sum_le_sum fun s _ => card_biUnion_le.trans ?_
        simp_rw [card_ball]
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hL s)
    _ = Fintype.card S * L * #(ball (1 : Fin n → G) τ) := by
        rw [sum_const, card_univ, smul_eq_mul, mul_assoc]

omit [Fintype G] [DecidableEq G] in
/-- **A witness determines its visible outputs**: distinct visible tuples have distinct
witnesses. -/
theorem injOn_witness {m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m}
    {P : Finset ({i // i ≠ j} → G)} {wit : ({i // i ≠ j} → G) → Fin n → G}
    (hwit : ∀ u ∈ P, visible W j (wit u) = u) : Set.InjOn wit P := by
  intro u hu u' hu' h
  rw [← hwit u (mem_coe.1 hu), ← hwit u' (mem_coe.1 hu'), h]

/-- **The summary bound** (§6). Let the list of at most `L` seeds be computed from a summary of
`r` bits of the visible tuple (`σ` with values in a type with at most `2^r` elements). If every
visible tuple `u ∈ P` has a witness within `τ` of a seed of its list, then
`|P| ≤ 2^r · L · |Ball(τ)|`. -/
theorem card_visible_le {m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {S : Type*}
    [Fintype S] {r L τ : ℕ} (hS : Fintype.card S ≤ 2 ^ r) (P : Finset ({i // i ≠ j} → G))
    (wit : ({i // i ≠ j} → G) → Fin n → G) (hwit : ∀ u ∈ P, visible W j (wit u) = u)
    (σ : ({i // i ≠ j} → G) → S) (list : S → Finset (Fin n → G)) (hL : ∀ s, #(list s) ≤ L)
    (hnear : ∀ u ∈ P, ∃ w ∈ list (σ u), hammingDist (wit u) w ≤ τ) :
    #P ≤ 2 ^ r * L * #(ball (1 : Fin n → G) τ) :=
  (card_le_of_list_cover P wit (injOn_witness hwit) σ list hL hnear).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS))

end Count

end BallDecoder

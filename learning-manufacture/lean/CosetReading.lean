import HostMap
import ClauseGadget

/-! # The three-letter coset reading: three bits, a weak oracle and five probes on `A₅`

Formalises the finite and algebraic core of a shortcut (the text) that replaces the `60`-answer
bit reading at a site of the note on exact inversion through the ports (its §§2–3: the operation
at a three-to-one site with a readable fourth output, and the reading of the hidden value). A
`3`-cycle `t = (1 2 3)` is fixed once and for all. At the final reading the reader sees the word
with one output erased and a public triplet `g, g t, g t²`, with the promise that the erased
output has a unique completion and that it lies in the triplet. A weak reader only has to accept
the true letter `v` and reject `v t`; on `v t²` it is free. Three calls in cyclic order find `v`
(three bits). At a site, a hidden value `x` predicts the answer `d x⁻¹ h x` to the probe `h`; a
false value `s` is rejected as soon as some probe `h` makes the two predicted answers differ by
an element of order `3`, since a public conjugation `k` brings that difference to `t`. Five
probes suffice for every `s ≠ x`, in both orientations of the site, and four never suffice.

Setting. `G` is a group, `t ∈ G` the shift and `v` the true letter. A weak oracle for `v`
(`WeakOracle t v O`) is `O : G → Bool` with `O v = true` and `O (v t) = false`. The triplet of
`g` is `g, g t, g t²`, indexed by `p : ZMod 3` (`InTriplet t g v`: `v = g t^p`); when `t³ = 1` it
is the left coset `g ⟨t⟩` in `G ⧸ zpowers t`. `decode r` is the index of the `1 → 0` transition
of a cyclic word `r : ZMod 3 → Bool`, and `readTriplet O t g = g t^(decode (i ↦ O (g t^i)))`.
The hypothesis test: queries `q : Q` with oracles `O q`, hypotheses `s : S` predicting the letter
`pred s q`; `s` is accepted (`Accepted O pred s`) iff `O q (pred s q) = true` for every `q`. On
the host map `F_H = hostMap W` (`HostMap.lean`), `g` completes the word `y : Fin m → G` at the
root `j` (`Completes W y j g`) if `y` with its output at `j` replaced by `g` lies in `Im F_H`;
`UniqueCompletion W y j v` says that `v` is the only completion; `conjW k y = (k⁻¹ y_i k)_i`. A
weak reader at `j` (`WeakReader W j t R`) is a weak oracle `R y` for the unique completion of
every word `y` that has one, and a triplet reader (`TripletReader W j t B`) is shown the word, a
triplet and a letter. On `A₅` (`WordGauge.A5`, product `(σ τ)(i) = σ(τ(i))`, `mk5` of
`ClauseGadget.lean`, cycles `c[⋯]` on `Fin 5`, 0-based): `tShift = c[0, 1, 2]` is the text's
`(1 2 3)`, and `probe` lists the text's five probes, 1-based `(3 5 4)`, `(2 3)(4 5)`,
`(1 5 4 3 2)`, `(1 4 5 3 2)`, `(1 4 2 5 3)`, that is `c[2, 4, 3]`, `c[1, 2] * c[3, 4]`,
`c[0, 4, 3, 2, 1]`, `c[0, 3, 4, 2, 1]`, `c[0, 3, 1, 4, 2]` (subtract `1` from every entry).
`bracket h c = h⁻¹ c⁻¹ h c`, and `h` covers `c` (`Covers h c`) if `[h, c]³ = 1` and
`[h, c] ≠ 1`. The answers of the hidden value `x` to the probe `h` are `letterL d x h = d x⁻¹ h x`
(left orientation) and `letterR d x h = x h x⁻¹ d` (right orientation), where `d` is the
minority output before the operation. The queries at a site are the pairs `(i, k)` of a probe
index and a conjugator, `5 · 60` of them, and the candidate of the hypothesis `s` at `(i, k)` is
`candL d s (i, k) = k⁻¹ (d s⁻¹ hᵢ s) k` (`candR` on the right).

Main results
1. The three-bit identity. **`transition_iff`**: if `r p = true` and `r (p + 1) = false`, then
   `p` is the only `i` with `r i = true` and `r (i + 1) = false`, whatever `r (p + 2)` is (the
   answers are a rotation of `100` or `101`); `decode_eq`: the decoder returns it.
2. Weak oracles and triplets. `pow_val_succ`; **`readTriplet_eq`**: for `t³ = 1`, `v` in the
   triplet of `g` and a weak oracle for `v`, the three answers return `v`;
   `readTriplet_eq_of_mk_eq` (the triplet as a coset); `mk_eq_of_inTriplet`,
   `inTriplet_of_mk_eq`: for `t³ = 1` the triplet of `g` is the coset `g ⟨t⟩`; `mk_mul_shift`;
   `weakOracle_of_triplet`: a triplet reader shown the candidate's own triplet is a weak oracle;
   `weakOracle_of_choice`: a chooser of the letter of a triplet gives a weak oracle, `t ≠ 1`
   (with `readTriplet_eq`, the two tasks are the same up to three calls). The hypothesis test:
   `accepted_of_forall_eq` (the true hypothesis passes), `not_accepted_of_forced` (a candidate
   equal to the true letter times `t` is a forced reject), **`accepted_iff`**,
   `setOf_accepted`: if `x` predicts the true letters and every other hypothesis has a forced
   reject, the accepted hypotheses are exactly `{x}`.
3. Conjugation. **`hostMap_conj`**: `F_H(k⁻¹ z k) = k⁻¹ F_H(z) k`; `conjW_inv_conjW`;
   `conjW_mem_range_iff`: conjugation maps `Im F_H` onto itself; `conjW_update`,
   `completes_conj_iff`: completions at a root go to conjugated completions;
   **`uniqueCompletion_conj`**, `uniqueCompletion_conj_iff`, `existsUnique_completes_conj_iff`:
   unique completions, and the promise, are preserved.
4. The site lemma. In every group: `covers_conj` (covering is conjugation-equivariant);
   `letterL_diff`: `(d x⁻¹ h x)⁻¹ (d s⁻¹ h s) = x⁻¹ [h, s x⁻¹] x`, `d` cancels;
   `letterR_diff`: the right orientation, with `[h, s⁻¹ x]`; `shift_of_diff`: a conjugation
   that sends the difference to `t` turns the false candidate into the true letter times `t`.
   On `A₅`: `tShift_pow`, `orderOf_tShift`, `tShift_eq_yRead`; (a) **`probe_cover`**,
   `probe_cover_orderOf`: the five probes cover every `c ≠ 1`; (b) **`conj_tShift`**,
   `conj_tShift_of_orderOf`: every element of order `3` is conjugate to `t`; (c)
   **`card_cosets`**: there are `20` triplets `g ⟨t⟩`; (d) **`site_left`**, **`site_right`**:
   for `s ≠ x` and every `d`, some probe `h` and some `k ∈ A₅` give
   `k⁻¹ (d s⁻¹ h s) k = k⁻¹ (d x⁻¹ h x) k · t`, and the same for `x h x⁻¹ d`; (e) see 7.
5. The reading at a site. **`reading_left`**, **`reading_right`**, `setOf_reading_left`,
   `setOf_reading_right`: with a weak oracle at each query `(i, k)` for the true letter
   `k⁻¹ (d x⁻¹ hᵢ x) k`, the accepted hypotheses are exactly `{x}`.
6. On the host map. `weakReader_of_completes`: a membership test for `Im F_H` is a weak reader;
   `TripletReader.weakReader`; **`reading_host_left`**, **`reading_host_right`**: for a weak
   reader `R` at `j` and words `y i` whose unique completion at `j` is `d x⁻¹ hᵢ x` (resp.
   `x hᵢ x⁻¹ d`), the hypotheses `s` with `R (k⁻¹ (y i) k) (candidate of s at (i, k)) = true`
   for all `300` queries are exactly `{x}`; `reading_host_left_triplet`,
   `reading_host_right_triplet`: the same with a triplet reader.
7. Five is the minimum. Bit masks: `unionMask`, `unionMask_erase`, `noCover` (the search over
   non-decreasing choices of `k` masks), `noCoverAux_sound`, **`noCover_sound`**. Codes:
   `code σ = Σ σ(i) 5^i`, `ev`, `mulC`, `invC`, `bracketC`, `coverC`, with `ev_code`,
   `code_injective`, `code_mul`, `invDigit_code`, `code_inv`, `code_one`, `codeA_bracket`,
   `coverC_of_covers`: covering is read on codes. Tables: `codes` (the `60` codes),
   `coverMasks` (the `38` distinct covering masks, bit `idxC c = 25 c(0) + 5 c(1) + c(2)`),
   `maskIdx`, `maskC`, `fullMask`, `repMasks`; `codeA_mem`, **`maskC_spec`** (the table, over
   `3600` pairs), `maskC_mem`, `maskC_rep`, `fullMask_spec`, `fullMask_lt`, `maskC_spec'`;
   **`noCover_check`** (the search); `no_four_cover_rep`; **`no_four_cover`**: for every
   `h : Fin 4 → A₅` some `c ≠ 1` is covered by no `h i`; **`probe_cover_min`**: five probes
   cover and no four elements do.

Comparison with the text
- Conventions. Mathlib composes `(σ τ)(i) = σ(τ(i))`; the text's cycles are 1-based and the
  conversion is "subtract `1`". The text checks the covering in both composition conventions;
  only Mathlib's is checked here. The order-`3` condition is `w³ = 1 ∧ w ≠ 1` (`Covers`), with
  `orderOf w = 3` as a corollary.
- "The difference has the order of the commutator `[h, s x⁻¹]`" is `letterL_diff`; on the right
  the commutator is `[h, s⁻¹ x]` (`letterR_diff`). Both reduce to the same covering statement
  for `c = s x⁻¹`, resp. `c = s⁻¹ x`, so one table serves both orientations and the text's
  `c ↦ c⁻¹` is not needed.
- "One may try every conjugation": the queries are all pairs `(i, k)`; the true hypothesis
  passes all of them, and each false hypothesis has one forced reject `(i, k)` given by
  `site_left` (or `site_right`). The reader's answers on the other queries of a false
  hypothesis are unconstrained, including off the promise: one forced reject suffices.
- The triplet is the coset of the candidate: in a forced reject the candidate is `v t`, which
  lies in the triplet of the true letter `v` (`mk_mul_shift`), so the promise holds there.
- "No choice of four probes covers" is proved (Part 7), not only checked: the first probe is
  brought to one of the five class representatives of `ClauseGadget.exists_conj_rep` by a
  conjugation (`covers_conj`); permutations are encoded by base-`5` codes whose product and
  inverse are proved compatible, so the `3600` covering evaluations run on natural numbers;
  covering sets are `118`-bit masks, and the search runs over the `5 · 9880` non-decreasing
  triples of the `38` distinct masks. The text's maximum `|Cov(h)| = 25` is not used.
- "Twenty triplets" is `card_cosets`.

Not formalised
- Hosts, the star lemma, the expansion, regrouping and propagation hypotheses, the operation at
  a three-to-one site (that the minority output after the probe operation has the unique
  completion `d x⁻¹ h x`, resp. `x h x⁻¹ d`, enters as the hypothesis `hy`), the protected
  lines, the enumeration of paths and the reconstruction of witnesses.
- Every statement on circuits: their sizes, wiring the twenty triplet readers, the three calls
  of a membership circuit, the reduction to a fixed triplet and a port per size, the control in
  `S₃`, and the open question whether choosing the vertex of a fixed triangle needs
  superpolynomial circuits.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The finite checks are by `decide` and `decide +kernel`: `transition_iff` and `decode_eq` (`8`
words, `3` positions), `probe_cover` (`60 · 5`), `conj_tShift` (`60 · 60`), `codeA_mem` (`60`),
`maskC_spec` (`3600` pairs of codes), `maskC_rep` (`60`), `fullMask_spec` (`118 · 60`) and
`noCover_check` (`5 · 9880` unions of masks).
-/

namespace CosetReading

open Equiv HostMap WordGauge ClauseGadget

/-! ## Part 1. The three-bit identity -/

section ThreeBit

/-- The decoder of a cyclic word of three bits: the index `i` of the `1 → 0` transition
`r i = true`, `r (i + 1) = false`, scanned in the order `0, 1, 2` (`2` if none is found
earlier). -/
def decode (r : ZMod 3 → Bool) : ZMod 3 :=
  if r 0 && !r 1 then 0 else if r 1 && !r 2 then 1 else 2

/-- **The three-bit identity**: if `r p = true` and `r (p + 1) = false`, then `p` is the only
`1 → 0` transition of the cyclic word `r`, whatever `r (p + 2)` is. -/
theorem transition_iff : ∀ (r : ZMod 3 → Bool) (p : ZMod 3), r p = true → r (p + 1) = false →
    ∀ i : ZMod 3, (r i = true ∧ r (i + 1) = false) ↔ i = p := by
  decide

/-- The decoder returns the transition. -/
theorem decode_eq : ∀ (r : ZMod 3 → Bool) (p : ZMod 3), r p = true → r (p + 1) = false →
    decode r = p := by
  decide

end ThreeBit

/-! ## Part 2. Weak oracles, triplets and the hypothesis test -/

section Weak

variable {G : Type*} [Group G]

/-- A weak oracle for the true letter `v` and the shift `t`: it accepts `v` and rejects `v t`;
it is unconstrained elsewhere. -/
def WeakOracle (t v : G) (O : G → Bool) : Prop :=
  O v = true ∧ O (v * t) = false

/-- `v` lies in the triplet `g, g t, g t²`, indexed by `ZMod 3`. -/
def InTriplet (t g v : G) : Prop :=
  ∃ p : ZMod 3, v = g * t ^ p.val

/-- The triplet reading: query `O` on `g, g t, g t²` in cyclic order and return the letter at
the `1 → 0` transition. Three calls. -/
def readTriplet (O : G → Bool) (t g : G) : G :=
  g * t ^ (decode fun i => O (g * t ^ i.val)).val

/-- `t^((i + 1).val) = t^(i.val) t` when `t³ = 1`. -/
theorem pow_val_succ {t : G} (ht : t ^ 3 = 1) (i : ZMod 3) :
    t ^ (i + 1).val = t ^ i.val * t := by
  rw [← pow_succ, pow_eq_pow_mod (i.val + 1) ht, ZMod.val_add, ZMod.val_one]

/-- **The triplet reading is exact**: if `t³ = 1`, the true letter `v` lies in the triplet of
`g` and `O` is a weak oracle for `v`, the three answers return `v`. -/
theorem readTriplet_eq {O : G → Bool} {t g v : G} (ht : t ^ 3 = 1) {p : ZMod 3}
    (hv : v = g * t ^ p.val) (hO : WeakOracle t v O) : readTriplet O t g = v := by
  have h₁ : (fun i : ZMod 3 => O (g * t ^ i.val)) p = true := by
    simp only [← hv]; exact hO.1
  have h₂ : (fun i : ZMod 3 => O (g * t ^ i.val)) (p + 1) = false := by
    simp only [pow_val_succ ht, ← mul_assoc, ← hv]; exact hO.2
  rw [readTriplet, decode_eq _ p h₁ h₂, hv]

/-- A letter of the triplet of `g` lies in the left coset `g ⟨t⟩`. -/
theorem mk_eq_of_inTriplet {t g v : G} (h : InTriplet t g v) :
    (v : G ⧸ Subgroup.zpowers t) = g := by
  obtain ⟨p, rfl⟩ := h
  refine QuotientGroup.eq.2 ?_
  rw [mul_inv_rev, inv_mul_cancel_right]
  exact Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers t _)

/-- Conversely, when `t³ = 1`, the left coset `g ⟨t⟩` is the triplet `g, g t, g t²`. -/
theorem inTriplet_of_mk_eq {t g v : G} (ht : t ^ 3 = 1)
    (h : (v : G ⧸ Subgroup.zpowers t) = g) : InTriplet t g v := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h.symm)
  have h0 : 0 ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
  have h3 : k % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have ht' : t ^ (3 : ℤ) = 1 := by exact_mod_cast ht
  refine ⟨((k % 3).toNat : ZMod 3), ?_⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ← zpow_natCast,
    Int.toNat_of_nonneg h0, ← zpow_eq_zpow_emod k ht', hk, mul_inv_cancel_left]

/-- The triplet reading on a public coset: if `t³ = 1` and `v ∈ g ⟨t⟩`, three calls to a weak
oracle for `v` on `g, g t, g t²` return `v`. -/
theorem readTriplet_eq_of_mk_eq {O : G → Bool} {t g v : G} (ht : t ^ 3 = 1)
    (hv : (v : G ⧸ Subgroup.zpowers t) = g) (hO : WeakOracle t v O) : readTriplet O t g = v := by
  obtain ⟨p, hp⟩ := inTriplet_of_mk_eq ht hv
  exact readTriplet_eq ht hp hO

/-- `v t` lies in the coset of `v`. -/
theorem mk_mul_shift (t v : G) :
    ((v * t : G) : G ⧸ Subgroup.zpowers t) = v := by
  refine QuotientGroup.eq.2 ?_
  rw [mul_inv_rev, inv_mul_cancel_right]
  exact Subgroup.inv_mem _ (Subgroup.mem_zpowers t)

/-- **From a triplet reader to a weak oracle.** A reader `B T c` that is shown the triplet `T`
(a left coset of `⟨t⟩`) and a letter `c`, and on the triplet of the true letter `v` accepts `v`
and rejects `v t`, gives the weak oracle `c ↦ B (c ⟨t⟩) c`. -/
theorem weakOracle_of_triplet {t v : G} {B : G ⧸ Subgroup.zpowers t → G → Bool}
    (h₁ : B v v = true) (h₂ : B v (v * t) = false) :
    WeakOracle t v (fun c => B c c) :=
  ⟨h₁, by simp only [mk_mul_shift]; exact h₂⟩

/-- **From a chooser to a weak oracle.** A chooser `C T` that returns the true letter `v` on its
triplet gives the weak oracle `c ↦ [C (c ⟨t⟩) = c]`, as soon as `t ≠ 1`. With
`readTriplet_eq`, the converse in three calls: choosing the letter of a triplet and the weak
oracle are the same task up to a factor three. -/
theorem weakOracle_of_choice [DecidableEq G] {t v : G} (ht : t ≠ 1)
    {C : G ⧸ Subgroup.zpowers t → G} (hC : C v = v) :
    WeakOracle t v (fun c => decide (C c = c)) := by
  refine ⟨by simp [hC], ?_⟩
  simp only [mk_mul_shift, hC, decide_eq_false_iff_not]
  exact fun h => ht (left_eq_mul.1 h)

variable {Q S : Type*}

/-- **The hypothesis test.** Queries are indexed by `q : Q`, with an oracle `O q`; a hypothesis
`s` predicts the letter `pred s q` at each query, and is accepted iff every query returns
`true`. -/
def Accepted (O : Q → G → Bool) (pred : S → Q → G) (s : S) : Prop :=
  ∀ q, O q (pred s q) = true

/-- The true hypothesis passes: if every candidate is the true letter, it is accepted. -/
theorem accepted_of_forall_eq {t : G} {v : Q → G} {O : Q → G → Bool}
    (hO : ∀ q, WeakOracle t (v q) (O q)) {pred : S → Q → G} {s : S}
    (hs : ∀ q, pred s q = v q) : Accepted O pred s := fun q => by
  rw [hs]; exact (hO q).1

/-- A forced reject: if one candidate of `s` is the true letter times `t`, `s` is rejected. -/
theorem not_accepted_of_forced {t : G} {v : Q → G} {O : Q → G → Bool}
    (hO : ∀ q, WeakOracle t (v q) (O q)) {pred : S → Q → G} {s : S} {q : Q}
    (hq : pred s q = v q * t) : ¬ Accepted O pred s := fun h => by
  have h' := h q
  rw [hq, (hO q).2] at h'
  exact Bool.false_ne_true h'

/-- **The hypothesis test is exact**: if the hypothesis `x` predicts the true letters and every
other hypothesis has a forced reject, `x` is the only accepted hypothesis. -/
theorem accepted_iff {t : G} {v : Q → G} {O : Q → G → Bool}
    (hO : ∀ q, WeakOracle t (v q) (O q)) {pred : S → Q → G} {x : S}
    (hx : ∀ q, pred x q = v q) (hf : ∀ s, s ≠ x → ∃ q, pred s q = v q * t) (s : S) :
    Accepted O pred s ↔ s = x := by
  refine ⟨fun h => ?_, fun h => h ▸ accepted_of_forall_eq hO hx⟩
  by_contra hs
  obtain ⟨q, hq⟩ := hf s hs
  exact not_accepted_of_forced hO hq h

/-- The set form: the accepted hypotheses are exactly `{x}`. -/
theorem setOf_accepted {t : G} {v : Q → G} {O : Q → G → Bool}
    (hO : ∀ q, WeakOracle t (v q) (O q)) {pred : S → Q → G} {x : S}
    (hx : ∀ q, pred x q = v q) (hf : ∀ s, s ≠ x → ∃ q, pred s q = v q * t) :
    {s | Accepted O pred s} = {x} :=
  Set.ext fun s => accepted_iff hO hx hf s

end Weak

/-! ## Part 3. Conjugation equivariance of the host map -/

section Conj

variable {n m : ℕ} {G : Type*} [Group G] {ι : Type*}

/-- Coordinatewise conjugation `y ↦ (k⁻¹ y_i k)_i`. -/
def conjW (k : G) (y : ι → G) : ι → G :=
  fun i => k⁻¹ * y i * k

/-- Conjugating back by `k⁻¹`. -/
theorem conjW_inv_conjW (k : G) (y : ι → G) : conjW k⁻¹ (conjW k y) = y := by
  funext i; simp only [conjW]; group

/-- **Conjugation equivariance**: `F_H(k⁻¹ z k) = k⁻¹ F_H(z) k`, coordinatewise. -/
theorem hostMap_conj (W : Fin m → Fin 3 → Fin n) (z : Fin n → G) (k : G) :
    hostMap W (conjW k z) = conjW k (hostMap W z) := by
  funext j; simp only [hostMap, conjW]; group

/-- Conjugation maps `Im F_H` onto itself. -/
theorem conjW_mem_range_iff (W : Fin m → Fin 3 → Fin n) (k : G) (y : Fin m → G) :
    conjW k y ∈ Set.range (hostMap W) ↔ y ∈ Set.range (hostMap W) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨conjW k⁻¹ z, by rw [hostMap_conj, hz, conjW_inv_conjW]⟩
  · rintro ⟨z, hz⟩
    exact ⟨conjW k z, by rw [hostMap_conj, hz]⟩

/-- `g` completes `y` at the root `j`: the word `y` with its root output replaced by `g` is in
`Im F_H` (the value `y j` is ignored). -/
def Completes (W : Fin m → Fin 3 → Fin n) (y : Fin m → G) (j : Fin m) (g : G) : Prop :=
  Function.update y j g ∈ Set.range (hostMap W)

/-- `v` is the unique completion of `y` at `j`. -/
def UniqueCompletion (W : Fin m → Fin 3 → Fin n) (y : Fin m → G) (j : Fin m) (v : G) : Prop :=
  Completes W y j v ∧ ∀ g, Completes W y j g → g = v

/-- Conjugation commutes with replacing the root output. -/
theorem conjW_update (k : G) (y : Fin m → G) (j : Fin m) (g : G) :
    conjW k (Function.update y j g) = Function.update (conjW k y) j (k⁻¹ * g * k) := by
  funext i
  by_cases h : i = j
  · subst h; simp [conjW]
  · simp [conjW, Function.update_of_ne h]

/-- Completions at a root go to conjugated completions. -/
theorem completes_conj_iff (W : Fin m → Fin 3 → Fin n) (k : G) (y : Fin m → G) (j : Fin m)
    (g : G) : Completes W (conjW k y) j (k⁻¹ * g * k) ↔ Completes W y j g := by
  rw [Completes, Completes, ← conjW_update, conjW_mem_range_iff]

/-- **Unique completions are preserved**: if `v` is the unique completion of `y` at `j`, then
`k⁻¹ v k` is the unique completion of `k⁻¹ y k`. -/
theorem uniqueCompletion_conj {W : Fin m → Fin 3 → Fin n} {y : Fin m → G} {j : Fin m} {v : G}
    (h : UniqueCompletion W y j v) (k : G) :
    UniqueCompletion W (conjW k y) j (k⁻¹ * v * k) := by
  refine ⟨(completes_conj_iff W k y j v).2 h.1, fun g hg => ?_⟩
  have hg' : Completes W y j (k * g * k⁻¹) := by
    rw [← completes_conj_iff W k]
    convert hg using 1
    group
  rw [← h.2 _ hg']
  group

/-- The converse, hence an equivalence. -/
theorem uniqueCompletion_conj_iff {W : Fin m → Fin 3 → Fin n} {y : Fin m → G} {j : Fin m}
    {v k : G} : UniqueCompletion W (conjW k y) j (k⁻¹ * v * k) ↔ UniqueCompletion W y j v := by
  refine ⟨fun h => ?_, fun h => uniqueCompletion_conj h k⟩
  have h' := uniqueCompletion_conj h k⁻¹
  rw [conjW_inv_conjW] at h'
  convert h' using 1
  group

/-- The promise of a unique completion is invariant under conjugation. -/
theorem existsUnique_completes_conj_iff {W : Fin m → Fin 3 → Fin n} {y : Fin m → G}
    {j : Fin m} {k : G} :
    (∃! g, Completes W (conjW k y) j g) ↔ ∃! g, Completes W y j g := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨k * g * k⁻¹, (uniqueCompletion_conj_iff (k := k)).1 ?_⟩
    have e : k⁻¹ * (k * g * k⁻¹) * k = g := by group
    rw [e]
    exact hg
  · rintro ⟨v, hv⟩
    exact ⟨_, uniqueCompletion_conj hv k⟩

end Conj

/-! ## Part 4. The site lemma: group algebra and finite facts on `A₅` -/

section SiteGroup

variable {G : Type*} [Group G]

/-- The bracket `[h, c] = h⁻¹ c⁻¹ h c`. -/
def bracket (h c : G) : G :=
  h⁻¹ * c⁻¹ * h * c

/-- `h` covers `c` if `[h, c]³ = 1` and `[h, c] ≠ 1`, that is `[h, c]` has order `3`. -/
def Covers (h c : G) : Prop :=
  bracket h c ^ 3 = 1 ∧ bracket h c ≠ 1

instance [DecidableEq G] (h c : G) : Decidable (Covers h c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Covering is equivariant under conjugation. -/
theorem covers_conj (u h c : G) : Covers (u * h * u⁻¹) (u * c * u⁻¹) ↔ Covers h c := by
  have e : bracket (u * h * u⁻¹) (u * c * u⁻¹) = u * bracket h c * u⁻¹ := by
    simp only [bracket]; group
  rw [Covers, Covers, e, conj_pow, conj_eq_one_iff, Ne, conj_eq_one_iff]

/-- The letter predicted by the hidden value `x` in the left orientation: `d x⁻¹ h x`. -/
def letterL (d x h : G) : G :=
  d * x⁻¹ * h * x

/-- The letter predicted by the hidden value `x` in the right orientation: `x h x⁻¹ d`. -/
def letterR (d x h : G) : G :=
  x * h * x⁻¹ * d

/-- Left orientation: the two letters differ by a conjugate of `[h, s x⁻¹]`; `d` cancels. -/
theorem letterL_diff (d x s h : G) :
    (letterL d x h)⁻¹ * letterL d s h = x⁻¹ * bracket h (s * x⁻¹) * x := by
  simp only [letterL, bracket]; group

/-- Right orientation: the two letters differ by a conjugate of `[h, s⁻¹ x]`. -/
theorem letterR_diff (d x s h : G) :
    (letterR d x h)⁻¹ * letterR d s h = (x⁻¹ * d)⁻¹ * bracket h (s⁻¹ * x) * (x⁻¹ * d) := by
  simp only [letterR, bracket]; group

/-- **The shift lemma**: if `v⁻¹ a = u⁻¹ w u` and `k₀⁻¹ w k₀ = t`, then conjugation by
`k = u⁻¹ k₀` sends `a` to the conjugate of `v` times `t`. -/
theorem shift_of_diff {v a u w k₀ t : G} (hd : v⁻¹ * a = u⁻¹ * w * u)
    (hk : k₀⁻¹ * w * k₀ = t) :
    (u⁻¹ * k₀)⁻¹ * a * (u⁻¹ * k₀) = (u⁻¹ * k₀)⁻¹ * v * (u⁻¹ * k₀) * t := by
  have ha : a = v * (u⁻¹ * w * u) := by rw [← hd]; group
  rw [ha, ← hk]; group

end SiteGroup

section A5

/-- The fixed shift `t = (1 2 3)` of the text, that is `c[0, 1, 2]` on `Fin 5` (0-based). -/
def tShift : A5 :=
  mk5 c[0, 1, 2]

/-- The five probes of the text, 1-based `(3 5 4)`, `(2 3)(4 5)`, `(1 5 4 3 2)`, `(1 4 5 3 2)`,
`(1 4 2 5 3)`; 0-based `c[2, 4, 3]`, `c[1, 2] * c[3, 4]`, `c[0, 4, 3, 2, 1]`,
`c[0, 3, 4, 2, 1]`, `c[0, 3, 1, 4, 2]`. -/
def probe : Fin 5 → A5 :=
  ![mk5 c[2, 4, 3], mk5 (c[1, 2] * c[3, 4]), mk5 c[0, 4, 3, 2, 1], mk5 c[0, 3, 4, 2, 1],
    mk5 c[0, 3, 1, 4, 2]]

/-- `t³ = 1` and `t ≠ 1`. -/
theorem tShift_pow : tShift ^ 3 = 1 ∧ tShift ≠ 1 := by
  decide

/-- `t` has order `3`. -/
theorem orderOf_tShift : orderOf tShift = 3 :=
  orderOf_eq_prime tShift_pow.1 tShift_pow.2

/-- `t` is the separating constant `(0 1 2)` of `SelfReduction.lean`. -/
theorem tShift_eq_yRead : tShift = SelfReduction.yRead := rfl

/-- **(a) The five probes cover**: for every `c ≠ 1` some probe `h` covers `c`, that is
`[h, c]³ = 1` and `[h, c] ≠ 1`. -/
theorem probe_cover : ∀ c : A5, c ≠ 1 → ∃ i : Fin 5, Covers (probe i) c := by
  decide +kernel

/-- (a), with `orderOf`: `[h, c]` has order `3`. -/
theorem probe_cover_orderOf {c : A5} (hc : c ≠ 1) :
    ∃ i : Fin 5, orderOf (bracket (probe i) c) = 3 := by
  obtain ⟨i, h₁, h₂⟩ := probe_cover c hc
  exact ⟨i, orderOf_eq_prime h₁ h₂⟩

/-- **(b) One class of order `3`**: every `w` with `w³ = 1`, `w ≠ 1` is conjugate to `t`. -/
theorem conj_tShift : ∀ w : A5, w ^ 3 = 1 → w ≠ 1 → ∃ k : A5, k⁻¹ * w * k = tShift := by
  decide +kernel

/-- (b), with `orderOf`. -/
theorem conj_tShift_of_orderOf {w : A5} (hw : orderOf w = 3) :
    ∃ k : A5, k⁻¹ * w * k = tShift := by
  refine conj_tShift w (hw ▸ pow_orderOf_eq_one w) fun h => ?_
  rw [h, orderOf_one] at hw
  exact absurd hw (by norm_num)

/-- **(c) Twenty triplets**: `⟨t⟩` has index `20` in `A₅`, that is `60 / 3` left cosets
`g ⟨t⟩`. -/
theorem card_cosets : Nat.card (A5 ⧸ Subgroup.zpowers tShift) = 20 := by
  have h := (Subgroup.zpowers tShift).card_mul_index
  rw [Nat.card_zpowers, orderOf_tShift, Nat.card_eq_fintype_card, card_alternatingGroup,
    Fintype.card_fin] at h
  rw [← Subgroup.index]
  norm_num [Nat.factorial] at h
  omega

/-- **(d) The site lemma, left orientation** (answers `d x⁻¹ h x`): for `s ≠ x` and any `d`,
some probe `h` and some `k` make the conjugated candidate of `s` equal to the conjugated true
letter times `t`. -/
theorem site_left (d x s : A5) (hs : s ≠ x) : ∃ i : Fin 5, ∃ k : A5,
    k⁻¹ * letterL d s (probe i) * k = k⁻¹ * letterL d x (probe i) * k * tShift := by
  obtain ⟨i, hi⟩ := probe_cover_orderOf (mul_inv_eq_one.not.2 hs)
  obtain ⟨k₀, hk₀⟩ := conj_tShift_of_orderOf hi
  exact ⟨i, x⁻¹ * k₀, by
    simpa only [inv_inv] using shift_of_diff (letterL_diff d x s (probe i)) hk₀⟩

/-- **(d) The site lemma, right orientation** (answers `x h x⁻¹ d`). -/
theorem site_right (d x s : A5) (hs : s ≠ x) : ∃ i : Fin 5, ∃ k : A5,
    k⁻¹ * letterR d s (probe i) * k = k⁻¹ * letterR d x (probe i) * k * tShift := by
  have hc : s⁻¹ * x ≠ 1 := fun h => hs (inv_mul_eq_one.1 h)
  obtain ⟨i, hi⟩ := probe_cover_orderOf hc
  obtain ⟨k₀, hk₀⟩ := conj_tShift_of_orderOf hi
  exact ⟨i, (x⁻¹ * d)⁻¹ * k₀, shift_of_diff (letterR_diff d x s (probe i)) hk₀⟩

end A5

/-! ## Part 5. The reading at a site -/

section Reading

/-- The candidate of the hypothesis `s` at the query `(i, k)`, left orientation:
`k⁻¹ (d s⁻¹ hᵢ s) k`. -/
def candL (d s : A5) (q : Fin 5 × A5) : A5 :=
  q.2⁻¹ * letterL d s (probe q.1) * q.2

/-- The candidate of the hypothesis `s` at the query `(i, k)`, right orientation:
`k⁻¹ (s hᵢ s⁻¹ d) k`. -/
def candR (d s : A5) (q : Fin 5 × A5) : A5 :=
  q.2⁻¹ * letterR d s (probe q.1) * q.2

/-- **The reading at a site, left orientation**: with a weak oracle at each query `(i, k)` for
the true letter `k⁻¹ (d x⁻¹ hᵢ x) k`, the accepted hypotheses are exactly `{x}`. -/
theorem reading_left (d x : A5) {O : Fin 5 × A5 → A5 → Bool}
    (hO : ∀ q, WeakOracle tShift (candL d x q) (O q)) (s : A5) :
    Accepted O (candL d) s ↔ s = x :=
  accepted_iff hO (fun _ => rfl) (fun s hs => by
    obtain ⟨i, k, h⟩ := site_left d x s hs
    exact ⟨(i, k), h⟩) s

/-- **The reading at a site, right orientation.** -/
theorem reading_right (d x : A5) {O : Fin 5 × A5 → A5 → Bool}
    (hO : ∀ q, WeakOracle tShift (candR d x q) (O q)) (s : A5) :
    Accepted O (candR d) s ↔ s = x :=
  accepted_iff hO (fun _ => rfl) (fun s hs => by
    obtain ⟨i, k, h⟩ := site_right d x s hs
    exact ⟨(i, k), h⟩) s

/-- The set form, left orientation. -/
theorem setOf_reading_left (d x : A5) {O : Fin 5 × A5 → A5 → Bool}
    (hO : ∀ q, WeakOracle tShift (candL d x q) (O q)) :
    {s | Accepted O (candL d) s} = {x} :=
  Set.ext fun s => reading_left d x hO s

/-- The set form, right orientation. -/
theorem setOf_reading_right (d x : A5) {O : Fin 5 × A5 → A5 → Bool}
    (hO : ∀ q, WeakOracle tShift (candR d x q) (O q)) :
    {s | Accepted O (candR d) s} = {x} :=
  Set.ext fun s => reading_right d x hO s

end Reading

/-! ## Part 6. The reading on the host map -/

section Host

variable {n m : ℕ} {G : Type*} [Group G]

/-- A weak reader at the root `j`: on every word `y` whose root has a unique completion `v`, it
accepts `v` and rejects `v t`. Off this promise it is unconstrained. -/
def WeakReader (W : Fin m → Fin 3 → Fin n) (j : Fin m) (t : G)
    (R : (Fin m → G) → G → Bool) : Prop :=
  ∀ y v, UniqueCompletion W y j v → WeakOracle t v (R y)

/-- A triplet reader at the root `j`, shown the word and the triplet of the candidate (a left
coset of `⟨t⟩`), accepts the unique completion and rejects its product by `t`. -/
def TripletReader (W : Fin m → Fin 3 → Fin n) (j : Fin m) (t : G)
    (B : (Fin m → G) → G ⧸ Subgroup.zpowers t → G → Bool) : Prop :=
  ∀ y v, UniqueCompletion W y j v → B y v v = true ∧ B y v (v * t) = false

/-- A membership test is a weak reader: if `R y c = true` exactly when `c` completes `y` at `j`,
then on a unique completion `v` it accepts `v` and rejects `v t`, for `t ≠ 1`. -/
theorem weakReader_of_completes {W : Fin m → Fin 3 → Fin n} {j : Fin m} {t : G} (ht : t ≠ 1)
    {R : (Fin m → G) → G → Bool} (hR : ∀ y c, R y c = true ↔ Completes W y j c) :
    WeakReader W j t R := fun y v hv => by
  refine ⟨(hR y v).2 hv.1, ?_⟩
  cases h : R y (v * t)
  · rfl
  · exact absurd (hv.2 _ ((hR y _).1 h)) fun e => ht (left_eq_mul.1 e.symm)

/-- A triplet reader gives a weak reader, `c ↦ B y (c ⟨t⟩) c`. -/
theorem TripletReader.weakReader {W : Fin m → Fin 3 → Fin n} {j : Fin m} {t : G}
    {B : (Fin m → G) → G ⧸ Subgroup.zpowers t → G → Bool} (hB : TripletReader W j t B) :
    WeakReader W j t (fun y c => B y c c) := fun y v hv =>
  weakOracle_of_triplet (hB y v hv).1 (hB y v hv).2

/-- **The reading on the host, left orientation.** Let `R` be a weak reader at the root `j` for
`t = (1 2 3)`, and let `y i` (one word per probe) have the unique completion `d x⁻¹ hᵢ x` at
`j`. Query `R` on the conjugated words `k⁻¹ (y i) k` with the candidate `k⁻¹ (d s⁻¹ hᵢ s) k`
of each hypothesis `s`, for the `5 × 60` queries `(i, k)`: the hypotheses accepted by all
their queries are exactly `{x}`. -/
theorem reading_host_left {W : Fin m → Fin 3 → Fin n} {j : Fin m}
    {R : (Fin m → A5) → A5 → Bool} (hR : WeakReader W j tShift R) (d x : A5)
    (y : Fin 5 → Fin m → A5) (hy : ∀ i, UniqueCompletion W (y i) j (letterL d x (probe i)))
    (s : A5) :
    (∀ q : Fin 5 × A5, R (conjW q.2 (y q.1)) (candL d s q) = true) ↔ s = x :=
  reading_left d x (O := fun q => R (conjW q.2 (y q.1)))
    (fun q => hR _ _ (uniqueCompletion_conj (hy q.1) q.2)) s

/-- **The reading on the host, right orientation**: the same with the words `y i` of unique
completion `x hᵢ x⁻¹ d`. -/
theorem reading_host_right {W : Fin m → Fin 3 → Fin n} {j : Fin m}
    {R : (Fin m → A5) → A5 → Bool} (hR : WeakReader W j tShift R) (d x : A5)
    (y : Fin 5 → Fin m → A5) (hy : ∀ i, UniqueCompletion W (y i) j (letterR d x (probe i)))
    (s : A5) :
    (∀ q : Fin 5 × A5, R (conjW q.2 (y q.1)) (candR d s q) = true) ↔ s = x :=
  reading_right d x (O := fun q => R (conjW q.2 (y q.1)))
    (fun q => hR _ _ (uniqueCompletion_conj (hy q.1) q.2)) s

/-- The reading with a triplet reader, left orientation: each query shows the reader the
conjugated word, the triplet of the candidate and the candidate. -/
theorem reading_host_left_triplet {W : Fin m → Fin 3 → Fin n} {j : Fin m}
    {B : (Fin m → A5) → A5 ⧸ Subgroup.zpowers tShift → A5 → Bool}
    (hB : TripletReader W j tShift B) (d x : A5) (y : Fin 5 → Fin m → A5)
    (hy : ∀ i, UniqueCompletion W (y i) j (letterL d x (probe i))) (s : A5) :
    (∀ q : Fin 5 × A5, B (conjW q.2 (y q.1)) (candL d s q) (candL d s q) = true) ↔ s = x :=
  reading_host_left hB.weakReader d x y hy s

/-- The reading with a triplet reader, right orientation. -/
theorem reading_host_right_triplet {W : Fin m → Fin 3 → Fin n} {j : Fin m}
    {B : (Fin m → A5) → A5 ⧸ Subgroup.zpowers tShift → A5 → Bool}
    (hB : TripletReader W j tShift B) (d x : A5) (y : Fin 5 → Fin m → A5)
    (hy : ∀ i, UniqueCompletion W (y i) j (letterR d x (probe i))) (s : A5) :
    (∀ q : Fin 5 × A5, B (conjW q.2 (y q.1)) (candR d s q) (candR d s q) = true) ↔ s = x :=
  reading_host_right hB.weakReader d x y hy s

end Host

/-! ## Part 7. Five is the minimum: no four elements cover -/

section Masks

/-- The union `m₁ ||| ⋯ ||| m_k` of a list of bit masks. -/
def unionMask (M : List ℕ) : ℕ :=
  M.foldr (· ||| ·) 0

/-- Taking one mask out of the union. -/
theorem unionMask_erase {a : ℕ} : ∀ {M : List ℕ}, a ∈ M → unionMask M = a ||| unionMask (M.erase a)
  | [], h => absurd h List.not_mem_nil
  | b :: M, h => by
    by_cases hb : b = a
    · subst hb
      simp [unionMask]
    · have ha : a ∈ M := (List.mem_cons.1 h).resolve_left (Ne.symm hb)
      have ih := unionMask_erase ha
      rw [List.erase_cons_tail (by simpa using hb)]
      simp only [unionMask, List.foldr_cons] at ih ⊢
      rw [ih, ← Nat.or_assoc, Nat.or_comm b a, Nat.or_assoc]

/-- One step of the search: pick the next mask among `a :: L` (kept for later picks) or drop
`a`. -/
def noCoverAux (f : ℕ → List ℕ → Bool) (U : ℕ) : List ℕ → Bool
  | [] => true
  | a :: L => f (U ||| a) (a :: L) && noCoverAux f U L

/-- `noCover full k U L`: for every choice of `k` masks of `L` with repetition (enumerated as
non-decreasing sequences of positions), `U` and these masks do not cover `full`. -/
def noCover (full : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, U, _ => full &&& U != full
  | k + 1, U, L => noCoverAux (noCover full k) U L

/-- Soundness of one step of the search, by induction on the list. -/
theorem noCoverAux_sound (full k : ℕ)
    (ih : ∀ (U : ℕ) (L : List ℕ), noCover full k U L = true → ∀ M : List ℕ, M.length = k →
      (∀ x ∈ M, x ∈ L) → full &&& (U ||| unionMask M) ≠ full) :
    ∀ (L : List ℕ) (U : ℕ), noCoverAux (noCover full k) U L = true → ∀ M : List ℕ,
      M.length = k + 1 → (∀ x ∈ M, x ∈ L) → full &&& (U ||| unionMask M) ≠ full
  | [], _, _, M, hM, hML => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := M) (by omega)
    exact absurd (hML x hx) List.not_mem_nil
  | a :: L, U, h, M, hM, hML => by
    simp only [noCoverAux, Bool.and_eq_true] at h
    by_cases ha : a ∈ M
    · have h' := ih (U ||| a) (a :: L) h.1 (M.erase a)
        (by rw [List.length_erase_of_mem ha, hM]; rfl)
        (fun x hx => hML x (List.mem_of_mem_erase hx))
      rwa [unionMask_erase ha, ← Nat.or_assoc]
    · refine noCoverAux_sound full k ih L U h.2 M hM fun x hx => ?_
      rcases List.mem_cons.1 (hML x hx) with rfl | h'
      · exact absurd hx ha
      · exact h'

/-- **Soundness of the search**: if `noCover full k U L` holds, no `k` masks of `L` cover `full`
together with `U`. -/
theorem noCover_sound (full : ℕ) : ∀ (k U : ℕ) (L : List ℕ), noCover full k U L = true →
    ∀ M : List ℕ, M.length = k → (∀ x ∈ M, x ∈ L) → full &&& (U ||| unionMask M) ≠ full
  | 0, U, L, h, M, hM, _ => by
    rw [List.length_eq_zero_iff.1 hM]
    simpa [unionMask, noCover] using h
  | k + 1, _, _, h, M, hM, hML => noCoverAux_sound full k (noCover_sound full k) _ _ h M hM hML

end Masks

section Codes

/-- The base-`5` digit `i` of `n`. -/
def ev (n i : ℕ) : ℕ :=
  n / 5 ^ i % 5

/-- The code `σ(0) + 5 σ(1) + 25 σ(2) + 125 σ(3) + 625 σ(4)` of a permutation of `Fin 5`. -/
def code (σ : Perm (Fin 5)) : ℕ :=
  (σ 0 : ℕ) + 5 * (σ 1 : ℕ) + 25 * (σ 2 : ℕ) + 125 * (σ 3 : ℕ) + 625 * (σ 4 : ℕ)

/-- The product on codes: `(a b)(i) = a(b(i))`. -/
def mulC (a b : ℕ) : ℕ :=
  ev a (ev b 0) + 5 * ev a (ev b 1) + 25 * ev a (ev b 2) + 125 * ev a (ev b 3) +
    625 * ev a (ev b 4)

/-- The preimage of `i` under the code `a`: the first digit position holding `i`. -/
def invDigit (a i : ℕ) : ℕ :=
  if ev a 0 = i then 0 else if ev a 1 = i then 1 else if ev a 2 = i then 2 else
    if ev a 3 = i then 3 else 4

/-- The inverse on codes. -/
def invC (a : ℕ) : ℕ :=
  invDigit a 0 + 5 * invDigit a 1 + 25 * invDigit a 2 + 125 * invDigit a 3 + 625 * invDigit a 4

/-- The bracket on codes. -/
def bracketC (a b : ℕ) : ℕ :=
  mulC (mulC (mulC (invC a) (invC b)) a) b

/-- Covering on codes (`2930` is the code of `1`). -/
def coverC (a b : ℕ) : Bool :=
  mulC (mulC (bracketC a b) (bracketC a b)) (bracketC a b) == 2930 && bracketC a b != 2930

/-- The digits of a code are the images. -/
theorem ev_code (σ : Perm (Fin 5)) (i : Fin 5) : ev (code σ) i = σ i := by
  have h₀ := (σ 0).is_lt
  have h₁ := (σ 1).is_lt
  have h₂ := (σ 2).is_lt
  have h₃ := (σ 3).is_lt
  have h₄ := (σ 4).is_lt
  fin_cases i <;> simp only [ev, code] <;> norm_num <;> omega

/-- A permutation is determined by its code. -/
theorem code_injective : Function.Injective code := fun σ τ h => by
  ext i
  have h' := congrArg (fun n => ev n i) h
  simp only [ev_code] at h'
  exact h'

/-- The code of a product. -/
theorem code_mul (σ τ : Perm (Fin 5)) : code (σ * τ) = mulC (code σ) (code τ) := by
  have e : ∀ i : Fin 5, ev (code σ) (ev (code τ) i) = ((σ * τ) i : ℕ) := fun i => by
    rw [ev_code, ev_code, Perm.mul_apply]
  have e₀ : ev (code σ) (ev (code τ) 0) = ((σ * τ) 0 : ℕ) := e 0
  have e₁ : ev (code σ) (ev (code τ) 1) = ((σ * τ) 1 : ℕ) := e 1
  have e₂ : ev (code σ) (ev (code τ) 2) = ((σ * τ) 2 : ℕ) := e 2
  have e₃ : ev (code σ) (ev (code τ) 3) = ((σ * τ) 3 : ℕ) := e 3
  have e₄ : ev (code σ) (ev (code τ) 4) = ((σ * τ) 4 : ℕ) := e 4
  rw [mulC, e₀, e₁, e₂, e₃, e₄, code]

/-- The digit `i` of the inverse is the preimage of `i`. -/
theorem invDigit_code (σ : Perm (Fin 5)) (i : Fin 5) : invDigit (code σ) i = (σ⁻¹ i : ℕ) := by
  have key : ∀ j : Fin 5, ev (code σ) j = (i : ℕ) ↔ j = σ⁻¹ i := fun j => by
    rw [ev_code, Fin.val_inj, Perm.eq_inv_iff_eq]
  have k₀ : ev (code σ) 0 = (i : ℕ) ↔ (0 : Fin 5) = σ⁻¹ i := key 0
  have k₁ : ev (code σ) 1 = (i : ℕ) ↔ (1 : Fin 5) = σ⁻¹ i := key 1
  have k₂ : ev (code σ) 2 = (i : ℕ) ↔ (2 : Fin 5) = σ⁻¹ i := key 2
  have k₃ : ev (code σ) 3 = (i : ℕ) ↔ (3 : Fin 5) = σ⁻¹ i := key 3
  simp only [invDigit, k₀, k₁, k₂, k₃]
  generalize σ⁻¹ i = k
  fin_cases k <;> rfl

/-- The code of an inverse. -/
theorem code_inv (σ : Perm (Fin 5)) : code σ⁻¹ = invC (code σ) := by
  have e₀ : invDigit (code σ) 0 = (σ⁻¹ 0 : ℕ) := invDigit_code σ 0
  have e₁ : invDigit (code σ) 1 = (σ⁻¹ 1 : ℕ) := invDigit_code σ 1
  have e₂ : invDigit (code σ) 2 = (σ⁻¹ 2 : ℕ) := invDigit_code σ 2
  have e₃ : invDigit (code σ) 3 = (σ⁻¹ 3 : ℕ) := invDigit_code σ 3
  have e₄ : invDigit (code σ) 4 = (σ⁻¹ 4 : ℕ) := invDigit_code σ 4
  rw [invC, e₀, e₁, e₂, e₃, e₄, code]

/-- The code of `1`. -/
theorem code_one : code 1 = 2930 := rfl

/-- The code of an element of `A₅`. -/
def codeA (g : A5) : ℕ :=
  code (g : Perm (Fin 5))

/-- The code of a bracket. -/
theorem codeA_bracket (h c : A5) : codeA (bracket h c) = bracketC (codeA h) (codeA c) := by
  simp only [codeA, bracket, bracketC, Subgroup.coe_mul, Subgroup.coe_inv, code_mul, code_inv]

/-- Covering is read on codes. -/
theorem coverC_of_covers {h c : A5} (hc : Covers h c) : coverC (codeA h) (codeA c) = true := by
  have e₃ : mulC (mulC (bracketC (codeA h) (codeA c)) (bracketC (codeA h) (codeA c)))
      (bracketC (codeA h) (codeA c)) = 2930 := by
    rw [← codeA_bracket, codeA, ← code_mul, ← code_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul,
      ← pow_three', hc.1, Subgroup.coe_one, code_one]
  have e₁ : bracketC (codeA h) (codeA c) ≠ 2930 := by
    rw [← codeA_bracket, codeA, ← code_one]
    exact fun h' => hc.2 (Subtype.ext (code_injective h'))
  simp [coverC, e₃, e₁]

/-- The bit index `25 c(0) + 5 c(1) + c(2) < 118` of a code; it is injective on `A₅`, since the
images of `0, 1, 2` fix an even permutation of `Fin 5`. -/
def idxC (n : ℕ) : ℕ :=
  25 * ev n 0 + 5 * ev n 1 + ev n 2

def codes : List ℕ :=
  [194, 222, 238, 298, 334, 366, 414, 446, 482, 542, 558, 586, 698, 714, 742, 894, 970, 978, 1022,
   1054, 1110, 1138, 1190, 1202, 1294, 1346, 1358, 1398, 1454, 1490, 1634, 1670, 1726, 1766, 1778,
   1830, 1922, 1934, 1986, 2014, 2070, 2102, 2146, 2154, 2230, 2382, 2410, 2426, 2538, 2566, 2582,
   2642, 2678, 2710, 2758, 2790, 2826, 2886, 2902, 2930]

/-- The `38` distinct covering masks. -/
def coverMasks : List ℕ :=
  [0, 17747109234331742360755494715392, 1310750818560235274793307762343936,
  1462868836262699132484993211828992, 2961231841501189545612404094214144,
  4269645369573553002163054055654144, 11738563498280831999829321124620288,
  11860376724478222612972690538570496, 11895752079849698256707173543403520,
  42839142917969699634631962257801216, 42877053556109128869808382538678272,
  44306963476079784884239462159089664, 44307082259690063722121754142853120,
  51928316525621655078670822023512064, 52260242874994333330400465037370112,
  53221122086335932228917077352121088, 83089585319139093422974513757421568,
  83127496013641072785360265811608320, 84704453378990216876705602529657600,
  84704572183831075147699750153748480, 93471564506166937453255719437600768,
  93623880790273339408277490246877184, 97358181361995879919978234138159104,
  124663454481077041021467911010724608, 124784990449583026837148184351432704,
  124820643140243833552035953749729280, 127576357066600964093059928059693056,
  134999837783129344448046162318985984, 166640317000495390302071227135633408,
  168754758157628203565618541268901888, 176581272539435615411951151906160640,
  176581272596936367165216777312403456, 178323064083670109107961481883435008,
  179149572270334290267182186658548480, 210295628811486775083281862688899840,
  249719563004610329193421261972194048, 292076879730598418169641183524626432,
  305592610048997018100857880396693504]

/-- The position in `coverMasks` of the mask of the element of index `idxC`. -/
def maskIdx : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 11, 0, 37, 21, 0, 37, 10, 0, 31, 0, 21, 10, 19, 0, 0, 0, 27, 18,
  15, 0, 0, 0, 0, 0, 3, 0, 0, 7, 35, 5, 0, 17, 0, 23, 34, 0, 14, 33, 0, 0, 3, 0, 34, 5, 20, 0, 0,
  13, 36, 0, 0, 0, 0, 0, 30, 25, 0, 0, 26, 16, 32, 0, 6, 0, 0, 35, 17, 0, 33, 13, 0, 22, 0, 9, 32,
  12, 0, 0, 8, 0, 0, 0, 0, 0, 26, 24, 2, 0, 0, 0, 7, 14, 23, 0, 36, 0, 22, 29, 0, 25, 28, 0, 24, 0,
  6, 8, 4]

/-- The `59` bits `idxC (codeA c)`, `c ≠ 1`. -/
def fullMask : ℕ :=
  305592808256847227197155989640669952

/-- The masks of the five class representatives `IsRep`. -/
def repMasks : List ℕ :=
  [0, 1462868836262699132484993211828992, 11860376724478222612972690538570496,
  84704453378990216876705602529657600, 127576357066600964093059928059693056]

/-- The covering mask of a code. -/
def maskC (a : ℕ) : ℕ :=
  coverMasks.getD (maskIdx.getD (idxC a) 0) 0

/-- The `60` codes of `A₅`. -/
theorem codeA_mem : ∀ g : A5, codeA g ∈ codes := by
  decide +kernel

/-- **The covering table is correct** (`3600` pairs, on codes). -/
theorem maskC_spec : ∀ a ∈ codes, ∀ b ∈ codes, coverC a b = true →
    (maskC a).testBit (idxC b) = true := by
  decide +kernel

/-- Every mask is one of the `38` covering masks. -/
theorem maskC_mem : ∀ a ∈ codes, maskC a ∈ coverMasks := by
  decide +kernel

/-- The masks of the class representatives. -/
theorem maskC_rep : ∀ r : A5, IsRep r → maskC (codeA r) ∈ repMasks := by
  decide +kernel

/-- The bits of `fullMask` are indices of elements `c ≠ 1`. -/
theorem fullMask_spec : ∀ b < 118, fullMask.testBit b = true →
    ∃ c : A5, c ≠ 1 ∧ idxC (codeA c) = b := by
  decide +kernel

/-- `fullMask` has at most `118` bits. -/
theorem fullMask_lt : fullMask < 2 ^ 118 := by
  decide

/-- **The finite search**: with the first mask among the five class representatives, no three
covering masks complete a cover (sorted triples, `5 · 9880` unions). -/
theorem noCover_check : repMasks.all (fun m => noCover fullMask 3 m coverMasks) = true := by
  decide +kernel

/-- The covering table, on `A₅`: if `h` covers `c`, bit `idxC (codeA c)` of the mask of `h` is
set. -/
theorem maskC_spec' {h c : A5} (hc : Covers h c) :
    (maskC (codeA h)).testBit (idxC (codeA c)) = true :=
  maskC_spec _ (codeA_mem h) _ (codeA_mem c) (coverC_of_covers hc)

/-- No four elements cover when the first one is a class representative. -/
theorem no_four_cover_rep {r h₂ h₃ h₄ : A5} (hr : IsRep r)
    (hcov : ∀ c : A5, c ≠ 1 → Covers r c ∨ Covers h₂ c ∨ Covers h₃ c ∨ Covers h₄ c) : False := by
  have hne := noCover_sound fullMask 3 (maskC (codeA r)) coverMasks
    (List.all_eq_true.1 noCover_check _ (maskC_rep r hr))
    [maskC (codeA h₂), maskC (codeA h₃), maskC (codeA h₄)] rfl
    (by simp [maskC_mem _ (codeA_mem _)])
  refine hne (Nat.eq_of_testBit_eq fun b => ?_)
  rw [Nat.testBit_and]
  cases hb : fullMask.testBit b
  · rfl
  · have hb' : b < 118 := by
      have := Nat.ge_two_pow_of_testBit hb
      have h2 : 2 ^ b < 2 ^ 118 := lt_of_le_of_lt this fullMask_lt
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
    obtain ⟨c, hc1, rfl⟩ := fullMask_spec b hb' hb
    simp only [unionMask, List.foldr_cons, List.foldr_nil, Nat.or_zero, Nat.testBit_or,
      Bool.true_and]
    rcases hcov c hc1 with h | h | h | h <;> simp [maskC_spec' h]

/-- **(e) No four elements cover**: for any `h₀, h₁, h₂, h₃ ∈ A₅` some `c ≠ 1` is covered by none
of them. With `probe_cover`, five probes is the minimum. -/
theorem no_four_cover (h : Fin 4 → A5) : ∃ c : A5, c ≠ 1 ∧ ∀ i, ¬ Covers (h i) c := by
  by_contra hne
  have hcon : ∀ c : A5, c ≠ 1 → ∃ i, Covers (h i) c := fun c hc => by
    by_contra h'
    exact hne ⟨c, hc, fun i hi => h' ⟨i, hi⟩⟩
  obtain ⟨u, hu⟩ := exists_conj_rep (h 0)
  refine no_four_cover_rep (h₂ := u * h 1 * u⁻¹) (h₃ := u * h 2 * u⁻¹) (h₄ := u * h 3 * u⁻¹) hu
    fun c hc => ?_
  have hc' : u⁻¹ * c * u ≠ 1 := fun h' => hc (by
    rw [show c = u * (u⁻¹ * c * u) * u⁻¹ by group, h', mul_one, mul_inv_cancel])
  have e : c = u * (u⁻¹ * c * u) * u⁻¹ := by group
  obtain ⟨i, hi⟩ := hcon _ hc'
  rw [e, covers_conj, covers_conj, covers_conj, covers_conj]
  fin_cases i
  exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr (Or.inl hi)), Or.inr (Or.inr (Or.inr hi))]

/-- **Five is the minimum**: the five probes cover every `c ≠ 1`, and no four elements of `A₅`
do. -/
theorem probe_cover_min :
    (∀ c : A5, c ≠ 1 → ∃ i : Fin 5, Covers (probe i) c) ∧
      ∀ h : Fin 4 → A5, ∃ c : A5, c ≠ 1 ∧ ∀ i, ¬ Covers (h i) c :=
  ⟨probe_cover, no_four_cover⟩

end Codes

end CosetReading

import TwoWorlds

/-! # Unique completions: one bit of the erased root output

Companion of `TwoWorlds.lean`. There the root output of the host map `F_H = hostMap W`
(`HostMap.lean`) is erased; the visible outputs may leave it undetermined (two honest completions,
Part 1), and Part 2 restricts the question to two candidate values. Here the promise is that the
visible outputs determine the erased output, and the task is to compute one bit of it. A circuit
that decides membership in `Im F_H` on one-hot inputs solves this task at a cost of `|G|` pinned
copies and `|G|` OR gates, so a bit lower bound for a family of hosts implies the image lower
bound `ImageLowerBoundHost` of `ImageBridge.lean`, and over `A₅` it refutes `NativeInPpoly`
through `spine_image_a5`.

Setting. `G` is a finite group with decidable equality, `W : Fin m → Fin 3 → Fin n` are the scopes
of a host with `n` variables and `m` constraints, `j : Fin m` is the root and `b : G → Bool` is a
bit. For a visible tuple `u : {i // i ≠ j} → G`, a value `g` is an honest completion of `u` if
`extRoot j u g ∈ Im F_H` (`TwoWorlds.extRoot`). The unique-completion promise is
`Π = uniquePromise W j = {u | ∃! g, extRoot j u g ∈ Im F_H}`: the honest visible tuples whose
visible outputs force a unique value of the erased output. For `hu : u ∈ Π`, `completion hu` is
that value (`Classical.choose`). A function `F : ({i // i ≠ j} × G → Bool) → Bool` of the one-hot
encoding `visHot u` of the visible coordinates (`TwoWorlds.visHot`) solves the bit on `Π`
(`SolvesBit W j b F`) if `F (visHot u) = b (completion hu)` for every `u ∈ Π`. The circuit model
is that of `ImageBridge.lean`: `CircuitSizeLE` (straight-line programs over AND, OR, NOT,
`SpineProof.lean`), with `CircuitSizeLE.subst` for the pinning substitution
`TwoWorlds.pinSubst j g`, which fixes the one-hot bits of the root to the encoding of `g`.

Main results
1. Circuits. `circuitSizeLE_false` : the constant `false` has size `1`; `circuitSizeLE_or` : the
   OR of programs of sizes `s` and `t` has size `s + t + 1` (the two programs side by side,
   `SpineProof.nseq_append`, and one OR gate). `orOver S φ` is the OR of the `φ i`, `i ∈ S`;
   `circuitSizeLE_orOver` : size `|S| s + |S|` for `S` nonempty; `circuitSizeLE_orOver_card` :
   size `|ι| s + |ι|` for every `S : Finset ι`.
2. The promise. `completion_spec`, `completion_unique`; `completion_visible` : if the visible
   tuple of `z` lies in `Π`, its completion is the root output of `z`; `solvesBit_iff` : the
   same condition without the dependent completion.
3. **`bit_of_membership`** : if `f` has a circuit of size `s` and decides membership in `Im F_H`
   on every one-hot input (as in `ImageLowerBoundHost`), then `bitCircuit j b f`, the OR over the
   `g` with `b g = true` of `f ∘ (pinSubst j g).apply`, has a circuit of size `|G| s + |G|` and
   solves the bit on `Π`: on `Π` exactly one `g` completes `u`, so exactly the copy of that `g`
   fires. `exists_bit_circuit` (non-vacuity).
4. Families. `BitLowerBoundHost G n m W j b` : for every degree `e`, some member has no circuit of
   size `(n i + m i + 2)^e` on its visible coordinates that solves its bit on its promise.
   `size_shift` : `|G| X^e + |G| ≤ X^(e + c)` for `X ≥ 2` and `2 |G| ≤ 2^c`;
   `BitLowerBoundHost.toImageLowerBoundHost_of_shift`;
   **`BitLowerBoundHost.toImageLowerBoundHost`** (shift `c = |G| + 1`); `spine_bit_host`.
5. `A₅`. `BitLowerBoundHost.toImageLowerBoundHost_a5` (shift `7`, since
   `60 X^e + 60 ≤ 120 X^e ≤ X^(e + 7)` for `X ≥ 2`); `BitMissingLowerBound` : some family of `A₅`
   hosts, roots and bits satisfies `BitLowerBoundHost`;
   `BitMissingLowerBound.toImageMissingLowerBound`, **`spine_bit_a5`** : it refutes
   `NativeInPpoly`.
6. Off the promise. `bit_predictor_floor` : under the frame of `TwoWorlds` Part 1, if the bit
   separates the two root outputs, every predictor of the bit from the visible tuple misses on
   one of the two draws; `visible_not_mem_uniquePromise` : over `A₅` the two-world tuple of
   Part 1 is not in `Π`.

Remarks
- **Sufficient, not known to be equivalent.** A bit lower bound on unique completions is
  sufficient for the membership lower bound `ImageLowerBoundHost` (a membership circuit gives a
  bit solver, `bit_of_membership`). It is not known to be equivalent to it: the converse is
  neither proved nor claimed, since a bit solver is constrained only on `Π`, reads only the
  visible coordinates and outputs one bit of the completion, and no reduction from membership to
  the bit problem is known. The bit lower bound remains open.
- **The promise is part of the statement.** Off the promise an error floor of `1/|G|^n` is
  unavoidable for every predictor: on the two-world tuples of `TwoWorlds` Part 1 every function
  of the visible tuple, of any complexity, misses the root output on one of two draws
  (`TwoWorlds.predictor_floor`), an event of probability at least `1/|G|^n` under the uniform law
  on `G^n` (`TwoWorlds.err_prob_ge`); for a bit that separates the two root outputs the same
  holds for the bit (`bit_predictor_floor`). Such tuples are not in `Π`
  (`visible_not_mem_uniquePromise`), nor are the tuples with no honest completion.
- Size. The factor `|G|` (one pinned copy of `f` per value of the bit's support, plus the OR
  gates) is constant for a fixed group, so it shifts the degree by a constant: by `|G| + 1` in
  general, by `7` over `A₅`.
- A bit that is constant on the completions is solved by a constant, a circuit of size `1`, so a
  bit lower bound forces the bits to be non-constant (not formalised).

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only. The
lower bounds `BitLowerBoundHost` and `BitMissingLowerBound` are hypotheses (definitions of
propositions, never postulated) and are open; `BitMissingLowerBound` implies
`ImageMissingLowerBound`, hence `¬ NativeInPpoly`, so it faces the known barriers.
-/

namespace UniqueBit

open Finset HostMap ImageBridge SpineProof TwoWorlds

/-! ## Part A. Circuits: OR over a finite set -/

section Or

variable {X : Type}

/-- The constant `false` is a program of one entry. -/
theorem circuitSizeLE_false : CircuitSizeLE (fun _ : X → Bool => false) 1 :=
  ⟨_, 0, MonoCircuit.NSeq.nil.const false, List.mem_singleton_self _, le_rfl⟩

/-- **Binary OR.** The two programs side by side (`nseq_append`) and one OR gate: the sizes add,
plus one. -/
theorem circuitSizeLE_or {f g : (X → Bool) → Bool} {s t : ℕ} (hf : CircuitSizeLE f s)
    (hg : CircuitSizeLE g t) : CircuitSizeLE (fun x => f x || g x) (s + t + 1) := by
  obtain ⟨l₁, k₁, h₁, hf₁, hl₁⟩ := hf
  obtain ⟨l₂, k₂, h₂, hg₂, hl₂⟩ := hg
  refine ⟨_, _, (nseq_append h₁ h₂).or (List.mem_append_left _ hf₁)
    (List.mem_append_right _ hg₂), List.mem_cons_self, ?_⟩
  simp only [List.length_cons, List.length_append]
  omega

/-- The OR of the functions `φ i` over the indices `i ∈ S`. -/
def orOver {ι : Type} (S : Finset ι) (φ : ι → (X → Bool) → Bool) : (X → Bool) → Bool :=
  fun x => decide (∃ i ∈ S, φ i x = true)

theorem orOver_empty {ι : Type} (φ : ι → (X → Bool) → Bool) :
    orOver ∅ φ = fun _ => false := by
  funext x
  simp [orOver]

theorem orOver_singleton {ι : Type} (a : ι) (φ : ι → (X → Bool) → Bool) :
    orOver {a} φ = φ a := by
  funext x
  simp [orOver]

theorem orOver_cons {ι : Type} (a : ι) (S : Finset ι) (h : a ∉ S) (φ : ι → (X → Bool) → Bool) :
    orOver (S.cons a h) φ = fun x => φ a x || orOver S φ x := by
  funext x
  simp [orOver]

/-- **OR over a nonempty set.** If every `φ i`, `i ∈ S`, has size `s`, their OR has size
`|S| s + |S|`: the `|S|` programs and `|S| - 1` OR gates. -/
theorem circuitSizeLE_orOver {ι : Type} {S : Finset ι} (hS : S.Nonempty)
    {φ : ι → (X → Bool) → Bool} {s : ℕ} (hφ : ∀ i ∈ S, CircuitSizeLE (φ i) s) :
    CircuitSizeLE (orOver S φ) (S.card * s + S.card) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [orOver_singleton, card_singleton]
    exact (hφ a (mem_singleton_self a)).mono (by omega)
  | cons a S ha hS ih =>
    rw [orOver_cons, card_cons]
    have h := circuitSizeLE_or (hφ a (mem_cons_self a S))
      (ih fun i hi => hφ i (mem_cons_of_mem hi))
    exact h.mono (le_of_eq (by ring))

/-- **OR over any subset of a finite nonempty index type**: size `|ι| s + |ι|`. -/
theorem circuitSizeLE_orOver_card {ι : Type} [Fintype ι] [Nonempty ι] (S : Finset ι)
    {φ : ι → (X → Bool) → Bool} {s : ℕ} (hφ : ∀ i ∈ S, CircuitSizeLE (φ i) s) :
    CircuitSizeLE (orOver S φ) (Fintype.card ι * s + Fintype.card ι) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [orOver_empty]
    exact circuitSizeLE_false.mono (le_add_left Fintype.card_pos)
  · have hc : S.card ≤ Fintype.card ι := card_le_univ S
    exact (circuitSizeLE_orOver hS hφ).mono
      (Nat.add_le_add (Nat.mul_le_mul_right s hc) hc)

end Or

/-! ## Part B. The unique-completion promise -/

section Promise

variable {G : Type} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m}
  {u : {i // i ≠ j} → G}

/-- **The unique-completion promise** `Π`: the visible tuples `u` with exactly one honest
completion, i.e. exactly one `g` with `extRoot j u g ∈ Im F_H`. -/
def uniquePromise (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Set ({i // i ≠ j} → G) :=
  {u | ∃! g, extRoot j u g ∈ Set.range (hostMap W)}

theorem mem_uniquePromise :
    u ∈ uniquePromise W j ↔ ∃! g, extRoot j u g ∈ Set.range (hostMap W) :=
  Iff.rfl

/-- The completion of `u ∈ Π`: its unique honest completion. -/
noncomputable def completion (hu : u ∈ uniquePromise W j) : G :=
  Classical.choose (mem_uniquePromise.1 hu).exists

/-- The completion is honest. -/
theorem completion_spec (hu : u ∈ uniquePromise W j) :
    extRoot j u (completion hu) ∈ Set.range (hostMap W) :=
  Classical.choose_spec (mem_uniquePromise.1 hu).exists

/-- Every honest completion of `u ∈ Π` is the completion. -/
theorem completion_unique (hu : u ∈ uniquePromise W j) {g : G}
    (hg : extRoot j u g ∈ Set.range (hostMap W)) : g = completion hu :=
  (mem_uniquePromise.1 hu).unique hg (completion_spec hu)

/-- If the visible tuple of `z` lies in `Π`, its completion is the root output of `z`. -/
theorem completion_visible {z : Fin n → G} (hu : visible W j z ∈ uniquePromise W j) :
    completion hu = hostMap W z j :=
  (completion_unique hu (extRoot_mem_range W j z)).symm

end Promise

/-! ## Part C. Solving the bit, from a membership circuit -/

section Bit

variable {G : Type} [Group G] [DecidableEq G] {n m : ℕ}

/-- **Solving the bit on the promise.** `F`, a function of the one-hot encoding of the visible
coordinates, gives on every `u ∈ Π` the bit `b` of the completion of `u`. Nothing is asked off
`Π`. -/
def SolvesBit (W : Fin m → Fin 3 → Fin n) (j : Fin m) (b : G → Bool)
    (F : ({i // i ≠ j} × G → Bool) → Bool) : Prop :=
  ∀ u (hu : u ∈ uniquePromise W j), F (visHot u) = b (completion hu)

/-- The same condition without the dependent completion: `F (visHot u) = b g` for every
`u ∈ Π` and every honest completion `g` of `u`. -/
theorem solvesBit_iff {W : Fin m → Fin 3 → Fin n} {j : Fin m} {b : G → Bool}
    {F : ({i // i ≠ j} × G → Bool) → Bool} :
    SolvesBit W j b F ↔ ∀ u g, u ∈ uniquePromise W j →
      extRoot j u g ∈ Set.range (hostMap W) → F (visHot u) = b g := by
  constructor
  · intro h u g hu hg
    rw [h u hu, ← completion_unique hu hg]
  · intro h u hu
    exact h u _ hu (completion_spec hu)

/-- **The bit circuit.** The OR, over the values `g` with `b g = true`, of `f` with the one-hot
bits of the root pinned to the encoding of `g`. -/
def bitCircuit [Fintype G] (j : Fin m) (b : G → Bool) (f : (Fin m × G → Bool) → Bool) :
    ({i // i ≠ j} × G → Bool) → Bool :=
  orOver (univ.filter fun g => b g = true) fun g => f ∘ (pinSubst j g).apply

/-- **Membership gives the bit.** If `f` has a circuit of size `s` and decides membership in
`Im F_H` on every one-hot input (as in `ImageLowerBoundHost`), then `bitCircuit j b f` has a
circuit of size `|G| s + |G|` (one pinned copy of `f` per `g` with `b g = true`, of size `s` by
`CircuitSizeLE.subst`, and the OR gates) and solves the bit on `Π`: the copy of `g` fires on
`visHot u` iff `g` is an honest completion of `u`, and on `Π` only the completion is. -/
theorem bit_of_membership [Fintype G] {W : Fin m → Fin 3 → Fin n} {j : Fin m} (b : G → Bool)
    {f : (Fin m × G → Bool) → Bool} {s : ℕ} (hf : CircuitSizeLE f s)
    (hcor : ∀ x, f (oneHot x) =
      @decide (x ∈ Set.range (hostMap W)) (Classical.propDecidable _)) :
    CircuitSizeLE (bitCircuit j b f) (Fintype.card G * s + Fintype.card G) ∧
      SolvesBit W j b (bitCircuit j b f) := by
  refine ⟨circuitSizeLE_orOver_card _ fun g _ => hf.subst _, fun u hu => ?_⟩
  have key : ∀ g, f ((pinSubst j g).apply (visHot u)) = true ↔ g = completion hu := by
    intro g
    rw [pinSubst_apply, hcor, @decide_eq_true_iff _ (Classical.propDecidable _)]
    exact ⟨completion_unique hu, fun h => h ▸ completion_spec hu⟩
  simp only [bitCircuit, orOver, mem_filter, mem_univ, true_and, Function.comp_apply, key]
  cases h : b (completion hu) <;> simp [h]

/-- **Non-vacuity.** Every host has a solver of its bit on `Π` with a circuit of some finite
size, so a bound "no solver of size `s`" restricts size only. -/
theorem exists_bit_circuit [Fintype G] (W : Fin m → Fin 3 → Fin n) (j : Fin m) (b : G → Bool) :
    ∃ (F : ({i // i ≠ j} × G → Bool) → Bool) (s : ℕ), CircuitSizeLE F s ∧ SolvesBit W j b F := by
  obtain ⟨f, s, hf, hfb⟩ := exists_image_circuit (G := G) W
  exact ⟨_, _, bit_of_membership b hf hfb⟩

end Bit

/-! ## Part D. Families of hosts -/

/-- **Bit lower bound on unique completions, host measure.** For every degree `e`, some host
`W i` of the family has no circuit of size `(n i + m i + 2)^e`, on the one-hot encoding of its
visible coordinates, that solves its bit `b i` on its promise `Π` at the root `j i`. It implies
`ImageLowerBoundHost` (`toImageLowerBoundHost`): it is sufficient for, not known to be equivalent
to, the membership lower bound, and it remains open. -/
def BitLowerBoundHost (G : Type) [Group G] [DecidableEq G] (n m : ℕ → ℕ)
    (W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)) (j : (i : ℕ) → Fin (m i))
    (b : (i : ℕ) → G → Bool) : Prop :=
  ∀ e : ℕ, ∃ i, ∀ F : ({k // k ≠ j i} × G → Bool) → Bool,
    SolvesBit (W i) (j i) (b i) F → ¬ CircuitSizeLE F ((n i + m i + 2) ^ e)

/-- **The degree shift.** For `X ≥ 2` and `2 K ≤ 2^c`: `K X^e + K ≤ X^(e + c)`. -/
theorem size_shift {K X c : ℕ} (e : ℕ) (hX : 2 ≤ X) (hc : 2 * K ≤ 2 ^ c) :
    K * X ^ e + K ≤ X ^ (e + c) := by
  have h1 : 0 < X ^ e := pow_pos (by omega) e
  have h2 : 2 ^ c ≤ X ^ c := Nat.pow_le_pow_left hX c
  calc K * X ^ e + K ≤ 2 * K * X ^ e := by nlinarith
    _ ≤ 2 ^ c * X ^ e := Nat.mul_le_mul_right _ hc
    _ ≤ X ^ c * X ^ e := Nat.mul_le_mul_right _ h2
    _ = X ^ (e + c) := by rw [pow_add, mul_comm]

section Families

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {n m : ℕ → ℕ}
  {W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)} {j : (i : ℕ) → Fin (m i)} {b : (i : ℕ) → G → Bool}

/-- **A bit lower bound implies the image lower bound**, with the degree shifted by any `c` with
`2 |G| ≤ 2^c`. A member with a membership circuit of size `X^e`, `X = n i + m i + 2`, would have
a bit solver of size `|G| X^e + |G| ≤ X^(e + c)` (`bit_of_membership`, `size_shift`). The converse
is not claimed. -/
theorem BitLowerBoundHost.toImageLowerBoundHost_of_shift {c : ℕ}
    (hc : 2 * Fintype.card G ≤ 2 ^ c) (h : BitLowerBoundHost G n m W j b) :
    ImageLowerBoundHost G n m W := by
  intro e
  obtain ⟨i, hi⟩ := h (e + c)
  refine ⟨i, fun f hf hs => ?_⟩
  obtain ⟨hs', hb⟩ := bit_of_membership (j := j i) (b i) hs hf
  exact hi _ hb (hs'.mono (size_shift e (by omega) hc))

/-- **A bit lower bound implies the image lower bound** (shift `|G| + 1`, since
`2 |G| < 2^(|G| + 1)`). -/
theorem BitLowerBoundHost.toImageLowerBoundHost (h : BitLowerBoundHost G n m W j b) :
    ImageLowerBoundHost G n m W :=
  h.toImageLowerBoundHost_of_shift (c := Fintype.card G + 1) (by
    have := Nat.lt_two_pow_self (n := Fintype.card G)
    rw [pow_succ]
    omega)

/-- **Spine, bit form, host measure.** -/
theorem spine_bit_host (h : BitLowerBoundHost G n m W j b) : ¬ NativeInPpoly :=
  spine_image_host h.toImageLowerBoundHost

end Families

/-! ## Part E. `A₅` -/

/-- Over `A₅` the shift is `7`: a membership circuit of size `X^e` gives a bit solver of size
`60 X^e + 60 ≤ 120 X^e ≤ X^(e + 7)`. -/
theorem BitLowerBoundHost.toImageLowerBoundHost_a5 {n m : ℕ → ℕ}
    {W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)} {j : (i : ℕ) → Fin (m i)}
    {b : (i : ℕ) → A₅ → Bool} (h : BitLowerBoundHost A₅ n m W j b) :
    ImageLowerBoundHost A₅ n m W :=
  h.toImageLowerBoundHost_of_shift (c := 7) (by rw [card_A₅]; norm_num)

/-- **The bit lower bound over `A₅`** [open]: some family of hosts over `A₅`, with roots `j i`
and bits `b i`, has bits on unique completions with no solver of size polynomial in the host
size. It implies `ImageMissingLowerBound`: it is sufficient for, not known to be equivalent to,
that membership lower bound, and it remains open. -/
def BitMissingLowerBound : Prop :=
  ∃ (n m : ℕ → ℕ) (W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)) (j : (i : ℕ) → Fin (m i))
    (b : (i : ℕ) → A₅ → Bool), BitLowerBoundHost A₅ n m W j b

/-- The bit lower bound over `A₅` gives the image lower bound over `A₅`. -/
theorem BitMissingLowerBound.toImageMissingLowerBound (h : BitMissingLowerBound) :
    ImageMissingLowerBound := by
  obtain ⟨n, m, W, j, b, hW⟩ := h
  exact ⟨n, m, W, hW.toImageLowerBoundHost_a5⟩

/-- **Spine, bit form over `A₅`** (through `spine_image_a5`). -/
theorem spine_bit_a5 (h : BitMissingLowerBound) : ¬ NativeInPpoly :=
  spine_image_a5 h.toImageMissingLowerBound

/-! ## Part F. Off the promise -/

section Floor

variable {G : Type} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m}
  {a₀ b₀ c₀ : Fin n}

/-- **Floor for every bit predictor**, any group. Under the frame of `TwoWorlds` Part 1, if
`q³ = q'³ = 1` and the bit `β` separates the root outputs of `z_q` and `z_{q'}`, then every
function `P` of the visible tuple, of any complexity, misses the bit on one of the two draws. -/
theorem bit_predictor_floor (hF : Frame W j a₀ b₀ c₀) {g q q' : G} (hq : q ^ 3 = 1)
    (hq' : q' ^ 3 = 1) (β : G → Bool)
    (hne : β (hostMap W (draw a₀ b₀ g q) j) ≠ β (hostMap W (draw a₀ b₀ g q') j))
    (P : ({i // i ≠ j} → G) → Bool) :
    P (visible W j (draw a₀ b₀ g q)) ≠ β (hostMap W (draw a₀ b₀ g q) j) ∨
      P (visible W j (draw a₀ b₀ g q')) ≠ β (hostMap W (draw a₀ b₀ g q') j) := by
  by_contra h
  rw [not_or, not_not, not_not, visible_draw_eq hF hq hq'] at h
  exact hne (h.1.symm.trans h.2)

end Floor

/-- **The two-world tuple is outside the promise.** Over `A₅`, the visible tuple of `z_g` has the
two honest completions `1` and `s ≠ 1` (`two_completions`), so it is not in `Π`. -/
theorem visible_not_mem_uniquePromise {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m}
    {a₀ b₀ c₀ : Fin n} (hF : Frame W j a₀ b₀ c₀) :
    visible W j (draw a₀ b₀ gA gA) ∉ uniquePromise W j := by
  obtain ⟨h1, hs⟩ := two_completions hF
  rintro ⟨g, -, hg⟩
  exact sA_ne_one ((hg _ hs).trans (hg _ h1).symm)

end UniqueBit

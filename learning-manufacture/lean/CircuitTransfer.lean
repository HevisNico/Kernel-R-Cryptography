import NegPoly
import ACCircuit

/-! # Circuit size and depth through literal projections

This file is item M6 of the spine design (link L4′, "transfer through literal
projections"). It changes no existing file.

Why a new lemma is needed. `MonoCircuit.NSeq.subst` (`NegPoly.lean`) substitutes variables and
constants for variables, so it covers positive literals only, and `MonoCircuit.NSeq.compose`
composes a *monotone* outer program. A literal projection may also feed a negated input bit into
a port, so the general De Morgan program has to be replayed over a prefix that holds the negated
literals.

Setting. A literal substitution `σ : ACCircuit.LitSubst X Y` sends every variable of `X` to a
constant or to a literal `y v == b` of `Y` (`ACCircuit.lean`); `V : List Y` is any list holding
every `v` that `σ` reads negatively. `SizeLE f s` is the straight-line circuit size of
`MonoCircuit.NSeq` (the body of the spine `CircuitSizeLE`, so either closes the other by `exact`). A
map `π : (ι → Bool) → Finset α` from bit strings to states is a literal projection (`IsLitProj`,
the body of `PinnedSplit.IsLiteralProjection`, which is not imported here) if every port is
constantly in, constantly out, in iff a given bit is `true`, or in iff a given bit is `false`; the
port bits of a state are `bitsOf`, the state of port bits `stateOf`.

Main results
1. Replay. `NSeq.replay`: a program of length `|l|` with `k` NOT gates, replayed through `σ` on
   top of a prefix `P` (`k₀` NOT gates) that holds `¬y v` for every negatively read `v`, is a
   program `l.map (· ∘ σ.apply) ++ P` with `k₀ + k` NOT gates (a negative literal becomes the AND
   of the prefix entry with itself). `NSeq.replayVar`: the same over a prefix holding only `y v`
   (a negative literal becomes a NOT gate; the NOT count is then not controlled).
2. Literal substitution. `NSeq.litSubst` (prefix `negPrefix V`, `2|V|` entries, `|V|` NOT gates)
   and `NSeq.litSubst_var` (prefix `varPrefix V`, `|V|` entries). Hence `SizeLE.litSubst`: size
   `s` becomes size `≤ s + |V|`; `HasNegCircuit.litSubst`: size `s` with `t` NOT gates becomes size
   `≤ s + 2|V|` with `≤ t + |V|` NOT gates.
3. Literal projections. `IsLitProj.exists_litSubst`: a literal projection, read on port bits, is
   a literal substitution: `bitsOf (π y) = σ.apply y`. `transfer_size`: if `f` has circuit size
   `s`, then `y ↦ f (bitsOf (π y))` has size `≤ s + |ι|` (the design states `s + 2|ι|`);
   `transfer_negCircuit`: size `≤ s + 2|ι|` with `≤ t + |ι|` NOT gates; `transfer_AC`: for the
   unbounded fan-in programs of `ACCircuit.lean`, size and depth are kept exactly.
4. Separation. `ProjectsInto 𝒜 ℬ A B π`: `π` is a literal projection sending `A` into `𝒜` and `B`
   into `ℬ` (the spine `PairProjects`, for an arbitrary pair of sets of states instead of the lived
   pasts and futures of a curriculum). `SeparatesStates 𝒜 ℬ f`: `f` is `true` on the port bits of
   every state of `𝒜` and `false` on those of every state of `ℬ`. `transfer_size_sep`: a separator
   of `(𝒜, ℬ)`, read through `π`, separates `(A, B)`, with the size bound of `transfer_size`;
   `transfer_AC_sep`: the same for `ACCircuit.HasAC`, size and depth kept.

Not formalised: no concrete projection is identified here (the ladder projection of CIRCUIT-RUNGS
Lemma 3.2 is in `PinnedSplit.lean`, the input projection of the universal pair in
`UniversalPair.lean`), and the passage from `ProjectsInto` and `SeparatesStates` to the lived
pasts and futures of a curriculum (the spine `PairProjects` and `SeparatesNative`) is left to the
spine files, where it is a field-by-field repackaging.
-/

namespace CircuitTransfer

open Finset MonoCircuit ACCircuit

/-! ## Replay of a De Morgan program over a literal substitution -/

section Replay

variable {X Y : Type}

/-- The prefix holding `y v` and then `¬y v` for every `v ∈ V` (newest first). -/
def negPrefix : List Y → List ((Y → Bool) → Bool)
  | [] => []
  | v :: V => (fun y => !y v) :: (fun y => y v) :: negPrefix V

/-- The prefix holding the variables `y v`, `v ∈ V`. -/
def varPrefix (V : List Y) : List ((Y → Bool) → Bool) := V.map fun v y => y v

theorem nseq_negPrefix : ∀ V : List Y, NSeq (negPrefix V) V.length
  | [] => .nil
  | v :: V => ((nseq_negPrefix V).var v).neg List.mem_cons_self

theorem length_negPrefix : ∀ V : List Y, (negPrefix V).length = 2 * V.length
  | [] => rfl
  | v :: V => by
    rw [negPrefix, List.length_cons, List.length_cons, length_negPrefix V, List.length_cons]
    ring

theorem mem_negPrefix : ∀ {V : List Y} {v : Y}, v ∈ V → (fun y : Y → Bool => !y v) ∈ negPrefix V
  | [], _, hv => absurd hv List.not_mem_nil
  | w :: V, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_negPrefix hv))

theorem nseq_varPrefix : ∀ V : List Y, NSeq (varPrefix V) 0
  | [] => .nil
  | v :: V => (nseq_varPrefix V).var v

theorem length_varPrefix (V : List Y) : (varPrefix V).length = V.length := List.length_map _

theorem mem_varPrefix {V : List Y} {v : Y} (hv : v ∈ V) :
    (fun y : Y → Bool => y v) ∈ varPrefix V :=
  List.mem_map_of_mem (f := fun (v : Y) (y : Y → Bool) => y v) hv

/-- A variable read through a literal substitution. -/
theorem var_comp_apply (σ : LitSubst X Y) (i : X) :
    ((fun x : X → Bool => x i) ∘ σ.apply) = fun y => (σ i).eval y := rfl

/-- **Replay** (exact NOT count). Over a prefix `P` holding `¬y v` for every variable `v` that `σ`
reads negatively, a program `l` with `k` NOT gates replays into the program
`l.map (· ∘ σ.apply) ++ P` with `k₀ + k` NOT gates. -/
theorem NSeq.replay {P : List ((Y → Bool) → Bool)} {k₀ : ℕ} (hP : NSeq P k₀) (σ : LitSubst X Y)
    (hσ : ∀ i v, σ i = .var v false → (fun y : Y → Bool => !y v) ∈ P)
    {l : List ((X → Bool) → Bool)} {k : ℕ} (hl : NSeq l k) :
    NSeq (l.map (fun f => f ∘ σ.apply) ++ P) (k₀ + k) := by
  induction hl with
  | nil => exact hP
  | var i _ ih =>
    rw [List.map_cons, List.cons_append, var_comp_apply]
    rcases hσi : σ i with c | ⟨v, c⟩
    · exact ih.const c
    · cases c with
      | false =>
        have he : (fun y => (Literal.var v false).eval y) =
            fun y => (fun y : Y → Bool => !y v) y && (fun y : Y → Bool => !y v) y := by
          funext y; simp only [Literal.eval]; cases y v <;> rfl
        rw [he]
        exact ih.and (List.mem_append_right _ (hσ i v hσi)) (List.mem_append_right _ (hσ i v hσi))
      | true =>
        have he : (fun y => (Literal.var v true).eval y) = fun y : Y → Bool => y v := by
          funext y; simp only [Literal.eval]; cases y v <;> rfl
        rw [he]
        exact ih.var v
  | const b _ ih => exact ih.const b
  | and _ hf hg ih =>
    exact ih.and (List.mem_append_left _ (List.mem_map_of_mem hf))
      (List.mem_append_left _ (List.mem_map_of_mem hg))
  | or _ hf hg ih =>
    exact ih.or (List.mem_append_left _ (List.mem_map_of_mem hf))
      (List.mem_append_left _ (List.mem_map_of_mem hg))
  | neg _ hf ih => exact ih.neg (List.mem_append_left _ (List.mem_map_of_mem hf))

/-- **Replay** (short prefix). Over a prefix `P` holding `y v` for every variable `v` that `σ`
reads negatively, a program `l` replays into the program `l.map (· ∘ σ.apply) ++ P` (each
negative literal becomes a NOT gate, so the NOT count is not controlled). -/
theorem NSeq.replayVar {P : List ((Y → Bool) → Bool)} {k₀ : ℕ} (hP : NSeq P k₀)
    (σ : LitSubst X Y) (hσ : ∀ i v, σ i = .var v false → (fun y : Y → Bool => y v) ∈ P)
    {l : List ((X → Bool) → Bool)} {k : ℕ} (hl : NSeq l k) :
    ∃ k', NSeq (l.map (fun f => f ∘ σ.apply) ++ P) k' := by
  induction hl with
  | nil => exact ⟨k₀, hP⟩
  | var i _ ih =>
    obtain ⟨k', ih⟩ := ih
    rw [List.map_cons, List.cons_append, var_comp_apply]
    rcases hσi : σ i with c | ⟨v, c⟩
    · exact ⟨k', ih.const c⟩
    · cases c with
      | false =>
        have he : (fun y => (Literal.var v false).eval y) =
            fun y => !(fun y : Y → Bool => y v) y := by
          funext y; simp only [Literal.eval]; cases y v <;> rfl
        rw [he]
        exact ⟨k' + 1, ih.neg (List.mem_append_right _ (hσ i v hσi))⟩
      | true =>
        have he : (fun y => (Literal.var v true).eval y) = fun y : Y → Bool => y v := by
          funext y; simp only [Literal.eval]; cases y v <;> rfl
        rw [he]
        exact ⟨k', ih.var v⟩
  | const b _ ih =>
    obtain ⟨k', ih⟩ := ih
    exact ⟨k', ih.const b⟩
  | and _ hf hg ih =>
    obtain ⟨k', ih⟩ := ih
    exact ⟨k', ih.and (List.mem_append_left _ (List.mem_map_of_mem hf))
      (List.mem_append_left _ (List.mem_map_of_mem hg))⟩
  | or _ hf hg ih =>
    obtain ⟨k', ih⟩ := ih
    exact ⟨k', ih.or (List.mem_append_left _ (List.mem_map_of_mem hf))
      (List.mem_append_left _ (List.mem_map_of_mem hg))⟩
  | neg _ hf ih =>
    obtain ⟨k', ih⟩ := ih
    exact ⟨k' + 1, ih.neg (List.mem_append_left _ (List.mem_map_of_mem hf))⟩

/-- **Literal substitution** (NOT count controlled): `2|V|` more entries, `|V|` more NOT gates,
where `V` holds every variable read negatively. -/
theorem NSeq.litSubst {l : List ((X → Bool) → Bool)} {k : ℕ} (hl : NSeq l k) (σ : LitSubst X Y)
    (V : List Y) (hV : ∀ i v, σ i = .var v false → v ∈ V) :
    NSeq (l.map (fun f => f ∘ σ.apply) ++ negPrefix V) (V.length + k) :=
  NSeq.replay (nseq_negPrefix V) σ (fun i v h => mem_negPrefix (hV i v h)) hl

/-- **Literal substitution** (short): `|V|` more entries, where `V` holds every variable read
negatively. -/
theorem NSeq.litSubst_var {l : List ((X → Bool) → Bool)} {k : ℕ} (hl : NSeq l k)
    (σ : LitSubst X Y) (V : List Y) (hV : ∀ i v, σ i = .var v false → v ∈ V) :
    ∃ k', NSeq (l.map (fun f => f ∘ σ.apply) ++ varPrefix V) k' :=
  NSeq.replayVar (nseq_varPrefix V) σ (fun i v h => mem_varPrefix (hV i v h)) hl

end Replay

/-! ## Circuit size -/

section Size

variable {X Y : Type}

/-- **Circuit size** (straight-line De Morgan programs, `MonoCircuit.NSeq`; inputs and constants
counted). The body is literally that of the spine design's `CircuitSizeLE`. -/
def SizeLE (f : (X → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (l : List ((X → Bool) → Bool)) (k : ℕ), NSeq l k ∧ f ∈ l ∧ l.length ≤ s

theorem SizeLE.mono {f : (X → Bool) → Bool} {s s' : ℕ} (hf : SizeLE f s) (hs : s ≤ s') :
    SizeLE f s' := by
  obtain ⟨l, k, hl, hfl, hls⟩ := hf
  exact ⟨l, k, hl, hfl, hls.trans hs⟩

/-- **Size through a literal substitution**: `s` becomes `s + |V|`, `V` holding every variable
read negatively. -/
theorem SizeLE.litSubst {f : (X → Bool) → Bool} {s : ℕ} (hf : SizeLE f s) (σ : LitSubst X Y)
    (V : List Y) (hV : ∀ i v, σ i = .var v false → v ∈ V) :
    SizeLE (f ∘ σ.apply) (s + V.length) := by
  obtain ⟨l, k, hl, hfl, hls⟩ := hf
  obtain ⟨k', hl'⟩ := NSeq.litSubst_var hl σ V hV
  refine ⟨_, k', hl',
    List.mem_append_left _ (List.mem_map_of_mem (f := fun g => g ∘ σ.apply) hfl), ?_⟩
  rw [List.length_append, List.length_map, length_varPrefix]
  omega

/-- **Size and NOT count through a literal substitution**: size `s` with `t` NOT gates becomes
size `s + 2|V|` with `t + |V|` NOT gates. -/
theorem HasNegCircuit.litSubst {f : (X → Bool) → Bool} {s t : ℕ} (hf : HasNegCircuit f s t)
    (σ : LitSubst X Y) (V : List Y) (hV : ∀ i v, σ i = .var v false → v ∈ V) :
    HasNegCircuit (f ∘ σ.apply) (s + 2 * V.length) (t + V.length) := by
  obtain ⟨l, k, hl, hfl, hls, hkt⟩ := hf
  refine ⟨_, _, NSeq.litSubst hl σ V hV,
    List.mem_append_left _ (List.mem_map_of_mem (f := fun g => g ∘ σ.apply) hfl), ?_, ?_⟩
  · rw [List.length_append, List.length_map, length_negPrefix]
    omega
  · omega

end Size

/-! ## Literal projections -/

section Projection

/-- The port bits of a state. -/
def bitsOf {α : Type} [DecidableEq α] (w : Finset α) : α → Bool := fun p => decide (p ∈ w)

/-- The state written in the port bits `x`. -/
def stateOf {α : Type} [Fintype α] (x : α → Bool) : Finset α := univ.filter fun p => x p = true

theorem stateOf_bitsOf {α : Type} [Fintype α] [DecidableEq α] (w : Finset α) :
    stateOf (bitsOf w) = w := by
  ext p
  simp [stateOf, bitsOf]

/-- A map from bit strings to states is a **literal projection**: every port is constantly in,
constantly out, in iff a given bit is `true`, or in iff a given bit is `false`. The body is
literally that of `PinnedSplit.IsLiteralProjection` (the spine design's `IsLitProj`). -/
def IsLitProj {ι α : Type} (π : (ι → Bool) → Finset α) : Prop :=
  ∀ q, (∀ y, q ∈ π y) ∨ (∀ y, q ∉ π y) ∨
    ∃ k, (∀ y, q ∈ π y ↔ y k = true) ∨ (∀ y, q ∈ π y ↔ y k = false)

/-- **A literal projection, read on port bits, is a literal substitution.** -/
theorem IsLitProj.exists_litSubst {ι α : Type} [DecidableEq α] {π : (ι → Bool) → Finset α}
    (hπ : IsLitProj π) : ∃ σ : LitSubst α ι, ∀ y, bitsOf (π y) = σ.apply y := by
  have h : ∀ q : α, ∃ ℓ : Literal ι, ∀ y, decide (q ∈ π y) = ℓ.eval y := by
    intro q
    rcases hπ q with h | h | ⟨k, h | h⟩
    · exact ⟨.const true, fun y => by simp [Literal.eval, h y]⟩
    · exact ⟨.const false, fun y => by simp [Literal.eval, h y]⟩
    · refine ⟨.var k true, fun y => ?_⟩
      simp only [Literal.eval, h y]
      cases y k <;> rfl
    · refine ⟨.var k false, fun y => ?_⟩
      simp only [Literal.eval, h y]
      cases y k <;> rfl
  choose σ hσ using h
  exact ⟨σ, fun y => funext fun q => hσ q y⟩

/-- **Transfer of circuit size through a literal projection**: if `f` has circuit size `s`, then
`f` read through `π` has circuit size `≤ s + |ι|` (one prefix entry per input bit that is read
negatively). -/
theorem transfer_size {ι α : Type} [Fintype ι] [DecidableEq α] {π : (ι → Bool) → Finset α}
    (hπ : IsLitProj π) {f : (α → Bool) → Bool} {s : ℕ} (hf : SizeLE f s) :
    SizeLE (fun y => f (bitsOf (π y))) (s + Fintype.card ι) := by
  obtain ⟨σ, hσ⟩ := hπ.exists_litSubst
  have he : (fun y => f (bitsOf (π y))) = f ∘ σ.apply := by
    funext y; rw [Function.comp_apply, hσ]
  have := hf.litSubst σ univ.toList fun _ v _ => Finset.mem_toList.2 (Finset.mem_univ v)
  rwa [Finset.length_toList, Finset.card_univ, ← he] at this

/-- **Transfer of size and NOT count through a literal projection**: size `s` with `t` NOT gates
becomes size `≤ s + 2|ι|` with `≤ t + |ι|` NOT gates. -/
theorem transfer_negCircuit {ι α : Type} [Fintype ι] [DecidableEq α]
    {π : (ι → Bool) → Finset α} (hπ : IsLitProj π) {f : (α → Bool) → Bool} {s t : ℕ}
    (hf : HasNegCircuit f s t) :
    HasNegCircuit (fun y => f (bitsOf (π y))) (s + 2 * Fintype.card ι) (t + Fintype.card ι) := by
  obtain ⟨σ, hσ⟩ := hπ.exists_litSubst
  have he : (fun y => f (bitsOf (π y))) = f ∘ σ.apply := by
    funext y; rw [Function.comp_apply, hσ]
  have := HasNegCircuit.litSubst hf σ univ.toList fun _ v _ =>
    Finset.mem_toList.2 (Finset.mem_univ v)
  rwa [Finset.length_toList, Finset.card_univ, ← he] at this

/-- **Transfer of AC size and depth through a literal projection**: both are kept exactly
(`ACCircuit.HasAC.litSubst`). -/
theorem transfer_AC {ι α : Type} [DecidableEq α] {π : (ι → Bool) → Finset α} (hπ : IsLitProj π)
    {Q : Finset ℕ} {f : (α → Bool) → Bool} {s h : ℕ} (hf : HasAC Q f s h) :
    HasAC Q (fun y => f (bitsOf (π y))) s h := by
  obtain ⟨σ, hσ⟩ := hπ.exists_litSubst
  have he : (fun y => f (bitsOf (π y))) = f ∘ σ.apply := by
    funext y; rw [Function.comp_apply, hσ]
  rw [he]
  exact hf.litSubst σ

end Projection

/-! ## Separators through a literal projection -/

section Separation

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The pair `(A, B)` of sets of inputs **projects by literals** into the pair `(𝒜, ℬ)` of sets of
states: `π` is a literal projection sending `A` into `𝒜` and `B` into `ℬ`. (The spine design's
`PairProjects`, with an arbitrary pair of sets of states in place of the lived pasts and futures
of a curriculum.) -/
structure ProjectsInto {ι : Type} (𝒜 ℬ : Set (Finset α)) (A B : Set (ι → Bool))
    (π : (ι → Bool) → Finset α) : Prop where
  lit : IsLitProj π
  past : ∀ y ∈ A, π y ∈ 𝒜
  future : ∀ y ∈ B, π y ∈ ℬ

omit [DecidableEq α] in
/-- `f`, read on port bits, **separates** `(𝒜, ℬ)`: `true` on every state of `𝒜`, `false` on every
state of `ℬ`, anything elsewhere. (The orientation of the spine design's `SeparatesNative` and of
`M2.Separates`; `PinnedSplit.IsSeparator` and CIRCUIT-RUNGS use the opposite one.) -/
def SeparatesStates (𝒜 ℬ : Set (Finset α)) (f : (α → Bool) → Bool) : Prop :=
  (∀ x, stateOf x ∈ 𝒜 → f x = true) ∧ ∀ x, stateOf x ∈ ℬ → f x = false

/-- A separator of `(𝒜, ℬ)`, read through a projection, separates `(A, B)`. -/
theorem SeparatesStates.comp {ι : Type} {𝒜 ℬ : Set (Finset α)} {A B : Set (ι → Bool)}
    {π : (ι → Bool) → Finset α} (hπ : ProjectsInto 𝒜 ℬ A B π) {f : (α → Bool) → Bool}
    (hf : SeparatesStates 𝒜 ℬ f) :
    (∀ y ∈ A, f (bitsOf (π y)) = true) ∧ ∀ y ∈ B, f (bitsOf (π y)) = false :=
  ⟨fun y hy => hf.1 _ (by rw [stateOf_bitsOf]; exact hπ.past y hy),
    fun y hy => hf.2 _ (by rw [stateOf_bitsOf]; exact hπ.future y hy)⟩

/-- **Transfer through a literal projection** (the spine design's `transfer_size`, with the
sharper bound `s + t` in place of `s + 2t`): a separator of `(𝒜, ℬ)` of circuit size `s`, read
through `π`, separates `(A, B)` and has circuit size `≤ s + t`. -/
theorem transfer_size_sep {t : ℕ} {𝒜 ℬ : Set (Finset α)} {A B : Set (Fin t → Bool)}
    {π : (Fin t → Bool) → Finset α} (hπ : ProjectsInto 𝒜 ℬ A B π) {f : (α → Bool) → Bool}
    (hf : SeparatesStates 𝒜 ℬ f) {s : ℕ} (hs : SizeLE f s) :
    (∀ y ∈ A, f (bitsOf (π y)) = true) ∧ (∀ y ∈ B, f (bitsOf (π y)) = false) ∧
      SizeLE (fun y => f (bitsOf (π y))) (s + t) := by
  refine ⟨(hf.comp hπ).1, (hf.comp hπ).2, ?_⟩
  have := transfer_size hπ.lit hs
  rwa [Fintype.card_fin] at this

/-- **Transfer through a literal projection, AC form**: a separator of `(𝒜, ℬ)` with an AC
program of size `s` and depth `h` (gate set `Q`), read through `π`, separates `(A, B)` with a
program of the same size and depth. -/
theorem transfer_AC_sep {ι : Type} {𝒜 ℬ : Set (Finset α)} {A B : Set (ι → Bool)}
    {π : (ι → Bool) → Finset α} (hπ : ProjectsInto 𝒜 ℬ A B π) {f : (α → Bool) → Bool}
    (hf : SeparatesStates 𝒜 ℬ f) {Q : Finset ℕ} {s h : ℕ} (hs : HasAC Q f s h) :
    (∀ y ∈ A, f (bitsOf (π y)) = true) ∧ (∀ y ∈ B, f (bitsOf (π y)) = false) ∧
      HasAC Q (fun y => f (bitsOf (π y))) s h :=
  ⟨(hf.comp hπ).1, (hf.comp hπ).2, transfer_AC hπ.lit hs⟩

end Separation

end CircuitTransfer

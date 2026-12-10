import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

/-! # Unbounded fan-in circuits with depth and MOD gates: AC⁰ and AC⁰[p]

This file is item M5 of collaborator SP's spine design (part E of the design skeleton). It
imports Mathlib only and changes no existing inductive: `MonoCircuit.NSeq` (`NegPoly.lean`) and
`MonoSeq` (`MonoSwitch.lean`) are pattern-matched by many proofs, so depth, unbounded fan-in and
MOD gates live in a new inductive.

Model. A program over the variables `X` is a list of entries, newest first (`ACSeq Q l`). An entry
(`Entry X`) is a function `(X → Bool) → Bool` together with its depth. The entries are
* a literal `x i == b` or a constant (depth 0);
* the NOT of one earlier entry (depth one more than that entry);
* the AND, the OR, or the `MOD_q` (`q ∈ Q`; true iff the number of true inputs is `≡ 0 mod q`) of
  any finite list of earlier entries (depth one more than the deepest input, `gateDepth`).
`HasAC Q f s h`: `f` is an entry of such a program with at most `s` entries and depth at most `h`.
`Q = ∅` is AC⁰, `Q = {p}` is AC⁰[p], `Q = {m}` with composite `m` is ACC⁰[m]. Size counts every
entry, literals and constants included; depth counts every gate, NOT gates included. `modFn q n` is
`MOD_q` on `n` bits.

Main results
1. Closure. `ACSeq.append` (two programs side by side), `ACSeq.mono`, `HasAC.mono_gates`
   (monotonicity in the gate set `Q`; in particular AC⁰ ⊆ AC⁰[p]), `HasAC.mono` (in size and
   depth), `HasAC.lit`, `HasAC.var`, `HasAC.const`, `HasAC.not` (negating the output costs one
   entry and one level), `HasAC.all` (the AND of `r` functions of size `≤ s` and depth `≤ h` has
   size `≤ r s + 1` and depth `≤ h + 1`).
2. Literal substitutions. A literal substitution `σ : LitSubst X Y` sends each variable of `X` to
   a constant or to a literal `y v == b` of `Y`. `ACSeq.litSubst`, `HasAC.litSubst`: substituting
   keeps the size and the depth exactly (a literal goes to a literal or a constant, a gate to a
   gate of the same kind on the substituted inputs). `HasAC.andCopies`: the AND of `r`
   substituted copies has size `≤ r s + 1` and depth `≤ h + 1`.
3. The promise reduction (CIRCUIT-RUNGS §3, the `(q − 1)`-copy form of referee R4).
   `ones_copies`: `c` copies of `z`, padded with zeros, have `c` times as many ones.
   `mod_iff_forall_copies`: for `q` prime, if `P` is `true` on every input with `≡ 0 (mod q)` ones
   and `false` on every input with `≡ 1 (mod q)` ones, then `z` has `≡ 0 (mod q)` ones iff
   `P (z^{×c}) = true` for every `c = 1, …, q − 1`. `promise_to_mod`: hence a program for such a
   `P` on `t` bits, of size `s` and depth `h`, gives a program for `MOD_q` on `n` bits
   (`(q − 1) n ≤ t`) of size `(q − 1) s + 1` and depth `h + 1`, with the same gate set.
4. The classical lower bounds, as definitions only: `HastadBound` (MOD₂ is not in AC⁰) and
   `SmolenskyBound` (MOD_q is not in AC⁰[p], `p ≠ q` primes), in the robust form "for every depth
   `h` there are `ε > 0` and `n₀` such that every depth-`h` program for the function on `n ≥ n₀`
   bits has at least `exp(n^ε)` entries". They are never assumed here; files that use them take
   them as explicit hypotheses. Their docstrings explain why they are true in this model.

Not formalised: the classical theorems themselves (Ajtai, Furst–Saxe–Sipser, Yao, Håstad;
Razborov, Smolensky), the translation between this model and the textbook circuit models (it is
argued in the docstrings of `HastadBound` and `SmolenskyBound`, not proved), and the embedding of
fan-in-2 programs (`MonoCircuit.NSeq`) into `ACSeq`.
-/

namespace ACCircuit

open Finset

section Programs

variable {X : Type}

/-- An entry of a program: the function it computes and its depth. -/
abbrev Entry (X : Type) := ((X → Bool) → Bool) × ℕ

/-- The depth of a gate reading the entries `S`: one more than the deepest of them. -/
def gateDepth (S : List (Entry X)) : ℕ := (S.map Prod.snd).foldr max 0 + 1

/-- The number of entries of `S` true at `x` (with multiplicity). -/
def countTrue (S : List (Entry X)) (x : X → Bool) : ℕ :=
  (S.filter fun g => g.1 x).length

/-- **`ACSeq Q l`**: `l` (newest first) is a program whose entries are literals and constants
(depth 0), the NOT of one earlier entry, or the AND / OR / `MOD_q` (`q ∈ Q`; true iff the number
of true inputs is `≡ 0 mod q`) of any finite list of earlier entries. Depth counts every gate,
NOT included; size counts every entry, literals included. `Q = ∅` is AC⁰, `Q = {p}` is AC⁰[p]. -/
inductive ACSeq (Q : Finset ℕ) : List (Entry X) → Prop
  | nil : ACSeq Q []
  | lit {l} (i : X) (b : Bool) : ACSeq Q l → ACSeq Q ((fun x => x i == b, 0) :: l)
  | const {l} (b : Bool) : ACSeq Q l → ACSeq Q ((fun _ => b, 0) :: l)
  | not {l} {g : Entry X} : ACSeq Q l → g ∈ l → ACSeq Q ((fun x => !g.1 x, g.2 + 1) :: l)
  | and {l} (S : List (Entry X)) : ACSeq Q l → (∀ g ∈ S, g ∈ l) →
      ACSeq Q ((fun x => S.all fun g => g.1 x, gateDepth S) :: l)
  | or {l} (S : List (Entry X)) : ACSeq Q l → (∀ g ∈ S, g ∈ l) →
      ACSeq Q ((fun x => S.any fun g => g.1 x, gateDepth S) :: l)
  | mod {l} (q : ℕ) (hq : q ∈ Q) (S : List (Entry X)) : ACSeq Q l → (∀ g ∈ S, g ∈ l) →
      ACSeq Q ((fun x => decide (countTrue S x % q = 0), gateDepth S) :: l)

/-- `f` has a program over the gate set `Q` with at most `s` entries and depth at most `h`. -/
def HasAC (Q : Finset ℕ) (f : (X → Bool) → Bool) (s h : ℕ) : Prop :=
  ∃ l : List (Entry X), ACSeq Q l ∧ (∃ d ≤ h, (f, d) ∈ l) ∧ l.length ≤ s

/-! ## Closure -/

/-- Two programs side by side: the references of the newer one stay inside it. -/
theorem ACSeq.append {Q : Finset ℕ} {l₁ l₂ : List (Entry X)} (h₁ : ACSeq Q l₁)
    (h₂ : ACSeq Q l₂) : ACSeq Q (l₂ ++ l₁) := by
  induction h₂ with
  | nil => exact h₁
  | lit i b _ ih => exact ih.lit i b
  | const b _ ih => exact ih.const b
  | not _ hg ih => exact ih.not (List.mem_append_left _ hg)
  | and S _ hS ih => exact ih.and S fun g hg => List.mem_append_left _ (hS g hg)
  | or S _ hS ih => exact ih.or S fun g hg => List.mem_append_left _ (hS g hg)
  | mod q hq S _ hS ih => exact ih.mod q hq S fun g hg => List.mem_append_left _ (hS g hg)

/-- **Monotonicity in the gate set.** -/
theorem ACSeq.mono {Q Q' : Finset ℕ} (hQ : Q ⊆ Q') {l : List (Entry X)} (h : ACSeq Q l) :
    ACSeq Q' l := by
  induction h with
  | nil => exact .nil
  | lit i b _ ih => exact ih.lit i b
  | const b _ ih => exact ih.const b
  | not _ hg ih => exact ih.not hg
  | and S _ hS ih => exact ih.and S hS
  | or S _ hS ih => exact ih.or S hS
  | mod q hq S _ hS ih => exact ih.mod q (hQ hq) S hS

/-- **Monotonicity in the gate set**, for functions: in particular AC⁰ ⊆ AC⁰[p]
(`Q = ∅ ⊆ {p}`). -/
theorem HasAC.mono_gates {Q Q' : Finset ℕ} (hQ : Q ⊆ Q') {f : (X → Bool) → Bool} {s h : ℕ}
    (hf : HasAC Q f s h) : HasAC Q' f s h := by
  obtain ⟨l, hl, hd, hs⟩ := hf
  exact ⟨l, hl.mono hQ, hd, hs⟩

/-- Monotonicity in size and depth. -/
theorem HasAC.mono {Q : Finset ℕ} {f : (X → Bool) → Bool} {s h s' h' : ℕ} (hf : HasAC Q f s h)
    (hs : s ≤ s') (hh : h ≤ h') : HasAC Q f s' h' := by
  obtain ⟨l, hl, ⟨d, hd, hfd⟩, hls⟩ := hf
  exact ⟨l, hl, ⟨d, hd.trans hh, hfd⟩, hls.trans hs⟩

/-- A literal: one entry, depth 0. -/
theorem HasAC.lit (Q : Finset ℕ) (i : X) (b : Bool) : HasAC Q (fun x => x i == b) 1 0 :=
  ⟨_, ACSeq.nil.lit i b, ⟨0, le_rfl, List.mem_cons_self⟩, le_rfl⟩

/-- A variable: one entry, depth 0. -/
theorem HasAC.var (Q : Finset ℕ) (i : X) : HasAC Q (fun x => x i) 1 0 := by
  have : (fun x : X → Bool => x i) = fun x => x i == true := by
    funext x; cases x i <;> rfl
  rw [this]; exact HasAC.lit Q i true

/-- A constant: one entry, depth 0. -/
theorem HasAC.const (Q : Finset ℕ) (b : Bool) : HasAC Q (fun _ : X → Bool => b) 1 0 :=
  ⟨_, ACSeq.nil.const b, ⟨0, le_rfl, List.mem_cons_self⟩, le_rfl⟩

/-- **Negation of the output**: one more entry and one more level (NOT gates count in depth). -/
theorem HasAC.not {Q : Finset ℕ} {f : (X → Bool) → Bool} {s h : ℕ} (hf : HasAC Q f s h) :
    HasAC Q (fun x => !f x) (s + 1) (h + 1) := by
  obtain ⟨l, hl, ⟨d, hd, hfd⟩, hls⟩ := hf
  exact ⟨_, hl.not hfd, ⟨d + 1, by omega, List.mem_cons_self⟩, by simp; omega⟩

/-- A gate whose inputs have depth at most `h` has depth at most `h + 1`. -/
theorem gateDepth_le {S : List (Entry X)} {h : ℕ} (hS : ∀ g ∈ S, g.2 ≤ h) :
    gateDepth S ≤ h + 1 := by
  unfold gateDepth
  suffices (S.map Prod.snd).foldr max 0 ≤ h by omega
  induction S with
  | nil => simp
  | cons g S ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (hS g List.mem_cons_self) (ih fun g' hg' => hS g' (List.mem_cons_of_mem _ hg'))

/-- Programs for the functions of a list, side by side: total size `≤ r s`, and the list of
their output entries, all of depth `≤ h`. -/
theorem exists_join {Q : Finset ℕ} {s h : ℕ} :
    ∀ Fs : List ((X → Bool) → Bool), (∀ F ∈ Fs, HasAC Q F s h) →
      ∃ L S : List (Entry X), ACSeq Q L ∧ L.length ≤ Fs.length * s ∧ S.map Prod.fst = Fs ∧
        ∀ g ∈ S, g ∈ L ∧ g.2 ≤ h
  | [], _ => ⟨[], [], .nil, by simp, rfl, by simp⟩
  | F :: Fs, hF => by
    obtain ⟨L, S, hL, hlen, hS, hmem⟩ :=
      exists_join Fs fun F' hF' => hF F' (List.mem_cons_of_mem _ hF')
    obtain ⟨l, hl, ⟨d, hd, hFd⟩, hls⟩ := hF F List.mem_cons_self
    refine ⟨l ++ L, (F, d) :: S, hL.append hl, ?_, by simp [hS], ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨List.mem_append_left _ hFd, hd⟩
      · exact ⟨List.mem_append_right _ (hmem g hg).1, (hmem g hg).2⟩

/-- **The AND of `r` functions** of size `≤ s` and depth `≤ h` has size `≤ r s + 1` and depth
`≤ h + 1`. -/
theorem HasAC.all {Q : Finset ℕ} {Fs : List ((X → Bool) → Bool)} {s h : ℕ}
    (hF : ∀ F ∈ Fs, HasAC Q F s h) :
    HasAC Q (fun x => Fs.all fun F => F x) (Fs.length * s + 1) (h + 1) := by
  obtain ⟨L, S, hL, hlen, rfl, hmem⟩ := exists_join Fs hF
  refine ⟨_ :: L, hL.and S fun g hg => (hmem g hg).1,
    ⟨gateDepth S, gateDepth_le fun g hg => (hmem g hg).2, ?_⟩, ?_⟩
  · have : (fun x => (S.map Prod.fst).all fun F => F x) = fun x => S.all fun g => g.1 x := by
      funext x; rw [List.all_map]; rfl
    rw [this]; exact List.mem_cons_self
  · rw [List.length_cons]
    omega

end Programs

/-! ## Literal substitutions -/

section Subst

variable {X Y : Type}

/-- A literal over `Y`: a constant, or a variable `v` read as `y v == b` (positively for
`b = true`, negatively for `b = false`). -/
inductive Literal (Y : Type)
  /-- The constant `b`. -/
  | const (b : Bool)
  /-- The literal `y v == b`. -/
  | var (v : Y) (b : Bool)

/-- The value of a literal. -/
def Literal.eval : Literal Y → (Y → Bool) → Bool
  | .const b, _ => b
  | .var v b, y => y v == b

/-- A literal substitution: every variable of `X` goes to a literal or a constant over `Y`. -/
def LitSubst (X Y : Type) := X → Literal Y

/-- The input on `X` obtained from an input on `Y`. -/
def LitSubst.apply (σ : LitSubst X Y) (y : Y → Bool) : X → Bool := fun i => (σ i).eval y

/-- An entry, read through a literal substitution (same depth). -/
def substEntry (σ : LitSubst X Y) (g : Entry X) : Entry Y := (g.1 ∘ σ.apply, g.2)

theorem gateDepth_map_substEntry (σ : LitSubst X Y) (S : List (Entry X)) :
    gateDepth (S.map (substEntry σ)) = gateDepth S := by
  unfold gateDepth
  rw [List.map_map]
  rfl

theorem countTrue_map_substEntry (σ : LitSubst X Y) (S : List (Entry X)) (y : Y → Bool) :
    countTrue (S.map (substEntry σ)) y = countTrue S (σ.apply y) := by
  unfold countTrue
  rw [List.filter_map, List.length_map]
  rfl

/-- A substituted literal is a literal or a constant. -/
theorem substEntry_lit (σ : LitSubst X Y) (i : X) (b : Bool) :
    (∃ c : Bool, substEntry σ (fun x => x i == b, 0) = (fun _ => c, 0)) ∨
      ∃ (v : Y) (c : Bool), substEntry σ (fun x => x i == b, 0) = (fun y => y v == c, 0) := by
  unfold substEntry
  rcases hσ : σ i with c | ⟨v, c⟩
  · refine Or.inl ⟨c == b, ?_⟩
    simp only [Prod.mk.injEq, and_true]
    funext y
    simp [Function.comp, LitSubst.apply, hσ, Literal.eval]
  · refine Or.inr ⟨v, c == b, ?_⟩
    simp only [Prod.mk.injEq, and_true]
    funext y
    simp only [Function.comp, LitSubst.apply, hσ, Literal.eval]
    cases y v <;> cases c <;> cases b <;> rfl

/-- **Literal substitution keeps size and depth.** Substituting literals and constants for the
variables of a program gives a program of the same length whose entries keep their depth. -/
theorem ACSeq.litSubst {Q : Finset ℕ} {l : List (Entry X)} (h : ACSeq Q l) (σ : LitSubst X Y) :
    ACSeq Q (l.map (substEntry σ)) := by
  induction h with
  | nil => exact .nil
  | lit i b _ ih =>
    rw [List.map_cons]
    rcases substEntry_lit σ i b with ⟨c, hc⟩ | ⟨v, c, hc⟩
    · rw [hc]; exact ih.const c
    · rw [hc]; exact ih.lit v c
  | const b _ ih => exact ih.const b
  | not _ hg ih => exact ih.not (List.mem_map_of_mem hg)
  | and S _ hS ih =>
    have hS' : ∀ g ∈ S.map (substEntry σ), g ∈ _ := fun g hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      exact List.mem_map_of_mem (hS g' hg')
    have he : substEntry σ (fun x => S.all fun g => g.1 x, gateDepth S) =
        (fun y => (S.map (substEntry σ)).all fun g => g.1 y, gateDepth (S.map (substEntry σ))) := by
      rw [gateDepth_map_substEntry]
      unfold substEntry
      simp only [Prod.mk.injEq, and_true]
      funext y
      rw [List.all_map]
      rfl
    rw [List.map_cons, he]
    exact ih.and _ hS'
  | or S _ hS ih =>
    have hS' : ∀ g ∈ S.map (substEntry σ), g ∈ _ := fun g hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      exact List.mem_map_of_mem (hS g' hg')
    have he : substEntry σ (fun x => S.any fun g => g.1 x, gateDepth S) =
        (fun y => (S.map (substEntry σ)).any fun g => g.1 y, gateDepth (S.map (substEntry σ))) := by
      rw [gateDepth_map_substEntry]
      unfold substEntry
      simp only [Prod.mk.injEq, and_true]
      funext y
      rw [List.any_map]
      rfl
    rw [List.map_cons, he]
    exact ih.or _ hS'
  | mod q hq S _ hS ih =>
    have hS' : ∀ g ∈ S.map (substEntry σ), g ∈ _ := fun g hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      exact List.mem_map_of_mem (hS g' hg')
    have he : substEntry σ (fun x => decide (countTrue S x % q = 0), gateDepth S) =
        (fun y => decide (countTrue (S.map (substEntry σ)) y % q = 0),
          gateDepth (S.map (substEntry σ))) := by
      rw [gateDepth_map_substEntry]
      simp only [countTrue_map_substEntry]
      rfl
    rw [List.map_cons, he]
    exact ih.mod q hq _ hS'

/-- **Literal substitution keeps size and depth**, for functions. -/
theorem HasAC.litSubst {Q : Finset ℕ} {f : (X → Bool) → Bool} {s h : ℕ} (hf : HasAC Q f s h)
    (σ : LitSubst X Y) : HasAC Q (f ∘ σ.apply) s h := by
  obtain ⟨l, hl, ⟨d, hd, hfd⟩, hls⟩ := hf
  exact ⟨_, hl.litSubst σ, ⟨d, hd, List.mem_map_of_mem (f := substEntry σ) hfd⟩,
    by rw [List.length_map]; exact hls⟩

/-- **The AND of `r` substituted copies** of a program of size `s` and depth `h` has size
`≤ r s + 1` and depth `≤ h + 1`. -/
theorem HasAC.andCopies {Q : Finset ℕ} {f : (X → Bool) → Bool} {s h : ℕ} (hf : HasAC Q f s h)
    (σs : List (LitSubst X Y)) :
    HasAC Q (fun y => σs.all fun σ => f (σ.apply y)) (σs.length * s + 1) (h + 1) := by
  have hF : ∀ F ∈ σs.map fun σ => f ∘ σ.apply, HasAC Q F s h := by
    intro F hF
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hF
    exact hf.litSubst σ
  have he : (fun y => σs.all fun σ => f (σ.apply y)) =
      fun y => (σs.map fun σ => f ∘ σ.apply).all fun F => F y := by
    funext y
    rw [List.all_map]
    rfl
  rw [he, ← List.length_map (f := fun σ => f ∘ σ.apply)]
  exact HasAC.all hF

end Subst

/-! ## `MOD_q` and the promise reduction -/

section Mod

/-- The number of ones of a bit string. -/
def ones {n : ℕ} (y : Fin n → Bool) : ℕ := (univ.filter fun i => y i = true).card

/-- `MOD_q` on `n` bits: true iff the number of ones is `≡ 0 mod q`. -/
def modFn (q n : ℕ) (y : Fin n → Bool) : Bool :=
  decide ((univ.filter fun i => y i = true).card % q = 0)

theorem modFn_eq (q n : ℕ) (y : Fin n → Bool) : modFn q n y = decide (ones y % q = 0) := rfl

theorem copies_lt {c n k : ℕ} (hk : k < c * n) : k % n < n :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk)

/-- `c` copies of `z`, padded with `false` up to `t` bits. -/
def copies (t c : ℕ) {n : ℕ} (z : Fin n → Bool) : Fin t → Bool := fun k =>
  if hk : (k : ℕ) < c * n then z ⟨k % n, copies_lt hk⟩ else false

/-- The copies as a literal substitution (positive literals and the constant `false`). -/
def copiesSubst (t c n : ℕ) : LitSubst (Fin t) (Fin n) := fun k =>
  if hk : (k : ℕ) < c * n then .var ⟨k % n, copies_lt hk⟩ true else .const false

theorem copiesSubst_apply (t c n : ℕ) (z : Fin n → Bool) :
    (copiesSubst t c n).apply z = copies t c z := by
  funext k
  simp only [LitSubst.apply, copiesSubst, copies]
  split_ifs with hk
  · simp [Literal.eval]
  · rfl

/-- **Counting the copies.** If `c n ≤ t`, the `c` copies of `z` have `c` times as many ones. -/
theorem ones_copies {t c n : ℕ} (hc : c * n ≤ t) (z : Fin n → Bool) :
    ones (copies t c z) = c * ones z := by
  set zN : ℕ → ℕ := fun i => if h : i < n then (if z ⟨i, h⟩ = true then 1 else 0) else 0
    with hzN
  have hz : ones z = ∑ i ∈ range n, zN i := by
    rw [ones, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hzN, i.isLt]
  have hcp : ones (copies t c z) = ∑ k ∈ range t, (if k < c * n then zN (k % n) else 0) := by
    rw [ones, Finset.card_filter,
      ← Fin.sum_univ_eq_sum_range (fun k => if k < c * n then zN (k % n) else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) < c * n
    · simp [copies, hk, hzN, copies_lt hk]
    · simp [copies, hk]
  have hsplit : ∑ k ∈ range t, (if k < c * n then zN (k % n) else 0) =
      ∑ k ∈ range (c * n), zN (k % n) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [Finset.sum_range_add,
      Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.1 hk),
      Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), add_zero]
  have hblocks : ∀ c : ℕ, ∑ k ∈ range (c * n), zN (k % n) = c * ∑ i ∈ range n, zN i := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]
  rw [hcp, hsplit, hblocks, hz]

/-- **The promise reduction** (CIRCUIT-RUNGS §3, referee R4's `(q − 1)`-copy form). For `q`
prime, let `P` be `true` on every input whose number of ones is `≡ 0 (mod q)` and `false` on every
input whose number of ones is `≡ 1 (mod q)`. If `(q − 1) n ≤ t`, then `z : Fin n → Bool` has
`≡ 0 (mod q)` ones iff `P` accepts the `c` copies of `z` for every `c = 1, …, q − 1`. -/
theorem mod_iff_forall_copies {q t n : ℕ} (hq : q.Prime) (hn : (q - 1) * n ≤ t)
    (P : (Fin t → Bool) → Bool) (h0 : ∀ y, ones y % q = 0 → P y = true)
    (h1 : ∀ y, ones y % q = 1 → P y = false) (z : Fin n → Bool) :
    ones z % q = 0 ↔ ∀ c ∈ List.range' 1 (q - 1), P (copies t c z) = true := by
  have hcn : ∀ c ∈ List.range' 1 (q - 1), c * n ≤ t := fun c hc => by
    rw [List.mem_range'_1] at hc
    exact (Nat.mul_le_mul_right n (by omega)).trans hn
  constructor
  · intro hz c hc
    apply h0
    rw [ones_copies (hcn c hc), Nat.mul_mod, hz, mul_zero, Nat.zero_mod]
  · intro hall
    by_contra hnz
    have hcop : Nat.Coprime (ones z) q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => hnz (Nat.mod_eq_zero_of_dvd hd)).symm
    obtain ⟨m, hmq, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq.one_lt
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [mul_zero, Nat.zero_mod] at hm
      exact absurd hm (by norm_num)
    have hc : m ∈ List.range' 1 (q - 1) := List.mem_range'_1.2 ⟨by omega, by omega⟩
    have h := h1 _ (by rw [ones_copies (hcn m hc), Nat.mul_comm]; exact hm)
    rw [hall m hc] at h
    exact Bool.noConfusion h

/-- **Promise solver ⇒ `MOD_q`** (CIRCUIT-RUNGS §3). For `q` prime and `(q − 1) n ≤ t`, a program
of size `s` and depth `h` (gate set `Q`) for any `P` that is `true` on inputs with `≡ 0 (mod q)`
ones and `false` on inputs with `≡ 1 (mod q)` ones gives a program for `MOD_q` on `n` bits of size
`(q − 1) s + 1` and depth `h + 1`, with the same gate set: `MOD_q(z) = ⋀_{c=1}^{q−1} P(z^{×c})`. -/
theorem promise_to_mod {Q : Finset ℕ} {q t n : ℕ} (hq : q.Prime) (hn : (q - 1) * n ≤ t)
    {P : (Fin t → Bool) → Bool} {s h : ℕ} (hP : HasAC Q P s h)
    (h0 : ∀ y, ones y % q = 0 → P y = true) (h1 : ∀ y, ones y % q = 1 → P y = false) :
    HasAC Q (modFn q n) ((q - 1) * s + 1) (h + 1) := by
  set Fs : List ((Fin n → Bool) → Bool) :=
    (List.range' 1 (q - 1)).map fun c z => P (copies t c z) with hFs
  have hF : ∀ F ∈ Fs, HasAC Q F s h := by
    intro F hF
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hF
    have he : (fun z => P (copies t c z)) = P ∘ (copiesSubst t c n).apply := by
      funext z
      rw [Function.comp_apply, copiesSubst_apply]
    rw [he]
    exact hP.litSubst _
  have hmod : modFn q n = fun z => Fs.all fun F => F z := by
    funext z
    rw [modFn_eq, Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true,
      mod_iff_forall_copies hq hn P h0 h1 z, hFs, List.forall_mem_map]
  rw [hmod]
  have hlen : Fs.length = q - 1 := by rw [hFs, List.length_map, List.length_range']
  have := HasAC.all hF
  rwa [hlen] at this

end Mod

/-! ## The classical lower bounds (definitions only, never assumed) -/

/-- **Håstad's bound** [classical: Ajtai 1983; Furst–Saxe–Sipser 1984; Yao 1985; Håstad 1986],
robust form. For every depth `h` there are `ε > 0` and `n₀` such that every depth-`h` AC⁰ program
for `MOD₂` on `n ≥ n₀` bits has at least `exp(n^ε)` entries.

Why this is true in the `ACSeq` model. Every convention of `ACSeq` can only make a circuit larger
or deeper than its textbook counterpart (unbounded fan-in AND and OR gates over the literals
`x_i`, `¬x_i`, size = number of gates, depth = number of gate levels):
* a program with `s` entries and depth `h` (no MOD gate, `Q = ∅`) is a circuit of AND, OR and NOT
  gates with at most `s` gates and depth `h`: literals are inputs, constants can be propagated
  away, repeated inputs of an AND or OR gate are harmless;
* NOT gates count one level here; pushing them to the inputs by De Morgan (keep both polarities of
  every gate) at most doubles the size and does not increase the depth;
* `MOD₂` here is "even number of ones", the negation of parity; the De Morgan dual of a circuit
  computes the negation with the same size and depth.
So a program of size `s` and depth `h ≥ 2` gives a textbook depth-`h` circuit for parity of size
`≤ 2 s`, and Håstad's `2^{Ω(n^{1/(h−1)})}` gives `s ≥ exp(n^ε)` for any `ε < 1/(h − 1)` and `n`
large. For `h ≤ 1` an entry is a literal, a constant, or an AND, OR or NOT of literals and
constants, and none of these is `MOD₂` on `n ≥ 2` bits, so the statement holds with `n₀ = 2`. The
exponent `ε` is existential precisely so that these polynomial losses are absorbed. Not
formalised: this whole argument; the definition is only ever used as an explicit hypothesis. -/
def HastadBound : Prop :=
  ∀ h : ℕ, ∃ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s : ℕ,
    HasAC (X := Fin n) ∅ (modFn 2 n) s h → Real.exp ((n : ℝ) ^ ε) ≤ s

/-- **The Razborov–Smolensky bound** [classical: Razborov 1987; Smolensky 1987], robust form. For
distinct primes `p, q` and every depth `h` there are `ε > 0` and `n₀` such that every depth-`h`
AC⁰[p] program for `MOD_q` on `n ≥ n₀` bits has at least `exp(n^ε)` entries.

Why this is true in the `ACSeq` model. A program with `s` entries and depth `h` over `Q = {p}` is
a textbook AC⁰[p] circuit (unbounded fan-in AND, OR, NOT and `MOD_p` gates over the literals)
after harmless changes:
* a `MOD_p` gate here may read the same entry several times; only the multiplicity mod `p`
  matters, so give each entry at most `p − 1` copies through fan-in-1 AND gates (size `≤ p s`,
  depth `≤ 2 h`);
* `MOD_p` and `MOD_q` here mean "`≡ 0`"; the textbook "`≢ 0`" costs one NOT gate per MOD gate
  and one at the output (size `≤ 2 p s + 1`, depth `≤ 3 h + 1`);
* constants can be propagated away.
Smolensky's bound `exp(Ω(n^{1/(2d)}))` at depth `d = 3 h + 1` then gives `s ≥ exp(n^ε)` for some
`ε > 0` depending on `h`, `p` and `q`, for `n` large. The existential exponent absorbs the
polynomial losses. `q` must be prime: `MOD_{p^k}` is in AC⁰[p] (CIRCUIT-RUNGS §3, what was
repaired). Not formalised: this whole argument; the definition is only ever used as an explicit
hypothesis. -/
def SmolenskyBound : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ h : ℕ, ∃ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ s : ℕ, HasAC (X := Fin n) {p} (modFn q n) s h → Real.exp ((n : ℝ) ^ ε) ≤ s

end ACCircuit

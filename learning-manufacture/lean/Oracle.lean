import Universal
import Headline

/-! # The dichotomy relativizes

An **oracle system** is a deterministic transition system whose step may consult an arbitrary
oracle `O : List Bool → Bool`, adaptively and any number of times: formally, a family of steps
indexed by the oracle. Fixing the oracle gives an ordinary `General.System`, `T.rel O`.

Because `owfComplete_iff_moves`, `dichotomy_all_systems` and `secret_needs_noncommuting` are
generic in the state type, the lesson type and the step function, they hold for `T.rel O`
verbatim, for every oracle system `T` and every oracle `O`: they are direct instances
(`dichotomy_relativizes`). `prediction_excludes_secret` is a statement about the guarded `Net`
with Goldreich predicate `P`, generic in `P`; it holds verbatim for the oracle predicate
`P z = O (List.ofFn z)` (`prediction_excludes_secret_rel`), and its system-level content
(commutation ⇒ unique final / predictability; two finals ⇒ non-commuting pair) holds for every
oracle system (`dichotomy_relativizes`, part 4).

The oracle can change *which side* of the dichotomy a system is on (`flip_frozen`,
`flip_moves`), but not the dichotomy itself. The content is combinatorial: the dichotomy and
the circuit embeddings hold for oracle-augmented systems. No statement here involves running
time or a complexity class, so the result carries no Baker–Gill–Solovay-type consequence about
separating complexity classes.

Finally `compiler_size`: the universal compiler uses `2 (n + G) + 2 m` copies, every enabling
condition reads at most `6` copies (total wiring at most `6 · (2 (n + G) + 2 m)`), and every
admissible history, in particular the honest encoding, has exactly `2 (n + G) + 2 m` lessons:
all linear in the circuit size `n + G + m`. This bounds sizes, not running times; the
polynomial running time of the compiler's maps is argued on paper. -/

namespace Oracle

open General General.System Universal HardHalf Finset

/-- An oracle: a Boolean function on bit strings. -/
abbrev Orc := List Bool → Bool

/-- **Oracle system.** The step may depend on the oracle in an arbitrary way (any number of
adaptive queries); the initial state may depend on it too. -/
structure OracleSystem (σ α : Type*) where
  step : Orc → σ → α → σ
  init : Orc → σ

/-- The system relative to the oracle `O`. -/
def OracleSystem.rel {σ α : Type*} (T : OracleSystem σ α) (O : Orc) : System σ α :=
  ⟨T.step O, T.init O⟩

/-- The one-query form: the step computes a query `q s a`, asks the oracle, and branches on the
answer (`if O (q s a) then s₁ else s₀`). -/
def oneQuery {σ α : Type*} (q : σ → α → List Bool) (st : σ → α → Bool → σ) (i : σ) :
    OracleSystem σ α :=
  ⟨fun O s a => st s a (O (q s a)), fun _ => i⟩

/-- Every system is an oracle system that ignores its oracle: the oracle class contains the
unrelativized class, so nothing is lost by stating results for oracle systems. -/
def ofSystem {σ α : Type*} (T : System σ α) : OracleSystem σ α := ⟨fun _ => T.step, fun _ => T.init⟩

theorem ofSystem_rel {σ α : Type*} (T : System σ α) (O : Orc) : (ofSystem T).rel O = T := rfl

variable {σ α : Type*}

/-- **The dichotomy relativizes.** For every oracle system `T` and every oracle `O`, the
following hold verbatim for `T.rel O`:
1. `owfComplete_iff_moves`;
2. `dichotomy_all_systems` (for every curriculum `K`);
3. `secret_needs_noncommuting`;
4. the system-level content of `prediction_excludes_secret`: commutation ⇒ predictable and
   at most one reachable final; two reachable finals ⇒ a non-commuting pair at a reachable state.
Each part is the unrelativized theorem applied to the system `T.rel O`. -/
theorem dichotomy_relativizes (T : OracleSystem σ α) (O : Orc) :
    -- 1
    (OWFComplete (T.rel O) ↔ ∃ s, (T.rel O).Reach Set.univ s ∧ ∃ a, (T.rel O).step s a ≠ s) ∧
    -- 2
    (∀ K : Multiset α,
      ((T.rel O).CommuteOn {x | x ∈ K} →
        (T.rel O).Predictable K ∧
          ∀ h h', Admissible K h → Admissible K h' → h' ∈ (T.rel O).Paths K ((T.rel O).run h)) ∧
      (Race (T.rel O) → OWFComplete (T.rel O) ∧
        ∀ (n G m : ℕ) (C : Circuit n G m), ∃ s₀, (T.rel O).Reach Set.univ s₀ ∧
          ∃ W : Wiring σ α (Rail (n + G) m) (Rail (n + G) m), W.Local 6 ∧
            ∃ E : Embedding (W.sys (T.rel O) s₀) (Admissible (univ : Finset (Rail (n + G) m)).val) C,
              E.Transfers ∧ (∀ y x, (∃ h, E.Key y h ∧ E.ex h = x) ↔ C.eval x = y) ∧
              ∀ x x', C.eval x ≠ C.eval x' →
                ¬ (W.sys (T.rel O) s₀).CommuteOn {l | l ∈ (univ : Finset (Rail (n + G) m)).val}) ∧
      (Frozen (T.rel O) → ¬ OWFComplete (T.rel O))) ∧
    -- 3
    (∀ (K : Multiset α) (h h' : List α), Admissible K h → Admissible K h' →
      (T.rel O).run h ≠ (T.rel O).run h' →
      ∃ s a b, (T.rel O).Reach {x | x ∈ K} s ∧ a ∈ K ∧ b ∈ K ∧ a ≠ b ∧
        (T.rel O).step ((T.rel O).step s a) b ≠ (T.rel O).step ((T.rel O).step s b) a) ∧
    -- 4
    (∀ A : Set α, (T.rel O).CommuteOn A → ∀ g g', (T.rel O).Reach A g → (T.rel O).Final A g →
      (T.rel O).Reach A g' → (T.rel O).Final A g' → g = g') ∧
    (∀ (A : Set α) (g g' : σ), (T.rel O).Reach A g → (T.rel O).Final A g →
      (T.rel O).Reach A g' → (T.rel O).Final A g' → g ≠ g' →
      ∃ s a b, (T.rel O).Reach A s ∧ a ∈ A ∧ b ∈ A ∧ a ≠ b ∧
        (T.rel O).step ((T.rel O).step s a) b ≠ (T.rel O).step ((T.rel O).step s b) a) :=
  ⟨owfComplete_iff_moves,
   fun K => dichotomy_all_systems (T.rel O) K,
   fun _ _ _ ah ah' ne => secret_needs_noncommuting ah ah' ne,
   fun _ hc _ _ hg fg hg' fg' => final_unique_of_commuteOn hc hg fg hg' fg',
   fun _ _ _ hg fg hg' fg' ne => noncommuting_of_two_finals hg fg hg' fg' ne⟩

/-- The one-query form (`step s a := if O (q s a) then … else …`) is a
special case. -/
theorem dichotomy_relativizes_oneQuery (q : σ → α → List Bool) (st : σ → α → Bool → σ) (i : σ)
    (O : Orc) :
    OWFComplete ((oneQuery q st i).rel O) ↔
      ∃ s, ((oneQuery q st i).rel O).Reach Set.univ s ∧ ∃ a, st s a (O (q s a)) ≠ s :=
  owfComplete_iff_moves

/-! ## The oracle decides the side, not the dichotomy -/

/-- A one-lesson counter that moves iff the oracle accepts the empty string. -/
def flip : OracleSystem ℕ Unit := oneQuery (fun _ _ => []) (fun k _ b => if b then k + 1 else k) 0

theorem flip_frozen : Frozen (flip.rel fun _ => false) := by
  intro s _ a
  rfl

theorem flip_moves : OWFComplete (flip.rel fun _ => true) :=
  owfComplete_of_moves ⟨0, .init, (), by simp [flip, oneQuery, OracleSystem.rel]⟩

theorem flip_side_depends_on_oracle :
    ¬ OWFComplete (flip.rel fun _ => false) ∧ OWFComplete (flip.rel fun _ => true) :=
  ⟨not_owfComplete_of_frozen flip_frozen, flip_moves⟩

/-! ## `prediction_excludes_secret` with an oracle predicate -/

open OrderNecessity OrderGoldreich in
/-- `prediction_excludes_secret` holds verbatim when the Goldreich predicate is an oracle:
`P z = O (List.ofFn z)`, for every oracle `O` (it is generic in `P`). -/
theorem prediction_excludes_secret_rel {n m : ℕ} (O : Orc) (S : Fin m → Fin 5 → Fin n)
    (hS : ∀ j, ∃ k k', S j k ≠ S j k') :
    (∀ i : Fin n,
      (OrderGoldreich.net (fun z => O (List.ofFn z)) S).Competition (curriculum n) (Kind.r i false : Kind n m).idx) ∧
    (∀ x x' : Fin n → Bool, OrderGoldreich.f (fun z => O (List.ofFn z)) S x ≠
        OrderGoldreich.f (fun z => O (List.ofFn z)) S x' →
      OrderGoldreich.final (fun z => O (List.ofFn z)) S (OrderGoldreich.honest x) ≠
        OrderGoldreich.final (fun z => O (List.ofFn z)) S (OrderGoldreich.honest x')) := by
  have H := prediction_excludes_secret (P := fun z => O (List.ofFn z)) hS
  exact ⟨H.2.2.1, fun x x' ne => (H.2.2.2 x x' ne).2.2.2.2⟩

/-! ## Size of the universal compiler -/

/-- `Rail N m` has `2 N + 2 m` elements. -/
theorem card_rail (N m : ℕ) : Fintype.card (Rail N m) = 2 * N + 2 * m := by
  let e : Rail N m ≃ (Fin N × Bool) ⊕ (Fin m × Bool) :=
    { toFun := fun r => match r with
        | .w k u => .inl (k, u)
        | .o j v => .inr (j, v)
      invFun := fun p => match p with
        | .inl (k, u) => .w k u
        | .inr (j, v) => .o j v
      left_inv := fun r => by cases r <;> rfl
      right_inv := fun p => by rcases p with ⟨k, u⟩ | ⟨j, v⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum, Fintype.card_prod]
  omega

/-- **Linear size of the universal compiler.** For a circuit with `n` inputs,
`G` gates and `m` outputs and any moving lesson `a` at `s`: the wiring `C.wiring s a` has
`2 (n + G) + 2 m` copies and as many composite lessons; every enabling condition reads at most
`6` copies, so the total wiring size is at most `6 · (2 (n + G) + 2 m)`; every admissible history
(in particular the honest encoding `honest C x`) has exactly `2 (n + G) + 2 m` lessons. -/
theorem compiler_size {n G m : ℕ} (C : Circuit n G m) (s : σ) (a : α) :
    Fintype.card (Rail (n + G) m) = 2 * (n + G) + 2 * m ∧
    (C.wiring s a).Local 6 ∧
    ∑ r, ((C.wiring s a).reads r).card ≤ 6 * (2 * (n + G) + 2 * m) ∧
    (∀ h : List (Rail (n + G) m), Admissible (univ : Finset (Rail (n + G) m)).val h →
      h.length = 2 * (n + G) + 2 * m) ∧
    ∀ x, (Universal.honest C x).length = 2 * (n + G) + 2 * m := by
  have len : ∀ h : List (Rail (n + G) m), Admissible (univ : Finset (Rail (n + G) m)).val h →
      h.length = 2 * (n + G) + 2 * m := by
    intro h ah
    have := congrArg Multiset.card ah
    rw [Multiset.coe_card, Finset.card_val, Finset.card_univ, card_rail] at this
    exact this
  refine ⟨card_rail _ _, C.wiring_local s a, ?_, len, fun x => len _ (honest_adm x)⟩
  calc ∑ r, ((C.wiring s a).reads r).card ≤ ∑ _r : Rail (n + G) m, 6 :=
        Finset.sum_le_sum fun r _ => C.wiring_local s a r
    _ = 6 * (2 * (n + G) + 2 * m) := by
        rw [Finset.sum_const, Finset.card_univ, card_rail]; simp [mul_comm]

end Oracle

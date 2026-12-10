import SpineProof
import HostMap

/-! # The image bridge: membership in `Im F_H` is a projection of the native function

Context. `SpineProof.lean` reduces the spine to circuit lower bounds for the native function
`nativeFn M K` (slice `(M, K)`: is the state written in the state bits a lived past of the
curriculum written in the incidence bits?). Its open hypothesis `MissingLowerBound` asks for
separator lower bounds on the instance curricula `C_b` of `A₅` systems. `HostMap.lean` studies the
host map `F_H = hostMap W : G^n → G^m` and proves `Satisfiable W b ↔ b ∈ Im F_H`
(`HostMap.satisfiable_iff`). This file, by collaborator LI, connects the two through the whole
image: deciding `b ∈ Im F_H`, with `b` as the input, is a projection of one slice of `nativeFn`,
by constants and input bits (no negation). So a circuit lower bound for membership in `Im F_H`
refutes `NativeInPpoly`.

Setting. `G` is a finite group and `W : Fin m → Fin 3 → Fin n` are the scopes of a host with `n`
variables and `m` constraints. The input is the one-hot encoding `oneHot b : Fin m × G → Bool`,
`X_{j,h} = [b_j = h]`, of `b : Fin m → G`. The native slice is `(M, K)`: `M = |Port m G|` ports,
numbered by `Fintype.equivFin` exactly as in `instanceCurriculum`, and `K = |Row n m G|` lessons,
where `Row n m G = (Fin n × G) ⊕ (Fin m × G × G)` indexes the rows of the incidence matrix (also
numbered by `Fintype.equivFin`):
- the row `Var(v, g)` is the constant lesson `ports W (Var(v, g))`;
- the row `Con(j, u, w')` is the lesson `Con(j, (u, w', (u w')⁻¹ b_j))`: it holds `c_j` and `σ_j`
  (constants), the cell `(j, 0, h)` iff `h = u` and the cell `(j, 1, h)` iff `h = w'`
  (constants), and the cell `(j, 2, h)` iff `(u w')⁻¹ b_j = h`, i.e. iff `X_{j, u w' h} = 1`: an
  input bit, unnegated. It holds no other port.
Every state bit is the constant `1`, so the slice asks whether the full state is a lived past,
i.e. whether the written curriculum has an exact cover.

Main results
1. `hasExactCover_mono`, `hasExactCover_congr` : whether a curriculum has an exact cover depends
   only on its set of lessons, not on their order or multiplicities (in a packing a nonempty
   lesson occurs at most once, since the lessons are pairwise disjoint, and empty lessons can be
   dropped).
2. `imgSubst W` : the substitution above, a `MonoCircuit.Subst` that does not depend on `b`.
   `mem_curOf_imgSubst_iff` : on `oneHot b` the written curriculum has the same lessons as
   `instanceCurriculum W b`. The rows `Con(j, u, w')` give exactly the valid lessons `Con(j, a)`
   (`rowLabel_valid`, `exists_rowLabel`); the two lists may differ in order and repetitions (for
   instance the rows `Var(v, g)` of a variable `v` in no scope are all empty).
3. **`nativeFn_imgSubst`** : `nativeFn M K ((imgSubst W).apply (oneHot b)) =
   [b ∈ Set.range (hostMap W)]` for every `b`, through `hasExactCover_congr`,
   `instanceCurriculum_hasExactCover_iff` and `HostMap.satisfiable_iff`.
4. `circuit_transfer` : a circuit of size `s` for the slice `(M, K)` gives a circuit of size `s`
   that decides `b ∈ Im F_H` on every one-hot input (`CircuitSizeLE.subst`).
5. Families. `ImageLowerBound G n m W` : for every degree `e`, some member has no circuit of
   size `(M i + K i + 2)^e` that is correct on all one-hot inputs; `spine_image` : it refutes
   `NativeInPpoly`. `ImageLowerBoundHost G n m W` : the same with the host size
   `(n i + m i + 2)^e`; `ImageLowerBoundHost.toImageLowerBound`, `spine_image_host`.
   `ImageMissingLowerBound` : some family of `A₅` hosts satisfies `ImageLowerBoundHost`;
   `spine_image_a5`, and through `SpineProof.nativeInPpoly_of_inPpoly`, `spine_image_ec`
   (`¬ InPpoly ExactCoverLang`) and `np_not_in_ppoly_image` (with `ECinNP`).
6. Sizes. `portCount_eq` : `M = (2 + 3|G|) m`; `rowCount_eq` : `K = |G| n + |G|² m`;
   `slice_le_host` : `M + K + 2 ≤ (|G| + 1)(|G| + 2)(n + m + 2)`. Non-vacuity:
   `exists_image_circuit` (every host has a function correct on all one-hot inputs with a
   circuit of finite size, so a size bound is a genuine restriction).

Remarks
- The right-hand side `b` varies: it is written in the incidence bits, and the state is always
  full. This is not a statement about one fixed curriculum `C_b`, and it does NOT give
  `MemLowerBound` (nor `InvLowerBound`, `SepLowerBound`) for a fixed `C_b`. It is a second entry
  into `¬ NativeInPpoly`, parallel to `MissingLowerBound`.
- The bridge transports any lower bound on membership in `Im F_H`, against a circuit class closed
  under substitution of constants and variables, to the native function at the same size. Here
  the class is `CircuitSizeLE` (straight-line programs over AND, OR, NOT). A substitution sends
  each variable to a variable or a constant, never to a negated variable, so
  `MonoCircuit.NSeq.subst` also keeps the number of negations, and the same substitution would
  transport monotone or negation-limited lower bounds (not stated here).
- Size measure. `ImageLowerBound` uses `M + K + 2`, the measure of the native slice in
  `NativeInPpoly`, so `spine_image` is immediate. For a fixed group it is linear in `n + m`
  (`slice_le_host`), so the host measure `n + m + 2` of `ImageLowerBoundHost` defines the same
  polynomial sizes (`toImageLowerBound` multiplies the exponent by `(|G| + 1)(|G| + 2) + 1`).
- The functions are constrained only on one-hot inputs (a promise problem). The total function
  that also rejects every non-one-hot input is one of them; conversely a one-hot check costs
  `O(|G|² m)` gates, so the two versions have the same polynomial sizes (not formalised).

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only. The
lower bounds `ImageLowerBound`, `ImageLowerBoundHost` and `ImageMissingLowerBound` are hypotheses
(definitions of propositions, never postulated) and are open; `ImageMissingLowerBound` implies
`¬ InPpoly ExactCoverLang`, so it faces the known barriers.
-/

namespace ImageBridge

open Finset SpineProof GadgetCurriculum HostMap

/-! ## Part A. Exact covers depend only on the set of lessons -/

section Congr

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Monotonicity in the set of lessons.** If every lesson of `c₁` is a lesson of `c₂`, an exact
cover of `c₁` gives one of `c₂`: drop the empty lessons of the packing; the others are pairwise
disjoint and nonempty, hence distinct, so they form a sub-multiset of `c₂`. -/
theorem hasExactCover_mono {c₁ c₂ : List (Finset α)} (h : ∀ L ∈ c₁, L ∈ c₂)
    (h₁ : HasExactCover c₁) : HasExactCover c₂ := by
  rw [hasExactCover_iff] at h₁ ⊢
  obtain ⟨P, hP, hd, hU⟩ := h₁
  have hd' : (P.filter fun L => decide L.Nonempty).Pairwise Disjoint := hd.filter _
  refine ⟨P.filter fun L => decide L.Nonempty, ?_, hd', ?_⟩
  · refine List.Nodup.subperm ?_ fun L hL => h L (hP.subset (List.mem_of_mem_filter hL))
    refine hd'.imp_of_mem fun ha _ hab he => ?_
    subst he
    have hne := (List.mem_filter.1 ha).2
    exact (decide_eq_true_iff.1 hne).ne_empty ((Finset.disjoint_self_iff_empty _).1 hab)
  · rw [← hU]
    ext x
    simp only [M2.mem_bigU, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨L, ⟨hL, -⟩, hx⟩
      exact ⟨L, hL, hx⟩
    · rintro ⟨L, hL, hx⟩
      exact ⟨L, ⟨hL, x, hx⟩, hx⟩

/-- **Exact covers depend only on the set of lessons**, not on their order or multiplicities. -/
theorem hasExactCover_congr {c₁ c₂ : List (Finset α)} (h : ∀ L, L ∈ c₁ ↔ L ∈ c₂) :
    HasExactCover c₁ ↔ HasExactCover c₂ :=
  ⟨hasExactCover_mono fun L hL => (h L).1 hL, hasExactCover_mono fun L hL => (h L).2 hL⟩

end Congr

/-! ## Part B. The one-hot input and the rows of the incidence matrix -/

/-- The rows of the incidence matrix: `Var(v, g)` for `(v, g) : Fin n × G`, and `Con(j, u, w')`
for `(j, u, w') : Fin m × G × G`. -/
abbrev Row (n m : ℕ) (G : Type) := (Fin n × G) ⊕ (Fin m × G × G)

/-- `M = |Port m G|`: the number of ports, the first dimension of the native slice. -/
abbrev portCount (m : ℕ) (G : Type) [Fintype G] : ℕ := Fintype.card (Port m G)

/-- `K = |Row n m G|`: the number of rows, the second dimension of the native slice. -/
abbrev rowCount (n m : ℕ) (G : Type) [Fintype G] : ℕ := Fintype.card (Row n m G)

/-- The one-hot encoding of a right-hand side: `X_{j,h} = [b_j = h]`. -/
def oneHot {m : ℕ} {G : Type} [DecidableEq G] (b : Fin m → G) : Fin m × G → Bool :=
  fun p => decide (b p.1 = p.2)

section Rows

variable {n m : ℕ} {G : Type} [Group G] [DecidableEq G]

/-- The label of a row on the input `b`: `Var(v, g)`, or `Con(j, a)` with
`a = (u, w', (u w')⁻¹ b_j)`. -/
def rowLabel (b : Fin m → G) : Row n m G → Label n m G
  | .inl (v, g) => .var v g
  | .inr (j, u, w) => .con j ![u, w, (u * w)⁻¹ * b j]

omit [DecidableEq G] in
/-- Every row names a lesson of `C_b`: `u w' ((u w')⁻¹ b_j) = b_j`. -/
theorem rowLabel_valid (b : Fin m → G) (r : Row n m G) : Label.Valid b (rowLabel b r) := by
  rcases r with ⟨v, g⟩ | ⟨j, u, w⟩
  · trivial
  · show u * w * ((u * w)⁻¹ * b j) = b j
    exact mul_inv_cancel_left (u * w) (b j)

omit [DecidableEq G] in
/-- Every lesson of `C_b` is named by a row: `Con(j, a)` with `a₀ a₁ a₂ = b_j` is the row
`Con(j, a₀, a₁)`, since then `a₂ = (a₀ a₁)⁻¹ b_j`. -/
theorem exists_rowLabel {b : Fin m → G} {ℓ : Label n m G} (h : Label.Valid b ℓ) :
    ∃ r : Row n m G, rowLabel b r = ℓ := by
  cases ℓ with
  | var v g => exact ⟨.inl (v, g), rfl⟩
  | con j a =>
    refine ⟨.inr (j, a 0, a 1), ?_⟩
    have h' : a 0 * a 1 * a 2 = b j := h
    simp only [rowLabel, Label.con.injEq, true_and]
    funext r
    fin_cases r
    · rfl
    · rfl
    · show (a 0 * a 1)⁻¹ * b j = a 2
      rw [← h', inv_mul_cancel_left]

/-- The entry of the incidence matrix at row `r` and port `q`, as a literal: a constant, or (at
the cell `(j, 2, h)` of a row `Con(j, u, w')`) the input bit `X_{j, u w' h}`. It does not depend
on `b`. -/
def rowBit (W : Fin m → Fin 3 → Fin n) : Row n m G → Port m G → (Fin m × G) ⊕ Bool
  | .inl (v, g), q => .inr (decide (Label.Mem W (.var v g) q))
  | .inr (j, _, _), .con j' => .inr (decide (j' = j))
  | .inr (j, _, _), .sel j' => .inr (decide (j' = j))
  | .inr (j, u, w), .cell j' r h =>
    if j' = j then
      if r = 0 then .inr (decide (h = u))
      else if r = 1 then .inr (decide (h = w))
      else .inl (j, u * w * h)
    else .inr false

/-- On the one-hot input of `b`, the literal `rowBit W r q` reads the incidence of the port `q`
in the lesson named by `rowLabel b r`. -/
theorem rowBit_oneHot (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) (r : Row n m G)
    (q : Port m G) :
    Sum.elim (oneHot b) id (rowBit W r q) = decide (Label.Mem W (rowLabel b r) q) := by
  rcases r with ⟨v, g⟩ | ⟨j, u, w⟩
  · rfl
  · cases q with
    | con j' => rfl
    | sel j' => rfl
    | cell j' r h =>
      by_cases hj : j' = j
      · subst hj
        fin_cases r
        · simp [rowBit, rowLabel, Label.Mem]
        · simp [rowBit, rowLabel, Label.Mem]
        · simp only [rowBit, rowLabel, Label.Mem]
          simp only [ite_true, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false,
            Sum.elim_inl, true_and, Matrix.cons_val]
          show decide (b j' = u * w * h) = _
          exact decide_eq_decide.2 (eq_comm.trans eq_inv_mul_iff_mul_eq.symm)
      · simp [rowBit, rowLabel, Label.Mem, hj]

end Rows

/-! ## Part C. The bridge substitution and the main identity -/

section Bridge

variable {n m : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- **The bridge substitution.** The incidence bit of lesson `i` and port `p` of the native
slice `(M, K)` becomes the literal `rowBit W r q` of the row `r` and the port `q` numbered `i`
and `p` (by `Fintype.equivFin`, as in `instanceCurriculum`); every state bit becomes the constant
`true`. -/
noncomputable def imgSubst (W : Fin m → Fin 3 → Fin n) :
    MonoCircuit.Subst (NVar (portCount m G) (rowCount n m G)) (Fin m × G)
  | .inl (i, p) =>
    rowBit W ((Fintype.equivFin (Row n m G)).symm i) ((Fintype.equivFin (Port m G)).symm p)
  | .inr _ => .inr true

/-- A substitution reads a literal: an input bit or a constant. -/
theorem apply_eq_elim {X Y : Type} (σ : MonoCircuit.Subst X Y) (y : Y → Bool) (x : X) :
    σ.apply y x = Sum.elim y id (σ x) := by
  unfold MonoCircuit.Subst.apply
  cases σ x <;> rfl

/-- On every input, the substituted state is full. -/
theorem stOf_imgSubst (W : Fin m → Fin 3 → Fin n) (y : Fin m × G → Bool) :
    stOf ((imgSubst W).apply y) = univ := by
  ext p
  simp [stOf, apply_eq_elim, imgSubst]

/-- On the one-hot input of `b`, lesson `i` of the substituted curriculum is the lesson of the
row numbered `i`, relabelled onto `Fin M`. -/
theorem lesson_imgSubst (W : Fin m → Fin 3 → Fin n) (b : Fin m → G)
    (i : Fin (rowCount n m G)) :
    (univ.filter fun p => (imgSubst W).apply (oneHot b) (.inl (i, p)) = true) =
      (ports W (rowLabel b ((Fintype.equivFin (Row n m G)).symm i))).map
        (Fintype.equivFin (Port m G)).toEmbedding := by
  ext p
  rw [Finset.mem_map_equiv, mem_ports, Finset.mem_filter, apply_eq_elim]
  simp only [Finset.mem_univ, true_and, imgSubst, rowBit_oneHot, decide_eq_true_eq]

/-- On the one-hot input of `b`, the lessons of the substituted curriculum are the lessons of the
rows, relabelled onto `Fin M`. -/
theorem mem_curOf_imgSubst (W : Fin m → Fin 3 → Fin n) (b : Fin m → G)
    (L : Finset (Fin (portCount m G))) :
    L ∈ curOf ((imgSubst W).apply (oneHot b)) ↔
      ∃ r : Row n m G,
        (ports W (rowLabel b r)).map (Fintype.equivFin (Port m G)).toEmbedding = L := by
  unfold curOf
  rw [List.mem_ofFn]
  simp only [lesson_imgSubst]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨Fintype.equivFin (Row n m G) r, by rw [Equiv.symm_apply_apply]⟩

/-- **Same lessons.** On the one-hot input of `b`, the substituted curriculum and the instance
curriculum `instanceCurriculum W b` have the same lessons (as lists they may differ in order and
repetitions). -/
theorem mem_curOf_imgSubst_iff (W : Fin m → Fin 3 → Fin n) (b : Fin m → G)
    (L : Finset (Fin (portCount m G))) :
    L ∈ curOf ((imgSubst W).apply (oneHot b)) ↔ L ∈ instanceCurriculum W b := by
  rw [mem_curOf_imgSubst]
  simp only [instanceCurriculum, List.mem_map, mem_curriculum]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨_, ⟨rowLabel b r, rowLabel_valid b r, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    obtain ⟨r, rfl⟩ := exists_rowLabel hℓ
    exact ⟨r, rfl⟩

/-- **The image bridge.** On the one-hot encoding of every `b`, the substituted slice `(M, K)` of
the native function decides whether `b` lies in the image of the host map. -/
theorem nativeFn_imgSubst (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) :
    nativeFn (portCount m G) (rowCount n m G) ((imgSubst W).apply (oneHot b)) =
      @decide (b ∈ Set.range (hostMap W)) (Classical.propDecidable _) := by
  unfold nativeFn
  rw [decide_eq_decide, stOf_imgSubst]
  change HasExactCover _ ↔ _
  rw [hasExactCover_congr (mem_curOf_imgSubst_iff W b), instanceCurriculum_hasExactCover_iff,
    satisfiable_iff]

/-- **Circuit transfer.** A circuit of size `s` for the native slice `(M, K)` gives a circuit of
size `s` that decides membership in `Im F_H` on every one-hot input. -/
theorem circuit_transfer (W : Fin m → Fin 3 → Fin n) {s : ℕ}
    (h : CircuitSizeLE (nativeFn (portCount m G) (rowCount n m G)) s) :
    ∃ f : (Fin m × G → Bool) → Bool, CircuitSizeLE f s ∧
      ∀ b, f (oneHot b) = @decide (b ∈ Set.range (hostMap W)) (Classical.propDecidable _) :=
  ⟨_, h.subst (imgSubst W), fun b => nativeFn_imgSubst W b⟩

/-- **Non-vacuity.** Every host has a function that is correct on all one-hot inputs and has a
circuit of some finite size, so a bound "no correct circuit of size `s`" restricts size only. -/
theorem exists_image_circuit (W : Fin m → Fin 3 → Fin n) :
    ∃ (f : (Fin m × G → Bool) → Bool) (s : ℕ), CircuitSizeLE f s ∧
      ∀ b, f (oneHot b) = @decide (b ∈ Set.range (hostMap W)) (Classical.propDecidable _) := by
  obtain ⟨s, hs⟩ := exists_circuitSizeLE (nativeFn (portCount m G) (rowCount n m G))
  obtain ⟨f, hf, hfb⟩ := circuit_transfer W hs
  exact ⟨f, s, hf, hfb⟩

end Bridge

/-! ## Part D. Sizes of the slice -/

section Sizes

variable {n m : ℕ} {G : Type} [Fintype G]

/-- Ports as a sum type: `c_j`, `σ_j` and the cells `(j, r, h)`. -/
def portEquiv : Port m G ≃ Fin m ⊕ Fin m ⊕ (Fin m × Fin 3 × G) where
  toFun
    | .con j => .inl j
    | .sel j => .inr (.inl j)
    | .cell j r h => .inr (.inr (j, r, h))
  invFun
    | .inl j => .con j
    | .inr (.inl j) => .sel j
    | .inr (.inr (j, r, h)) => .cell j r h
  left_inv q := by cases q <;> rfl
  right_inv s := by rcases s with j | j | ⟨j, r, h⟩ <;> rfl

/-- `M = (2 + 3|G|) m`. -/
theorem portCount_eq : portCount m G = (2 + 3 * Fintype.card G) * m := by
  rw [portCount, Fintype.card_congr portEquiv]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- `K = |G| n + |G|² m`. -/
theorem rowCount_eq : rowCount n m G = Fintype.card G * n + Fintype.card G ^ 2 * m := by
  simp only [rowCount, Row, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- For a fixed group the slice measure is linear in the host size:
`M + K + 2 ≤ (|G| + 1)(|G| + 2)(n + m + 2)`. -/
theorem slice_le_host :
    portCount m G + rowCount n m G + 2 ≤
      (Fintype.card G + 1) * (Fintype.card G + 2) * (n + m + 2) := by
  rw [portCount_eq, rowCount_eq]
  nlinarith [Nat.zero_le (Fintype.card G * n), Nat.zero_le (Fintype.card G ^ 2 * n)]

/-- A linear bound `S ≤ c N`, `N ≥ 2`, gives `S^e ≤ N^{e (c + 1)}`, since `c < 2^c ≤ N^c`. -/
theorem pow_le_pow_of_le_mul {S N c : ℕ} (e : ℕ) (hN : 2 ≤ N) (hS : S ≤ c * N) :
    S ^ e ≤ N ^ (e * (c + 1)) := by
  have hc : c ≤ N ^ c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hN c)
  calc S ^ e ≤ (c * N) ^ e := Nat.pow_le_pow_left hS e
    _ = c ^ e * N ^ e := mul_pow c N e
    _ ≤ (N ^ c) ^ e * N ^ e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc e)
    _ = N ^ (e * (c + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring

end Sizes

/-! ## Part E. Families of hosts -/

/-- **Image lower bound, slice measure.** For every degree `e`, some host `W i` of the family has
no circuit of size `(M i + K i + 2)^e` that decides membership in `Im F_{W i}` on all one-hot
inputs, where `M i = |Port (m i) G|` and `K i = |Row (n i) (m i) G|` are the dimensions of the
native slice of `W i` (the measure of `NativeInPpoly`). -/
def ImageLowerBound (G : Type) [Group G] [Fintype G] [DecidableEq G] (n m : ℕ → ℕ)
    (W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)) : Prop :=
  ∀ e : ℕ, ∃ i, ∀ f : (Fin (m i) × G → Bool) → Bool,
    (∀ b, f (oneHot b) = @decide (b ∈ Set.range (hostMap (W i))) (Classical.propDecidable _)) →
      ¬ CircuitSizeLE f ((portCount (m i) G + rowCount (n i) (m i) G + 2) ^ e)

/-- **Image lower bound, host measure.** The same with the size `(n i + m i + 2)^e` of the host. -/
def ImageLowerBoundHost (G : Type) [Group G] [Fintype G] [DecidableEq G] (n m : ℕ → ℕ)
    (W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)) : Prop :=
  ∀ e : ℕ, ∃ i, ∀ f : (Fin (m i) × G → Bool) → Bool,
    (∀ b, f (oneHot b) = @decide (b ∈ Set.range (hostMap (W i))) (Classical.propDecidable _)) →
      ¬ CircuitSizeLE f ((n i + m i + 2) ^ e)

section Families

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- **Spine, image form.** A lower bound for membership in the images of a family of hosts
refutes `NativeInPpoly`: the slice `(M i, K i)` of a polynomial-size native circuit, through
`imgSubst`, would decide `Im F_{W i}` at the same size. -/
theorem spine_image {n m : ℕ → ℕ} {W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)}
    (h : ImageLowerBound G n m W) : ¬ NativeInPpoly := by
  rintro ⟨e, he⟩
  obtain ⟨i, hi⟩ := h e
  obtain ⟨f, hf, hfb⟩ := circuit_transfer (G := G) (W i) (he _ _)
  exact hi f hfb hf

/-- The host measure gives the slice measure: degree `e` of the slice is covered by degree
`e ((|G| + 1)(|G| + 2) + 1)` of the host (`slice_le_host`, `pow_le_pow_of_le_mul`). -/
theorem ImageLowerBoundHost.toImageLowerBound {n m : ℕ → ℕ}
    {W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)} (h : ImageLowerBoundHost G n m W) :
    ImageLowerBound G n m W := by
  intro e
  obtain ⟨i, hi⟩ := h (e * ((Fintype.card G + 1) * (Fintype.card G + 2) + 1))
  exact ⟨i, fun f hf hc => hi f hf (hc.mono (pow_le_pow_of_le_mul e (by omega) slice_le_host))⟩

/-- **Spine, image form, host measure.** -/
theorem spine_image_host {n m : ℕ → ℕ} {W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)}
    (h : ImageLowerBoundHost G n m W) : ¬ NativeInPpoly :=
  spine_image h.toImageLowerBound

end Families

/-- **The image lower bound over `A₅`** [open]: some family of hosts over `A₅` has images whose
membership (on one-hot inputs) has no circuit of size polynomial in the host size. -/
def ImageMissingLowerBound : Prop :=
  ∃ (n m : ℕ → ℕ) (W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i)),
    ImageLowerBoundHost (alternatingGroup (Fin 5)) n m W

/-- **Spine, image form over `A₅`.** -/
theorem spine_image_a5 (h : ImageMissingLowerBound) : ¬ NativeInPpoly := by
  obtain ⟨n, m, W, hW⟩ := h
  exact spine_image_host hW

/-- **Spine, image form, string form** (`SpineProof.nativeInPpoly_of_inPpoly`). -/
theorem spine_image_ec (h : ImageMissingLowerBound) : ¬ InPpoly ExactCoverLang :=
  fun hp => spine_image_a5 h (nativeInPpoly_of_inPpoly hp)

/-- **Spine, image form, `NP ⊄ P/poly`** (with the classical hypothesis `ECinNP`). -/
theorem np_not_in_ppoly_image (hEC : ECinNP) (h : ImageMissingLowerBound) : NPnotInPpoly :=
  ⟨ExactCoverLang, hEC, spine_image_ec h⟩

end ImageBridge

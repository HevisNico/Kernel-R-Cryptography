import TreeResLinBound

/-! # Which predicates: `xorAnd` fails, `maj5` works, and why linear positions cannot suffice

* `xorAnd_not_forcing`: **no** set of three positions of `x₀⊕x₁⊕x₂⊕x₃x₄` forces either output
  (every 3-set misses a linear position, or is `{0,1,2}` and leaves `x₃x₄` free). So
  `¬ Forcing3 xorAnd`: the hypothesis of `pdt_lower_bound` genuinely fails for `xorAnd`.
  Forcing sets of `xorAnd` need four positions (`{0,1,2,3}` with `x₃ = 0`); the Hall slack of the
  Delayer would then need `4|B| + 1` free inputs per set of outputs, more than a random 5-uniform
  wiring has at linear size (`|N(T)| < 4|T|` for some linear-size `T`).
* `forcing3_maj5`: the threshold predicate `maj5 = [x₀+…+x₄ ≥ 3]` is 3-forcing.
* **Barrier** (`xor5_pdt_refutation`, `xor5_width_lower_bound`): the parity predicate
  `xor5 = x₀⊕…⊕x₄` has *the same* private-linear-position expansion property as `xorAnd` (every
  position is linear), so every resolution refutation of its canonical CNF has linear width
  under the hypotheses of `gold_width_lower_bound`; yet *every* unsatisfiable `xor5` instance
  has a PDT refutation (equivalently a tree-like Res(⊕) refutation, `PDT.Refutes.toTRes`) with
  `32m + 1` leaves (Gaussian elimination as a parity decision tree). So no tree-like Res(⊕)
  lower bound can be derived from private linear-position bits alone: a proof for `xorAnd` has
  to use the `x₃x₄` term.
-/

namespace HardHalf

open Finset

/-! ## Predicates -/

/-- Majority of five (threshold 3). -/
def maj5 (z : Fin 5 → Bool) : Bool := decide (3 ≤ (univ.filter fun k => z k = true).card)

/-- The parity of five bits. -/
def xor5 (z : Fin 5 → Bool) : Bool := xor (xor (xor (xor (z 0) (z 1)) (z 2)) (z 3)) (z 4)

theorem forcing3_maj5 : Forcing3 maj5 := by
  intro A hA b
  refine ⟨fun _ => b, fun x hx => ?_⟩
  cases b
  · have hsub : (univ.filter fun k => x k = true) ⊆ univ \ A := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      simp only [mem_sdiff, mem_univ, true_and]
      intro hkA
      have := hx k hkA
      rw [hk] at this; simp at this
    have h2 : (univ \ A).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), hA]; rfl
    have := card_le_card hsub
    simp only [maj5, decide_eq_false_iff_not, not_le]
    omega
  · have hsub : A ⊆ univ.filter fun k => x k = true := by
      intro k hk; simp [hx k hk]
    have := card_le_card hsub
    simp only [maj5, decide_eq_true_eq]
    omega

/-- **`xorAnd` is not 3-forcing, in the strongest sense:** no set of three positions and no
pattern on it fixes the output. -/
theorem xorAnd_not_forcing (A : Finset (Fin 5)) (hA : A.card = 3) (b : Bool)
    (z : Fin 5 → Bool) : ¬ ∀ x : Fin 5 → Bool, (∀ k ∈ A, x k = z k) → xorAnd x = b := by
  intro h
  by_cases hlin : ∃ k : Fin 5, k.val < 3 ∧ k ∉ A
  · obtain ⟨k, hk, hkA⟩ := hlin
    have h1 := h z fun _ _ => rfl
    have h2 := h (Function.update z k (!z k)) fun k' hk' => by
      have : k' ≠ k := fun e => hkA (e ▸ hk')
      simp [Function.update_of_ne this]
    rw [xorAnd_xorAt k hk z, h1] at h2
    cases b <;> simp at h2
  · push Not at hlin
    have hsub : ({0, 1, 2} : Finset (Fin 5)) ⊆ A := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> exact hlin _ (by decide)
    have hEq : A = {0, 1, 2} := (eq_of_subset_of_card_le hsub (by rw [hA]; rfl)).symm
    subst hEq
    have h1 := h (fun k => if k = 3 ∨ k = 4 then false else z k) (by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> simp)
    have h2 := h (fun k => if k = 3 ∨ k = 4 then true else z k) (by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> simp)
    have e : xorAnd (fun k => if k = 3 ∨ k = 4 then true else z k) =
        !xorAnd (fun k => if k = 3 ∨ k = 4 then false else z k) := by
      simp [xorAnd]
    rw [h1, h2] at e
    cases b <;> simp at e

theorem not_forcing3_xorAnd : ¬ Forcing3 xorAnd := by
  intro h
  obtain ⟨z, hz⟩ := h {0, 1, 2} rfl true
  exact xorAnd_not_forcing _ rfl true z hz

/-! ## The barrier: `xor5` -/

theorem xor5_xorAt (k : Fin 5) : XorAt xor5 k := by
  intro z
  fin_cases k <;> simp [xor5]

section Barrier

variable {n m : ℕ}

theorem bv_xor (a b : Bool) : bv (xor a b) = bv a + bv b := by
  cases a <;> cases b <;> decide

theorem lin_single_eq_zero {v : Fin n} {x : Fin n → Bool} :
    lin (Pi.single v 1) x = 0 ↔ x v = false := by
  rw [lin_single]; cases x v <;> decide

theorem lin_single_eq_one {v : Fin n} {x : Fin n → Bool} :
    lin (Pi.single v 1) x = 1 ↔ x v = true := by
  rw [lin_single]; cases x v <;> decide

/-- The complete query tree on the list of variables `vs`, starting from the pattern `z`, with
leaves labelled by `lab` of the pattern read along the path. -/
def qt {L : Type} (lab : (Fin n → Bool) → L) : List (Fin n) → (Fin n → Bool) → PDT n L
  | [], z => PDT.leaf (lab z)
  | v :: vs, z => PDT.node (Pi.single v 1) (qt lab vs (Function.update z v false))
      (qt lab vs (Function.update z v true))

theorem qt_size {L : Type} (lab : (Fin n → Bool) → L) :
    ∀ (vs : List (Fin n)) (z : Fin n → Bool), (qt lab vs z).size = 2 ^ vs.length
  | [], _ => rfl
  | v :: vs, z => by
      simp only [qt, PDT.size, qt_size lab vs, List.length_cons, pow_succ]; ring

theorem qt_valid {L : Type} (bad : L → (Fin n → Bool) → Prop) (lab : (Fin n → Bool) → L)
    (R₀ : (Fin n → Bool) → Prop) (Q : Finset (Fin n))
    (hleaf : ∀ z x, R₀ x → (∀ v ∈ Q, x v = z v) → bad (lab z) x) :
    ∀ (vs : List (Fin n)) (z : Fin n → Bool) (R : (Fin n → Bool) → Prop) (D : Finset (Fin n)),
      (∀ x, R x → R₀ x) → (∀ x, R x → ∀ v ∈ D, x v = z v) → (∀ v ∈ Q, v ∈ D ∨ v ∈ vs) →
      (qt lab vs z).Valid bad R
  | [], z, R, D, hR, hz, hQ => fun x hx =>
      hleaf z x (hR x hx) fun v hv => hz x hx v ((hQ v hv).resolve_right (by simp))
  | v :: vs, z, R, D, hR, hz, hQ => by
      have hQ' : ∀ u ∈ Q, u ∈ insert v D ∨ u ∈ vs := by
        intro u hu
        rcases hQ u hu with h | h
        · exact Or.inl (mem_insert_of_mem h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl (mem_insert_self _ _)
          · exact Or.inr h
      refine ⟨qt_valid bad lab R₀ Q hleaf vs _ _ (insert v D) (fun x hx => hR x hx.1) ?_ hQ',
        qt_valid bad lab R₀ Q hleaf vs _ _ (insert v D) (fun x hx => hR x hx.1) ?_ hQ'⟩
      · rintro x ⟨hx, hv⟩ u hu
        rw [lin_single_eq_zero] at hv
        rcases mem_insert.1 hu with rfl | hu
        · simp [hv]
        · by_cases huv : u = v
          · subst huv; simp [hv]
          · rw [Function.update_of_ne huv]; exact hz x hx u hu
      · rintro x ⟨hx, hv⟩ u hu
        rw [lin_single_eq_one] at hv
        rcases mem_insert.1 hu with rfl | hu
        · simp [hv]
        · by_cases huv : u = v
          · subst huv; simp [hv]
          · rw [Function.update_of_ne huv]; exact hz x hx u hu

/-- The canonical clause of output `j` excluding the local pattern read from `z`. -/
def canonCl (S : Wiring n m) (j : Fin m) (z : Fin n → Bool) : Clause (Fin n) :=
  univ.image fun k => (S j k, !z (S j k))

/-- The query tree on the five inputs of output `j`. -/
def outTree (S : Wiring n m) (j : Fin m) : PDT n (Clause (Fin n)) :=
  qt (canonCl S j) (List.ofFn fun k => S j k) fun _ => false

theorem outTree_size (S : Wiring n m) (j : Fin m) : (outTree S j).size = 32 := by
  simp [outTree, qt_size]

/-- On a region where output `j` is violated, the query tree on its inputs is valid for the
false-clause search problem of the canonical CNF. -/
theorem outTree_valid {P : (Fin 5 → Bool) → Bool} (S : Wiring n m) (y : Fin m → Bool) (j : Fin m)
    {R : (Fin n → Bool) → Prop} (hR : ∀ x, R x → P (fun k => x (S j k)) ≠ y j) :
    (outTree S j).Valid (badCl (canonCNF (fun _ => P) (fun j k => S j k) y)) R := by
  refine qt_valid _ (canonCl S j) R (univ.image (S j)) ?_ _ _ R ∅ (fun _ h => h)
    (fun _ _ _ h => absurd h (Finset.notMem_empty _)) ?_
  · intro z x hx hz
    have e : canonCl S j z = univ.image fun k => (S j k, !(fun k => x (S j k)) k) := by
      unfold canonCl
      refine image_congr fun k _ => ?_
      simp [hz (S j k) (mem_image.2 ⟨k, mem_univ _, rfl⟩)]
    refine ⟨⟨j, fun k => x (S j k), hR x hx, e⟩, ?_⟩
    rintro ⟨l, hl, hle⟩
    rw [e] at hl
    obtain ⟨k, -, rfl⟩ := mem_image.1 hl
    cases h : x (S j k) <;> simp [h] at hle
  · intro v hv
    obtain ⟨k, -, rfl⟩ := mem_image.1 hv
    exact Or.inr (List.mem_ofFn.2 ⟨k, rfl⟩)

/-- The affine form of the parity of output `j`'s inputs. -/
def parForm (S : Wiring n m) (j : Fin m) : Fin n → ZMod 2 := ∑ k, Pi.single (S j k) 1

theorem lin_parForm (S : Wiring n m) (j : Fin m) (x : Fin n → Bool) :
    lin (parForm S j) x = bv (xor5 fun k => x (S j k)) := by
  rw [parForm, lin_sum]
  simp only [lin_single, Fin.sum_univ_five, xor5, bv_xor]

/-- Gaussian elimination as a parity decision tree: check the outputs of `js` one by one. -/
def xchain (S : Wiring n m) (y : Fin m → Bool) : List (Fin m) → PDT n (Clause (Fin n))
  | [] => PDT.leaf ∅
  | j :: js => PDT.node (parForm S j) (if y j then outTree S j else xchain S y js)
      (if y j then xchain S y js else outTree S j)

theorem xchain_size (S : Wiring n m) (y : Fin m → Bool) :
    ∀ js : List (Fin m), (xchain S y js).size = 32 * js.length + 1
  | [] => rfl
  | j :: js => by
      have := xchain_size S y js
      cases h : y j <;> simp [xchain, PDT.size, h, outTree_size, this] <;> ring

theorem xchain_valid (S : Wiring n m) (y : Fin m → Bool) :
    ∀ (js : List (Fin m)) (R : (Fin n → Bool) → Prop),
      (∀ x, R x → ¬ ∀ j ∈ js, xor5 (fun k => x (S j k)) = y j) →
      (xchain S y js).Valid (badCl (canonCNF (fun _ => xor5) (fun j k => S j k) y)) R
  | [], R, hR => fun x hx => absurd (fun j hj => absurd hj (List.not_mem_nil)) (hR x hx)
  | j :: js, R, hR => by
      have hv : ∀ x, lin (parForm S j) x = 0 ↔ xor5 (fun k => x (S j k)) = false := by
        intro x; rw [lin_parForm]; cases xor5 (fun k => x (S j k)) <;> decide
      have hv1 : ∀ x, lin (parForm S j) x = 1 ↔ xor5 (fun k => x (S j k)) = true := by
        intro x; rw [lin_parForm]; cases xor5 (fun k => x (S j k)) <;> decide
      have hrest : ∀ R' : (Fin n → Bool) → Prop,
          (∀ x, R' x → R x ∧ xor5 (fun k => x (S j k)) = y j) →
          (xchain S y js).Valid (badCl (canonCNF (fun _ => xor5) (fun j k => S j k) y)) R' :=
        fun R' hR' => xchain_valid S y js R' fun x hx hall => hR x (hR' x hx).1 fun j' hj' => by
          rcases List.mem_cons.1 hj' with rfl | hj'
          · exact (hR' x hx).2
          · exact hall j' hj'
      cases hy : y j
      · refine ⟨?_, ?_⟩
        · simp only [hy, Bool.false_eq_true, ↓reduceIte]
          exact hrest _ fun x hx => ⟨hx.1, by rw [(hv x).1 hx.2, hy]⟩
        · simp only [hy, Bool.false_eq_true, ↓reduceIte]
          exact outTree_valid S y j fun x hx => by rw [(hv1 x).1 hx.2, hy]; decide
      · refine ⟨?_, ?_⟩
        · simp only [hy, ↓reduceIte]
          exact outTree_valid S y j fun x hx => by rw [(hv x).1 hx.2, hy]; decide
        · simp only [hy, ↓reduceIte]
          exact hrest _ fun x hx => ⟨hx.1, by rw [(hv1 x).1 hx.2, hy]⟩

/-- **Barrier (short refutations for the parity predicate).** For every wiring and every target
`y` for which the `xor5` system is unsatisfiable, the canonical CNF has a PDT refutation with
`32m + 1` leaves, hence (`PDT.Refutes.toTRes`) a tree-like Res(⊕) refutation of that size. -/
theorem xor5_pdt_refutation (S : Wiring n m) (y : Fin m → Bool)
    (h : ¬ ∃ x : Fin n → Bool, ∀ j, xor5 (fun k => x (S j k)) = y j) :
    ∃ t : PDT n (Clause (Fin n)),
      t.Refutes (canonCNF (fun _ => xor5) (fun j k => S j k) y) ∧ t.size = 32 * m + 1 := by
  refine ⟨xchain S y (univ : Finset (Fin m)).toList, ?_, ?_⟩
  · exact xchain_valid S y _ _ fun x _ hall => h ⟨x, fun j => hall j (mem_toList.2 (mem_univ j))⟩
  · rw [xchain_size, length_toList, card_univ, Fintype.card_fin]

/-- **Barrier (the same expansion makes resolution hard for `xor5`).** Under exactly the
linear-position expansion hypotheses of `gold_width_lower_bound`, every resolution refutation of
any clause set whose clauses each follow from one `xor5` output constraint has a clause of width
`≥ e`. Together with `xor5_pdt_refutation`: linear-position expansion alone cannot give
tree-like Res(⊕) lower bounds. -/
theorem xor5_width_lower_bound {S : Fin m → Fin 5 → Fin n}
    (hinj : ∀ j, Function.Injective (S j)) {y : Fin m → Bool} {s e : ℕ} (hs : 1 ≤ s)
    (hpeel : ∀ T : Finset (Fin m), T.card ≤ s → T.Nonempty →
      ∃ j ∈ T, ∃ k : Fin 5, k.val < 3 ∧ ∀ j' ∈ T, j' ≠ j → S j k ∉ univ.image (S j'))
    (hexp : ∀ T : Finset (Fin m), s / 2 < T.card → T.card ≤ s →
      ∃ B : Finset (Fin n), e ≤ B.card ∧ ∀ v ∈ B, ∃ j ∈ T, ∃ k : Fin 5, k.val < 3 ∧
        S j k = v ∧ ∀ j' ∈ T, j' ≠ j → v ∉ univ.image (S j'))
    {Ax : Set (Clause (Fin n))} (hAx : ∀ C ∈ Ax, (goldCSP (fun _ => xor5) S y).Imp C 1)
    {l : List (Clause (Fin n))} (hd : Derivation Ax l) (hbot : (∅ : Clause (Fin n)) ∈ l) :
    ∃ D ∈ l, e ≤ D.card := by
  have sens : ∀ j (k : Fin 5), k.val < 3 → (goldCSP (fun _ => xor5) S y).Sens j (S j k) :=
    fun j k _ => sens_of_xorAt (xor5_xorAt k) fun k' hk' e => hk' (hinj j e)
  refine width_lower_bound_of_expansion hs hAx ?_ ?_ hd hbot
  · intro T hT hne
    obtain ⟨j, hj, k, hk, hout⟩ := hpeel T hT hne
    exact ⟨S j k, j, hj, sens j k hk, hout⟩
  · intro T h1 h2
    obtain ⟨B, hB, hb⟩ := hexp T h1 h2
    refine ⟨B, hB, fun v hv => ?_⟩
    obtain ⟨j, hj, k, hk, rfl, hout⟩ := hb v hv
    exact ⟨j, hj, sens j k hk, hout⟩

/-- The resolution size bound for `xor5` on every expanding wiring (same constants as
`hardCert_of_expands` for `xorAnd`). -/
theorem xor5_resolution_size {S : Wiring n m} {s : ℕ} (h : Expands S s) (hs : 60 ≤ s)
    (hsn : s ≤ n) (y : Fin m → Bool) {Ax : Set (Clause (Fin n))}
    (hAx : ∀ C ∈ Ax, (goldCSP (fun _ => xor5) (fun j k => S j k) y).Imp C 1)
    (hw : ∀ C ∈ Ax, C.card ≤ 5) {l : List (Clause (Fin n))} (hd : Derivation Ax l)
    (hbot : (∅ : Clause (Fin n)) ∈ l) :
    Real.exp (((s / 12 : ℕ) : ℝ) ^ 2 / (2 * n)) ≤ l.length := by
  have := size_of_width (N := n) (b := s / 12) (W := s / 12) (w₀ := 5) (by omega) (by omega) hw
    (fun l' d' b' => by
      obtain ⟨D, hD, hDc⟩ := xor5_width_lower_bound (S := fun j k => S j k)
        (fun j => (S j).injective) (s := s) (e := s / 4) (by omega) (expands_peel h)
        (expands_exp h) hAx d' b'
      exact ⟨D, hD, by omega⟩) hd hbot (lineVars_card_le l)
  have h2 := this.trans (Nat.cast_le.2 (fat_card_le_length (s / 12) l))
  simpa [sq] using h2

end Barrier

end HardHalf

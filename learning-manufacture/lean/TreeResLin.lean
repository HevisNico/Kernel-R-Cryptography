import HardHalfExpansion

/-! # Tree-like Res(⊕): linear clauses, parity decision trees, soundness, Prover–Delayer

* Affine forms over GF(2) are coefficient vectors `c : Fin n → ZMod 2`, evaluated by
  `lin c x = ∑ c v · x v`.
* A **linear clause** (`LinClause`) is a finite disjunction of affine equations `lin c x = a`.
* **Tree-like Res(⊕)** (`TRes Ax D`): proof trees whose leaves are (the linear translations of)
  clauses of `Ax`, with the resolution rule on an affine form
  `D ∨ (c = 0), E ∨ (c = 1) ⊢ D ∨ E` and semantic weakening. `TRes.sound` is soundness.
* A **parity decision tree** (`PDT`) queries affine forms; it *solves the false-clause search
  problem* for `Ax` (`PDT.Refutes`) if every assignment reaching a leaf falsifies the leaf's
  clause, which lies in `Ax`. `PDT.refutes_sound` is soundness.
* `TRes.toPDT`: a tree-like Res(⊕) refutation with `L` axiom leaves gives a PDT with `L` leaves,
  so PDT lower bounds are tree-like Res(⊕) lower bounds.
* **`pdt_delayer`** (Prover–Delayer): if a Delayer can keep an invariant, scoring one point per
  free answer and never letting a leaf be reached before `K` points, every valid PDT has at least
  `2^K` leaves.
-/

namespace HardHalf

open Finset

section Model

variable {n : ℕ}

/-- A Boolean as an element of `ZMod 2`. -/
def bv (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem bv_true : bv true = 1 := rfl
@[simp] theorem bv_false : bv false = 0 := rfl

theorem zmod2_cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

theorem bv_inj {a b : Bool} (h : bv a = bv b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The Boolean whose value in `ZMod 2` is `t`. -/
def ofZ (t : ZMod 2) : Bool := decide (t = 1)

@[simp] theorem bv_ofZ (t : ZMod 2) : bv (ofZ t) = t := by
  rcases zmod2_cases t with rfl | rfl <;> decide

/-- Value of the affine form with coefficients `c` (no constant) at `x`. -/
def lin (c : Fin n → ZMod 2) (x : Fin n → Bool) : ZMod 2 := ∑ v, c v * bv (x v)

theorem lin_add (c d : Fin n → ZMod 2) (x : Fin n → Bool) :
    lin (c + d) x = lin c x + lin d x := by
  simp [lin, add_mul, sum_add_distrib]

theorem lin_sub (c d : Fin n → ZMod 2) (x : Fin n → Bool) :
    lin (c - d) x = lin c x - lin d x := by
  simp [lin, sub_mul, sum_sub_distrib]

theorem lin_smul (t : ZMod 2) (c : Fin n → ZMod 2) (x : Fin n → Bool) :
    lin (t • c) x = t * lin c x := by
  simp [lin, mul_sum, mul_assoc]

theorem lin_zero (x : Fin n → Bool) : lin 0 x = 0 := by simp [lin]

theorem lin_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n → ZMod 2) (x : Fin n → Bool) :
    lin (∑ i ∈ s, f i) x = ∑ i ∈ s, lin (f i) x := by
  simp only [lin, Finset.sum_apply, sum_mul]
  exact sum_comm

theorem lin_single (v : Fin n) (x : Fin n → Bool) : lin (Pi.single v 1) x = bv (x v) := by
  simp [lin, Pi.single_apply]

theorem lin_congr {c : Fin n → ZMod 2} {x x' : Fin n → Bool}
    (h : ∀ v, c v ≠ 0 → x v = x' v) : lin c x = lin c x' := by
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : c v = 0
  · simp [hv]
  · rw [h v hv]

/-! ### Parity decision trees -/

/-- A parity decision tree with leaf labels in `L`: `node c t₀ t₁` queries `lin c x` and goes to
`t₀` on `0`, to `t₁` on `1`. -/
inductive PDT (n : ℕ) (L : Type) where
  | leaf : L → PDT n L
  | node : (Fin n → ZMod 2) → PDT n L → PDT n L → PDT n L

namespace PDT

variable {L : Type}

/-- Number of leaves. -/
def size : PDT n L → ℕ
  | leaf _ => 1
  | node _ a b => a.size + b.size

theorem one_le_size : ∀ t : PDT n L, 1 ≤ t.size
  | leaf _ => le_rfl
  | node _ a _ => le_add_right (one_le_size a)

/-- `t` is valid on the region `R` for the leaf condition `bad`: every assignment of `R` that
reaches a leaf `l` satisfies `bad l`. -/
def Valid (bad : L → (Fin n → Bool) → Prop) : PDT n L → ((Fin n → Bool) → Prop) → Prop
  | leaf l, R => ∀ x, R x → bad l x
  | node c t₀ t₁, R =>
      t₀.Valid bad (fun x => R x ∧ lin c x = 0) ∧ t₁.Valid bad (fun x => R x ∧ lin c x = 1)

theorem Valid.mono {bad : L → (Fin n → Bool) → Prop} :
    ∀ {t : PDT n L} {R R' : (Fin n → Bool) → Prop}, t.Valid bad R → (∀ x, R' x → R x) →
      t.Valid bad R'
  | leaf _, _, _, h, hR => fun x hx => h x (hR x hx)
  | node _ _ _, _, _, ⟨h₀, h₁⟩, hR =>
      ⟨Valid.mono h₀ fun x hx => ⟨hR x hx.1, hx.2⟩, Valid.mono h₁ fun x hx => ⟨hR x hx.1, hx.2⟩⟩

/-- Soundness of parity decision trees: every assignment of the region reaches some leaf. -/
theorem Valid.sound {bad : L → (Fin n → Bool) → Prop} :
    ∀ {t : PDT n L} {R : (Fin n → Bool) → Prop}, t.Valid bad R → ∀ x, R x → ∃ l, bad l x
  | leaf l, _, h, x, hx => ⟨l, h x hx⟩
  | node c _ _, _, ⟨h₀, h₁⟩, x, hx => by
      rcases zmod2_cases (lin c x) with h | h
      · exact Valid.sound h₀ x ⟨hx, h⟩
      · exact Valid.sound h₁ x ⟨hx, h⟩

end PDT

/-- Leaf condition of the false-clause search problem for `Ax`: the label is an axiom and is
falsified. -/
def badCl (Ax : Set (Clause (Fin n))) (C : Clause (Fin n)) (x : Fin n → Bool) : Prop :=
  C ∈ Ax ∧ ¬ C.Sat x

/-- A PDT refutation of the clause set `Ax` (a PDT solving its false-clause search problem). -/
def PDT.Refutes (Ax : Set (Clause (Fin n))) (t : PDT n (Clause (Fin n))) : Prop :=
  t.Valid (badCl Ax) (fun _ => True)

/-- **Soundness** of PDT refutations: a refuted clause set is unsatisfiable. -/
theorem PDT.refutes_sound {Ax : Set (Clause (Fin n))} {t : PDT n (Clause (Fin n))}
    (h : t.Refutes Ax) (x : Fin n → Bool) : ∃ C ∈ Ax, ¬ C.Sat x := by
  obtain ⟨C, hC, hn⟩ := PDT.Valid.sound h x trivial
  exact ⟨C, hC, hn⟩

/-! ### Linear clauses and tree-like Res(⊕) -/

/-- A linear clause: the disjunction of the affine equations `lin c x = a`, `(c, a) ∈ D`. -/
abbrev LinClause (n : ℕ) := Finset ((Fin n → ZMod 2) × ZMod 2)

/-- `x` satisfies the linear clause `D`. -/
def LinClause.Sat (D : LinClause n) (x : Fin n → Bool) : Prop := ∃ p ∈ D, lin p.1 x = p.2

/-- An ordinary clause as a linear clause (literal `(v, b)` becomes `x v = b`). -/
def toLin (C : Clause (Fin n)) : LinClause n := C.image fun l => (Pi.single l.1 1, bv l.2)

theorem toLin_sat (C : Clause (Fin n)) (x : Fin n → Bool) : (toLin C).Sat x ↔ C.Sat x := by
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hp
    exact ⟨l, hl, bv_inj (by simpa [lin_single] using he)⟩
  · rintro ⟨l, hl, he⟩
    exact ⟨_, mem_image.2 ⟨l, hl, rfl⟩, by simp [lin_single, he]⟩

/-- Tree-like Res(⊕) proofs of the linear clause `D` from the clause set `Ax`: axioms, resolution
on an affine form, and semantic weakening. -/
inductive TRes (Ax : Set (Clause (Fin n))) : LinClause n → Type
  | ax (C : Clause (Fin n)) : C ∈ Ax → TRes Ax (toLin C)
  | res (c : Fin n → ZMod 2) (D E : LinClause n) :
      TRes Ax (insert (c, 0) D) → TRes Ax (insert (c, 1) E) → TRes Ax (D ∪ E)
  | weak (D E : LinClause n) : TRes Ax D → (∀ x, D.Sat x → E.Sat x) → TRes Ax E

namespace TRes

variable {Ax : Set (Clause (Fin n))}

/-- Number of axiom leaves (a lower bound for the number of lines). -/
def leaves : {D : LinClause n} → TRes Ax D → ℕ
  | _, ax _ _ => 1
  | _, res _ _ _ p q => p.leaves + q.leaves
  | _, weak _ _ p _ => p.leaves

/-- **Soundness** of tree-like Res(⊕). -/
theorem sound {x : Fin n → Bool} (hx : ∀ C ∈ Ax, C.Sat x) :
    ∀ {D : LinClause n}, TRes Ax D → D.Sat x
  | _, ax C hC => (toLin_sat C x).2 (hx C hC)
  | _, res c D E p q => by
      obtain ⟨u, hu, hu'⟩ := sound hx p
      obtain ⟨w, hw, hw'⟩ := sound hx q
      rcases mem_insert.1 hu with rfl | hu
      · rcases mem_insert.1 hw with rfl | hw
        · exact absurd (hu'.symm.trans hw') zero_ne_one
        · exact ⟨w, mem_union_right _ hw, hw'⟩
      · exact ⟨u, mem_union_left _ hu, hu'⟩
  | _, weak D E p h => h x (sound hx p)

/-- A tree-like Res(⊕) proof as a parity decision tree. -/
def toPDT : {D : LinClause n} → TRes Ax D → PDT n (Clause (Fin n))
  | _, ax C _ => PDT.leaf C
  | _, res c _ _ p q => PDT.node c q.toPDT p.toPDT
  | _, weak _ _ p _ => p.toPDT

theorem toPDT_size : ∀ {D : LinClause n} (p : TRes Ax D), p.toPDT.size = p.leaves
  | _, ax _ _ => rfl
  | _, res _ _ _ p q => by
      simp only [toPDT, PDT.size, leaves, toPDT_size p, toPDT_size q, add_comm]
  | _, weak _ _ p _ => toPDT_size p

/-- The PDT of a proof of `D` is valid on the region where `D` is false. -/
theorem toPDT_valid : ∀ {D : LinClause n} (p : TRes Ax D),
    p.toPDT.Valid (badCl Ax) (fun x => ¬ D.Sat x)
  | _, ax C hC => fun x hx => ⟨hC, fun h => hx ((toLin_sat C x).2 h)⟩
  | _, res c D E p q => by
      refine ⟨(toPDT_valid q).mono ?_, (toPDT_valid p).mono ?_⟩
      · rintro x ⟨hx, h0⟩ ⟨w, hw, hw'⟩
        rcases mem_insert.1 hw with rfl | hw
        · rw [h0] at hw'; exact zero_ne_one hw'
        · exact hx ⟨w, mem_union_right _ hw, hw'⟩
      · rintro x ⟨hx, h1⟩ ⟨u, hu, hu'⟩
        rcases mem_insert.1 hu with rfl | hu
        · rw [h1] at hu'; exact one_ne_zero hu'
        · exact hx ⟨u, mem_union_left _ hu, hu'⟩
  | _, weak D E p h => (toPDT_valid p).mono fun x hx hD => hx (h x hD)

/-- A tree-like Res(⊕) refutation (a proof of the empty linear clause) gives a PDT refutation with
as many leaves. -/
theorem toPDT_refutes (p : TRes Ax ∅) : p.toPDT.Refutes Ax :=
  (toPDT_valid p).mono fun _ _ ⟨_, h, _⟩ => absurd h (Finset.notMem_empty _)

end TRes

/-! ### Back from parity decision trees to tree-like Res(⊕) -/

open Classical in
/-- A PDT valid on the region where the linear clause `D` is false gives a tree-like Res(⊕) proof
of `D` with as many axiom leaves (`C₀` is any axiom, used for leaves with an empty region). -/
noncomputable def PDT.toTRes {Ax : Set (Clause (Fin n))} {C₀ : Clause (Fin n)} (h₀ : C₀ ∈ Ax) :
    (t : PDT n (Clause (Fin n))) → (D : LinClause n) →
      t.Valid (badCl Ax) (fun x => ¬ D.Sat x) → TRes Ax D
  | PDT.leaf C, D, hv =>
      if h : ∃ x, ¬ D.Sat x then
        TRes.weak _ D (TRes.ax C (hv _ h.choose_spec).1) fun x hx => by
          by_contra hD; exact (hv x hD).2 ((toLin_sat C x).1 hx)
      else
        TRes.weak _ D (TRes.ax C₀ h₀) fun x _ => by
          by_contra hD; exact h ⟨x, hD⟩
  | PDT.node c t₀ t₁, D, hv =>
      have v₀ : t₀.Valid (badCl Ax) (fun x => ¬ (insert (c, 1) D).Sat x) :=
        hv.1.mono fun x hx => by
          refine ⟨fun hD => hx ⟨_, mem_insert_of_mem hD.choose_spec.1, hD.choose_spec.2⟩, ?_⟩
          rcases zmod2_cases (lin c x) with h | h
          · exact h
          · exact absurd ⟨_, mem_insert_self _ _, h⟩ hx
      have v₁ : t₁.Valid (badCl Ax) (fun x => ¬ (insert (c, 0) D).Sat x) :=
        hv.2.mono fun x hx => by
          refine ⟨fun hD => hx ⟨_, mem_insert_of_mem hD.choose_spec.1, hD.choose_spec.2⟩, ?_⟩
          rcases zmod2_cases (lin c x) with h | h
          · exact absurd ⟨_, mem_insert_self _ _, h⟩ hx
          · exact h
      TRes.weak _ D (TRes.res c D D (PDT.toTRes h₀ t₁ _ v₁) (PDT.toTRes h₀ t₀ _ v₀))
        fun x hx => by rwa [union_self] at hx

theorem PDT.toTRes_leaves {Ax : Set (Clause (Fin n))} {C₀ : Clause (Fin n)} (h₀ : C₀ ∈ Ax) :
    ∀ (t : PDT n (Clause (Fin n))) (D : LinClause n)
      (hv : t.Valid (badCl Ax) (fun x => ¬ D.Sat x)), (PDT.toTRes h₀ t D hv).leaves = t.size
  | PDT.leaf C, D, hv => by
      unfold PDT.toTRes; split <;> rfl
  | PDT.node c t₀ t₁, D, hv => by
      simp only [PDT.toTRes, TRes.leaves, PDT.size, PDT.toTRes_leaves, add_comm]

/-- **Equivalence of the two models.** A PDT refutation of `Ax` gives a tree-like Res(⊕)
refutation with exactly as many axiom leaves (and conversely, `TRes.toPDT`). -/
theorem PDT.Refutes.toTRes {Ax : Set (Clause (Fin n))} {t : PDT n (Clause (Fin n))}
    (h : t.Refutes Ax) : ∃ π : TRes Ax ∅, π.leaves = t.size := by
  obtain ⟨C₀, h₀, -⟩ := PDT.refutes_sound h (fun _ => false)
  have hv : t.Valid (badCl Ax) (fun x => ¬ (∅ : LinClause n).Sat x) :=
    PDT.Valid.mono h fun _ _ => trivial
  exact ⟨PDT.toTRes h₀ t ∅ hv, PDT.toTRes_leaves h₀ t ∅ hv⟩

/-! ### The Prover–Delayer lemma -/

/-- **Prover–Delayer.** Let `Inv` be an invariant on Delayer states with regions `reg` and scores
`score`. Suppose that, while the score is below `K`, (1) no leaf label is forced on the whole
region, and (2) every query `c` is answered either *forced* (one new state, score not increased,
region inside `lin c = a`) or *free* (two new states, score up by at most one, regions inside
`lin c = 0` and `lin c = 1`). Then every PDT valid on the region of a state of score `k` has at
least `2^(K - k)` leaves. -/
theorem pdt_delayer {L : Type} (bad : L → (Fin n → Bool) → Prop) {St : Type*}
    (reg : St → (Fin n → Bool) → Prop) (score : St → ℕ) (Inv : St → Prop) (K : ℕ)
    (noleaf : ∀ σ, Inv σ → score σ < K → ∀ l, ∃ x, reg σ x ∧ ¬ bad l x)
    (step : ∀ σ, Inv σ → score σ < K → ∀ c : Fin n → ZMod 2,
      (∃ a σ', Inv σ' ∧ score σ' ≤ score σ ∧ ∀ x, reg σ' x → reg σ x ∧ lin c x = a) ∨
      (∃ σ₀ σ₁, Inv σ₀ ∧ Inv σ₁ ∧ score σ₀ ≤ score σ + 1 ∧ score σ₁ ≤ score σ + 1 ∧
        (∀ x, reg σ₀ x → reg σ x ∧ lin c x = 0) ∧ (∀ x, reg σ₁ x → reg σ x ∧ lin c x = 1))) :
    ∀ (t : PDT n L) (σ : St), Inv σ → t.Valid bad (reg σ) → 2 ^ (K - score σ) ≤ t.size := by
  intro t
  induction t with
  | leaf l =>
    intro σ hσ hv
    by_cases hk : score σ < K
    · obtain ⟨x, hx, hb⟩ := noleaf σ hσ hk l
      exact absurd (hv x hx) hb
    · rw [Nat.sub_eq_zero_of_le (not_lt.1 hk)]; simp [PDT.size]
  | node c t₀ t₁ ih₀ ih₁ =>
    intro σ hσ hv
    obtain ⟨hv₀, hv₁⟩ := hv
    by_cases hk : score σ < K
    · rcases step σ hσ hk c with ⟨a, σ', hσ', hs, hr⟩ | ⟨σ₀, σ₁, h₀, h₁, hs₀, hs₁, hr₀, hr₁⟩
      · rcases zmod2_cases a with rfl | rfl
        · have := ih₀ σ' hσ' (hv₀.mono fun x hx => hr x hx)
          have h2 : 2 ^ (K - score σ) ≤ 2 ^ (K - score σ') :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          simp only [PDT.size]; omega
        · have := ih₁ σ' hσ' (hv₁.mono fun x hx => hr x hx)
          have h2 : 2 ^ (K - score σ) ≤ 2 ^ (K - score σ') :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          simp only [PDT.size]; omega
      · have a₀ := ih₀ σ₀ h₀ (hv₀.mono fun x hx => hr₀ x hx)
        have a₁ := ih₁ σ₁ h₁ (hv₁.mono fun x hx => hr₁ x hx)
        have e : 2 ^ (K - score σ) = 2 ^ (K - score σ - 1) + 2 ^ (K - score σ - 1) := by
          rw [← two_mul, ← pow_succ']; congr 1; omega
        have b₀ : 2 ^ (K - score σ - 1) ≤ 2 ^ (K - score σ₀) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have b₁ : 2 ^ (K - score σ - 1) ≤ 2 ^ (K - score σ₁) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        simp only [PDT.size]; omega
    · rw [Nat.sub_eq_zero_of_le (not_lt.1 hk)]
      exact PDT.one_le_size _

end Model

end HardHalf

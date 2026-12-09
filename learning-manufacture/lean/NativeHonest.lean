import NativeGadgetScaffold

/-! # The honest shape: the native gadget's interface restricted to the shape of the honest key

`Admissible` (`NativeGadget.lean`) allows any number of presentations of each lesson, as long as
`E` follows two presentations of every pair and `R`, `F` follow an `E`. The honest key
`honest x` has a fixed shape: each pair presented exactly twice, then `E`, `R`, `F` once each.
On the real device, repeated lessons outside this shape are the ones the timing analysis of M5
does not cover (a repeated `E` after `R` breaks the readout physically). This file restricts the
interface to that shape and re-proves the key equivalence on it, in both directions.

* `HonestShape h`: each pair at most twice; `E`, `R`, `F` at most once each.
* `AdmissibleH h := Admissible h ∧ HonestShape h`; it is prefix-closed (`admissibleH_prefix`)
  and contains every honest key (`honest_admissibleH`).
* `keysH_iff_preimage`, `keyH_iff_sat`: the key/preimage correspondence and the CSP form of
  forging, on the restricted interface, with the same encoder `honest` and extractor `xOf`.
* `native_keysH_iff_preimage`: the same on a native realisation, under M2 (occurring pairs) and
  M4 (`NativeGadgetScaffold.lean`).
* `admissible_post`: on **every** admissible history, with or without `R` and `F`, a final state
  of the public form `post y` has `y = f (xOf h)`. This is the statement the interface of
  `NativeInterface.lean` needs: an effective history that stops early never passes the public
  check with a wrong output. -/

namespace OrderNecessity
namespace NativeGold

open Finset Net

set_option linter.unusedSectionVars false

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- **The honest shape**: each pair presented at most twice; `E`, `R` and `F` at most once. -/
def HonestShape (h : List (Lsn n)) : Prop :=
  (∀ i, count i h ≤ 2) ∧ h.count Lsn.E ≤ 1 ∧ h.count Lsn.R ≤ 1 ∧ h.count Lsn.F ≤ 1

/-- **The restricted interface**: admissible histories of the honest shape. -/
def AdmissibleH (h : List (Lsn n)) : Prop := Admissible h ∧ HonestShape h

theorem honestShape_prefix {u v : List (Lsn n)} (h : HonestShape (u ++ v)) : HonestShape u := by
  obtain ⟨c, e, r, f⟩ := h
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have := c i; rw [count_append] at this; omega
  · have := e; rw [List.count_append] at this; omega
  · have := r; rw [List.count_append] at this; omega
  · have := f; rw [List.count_append] at this; omega

/-- A prefix of an admissible history is admissible. -/
theorem admissible_prefixH {u v : List (Lsn n)} (h : Admissible (u ++ v)) : Admissible u := by
  refine ⟨fun u' w e => h.1 u' (w ++ v) (by rw [e]; simp), fun u' w e => h.2.1 u' (w ++ v)
    (by rw [e]; simp), fun u' w e => h.2.2 u' (w ++ v) (by rw [e]; simp)⟩

theorem admissibleH_prefix {u v : List (Lsn n)} (h : AdmissibleH (u ++ v)) : AdmissibleH u :=
  ⟨admissible_prefixH h.1, honestShape_prefix h.2⟩

theorem count_honest (x : Fin n → Bool) (i : Fin n) : count i (honest x) = 2 := by
  unfold honest
  rw [count_append, count_flat]
  simp [count, List.count_finRange]

theorem count_flat_ERF (x : Fin n → Bool) (l : Lsn n) (hl : l = .E ∨ l = .R ∨ l = .F) :
    ((List.finRange n).flatMap fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]).count l = 0 := by
  rw [List.count_eq_zero]
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false,
    true_and, not_exists]
  intro i h
  rcases hl with rfl | rfl | rfl <;> rcases h with h | h <;> cases h

/-- The honest key has the honest shape. -/
theorem honest_shape (x : Fin n → Bool) : HonestShape (honest x) := by
  refine ⟨fun i => (count_honest x i).le, ?_, ?_, ?_⟩ <;> unfold honest <;>
    rw [List.count_append]
  · rw [count_flat_ERF x _ (Or.inl rfl)]; simp
  · rw [count_flat_ERF x _ (Or.inr (Or.inl rfl))]; simp
  · rw [count_flat_ERF x _ (Or.inr (Or.inr rfl))]; simp

theorem honest_admissibleH (x : Fin n → Bool) : AdmissibleH (honest x) :=
  ⟨(realisable (m := 0) (P := fun j => j.elim0) (S := fun j => j.elim0) x).1, honest_shape x⟩

/-! ## The key equivalence on the restricted interface -/

variable (P S) in
/-- A key of the restricted interface for `post y`. -/
def IsKeyH (y : Fin m → Bool) (h : List (Lsn n)) : Prop :=
  AdmissibleH h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧ final P S h = post y

theorem IsKeyH.isKey {y : Fin m → Bool} {h : List (Lsn n)} (hk : IsKeyH P S y h) :
    IsKey P S y h :=
  ⟨hk.1.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩

/-- Preimages give keys of the honest shape (the encoder is `honest`). -/
theorem preimage_gives_keyH {y : Fin m → Bool} {x : Fin n → Bool} (hx : GoldLocal.f P S x = y) :
    IsKeyH P S y (honest x) := by
  obtain ⟨-, hR, hF, hf⟩ := preimage_gives_key (P := P) (S := S) hx
  exact ⟨honest_admissibleH x, hR, hF, hf⟩

/-- **Exact correspondence on the restricted interface.** `x` is the extracted input of a key of
the honest shape for `post y` iff `f x = y`. -/
theorem keysH_iff_preimage (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h, IsKeyH P S y h ∧ xOf h = x) ↔ GoldLocal.f P S x = y := by
  constructor
  · rintro ⟨h, hk, rfl⟩; exact key_gives_preimage hk.isKey
  · intro hx
    exact ⟨honest x, preimage_gives_keyH hx, (realisable (P := P) (S := S) x).2.2.2.1⟩

/-- **Forging on the restricted interface is the same CSP.** -/
theorem keyH_iff_sat (y : Fin m → Bool) :
    (∃ h, IsKeyH P S y h) ↔ ∃ x : Fin n → Bool, ∀ j, (HardHalf.goldCSP P S y).con j x = true := by
  rw [← key_iff_sat]
  constructor
  · rintro ⟨h, hk⟩; exact ⟨h, hk.isKey⟩
  · rintro ⟨h, hk⟩
    exact ⟨honest (xOf h), preimage_gives_keyH (key_gives_preimage hk)⟩

/-- The restricted interface has exactly the keys of the full one, up to the choice of history:
a public state has a key of the honest shape iff it has a key. -/
theorem keyH_iff_key (y : Fin m → Bool) : (∃ h, IsKeyH P S y h) ↔ ∃ h, IsKey P S y h := by
  rw [keyH_iff_sat, key_iff_sat]

/-- **The native key equivalence on the restricted interface**, conditional on M2 (occurring
pairs) and M4, as `native_keys_iff_preimage`. -/
theorem native_keysH_iff_preimage {D : (net P S).CellSystems}
    {Phys : State (Port n m) → Lesson (Line n) → State (Port n m)}
    (m2 : (net P S).M2CellMatch D (curriculum n))
    (m4 : (net P S).M4Coincidence D Phys (curriculum n)) (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h : List (Lsn n), AdmissibleH h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (h.map Lsn.lesson).foldl Phys (fun _ => 0) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y := by
  have hrun : ∀ h : List (Lsn n),
      (h.map Lsn.lesson).foldl Phys (fun _ => 0) = final P S h := by
    intro h
    have := (Net.transfer_run m2 m4 (h.map Lsn.lesson) .zero (by
      intro L hL
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hL
      exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩)).1
    rw [this, List.foldl_map]
    rfl
  simp only [hrun]
  constructor
  · rintro ⟨h, a, r, f, e, rfl⟩; exact key_gives_preimage ⟨a.1, r, f, e⟩
  · intro hx
    obtain ⟨a, r, f, e⟩ := preimage_gives_keyH (P := P) (S := S) hx
    exact ⟨honest x, a, r, f, e, (realisable (P := P) (S := S) x).2.2.2.1⟩

/-! ## Admissible histories that stop early fail the public check -/

theorem post_oZ (y : Fin m → Bool) (j : Fin m) :
    (post y : State (Port n m)) (.oZ j (y j)) = 1 := by
  simp [post, out]

/-- **Every admissible history**, complete or not: if its final state has the public form
`post y`, then `y = f (xOf h)`. Without `E` the run is in `pre`, after `E` and before `R` it is
in `mid`; both have every readout port at `0`, while `post y` has one readout port at `1` per
output. -/
theorem admissible_post {h : List (Lsn n)} (adm : Admissible h) {y : Fin m → Bool}
    (hp : final P S h = post y) : GoldLocal.f P S (xOf h) = y := by
  by_cases hE : Lsn.E ∈ h
  · obtain ⟨u, w, rfl, hu⟩ := split_first Lsn.E hE
    have h2 := adm.1 u w rfl
    have hRu : Lsn.R ∉ u := by
      intro hm
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.R hm
      exact hu (List.mem_append_left _ (adm.2.1 u' (w' ++ Lsn.E :: w) (by simp)))
    have hFu : Lsn.F ∉ u := by
      intro hm
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.F hm
      exact hu (List.mem_append_left _ (adm.2.2 u' (w' ++ Lsn.E :: w) (by simp)))
    have hx : xOf (u ++ Lsn.E :: w) = xOf u := by
      funext i; exact xOf_append_of (i := i) (by have := h2 i; omega) _
    rw [hx]
    have e1 := final_pre (P := P) (S := S) u hu hRu hFu
    unfold final at e1 hp
    rw [List.foldl_append, e1, List.foldl_cons] at hp
    change List.foldl (fun g l => (net P S).step g l.lesson)
      ((net P S).step (pre S (fun i => count i u) (xOf u)) lessonE) w = _ at hp
    rw [step_E _ _ h2, run_mid] at hp
    by_cases hRw : Lsn.R ∈ w
    · simp only [hRw, ite_true] at hp
      funext j
      have := congrFun hp (.oZ j (y j))
      rw [post_oZ] at this
      simp only [out] at this
      split_ifs at this with hy
      · exact hy
    · simp only [hRw, ite_false] at hp
      funext j
      have := congrFun hp (.oZ j (y j))
      rw [post_oZ] at this
      simp [mid] at this
  · have hR : Lsn.R ∉ h := fun hm => by
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.R hm
      exact hE (List.mem_append_left _ (adm.2.1 u' w' rfl))
    have hF : Lsn.F ∉ h := fun hm => by
      obtain ⟨u', w', rfl, -⟩ := split_first Lsn.F hm
      exact hE (List.mem_append_left _ (adm.2.2 u' w' rfl))
    rw [final_pre h hE hR hF] at hp
    funext j
    have := congrFun hp (.oZ j (y j))
    rw [post_oZ] at this
    simp [pre] at this

end NativeGold
end OrderNecessity

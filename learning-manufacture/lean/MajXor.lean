import NativeGadget
import LemmaG

/-! # MAJ5∘XOR_r as the learner's predicate: the extended CSP and the native gadget

* `par w`: the parity of `r` bits; `majXor r : (Fin (5r) → Bool) → Bool`,
  `majXor r x = maj5 (z₀, …, z₄)` with `z_t` the parity of block `t` (positions `t·r … t·r+r−1`,
  i.e. `finProdFinEquiv (t, i)`). `mxF r S x` is Goldreich's function with this predicate.
* **The extended CSP** (results.md §2B): variables `x₀ … x_{n−1}` and the block parities
  `z_{j,t}` (`n + 5m` race bits); `5m` check outputs `chkP r` (`z ⊕ w₁ ⊕ … ⊕ w_r`, arity
  `r + 1 ≤ 5`, padded with the `z` position as `Circuit.chkS` does) with public value `0`, and `m`
  main outputs `maj5 (z_{j,·})` with public value `y_j` (`extP`, `extS`, `extY`).
* **`ext_sat_iff`** (the forcing lemma): an assignment satisfies the extended CSP iff its parity
  bits equal the block parities of its `x` part and that `x` part is a preimage of `y`.
  `ext_csp_iff`: the extended CSP is satisfiable iff `∃ x, mxF r S x = y`.
* **The learner** (`NativeGold.net` verbatim on the extended CSP): `mx_key_iff_sat`,
  `mx_keys_iff_preimage` (lived keys of `post (extY y)` ↔ preimages of `y`, extractor = the first
  `n` race bits of `xOf`), `mx_nativeCells`, `mx_size`: `2n + 964m` cells, keys of length
  `2n + 10m + 3`.
-/

namespace MajXor

open Finset OrderNecessity OrderNecessity.NativeGold HardHalf

/-! ## The predicate -/

/-- The parity of `r` bits. -/
def par : {r : ℕ} → (Fin r → Bool) → Bool
  | 0, _ => false
  | _ + 1, w => xor (w 0) (par fun i => w i.succ)

theorem par_false : ∀ {r : ℕ}, par (fun _ : Fin r => false) = false
  | 0 => rfl
  | _ + 1 => by simp [par, par_false]

/-- A word with a single possibly-true bit at position `0` has parity that bit. -/
theorem par_single {r : ℕ} (b : Bool) :
    par (fun i : Fin (r + 1) => if i.val = 0 then b else false) = b := by
  simp only [par, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_one_ne_zero]
  rw [par_false]; simp

/-- Position `i` of block `t` in a `5r`-tuple. -/
def bpos (r : ℕ) (t : Fin 5) (i : Fin r) : Fin (5 * r) := finProdFinEquiv (t, i)

/-- The parity of block `t`. -/
def blk (r : ℕ) (x : Fin (5 * r) → Bool) (t : Fin 5) : Bool := par fun i => x (bpos r t i)

/-- **MAJ5∘XOR_r**: the majority of the five block parities. -/
def majXor (r : ℕ) (x : Fin (5 * r) → Bool) : Bool := maj5 (blk r x)

variable {n m : ℕ}

/-- Goldreich's function with predicate `majXor r` and wiring `S`. -/
def mxF (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => majXor r fun p => x (S j p)

/-! ## The extended CSP -/

/-- The race bit of `x_i`. -/
def xv (n m : ℕ) (i : Fin n) : Fin (n + m * 5) := Fin.castAdd _ i

/-- The race bit of the parity `z_{j,t}`. -/
def zv (n : ℕ) (j : Fin m) (t : Fin 5) : Fin (n + m * 5) := Fin.natAdd n (finProdFinEquiv (j, t))

/-- The check output of `(j, t)`. -/
def cOut (m : ℕ) (j : Fin m) (t : Fin 5) : Fin (m * 5 + m) := Fin.castAdd m (finProdFinEquiv (j, t))

/-- The main output of `j`. -/
def mOut (m : ℕ) (j : Fin m) : Fin (m * 5 + m) := Fin.natAdd (m * 5) j

/-- Position `i + 1` of a check output (for `r ≤ 4`). -/
def cpos (r : ℕ) (i : Fin r) : Fin 5 := ⟨min (i.val + 1) 4, by omega⟩

/-- The check predicate `w₀ ⊕ w₁ ⊕ … ⊕ w_r` (the remaining positions are padding). -/
def chkP (r : ℕ) (w : Fin 5 → Bool) : Bool := xor (w 0) (par fun i : Fin r => w (cpos r i))

/-- Per-output predicates of the extended CSP. -/
def extP (r m : ℕ) : Fin (m * 5 + m) → (Fin 5 → Bool) → Bool :=
  Fin.addCases (motive := fun _ => (Fin 5 → Bool) → Bool) (fun _ => chkP r) (fun _ => maj5)

/-- The wiring of the check output `(j, t)`: position `0` is `z_{j,t}`, position `i + 1`
(`i < r`) is the `i`-th input of block `t` of `S j`, the rest repeat `z_{j,t}`. -/
def chkW (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) (jt : Fin m × Fin 5) (q : Fin 5) :
    Fin (n + m * 5) :=
  if h : 1 ≤ q.val ∧ q.val ≤ r then xv n m (S jt.1 (bpos r jt.2 ⟨q.val - 1, by omega⟩))
  else zv n jt.1 jt.2

/-- The wiring of the extended CSP. -/
def extS (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) : Fin (m * 5 + m) → Fin 5 → Fin (n + m * 5) :=
  Fin.addCases (motive := fun _ => Fin 5 → Fin (n + m * 5))
    (fun c => chkW r S (finProdFinEquiv.symm c)) (fun j t => zv n j t)

/-- The public outputs of the extended CSP: `0` on checks, `y` on the main outputs. -/
def extY (y : Fin m → Bool) : Fin (m * 5 + m) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun _ => false) y

/-- The honest witness of `x`: `x` and its block parities. -/
def extend (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) (x : Fin n → Bool) : Fin (n + m * 5) → Bool :=
  Fin.addCases (motive := fun _ => Bool) x
    (fun c => blk r (fun p => x (S (finProdFinEquiv.symm c).1 p)) (finProdFinEquiv.symm c).2)

/-- The `x` part of an extended assignment. -/
def xPart (n m : ℕ) (w : Fin (n + m * 5) → Bool) : Fin n → Bool := fun i => w (xv n m i)

theorem extend_x (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) (x : Fin n → Bool) (i : Fin n) :
    extend r S x (xv n m i) = x i := by simp [extend, xv]

theorem extend_z (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) (x : Fin n → Bool) (j : Fin m)
    (t : Fin 5) : extend r S x (zv n j t) = blk r (fun p => x (S j p)) t := by
  simp only [extend, zv, Fin.addCases_right, Equiv.symm_apply_apply]

theorem xPart_extend (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) (x : Fin n → Bool) :
    xPart n m (extend r S x) = x := funext fun i => extend_x r S x i

theorem extS_c (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) (j : Fin m) (t : Fin 5) :
    extS r S (cOut m j t) = chkW r S (j, t) := by
  simp only [extS, cOut, Fin.addCases_left, Equiv.symm_apply_apply]

theorem extS_m (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) (j : Fin m) :
    extS r S (mOut m j) = zv n j := by simp [extS, mOut]

theorem extP_c (r : ℕ) (j : Fin m) (t : Fin 5) : extP r m (cOut m j t) = chkP r := by
  simp [extP, cOut]

theorem extP_m (r : ℕ) (j : Fin m) : extP r m (mOut m j) = maj5 := by simp [extP, mOut]

theorem extY_c (y : Fin m → Bool) (j : Fin m) (t : Fin 5) : extY y (cOut m j t) = false := by
  simp [extY, cOut]

theorem extY_m (y : Fin m → Bool) (j : Fin m) : extY y (mOut m j) = y j := by simp [extY, mOut]

/-- Every output is a check output or a main output. -/
theorem out_cases (c : Fin (m * 5 + m)) : (∃ j t, c = cOut m j t) ∨ ∃ j, c = mOut m j := by
  refine Fin.addCases (motive := fun c => (∃ j t, c = cOut m j t) ∨ ∃ j, c = mOut m j)
    (fun c' => Or.inl ⟨(finProdFinEquiv.symm c').1, (finProdFinEquiv.symm c').2, ?_⟩)
    (fun j => Or.inr ⟨j, rfl⟩) c
  simp only [cOut, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The check output `(j, t)` reads `z_{j,t}` and then block `t` of `S j`. -/
theorem chk_read (r : ℕ) (hr : r ≤ 4) (S : Fin m → Fin (5 * r) → Fin n) (w : Fin (n + m * 5) → Bool)
    (j : Fin m) (t : Fin 5) :
    chkP r (fun q => w (chkW r S (j, t) q)) =
      xor (w (zv n j t)) (blk r (fun p => w (xv n m (S j p))) t) := by
  simp only [chkP, blk]
  have h0 : chkW r S (j, t) 0 = zv n j t := by simp [chkW]
  rw [h0]
  congr 2
  funext i
  have h1 : (cpos r i).val = i.val + 1 := by simp [cpos]; omega
  have hc : 1 ≤ (cpos r i).val ∧ (cpos r i).val ≤ r := by rw [h1]; omega
  simp only [chkW, hc, and_self, ↓reduceDIte]
  congr 4
  ext; simp [h1]

/-- **The forcing lemma.** An assignment satisfies every output of the extended CSP iff its
parity bits are the block parities of its `x` part and that `x` part is a preimage of `y`. -/
theorem ext_sat_iff (r : ℕ) (hr : r ≤ 4) (S : Fin m → Fin (5 * r) → Fin n) (y : Fin m → Bool)
    (w : Fin (n + m * 5) → Bool) :
    (∀ c, extP r m c (fun q => w (extS r S c q)) = extY y c) ↔
      (∀ j t, w (zv n j t) = blk r (fun p => xPart n m w (S j p)) t) ∧
        mxF r S (xPart n m w) = y := by
  constructor
  · intro h
    have hz : ∀ j t, w (zv n j t) = blk r (fun p => xPart n m w (S j p)) t := by
      intro j t
      have := h (cOut m j t)
      rw [extP_c, extS_c, extY_c, chk_read r hr] at this
      simpa [xPart] using this
    refine ⟨hz, funext fun j => ?_⟩
    have := h (mOut m j)
    rw [extP_m, extS_m, extY_m] at this
    rw [← this]
    simp only [mxF, majXor]
    congr 1
    funext t
    exact (hz j t).symm
  · rintro ⟨hz, hy⟩ c
    rcases out_cases c with ⟨j, t, rfl⟩ | ⟨j, rfl⟩
    · rw [extP_c, extS_c, extY_c, chk_read r hr, hz j t]
      simp [xPart]
    · rw [extP_m, extS_m, extY_m, ← hy]
      simp only [mxF, majXor]
      congr 1
      funext t
      exact hz j t

/-- The honest witness satisfies the extended CSP of `mxF r S x`. -/
theorem extend_sat (r : ℕ) (hr : r ≤ 4) (S : Fin m → Fin (5 * r) → Fin n) (x : Fin n → Bool) :
    ∀ c, extP r m c (fun q => extend r S x (extS r S c q)) = extY (mxF r S x) c := by
  refine (ext_sat_iff r hr S _ _).2 ⟨fun j t => ?_, by rw [xPart_extend]⟩
  rw [extend_z, xPart_extend]

/-- **Satisfiability of the extended CSP is invertibility of MAJ5∘XOR_r.** -/
theorem ext_csp_iff (r : ℕ) (hr : r ≤ 4) (S : Fin m → Fin (5 * r) → Fin n) (y : Fin m → Bool) :
    (∃ w : Fin (n + m * 5) → Bool, ∀ c, (goldCSP (extP r m) (extS r S) (extY y)).con c w = true) ↔
      ∃ x : Fin n → Bool, mxF r S x = y := by
  simp only [goldCSP, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, ((ext_sat_iff r hr S y w).1 hw).2⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, extend_sat r hr S x⟩

/-! ## The learner: the native gadget on the extended CSP -/

/-- The native network of MAJ5∘XOR_r (`NativeGold.net` on the extended CSP). -/
abbrev mxNet (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) := net (extP r m) (extS r S)

/-- The public state of output `y`. -/
abbrev mxPub (y : Fin m → Bool) : OrderNecessity.State (Port (n + m * 5) (m * 5 + m)) :=
  post (extY y)

/-- A lived key of the MAJ5∘XOR_r learner for the public state of `y`. -/
abbrev MxKey (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) (y : Fin m → Bool)
    (h : List (Lsn (n + m * 5))) : Prop :=
  IsKey (extP r m) (extS r S) (extY y) h

/-- **Forging is inverting.** `post (extY y)` has a lived key iff `y` has a preimage under
MAJ5∘XOR_r. -/
theorem mx_key_iff_sat (r : ℕ) (hr : r ≤ 4) (S : Fin m → Fin (5 * r) → Fin n) (y : Fin m → Bool) :
    (∃ h, MxKey r S y h) ↔ ∃ x : Fin n → Bool, mxF r S x = y :=
  (key_iff_sat (P := extP r m) (S := extS r S) (extY y)).trans (ext_csp_iff r hr S y)

/-- Keys give preimages: the extractor is the `x` part of `xOf`, and the parity part of `xOf` is
forced to the block parities. -/
theorem mx_key_gives_preimage (r : ℕ) (hr : r ≤ 4) {S : Fin m → Fin (5 * r) → Fin n}
    {y : Fin m → Bool} {h : List (Lsn (n + m * 5))} (hk : MxKey r S y h) :
    mxF r S (xPart n m (xOf h)) = y ∧
      ∀ j t, xOf h (zv n j t) = blk r (fun p => xPart n m (xOf h) (S j p)) t := by
  have hf := key_gives_preimage hk
  have := (ext_sat_iff r hr S y (xOf h)).1 (fun c => congrFun hf c)
  exact ⟨this.2, this.1⟩

/-- Preimages give keys: the encoder is `honest ∘ extend`. -/
theorem mx_preimage_gives_key (r : ℕ) (hr : r ≤ 4) (S : Fin m → Fin (5 * r) → Fin n)
    (x : Fin n → Bool) : MxKey r S (mxF r S x) (honest (extend r S x)) :=
  preimage_gives_key (funext fun c => extend_sat r hr S x c)

/-- **Exact correspondence** (`keys_iff_preimage` for MAJ5∘XOR_r): `x` is the extracted input of
a lived key for `post (extY y)` iff `mxF r S x = y`. No condition on the wiring. -/
theorem mx_keys_iff_preimage (r : ℕ) (hr : r ≤ 4) (S : Fin m → Fin (5 * r) → Fin n)
    (y : Fin m → Bool) (x : Fin n → Bool) :
    (∃ h, MxKey r S y h ∧ xPart n m (xOf h) = x) ↔ mxF r S x = y := by
  constructor
  · rintro ⟨h, hk, rfl⟩; exact (mx_key_gives_preimage r hr hk).1
  · rintro rfl
    refine ⟨_, mx_preimage_gives_key r hr S x, ?_⟩
    rw [(realisable (P := extP r m) (S := extS r S) (extend r S x)).2.2.2.1, xPart_extend]

/-- The public state determines `y`. -/
theorem mx_pub_inj {y y' : Fin m → Bool} : (mxPub y : State (Port (n + m * 5) (m * 5 + m))) =
    mxPub y' ↔ y = y' := by
  constructor
  · intro h
    have := post_inj h
    funext j
    have := congrFun this (mOut m j)
    rwa [extY_m, extY_m] at this
  · rintro rfl; rfl

/-- The learner is in the native fragment (`≤ 3` ports, `θ ∈ {0,1}`, cap `1`). -/
theorem mx_nativeCells (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) : (mxNet r S).NativeCells :=
  nativeCells

/-- **Size.** `2n + 964m` cells, at most three ports each; honest keys have length
`2n + 10m + 3`. -/
theorem mx_size (r : ℕ) (S : Fin m → Fin (5 * r) → Fin n) (x : Fin n → Bool) :
    size (n + m * 5) (m * 5 + m) = 2 * n + 964 * m ∧
      Fintype.card (Port (n + m * 5) (m * 5 + m)) ≤ 3 * (2 * n + 964 * m) ∧
      (honest (extend r S x)).length = 2 * n + 10 * m + 3 := by
  have hs : size (n + m * 5) (m * 5 + m) = 2 * n + 964 * m := by simp only [size]; ring
  refine ⟨hs, ?_, ?_⟩
  · have := Net.card_port_le (mxNet r S) (mx_nativeCells r S)
    rwa [hs] at this
  · rw [honest_length]; ring

end MajXor

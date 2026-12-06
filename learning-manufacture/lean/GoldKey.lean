import OrderGoldreich

/-! # The learned key is exactly as hard to break as Goldreich's function is to invert

Public key: the wiring `S`, the predicate `P` and the learned state `post y`.
Secret key: an admissible history containing `E` that ends at that state (a lived order of the public lessons).
`key_gives_preimage` and `preimage_gives_key` are the two directions of the reduction; both maps
(`xOf`, `honest`) are explicit, and `honest_length` bounds the length of the produced key. -/
namespace OrderNecessity
namespace OrderGoldreich

variable {n m : ℕ} {P : (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

variable (P S) in
/-- `h` is a secret key for the public state `post y`. -/
def IsKey (y : Fin m → Bool) (h : List (Lsn n)) : Prop :=
  Admissible h ∧ Lsn.E ∈ h ∧ final P S h = post y

/-- Breaking the key inverts `f`: the race bits of any secret key for `post y` are a preimage of `y`. -/
theorem key_gives_preimage (hS : ∀ j, ∃ k k', S j k ≠ S j k') {y : Fin m → Bool}
    {h : List (Lsn n)} (hk : IsKey P S y h) : f P S (xOf h) = y := by
  obtain ⟨adm, hE, hf⟩ := hk
  rw [soundness hS h adm hE] at hf
  exact post_inj hf

/-- Inverting `f` breaks the key: the honest life of any preimage of `y` is a secret key for `post y`. -/
theorem preimage_gives_key (hS : ∀ j, ∃ k k', S j k ≠ S j k') {y : Fin m → Bool}
    {x : Fin n → Bool} (hx : f P S x = y) : IsKey P S y (honest x) := by
  obtain ⟨adm, hE, -, hf⟩ := realisable (P := P) hS x
  exact ⟨adm, hE, by rw [hf, hx]⟩

/-- Key generation is correct: the honest life of `x` is a secret key for its own public state. -/
theorem keygen_correct (hS : ∀ j, ∃ k k', S j k ≠ S j k') (x : Fin n → Bool) :
    IsKey P S (f P S x) (honest x) :=
  preimage_gives_key hS rfl

/-- A public state has a secret key iff it is the image of some input. -/
theorem key_exists_iff (hS : ∀ j, ∃ k k', S j k ≠ S j k') (y : Fin m → Bool) :
    (∃ h : List (Lsn n), IsKey P S y h) ↔ ∃ x : Fin n → Bool, f P S x = y :=
  ⟨fun ⟨_, hk⟩ => ⟨_, key_gives_preimage hS hk⟩, fun ⟨_, hx⟩ => ⟨_, preimage_gives_key hS hx⟩⟩

/-- The public state determines `y` and nothing else: two public keys are equal iff the outputs are. -/
theorem public_key_inj {y y' : Fin m → Bool} :
    (post y : State (Port n m)) = post y' ↔ y = y' :=
  ⟨post_inj, fun e => by rw [e]⟩

/-- The honest secret key has `2 n + 1` lessons. -/
theorem honest_length (x : Fin n → Bool) : (honest x).length = 2 * n + 1 := by
  have h : ∀ l : List (Fin n),
      (l.flatMap fun i => [Lsn.pair i (x i), Lsn.pair i (x i)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
  unfold honest
  rw [List.length_append, h, List.length_finRange]
  simp

end OrderGoldreich
end OrderNecessity

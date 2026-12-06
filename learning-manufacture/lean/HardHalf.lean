import OrderGoldreichL
import Plurality
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation

/-! # The hard half

Three machine-checked statements about the hardness side of the dichotomy.

* **Part R (unconditional, against resolution / CDCL).** An abstract Ben-Sasson–Wigderson width
  lower bound: for any family of local Boolean constraints that is `s`-locally satisfiable and
  whose `(s/2, s]`-subfamilies have `e` boundary variables (variables that occur in one constraint
  of the subfamily, where flipping them flips that constraint), every resolution refutation of any
  clause set each of whose clauses follows from a single constraint contains a clause of width
  `≥ e`. Local satisfiability itself follows from unique-sensitive-variable expansion (peeling).
  Instantiated to the Goldreich-wired learner: the clauses of "the public state `post y` has a
  lived history" in the race-bit encoding.
* **Part U (universality / one-way-function characterisation, pointwise).** Every Boolean
  circuit `C` compiles into a guarded network (the per-output-predicate gadget
  `GoldLocal.net`, locality `3 ≤ 5`) whose key-breaking, on the samplable distribution
  "honest life of the wire values of a uniform input", inverts `C` on the uniform distribution:
  for every adversary, its key-breaking success set injects into an inverter's success set. The
  converse (a hard learner gives a one-way function) is `preimage_gives_key`.
* **Part X (NP-hardness, worst case).** For the `t = 1` guarded learner, "the all-ports state is
  lived" is literally exact cover by 3-sets: the reduction from X3C is the identity. Part X'
  shows the `t = 1` learner is exactly one cell (threshold 1, cap 1) of `OrderNecessity.Net`, so
  the statement holds on the native network model.

What is *not* proved here (see `results.md`): expansion of random wirings (a first-moment
calculation), the Ben-Sasson–Wigderson size–width relation, the CDCL-to-resolution simulation,
polynomial running time of the explicit maps, and the Applebaum–Ishai–Kushilevitz compiler.
-/

set_option linter.unusedSectionVars false

namespace HardHalf

open Finset

/-! ## Part R: resolution width lower bound -/

section Resolution

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- A literal is a variable with a polarity; a clause is a finite set of literals. -/
abbrev Clause (V : Type*) := Finset (V × Bool)

/-- `α` satisfies clause `C`. -/
def Clause.Sat (C : Clause V) (α : V → Bool) : Prop := ∃ l ∈ C, α l.1 = l.2

/-- The resolvent of `C₁ ∋ v` and `C₂ ∋ ¬v` on `v`. -/
def resolvent (C₁ C₂ : Clause V) (v : V) : Clause V :=
  C₁.erase (v, true) ∪ C₂.erase (v, false)

/-- A resolution derivation (with weakening) from the axiom set `Ax`, as the list of its
lines, newest first. -/
inductive Derivation (Ax : Set (Clause V)) : List (Clause V) → Prop
  | nil : Derivation Ax []
  | ax {l C} : Derivation Ax l → C ∈ Ax → Derivation Ax (C :: l)
  | res {l C₁ C₂} (v : V) : Derivation Ax l → C₁ ∈ l → C₂ ∈ l → (v, true) ∈ C₁ →
      (v, false) ∈ C₂ → Derivation Ax (resolvent C₁ C₂ v :: l)
  | weak {l C D} : Derivation Ax l → C ∈ l → C ⊆ D → Derivation Ax (D :: l)

/-- A family of constraints `con i` over variables `V`, each depending only on `vars i`. -/
structure CSP (V ι : Type*) where
  con : ι → (V → Bool) → Bool
  vars : ι → Finset V
  local_ : ∀ i α β, (∀ v ∈ vars i, α v = β v) → con i α = con i β

variable (K : CSP V ι)

namespace CSP

/-- The constraints of `T` jointly imply clause `C`. -/
def Implies (T : Finset ι) (C : Clause V) : Prop :=
  ∀ α : V → Bool, (∀ i ∈ T, K.con i α = true) → C.Sat α

/-- `C` follows from at most `k` constraints. -/
def Imp (C : Clause V) (k : ℕ) : Prop := ∃ T : Finset ι, T.card ≤ k ∧ K.Implies T C

/-- Flipping `v` always flips constraint `i`. -/
def Sens (i : ι) (v : V) : Prop :=
  ∀ α : V → Bool, K.con i (Function.update α v (!α v)) = !K.con i α

/-- Boundary of `T`: variables sensitive for some `i ∈ T` and absent from every other member. -/
def Boundary (T : Finset ι) (v : V) : Prop :=
  ∃ i ∈ T, K.Sens i v ∧ ∀ j ∈ T, j ≠ i → v ∉ K.vars j

/-- Every family of at most `s` constraints is satisfiable. -/
def LocallySat (s : ℕ) : Prop :=
  ∀ T : Finset ι, T.card ≤ s → ∃ α : V → Bool, ∀ i ∈ T, K.con i α = true

end CSP

variable {K}

theorem CSP.Imp.mono {C : Clause V} {a b : ℕ} (h : K.Imp C a) (hab : a ≤ b) : K.Imp C b := by
  obtain ⟨T, hT, hi⟩ := h; exact ⟨T, hT.trans hab, hi⟩

theorem imp_weak {C D : Clause V} {k : ℕ} (h : K.Imp C k) (hCD : C ⊆ D) : K.Imp D k := by
  obtain ⟨T, hT, hi⟩ := h
  exact ⟨T, hT, fun α hα => by obtain ⟨l, hl, e⟩ := hi α hα; exact ⟨l, hCD hl, e⟩⟩

theorem imp_res {C₁ C₂ : Clause V} {v : V} {a b : ℕ} (h₁ : K.Imp C₁ a) (h₂ : K.Imp C₂ b) :
    K.Imp (resolvent C₁ C₂ v) (a + b) := by
  obtain ⟨T₁, hT₁, i₁⟩ := h₁
  obtain ⟨T₂, hT₂, i₂⟩ := h₂
  refine ⟨T₁ ∪ T₂, (card_union_le _ _).trans (Nat.add_le_add hT₁ hT₂), fun α hα => ?_⟩
  obtain ⟨l₁, hl₁, e₁⟩ := i₁ α fun i hi => hα i (mem_union_left _ hi)
  obtain ⟨l₂, hl₂, e₂⟩ := i₂ α fun i hi => hα i (mem_union_right _ hi)
  by_cases h1 : l₁ = (v, true)
  · by_cases h2 : l₂ = (v, false)
    · subst h1 h2; simp at e₁ e₂; rw [e₁] at e₂; exact absurd e₂ (by decide)
    · exact ⟨l₂, mem_union_right _ (mem_erase.2 ⟨h2, hl₂⟩), e₂⟩
  · exact ⟨l₁, mem_union_left _ (mem_erase.2 ⟨h1, hl₁⟩), e₁⟩

/-- A clause of medium complexity: it follows from `≤ s` constraints but not from `≤ s/2`. -/
def CSP.Medium (K : CSP V ι) (s : ℕ) (C : Clause V) : Prop := K.Imp C s ∧ ¬ K.Imp C (s / 2)

/-- The BSW descent: in a derivation whose axioms each follow from one constraint, every line
either follows from `≤ s` constraints or some line is of medium complexity. -/
theorem descent {Ax : Set (Clause V)} {s : ℕ} (hs : 1 ≤ s) (hAx : ∀ C ∈ Ax, K.Imp C 1)
    {l : List (Clause V)} (hd : Derivation Ax l) :
    ∀ C ∈ l, K.Imp C s ∨ ∃ D ∈ l, K.Medium s D := by
  induction hd with
  | nil => simp
  | @ax l C _ hC ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · exact Or.inl ((hAx D hC).mono hs)
    · rcases ih D hD with h | ⟨E, hE, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨E, List.mem_cons_of_mem _ hE, hm⟩
  | @res l C₁ C₂ v _ h₁ h₂ _ _ ih =>
    have lift : ∀ D ∈ l, K.Imp D s ∨ ∃ E ∈ resolvent C₁ C₂ v :: l, K.Medium s E := by
      intro D hD
      rcases ih D hD with h | ⟨E, hE, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨E, List.mem_cons_of_mem _ hE, hm⟩
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · rcases lift C₁ h₁ with i₁ | w
      · rcases lift C₂ h₂ with i₂ | w
        · by_cases hR : K.Imp (resolvent C₁ C₂ v) s
          · exact Or.inl hR
          · right
            by_cases m₁ : K.Imp C₁ (s / 2)
            · by_cases m₂ : K.Imp C₂ (s / 2)
              · exact absurd ((imp_res m₁ m₂).mono (by omega)) hR
              · exact ⟨C₂, List.mem_cons_of_mem _ h₂, i₂, m₂⟩
            · exact ⟨C₁, List.mem_cons_of_mem _ h₁, i₁, m₁⟩
        · exact Or.inr w
      · exact Or.inr w
    · exact lift D hD
  | @weak l C D' _ hC hCD ih =>
    have lift : ∀ D ∈ l, K.Imp D s ∨ ∃ E ∈ D' :: l, K.Medium s E := by
      intro D hD
      rcases ih D hD with h | ⟨E, hE, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨E, List.mem_cons_of_mem _ hE, hm⟩
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · rcases lift C hC with h | w
      · exact Or.inl (imp_weak h hCD)
      · exact Or.inr w
    · exact lift D hD

/-- The boundary lemma: if `T` is a smallest family implying `D`, every boundary variable of `T`
occurs in `D`. -/
theorem boundary_mem {T : Finset ι} {D : Clause V} (hT : K.Implies T D)
    (hmin : ∀ T' : Finset ι, T'.card < T.card → ¬ K.Implies T' D) {v : V}
    (hv : K.Boundary T v) : v ∈ D.image Prod.fst := by
  classical
  obtain ⟨i, hi, hsens, hout⟩ := hv
  by_contra hvD
  have hlt : (T.erase i).card < T.card := card_erase_lt_of_mem hi
  have hnot := hmin _ hlt
  simp only [CSP.Implies, not_forall] at hnot
  obtain ⟨α, hα, hDα⟩ := hnot
  set α' := Function.update α v (!α v) with hα'
  have agree : ∀ u, u ≠ v → α' u = α u := fun u hu => by simp [hα', hu]
  have others : ∀ j ∈ T.erase i, K.con j α' = true := by
    intro j hj
    rw [K.local_ j α' α (fun u hu => agree u (fun e => hout j (mem_of_mem_erase hj)
      (ne_of_mem_erase hj) (e ▸ hu)))]
    exact hα j hj
  have hci : K.con i α = false := by
    by_contra h
    have : ∀ j ∈ T, K.con j α = true := by
      intro j hj
      by_cases e : j = i
      · subst e; simpa using h
      · exact hα j (mem_erase.2 ⟨e, hj⟩)
    exact hDα (hT α this)
  have hci' : K.con i α' = true := by rw [hα', hsens, hci]; rfl
  have all : ∀ j ∈ T, K.con j α' = true := by
    intro j hj
    by_cases e : j = i
    · subst e; exact hci'
    · exact others j (mem_erase.2 ⟨e, hj⟩)
  obtain ⟨l, hl, e⟩ := hT α' all
  have hlv : l.1 ≠ v := fun h => hvD (mem_image.2 ⟨l, hl, h⟩)
  exact hDα ⟨l, hl, by rw [← agree _ hlv]; exact e⟩

/-- **Width lower bound (abstract Ben-Sasson–Wigderson).** Let every axiom follow from a single
constraint, every `≤ s` constraints be satisfiable, and every family of size in `(s/2, s]` have at
least `e` boundary variables. Then every resolution refutation contains a clause of width `≥ e`. -/
theorem width_lower_bound {Ax : Set (Clause V)} {s e : ℕ} (hs : 1 ≤ s)
    (hAx : ∀ C ∈ Ax, K.Imp C 1) (hloc : K.LocallySat s)
    (hexp : ∀ T : Finset ι, s / 2 < T.card → T.card ≤ s →
      ∃ B : Finset V, e ≤ B.card ∧ ∀ v ∈ B, K.Boundary T v)
    {l : List (Clause V)} (hd : Derivation Ax l) (hbot : (∅ : Clause V) ∈ l) :
    ∃ D ∈ l, e ≤ D.card := by
  classical
  have hnot : ¬ K.Imp (∅ : Clause V) s := by
    rintro ⟨T, hT, hi⟩
    obtain ⟨α, hα⟩ := hloc T hT
    obtain ⟨l, hl, -⟩ := hi α hα
    simp at hl
  obtain ⟨D, hD, ⟨hDs, hDm⟩⟩ : ∃ D ∈ l, K.Medium s D := by
    rcases descent hs hAx hd ∅ hbot with h | h
    · exact absurd h hnot
    · exact h
  -- a smallest implying family
  have ex : ∃ k, ∃ T : Finset ι, T.card = k ∧ K.Implies T D := by
    obtain ⟨T, -, hi⟩ := hDs; exact ⟨_, T, rfl, hi⟩
  obtain ⟨T, hTk, hTi⟩ := Nat.find_spec ex
  have hmin : ∀ T' : Finset ι, T'.card < T.card → ¬ K.Implies T' D := by
    intro T' hlt hi'
    rw [hTk] at hlt
    exact Nat.find_min ex hlt ⟨T', rfl, hi'⟩
  have hle : T.card ≤ s := by
    obtain ⟨T0, hT0, hi0⟩ := hDs
    by_contra h
    exact hmin T0 (by omega) hi0
  have hgt : s / 2 < T.card := by
    by_contra h
    exact hDm ⟨T, by omega, hTi⟩
  obtain ⟨B, hB, hBb⟩ := hexp T hgt hle
  refine ⟨D, hD, ?_⟩
  have hsub : B ⊆ D.image Prod.fst := fun v hv => boundary_mem hTi hmin (hBb v hv)
  exact hB.trans ((card_le_card hsub).trans card_image_le)

/-- **Peeling.** If every non-empty family of `≤ s` constraints has a member with a private
sensitive variable, every family of `≤ s` constraints is satisfiable. -/
theorem locallySat_of_peel {s : ℕ}
    (hpeel : ∀ T : Finset ι, T.card ≤ s → T.Nonempty → ∃ v, K.Boundary T v) :
    K.LocallySat s := by
  classical
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => false, by simp⟩
    obtain ⟨v, i, hi, hsens, hout⟩ := hpeel T hT hne
    obtain ⟨α, hα⟩ := ih (T.erase i) (erase_ssubset hi)
      ((card_erase_le).trans hT)
    have others : ∀ β : V → Bool, (∀ u, u ≠ v → β u = α u) → ∀ j ∈ T.erase i,
        K.con j β = true := by
      intro β hβ j hj
      rw [K.local_ j β α (fun u hu => hβ u (fun e => hout j (mem_of_mem_erase hj)
        (ne_of_mem_erase hj) (e ▸ hu)))]
      exact hα j hj
    by_cases hc : K.con i α = true
    · refine ⟨α, fun j hj => ?_⟩
      by_cases e : j = i
      · subst e; exact hc
      · exact hα j (mem_erase.2 ⟨e, hj⟩)
    · refine ⟨Function.update α v (!α v), fun j hj => ?_⟩
      by_cases e : j = i
      · subst e; rw [hsens]; simpa using hc
      · exact others _ (fun u hu => by simp [hu]) j (mem_erase.2 ⟨e, hj⟩)

/-- Width lower bound with local satisfiability supplied by peeling: a single expansion-type
hypothesis on the constraint hypergraph. -/
theorem width_lower_bound_of_expansion {Ax : Set (Clause V)} {s e : ℕ} (hs : 1 ≤ s)
    (hAx : ∀ C ∈ Ax, K.Imp C 1)
    (hpeel : ∀ T : Finset ι, T.card ≤ s → T.Nonempty → ∃ v, K.Boundary T v)
    (hexp : ∀ T : Finset ι, s / 2 < T.card → T.card ≤ s →
      ∃ B : Finset V, e ≤ B.card ∧ ∀ v ∈ B, K.Boundary T v)
    {l : List (Clause V)} (hd : Derivation Ax l) (hbot : (∅ : Clause V) ∈ l) :
    ∃ D ∈ l, e ≤ D.card :=
  width_lower_bound hs hAx (locallySat_of_peel hpeel) hexp hd hbot

/-- Soundness of resolution: every line of a derivation follows from all constraints, when the
axioms do. -/
theorem derivation_sound [Fintype ι] {Ax : Set (Clause V)} (hAx : ∀ C ∈ Ax, K.Imp C 1)
    {l : List (Clause V)} (hd : Derivation Ax l) : ∀ C ∈ l, K.Implies univ C := by
  induction hd with
  | nil => simp
  | @ax l C _ hC ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · obtain ⟨T, -, hi⟩ := hAx D hC
      exact fun α hα => hi α fun i _ => hα i (mem_univ i)
    · exact ih D hD
  | @res l C₁ C₂ v _ h₁ h₂ _ _ ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · obtain ⟨T, -, hi⟩ := imp_res (v := v) ⟨univ, le_refl _, ih C₁ h₁⟩ ⟨univ, le_refl _, ih C₂ h₂⟩
      exact fun α hα => hi α fun i _ => hα i (mem_univ i)
    · exact ih D hD
  | @weak l C D' _ hC hCD ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · obtain ⟨T, -, hi⟩ := imp_weak (k := Fintype.card ι) ⟨univ, card_le_univ _, ih C hC⟩ hCD
      exact fun α hα => hi α fun i _ => hα i (mem_univ i)
    · exact ih D hD

end Resolution

/-! ## Part G: the learner's forgery question is a local CSP over race bits -/

section Gold

open OrderNecessity OrderNecessity.GoldLocal

variable {n m : ℕ} (P : Fin m → (Fin 5 → Bool) → Bool) (S : Fin m → Fin 5 → Fin n)

/-- `h` is a secret key (an admissible lived history containing `E`) for the public state
`post y` of the per-output-predicate gadget. -/
def IsKey (y : Fin m → Bool) (h : List (Lsn n)) : Prop :=
  Admissible h ∧ Lsn.E ∈ h ∧ final P S h = post y

variable {P S}

theorem key_gives_preimage (hS : ∀ j, ∃ k k', S j k ≠ S j k') {y : Fin m → Bool}
    {h : List (Lsn n)} (hk : IsKey P S y h) : f P S (xOf h) = y := by
  obtain ⟨adm, hE, hf⟩ := hk
  rw [soundness hS h adm hE] at hf
  exact post_inj hf

theorem preimage_gives_key (hS : ∀ j, ∃ k k', S j k ≠ S j k') {y : Fin m → Bool}
    {x : Fin n → Bool} (hx : f P S x = y) : IsKey P S y (honest x) := by
  obtain ⟨adm, hE, -, hf⟩ := realisable (P := P) hS x
  exact ⟨adm, hE, by rw [hf, hx]⟩

variable (P S) in
/-- The constraints "output `j` of `f` equals `y j`", over the race bits. -/
def goldCSP (y : Fin m → Bool) : CSP (Fin n) (Fin m) where
  con j x := decide (P j (fun k => x (S j k)) = y j)
  vars j := univ.image (S j)
  local_ j α β h := by
    have : (fun k => α (S j k)) = fun k => β (S j k) :=
      funext fun k => h _ (mem_image.2 ⟨k, mem_univ _, rfl⟩)
    simp only [this]

/-- **The forgery question is the CSP.** The public state `post y` has a lived key iff the race-bit
constraints of `y` are satisfiable. So certifying "`post y` cannot be forged" is refuting
`goldCSP P S y`. -/
theorem key_iff_sat (hS : ∀ j, ∃ k k', S j k ≠ S j k') (y : Fin m → Bool) :
    (∃ h, IsKey P S y h) ↔ ∃ x : Fin n → Bool, ∀ j, (goldCSP P S y).con j x = true := by
  constructor
  · rintro ⟨h, hk⟩
    exact ⟨xOf h, fun j => by
      simp only [goldCSP, decide_eq_true_eq]; rw [← key_gives_preimage hS hk]; rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨honest x, preimage_gives_key hS (funext fun j => ?_)⟩
    have := hx j; simp only [goldCSP, decide_eq_true_eq] at this; exact this

/-- A predicate is linear (XOR) in position `k`. -/
def XorAt (Q : (Fin 5 → Bool) → Bool) (k : Fin 5) : Prop :=
  ∀ z : Fin 5 → Bool, Q (Function.update z k (!z k)) = !Q z

/-- A race bit read by output `j` in a linear position, and in no other position of `j`, is a
sensitive variable of the constraint. -/
theorem sens_of_xorAt {y : Fin m → Bool} {j : Fin m} {k : Fin 5} (hx : XorAt (P j) k)
    (hinj : ∀ k', k' ≠ k → S j k' ≠ S j k) : (goldCSP P S y).Sens j (S j k) := by
  intro α
  have e : (fun k' => Function.update α (S j k) (!α (S j k)) (S j k')) =
      Function.update (fun k' => α (S j k')) k (!α (S j k)) := by
    funext k'
    by_cases h : k' = k
    · subst h; simp
    · simp [h, hinj k' h]
  simp only [goldCSP, e]
  have := hx (fun k' => α (S j k'))
  rw [this]
  cases P j (fun k' => α (S j k')) <;> cases y j <;> decide

/-- Goldreich's standard predicate `x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ x₄`. -/
def xorAnd (z : Fin 5 → Bool) : Bool := xor (xor (xor (z 0) (z 1)) (z 2)) (z 3 && z 4)

theorem xorAnd_xorAt (k : Fin 5) (hk : k.val < 3) : XorAt xorAnd k := by
  intro z
  match k, hk with
  | 0, _ => simp [xorAnd]
  | 1, _ => simp [xorAnd]
  | 2, _ => simp [xorAnd]

/-- **Unconditional width lower bound for certifying non-forgeability.** Gadget with predicate
`xorAnd` on every output and injective tuples. Suppose the hypergraph of linear positions
`{S j 0, S j 1, S j 2}` is an expander in the boundary sense: every non-empty set of `≤ s` outputs
has a linear-position race bit private to one of them, and every set of size in `(s/2, s]` has `≥ e`
such private bits. Then every resolution refutation of any clause set whose clauses each follow
from one output constraint (e.g. the canonical CNF) contains a clause of width `≥ e`. Such a
refutation is exactly a certificate that `post y` has no lived history (`key_iff_sat`). -/
theorem gold_width_lower_bound {S : Fin m → Fin 5 → Fin n} (hinj : ∀ j, Function.Injective (S j))
    {y : Fin m → Bool} {s e : ℕ} (hs : 1 ≤ s)
    (hpeel : ∀ T : Finset (Fin m), T.card ≤ s → T.Nonempty →
      ∃ j ∈ T, ∃ k : Fin 5, k.val < 3 ∧ ∀ j' ∈ T, j' ≠ j → S j k ∉ univ.image (S j'))
    (hexp : ∀ T : Finset (Fin m), s / 2 < T.card → T.card ≤ s →
      ∃ B : Finset (Fin n), e ≤ B.card ∧ ∀ v ∈ B, ∃ j ∈ T, ∃ k : Fin 5, k.val < 3 ∧
        S j k = v ∧ ∀ j' ∈ T, j' ≠ j → v ∉ univ.image (S j'))
    {Ax : Set (Clause (Fin n))} (hAx : ∀ C ∈ Ax, (goldCSP (fun _ => xorAnd) S y).Imp C 1)
    {l : List (Clause (Fin n))} (hd : Derivation Ax l) (hbot : (∅ : Clause (Fin n)) ∈ l) :
    ∃ D ∈ l, e ≤ D.card := by
  have sens : ∀ j (k : Fin 5), k.val < 3 → (goldCSP (fun _ => xorAnd) S y).Sens j (S j k) :=
    fun j k hk => sens_of_xorAt (xorAnd_xorAt k hk) fun k' hk' e => hk' (hinj j e)
  refine width_lower_bound_of_expansion hs hAx ?_ ?_ hd hbot
  · intro T hT hne
    obtain ⟨j, hj, k, hk, hout⟩ := hpeel T hT hne
    exact ⟨S j k, j, hj, sens j k hk, hout⟩
  · intro T h1 h2
    obtain ⟨B, hB, hb⟩ := hexp T h1 h2
    refine ⟨B, hB, fun v hv => ?_⟩
    obtain ⟨j, hj, k, hk, rfl, hout⟩ := hb v hv
    exact ⟨j, hj, sens j k hk, hout⟩

end Gold

/-! ## Part U: every circuit compiles into a learner; key-breaking inverts the circuit -/

section Circuits

open OrderNecessity OrderNecessity.GoldLocal

/-- A Boolean circuit: `n` inputs, `G` fan-in-2 gates (wire `n + g`), `m` outputs. -/
structure Circuit (n G m : ℕ) where
  op : Fin G → Bool → Bool → Bool
  a : Fin G → Fin (n + G)
  b : Fin G → Fin (n + G)
  ha : ∀ g, (a g).val < n + g.val
  hb : ∀ g, (b g).val < n + g.val
  out : Fin m → Fin (n + G)

variable {n G m : ℕ} (C : Circuit n G m)

/-- Honest wire values on input `x`. -/
def Circuit.wire (C : Circuit n G m) (x : Fin n → Bool) (w : Fin (n + G)) : Bool :=
  if h : w.val < n then x ⟨w.val, h⟩ else
    C.op ⟨w.val - n, by omega⟩ (Circuit.wire C x (C.a ⟨w.val - n, by omega⟩))
      (Circuit.wire C x (C.b ⟨w.val - n, by omega⟩))
termination_by w.val
decreasing_by
  · have := C.ha ⟨w.val - n, by omega⟩; simp only at this; omega
  · have := C.hb ⟨w.val - n, by omega⟩; simp only at this; omega

/-- The function computed by the circuit. -/
def Circuit.eval (x : Fin n → Bool) (o : Fin m) : Bool := C.wire x (C.out o)

/-- Input part of a wire vector. -/
def inputs (W : Fin (n + G) → Bool) (i : Fin n) : Bool := W ⟨i.val, by omega⟩

/-- Gate wire of gate `g`. -/
def gw (g : Fin G) : Fin (n + G) := ⟨n + g.val, by omega⟩

/-- A wire vector satisfying every gate equation is the honest wire vector of its inputs. -/
theorem wire_of_consistent (W : Fin (n + G) → Bool)
    (hW : ∀ g, W (gw g) = C.op g (W (C.a g)) (W (C.b g))) :
    ∀ w, W w = C.wire (inputs W) w := by
  intro w
  obtain ⟨k, hk⟩ : ∃ k, w.val = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing w with
  | _ k ih =>
  rw [Circuit.wire]
  split_ifs with h
  · rfl
  · have hg : w.val - n < G := by omega
    have ia : (C.a ⟨w.val - n, hg⟩).val < k := by have := C.ha ⟨w.val - n, hg⟩; simp at this; omega
    have ib : (C.b ⟨w.val - n, hg⟩).val < k := by have := C.hb ⟨w.val - n, hg⟩; simp at this; omega
    rw [← ih _ ia _ rfl, ← ih _ ib _ rfl]
    have hw : w = gw ⟨w.val - n, hg⟩ := Fin.ext (by simp [gw]; omega)
    conv_lhs => rw [hw]
    exact hW _

/-- Two distinct wires (needs at least two wires). -/
def other (h2 : 2 ≤ n + G) (w : Fin (n + G)) : Fin (n + G) :=
  if w.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem other_ne (h2 : 2 ≤ n + G) (w : Fin (n + G)) : other h2 w ≠ w := by
  unfold other; split_ifs with h <;> intro e <;> rw [← e] at h <;> simp at h

/-- Wiring of the check function: output `j < G` checks gate `j`; output `G + o` reads `out o`. -/
def Circuit.chkS (h2 : 2 ≤ n + G) (j : Fin (G + m)) : Fin 5 → Fin (n + G) :=
  if h : j.val < G then
    ![gw ⟨j.val, h⟩, C.a ⟨j.val, h⟩, C.b ⟨j.val, h⟩, C.a ⟨j.val, h⟩, C.a ⟨j.val, h⟩]
  else
    let w := C.out ⟨j.val - G, by omega⟩
    ![w, other h2 w, other h2 w, other h2 w, other h2 w]

/-- Predicates of the check function. -/
def Circuit.chkP (j : Fin (G + m)) (z : Fin 5 → Bool) : Bool :=
  if h : j.val < G then z 0 == C.op ⟨j.val, h⟩ (z 1) (z 2) else z 0

theorem Circuit.chkS_distinct (h2 : 2 ≤ n + G) (j : Fin (G + m)) :
    ∃ k k', C.chkS h2 j k ≠ C.chkS h2 j k' := by
  refine ⟨0, 1, ?_⟩
  unfold chkS
  split_ifs with h
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    intro e; have := C.ha ⟨j.val, h⟩; rw [← e] at this; simp [gw] at this
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (other_ne h2 _).symm

/-- The public output pattern: all gate checks pass, the readouts carry `y`. -/
def pattern (y : Fin m → Bool) (j : Fin (G + m)) : Bool :=
  if h : j.val < G then true else y ⟨j.val - G, by omega⟩

theorem Circuit.chk_honest (h2 : 2 ≤ n + G) (x : Fin n → Bool) :
    f C.chkP (C.chkS h2) (C.wire x) = pattern (C.eval x) := by
  funext j
  unfold f chkP chkS pattern
  by_cases h : j.val < G
  · simp only [h, dite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      beq_iff_eq]
    have : ¬ (gw ⟨j.val, h⟩ : Fin (n + G)).val < n := by simp [gw]
    rw [Circuit.wire]
    simp only [this, ↓reduceDIte]
    simp [gw]
  · simp only [h, dite_false, Matrix.cons_val_zero, Circuit.eval]

/-- **Consistency.** Any wire vector with the honest public pattern has inputs mapping to the
same circuit output. -/
theorem Circuit.chk_inverts (h2 : 2 ≤ n + G) {x : Fin n → Bool} {W : Fin (n + G) → Bool}
    (hW : f C.chkP (C.chkS h2) W = pattern (C.eval x)) : C.eval (inputs W) = C.eval x := by
  have gates : ∀ g, W (gw g) = C.op g (W (C.a g)) (W (C.b g)) := by
    intro g
    have := congrFun hW ⟨g.val, by omega⟩
    simp only [f, chkP, chkS, pattern, g.isLt, dite_true, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, beq_iff_eq] at this
    exact this
  funext o
  have := congrFun hW ⟨G + o.val, by omega⟩
  have hn : ¬ (G + o.val < G) := by omega
  simp only [f, chkP, chkS, pattern, hn, dite_false, Matrix.cons_val_zero] at this
  have ho : (⟨G + o.val - G, by omega⟩ : Fin m) = o := Fin.ext (by simp)
  rw [ho] at this
  rw [Circuit.eval, ← wire_of_consistent C W gates, this]

/-- The public state of the circuit's learner on output `y`. -/
def pub (y : Fin m → Bool) : State (Port (n + G) (G + m)) := post (pattern (G := G) y)

/-- Key generation: the honest life of the wire values of `x` is a key for `pub (eval x)`. -/
theorem Circuit.circuit_keygen (h2 : 2 ≤ n + G) (x : Fin n → Bool) :
    IsKey C.chkP (C.chkS h2) (pattern (C.eval x)) (honest (C.wire x)) :=
  preimage_gives_key (C.chkS_distinct h2) (C.chk_honest h2 x)

/-- **Breaking a key inverts the circuit.** From any key for the public state of output `y`,
the input part of its race bits is a preimage of `y`. -/
theorem Circuit.circuit_key_inverts (h2 : 2 ≤ n + G) {x : Fin n → Bool} {h : List (Lsn (n + G))}
    (hk : IsKey C.chkP (C.chkS h2) (pattern (C.eval x)) h) :
    C.eval (inputs (xOf h)) = C.eval x :=
  C.chk_inverts h2 (key_gives_preimage (C.chkS_distinct h2) hk)

open Classical in
/-- **Average-case transfer (uniform inputs).** For every adversary `A` mapping public states to
histories, the inverter `x ↦ inputs (xOf (A (pub y)))` succeeds on at least as many uniform
inputs as `A` breaks keys of the honest key distribution. -/
theorem Circuit.circuit_transfer (h2 : 2 ≤ n + G) (A : State (Port (n + G) (G + m)) → List (Lsn (n + G))) :
    (univ.filter fun x : Fin n → Bool =>
        IsKey C.chkP (C.chkS h2) (pattern (C.eval x)) (A (pub (C.eval x)))).card ≤
      (univ.filter fun x : Fin n → Bool =>
        C.eval (inputs (xOf (A (pub (C.eval x))))) = C.eval x).card := by
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact C.circuit_key_inverts h2 hx

end Circuits

/-! ## Converse: a hard learner is a one-way function -/

section Converse

open OrderNecessity OrderNecessity.GoldLocal

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- The public map of a sampler: coins `r` to the public state of the sampled input. -/
def pubMap (P : Fin m → (Fin 5 → Bool) → Bool) (S : Fin m → Fin 5 → Fin n) {R : Type*}
    (D : R → Fin n → Bool) (r : R) : State (Port n m) := post (f P S (D r))

open Classical in
/-- For any sampler `D` of learner inputs, an inverter `I` of the public map
`r ↦ post (f (D r))` breaks keys at least as often as it inverts: inverting the public map is no
easier than breaking the learner. -/
theorem converse_transfer {R : Type*} [Fintype R] [DecidableEq R]
    (hS : ∀ j, ∃ k k', S j k ≠ S j k') (D : R → Fin n → Bool)
    (I : State (Port n m) → R) :
    (univ.filter fun r : R => pubMap P S D (I (pubMap P S D r)) = pubMap P S D r).card ≤
      (univ.filter fun r : R => IsKey P S (f P S (D r)) (honest (D (I (pubMap P S D r))))).card := by
  apply card_le_card
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  exact preimage_gives_key hS (post_inj hr)

end Converse

/-! ## Part X: NP-hardness of the inverse problem for the `t = 1` learner -/

section X3C

open M2
open scoped List

variable {α : Type*} [DecidableEq α]

/-- The public state `w` is lived for curriculum `c`: some order of `c` ends in `w`. -/
def Lived (c : List (Finset α)) (w : Finset α) : Prop := ∃ c', c' ~ c ∧ W c' = w

/-- **X3C ≤ inverse problem (identity reduction).** For a curriculum of non-empty lessons inside
the universe `U` (for X3C: 3-subsets of `U`), the full state `U` is lived iff the curriculum
contains an exact cover of `U`. -/
theorem lived_iff_exactCover (U : Finset α) (c : List (Finset α))
    (hne : ∀ L ∈ c, L.Nonempty) (hsub : ∀ L ∈ c, L ⊆ U) :
    Lived c U ↔ ∃ P, ExactCover c U P := by
  constructor
  · rintro ⟨c', hp, hw⟩
    exact ⟨_, secret_is_cover ⟨c', hp, rfl, hw⟩⟩
  · rintro ⟨P, ⟨l, hlP, hlc⟩, hdis, hcov⟩
    obtain ⟨r, hr⟩ := hlc.exists_perm_append
    refine ⟨P ++ r, (hlP.symm.append_right r).trans hr.symm, ?_⟩
    obtain ⟨-, hf⟩ := kept_of_packing ∅ P hdis (fun L _ => Finset.disjoint_empty_right L)
    rw [Finset.empty_union] at hf
    have hblk : ∀ L ∈ r, ¬ Disjoint L (bigU P) := by
      intro L hL
      have hLc : L ∈ c := hr.symm.subset (List.mem_append_right _ hL)
      rw [hcov]
      obtain ⟨x, hx⟩ := hne L hLc
      exact Finset.not_disjoint_iff.2 ⟨x, hx, hsub L hLc hx⟩
    obtain ⟨-, hf'⟩ := kept_of_blocked _ r hblk
    rw [W, (kept_append ∅ P r).2, hf, hf', hcov]

end X3C

/-! ## Part X': the `t = 1` learner is literally one cell of the guarded network -/

section Bridge

open OrderNecessity OrderNecessity.Net M2

variable {α : Type} [Fintype α] [DecidableEq α]

/-- One cell (threshold `1`, cap `1`), one port per external line. -/
def oneCell (α : Type) [Fintype α] [DecidableEq α] : Net 1 α α where
  owner _ := 0
  src p := .line p
  acyclic p u h := by simp at h
  threshold _ := 1
  cap := 1

/-- The gain vector of a set of written ports. -/
def ind (U : Finset α) : State α := fun p => if p ∈ U then 1 else 0

theorem pulsed_oneCell (g : State α) (L : Lesson α) : (oneCell α).pulsed g L 0 = L := by
  ext p; rw [mem_pulsed]; simp [oneCell, srcActive]

theorem oneCell_step (U : Finset α) (L : Lesson α) :
    (oneCell α).step (ind U) L = ind (if Disjoint L U then U ∪ L else U) := by
  have hf : (oneCell α).fires (ind U) L 0 = decide (¬ Disjoint L U) := by
    rw [fires_eq, pulsed_oneCell]
    have : (L.Nonempty ∧ (oneCell α).threshold 0 ≤ ∑ p ∈ L, ind U p) ↔ ¬ Disjoint L U := by
      simp only [oneCell, ind, Finset.not_disjoint_iff]
      constructor
      · rintro ⟨-, h⟩
        by_contra hn
        push Not at hn
        have : ∑ p ∈ L, (if p ∈ U then 1 else 0 : ℕ) = 0 :=
          Finset.sum_eq_zero fun p hp => by simp [hn p hp]
        omega
      · rintro ⟨p, hpL, hpU⟩
        refine ⟨⟨p, hpL⟩, ?_⟩
        have := Finset.single_le_sum (f := fun p => (if p ∈ U then 1 else 0 : ℕ))
          (fun _ _ => Nat.zero_le _) hpL
        simpa [hpU] using this
    exact decide_eq_decide.2 this
  funext p
  have own : (oneCell α).owner p = 0 := rfl
  unfold step
  rw [own, pulsed_oneCell, hf]
  by_cases hd : Disjoint L U
  · simp only [hd, not_true_eq_false, decide_false, ite_true]
    by_cases hpL : p ∈ L
    · have hpU : p ∉ U := Finset.disjoint_left.1 hd hpL
      simp [ind, hpL, hpU, oneCell]
    · by_cases hpU : p ∈ U <;> simp [ind, hpL, hpU]
  · simp only [hd, not_false_eq_true, decide_true, Bool.true_eq_false, false_and, and_false,
      ite_false]

/-- Living a curriculum on the cell produces the indicator of the greedy learner's state. -/
theorem oneCell_foldl (U : Finset α) (c : List (Finset α)) :
    c.foldl (fun g L => (oneCell α).step g L) (ind U) = ind (final U c) := by
  induction c generalizing U with
  | nil => rfl
  | cons L c ih =>
    rw [List.foldl_cons, oneCell_step, ih]
    by_cases h : Disjoint L U <;> simp [final, h]

theorem ind_inj {U U' : Finset α} (h : (ind U : State α) = ind U') : U = U' := by
  ext p
  have := congrFun h p
  by_cases a : p ∈ U <;> by_cases b : p ∈ U' <;> simp_all [ind]

open scoped List in
/-- **NP-hardness on the native network model.** On a single guarded cell (threshold `1`,
cap `1`), the all-ports state of universe `U` is produced by living the curriculum `c` (non-empty
lessons inside `U`) in some order iff `c` contains an exact cover of `U`. -/
theorem oneCell_lived_iff_exactCover (U : Finset α) (c : List (Finset α))
    (hne : ∀ L ∈ c, L.Nonempty) (hsub : ∀ L ∈ c, L ⊆ U) :
    (∃ c', c' ~ c ∧ c'.foldl (fun g L => (oneCell α).step g L) (fun _ => 0) = ind U) ↔
      ∃ P, ExactCover c U P := by
  have z : (fun _ => 0 : State α) = ind ∅ := by funext p; simp [ind]
  rw [← lived_iff_exactCover U c hne hsub]
  constructor
  · rintro ⟨c', hp, hf⟩
    rw [z, oneCell_foldl] at hf
    exact ⟨c', hp, ind_inj hf⟩
  · rintro ⟨c', hp, hw⟩
    exact ⟨c', hp, by rw [z, oneCell_foldl]; exact congrArg ind hw⟩

end Bridge

/-! ## Scaffold: remaining obligations (comments only; nothing below is claimed as proved)

* **O1 (expansion of random wirings, paper: first moment).** For `m = Δ n` uniformly random
  injective 5-tuples there is `ε = ε(Δ, η) > 0` such that, with probability `1 - o(1)`, every set
  `T` of `≤ ε n` outputs touches `≥ (4 - η)|T|` race bits. Then every such `T` has `≥ (1 - 2η)|T|`
  private race bits in linear positions, which gives `hpeel` and `hexp` of
  `gold_width_lower_bound` with `s = ε n`, `e = (1 - 2η) ε n / 2`.
* **O2 (Ben-Sasson–Wigderson size–width, published).** `size ≥ exp((w - w₀)² / (16 n))` for
  general resolution, `w₀ = 5` for the canonical CNF. With O1: `size ≥ exp(Ω(n))`.
* **O3 (CDCL ⊆ resolution, published: Beame–Kautz–Sabharwal 2004).** A CDCL run that reports
  UNSAT yields a resolution refutation of size polynomial in its length.
* **O4 (open).** A resolution lower bound for the native exact-cover encoding of the natural key
  (unsatisfiable variant `|U| ≢ 0 mod 3`, expanding random 3-uniform curricula). The boundary
  argument above does not apply verbatim (exactly-one constraints are not flip-sensitive).
* **O5 (open, cryptographic).** Average-case hardness of the natural random key from a standard
  assumption. -/

end HardHalf

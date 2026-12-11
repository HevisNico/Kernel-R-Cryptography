import HardHalfSize
import HostMap
import KUniform
import DegreeDesign

/-! # Resolution lower bounds for the erased-bit formula over a group host

Setting. `G` is a finite group with decidable equality, the host has `m` constraints over `n`
variables with injective scopes `W : Fin m → Fin 3 → Fin n`, `F_H = hostMap W`, and
`bit : G → Bool` takes both values. Fix a constraint `j`, visible values `y : Fin m → G` and a
wrong bit `β`. The latent assignment `z : Fin n → G` is encoded one-hot by the Boolean variables
`(v, g) : Fin n × G`, read as `[z v = g]` (`oneHot z`); a literal `((v, g), b)` holds at `z` iff
`(z v = g) = b`. The formula `Φ` asks for `F_H(z)_c = y_c` for every `c ≠ j`, for
`bit (F_H(z)_j) = β`, and for the one-hot axioms. Its constraints are `erasedCSP W bit j y β`. The
resolution system is `HardHalf.Derivation` over the Boolean variables `Fin n × G`, from any clause
set `Ax` each of whose clauses is implied by at most one constraint under block semantics: for
every `z`, the clause holds at `oneHot z` whenever that constraint holds at `z`. The one-hot
clauses `atLeastOne v`, `atMostOne v g g'` are implied by no constraint, so they qualify.
Finiteness of `G` is used only for the size bounds (`N = n·|G|`).

For a block CSP (`BlockCSP B G ι`: constraints `con i : (B → G) → Prop` reading only the blocks
`vars i`), `Implies T C` is block implication, `Imp C k` says that `≤ k` constraints imply `C`,
and `Boundary T v` says that the block `v` lies in exactly one constraint `i` of `T` and that, for
every `z`, some value of `v` satisfies `i` and some value falsifies it, the other blocks being
unchanged. `blocks C` is the set of blocks mentioned by `C`. Expansion is
`DegreeDesign.Expands W c s`: every set `I` of `≤ s` constraints has `≥ c|I|` private variables
(`DegreeDesign.boundary W I`, the variables in exactly one constraint of `I`).

Main results
1. Block version of the abstract width bound. `imp_res`, `imp_weak` (resolution and weakening
   are sound at every `oneHot z`), `descent` (the medium-complexity descent), `boundary_mem`
   (a smallest implying family has its boundary blocks in the clause), and
   **`width_lower_bound`**: if every clause of `Ax` is implied by `≤ 1` constraint, every `≤ s`
   constraints are jointly satisfiable and every family of size in `(s/2, s]` has `≥ e` boundary
   blocks, then every refutation contains a clause mentioning `≥ e` distinct blocks, hence of
   width `≥ e`. `locallySat_of_peel` (peeling, block form) and `width_lower_bound_of_peel`.
2. Instantiation to `Φ`. `existsUnique_hostMap_update` (latin property of `x₀ x₁ x₂`),
   `boundary_of_private` (a private variable of a constraint of `T` is a boundary block of `T`,
   also for the wrong-bit constraint), `locallySat_of_expands` (`≤ s` constraints of `Φ` are
   jointly satisfiable under expansion), `boundary_card_of_expands` (`≥ ⌈c·s/2⌉` boundary blocks
   for every family of size in `(s/2, s]`), and **`erased_width_lower_bound`**: under
   `Expands W c s` with `c > 0`, every refutation of every admissible `Ax` contains a clause
   mentioning `≥ c·s/2` blocks, hence of width `≥ c·s/2`.
3. Size. **`erased_size_lower_bound`**: with axioms of width `≤ w₀ ≤ w ≤ 2N`, `N = n·|G|`, and
   `w + b < c·s/2`, every refutation has at least `exp(w·b/(2N))` distinct lines of width `> w`
   (`HardHalf.size_of_width`); **`erased_size_exp`**: if `w₀ + 1 ≤ c·s/4`, every refutation has
   at least `exp((c·s/4 − 1)²/(2n|G|))` distinct lines of width `> ⌈c·s/4⌉ − 1`.
4. The one-hot axioms. `implies_atLeastOne`, `implies_atMostOne`; `phiAx W bit j y β` (one-hot
   clauses and the canonical width-3 clauses of each constraint) is admissible
   (`imp_of_mem_phiAx`) of width `≤ max 3 |G|` (`card_le_of_mem_phiAx`);
   `phi_width_lower_bound` and `phi_size_lower_bound` are the two bounds for it.

Comparison with the Boolean bound. `HardHalf.width_lower_bound` flips one Boolean variable and
quantifies over all Boolean assignments; here a whole block is re-assigned and `Implies`
quantifies only over the one-hot points `oneHot z`, at which resolution and weakening are still
sound. Of the two halves of `Boundary`, only the existence of a satisfying value is used (in
`boundary_mem` and in peeling); the falsifying value is part of the definition as stated and holds
in the instantiation. Block semantics makes the one-hot clauses free (implied by no constraint),
which is what lets the hypothesis on `Ax` cover `Φ`. No unsatisfiability hypothesis is needed: if
`Φ` is satisfiable it has no refutation, and the statements are vacuous.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only. Not
formalised: expansion of random hosts, the choice of the parameters `c, s` and the resulting
`exp(Ω((c s)²/(n|G|)))` for a concrete host family, the CDCL-to-resolution simulation, and the
completeness of `phiAx` (that its models are exactly the one-hot encodings of the solutions of
`Φ`); only its soundness is used.
-/

namespace BitResolution

open Finset
open HardHalf (Clause resolvent Derivation lineVars fat size_of_width)

/-! ## Part 1: the block version of the width bound -/

section Block

variable {B G ι : Type*}

/-- The one-hot encoding of a block assignment: the Boolean variable `(v, g)` is `[z v = g]`. -/
def oneHot [DecidableEq G] (z : B → G) : B × G → Bool := fun p => decide (z p.1 = p.2)

@[simp] theorem oneHot_apply [DecidableEq G] (z : B → G) (p : B × G) :
    oneHot z p = decide (z p.1 = p.2) := rfl

/-- The blocks mentioned by a clause. -/
def blocks [DecidableEq B] (C : Clause (B × G)) : Finset B := C.image fun l => l.1.1

theorem card_blocks_le [DecidableEq B] (C : Clause (B × G)) : (blocks C).card ≤ C.card :=
  card_image_le

/-- A family of constraints on block assignments `z : B → G`, each reading only `vars i`. -/
structure BlockCSP (B G ι : Type*) where
  con : ι → (B → G) → Prop
  vars : ι → Finset B
  local_ : ∀ i z z', (∀ v ∈ vars i, z v = z' v) → (con i z ↔ con i z')

namespace BlockCSP

variable (K : BlockCSP B G ι)

/-- The constraints of `T` imply `C` at every one-hot point. -/
def Implies [DecidableEq G] (T : Finset ι) (C : Clause (B × G)) : Prop :=
  ∀ z : B → G, (∀ i ∈ T, K.con i z) → C.Sat (oneHot z)

/-- `C` follows from at most `k` constraints. -/
def Imp [DecidableEq G] (C : Clause (B × G)) (k : ℕ) : Prop :=
  ∃ T : Finset ι, T.card ≤ k ∧ K.Implies T C

/-- `v` is a boundary block of `T`: it lies in exactly one constraint `i` of `T`, and for every
`z` some value of `v` satisfies `i` and some value falsifies it. -/
def Boundary [DecidableEq B] (T : Finset ι) (v : B) : Prop :=
  ∃ i ∈ T, (∀ z : B → G, (∃ g, K.con i (Function.update z v g)) ∧
    ∃ g, ¬ K.con i (Function.update z v g)) ∧ ∀ i' ∈ T, i' ≠ i → v ∉ K.vars i'

/-- Every family of at most `s` constraints is satisfiable. -/
def LocallySat (s : ℕ) : Prop :=
  ∀ T : Finset ι, T.card ≤ s → ∃ z : B → G, ∀ i ∈ T, K.con i z

/-- A clause of medium complexity: it follows from `≤ s` constraints but not from `≤ s/2`. -/
def Medium [DecidableEq G] (s : ℕ) (C : Clause (B × G)) : Prop :=
  K.Imp C s ∧ ¬ K.Imp C (s / 2)

end BlockCSP

/-- Resolution is sound for every Boolean assignment. -/
theorem sat_resolvent {V : Type*} [DecidableEq V] {C₁ C₂ : Clause V} {v : V} {α : V → Bool}
    (h₁ : C₁.Sat α) (h₂ : C₂.Sat α) : (resolvent C₁ C₂ v).Sat α := by
  obtain ⟨l₁, hl₁, e₁⟩ := h₁
  obtain ⟨l₂, hl₂, e₂⟩ := h₂
  by_cases h1 : l₁ = (v, true)
  · by_cases h2 : l₂ = (v, false)
    · subst h1 h2; simp at e₁ e₂; rw [e₁] at e₂; exact absurd e₂ (by decide)
    · exact ⟨l₂, mem_union_right _ (mem_erase.2 ⟨h2, hl₂⟩), e₂⟩
  · exact ⟨l₁, mem_union_left _ (mem_erase.2 ⟨h1, hl₁⟩), e₁⟩

variable [DecidableEq B] [DecidableEq G] [DecidableEq ι] {K : BlockCSP B G ι}

omit [DecidableEq B] [DecidableEq ι] in
theorem BlockCSP.Imp.mono {C : Clause (B × G)} {a b : ℕ} (h : K.Imp C a) (hab : a ≤ b) :
    K.Imp C b := by
  obtain ⟨T, hT, hi⟩ := h; exact ⟨T, hT.trans hab, hi⟩

omit [DecidableEq B] [DecidableEq ι] in
/-- Weakening is sound. -/
theorem imp_weak {C D : Clause (B × G)} {k : ℕ} (h : K.Imp C k) (hCD : C ⊆ D) : K.Imp D k := by
  obtain ⟨T, hT, hi⟩ := h
  exact ⟨T, hT, fun z hz => by obtain ⟨l, hl, e⟩ := hi z hz; exact ⟨l, hCD hl, e⟩⟩

/-- Resolution is sound, and the implying families add up. -/
theorem imp_res {C₁ C₂ : Clause (B × G)} {v : B × G} {a b : ℕ} (h₁ : K.Imp C₁ a)
    (h₂ : K.Imp C₂ b) : K.Imp (resolvent C₁ C₂ v) (a + b) := by
  obtain ⟨T₁, hT₁, i₁⟩ := h₁
  obtain ⟨T₂, hT₂, i₂⟩ := h₂
  refine ⟨T₁ ∪ T₂, (card_union_le _ _).trans (Nat.add_le_add hT₁ hT₂), fun z hz => ?_⟩
  exact sat_resolvent (i₁ z fun i hi => hz i (mem_union_left _ hi))
    (i₂ z fun i hi => hz i (mem_union_right _ hi))

/-- The width descent, block form: in a derivation whose axioms each follow from one constraint,
every line follows from `≤ s` constraints or some line is of medium complexity. -/
theorem descent {Ax : Set (Clause (B × G))} {s : ℕ} (hs : 1 ≤ s) (hAx : ∀ C ∈ Ax, K.Imp C 1)
    {l : List (Clause (B × G))} (hd : Derivation Ax l) :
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

/-- The boundary lemma, block form: if `T` is a smallest family implying `D`, every boundary
block of `T` is mentioned by `D`. Only a satisfying value of the block is used. -/
theorem boundary_mem {T : Finset ι} {D : Clause (B × G)} (hT : K.Implies T D)
    (hmin : ∀ T' : Finset ι, T'.card < T.card → ¬ K.Implies T' D) {v : B}
    (hv : K.Boundary T v) : v ∈ blocks D := by
  obtain ⟨i, hi, hrep, hout⟩ := hv
  by_contra hvD
  have hnot := hmin _ (card_erase_lt_of_mem hi)
  simp only [BlockCSP.Implies, not_forall] at hnot
  obtain ⟨z, hz, hDz⟩ := hnot
  obtain ⟨g, hg⟩ := (hrep z).1
  have agree : ∀ u, u ≠ v → Function.update z v g u = z u :=
    fun u hu => Function.update_of_ne hu _ _
  have all : ∀ i' ∈ T, K.con i' (Function.update z v g) := by
    intro i' hi'
    by_cases e : i' = i
    · subst e; exact hg
    · exact (K.local_ i' _ z fun u hu => agree u fun h => hout i' hi' e (h ▸ hu)).2
        (hz i' (mem_erase.2 ⟨e, hi'⟩))
  obtain ⟨l, hl, e⟩ := hT _ all
  have hlv : l.1.1 ≠ v := fun h => hvD (mem_image.2 ⟨l, hl, h⟩)
  refine hDz ⟨l, hl, ?_⟩
  rw [oneHot_apply, agree _ hlv] at e
  exact e

/-- **Width lower bound, block form.** Let every clause of `Ax` follow from one constraint, every
`≤ s` constraints be jointly satisfiable, and every family of size in `(s/2, s]` have at least
`e` boundary blocks. Then every resolution refutation contains a clause mentioning `≥ e` distinct
blocks, hence of width `≥ e`. -/
theorem width_lower_bound {Ax : Set (Clause (B × G))} {s e : ℕ} (hs : 1 ≤ s)
    (hAx : ∀ C ∈ Ax, K.Imp C 1) (hloc : K.LocallySat s)
    (hexp : ∀ T : Finset ι, s / 2 < T.card → T.card ≤ s →
      ∃ P : Finset B, e ≤ P.card ∧ ∀ v ∈ P, K.Boundary T v)
    {l : List (Clause (B × G))} (hd : Derivation Ax l) (hbot : (∅ : Clause (B × G)) ∈ l) :
    ∃ D ∈ l, e ≤ (blocks D).card ∧ e ≤ D.card := by
  classical
  have hnot : ¬ K.Imp (∅ : Clause (B × G)) s := by
    rintro ⟨T, hT, hi⟩
    obtain ⟨z, hz⟩ := hloc T hT
    obtain ⟨l, hl, -⟩ := hi z hz
    simp at hl
  obtain ⟨D, hD, ⟨hDs, hDm⟩⟩ : ∃ D ∈ l, K.Medium s D := by
    rcases descent hs hAx hd ∅ hbot with h | h
    · exact absurd h hnot
    · exact h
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
  obtain ⟨P, hP, hPb⟩ := hexp T hgt hle
  have hsub : P ⊆ blocks D := fun v hv => boundary_mem hTi hmin (hPb v hv)
  have h1 : e ≤ (blocks D).card := hP.trans (card_le_card hsub)
  exact ⟨D, hD, h1, h1.trans (card_blocks_le D)⟩

omit [DecidableEq G] in
/-- **Peeling, block form.** If every non-empty family of `≤ s` constraints has a boundary
block, every family of `≤ s` constraints is satisfiable. -/
theorem locallySat_of_peel [Nonempty G] {s : ℕ}
    (hpeel : ∀ T : Finset ι, T.card ≤ s → T.Nonempty → ∃ v, K.Boundary T v) :
    K.LocallySat s := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => Classical.arbitrary G, by simp⟩
    obtain ⟨v, i, hi, hrep, hout⟩ := hpeel T hT hne
    obtain ⟨z, hz⟩ := ih (T.erase i) (erase_ssubset hi) ((card_erase_le).trans hT)
    obtain ⟨g, hg⟩ := (hrep z).1
    refine ⟨Function.update z v g, fun i' hi' => ?_⟩
    by_cases e : i' = i
    · subst e; exact hg
    · exact (K.local_ i' (Function.update z v g) z fun u hu =>
        Function.update_of_ne (fun h : u = v => hout i' hi' e (h ▸ hu)) _ _).2
        (hz i' (mem_erase.2 ⟨e, hi'⟩))

/-- Width lower bound with joint satisfiability supplied by peeling. -/
theorem width_lower_bound_of_peel [Nonempty G] {Ax : Set (Clause (B × G))} {s e : ℕ}
    (hs : 1 ≤ s) (hAx : ∀ C ∈ Ax, K.Imp C 1)
    (hpeel : ∀ T : Finset ι, T.card ≤ s → T.Nonempty → ∃ v, K.Boundary T v)
    (hexp : ∀ T : Finset ι, s / 2 < T.card → T.card ≤ s →
      ∃ P : Finset B, e ≤ P.card ∧ ∀ v ∈ P, K.Boundary T v)
    {l : List (Clause (B × G))} (hd : Derivation Ax l) (hbot : (∅ : Clause (B × G)) ∈ l) :
    ∃ D ∈ l, e ≤ (blocks D).card ∧ e ≤ D.card :=
  width_lower_bound hs hAx (locallySat_of_peel hpeel) hexp hd hbot

end Block

/-! ## The one-hot axioms are implied by no constraint -/

section OneHot

variable {B G ι : Type*} [DecidableEq B] [DecidableEq G]

/-- At least one value per block: `⋁_g [z v = g]`. -/
def atLeastOne [Fintype G] (v : B) : Clause (B × G) := univ.image fun g => ((v, g), true)

/-- At most one value per block: `¬[z v = g] ∨ ¬[z v = g']`. -/
def atMostOne (v : B) (g g' : G) : Clause (B × G) := {((v, g), false), ((v, g'), false)}

theorem implies_atLeastOne [Fintype G] (K : BlockCSP B G ι) (v : B) :
    K.Implies ∅ (atLeastOne v) :=
  fun z _ => ⟨((v, z v), true), mem_image_of_mem _ (mem_univ _), by simp⟩

theorem implies_atMostOne (K : BlockCSP B G ι) (v : B) {g g' : G} (h : g ≠ g') :
    K.Implies ∅ (atMostOne v g g') := by
  intro z _
  by_cases hg : z v = g
  · exact ⟨((v, g'), false), by simp [atMostOne], by simp [hg, h]⟩
  · exact ⟨((v, g), false), by simp [atMostOne], by simp [hg]⟩

end OneHot

/-! ## Part 2: the erased-bit formula over a group host -/

section Erased

open HostMap

variable {n m : ℕ} {G : Type*} [Group G]

/-- The output test of constraint `c` of `Φ`: `t = y_c` for `c ≠ j`, and the wrong bit
`bit t = β` at `c = j`. -/
def outCon (bit : G → Bool) (j : Fin m) (y : Fin m → G) (β : Bool) (c : Fin m) (t : G) : Prop :=
  if c = j then bit t = β else t = y c

/-- A constraint of the host reads only its scope. -/
theorem hostMap_congr {W : Fin m → Fin 3 → Fin n} {c : Fin m} {z z' : Fin n → G}
    (h : ∀ v ∈ univ.image (W c), z v = z' v) : hostMap W z c = hostMap W z' c := by
  simp only [hostMap_apply]
  rw [h _ (mem_image_of_mem _ (mem_univ 0)), h _ (mem_image_of_mem _ (mem_univ 1)),
    h _ (mem_image_of_mem _ (mem_univ 2))]

/-- The constraints of `Φ` as a block CSP: constraint `c` is `outCon c (F_H(z)_c)` and reads the
blocks of its scope. -/
def erasedCSP (W : Fin m → Fin 3 → Fin n) (bit : G → Bool) (j : Fin m) (y : Fin m → G)
    (β : Bool) : BlockCSP (Fin n) G (Fin m) where
  con c z := outCon bit j y β c (hostMap W z c)
  vars c := univ.image (W c)
  local_ c z z' h := by rw [hostMap_congr h]

/-- **Latin property.** With an injective scope, re-assigning the block at one position of `c`
reaches every value of `F_H(z)_c` exactly once. -/
theorem existsUnique_hostMap_update {W : Fin m → Fin 3 → Fin n} {c : Fin m}
    (hW : Function.Injective (W c)) (r : Fin 3) (z : Fin n → G) (t : G) :
    ∃! g, hostMap W (Function.update z (W c r) g) c = t :=
  KUniform.existsUnique_sat_update (b := fun _ => t) hW z

/-- **Private variables are boundary blocks.** A variable lying in exactly one constraint of `T`
is a boundary block of `T`, for the host constraints and for the wrong-bit constraint alike. -/
theorem boundary_of_private {W : Fin m → Fin 3 → Fin n} (hW : ∀ c, Function.Injective (W c))
    {bit : G → Bool} (hbit : ∀ b, ∃ g, bit g = b) {j : Fin m} {y : Fin m → G} {β : Bool}
    {T : Finset (Fin m)} {v : Fin n} (hv : v ∈ DegreeDesign.boundary W T) :
    (erasedCSP W bit j y β).Boundary T v := by
  obtain ⟨i, hi⟩ := card_eq_one.1 (mem_filter.1 hv).2
  have hiT : i ∈ T ∧ ∃ r, W i r = v := mem_filter.1 (hi ▸ mem_singleton_self i)
  obtain ⟨r, rfl⟩ := hiT.2
  refine ⟨i, hiT.1, fun z => ?_, fun i' hi' hne hv' => ?_⟩
  · have key : ∀ t, ∃ g, hostMap W (Function.update z (W i r) g) i = t :=
      fun t => (existsUnique_hostMap_update (hW i) r z t).exists
    simp only [erasedCSP, outCon]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      obtain ⟨t, ht⟩ := hbit β
      obtain ⟨t', ht'⟩ := hbit (!β)
      obtain ⟨g, hg⟩ := key t
      obtain ⟨g', hg'⟩ := key t'
      exact ⟨⟨g, by rw [hg, ht]⟩, ⟨g', by rw [hg', ht']; simp⟩⟩
    · simp only [hij, ↓reduceIte]
      obtain ⟨t, ht⟩ : ∃ t, t ≠ y i := by
        obtain ⟨g0, h0⟩ := hbit false
        obtain ⟨g1, h1⟩ := hbit true
        by_cases h : g0 = y i
        · exact ⟨g1, fun e => by rw [e, ← h, h0] at h1; exact absurd h1 (by decide)⟩
        · exact ⟨g0, h⟩
      obtain ⟨g, hg⟩ := key (y i)
      obtain ⟨g', hg'⟩ := key t
      exact ⟨⟨g, hg⟩, ⟨g', by rw [hg']; exact ht⟩⟩
  · obtain ⟨r', -, hr'⟩ := mem_image.1 hv'
    have : i' ∈ T.filter fun c => ∃ r₀, W c r₀ = W i r := mem_filter.2 ⟨hi', r', hr'⟩
    rw [hi] at this
    exact hne (mem_singleton.1 this)

/-- **Peeling for `Φ`.** Under expansion with `c > 0`, every `≤ s` constraints of `Φ` (the
wrong-bit constraint included) are jointly satisfiable. -/
theorem locallySat_of_expands {W : Fin m → Fin 3 → Fin n} (hW : ∀ c, Function.Injective (W c))
    {bit : G → Bool} (hbit : ∀ b, ∃ g, bit g = b) {j : Fin m} {y : Fin m → G} {β : Bool}
    {c : ℝ} {s : ℕ} (hc : 0 < c) (hexp : DegreeDesign.Expands W c s) :
    (erasedCSP W bit j y β).LocallySat s :=
  locallySat_of_peel fun _ hT hne =>
    let ⟨v, hv⟩ := hexp.boundary_nonempty hc hT hne
    ⟨v, boundary_of_private hW hbit hv⟩

/-- Expansion gives `≥ c·s/2` boundary blocks to every family of size in `(s/2, s]`. -/
theorem boundary_card_of_expands {W : Fin m → Fin 3 → Fin n}
    (hW : ∀ c, Function.Injective (W c)) {bit : G → Bool} (hbit : ∀ b, ∃ g, bit g = b)
    {j : Fin m} {y : Fin m → G} {β : Bool} {c : ℝ} {s : ℕ} (hc : 0 < c)
    (hexp : DegreeDesign.Expands W c s) (T : Finset (Fin m)) (hgt : s / 2 < T.card)
    (hle : T.card ≤ s) :
    ∃ P : Finset (Fin n), ⌈c * s / 2⌉₊ ≤ P.card ∧
      ∀ v ∈ P, (erasedCSP W bit j y β).Boundary T v := by
  refine ⟨DegreeDesign.boundary W T, Nat.ceil_le.2 ?_, fun v hv => boundary_of_private hW hbit hv⟩
  have h1 := hexp T hle
  have h2 : (s : ℝ) ≤ 2 * T.card := by exact_mod_cast (by omega : s ≤ 2 * T.card)
  nlinarith

/-- **The erased-bit width bound.** Under expansion `(s, c)` of the host, `c > 0`, every
resolution refutation of every clause set `Ax` each of whose clauses is implied by at most one
constraint of `Φ` contains a clause mentioning `≥ c·s/2` blocks, hence of width `≥ c·s/2`. -/
theorem erased_width_lower_bound [DecidableEq G] {W : Fin m → Fin 3 → Fin n}
    (hW : ∀ c, Function.Injective (W c)) {bit : G → Bool} (hbit : ∀ b, ∃ g, bit g = b)
    {j : Fin m} {y : Fin m → G} {β : Bool} {c : ℝ} {s : ℕ} (hc : 0 < c)
    (hexp : DegreeDesign.Expands W c s) {Ax : Set (Clause (Fin n × G))}
    (hAx : ∀ C ∈ Ax, (erasedCSP W bit j y β).Imp C 1) {l : List (Clause (Fin n × G))}
    (hd : Derivation Ax l) (hbot : (∅ : Clause (Fin n × G)) ∈ l) :
    ∃ D ∈ l, c * s / 2 ≤ (blocks D).card ∧ c * s / 2 ≤ D.card := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨∅, hbot, by simp, by simp⟩
  obtain ⟨D, hD, h1, h2⟩ := width_lower_bound hs hAx (locallySat_of_expands hW hbit hc hexp)
    (boundary_card_of_expands hW hbit hc hexp) hd hbot
  exact ⟨D, hD, (Nat.le_ceil _).trans (by exact_mod_cast h1),
    (Nat.le_ceil _).trans (by exact_mod_cast h2)⟩

/-! ## Part 3: size -/

omit [Group G] in
/-- A refutation over `Fin n × G` mentions at most `n·|G|` Boolean variables. -/
theorem card_lineVars_le [Fintype G] [DecidableEq G] (l : List (Clause (Fin n × G))) :
    (lineVars l).card ≤ n * Fintype.card G :=
  (card_le_univ _).trans (by simp [Fintype.card_prod])

/-- **Size from width for `Φ`.** With axioms of width `≤ w₀ ≤ w ≤ 2N`, `N = n·|G|`, and
`w + b < c·s/2`, every refutation has at least `exp(w·b/(2N))` distinct lines of width `> w`. -/
theorem erased_size_lower_bound [Fintype G] [DecidableEq G] {W : Fin m → Fin 3 → Fin n}
    (hW : ∀ c, Function.Injective (W c)) {bit : G → Bool} (hbit : ∀ b, ∃ g, bit g = b)
    {j : Fin m} {y : Fin m → G} {β : Bool} {c : ℝ} {s : ℕ} (hc : 0 < c)
    (hexp : DegreeDesign.Expands W c s) {Ax : Set (Clause (Fin n × G))}
    (hAx : ∀ C ∈ Ax, (erasedCSP W bit j y β).Imp C 1) {w₀ w b : ℕ}
    (hw : ∀ C ∈ Ax, C.card ≤ w₀) (hw₀ : w₀ ≤ w) (hwN : w ≤ 2 * (n * Fintype.card G))
    (hwb : (w : ℝ) + b < c * s / 2) {l : List (Clause (Fin n × G))}
    (hd : Derivation Ax l) (hbot : (∅ : Clause (Fin n × G)) ∈ l) :
    Real.exp (w * b / (2 * (n * Fintype.card G))) ≤ (fat w l).card := by
  have := size_of_width (N := n * Fintype.card G) (b := b) hw₀ hwN hw (fun l' d' b' => by
      obtain ⟨D, hD, -, h⟩ := erased_width_lower_bound hW hbit hc hexp hAx d' b'
      exact ⟨D, hD, by exact_mod_cast hwb.trans_le h⟩) hd hbot (card_lineVars_le l)
  push_cast at this
  exact this

/-- **Exponential size for `Φ`.** If the axioms have width `≤ w₀` and `w₀ + 1 ≤ c·s/4`, every
refutation has at least `exp((c·s/4 − 1)²/(2n|G|))` distinct lines of width `> ⌈c·s/4⌉ − 1`. -/
theorem erased_size_exp [Fintype G] [DecidableEq G] {W : Fin m → Fin 3 → Fin n}
    (hW : ∀ c, Function.Injective (W c)) {bit : G → Bool} (hbit : ∀ b, ∃ g, bit g = b)
    {j : Fin m} {y : Fin m → G} {β : Bool} {c : ℝ} {s : ℕ} (hc : 0 < c)
    (hexp : DegreeDesign.Expands W c s) {Ax : Set (Clause (Fin n × G))}
    (hAx : ∀ C ∈ Ax, (erasedCSP W bit j y β).Imp C 1) {w₀ : ℕ}
    (hw : ∀ C ∈ Ax, C.card ≤ w₀) (hcs : (w₀ : ℝ) + 1 ≤ c * s / 4)
    {l : List (Clause (Fin n × G))} (hd : Derivation Ax l)
    (hbot : (∅ : Clause (Fin n × G)) ∈ l) :
    Real.exp ((c * s / 4 - 1) ^ 2 / (2 * (n * Fintype.card G))) ≤
      (fat (⌈c * s / 4⌉₊ - 1) l).card := by
  set x : ℝ := c * s / 4 with hx
  set k : ℕ := ⌈x⌉₊ - 1 with hk
  have hw0 : (0 : ℝ) ≤ w₀ := Nat.cast_nonneg _
  have hx1 : 1 ≤ x := by linarith
  have hpos : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hkr : (k : ℝ) + 1 = ⌈x⌉₊ := by exact_mod_cast (by omega : k + 1 = ⌈x⌉₊)
  have hlt : (k : ℝ) < x := by linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  have hge : x - 1 ≤ k := by linarith [Nat.le_ceil x]
  have hw₀k : w₀ ≤ k := by exact_mod_cast (by linarith : (w₀ : ℝ) ≤ k)
  obtain ⟨D, -, -, hD⟩ := erased_width_lower_bound hW hbit hc hexp hAx hd hbot
  have hDN : D.card ≤ n * Fintype.card G * 2 :=
    (card_le_univ D).trans (by simp [Fintype.card_prod])
  have hDN' : (D.card : ℝ) ≤ n * Fintype.card G * 2 := by exact_mod_cast hDN
  have hkN : k ≤ 2 * (n * Fintype.card G) := by
    have : (k : ℝ) ≤ 2 * (n * Fintype.card G) := by nlinarith
    exact_mod_cast this
  have main := erased_size_lower_bound hW hbit hc hexp hAx hw hw₀k hkN (b := k)
    (by linarith) hd hbot
  refine le_trans (Real.exp_le_exp.2 ?_) main
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-! ## Part 4: the canonical axioms of `Φ` -/

/-- The clause excluding the values `a` on the scope of `c`: `⋁_r ¬[z (W c r) = a r]`. -/
def tripleClause [DecidableEq G] (W : Fin m → Fin 3 → Fin n) (c : Fin m) (a : Fin 3 → G) :
    Clause (Fin n × G) :=
  univ.image fun r => ((W c r, a r), false)

/-- The canonical axioms of `Φ`: the one-hot clauses, and the clause `tripleClause W c a` for
every constraint `c` and every triple `a` violating it. -/
def phiAx [Fintype G] [DecidableEq G] (W : Fin m → Fin 3 → Fin n) (bit : G → Bool) (j : Fin m)
    (y : Fin m → G) (β : Bool) : Set (Clause (Fin n × G)) :=
  {C | (∃ v, C = atLeastOne v) ∨ (∃ v g g', g ≠ g' ∧ C = atMostOne v g g') ∨
    ∃ c a, ¬ outCon bit j y β c (a 0 * a 1 * a 2) ∧ C = tripleClause W c a}

/-- Every clause of `phiAx` is implied by at most one constraint. -/
theorem imp_of_mem_phiAx [Fintype G] [DecidableEq G] {W : Fin m → Fin 3 → Fin n}
    {bit : G → Bool} {j : Fin m} {y : Fin m → G} {β : Bool} {C : Clause (Fin n × G)}
    (hC : C ∈ phiAx W bit j y β) : (erasedCSP W bit j y β).Imp C 1 := by
  rcases hC with ⟨v, rfl⟩ | ⟨v, g, g', h, rfl⟩ | ⟨c, a, ha, rfl⟩
  · exact ⟨∅, by simp, implies_atLeastOne _ v⟩
  · exact ⟨∅, by simp, implies_atMostOne _ v h⟩
  · refine ⟨{c}, by simp, fun z hz => ?_⟩
    have hzc := hz c (mem_singleton_self c)
    by_contra hno
    apply ha
    have e : ∀ r, z (W c r) = a r := by
      intro r
      by_contra hr
      exact hno ⟨((W c r, a r), false), mem_image_of_mem _ (mem_univ r), by simp [hr]⟩
    have : hostMap W z c = a 0 * a 1 * a 2 := by simp [e]
    rw [← this]
    exact hzc

/-- The canonical axioms of `Φ` have width `≤ max 3 |G|`. -/
theorem card_le_of_mem_phiAx [Fintype G] [DecidableEq G] {W : Fin m → Fin 3 → Fin n}
    {bit : G → Bool} {j : Fin m} {y : Fin m → G} {β : Bool} {C : Clause (Fin n × G)}
    (hC : C ∈ phiAx W bit j y β) : C.card ≤ max 3 (Fintype.card G) := by
  rcases hC with ⟨v, rfl⟩ | ⟨v, g, g', -, rfl⟩ | ⟨c, a, -, rfl⟩
  · exact (card_image_le.trans (by simp)).trans (le_max_right _ _)
  · exact (card_le_two.trans (by norm_num)).trans (le_max_left _ _)
  · exact (card_image_le.trans (by simp)).trans (le_max_left _ _)

/-- The width bound for the canonical axioms of `Φ`. -/
theorem phi_width_lower_bound [Fintype G] [DecidableEq G] {W : Fin m → Fin 3 → Fin n}
    (hW : ∀ c, Function.Injective (W c)) {bit : G → Bool} (hbit : ∀ b, ∃ g, bit g = b)
    {j : Fin m} {y : Fin m → G} {β : Bool} {c : ℝ} {s : ℕ} (hc : 0 < c)
    (hexp : DegreeDesign.Expands W c s) {l : List (Clause (Fin n × G))}
    (hd : Derivation (phiAx W bit j y β) l) (hbot : (∅ : Clause (Fin n × G)) ∈ l) :
    ∃ D ∈ l, c * s / 2 ≤ (blocks D).card ∧ c * s / 2 ≤ D.card :=
  erased_width_lower_bound hW hbit hc hexp (fun _ hC => imp_of_mem_phiAx hC) hd hbot

/-- **Exponential size for the canonical axioms of `Φ`.** If `max 3 |G| + 1 ≤ c·s/4`, every
refutation has at least `exp((c·s/4 − 1)²/(2n|G|))` distinct lines of width `> ⌈c·s/4⌉ − 1`. -/
theorem phi_size_lower_bound [Fintype G] [DecidableEq G] {W : Fin m → Fin 3 → Fin n}
    (hW : ∀ c, Function.Injective (W c)) {bit : G → Bool} (hbit : ∀ b, ∃ g, bit g = b)
    {j : Fin m} {y : Fin m → G} {β : Bool} {c : ℝ} {s : ℕ} (hc : 0 < c)
    (hexp : DegreeDesign.Expands W c s)
    (hcs : ((max 3 (Fintype.card G) : ℕ) : ℝ) + 1 ≤ c * s / 4) {l : List (Clause (Fin n × G))}
    (hd : Derivation (phiAx W bit j y β) l) (hbot : (∅ : Clause (Fin n × G)) ∈ l) :
    Real.exp ((c * s / 4 - 1) ^ 2 / (2 * (n * Fintype.card G))) ≤
      (fat (⌈c * s / 4⌉₊ - 1) l).card :=
  erased_size_exp hW hbit hc hexp (fun _ hC => imp_of_mem_phiAx hC)
    (fun _ hC => card_le_of_mem_phiAx hC) hcs hd hbot

end Erased

end BitResolution

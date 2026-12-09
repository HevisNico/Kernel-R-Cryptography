import CspGadget
import Statement
import SwitchFree

/-! # Forcing predicates make the gadget non-binding (Lemma T)

The curriculum `gadgetCurr K` of `CspGadget.lean` turns a CSP into lessons. A *switch*
(`SwitchFree.lean`) is a pair of disjoint packings with the same union; a curriculum of distinct
nonempty lessons is binding iff it has no switch (`M2.binding_iff_switchFree`).

This file shows that a one-variable flip of the CSP is a switch of the gadget, and that
3-forcing predicates always have such flips.

* `star K v a` : the packing `Var v (a v)` followed by `Con j a` for the constraints `j` through
  `v`.
* `bigU_star_flip` : the star of `a` and the star of `a` with `v` flipped cover the same ports.
* `gadget_switch` : if `a` and its flip at `v` both satisfy every constraint through `v`, and some
  constraint reads `v`, the two stars form a switch. `gadget_not_binding` : the gadget is then
  not binding.
* `threeForcing_flip` : a 3-forcing predicate on `k ≥ 4` inputs has, for every position `i`,
  every output `b` and every value `c`, an input with `x i = c` and output `b` whose output
  survives flipping position `i`.
* `forcing_not_binding` : for the CSP `P(x_{W j 0}, …, x_{W j 4}) = y j` of `Statement.lean`
  with `P` 3-forcing, any variable `v` whose constraints pairwise share only `v`
  (`Sunflower W v`) gives a switch, for every right-hand side `y`. A variable read by a single
  constraint qualifies (`sunflower_of_unique`).

Reading. The 3-forcing predicates are the ones of the affine lower bound (`Statement.lean`). Their
gadgets are not binding as soon as one variable is a sunflower centre (for instance a variable
read by a single constraint): rigidity, if it is wanted, must come from predicates without
one-variable flips (latin relations such as `xyz = b` over a group). The converse fails: the
abelian latin relations `x + y + z = b` over `ℤ₃` have no one-variable flip either and are solved by
Gaussian elimination (`last-gate/TOPDOWN.md`).
-/

set_option linter.unusedSectionVars false

namespace ForcingSwitch

open scoped List
open Finset M2 HardHalf CspGadget

section Gadget

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
variable (K : CSP V ι)

/-- The constraints that read `v`. -/
def through (v : V) : Finset ι := univ.filter fun j => v ∈ K.vars j

/-- The packing `Var v (a v)`, then `Con j a` for every constraint `j` through `v`. -/
noncomputable def star (v : V) (a : V → Bool) : List (Finset (Port K)) :=
  varL K v (a v) :: (through K v).toList.map fun j => conL K j a

variable {K}

theorem mem_star {v : V} {a : V → Bool} {L : Finset (Port K)} :
    L ∈ star K v a ↔ L = varL K v (a v) ∨ ∃ j, v ∈ K.vars j ∧ L = conL K j a := by
  simp only [star, through, List.mem_cons, List.mem_map, mem_toList, mem_filter, mem_univ,
    true_and]
  exact or_congr Iff.rfl
    ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩

/-- Every lesson of the gadget is nonempty: `X v ∈ Var v b`, `C j ∈ Con j a`. -/
theorem lesson_nonempty {L : Finset (Port K)} (hL : L ∈ lessons K) : L.Nonempty := by
  rcases mem_lessons.1 hL with ⟨v, b, rfl⟩ | ⟨j, a, -, rfl⟩
  · exact ⟨X K v, by simp⟩
  · exact ⟨Cp K j, by simp⟩

theorem star_subset_lessons {v : V} {a : V → Bool} (ha : ∀ j, v ∈ K.vars j → K.con j a = true)
    {L : Finset (Port K)} (hL : L ∈ star K v a) : L ∈ lessons K := by
  rcases mem_star.1 hL with rfl | ⟨j, hj, rfl⟩
  · exact mem_lessons.2 (Or.inl ⟨v, a v, rfl⟩)
  · exact mem_lessons.2 (Or.inr ⟨j, a, ha j hj, rfl⟩)

theorem star_pairwise (v : V) (a : V → Bool) : (star K v a).Pairwise Disjoint := by
  refine List.pairwise_cons.2 ⟨fun L hL => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hL
    exact disjoint_varL_conL v j a
  · exact List.pairwise_map.2
      ((nodup_toList _).pairwise_of_forall_ne fun i _ j _ hij => disjoint_conL_conL hij a a)

theorem star_nodup (v : V) (a : V → Bool) : (star K v a).Nodup := by
  have hne : ∀ L ∈ star K v a, L.Nonempty := fun L hL => by
    rcases mem_star.1 hL with rfl | ⟨j, -, rfl⟩
    · exact ⟨X K v, by simp⟩
    · exact ⟨Cp K j, by simp⟩
  refine (star_pairwise v a).imp_of_mem fun {L L'} hL _ hd h => ?_
  subst h
  obtain ⟨p, hp⟩ := hne L hL
  exact Finset.disjoint_left.1 hd hp hp

theorem mem_bigU_star {v : V} {a : V → Bool} {p : Port K} :
    p ∈ bigU (star K v a) ↔ p ∈ varL K v (a v) ∨ ∃ j, v ∈ K.vars j ∧ p ∈ conL K j a := by
  rw [mem_bigU]
  constructor
  · rintro ⟨L, hL, hp⟩
    rcases mem_star.1 hL with rfl | ⟨j, hj, rfl⟩
    · exact Or.inl hp
    · exact Or.inr ⟨j, hj, hp⟩
  · rintro (hp | ⟨j, hj, hp⟩)
    · exact ⟨_, mem_star.2 (Or.inl rfl), hp⟩
    · exact ⟨_, mem_star.2 (Or.inr ⟨j, hj, rfl⟩), hp⟩

/-- **Flipping one variable keeps the union.** The ports `q j v b` move between `Var v` and the
`Con j`, every other port stays where it is. -/
theorem bigU_star_flip (v : V) (z : V → Bool) :
    bigU (star K v (Function.update z v (!z v))) = bigU (star K v z) := by
  ext p
  rw [mem_bigU_star, mem_bigU_star, Function.update_self]
  rcases p with u | i | ⟨i, x, c⟩
  · simp
  · simp
  · simp only [inq_mem_varL, inq_mem_conL]
    by_cases hx : x.1 = v
    · have hv : v ∈ K.vars i := hx ▸ x.2
      rw [hx, Function.update_self, Bool.not_not]
      constructor
      · rintro (⟨-, hc⟩ | ⟨j, -, rfl, hc⟩)
        · exact Or.inr ⟨i, hv, rfl, hc⟩
        · exact Or.inl ⟨rfl, hc⟩
      · rintro (⟨-, hc⟩ | ⟨j, -, rfl, hc⟩)
        · exact Or.inr ⟨i, hv, rfl, hc⟩
        · exact Or.inl ⟨rfl, hc⟩
    · rw [Function.update_of_ne hx]
      simp only [hx, false_and, false_or]

/-- The two stars share no lesson, as soon as some constraint reads `v`. -/
theorem star_disjoint {v : V} {j₀ : ι} (hj₀ : v ∈ K.vars j₀) (z : V → Bool) :
    (star K v z).Disjoint (star K v (Function.update z v (!z v))) := by
  intro L h1 h2
  rw [mem_star, Function.update_self] at h2
  rcases mem_star.1 h1 with rfl | ⟨j, hj, rfl⟩
  · rcases h2 with h | ⟨i, -, h⟩
    · have hq : Q K j₀ ⟨v, hj₀⟩ (z v) ∈ varL K v (z v) := by simp
      rw [h] at hq
      cases hz : z v <;> simp [hz] at hq
    · exact varL_ne_conL _ _ _ _ h
  · rcases h2 with h | ⟨i, -, h⟩
    · exact varL_ne_conL _ _ _ _ h.symm
    · have hji : j = i := by
        have hc : Cp K j ∈ conL K j z := by simp
        rw [h] at hc
        simpa using hc
      subst hji
      have hq : Q K j ⟨v, hj⟩ (!z v) ∈ conL K j z := by simp
      rw [h] at hq
      cases hz : z v <;> simp [hz] at hq

/-- **One-variable flips are switches.** If `z` and `z` with `v` flipped both satisfy every
constraint through `v`, and some constraint reads `v`, then the two stars are a switch of the
gadget. -/
theorem gadget_switch {v : V} {j₀ : ι} (hj₀ : v ∈ K.vars j₀) {z : V → Bool}
    (hz : ∀ j, v ∈ K.vars j → K.con j z = true)
    (hz' : ∀ j, v ∈ K.vars j → K.con j (Function.update z v (!z v)) = true) :
    Switch (gadgetCurr K) (star K v z) (star K v (Function.update z v (!z v))) := by
  refine ⟨?_, List.cons_ne_nil _ _, star_pairwise v z, star_pairwise v _,
    (bigU_star_flip v z).symm⟩
  refine ((star_nodup v z).append (star_nodup v _) (star_disjoint hj₀ z)).subperm fun L hL => ?_
  rw [gadgetCurr, mem_toList]
  rcases List.mem_append.1 hL with h | h
  · exact star_subset_lessons hz h
  · exact star_subset_lessons hz' h

/-- **Lemma T.** Under the hypotheses of `gadget_switch`, the gadget is not binding. -/
theorem gadget_not_binding {v : V} {j₀ : ι} (hj₀ : v ∈ K.vars j₀) {z : V → Bool}
    (hz : ∀ j, v ∈ K.vars j → K.con j z = true)
    (hz' : ∀ j, v ∈ K.vars j → K.con j (Function.update z v (!z v)) = true) :
    ¬ Binding (gadgetCurr K) := by
  have hne : ∀ L ∈ gadgetCurr K, L.Nonempty := fun L hL => lesson_nonempty (mem_toList.1 hL)
  rw [binding_iff_switchFree hne (gadgetCurr_nodup K)]
  exact fun h => h _ _ (gadget_switch hj₀ hz hz')

end Gadget

/-! ## 3-forcing predicates have one-variable flips -/

/-- A 3-forcing predicate on `k ≥ 4` inputs: for every position `i`, every output `b` and every
value `c`, some input with `x i = c` gives `b`, and still gives `b` once position `i` is flipped.
(Force `b` with three positions other than `i`.) -/
theorem threeForcing_flip {k : ℕ} {P : (Fin k → Bool) → Bool} (hk : 4 ≤ k)
    (hP : Statement.ThreeForcing P) (i : Fin k) (b c : Bool) :
    ∃ x : Fin k → Bool, x i = c ∧ P x = b ∧ P (Function.update x i (!c)) = b := by
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (s := univ.erase i) (n := 3) (by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega)
  obtain ⟨z, hz⟩ := hP A hcard b
  have hiA : i ∉ A := fun h => (mem_erase.1 (hA h)).1 rfl
  have agree : ∀ d : Bool, ∀ a ∈ A, Function.update z i d a = z a := fun d a ha =>
    Function.update_of_ne (ne_of_mem_of_not_mem ha hiA) _ _
  refine ⟨Function.update z i c, by simp, hz _ (agree c), ?_⟩
  rw [Function.update_idem]
  exact hz _ (agree (!c))

/-! ## The CSP of `Statement.lean` -/

section Forcing

variable {n m : ℕ}

/-- The CSP `P(x_{W j 0}, …, x_{W j 4}) = y j`, as a `HardHalf.CSP`. -/
abbrev forcingCSP (P : (Fin 5 → Bool) → Bool) (W : Statement.Wiring 5 n m) (y : Fin m → Bool) :
    CSP (Fin n) (Fin m) :=
  goldCSP (fun _ => P) (fun j k => W j k) y

/-- Two constraints through `v` that share another variable are equal. -/
def Sunflower (W : Statement.Wiring 5 n m) (v : Fin n) : Prop :=
  ∀ (j j' : Fin m) (k k' l l' : Fin 5), W j k = v → W j' k' = v → W j l = W j' l' →
    W j l ≠ v → j = j'

/-- A variable read by a single constraint is the centre of a sunflower. -/
theorem sunflower_of_unique {W : Statement.Wiring 5 n m} {v : Fin n}
    (h : ∀ (j j' : Fin m) (k k' : Fin 5), W j k = v → W j' k' = v → j = j') : Sunflower W v :=
  fun j j' k k' _ _ hk hk' _ _ => h j j' k k' hk hk'

theorem mem_vars_forcingCSP {P : (Fin 5 → Bool) → Bool} {W : Statement.Wiring 5 n m}
    {y : Fin m → Bool} {v : Fin n} {j : Fin m} :
    v ∈ (forcingCSP P W y).vars j ↔ ∃ i, W j i = v := by
  simp [goldCSP]

/-- **Lemma T for 3-forcing CSPs.** If `P` is 3-forcing and `v` is read by some constraint and is
the centre of a sunflower, the gadget of `P(x_{W j 0}, …, x_{W j 4}) = y j` is not binding, for
every right-hand side `y`. -/
theorem forcing_not_binding {P : (Fin 5 → Bool) → Bool} (hP : Statement.ThreeForcing P)
    {W : Statement.Wiring 5 n m} {v : Fin n} (hv : Sunflower W v) {j₀ : Fin m} {k₀ : Fin 5}
    (h₀ : W j₀ k₀ = v) (y : Fin m → Bool) : ¬ Binding (gadgetCurr (forcingCSP P W y)) := by
  -- the position of `v` in each constraint through it
  have hpos' : ∀ j, ∃ p : Fin 5, ∀ i, W j i = v → p = i := by
    intro j
    by_cases h : ∃ i, W j i = v
    · obtain ⟨i₀, hi₀⟩ := h
      exact ⟨i₀, fun i hi => (W j).injective (hi₀.trans hi.symm)⟩
    · exact ⟨0, fun i hi => (h ⟨i, hi⟩).elim⟩
  choose pos hpos using hpos'
  -- a local assignment for each constraint, surviving the flip of `v`
  choose x hx using fun (j : Fin m) (i : Fin 5) =>
    threeForcing_flip (by norm_num) hP i (y j) false
  obtain ⟨a, ha⟩ : ∃ a : Fin m → Fin 5 → Bool, ∀ j i, W j i = v →
      a j i = false ∧ P (a j) = y j ∧ P (Function.update (a j) i true) = y j :=
    ⟨fun j => x j (pos j), fun j i hi => by simp only [hpos j i hi]; exact hx j i⟩
  -- glue the local assignments along the petals
  have hz' : ∀ u, ∃ b : Bool, (u = v → b = false) ∧
      ∀ j i k, W j i = v → W j k = u → u ≠ v → b = a j k := by
    intro u
    by_cases huv : u = v
    · exact ⟨false, fun _ => rfl, fun _ _ _ _ _ h => (h huv).elim⟩
    by_cases h : ∃ j i k, W j i = v ∧ W j k = u
    · obtain ⟨j, i, k, hi, hk⟩ := h
      refine ⟨a j k, fun h => (huv h).elim, fun j' i' k' hi' hk' _ => ?_⟩
      have hj : j = j' := hv j j' i i' k k' hi hi' (hk.trans hk'.symm) (by rw [hk]; exact huv)
      subst hj
      rw [(W j).injective (hk.trans hk'.symm)]
    · exact ⟨false, fun _ => rfl, fun j i k hi hk _ => (h ⟨j, i, k, hi, hk⟩).elim⟩
  choose z hz using hz'
  have hzv : z v = false := (hz v).1 rfl
  have hzk : ∀ j i k, W j i = v → W j k ≠ v → z (W j k) = a j k :=
    fun j i k hi hk => (hz _).2 j i k hi rfl hk
  -- the local views of `z` and of its flip
  have view : ∀ j i, W j i = v → (fun k => z (W j k)) = a j := by
    intro j i hi
    funext k
    by_cases hk : W j k = v
    · have hki : k = i := (W j).injective (hk.trans hi.symm)
      subst hki
      rw [hk, hzv, (ha j k hi).1]
    · exact hzk j i k hi hk
  have view' : ∀ j i, W j i = v →
      (fun k => Function.update z v true (W j k)) = Function.update (a j) i true := by
    intro j i hi
    funext k
    by_cases hki : k = i
    · subst hki
      rw [hi, Function.update_self, Function.update_self]
    · have hk : W j k ≠ v := fun h => hki ((W j).injective (h.trans hi.symm))
      rw [Function.update_of_ne hk, Function.update_of_ne hki, hzk j i k hi hk]
  have hflip : Function.update z v (!z v) = Function.update z v true := by rw [hzv]; rfl
  refine gadget_not_binding (K := forcingCSP P W y) (mem_vars_forcingCSP.2 ⟨k₀, h₀⟩)
    (z := z) (fun j hj => ?_) (fun j hj => ?_)
  · obtain ⟨i, hi⟩ := mem_vars_forcingCSP.1 hj
    show decide (P (fun k => z (W j k)) = y j) = true
    rw [view j i hi, (ha j i hi).2.1]
    simp
  · obtain ⟨i, hi⟩ := mem_vars_forcingCSP.1 hj
    rw [hflip]
    show decide (P (fun k => Function.update z v true (W j k)) = y j) = true
    rw [view' j i hi, (ha j i hi).2.2]
    simp

end Forcing

end ForcingSwitch

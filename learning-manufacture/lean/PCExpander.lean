import PCReduce

/-! # The Mikša–Nordström criterion (Thm 3.8, with `E = ∅`, `ξ = 0`) for PC degree

A `Frame` is a family of constraints `con j` (`j : ι`) over Boolean variables `σ`, each depending
only on `vars j`, together with a family of variable clusters `vset c` (`c : κ`).

* `Resp j c`: some assignment to `vset c` alone satisfies constraint `j`.
* `bd T` (respectful boundary): clusters `c` such that `Resp j c` for some `j ∈ T` and `vset c`
  meets no other `vars j'`, `j' ∈ T`.
* `nb X`: clusters meeting the variable set `X`; `Sup s X`: the union of all `T` with `|T| ≤ s`
  and `bd T ⊆ nb X` (MN Def. 3.17).
* `Rop s`: `t ↦ NF_{I(Sup s t)}(t)`, extended linearly (MN Def. 3.20).

**`mn_no_refutation`.** If `δ|T| ≤ |bd T|` for all `|T| ≤ s` (`δ > 0`, `s ≥ 2`),
`2|nb X| ≤ δs` for all `|X| ≤ D` and `2|nb (vars j)| ≤ δs` for all `j`, then no set of axioms,
each of which vanishes on the solutions of one constraint and only uses its variables, has a
PC refutation of degree `≤ D` (over any field). With overlap `d` this is MN Thm 3.8:
degree `> δs/(2d)`.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {F : Type*} [Field F]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Constraints with variable sets, and variable clusters. -/
structure Frame (σ ι κ : Type*) where
  con : ι → (σ → Bool) → Prop
  vars : ι → Finset σ
  local_ : ∀ j α β, (∀ v ∈ vars j, α v = β v) → con j α → con j β
  vset : κ → Finset σ

namespace Frame

variable (G : Frame σ ι κ)

/-- Some assignment to the cluster `c` alone satisfies constraint `j`. -/
def Resp (j : ι) (c : κ) : Prop := ∃ ρ : σ → Bool, ∀ α, (∀ v ∈ G.vset c, α v = ρ v) → G.con j α

open Classical in
/-- The respectful boundary of a set of constraints. -/
noncomputable def bd (T : Finset ι) : Finset κ :=
  univ.filter fun c => ∃ j ∈ T, G.Resp j c ∧ ∀ j' ∈ T, j' ≠ j → Disjoint (G.vset c) (G.vars j')

open Classical in
/-- The clusters meeting a set of variables. -/
noncomputable def nb (X : Finset σ) : Finset κ := univ.filter fun c => ¬ Disjoint (G.vset c) X

/-- `T` is `(s, X)`-contained. -/
def Contained (s : ℕ) (X : Finset σ) (T : Finset ι) : Prop := T.card ≤ s ∧ G.bd T ⊆ G.nb X

open Classical in
/-- The `s`-support of a set of variables. -/
noncomputable def Sup (s : ℕ) (X : Finset σ) : Finset ι :=
  (univ.filter (G.Contained s X)).biUnion id

/-- The variables of a set of constraints. -/
def varsOf (T : Finset ι) : Finset σ := T.biUnion G.vars

/-- The solutions of a set of constraints. -/
def Sol (T : Finset ι) : Set (σ → Bool) := {α | ∀ j ∈ T, G.con j α}

theorem mem_bd {T : Finset ι} {c : κ} : c ∈ G.bd T ↔
    ∃ j ∈ T, G.Resp j c ∧ ∀ j' ∈ T, j' ≠ j → Disjoint (G.vset c) (G.vars j') := by
  classical
  simp [bd]

theorem mem_nb {X : Finset σ} {c : κ} : c ∈ G.nb X ↔ ¬ Disjoint (G.vset c) X := by
  classical
  simp [nb]

theorem nb_mono {X Y : Finset σ} (h : X ⊆ Y) : G.nb X ⊆ G.nb Y := by
  intro c hc
  rw [mem_nb] at hc ⊢
  exact fun hd => hc (hd.mono_right h)

theorem bd_empty : G.bd ∅ = ∅ := by
  ext c; simp [mem_bd]

theorem bd_union {A B : Finset ι} {c : κ} (hc : c ∈ G.bd (A ∪ B)) : c ∈ G.bd A ∨ c ∈ G.bd B := by
  obtain ⟨j, hj, hr, hd⟩ := G.mem_bd.1 hc
  rcases mem_union.1 hj with h | h
  · exact Or.inl (G.mem_bd.2 ⟨j, h, hr, fun j' hj' hne => hd j' (mem_union_left _ hj') hne⟩)
  · exact Or.inr (G.mem_bd.2 ⟨j, h, hr, fun j' hj' hne => hd j' (mem_union_right _ hj') hne⟩)

theorem mem_Sup {s : ℕ} {X : Finset σ} {j : ι} :
    j ∈ G.Sup s X ↔ ∃ T, G.Contained s X T ∧ j ∈ T := by
  classical
  simp [Sup]

theorem subset_Sup {s : ℕ} {X : Finset σ} {T : Finset ι} (h : G.Contained s X T) :
    T ⊆ G.Sup s X := fun _ hj => G.mem_Sup.2 ⟨T, h, hj⟩

theorem Sup_mono {s : ℕ} {X Y : Finset σ} (h : X ⊆ Y) : G.Sup s X ⊆ G.Sup s Y := by
  intro j hj
  obtain ⟨T, ⟨h1, h2⟩, hj⟩ := G.mem_Sup.1 hj
  exact G.mem_Sup.2 ⟨T, ⟨h1, h2.trans (G.nb_mono h)⟩, hj⟩

theorem sol_anti {T T' : Finset ι} (h : T ⊆ T') : G.Sol T' ⊆ G.Sol T :=
  fun _ hα j hj => hα j (h hj)

theorem sol_override {T : Finset ι} {Z : Finset σ} (hZ : ∀ j ∈ T, Disjoint Z (G.vars j))
    (ρ : σ → Bool) {α : σ → Bool} (hα : α ∈ G.Sol T) : override Z ρ α ∈ G.Sol T := by
  intro j hj
  refine G.local_ j α _ (fun v hv => ?_) (hα j hj)
  have : v ∉ Z := fun hz => disjoint_left.1 (hZ j hj) hz hv
  simp [override, this]

/-! ### Expansion consequences (MN Lemmas 3.21, 3.22, 3.28) -/

section Expansion

variable {δ : ℝ} {s : ℕ}

theorem small_of_contained (hδ : 0 < δ)
    (hexp : ∀ T : Finset ι, T.card ≤ s → δ * T.card ≤ (G.bd T).card)
    {X : Finset σ} (hX : 2 * ((G.nb X).card : ℝ) ≤ δ * s) {T : Finset ι}
    (hT : G.Contained s X T) : 2 * T.card ≤ s := by
  have h1 := hexp T hT.1
  have h2 : ((G.bd T).card : ℝ) ≤ (G.nb X).card := by exact_mod_cast card_le_card hT.2
  have : δ * (2 * T.card) ≤ δ * s := by nlinarith
  have := le_of_mul_le_mul_left this hδ
  exact_mod_cast this

/-- **MN Lemma 3.22.** -/
theorem Sup_contained (hδ : 0 < δ)
    (hexp : ∀ T : Finset ι, T.card ≤ s → δ * T.card ≤ (G.bd T).card)
    {X : Finset σ} (hX : 2 * ((G.nb X).card : ℝ) ≤ δ * s) :
    G.Contained s X (G.Sup s X) ∧ 2 * (G.Sup s X).card ≤ s := by
  classical
  suffices h : ∀ 𝒜 : Finset (Finset ι), (∀ T ∈ 𝒜, G.Contained s X T) →
      G.Contained s X (𝒜.biUnion id) by
    have hc := h (univ.filter (G.Contained s X)) (fun T hT => (mem_filter.1 hT).2)
    have hS : G.Sup s X = (univ.filter (G.Contained s X)).biUnion id := by
      simp only [Sup]
    rw [hS]
    exact ⟨hc, G.small_of_contained hδ hexp hX hc⟩
  intro 𝒜
  induction 𝒜 using Finset.induction_on with
  | empty => intro _; simp [Contained, bd_empty]
  | insert A 𝒜 _ ih =>
    intro hall
    have hA := hall A (mem_insert_self _ _)
    have hB := ih fun T hT => hall T (mem_insert_of_mem hT)
    rw [biUnion_insert]
    have sA := G.small_of_contained hδ hexp hX hA
    have sB := G.small_of_contained hδ hexp hX hB
    refine ⟨?_, fun c hc => ?_⟩
    · have := card_union_le A (𝒜.biUnion id)
      simp only [id] at this sA sB ⊢
      omega
    · rcases G.bd_union hc with h | h
      · exact hA.2 h
      · exact hB.2 h

/-- **Local satisfiability from expansion (MN Lemma 3.28, `E = ∅`).** -/
theorem locally_sat (hδ : 0 < δ)
    (hexp : ∀ T : Finset ι, T.card ≤ s → δ * T.card ≤ (G.bd T).card) :
    ∀ T : Finset ι, T.card ≤ s → ∃ α, α ∈ G.Sol T := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => false, fun j hj => absurd hj (notMem_empty j)⟩
    have hpos : (0 : ℝ) < (G.bd T).card := by
      have := hexp T hT
      have : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
      nlinarith
    obtain ⟨c, hc⟩ := card_pos.1 (by exact_mod_cast hpos)
    obtain ⟨j, hj, ⟨ρ, hρ⟩, hd⟩ := G.mem_bd.1 hc
    obtain ⟨α, hα⟩ := ih (T.erase j) (erase_ssubset hj) ((card_erase_le).trans hT)
    refine ⟨override (G.vset c) ρ α, fun j' hj' => ?_⟩
    by_cases hjj : j' = j
    · subst hjj
      exact hρ _ fun v hv => by simp [override, hv]
    · exact G.sol_override (T := T.erase j) (fun j'' hj'' => hd j'' (mem_of_mem_erase hj'')
        (ne_of_mem_erase hj'')) ρ hα j' (mem_erase.2 ⟨hjj, hj'⟩)

end Expansion

/-! ### Reduction modulo the ideals of constraint sets -/

/-- The vanishing ideal of the solutions of `T`. -/
abbrev Id (F : Type*) [Field F] (T : Finset ι) : Submodule F (Pol σ F) := Van F (G.Sol T)

theorem Id_mono {T T' : Finset ι} (h : T ⊆ T') : G.Id F T ≤ G.Id F T' :=
  Van_anti (G.sol_anti h)

theorem restrict_mem_Id {T : Finset ι} {Z : Finset σ} (hZ : ∀ j ∈ T, Disjoint Z (G.vars j))
    (ρ : σ → Bool) {q : Pol σ F} (hq : q ∈ G.Id F T) : restrict Z ρ q ∈ G.Id F T := by
  intro β hβ
  rw [ev_restrict]
  exact hq _ (G.sol_override hZ ρ hβ)

theorem restrict_sub (Z : Finset σ) (ρ : σ → Bool) (f g : Pol σ F) :
    restrict Z ρ (f - g) = restrict Z ρ f - restrict Z ρ g := by
  ext u
  simp only [restrict, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

/-- **MN Lemma 3.24.** The normal form of a monomial `t` modulo `I(U)` only uses variables of
`U` and `t`. -/
theorem nf_vars (U : Finset ι) (t : Finset σ) {u : Finset σ}
    (hu : NF (G.Id F U) (mono F t) u ≠ 0) : u ⊆ G.varsOf U ∪ t := by
  set Z := (G.varsOf U ∪ t)ᶜ
  set g := NF (G.Id F U) (mono F t)
  have hZ : ∀ j ∈ U, Disjoint Z (G.vars j) := fun j hj => disjoint_left.2 fun v hvZ hv => by
    simp only [Z, mem_compl, mem_union, not_or] at hvZ
    exact hvZ.1 (mem_biUnion.2 ⟨j, hj, hv⟩)
  have h0 := nf_sub_mem (G.Id F U) (mono F t)
  have h1 := G.restrict_mem_Id hZ (fun _ => false) h0
  have ht : restrict Z (fun _ => false) (mono F t) = mono F t := by
    ext w
    rw [restrict_false]
    split_ifs with hd
    · rfl
    · have : w ≠ t := by
        rintro rfl
        exact hd (disjoint_left.2 fun v hv hvZ => by simp [Z, hv] at hvZ)
      simp [mono, this]
  rw [restrict_sub, ht] at h1
  have h2 : g - restrict Z (fun _ => false) g ∈ G.Id F U := by
    have := (G.Id F U).sub_mem h1 h0
    convert this using 1; abel
  have hz := eq_zero_of_irred h2 fun w hw => by
    apply nf_irred (G.Id F U) (mono F t)
    intro hg; apply hw
    simp only [Pi.sub_apply, restrict_false]
    split_ifs <;> simp [g, hg]
  have hd : Disjoint u Z := by
    by_contra hd
    have := congrFun hz u
    simp only [Pi.sub_apply, restrict_false, hd, ite_false, sub_zero, Pi.zero_apply] at this
    exact hu this
  intro v hv
  by_contra hv'
  exact disjoint_left.1 hd hv (by simpa [Z] using hv')

/-- **MN Lemma 3.23.** Constraints outside the support can be peeled off without changing
which (relevant) monomials are reducible. -/
theorem reducible_peel {s : ℕ} {X : Finset σ} (hW : G.Contained s X (G.Sup s X))
    {t' : Finset σ} (ht' : t' ⊆ G.varsOf (G.Sup s X) ∪ X) :
    ∀ U : Finset ι, G.Sup s X ⊆ U → U.card ≤ s →
      ¬ Irred (G.Id F U) t' → ¬ Irred (G.Id F (G.Sup s X)) t' := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hWU hU hred
    by_cases hsub : U ⊆ G.Sup s X
    · rwa [subset_antisymm hsub hWU] at hred
    -- `U` is not contained, so it has a boundary cluster outside `nb X`
    have hnc : ¬ G.Contained s X U := fun h => hsub (G.subset_Sup h)
    have : ¬ G.bd U ⊆ G.nb X := fun h => hnc ⟨hU, h⟩
    obtain ⟨c, hcU, hcX⟩ := not_subset.1 this
    rw [mem_nb, not_not] at hcX
    obtain ⟨j, hjU, ⟨ρ, hρ⟩, hd⟩ := G.mem_bd.1 hcU
    have hjW : j ∉ G.Sup s X := by
      intro hjW
      exact (G.mem_nb.1 (hW.2 (G.mem_bd.2 ⟨j, hjW, ⟨ρ, hρ⟩,
        fun j' hj' hne => hd j' (hWU hj') hne⟩))) hcX
    have hdW : Disjoint (G.vset c) (G.varsOf (G.Sup s X)) := by
      refine disjoint_left.2 fun v hvc hv => ?_
      obtain ⟨j', hj', hv'⟩ := mem_biUnion.1 hv
      exact disjoint_left.1 (hd j' (hWU hj') (fun h => hjW (h ▸ hj'))) hvc hv'
    have hdt : Disjoint t' (G.vset c) := by
      refine disjoint_left.2 fun v hv hvc => ?_
      rcases mem_union.1 (ht' hv) with h | h
      · exact disjoint_left.1 hdW hvc h
      · exact disjoint_left.1 hcX hvc h
    -- restrict a witness of reducibility by `ρ` on `vset c`
    simp only [Irred, not_not] at hred
    obtain ⟨q, hq, hlead⟩ := hred
    have hq' : restrict (G.vset c) ρ q ∈ G.Id F (U.erase j) := by
      intro β hβ
      rw [ev_restrict]
      apply hq
      intro j' hj'
      by_cases hjj : j' = j
      · subst hjj
        exact hρ _ fun v hv => by simp [override, hv]
      · exact G.sol_override (T := U.erase j) (fun j'' hj'' => hd j'' (mem_of_mem_erase hj'')
          (ne_of_mem_erase hj'')) ρ hβ j' (mem_erase.2 ⟨hjj, hj'⟩)
    have hred' : ¬ Irred (G.Id F (U.erase j)) t' := fun h =>
      h ⟨_, hq', restrict_lead ρ hlead hdt⟩
    exact ih (U.erase j) (erase_ssubset hjU)
      (fun i hi => mem_erase.2 ⟨fun h => hjW (h ▸ hi), hWU hi⟩)
      ((card_erase_le).trans hU) hred'

/-! ### The operator `R` -/

/-- **The MN reduction operator** `t ↦ NF_{I(Sup s t)}(t)`, extended linearly. -/
noncomputable def Rop (F : Type*) [Field F] (s : ℕ) : Pol σ F →ₗ[F] Pol σ F where
  toFun g := ∑ t, g t • NF (G.Id F (G.Sup s t)) (mono F t)
  map_add' f g := by simp [add_smul, sum_add_distrib]
  map_smul' c f := by simp [smul_sum, smul_smul]

theorem Rop_mono (s : ℕ) (t : Finset σ) :
    G.Rop F s (mono F t) = NF (G.Id F (G.Sup s t)) (mono F t) := by
  simp only [Rop, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_eq_single t]
  · simp [mono]
  · intro u _ hu; simp [mono, hu]
  · simp

section Main

variable {δ : ℝ} {s : ℕ} (hδ : 0 < δ)
  (hexp : ∀ T : Finset ι, T.card ≤ s → δ * T.card ≤ (G.bd T).card)
include hδ hexp

/-- **MN Lemma 3.25.** -/
theorem nf_Sup_eq {t : Finset σ} (ht : 2 * ((G.nb t).card : ℝ) ≤ δ * s) {U : Finset ι}
    (hU : G.Sup s t ⊆ U) (hUs : U.card ≤ s) :
    NF (G.Id F U) (mono F t) = NF (G.Id F (G.Sup s t)) (mono F t) := by
  have hW := (G.Sup_contained hδ hexp ht).1
  refine nf_eq_of ?_ fun u hu => ?_
  · exact G.Id_mono hU (nf_sub_mem _ _)
  · have h1 := nf_irred _ _ hu
    have h2 := G.nf_vars (G.Sup s t) t hu
    intro hred
    exact G.reducible_peel hW h2 U hU hUs (fun h => h hred) h1

/-- `R` agrees with reduction modulo any small enough ideal containing the supports. -/
theorem Rop_eq_nf {h : Pol σ F} {U : Finset ι} (hUs : U.card ≤ s)
    (hh : ∀ u, h u ≠ 0 → 2 * ((G.nb u).card : ℝ) ≤ δ * s ∧ G.Sup s u ⊆ U) :
    G.Rop F s h = NF (G.Id F U) h := by
  conv_rhs => rw [pol_eq_sum h]
  rw [← NFL_apply, map_sum]
  simp only [Rop, LinearMap.coe_mk, AddHom.coe_mk, map_smul, NFL_apply]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : h u = 0
  · simp [hu]
  · rw [G.nf_Sup_eq hδ hexp (hh u hu).1 (hh u hu).2 hUs]

/-- **MN Lemma 3.27** (the support inclusion). -/
theorem Sup_insert_subset {t u : Finset σ} (x : σ)
    (ht : 2 * ((G.nb (insert x t)).card : ℝ) ≤ δ * s)
    (hu' : 2 * ((G.nb (insert x u)).card : ℝ) ≤ δ * s)
    (hu : NF (G.Id F (G.Sup s t)) (mono F t) u ≠ 0) :
    G.Sup s (insert x u) ⊆ G.Sup s (insert x t) := by
  obtain ⟨hA, sA⟩ := G.Sup_contained hδ hexp hu'
  obtain ⟨hB, sB⟩ := G.Sup_contained hδ hexp ht
  set A := G.Sup s (insert x u)
  set B := G.Sup s (insert x t)
  have hvars := G.nf_vars (G.Sup s t) t hu
  have htB : G.Sup s t ⊆ B := G.Sup_mono (subset_insert x t)
  have hAB : G.Contained s (insert x t) (A ∪ B) := by
    refine ⟨by have := card_union_le A B; omega, fun c hc => ?_⟩
    obtain ⟨j, hj, hr, hd⟩ := G.mem_bd.1 hc
    by_cases hjB : j ∈ B
    · exact hB.2 (G.mem_bd.2 ⟨j, hjB, hr, fun j' hj' hne => hd j' (mem_union_right _ hj') hne⟩)
    have hjA : j ∈ A := (mem_union.1 hj).resolve_right hjB
    have hcA := G.mem_nb.1 (hA.2 (G.mem_bd.2 ⟨j, hjA, hr,
      fun j' hj' hne => hd j' (mem_union_left _ hj') hne⟩))
    rw [G.mem_nb]
    obtain ⟨v, hvc, hvx⟩ := not_disjoint_iff.1 hcA
    refine not_disjoint_iff.2 ⟨v, hvc, ?_⟩
    rcases mem_insert.1 hvx with rfl | hvu
    · exact mem_insert_self _ _
    rcases mem_union.1 (hvars hvu) with hvS | hvt
    · exfalso
      obtain ⟨j', hj', hv'⟩ := mem_biUnion.1 hvS
      exact disjoint_left.1 (hd j' (mem_union_right _ (htB hj')) (fun h => hjB (h ▸ htB hj')))
        hvc hv'
    · exact mem_insert_of_mem hvt
  exact subset_union_left.trans (G.subset_Sup hAB)

end Main

/-- **The Mikša–Nordström criterion (MN Thm 3.8 with `E = ∅`, `ξ = 0`).** -/
theorem mn_no_refutation {δ : ℝ} {s D : ℕ} (hδ : 0 < δ) (hs : 2 ≤ s)
    (hexp : ∀ T : Finset ι, T.card ≤ s → δ * T.card ≤ (G.bd T).card)
    (hD : ∀ X : Finset σ, X.card ≤ D → 2 * ((G.nb X).card : ℝ) ≤ δ * s)
    (hvars : ∀ j, 2 * ((G.nb (G.vars j)).card : ℝ) ≤ δ * s)
    {Ax : Set (MvPolynomial σ F)}
    (hAx : ∀ f ∈ Ax, ∃ j, f.vars ⊆ G.vars j ∧
      ∀ α, G.con j α → MvPolynomial.eval (fun v => bval F (α v)) f = 0) :
    ¬ PCRefutes Ax D := by
  refine no_refutation_of_R (G.Rop F s) ?_ ?_ ?_
  · -- `R 1 ≠ 0`
    rw [Rop_mono, Ne, nf_eq_zero_iff]
    intro hmem
    have h0 : 2 * ((G.nb ∅).card : ℝ) ≤ δ * s := hD ∅ (by simp)
    obtain ⟨-, hS⟩ := G.Sup_contained hδ hexp h0
    obtain ⟨α, hα⟩ := G.locally_sat hδ hexp _ (by omega : (G.Sup s ∅).card ≤ s)
    have := hmem α hα
    rw [ev_mono_empty] at this
    exact one_ne_zero this
  · -- `R` kills the axioms
    intro f hf _
    obtain ⟨j, hfv, hfz⟩ := hAx f hf
    have hW := G.Sup_contained hδ hexp (hvars j)
    have hUs : (insert j (G.Sup s (G.vars j))).card ≤ s := by
      have := card_insert_le j (G.Sup s (G.vars j)); omega
    rw [G.Rop_eq_nf hδ hexp hUs fun u hu => ?_, nf_eq_zero_iff]
    · intro α hα
      rw [ev_ML]
      exact hfz α (hα j (mem_insert_self _ _))
    · have hsub : u ⊆ G.vars j := (ML_support_vars hu).trans hfv
      have : ((G.nb u).card : ℝ) ≤ (G.nb (G.vars j)).card := by
        exact_mod_cast card_le_card (G.nb_mono hsub)
      refine ⟨by linarith [hvars j], ?_⟩
      exact (G.Sup_mono hsub).trans (subset_insert _ _)
  · -- `R (x t) = R (x R(t))`
    intro t ht x
    have hxt : 2 * ((G.nb (insert x t)).card : ℝ) ≤ δ * s :=
      hD _ ((card_insert_le x t).trans (by omega))
    obtain ⟨-, sB⟩ := G.Sup_contained hδ hexp hxt
    have hBs : (G.Sup s (insert x t)).card ≤ s := by omega
    set B := G.Sup s (insert x t)
    set g := NF (G.Id F (G.Sup s t)) (mono F t)
    have e1 : G.Rop F s (mulVar x (mono F t)) = NF (G.Id F B) (mulVar x (mono F t)) := by
      refine G.Rop_eq_nf hδ hexp hBs fun u hu => ?_
      rw [mulVar_mono] at hu
      have : u = insert x t := by by_contra h; simp [mono, h] at hu
      subst this
      exact ⟨hxt, subset_rfl⟩
    have e2 : G.Rop F s (mulVar x g) = NF (G.Id F B) (mulVar x g) := by
      refine G.Rop_eq_nf hδ hexp hBs fun w hw => ?_
      -- `w = insert x u` for a monomial `u` of `g`
      have hxw : x ∈ w := by by_contra h; simp [mulVar, h] at hw
      obtain ⟨u, hu, rfl⟩ : ∃ u, g u ≠ 0 ∧ insert x u = w := by
        by_cases h : g w = 0
        · refine ⟨w.erase x, ?_, insert_erase hxw⟩
          intro h'; simp [mulVar, hxw, h, h'] at hw
        · exact ⟨w, h, insert_eq_of_mem hxw⟩
      have hcard : (insert x u).card ≤ D :=
        (card_insert_le x u).trans (by have := nf_mono_card _ _ hu; omega)
      have hxu := hD _ hcard
      exact ⟨hxu, G.Sup_insert_subset hδ hexp x hxt hxu hu⟩
    rw [Rop_mono, e1, e2]
    exact (nf_mulVar_nf (G.Id_mono (G.Sup_mono (subset_insert x t)))
      (fun x f hf => mulVar_mem_Van x hf) x (mono F t)).symm

end Frame

end PCLower

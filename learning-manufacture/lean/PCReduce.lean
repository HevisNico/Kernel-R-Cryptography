import PCBasic

/-! # Reduction modulo a vanishing ideal (normal forms), and restrictions

* `rk`: a degree-graded injective rank on multilinear monomials (an admissible order).
* `Irred I t`: no polynomial of `I` has leading monomial `t`.
* `NF I f`: the unique `g` with `f − g ∈ I` and `g` supported on irreducible monomials
  (MN Fact 3.11 / Def. 3.12); `nf_eq_of` is the uniqueness, `NFL` the linear map.
* `Van A`: the polynomials vanishing on the Boolean points `A` (closed under `mulVar`).
* `restrict Z ρ f`: substitute `ρ` for the variables in `Z`; `ev_restrict`, `restrict_lead`.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {F : Type*} [Field F]

/-! ## A graded monomial order -/

/-- A degree-graded injective rank on multilinear monomials. -/
noncomputable def rk (t : Finset σ) : ℕ :=
  t.card * Fintype.card (Finset σ) + (Fintype.equivFin (Finset σ) t : ℕ)

theorem nat_digit_eq {N x y p q : ℕ} (hx : x < N) (hy : y < N) (h : p * N + x = q * N + y) :
    x = y := by
  have := congrArg (· % N) h
  simp only [add_comm _ x, add_comm _ y, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy] at this
  exact this

theorem rk_injective : Function.Injective (rk (σ := σ)) := by
  intro a b h
  unfold rk at h
  have e := nat_digit_eq (Fintype.equivFin (Finset σ) a).isLt
    (Fintype.equivFin (Finset σ) b).isLt h
  exact (Fintype.equivFin _).injective (Fin.ext e)

theorem rk_lt_of_card_lt {a b : Finset σ} (h : a.card < b.card) : rk a < rk b := by
  unfold rk
  have ha := (Fintype.equivFin (Finset σ) a).isLt
  have : (a.card + 1) * Fintype.card (Finset σ) ≤ b.card * Fintype.card (Finset σ) :=
    Nat.mul_le_mul_right _ h
  nlinarith

theorem rk_lt_of_ssubset {a b : Finset σ} (h : a ⊂ b) : rk a < rk b :=
  rk_lt_of_card_lt (card_lt_card h)

theorem rk_le_of_subset {a b : Finset σ} (h : a ⊆ b) : rk a ≤ rk b := by
  rcases eq_or_ne a b with rfl | hne
  · exact le_rfl
  · exact (rk_lt_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩)).le

theorem card_le_of_rk_le {a b : Finset σ} (h : rk a ≤ rk b) : a.card ≤ b.card := by
  by_contra hc; push Not at hc; have := rk_lt_of_card_lt hc; omega

/-! ## Leading monomials, irreducibility, normal forms -/

/-- `t` is the leading monomial of `q`. -/
def Lead (q : Pol σ F) (t : Finset σ) : Prop := q t ≠ 0 ∧ ∀ w, rk t < rk w → q w = 0

/-- `t` is irreducible modulo `I`: it is the leading monomial of no member of `I`. -/
def Irred (I : Submodule F (Pol σ F)) (t : Finset σ) : Prop := ¬ ∃ q ∈ I, Lead q t

theorem eq_zero_of_irred {I : Submodule F (Pol σ F)} {g : Pol σ F} (hg : g ∈ I)
    (hirr : ∀ u, g u ≠ 0 → Irred I u) : g = 0 := by
  classical
  by_contra hne
  have hn : (univ.filter fun u => g u ≠ 0).Nonempty := by
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hne; exact ⟨u, by simpa using hu⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image _ rk hn
  have hu' := (mem_filter.1 hu).2
  refine hirr u hu' ⟨g, hg, hu', fun w hw => ?_⟩
  by_contra hw'
  have := hmax w (by simpa using hw')
  omega

theorem exists_nf_aux (I : Submodule F (Pol σ F)) : ∀ (N : ℕ) (f : Pol σ F),
    (∀ u, f u ≠ 0 → rk u < N) → ∃ g, f - g ∈ I ∧ ∀ u, g u ≠ 0 → Irred I u ∧ rk u < N
  | 0, f, hf => by
    have : f = 0 := funext fun u => by
      by_contra h; exact absurd (hf u h) (Nat.not_lt_zero _)
    exact ⟨0, by simp [this], fun u h => by simp at h⟩
  | N + 1, f, hf => by
    by_cases hex : ∃ t, rk t = N ∧ f t ≠ 0
    · obtain ⟨t, htN, hft⟩ := hex
      by_cases hirr : Irred I t
      · set f' := f - f t • mono F t with hf'def
        have hf' : ∀ u, f' u ≠ 0 → rk u < N := by
          intro u hu
          by_cases hut : u = t
          · subst hut; simp [f', mono] at hu
          · have : f u ≠ 0 := by simpa [f', mono, Pi.single_apply, hut] using hu
            have h1 := hf u this
            have h2 : rk u ≠ N := fun h => hut (rk_injective (h.trans htN.symm))
            omega
        obtain ⟨g, hg, hgi⟩ := exists_nf_aux I N f' hf'
        refine ⟨g + f t • mono F t, ?_, fun u hu => ?_⟩
        · have : f - (g + f t • mono F t) = f' - g := by rw [hf'def]; abel
          rw [this]; exact hg
        · by_cases hut : u = t
          · subst hut; exact ⟨hirr, by omega⟩
          · have : g u ≠ 0 := by simpa [mono, Pi.single_apply, hut] using hu
            exact ⟨(hgi u this).1, by have := (hgi u this).2; omega⟩
      · simp only [Irred, not_not] at hirr
        obtain ⟨q, hqI, hqt, hqw⟩ := hirr
        set f' := f - (f t / q t) • q with hf'def
        have hf' : ∀ u, f' u ≠ 0 → rk u < N := by
          intro u hu
          by_cases hut : u = t
          · subst hut; simp [f', hqt] at hu
          · have h2 : rk u ≠ N := fun h => hut (rk_injective (h.trans htN.symm))
            have : f u ≠ 0 ∨ q u ≠ 0 := by
              by_contra h; push Not at h; simp [f', h.1, h.2] at hu
            rcases this with h | h
            · have := hf u h; omega
            · have : ¬ rk t < rk u := fun hlt => h (hqw u hlt)
              omega
        obtain ⟨g, hg, hgi⟩ := exists_nf_aux I N f' hf'
        refine ⟨g, ?_, fun u hu => ⟨(hgi u hu).1, by have := (hgi u hu).2; omega⟩⟩
        have : f - g = (f t / q t) • q + (f' - g) := by rw [hf'def]; abel
        rw [this]; exact I.add_mem (I.smul_mem _ hqI) hg
    · push Not at hex
      obtain ⟨g, hg, hgi⟩ := exists_nf_aux I N f fun u hu => by
        have := hf u hu; have : rk u ≠ N := fun h => hu (hex u h); omega
      exact ⟨g, hg, fun u hu => ⟨(hgi u hu).1, by have := (hgi u hu).2; omega⟩⟩

theorem exists_nf (I : Submodule F (Pol σ F)) (f : Pol σ F) :
    ∃ g, f - g ∈ I ∧ ∀ u, g u ≠ 0 → Irred I u := by
  obtain ⟨g, hg, hgi⟩ := exists_nf_aux I (univ.sup rk + 1) f
    fun u _ => Nat.lt_succ_of_le (le_sup (f := rk) (mem_univ u))
  exact ⟨g, hg, fun u hu => (hgi u hu).1⟩

/-- The normal form of `f` modulo `I`. -/
noncomputable def NF (I : Submodule F (Pol σ F)) (f : Pol σ F) : Pol σ F :=
  Classical.choose (exists_nf I f)

theorem nf_sub_mem (I : Submodule F (Pol σ F)) (f : Pol σ F) : f - NF I f ∈ I :=
  (Classical.choose_spec (exists_nf I f)).1

theorem nf_irred (I : Submodule F (Pol σ F)) (f : Pol σ F) {u : Finset σ} (hu : NF I f u ≠ 0) :
    Irred I u :=
  (Classical.choose_spec (exists_nf I f)).2 u hu

/-- **Uniqueness of normal forms.** -/
theorem nf_eq_of {I : Submodule F (Pol σ F)} {f g : Pol σ F} (h1 : f - g ∈ I)
    (h2 : ∀ u, g u ≠ 0 → Irred I u) : NF I f = g := by
  have hm : NF I f - g ∈ I := by
    have := I.sub_mem h1 (nf_sub_mem I f)
    convert this using 1; abel
  have hz := eq_zero_of_irred hm fun u hu => by
    by_cases h : NF I f u = 0
    · have : g u ≠ 0 := by intro hg; apply hu; simp [h, hg]
      exact h2 u this
    · exact nf_irred I f h
  exact sub_eq_zero.1 hz

theorem nf_eq_zero_iff (I : Submodule F (Pol σ F)) (f : Pol σ F) : NF I f = 0 ↔ f ∈ I := by
  constructor
  · intro h; have := nf_sub_mem I f; rwa [h, sub_zero] at this
  · intro h; exact nf_eq_of (by simpa using h) (fun u hu => by simp at hu)

theorem nf_congr {I : Submodule F (Pol σ F)} {f f' : Pol σ F} (h : f - f' ∈ I) :
    NF I f = NF I f' := by
  refine nf_eq_of ?_ (fun u hu => nf_irred I f' hu)
  have := I.add_mem h (nf_sub_mem I f')
  convert this using 1; abel

/-- The normal form as a linear map. -/
noncomputable def NFL (I : Submodule F (Pol σ F)) : Pol σ F →ₗ[F] Pol σ F where
  toFun := NF I
  map_add' f g := by
    refine nf_eq_of ?_ (fun u hu => ?_)
    · have := I.add_mem (nf_sub_mem I f) (nf_sub_mem I g)
      convert this using 1; abel
    · by_cases h : NF I f u = 0
      · exact nf_irred I g (by simpa [h] using hu)
      · exact nf_irred I f h
  map_smul' c f := by
    refine nf_eq_of ?_ (fun u hu => ?_)
    · have := I.smul_mem c (nf_sub_mem I f)
      convert this using 1; simp [smul_sub]
    · exact nf_irred I f (by intro h; apply hu; simp [h])

theorem NFL_apply (I : Submodule F (Pol σ F)) (f : Pol σ F) : NFL I f = NF I f := rfl

/-- The normal form of a monomial only uses smaller monomials. -/
theorem nf_mono_rk (I : Submodule F (Pol σ F)) (t : Finset σ) {u : Finset σ}
    (hu : NF I (mono F t) u ≠ 0) : rk u ≤ rk t := by
  obtain ⟨g, hg, hgi⟩ := exists_nf_aux I (rk t + 1) (mono F t) fun u hu => by
    have : u = t := by by_contra h; simp [mono, h] at hu
    subst this; omega
  rw [nf_eq_of hg (fun u hu => (hgi u hu).1)] at hu
  have := (hgi u hu).2; omega

theorem nf_mono_card (I : Submodule F (Pol σ F)) (t : Finset σ) {u : Finset σ}
    (hu : NF I (mono F t) u ≠ 0) : u.card ≤ t.card :=
  card_le_of_rk_le (nf_mono_rk I t hu)

/-! ## Vanishing ideals -/

/-- The polynomials vanishing on the Boolean points `A`. -/
def Van (F : Type*) [Field F] (A : Set (σ → Bool)) : Submodule F (Pol σ F) where
  carrier := {f | ∀ α ∈ A, ev f α = 0}
  add_mem' hf hg α hα := by rw [ev_add, hf α hα, hg α hα, add_zero]
  zero_mem' α _ := ev_zero α
  smul_mem' c f hf α hα := by rw [ev_smul, hf α hα, mul_zero]

theorem mem_Van {A : Set (σ → Bool)} {f : Pol σ F} : f ∈ Van F A ↔ ∀ α ∈ A, ev f α = 0 := Iff.rfl

theorem Van_anti {A B : Set (σ → Bool)} (h : A ⊆ B) : Van F B ≤ Van F A :=
  fun _ hf α hα => hf α (h hα)

theorem mulVar_mem_Van {A : Set (σ → Bool)} (x : σ) {f : Pol σ F} (hf : f ∈ Van F A) :
    mulVar x f ∈ Van F A := fun α hα => by rw [ev_mulVar, hf α hα, mul_zero]

/-- **MN Observation 3.13** (for multiplication by a variable). -/
theorem nf_mulVar_nf {I₁ I₂ : Submodule F (Pol σ F)} (h : I₁ ≤ I₂)
    (hI₂ : ∀ x f, f ∈ I₂ → mulVar x f ∈ I₂) (x : σ) (f : Pol σ F) :
    NF I₂ (mulVar x (NF I₁ f)) = NF I₂ (mulVar x f) := by
  refine nf_congr ?_
  have := hI₂ x _ (h (nf_sub_mem I₁ f))
  rw [← mulVarL_apply, map_sub] at this
  rw [← mulVarL_apply, ← mulVarL_apply]
  have e : mulVarL x (NF I₁ f) - mulVarL x f = -(mulVarL x (f - NF I₁ f)) := by
    rw [map_sub]; abel
  rw [e]; exact I₂.neg_mem (by rwa [map_sub])

/-! ## Restrictions -/

/-- Override the variables of `Z` by `ρ`. -/
def override (Z : Finset σ) (ρ β : σ → Bool) : σ → Bool := fun v => if v ∈ Z then ρ v else β v

/-- Substitute `ρ` for the variables of `Z`. -/
def restrict (Z : Finset σ) (ρ : σ → Bool) (f : Pol σ F) : Pol σ F :=
  fun u => ∑ w, if w \ Z = u ∧ ∀ v ∈ w ∩ Z, ρ v = true then f w else 0

theorem ev_restrict (Z : Finset σ) (ρ : σ → Bool) (f : Pol σ F) (β : σ → Bool) :
    ev (restrict Z ρ f) β = ev f (override Z ρ β) := by
  simp only [ev, restrict]
  have e1 : ∀ u : Finset σ, (if ∀ v ∈ u, β v = true then
      ∑ w, (if w \ Z = u ∧ ∀ v ∈ w ∩ Z, ρ v = true then f w else 0) else 0) =
      ∑ w, if u = w \ Z then (if (∀ v ∈ u, β v = true) ∧ ∀ v ∈ w ∩ Z, ρ v = true then f w else 0)
        else 0 := by
    intro u
    by_cases hu : ∀ v ∈ u, β v = true
    · rw [ite_eq_left hu]
      refine sum_congr rfl fun w _ => ?_
      by_cases h1 : u = w \ Z
      · rw [ite_eq_left h1]
        by_cases hc : ∀ v ∈ w ∩ Z, ρ v = true
        · rw [ite_eq_left ⟨h1.symm, hc⟩, ite_eq_left ⟨hu, hc⟩]
        · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc h.2)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1.symm)]
    · rw [ite_eq_right hu]
      symm; refine sum_eq_zero fun w _ => ?_
      by_cases h1 : u = w \ Z
      · rw [ite_eq_left h1, ite_eq_right (fun h => hu h.1)]
      · rw [ite_eq_right h1]
  rw [sum_congr rfl fun u _ => e1 u, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_ite_eq']
  rw [ite_eq_left (mem_univ _)]
  have key : ((∀ v ∈ w \ Z, β v = true) ∧ ∀ v ∈ w ∩ Z, ρ v = true) ↔
      ∀ v ∈ w, override Z ρ β v = true := by
    simp only [override, mem_sdiff, mem_inter]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      split_ifs with hz
      · exact h2 v ⟨hv, hz⟩
      · exact h1 v ⟨hv, hz⟩
    · intro h
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · have := h v hv.1; rwa [ite_eq_right hv.2] at this
      · have := h v hv.1; rwa [ite_eq_left hv.2] at this
  by_cases hP : (∀ v ∈ w \ Z, β v = true) ∧ ∀ v ∈ w ∩ Z, ρ v = true
  · rw [ite_eq_left hP, ite_eq_left (key.1 hP)]
  · rw [ite_eq_right hP, ite_eq_right (fun h => hP (key.2 h))]

/-- A restriction that does not touch `t` keeps `t` as leading monomial. -/
theorem restrict_lead {Z : Finset σ} (ρ : σ → Bool) {q : Pol σ F} {t : Finset σ}
    (hq : Lead q t) (ht : Disjoint t Z) : Lead (restrict Z ρ q) t := by
  obtain ⟨hqt, hqw⟩ := hq
  have hsd : t \ Z = t := sdiff_eq_self_of_disjoint ht
  constructor
  · simp only [restrict]
    rw [sum_eq_single t]
    · have : ∀ v ∈ t ∩ Z, ρ v = true := fun v hv => by
        exact absurd (mem_inter.1 hv).2 (disjoint_left.1 ht (mem_inter.1 hv).1)
      rw [ite_eq_left ⟨hsd, this⟩]; exact hqt
    · intro w _ hw
      split_ifs with h
      · have hsub : t ⊆ w := h.1 ▸ sdiff_subset
        exact hqw w (rk_lt_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm hw⟩))
      · rfl
    · simp
  · intro u hu
    simp only [restrict]
    refine sum_eq_zero fun w _ => ?_
    split_ifs with h
    · have hsub : u ⊆ w := h.1 ▸ sdiff_subset
      exact hqw w (lt_of_lt_of_le hu (rk_le_of_subset hsub))
    · rfl

/-- Setting the variables of `Z` to `false` keeps exactly the monomials avoiding `Z`. -/
theorem restrict_false (Z : Finset σ) (f : Pol σ F) (u : Finset σ) :
    restrict Z (fun _ => false) f u = if Disjoint u Z then f u else 0 := by
  simp only [restrict]
  have hc : ∀ w : Finset σ, (w \ Z = u ∧ ∀ v ∈ w ∩ Z, false = true) ↔ (w = u ∧ Disjoint u Z) := by
    intro w
    constructor
    · rintro ⟨h1, h2⟩
      have hd : Disjoint w Z := disjoint_left.2 fun v hv hz => by
        simpa using h2 v (mem_inter.2 ⟨hv, hz⟩)
      rw [sdiff_eq_self_of_disjoint hd] at h1
      exact ⟨h1, h1 ▸ hd⟩
    · rintro ⟨rfl, hd⟩
      refine ⟨sdiff_eq_self_of_disjoint hd, fun v hv => ?_⟩
      exact absurd (mem_inter.1 hv).2 (disjoint_left.1 hd (mem_inter.1 hv).1)
  simp only [hc]
  rw [sum_eq_single u]
  · simp
  · intro w _ hw; simp [hw]
  · simp

end PCLower

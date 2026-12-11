import HostMap
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! # Free families of positive words: private letters, gluing, Fact 2 and (L1)

Formalises the parts of the refereed note on free bases of the host-map outputs that need no
Stallings folding. The outputs `Y_c = z_a z_b z_c` of `hostMap` (`HostMap.lean`) are read as
positive words in the free group on the variables. Covered: the elimination of a private letter,
the gluing of a free family inside a free factor, Fact 2 (lines whose subfamilies of `t'` lines
touch at least `2t'` variables, together with one letter `z_v`, are free), the small lemma on
words of length 2 or 3 under (L1)–(L3), and the free basis under (L1).

Setting. `FreeGroup α` is the free group on the variables `α`. A family `w : ι → FreeGroup α` is
`Free` if `lift w : FreeGroup ι →* FreeGroup α` is injective, i.e. the `w i` are pairwise distinct
and freely generate the subgroup they generate; this is the definition used throughout, and
`free_iff` restates it as triviality of the kernel. `letters g` is the list of the variables of
the reduced word `toWord g`; "`x` does not occur in `g`" is `x ∉ letters g`. Adding a member `w₀`
to a family `w : ι → FreeGroup α` gives `fun o : Option ι => o.elim w₀ w`; the letters of a set
`B : Set α` form the family `fun b : B => of b`. A line is `ℓ : Fin 3 → α`, with the positive word
`lineWord ℓ = ℓ₀ ℓ₁ ℓ₂`; its letters are distinct if `ℓ` is injective. A word of length 2 or 3 is
written `word23 a m c`: it is `a b c` if `m = some b` (a long word) and `a c` if `m = none` (a
short word). Positions are `0, 1, 2` (the note's `1, 2, 3`).

Main results
1. Basic facts. `Free.comp` (a subfamily of a free family is free), `Free.hom`, `Free.of_hom`
   (injective homomorphisms), `free_of_injective` (distinct letters are free).
2. Free products. `free_sum_inl_map_inr`: if `v : κ → FreeGroup β` is free, the letters of `γ`
   together with the `v k`, read in `FreeGroup (γ ⊕ β)`, are free. The proof cuts a reduced word
   over `γ ⊕ κ` into blocks of right letters separated by left letters (`exists_split`); a block
   goes to a nonempty word in right letters (by freeness of `v`), and the concatenation is
   reduced (`toWord_mul_of_isRight`).
3. Gluing in a free factor (the note's Recollement). `free_sum_elim_of_closure`: if `O` together
   with the letters of `B` is free and `I` is a free family in `⟨B⟩`, then `O` together with `I`
   is free.
4. Private-letter elimination. `free_nielsen`: if `x` occurs neither in `u` nor in `u'`, then
   `u x^ε u'` (`ε = ±1`) together with the letters other than `x` is free, through an explicit
   left inverse. `free_option_private`: adding `u x^ε u'` to a free family in which `x` does not
   occur keeps it free; `free_option_private_iff` (the converse is restriction);
   `free_option_iff_of_count`: if `x` occurs exactly once in the reduced word of `w₀` and in no
   member of `w`, the family with `w₀` is free iff `w` is free; `free_of_free_erase`: the form used
   for the induction, on a finite subfamily `T` and one of its members `i₀`.
5. Fact 2. `PrivateLetters ℓ v`: every nonempty finite subfamily of lines has a line with a letter
   `≠ v` that occurs in no other line of the subfamily (stable under removing lines, being stated
   for every subfamily). `free_lines_finset`, `free_lines_of_privateLetters`: finitely many lines
   with distinct letters satisfying it, together with `z_v`, are free (induction on the subfamily
   with item 4). `privateLetters_of_card`: the counting condition, every finite subfamily of `t'`
   lines touches at least `2t'` variables, implies `PrivateLetters ℓ v` for every `v`;
   `free_lines_of_card`: hence the lines together with `z_v` are free.
6. The small lemma. `free_word23`: words of length 2 or 3 under (L1)–(L3) are free.
   (L1): two distinct long words never share the ordered pair at positions `(0, 1)`, nor at
   `(1, 2)`; (L2): no long word starts or ends with a short word; (L3): two distinct short words
   never share their first letter, nor their last letter. `toWord_lift_word23` is the survival
   invariant behind it.
7. Free basis under (L1). `free_lineWord_of_L1`: positive words of length 3 satisfying (L1) are
   free (the case of item 6 with no short word); `free_hostMap_outputs_of_L1`,
   `free_hostMap_of_L1`: if no two constraints of the host share an aligned pair at positions
   `(0, 1)` or `(1, 2)`, the outputs `of (W c 0) * of (W c 1) * of (W c 2)` are free.

Comparison with the paper
- Private letter: instead of the automorphism `x ↦ u⁻¹ x u'⁻¹`, `free_nielsen` gives a homomorphism
  `Θ : F(α) → F({x} ⊔ (α ∖ x))` that is a left inverse of the family `u x^ε u'`, `(y)_{y ≠ x}`;
  `Θ` sends `x` to `(U⁻¹ X U'⁻¹)^ε`, where `U`, `U'` are `u`, `u'` rewritten in the letters
  `≠ x`. The free-product step is item 2, proved by reduced words: no free-product normal form of
  Mathlib is used. Any `ε = ±1` is allowed.
- Fact 2: the hypothesis of the induction is `PrivateLetters`. The counting condition is the form
  "every subfamily of `t'` lines touches at least `2t'` variables" of the note; its equivalence
  with "every incidence component is a tree or unicyclic" is not formalised. The count follows the
  note: if no line had a private letter `≠ v`, then `3|S| = ∑ deg ≥ 2|U| − 1 ≥ 4|S| − 1`, so
  `|S| = 1`, and a single line with three distinct letters has three private letters.
- (L1) and the small lemma are proved without folding, by a survival invariant: the reduced word
  of a reduced product of factors begins with the first letter of the first factor, followed by
  its second letter or, when the first factor is short, by a letter of the opposite sign. At each
  junction at most one letter cancels on each side. A short word can cancel completely between two
  long words, but then the surviving neighbours have the same sign and do not cancel; two short
  words never cancel against each other, by (L3). The proof uses (L1)–(L3) through the equivalent
  conditions (C1) `e_i = e_j → p_i ≠ p_j` and (C2) `f_i = f_j → s_i ≠ s_j` for `i ≠ j`, where
  `f, s, p, e` are the first, second, penultimate and last letters, and (C3) two distinct short
  words share neither their first nor their last letter. Distinct letters inside a word are not
  needed, for item 6 nor for item 7: positive words are reduced.
- Freeness of an infinite family of lines from that of its finite subfamilies is not stated:
  Fact 2 is stated for finitely many lines (`Finite ι`).

Not formalised
- Stallings graphs and folding, (R1), (R2), the cascade, the event `E`, Cyc2 (the core `K3`), the
  first moment and every random-host probability.
- The return of the erased letter (`rank⟨Y, z_S⟩ ≥ rank π_S⟨Y⟩ + |S|`). The note's proof uses
  Nielsen–Schreier, the abelianisation and the Hopfian property of finitely generated free groups.
  Mathlib has Nielsen–Schreier, free abelian groups and the invariance of the rank of a free group
  (`Equiv.ofFreeGroupEquiv`), but not the Hopfian property, and no direct cancellation argument
  was found. The statement is not reached by Nielsen moves either: the images `π(Y_i)` need not
  lie in `⟨Y, z_v⟩` (for `Y = z_v a z_v b`, `π(Y) = ab`).

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace FreeFamily

open FreeGroup

/-! ## Free families -/

section Basic

variable {α β ι κ : Type*}

/-- A family `w : ι → FreeGroup α` is free if `lift w : FreeGroup ι →* FreeGroup α` is
injective: the `w i` are distinct and form a free basis of the subgroup they generate. -/
def Free (w : ι → FreeGroup α) : Prop := Function.Injective (lift w)

/-- A family is free iff the kernel of `lift w` is trivial. -/
theorem free_iff {w : ι → FreeGroup α} : Free w ↔ ∀ g, lift w g = 1 → g = 1 :=
  injective_iff_map_eq_one (lift w)

theorem lift_comp_map (w : ι → FreeGroup α) (e : κ → ι) :
    lift (w ∘ e) = (lift w).comp (map e) := by
  ext k; simp

theorem lift_hom_comp (w : ι → FreeGroup α) (φ : FreeGroup α →* FreeGroup β) :
    lift (φ ∘ w) = φ.comp (lift w) := by
  ext k; simp

/-- A subfamily (along an injective reindexing) of a free family is free. -/
theorem Free.comp {w : ι → FreeGroup α} (hw : Free w) {e : κ → ι} (he : Function.Injective e) :
    Free (w ∘ e) := by
  unfold Free; rw [lift_comp_map, MonoidHom.coe_comp]
  exact Function.Injective.comp hw (map_injective he)

/-- The image of a free family under an injective homomorphism is free. -/
theorem Free.hom {w : ι → FreeGroup α} (hw : Free w) {φ : FreeGroup α →* FreeGroup β}
    (hφ : Function.Injective φ) : Free (φ ∘ w) := by
  unfold Free; rw [lift_hom_comp, MonoidHom.coe_comp]; exact Function.Injective.comp hφ hw

/-- If the image of a family under a homomorphism is free, the family is free. -/
theorem Free.of_hom {w : ι → FreeGroup α} {φ : FreeGroup α →* FreeGroup β} (h : Free (φ ∘ w)) :
    Free w := by
  unfold Free at h; rw [lift_hom_comp, MonoidHom.coe_comp] at h; exact h.of_comp

/-- Distinct letters form a free family. -/
theorem free_of_injective {e : ι → α} (he : Function.Injective e) : Free fun i => of (e i) := by
  have : lift (fun i => of (e i)) = map e := by ext; simp
  unfold Free; rw [this]; exact map_injective he

theorem lift_mk_cons (f : ι → FreeGroup α) (p : ι × Bool) (L : List (ι × Bool)) :
    lift f (mk (p :: L)) = cond p.2 (f p.1) (f p.1)⁻¹ * lift f (mk L) := by
  simp [lift_mk]

/-- One reduction step `x^b x^{-b} → 1`. -/
theorem mk_cancel (L₁ L₂ : List (α × Bool)) (x : α) (b : Bool) :
    mk (L₁ ++ (x, b) :: (x, !b) :: L₂) = mk (L₁ ++ L₂) :=
  Quot.sound Red.Step.not

/-- A reduced word representing `g` is the reduced word of `g`. -/
theorem toWord_eq_of_isReduced [DecidableEq α] {L : List (α × Bool)} {g : FreeGroup α}
    (hL : IsReduced L) (h : mk L = g) : g.toWord = L := by
  rw [← h, toWord_mk, hL.reduce_eq]

end Basic

/-! ## Words -/

section Words

variable {α : Type*}

/-- The positive word `ℓ₀ ℓ₁ ℓ₂` of a line `ℓ : Fin 3 → α`. -/
def lineWord (ℓ : Fin 3 → α) : FreeGroup α := of (ℓ 0) * of (ℓ 1) * of (ℓ 2)

/-- The positive word `a b c` (long, `m = some b`) or `a c` (short, `m = none`). -/
def word23 (a : α) (m : Option α) (c : α) : FreeGroup α := of a * m.elim 1 of * of c

theorem lineWord_eq_word23 (ℓ : Fin 3 → α) : lineWord ℓ = word23 (ℓ 0) (some (ℓ 1)) (ℓ 2) :=
  rfl

end Words

/-! ## Free products: the letters of `γ` and a free family in `F(β)` -/

section Glue

variable {α β γ κ : Type*}

/-- The reduced word of `map Sum.inr g` has only right letters. -/
theorem isRight_of_mem_toWord_map_inr [DecidableEq γ] [DecidableEq β] (g : FreeGroup β) :
    ∀ p ∈ (map (Sum.inr : β → γ ⊕ β) g).toWord, p.1.isRight := by
  intro p hp
  rw [← mk_toWord (x := g), map.mk, toWord_mk] at hp
  have := reduce.red.sublist.subset hp
  simp only [List.mem_map] at this
  obtain ⟨q, _, rfl⟩ := this
  simp

/-- A word in right letters followed by a word starting with a left letter (or empty): no
cancellation. -/
theorem toWord_mul_of_isRight [DecidableEq γ] [DecidableEq β] {a z : FreeGroup (γ ⊕ β)}
    (ha : ∀ p ∈ a.toWord, p.1.isRight) (hz : ∀ p ∈ z.toWord.head?, p.1.isLeft) :
    (a * z).toWord = a.toWord ++ z.toWord := by
  rw [toWord_mul]
  apply IsReduced.reduce_eq
  refine List.IsChain.append isReduced_toWord isReduced_toWord fun x hx y hy hxy => ?_
  have h1 := ha x (List.mem_of_mem_getLast? hx)
  have h2 := hz y hy
  rw [hxy] at h1
  rcases y with ⟨c | b, _⟩ <;> simp_all

/-- Every word over `γ ⊕ κ` is a block of right letters followed by a word that is empty or
starts with a left letter. -/
theorem exists_split (L : List ((γ ⊕ κ) × Bool)) :
    ∃ H : List (κ × Bool), ∃ R, L = H.map (fun q => (Sum.inr q.1, q.2)) ++ R ∧
      ∀ p ∈ R.head?, p.1.isLeft := by
  induction L with
  | nil => exact ⟨[], [], rfl, by simp⟩
  | cons p L ih =>
    obtain ⟨c | k, b⟩ := p
    · exact ⟨[], _, rfl, by simp⟩
    · obtain ⟨H, R, rfl, hR⟩ := ih
      exact ⟨(k, b) :: H, R, rfl, hR⟩

/-- Both pieces of a reduced word cut as in `exists_split` are reduced. -/
theorem isReduced_of_split {H : List (κ × Bool)} {R : List ((γ ⊕ κ) × Bool)}
    (h : IsReduced (H.map (fun q => (Sum.inr q.1, q.2)) ++ R)) : IsReduced H ∧ IsReduced R := by
  refine ⟨?_, h.infix (List.suffix_append _ _).isInfix⟩
  have h1 : IsReduced (H.map (fun q => ((Sum.inr q.1 : γ ⊕ κ), q.2))) :=
    h.infix (List.prefix_append _ _).isInfix
  unfold FreeGroup.IsReduced at h1 ⊢
  rw [List.isChain_map] at h1
  exact h1.imp fun a b hab e => hab (by rw [e])

/-- **Free product with a basis.** If `v` is free in `FreeGroup β`, the letters of `γ` together
with the `v k`, read in `FreeGroup (γ ⊕ β)`, form a free family. -/
theorem free_sum_inl_map_inr {v : κ → FreeGroup β} (hv : Free v) :
    Free (Sum.elim (fun c : γ => of (Sum.inl c : γ ⊕ β)) fun k => map Sum.inr (v k)) := by
  classical
  set Ψ := lift (Sum.elim (fun c : γ => of (Sum.inl c : γ ⊕ β)) fun k => map Sum.inr (v k))
  have hΨr : ∀ h : FreeGroup κ, Ψ (map Sum.inr h) = map Sum.inr (lift v h) := by
    intro h
    have : Ψ.comp (map Sum.inr) = (map Sum.inr).comp (lift v) := by ext k; simp [Ψ]
    exact DFunLike.congr_fun this h
  have hΨl : ∀ c b, Ψ (mk [(Sum.inl c, b)]) = mk [(Sum.inl c, b)] := by
    intro c b; cases b <;> simp [Ψ, lift_mk, of, inv_mk, invRev]
  have hmk : ∀ (H : List (κ × Bool)) (R : List ((γ ⊕ κ) × Bool)),
      mk (H.map (fun q => (Sum.inr q.1, q.2)) ++ R) = map Sum.inr (mk H) * mk R := by
    intro H R; rw [← mul_mk, map.mk]
  have hblock : ∀ H : List (κ × Bool), IsReduced H → H ≠ [] →
      (map (Sum.inr : β → γ ⊕ β) (lift v (mk H))).toWord ≠ [] := by
    intro H hH hne h
    rw [toWord_eq_nil_iff, map_eq_one_iff _ (map_injective Sum.inr_injective)] at h
    have := hv (h.trans (_root_.map_one _).symm)
    rw [← toWord_inj, toWord_mk, hH.reduce_eq, toWord_one] at this
    exact hne this
  -- the head of the image of a reduced word starting with a left letter is that letter
  have key : ∀ n (c : γ) (b : Bool) (R : List ((γ ⊕ κ) × Bool)), R.length ≤ n →
      IsReduced ((Sum.inl c, b) :: R) →
      (Ψ (mk ((Sum.inl c, b) :: R))).toWord.head? = some (Sum.inl c, b) := by
    intro n
    induction n with
    | zero =>
      intro c b R hR _
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hR), hΨl, toWord_mk]
      rfl
    | succ n ih =>
      intro c b R hlen hR
      obtain ⟨H, R₂, rfl, hR₂⟩ := exists_split R
      have hred := isReduced_of_split (h := hR.infix (List.suffix_cons _ _).isInfix)
      -- the head of the image of `R₂`
      have hhead : ∀ p ∈ (Ψ (mk R₂)).toWord.head?, ∃ c', p = (Sum.inl c', p.2) ∧
          R₂.head? = some (Sum.inl c', p.2) := by
        rcases R₂ with _ | ⟨⟨c' | k, b'⟩, R₃⟩
        · simp [← one_eq_mk]
        · rw [ih c' b' R₃ (by simp at hlen; omega) hred.2]
          simp
        · simp at hR₂
      have hsplit : mk ((Sum.inl c, b) :: (H.map (fun q => (Sum.inr q.1, q.2)) ++ R₂)) =
          mk [(Sum.inl c, b)] * (map Sum.inr (mk H) * mk R₂) := by
        rw [← hmk, mul_mk]; rfl
      rw [hsplit, _root_.map_mul, _root_.map_mul, hΨl, hΨr]
      have hz : (map Sum.inr (lift v (mk H)) * Ψ (mk R₂)).toWord.head? ≠
          some (Sum.inl c, !b) := by
        by_cases hH : H = []
        · subst hH
          rw [← one_eq_mk, _root_.map_one, _root_.map_one, one_mul]
          intro h
          obtain ⟨c', hc', hR₂c⟩ := hhead _ h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at hc'
          rcases R₂ with _ | ⟨p', R₃⟩
          · simp at hR₂c
          · simp only [List.head?_cons, Option.some.injEq] at hR₂c
            subst hR₂c
            have := (isReduced_cons_cons.mp hR).1
            simp_all
        · have hleft : ∀ p ∈ (Ψ (mk R₂)).toWord.head?, p.1.isLeft := by
            intro p hp
            obtain ⟨c', hc', _⟩ := hhead p hp
            rw [hc']; rfl
          rw [toWord_mul_of_isRight (isRight_of_mem_toWord_map_inr _) hleft]
          obtain ⟨a, A, hA⟩ := List.exists_cons_of_ne_nil (hblock H hred.1 hH)
          have ha := isRight_of_mem_toWord_map_inr (γ := γ) _ a (hA ▸ List.mem_cons_self)
          rw [hA]
          intro h
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h
          subst h
          simp at ha
      rw [toWord_mk_mul_eq, ite_eq_right_of_eq_false _ _ (eq_false hz)]
      rfl
  refine free_iff.mpr fun g hg => ?_
  obtain ⟨H, R, hL, hR⟩ := exists_split g.toWord
  have hgL : g = map Sum.inr (mk H) * mk R := by rw [← hmk, ← hL, mk_toWord]
  have hred := isReduced_of_split (h := hL ▸ isReduced_toWord)
  rw [hgL, _root_.map_mul, hΨr] at hg
  rcases R with _ | ⟨⟨c | k, b⟩, R'⟩
  · by_contra hne
    have hH : H ≠ [] := by
      rintro rfl
      exact hne (by simp only [hgL, ← one_eq_mk, _root_.map_one, one_mul])
    rw [← one_eq_mk, _root_.map_one, mul_one, ← toWord_eq_nil_iff] at hg
    exact hblock H hred.1 hH hg
  · exfalso
    have hk := key _ c b R' le_rfl hred.2
    by_cases hH : H = []
    · subst hH
      rw [← one_eq_mk, _root_.map_one, _root_.map_one, one_mul] at hg
      rw [hg, toWord_one] at hk
      simp at hk
    · have hleft : ∀ p ∈ (Ψ (mk ((Sum.inl c, b) :: R'))).toWord.head?, p.1.isLeft := by
        rw [hk]; simp
      have := toWord_mul_of_isRight (isRight_of_mem_toWord_map_inr (γ := γ) (lift v (mk H)))
        hleft
      rw [hg, toWord_one, eq_comm, List.append_eq_nil_iff] at this
      exact hblock H hred.1 hH this.1
  · simp at hR

end Glue

/-! ## Gluing in a free factor -/

section Gluing

variable {α γ κ : Type*}

/-- **Gluing in a free factor** (Recollement). If `O` together with the letters of `B` is free,
and `I` is a free family lying in the subgroup `⟨B⟩`, then `O` together with `I` is free. -/
theorem free_sum_elim_of_closure {O : γ → FreeGroup α} {B : Set α}
    (hOB : Free (Sum.elim O fun b : B => of (b : α))) {I : κ → FreeGroup α} (hI : Free I)
    (hIB : ∀ k, I k ∈ Subgroup.closure (of '' B)) : Free (Sum.elim O I) := by
  have hpre : ∀ k, ∃ v : FreeGroup B, map Subtype.val v = I k := by
    intro k
    have h := hIB k
    rw [← Subtype.range_coe (s := B), ← range_map] at h
    exact MonoidHom.mem_range.mp h
  choose v hv using hpre
  have hvfree : Free v := by
    refine Free.of_hom (φ := map Subtype.val) ?_
    have : (map Subtype.val : FreeGroup B →* FreeGroup α) ∘ v = I := funext hv
    rw [this]; exact hI
  have hΛ := free_sum_inl_map_inr (γ := γ) hvfree
  have hval : (lift (Sum.elim O fun b : B => of (b : α))).comp (map Sum.inr) =
      map Subtype.val := by
    ext b; simp
  have hcomp : lift (Sum.elim O I) = (lift (Sum.elim O fun b : B => of (b : α))).comp
      (lift (Sum.elim (fun c : γ => of (Sum.inl c : γ ⊕ B)) fun k => map Sum.inr (v k))) := by
    refine FreeGroup.ext_hom _ _ ?_
    rintro (c | k)
    · simp
    · simp only [lift_apply_of, Sum.elim_inr, MonoidHom.comp_apply]
      rw [← hv k]; exact (DFunLike.congr_fun hval (v k)).symm
  unfold Free; rw [hcomp, MonoidHom.coe_comp]; exact Function.Injective.comp hOB hΛ

end Gluing

/-! ## Private-letter elimination -/

section Private

variable {α ι : Type*} [DecidableEq α]

/-- The letters of `g`: the variables of its reduced word, with multiplicity. -/
def letters (g : FreeGroup α) : List α := g.toWord.map Prod.fst

theorem mem_letters {x : α} {g : FreeGroup α} : x ∈ letters g ↔ ∃ b, (x, b) ∈ g.toWord := by
  simp [letters]

@[simp] theorem letters_one : letters (1 : FreeGroup α) = [] := by simp [letters]

@[simp] theorem letters_of (a : α) : letters (of a) = [a] := by simp [letters]

theorem letters_mul {x : α} {g h : FreeGroup α} (hx : x ∈ letters (g * h)) :
    x ∈ letters g ∨ x ∈ letters h := by
  obtain ⟨b, hb⟩ := mem_letters.mp hx
  have := (toWord_mul_sublist g h).subset hb
  rw [List.mem_append] at this
  exact this.imp (fun h => mem_letters.mpr ⟨b, h⟩) (fun h => mem_letters.mpr ⟨b, h⟩)

theorem not_mem_letters_mul {x : α} {g h : FreeGroup α} (hg : x ∉ letters g)
    (hh : x ∉ letters h) : x ∉ letters (g * h) :=
  fun hx => (letters_mul hx).elim hg hh

/-- An element in which `x` does not occur lies in the subgroup generated by the other letters. -/
theorem mem_closure_of_not_mem_letters {x : α} {g : FreeGroup α} (hg : x ∉ letters g) :
    g ∈ Subgroup.closure (of '' {y | y ≠ x}) := by
  have e : g = (g.toWord.map fun p => cond p.2 (of p.1) (of p.1)⁻¹).prod := by
    conv_lhs => rw [← mk_toWord (x := g), ← lift_of_apply (mk g.toWord), lift_mk]
  rw [e]
  refine Subgroup.list_prod_mem _ fun y hy => ?_
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hy
  have ha : a ≠ x := fun h => hg (mem_letters.mpr ⟨b, h ▸ hab⟩)
  have hof : of a ∈ Subgroup.closure (of '' {y | y ≠ x}) := Subgroup.subset_closure ⟨a, ha, rfl⟩
  cases b
  · exact Subgroup.inv_mem _ hof
  · exact hof

/-- **Nielsen step.** If `x` occurs neither in `u` nor in `u'`, then `u x^ε u'` (`ε = ±1`)
together with the letters other than `x` is free. -/
theorem free_nielsen {x : α} {u u' : FreeGroup α} (hu : x ∉ letters u) (hu' : x ∉ letters u')
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Free (Sum.elim (fun _ : Unit => u * of x ^ ε * u') fun b : {y | y ≠ x} => of (b : α)) := by
  have hpre : ∀ g, x ∉ letters g → ∃ g' : FreeGroup {y | y ≠ x}, map Subtype.val g' = g := by
    intro g hg
    have h := mem_closure_of_not_mem_letters hg
    rw [← Subtype.range_coe (s := {y | y ≠ x}), ← range_map] at h
    exact MonoidHom.mem_range.mp h
  obtain ⟨ũ, hũ⟩ := hpre u hu
  obtain ⟨ũ', hũ'⟩ := hpre u' hu'
  set U : FreeGroup (Unit ⊕ {y | y ≠ x}) := map Sum.inr ũ
  set U' : FreeGroup (Unit ⊕ {y | y ≠ x}) := map Sum.inr ũ'
  let Θ : FreeGroup α →* FreeGroup (Unit ⊕ {y | y ≠ x}) :=
    lift fun y => if h : y = x then (U⁻¹ * of (Sum.inl ()) * U'⁻¹) ^ ε
      else of (Sum.inr ⟨y, h⟩)
  have hΘ : Θ.comp (map Subtype.val) = map Sum.inr := by
    ext b
    have hb : (b : α) ≠ x := b.2
    simp [Θ, hb]
  have hΘu : Θ u = U := by rw [← hũ]; exact DFunLike.congr_fun hΘ ũ
  have hΘu' : Θ u' = U' := by rw [← hũ']; exact DFunLike.congr_fun hΘ ũ'
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hinv : Θ.comp (lift (Sum.elim (fun _ : Unit => u * of x ^ ε * u')
      fun b : {y | y ≠ x} => of (b : α))) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ ?_
    rintro (⟨⟩ | b)
    · simp only [MonoidHom.comp_apply, lift_apply_of, Sum.elim_inl, _root_.map_mul, map_zpow,
        hΘu, hΘu', MonoidHom.id_apply]
      simp only [Θ, lift_apply_of, ↓reduceDIte]
      rw [← zpow_mul, hεε, zpow_one]
      group
    · have hb : (b : α) ≠ x := b.2
      simp [Θ, hb]
  exact Function.LeftInverse.injective (g := Θ) fun g => DFunLike.congr_fun hinv g

/-- **Private-letter elimination.** Adding `w₀ = u x^ε u'` (`ε = ±1`) to a free family keeps it
free, if `x` occurs neither in `u`, `u'` nor in any member of the family. -/
theorem free_option_private {w : ι → FreeGroup α} (hw : Free w) {x : α}
    (hwx : ∀ i, x ∉ letters (w i)) {u u' : FreeGroup α} (hu : x ∉ letters u)
    (hu' : x ∉ letters u') {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Free fun o : Option ι => o.elim (u * of x ^ ε * u') w := by
  have h := free_sum_elim_of_closure (free_nielsen hu hu' hε) hw
    fun i => mem_closure_of_not_mem_letters (hwx i)
  have he : Function.Injective fun o : Option ι => o.elim (Sum.inl () : Unit ⊕ ι) Sum.inr := by
    rintro (_ | i) (_ | j) h <;> simp_all
  convert h.comp he using 1
  funext o; cases o <;> rfl

/-- Private-letter elimination, both directions. -/
theorem free_option_private_iff {w : ι → FreeGroup α} {x : α}
    (hwx : ∀ i, x ∉ letters (w i)) {u u' : FreeGroup α} (hu : x ∉ letters u)
    (hu' : x ∉ letters u') {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (Free fun o : Option ι => o.elim (u * of x ^ ε * u') w) ↔ Free w :=
  ⟨fun h => h.comp (Option.some_injective ι), fun h => free_option_private h hwx hu hu' hε⟩

/-- If `x` occurs exactly once in the reduced word of `w₀`, then `w₀ = u x^ε u'` with `ε = ±1` and
`x` neither in `u` nor in `u'`. -/
theorem exists_split_of_count {w₀ : FreeGroup α} {x : α} (h : (letters w₀).count x = 1) :
    ∃ u u' : FreeGroup α, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ w₀ = u * of x ^ ε * u' ∧
      x ∉ letters u ∧ x ∉ letters u' := by
  have hpos : 0 < (letters w₀).count x := by omega
  obtain ⟨b, hb⟩ := mem_letters.mp (List.count_pos_iff.mp hpos)
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hb
  have hc : (L₁.map Prod.fst).count x + ((L₂.map Prod.fst).count x + 1) = 1 := by
    simpa [letters, hL, List.count_cons] using h
  have hsub : ∀ L : List (α × Bool), x ∉ L.map Prod.fst → x ∉ letters (mk L) := by
    intro L hx hx'
    rw [letters, toWord_mk] at hx'
    exact hx ((reduce.red.sublist.map Prod.fst).subset hx')
  refine ⟨mk L₁, mk L₂, cond b 1 (-1), by cases b <;> simp, ?_,
    hsub L₁ (List.count_eq_zero.mp (by omega)), hsub L₂ (List.count_eq_zero.mp (by omega))⟩
  have hx : mk [(x, b)] = of x ^ cond b (1 : ℤ) (-1) := by
    cases b <;> simp [of, inv_mk, invRev]
  rw [← mk_toWord (x := w₀), hL, ← hx, mul_mk, mul_mk]
  simp

/-- **Private-letter elimination, occurrence form.** If `x` occurs exactly once in `w₀` and in no
member of `w`, the family `w` with `w₀` added is free iff `w` is free. -/
theorem free_option_iff_of_count {w : ι → FreeGroup α} {w₀ : FreeGroup α} {x : α}
    (hwx : ∀ i, x ∉ letters (w i)) (h : (letters w₀).count x = 1) :
    (Free fun o : Option ι => o.elim w₀ w) ↔ Free w := by
  obtain ⟨u, u', ε, hε, rfl, hu, hu'⟩ := exists_split_of_count h
  exact free_option_private_iff hwx hu hu' hε

/-- Private-letter elimination on a finite subfamily: if the members of `T` other than `i₀` are
free and `w i₀ = u x^ε u'` with `x` private, the members of `T` are free. -/
theorem free_of_free_erase [DecidableEq ι] {w : ι → FreeGroup α} {T : Finset ι} {i₀ : ι}
    (hw : Free fun j : ↥(T.erase i₀) => w j) {x : α}
    (hwx : ∀ i ∈ T, i ≠ i₀ → x ∉ letters (w i)) {u u' : FreeGroup α} (hu : x ∉ letters u)
    (hu' : x ∉ letters u') {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (h0 : w i₀ = u * of x ^ ε * u') :
    Free fun j : ↥T => w j := by
  have h := free_option_private hw
    (fun j => hwx j (Finset.mem_of_mem_erase j.2) (Finset.ne_of_mem_erase j.2)) hu hu' hε
  let e : ↥T → Option ↥(T.erase i₀) := fun j =>
    if h : (j : ι) = i₀ then none else some ⟨j, Finset.mem_erase.mpr ⟨h, j.2⟩⟩
  have he : Function.Injective e := by
    intro j k hjk
    by_cases h1 : (j : ι) = i₀ <;> by_cases h2 : (k : ι) = i₀
    · exact Subtype.ext (h1.trans h2.symm)
    · simp [e, h1, h2] at hjk
    · simp [e, h1, h2] at hjk
    · simp only [e, h1, h2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hjk
      exact Subtype.ext hjk
  convert h.comp he using 1
  funext j
  simp only [Function.comp, e]
  split_ifs with hj
  · rw [hj, h0]; rfl
  · rfl

end Private

/-! ## Fact 2: lines with private letters, together with `z_v` -/

section FactTwo

variable {α ι : Type*}

/-- Every nonempty finite subfamily of lines has a line with a letter `≠ v` occurring in no other
line of the subfamily. -/
def PrivateLetters (ℓ : ι → Fin 3 → α) (v : α) : Prop :=
  ∀ S : Finset ι, S.Nonempty → ∃ i ∈ S, ∃ k, ℓ i k ≠ v ∧ ∀ j ∈ S, j ≠ i → ∀ k', ℓ j k' ≠ ℓ i k

variable [DecidableEq α]

/-- The letters of a line word are among its three letters. -/
theorem letters_lineWord {ℓ : Fin 3 → α} {x : α} (hx : x ∈ letters (lineWord ℓ)) :
    ∃ k, ℓ k = x := by
  unfold lineWord at hx
  rcases letters_mul hx with h | h
  · rcases letters_mul h with h | h
    · rw [letters_of, List.mem_singleton] at h; exact ⟨0, h.symm⟩
    · rw [letters_of, List.mem_singleton] at h; exact ⟨1, h.symm⟩
  · rw [letters_of, List.mem_singleton] at h; exact ⟨2, h.symm⟩

/-- A line with distinct letters is `u ℓ_k u'` with `ℓ_k` neither in `u` nor in `u'`. -/
theorem lineWord_split {ℓ : Fin 3 → α} (hℓ : Function.Injective ℓ) (k : Fin 3) :
    ∃ u u' : FreeGroup α, lineWord ℓ = u * of (ℓ k) ^ (1 : ℤ) * u' ∧ ℓ k ∉ letters u ∧
      ℓ k ∉ letters u' := by
  have hne : ∀ a b : Fin 3, a ≠ b → ℓ a ∉ letters (of (ℓ b)) := fun a b h e => by
    rw [letters_of, List.mem_singleton] at e; exact h (hℓ e)
  fin_cases k
  · exact ⟨1, of (ℓ 1) * of (ℓ 2), by simp [lineWord, mul_assoc], by simp,
      not_mem_letters_mul (hne 0 1 (by decide)) (hne 0 2 (by decide))⟩
  · exact ⟨of (ℓ 0), of (ℓ 2), by simp [lineWord], hne 1 0 (by decide), hne 1 2 (by decide)⟩
  · exact ⟨of (ℓ 0) * of (ℓ 1), 1, by simp [lineWord],
      not_mem_letters_mul (hne 2 0 (by decide)) (hne 2 1 (by decide)), by simp⟩

/-- Fact 2 on every finite set of indices `T ⊆ Option ι` (`none` stands for `z_v`). -/
theorem free_lines_finset {ℓ : ι → Fin 3 → α} (hℓ : ∀ i, Function.Injective (ℓ i)) {v : α}
    (h : PrivateLetters ℓ v) (T : Finset (Option ι)) :
    Free fun o : ↥T => Option.elim (o : Option ι) (of v) fun i => lineWord (ℓ i) := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hS : (Finset.eraseNone T).Nonempty
    · obtain ⟨i, hi, k, hkv, hpriv⟩ := h _ hS
      have hiT : some i ∈ T := Finset.mem_eraseNone.mp hi
      obtain ⟨u, u', hsplit, hu, hu'⟩ := lineWord_split (hℓ i) k
      refine free_of_free_erase (w := fun o => Option.elim o (of v) fun i => lineWord (ℓ i))
        (ih _ (Finset.erase_ssubset hiT)) ?_ hu hu' (Or.inl rfl) hsplit
      rintro (_ | j) hj hji
      · simpa using hkv
      · intro hx
        obtain ⟨k', hk'⟩ := letters_lineWord hx
        exact hpriv j (Finset.mem_eraseNone.mpr hj) (fun e => hji (e ▸ rfl)) k' hk'
    · have hsub : ∀ o ∈ T, o = none := by
        rintro (_ | j) hj
        · rfl
        · exact absurd ⟨j, Finset.mem_eraseNone.mpr hj⟩ hS
      have : (fun o : ↥T => Option.elim (o : Option ι) (of v) fun i => lineWord (ℓ i)) =
          fun _ => of v := by
        funext o; rw [hsub o o.2]; rfl
      rw [this]
      exact free_of_injective (e := fun _ : ↥T => v)
        fun a b _ => Subtype.ext ((hsub a a.2).trans (hsub b b.2).symm)

/-- **Fact 2.** Finitely many lines with distinct letters satisfying `PrivateLetters ℓ v`,
together with the letter `z_v`, form a free family. -/
theorem free_lines_of_privateLetters [Finite ι] {ℓ : ι → Fin 3 → α}
    (hℓ : ∀ i, Function.Injective (ℓ i)) {v : α} (h : PrivateLetters ℓ v) :
    Free fun o : Option ι => Option.elim o (of v) fun i => lineWord (ℓ i) := by
  have := Fintype.ofFinite ι
  exact (free_lines_finset hℓ h Finset.univ).comp (e := fun o => ⟨o, Finset.mem_univ o⟩)
    fun a b h => congrArg Subtype.val h

/-- **The count of Fact 2.** For lines with distinct letters, if every finite subfamily of `t'`
lines touches at least `2t'` variables, every nonempty subfamily has a line with a private letter
`≠ v`. -/
theorem privateLetters_of_card {ℓ : ι → Fin 3 → α} (hℓ : ∀ i, Function.Injective (ℓ i))
    (v : α)
    (hcard : ∀ S : Finset ι, 2 * S.card ≤ (S.biUnion fun i => Finset.univ.image (ℓ i)).card) :
    PrivateLetters ℓ v := by
  classical
  intro S hS
  by_contra hno
  push Not at hno
  set U := S.biUnion fun i => Finset.univ.image (ℓ i) with hU
  let deg : α → ℕ := fun a => (S.filter fun i => a ∈ Finset.univ.image (ℓ i)).card
  have hsum : ∑ a ∈ U, deg a = 3 * S.card := by
    have h3 : ∀ i ∈ S, ∑ a ∈ U, (if a ∈ Finset.univ.image (ℓ i) then 1 else 0) = 3 := by
      intro i hi
      rw [Finset.sum_boole, Nat.cast_id]
      have : U.filter (· ∈ Finset.univ.image (ℓ i)) = Finset.univ.image (ℓ i) := by
        ext a
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro ha
        exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩
      rw [this, Finset.card_image_of_injective _ (hℓ i)]
      simp
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl h3]
    simp [mul_comm]
  have hlow : ∀ a ∈ U, 2 ≤ deg a + if a = v then 1 else 0 := by
    intro a ha
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hai
    have h1 : 1 ≤ deg a := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hai⟩⟩
    by_cases hav : a = v
    · simp only [hav, ↓reduceIte] at h1 ⊢
      omega
    · obtain ⟨j, hj, hji, k', hk'⟩ := hno i hi k (hk ▸ hav)
      have hsub : {i, j} ⊆ S.filter fun i => a ∈ Finset.univ.image (ℓ i) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨hi, hai⟩
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_filter.mpr ⟨hj, Finset.mem_image.mpr ⟨k', Finset.mem_univ _,
            hk'.trans hk⟩⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hji)] at this
      simp only [hav, ↓reduceIte]
      omega
  have h2 : 2 * U.card ≤ 3 * S.card + 1 := by
    calc 2 * U.card = ∑ a ∈ U, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ U, (deg a + if a = v then 1 else 0) := Finset.sum_le_sum hlow
      _ = ∑ a ∈ U, deg a + (if v ∈ U then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      _ ≤ 3 * S.card + 1 := by rw [hsum]; split_ifs <;> omega
  have h1 := hcard S
  rw [← hU] at h1
  have hS1 : S.card = 1 := by have := hS.card_pos; omega
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
  have hU3 : U.card = 3 := by simp [U, Finset.card_image_of_injective _ (hℓ i)]
  omega

/-- **Fact 2, counting form.** Finitely many lines with distinct letters, every subfamily of `t'`
of which touches at least `2t'` variables, together with `z_v`, form a free family. -/
theorem free_lines_of_card [Finite ι] {ℓ : ι → Fin 3 → α} (hℓ : ∀ i, Function.Injective (ℓ i))
    (v : α)
    (hcard : ∀ S : Finset ι, 2 * S.card ≤ (S.biUnion fun i => Finset.univ.image (ℓ i)).card) :
    Free fun o : Option ι => Option.elim o (of v) fun i => lineWord (ℓ i) :=
  free_lines_of_privateLetters hℓ (privateLetters_of_card hℓ v hcard)

end FactTwo

/-! ## The small lemma: words of length 2 or 3 under (L1)–(L3) -/

section SmallLemma

variable {α ι : Type*}

/-- The reduced word of `word23 a m c` (`true`) and of its inverse (`false`). -/
def seg23 (a : α) (m : Option α) (c : α) : Bool → List (α × Bool)
  | true => (a, true) :: (m.toList.map (·, true) ++ [(c, true)])
  | false => (c, false) :: (m.toList.map (·, false) ++ [(a, false)])

/-- The first letter of `seg23 a m c b`. -/
def hd23 (a : α) (c : α) : Bool → α × Bool
  | true => (a, true)
  | false => (c, false)

/-- The second letter of `seg23 a m c b`. -/
def sd23 (a : α) (m : Option α) (c : α) : Bool → α × Bool
  | true => (m.getD c, true)
  | false => (m.getD a, false)

/-- The penultimate letter of `seg23 a m c b`. -/
def pn23 (a : α) (m : Option α) (c : α) : Bool → α × Bool
  | true => (m.getD a, true)
  | false => (m.getD c, false)

/-- The last letter of `seg23 a m c b`. -/
def lt23 (a : α) (c : α) : Bool → α × Bool
  | true => (c, true)
  | false => (a, false)

/-- `seg23 a m c b` without its last two letters. -/
def init23 (a : α) (m : Option α) (c : α) (b : Bool) : List (α × Bool) :=
  m.elim [] fun _ => [hd23 a c b]

theorem mk_seg23 (a : α) (m : Option α) (c : α) (b : Bool) :
    mk (seg23 a m c b) = cond b (word23 a m c) (word23 a m c)⁻¹ := by
  cases m <;> cases b <;> simp [seg23, word23, of, mul_mk, inv_mk, invRev]

theorem isReduced_seg23 (a : α) (m : Option α) (c : α) (b : Bool) : IsReduced (seg23 a m c b) := by
  cases m <;> cases b <;> simp [seg23, isReduced_cons_cons, IsReduced.singleton]

theorem seg23_eq_init (a : α) (m : Option α) (c : α) (b : Bool) :
    seg23 a m c b = init23 a m c b ++ [pn23 a m c b, lt23 a c b] := by
  cases m <;> cases b <;> rfl

theorem seg23_eq_hd (a : α) (m : Option α) (c : α) (b : Bool) :
    ∃ r, seg23 a m c b = hd23 a c b :: sd23 a m c b :: r := by
  cases m <;> cases b <;> exact ⟨_, rfl⟩

theorem init23_some (a x c : α) (b : Bool) :
    init23 a (some x) c b ++ [pn23 a (some x) c b] = [hd23 a c b, sd23 a (some x) c b] := by
  cases b <;> rfl

theorem init23_none (a c : α) (b : Bool) :
    init23 a none c b ++ [pn23 a none c b] = [hd23 a c b] := by
  cases b <;> rfl

section Invariant

variable [DecidableEq α]

/-- **The survival invariant.** Under (C1)–(C3), the reduced word of a reduced product of words
`word23` and their inverses, with first factor `p`, begins with the first letter of `p`, followed
by the second letter of `p` or, when `p` is short, by a letter of the opposite sign. -/
theorem toWord_lift_word23 {fa la : ι → α} {mi : ι → Option α}
    (hC1 : ∀ i j, i ≠ j → la i = la j → (mi i).getD (fa i) ≠ (mi j).getD (fa j))
    (hC2 : ∀ i j, i ≠ j → fa i = fa j → (mi i).getD (la i) ≠ (mi j).getD (la j))
    (hC3 : ∀ i j, i ≠ j → mi i = none → mi j = none → la i ≠ la j ∧ fa i ≠ fa j)
    (p : ι × Bool) (L : List (ι × Bool)) (hL : IsReduced (p :: L)) :
    ∃ y₂ rest, (lift (fun i => word23 (fa i) (mi i) (la i)) (mk (p :: L))).toWord =
      hd23 (fa p.1) (la p.1) p.2 :: y₂ :: rest ∧
      (y₂ = sd23 (fa p.1) (mi p.1) (la p.1) p.2 ∨ (mi p.1 = none ∧ y₂.2 = !p.2)) := by
  induction L generalizing p with
  | nil =>
    obtain ⟨r, hr⟩ := seg23_eq_hd (fa p.1) (mi p.1) (la p.1) p.2
    refine ⟨_, r, ?_, Or.inl rfl⟩
    rw [← hr]
    apply toWord_eq_of_isReduced (isReduced_seg23 _ _ _ _)
    rw [lift_mk_cons, ← mk_seg23]; simp
  | cons q L ih =>
    rw [isReduced_cons_cons] at hL
    obtain ⟨y₂, rest, hW, hy₂⟩ := ih q hL.2
    have hWred : IsReduced (hd23 (fa q.1) (la q.1) q.2 :: y₂ :: rest) := hW ▸ isReduced_toWord
    have hz : lift (fun i => word23 (fa i) (mi i) (la i)) (mk (q :: L)) =
        mk (hd23 (fa q.1) (la q.1) q.2 :: y₂ :: rest) := by rw [← hW, mk_toWord]
    rw [lift_mk_cons, hz, ← mk_seg23, mul_mk]
    obtain ⟨i, s⟩ := p
    obtain ⟨j, t⟩ := q
    simp only at hL hWred hy₂ ⊢
    by_cases hc : hd23 (fa j) (la j) t = ((lt23 (fa i) (la i) s).1, !(lt23 (fa i) (la i) s).2)
    · -- one letter cancels at the junction
      have hts : t = !s := by cases s <;> cases t <;> simp_all [hd23, lt23]
      have hne : i ≠ j := fun e => by
        have := hL.1 e
        rw [hts] at this
        cases s <;> simp at this
      have K : ((pn23 (fa i) (mi i) (la i) s).1 = y₂.1 →
          (pn23 (fa i) (mi i) (la i) s).2 = y₂.2) ∧ (mi i = none → y₂.2 = !s) := by
        subst hts
        cases s
        · simp only [hd23, lt23, Bool.not_false, Prod.mk.injEq, and_true] at hc
          rcases hy₂ with rfl | ⟨hj, hy⟩
          · exact ⟨fun h => absurd h (hC2 i j hne hc.symm), fun _ => rfl⟩
          · refine ⟨fun _ => by simp [pn23, hy], fun hi => ?_⟩
            exact absurd hc.symm (hC3 i j hne hi hj).2
        · simp only [hd23, lt23, Bool.not_true, Prod.mk.injEq, and_true] at hc
          rcases hy₂ with rfl | ⟨hj, hy⟩
          · exact ⟨fun h => absurd h (hC1 i j hne hc.symm), fun _ => rfl⟩
          · refine ⟨fun _ => by simp [pn23, hy], fun hi => ?_⟩
            exact absurd hc.symm (hC3 i j hne hi hj).1
      have hred1 : IsReduced (init23 (fa i) (mi i) (la i) s ++ [pn23 (fa i) (mi i) (la i) s]) :=
        (isReduced_seg23 (fa i) (mi i) (la i) s).infix
          ⟨[], [lt23 (fa i) (la i) s], by rw [seg23_eq_init]; simp⟩
      have hred2 : IsReduced (y₂ :: rest) := (isReduced_cons_cons.mp hWred).2
      have hcan : mk (seg23 (fa i) (mi i) (la i) s ++ hd23 (fa j) (la j) t :: y₂ :: rest) =
          mk ((init23 (fa i) (mi i) (la i) s ++ [pn23 (fa i) (mi i) (la i) s]) ++
            y₂ :: rest) := by
        rw [seg23_eq_init, hc]
        simpa using mk_cancel (init23 (fa i) (mi i) (la i) s ++ [pn23 (fa i) (mi i) (la i) s])
          (y₂ :: rest) (lt23 (fa i) (la i) s).1 (lt23 (fa i) (la i) s).2
      have hres : IsReduced ((init23 (fa i) (mi i) (la i) s ++ [pn23 (fa i) (mi i) (la i) s]) ++
          y₂ :: rest) :=
        hred1.append hred2 (by simpa using K.1)
      rw [toWord_eq_of_isReduced hres hcan.symm]
      rcases hmi : mi i with _ | x
      · rw [hmi] at hres K
        refine ⟨y₂, rest, by rw [init23_none]; rfl, Or.inr ⟨rfl, K.2 rfl⟩⟩
      · exact ⟨sd23 (fa i) (some x) (la i) s, y₂ :: rest, by rw [init23_some]; rfl, Or.inl rfl⟩
    · -- no cancellation at the junction
      obtain ⟨r, hr⟩ := seg23_eq_hd (fa i) (mi i) (la i) s
      refine ⟨sd23 (fa i) (mi i) (la i) s, r ++ hd23 (fa j) (la j) t :: y₂ :: rest, ?_,
        Or.inl rfl⟩
      apply toWord_eq_of_isReduced _ (by rw [hr]; rfl)
      rw [← List.cons_append, ← List.cons_append, ← hr]
      refine (isReduced_seg23 _ _ _ _).append hWred ?_
      rw [seg23_eq_init]
      simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some_or, Option.mem_def, Option.some.injEq, List.head?_cons, forall_eq']
      intro h
      by_contra h'
      exact hc (Prod.ext h.symm (by cases hb : (lt23 (fa i) (la i) s).2 <;> simp_all))

end Invariant

/-- **The small lemma.** Words of length 2 or 3, `word23 (fa i) (mi i) (la i)`, are free under
(L1) two distinct long words share neither the pair at positions `(0, 1)` nor at `(1, 2)`,
(L2) no long word starts or ends with a short word, and
(L3) two distinct short words share neither their first nor their last letter. -/
theorem free_word23 {fa la : ι → α} {mi : ι → Option α}
    (hL1 : ∀ i j b b', mi i = some b → mi j = some b' →
      (fa i = fa j ∧ b = b') ∨ (b = b' ∧ la i = la j) → i = j)
    (hL2 : ∀ i j b, mi i = some b → mi j = none →
      ¬(fa i = fa j ∧ b = la j) ∧ ¬(b = fa j ∧ la i = la j))
    (hL3 : ∀ i j, mi i = none → mi j = none → fa i = fa j ∨ la i = la j → i = j) :
    Free fun i => word23 (fa i) (mi i) (la i) := by
  classical
  have hC1 : ∀ i j, i ≠ j → la i = la j → (mi i).getD (fa i) ≠ (mi j).getD (fa j) := by
    intro i j hij hl he
    rcases hi : mi i with _ | b <;> rcases hj : mi j with _ | b' <;>
      simp only [hi, hj, Option.getD_none, Option.getD_some] at he
    · exact hij (hL3 i j hi hj (Or.inr hl))
    · exact (hL2 j i b' hj hi).2 ⟨he.symm, hl.symm⟩
    · exact (hL2 i j b hi hj).2 ⟨he, hl⟩
    · exact hij (hL1 i j b b' hi hj (Or.inr ⟨he, hl⟩))
  have hC2 : ∀ i j, i ≠ j → fa i = fa j → (mi i).getD (la i) ≠ (mi j).getD (la j) := by
    intro i j hij hf he
    rcases hi : mi i with _ | b <;> rcases hj : mi j with _ | b' <;>
      simp only [hi, hj, Option.getD_none, Option.getD_some] at he
    · exact hij (hL3 i j hi hj (Or.inl hf))
    · exact (hL2 j i b' hj hi).1 ⟨hf.symm, he.symm⟩
    · exact (hL2 i j b hi hj).1 ⟨hf, he⟩
    · exact hij (hL1 i j b b' hi hj (Or.inl ⟨hf, he⟩))
  have hC3 : ∀ i j, i ≠ j → mi i = none → mi j = none → la i ≠ la j ∧ fa i ≠ fa j :=
    fun i j hij hi hj =>
      ⟨fun h => hij (hL3 i j hi hj (Or.inr h)), fun h => hij (hL3 i j hi hj (Or.inl h))⟩
  refine free_iff.mpr fun g hg => ?_
  by_contra hne
  obtain ⟨p, L, hpL⟩ := List.exists_cons_of_ne_nil (mt toWord_eq_nil_iff.mp hne)
  obtain ⟨y₂, rest, h, -⟩ := toWord_lift_word23 hC1 hC2 hC3 p L (hpL ▸ isReduced_toWord)
  rw [← hpL, mk_toWord, hg, toWord_one] at h
  exact List.cons_ne_nil _ _ h.symm

end SmallLemma

/-! ## The free basis under (L1) and the host-map outputs -/

section L1

variable {α ι : Type*}

/-- **Free basis under (L1).** Positive words of length 3 such that no two distinct words share
the ordered pair of letters at positions `(0, 1)`, nor at positions `(1, 2)`, are free. -/
theorem free_lineWord_of_L1 (ℓ : ι → Fin 3 → α)
    (h01 : ∀ i j, ℓ i 0 = ℓ j 0 → ℓ i 1 = ℓ j 1 → i = j)
    (h12 : ∀ i j, ℓ i 1 = ℓ j 1 → ℓ i 2 = ℓ j 2 → i = j) :
    Free fun i => lineWord (ℓ i) :=
  free_word23 (fa := fun i => ℓ i 0) (mi := fun i => some (ℓ i 1)) (la := fun i => ℓ i 2)
    (fun i j b b' hb hb' h => by
      simp only [Option.some.injEq] at hb hb'
      subst hb hb'
      rcases h with ⟨h0, h1⟩ | ⟨h1, h2⟩
      exacts [h01 i j h0 h1, h12 i j h1 h2])
    (fun _ _ _ _ hj => by simp at hj) (fun _ _ hi => by simp at hi)

/-- **The host-map outputs under (L1).** If no two constraints share an aligned pair at positions
`(0, 1)` or `(1, 2)`, the outputs `Y_c = z_{W c 0} z_{W c 1} z_{W c 2}` form a free family. -/
theorem free_hostMap_outputs_of_L1 {n m : ℕ} (W : Fin m → Fin 3 → Fin n)
    (h01 : ∀ c d, W c 0 = W d 0 → W c 1 = W d 1 → c = d)
    (h12 : ∀ c d, W c 1 = W d 1 → W c 2 = W d 2 → c = d) :
    Free fun c => of (W c 0) * of (W c 1) * of (W c 2) :=
  free_lineWord_of_L1 W h01 h12

/-- The same, with the outputs written as `F_H` evaluated at the generators. -/
theorem free_hostMap_of_L1 {n m : ℕ} (W : Fin m → Fin 3 → Fin n)
    (h01 : ∀ c d, W c 0 = W d 0 → W c 1 = W d 1 → c = d)
    (h12 : ∀ c d, W c 1 = W d 1 → W c 2 = W d 2 → c = d) :
    Free (HostMap.hostMap W (of : Fin n → FreeGroup (Fin n))) :=
  free_hostMap_outputs_of_L1 W h01 h12

end L1

end FreeFamily

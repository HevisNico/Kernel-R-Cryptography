import AffineSelect

/-! # Lemma 3.2‴(G): constraints off short Berge cycles, and the triple `F`

Context. Referee R13's lemma (G), to be Lemma 3.2‴(G) of HOST-MAP §3.2‴, is the combinatorial
input of a conditioning step: for a constraint `j` that lies on no Berge 2-cycle and no Berge
3-cycle, and a variable `d` of another constraint `ℓ` with `d ∉ vars(j)`, it produces a set `F`
of three variables (two of `j`, and `d`) that every constraint other than `j` reads at most once.
This file, by collaborator LG, formalises the lemma, a selection count for such sets, and
examples showing that the hypotheses can be met and cannot be dropped. It reuses
`AffineSelect.vars`, `AffineSelect.Meet`, `AffineSelect.occ`, `AffineSelect.MaxDeg`,
`AffineSelect.exists_independent_subset` and `HostMap.Simple`.

Setting. A host has `m` constraints over `n` variables with scopes `W : Fin m → Fin 3 → Fin n`;
`vars W j` is the variable set of `j` (the image of `W j`), and `i` reads `v` when
`v ∈ vars W i`. "Three distinct variables per constraint" is `Function.Injective (W j)`, the
first component of `HostMap.Simple`.
- `InB2 W j` (a Berge 2-cycle through `j`): some constraint `i ≠ j` has
  `|vars(i) ∩ vars(j)| ≥ 2`; `inB2_iff` : equivalently `i ≠ j` and distinct `x, y` lie in both.
- `Cycle3 W j` (a Berge 3-cycle through `j`): constraints `i ≠ i'`, both `≠ j`, and pairwise
  distinct variables `x, y, z` with `x ∈ vars(j) ∩ vars(i)`, `y ∈ vars(i) ∩ vars(i')`,
  `z ∈ vars(i') ∩ vars(j)`; `Cycle3.exists_meet` : two distinct constraints other than `j` then
  meet `j`. `InB3 W j := InB2 W j ∨ Cycle3 W j`. `InB2` and `InB3` are the memberships in R13's
  sets `B₂ ⊆ B₃`.
- `Anchor W j d w` : `w ∈ vars(j)`, and every constraint `i` through `d` meets `vars(j)` in `w`
  only (for every `x ∈ vars(i) ∩ vars(j)`, `x = w`).
- `triple W j w d := (vars(j) \ {w}) ∪ {d}`, R13's `F`.
- `readers W F` : the constraints reading a variable of `F`; `Conflict W F F'` : some constraint
  reads a variable of `F` and a variable of `F'`.

Main statements
1. (G1) `card_inter_le_one` : if `¬ InB2 W j`, every constraint `i ≠ j` has
   `|vars(i) ∩ vars(j)| ≤ 1`; `eq_of_not_inB2` : the pointwise form.
2. (G2) `eq_of_not_inB3` : if `¬ InB3 W j` and `d ∉ vars(j)`, two constraints through `d` (equal
   or not) can meet `vars(j)` only in one and the same variable. **`exists_anchor`** : hence some
   `w` anchors `d` at `j` (if no constraint through `d` meets `j`, `w := W j 0`).
3. (G3) For `w` anchoring `d` at `j` and `F = triple W j w d`: `inter_triple_of_mem` : every
   constraint `ℓ` through `d` has `vars(ℓ) ∩ F = {d}`; **`card_inter_triple_le_one`** : if also
   `¬ InB2 W j`, every constraint `i ≠ j` reads at most one variable of `F`. `card_triple` :
   `|F| = 3` when the scope of `j` is injective and `w ∈ vars(j)`, `d ∉ vars(j)`
   (`card_triple_le` : `|F| ≤ 3` without injectivity).
4. (G4) `inter_triple_self` : `vars(j) ∩ F = vars(j) \ {w}`; `card_inter_triple_self` : `j`
   reads exactly two variables of `F`.
5. **`exists_triple`** (Lemma 3.2‴(G) in one statement) : if the scope of `j` is injective,
   `¬ InB3 W j`, `d ∈ vars(ℓ)` and `d ∉ vars(j)`, then some `w ∈ vars(j)` gives
   `F = (vars(j) \ {w}) ∪ {d}` with `|F| = 3`, `vars(ℓ) ∩ F = {d}`, `vars(j) ∩ F = vars(j) \ {w}`
   of size `2`, and `|vars(i) ∩ F| ≤ 1` for every `i ≠ j`. `exists_triple_of_simple` : the same
   on a simple host. `ne_of_mem_of_notMem` : the hypotheses force `ℓ ≠ j`.
6. (G5) Selection count, mirroring `AffineSelect.card_closeNbhd_le`. `card_readers_le` : on a
   host of maximum degree `Δ`, at most `|F| Δ` constraints read `F` (`card_readers_le_three` :
   `3Δ` when `|F| ≤ 3`). `card_conflict_le` : for a family `(F_u)_{u ∈ U}` in which every
   variable lies in at most `K` of the sets, at most `9ΔK` units `u` conflict with a fixed `F` of
   size `≤ 3`; `exists_select_units` : some `C ⊆ U`, pairwise non-conflicting, has
   `|U| ≤ (9ΔK + 1)|C|`. For triples: `card_filter_mem_triple_le` : if the units are constraints
   `j ∈ U` with triples `triple W j (w j) (d j)`, and at most `L` units share the same `d j`,
   then `K = Δ + L` works; `exists_select_triples` : the selection with `9Δ(Δ + L) + 1`.
   Conditioning: `reads_unique` : in a pairwise non-conflicting family every constraint reads at
   most one member; `disjoint_triple_of_not_conflict` (from `disjoint_of_not_conflict`) :
   non-conflicting triples are disjoint.
7. (G6) Non-vacuity and sharpness. `simple_of_vars` : injective scopes and distinct variable
   sets give `HostMap.Simple`. `treeHost` (`j = (0, 1, 2)`, `ℓ = (2, 3, 4)`, `(3, 5, 6)`) :
   **`treeHost_nonvacuous`** : it is simple, `¬ InB3 treeHost 0`, and `d = 3 ∈ vars(ℓ) \ vars(j)`;
   `treeHost_triple` : `w = 2` anchors `3`, and `F = {0, 1, 3}`. `twoCycleHost`
   (`(0, 1, 2)`, `(0, 1, 3)`) and `triangleHost` (`(0, 1, 2)`, `(0, 3, 4)`, `(3, 2, 5)`) :
   `twoCycleHost_sharp` (a 2-cycle and no 3-cycle) and `triangleHost_sharp` (a 3-cycle and no
   2-cycle) : both simple, `d = 3 ∈ vars(ℓ) \ vars(j)`, no anchor exists, and no `w ∈ vars(j)`
   makes every constraint `i ≠ j` read at most one variable of `F`; so neither half of
   `¬ InB3 W j` can be dropped from (G2) or (G3).

Comparison with the paper. This is referee R13's lemma (G), to be HOST-MAP §3.2‴, Lemma 3.2‴(G),
with R13's definitions of Berge 2- and 3-cycles and of `F`.
- (G1)–(G4) need neither simplicity nor injective scopes; injectivity of the scope of `j` (three
  distinct variables) is used only for `|F| = 3` and `|vars(j) ∩ F| = 2`.
- (G2) is stated with `d ∉ vars(j)` only: the constraint `ℓ` is not needed there, and the
  hypothesis `ℓ ≠ j` of the paper follows from `d ∈ vars(ℓ) \ vars(j)`. (G3) holds for every
  constraint `ℓ` through `d` at once, and its bound `≤ 1` covers `ℓ` as well.
- (G5) goes beyond lemma (G): it is the count for selecting units. The hypothesis "distinct
  units have distinct sets" alone does not bound the number of conflicting units: with one
  constraint reading `a ∈ F` and `v`, the sets `{v, p_k, q_k}` (`k ≤ N`) are distinct and all
  conflict with `F`, at `Δ = 1`. The bound therefore assumes that every variable lies in at most
  `K` of the sets; for triples this follows from a bound `L` on the number of units sharing the
  same `d`.
- Not formalised: the conditioning step of §3.2‴ itself (fixing the variables outside the
  selected triples and the factorisation of the conditional expectation), and any probabilistic
  statement on Berge cycles in random hosts.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace BergeLocal

open Finset AffineSelect

variable {n m : ℕ}

/-! ## Berge 2- and 3-cycles -/

section Cycles

/-- A Berge 2-cycle through `j`: some constraint `i ≠ j` shares at least two variables with
`j`. -/
def InB2 (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Prop :=
  ∃ i, i ≠ j ∧ 2 ≤ (vars W i ∩ vars W j).card

/-- A Berge 3-cycle through `j`: constraints `i ≠ i'`, both different from `j`, and pairwise
distinct variables `x ∈ vars(j) ∩ vars(i)`, `y ∈ vars(i) ∩ vars(i')`, `z ∈ vars(i') ∩ vars(j)`. -/
def Cycle3 (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Prop :=
  ∃ i i' : Fin m, ∃ x y z : Fin n, i ≠ i' ∧ i ≠ j ∧ i' ≠ j ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
    x ∈ vars W j ∧ x ∈ vars W i ∧ y ∈ vars W i ∧ y ∈ vars W i' ∧ z ∈ vars W i' ∧
    z ∈ vars W j

/-- `j` lies on a Berge 2-cycle or on a Berge 3-cycle. -/
def InB3 (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Prop :=
  InB2 W j ∨ Cycle3 W j

instance (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Decidable (InB2 W j) := by
  unfold InB2; infer_instance

instance (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Decidable (Cycle3 W j) := by
  unfold Cycle3; infer_instance

instance (W : Fin m → Fin 3 → Fin n) (j : Fin m) : Decidable (InB3 W j) := by
  unfold InB3; infer_instance

/-- A Berge 2-cycle through `j`, with the two shared variables named. -/
theorem inB2_iff {W : Fin m → Fin 3 → Fin n} {j : Fin m} :
    InB2 W j ↔ ∃ i x y, i ≠ j ∧ x ≠ y ∧ x ∈ vars W i ∧ x ∈ vars W j ∧ y ∈ vars W i ∧
      y ∈ vars W j := by
  constructor
  · rintro ⟨i, hij, h⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h
    obtain ⟨hxi, hxj⟩ := mem_inter.1 hx
    obtain ⟨hyi, hyj⟩ := mem_inter.1 hy
    exact ⟨i, x, y, hij, hxy, hxi, hxj, hyi, hyj⟩
  · rintro ⟨i, x, y, hij, hxy, hxi, hxj, hyi, hyj⟩
    exact ⟨i, hij, one_lt_card.2 ⟨x, mem_inter.2 ⟨hxi, hxj⟩, y, mem_inter.2 ⟨hyi, hyj⟩, hxy⟩⟩

/-- A Berge 3-cycle through `j` contains two distinct constraints other than `j` meeting `j`. -/
theorem Cycle3.exists_meet {W : Fin m → Fin 3 → Fin n} {j : Fin m} (h : Cycle3 W j) :
    ∃ i i', i ≠ i' ∧ i ≠ j ∧ i' ≠ j ∧ Meet W i j ∧ Meet W i' j := by
  obtain ⟨i, i', x, -, z, hii', hij, hi'j, -, -, -, hxj, hxi, -, -, hzi', hzj⟩ := h
  exact ⟨i, i', hii', hij, hi'j, meet_of_mem hxi hxj, meet_of_mem hzi' hzj⟩

end Cycles

/-! ## Lemma 3.2‴(G) -/

section Local

variable {W : Fin m → Fin 3 → Fin n}

/-- **(G1)** Off Berge 2-cycles, every other constraint meets `vars(j)` in at most one
variable. -/
theorem card_inter_le_one {j i : Fin m} (h : ¬ InB2 W j) (hij : i ≠ j) :
    (vars W i ∩ vars W j).card ≤ 1 := by
  by_contra h'
  exact h ⟨i, hij, by omega⟩

/-- (G1), pointwise: two variables shared by `j` and a constraint `i ≠ j` are equal. -/
theorem eq_of_not_inB2 {j i : Fin m} {x y : Fin n} (h : ¬ InB2 W j) (hij : i ≠ j)
    (hxi : x ∈ vars W i) (hxj : x ∈ vars W j) (hyi : y ∈ vars W i) (hyj : y ∈ vars W j) :
    x = y :=
  card_le_one.1 (card_inter_le_one h hij) x (mem_inter.2 ⟨hxi, hxj⟩) y (mem_inter.2 ⟨hyi, hyj⟩)

/-- A constraint through a variable `d ∉ vars(j)` is not `j`. -/
theorem ne_of_mem_of_notMem {j ℓ : Fin m} {d : Fin n} (hℓ : d ∈ vars W ℓ)
    (hd : d ∉ vars W j) : ℓ ≠ j := by
  rintro rfl
  exact hd hℓ

/-- **(G2), pointwise.** Off Berge 2- and 3-cycles, for `d ∉ vars(j)`, two constraints `i, i'`
through `d` (equal or not) meet `vars(j)` in the same variable: a 2-cycle if `i = i'`, the
3-cycle `(j, i, i')` with the variables `x, d, x'` otherwise. -/
theorem eq_of_not_inB3 {j i i' : Fin m} {d x x' : Fin n} (h : ¬ InB3 W j) (hd : d ∉ vars W j)
    (hi : d ∈ vars W i) (hi' : d ∈ vars W i') (hxi : x ∈ vars W i) (hxj : x ∈ vars W j)
    (hxi' : x' ∈ vars W i') (hxj' : x' ∈ vars W j) : x = x' := by
  by_contra hne
  have hij := ne_of_mem_of_notMem hi hd
  have hi'j := ne_of_mem_of_notMem hi' hd
  by_cases hii' : i = i'
  · subst hii'
    exact h (Or.inl (inB2_iff.2 ⟨i, x, x', hij, hne, hxi, hxj, hxi', hxj'⟩))
  · have hxd : x ≠ d := by
      rintro rfl
      exact hd hxj
    have hdx' : d ≠ x' := by
      rintro rfl
      exact hd hxj'
    exact h (Or.inr ⟨i, i', x, d, x', hii', hij, hi'j, hxd, hdx', hne, hxj, hxi, hi, hi',
      hxi', hxj'⟩)

/-- `w` anchors `d` at `j`: `w ∈ vars(j)`, and every constraint through `d` meets `vars(j)` in
`w` only. -/
def Anchor (W : Fin m → Fin 3 → Fin n) (j : Fin m) (d w : Fin n) : Prop :=
  w ∈ vars W j ∧ ∀ i, d ∈ vars W i → ∀ x ∈ vars W i ∩ vars W j, x = w

instance (W : Fin m → Fin 3 → Fin n) (j : Fin m) (d w : Fin n) : Decidable (Anchor W j d w) := by
  unfold Anchor; infer_instance

/-- **(G2)** Off Berge 2- and 3-cycles, every `d ∉ vars(j)` has an anchor `w ∈ vars(j)`. -/
theorem exists_anchor {j : Fin m} {d : Fin n} (h : ¬ InB3 W j) (hd : d ∉ vars W j) :
    ∃ w, Anchor W j d w := by
  by_cases hex : ∃ i, d ∈ vars W i ∧ ∃ x ∈ vars W i ∩ vars W j, True
  · obtain ⟨i₀, hi₀, x₀, hx₀, -⟩ := hex
    obtain ⟨hx₀i, hx₀j⟩ := mem_inter.1 hx₀
    refine ⟨x₀, hx₀j, fun i hi x hx => ?_⟩
    obtain ⟨hxi, hxj⟩ := mem_inter.1 hx
    exact eq_of_not_inB3 h hd hi hi₀ hxi hxj hx₀i hx₀j
  · refine ⟨W j 0, mem_vars.2 ⟨0, rfl⟩, fun i hi x hx => ?_⟩
    exact absurd ⟨i, hi, x, hx, trivial⟩ hex

/-- R13's set `F = (vars(j) \ {w}) ∪ {d}`. -/
def triple (W : Fin m → Fin 3 → Fin n) (j : Fin m) (w d : Fin n) : Finset (Fin n) :=
  insert d ((vars W j).erase w)

theorem mem_triple {j : Fin m} {w d v : Fin n} :
    v ∈ triple W j w d ↔ v = d ∨ (v ≠ w ∧ v ∈ vars W j) := by
  simp [triple]

/-- (G3) Every constraint `ℓ` through `d` reads exactly the variable `d` of `F`. -/
theorem inter_triple_of_mem {j ℓ : Fin m} {d w : Fin n} (hw : Anchor W j d w)
    (hℓ : d ∈ vars W ℓ) : vars W ℓ ∩ triple W j w d = {d} := by
  ext v
  simp only [mem_inter, mem_triple, mem_singleton]
  constructor
  · rintro ⟨hv, rfl | ⟨hvw, hvj⟩⟩
    · rfl
    · exact absurd (hw.2 ℓ hℓ v (mem_inter.2 ⟨hv, hvj⟩)) hvw
  · rintro rfl
    exact ⟨hℓ, Or.inl rfl⟩

/-- **(G3)** Off Berge 2-cycles, for an anchor `w` of `d` at `j`, every constraint `i ≠ j` reads
at most one variable of `F`: only `d` if `i` contains `d` (`inter_triple_of_mem`), and at most
one variable of `vars(j)` otherwise (G1). -/
theorem card_inter_triple_le_one {j i : Fin m} {d w : Fin n} (h : ¬ InB2 W j)
    (hw : Anchor W j d w) (hij : i ≠ j) : (vars W i ∩ triple W j w d).card ≤ 1 := by
  by_cases hi : d ∈ vars W i
  · rw [inter_triple_of_mem hw hi, card_singleton]
  · refine (card_le_card fun v hv => ?_).trans (card_inter_le_one h hij)
    obtain ⟨hvi, hvF⟩ := mem_inter.1 hv
    rcases mem_triple.1 hvF with rfl | ⟨-, hvj⟩
    · exact absurd hvi hi
    · exact mem_inter.2 ⟨hvi, hvj⟩

/-- A constraint with an injective scope has exactly three variables. -/
theorem card_vars {j : Fin m} (hinj : Function.Injective (W j)) : (vars W j).card = 3 := by
  rw [vars, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

theorem card_vars_le (j : Fin m) : (vars W j).card ≤ 3 :=
  card_image_le.trans (by simp)

/-- (G4) For `d ∉ vars(j)`, the variables of `F` read by `j` are those of `vars(j) \ {w}`. -/
theorem inter_triple_self {j : Fin m} {d w : Fin n} (hd : d ∉ vars W j) :
    vars W j ∩ triple W j w d = (vars W j).erase w := by
  ext v
  simp only [mem_inter, mem_triple, mem_erase]
  constructor
  · rintro ⟨hv, rfl | ⟨hvw, -⟩⟩
    · exact absurd hv hd
    · exact ⟨hvw, hv⟩
  · rintro ⟨hvw, hv⟩
    exact ⟨hv, Or.inr ⟨hvw, hv⟩⟩

/-- (G3) `|F| = 3`: two variables of `j` and `d ∉ vars(j)`. -/
theorem card_triple {j : Fin m} {d w : Fin n} (hinj : Function.Injective (W j))
    (hw : w ∈ vars W j) (hd : d ∉ vars W j) : (triple W j w d).card = 3 := by
  rw [triple, card_insert_of_notMem fun h => hd (mem_of_mem_erase h), card_erase_of_mem hw,
    card_vars hinj]

/-- `|F| ≤ 3` for `w ∈ vars(j)`, without injectivity. -/
theorem card_triple_le {j : Fin m} {d w : Fin n} (hw : w ∈ vars W j) :
    (triple W j w d).card ≤ 3 := by
  have := card_vars_le (W := W) j
  have := card_erase_of_mem hw
  exact (card_insert_le _ _).trans (by omega)

/-- (G4) `j` reads exactly two variables of `F`. -/
theorem card_inter_triple_self {j : Fin m} {d w : Fin n} (hinj : Function.Injective (W j))
    (hw : w ∈ vars W j) (hd : d ∉ vars W j) : (vars W j ∩ triple W j w d).card = 2 := by
  rw [inter_triple_self hd, card_erase_of_mem hw, card_vars hinj]

/-- **Lemma 3.2‴(G).** Let the scope of `j` be injective, `j` lie on no Berge 2- or 3-cycle,
and `d ∈ vars(ℓ) \ vars(j)`. Some `w ∈ vars(j)` gives `F = (vars(j) \ {w}) ∪ {d}` with
`|F| = 3`, `vars(ℓ) ∩ F = {d}`, `vars(j) ∩ F = vars(j) \ {w}` of size `2`, and
`|vars(i) ∩ F| ≤ 1` for every constraint `i ≠ j`. -/
theorem exists_triple {j ℓ : Fin m} {d : Fin n} (hinj : Function.Injective (W j))
    (h : ¬ InB3 W j) (hℓ : d ∈ vars W ℓ) (hd : d ∉ vars W j) :
    ∃ w ∈ vars W j, (triple W j w d).card = 3 ∧ vars W ℓ ∩ triple W j w d = {d} ∧
      vars W j ∩ triple W j w d = (vars W j).erase w ∧
      (vars W j ∩ triple W j w d).card = 2 ∧
      ∀ i, i ≠ j → (vars W i ∩ triple W j w d).card ≤ 1 := by
  obtain ⟨w, hw⟩ := exists_anchor h hd
  exact ⟨w, hw.1, card_triple hinj hw.1 hd, inter_triple_of_mem hw hℓ, inter_triple_self hd,
    card_inter_triple_self hinj hw.1 hd,
    fun _ hij => card_inter_triple_le_one (fun h2 => h (Or.inl h2)) hw hij⟩

/-- Lemma 3.2‴(G) on a simple host. -/
theorem exists_triple_of_simple {j ℓ : Fin m} {d : Fin n} (hW : HostMap.Simple W)
    (h : ¬ InB3 W j) (hℓ : d ∈ vars W ℓ) (hd : d ∉ vars W j) :
    ∃ w ∈ vars W j, (triple W j w d).card = 3 ∧ vars W ℓ ∩ triple W j w d = {d} ∧
      vars W j ∩ triple W j w d = (vars W j).erase w ∧
      (vars W j ∩ triple W j w d).card = 2 ∧
      ∀ i, i ≠ j → (vars W i ∩ triple W j w d).card ≤ 1 :=
  exists_triple (hW.1 j) h hℓ hd

end Local

/-! ## The selection count -/

section Count

variable {W : Fin m → Fin 3 → Fin n}

/-- The constraints reading a variable of `F`. -/
def readers (W : Fin m → Fin 3 → Fin n) (F : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter (fun i => ∃ v ∈ F, v ∈ vars W i)

theorem mem_readers {F : Finset (Fin n)} {i : Fin m} :
    i ∈ readers W F ↔ ∃ v ∈ F, v ∈ vars W i := by
  simp [readers]

/-- On a host of maximum degree `Δ`, at most `|F| Δ` constraints read a variable of `F`. -/
theorem card_readers_le {Δ : ℕ} (hdeg : MaxDeg W Δ) (F : Finset (Fin n)) :
    (readers W F).card ≤ F.card * Δ := by
  have hsub : readers W F ⊆ F.biUnion (occ W) := by
    intro i hi
    obtain ⟨v, hvF, hv⟩ := mem_readers.1 hi
    exact mem_biUnion.2 ⟨v, hvF, mem_filter.2 ⟨mem_univ _, mem_vars.1 hv⟩⟩
  calc (readers W F).card ≤ (F.biUnion (occ W)).card := card_le_card hsub
    _ ≤ ∑ v ∈ F, (occ W v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ F, Δ := sum_le_sum fun v _ => hdeg v
    _ = F.card * Δ := by rw [sum_const, smul_eq_mul]

/-- At most `3Δ` constraints read a set of at most three variables. -/
theorem card_readers_le_three {Δ : ℕ} (hdeg : MaxDeg W Δ) {F : Finset (Fin n)}
    (hF : F.card ≤ 3) : (readers W F).card ≤ 3 * Δ :=
  (card_readers_le hdeg F).trans (Nat.mul_le_mul_right _ hF)

/-- Two variable sets conflict when some constraint reads a variable of each. -/
def Conflict (W : Fin m → Fin 3 → Fin n) (F F' : Finset (Fin n)) : Prop :=
  ∃ i, (∃ v ∈ F, v ∈ vars W i) ∧ ∃ v ∈ F', v ∈ vars W i

instance (W : Fin m → Fin 3 → Fin n) : DecidableRel (Conflict W) := fun F F' => by
  unfold Conflict; infer_instance

theorem Conflict.symm {F F' : Finset (Fin n)} (h : Conflict W F F') : Conflict W F' F := by
  obtain ⟨i, h, h'⟩ := h
  exact ⟨i, h', h⟩

/-- **Conflict count.** On a host of maximum degree `Δ`, if every variable lies in at most `K`
of the sets `F_u` (`u ∈ U`), at most `9ΔK` units conflict with a set `F` of at most three
variables: at most `3Δ` constraints read `F`, each has at most three variables, and each variable
lies in at most `K` of the sets. -/
theorem card_conflict_le {Δ : ℕ} (hdeg : MaxDeg W Δ) {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (Fs : ι → Finset (Fin n)) {K : ℕ}
    (hK : ∀ v, (U.filter (fun u => v ∈ Fs u)).card ≤ K) {F : Finset (Fin n)}
    (hF : F.card ≤ 3) : (U.filter (fun u => Conflict W F (Fs u))).card ≤ 9 * Δ * K := by
  have hsub : U.filter (fun u => Conflict W F (Fs u)) ⊆
      (readers W F).biUnion (fun i => (vars W i).biUnion
        (fun v => U.filter (fun u => v ∈ Fs u))) := by
    intro u hu
    obtain ⟨huU, i, hiF, v, hvu, hvi⟩ := mem_filter.1 hu
    exact mem_biUnion.2 ⟨i, mem_readers.2 hiF, mem_biUnion.2 ⟨v, hvi, mem_filter.2 ⟨huU, hvu⟩⟩⟩
  calc (U.filter (fun u => Conflict W F (Fs u))).card
      ≤ ((readers W F).biUnion (fun i => (vars W i).biUnion
          (fun v => U.filter (fun u => v ∈ Fs u)))).card := card_le_card hsub
    _ ≤ ∑ i ∈ readers W F, ((vars W i).biUnion (fun v => U.filter (fun u => v ∈ Fs u))).card :=
        card_biUnion_le
    _ ≤ ∑ _i ∈ readers W F, 3 * K := by
        refine sum_le_sum fun i _ => ?_
        calc _ ≤ ∑ v ∈ vars W i, (U.filter (fun u => v ∈ Fs u)).card := card_biUnion_le
          _ ≤ ∑ _v ∈ vars W i, K := sum_le_sum fun v _ => hK v
          _ = (vars W i).card * K := by rw [sum_const, smul_eq_mul]
          _ ≤ 3 * K := Nat.mul_le_mul_right _ (card_vars_le i)
    _ = (readers W F).card * (3 * K) := by rw [sum_const, smul_eq_mul]
    _ ≤ 3 * Δ * (3 * K) := Nat.mul_le_mul_right _ (card_readers_le_three hdeg hF)
    _ = 9 * Δ * K := by ring

/-- **Selection of units.** Under the hypotheses of `card_conflict_le`, with every `F_u` of size
at most three, some pairwise non-conflicting `C ⊆ U` has `|U| ≤ (9ΔK + 1)|C|`. -/
theorem exists_select_units {Δ : ℕ} (hdeg : MaxDeg W Δ) {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (Fs : ι → Finset (Fin n)) {K : ℕ}
    (hK : ∀ v, (U.filter (fun u => v ∈ Fs u)).card ≤ K) (h3 : ∀ u ∈ U, (Fs u).card ≤ 3) :
    ∃ C ⊆ U, (C : Set ι).Pairwise (fun u u' => ¬ Conflict W (Fs u) (Fs u')) ∧
      U.card ≤ (9 * Δ * K + 1) * C.card :=
  exists_independent_subset (fun u u' => Conflict W (Fs u) (Fs u')) (fun _ _ h => h.symm)
    (9 * Δ * K) U fun u hu => (card_le_card fun _ hv =>
      mem_filter.2 ⟨(mem_filter.1 hv).1, (mem_filter.1 hv).2.2⟩).trans
      (card_conflict_le hdeg U Fs hK (h3 u hu))

/-- In a pairwise non-conflicting family, every constraint reads at most one member. -/
theorem reads_unique {ι : Type*} {C : Finset ι} {Fs : ι → Finset (Fin n)}
    (hC : (C : Set ι).Pairwise (fun u u' => ¬ Conflict W (Fs u) (Fs u'))) (i : Fin m)
    {u u' : ι} (hu : u ∈ C) (hu' : u' ∈ C) (h : ∃ v ∈ Fs u, v ∈ vars W i)
    (h' : ∃ v ∈ Fs u', v ∈ vars W i) : u = u' := by
  by_contra hne
  exact hC hu hu' hne ⟨i, h, h'⟩

/-- If every variable of `F` is read by some constraint, `F` is disjoint from every set it does
not conflict with. -/
theorem disjoint_of_not_conflict {F F' : Finset (Fin n)} (hF : ∀ v ∈ F, ∃ i, v ∈ vars W i)
    (h : ¬ Conflict W F F') : Disjoint F F' := by
  refine disjoint_left.2 fun v hv hv' => h ?_
  obtain ⟨i, hi⟩ := hF v hv
  exact ⟨i, ⟨v, hv, hi⟩, v, hv', hi⟩

/-- For `d ∈ vars(ℓ)`, every variable of `F` is read by `j` or by `ℓ`. -/
theorem read_of_mem_triple {j ℓ : Fin m} {d w v : Fin n} (hℓ : d ∈ vars W ℓ)
    (hv : v ∈ triple W j w d) : v ∈ vars W j ∨ v ∈ vars W ℓ := by
  rcases mem_triple.1 hv with rfl | ⟨-, hvj⟩
  · exact Or.inr hℓ
  · exact Or.inl hvj

/-- A triple `F` with `d ∈ vars(ℓ)` is disjoint from every set it does not conflict with. -/
theorem disjoint_triple_of_not_conflict {j ℓ : Fin m} {d w : Fin n} {F' : Finset (Fin n)}
    (hℓ : d ∈ vars W ℓ) (h : ¬ Conflict W (triple W j w d) F') :
    Disjoint (triple W j w d) F' :=
  disjoint_of_not_conflict (fun _ hv => (read_of_mem_triple hℓ hv).elim
    (fun hj => ⟨j, hj⟩) fun hl => ⟨ℓ, hl⟩) h

/-- For triples `F_j = triple W j (w j) (d j)` indexed by constraints `j ∈ U`, a variable lies in
at most `Δ + L` of them if at most `L` units share the same `d j`. -/
theorem card_filter_mem_triple_le {Δ : ℕ} (hdeg : MaxDeg W Δ) (U : Finset (Fin m))
    (w d : Fin m → Fin n) {L : ℕ} (hL : ∀ v, (U.filter (fun j => d j = v)).card ≤ L)
    (v : Fin n) : (U.filter (fun j => v ∈ triple W j (w j) (d j))).card ≤ Δ + L := by
  have hsub : U.filter (fun j => v ∈ triple W j (w j) (d j)) ⊆
      occ W v ∪ U.filter (fun j => d j = v) := by
    intro j hj
    obtain ⟨hjU, hv⟩ := mem_filter.1 hj
    rcases mem_triple.1 hv with rfl | ⟨-, hvj⟩
    · exact mem_union_right _ (mem_filter.2 ⟨hjU, rfl⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, mem_vars.1 hvj⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (hdeg v) (hL v)))

/-- **Selection of triples.** On a host of maximum degree `Δ`, for triples
`F_j = triple W j (w j) (d j)` (`j ∈ U`, `w j ∈ vars(j)`) with at most `L` units sharing the same
`d j`, some pairwise non-conflicting `C ⊆ U` has `|U| ≤ (9Δ(Δ + L) + 1)|C|`. -/
theorem exists_select_triples {Δ : ℕ} (hdeg : MaxDeg W Δ) (U : Finset (Fin m))
    (w d : Fin m → Fin n) (hw : ∀ j ∈ U, w j ∈ vars W j) {L : ℕ}
    (hL : ∀ v, (U.filter (fun j => d j = v)).card ≤ L) :
    ∃ C ⊆ U, (C : Set (Fin m)).Pairwise
        (fun j j' => ¬ Conflict W (triple W j (w j) (d j)) (triple W j' (w j') (d j'))) ∧
      U.card ≤ (9 * Δ * (Δ + L) + 1) * C.card :=
  exists_select_units hdeg U (fun j => triple W j (w j) (d j))
    (card_filter_mem_triple_le hdeg U w d hL) fun j hj => card_triple_le (hw j hj)

end Count

/-! ## Non-vacuity and sharpness -/

section Examples

/-- A host is simple as soon as its scopes are injective and its variable sets distinct. -/
theorem simple_of_vars {W : Fin m → Fin 3 → Fin n} (hinj : ∀ j, Function.Injective (W j))
    (hvars : ∀ j j', vars W j = vars W j' → j = j') : HostMap.Simple W := by
  refine ⟨hinj, fun j j' h => hvars j j' ?_⟩
  have hc : ∀ k, Set.range (W k) = ↑(vars W k) := fun k => by simp [vars]
  rw [hc, hc] at h
  exact_mod_cast h

/-- A tree-like host: `j = (0, 1, 2)`, `ℓ = (2, 3, 4)`, and `(3, 5, 6)` through `d = 3`. -/
def treeHost : Fin 3 → Fin 3 → Fin 7 := ![![0, 1, 2], ![2, 3, 4], ![3, 5, 6]]

/-- **Non-vacuity.** The tree-like host is simple, `j = 0` lies on no Berge 2- or 3-cycle, and
`d = 3` lies in `vars(ℓ) \ vars(j)` for `ℓ = 1`. -/
theorem treeHost_nonvacuous : HostMap.Simple treeHost ∧ ¬ InB3 treeHost 0 ∧
    (3 : Fin 7) ∈ vars treeHost 1 ∧ (3 : Fin 7) ∉ vars treeHost 0 :=
  ⟨simple_of_vars (by decide) (by decide), by decide, by decide, by decide⟩

/-- On the tree-like host, `w = 2` anchors `d = 3` at `j = 0`, and `F = {0, 1, 3}`. -/
theorem treeHost_triple : Anchor treeHost 0 3 2 ∧ triple treeHost 0 2 3 = {0, 1, 3} := by
  decide

/-- A Berge 2-cycle: `j = (0, 1, 2)` and `ℓ = (0, 1, 3)`. -/
def twoCycleHost : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 1, 3]]

/-- **The 2-cycle cannot be dropped.** The host is simple, `j = 0` lies on a Berge 2-cycle and on
no Berge 3-cycle, `d = 3 ∈ vars(ℓ) \ vars(j)`, `d` has no anchor at `j`, and for no
`w ∈ vars(j)` does every constraint `i ≠ j` read at most one variable of `F`. -/
theorem twoCycleHost_sharp : HostMap.Simple twoCycleHost ∧ InB2 twoCycleHost 0 ∧
    ¬ Cycle3 twoCycleHost 0 ∧ (3 : Fin 4) ∈ vars twoCycleHost 1 ∧
    (3 : Fin 4) ∉ vars twoCycleHost 0 ∧ (¬ ∃ w, Anchor twoCycleHost 0 3 w) ∧
    ¬ ∃ w ∈ vars twoCycleHost 0, ∀ i, i ≠ 0 →
      (vars twoCycleHost i ∩ triple twoCycleHost 0 w 3).card ≤ 1 :=
  ⟨simple_of_vars (by decide) (by decide), by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- A Berge 3-cycle: `j = (0, 1, 2)`, `ℓ = (0, 3, 4)` and `(3, 2, 5)`. -/
def triangleHost : Fin 3 → Fin 3 → Fin 6 := ![![0, 1, 2], ![0, 3, 4], ![3, 2, 5]]

/-- **The 3-cycle cannot be dropped.** The host is simple, `j = 0` lies on a Berge 3-cycle and on
no Berge 2-cycle, `d = 3 ∈ vars(ℓ) \ vars(j)`, `d` has no anchor at `j`, and for no
`w ∈ vars(j)` does every constraint `i ≠ j` read at most one variable of `F`. -/
theorem triangleHost_sharp : HostMap.Simple triangleHost ∧ ¬ InB2 triangleHost 0 ∧
    Cycle3 triangleHost 0 ∧ (3 : Fin 6) ∈ vars triangleHost 1 ∧
    (3 : Fin 6) ∉ vars triangleHost 0 ∧ (¬ ∃ w, Anchor triangleHost 0 3 w) ∧
    ¬ ∃ w ∈ vars triangleHost 0, ∀ i, i ≠ 0 →
      (vars triangleHost i ∩ triple triangleHost 0 w 3).card ≤ 1 :=
  ⟨simple_of_vars (by decide) (by decide), by decide, by decide, by decide, by decide,
    by decide, by decide⟩

end Examples

end BergeLocal

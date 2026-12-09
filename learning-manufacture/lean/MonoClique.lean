import MonoSwitch

/-! # An unconditional monotone circuit lower bound: transversal `k`-clique

The graph has `k` parts of `m` vertices (`Vtx k m = Fin k × Fin m`); the input variables are
the possible edges between different parts (`Edge k m`, oriented from the lower part to the
higher one). `cliqueFn k m x` is true iff the graph `x` contains a **transversal `k`-clique**:
one vertex `φ i` in every part `i`, pairwise adjacent. This is the `k`-partite form of
`CLIQUE`; it is monotone and explicit.

The lower bound is the approximation method with the monotone switching lemma
(`MonoCircuit.criterion`):

* positive tests: the `m ^ k` transversal cliques `clique φ`;
* negative tests: the `(k-1) ^ (k m)` complete `(k-1)`-partite graphs `cpart c` of the colourings
  `c : Vtx k m → Fin (k - 1)` (an edge iff its ends get different colours). None contains a
  transversal `k`-clique (pigeonhole, `cliqueFn_cpart`).

Counting (all exact, by injectivity of restrictions, `card_le_of_determined`):
* `pos_monomial`: `2 t² ≤ |S|` edges lie in at most `m ^ (k - t)` transversal cliques
  (they touch at least `t` parts);
* `neg_clause`: `2 t² ≤ |S|` edges are all monochromatic in at most `(k-1) ^ (k m - t)`
  colourings (a star of size `t` or a matching of size `t`: `star_or_matching`);
* `pos_clause`: at most `r m ^ (k - 2)` transversal cliques meet `r` given edges.

Main results:
* `clique_lower_bound`: a monotone circuit with `s` gates for `cliqueFn k m` satisfies
  `(k-1)^t ≤ s r^(r+1)` or `m^t ≤ 2 s (2r)^(r+1)` whenever `1 ≤ r`, `2t² ≤ r+1`, `2r ≤ m²`,
  `2 ≤ k`, `t ≤ k`, `1 ≤ m`.
* `clique_superpoly`: with `m = (2t)^(8t)`, `k = m + 1`, every monotone circuit has at least
  `(2t)^(4t²-2) / 2` gates, and `N ^ (t / 13) ≤ 2 s` where `N ≤ (2t)^(48 t)` is the number of
  input variables (`card_edge_le`). Since `t ≈ log N / log log N`, this is
  `N ^ Ω(log N / log log N)`: superpolynomial. -/

namespace MonoCircuit

open Finset

set_option linter.unusedSectionVars false

/-! ## Counting functions determined off a set -/

/-- If the members of a family of functions `α → β` are determined by their values off `D`,
the family has at most `|β| ^ (|α| - |D|)` members. -/
theorem card_le_of_determined {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (D : Finset α) (U : Finset (α → β))
    (h : ∀ f ∈ U, ∀ g ∈ U, (∀ i, i ∉ D → f i = g i) → f = g) :
    U.card ≤ Fintype.card β ^ (Fintype.card α - D.card) := by
  have hinj : Set.InjOn (fun f : α → β => fun i : {i // i ∉ D} => f i.1) U := by
    intro f hf g hg hfg
    exact h f hf g hg fun i hi => congrFun hfg ⟨i, hi⟩
  have := card_le_card_of_injOn _ (fun f _ => mem_univ _) hinj
  refine this.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]

/-- If the members of a family agree on `T`, it has at most `|β| ^ (|α| - |T|)` members. -/
theorem card_le_of_agree {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (T : Finset α) (U : Finset (α → β))
    (h : ∀ f ∈ U, ∀ g ∈ U, ∀ i ∈ T, f i = g i) :
    U.card ≤ Fintype.card β ^ (Fintype.card α - T.card) :=
  card_le_of_determined T U fun f hf g hg hoff => funext fun i => by
    by_cases hi : i ∈ T
    exacts [h f hf g hg i hi, hoff i hi]

/-! ## The function -/

/-- Vertices: `k` parts of `m` vertices. -/
abbrev Vtx (k m : ℕ) := Fin k × Fin m

/-- Input variables: the edges between different parts, from the lower part to the higher. -/
abbrev Edge (k m : ℕ) := {e : Vtx k m × Vtx k m // e.1.1 < e.2.1}

variable {k m : ℕ}

/-- The transversal clique of `φ : Fin k → Fin m`: the edges between the chosen vertices. -/
def clique (φ : Fin k → Fin m) : Edge k m → Bool :=
  fun e => decide (φ e.1.1.1 = e.1.1.2 ∧ φ e.1.2.1 = e.1.2.2)

/-- The complete multipartite graph of a colouring: an edge iff its ends differ in colour. -/
def cpart {q : ℕ} (c : Vtx k m → Fin q) : Edge k m → Bool :=
  fun e => decide (c e.1.1 ≠ c e.1.2)

open Classical in
/-- **Transversal `k`-clique**: the graph contains a transversal clique. -/
noncomputable def cliqueFn (k m : ℕ) (x : Edge k m → Bool) : Bool :=
  decide (∃ φ : Fin k → Fin m, Le (clique φ) x)

theorem cliqueFn_clique (φ : Fin k → Fin m) : cliqueFn k m (clique φ) = true := by
  simp only [cliqueFn, decide_eq_true_eq]; exact ⟨φ, fun _ h => h⟩

/-- A complete `(k-1)`-partite graph has no transversal `k`-clique (pigeonhole). -/
theorem cliqueFn_cpart (hk : 1 ≤ k) (c : Vtx k m → Fin (k - 1)) :
    cliqueFn k m (cpart c) = false := by
  simp only [cliqueFn, decide_eq_false_iff_not, not_exists]
  intro φ hφ
  have hni : ¬ Function.Injective fun i => c (i, φ i) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨i, j, hij, hne⟩ := hni
  rcases lt_trichotomy i j with h | h | h
  · have := hφ ⟨((i, φ i), (j, φ j)), h⟩ (by simp [clique])
    simp [cpart, hij] at this
  · exact hne h
  · have := hφ ⟨((j, φ j), (i, φ i)), h⟩ (by simp [clique])
    simp [cpart, hij] at this

/-! ## Counting positive tests -/

/-- The parts touched by a set of edges. -/
def parts (S : Finset (Edge k m)) : Finset (Fin k) := S.biUnion fun e => {e.1.1.1, e.1.2.1}

theorem card_le_parts_sq (S : Finset (Edge k m)) (φ : Fin k → Fin m)
    (hφ : ∀ e ∈ S, clique φ e = true) : S.card ≤ (parts S).card ^ 2 := by
  have hinj : Set.InjOn (fun e : Edge k m => (e.1.1.1, e.1.2.1)) S := by
    intro e he e' he' h
    simp only [Prod.mk.injEq] at h
    have h1 := hφ e he; have h2 := hφ e' he'
    simp only [clique, decide_eq_true_eq] at h1 h2
    apply Subtype.ext
    ext <;> simp_all
  have := card_le_card_of_injOn (t := parts S ×ˢ parts S) _ (fun e he => by
    exact mem_product.2 ⟨mem_biUnion.2 ⟨e, he, by simp⟩, mem_biUnion.2 ⟨e, he, by simp⟩⟩) hinj
  rwa [card_product, ← sq] at this

/-- `2t² ≤ |S|` edges lie in at most `m ^ (k - t)` transversal cliques. -/
theorem pos_monomial (t : ℕ) (hm : 1 ≤ m) (S : Finset (Edge k m)) (hS : 2 * t ^ 2 ≤ S.card) :
    (univ.filter fun φ : Fin k → Fin m => ∀ e ∈ S, clique φ e = true).card ≤ m ^ (k - t) := by
  set U := univ.filter fun φ : Fin k → Fin m => ∀ e ∈ S, clique φ e = true
  rcases U.eq_empty_or_nonempty with hU | ⟨φ₀, hφ₀⟩
  · rw [hU]; simp
  have h0 := (mem_filter.1 hφ₀).2
  have hT : t ≤ (parts S).card := by
    have := card_le_parts_sq S φ₀ h0
    have : t ^ 2 ≤ (parts S).card ^ 2 := by nlinarith
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
  have hag : ∀ f ∈ U, ∀ g ∈ U, ∀ i ∈ parts S, f i = g i := by
    intro f hf g hg i hi
    obtain ⟨e, he, hie⟩ := mem_biUnion.1 hi
    have h1 := (mem_filter.1 hf).2 e he; have h2 := (mem_filter.1 hg).2 e he
    simp only [clique, decide_eq_true_eq] at h1 h2
    simp only [mem_insert, mem_singleton] at hie
    rcases hie with rfl | rfl
    · rw [h1.1, h2.1]
    · rw [h1.2, h2.2]
  refine (card_le_of_agree _ U hag).trans ?_
  simp only [Fintype.card_fin]
  exact Nat.pow_le_pow_right hm (by omega)

/-- `r` edges meet at most `r m ^ (k - 2)` transversal cliques. -/
theorem pos_clause (C : Finset (Edge k m)) :
    (univ.filter fun φ : Fin k → Fin m => ∃ e ∈ C, clique φ e = true).card ≤
      C.card * m ^ (k - 2) := by
  have hsub : (univ.filter fun φ : Fin k → Fin m => ∃ e ∈ C, clique φ e = true) ⊆
      C.biUnion fun e => univ.filter fun φ : Fin k → Fin m => clique φ e = true := by
    intro φ hφ
    obtain ⟨e, he, h⟩ := (mem_filter.1 hφ).2
    exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, h⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun e _ => ?_
  have hag : ∀ f ∈ (univ.filter fun φ : Fin k → Fin m => clique φ e = true),
      ∀ g ∈ (univ.filter fun φ : Fin k → Fin m => clique φ e = true),
      ∀ i ∈ ({e.1.1.1, e.1.2.1} : Finset (Fin k)), f i = g i := by
    intro f hf g hg i hi
    have h1 := (mem_filter.1 hf).2; have h2 := (mem_filter.1 hg).2
    simp only [clique, decide_eq_true_eq] at h1 h2
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [h1.1, h2.1]
    · rw [h1.2, h2.2]
  refine (card_le_of_agree _ _ hag).trans (le_of_eq ?_)
  rw [card_pair (ne_of_lt e.2)]; simp

/-! ## Counting negative tests: stars and matchings -/

/-- The edge `e` touches the vertex `w`. -/
def Touches (e : Edge k m) (w : Vtx k m) : Prop := e.1.1 = w ∨ e.1.2 = w

instance (e : Edge k m) (w : Vtx k m) : Decidable (Touches e w) := by
  unfold Touches; infer_instance

/-- A matching: distinct edges share no vertex. -/
def Matching (M : Finset (Edge k m)) : Prop :=
  ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ w, Touches e w → ¬ Touches e' w

/-- **Greedy matching.** If every vertex meets at most `Δ` edges of `S`, then `S` contains a
matching `M` with `|S| ≤ 2 Δ |M|`. -/
theorem greedy_matching (Δ : ℕ) : ∀ n (S : Finset (Edge k m)), S.card ≤ n →
    (∀ w, (S.filter fun e => Touches e w).card ≤ Δ) →
    ∃ M ⊆ S, Matching M ∧ S.card ≤ 2 * Δ * M.card := by
  intro n
  induction n with
  | zero =>
    intro S hS _
    have : S = ∅ := card_eq_zero.1 (by omega)
    subst this
    exact ⟨∅, empty_subset _, fun e he => by simp at he, by simp⟩
  | succ n ih =>
    intro S hS hdeg
    rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ⟨∅, empty_subset _, fun e he => by simp at he, by simp⟩
    set S' := S.filter fun e' => ¬ Touches e' e.1.1 ∧ ¬ Touches e' e.1.2
    have heS' : e ∉ S' := fun h => (mem_filter.1 h).2.1 (Or.inl rfl)
    have hlt : S'.card < S.card :=
      card_lt_card ⟨filter_subset _ _, fun h => heS' (h he)⟩
    obtain ⟨M', hM'S, hM', hcard⟩ := ih S' (by omega)
      (fun w => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hdeg w))
    refine ⟨insert e M', insert_subset he (hM'S.trans (filter_subset _ _)), ?_, ?_⟩
    · intro f hf f' hf' hne w hw hw'
      rcases mem_insert.1 hf with h1 | h1 <;> rcases mem_insert.1 hf' with h2 | h2
      · exact hne (h1.trans h2.symm)
      · have := (mem_filter.1 (hM'S h2)).2
        rw [h1] at hw
        rcases hw with rfl | rfl
        · exact this.1 hw'
        · exact this.2 hw'
      · have := (mem_filter.1 (hM'S h1)).2
        rw [h2] at hw'
        rcases hw' with rfl | rfl
        · exact this.1 hw
        · exact this.2 hw
      · exact hM' f h1 f' h2 hne w hw hw'
    · have hcov : S ⊆ S' ∪ (S.filter fun e' => Touches e' e.1.1) ∪
          (S.filter fun e' => Touches e' e.1.2) := by
        intro f hf
        by_cases h1 : Touches f e.1.1
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hf, h1⟩))
        by_cases h2 : Touches f e.1.2
        · exact mem_union_right _ (mem_filter.2 ⟨hf, h2⟩)
        exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hf, h1, h2⟩))
      have h1 := card_le_card hcov
      have h2 := card_union_le (S' ∪ S.filter fun e' => Touches e' e.1.1)
        (S.filter fun e' => Touches e' e.1.2)
      have h3 := card_union_le S' (S.filter fun e' => Touches e' e.1.1)
      have h4 := hdeg e.1.1
      have h5 := hdeg e.1.2
      have heM : e ∉ M' := fun h => heS' (hM'S h)
      rw [card_insert_of_notMem heM, mul_add, mul_one]
      omega

/-- A set `D` of vertices with partners `p w ∉ D` joined to `w` by an edge of `S`. -/
def Partnered (S : Finset (Edge k m)) (D : Finset (Vtx k m)) (p : Vtx k m → Vtx k m) : Prop :=
  ∀ w ∈ D, p w ∉ D ∧ ∃ e ∈ S, (e.1.1 = w ∧ e.1.2 = p w) ∨ (e.1.1 = p w ∧ e.1.2 = w)

/-- **Star or matching.** `2t²` edges have a partnered set of `t` vertices. -/
theorem star_or_matching (t : ℕ) (S : Finset (Edge k m)) (hS : 2 * t ^ 2 ≤ S.card) :
    ∃ D p, Partnered S D p ∧ t ≤ D.card := by
  classical
  by_cases hstar : ∃ x, t ≤ (S.filter fun e => Touches e x).card
  · -- a star at `x`
    obtain ⟨x, hx⟩ := hstar
    let other : Edge k m → Vtx k m := fun e => if e.1.1 = x then e.1.2 else e.1.1
    have edge_ext : ∀ e e' : Edge k m, e.1.1 = e'.1.1 → e.1.2 = e'.1.2 → e = e' :=
      fun e e' h1 h2 => Subtype.ext (Prod.ext h1 h2)
    refine ⟨(S.filter fun e => Touches e x).image other, fun _ => x, ?_, ?_⟩
    · intro w hw
      obtain ⟨e, he, rfl⟩ := mem_image.1 hw
      obtain ⟨heS, hex⟩ := mem_filter.1 he
      refine ⟨?_, e, heS, ?_⟩
      · intro hx'
        obtain ⟨e', -, hoe⟩ := mem_image.1 hx'
        replace hoe : other e' = x := hoe
        have := e'.2
        by_cases g : e'.1.1 = x
        · have ho : other e' = e'.1.2 := by simp [other, g]
          rw [ho] at hoe
          rw [g, ← hoe] at this; exact lt_irrefl _ this
        · have ho : other e' = e'.1.1 := by simp [other, g]
          rw [ho] at hoe; exact g hoe
      · by_cases g : e.1.1 = x
        · have ho : other e = e.1.2 := by simp [other, g]
          right; rw [ho]; exact ⟨g, rfl⟩
        · have ho : other e = e.1.1 := by simp [other, g]
          left; rw [ho]; exact ⟨rfl, hex.resolve_left g⟩
    · rw [card_image_of_injOn]
      · exact hx
      intro e he e' he' hoe
      have hex := (mem_filter.1 he).2
      have hex' := (mem_filter.1 he').2
      have h1 := e.2; have h2 := e'.2
      have op : ∀ f : Edge k m, f.1.1 = x → other f = f.1.2 := fun f g => by simp [other, g]
      have on : ∀ f : Edge k m, ¬ f.1.1 = x → other f = f.1.1 := fun f g => by simp [other, g]
      by_cases g : e.1.1 = x <;> by_cases g' : e'.1.1 = x
      · rw [op e g, op e' g'] at hoe
        exact edge_ext e e' (g.trans g'.symm) hoe
      · rw [op e g, on e' g'] at hoe
        have h3 := hex'.resolve_left g'
        rw [hoe] at h1; rw [h3, ← g] at h2
        exact absurd (h1.trans h2) (lt_irrefl _)
      · rw [on e g, op e' g'] at hoe
        have h3 := hex.resolve_left g
        rw [← hoe] at h2; rw [h3, ← g'] at h1
        exact absurd (h2.trans h1) (lt_irrefl _)
      · rw [on e g, on e' g'] at hoe
        exact edge_ext e e' hoe ((hex.resolve_left g).trans (hex'.resolve_left g').symm)
  · -- every degree is below `t`: a matching
    push Not at hstar
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact ⟨∅, id, fun w hw => by simp at hw, by simp⟩
    obtain ⟨M, hMS, hM, hcard⟩ := greedy_matching (t - 1) S.card S le_rfl
      (fun w => Nat.le_sub_one_of_lt (hstar w))
    have hMt : t ≤ M.card := by
      by_contra h
      push Not at h
      have : 2 * (t - 1) * M.card < 2 * t ^ 2 := by
        have h1 : 2 * (t - 1) * M.card ≤ 2 * (t - 1) * t := Nat.mul_le_mul_left _ h.le
        obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at h1 hcard
        nlinarith
      omega
    have hinj : Set.InjOn (fun e : Edge k m => e.1.2) M := by
      intro e he e' he' h
      by_contra hne
      exact hM e he e' he' hne e.1.2 (Or.inr rfl) (Or.inr h.symm)
    let p : Vtx k m → Vtx k m := fun w =>
      if h : ∃ e ∈ M, e.1.2 = w then (Classical.choose h).1.1 else w
    refine ⟨M.image fun e => e.1.2, p, ?_, by rw [card_image_of_injOn hinj]; exact hMt⟩
    intro w hw
    have hex : ∃ e ∈ M, e.1.2 = w := by simpa using hw
    have hp : p w = (Classical.choose hex).1.1 := by exact dite_eq_left hex
    obtain ⟨heM, hew⟩ := Classical.choose_spec hex
    set e := Classical.choose hex
    refine ⟨?_, e, hMS heM, Or.inr ⟨hp.symm, hew⟩⟩
    rw [hp]
    intro h
    obtain ⟨e', he', hee'⟩ := mem_image.1 h
    by_cases hne : e = e'
    · subst hne; have := e.2; rw [hee'] at this; exact lt_irrefl _ this
    · exact hM e heM e' he' hne e.1.1 (Or.inl rfl) (Or.inr hee')

/-- `2t² ≤ |S|` edges are all monochromatic in at most `q ^ (k m - t)` colourings. -/
theorem neg_clause {q : ℕ} (hq : 1 ≤ q) (t : ℕ) (S : Finset (Edge k m)) (hS : 2 * t ^ 2 ≤ S.card) :
    (univ.filter fun c : Vtx k m → Fin q => ∀ e ∈ S, cpart c e = false).card ≤
      q ^ (k * m - t) := by
  obtain ⟨D, p, hD, ht⟩ := star_or_matching t S hS
  have hdet : ∀ f ∈ (univ.filter fun c : Vtx k m → Fin q => ∀ e ∈ S, cpart c e = false),
      ∀ g ∈ (univ.filter fun c : Vtx k m → Fin q => ∀ e ∈ S, cpart c e = false),
      (∀ i, i ∉ D → f i = g i) → f = g := by
    intro f hf g hg hoff
    funext w
    by_cases hw : w ∈ D
    · obtain ⟨hpD, e, he, hor⟩ := hD w hw
      have h1 := (mem_filter.1 hf).2 e he; have h2 := (mem_filter.1 hg).2 e he
      simp only [cpart, decide_eq_false_iff_not, not_not] at h1 h2
      have hp := hoff _ hpD
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb] at h1 h2; rw [h1, h2, hp]
      · rw [ha, hb] at h1 h2; rw [← h1, ← h2, hp]
    · exact hoff w hw
  refine (card_le_of_determined D _ hdet).trans ?_
  simp only [Fintype.card_fin, Fintype.card_prod]
  exact Nat.pow_le_pow_right hq (by omega)

/-! ## The lower bound -/

/-- **Monotone lower bound for transversal `k`-clique.** A monotone circuit with `s` gates
computing `cliqueFn k m` satisfies `(k-1)^t ≤ s r^(r+1)` or `m^t ≤ 2 s (2r)^(r+1)`. -/
theorem clique_lower_bound (k m t r s : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (htk : t ≤ k)
    (hr : 1 ≤ r) (htr : 2 * t ^ 2 ≤ r + 1) (hrm : 2 * r ≤ m ^ 2)
    (hs : HasMonoCircuit (cliqueFn k m) s) :
    (k - 1) ^ t ≤ s * r ^ (r + 1) ∨ m ^ t ≤ 2 * (s * (r + r) ^ (r + 1)) := by
  have hA : ∀ S : Finset (Edge k m), r + 1 ≤ S.card →
      (univ.filter fun φ : Fin k → Fin m => ∀ i ∈ S, clique φ i = true).card ≤ m ^ (k - t) :=
    fun S hS => pos_monomial t hm S (htr.trans hS)
  have hB : ∀ S : Finset (Edge k m), r + 1 ≤ S.card →
      (univ.filter fun c : Vtx k m → Fin (k - 1) => ∀ i ∈ S, cpart c i = false).card ≤
        (k - 1) ^ (k * m - t) :=
    fun S hS => neg_clause (by omega) t S (htr.trans hS)
  have hcrit := criterion (P := Fin k → Fin m) (Q := Vtx k m → Fin (k - 1)) r
    (m ^ (k - t)) ((k - 1) ^ (k * m - t)) hr clique cpart
    (fun S hS => by convert hA S hS) (fun S hS => by convert hB S hS)
    (fun C hC => by
      refine (Nat.mul_le_mul_left 2 (pos_clause C)).trans ?_
      simp only [Fintype.card_fun, Fintype.card_fin]
      have : m ^ k = m ^ (k - 2) * m ^ 2 := by rw [← pow_add]; congr 1; omega
      rw [this]
      calc 2 * (C.card * m ^ (k - 2)) = (2 * C.card) * m ^ (k - 2) := by ring
        _ ≤ m ^ 2 * m ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring)
    hs cliqueFn_clique (cliqueFn_cpart (by omega))
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod] at hcrit
  rcases hcrit with h | h
  · left
    have hpos : 0 < (k - 1) ^ (k * m - t) := Nat.pow_pos (by omega)
    have htkm : t ≤ k * m := htk.trans (Nat.le_mul_of_pos_right _ hm)
    have : (k - 1) ^ (k * m) = (k - 1) ^ (k * m - t) * (k - 1) ^ t := by
      rw [← pow_add]; congr 1; omega
    rw [this] at h
    have : (k - 1) ^ (k * m - t) * (k - 1) ^ t ≤ (k - 1) ^ (k * m - t) * (s * r ^ (r + 1)) := by
      calc _ ≤ s * (r ^ (r + 1) * (k - 1) ^ (k * m - t)) := h
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this hpos
  · right
    have hpos : 0 < m ^ (k - t) := Nat.pow_pos hm
    have : m ^ k = m ^ (k - t) * m ^ t := by rw [← pow_add]; congr 1; omega
    rw [this] at h
    have : m ^ (k - t) * m ^ t ≤ m ^ (k - t) * (2 * (s * (r + r) ^ (r + 1))) := by
      calc _ ≤ 2 * (s * ((r + r) ^ (r + 1) * m ^ (k - t))) := h
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this hpos

/-- The number of input variables of `cliqueFn k m` is at most `(k m)²`. -/
theorem card_edge_le (k m : ℕ) : Fintype.card (Edge k m) ≤ (k * m) ^ 2 := by
  refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
  simp [Fintype.card_prod, sq]

/-- **Superpolynomial instance.** With `m = (2t)^(8t)` and `k = m + 1`, every monotone circuit
for transversal `k`-clique has at least `(2t)^(4t² - 2) / 2` gates. The number of input
variables is `N ≤ (2t)^(48 t)`, and `N ^ (t / 13) ≤ 2 s`: since `t` grows like
`log N / log log N`, the size is `N ^ Ω(log N / log log N)`. -/
theorem clique_superpoly (t s : ℕ) (ht : 1 ≤ t)
    (hs : HasMonoCircuit (cliqueFn ((2 * t) ^ (8 * t) + 1) ((2 * t) ^ (8 * t))) s) :
    (2 * t) ^ (4 * t ^ 2 - 2) ≤ 2 * s ∧
      Fintype.card (Edge ((2 * t) ^ (8 * t) + 1) ((2 * t) ^ (8 * t))) ≤ (2 * t) ^ (48 * t) ∧
      Fintype.card (Edge ((2 * t) ^ (8 * t) + 1) ((2 * t) ^ (8 * t))) ^ (t / 13) ≤ 2 * s := by
  set m := (2 * t) ^ (8 * t) with hmdef
  have h2t : 2 ≤ 2 * t := by omega
  have hm2 : 2 ≤ m := (Nat.le_self_pow (by omega) _).trans' h2t |>.trans' le_rfl
  have hm : 1 ≤ m := by omega
  have htm : t ≤ m := le_trans (by omega) (Nat.le_self_pow (by omega : 8 * t ≠ 0) (2 * t))
  have hrm : 2 * (2 * t ^ 2) ≤ m ^ 2 := by
    rw [hmdef, ← pow_mul]
    calc 2 * (2 * t ^ 2) = (2 * t) ^ 2 := by ring
      _ ≤ (2 * t) ^ (8 * t * 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hmain := clique_lower_bound (m + 1) m t (2 * t ^ 2) s (by omega) hm (by omega)
    (by nlinarith) (by omega) hrm hs
  simp only [Nat.add_sub_cancel] at hmain
  -- both alternatives give `(2t)^(8t²) ≤ 2 s (2t)^(4t²+2)`
  set B := (2 * t) ^ (4 * t ^ 2 + 2) with hB
  have hB' : (2 * t ^ 2 + 2 * t ^ 2) ^ (2 * t ^ 2 + 1) = B := by
    rw [hB, show 4 * t ^ 2 + 2 = 2 * (2 * t ^ 2 + 1) by ring, pow_mul]; congr 1; ring
  have hle : (2 * t ^ 2) ^ (2 * t ^ 2 + 1) ≤ B := by
    rw [← hB']; exact Nat.pow_le_pow_left (by omega) _
  have hmt : m ^ t = (2 * t) ^ (8 * t ^ 2) := by rw [hmdef, ← pow_mul]; congr 1; ring
  have hkey : (2 * t) ^ (8 * t ^ 2) ≤ 2 * s * B := by
    rcases hmain with h | h
    · rw [hmt] at h
      calc _ ≤ s * (2 * t ^ 2) ^ (2 * t ^ 2 + 1) := h
        _ ≤ s * B := Nat.mul_le_mul_left _ hle
        _ ≤ 2 * s * B := Nat.mul_le_mul_right _ (by omega)
    · rw [hmt, hB'] at h; calc _ ≤ _ := h
        _ = 2 * s * B := by ring
  have hsplit : (2 * t) ^ (8 * t ^ 2) = (2 * t) ^ (4 * t ^ 2 - 2) * B := by
    rw [hB, ← pow_add]; congr 1
    have : 2 ≤ 4 * t ^ 2 := by nlinarith
    omega
  have hBpos : 0 < B := Nat.pow_pos (by omega)
  have hfirst : (2 * t) ^ (4 * t ^ 2 - 2) ≤ 2 * s := by
    rw [hsplit] at hkey
    exact Nat.le_of_mul_le_mul_right hkey hBpos
  have hN : Fintype.card (Edge (m + 1) m) ≤ (2 * t) ^ (48 * t) := by
    refine (card_edge_le _ _).trans ?_
    have h1 : (m + 1) * m ≤ m ^ 3 := by
      have : m + 1 ≤ m ^ 2 := by nlinarith
      calc (m + 1) * m ≤ m ^ 2 * m := Nat.mul_le_mul_right _ this
        _ = m ^ 3 := by ring
    calc ((m + 1) * m) ^ 2 ≤ (m ^ 3) ^ 2 := Nat.pow_le_pow_left h1 _
      _ = (2 * t) ^ (48 * t) := by rw [hmdef, ← pow_mul, ← pow_mul]; congr 1; ring
  refine ⟨hfirst, hN, ?_⟩
  calc Fintype.card (Edge (m + 1) m) ^ (t / 13) ≤ ((2 * t) ^ (48 * t)) ^ (t / 13) :=
        Nat.pow_le_pow_left hN _
    _ = (2 * t) ^ (48 * t * (t / 13)) := by rw [← pow_mul]
    _ ≤ (2 * t) ^ (4 * t ^ 2 - 2) := by
        apply Nat.pow_le_pow_right (by omega)
        have hq : 13 * (t / 13) ≤ t := Nat.mul_div_le t 13
        rcases Nat.eq_zero_or_pos (t / 13) with h0 | h0
        · rw [h0]; simp
        · have ht13 : 13 ≤ t := by omega
          have : 48 * t * (t / 13) * 13 ≤ 48 * t * t := by
            calc 48 * t * (t / 13) * 13 = 48 * t * (13 * (t / 13)) := by ring
              _ ≤ 48 * t * t := Nat.mul_le_mul_left _ hq
          have : 48 * t * (t / 13) + 2 ≤ 4 * t ^ 2 := by nlinarith
          omega
    _ ≤ 2 * s := hfirst

end MonoCircuit

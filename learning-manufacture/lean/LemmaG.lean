import PCExpander
import TreeResLinBarrier

/-! # Lemma G: linear PC degree lower bounds for 2-stifled predicates on expanding wirings

* `Stifled2 k P`: for every two positions `B` and every bit `b`, the other `k − 2` positions can
  be fixed so that `P ≡ b`. For `k = 5` this is the tree-like team's `Forcing3`
  (`stifled2_of_forcing3`; e.g. `maj5`).
* `WiringK k n m`: `m` injective `k`-scopes on `n` variables (`WiringK 5 = Wiring`).
* `canonCNFk P S y`: the canonical CNF of `P(x_{S j}) = y j` for all `j` (equal to `canonCNF` for
  `k = 5`); its PC axioms are `clausePoly F '' canonCNFk P S y`.
* `bd_card_ge` (Claim 1): `|N(T)| ≥ (k−1−ε)|T|` gives at least `(1−2ε)|T|/3` boundary clusters.
* **`lemmaG`**: if `|N(T)| ≥ (k−1−ε)|T|` for `|T| ≤ s` (`ε < 1/2`) and every set `X` of at most
  `max D k` variables has at most `L` occurrences with `6·C(k−1,2)·L ≤ (1−2ε)s`, then there is no
  PC refutation of degree `≤ D`, over any field and for every `y`.
* **`lemmaG_degree`** (bounded variable degree `d₀`): every PC refutation has degree
  `> (1−2ε)s / (6·d₀·C(k−1,2))`.
* `lemmaG_forcing3`: the `k = 5` form with the tree-like team's `Expands S s` (ε = 1/4):
  degree `> s/(72 d₀)`.
-/

set_option linter.unusedSectionVars false

namespace PCLower

open Finset HardHalf

/-- `P` is 2-stifled: fixing all but any two positions suitably forces either output. -/
def Stifled2 (k : ℕ) (P : (Fin k → Bool) → Bool) : Prop :=
  ∀ B : Finset (Fin k), B.card = 2 → ∀ b : Bool, ∃ z : Fin k → Bool,
    ∀ x : Fin k → Bool, (∀ p, p ∉ B → x p = z p) → P x = b

theorem stifled2_of_forcing3 {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P) : Stifled2 5 P := by
  intro B hB b
  have hA : (univ \ B).card = 3 := by rw [card_sdiff_of_subset (subset_univ _), hB]; rfl
  obtain ⟨z, hz⟩ := hP (univ \ B) hA b
  exact ⟨z, fun x hx => hz x fun p hp => hx p (mem_sdiff.1 hp).2⟩

theorem stifled2_maj5 : Stifled2 5 maj5 := stifled2_of_forcing3 forcing3_maj5

/-- `m` injective `k`-scopes on `n` variables. -/
abbrev WiringK (k n m : ℕ) := Fin m → (Fin k ↪ Fin n)

variable {k n m : ℕ}

/-- The canonical CNF of the constraints `P(x_{S j}) = y j`. -/
def canonCNFk (P : (Fin k → Bool) → Bool) (S : WiringK k n m) (y : Fin m → Bool) :
    Set (Clause (Fin n)) :=
  {C | ∃ j z, P z ≠ y j ∧ C = univ.image fun p => (S j p, !z p)}

theorem canonCNFk_eq (P : (Fin 5 → Bool) → Bool) (S : Wiring n m) (y : Fin m → Bool) :
    canonCNFk P S y = canonCNF (fun _ => P) (fun j k => S j k) y := rfl

/-- The neighbourhood of a set of outputs. -/
def nbhdK (S : WiringK k n m) (T : Finset (Fin m)) : Finset (Fin n) :=
  T.biUnion fun j => univ.image (S j)

/-- The occurrences (output, position) of the variables of `X`. -/
def slots (S : WiringK k n m) (X : Finset (Fin n)) : Finset (Fin m × Fin k) :=
  univ.filter fun q => S q.1 q.2 ∈ X

/-- The frame of Lemma G: constraint `j` is `P(x_{S j}) = y j`; the cluster `(j, B)` (with
`|B| = 2`) is the set of variables of `j` outside the two positions `B`. -/
def gFrame (P : (Fin k → Bool) → Bool) (S : WiringK k n m) (y : Fin m → Bool) :
    Frame (Fin n) (Fin m) (Fin m × Finset (Fin k)) where
  con j α := P (fun p => α (S j p)) = y j
  vars j := univ.image (S j)
  local_ j α β h hα := by
    have : (fun p => β (S j p)) = fun p => α (S j p) :=
      funext fun p => (h _ (mem_image_of_mem _ (mem_univ p))).symm
    simp only [this]; exact hα
  vset c := if c.2.card = 2 then (univ \ c.2).image (S c.1) else ∅

section Claims

variable (P : (Fin k → Bool) → Bool) (S : WiringK k n m) (y : Fin m → Bool)

/-- Positions of `j` whose variable is read by no other member of `T`. -/
def uniq (T : Finset (Fin m)) (j : Fin m) : Finset (Fin k) :=
  univ.filter fun p => ∀ j' ∈ T, j' ≠ j → S j p ∉ univ.image (S j')

/-- Unique-neighbour counting: `2|N(T)| ≤ k|T| + Σ_j #unique positions of j`. -/
theorem uniq_count (T : Finset (Fin m)) :
    2 * (nbhdK S T).card ≤ k * T.card + ∑ j ∈ T, (uniq S T j).card := by
  classical
  set N := nbhdK S T
  set E : Finset (Fin m × Fin k) := T ×ˢ univ
  set U : Finset (Fin m × Fin k) := E.filter fun q => q.2 ∈ uniq S T q.1
  set φ : Fin m × Fin k → Fin n := fun q => S q.1 q.2
  have maps : ∀ A ⊆ E, Set.MapsTo φ A N := by
    intro A hA q hq
    obtain ⟨h1, -⟩ := mem_product.1 (hA hq)
    exact mem_biUnion.2 ⟨q.1, h1, mem_image.2 ⟨q.2, mem_univ _, rfl⟩⟩
  have cE : E.card = ∑ v ∈ N, (E.filter fun q => φ q = v).card :=
    card_eq_sum_card_fiberwise (maps E subset_rfl)
  have cU : U.card = ∑ v ∈ N, (U.filter fun q => φ q = v).card :=
    card_eq_sum_card_fiberwise (maps U (filter_subset _ _))
  have hE : E.card = k * T.card := by simp [E, card_product, mul_comm]
  have hU : U.card = ∑ j ∈ T, (uniq S T j).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := T)
      (fun q hq => (mem_product.1 (mem_filter.1 hq).1).1)]
    refine sum_congr rfl fun j hj => ?_
    have : U.filter (fun q => q.1 = j) =
        (uniq S T j).map ⟨fun p => (j, p), fun a b h => (Prod.mk.inj h).2⟩ := by
      ext ⟨j', p⟩
      simp only [U, E, mem_filter, mem_product, mem_univ, and_true, mem_map]
      constructor
      · rintro ⟨⟨_, hp⟩, rfl⟩; exact ⟨p, hp, rfl⟩
      · rintro ⟨p', hp', h⟩
        have h1 : j = j' := congrArg Prod.fst h
        have h2 : p' = p := congrArg Prod.snd h
        subst h1 h2
        exact ⟨⟨hj, hp'⟩, rfl⟩
    rw [this, card_map]
  have per : ∀ v ∈ N, 2 ≤ (E.filter fun q => φ q = v).card + (U.filter fun q => φ q = v).card := by
    intro v hv
    obtain ⟨j, hj, hv'⟩ := mem_biUnion.1 hv
    obtain ⟨p, -, rfl⟩ := mem_image.1 hv'
    have hjp : (j, p) ∈ E.filter fun q => φ q = S j p := mem_filter.2 ⟨by simp [E, hj], rfl⟩
    have h1 : 1 ≤ (E.filter fun q => φ q = S j p).card := card_pos.2 ⟨_, hjp⟩
    by_cases h2 : 2 ≤ (E.filter fun q => φ q = S j p).card
    · omega
    have hu : (j, p) ∈ U.filter fun q => φ q = S j p := by
      refine mem_filter.2 ⟨mem_filter.2 ⟨by simp [E, hj], ?_⟩, rfl⟩
      simp only [uniq, mem_filter, mem_univ, true_and]
      intro j' hj' hne hmem
      obtain ⟨p', -, hp'⟩ := mem_image.1 hmem
      have hq : (j', p') ∈ E.filter fun q => φ q = S j p := mem_filter.2 ⟨by simp [E, hj'], hp'⟩
      have : 1 < (E.filter fun q => φ q = S j p).card :=
        one_lt_card.2 ⟨_, hjp, _, hq, fun h => hne (congrArg Prod.fst h).symm⟩
      omega
    have := card_pos.2 ⟨_, hu⟩
    omega
  have := sum_le_sum per
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← cE, ← cU, hE, hU] at this
  linarith

/-- **Claim 1.** Expansion `|N(T)| ≥ (k−1−ε)|T|` gives `≥ (1−2ε)|T|/3` boundary clusters. -/
theorem bd_card_ge (hk : 2 ≤ k) (hP : Stifled2 k P) {ε : ℝ} (T : Finset (Fin m))
    (hT : ((k : ℝ) - 1 - ε) * T.card ≤ (nbhdK S T).card) :
    (1 - 2 * ε) / 3 * T.card ≤ ((gFrame P S y).bd T).card := by
  classical
  set good := T.filter fun j => k ≤ (uniq S T j).card + 2
  -- the counting
  have hsum : ∑ j ∈ T, (uniq S T j).card + 3 * T.card ≤ k * T.card + 3 * good.card := by
    have : ∀ j ∈ T, (uniq S T j).card + 3 ≤ k + 3 * (if k ≤ (uniq S T j).card + 2 then 1 else 0) := by
      intro j _
      have : (uniq S T j).card ≤ k := (card_le_univ _).trans (by simp)
      split_ifs with h <;> omega
    have := sum_le_sum this
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole] at this
    simpa [good, mul_comm] using this
  have hc := uniq_count S T
  have hgood : (1 - 2 * ε) / 3 * T.card ≤ good.card := by
    have h1 : (2 * (nbhdK S T).card : ℝ) + 3 * T.card ≤ 2 * k * T.card + 3 * good.card := by
      have : 2 * (nbhdK S T).card + 3 * T.card ≤ 2 * k * T.card + 3 * good.card := by
        nlinarith
      exact_mod_cast this
    nlinarith
  refine hgood.trans ?_
  -- each good output gives a boundary cluster
  have hB : ∀ j, ∃ B : Finset (Fin k), j ∈ good → univ \ uniq S T j ⊆ B ∧ B.card = 2 := by
    intro j
    by_cases hj : j ∈ good
    · have h2 := (mem_filter.1 hj).2
      have hc : (univ \ uniq S T j).card ≤ 2 := by
        rw [card_sdiff_of_subset (subset_univ _)]; simp; omega
      obtain ⟨B, h1, -, h3⟩ := exists_subsuperset_card_eq (subset_univ _) hc
        (by simp; omega : 2 ≤ (univ : Finset (Fin k)).card)
      exact ⟨B, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hj⟩
  choose B hB using hB
  have hmaps : ∀ j ∈ good, (j, B j) ∈ (gFrame P S y).bd T := by
    intro j hj
    obtain ⟨hsub, hcard⟩ := hB j hj
    have hjT := (mem_filter.1 hj).1
    have hvs : (gFrame P S y).vset (j, B j) = (univ \ B j).image (S j) := by
      simp [gFrame, hcard]
    refine (gFrame P S y).mem_bd.2 ⟨j, hjT, ?_, fun j' hj' hne => ?_⟩
    · obtain ⟨z, hz⟩ := hP (B j) hcard (y j)
      refine ⟨fun v => if h : ∃ p, S j p = v then z h.choose else false, fun α hα => ?_⟩
      show P (fun p => α (S j p)) = y j
      refine hz _ fun p hp => ?_
      have hmem : S j p ∈ (gFrame P S y).vset (j, B j) := by
        rw [hvs]; exact mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hp⟩)
      rw [hα _ hmem]
      have h : ∃ p', S j p' = S j p := ⟨p, rfl⟩
      simp only [h, ↓reduceDIte]
      rw [(S j).injective h.choose_spec]
    · rw [hvs]
      refine disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      have hpu : p ∈ uniq S T j := by
        by_contra h
        exact (mem_sdiff.1 hp).2 (hsub (mem_sdiff.2 ⟨mem_univ _, h⟩))
      exact (mem_filter.1 hpu).2 j' hj' hne hv'
  have := card_le_card_of_injOn (fun j => (j, B j)) (fun j hj => hmaps j hj)
    (fun a _ b _ h => congrArg Prod.fst h)
  exact_mod_cast this

/-- Overlap: the clusters meeting `X` number at most `C(k−1,2)` per occurrence. -/
theorem nb_card_le (X : Finset (Fin n)) :
    ((gFrame P S y).nb X).card ≤ (k - 1).choose 2 * (slots S X).card := by
  classical
  have hsub : (gFrame P S y).nb X ⊆ (slots S X).biUnion fun q =>
      (powersetCard 2 (univ.erase q.2)).image fun B => (q.1, B) := by
    rintro ⟨j, B⟩ hc
    rw [Frame.mem_nb] at hc
    obtain ⟨v, hv, hvX⟩ := not_disjoint_iff.1 hc
    simp only [gFrame] at hv
    split_ifs at hv with hB
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      refine mem_biUnion.2 ⟨(j, p), by simp [slots, hvX], mem_image.2 ⟨B, ?_, rfl⟩⟩
      refine mem_powersetCard.2 ⟨fun b hb => mem_erase.2 ⟨?_, mem_univ _⟩, hB⟩
      rintro rfl; exact (mem_sdiff.1 hp).2 hb
    · simp at hv
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [mul_comm]
  refine (sum_le_sum fun q _ => card_image_le).trans ?_
  simp only [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    sum_const, smul_eq_mul]
  rfl

theorem canon_axioms (F : Type*) [Field F] :
    ∀ f ∈ clausePoly F '' canonCNFk P S y, ∃ j, f.vars ⊆ (gFrame P S y).vars j ∧
      ∀ α, (gFrame P S y).con j α → MvPolynomial.eval (fun v => bval F (α v)) f = 0 := by
  rintro _ ⟨C, ⟨j, z, hz, rfl⟩, rfl⟩
  refine ⟨j, (vars_clausePoly _).trans ?_, fun α hα => ?_⟩
  · intro v hv
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hv
    obtain ⟨p, -, rfl⟩ := mem_image.1 hl
    exact mem_image_of_mem _ (mem_univ p)
  · rw [eval_clausePoly]
    have hne : (fun p => α (S j p)) ≠ z := fun e => hz (e ▸ hα)
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
    refine ⟨(S j p, !z p), mem_image.2 ⟨p, mem_univ _, rfl⟩, ?_⟩
    simp only
    cases h : α (S j p) <;> cases h' : z p <;> simp_all

end Claims

/-- **Lemma G.** Let `P` be 2-stifled of arity `k ≥ 3`, and let the wiring satisfy
`|N(T)| ≥ (k−1−ε)|T|` for all `|T| ≤ s`, with `ε < 1/2` and `s ≥ 2`. If every set of at most
`max D k` variables has `L` occurrences with `6·C(k−1,2)·L ≤ (1−2ε)s`, then for every `y` and
every field `F` there is no PC refutation of degree `≤ D` of the canonical CNF. -/
theorem lemmaG (F : Type*) [Field F] {P : (Fin k → Bool) → Bool} (hk : 3 ≤ k) (hP : Stifled2 k P)
    (S : WiringK k n m) (y : Fin m → Bool) {ε : ℝ} (hε : ε < 1 / 2) {s D : ℕ} (hs : 2 ≤ s)
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → ((k : ℝ) - 1 - ε) * T.card ≤ (nbhdK S T).card)
    (hL : ∀ X : Finset (Fin n), X.card ≤ max D k →
      6 * ((k - 1).choose 2 : ℝ) * (slots S X).card ≤ (1 - 2 * ε) * s) :
    ¬ PCRefutes (clausePoly F '' canonCNFk P S y) D := by
  set G := gFrame P S y
  have hδ : 0 < (1 - 2 * ε) / 3 := by linarith
  have hnb : ∀ X : Finset (Fin n), X.card ≤ max D k →
      2 * ((G.nb X).card : ℝ) ≤ (1 - 2 * ε) / 3 * s := by
    intro X hX
    have h1 : ((G.nb X).card : ℝ) ≤ (k - 1).choose 2 * (slots S X).card := by
      exact_mod_cast nb_card_le P S y X
    have := hL X hX
    nlinarith
  refine G.mn_no_refutation hδ hs (fun T _ => bd_card_ge P S y (by omega) hP T (hexp T ‹_›))
    (fun X hX => hnb X (hX.trans (le_max_left _ _))) (fun j => hnb _ ?_) (canon_axioms P S y F)
  refine (card_image_le.trans ?_).trans (le_max_right _ _)
  simp

/-- The occurrences of `X` are at most `d₀|X|` when every variable occurs at most `d₀` times. -/
theorem slots_card_le (S : WiringK k n m) {d₀ : ℕ}
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin k => S q.1 q.2 = v).card ≤ d₀)
    (X : Finset (Fin n)) : (slots S X).card ≤ d₀ * X.card := by
  classical
  have : slots S X = X.biUnion fun v => univ.filter fun q : Fin m × Fin k => S q.1 q.2 = v := by
    ext q; simp [slots]
  rw [this]
  refine card_biUnion_le.trans ?_
  calc ∑ v ∈ X, _ ≤ ∑ _v ∈ X, d₀ := sum_le_sum fun v _ => hdeg v
    _ = d₀ * X.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Lemma G, bounded-degree form.** If every variable occurs at most `d₀ ≥ 1` times and
`k ≤ (1−2ε)s / (6 d₀ C(k−1,2))`, every PC refutation of the canonical CNF has degree
`> (1−2ε)s / (6 d₀ C(k−1,2))`. -/
theorem lemmaG_degree (F : Type*) [Field F] {P : (Fin k → Bool) → Bool} (hk : 3 ≤ k)
    (hP : Stifled2 k P) (S : WiringK k n m) (y : Fin m → Bool) {ε : ℝ} (hε : ε < 1 / 2)
    {s d₀ : ℕ} (hs : 2 ≤ s) (hd₀ : 1 ≤ d₀)
    (hexp : ∀ T : Finset (Fin m), T.card ≤ s → ((k : ℝ) - 1 - ε) * T.card ≤ (nbhdK S T).card)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin k => S q.1 q.2 = v).card ≤ d₀)
    (hkb : (k : ℝ) ≤ (1 - 2 * ε) * s / (6 * d₀ * (k - 1).choose 2))
    {D : ℕ} (hD : PCRefutes (clausePoly F '' canonCNFk P S y) D) :
    (1 - 2 * ε) * s / (6 * d₀ * (k - 1).choose 2) < D := by
  by_contra hlt
  push Not at hlt
  have hC : (0 : ℝ) < (k - 1).choose 2 := by
    have : 0 < (k - 1).choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hpos : (0 : ℝ) < 6 * d₀ * (k - 1).choose 2 := by
    have : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
    positivity
  refine lemmaG F hk hP S y hε hs hexp (fun X hX => ?_) hD
  have h1 : ((slots S X).card : ℝ) ≤ d₀ * X.card := by exact_mod_cast slots_card_le S hdeg X
  have h2 : (X.card : ℝ) ≤ (1 - 2 * ε) * s / (6 * d₀ * (k - 1).choose 2) := by
    rcases le_max_iff.1 hX with h | h
    · exact le_trans (by exact_mod_cast h) hlt
    · exact le_trans (by exact_mod_cast h) hkb
  rw [le_div_iff₀ hpos] at h2
  have h0 : (0 : ℝ) ≤ (k - 1).choose 2 := hC.le
  nlinarith

/-- `Expands S s` (`4|N(T)| > 15|T|`) is the expansion hypothesis of Lemma G with `ε = 1/4`. -/
theorem expands_hexp {S : Wiring n m} {s : ℕ} (h : Expands S s) :
    ∀ T : Finset (Fin m), T.card ≤ s →
      (((5 : ℕ) : ℝ) - 1 - 1 / 4) * T.card ≤ (nbhdK (k := 5) S T).card := by
  intro T hT
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · simp [h0]
  have := h T hpos hT
  have e : nbhdK (k := 5) S T = nbhd S T := rfl
  rw [e]
  have : (15 * T.card : ℝ) < 4 * (nbhd S T).card := by exact_mod_cast this
  push_cast
  linarith

/-- **Lemma G for 3-forcing 5-ary predicates (e.g. `maj5`) on `Expands` wirings.** If every
variable occurs at most `d₀ ≥ 1` times and `360 d₀ ≤ s`, every PC refutation (any field) of the
canonical CNF of `goldCSP P S y` has degree `> s / (72 d₀)`, for every `y`. -/
theorem lemmaG_forcing3 (F : Type*) [Field F] {P : (Fin 5 → Bool) → Bool} (hP : Forcing3 P)
    {S : Wiring n m} {s d₀ : ℕ} (h : Expands S s) (hd₀ : 1 ≤ d₀) (hs : 360 * d₀ ≤ s)
    (hdeg : ∀ v, (univ.filter fun q : Fin m × Fin 5 => S q.1 q.2 = v).card ≤ d₀)
    (y : Fin m → Bool) {D : ℕ}
    (hD : PCRefutes (clausePoly F '' canonCNF (fun _ => P) (fun j k => S j k) y) D) :
    (s : ℝ) / (72 * d₀) < D := by
  have hd : (1 : ℝ) ≤ d₀ := by exact_mod_cast hd₀
  have hsr : (360 * d₀ : ℝ) ≤ s := by exact_mod_cast hs
  have hC : ((5 - 1).choose 2 : ℝ) = 6 := by norm_num [Nat.choose]
  have := lemmaG_degree F (k := 5) (by norm_num) (stifled2_of_forcing3 hP) S y
    (ε := 1 / 4) (by norm_num) (s := s) (by omega) hd₀ (expands_hexp h) hdeg
    (by rw [hC, le_div_iff₀ (by positivity)]; push_cast; linarith) (by rwa [canonCNFk_eq])
  rw [hC] at this
  convert this using 1
  field_simp
  ring

end PCLower

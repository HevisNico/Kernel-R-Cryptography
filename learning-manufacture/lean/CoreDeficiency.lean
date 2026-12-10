import KUniform
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Real.Basic

/-! # Binary cores and local deficiency: support obstructions to `k`-wise uniformity

This file machine-checks the parts of collaborator KX's binary-core lemma and local-deficiency
lemma that referee R10 marked as easy to formalise, and the two medium items R10 listed with them
(a connected core of degree `≤ 2` with a leg peels from `∅`; the sign obstruction). KX proved both
lemmas on paper in the report on (K) at fixed `b`; R10 refereed them ([paper, proved]) and
corrected the rank-`1` claim. Both lemmas extend Lemma 4 of `last-gate/CIRCUIT-RUNGS.md`, §5.5.
The proofs use the (PEEL) count of `KUniform.lean` as it stands (`card_extensions_eq` through
`card_fibre` and `card_solSet`), its order independence (`peelsRel_of_forall`) and its counting
form of `k`-wise uniformity (`boundary_kwise_uniform`).

Setting. As in `KUniform.lean` (namespace `KUniform`): a group `G` (finite, with decidable
equality, for the counts), scopes `W : Fin m → Fin 3 → Fin n`, a right-hand side `b`,
`Sat_b(I) = solSet W b I`, `vars(I) = vars W I`, `∂₁I = privates W I` (the private variables, or
legs), `deg_I(v) = degIn W I v`, `∂S = boundary W S`, `PeelsRel W K I` and the fibres
`fibre W b I K x`. New here:
- `proj W b I K` is `proj_K Sat_b(I) ⊆ G^K`, the restrictions `y|_K` (`Finset.restrict`) of the
  solutions `y` of `I`;
- `KWise W b S k` is the counting `k`-wise uniformity of the boundary projection of `Sat_b(S)`
  that `KUniform.boundary_kwise_uniform` concludes: for every `K ⊆ ∂S` with `|K| ≤ k`, all fibres
  of `Sat_b(S)` over `G^K` have the same size;
- `BinaryCore W I K` (KX's binary core with visible set `K`): every constraint of `I` has exactly
  one position in `K`, and its variable is private to `I`; `F_I = vars(I) ∖ K`;
- `conGraph W I`: the graph on `I` in which two constraints are adjacent when they share a
  variable.

In KX's notation `t_I = log_{|G|} |Sat_b(I)| − (|vars(I)| − |I|)` and
`D_I = |∂₁I| − |vars(I)| + |I|`, so `|Sat_b(I)| / |G|^{|∂₁I|} = |G|^{t_I − D_I}`; `I ⊆ S` is
stuck if `∂₁I ⊆ ∂S`, and it peels from `∅` if `PeelsRel W ∅ I` (then `t_I = 0`).

Main results
1. Projections. `mem_proj`, `restrict_mem_proj_iff` : `x|_K ∈ proj_K Sat_b(I)` iff the fibre of
   `Sat_b(I)` over `x|_K` is nonempty. `proj_ne_univ_of_card_lt` : `|Sat_b(I)| < |G|^{|K|}` gives
   `proj_K Sat_b(I) ≠ G^K`. `card_sdiff_proj` : at least `|G|^{|K|} − |Sat_b(I)|` points of
   `G^K` are missed (`Pr[N = 0] ≥ 1 − E N`, counting form).
2. Local deficiency (KX). `proj_mono` : `I ⊆ S` and `K ⊆ vars(I)` give
   `proj_K Sat_b(S) ⊆ proj_K Sat_b(I)`; `proj_ne_univ_of_subset`. `card_proj_le_of_subset` :
   `|proj_K Sat_b(S)| ≤ |Sat_b(I)|`, so for `K = ∂₁I` the projection covers a fraction at most
   `|G|^{t_I − D_I}` of `G^{∂₁I}`. `card_proj_mul_le` : `|proj_K Sat_b(I)| · c ≤ |Sat_b(I)|` when
   every nonempty fibre has at least `c` points. The "peels from `∅`" form (R10):
   `proj_privates_ne_univ`, `proj_privates_ne_univ_of_subset` : if `I ⊆ S` peels from `∅` and
   `|vars(I)| < |I| + |∂₁I|` (`D_I ≥ 1`), then `proj_{∂₁I} Sat_b(S) ≠ G^{∂₁I}` for every `b` and
   every `G` with `|G| ≥ 2`.
3. Killing `k`-wise uniformity. `kWise_of_peelsRel` : `KWise` is what `boundary_kwise_uniform`
   gives. `not_kWise_of_proj_ne_univ`, `not_kWise_of_subset` : a missed point over
   `K ⊆ vars(I) ∩ ∂S` with `|K| ≤ k` makes the boundary projection of a nonempty `Sat_b(S)` not
   `k`-wise uniform. `not_kWise_of_stuck` : so does a stuck `I ⊆ S` that peels from `∅`, with
   `D_I ≥ 1` and cost `|∂₁I| ≤ k` (R10's useful form; Lemma 4 is the case of a stuck tree,
   `t_I = 0` and `D_I ≥ 1`).
4. Binary cores (KX's lemma, R10's proof). `BinaryCore.peelsRel` : `I` peels relative to `F_I`.
   `BinaryCore.card_inter` : `|vars(I) ∩ K| = |I|`. `BinaryCore.card_solSet` :
   `|Sat_b(I)| = |G|^{|F_I|}` for every `G` and every `b`. `BinaryCore.card_fibre` : every
   assignment of `F_I` extends to exactly one solution. `BinaryCore.card_solSet_eq` : the count
   does not depend on `b`. `BinaryCore.card_sdiff_proj` : `Pr[N = 0] ≥ 1 − E N`, with
   `E N = |G|^{−(r − 1)}` and `r = |I| − |F_I| + 1`. `BinaryCore.proj_ne_univ` : rank `r ≥ 2`
   (`|F_I| < |I|`) gives `proj_K Sat_b(I) ≠ G^K` for every `b`. `BinaryCore.not_kWise` : a binary
   core of rank `≥ 2` with `K ⊆ ∂S` and cost `|K| = |I| ≤ k` kills `k`-wise uniformity of every
   side `S` containing it, for every `G` with `|G| ≥ 2` and every `b` with `Sat_b(S) ≠ ∅`.
5. Connected cores of degree `≤ 2` (R10's medium item). `peelsRel_empty_of_connected` : if
   `conGraph W I` is connected, every variable lies in at most two constraints of `I` and some
   variable in exactly one (a leg), then `I` peels from `∅`. `card_solSet_of_connected` : then
   `|Sat_b(I)| = |G|^{|vars(I)| − |I|}`. `sum_degIn` (`∑_v deg_I(v) = 3|I|`),
   `three_mul_card_add_card_privates` : `3|I| + |∂₁I| = 2|vars(I)|`, so `2D_I = |∂₁I| − |I|`.
   `connected_not_kWise` : such a stuck core with more legs than constraints kills
   `|∂₁I|`-wise uniformity, for every `b` (the counting case of Lemma 4′, for these cores).
6. The sign obstruction (R10's medium item, without characters). `prod_scopes` :
   `∏_{j ∈ I} ∏_r f(W(j, r)) = ∏_v f(v)^{deg_I(v)}`. `prod_privates_eq` : for a homomorphism `φ`
   from `G` to a commutative group of exponent `2`, if every variable outside `∂₁I` has even
   `I`-degree, every solution has `∏_{v ∈ ∂₁I} φ(y_v) = ∏_{j ∈ I} φ(b_j)`.
   `sign_proj_ne_univ`, `sign_not_kWise` : with `φ` non-trivial and `∂₁I ≠ ∅`, the legs do not
   take all values, for every `b`.
7. Laws (R10's support bound). `tvUnif`, `marginal`. `one_sub_card_div_le_tvUnif` : a law
   supported on `A` is at total variation at least `1 − |A| / |α|` from uniform.
   `one_sub_le_tvUnif_marginal` : the `K`-marginal of a law on `Sat_b(S)` is at total variation at
   least `1 − |Sat_b(I)| / |G|^{|K|}` from uniform (KX's `TV ≥ 1 − |G|^{t_I − D_I}` for
   `K = ∂₁I`). `proj_eq_univ_of_marginal_uniform` : a law on `Sat_b(S)` with a uniform
   `K`-marginal forces `proj_K Sat_b(S) = G^K`.

Comparison with the paper. Items 1–6 are counts; probability appears only in item 7, where a
law is any real weight of total mass `1` (nonnegativity is not used). `BinaryCore` takes KX's
general visible set `K`, and `BinaryCore.not_kWise` asks only `K ⊆ ∂S`; the stuck case is
`K = ∂₁I`. R10's rank `r = |I| − |F_I| + 1` enters only through `|F_I| < |I|`; it is the
cyclomatic rank of the f2 graph only when that graph is connected, which is not used. R10's
`TV = Pr[N = 0]` (when `E N ≤ 1`) is formalised as the inequality `TV ≥ 1 − E N`
(`one_sub_le_tvUnif_marginal` with `I = S`; `card_sdiff_proj`). The killing statements use
`KWise`, the counting form of `KUniform.lean`, and so assume `Sat_b(S) ≠ ∅`: otherwise every
fibre is empty and `KWise` holds vacuously. In law form no such hypothesis is needed
(`proj_eq_univ_of_marginal_uniform`). `|G| ≥ 2` is assumed wherever counting is used: for the
trivial group every projection is onto. Connectivity is Mathlib's `SimpleGraph.Connected` on
`conGraph W I`. "2-regular core with a leg" is weakened to "every variable in at most two
constraints of `I`, some in exactly one". The sign obstruction allows any commutative target of
exponent `2` (`ℤˣ`, `ℤ/2`) and asks only that the variables outside `∂₁I` have even `I`-degree.

Not formalised. KX's character formula (Proposition F, for connected cores in which every unpinned
variable lies in two constraints, and its consequences), which R10 advises against formalising;
R10's corrected rank-`1` values (`TV = 1/4` for odd cycles only, `TV ≥ 2/3` for even cycles) and
the cycle count behind them; `E N` as an expectation over `x_K` and the equality `TV = Pr[N = 0]`;
the size of the projection under the sign obstruction (only non-surjectivity is proved);
Lemma 4′ for unicyclic stuck sets in general (only its counting case for cores of degree `≤ 2`);
trees and cycle ranks (Lemma 4 enters only through its count `|vars(I)| < |I| + |∂₁I|`); the
realisability of such cores in 4-regular hosts.

Credit: the lemmas are KX's, refereed by R10; the formalisation is LB's.
-/

namespace CoreDeficiency

open Finset GadgetCurriculum KUniform

/-! ## Projections of solution sets -/

section Restrict

variable {n m : ℕ} {G : Type*}

/-- Every point of `G^K` is the restriction of an assignment. -/
theorem exists_restrict_eq [One G] {K : Finset (Fin n)} (z : K → G) :
    ∃ x : Fin n → G, K.restrict x = z := by
  refine ⟨fun v => if h : v ∈ K then z ⟨v, h⟩ else 1, ?_⟩
  funext v
  simp [v.2]

/-- Two assignments have the same restriction to `K` iff they agree on `K`. -/
theorem restrict_eq_restrict_iff {K : Finset (Fin n)} {x y : Fin n → G} :
    K.restrict y = K.restrict x ↔ ∀ v ∈ K, y v = x v := by
  constructor
  · intro h v hv
    exact congrFun h ⟨v, hv⟩
  · intro h
    funext v
    exact h v v.2

/-- `G^K` has `|G|^{|K|}` points. -/
theorem card_univ_pi [Fintype G] [DecidableEq G] (K : Finset (Fin n)) :
    (univ : Finset (K → G)).card = Fintype.card G ^ K.card := by
  simp

/-- A constraint reads only the variables of its scope. -/
theorem sat_congr [Group G] {W : Fin m → Fin 3 → Fin n} {b : Fin m → G} {y y' : Fin n → G}
    {j : Fin m} (h : ∀ r, y (W j r) = y' (W j r)) : Sat W b y j ↔ Sat W b y' j := by
  simp only [Sat, h]

end Restrict

section Proj

variable {n m : ℕ} {G : Type*} [Group G] [DecidableEq G] [Fintype G]
  {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

variable (W b) in
/-- `proj_K Sat_b(I)`: the restrictions `y|_K` of the solutions `y` of `I`. -/
def proj (I : Finset (Fin m)) (K : Finset (Fin n)) : Finset (K → G) :=
  (solSet W b I).image fun y => K.restrict y

/-- **Membership in `proj_K Sat_b(I)`.** For `K ⊆ vars(I)`, a point `z ∈ G^K` lies in the
projection iff some assignment satisfying every constraint of `I` restricts to `z`. -/
theorem mem_proj {I : Finset (Fin m)} {K : Finset (Fin n)} (hK : K ⊆ vars W I) {z : K → G} :
    z ∈ proj W b I K ↔ ∃ y : Fin n → G, (∀ j ∈ I, Sat W b y j) ∧ K.restrict y = z := by
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    exact ⟨y, (mem_filter.1 hy).2.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine mem_image.2 ⟨fun v => if v ∈ vars W I then y v else 1, ?_, ?_⟩
    · refine mem_filter.2 ⟨mem_univ _, fun v hv => by simp [hv], fun j hj => ?_⟩
      refine (sat_congr fun r => ?_).2 (hy j hj)
      simp [mem_vars.2 ⟨j, hj, r, rfl⟩]
    · funext v
      simp [hK v.2]

/-- The restriction of a solution lies in the projection. -/
theorem restrict_mem_proj {I : Finset (Fin m)} {K : Finset (Fin n)} {y : Fin n → G}
    (hy : y ∈ solSet W b I) : K.restrict y ∈ proj W b I K :=
  mem_image_of_mem _ hy

/-- **`x|_K ∈ proj_K Sat_b(I)` iff the fibre of `Sat_b(I)` over `x|_K` is nonempty.** -/
theorem restrict_mem_proj_iff {I : Finset (Fin m)} {K : Finset (Fin n)} {x : Fin n → G} :
    K.restrict x ∈ proj W b I K ↔ (fibre W b I K x).Nonempty := by
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    exact ⟨y, mem_filter.2 ⟨hy, restrict_eq_restrict_iff.1 hyx⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨hy, hyx⟩ := mem_filter.1 hy
    exact mem_image.2 ⟨y, hy, restrict_eq_restrict_iff.2 hyx⟩

/-- `|proj_K Sat_b(I)| ≤ |Sat_b(I)|`. -/
theorem card_proj_le (I : Finset (Fin m)) (K : Finset (Fin n)) :
    (proj W b I K).card ≤ (solSet W b I).card :=
  card_image_le

/-- **Counting gives non-surjectivity.** If `|Sat_b(I)| < |G|^{|K|}`, then
`proj_K Sat_b(I) ≠ G^K`. -/
theorem proj_ne_univ_of_card_lt {I : Finset (Fin m)} {K : Finset (Fin n)}
    (h : (solSet W b I).card < Fintype.card G ^ K.card) : proj W b I K ≠ univ := by
  intro he
  have := card_proj_le (W := W) (b := b) I K
  rw [he, card_univ_pi] at this
  omega

/-- **The points of `G^K` missed by `proj_K Sat_b(I)`**: at least `|G|^{|K|} − |Sat_b(I)|` of
them. Divided by `|G|^{|K|}`: `Pr_{x_K}[N(x_K) = 0] ≥ 1 − E N`, with `N(x_K)` the number of
solutions of `I` over `x_K`. -/
theorem card_sdiff_proj (I : Finset (Fin m)) (K : Finset (Fin n)) :
    Fintype.card G ^ K.card - (solSet W b I).card ≤ (univ \ proj W b I K).card := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ_pi]
  have := card_proj_le (W := W) (b := b) I K
  omega

/-- A point of `G^K` outside `proj_K Sat_b(I)` is the restriction of an assignment whose fibre is
empty. -/
theorem exists_fibre_eq_empty {I : Finset (Fin m)} {K : Finset (Fin n)}
    (h : proj W b I K ≠ univ) : ∃ x : Fin n → G, fibre W b I K x = ∅ := by
  obtain ⟨z, -, hz⟩ := exists_of_ssubset (ssubset_univ_iff.2 h)
  obtain ⟨x, rfl⟩ := exists_restrict_eq z
  exact ⟨x, not_nonempty_iff_eq_empty.1 fun hne => hz (restrict_mem_proj_iff.2 hne)⟩

end Proj

/-! ## Local deficiency -/

section Deficiency

variable {n m : ℕ} {G : Type*} [Group G] [DecidableEq G] [Fintype G]
  {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- **Local deficiency, support form** (KX). If `I ⊆ S` and `K ⊆ vars(I)`, then
`proj_K Sat_b(S) ⊆ proj_K Sat_b(I)`: a solution of `S` is a solution of `I`. -/
theorem proj_mono {I S : Finset (Fin m)} {K : Finset (Fin n)} (hIS : I ⊆ S)
    (hK : K ⊆ vars W I) : proj W b S K ⊆ proj W b I K := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
  exact (mem_proj hK).2 ⟨y, fun j hj => (mem_filter.1 hy).2.2 j (hIS hj), rfl⟩

/-- **A local obstruction passes to every larger set.** If `I ⊆ S`, `K ⊆ vars(I)` and
`proj_K Sat_b(I) ≠ G^K`, then `proj_K Sat_b(S) ≠ G^K`. -/
theorem proj_ne_univ_of_subset {I S : Finset (Fin m)} {K : Finset (Fin n)} (hIS : I ⊆ S)
    (hK : K ⊆ vars W I) (h : proj W b I K ≠ univ) : proj W b S K ≠ univ := fun hS =>
  h (eq_univ_of_forall fun z => proj_mono hIS hK (by rw [hS]; exact mem_univ z))

/-- **Local deficiency, cardinal form** (KX). If `I ⊆ S` and `K ⊆ vars(I)`, then
`|proj_K Sat_b(S)| ≤ |Sat_b(I)|`. In KX's notation, with `K = ∂₁I`,
`t_I = log_{|G|} |Sat_b(I)| − (|vars(I)| − |I|)` and `D_I = |∂₁I| − |vars(I)| + |I|`, this reads
`|proj_{∂₁I} Sat_b(S)| / |G|^{|∂₁I|} ≤ |Sat_b(I)| / |G|^{|∂₁I|} = |G|^{t_I − D_I}`. -/
theorem card_proj_le_of_subset {I S : Finset (Fin m)} {K : Finset (Fin n)} (hIS : I ⊆ S)
    (hK : K ⊆ vars W I) : (proj W b S K).card ≤ (solSet W b I).card :=
  (card_le_card (proj_mono hIS hK)).trans (card_proj_le I K)

/-- **Fibre form.** If every nonempty fibre of `Sat_b(I)` over `G^K` has at least `c` points, then
`|proj_K Sat_b(I)| · c ≤ |Sat_b(I)|`. -/
theorem card_proj_mul_le {I : Finset (Fin m)} {K : Finset (Fin n)} {c : ℕ}
    (hc : ∀ x, (fibre W b I K x).Nonempty → c ≤ (fibre W b I K x).card) :
    (proj W b I K).card * c ≤ (solSet W b I).card := by
  have hsum := card_nsmul_le_sum (proj W b I K)
    (fun z => ((solSet W b I).filter fun y => K.restrict y = z).card) c fun z hz => ?_
  · rw [smul_eq_mul] at hsum
    rw [card_eq_sum_card_image (fun y => K.restrict y) (solSet W b I)]
    exact hsum
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
  have e : (solSet W b I).filter (fun y' => K.restrict y' = K.restrict y) = fibre W b I K y := by
    ext y'
    simp only [fibre, mem_filter, restrict_eq_restrict_iff]
  rw [e]
  exact hc y ⟨y, mem_filter.2 ⟨hy, fun _ _ => rfl⟩⟩

/-- **"Peels from `∅`" form, on `I`** (KX; R10). If `I` peels from `∅` (injective scopes),
`|G| ≥ 2` and `|vars(I)| < |I| + |∂₁I|` (`D_I ≥ 1`), then `proj_{∂₁I} Sat_b(I) ≠ G^{∂₁I}` for
every `b`: `|Sat_b(I)| = |G|^{|vars(I)| − |I|} < |G|^{|∂₁I|}`. -/
theorem proj_privates_ne_univ {I : Finset (Fin m)} (hW : ∀ j ∈ I, Function.Injective (W j))
    (hI : PeelsRel W ∅ I) (hG : 1 < Fintype.card G)
    (hD : (vars W I).card < I.card + (privates W I).card) :
    proj W b I (privates W I) ≠ univ := by
  refine proj_ne_univ_of_card_lt ?_
  rw [KUniform.card_solSet hW hI]
  have := hI.card_le
  rw [sdiff_empty] at this
  exact pow_lt_pow_right₀ hG (by omega)

/-- **A set that peels from `∅` with `D_I ≥ 1` is a support obstruction independent of `b`, of
cost `|∂₁I|`** (R10). If `I ⊆ S` peels from `∅` (injective scopes), `|G| ≥ 2` and
`|vars(I)| < |I| + |∂₁I|`, then `proj_{∂₁I} Sat_b(S) ≠ G^{∂₁I}` for every `b`. -/
theorem proj_privates_ne_univ_of_subset {I S : Finset (Fin m)} (hIS : I ⊆ S)
    (hW : ∀ j ∈ I, Function.Injective (W j)) (hI : PeelsRel W ∅ I) (hG : 1 < Fintype.card G)
    (hD : (vars W I).card < I.card + (privates W I).card) :
    proj W b S (privates W I) ≠ univ :=
  proj_ne_univ_of_subset hIS (fun _ => mem_vars_of_mem_privates) (proj_privates_ne_univ hW hI hG hD)

end Deficiency

/-! ## `k`-wise uniformity of a boundary projection -/

section KWise

variable {n m : ℕ} {G : Type*} [Group G] [DecidableEq G] [Fintype G]
  {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

variable (W b) in
/-- **Counting `k`-wise uniformity of the boundary projection of `Sat_b(S)`**, the conclusion of
`KUniform.boundary_kwise_uniform`: for every `K ⊆ ∂S` with `|K| ≤ k`, all fibres of `Sat_b(S)`
over `G^K` have the same size. -/
def KWise (S : Finset (Fin m)) (k : ℕ) : Prop :=
  ∀ K ⊆ boundary W S, K.card ≤ k → ∀ x x' : Fin n → G,
    (fibre W b S K x).card = (fibre W b S K x').card

/-- `KUniform.boundary_kwise_uniform` in these terms: peeling relative to every `K ⊆ ∂S` with
`|K| ≤ k` gives `KWise`. -/
theorem kWise_of_peelsRel {S : Finset (Fin m)} {k : ℕ}
    (hW : ∀ j ∈ S, Function.Injective (W j))
    (h : ∀ K ⊆ boundary W S, K.card ≤ k → PeelsRel W K S) : KWise W b S k :=
  fun _ hK hk x x' => boundary_kwise_uniform hW h hK hk x x'

/-- **A support obstruction kills `k`-wise uniformity.** If `Sat_b(S) ≠ ∅`, `K ⊆ ∂S`, `|K| ≤ k`
and `proj_K Sat_b(S) ≠ G^K`, the boundary projection of `Sat_b(S)` is not `k`-wise uniform: the
fibre over a missed point is empty, the fibre over a solution is not. -/
theorem not_kWise_of_proj_ne_univ {S : Finset (Fin m)} {K : Finset (Fin n)} {k : ℕ}
    (hS : (solSet W b S).Nonempty) (hK : K ⊆ boundary W S) (hk : K.card ≤ k)
    (h : proj W b S K ≠ univ) : ¬ KWise W b S k := by
  intro hU
  obtain ⟨x, hx⟩ := exists_fibre_eq_empty h
  obtain ⟨y, hy⟩ := hS
  have e := hU K hK hk x y
  rw [hx, card_empty] at e
  exact (card_pos.2 ⟨y, mem_filter.2 ⟨hy, fun _ _ => rfl⟩⟩).ne e

/-- **Local obstructions kill `k`-wise uniformity of every side containing them.** If `I ⊆ S`,
`K ⊆ vars(I) ∩ ∂S`, `|K| ≤ k`, `proj_K Sat_b(I) ≠ G^K` and `Sat_b(S) ≠ ∅`, the boundary
projection of `Sat_b(S)` is not `k`-wise uniform. -/
theorem not_kWise_of_subset {I S : Finset (Fin m)} {K : Finset (Fin n)} {k : ℕ} (hIS : I ⊆ S)
    (hKI : K ⊆ vars W I) (hKS : K ⊆ boundary W S) (hk : K.card ≤ k)
    (hS : (solSet W b S).Nonempty) (h : proj W b I K ≠ univ) : ¬ KWise W b S k :=
  not_kWise_of_proj_ne_univ hS hKS hk (proj_ne_univ_of_subset hIS hKI h)

/-- **A stuck set that peels from `∅` with `D_I ≥ 1` kills `|∂₁I|`-wise uniformity** (R10;
Lemma 4 is the case of a stuck tree). If `I ⊆ S` is stuck (`∂₁I ⊆ ∂S`), peels from `∅`
(injective scopes), `|vars(I)| < |I| + |∂₁I|`, `|∂₁I| ≤ k`, `|G| ≥ 2` and `Sat_b(S) ≠ ∅`, the
boundary projection of `Sat_b(S)` is not `k`-wise uniform, for every `b`. -/
theorem not_kWise_of_stuck {I S : Finset (Fin m)} {k : ℕ} (hIS : I ⊆ S)
    (hstuck : privates W I ⊆ boundary W S) (hW : ∀ j ∈ I, Function.Injective (W j))
    (hI : PeelsRel W ∅ I) (hG : 1 < Fintype.card G)
    (hD : (vars W I).card < I.card + (privates W I).card) (hk : (privates W I).card ≤ k)
    (hS : (solSet W b S).Nonempty) : ¬ KWise W b S k :=
  not_kWise_of_subset hIS (fun _ => mem_vars_of_mem_privates) hstuck hk hS
    (proj_privates_ne_univ hW hI hG hD)

end KWise

/-! ## Binary cores -/

section Binary

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

variable (W) in
/-- **Binary core with visible set `K`** (KX). Every constraint of `I` has exactly one position
whose variable lies in `K`, and that variable is private to `I`. With `K ⊆ ∂J` the constraints
are f2 constraints, and `F_I = vars(I) ∖ K` is the vertex set of their f2 graph. -/
def BinaryCore (I : Finset (Fin m)) (K : Finset (Fin n)) : Prop :=
  ∀ j ∈ I, ∃ r, W j r ∈ K ∧ W j r ∈ privates W I ∧ ∀ r', W j r' ∈ K → r' = r

/-- A private variable of `I` that lies in a constraint of `I' ⊆ I` is private to `I'`. -/
theorem mem_privates_of_subset {I I' : Finset (Fin m)} (hI : I' ⊆ I) {v : Fin n}
    (hv : v ∈ privates W I) {j : Fin m} (hj : j ∈ I') (hvj : ∃ r, W j r = v) :
    v ∈ privates W I' := by
  rw [mem_privates, degIn] at hv ⊢
  have h1 := card_le_card (filter_subset_filter (fun j => ∃ r, W j r = v) hI)
  have h2 : 0 < (I'.filter fun j => ∃ r, W j r = v).card :=
    card_pos.2 ⟨j, mem_filter.2 ⟨hj, hvj⟩⟩
  omega

/-- **A binary core peels relative to `F_I = vars(I) ∖ K`** (R10): every constraint keeps its
private `K`-variable. -/
theorem BinaryCore.peelsRel {I : Finset (Fin m)} {K : Finset (Fin n)} (h : BinaryCore W I K) :
    PeelsRel W (vars W I \ K) I := by
  refine peelsRel_of_forall fun I' hI' hne hsub => ?_
  obtain ⟨j, hj⟩ := hne
  obtain ⟨r, hrK, hrP, -⟩ := h j (hI' hj)
  exact (mem_sdiff.1 (hsub (mem_privates_of_subset hI' hrP hj ⟨r, rfl⟩))).2 hrK

/-- In a binary core the visible variables of `I` are in bijection with its constraints:
`|vars(I) ∩ K| = |I|`. -/
theorem BinaryCore.card_inter {I : Finset (Fin m)} {K : Finset (Fin n)} (h : BinaryCore W I K) :
    (vars W I ∩ K).card = I.card := by
  choose! f hfK hfP hfu using h
  have himg : vars W I ∩ K = I.image fun j => W j (f j) := by
    ext v
    simp only [mem_inter, mem_vars, mem_image]
    constructor
    · rintro ⟨⟨j, hj, r, rfl⟩, hvK⟩
      exact ⟨j, hj, by rw [hfu j hj r hvK]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj, f j, rfl⟩, hfK j hj⟩
  rw [himg, card_image_of_injOn]
  intro j₁ hj₁ j₂ hj₂ he
  have hP := hfP j₁ hj₁
  rw [mem_privates, degIn] at hP
  obtain ⟨j₀, hj₀⟩ := card_eq_one.1 hP
  have e1 : j₁ ∈ I.filter fun j => ∃ r, W j r = W j₁ (f j₁) := mem_filter.2 ⟨hj₁, f j₁, rfl⟩
  have e2 : j₂ ∈ I.filter fun j => ∃ r, W j r = W j₁ (f j₁) :=
    mem_filter.2 ⟨hj₂, f j₂, he.symm⟩
  rw [hj₀, mem_singleton] at e1 e2
  rw [e1, e2]

/-- With `K ⊆ vars(I)`, the cost of a binary core is its number of constraints: `|K| = |I|`. -/
theorem BinaryCore.card_eq {I : Finset (Fin m)} {K : Finset (Fin n)} (h : BinaryCore W I K)
    (hK : K ⊆ vars W I) : K.card = I.card := by
  rw [← h.card_inter, inter_eq_right.2 hK]

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G] {b : Fin m → G}

/-- **The binary-core count** (KX's lemma, R10's proof through (PEEL)). If `I` is a binary core
with visible set `K` and injective scopes, then `|Sat_b(I)| = |G|^{|F_I|}` with
`F_I = vars(I) ∖ K`, for every finite group `G` and every `b`. -/
theorem BinaryCore.card_solSet {I : Finset (Fin m)} {K : Finset (Fin n)} (h : BinaryCore W I K)
    (hW : ∀ j ∈ I, Function.Injective (W j)) :
    (solSet W b I).card = Fintype.card G ^ (vars W I \ K).card := by
  rw [KUniform.card_solSet hW (h.peelsRel.mono (empty_subset _))]
  have h1 := card_sdiff_add_card_inter (vars W I) K
  rw [h.card_inter] at h1
  congr 1
  omega

/-- **A binary core is the graph of a map on `G^{F_I}`.** If `I` is a binary core with visible set
`K` and injective scopes, every assignment of `F_I = vars(I) ∖ K` extends to exactly one solution
of `I`, for every `b`. -/
theorem BinaryCore.card_fibre {I : Finset (Fin m)} {K : Finset (Fin n)} (h : BinaryCore W I K)
    (hW : ∀ j ∈ I, Function.Injective (W j)) (x : Fin n → G) :
    (fibre W b I (vars W I \ K) x).card = 1 := by
  rw [KUniform.card_fibre hW sdiff_subset h.peelsRel, sdiff_sdiff_self_left, h.card_inter,
    Nat.sub_self, pow_zero]

/-- **The number of solutions of a binary core does not depend on `b`.** -/
theorem BinaryCore.card_solSet_eq {I : Finset (Fin m)} {K : Finset (Fin n)}
    (h : BinaryCore W I K) (hW : ∀ j ∈ I, Function.Injective (W j)) (b b' : Fin m → G) :
    (solSet W b I).card = (solSet W b' I).card := by
  rw [h.card_solSet hW, h.card_solSet hW]

/-- **`Pr[N = 0] ≥ 1 − E N` for a binary core, counting form.** At least
`|G|^{|K|} − |G|^{|F_I|}` points of `G^K` have no extension to a solution of `I`. With
`K ⊆ vars(I)`, `|K| = |I|` and `E N = |G|^{|F_I| − |I|} = |G|^{−(r − 1)}` with
`r = |I| − |F_I| + 1`. -/
theorem BinaryCore.card_sdiff_proj {I : Finset (Fin m)} {K : Finset (Fin n)}
    (h : BinaryCore W I K) (hW : ∀ j ∈ I, Function.Injective (W j)) :
    Fintype.card G ^ K.card - Fintype.card G ^ (vars W I \ K).card ≤
      (univ \ proj W b I K).card := by
  rw [← h.card_solSet hW]
  exact CoreDeficiency.card_sdiff_proj I K

/-- **Non-surjectivity of a binary core of rank `≥ 2`** (R10). If `I` is a binary core with
visible set `K`, injective scopes, `|F_I| < |I|` (rank `r = |I| − |F_I| + 1 ≥ 2`) and `|G| ≥ 2`,
then `proj_K Sat_b(I) ≠ G^K` for every `b`. -/
theorem BinaryCore.proj_ne_univ {I : Finset (Fin m)} {K : Finset (Fin n)} (h : BinaryCore W I K)
    (hW : ∀ j ∈ I, Function.Injective (W j)) (hG : 1 < Fintype.card G)
    (hr : (vars W I \ K).card < I.card) : proj W b I K ≠ univ := by
  refine proj_ne_univ_of_card_lt ?_
  rw [h.card_solSet hW]
  refine (pow_lt_pow_right₀ hG hr).trans_le (pow_le_pow_right₀ hG.le ?_)
  rw [← h.card_inter]
  exact card_le_card inter_subset_right

/-- **A binary stuck set of rank `≥ 2` and cost `≤ k` kills `k`-wise uniformity** (R10). Let
`I ⊆ S` be a binary core with visible set `K ⊆ vars(I) ∩ ∂S` (so its cost is `|K| = |I|`), with
injective scopes and `|F_I| < |I|`, and let `|I| ≤ k` and `|G| ≥ 2`. For every `b` with
`Sat_b(S) ≠ ∅`, the boundary projection of `Sat_b(S)` is not `k`-wise uniform. -/
theorem BinaryCore.not_kWise {I S : Finset (Fin m)} {K : Finset (Fin n)} {k : ℕ} (hIS : I ⊆ S)
    (h : BinaryCore W I K) (hKI : K ⊆ vars W I) (hKS : K ⊆ boundary W S)
    (hW : ∀ j ∈ I, Function.Injective (W j)) (hG : 1 < Fintype.card G)
    (hr : (vars W I \ K).card < I.card) (hk : I.card ≤ k) (hS : (solSet W b S).Nonempty) :
    ¬ KWise W b S k :=
  not_kWise_of_subset hIS hKI hKS (h.card_eq hKI ▸ hk) hS (h.proj_ne_univ hW hG hr)

end Binary

/-! ## Connected cores of degree `≤ 2` -/

section Connected

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

variable (W) in
/-- The constraint graph of `I`: two distinct constraints of `I` are adjacent when their scopes
share a variable. -/
def conGraph (I : Finset (Fin m)) : SimpleGraph I where
  Adj a c := a ≠ c ∧ ∃ r r', W a r = W c r'
  symm := ⟨fun _ _ ⟨hne, r, r', h⟩ => ⟨hne.symm, r', r, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **A connected core of degree `≤ 2` with a leg peels from `∅`** (R10). If the constraint graph
of `I` is connected, every variable lies in at most two constraints of `I`, and some variable lies
in exactly one (a leg), then `I` peels from `∅`. A nonempty proper `I' ⊂ I` has a constraint
adjacent to one outside `I'`; their shared variable has `I`-degree `2`, hence `I'`-degree `1`. -/
theorem peelsRel_empty_of_connected {I : Finset (Fin m)} (hconn : (conGraph W I).Connected)
    (hdeg : ∀ v, degIn W I v ≤ 2) (hleg : (privates W I).Nonempty) : PeelsRel W ∅ I := by
  refine peelsRel_of_forall fun I' hI' hne hsub => ?_
  suffices hP : (privates W I').Nonempty by
    obtain ⟨v, hv⟩ := hP
    exact notMem_empty v (hsub hv)
  by_cases hEq : I' = I
  · subst hEq
    exact hleg
  obtain ⟨c, hcI, hcI'⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hI', hEq⟩)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨p⟩ := hconn.preconnected ⟨a, hI' ha⟩ ⟨c, hcI⟩
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x.1 ∈ I'} ha hcI'
  obtain ⟨-, r, r', he⟩ := d.adj
  refine ⟨W d.fst r, ?_⟩
  rw [mem_privates, degIn]
  have hsubf : (I'.filter fun j => ∃ s, W j s = W d.fst r) ⊆
      (I.filter fun j => ∃ s, W j s = W d.fst r).erase d.snd := by
    intro j hj
    obtain ⟨hjI', hjv⟩ := mem_filter.1 hj
    exact mem_erase.2 ⟨fun h => hd2 (show (d.snd : Fin m) ∈ I' from h ▸ hjI'),
      mem_filter.2 ⟨hI' hjI', hjv⟩⟩
  have hmem : (d.snd : Fin m) ∈ I.filter fun j => ∃ s, W j s = W d.fst r :=
    mem_filter.2 ⟨d.snd.2, r', he.symm⟩
  have h1 := card_le_card hsubf
  rw [card_erase_of_mem hmem] at h1
  have h2 := hdeg (W d.fst r)
  rw [degIn] at h2
  have h3 : 0 < (I'.filter fun j => ∃ s, W j s = W d.fst r).card :=
    card_pos.2 ⟨d.fst, mem_filter.2 ⟨hd1, r, rfl⟩⟩
  omega

/-- **The degree sum on `I`.** With injective scopes, `∑_v deg_I(v) = 3|I|`. -/
theorem sum_degIn {I : Finset (Fin m)} (hW : ∀ j ∈ I, Function.Injective (W j)) :
    ∑ v, degIn W I v = 3 * I.card := by
  have h := sum_card_filter_comm univ I (fun v j => ∃ r, W j r = v)
  rw [show ∑ v, degIn W I v = ∑ v, (I.filter fun j => ∃ r, W j r = v).card from rfl, h,
    sum_congr rfl fun j hj => ?_, sum_const, smul_eq_mul, mul_comm]
  have e : (univ.filter fun v => ∃ r, W j r = v) = univ.image (W j) := by
    ext v
    simp
  rw [e, card_image_of_injective _ (hW j hj), card_univ, Fintype.card_fin]

/-- **Legs against constraints.** If the scopes of `I` are injective and every variable lies in
at most two constraints of `I`, then `3|I| + |∂₁I| = 2|vars(I)|`. So `2D_I = |∂₁I| − |I|`, and
`D_I ≥ 1`, i.e. `|vars(I)| < |I| + |∂₁I|`, iff `|∂₁I| > |I|`. With `F_I = vars(I) ∖ ∂₁I` and
`e = |F_I| − |I|` (the `e` of KX's Proposition F), `D_I = −e`. -/
theorem three_mul_card_add_card_privates {I : Finset (Fin m)}
    (hW : ∀ j ∈ I, Function.Injective (W j)) (hdeg : ∀ v, degIn W I v ≤ 2) :
    3 * I.card + (privates W I).card = 2 * (vars W I).card := by
  have hP : privates W I ⊆ vars W I := fun _ => mem_vars_of_mem_privates
  have hzero : ∀ v ∈ univ, v ∉ vars W I → degIn W I v = 0 := by
    intro v _ hv
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun j hj hjv => hv ?_)
    obtain ⟨r, hr⟩ := hjv
    exact mem_vars.2 ⟨j, hj, r, hr⟩
  have hsum := sum_degIn hW
  rw [← sum_subset (subset_univ _) hzero, ← sum_sdiff hP] at hsum
  have h1 : ∑ v ∈ privates W I, degIn W I v = (privates W I).card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun v hv => mem_privates.1 hv
  have h2 : ∑ v ∈ vars W I \ privates W I, degIn W I v = 2 * (vars W I \ privates W I).card := by
    rw [card_eq_sum_ones, mul_sum, mul_one]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨hvV, hvP⟩ := mem_sdiff.1 hv
    have hpos : 0 < degIn W I v := by
      obtain ⟨j, hj, r, hr⟩ := mem_vars.1 hvV
      exact card_pos.2 ⟨j, mem_filter.2 ⟨hj, r, hr⟩⟩
    have := hdeg v
    have hne : degIn W I v ≠ 1 := fun h => hvP (mem_privates.2 h)
    omega
  rw [h1, h2, card_sdiff_of_subset hP] at hsum
  have := card_le_card hP
  omega

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G] {b : Fin m → G}

/-- **The count of a connected core of degree `≤ 2` with a leg.** Under the hypotheses of
`peelsRel_empty_of_connected`, with injective scopes, `|Sat_b(I)| = |G|^{|vars(I)| − |I|}` for
every `b`. -/
theorem card_solSet_of_connected {I : Finset (Fin m)} (hW : ∀ j ∈ I, Function.Injective (W j))
    (hconn : (conGraph W I).Connected) (hdeg : ∀ v, degIn W I v ≤ 2)
    (hleg : (privates W I).Nonempty) :
    (solSet W b I).card = Fintype.card G ^ ((vars W I).card - I.card) :=
  KUniform.card_solSet hW (peelsRel_empty_of_connected hconn hdeg hleg)

/-- **A connected stuck core of degree `≤ 2` with more legs than constraints kills
`|∂₁I|`-wise uniformity** (the counting case of Lemma 4′, for such cores). Let `I ⊆ S` have a
connected constraint graph, injective scopes, every variable in at most two constraints of `I`,
`∂₁I ⊆ ∂S` and `|∂₁I| > |I|` (`e < 0`), and let `|∂₁I| ≤ k` and `|G| ≥ 2`. For every `b` with
`Sat_b(S) ≠ ∅`, the boundary projection of `Sat_b(S)` is not `k`-wise uniform. -/
theorem connected_not_kWise {I S : Finset (Fin m)} {k : ℕ} (hIS : I ⊆ S)
    (hstuck : privates W I ⊆ boundary W S) (hW : ∀ j ∈ I, Function.Injective (W j))
    (hconn : (conGraph W I).Connected) (hdeg : ∀ v, degIn W I v ≤ 2)
    (hlegs : I.card < (privates W I).card) (hG : 1 < Fintype.card G)
    (hk : (privates W I).card ≤ k) (hS : (solSet W b S).Nonempty) : ¬ KWise W b S k := by
  have h3 := three_mul_card_add_card_privates hW hdeg
  exact not_kWise_of_stuck hIS hstuck hW
    (peelsRel_empty_of_connected hconn hdeg (card_pos.1 (by omega))) hG (by omega) hk hS

end Connected

/-! ## The sign obstruction -/

section Sign

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **Double counting with injective scopes**: `∏_{j ∈ I} ∏_r f(W(j, r)) = ∏_v f(v)^{deg_I(v)}`. -/
theorem prod_scopes {M : Type*} [CommMonoid M] {I : Finset (Fin m)}
    (hW : ∀ j ∈ I, Function.Injective (W j)) (f : Fin n → M) :
    ∏ j ∈ I, ∏ r, f (W j r) = ∏ v, f v ^ degIn W I v := by
  have h1 : ∀ j ∈ I, ∏ r, f (W j r) = ∏ v, if ∃ r, W j r = v then f v else 1 := by
    intro j hj
    have e : (univ.filter fun v => ∃ r, W j r = v) = univ.image (W j) := by
      ext v
      simp
    rw [← prod_filter, e, prod_image fun r _ r' _ h => hW j hj h]
  rw [prod_congr rfl h1, prod_comm]
  refine prod_congr rfl fun v _ => ?_
  rw [← prod_filter, prod_const]
  rfl

variable {G : Type*} [Group G] {b : Fin m → G}

/-- **The sign law** (R10). Let `φ : G → M` be a homomorphism to a commutative group of
exponent `2` (for instance `ℤˣ`, or `ℤ/2` written multiplicatively). If the scopes of `I` are
injective and every variable that is not private to `I` has even `I`-degree, then every
assignment satisfying `I` has `∏_{v ∈ ∂₁I} φ(y_v) = ∏_{j ∈ I} φ(b_j)`. -/
theorem prod_privates_eq {M : Type*} [CommGroup M] (hM : ∀ u : M, u * u = 1) (φ : G →* M)
    {I : Finset (Fin m)} (hW : ∀ j ∈ I, Function.Injective (W j))
    (heven : ∀ v ∉ privates W I, Even (degIn W I v)) {y : Fin n → G}
    (hy : ∀ j ∈ I, Sat W b y j) :
    ∏ v ∈ privates W I, φ (y v) = ∏ j ∈ I, φ (b j) := by
  have h1 : ∏ j ∈ I, φ (b j) = ∏ v, φ (y v) ^ degIn W I v := by
    rw [← prod_scopes hW fun v => φ (y v)]
    refine prod_congr rfl fun j hj => ?_
    rw [← (hy j hj : y (W j 0) * y (W j 1) * y (W j 2) = b j), Fin.prod_univ_three, map_mul,
      map_mul]
  rw [h1, ← prod_filter_mul_prod_filter_not univ fun v => degIn W I v = 1]
  have h2 : ∏ v ∈ univ.filter (fun v => ¬ degIn W I v = 1), φ (y v) ^ degIn W I v = 1 := by
    refine prod_eq_one fun v hv => ?_
    obtain ⟨k, hk⟩ := heven v fun hvP => (mem_filter.1 hv).2 (mem_privates.1 hvP)
    rw [hk, ← two_mul, pow_mul, sq, hM, one_pow]
  have h3 : ∏ v ∈ univ.filter (fun v => degIn W I v = 1), φ (y v) ^ degIn W I v =
      ∏ v ∈ privates W I, φ (y v) := by
    refine prod_congr rfl fun v hv => ?_
    rw [(mem_filter.1 hv).2, pow_one]
  rw [h2, mul_one, h3]

variable [DecidableEq G] [Fintype G]

/-- **The sign obstruction** (R10). Under the hypotheses of `prod_privates_eq`, if `φ` is
non-trivial and `I` has a private variable, then `proj_{∂₁I} Sat_b(I) ≠ G^{∂₁I}` for every `b`:
multiplying one leg by `g` with `φ(g) ≠ 1` changes `∏_{v ∈ ∂₁I} φ(y_v)`. -/
theorem sign_proj_ne_univ {M : Type*} [CommGroup M] (hM : ∀ u : M, u * u = 1) (φ : G →* M)
    (hφ : ∃ g, φ g ≠ 1) {I : Finset (Fin m)} (hW : ∀ j ∈ I, Function.Injective (W j))
    (heven : ∀ v ∉ privates W I, Even (degIn W I v)) (hne : (privates W I).Nonempty) :
    proj W b I (privates W I) ≠ univ := by
  intro hU
  obtain ⟨g, hg⟩ := hφ
  obtain ⟨v₀, hv₀⟩ := hne
  have key : ∀ x : Fin n → G, ∏ v ∈ privates W I, φ (x v) = ∏ j ∈ I, φ (b j) := by
    intro x
    have hx : (privates W I).restrict x ∈ proj W b I (privates W I) := by
      rw [hU]
      exact mem_univ _
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    rw [← prod_privates_eq hM φ hW heven fun j hj => (mem_filter.1 hy).2.2 j hj]
    exact prod_congr rfl fun v hv => by rw [restrict_eq_restrict_iff.1 hyx v hv]
  have e1 := key 1
  have e2 := key (Function.update 1 v₀ g)
  rw [prod_eq_single_of_mem v₀ hv₀ fun v _ hv => by simp [Function.update_of_ne hv],
    Function.update_self] at e2
  simp only [Pi.one_apply, map_one, prod_const_one] at e1
  exact hg (e2.trans e1.symm)

/-- **The sign obstruction kills `|∂₁I|`-wise uniformity** (R10). Under the hypotheses of
`sign_proj_ne_univ`, if `I ⊆ S` is stuck (`∂₁I ⊆ ∂S`), `|∂₁I| ≤ k` and `Sat_b(S) ≠ ∅`, the
boundary projection of `Sat_b(S)` is not `k`-wise uniform. -/
theorem sign_not_kWise {M : Type*} [CommGroup M] (hM : ∀ u : M, u * u = 1) (φ : G →* M)
    (hφ : ∃ g, φ g ≠ 1) {I S : Finset (Fin m)} {k : ℕ} (hIS : I ⊆ S)
    (hstuck : privates W I ⊆ boundary W S) (hW : ∀ j ∈ I, Function.Injective (W j))
    (heven : ∀ v ∉ privates W I, Even (degIn W I v)) (hne : (privates W I).Nonempty)
    (hk : (privates W I).card ≤ k) (hS : (solSet W b S).Nonempty) : ¬ KWise W b S k :=
  not_kWise_of_subset hIS (fun _ => mem_vars_of_mem_privates) hstuck hk hS
    (sign_proj_ne_univ hM φ hφ hW heven hne)

end Sign

/-! ## Laws: local deficiency in total variation -/

section Law

variable {n m : ℕ} {G : Type*} [DecidableEq G] [Fintype G]

/-- The total variation distance from the uniform law on a finite type,
`TV(p, U) = (1/2) ∑_a |p(a) − 1/|α||`. -/
noncomputable def tvUnif {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  (∑ a, |p a - 1 / Fintype.card α|) / 2

/-- **A law supported on `A` is far from uniform** (R10). If `p` sums to `1` and vanishes off
`A`, then `TV(p, U) ≥ 1 − |A| / |α|`: a law at distance `δ` from uniform has support of size at
least `(1 − δ)|α|`. -/
theorem one_sub_card_div_le_tvUnif {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (hp : ∑ a, p a = 1) (A : Finset α) (hA : ∀ a ∉ A, p a = 0) :
    1 - (A.card : ℝ) / Fintype.card α ≤ tvUnif p := by
  have hN0 : Fintype.card α ≠ 0 := by
    intro h0
    rw [Fintype.card_eq_zero_iff] at h0
    simp at hp
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Nat.pos_of_ne_zero hN0
  unfold tvUnif
  rw [← sum_add_sum_compl A]
  have h1 : ∑ a ∈ Aᶜ, |p a - 1 / (Fintype.card α : ℝ)| =
      1 - (A.card : ℝ) / Fintype.card α := by
    rw [sum_congr rfl fun a ha => by
      rw [hA a (mem_compl.1 ha), zero_sub, abs_neg, abs_of_pos (by positivity)]]
    rw [sum_const, card_compl, nsmul_eq_mul, Nat.cast_sub (card_le_univ A)]
    field_simp
  have hpA : ∑ a ∈ A, p a = 1 := by
    rw [← hp, ← sum_add_sum_compl A, sum_eq_zero fun a ha => hA a (mem_compl.1 ha), add_zero]
  have h2 : 1 - (A.card : ℝ) / Fintype.card α ≤ ∑ a ∈ A, |p a - 1 / (Fintype.card α : ℝ)| := by
    calc 1 - (A.card : ℝ) / Fintype.card α = ∑ a ∈ A, (p a - 1 / (Fintype.card α : ℝ)) := by
          rw [sum_sub_distrib, hpA, sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ a ∈ A, |p a - 1 / (Fintype.card α : ℝ)| := sum_le_sum fun a _ => le_abs_self _
  rw [h1]
  linarith

/-- The `K`-marginal of a weight `μ` on assignments: `z ↦ ∑_{y|_K = z} μ(y)`. -/
noncomputable def marginal (μ : (Fin n → G) → ℝ) (K : Finset (Fin n)) (z : K → G) : ℝ :=
  ∑ y ∈ univ.filter (fun y => K.restrict y = z), μ y

/-- The marginal has the total mass of `μ`. -/
theorem sum_marginal (μ : (Fin n → G) → ℝ) (K : Finset (Fin n)) :
    ∑ z, marginal μ K z = ∑ y, μ y :=
  sum_fiberwise univ (fun y => K.restrict y) μ

variable [Group G] {W : Fin m → Fin 3 → Fin n} {b : Fin m → G}

/-- A weight supported on `Sat_b(S)` has zero `K`-marginal off `proj_K Sat_b(S)`. -/
theorem marginal_eq_zero {S : Finset (Fin m)} {K : Finset (Fin n)} {μ : (Fin n → G) → ℝ}
    (hμ : ∀ y ∉ solSet W b S, μ y = 0) {z : K → G} (hz : z ∉ proj W b S K) :
    marginal μ K z = 0 := by
  refine sum_eq_zero fun y hy => hμ y fun hyS => hz ?_
  rw [← (mem_filter.1 hy).2]
  exact restrict_mem_proj hyS

/-- **Local deficiency in total variation** (KX; R10). Let `μ` be a weight of total mass `1`
supported on `Sat_b(S)` (a law, if nonnegative), `I ⊆ S` and `K ⊆ vars(I)`. Then the `K`-marginal
of `μ` is at total variation at least `1 − |Sat_b(I)| / |G|^{|K|}` from uniform. With `K = ∂₁I`
this is KX's `TV ≥ 1 − |G|^{t_I − D_I}`. -/
theorem one_sub_le_tvUnif_marginal {I S : Finset (Fin m)} {K : Finset (Fin n)} (hIS : I ⊆ S)
    (hK : K ⊆ vars W I) (μ : (Fin n → G) → ℝ) (hμ1 : ∑ y, μ y = 1)
    (hμ : ∀ y ∉ solSet W b S, μ y = 0) :
    1 - ((solSet W b I).card : ℝ) / (Fintype.card G : ℝ) ^ K.card ≤ tvUnif (marginal μ K) := by
  have h := one_sub_card_div_le_tvUnif (marginal μ K) (by rw [sum_marginal, hμ1])
    (proj W b S K) fun z hz => marginal_eq_zero hμ hz
  rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at h
  refine le_trans ?_ h
  have hc : ((proj W b S K).card : ℝ) ≤ (solSet W b I).card := by
    exact_mod_cast card_proj_le_of_subset hIS hK
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) ^ K.card := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    positivity
  gcongr

/-- **No law with a uniform marginal on a side with a support obstruction.** If `μ` has total
mass `1`, is supported on `Sat_b(S)` and has a uniform `K`-marginal, then `proj_K Sat_b(S) = G^K`.
-/
theorem proj_eq_univ_of_marginal_uniform {S : Finset (Fin m)} {K : Finset (Fin n)}
    {μ : (Fin n → G) → ℝ} (hμ : ∀ y ∉ solSet W b S, μ y = 0)
    (hU : ∀ z, marginal μ K z = 1 / (Fintype.card G : ℝ) ^ K.card) : proj W b S K = univ := by
  refine eq_univ_of_forall fun z => ?_
  by_contra hz
  have h0 := marginal_eq_zero hμ hz
  rw [hU z] at h0
  have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have : (0 : ℝ) < 1 / (Fintype.card G : ℝ) ^ K.card := by positivity
  linarith

end Law

end CoreDeficiency

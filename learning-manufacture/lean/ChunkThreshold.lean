import Mathlib

/-! # Chunk threshold: distinct image languages, the two-chunk gauge decoder and dense cuts

Formalises the finite cores of the note on the typical-host circuit-counting lower bound and
the two-chunk threshold. For a nonabelian group, ordered scopes of distinct indices define
pairwise distinct product functions; for a nontrivial group, distinct supports do. With a
prefix `P` that separates every scope function (the note's (1)), the image languages of the
hosts `(P, S)` are pairwise distinct for distinct suffix lists `S`, so there are exactly
`(n)_κ ^ (m - t)` of them, and at least `binom(n, κ) ^ (m - t)` for a nontrivial abelian
group. For the two-chunk hosts, two solutions of the chunk equations `P_u Q_v = Y_(u,v)` on a
connected edge set differ by one gauge `h`, all solutions agree on every product `P_u Q_v`, and
the ratio decoder with its `|G|` reference values decides image membership exactly and finds
every witness. For the dense chunk graphs, the cut arithmetic `N s - 2 s_L s_R ≥ N s / 2`, the
count of overlapping chunks `≤ r² N / n`, the bound `≥ N s / 4` on allowed crossing edges for
`n ≥ 4 r²`, and the probability inequalities of the distinct-support model are proved. The
arithmetic step `log r! ≥ r log r - r` behind the circuit count is included.

Setting.
- Words and scopes. Indices form any type `V`, hidden words are `z : V → G` for a group `G`
  (finiteness is never needed). A scope is a list of distinct indices or an embedding
  `s : Fin k ↪ V` (an ordered `k`-tuple of distinct indices); `scopeFun s z` is the ordered
  product `z (s 0) ⋯ z (s (k - 1))`, the note's `f_s(z)`. The support of `s` is `Set.range s`.
- Image languages. For a prefix map `FP : W → X` and scope functions `f : S → W → Γ`, the image
  language of the suffix list `L : ι → S` is `imageLang FP f L`, the set of all pairs
  `(FP z, (f (L i) z)_i)`, i.e. the image of the full output word with the prefix part and the
  suffix part written separately. For hosts, `hostMap H z = (scopeFun (H j) z)_j` is `F_H(z)`
  and `Separating G P` is the note's property (1) of the prefix `P`: `F_P(z) = F_P(w)` implies
  `f_s(z) = f_s(w)` for every ordered scope `s`.
- Chunk graphs. Left and right chunks form any types `L` and `R`. The host scopes are indexed
  by any type `ι` (parallel edges allowed): scope `j` has ends `e j = (u, v)` and public symbol
  `y j`. A set `T` of scopes carries the tree equations and a set `D ⊇ T` the full input
  (`D` is the whole host in the note). `Sat e T y P Q` says that `P u * Q v = y j` for every
  `j ∈ T` with ends `(u, v)`, the note's (5). `chunkGraph e T` is the simple graph on `L ⊕ R`
  joining `u` and `v` when some `j ∈ T` has ends `(u, v)`; connectivity is
  `(chunkGraph e T).Preconnected` (any two vertices are joined by a walk). A relation `E` with
  labels `Y : L × R → G` is the case `ι = {p // E p}` (`sat_subtype_iff`).
- Decoder. The chunk products of a word are modelled by arbitrary maps
  `chunkL : (V → G) → L → G` and `chunkR : (V → G) → R → G`; nothing is assumed of `chunkR`.
  `ChunkSpec chunkL a b i₀` says that for every word `z` and every `i ≠ i₀` the two left chunks
  `a i = (i, S_i)` and `b i = (i₀, S_i)` have values `z i * c` and `z i₀ * c` for a common `c`
  (the product of the common suffix `S_i`). `P0`, `Q0` are canonical tables: any solution of the
  equations on `T`. The candidate with reference value `g` is `cand P0 a b i₀ g`, equal to `g`
  at `i₀` and to `R_i g` elsewhere, with `R_i = P0 (a i) * (P0 (b i))⁻¹`. The note's instance:
  chunks are lists with their ordered products (`chunkSpec_lists`), a scope `(u, v)` has the
  product of `u ++ v`, and the ordered `r`-tuples of distinct indices carry reference chunks
  as soon as `n ≥ r + 1` (`exists_refs`).
- Cuts. For finite `L`, `R` and `A ⊆ L`, `B ⊆ R`, `cut A B` is the set of pairs with exactly one
  end in `A ∪ B` (the crossing edges of the complete bipartite graph for the node set `A ⊔ B`,
  `s_L = |A|`, `s_R = |B|`). `Overlap u v` says that two ordered chunks `u v : Fin r ↪ Fin n`
  share an index; these are the forbidden edges.

Main results
1. Distinct scope functions (§1.2). `prod_map_mulSingle`, `prod_map_eq_one`;
   **`mem_iff_of_prod_eq`** and **`toFinset_eq_of_prod_eq`**: for a nontrivial group, equal
   product functions of two lists of distinct indices force equal supports;
   **`eq_of_prod_eq`**: if `a * b ≠ b * a` for some `a b : G`, they force equal lists;
   `prod_eq_iff_eq`; `prod_eq_of_toFinset_eq`, **`prod_eq_iff_toFinset_eq`** (for a nontrivial
   abelian group the product function sees exactly the support). For embeddings: `scopeFun_eq`,
   `nodup_ofFn_emb`, **`scopeFun_injective`**, **`range_eq_of_scopeFun_eq`**,
   `scopeFun_eq_of_range_eq`; **`exists_noncomm_alternating`** (two noncommuting elements of
   `A5`) and `scopeFun_injective_alternating`.
2. Distinct image languages (§1.2). `scopeFun_eq_of_image_subset` (an inclusion of image
   languages forces equal scope functions position by position), `key_eq_of_image_subset`,
   `eq_of_image_subset`, **`imageLang_injOn`**, **`imageLang_injective`**. Hosts: `hostMap`,
   `Separating`; **`image_injective`** (nonabelian: suffix lists ↦ image languages is
   injective), **`image_supports`** (nontrivial: equal image languages force equal suffix
   supports); **`card_images`**: exactly `(n)_k ^ m` distinct image languages;
   **`card_images_abelian`**: at least `binom(n, k) ^ m` for any nontrivial group.
3. Counting arithmetic (§1.3). **`log_factorial_ge`**: `r log r - r ≤ log r!`;
   **`count_exponent`**: `d r log(N + r) - log r! ≤ (d - 1) r log m + (1 + d A (A + B)) m` for
   `r ≤ A m`, `0 ≤ N ≤ B m`.
4. The gauge lemma and the two-chunk decoder (§3.1). `ChunkAdj`, `chunkGraph`, `Sat`,
   `sat_subtype_iff`, `GaugeAt`, `gaugeAt_of_adj`; **`gauge`**: two solutions on a connected
   edge set satisfy `P' u = P u * h`, `Q' v = h⁻¹ * Q v` for one `h`; **`gauge_prod`**:
   `P' u * Q' v = P u * Q v` for all `u, v` (non-edges included); **`ratio`**,
   **`ratio_gauge`**. Decoder: `cand`, `ChunkSpec`, `cand_apply_ref`, `cand_injective`;
   **`cand_eq`**: every word satisfying the tree equations is the candidate with reference
   value `z i₀`; **`decoder`**: a witness exists iff some candidate passes the tree and the
   canonical prediction `P0 u * Q0 v` matches `y` on `D`; **`decoder_cand`**: iff some candidate
   satisfies all of `D`; **`sat_of_tree`** (a tree-compatible candidate of an accepted input is
   a witness), `prediction_eq` (all tree-compatible words predict the same products);
   **`witnesses_eq`**, **`ncard_witnesses`**: in the accepted case the witnesses are exactly
   the tree-compatible candidates, so their number is the number of tree-compatible reference
   values; **`decoder_exists`**: the same without given tables. Lists: `scope_prod_split`,
   `chunkSpec_lists`, **`decoder_lists`**, `exists_avoid`, `exists_refs`;
   **`decoder_tuples`**: for ordered `r`-tuples of distinct indices, `r ≥ 1`, `n ≥ r + 1`,
   reference chunks exist for which the decoder decides membership in the image of `F_H` for
   every host with a connected tree, every public word and every solution of the tree equations.
5. Dense chunk graphs: cuts (§3.2). `cut_arith`, **`cut_half`**: `N s / 2 ≤ N s - 2 s_L s_R`
   for `s_L + s_R = s ≤ N`; `cut_nat` (the same in `ℕ`); **`cut_quarter`**:
   `N s / 4 ≤ N s - 2 s_L s_R - s r² N / n` for `4 r² ≤ n`. `cut`, `mem_cut`; **`card_cut`**:
   `|cut A B| + 2 |A| |B| = |R| |A| + |L| |B|`; **`card_cut_inter_le`**: if every vertex has at
   most `M` forbidden partners, at most `(|A| + |B|) M` crossing edges are forbidden;
   **`allowed_cut`**: `N (|A| + |B|) ≤ 4 |cut A B \ F|` for `|A| + |B| ≤ N` and `4 M ≤ N`.
   Tuples: `Overlap`, **`card_fibre`**: `n · #{v | v q = x} = (n)_r`;
   **`card_overlap_left`**, **`card_overlap_right`**: a chunk overlaps at most `r² (n)_r / n`
   opposite chunks; `four_mul_div_le`; **`allowed_cut_tuples`**: at least `N s / 4` allowed
   edges cross, `N = (n)_r`, for `r ≥ 1`, `n ≥ 4 r²`, `s ≤ N`.
6. Dense chunk graphs: probabilities (§3.2). **`crossing_fraction`**: a uniform allowed edge
   crosses with probability at least `s / (4 N)`; **`one_sub_pow_le_exp`**:
   `(1 - p)^m ≤ e^{-m p}`; **`prod_le_exp`**:
   `∏ (1 - p_i + p_i e^{-x}) ≤ exp(-(∑ p_i)(1 - e^{-x}))`; **`half_le_one_sub_exp_neg`**:
   `x / 2 ≤ 1 - e^{-x}` on `[0, 1]`; `exp_cut_le`; **`bernoulli_mgf`**: `E e^{-c X}` for a sum
   of independent Bernoulli variables is `∏ (1 - p_i + p_i e^{-c})`;
   `descFactorial_mul_pow_le`; **`choose_ratio_le`**:
   `binom(K - X, m) / binom(K, m) ≤ e^{-m X / K}` (sampling without replacement);
   **`no_cross_le`**: the note's chain, `E[binom(K - X, m) / binom(K, m)] ≤ e^{-m μ / (2K)}`
   with `μ = ∑ p_i = K p`.

Comparison with the note
- §1.2, scopes. The two test words are the note's (one nonidentity letter at a variable of the
  symmetric difference; two noncommuting letters at a pair in reversed order); the reversed pair
  is found by induction on the first list. Indices form any type, the lists may have different
  lengths (equality of lengths follows), `G` need not be finite, and two noncommuting elements
  (equivalently, `G` nonabelian) are all that is used. The support statement needs only a
  nontrivial group; `prod_eq_iff_toFinset_eq` shows that for an abelian group nothing beyond the
  support is visible, as the note says.
- §1.2, images. Property (1) is a hypothesis (`hP`, `Separating`); its probabilistic proof is
  §1.1, which is not formalised here. Only the inclusion of the first image language in the
  second is needed, which is stronger than the note's equality. The abstract statements need no
  structure on `W`, `X`, `Γ`; the injectivity is on a set of scopes (`imageLang_injOn`) or
  global, and `key_eq_of_image_subset` covers the abelian case (lists of supports). The counts
  `card_images` and `card_images_abelian` are the finite form of "(n)_κ^(m - t) lists give
  pairwise distinct image languages" and of its abelian variant with `binom(n, κ)`.
- §1.3. Only the arithmetic is formalised: `log r! ≥ r log r - r` and the per-size bound, with
  the explicit constant `C = 1 + d A (A + B)`; the note's `N + r + O(1)` is `N + r` with the
  constant absorbed in `N ≤ B m`. The bound uses `r log(m / r) ≤ m - r`, the note's
  "`r ln(m/r)` is `O(m)`".
- §3.1. The gauge lemma holds for any connected edge set, not only a spanning tree, and for
  multigraphs; vertex sets may be empty. The product identity of `gauge_prod` holds for all
  pairs `(u, v)`, overlapping pairs included, as the note says ("every possible disjoint pair"
  is weaker). The canonical tables are an arbitrary solution `P0, Q0` of the equations on `T`
  (hypothesis `h0`); on a spanning tree such a solution exists for every input by the note's
  propagation, which is not formalised; `decoder_exists` states the decoder without assuming
  it. `cand_eq` is stronger than "a true witness appears among the candidates": every word that
  satisfies the tree equations alone is recovered exactly, so in the accepted case the
  witnesses are exactly the tree-compatible candidates (`witnesses_eq`), and their number is the
  number of tree-compatible reference values (`ncard_witnesses`); this is the fibre-size
  statement of the note's finite check. The candidate is set to `g` at `i₀`, the note's
  `R_{i₀} = e`, and `ChunkSpec` is needed only for `i ≠ i₀`. Nothing is assumed of the right
  chunk products. `decoder_tuples` is the correctness part of Theorem 3 for the note's
  ensemble (ordered `r`-tuples of distinct indices, `r ≥ 1`, `n ≥ r + 1`).
- §3.2. The count `|cut A B| = N s - 2 s_L s_R` is proved (as `|cut| + 2 s_L s_R = N s`) and
  the forbidden crossing edges are bounded by double counting over the endpoints in the node
  set, from the per-chunk bound `r² N / n`, which is itself proved by the symmetry of the
  fibres `{v | v q = x}`. The note's chain `exp(-Kp(1 - e^{-m/K})) ≤ exp(-mp/2)` is
  `exp_cut_le` with `μ = K p`. The note's arguments are correct as written; no statement had to
  be corrected.

Not formalised
- §1.1 (the separating prefix and its probability), which enters as the hypothesis `hP`; §1.1's
  single-replacement identity is in another module. §4 (private-variable peeling) is in another
  module.
- §1.3 beyond its arithmetic: the count (2) of circuit descriptions, the removal of internal
  labels by `r!`, and the summation over sizes; §1.4 (Theorem 1) and the asymptotics
  `(m - t)(κ ln n + O(1)) = (κ/a + o(1)) m ln m`. §2 (the conditional upper bounds).
- §3.1: the tree propagation that produces `P0, Q0`, and the time and gate counts
  `O(m + N + n)`, `3 m + O(N + n)`.
- §3.2: the union bound over cuts with `binom(2N, s) ≤ (2eN/s)^s`, the limit
  `m / (N ln N) → ∞`, the identification of the random models with the weights used here
  (`no_cross_le` is stated for given probabilities `p_i ∈ [0, 1]`), Corollary 4, and the
  isolated-edge count for `r > a`.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The separating prefix of §1.1 and the existence of the canonical tables are explicit
hypotheses of the theorems that need them.
-/

namespace ChunkThreshold

open Finset Real

/-! ## Part 1. Distinct scope functions (§1.2) -/

section Scopes

variable {V G : Type*} [Group G]

/-- Under the word equal to `g` at `x` and `1` elsewhere, a list of distinct indices has product
`g` if it contains `x` and `1` otherwise. -/
theorem prod_map_mulSingle [DecidableEq V] {l : List V} (hl : l.Nodup) (x : V) (g : G) :
    (l.map (Pi.mulSingle x g)).prod = if x ∈ l then g else 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2]
    by_cases hxy : x = y
    · subst hxy; simp [hl.1]
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx]

/-- A list on which the word is `1` everywhere has product `1`. -/
theorem prod_map_eq_one {l : List V} {z : V → G} (h : ∀ i ∈ l, z i = 1) :
    (l.map z).prod = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i hi

/-- **Supports.** In a nontrivial group, two lists of distinct indices with the same product
function have the same elements: a nonidentity letter at an index of the symmetric difference,
and the identity elsewhere, separates them. -/
theorem mem_iff_of_prod_eq [Nontrivial G] {s s' : List V} (hs : s.Nodup) (hs' : s'.Nodup)
    (h : ∀ z : V → G, (s.map z).prod = (s'.map z).prod) (x : V) : x ∈ s ↔ x ∈ s' := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have := h (Pi.mulSingle x g)
  rw [prod_map_mulSingle hs, prod_map_mulSingle hs'] at this
  by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ s' <;> simp_all

/-- **Supports**, as finite sets: equal product functions force equal supports, in any
nontrivial group. -/
theorem toFinset_eq_of_prod_eq [Nontrivial G] [DecidableEq V] {s s' : List V} (hs : s.Nodup)
    (hs' : s'.Nodup) (h : ∀ z : V → G, (s.map z).prod = (s'.map z).prod) :
    s.toFinset = s'.toFinset := by
  ext x; simpa using mem_iff_of_prod_eq hs hs' h x

/-- **Distinct ordered scopes define distinct functions.** If `G` has two noncommuting elements,
two lists of distinct indices with the same product function are equal. The supports agree by
`mem_iff_of_prod_eq`; if the orders differed, some pair `y, x` would occur in reversed order, and
the letters `a` at `x` and `b` at `y` (identity elsewhere) would give the products `a * b` and
`b * a`. -/
theorem eq_of_prod_eq {a b : G} (hab : a * b ≠ b * a) {s s' : List V} (hs : s.Nodup)
    (hs' : s'.Nodup) (h : ∀ z : V → G, (s.map z).prod = (s'.map z).prod) : s = s' := by
  classical
  have : Nontrivial G := nontrivial_of_ne _ _ hab
  induction s generalizing s' with
  | nil =>
    symm
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    exact List.not_mem_nil ((mem_iff_of_prod_eq List.nodup_nil hs' h x).2 hx)
  | cons x t ih =>
    have hx : x ∈ s' := (mem_iff_of_prod_eq hs hs' h x).1 List.mem_cons_self
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
    rw [List.nodup_cons] at hs
    cases u with
    | nil =>
      simp only [List.nil_append] at hs' ⊢
      rw [List.nodup_cons] at hs'
      congr 1
      refine ih hs.2 hs'.2 fun z => ?_
      have := h z
      simp only [List.map_cons, List.prod_cons, List.nil_append] at this
      exact mul_left_cancel this
    | cons y u =>
      exfalso
      have hy : y ∈ x :: t := (mem_iff_of_prod_eq (List.nodup_cons.2 hs) hs' h y).2 (by simp)
      simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
        List.mem_cons, not_or] at hs'
      have hyx : y ≠ x := hs'.1.2.1
      have hyt : y ∈ t := (List.mem_cons.1 hy).resolve_left hyx
      let z : V → G := fun i => if i = x then a else if i = y then b else 1
      have ht : (t.map z).prod = b := by
        have hzt : t.map z = t.map (Pi.mulSingle y b) := List.map_congr_left fun i hi => by
          have hix : i ≠ x := fun e => hs.1 (e ▸ hi)
          simp [z, hix, Pi.mulSingle_apply]
        rw [hzt, prod_map_mulSingle hs.2]
        simp [hyt]
      have hu : (u.map z).prod = 1 := prod_map_eq_one fun i hi => by
        have h1 : i ≠ x := hs'.2.2.2 i hi x (Or.inl rfl)
        have h2 : i ≠ y := fun e => hs'.1.1 (e ▸ hi)
        simp [z, h1, h2]
      have hv : (v.map z).prod = 1 := prod_map_eq_one fun i hi => by
        have h1 : i ≠ x := fun e => hs'.2.2.1.1 (e ▸ hi)
        have h2 : i ≠ y := fun e => hs'.1.2.2 (e ▸ hi)
        simp [z, h1, h2]
      have := h z
      simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append, ht, hu,
        hv] at this
      simp [z, hyx] at this
      exact hab this

/-- For a nonabelian group, a list of distinct indices is determined by its product function. -/
theorem prod_eq_iff_eq {a b : G} (hab : a * b ≠ b * a) {s s' : List V} (hs : s.Nodup)
    (hs' : s'.Nodup) : (∀ z : V → G, (s.map z).prod = (s'.map z).prod) ↔ s = s' :=
  ⟨eq_of_prod_eq hab hs hs', fun h _ => h ▸ rfl⟩

/-- In an abelian group, lists of distinct indices with the same support have the same product
function. -/
theorem prod_eq_of_toFinset_eq {A : Type*} [CommGroup A] [DecidableEq V] {s s' : List V}
    (hs : s.Nodup) (hs' : s'.Nodup) (h : s.toFinset = s'.toFinset) (z : V → A) :
    (s.map z).prod = (s'.map z).prod :=
  ((List.perm_of_nodup_nodup_toFinset_eq hs hs' h).map z).prod_eq

/-- **The abelian case.** In a nontrivial abelian group, two lists of distinct indices have the
same product function iff they have the same support. -/
theorem prod_eq_iff_toFinset_eq {A : Type*} [CommGroup A] [Nontrivial A] [DecidableEq V]
    {s s' : List V} (hs : s.Nodup) (hs' : s'.Nodup) :
    (∀ z : V → A, (s.map z).prod = (s'.map z).prod) ↔ s.toFinset = s'.toFinset :=
  ⟨toFinset_eq_of_prod_eq hs hs', prod_eq_of_toFinset_eq hs hs'⟩

/-- The scope function of an ordered scope `s` (a `k`-tuple of distinct indices): the ordered
product `z (s 0) ⋯ z (s (k - 1))`, the note's `f_s(z)`. -/
def scopeFun {k : ℕ} (s : Fin k ↪ V) (z : V → G) : G := (List.ofFn fun j => z (s j)).prod

/-- The scope function is the product of the list of the scope's indices. -/
theorem scopeFun_eq {k : ℕ} (s : Fin k ↪ V) (z : V → G) :
    scopeFun s z = ((List.ofFn s).map z).prod := by
  rw [scopeFun, List.map_ofFn]; rfl

/-- The indices of an ordered scope are distinct. -/
theorem nodup_ofFn_emb {k : ℕ} (s : Fin k ↪ V) : (List.ofFn s).Nodup :=
  List.nodup_ofFn.2 s.injective

/-- **Distinct ordered scopes, distinct functions**, for a nonabelian group. -/
theorem scopeFun_injective {a b : G} (hab : a * b ≠ b * a) {k : ℕ} :
    Function.Injective (scopeFun : (Fin k ↪ V) → (V → G) → G) := by
  intro s s' h
  have := eq_of_prod_eq hab (nodup_ofFn_emb s) (nodup_ofFn_emb s') fun z => by
    rw [← scopeFun_eq, ← scopeFun_eq, h]
  exact DFunLike.coe_injective (List.ofFn_inj.1 this)

/-- **Distinct supports, distinct functions**, for a nontrivial group. -/
theorem range_eq_of_scopeFun_eq [Nontrivial G] {k : ℕ} {s s' : Fin k ↪ V}
    (h : (scopeFun s : (V → G) → G) = scopeFun s') : Set.range s = Set.range s' := by
  ext x
  have := mem_iff_of_prod_eq (nodup_ofFn_emb s) (nodup_ofFn_emb s') (fun z : V → G => by
    rw [← scopeFun_eq, ← scopeFun_eq, h]) x
  simpa [List.mem_ofFn] using this

/-- For an abelian group, the scope function depends only on the support. -/
theorem scopeFun_eq_of_range_eq {A : Type*} [CommGroup A] {k : ℕ} {s s' : Fin k ↪ V}
    (h : Set.range s = Set.range s') : (scopeFun s : (V → A) → A) = scopeFun s' := by
  classical
  funext z
  rw [scopeFun_eq, scopeFun_eq]
  refine prod_eq_of_toFinset_eq (nodup_ofFn_emb s) (nodup_ofFn_emb s') ?_ z
  ext x
  simpa [List.mem_ofFn] using congrArg (x ∈ ·) h

/-- The note's main group `A5` has two noncommuting elements. -/
theorem exists_noncomm_alternating : ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by
  refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_⟩
  intro h
  have := congrArg (fun g : alternatingGroup (Fin 5) => (g : Equiv.Perm (Fin 5)) 0) h
  revert this
  decide

/-- Over `A5`, distinct ordered scopes define distinct functions. -/
theorem scopeFun_injective_alternating {k : ℕ} :
    Function.Injective
      (scopeFun : (Fin k ↪ V) → (V → alternatingGroup (Fin 5)) → alternatingGroup (Fin 5)) := by
  obtain ⟨a, b, hab⟩ := exists_noncomm_alternating
  exact scopeFun_injective hab

end Scopes

/-! ## Part 2. Distinct image languages (§1.2) -/

section Images

variable {S W X Γ ι β : Type*}

/-- The image language of the host with prefix outputs `FP` and suffix list `L`: all pairs
`(FP z, (f (L i) z)_i)` over the words `z`. -/
def imageLang (FP : W → X) (f : S → W → Γ) (L : ι → S) : Set (X × (ι → Γ)) :=
  Set.range fun z => (FP z, fun i => f (L i) z)

variable {FP : W → X} {f : S → W → Γ}

/-- If the prefix separates every scope function (the note's (1)), an inclusion of image
languages forces equal scope functions at every suffix position: for every `z` some `w` has the
same prefix outputs, hence the same value on every scope, so
`f (L i) z = f (L' i) w = f (L' i) z`. -/
theorem scopeFun_eq_of_image_subset (hP : ∀ z w, FP z = FP w → ∀ s, f s z = f s w)
    {L L' : ι → S} (hsub : imageLang FP f L ⊆ imageLang FP f L') (i : ι) :
    f (L i) = f (L' i) := by
  funext z
  obtain ⟨w, hw⟩ := hsub ⟨z, rfl⟩
  simp only [Prod.mk.injEq] at hw
  rw [← congrFun hw.2 i]
  exact hP w z hw.1 (L' i)

/-- The same, for any invariant `σ` of scopes that is determined by the scope function (the
support, for an abelian group). -/
theorem key_eq_of_image_subset (σ : S → β) (hσ : ∀ s s', f s = f s' → σ s = σ s')
    (hP : ∀ z w, FP z = FP w → ∀ s, f s z = f s w) {L L' : ι → S}
    (hsub : imageLang FP f L ⊆ imageLang FP f L') : σ ∘ L = σ ∘ L' :=
  funext fun i => hσ _ _ (scopeFun_eq_of_image_subset hP hsub i)

/-- With scope functions injective on a set `T` of scopes, an inclusion of image languages of
suffix lists in `T` forces equal suffix lists. -/
theorem eq_of_image_subset {T : Set S} (hf : Set.InjOn f T)
    (hP : ∀ z w, FP z = FP w → ∀ s, f s z = f s w) {L L' : ι → S} (hL : ∀ i, L i ∈ T)
    (hL' : ∀ i, L' i ∈ T) (hsub : imageLang FP f L ⊆ imageLang FP f L') : L = L' :=
  funext fun i => hf (hL i) (hL' i) (scopeFun_eq_of_image_subset hP hsub i)

/-- **Injectivity of image languages** on the suffix lists in `T`. -/
theorem imageLang_injOn {T : Set S} (hf : Set.InjOn f T)
    (hP : ∀ z w, FP z = FP w → ∀ s, f s z = f s w) :
    Set.InjOn (imageLang FP f : (ι → S) → _) {L | ∀ i, L i ∈ T} :=
  fun _ hL _ hL' h => eq_of_image_subset hf hP hL hL' h.le

/-- **Injectivity of image languages**: with injective scope functions and a separating prefix,
the map from suffix lists to image languages is injective. -/
theorem imageLang_injective (hf : Function.Injective f)
    (hP : ∀ z w, FP z = FP w → ∀ s, f s z = f s w) :
    Function.Injective (imageLang FP f : (ι → S) → _) := fun _ _ h =>
  eq_of_image_subset (T := Set.univ) hf.injOn hP (fun _ => trivial) (fun _ => trivial) h.le

end Images

section Hosts

/-- The host map `F_H(z) = (f_{H j}(z))_j` of a list `H` of ordered scopes. -/
def hostMap {V G : Type*} [Group G] {k : ℕ} {τ : Type*} (H : τ → (Fin k ↪ V)) (z : V → G) :
    τ → G := fun j => scopeFun (H j) z

/-- The note's property (1) of a prefix `P`: equal prefix outputs force equal values on every
ordered scope. -/
def Separating (G : Type*) [Group G] {V : Type*} {k : ℕ} {τ : Type*} (P : τ → (Fin k ↪ V)) :
    Prop :=
  ∀ z w : V → G, hostMap P z = hostMap P w → ∀ s : Fin k ↪ V, scopeFun s z = scopeFun s w

variable {V G : Type*} [Group G] {k : ℕ} {τ ι : Type*}

/-- **Distinct suffix lists give distinct image languages** (nonabelian group, separating
prefix). -/
theorem image_injective {a b : G} (hab : a * b ≠ b * a) {P : τ → (Fin k ↪ V)}
    (hP : Separating G P) :
    Function.Injective
      (imageLang (hostMap P) scopeFun : (ι → (Fin k ↪ V)) → Set (_ × (ι → G))) :=
  imageLang_injective (scopeFun_injective hab) hP

/-- **Distinct suffix supports give distinct image languages** (nontrivial group, separating
prefix). -/
theorem image_supports [Nontrivial G] {P : τ → (Fin k ↪ V)} (hP : Separating G P)
    {S S' : ι → (Fin k ↪ V)}
    (h : imageLang (hostMap P) (scopeFun : _ → (V → G) → G) S =
      imageLang (hostMap P) scopeFun S') (i : ι) : Set.range (S i) = Set.range (S' i) :=
  congrFun (key_eq_of_image_subset (S := Fin k ↪ V) (f := scopeFun) (fun s => Set.range s)
    (fun _ _ h => range_eq_of_scopeFun_eq h) hP h.le) i

/-- **The number of image languages**, nonabelian group: the suffix lists of length `m` give
exactly `(n)_k ^ m` distinct image languages. -/
theorem card_images {a b : G} (hab : a * b ≠ b * a) {n m : ℕ} {P : τ → (Fin k ↪ Fin n)}
    (hP : Separating G P) :
    Nat.card (Set.range (imageLang (hostMap P) scopeFun :
      (Fin m → (Fin k ↪ Fin n)) → Set (_ × (Fin m → G)))) = (n.descFactorial k) ^ m := by
  rw [Nat.card_range_of_injective (image_injective hab hP), Nat.card_fun,
    Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  simp

/-- **The number of image languages**, any nontrivial group: at least `binom(n, k) ^ m`, one
for each list of supports. -/
theorem card_images_abelian [Nontrivial G] {n m : ℕ} {P : τ → (Fin k ↪ Fin n)}
    (hP : Separating G P) :
    n.choose k ^ m ≤ Nat.card (Set.range (imageLang (hostMap P) scopeFun :
      (Fin m → (Fin k ↪ Fin n)) → Set (_ × (Fin m → G)))) := by
  classical
  let C := (univ : Finset (Fin n)).powersetCard k
  let emb : C → (Fin k ↪ Fin n) := fun A =>
    (A.1.orderEmbOfFin (mem_powersetCard.1 A.2).2).toEmbedding
  have hemb : ∀ A, Set.range (emb A) = (A.1 : Set (Fin n)) := fun A =>
    range_orderEmbOfFin _ _
  let φ : (Fin m → C) → Set.range (imageLang (hostMap P) scopeFun :
      (Fin m → (Fin k ↪ Fin n)) → Set (_ × (Fin m → G))) :=
    fun T => ⟨imageLang (hostMap P) scopeFun (fun i => emb (T i)), _, rfl⟩
  have hφ : Function.Injective φ := by
    intro T T' h
    funext i
    have := image_supports hP (congrArg Subtype.val h) i
    rw [hemb, hemb] at this
    exact Subtype.ext (coe_injective this)
  calc n.choose k ^ m = Nat.card (Fin m → C) := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card (α := C), Fintype.card_coe,
          card_powersetCard, card_univ, Fintype.card_fin, Nat.card_eq_fintype_card (α := Fin m),
          Fintype.card_fin]
    _ ≤ _ := Nat.card_le_card_of_injective φ hφ

end Hosts

/-! ## Part 3. The counting arithmetic (§1.3) -/

section Counting

/-- **`log r! ≥ r log r - r`**, from `r^r / r! ≤ e^r`. -/
theorem log_factorial_ge (r : ℕ) : r * log r - r ≤ log (r.factorial) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h := pow_div_factorial_le_exp (r : ℝ) hr'.le r
  rw [div_le_iff₀ hf] at h
  have h2 := log_le_log (by positivity) h
  rw [log_pow, log_mul (exp_pos _).ne' hf.ne', log_exp] at h2
  linarith

/-- **The per-size exponent.** For `r ≤ A m` and `0 ≤ N ≤ B m`,
`d r log(N + r) - log r! ≤ (d - 1) r log m + C m` with `C = 1 + d A (A + B)`: the factor
`(N + r)^{d r}` of the description count, divided by the `r!` internal labellings, costs only
`(d - 1) r log m` up to `O(m)`. -/
theorem count_exponent {d m N A B : ℝ} {r : ℕ} (hd : 0 ≤ d) (hm : 0 < m) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hNB : N ≤ B * m) (hr : (r : ℝ) ≤ A * m) :
    d * r * log (N + r) - log (r.factorial) ≤
      (d - 1) * r * log m + (1 + d * A * (A + B)) * m := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp only [Nat.cast_zero, mul_zero, zero_mul, Nat.factorial_zero, Nat.cast_one, log_one,
      sub_zero, zero_add]
    positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hpos : 0 < N + r := by linarith
  have hAB : 0 < A + B := by
    rcases hA.eq_or_lt with h | h
    · rw [← h, zero_mul] at hr; linarith
    · linarith
  have h1 : log (N + r) ≤ log (A + B) + log m := by
    rw [← log_mul hAB.ne' hm.ne']
    exact log_le_log hpos (by nlinarith)
  have h2 := log_factorial_ge r
  have h3 : r * log m - r * log r ≤ m - r := by
    have := log_le_sub_one_of_pos (div_pos hm hr')
    rw [log_div hm.ne' hr'.ne'] at this
    have h := mul_le_mul_of_nonneg_left this hr'.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hr'.ne', mul_one] at h
    linarith
  have h4 : log (A + B) ≤ A + B := by linarith [log_le_sub_one_of_pos hAB]
  have hdr : 0 ≤ d * r := by positivity
  have h5 := mul_le_mul_of_nonneg_left h1 hdr
  have h6 := mul_le_mul_of_nonneg_left h4 hdr
  have h7 : d * r * (A + B) ≤ d * (A * m) * (A + B) := by
    have := mul_le_mul_of_nonneg_left hr hd
    nlinarith [mul_le_mul_of_nonneg_right this hAB.le]
  nlinarith

end Counting

/-! ## Part 4. The gauge lemma and the two-chunk decoder (§3.1) -/

section Gauge

variable {L R ι G : Type*} [Group G]

/-- Adjacency of the chunk graph of the scopes in `T`: a left chunk `u` and a right chunk `v`
are adjacent when some scope `j ∈ T` has ends `(u, v)`. -/
def ChunkAdj (e : ι → L × R) (T : Set ι) : L ⊕ R → L ⊕ R → Prop
  | .inl u, .inr v => ∃ j ∈ T, e j = (u, v)
  | .inr v, .inl u => ∃ j ∈ T, e j = (u, v)
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- The chunk graph of the scopes in `T`, a simple graph on `L ⊕ R`. -/
def chunkGraph (e : ι → L × R) (T : Set ι) : SimpleGraph (L ⊕ R) where
  Adj := ChunkAdj e T
  symm := ⟨by rintro (u | v) (u' | v') h <;> simp_all [ChunkAdj]⟩
  loopless := ⟨by rintro (u | v) h <;> simp [ChunkAdj] at h⟩

/-- The chunk assignment `(P, Q)` satisfies the equations `P_u Q_v = y_j` of the scopes `j ∈ T`
with ends `(u, v)`, the note's (5). -/
def Sat (e : ι → L × R) (T : Set ι) (y : ι → G) (P : L → G) (Q : R → G) : Prop :=
  ∀ j ∈ T, P (e j).1 * Q (e j).2 = y j

/-- For an edge relation `E` with labels `Y`, satisfaction of the scopes `{p // E p}` is the
usual condition on the edges. -/
theorem sat_subtype_iff {E : L × R → Prop} {Y : L × R → G} {P : L → G} {Q : R → G} :
    Sat (Subtype.val : {p // E p} → L × R) Set.univ (fun p => Y p.1) P Q ↔
      ∀ u v, E (u, v) → P u * Q v = Y (u, v) := by
  constructor
  · intro h u v huv
    exact h ⟨(u, v), huv⟩ trivial
  · intro h p _
    exact h p.1.1 p.1.2 p.2

/-- The gauge relation at a vertex: `P' u = P u * h` on the left, `Q' v = h⁻¹ * Q v` on the
right. -/
def GaugeAt (P P' : L → G) (Q Q' : R → G) (h : G) : L ⊕ R → Prop
  | .inl u => P' u = P u * h
  | .inr v => Q' v = h⁻¹ * Q v

variable {e : ι → L × R} {T : Set ι} {y : ι → G} {P P' : L → G} {Q Q' : R → G}

/-- The gauge relation propagates along an edge: from the left value `P' u = P u h` the edge
equation gives `Q' v = h⁻¹ Q v`, and conversely. -/
theorem gaugeAt_of_adj (hS : Sat e T y P Q) (hS' : Sat e T y P' Q') {h : G} {x x' : L ⊕ R}
    (hadj : ChunkAdj e T x x') (hx : GaugeAt P P' Q Q' h x) : GaugeAt P P' Q Q' h x' := by
  rcases x with u | v <;> rcases x' with u' | v' <;> simp only [ChunkAdj] at hadj
  · obtain ⟨j, hj, hej⟩ := hadj
    have h1 := hS j hj
    have h2 := hS' j hj
    rw [hej] at h1 h2
    simp only [GaugeAt] at hx ⊢
    rw [hx, ← h1, mul_assoc] at h2
    rw [← mul_left_cancel h2]
    group
  · obtain ⟨j, hj, hej⟩ := hadj
    have h1 := hS j hj
    have h2 := hS' j hj
    rw [hej] at h1 h2
    simp only [GaugeAt] at hx ⊢
    rw [hx, ← h1, ← mul_assoc] at h2
    rw [← mul_inv_eq_iff_eq_mul]
    exact mul_right_cancel h2

/-- **The gauge lemma.** On a connected chunk graph, any two satisfying chunk assignments differ
by one gauge `h`: `P' u = P u * h` and `Q' v = h⁻¹ * Q v`. -/
theorem gauge (hc : (chunkGraph e T).Preconnected) (hS : Sat e T y P Q)
    (hS' : Sat e T y P' Q') : ∃ h : G, (∀ u, P' u = P u * h) ∧ ∀ v, Q' v = h⁻¹ * Q v := by
  rcases isEmpty_or_nonempty (L ⊕ R) with hE | hne
  · exact ⟨1, fun u => (IsEmpty.false (Sum.inl u : L ⊕ R)).elim,
      fun v => (IsEmpty.false (Sum.inr v : L ⊕ R)).elim⟩
  · obtain ⟨x₀⟩ := hne
    obtain ⟨h, h0⟩ : ∃ h, GaugeAt P P' Q Q' h x₀ := by
      rcases x₀ with u₀ | v₀
      · exact ⟨(P u₀)⁻¹ * P' u₀, by simp [GaugeAt]⟩
      · exact ⟨Q v₀ * (Q' v₀)⁻¹, by simp [GaugeAt]⟩
    have key : ∀ x, GaugeAt P P' Q Q' h x := fun x => by
      have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hc x₀ x)
      induction hr with
      | refl => exact h0
      | tail _ hadj ih => exact gaugeAt_of_adj hS hS' hadj ih
    exact ⟨h, fun u => key (.inl u), fun v => key (.inr v)⟩

/-- **Gauge-invariant products.** Two satisfying assignments on a connected chunk graph have the
same product `P u * Q v` on every pair `(u, v)`, edge or not. -/
theorem gauge_prod (hc : (chunkGraph e T).Preconnected) (hS : Sat e T y P Q)
    (hS' : Sat e T y P' Q') (u : L) (v : R) : P' u * Q' v = P u * Q v := by
  obtain ⟨h, hP, hQ⟩ := gauge hc hS hS'
  rw [hP, hQ]
  group

/-- **The ratio identity**: a common suffix cancels in the ratio of two chunks. -/
theorem ratio (a b c : G) : (a * c) * (b * c)⁻¹ = a * b⁻¹ := by group

/-- **The ratio identity, gauged**: the unknown gauge cancels too. -/
theorem ratio_gauge (a b c h : G) : (a * c * h⁻¹) * (b * c * h⁻¹)⁻¹ = a * b⁻¹ := by group

end Gauge

section Decoder

variable {L R ι G V : Type*} [Group G] [DecidableEq V]

/-- The candidate word with reference value `g`: `g` at `i₀` and `R_i g` at `i ≠ i₀`, where
`R_i = P0 (a i) * (P0 (b i))⁻¹` is the ratio of the canonical tables at the chunks
`a i = (i, S_i)` and `b i = (i₀, S_i)`. -/
def cand (P0 : L → G) (a b : V → L) (i₀ : V) (g : G) : V → G :=
  fun i => if i = i₀ then g else P0 (a i) * (P0 (b i))⁻¹ * g

/-- The chunk hypothesis of the ratio reconstruction: for every word `z` and every `i ≠ i₀`,
the chunks `a i` and `b i` have values `z i * c` and `z i₀ * c` for a common `c`. -/
def ChunkSpec (chunkL : (V → G) → L → G) (a b : V → L) (i₀ : V) : Prop :=
  ∀ z i, i ≠ i₀ → ∃ c, chunkL z (a i) = z i * c ∧ chunkL z (b i) = z i₀ * c

variable {e : ι → L × R} {T D : Set ι} {y : ι → G} {P0 : L → G} {Q0 : R → G}
  {chunkL : (V → G) → L → G} {chunkR : (V → G) → R → G} {a b : V → L} {i₀ : V}

/-- The candidate takes its reference value at `i₀`. -/
theorem cand_apply_ref (g : G) : cand P0 a b i₀ g i₀ = g := by simp [cand]

/-- Distinct reference values give distinct candidates. -/
theorem cand_injective : Function.Injective (cand P0 a b i₀) := fun g g' h => by
  simpa [cand] using congrFun h i₀

/-- **Ratio reconstruction.** On a connected chunk graph, every word `z` whose chunk products
satisfy the tree equations is the candidate with reference value `z i₀`: by the gauge lemma
`P0 = chunkL z * h⁻¹`, and the ratio identity gives `R_i = z i * (z i₀)⁻¹`. -/
theorem cand_eq (hc : (chunkGraph e T).Preconnected) (hspec : ChunkSpec chunkL a b i₀)
    (h0 : Sat e T y P0 Q0) {z : V → G} (hz : Sat e T y (chunkL z) (chunkR z)) :
    cand P0 a b i₀ (z i₀) = z := by
  obtain ⟨h, hP, -⟩ := gauge hc h0 hz
  funext i
  by_cases hi : i = i₀
  · subst hi; simp [cand]
  · obtain ⟨c, hca, hcb⟩ := hspec z i hi
    have ha : P0 (a i) = z i * c * h⁻¹ := by rw [← hca, hP]; group
    have hb : P0 (b i) = z i₀ * c * h⁻¹ := by rw [← hcb, hP]; group
    simp only [cand, hi, ↓reduceIte, ha, hb, ratio_gauge]
    group

/-- **The two-chunk decoder.** Let the tree scopes `T ⊆ D` have a connected chunk graph and let
`P0, Q0` solve the tree equations. Then the input `y` lies in the image (some word satisfies all
scopes of `D`) iff some candidate passes the tree and the canonical prediction `P0 u * Q0 v`
matches `y` on `D`. -/
theorem decoder (hc : (chunkGraph e T).Preconnected) (hTD : T ⊆ D)
    (hspec : ChunkSpec chunkL a b i₀) (h0 : Sat e T y P0 Q0) :
    (∃ z, Sat e D y (chunkL z) (chunkR z)) ↔
      (∃ g, Sat e T y (chunkL (cand P0 a b i₀ g)) (chunkR (cand P0 a b i₀ g))) ∧
        Sat e D y P0 Q0 := by
  constructor
  · rintro ⟨z, hz⟩
    have hzT : Sat e T y (chunkL z) (chunkR z) := fun j hj => hz j (hTD hj)
    refine ⟨⟨z i₀, by rw [cand_eq hc hspec h0 hzT]; exact hzT⟩, fun j hj => ?_⟩
    rw [gauge_prod hc hzT h0]
    exact hz j hj
  · rintro ⟨⟨g, hg⟩, hD⟩
    exact ⟨cand P0 a b i₀ g, fun j hj => by rw [gauge_prod hc h0 hg]; exact hD j hj⟩

/-- **The two-chunk decoder**, candidate form: `y` lies in the image iff some candidate satisfies
all scopes of `D`. -/
theorem decoder_cand (hc : (chunkGraph e T).Preconnected) (hTD : T ⊆ D)
    (hspec : ChunkSpec chunkL a b i₀) (h0 : Sat e T y P0 Q0) :
    (∃ z, Sat e D y (chunkL z) (chunkR z)) ↔
      ∃ g, Sat e D y (chunkL (cand P0 a b i₀ g)) (chunkR (cand P0 a b i₀ g)) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z i₀, by rw [cand_eq hc hspec h0 fun j hj => hz j (hTD hj)]; exact hz⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, hg⟩

omit [DecidableEq V] in
/-- **Every returned candidate is a witness**: a word passing the tree predicts `P0 u * Q0 v`, so
it satisfies `D` as soon as the canonical prediction does. -/
theorem sat_of_tree (hc : (chunkGraph e T).Preconnected) (h0 : Sat e T y P0 Q0) {w : V → G}
    (hw : Sat e T y (chunkL w) (chunkR w)) (hD : Sat e D y P0 Q0) :
    Sat e D y (chunkL w) (chunkR w) := fun j hj => by
  rw [gauge_prod hc h0 hw]; exact hD j hj

omit [DecidableEq V] in
/-- Any two words passing the tree predict the same product on every pair, so any one of them
may be tested. -/
theorem prediction_eq (hc : (chunkGraph e T).Preconnected) {w w' : V → G}
    (hw : Sat e T y (chunkL w) (chunkR w)) (hw' : Sat e T y (chunkL w') (chunkR w')) (u : L)
    (v : R) : chunkL w' u * chunkR w' v = chunkL w u * chunkR w v :=
  gauge_prod hc hw hw' u v

/-- **The fibre.** In the accepted case, the witnesses are exactly the candidates that pass the
tree. -/
theorem witnesses_eq (hc : (chunkGraph e T).Preconnected) (hTD : T ⊆ D)
    (hspec : ChunkSpec chunkL a b i₀) (h0 : Sat e T y P0 Q0) (hD : Sat e D y P0 Q0) :
    {z | Sat e D y (chunkL z) (chunkR z)} =
      cand P0 a b i₀ '' {g | Sat e T y (chunkL (cand P0 a b i₀ g))
        (chunkR (cand P0 a b i₀ g))} := by
  ext z
  constructor
  · intro hz
    have hzT : Sat e T y (chunkL z) (chunkR z) := fun j hj => hz j (hTD hj)
    refine ⟨z i₀, ?_, cand_eq hc hspec h0 hzT⟩
    show Sat e T y (chunkL (cand P0 a b i₀ (z i₀))) (chunkR (cand P0 a b i₀ (z i₀)))
    rw [cand_eq hc hspec h0 hzT]
    exact hzT
  · rintro ⟨g, hg, rfl⟩
    exact sat_of_tree hc h0 hg hD

/-- **The fibre size**: in the accepted case, the number of witnesses is the number of reference
values whose candidate passes the tree. -/
theorem ncard_witnesses (hc : (chunkGraph e T).Preconnected) (hTD : T ⊆ D)
    (hspec : ChunkSpec chunkL a b i₀) (h0 : Sat e T y P0 Q0) (hD : Sat e D y P0 Q0) :
    {z | Sat e D y (chunkL z) (chunkR z)}.ncard =
      {g | Sat e T y (chunkL (cand P0 a b i₀ g)) (chunkR (cand P0 a b i₀ g))}.ncard := by
  rw [witnesses_eq hc hTD hspec h0 hD, Set.ncard_image_of_injective _ cand_injective]

/-- **The two-chunk decoder without given tables**: `y` lies in the image iff the tree equations
have a solution `P0, Q0` with which the decoder accepts. -/
theorem decoder_exists (hc : (chunkGraph e T).Preconnected) (hTD : T ⊆ D)
    (hspec : ChunkSpec chunkL a b i₀) :
    (∃ z, Sat e D y (chunkL z) (chunkR z)) ↔
      ∃ P0 Q0, Sat e T y P0 Q0 ∧
        (∃ g, Sat e T y (chunkL (cand P0 a b i₀ g)) (chunkR (cand P0 a b i₀ g))) ∧
          Sat e D y P0 Q0 := by
  constructor
  · rintro ⟨z, hz⟩
    have hzT : Sat e T y (chunkL z) (chunkR z) := fun j hj => hz j (hTD hj)
    exact ⟨chunkL z, chunkR z, hzT, (decoder hc hTD hspec hzT).1 ⟨z, hz⟩⟩
  · rintro ⟨P0, Q0, h0, H⟩
    exact (decoder hc hTD hspec h0).2 H

end Decoder

section Lists

variable {G V ι : Type*} [Group G] [DecidableEq V]

omit [DecidableEq V] in
/-- The product of the scope `(u, v)` splits into its two chunk products, the note's (5). -/
theorem scope_prod_split (z : V → G) (u v : List V) :
    ((u ++ v).map z).prod = (u.map z).prod * (v.map z).prod := by
  rw [List.map_append, List.prod_append]

omit [DecidableEq V] in
/-- Chunks that are lists of indices, with their ordered products, satisfy the chunk hypothesis
as soon as `a i = i :: S_i` and `b i = i₀ :: S_i`. -/
theorem chunkSpec_lists {C : List V → Prop} {a b : V → Subtype C} {S : V → List V} {i₀ : V}
    (ha : ∀ i, i ≠ i₀ → (a i).1 = i :: S i) (hb : ∀ i, i ≠ i₀ → (b i).1 = i₀ :: S i) :
    ChunkSpec (fun (z : V → G) (u : Subtype C) => (u.1.map z).prod) a b i₀ :=
  fun z i hi => ⟨((S i).map z).prod, by simp [ha i hi], by simp [hb i hi]⟩

/-- **The two-chunk decoder for list chunks.** For any family `C` of chunks, host scopes
`(u_j, v_j)` with a connected tree and a solution `P0, Q0` of the tree equations, the public word
`y` is in the image of `F_H(z) = (∏ (u_j ++ v_j))_j` iff some candidate reproduces it. -/
theorem decoder_lists {C : List V → Prop} {a b : V → Subtype C} {S : V → List V} {i₀ : V}
    (ha : ∀ i, i ≠ i₀ → (a i).1 = i :: S i) (hb : ∀ i, i ≠ i₀ → (b i).1 = i₀ :: S i)
    {e : ι → Subtype C × Subtype C} {T : Set ι} (hc : (chunkGraph e T).Preconnected)
    {y : ι → G} {P0 Q0 : Subtype C → G} (h0 : Sat e T y P0 Q0) :
    (∃ z : V → G, ∀ j, (((e j).1.1 ++ (e j).2.1).map z).prod = y j) ↔
      ∃ g, ∀ j, (((e j).1.1 ++ (e j).2.1).map (cand P0 a b i₀ g)).prod = y j := by
  have key := decoder_cand (D := Set.univ) (chunkR := fun (z : V → G) (u : Subtype C) =>
    (u.1.map z).prod) hc (Set.subset_univ T) (chunkSpec_lists ha hb) h0
  simp only [Sat, Set.mem_univ, true_implies, ← scope_prod_split] at key
  exact key

/-- With at least `r + 1` indices, for any `x, x'` there is a list of `r - 1` distinct indices
avoiding both. -/
theorem exists_avoid [Fintype V] {r : ℕ} (hn : r + 1 ≤ Fintype.card V) (x x' : V) :
    ∃ S : List V, S.Nodup ∧ S.length = r - 1 ∧ x ∉ S ∧ x' ∉ S := by
  have h1 := le_card_sdiff {x, x'} (univ : Finset V)
  have h2 : ({x, x'} : Finset V).card ≤ 2 := card_le_two
  rw [card_univ] at h1
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (s := univ \ {x, x'}) (n := r - 1) (by omega)
  refine ⟨t.toList, t.nodup_toList, by simp [htc], fun hx => ?_, fun hx => ?_⟩
  · have := ht (mem_toList.1 hx); simp at this
  · have := ht (mem_toList.1 hx); simp at this

/-- **Reference chunks exist** among the ordered `r`-tuples of distinct indices, `r ≥ 1`,
`n ≥ r + 1`: `a i = i :: S_i` and `b i = i₀ :: S_i` with `S_i` avoiding `i` and `i₀`. -/
theorem exists_refs [Fintype V] {r : ℕ} (hr : 1 ≤ r) (hn : r + 1 ≤ Fintype.card V) (i₀ : V) :
    ∃ (a b : V → {u : List V // u.Nodup ∧ u.length = r}) (S : V → List V),
      (∀ i, (a i).1 = i :: S i) ∧ ∀ i, (b i).1 = i₀ :: S i := by
  choose S hS using fun i => exists_avoid hn i i₀
  refine ⟨fun i => ⟨i :: S i, List.nodup_cons.2 ⟨(hS i).2.2.1, (hS i).1⟩, ?_⟩,
    fun i => ⟨i₀ :: S i, List.nodup_cons.2 ⟨(hS i).2.2.2, (hS i).1⟩, ?_⟩, S,
    fun _ => rfl, fun _ => rfl⟩ <;>
  · simp [(hS i).2.1]; omega

/-- **Theorem 3, correctness**, for the note's chunks (ordered `r`-tuples of distinct indices,
`r ≥ 1`, at least `r + 1` indices): there are reference chunks such that, for every host whose
tree scopes have a connected chunk graph, every public word `y` and every solution `P0, Q0` of
the tree equations, `y` is in the image of `F_H` iff one of the `|G|` candidates reproduces
it. -/
theorem decoder_tuples [Fintype V] {r : ℕ} (hr : 1 ≤ r) (hn : r + 1 ≤ Fintype.card V)
    (i₀ : V) : ∃ a b : V → {u : List V // u.Nodup ∧ u.length = r},
      ∀ (e : ι → {u : List V // u.Nodup ∧ u.length = r} ×
        {u : List V // u.Nodup ∧ u.length = r}) (T : Set ι),
        (chunkGraph e T).Preconnected → ∀ (y : ι → G) P0 Q0, Sat e T y P0 Q0 →
        ((∃ z : V → G, ∀ j, (((e j).1.1 ++ (e j).2.1).map z).prod = y j) ↔
          ∃ g, ∀ j, (((e j).1.1 ++ (e j).2.1).map (cand P0 a b i₀ g)).prod = y j) := by
  obtain ⟨a, b, S, ha, hb⟩ := exists_refs hr hn i₀
  exact ⟨a, b, fun e T hc y P0 Q0 h0 =>
    decoder_lists (fun i _ => ha i) (fun i _ => hb i) hc h0⟩

end Lists

/-! ## Part 5. Dense chunk graphs: cuts (§3.2) -/

section CutArith

/-- The two steps `N s - 2 s_L s_R ≥ N s - s² / 2 ≥ N s / 2` for `s_L + s_R = s ≤ N`. -/
theorem cut_arith {N s sL sR : ℝ} (hL : 0 ≤ sL) (hR : 0 ≤ sR) (hs : sL + sR = s)
    (hsN : s ≤ N) : N * s - s ^ 2 / 2 ≤ N * s - 2 * sL * sR ∧ N * s / 2 ≤ N * s - s ^ 2 / 2 := by
  subst hs
  constructor
  · nlinarith [sq_nonneg (sL - sR)]
  · nlinarith [mul_nonneg (add_nonneg hL hR) (sub_nonneg.2 hsN)]

/-- **The complete cut**: `N s - 2 s_L s_R ≥ N s / 2` for `s_L + s_R = s ≤ N`. -/
theorem cut_half {N s sL sR : ℝ} (hL : 0 ≤ sL) (hR : 0 ≤ sR) (hs : sL + sR = s)
    (hsN : s ≤ N) : N * s / 2 ≤ N * s - 2 * sL * sR :=
  (cut_arith hL hR hs hsN).2.trans (cut_arith hL hR hs hsN).1

/-- **Allowed crossing edges**: removing at most `s r² N / n` forbidden edges, `n ≥ 4 r²`, leaves
at least `N s / 4`. -/
theorem cut_quarter {N s sL sR r n : ℝ} (hL : 0 ≤ sL) (hR : 0 ≤ sR) (hs : sL + sR = s)
    (hsN : s ≤ N) (hn : 0 < n) (hrn : 4 * r ^ 2 ≤ n) :
    N * s / 4 ≤ N * s - 2 * sL * sR - s * r ^ 2 * N / n := by
  have h1 := cut_half hL hR hs hsN
  have hs0 : 0 ≤ s := hs ▸ add_nonneg hL hR
  have hN0 : 0 ≤ N := hs0.trans hsN
  have h2 : s * r ^ 2 * N / n ≤ N * s / 4 := by
    rw [div_le_iff₀ hn]
    nlinarith [mul_nonneg hs0 hN0]
  linarith

/-- The complete cut in `ℕ`: `N s ≤ 2 (N s - 2 s_L s_R)` for `s_L + s_R = s ≤ N`. -/
theorem cut_nat {N s sL sR : ℕ} (hs : sL + sR = s) (hsN : s ≤ N) :
    N * s ≤ 2 * (N * s - 2 * sL * sR) := by
  subst hs
  have h1 : 4 * (sL * sR) ≤ (sL + sR) * (sL + sR) := by nlinarith [sq_nonneg ((sL : ℤ) - sR)]
  have h2 : (sL + sR) * (sL + sR) ≤ N * (sL + sR) := Nat.mul_le_mul_right _ hsN
  have h3 : 2 * sL * sR = 2 * (sL * sR) := by ring
  rw [h3]
  omega

end CutArith

section Cut

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- The crossing pairs of the node set `A ⊔ B`: exactly one end in it. -/
def cut (A : Finset L) (B : Finset R) : Finset (L × R) := A ×ˢ Bᶜ ∪ Aᶜ ×ˢ B

/-- Membership in the cut. -/
theorem mem_cut {A : Finset L} {B : Finset R} {p : L × R} :
    p ∈ cut A B ↔ (p.1 ∈ A ∧ p.2 ∉ B) ∨ (p.1 ∉ A ∧ p.2 ∈ B) := by
  simp [cut]

/-- **The size of the complete cut**: `|cut A B| + 2 |A| |B| = |R| |A| + |L| |B|`, i.e.
`N s - 2 s_L s_R` crossing pairs when `|L| = |R| = N`. -/
theorem card_cut (A : Finset L) (B : Finset R) :
    #(cut A B) + 2 * #A * #B = Fintype.card R * #A + Fintype.card L * #B := by
  have hd : Disjoint (A ×ˢ Bᶜ) (Aᶜ ×ˢ B) := by
    rw [disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [mem_product, mem_compl] at h1 h2
    exact h2.1 h1.1
  rw [cut, card_union_of_disjoint hd, card_product, card_product, ← card_compl_add_card A,
    ← card_compl_add_card B]
  ring

/-- **Forbidden crossing edges.** If every vertex has at most `M` forbidden partners, at most
`(|A| + |B|) M` crossing pairs are forbidden: each one has an end in the node set. -/
theorem card_cut_inter_le (A : Finset L) (B : Finset R) (F : Finset (L × R)) {M : ℕ}
    (hL : ∀ u, #{v | (u, v) ∈ F} ≤ M) (hR : ∀ v, #{u | (u, v) ∈ F} ≤ M) :
    #(cut A B ∩ F) ≤ (#A + #B) * M := by
  have hsub : cut A B ∩ F ⊆ (A.biUnion fun u => ({v | (u, v) ∈ F} : Finset R).map
      ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) ∪
      (B.biUnion fun v => ({u | (u, v) ∈ F} : Finset L).map
      ⟨fun u => (u, v), fun _ _ h => (Prod.mk.inj h).1⟩) := by
    rintro ⟨u, v⟩ h
    rw [mem_inter, mem_cut] at h
    rcases h with ⟨hu | hv, hF⟩
    · exact mem_union_left _ (mem_biUnion.2 ⟨u, hu.1, mem_map.2 ⟨v, by simp [hF], rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨v, hv.2, mem_map.2 ⟨u, by simp [hF], rfl⟩⟩)
  calc #(cut A B ∩ F) ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ ∑ u ∈ A, #({v | (u, v) ∈ F} : Finset R) +
        ∑ v ∈ B, #({u | (u, v) ∈ F} : Finset L) := by
      gcongr
      · exact card_biUnion_le.trans (by simp)
      · exact card_biUnion_le.trans (by simp)
    _ ≤ #A * M + #B * M := by
      gcongr
      · exact (sum_le_card_nsmul _ _ _ fun u _ => hL u).trans (by simp)
      · exact (sum_le_card_nsmul _ _ _ fun v _ => hR v).trans (by simp)
    _ = (#A + #B) * M := by ring

/-- **Allowed crossing edges.** With `|L| = |R| = N`, a node set of size `s = |A| + |B| ≤ N`, and
at most `M` forbidden partners per vertex with `4 M ≤ N`, at least `N s / 4` allowed pairs
cross. -/
theorem allowed_cut {N : ℕ} (hLN : Fintype.card L = N) (hRN : Fintype.card R = N)
    (A : Finset L) (B : Finset R) (F : Finset (L × R)) {M : ℕ}
    (hL : ∀ u, #{v | (u, v) ∈ F} ≤ M) (hR : ∀ v, #{u | (u, v) ∈ F} ≤ M)
    (hs : #A + #B ≤ N) (hM : 4 * M ≤ N) : N * (#A + #B) ≤ 4 * #(cut A B \ F) := by
  have h1 := card_cut A B
  have h2 := card_cut_inter_le A B F hL hR
  have h3 := card_sdiff_add_card_inter (cut A B) F
  rw [hLN, hRN] at h1
  set a := #A
  set b := #B
  set c := #(cut A B)
  set f := #(cut A B ∩ F)
  set x := #(cut A B \ F)
  have h4 := Nat.mul_le_mul_left (a + b) hM
  have h5 := Nat.mul_le_mul_left (a + b) hs
  have h6 : 4 * (a * b) ≤ (a + b) * (a + b) := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  nlinarith

end Cut

section Tuples

variable {r n : ℕ}

/-- Two ordered chunks overlap when they share an index; such pairs are not scopes. -/
def Overlap (u v : Fin r ↪ Fin n) : Prop := ∃ p q, u p = v q

instance (u v : Fin r ↪ Fin n) : Decidable (Overlap u v) :=
  inferInstanceAs (Decidable (∃ p q, u p = v q))

/-- **The fibres of one position** all have the same size: `n · #{v | v q = x} = (n)_r`. -/
theorem card_fibre (q : Fin r) (x : Fin n) :
    n * #({v : Fin r ↪ Fin n | v q = x} : Finset _) = n.descFactorial r := by
  have hfib : ∀ x' : Fin n, #({v : Fin r ↪ Fin n | v q = x'} : Finset _) =
      #({v : Fin r ↪ Fin n | v q = x} : Finset _) := by
    intro x'
    refine card_equiv (Equiv.embeddingCongr (Equiv.refl _) (Equiv.swap x' x)) fun v => ?_
    simp [Equiv.embeddingCongr, Function.Embedding.congr, Equiv.swap_apply_eq_iff]
  have h := card_eq_sum_card_fiberwise (f := fun v : Fin r ↪ Fin n => v q)
    (s := univ) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [sum_congr rfl fun x' _ => hfib x', sum_const, card_univ, card_univ, Fintype.card_fin,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at h
  exact h.symm

/-- **Forbidden partners of a left chunk**: at most `r² (n)_r / n` right chunks overlap `u`, by
a union over a position of `u` and a position of the partner. -/
theorem card_overlap_left (u : Fin r ↪ Fin n) :
    n * #({v | Overlap u v} : Finset (Fin r ↪ Fin n)) ≤ r ^ 2 * n.descFactorial r := by
  have hsub : ({v | Overlap u v} : Finset (Fin r ↪ Fin n)) ⊆
      (univ : Finset (Fin r × Fin r)).biUnion fun pq => {v | v pq.2 = u pq.1} := by
    intro v hv
    obtain ⟨p, q, h⟩ := (mem_filter.1 hv).2
    exact mem_biUnion.2 ⟨(p, q), mem_univ _, mem_filter.2 ⟨mem_univ _, h.symm⟩⟩
  calc n * #({v | Overlap u v} : Finset (Fin r ↪ Fin n))
      ≤ n * ∑ pq : Fin r × Fin r, #({v : Fin r ↪ Fin n | v pq.2 = u pq.1} : Finset _) :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = r ^ 2 * n.descFactorial r := by
      rw [mul_sum, sum_congr rfl fun pq _ => card_fibre pq.2 (u pq.1), sum_const, card_univ,
        Fintype.card_prod, Fintype.card_fin, smul_eq_mul, sq]

/-- **Forbidden partners of a right chunk**: at most `r² (n)_r / n`. -/
theorem card_overlap_right (v : Fin r ↪ Fin n) :
    n * #({u | Overlap u v} : Finset (Fin r ↪ Fin n)) ≤ r ^ 2 * n.descFactorial r := by
  have hsub : ({u | Overlap u v} : Finset (Fin r ↪ Fin n)) ⊆
      (univ : Finset (Fin r × Fin r)).biUnion fun pq => {u | u pq.1 = v pq.2} := by
    intro u hu
    obtain ⟨p, q, h⟩ := (mem_filter.1 hu).2
    exact mem_biUnion.2 ⟨(p, q), mem_univ _, mem_filter.2 ⟨mem_univ _, h⟩⟩
  calc n * #({u | Overlap u v} : Finset (Fin r ↪ Fin n))
      ≤ n * ∑ pq : Fin r × Fin r, #({u : Fin r ↪ Fin n | u pq.1 = v pq.2} : Finset _) :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = r ^ 2 * n.descFactorial r := by
      rw [mul_sum, sum_congr rfl fun pq _ => card_fibre pq.1 (v pq.2), sum_const, card_univ,
        Fintype.card_prod, Fintype.card_fin, smul_eq_mul, sq]

/-- For `n ≥ 4 r²`, `4 ⌊r² N / n⌋ ≤ N`. -/
theorem four_mul_div_le {r n N : ℕ} (hn : 0 < n) (hrn : 4 * r ^ 2 ≤ n) :
    4 * (r ^ 2 * N / n) ≤ N := by
  refine Nat.le_of_mul_le_mul_right ?_ hn
  calc 4 * (r ^ 2 * N / n) * n = 4 * (r ^ 2 * N / n * n) := by ring
    _ ≤ 4 * (r ^ 2 * N) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 4 * r ^ 2 * N := by ring
    _ ≤ n * N := Nat.mul_le_mul_right _ hrn
    _ = N * n := by ring

/-- **At least `N s / 4` allowed edges cross** in the chunk graph of ordered `r`-tuples,
`N = (n)_r`, for `r ≥ 1`, `n ≥ 4 r²` and a node set of size `s ≤ N`. -/
theorem allowed_cut_tuples (hr : 1 ≤ r) (hrn : 4 * r ^ 2 ≤ n) (A B : Finset (Fin r ↪ Fin n))
    (hs : #A + #B ≤ n.descFactorial r) :
    n.descFactorial r * (#A + #B) ≤
      4 * #(cut A B \ ({p | Overlap p.1 p.2} : Finset ((Fin r ↪ Fin n) × (Fin r ↪ Fin n)))) := by
  have hn : 0 < n := by nlinarith
  have hN : Fintype.card (Fin r ↪ Fin n) = n.descFactorial r := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  refine allowed_cut hN hN A B _ (M := r ^ 2 * n.descFactorial r / n) (fun u => ?_)
    (fun v => ?_) hs (four_mul_div_le hn hrn)
  · rw [Nat.le_div_iff_mul_le hn, mul_comm]
    simpa using card_overlap_left u
  · rw [Nat.le_div_iff_mul_le hn, mul_comm]
    simpa using card_overlap_right v

end Tuples

/-! ## Part 6. Dense chunk graphs: the probability inequalities (§3.2) -/

section Prob

/-- **A uniform allowed edge crosses with probability at least `s / (4 N)`**: at least `N s / 4`
of at most `N²` allowed edges cross. -/
theorem crossing_fraction {N s x t : ℕ} (hN : 0 < N) (ht : 0 < t) (htN : t ≤ N ^ 2)
    (hx : N * s ≤ 4 * x) : (s : ℝ) / (4 * N) ≤ x / t := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have htN' : (t : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast htN
  have hx' : (N : ℝ) * s ≤ 4 * x := by exact_mod_cast hx
  rw [div_le_div_iff₀ (by positivity) ht']
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left htN' hs0]

/-- **`m` independent edges miss a cut** of crossing probability `p` with probability
`(1 - p)^m ≤ e^{-m p}`. -/
theorem one_sub_pow_le_exp {p : ℝ} (hp : p ≤ 1) (m : ℕ) : (1 - p) ^ m ≤ exp (-(m * p)) := by
  calc (1 - p) ^ m ≤ exp (-p) ^ m :=
        pow_le_pow_left₀ (sub_nonneg.2 hp) (one_sub_le_exp_neg p) m
    _ = exp (-(m * p)) := by rw [← exp_nat_mul]; ring_nf

/-- **`∏ (1 - p_i + p_i e^{-x}) ≤ exp(-(∑ p_i)(1 - e^{-x}))`** for `p_i ∈ [0, 1]`. -/
theorem prod_le_exp {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (x : ℝ) : ∏ i ∈ s, (1 - p i + p i * exp (-x)) ≤ exp (-(∑ i ∈ s, p i) * (1 - exp (-x))) := by
  rw [neg_mul, sum_mul, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
  · nlinarith [(hp i hi).1, (hp i hi).2, exp_pos (-x)]
  · have := add_one_le_exp (-(p i * (1 - exp (-x))))
    linarith

/-- **`1 - e^{-x} ≥ x / 2` for `0 ≤ x ≤ 1`**, from `e^{-x} (1 + x) ≤ 1`. -/
theorem half_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - exp (-x) := by
  have h1 : exp (-x) * (1 + x) ≤ 1 := by
    calc exp (-x) * (1 + x) ≤ exp (-x) * exp x :=
          mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp x]) (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos (-x)]

/-- The last step of the note's chain: `exp(-μ(1 - e^{-m/K})) ≤ exp(-m μ / (2K))` for
`0 ≤ m ≤ K`, `μ ≥ 0` (`μ = K p`). -/
theorem exp_cut_le {K m μ : ℝ} (hK : 0 < K) (hm0 : 0 ≤ m) (hmK : m ≤ K) (hμ : 0 ≤ μ) :
    exp (-μ * (1 - exp (-(m / K)))) ≤ exp (-(m * μ / (2 * K))) := by
  apply exp_le_exp.2
  have h := half_le_one_sub_exp_neg (div_nonneg hm0 hK.le) ((div_le_one hK).2 hmK)
  have h2 : m * μ / (2 * K) = μ * (m / K / 2) := by field_simp
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h hμ]

/-- **The Bernoulli generating function**: for independent Bernoulli variables of parameters
`p_i`, written as the weights of the subsets `t` of crossing indices,
`E e^{-c X} = ∏ (1 - p_i + p_i e^{-c})`. -/
theorem bernoulli_mgf {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) (c : ℝ) :
    ∑ t ∈ s.powerset, (∏ i ∈ t, p i) * (∏ i ∈ s \ t, (1 - p i)) * exp (-(c * #t)) =
      ∏ i ∈ s, (1 - p i + p i * exp (-c)) := by
  have h := prod_add (fun i => p i * exp (-c)) (fun i => 1 - p i) s
  rw [show (fun i => 1 - p i + p i * exp (-c)) = fun i => p i * exp (-c) + (1 - p i) from
    funext fun i => by ring, h]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, prod_const, ← exp_nat_mul]
  ring_nf

/-- `(a)_m K^m ≤ (K)_m a^m` for `a ≤ K`. -/
theorem descFactorial_mul_pow_le {K a : ℕ} (haK : a ≤ K) (m : ℕ) :
    a.descFactorial m * K ^ m ≤ K.descFactorial m * a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (a - m) * K ≤ (K - m) * a := by
      rw [Nat.sub_mul, Nat.sub_mul, mul_comm a K]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left m haK) _
    calc (a - m) * a.descFactorial m * (K ^ m * K)
        = ((a - m) * K) * (a.descFactorial m * K ^ m) := by ring
      _ ≤ ((K - m) * a) * (K.descFactorial m * a ^ m) := Nat.mul_le_mul h1 ih
      _ = (K - m) * K.descFactorial m * (a ^ m * a) := by ring

/-- **Sampling without replacement**: `m` distinct supports drawn uniformly among `K`, of which
`X` cross, all miss the cut with probability `binom(K - X, m) / binom(K, m) ≤ e^{-m X / K}`. -/
theorem choose_ratio_le {K X m : ℕ} (hmK : m ≤ K) (hXK : X ≤ K) (hK : 0 < K) :
    ((K - X).choose m : ℝ) / K.choose m ≤ exp (-(m * X / K)) := by
  have hpos : (0 : ℝ) < K.choose m := by exact_mod_cast Nat.choose_pos hmK
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hd := descFactorial_mul_pow_le (Nat.sub_le K X) m
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hd
  have hd' : ((K - X).choose m : ℝ) * (K : ℝ) ^ m ≤
      (K.choose m : ℝ) * ((K - X : ℕ) : ℝ) ^ m := by
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have : (m.factorial : ℝ) * (K - X).choose m * (K : ℝ) ^ m ≤
        m.factorial * K.choose m * ((K - X : ℕ) : ℝ) ^ m := by exact_mod_cast hd
    nlinarith
  rw [div_le_iff₀ hpos]
  have h1 : (((K - X : ℕ) : ℝ) / K) ^ m ≤ exp (-(m * X / K)) := by
    have := one_sub_pow_le_exp (p := (X : ℝ) / K) ((div_le_one hK').2 (by exact_mod_cast hXK)) m
    rw [Nat.cast_sub hXK, sub_div, div_self hK'.ne']
    calc _ ≤ _ := this
      _ = _ := by ring_nf
  rw [div_pow, div_le_iff₀ (by positivity)] at h1
  have hcK : (0 : ℝ) ≤ K.choose m := hpos.le
  have h2 : ((K - X).choose m : ℝ) * (K : ℝ) ^ m ≤
      (exp (-(m * X / K)) * K.choose m) * (K : ℝ) ^ m := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hcK]
  exact le_of_mul_le_mul_right h2 (pow_pos hK' m)

/-- **The note's chain for distinct supports.** For `K = |s|` supports with independent crossing
probabilities `p_i ∈ [0, 1]` (mean `μ = ∑ p_i = K p`) and `m ≤ K` distinct supports drawn
uniformly, the probability that none crosses,
`E[binom(K - X, m) / binom(K, m)] ≤ E e^{-m X / K} = ∏ (1 - p_i + p_i e^{-m/K})
≤ exp(-K p (1 - e^{-m/K})) ≤ e^{-m p / 2}`. -/
theorem no_cross_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) {m : ℕ} (hm : m ≤ #s) (hs : 0 < #s) :
    ∑ t ∈ s.powerset, (∏ i ∈ t, p i) * (∏ i ∈ s \ t, (1 - p i)) *
        (((#s - #t).choose m : ℝ) / (#s).choose m) ≤
      exp (-(m * (∑ i ∈ s, p i) / (2 * #s))) := by
  have hK : (0 : ℝ) < #s := by exact_mod_cast hs
  have hw : ∀ t ∈ s.powerset, 0 ≤ (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i) := by
    intro t ht
    have ht' := mem_powerset.1 ht
    exact mul_nonneg (prod_nonneg fun i hi => (hp i (ht' hi)).1)
      (prod_nonneg fun i hi => sub_nonneg.2 (hp i (mem_sdiff.1 hi).1).2)
  calc _ ≤ ∑ t ∈ s.powerset, (∏ i ∈ t, p i) * (∏ i ∈ s \ t, (1 - p i)) *
        exp (-((m / #s : ℝ) * #t)) := by
        refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hw t ht)
        have := choose_ratio_le hm (card_le_card (mem_powerset.1 ht)) hs
        calc _ ≤ _ := this
          _ = _ := by ring_nf
    _ = ∏ i ∈ s, (1 - p i + p i * exp (-(m / #s : ℝ))) := bernoulli_mgf s p _
    _ ≤ exp (-(∑ i ∈ s, p i) * (1 - exp (-(m / #s : ℝ)))) := prod_le_exp s p hp _
    _ ≤ _ := exp_cut_le hK (Nat.cast_nonneg _) (by exact_mod_cast hm)
        (sum_nonneg fun i hi => (hp i hi).1)

end Prob

end ChunkThreshold

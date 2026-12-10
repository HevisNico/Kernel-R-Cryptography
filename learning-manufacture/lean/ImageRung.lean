import CircuitRungs
import SliceDegree

/-! # `MOD_q` projects into the image of the host map: the AC⁰[p] rung for `Im F_H`

Formalises the deterministic core of the circuit rung for membership in the image of the host
map. If a constraint `j` carries `N` vectors of `e_j + C` with pairwise disjoint supports
(`(Proj_N)`), where `C = Im M` is the incidence code over `ZMod q`, then `MOD_q` on `N` bits
projects by literals into the pair formed by the one-hot encodings of `Im F_H` and of its
complement: over `G = Multiplicative (ZMod q)` directly, and over a general finite group `G` with
a cyclic subgroup `ι(ZMod q)` once a rigidity count `(Rig)` holds, which a first-moment argument
turns into a shift avoiding `Im F_H`. Through `CircuitRungs.rung_AC0p_of_proj`, under the
hypothesis `ACCircuit.SmolenskyBound`, deciding membership in `Im F_H` with a depth-`h` AC⁰[p]
program costs `exp(N^ε)` entries. A tree of depth `d + 1` hanging from `j` produces `(Proj_N)` with
`N = 3 · 2^d`. It reuses `hostMap` (`HostMap.lean`), `incR`, `code`, `supp` and `hostMap_comp_hom`
(`SliceDegree.lean`), `IsLitProj`, `SeparatesStates`, `bitsOf` and `stateOf`
(`CircuitTransfer.lean`), `ModProjects`, `rung_AC0p_of_proj` and `rung_AC0_of_proj`
(`CircuitRungs.lean`), and `ones`, `HasAC`, `SmolenskyBound` and `HastadBound` (`ACCircuit.lean`).

Setting. `G : Type` is a finite group with decidable equality, the host has `m` constraints over
`n` variables with scopes `W : Fin m → Fin 3 → Fin n`, `F_H = hostMap W`, `M = incR (ZMod q) W`,
`C = code q W = Im M ≤ (ZMod q)^m` and `e_j = Pi.single j 1`. `oneHot y ⊆ Fin m × G` is the
one-hot encoding `{(i, y_i)}` of `y : G^m`; `imgA W` and `imgB W` are the sets of one-hot encodings
of the points of `Im F_H` and of its complement. For `a : Fin N → V` and a bit string
`x : Fin N → Bool`, `selSum a x = v(x) = ∑_{σ : x σ} a σ`, and `ones x` is the number of ones of
`x`. `IsProj q W j a` is `(Proj_N)`: `e_j ∉ C`, `a σ − e_j ∈ C` for every `σ`, and the supports
`supp (a σ)` are pairwise disjoint. `ι : Multiplicative (ZMod q) →* G` is a homomorphism,
`lift ι c = ι ∘ c` coordinatewise, and `point ι W a w x = y(x) = ι ∘ (v(x) + M w)`.
`Rigid ι W j N` is `(Rig)`: for every `b ≠ 0` in `ZMod q`,
`2^N · |{c ∈ C | ι ∘ (b e_j + c) ∈ Im F_H}| < |C|`. `TernaryTree W j κ d` is a tree of depth
`d + 1` at `j`: the roots are the three variables of `j`, the tree variable `var i p` at the end of
the path `p` (level `|p| + 1 ≤ d + 1`) has the child constraints `con i p k`, `k : κ`, and for
`|p| < d` each of them contains two child variables `var i ((k, c) :: p)`, `c : Bool`; the child
constraints of the level-`(d + 1)` variables are the leaf constraints. For `σ = (i, b)` with
`b : Fin d → Bool`, `Chosen b p` says that the path `p` takes the child `b ρ` at every level `ρ`,
`z^σ = TernaryTree.z` is `(−1)^{|p| + 1}` at `var i p` for every chosen `p` and `0` elsewhere,
and `a^σ = TernaryTree.vec = e_j + M z^σ`.

Main results
1. One-hot encoding (I). `oneHot_injective`, `oneHot_mem_imgA`, `oneHot_mem_imgB`;
   `separatesStates_iff` : `f` separates `(imgA W, imgB W)` iff, for every `y : G^m`,
   `f (bitsOf (oneHot y)) = true ↔ y ∈ Im F_H`, that is, `f` decides membership in `Im F_H` on
   one-hot inputs.
2. The linear core (II). `selSum_eq` : `v(x) = (ones x) • e + ∑_{σ : x σ} (a σ − e)`;
   `nsmul_mem_iff` : in a `ZMod q`-module, `q` prime, if `e ∉ C` then `k • e ∈ C ↔ q ∣ k`;
   `selSum_add_mem_iff` : if `e ∉ C` and every `a σ − e ∈ C`, then `v(x) + c ∈ C ↔ q ∣ ones x`
   for every `c ∈ C`; `IsProj.selSum_add_mem_iff` : the same at a host under `(Proj_N)`.
3. Transfer to `G` (III). `lift_mem_range` : `ι(C) ⊆ Im F_H`; `lift_id_mem_range_iff` : for
   `ι = id`, `c ∈ Im F_H ↔ c ∈ C`; `point_mem_range` : under `(Proj_N)`, `q ∣ ones x` gives
   `y(x) ∈ Im F_H`, for every `w`. The counting lemma: `card_filter_comp_hom_hom` (every point of
   `Im φ` has `|ker φ|` preimages) and `exists_forall_not_of_card` (for a homomorphism
   `φ : A →+ B` of finite groups, if for every `x` of a finite set `ξ` fewer than a fraction
   `1/|ξ|` of the points `c ∈ Im φ` satisfy `P x (u x + c)`, then some `w ∈ A` has
   `¬ P x (u x + φ w)` for every `x`). `exists_point_not_mem` : under `(Proj_N)` and `(Rig)`,
   some `w` has `y(x) ∉ Im F_H` for every `x` with `¬ q ∣ ones x`.
4. The literal projection (IV). `isLitProj_of_bit`; `isLitProj_point` : with pairwise disjoint
   supports, `x ↦ oneHot (y(x))` is a literal projection for every `w` (a port `(i, g)` with `i`
   in no support is constant, one with `i ∈ supp (a σ)` is decided by `x σ`); `modProjects_of`;
   `exists_modProjects` : under `(Proj_N)` and `(Rig)`, `q` prime,
   `ModProjects (imgA W) (imgB W) q N π` for some `π`; `modProjects_linear` : for
   `G = Multiplicative (ZMod q)`, `ι = id` and `w = 0`, under `(Proj_N)` alone, with
   `π x = oneHot (v(x))`.
5. The rungs (V). `rung_AC0p` : under `SmolenskyBound`, for primes `p ≠ q` and every depth `h`
   there are `ε > 0` and `t₀` such that, for every finite group `G`, every `ι`, every host `W`
   and constraint `j` with `(Proj_N)` and `(Rig)` and `N ≥ t₀`, every depth-`h` AC⁰[p] program
   `f : (Fin m × G → Bool) → Bool` separating `(imgA W, imgB W)` with `s` entries has
   `exp(N^ε) ≤ (q − 1) s + 1`. `rung_AC0p_linear` : the same over `G = Multiplicative (ZMod q)`
   without `(Rig)`. `rung_AC0`, `rung_AC0_linear` : for `q = 2`, under `HastadBound`, every
   depth-`h` AC⁰ separator has `exp(N^ε) ≤ s`.
6. Trees (VI). `TernaryTree.mulVec_z_self`, `mulVec_z_internal`, `mulVec_z_leaf`,
   `mulVec_z_of_not` : `(M z^σ)_j = −1`, `M z^σ` vanishes on the internal child constraints of
   the chosen variables and outside the tree of `σ`, and equals `(−1)^{d + 1}` on the leaf
   constraints of `σ`; `vec_self` : `a^σ_j = 0`; `vec_sub_mem` : `a^σ − e_j ∈ C`;
   `vec_ne_zero_iff` (`q > 1`) : `supp a^σ` is exactly the set of leaf constraints of `σ`;
   `vec_disjoint` : the supports of distinct `σ` are disjoint (`Chosen.eq_of_length` : a chosen
   path of full length determines the bits); `TernaryTree.isProj` : a tree of depth `d + 1` at
   `j` with `e_j ∉ C` gives `(Proj_N)` with `N = 3 · 2^d`. `rung_AC0p_tree_linear`,
   `rung_AC0p_tree`, `rung_AC0_tree_linear` : the rungs on such hosts, with `N = 3 · 2^d`.

Comparison with the paper
- `(Proj_N)` is stated without the condition `j ∉ supp (a σ)`: the linear core uses only
  `e_j ∉ C` and `a σ ∈ e_j + C`, and the literal projection only the disjointness (a port
  `(j, g)` is then constant or decided by one bit, like any other port). The trees satisfy the
  condition anyway (`vec_self`).
- The linear core holds in every `ZMod q`-module and for every additive subgroup `C`, with any
  `c ∈ C` added.
- The transfer to `G` does not use the injectivity of `ι`: neither `ι(C) ⊆ Im F_H` nor the
  counting under `(Rig)` needs it (it only matters for `(Rig)` to be satisfiable).
- The counting is the first-moment argument: for `x` of class `b ≠ 0`, the map
  `w ↦ ∑_{σ : x σ} (a σ − e_j) + M w` hits every `c ∈ C` exactly `|ker M|` times, the
  `2^N` strings give fewer than `|ker M| · |C| = q^n` bad pairs `(x, w)`, so some `w` is good
  for every `x`. It is proved for any homomorphism of finite groups.
- The projection does more than `ModProjects` asks: every string with `≢ 0 (mod q)` ones (not
  only `≡ 1`) is sent outside `Im F_H`.
- The tree is abstract. A tree variable may have any number `|κ|` of child constraints (`3` on
  the paper's hosts); `N = 3 · 2^d` does not depend on it. The hypothesis that the constraints of
  a tree variable are exactly its parent constraint and its child constraints is used to locate
  the support of `M z^σ`; injective scopes are needed only for the tree constraints.
- The bound is that of `CircuitRungs.rung_AC0p_of_proj`, `exp(N^ε) ≤ (q − 1) s + 1`, obtained
  through the promise reduction at depth `h + 1`.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
The circuit lower bounds enter only as the hypotheses `SmolenskyBound` and `HastadBound`, and the
properties of the host as hypotheses: `(Proj_N)` (or the tree and `e_j ∉ C`) and `(Rig)`. Their
verification on random hosts is not formalised.
-/

namespace ImageRung

open Finset Matrix HostMap SliceDegree ACCircuit CircuitTransfer CircuitRungs

/-! ## (I) One-hot encoding of `G^m` and the image pair -/

section OneHot

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]

/-- The one-hot encoding of `y : G^m`: the set of ports `(j, y j)`. -/
def oneHot (y : Fin m → G) : Finset (Fin m × G) := univ.filter fun p => y p.1 = p.2

@[simp] theorem mem_oneHot {y : Fin m → G} {p : Fin m × G} : p ∈ oneHot y ↔ y p.1 = p.2 := by
  simp [oneHot]

theorem oneHot_injective : Function.Injective (oneHot : (Fin m → G) → Finset (Fin m × G)) :=
  fun y y' h => funext fun i => by
    have := Finset.ext_iff.1 h (i, y i)
    simp only [mem_oneHot, true_iff] at this
    exact this.symm

theorem bitsOf_stateOf {α : Type} [Fintype α] [DecidableEq α] (x : α → Bool) :
    bitsOf (stateOf x) = x := by
  funext p
  simp [bitsOf, stateOf]

variable {n : ℕ} [Group G]

/-- The one-hot encodings of the points of `Im F_H`. -/
def imgA (W : Fin m → Fin 3 → Fin n) : Set (Finset (Fin m × G)) :=
  oneHot '' Set.range (hostMap W)

/-- The one-hot encodings of the points of `G^m` outside `Im F_H`. -/
def imgB (W : Fin m → Fin 3 → Fin n) : Set (Finset (Fin m × G)) :=
  oneHot '' (Set.range (hostMap W))ᶜ

theorem oneHot_mem_imgA {W : Fin m → Fin 3 → Fin n} {y : Fin m → G} :
    oneHot y ∈ imgA W ↔ y ∈ Set.range (hostMap W) :=
  oneHot_injective.mem_set_image

theorem oneHot_mem_imgB {W : Fin m → Fin 3 → Fin n} {y : Fin m → G} :
    oneHot y ∈ imgB W ↔ y ∉ Set.range (hostMap W) :=
  oneHot_injective.mem_set_image

/-- **Separating the image pair is deciding `Im F_H` on one-hot inputs.** -/
theorem separatesStates_iff {W : Fin m → Fin 3 → Fin n} {f : (Fin m × G → Bool) → Bool} :
    SeparatesStates (imgA W) (imgB W) f ↔
      ∀ y : Fin m → G, (f (bitsOf (oneHot y)) = true ↔ y ∈ Set.range (hostMap W)) := by
  constructor
  · intro hf y
    by_cases hy : y ∈ Set.range (hostMap W)
    · exact iff_of_true (hf.1 _ (by rw [stateOf_bitsOf]; exact oneHot_mem_imgA.2 hy)) hy
    · refine iff_of_false ?_ hy
      rw [hf.2 _ (by rw [stateOf_bitsOf]; exact oneHot_mem_imgB.2 hy)]
      exact Bool.false_ne_true
  · intro hf
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := hx
      rw [← bitsOf_stateOf x, ← hxy]
      exact (hf y).2 hy
    · obtain ⟨y, hy, hxy⟩ := hx
      rw [← bitsOf_stateOf x, ← hxy]
      exact Bool.eq_false_iff.2 fun h => hy ((hf y).1 h)

end OneHot

/-! ## (II) The linear core -/

section Linear

variable {q : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod q) V] {N : ℕ}

/-- `v(x) = ∑_{σ : x σ} a σ`, the sum of the vectors selected by the bit string `x`. -/
def selSum (a : Fin N → V) (x : Fin N → Bool) : V := ∑ σ, if x σ then a σ else 0

theorem selSum_eq (a : Fin N → V) (e : V) (x : Fin N → Bool) :
    selSum a x = ones x • e + selSum (fun σ => a σ - e) x := by
  have h1 : ones x • e = ∑ σ, if x σ then e else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const]
    rfl
  rw [h1, selSum, selSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> abel

theorem selSum_mem {C : AddSubgroup V} {a : Fin N → V} (ha : ∀ σ, a σ ∈ C) (x : Fin N → Bool) :
    selSum a x ∈ C :=
  AddSubgroup.sum_mem _ fun σ _ => by
    split_ifs
    exacts [ha σ, C.zero_mem]

variable [Fact q.Prime]

/-- Every additive subgroup of a `ZMod q`-module is closed under scalars. -/
theorem zmod_smul_mem {C : AddSubgroup V} (r : ZMod q) {c : V} (hc : c ∈ C) : r • c ∈ C := by
  rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul]
  exact C.nsmul_mem hc _

/-- If `e ∉ C`, then `k • e ∈ C` iff `q ∣ k` (`q` prime). -/
theorem nsmul_mem_iff {C : AddSubgroup V} {e : V} (he : e ∉ C) (k : ℕ) : k • e ∈ C ↔ q ∣ k := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod q), ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro hk
    by_contra h0
    refine he ?_
    have := zmod_smul_mem ((k : ZMod q)⁻¹) hk
    rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this
  · intro hk
    rw [hk, zero_smul]
    exact C.zero_mem

/-- **The linear core** (II). If `e ∉ C` and every `a σ ∈ e + C`, then for every `c ∈ C`,
`v(x) + c ∈ C` iff `q` divides the number of ones of `x`. -/
theorem selSum_add_mem_iff {C : AddSubgroup V} {e : V} (he : e ∉ C) {a : Fin N → V}
    (ha : ∀ σ, a σ - e ∈ C) (x : Fin N → Bool) {c : V} (hc : c ∈ C) :
    selSum a x + c ∈ C ↔ q ∣ ones x := by
  rw [selSum_eq a e, add_assoc, AddSubgroup.add_mem_cancel_right C
    (C.add_mem (selSum_mem ha x) hc)]
  exact nsmul_mem_iff he _

end Linear

/-! ## The projection hypothesis `(Proj_N)` -/

section Proj

variable {n m q N : ℕ}

/-- **The hypothesis `(Proj_N)` at the constraint `j`**: `e_j ∉ C = code q W`, every `a σ` lies in
`e_j + C`, and the supports of the `a σ` are pairwise disjoint. -/
structure IsProj (q : ℕ) (W : Fin m → Fin 3 → Fin n) (j : Fin m) (a : Fin N → Fin m → ZMod q) :
    Prop where
  /-- `e_j ∉ C`. -/
  single_not_mem : (Pi.single j 1 : Fin m → ZMod q) ∉ code q W
  /-- `a σ ∈ e_j + C`. -/
  sub_mem : ∀ σ, a σ - Pi.single j 1 ∈ code q W
  /-- The supports are pairwise disjoint. -/
  disjoint : Pairwise fun σ τ => Disjoint (supp (a σ)) (supp (a τ))

/-- **The linear core at a host** (II). Under `(Proj_N)`, for every `c ∈ C`,
`v(x) + c ∈ C` iff `q` divides the number of ones of `x`. -/
theorem IsProj.selSum_add_mem_iff [Fact q.Prime] {W : Fin m → Fin 3 → Fin n} {j : Fin m}
    {a : Fin N → Fin m → ZMod q} (hP : IsProj q W j a) (x : Fin N → Bool)
    {c : Fin m → ZMod q} (hc : c ∈ code q W) : selSum a x + c ∈ code q W ↔ q ∣ ones x :=
  ImageRung.selSum_add_mem_iff hP.single_not_mem hP.sub_mem x hc

end Proj

/-! ## (III) Transfer to `G` -/

section Transfer

variable {n m q N : ℕ} {G : Type} [Group G]

/-- `ι ∘ c`, coordinatewise, for `c : (ZMod q)^m`. -/
def lift (ι : Multiplicative (ZMod q) →* G) (c : Fin m → ZMod q) : Fin m → G :=
  fun i => ι (Multiplicative.ofAdd (c i))

/-- `ι(C) ⊆ Im F_H`. -/
theorem lift_mem_range (ι : Multiplicative (ZMod q) →* G) {W : Fin m → Fin 3 → Fin n}
    {c : Fin m → ZMod q} (hc : c ∈ code q W) : lift ι c ∈ Set.range (hostMap W) := by
  obtain ⟨z, rfl⟩ := mem_code.1 hc
  exact ⟨_, hostMap_comp_hom ι W z⟩

/-- Over `G = Multiplicative (ZMod q)` with `ι = id`, `c ∈ Im F_H` iff `c ∈ C`. -/
theorem lift_id_mem_range_iff {W : Fin m → Fin 3 → Fin n} {c : Fin m → ZMod q} :
    lift (MonoidHom.id (Multiplicative (ZMod q))) c ∈ Set.range (hostMap W) ↔ c ∈ code q W := by
  refine ⟨fun ⟨z, hz⟩ => mem_code.2 ⟨fun v => Multiplicative.toAdd (z v), ?_⟩,
    lift_mem_range _⟩
  have h := hostMap_comp_hom (MonoidHom.id _) W (fun v => Multiplicative.toAdd (z v))
  simp only [ofAdd_toAdd, MonoidHom.id_apply] at h
  rw [hz] at h
  funext i
  have := congrFun h i
  simpa [lift] using this.symm

/-- The point `y(x) = ι ∘ (v(x) + M w)` of `G^m`. -/
def point (ι : Multiplicative (ZMod q) →* G) (W : Fin m → Fin 3 → Fin n)
    (a : Fin N → Fin m → ZMod q) (w : Fin n → ZMod q) (x : Fin N → Bool) : Fin m → G :=
  lift ι (selSum a x + incR (ZMod q) W *ᵥ w)

/-- If `q` divides the number of ones of `x`, then `y(x) ∈ Im F_H`, for every `w`. -/
theorem point_mem_range [Fact q.Prime] (ι : Multiplicative (ZMod q) →* G)
    {W : Fin m → Fin 3 → Fin n} {j : Fin m} {a : Fin N → Fin m → ZMod q} (hP : IsProj q W j a)
    (w : Fin n → ZMod q) {x : Fin N → Bool} (hx : q ∣ ones x) :
    point ι W a w x ∈ Set.range (hostMap W) :=
  lift_mem_range ι ((hP.selSum_add_mem_iff x (mem_code.2 ⟨w, rfl⟩)).2 hx)

/-- **The rigidity hypothesis `(Rig)`**: for every `b ≠ 0` in `ZMod q`, fewer than a fraction
`2^{−N}` of the points `c ∈ C` have `ι ∘ (b e_j + c) ∈ Im F_H`. -/
def Rigid (ι : Multiplicative (ZMod q) →* G) (W : Fin m → Fin 3 → Fin n) (j : Fin m) (N : ℕ) :
    Prop :=
  ∀ b : ZMod q, b ≠ 0 →
    2 ^ N * {c | c ∈ code q W ∧ lift ι (b • Pi.single j 1 + c) ∈ Set.range (hostMap W)}.ncard <
      (code q W : Set (Fin m → ZMod q)).ncard

end Transfer

/-! ## The counting lemma -/

section Counting

variable {A B : Type*} [AddGroup A] [Fintype A] [AddGroup B] [DecidableEq B]

/-- Every point of `Im φ` has `|ker φ|` preimages:
`|{w | P (φ w)}| = |ker φ| · |{c ∈ Im φ | P c}|`. -/
theorem card_filter_comp_hom (φ : A →+ B) (P : B → Prop) [DecidablePred P] :
    (univ.filter fun w => P (φ w)).card =
      (univ.filter fun w => φ w = 0).card * ((univ.image φ).filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := φ) (t := (univ.image φ).filter P) fun w hw =>
    mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.1 hw).2⟩]
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hc, hPc⟩ := mem_filter.1 hc
  obtain ⟨w₀, -, rfl⟩ := mem_image.1 hc
  rw [← AddMonoidHom.card_fiber_eq_of_mem_range φ ⟨w₀, rfl⟩ ⟨0, map_zero φ⟩, filter_filter]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  rwa [h]

/-- **The counting lemma.** Let `φ : A → B` be a homomorphism of finite groups, `u : ξ → B` and
`P x` a property of points of `B` for every `x` of a finite set `ξ`. If, for every `x`, fewer than
a fraction `1/|ξ|` of the points `c ∈ Im φ` have `P x (u x + c)`, then some `w ∈ A` has
`¬ P x (u x + φ w)` for every `x`. -/
theorem exists_forall_not_of_card (φ : A →+ B) {ξ : Type*} [Fintype ξ] (u : ξ → B)
    (P : ξ → B → Prop) [∀ x, DecidablePred (P x)]
    (h : ∀ x, Fintype.card ξ * ((univ.image φ).filter fun c => P x (u x + c)).card <
      (univ.image φ).card) :
    ∃ w, ∀ x, ¬ P x (u x + φ w) := by
  classical
  by_contra H
  push Not at H
  set K := (univ.filter fun w => φ w = 0).card
  set R := fun x => ((univ.image φ).filter fun c => P x (u x + c)).card
  have hA : Fintype.card A = K * (univ.image φ).card := by
    simpa using card_filter_comp_hom φ (fun _ => True)
  have hK : 0 < K := card_pos.2 ⟨0, by simp⟩
  have hsum : Fintype.card A ≤ K * ∑ x, R x := by
    rw [Finset.mul_sum]
    calc Fintype.card A = (univ : Finset A).card := rfl
      _ ≤ (univ.biUnion fun x => univ.filter fun w => P x (u x + φ w)).card :=
        card_le_card fun w _ => by
          obtain ⟨x, hx⟩ := H w
          exact mem_biUnion.2 ⟨x, mem_univ _, mem_filter.2 ⟨mem_univ _, hx⟩⟩
      _ ≤ ∑ x, (univ.filter fun w => P x (u x + φ w)).card := card_biUnion_le
      _ = ∑ x, K * R x := sum_congr rfl fun x _ => card_filter_comp_hom φ (fun c => P x (u x + c))
  have hR : ∑ x, R x < (univ.image φ).card := by
    rcases isEmpty_or_nonempty ξ with hξ | hξ
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact card_pos.2 ⟨φ 0, mem_image_of_mem _ (mem_univ _)⟩
    · have : Fintype.card ξ * ∑ x, R x < Fintype.card ξ * (univ.image φ).card := by
        rw [Finset.mul_sum]
        calc ∑ x, Fintype.card ξ * R x < ∑ _x : ξ, (univ.image φ).card :=
              sum_lt_sum_of_nonempty univ_nonempty fun x _ => h x
          _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
      exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
  have := Nat.mul_lt_mul_of_pos_left hR hK
  omega

end Counting

/-! ## (III) A shift avoiding `Im F_H` -/

section Shift

variable {n m q N : ℕ} {G : Type} [Group G]

theorem mem_image_mulVec_iff [NeZero q] {W : Fin m → Fin 3 → Fin n} {c : Fin m → ZMod q} :
    c ∈ univ.image (incR (ZMod q) W).mulVecLin.toAddMonoidHom ↔ c ∈ code q W := by
  simp [mem_code]

/-- **Existence of a good shift** (III). Under `(Proj_N)` and `(Rig)`, some `w ∈ (ZMod q)^n` has
`y(x) = ι ∘ (v(x) + M w) ∉ Im F_H` for every `x` whose number of ones is not divisible by `q`. -/
theorem exists_point_not_mem [Fact q.Prime] (ι : Multiplicative (ZMod q) →* G)
    {W : Fin m → Fin 3 → Fin n} {j : Fin m} {a : Fin N → Fin m → ZMod q} (hP : IsProj q W j a)
    (hR : Rigid ι W j N) :
    ∃ w : Fin n → ZMod q, ∀ x, ¬ q ∣ ones x → point ι W a w x ∉ Set.range (hostMap W) := by
  classical
  set φ : (Fin n → ZMod q) →+ (Fin m → ZMod q) := (incR (ZMod q) W).mulVecLin.toAddMonoidHom
  have himg : ((univ.image φ : Finset _) : Set (Fin m → ZMod q)) = code q W := by
    ext c
    exact mem_image_mulVec_iff
  have hmem : ∀ c, c ∈ univ.image φ ↔ c ∈ code q W := fun c => mem_image_mulVec_iff
  have hC : 0 < (code q W : Set (Fin m → ZMod q)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨0, (code q W).zero_mem⟩
  obtain ⟨w, hw⟩ := exists_forall_not_of_card φ (fun x => selSum a x)
    (fun x c => ¬ q ∣ ones x ∧ lift ι c ∈ Set.range (hostMap W)) fun x => by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Set.ncard_coe_finset,
        ← Set.ncard_coe_finset (univ.image φ), himg]
      by_cases hx : q ∣ ones x
      · simpa [hx] using hC
      set e : Fin m → ZMod q := Pi.single j 1
      set d := selSum (fun σ => a σ - e) x
      have hd : d ∈ code q W := selSum_mem hP.sub_mem x
      have hb : ((ones x : ℕ) : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      have hset : (↑((univ.image φ).filter fun c =>
            ¬ q ∣ ones x ∧ lift ι (selSum a x + c) ∈ Set.range (hostMap W)) :
            Set (Fin m → ZMod q)) = (d + ·) ⁻¹' {c | c ∈ code q W ∧
            lift ι (((ones x : ℕ) : ZMod q) • e + c) ∈ Set.range (hostMap W)} := by
        ext c
        simp only [coe_filter, hmem, Set.mem_ofPred_eq, Set.mem_preimage, hx,
          not_false_eq_true, true_and, AddSubgroup.add_mem_cancel_left _ hd]
        rw [selSum_eq a e, Nat.cast_smul_eq_nsmul, add_assoc]
      rw [hset, Set.ncard_preimage_of_injective_subset_range (add_right_injective d)
        (by simp [Set.range_eq_univ.2 (add_left_surjective d)])]
      exact hR _ hb
  exact ⟨w, fun x hx hy => hw x ⟨hx, hy⟩⟩

end Shift

/-! ## (IV) The literal projection -/

section Projection

variable {n m q N : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- A map from bit strings to states is a literal projection as soon as every port is either
constant or decided by a single bit. -/
theorem isLitProj_of_bit {ι α : Type} {π : (ι → Bool) → Finset α}
    (h : ∀ p, (∃ c : Prop, ∀ x, p ∈ π x ↔ c) ∨ ∃ k, ∃ R : Bool → Prop, ∀ x, p ∈ π x ↔ R (x k)) :
    IsLitProj π := by
  intro p
  rcases h p with ⟨c, hc⟩ | ⟨k, R, hR⟩
  · by_cases hc' : c
    · exact Or.inl fun x => (hc x).2 hc'
    · exact Or.inr (Or.inl fun x h => hc' ((hc x).1 h))
  · by_cases h1 : R true <;> by_cases h0 : R false
    · refine Or.inl fun x => (hR x).2 ?_
      cases x k
      exacts [h0, h1]
    · refine Or.inr (Or.inr ⟨k, Or.inl fun x => ?_⟩)
      rw [hR x]
      cases x k <;> simp [h1, h0]
    · refine Or.inr (Or.inr ⟨k, Or.inr fun x => ?_⟩)
      rw [hR x]
      cases x k <;> simp [h1, h0]
    · refine Or.inr (Or.inl fun x hx => ?_)
      rw [hR x] at hx
      cases hk : x k <;> simp_all

theorem selSum_apply (a : Fin N → Fin m → ZMod q) (x : Fin N → Bool) (i : Fin m) :
    selSum a x i = ∑ σ, if x σ then a σ i else 0 := by
  simp only [selSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> rfl

/-- **The literal projection** (IV). If the supports of the `a σ` are pairwise disjoint, then for
every `w` the map `x ↦ oneHot (y(x))` is a literal projection: a port `(i, g)` with `i` in no
support is constant, and a port with `i ∈ supp (a σ)` is decided by the bit `x σ`. -/
theorem isLitProj_point {a : Fin N → Fin m → ZMod q}
    (hd : Pairwise fun σ τ => Disjoint (supp (a σ)) (supp (a τ)))
    (ι : Multiplicative (ZMod q) →* G) (W : Fin m → Fin 3 → Fin n) (w : Fin n → ZMod q) :
    IsLitProj fun x => oneHot (point ι W a w x) := by
  refine isLitProj_of_bit fun ⟨i, g⟩ => ?_
  by_cases hex : ∃ σ, a σ i ≠ 0
  · obtain ⟨σ, hσ⟩ := hex
    refine Or.inr ⟨σ, fun b => ι (Multiplicative.ofAdd
      ((if b then a σ i else 0) + (incR (ZMod q) W *ᵥ w) i)) = g, fun x => ?_⟩
    rw [mem_oneHot]
    simp only [point, lift, Pi.add_apply, selSum_apply]
    rw [Finset.sum_eq_single σ (fun τ _ hτ => ?_) (by simp)]
    by_contra hne
    have hτ' : a τ i ≠ 0 := fun h => hne (by simp [h])
    exact Finset.disjoint_left.1 (hd hτ) (mem_supp.2 hτ') (mem_supp.2 hσ)
  · push Not at hex
    refine Or.inl ⟨ι (Multiplicative.ofAdd (0 + (incR (ZMod q) W *ᵥ w) i)) = g, fun x => ?_⟩
    rw [mem_oneHot]
    simp [point, lift, selSum_apply, hex]

/-- A literal projection `x ↦ oneHot (y x)` sending the strings with `≡ 0 (mod q)` ones into
`Im F_H` and those with `≡ 1 (mod q)` ones outside it is a `MOD_q` projection into the image
pair. -/
theorem modProjects_of {W : Fin m → Fin 3 → Fin n} {y : (Fin N → Bool) → Fin m → G}
    (hlit : IsLitProj fun x => oneHot (y x))
    (hA : ∀ x, ones x % q = 0 → y x ∈ Set.range (hostMap W))
    (hB : ∀ x, ones x % q = 1 → y x ∉ Set.range (hostMap W)) :
    ModProjects (imgA W) (imgB W) q N fun x => oneHot (y x) :=
  ⟨hlit, fun x hx => oneHot_mem_imgA.2 (hA x hx), fun x hx => oneHot_mem_imgB.2 (hB x hx)⟩

/-- **`MOD_q` projects into the image pair** (IV, general `G`). Under `(Proj_N)` and `(Rig)`, for
`q` prime, `MOD_q` on `N` bits projects by literals into `(imgA W, imgB W)`, through
`x ↦ oneHot (ι ∘ (v(x) + M w))` for a suitable `w`. -/
theorem exists_modProjects (hq : q.Prime) {ι : Multiplicative (ZMod q) →* G}
    {W : Fin m → Fin 3 → Fin n} {j : Fin m} {a : Fin N → Fin m → ZMod q} (hP : IsProj q W j a)
    (hR : Rigid ι W j N) :
    ∃ π : (Fin N → Bool) → Finset (Fin m × G), ModProjects (imgA W) (imgB W) q N π := by
  have := Fact.mk hq
  obtain ⟨w, hw⟩ := exists_point_not_mem ι hP hR
  refine ⟨_, modProjects_of (isLitProj_point hP.disjoint ι W w)
    (fun x hx => point_mem_range ι hP w (Nat.dvd_of_mod_eq_zero hx))
    (fun x hx => hw x fun hdvd => ?_)⟩
  have := Nat.mod_eq_zero_of_dvd hdvd
  omega

/-- **`MOD_q` projects into the linear image pair** (IV, `G = Multiplicative (ZMod q)`,
`ι = id`). Under `(Proj_N)` alone, `x ↦ oneHot (v(x))` is a `MOD_q` projection into
`(imgA W, imgB W)`. -/
theorem modProjects_linear [Fact q.Prime] {W : Fin m → Fin 3 → Fin n} {j : Fin m}
    {a : Fin N → Fin m → ZMod q} (hP : IsProj q W j a) :
    ModProjects (imgA W) (imgB W) q N
      fun x => oneHot (lift (MonoidHom.id (Multiplicative (ZMod q))) (selSum a x)) := by
  have he : ∀ x, lift (MonoidHom.id (Multiplicative (ZMod q))) (selSum a x) =
      point (MonoidHom.id _) W a 0 x := fun x => by
    simp [point]
  have hmem : ∀ x, lift (MonoidHom.id (Multiplicative (ZMod q))) (selSum a x) ∈
      Set.range (hostMap W) ↔ q ∣ ones x := fun x => by
    rw [lift_id_mem_range_iff, ← hP.selSum_add_mem_iff x (code q W).zero_mem, add_zero]
  refine modProjects_of ?_ (fun x hx => (hmem x).2 (Nat.dvd_of_mod_eq_zero hx))
    (fun x hx hy => ?_)
  · simp only [he]
    exact isLitProj_point hP.disjoint _ W 0
  · have := Nat.mod_eq_zero_of_dvd ((hmem x).1 hy)
    have := (Fact.out : q.Prime).two_le
    omega

end Projection

/-! ## (V) The rungs -/

section Rung

/-- **Rung AC⁰[p] for `Im F_H`** (V, general `G`). Under `SmolenskyBound`, for
primes `p ≠ q` and every depth `h` there are `ε > 0` and `t₀` such that, for every finite group
`G`, every homomorphism `ι : ZMod q → G` and every host `W` with a constraint `j` satisfying
`(Proj_N)` and `(Rig)` with `N ≥ t₀`, every depth-`h` AC⁰[p] program separating the one-hot
encodings of `Im F_H` from those of its complement has `s` entries with
`exp(N^ε) ≤ (q − 1) s + 1`. -/
theorem rung_AC0p (hS : SmolenskyBound) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G]
      (ι : Multiplicative (ZMod q) →* G) {n m N : ℕ} (W : Fin m → Fin 3 → Fin n) (j : Fin m)
      (a : Fin N → Fin m → ZMod q), t₀ ≤ N → IsProj q W j a → Rigid ι W j N →
      ∀ (f : (Fin m × G → Bool) → Bool) (s : ℕ), SeparatesStates (imgA W) (imgB W) f →
        HasAC {p} f s h → Real.exp ((N : ℝ) ^ ε) ≤ ((q - 1) * s + 1 : ℕ) := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0p_of_proj hS hp hq hpq h
  refine ⟨ε, hε, t₀, fun ι n m N W j a hN hP hR f s hf hs => ?_⟩
  obtain ⟨π, hπ⟩ := exists_modProjects hq hP hR
  exact H _ _ N π hN hπ f s hf hs

/-- **Rung AC⁰[p] for `Im F_H`, linear case** (V, `G = Multiplicative (ZMod q)`). Under
`SmolenskyBound`, for primes `p ≠ q` and every depth `h` there are `ε > 0` and `t₀` such
that, for every host `W` with a constraint `j` satisfying `(Proj_N)` with `N ≥ t₀`, every
depth-`h` AC⁰[p] program separating the one-hot encodings of `Im F_H ⊆ (ZMod q)^m` from those of
its complement has `s` entries with `exp(N^ε) ≤ (q − 1) s + 1`. -/
theorem rung_AC0p_linear (hS : SmolenskyBound) {p q : ℕ} [Fact q.Prime] (hp : p.Prime)
    (hpq : p ≠ q) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {n m N : ℕ} (W : Fin m → Fin 3 → Fin n) (j : Fin m)
      (a : Fin N → Fin m → ZMod q), t₀ ≤ N → IsProj q W j a →
      ∀ (f : (Fin m × Multiplicative (ZMod q) → Bool) → Bool) (s : ℕ),
        SeparatesStates (imgA W) (imgB W) f → HasAC {p} f s h →
          Real.exp ((N : ℝ) ^ ε) ≤ ((q - 1) * s + 1 : ℕ) := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0p_of_proj hS hp Fact.out hpq h
  exact ⟨ε, hε, t₀, fun W j a hN hP f s hf hs => H _ _ _ _ hN (modProjects_linear hP) f s hf hs⟩

/-- **Rung AC⁰ for `Im F_H`** (V, `q = 2`, general `G`). Under `HastadBound`, for every depth
`h` there are `ε > 0` and `t₀` such that, for every finite group `G`, every homomorphism
`ι : ZMod 2 → G` and every host `W` with a constraint `j` satisfying `(Proj_N)` and `(Rig)` over
`ZMod 2` with `N ≥ t₀`, every depth-`h` AC⁰ program separating the one-hot encodings of
`Im F_H` from those of its complement has at least `exp(N^ε)` entries. -/
theorem rung_AC0 (hH : HastadBound) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G]
      (ι : Multiplicative (ZMod 2) →* G) {n m N : ℕ} (W : Fin m → Fin 3 → Fin n) (j : Fin m)
      (a : Fin N → Fin m → ZMod 2), t₀ ≤ N → IsProj 2 W j a → Rigid ι W j N →
      ∀ (f : (Fin m × G → Bool) → Bool) (s : ℕ), SeparatesStates (imgA W) (imgB W) f →
        HasAC ∅ f s h → Real.exp ((N : ℝ) ^ ε) ≤ s := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0_of_proj hH h
  refine ⟨ε, hε, t₀, fun ι n m N W j a hN hP hR f s hf hs => ?_⟩
  obtain ⟨π, hπ⟩ := exists_modProjects Nat.prime_two hP hR
  exact H _ _ N π hN hπ f s hf hs

/-- **Rung AC⁰ for `Im F_H`, linear case** (V, `G = Multiplicative (ZMod 2)`). Under
`HastadBound`, for every depth `h` there are `ε > 0` and `t₀` such that, for every host `W` with a
constraint `j` satisfying `(Proj_N)` over `ZMod 2` with `N ≥ t₀`, every depth-`h` AC⁰ program
separating the one-hot encodings of `Im F_H` from those of its complement has at least
`exp(N^ε)` entries. -/
theorem rung_AC0_linear (hH : HastadBound) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {n m N : ℕ} (W : Fin m → Fin 3 → Fin n) (j : Fin m)
      (a : Fin N → Fin m → ZMod 2), t₀ ≤ N → IsProj 2 W j a →
      ∀ (f : (Fin m × Multiplicative (ZMod 2) → Bool) → Bool) (s : ℕ),
        SeparatesStates (imgA W) (imgB W) f → HasAC ∅ f s h → Real.exp ((N : ℝ) ^ ε) ≤ s := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0_of_proj hH h
  exact ⟨ε, hε, t₀, fun W j a hN hP f s hf hs => H _ _ _ _ hN (modProjects_linear hP) f s hf hs⟩

end Rung

/-! ## (VI) Ternary trees -/

section Chosen

variable {κ : Type*} {d : ℕ}

/-- The paths chosen by the bits `b : Fin d → Bool`. A path from a root is a list of steps
`(k, c)`, newest first: from the current variable, go to its `k`-th child constraint and then to
its child variable `c`. A path is chosen if every step taken at level `ρ` (from a path of length
`ρ`) has `c = b ρ`; chosen paths have length at most `d`. -/
inductive Chosen (b : Fin d → Bool) : List (κ × Bool) → Prop
  /-- The empty path is chosen. -/
  | nil : Chosen b []
  /-- A chosen path of length `ρ < d` extends to the child `b ρ` of each child constraint. -/
  | cons {p : List (κ × Bool)} (k : κ) (hp : p.length < d) :
      Chosen b p → Chosen b ((k, b ⟨p.length, hp⟩) :: p)

theorem Chosen.length_le {b : Fin d → Bool} {p : List (κ × Bool)} (h : Chosen b p) :
    p.length ≤ d := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons k hp _ _ => exact hp

theorem chosen_cons_iff {b : Fin d → Bool} {k : κ} {c : Bool} {p : List (κ × Bool)} :
    Chosen b ((k, c) :: p) ↔ Chosen b p ∧ ∃ hp : p.length < d, c = b ⟨p.length, hp⟩ := by
  constructor
  · intro h
    cases h with
    | cons _ hp h => exact ⟨h, hp, rfl⟩
  · rintro ⟨h, hp, rfl⟩
    exact h.cons k hp

theorem Chosen.bits_eq {b b' : Fin d → Bool} {p : List (κ × Bool)} (h : Chosen b p)
    (h' : Chosen b' p) (ρ : Fin d) (hρ : ρ.val < p.length) : b ρ = b' ρ := by
  induction h with
  | nil => exact absurd hρ (Nat.not_lt_zero _)
  | cons k hp hc ih =>
    obtain ⟨hc', hp', he⟩ := chosen_cons_iff.1 h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hρ) with hlt | heq
    · exact ih hc' hlt
    · have : ρ = ⟨_, hp⟩ := Fin.ext heq
      subst this
      exact he

/-- A chosen path of full length `d` determines the bits. -/
theorem Chosen.eq_of_length {b b' : Fin d → Bool} {p : List (κ × Bool)} (h : Chosen b p)
    (h' : Chosen b' p) (hl : p.length = d) : b = b' :=
  funext fun ρ => h.bits_eq h' ρ (hl ▸ ρ.2)

end Chosen

section Tree

variable {n m : ℕ}

/-- `(M t)_c = ∑_r t_{W(c,r)}`. -/
theorem incR_mulVec_eq_sum {R : Type*} [Semiring R] (W : Fin m → Fin 3 → Fin n) (t : Fin n → R)
    (c : Fin m) : (incR R W *ᵥ t) c = ∑ r, t (W c r) := by
  rw [incR_mulVec, Fin.sum_univ_three]

/-- **A ternary tree of depth `d + 1` at the constraint `j`.** The roots are the three variables
`var i [] = W j i` of `j`. The tree variable `var i p` (at level `|p| + 1`, `|p| ≤ d`) has the
child constraints `con i p k`, `k : κ`, each containing it; for `|p| < d` the constraint
`con i p k` also contains the two child variables `var i ((k, c) :: p)`, `c : Bool`; the child
constraints of the level-`(d + 1)` variables are the leaf constraints. The constraints of a tree
variable are exactly its parent constraint (`j` for a root, `con i p' k` for `var i ((k, c) :: p')`)
and its child constraints. Tree variables and tree constraints are pairwise distinct, tree
constraints differ from `j` and have injective scopes. -/
structure TernaryTree (W : Fin m → Fin 3 → Fin n) (j : Fin m) (κ : Type*) (d : ℕ) where
  /-- The tree variable at the end of the path `p` from the root `i`. -/
  var : Fin 3 → List (κ × Bool) → Fin n
  /-- The child constraint `k` of the tree variable `var i p`. -/
  con : Fin 3 → List (κ × Bool) → κ → Fin m
  /-- The roots are the three variables of `j`. -/
  var_nil : ∀ i, var i [] = W j i
  /-- Tree constraints have injective scopes. -/
  inj : ∀ i p k, p.length ≤ d → Function.Injective (W (con i p k))
  /-- A child constraint contains its parent variable. -/
  mem_con : ∀ i p k, p.length ≤ d → ∃ r, W (con i p k) r = var i p
  /-- An internal child constraint contains the two child variables. -/
  mem_child : ∀ i p k c, p.length < d → ∃ r, W (con i p k) r = var i ((k, c) :: p)
  /-- The constraints of a tree variable are its parent constraint and its child constraints. -/
  only : ∀ i p, p.length ≤ d → ∀ c r, W c r = var i p →
    (p = [] ∧ c = j) ∨ (∃ k b p', p = (k, b) :: p' ∧ c = con i p' k) ∨ ∃ k, c = con i p k
  /-- Tree variables are pairwise distinct. -/
  var_inj : ∀ i p i' p', p.length ≤ d → p'.length ≤ d → var i p = var i' p' → i = i' ∧ p = p'
  /-- Tree constraints are pairwise distinct (leaf constraints included). -/
  con_inj : ∀ i p k i' p' k', p.length ≤ d → p'.length ≤ d → con i p k = con i' p' k' →
    i = i' ∧ p = p' ∧ k = k'
  /-- Tree constraints differ from `j`. -/
  con_ne : ∀ i p k, p.length ≤ d → con i p k ≠ j

namespace TernaryTree

variable {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*} {d : ℕ} (T : TernaryTree W j κ d)
  {q : ℕ}

open Classical in
/-- `z^σ` for `σ = (i, b)`: the value `(−1)^{|p| + 1}` at the tree variable `var i p` of every
path `p` chosen by `b`, and `0` elsewhere. -/
noncomputable def z (q : ℕ) (σ : Fin 3 × (Fin d → Bool)) (v : Fin n) : ZMod q :=
  if h : ∃ p, Chosen σ.2 p ∧ T.var σ.1 p = v then (-1) ^ (h.choose.length + 1) else 0

/-- `a^σ = e_j + M z^σ`. -/
noncomputable def vec (q : ℕ) (σ : Fin 3 × (Fin d → Bool)) : Fin m → ZMod q :=
  Pi.single j 1 + incR (ZMod q) W *ᵥ T.z q σ

theorem z_var {σ : Fin 3 × (Fin d → Bool)} {p : List (κ × Bool)} (hp : Chosen σ.2 p) :
    T.z q σ (T.var σ.1 p) = (-1) ^ (p.length + 1) := by
  have h : ∃ p', Chosen σ.2 p' ∧ T.var σ.1 p' = T.var σ.1 p := ⟨p, hp, rfl⟩
  rw [z, dite_eq_left h]
  obtain ⟨hc, hv⟩ := h.choose_spec
  rw [(T.var_inj _ _ _ _ hc.length_le hp.length_le hv).2]

theorem z_eq_zero {σ : Fin 3 × (Fin d → Bool)} {v : Fin n}
    (hv : ∀ p, Chosen σ.2 p → T.var σ.1 p ≠ v) : T.z q σ v = 0 := by
  rw [z, dite_eq_right]
  rintro ⟨p, hp, h⟩
  exact hv p hp h

/-- `(M z^σ)_j = −1`. -/
theorem mulVec_z_self (σ : Fin 3 × (Fin d → Bool)) : (incR (ZMod q) W *ᵥ T.z q σ) j = -1 := by
  rw [incR_mulVec_eq_sum, Finset.sum_eq_single σ.1]
  · rw [← T.var_nil, T.z_var .nil]
    simp
  · intro r _ hr
    rw [← T.var_nil]
    exact T.z_eq_zero fun p hp h =>
      hr (T.var_inj _ _ _ _ hp.length_le (Nat.zero_le _) h).1.symm
  · simp

/-- `(M z^σ)_c = 0` at every constraint `c ≠ j` that is not a child constraint of a chosen
variable. -/
theorem mulVec_z_of_not (σ : Fin 3 × (Fin d → Bool)) {c : Fin m} (hcj : c ≠ j)
    (hc : ∀ p k, Chosen σ.2 p → c ≠ T.con σ.1 p k) : (incR (ZMod q) W *ᵥ T.z q σ) c = 0 := by
  rw [incR_mulVec_eq_sum]
  refine Finset.sum_eq_zero fun r _ => T.z_eq_zero fun p hp h => ?_
  rcases T.only σ.1 p hp.length_le c r h.symm with ⟨-, h1⟩ | ⟨k, b, p', rfl, h2⟩ | ⟨k, h3⟩
  · exact hcj h1
  · exact hc p' k (chosen_cons_iff.1 hp).1 h2
  · exact hc p k hp h3

/-- `(M z^σ)_c = 0` at an internal child constraint `c` of a chosen variable: `c` holds the
chosen variable and its chosen child, with opposite signs, and an unchosen variable. -/
theorem mulVec_z_internal (σ : Fin 3 × (Fin d → Bool)) {p : List (κ × Bool)}
    (hp : Chosen σ.2 p) (hd : p.length < d) (k : κ) :
    (incR (ZMod q) W *ᵥ T.z q σ) (T.con σ.1 p k) = 0 := by
  obtain ⟨r₁, h₁⟩ := T.mem_con σ.1 p k hp.length_le
  obtain ⟨r₂, h₂⟩ := T.mem_child σ.1 p k (σ.2 ⟨p.length, hd⟩) hd
  have hp' : Chosen σ.2 ((k, σ.2 ⟨p.length, hd⟩) :: p) := hp.cons k hd
  have h12 : r₁ ≠ r₂ := by
    intro h
    rw [h, h₂] at h₁
    have := congrArg List.length (T.var_inj _ _ _ _ hp'.length_le hp.length_le h₁).2
    simp at this
  rw [incR_mulVec_eq_sum, Finset.sum_eq_add r₁ r₂ h12 ?_ (by simp) (by simp), h₁, h₂,
    T.z_var hp, T.z_var hp', List.length_cons, pow_succ _ (p.length + 1)]
  · ring
  · intro r _ ⟨hr1, hr2⟩
    refine T.z_eq_zero fun p' hp'' h => ?_
    rcases T.only σ.1 p' hp''.length_le _ r h.symm with ⟨-, h1⟩ | ⟨k', b', p'', rfl, h2⟩ |
      ⟨k', h3⟩
    · exact T.con_ne _ _ _ hp.length_le h1
    · obtain ⟨hc, hp₀, hb⟩ := chosen_cons_iff.1 hp''
      obtain ⟨-, rfl, rfl⟩ := T.con_inj _ _ _ _ _ _ hp.length_le hc.length_le h2
      subst hb
      exact hr2 (T.inj _ _ _ hp.length_le (h.symm.trans h₂.symm))
    · obtain ⟨-, rfl, -⟩ := T.con_inj _ _ _ _ _ _ hp.length_le hp''.length_le h3
      exact hr1 (T.inj _ _ _ hp.length_le (h.symm.trans h₁.symm))

/-- `(M z^σ)_c = (−1)^{d + 1}` at a leaf constraint `c` of a chosen variable of level `d + 1`. -/
theorem mulVec_z_leaf (σ : Fin 3 × (Fin d → Bool)) {p : List (κ × Bool)} (hp : Chosen σ.2 p)
    (hd : p.length = d) (k : κ) :
    (incR (ZMod q) W *ᵥ T.z q σ) (T.con σ.1 p k) = (-1) ^ (d + 1) := by
  obtain ⟨r₁, h₁⟩ := T.mem_con σ.1 p k hp.length_le
  rw [incR_mulVec_eq_sum, Finset.sum_eq_single r₁ ?_ (by simp), h₁, T.z_var hp, hd]
  intro r _ hr
  refine T.z_eq_zero fun p' hp' h => ?_
  rcases T.only σ.1 p' hp'.length_le _ r h.symm with ⟨-, h1⟩ | ⟨k', b', p'', rfl, h2⟩ | ⟨k', h3⟩
  · exact T.con_ne _ _ _ hp.length_le h1
  · obtain ⟨-, rfl, -⟩ :=
      T.con_inj _ _ _ _ _ _ hp.length_le (chosen_cons_iff.1 hp').1.length_le h2
    have := hp'.length_le
    simp only [List.length_cons] at this
    omega
  · obtain ⟨-, rfl, -⟩ := T.con_inj _ _ _ _ _ _ hp.length_le hp'.length_le h3
    exact hr (T.inj _ _ _ hp.length_le (h.symm.trans h₁.symm))

/-- `j ∉ supp a^σ`. -/
theorem vec_self (σ : Fin 3 × (Fin d → Bool)) : T.vec q σ j = 0 := by
  simp [vec, T.mulVec_z_self]

/-- `a^σ - e_j = M z^σ ∈ C`. -/
theorem vec_sub_mem (σ : Fin 3 × (Fin d → Bool)) : T.vec q σ - Pi.single j 1 ∈ code q W :=
  mem_code.2 ⟨T.z q σ, by simp [vec]⟩

/-- `supp a^σ` lies in the leaf constraints of `σ`. -/
theorem exists_of_vec_ne_zero {σ : Fin 3 × (Fin d → Bool)} {c : Fin m} (h : T.vec q σ c ≠ 0) :
    ∃ p k, Chosen σ.2 p ∧ p.length = d ∧ c = T.con σ.1 p k := by
  by_cases hcj : c = j
  · subst hcj
    exact absurd (T.vec_self σ) h
  have hv : T.vec q σ c = (incR (ZMod q) W *ᵥ T.z q σ) c := by
    simp [vec, hcj]
  by_contra hne
  push Not at hne
  refine h (hv.trans ?_)
  by_cases hex : ∃ p k, Chosen σ.2 p ∧ c = T.con σ.1 p k
  · obtain ⟨p, k, hp, rfl⟩ := hex
    rcases lt_or_eq_of_le hp.length_le with hlt | heq
    · exact T.mulVec_z_internal σ hp hlt k
    · exact absurd rfl (hne p k hp heq)
  · push Not at hex
    exact T.mulVec_z_of_not σ hcj hex

/-- **The support of `a^σ`** (`q > 1`): exactly the leaf constraints of `σ`, the child
constraints of the chosen variables of level `d + 1`. -/
theorem vec_ne_zero_iff [Fact (1 < q)] {σ : Fin 3 × (Fin d → Bool)} {c : Fin m} :
    T.vec q σ c ≠ 0 ↔ ∃ p k, Chosen σ.2 p ∧ p.length = d ∧ c = T.con σ.1 p k := by
  refine ⟨T.exists_of_vec_ne_zero, ?_⟩
  rintro ⟨p, k, hp, hl, rfl⟩
  rw [vec, Pi.add_apply, Pi.single_apply, ite_eq_right (T.con_ne _ _ _ hp.length_le), zero_add,
    T.mulVec_z_leaf σ hp hl]
  exact (isUnit_one.neg.pow _).ne_zero

/-- The supports of the `a^σ` are pairwise disjoint. -/
theorem vec_disjoint : Pairwise fun σ τ : Fin 3 × (Fin d → Bool) =>
    Disjoint (supp (T.vec q σ)) (supp (T.vec q τ)) := by
  intro σ τ hne
  refine Finset.disjoint_left.2 fun c hσ hτ => hne ?_
  obtain ⟨p, k, hp, hl, rfl⟩ := T.exists_of_vec_ne_zero (mem_supp.1 hσ)
  obtain ⟨p', k', hp', -, h⟩ := T.exists_of_vec_ne_zero (mem_supp.1 hτ)
  obtain ⟨h1, rfl, -⟩ := T.con_inj _ _ _ _ _ _ hp.length_le hp'.length_le h
  exact Prod.ext h1 (hp.eq_of_length hp' hl)

/-- The `3 · 2^d` indices `σ = (i, b)`, enumerated. -/
noncomputable def index (d : ℕ) : Fin (3 * 2 ^ d) ≃ Fin 3 × (Fin d → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- **A ternary tree gives `(Proj_N)` with `N = 3 · 2^d`** (VI), as soon as `e_j ∉ C`. -/
theorem isProj (hj : (Pi.single j 1 : Fin m → ZMod q) ∉ code q W) :
    IsProj q W j fun σ => T.vec q (index d σ) :=
  ⟨hj, fun _ => T.vec_sub_mem _, fun _ _ h => T.vec_disjoint ((index d).injective.ne h)⟩

end TernaryTree

end Tree

/-! ## The rungs on tree hosts -/

section TreeRung

/-- **Rung AC⁰[p] on tree hosts, linear case** (V + VI). Under `SmolenskyBound`, for primes
`p ≠ q` and every depth `h` there are `ε > 0` and `t₀` such that, for every host `W` with a tree
of depth `d + 1` at a constraint `j`, `e_j ∉ C` and `3 · 2^d ≥ t₀`, every depth-`h` AC⁰[p]
program separating the one-hot encodings of `Im F_H ⊆ (ZMod q)^m` from those of its complement
has `s` entries with `exp((3 · 2^d)^ε) ≤ (q − 1) s + 1`. -/
theorem rung_AC0p_tree_linear (hS : SmolenskyBound) {p q : ℕ} [Fact q.Prime] (hp : p.Prime)
    (hpq : p ≠ q) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {κ : Type*} {n m d : ℕ} (W : Fin m → Fin 3 → Fin n) (j : Fin m),
      TernaryTree W j κ d → (Pi.single j 1 : Fin m → ZMod q) ∉ code q W → t₀ ≤ 3 * 2 ^ d →
      ∀ (f : (Fin m × Multiplicative (ZMod q) → Bool) → Bool) (s : ℕ),
        SeparatesStates (imgA W) (imgB W) f → HasAC {p} f s h →
          Real.exp (((3 * 2 ^ d : ℕ) : ℝ) ^ ε) ≤ ((q - 1) * s + 1 : ℕ) := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0p_linear hS hp hpq h
  exact ⟨ε, hε, t₀, fun W j T hj hd f s hf hs => H W j _ hd (T.isProj hj) f s hf hs⟩

/-- **Rung AC⁰[p] on tree hosts** (V + VI, general `G`). Under `SmolenskyBound`, for primes
`p ≠ q` and every depth `h` there are `ε > 0` and `t₀` such that, for every finite group `G`,
every `ι : ZMod q → G` and every host `W` with a tree of depth `d + 1` at a constraint `j`,
`e_j ∉ C`, `(Rig)` for `N = 3 · 2^d` and `3 · 2^d ≥ t₀`, every depth-`h` AC⁰[p] program
separating the one-hot encodings of `Im F_H` from those of its complement has `s` entries with
`exp((3 · 2^d)^ε) ≤ (q − 1) s + 1`. -/
theorem rung_AC0p_tree (hS : SmolenskyBound) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G]
      (ι : Multiplicative (ZMod q) →* G) {κ : Type*} {n m d : ℕ} (W : Fin m → Fin 3 → Fin n)
      (j : Fin m), TernaryTree W j κ d → (Pi.single j 1 : Fin m → ZMod q) ∉ code q W →
      Rigid ι W j (3 * 2 ^ d) → t₀ ≤ 3 * 2 ^ d →
      ∀ (f : (Fin m × G → Bool) → Bool) (s : ℕ), SeparatesStates (imgA W) (imgB W) f →
        HasAC {p} f s h → Real.exp (((3 * 2 ^ d : ℕ) : ℝ) ^ ε) ≤ ((q - 1) * s + 1 : ℕ) := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0p hS hp hq hpq h
  exact ⟨ε, hε, t₀, fun ι _ _ _ _ W j T hj hR hd f s hf hs =>
    have := Fact.mk hq
    H ι W j _ hd (T.isProj hj) hR f s hf hs⟩

/-- **Rung AC⁰ on tree hosts, linear case** (V + VI, `q = 2`). Under `HastadBound`, for every
depth `h` there are `ε > 0` and `t₀` such that, for every host `W` with a tree of depth `d + 1`
at a constraint `j`, `e_j ∉ C` over `ZMod 2` and `3 · 2^d ≥ t₀`, every depth-`h` AC⁰ program
separating the one-hot encodings of `Im F_H ⊆ (ZMod 2)^m` from those of its complement has at
least `exp((3 · 2^d)^ε)` entries. -/
theorem rung_AC0_tree_linear (hH : HastadBound) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {κ : Type*} {n m d : ℕ} (W : Fin m → Fin 3 → Fin n) (j : Fin m),
      TernaryTree W j κ d → (Pi.single j 1 : Fin m → ZMod 2) ∉ code 2 W → t₀ ≤ 3 * 2 ^ d →
      ∀ (f : (Fin m × Multiplicative (ZMod 2) → Bool) → Bool) (s : ℕ),
        SeparatesStates (imgA W) (imgB W) f → HasAC ∅ f s h →
          Real.exp (((3 * 2 ^ d : ℕ) : ℝ) ^ ε) ≤ s := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0_linear hH h
  exact ⟨ε, hε, t₀, fun W j T hj hd f s hf hs => H W j _ hd (T.isProj hj) f s hf hs⟩

end TreeRung

end ImageRung

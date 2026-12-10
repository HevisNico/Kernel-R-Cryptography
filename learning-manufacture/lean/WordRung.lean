import InversionRung

/-! # Word programs project into the image of the host map: the word rung for `Im F_H`

Formalises the deterministic core of the projection of word programs into `Im F_H` (§3.3‴ of
`last-gate/HOST-MAP.md`). On a host carrying a ternary tree of depth `d + 1` at a constraint `j`,
a word program `P` over a group `G` of length `≤ 2^{d + 1}` is placed on the subtrees of two roots
by recursive word gadgets, and killers on the subtree of the third root. Every coordinate of the
resulting assignment `y^P(x)` is constant or decided by one bit, and, under rigidity off the region
of the tree and killers for the non-central `g` with `g³ = 1`, `y^P(x) ∈ Im F_H` iff `P(x) = 1`.
So `x ↦ oneHot (y^P(x))` is a literal projection of the word problem into the image pair; with
`P = a^{x_1} ⋯ a^{x_N}`, `a` of order `q`, it is a `MOD_q` projection, and the AC⁰[p] and AC⁰ rungs
for membership in `Im F_H` follow through `CircuitRungs.rung_AC0p_of_proj` and `rung_AC0_of_proj`,
with the tree, rigidity off its region and killers in place of the hypotheses `(Proj_N)` and
`(Rig)` of `ImageRung.lean`. It reuses `hostMap` (`HostMap.lean`), `IsLitProj`, `ProjectsInto` and
`SeparatesStates` (`CircuitTransfer.lean`), `ModProjects`, `rung_AC0p_of_proj` and
`rung_AC0_of_proj` (`CircuitRungs.lean`), `ones`, `HasAC` and the two circuit-bound hypotheses
(`ACCircuit.lean`), `TernaryTree`, `oneHot`, `imgA`, `imgB`, `oneHot_mem_imgA`, `oneHot_mem_imgB`
and `isLitProj_of_bit` (`ImageRung.lean`), and `DependsOnOne`, `pos`, `pos_eq` and `internal_pos`
(`InversionRung.lean`).

Setting. `G : Type` is a group (finite, with decidable equality, from (VII) on); the host has `m`
constraints over `n` variables with scopes `W : Fin m → Fin 3 → Fin n` and `F_H = hostMap W`.
`rotProd r u a₁ a₂` is the product `z₀ z₁ z₂` of a constraint whose variable at position `r` has
value `u` and whose variables at the positions `r + 1`, `r + 2` (mod 3) have values `a₁`, `a₂`;
`proposal r y a₁ a₂` is the value at `r` solving `z₀ z₁ z₂ = y`. `T : TernaryTree W j κ d` is the
tree of `ImageRung.lean`: roots `var i [] = W j i`, tree variables `var i p` (`|p| ≤ d`), child
constraints `con i p k`. Its region is `j` with the tree constraints (`InRegion T`), its interior
the tree variables (`IsTreeVar T`); the leaves are the other variables of the leaf constraints
(`|p| = d`). `pt T i p k` is the position of `var i p` in `con i p k`. A letter
`ℓ = (α, b⁰, b¹)` (`Letter G N`) reads the bit `α` of `x : Fin N → Bool`, `ℓ(x) = b^{x_α}`; a word
(`Word G N`) is a list of letters, `U(x) = ℓ_1(x) ⋯ ℓ_k(x)` (`Word.eval`), `U⁻¹ = ℓ_k⁻¹ ⋯ ℓ_1⁻¹`
(`Word.inverse`). For `|U| ≥ 2`, `Word.child U true = P` and `Word.child U false = Q` with
`U⁻¹ = P · Q`, `|P| = ⌈|U|/2⌉`; for `|U| ≤ 1` both are empty. `Word.gadgetVal U x` is `1` if
`|U| ≥ 2` and `U(x)` otherwise. `wordAt T U i p` is the recursive assignment `A(u, U)` from the
root words `U`: the child of `var i p` at the position `pt + 1` of `con i p k` receives `P`, the
other one `Q`. `rootWord P` puts `P.take ⌈|P|/2⌉` and `P.drop ⌈|P|/2⌉` on the roots `0` and `1`
and nothing on the root `2`, whose subtree carries a killer vector `zK : List (κ × Bool) → G`.
`zP T zK P x = z^P(x)` is `1` off the tree, `U(x)` at the tree variables of the roots `0`, `1`
carrying `U`, and `zK p` at `var 2 p`; `yP T zK P x = y^P(x)` is `F_H(z^P(x))` with the coordinate
`j` reset to `1`. `RigidOff G T` (Theorem R for the region): every `z` with `F_H(z)_c = 1` at every
`c` outside the region is constant off the tree, with a value `g` such that `g³ = 1`. `Good T p`:
`var 2 p` has level `d + 1` and occurs at two distinct positions among its child constraints;
`Kills T zK g`: some good `p` has `zK p ∉ C(g)`; `HasKillers G T`: some `zK` with `zK [] = 1`
kills every non-central `g` with `g³ = 1`. `modWord a N` is the word `a^{x_1} ⋯ a^{x_N}`.

Main results
1. The solved equation and the killer (I). `solved_eq` (E0): `z₀ z₁ z₂ = y` iff
   `z_r = proposal r y z_{r+1} z_{r+2}`, at every position `r`; `proposal_one`,
   `proposal_one_one`; `proposal_killer`: for `g³ = 1`, a constraint of value `h` whose two other
   variables are at `g` proposes `h g`, `g⁻¹ h g⁻¹`, `g h` at the positions `0, 1, 2`;
   `proposal_killer_eq_iff`: at distinct positions `r ≠ r'` the proposals agree iff `h` commutes
   with `g`; `hostMap_mulSingle`: `F_H(h · δ_u)` is `h` on the constraints containing `u` and `1`
   elsewhere; `hostMap_mul_central`: the central twist, `F_H(z · g⁻¹) = F_H(z)` for `g` central
   with `g³ = 1`.
2. The region and Lemma P (II). `var_mem_con`, `not_isTreeVar_of_not_inRegion`,
   `not_isTreeVar_leaf`, `exists_child`: a tree constraint holds its parent and two children, or
   two leaves at the last level, and a constraint outside the region holds no tree variable;
   `eq_of_hostMap_eq` (uniqueness of propagation): two points with the same image on the tree
   constraints that agree off the tree agree on the tree (`κ` nonempty).
3. Words (III). `Word.eval_inverse`; `Word.eval_child_mul`: `P(x) Q(x) = U(x)⁻¹`;
   `Word.length_child`: `|U| ≤ 2^{e + 1}` gives children of length `≤ 2^e`;
   `Word.dependsOnOne_gadgetVal`.
4. Word gadgets (IV). `hostMap_zP_root`: `F_H(z^P(x))_j = P(x) · zK []`; `length_wordAt`:
   `|A(var i p)| ≤ 2^{d − |p|}` when `|P| ≤ 2^{d + 1}`; `hostMap_zP_word` (Lemma W): on the
   subtrees of the roots `0`, `1`, `F_H(z^P(x))` is `Word.gadgetVal` of the word of the parent,
   `1` at a split vertex and the letter value or `1` otherwise; `proposal_word`: every daughter
   proposes `U(x)`, so the daughters agree identically; `hostMap_zP_leaf`: the value `zK p` on
   the child constraints of `var 2 p`, `|p| = d`; `hostMap_zP_killer`: the subtree of the root `2`
   does not depend on `x`; `yP_word`, `yP_leaf`, `yP_of_not_inRegion`: the explicit table of
   `y^P(x)`; `dependsOnOne_yP`: every coordinate of `y^P(x)` is constant or depends on one bit.
5. The assembly (V). `propagated_eq`: a point that is `1` off the tree and agrees with `y^P(x)`
   on the tree constraints carries the word values; `yP_mem_range` (⇐): `P(x) = 1` gives
   `y^P(x) = F_H(z^P(x))`; `eval_eq_one_of_mem_range` (⇒): under `RigidOff G T` and killers,
   `F_H(z) = y^P(x)` forces `P(x) = 1` (rigidity makes `z` constant `g` off the tree, a
   non-central `g` meets its killer, a central `g` is twisted away and Lemma P gives
   `z · g⁻¹ = z^P(x)`, whose root constraint reads `P(x) = 1`); `yP_mem_range_iff`.
6. Killers (VI). `hostMap_mulSingle_var`: for a tree variable `u`, `F_H(h · δ_u)` is `h` on its
   parent and child constraints and `1` elsewhere; `hasKillers_of_center` (every `g³ = 1`
   central, for instance `G` abelian), `hasKillers_of_single` (one good candidate and an `h`
   commuting with no non-central `g³ = 1`), `hasKillers_of_good` (distinct good candidates for
   the non-central `g³ = 1`, `d ≥ 1`).
7. The projection (VII). `isLitProj_oneHot`, `isLitProj_yP`; `projectsInto_yP`: under
   `RigidOff G T` and killers, for `|P| ≤ 2^{d + 1}`, `x ↦ oneHot (y^P(x))` is a literal
   projection of `({P = 1}, {P ≠ 1})` into `(imgA W, imgB W)`; `oneHot_yP_mem_imgA_iff`;
   `wordProjects`: the same under `HasKillers G T`.
8. `MOD_q` and the rungs (VIII). `eval_modWord`: `a^{x_1} ⋯ a^{x_N} = a^{X(x)}`;
   `modProjects_yP`, `exists_modProjects_word` (the form of `ImageRung.exists_modProjects`): for
   `orderOf a = q` and `N ≤ 2^{d + 1}`, `MOD_q` on `N` bits projects into the image pair;
   `rung_AC0p_word` (the form of `ImageRung.rung_AC0p_tree`): under the AC⁰[p] bound for `MOD_q`
   of `ACCircuit.lean`, for primes `p ≠ q` and every depth `h` there are `ε > 0` and `t₀` such
   that, on a host with a tree, rigidity off its region and killers, for `G` with an element of
   order `q` and `2^{d + 1} ≥ t₀`, every depth-`h` AC⁰[p] separator of the image pair with `s`
   entries has `exp((2^{d + 1})^ε) ≤ (q − 1) s + 1`; `rung_AC0_word`: the AC⁰ version, `q = 2`.

Comparison with the paper
- The tree is the constraint-rooted `TernaryTree` of `ImageRung.lean` instead of the
  vertex-rooted ball: the root constraint `j` plays the constraint `c₀` of the root `v₀`, with
  `y_j = 1`; the program is split between the roots `0` and `1`, so that the consistency at `j`
  reads `P(x) = U₀(x) U₁(x) = 1`; the subtree of the root `2` plays the other constraints of `v₀`
  and carries the killers. A word of length `≤ 2^{d + 1}` fits, against `2^{R − 1}` in the ball
  of radius `R`; `κ` is any nonempty type (three child constraints on the paper's hosts).
- `y^P(x)` is defined as `F_H(z^P(x))` with the coordinate `j` reset to `1`, where `z^P(x)` is the
  explicit solution of the paper (`1` off the tree, propagated values inside); the paper's table
  (`1` outside the region and at the split constraints, letters at the letter constraints, `h` at
  a killer) is then Lemma W (`yP_word`, `yP_leaf`, `yP_of_not_inRegion`). Both directions hold
  for every length; the bound `|P| ≤ 2^{d + 1}` is used only for the one-bit dependence.
- The killer vector is any `zK` on the subtree of the root `2` with `zK [] = 1`, so several
  killers, siblings included, need no disjointness condition. The paper's killer at a good
  candidate `u` is `zK = h · δ_u`, whose image is `F_H(h · δ_u)` (`hostMap_mulSingle_var`), and
  its transparency is built into the definition. The criterion is used at two child constraints
  in which `u` has distinct positions, with the leaves at `g`.
- Lemma P is formalised in its uniqueness half (`eq_of_hostMap_eq`), propagating through one
  child constraint per vertex; its existence half is replaced by the explicit solution and
  Lemma W. The central twist uses `g³ = 1` and the centrality of `g`.
- Theorem R enters as the hypothesis `RigidOff G T` for the region `{j} ∪ {con i p k}`, with the
  non-tree variables in place of the vertices not interior to the region. The two agree when the
  tree is a closed hypertree (each leaf in exactly one constraint of the region), the situation of
  Lemma T(a); `RigidOff` is then Theorem R for `U` the region. The good candidates of Lemma T(b)
  enter through `Good` and the killer hypotheses. On `A₅` the paper checks that one `h` of order
  `2` or `5` kills every non-trivial `g` with `g³ = 1`; that finite check is not formalised.
- The rungs are those of `CircuitRungs.lean` with `N = 2^{d + 1}` bits: the bound of
  `ImageRung.rung_AC0p_tree`, here without `(Rig)` and without `e_j ∉ C`, but with rigidity off
  the region and killers.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only. The
host enters only through hypotheses: the tree (`TernaryTree`, `κ` nonempty), rigidity off its
region (`RigidOff`) and killers (`Kills`, `HasKillers`, or good candidates); the circuit lower
bounds only through the hypotheses of `ACCircuit.lean`. Not formalised: Theorem R and the entropy,
expansion and stopping-set arguments behind it, Lemma T (trees and good candidates on random
hosts) and the configuration model, the corollaries through the word problem of `A₅`
(non-uniform NC¹-hardness) and the native slice, and the cut design of Proposition C.
-/

namespace WordRung

open Finset HostMap ACCircuit CircuitTransfer CircuitRungs ImageRung InversionRung

/-! ## (I) The solved equation, the killer and the central twist -/

section Solved

variable {G : Type} [Group G]

/-- The product `z₀ z₁ z₂` of a constraint whose variable at position `r` has value `u` and whose
variables at the positions `r + 1` and `r + 2` (cyclically) have values `a₁` and `a₂`. -/
def rotProd : Fin 3 → G → G → G → G
  | 0, u, a₁, a₂ => u * a₁ * a₂
  | 1, u, a₁, a₂ => a₂ * u * a₁
  | 2, u, a₁, a₂ => a₁ * a₂ * u

/-- **The proposal** of a constraint with value `y` for its variable at position `r`, given the
values `a₁`, `a₂` at the positions `r + 1`, `r + 2`: `y (a₁ a₂)⁻¹`, `a₂⁻¹ y a₁⁻¹`, `(a₁ a₂)⁻¹ y`
for `r = 0, 1, 2`. -/
def proposal : Fin 3 → G → G → G → G
  | 0, y, a₁, a₂ => y * (a₁ * a₂)⁻¹
  | 1, y, a₁, a₂ => a₂⁻¹ * y * a₁⁻¹
  | 2, y, a₁, a₂ => (a₁ * a₂)⁻¹ * y

/-- `z₀ z₁ z₂` read from any position `r`. -/
theorem prod_eq_rotProd (a : Fin 3 → G) (r : Fin 3) :
    a 0 * a 1 * a 2 = rotProd r (a r) (a (r + 1)) (a (r + 2)) := by
  fin_cases r <;> rfl

/-- The solved equation in the variables `u`, `a₁`, `a₂`. -/
theorem rotProd_eq_iff (r : Fin 3) (u y a₁ a₂ : G) :
    rotProd r u a₁ a₂ = y ↔ u = proposal r y a₁ a₂ := by
  constructor <;> intro h
  · subst h
    fin_cases r <;> simp [rotProd, proposal] <;> group
  · subst h
    fin_cases r <;> simp [rotProd, proposal] <;> group

/-- **The solved equation (E0).** `z₀ z₁ z₂ = y` iff, at any position `r`, the variable there
equals the proposal computed from the two others. -/
theorem solved_eq (a : Fin 3 → G) (y : G) (r : Fin 3) :
    a 0 * a 1 * a 2 = y ↔ a r = proposal r y (a (r + 1)) (a (r + 2)) := by
  rw [prod_eq_rotProd a r, rotProd_eq_iff]

/-- With `y = 1`, every position proposes `(a₁ a₂)⁻¹`. -/
theorem proposal_one (r : Fin 3) (a₁ a₂ : G) : proposal r 1 a₁ a₂ = (a₁ * a₂)⁻¹ := by
  fin_cases r <;> simp [proposal]

/-- With the two other variables at `1`, every position proposes `y`. -/
theorem proposal_one_one (r : Fin 3) (y : G) : proposal r y 1 1 = y := by
  fin_cases r <;> simp [proposal]

/-- With the two other variables at `1`, the product is the value `u`. -/
theorem rotProd_one_one (r : Fin 3) (u : G) : rotProd r u 1 1 = u := by
  fin_cases r <;> simp [rotProd]

/-- The two other variables determine the third. -/
theorem eq_of_rotProd_eq {r : Fin 3} {u u' a₁ a₂ : G}
    (h : rotProd r u a₁ a₂ = rotProd r u' a₁ a₂) : u = u' :=
  ((rotProd_eq_iff r u _ a₁ a₂).1 h).trans ((rotProd_eq_iff r u' _ a₁ a₂).1 rfl).symm

/-- The three positions `r`, `r + 1`, `r + 2` are distinct. -/
theorem fin3_ne (r : Fin 3) : r + 1 ≠ r ∧ r + 2 ≠ r ∧ r + 2 ≠ r + 1 := by
  fin_cases r <;> decide

/-- A constraint of the host read from the position `r`. -/
theorem hostMap_eq_rotProd {n m : ℕ} (W : Fin m → Fin 3 → Fin n) (z : Fin n → G) (c : Fin m)
    (r : Fin 3) :
    hostMap W z c = rotProd r (z (W c r)) (z (W c (r + 1))) (z (W c (r + 2))) := by
  rw [hostMap_apply]
  exact prod_eq_rotProd (fun s => z (W c s)) r

/-- **The proposals at a killer** (Lemma K). With the two other variables at `g`, `g³ = 1`, a
constraint of value `h` proposes `h g`, `g⁻¹ h g⁻¹` and `g h` at the positions `0, 1, 2`. -/
theorem proposal_killer {g : G} (hg : g ^ 3 = 1) (h : G) :
    proposal 0 h g g = h * g ∧ proposal 1 h g g = g⁻¹ * h * g⁻¹ ∧ proposal 2 h g g = g * h := by
  have hgg : (g * g)⁻¹ = g := inv_eq_of_mul_eq_one_left (by rw [← pow_three]; exact hg)
  refine ⟨?_, rfl, ?_⟩
  · show h * (g * g)⁻¹ = h * g
    rw [hgg]
  · show (g * g)⁻¹ * h = g * h
    rw [hgg]

/-- **The killer criterion** (Lemma K), per pair of positions: for `g³ = 1` and distinct
positions `r ≠ r'`, the proposals of a constraint of value `h` at `r` and `r'` agree iff `h`
commutes with `g`. -/
theorem proposal_killer_eq_iff {g : G} (hg : g ^ 3 = 1) (h : G) {r r' : Fin 3} (hr : r ≠ r') :
    proposal r h g g = proposal r' h g g ↔ Commute g h := by
  obtain ⟨h0, h1, h2⟩ := proposal_killer hg h
  have hgg : g * g = g⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_three']; exact hg)
  have hm : ∀ x y : G, x = y ↔ g * x * g = g * y * g := fun x y =>
    ⟨fun e => by rw [e], fun e => mul_right_injective g (mul_left_injective g e)⟩
  have k01 : proposal 0 h g g = proposal 1 h g g ↔ Commute g h := by
    rw [h0, h1, hm, show g * (h * g) * g = g * h * g⁻¹ by rw [← hgg]; group,
      show g * (g⁻¹ * h * g⁻¹) * g = h by group, mul_inv_eq_iff_eq_mul, commute_iff_eq]
  have k02 : proposal 0 h g g = proposal 2 h g g ↔ Commute g h := by
    rw [h0, h2, commute_iff_eq, eq_comm]
  have k12 : proposal 1 h g g = proposal 2 h g g ↔ Commute g h := by
    rw [h1, h2, hm, show g * (g⁻¹ * h * g⁻¹) * g = h by group,
      show g * (g * h) * g = g⁻¹ * (h * g) by rw [← hgg]; group, eq_inv_mul_iff_mul_eq,
      commute_iff_eq]
  fin_cases r <;> fin_cases r'
  all_goals first
    | exact absurd rfl hr
    | exact k01 | exact k02 | exact k12
    | exact eq_comm.trans k01 | exact eq_comm.trans k02 | exact eq_comm.trans k12

/-- **Transparency of a killer, pointwise**: if `u` occurs at most once in the scope of `c`, then
`F_H(h · δ_u)_c` is `h` if `u` is in the scope of `c` and `1` otherwise. -/
theorem hostMap_mulSingle {n m : ℕ} (W : Fin m → Fin 3 → Fin n) (c : Fin m) (u : Fin n) (h : G)
    (hinj : ∀ r r', W c r = u → W c r' = u → r = r') :
    hostMap W (Pi.mulSingle u h) c = if ∃ r, W c r = u then h else 1 := by
  split_ifs with hex
  · obtain ⟨r, hr⟩ := hex
    have hne : ∀ s, s ≠ r → W c s ≠ u := fun s hs e => hs (hinj s r e hr)
    rw [hostMap_eq_rotProd W _ c r, hr, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (hne _ (fin3_ne r).1), Pi.mulSingle_eq_of_ne (hne _ (fin3_ne r).2.1),
      rotProd_one_one]
  · push Not at hex
    simp [Pi.mulSingle_eq_of_ne (hex _)]

/-- **The central twist**: for `g` central with `g³ = 1`, `F_H(z · g⁻¹) = F_H(z)`. -/
theorem hostMap_mul_central {n m : ℕ} (W : Fin m → Fin 3 → Fin n) {g : G}
    (hg : g ∈ Subgroup.center G) (hg3 : g ^ 3 = 1) (z : Fin n → G) :
    hostMap W (fun v => z v * g⁻¹) = hostMap W z := by
  have hc : ∀ a : G, Commute g⁻¹ a := fun a =>
    ((Subgroup.mem_center_iff.1 (Subgroup.inv_mem _ hg)) a).symm
  have h3 : g⁻¹ * (g⁻¹ * g⁻¹) = 1 := by
    rw [← mul_inv_rev, ← mul_inv_rev, ← pow_three', hg3, inv_one]
  funext c
  simp only [hostMap_apply, mul_assoc]
  rw [(hc (z (W c 1))).left_comm, (hc (z (W c 2))).left_comm, (hc (z (W c 2))).left_comm, h3,
    mul_one]

end Solved

/-! ## (II) The region of a ternary tree and uniqueness of propagation -/

section Tree

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*} {d : ℕ}

/-- `v` is a tree variable, that is, a vertex interior to the region. -/
def IsTreeVar (T : TernaryTree W j κ d) (v : Fin n) : Prop :=
  ∃ ip : Fin 3 × List (κ × Bool), ip.2.length ≤ d ∧ T.var ip.1 ip.2 = v

/-- `c` is a constraint of the region: `j` or a tree constraint. -/
def InRegion (T : TernaryTree W j κ d) (c : Fin m) : Prop :=
  c = j ∨ ∃ i p k, p.length ≤ d ∧ T.con i p k = c

variable (T : TernaryTree W j κ d)

/-- The tree variables `var i p` with `|p| ≤ d` are interior. -/
theorem isTreeVar_var {i : Fin 3} {p : List (κ × Bool)} (hp : p.length ≤ d) :
    IsTreeVar T (T.var i p) :=
  ⟨(i, p), hp, rfl⟩

/-- A tree variable in a tree constraint `con i p k` is its parent `var i p` or one of its
children `var i ((k, b) :: p)`. -/
theorem var_mem_con {i i' : Fin 3} {p p' : List (κ × Bool)} {k : κ} {r : Fin 3}
    (hp : p.length ≤ d) (hp' : p'.length ≤ d) (h : W (T.con i p k) r = T.var i' p') :
    i' = i ∧ (p' = p ∨ ∃ b, p' = (k, b) :: p) := by
  rcases T.only i' p' hp' _ r h with ⟨-, h1⟩ | ⟨k', b, p'', rfl, h2⟩ | ⟨k', h3⟩
  · exact absurd h1 (T.con_ne _ _ _ hp)
  · have hl : p''.length ≤ d := by simp at hp'; omega
    obtain ⟨rfl, rfl, rfl⟩ := T.con_inj _ _ _ _ _ _ hp hl h2
    exact ⟨rfl, Or.inr ⟨b, rfl⟩⟩
  · obtain ⟨rfl, rfl, -⟩ := T.con_inj _ _ _ _ _ _ hp hp' h3
    exact ⟨rfl, Or.inl rfl⟩

/-- A constraint outside the region holds no tree variable. -/
theorem not_isTreeVar_of_not_inRegion {c : Fin m} (hc : ¬ InRegion T c) (r : Fin 3) :
    ¬ IsTreeVar T (W c r) := by
  rintro ⟨⟨i, p⟩, hp, h⟩
  rcases T.only i p hp c r h.symm with ⟨-, h1⟩ | ⟨k, b, p', rfl, h2⟩ | ⟨k, h3⟩
  · exact hc (Or.inl h1)
  · exact hc (Or.inr ⟨i, p', k, by simp at hp; omega, h2.symm⟩)
  · exact hc (Or.inr ⟨i, p, k, hp, h3.symm⟩)

/-- The two other variables of a leaf constraint are leaves: not tree variables. -/
theorem not_isTreeVar_leaf {i : Fin 3} {p : List (κ × Bool)} {k : κ} {s : Fin 3}
    (hp : p.length = d) (hs : W (T.con i p k) s ≠ T.var i p) :
    ¬ IsTreeVar T (W (T.con i p k) s) := by
  rintro ⟨⟨i', p'⟩, hp', h⟩
  obtain ⟨rfl, rfl | ⟨b, rfl⟩⟩ := var_mem_con T hp.le hp' h.symm
  · exact hs h.symm
  · simp at hp'
    omega

/-- The two other variables of an internal constraint are children. -/
theorem exists_child {i : Fin 3} {p : List (κ × Bool)} {k : κ} {s : Fin 3}
    (hp : p.length < d) (hs : W (T.con i p k) s ≠ T.var i p) :
    ∃ b, W (T.con i p k) s = T.var i ((k, b) :: p) :=
  (internal_pos T hp k s).resolve_left hs

/-- The position of the parent `var i p` in its child constraint `con i p k`. -/
noncomputable def pt (i : Fin 3) (p : List (κ × Bool)) (k : κ) : Fin 3 :=
  pos W (T.con i p k) (T.var i p)

/-- `var i p` sits at the position `pt T i p k` of `con i p k`. -/
theorem W_pt {i : Fin 3} {p : List (κ × Bool)} {k : κ} (hp : p.length ≤ d) :
    W (T.con i p k) (pt T i p k) = T.var i p := by
  obtain ⟨r, hr⟩ := T.mem_con i p k hp
  rw [pt, ← hr, pos_eq (T.inj i p k hp)]

/-- The positions `pt + 1` and `pt + 2` hold two distinct variables other than `var i p`. -/
theorem W_pt_add_ne {i : Fin 3} {p : List (κ × Bool)} {k : κ} (hp : p.length ≤ d) :
    W (T.con i p k) (pt T i p k + 1) ≠ T.var i p ∧ W (T.con i p k) (pt T i p k + 2) ≠ T.var i p ∧
      W (T.con i p k) (pt T i p k + 2) ≠ W (T.con i p k) (pt T i p k + 1) := by
  have h := fin3_ne (pt T i p k)
  rw [← W_pt T hp]
  exact ⟨(T.inj i p k hp).ne h.1, (T.inj i p k hp).ne h.2.1, (T.inj i p k hp).ne h.2.2⟩

/-- A tree constraint read from the position of its parent. -/
theorem hostMap_con {G : Type} [Group G] (z : Fin n → G) {i : Fin 3} {p : List (κ × Bool)}
    {k : κ} (hp : p.length ≤ d) :
    hostMap W z (T.con i p k) = rotProd (pt T i p k) (z (T.var i p))
      (z (W (T.con i p k) (pt T i p k + 1))) (z (W (T.con i p k) (pt T i p k + 2))) := by
  rw [hostMap_eq_rotProd W z _ (pt T i p k), W_pt T hp]

/-- **Uniqueness of propagation** (Lemma P). Two points with the same image on every tree
constraint that agree off the tree agree on the tree. -/
theorem eq_of_hostMap_eq {G : Type} [Group G] [Nonempty κ] {z z' : Fin n → G}
    (hoff : ∀ v, ¬ IsTreeVar T v → z v = z' v)
    (hcon : ∀ i p k, p.length ≤ d → hostMap W z (T.con i p k) = hostMap W z' (T.con i p k))
    {i : Fin 3} {p : List (κ × Bool)} (hp : p.length ≤ d) : z (T.var i p) = z' (T.var i p) := by
  suffices H : ∀ e, ∀ p : List (κ × Bool), p.length + e = d → z (T.var i p) = z' (T.var i p) from
    H (d - p.length) p (by omega)
  intro e
  induction e with
  | zero =>
    intro p hp
    set k := Classical.arbitrary κ
    have hc := hcon i p k (by omega)
    obtain ⟨h1, h2, -⟩ := W_pt_add_ne T (k := k) (by omega : p.length ≤ d)
    rw [hostMap_con T z (by omega), hostMap_con T z' (by omega),
      hoff _ (not_isTreeVar_leaf T (by omega) h1),
      hoff _ (not_isTreeVar_leaf T (by omega) h2)] at hc
    exact eq_of_rotProd_eq hc
  | succ e ih =>
    intro p hp
    set k := Classical.arbitrary κ
    have hc := hcon i p k (by omega)
    obtain ⟨h1, h2, -⟩ := W_pt_add_ne T (k := k) (by omega : p.length ≤ d)
    obtain ⟨b₁, hb₁⟩ := exists_child T (by omega) h1
    obtain ⟨b₂, hb₂⟩ := exists_child T (by omega) h2
    rw [hostMap_con T z (by omega), hostMap_con T z' (by omega), hb₁, hb₂,
      ih ((k, b₁) :: p) (by simp; omega), ih ((k, b₂) :: p) (by simp; omega)] at hc
    exact eq_of_rotProd_eq hc

end Tree

/-! ## (III) Words -/

/-- A letter `ℓ = (α, b⁰, b¹)` over `G` reading the bit `α`. -/
structure Letter (G : Type) (N : ℕ) where
  /-- The bit read by the letter. -/
  bit : Fin N
  /-- The value at `x_α = 0`. -/
  val0 : G
  /-- The value at `x_α = 1`. -/
  val1 : G

namespace Letter

variable {G : Type} [Group G] {N : ℕ}

/-- `ℓ(x) = b^{x_α}`. -/
def eval (ℓ : Letter G N) (x : Fin N → Bool) : G := if x ℓ.bit then ℓ.val1 else ℓ.val0

/-- The inverse letter `(α, (b⁰)⁻¹, (b¹)⁻¹)`. -/
def inverse (ℓ : Letter G N) : Letter G N := ⟨ℓ.bit, ℓ.val0⁻¹, ℓ.val1⁻¹⟩

/-- `ℓ⁻¹(x) = ℓ(x)⁻¹`. -/
theorem eval_inverse (ℓ : Letter G N) (x : Fin N → Bool) : ℓ.inverse.eval x = (ℓ.eval x)⁻¹ := by
  unfold eval inverse
  split_ifs <;> rfl

end Letter

/-- A word over `G` on `N` bits: a list of letters. -/
abbrev Word (G : Type) (N : ℕ) := List (Letter G N)

namespace Word

variable {G : Type} [Group G] {N : ℕ}

/-- `U(x) = ℓ_1(x) ⋯ ℓ_k(x)`. -/
def eval (U : Word G N) (x : Fin N → Bool) : G := (U.map fun ℓ => ℓ.eval x).prod

/-- The inverse word `ℓ_k⁻¹ ⋯ ℓ_1⁻¹`. -/
def inverse (U : Word G N) : Word G N := (U.map Letter.inverse).reverse

/-- The empty word evaluates to `1`. -/
@[simp] theorem eval_nil (x : Fin N → Bool) : eval ([] : Word G N) x = 1 := rfl

/-- `(U V)(x) = U(x) V(x)`. -/
theorem eval_append (U V : Word G N) (x : Fin N → Bool) :
    eval (U ++ V) x = eval U x * eval V x := by
  simp [eval]

/-- `U⁻¹(x) = U(x)⁻¹`. -/
theorem eval_inverse (U : Word G N) (x : Fin N → Bool) :
    eval (inverse U) x = (eval U x)⁻¹ := by
  simp [eval, inverse, List.prod_inv_reverse, Letter.eval_inverse, Function.comp_def]

/-- `|U⁻¹| = |U|`. -/
@[simp] theorem length_inverse (U : Word G N) : (inverse U).length = U.length := by
  simp [inverse]

/-- `⌈|U|/2⌉`. -/
def half (U : Word G N) : ℕ := (U.length + 1) / 2

/-- **The split.** For `|U| ≥ 2`, `U⁻¹ = P · Q` with `|P| = ⌈|U|/2⌉`: `child U true = P`,
`child U false = Q`; for `|U| ≤ 1` both are empty. -/
def child (U : Word G N) (b : Bool) : Word G N :=
  if 2 ≤ U.length then (if b then (inverse U).take (half U) else (inverse U).drop (half U))
  else []

/-- For `|U| ≥ 2`, `P(x) Q(x) = U(x)⁻¹`. -/
theorem eval_child_mul {U : Word G N} (h : 2 ≤ U.length) (x : Fin N → Bool) :
    eval (child U true) x * eval (child U false) x = (eval U x)⁻¹ := by
  simp only [child, h, ↓reduceIte, Bool.false_eq_true]
  rw [← eval_append, List.take_append_drop, eval_inverse]

/-- For `|U| ≤ 1`, both children are empty. -/
theorem child_of_lt {U : Word G N} (h : U.length < 2) (b : Bool) : child U b = [] := by
  simp [child, show ¬ 2 ≤ U.length by omega]

/-- If `|U| ≤ 2^{e + 1}`, then both children have length `≤ 2^e`. -/
theorem length_child {U : Word G N} {e : ℕ} (h : U.length ≤ 2 ^ (e + 1)) (b : Bool) :
    (child U b).length ≤ 2 ^ e := by
  rw [pow_succ] at h
  unfold child half
  split_ifs
  · simp only [List.length_take, length_inverse]
    omega
  · simp only [List.length_drop, length_inverse]
    omega
  · simp

/-- The value placed on the child constraints of a vertex carrying `U`: `1` if `U` is split,
`U(x)` (a letter or `1`) otherwise. -/
def gadgetVal (U : Word G N) (x : Fin N → Bool) : G := if 2 ≤ U.length then 1 else eval U x

/-- The value placed on a child constraint depends on at most one bit. -/
theorem dependsOnOne_gadgetVal (U : Word G N) : DependsOnOne fun x => gadgetVal U x := by
  by_cases h : 2 ≤ U.length
  · exact Or.inl fun x x' => by simp [gadgetVal, h]
  · rcases U with _ | ⟨ℓ, _ | ⟨ℓ', U⟩⟩
    · exact Or.inl fun x x' => rfl
    · refine Or.inr ⟨ℓ.bit, fun x x' hx => ?_⟩
      simp [gadgetVal, eval, Letter.eval, hx]
    · exact absurd (by simp) h

end Word

/-! ## (IV) The design: the explicit solution and word gadgets -/

section Design

variable {G : Type} [Group G] {N n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*}
  {d : ℕ}

/-- Whether the child `b` of the constraint `con i p k` sits at the first successor position
`pt + 1` of its parent. -/
noncomputable def first (T : TernaryTree W j κ d) (i : Fin 3) (p : List (κ × Bool)) (k : κ)
    (b : Bool) : Bool :=
  decide (T.var i ((k, b) :: p) = W (T.con i p k) (pt T i p k + 1))

/-- **The recursive assignment `A(u, U)`**: the word carried by the tree variable `var i p`, from
the root words `U`. -/
noncomputable def wordAt (T : TernaryTree W j κ d) (U : Fin 3 → Word G N) (i : Fin 3) :
    List (κ × Bool) → Word G N
  | [] => U i
  | (k, b) :: p => Word.child (wordAt T U i p) (first T i p k b)

/-- The root words: `P` split into `P.take ⌈|P|/2⌉` and `P.drop ⌈|P|/2⌉` on the roots `0` and
`1`; the root `2` carries no word. -/
def rootWord (P : Word G N) : Fin 3 → Word G N :=
  ![P.take (Word.half P), P.drop (Word.half P), []]

/-- The values on the tree variables: the word values on the subtrees of the roots `0` and `1`,
the killer vector `zK` on the subtree of the root `2`. -/
noncomputable def treeVal (T : TernaryTree W j κ d) (zK : List (κ × Bool) → G) (P : Word G N)
    (x : Fin N → Bool) (i : Fin 3) (p : List (κ × Bool)) : G :=
  if i = 2 then zK p else Word.eval (wordAt T (rootWord P) i p) x

open Classical in
/-- A function on the tree variables, extended by `1` off the tree. -/
noncomputable def treeLift (T : TernaryTree W j κ d) (f : Fin 3 → List (κ × Bool) → G)
    (v : Fin n) : G :=
  if h : IsTreeVar T v then f h.choose.1 h.choose.2 else 1

/-- **The explicit solution** `z^P(x)`: `1` off the tree, the propagated values on the tree. -/
noncomputable def zP (T : TernaryTree W j κ d) (zK : List (κ × Bool) → G) (P : Word G N)
    (x : Fin N → Bool) : Fin n → G :=
  treeLift T (treeVal T zK P x)

/-- **The assignment** `y^P(x)`: `F_H(z^P(x))` with the root constraint `j` reset to `1`. -/
noncomputable def yP (T : TernaryTree W j κ d) (zK : List (κ × Bool) → G) (P : Word G N)
    (x : Fin N → Bool) : Fin m → G :=
  Function.update (hostMap W (zP T zK P x)) j 1

variable (T : TernaryTree W j κ d) {zK : List (κ × Bool) → G} {P : Word G N} {x : Fin N → Bool}

/-- On a tree variable, `treeLift` reads the function. -/
theorem treeLift_var (f : Fin 3 → List (κ × Bool) → G) {i : Fin 3} {p : List (κ × Bool)}
    (hp : p.length ≤ d) : treeLift T f (T.var i p) = f i p := by
  have h : IsTreeVar T (T.var i p) := isTreeVar_var T hp
  rw [treeLift, dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have h3 := T.var_inj _ _ _ _ h1 hp h2
  rw [show h.choose = (i, p) from Prod.ext h3.1 h3.2]

/-- Off the tree, `treeLift` is `1`. -/
theorem treeLift_of_not (f : Fin 3 → List (κ × Bool) → G) {v : Fin n} (hv : ¬ IsTreeVar T v) :
    treeLift T f v = 1 := by
  rw [treeLift, dite_eq_right hv]

/-- `z^P(x)` at a tree variable. -/
theorem zP_var {i : Fin 3} {p : List (κ × Bool)} (hp : p.length ≤ d) :
    zP T zK P x (T.var i p) = treeVal T zK P x i p :=
  treeLift_var T _ hp

/-- `z^P(x)` is `1` off the tree. -/
theorem zP_of_not {v : Fin n} (hv : ¬ IsTreeVar T v) : zP T zK P x v = 1 :=
  treeLift_of_not T _ hv

/-- `y^P(x)_j = 1`. -/
theorem yP_self : yP T zK P x j = 1 :=
  Function.update_self _ _ _

/-- Off `j`, `y^P(x) = F_H(z^P(x))`. -/
theorem yP_of_ne {c : Fin m} (hc : c ≠ j) : yP T zK P x c = hostMap W (zP T zK P x) c :=
  Function.update_of_ne hc _ _

/-- **The root constraint**: `F_H(z^P(x))_j = P(x) · zK []`. -/
theorem hostMap_zP_root : hostMap W (zP T zK P x) j = Word.eval P x * zK [] := by
  rw [hostMap_apply, ← T.var_nil 0, ← T.var_nil 1, ← T.var_nil 2, zP_var T (Nat.zero_le _),
    zP_var T (Nat.zero_le _), zP_var T (Nat.zero_le _)]
  simp only [treeVal, wordAt, rootWord]
  simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Word.eval_append, List.take_append_drop]

/-- Off the region, `F_H(z^P(x)) = 1`. -/
theorem hostMap_zP_of_not_inRegion {c : Fin m} (hc : ¬ InRegion T c) :
    hostMap W (zP T zK P x) c = 1 := by
  simp [hostMap_apply, zP_of_not T (not_isTreeVar_of_not_inRegion T hc _)]

omit [Group G] in
/-- The root words have length `≤ 2^d` when `|P| ≤ 2^{d + 1}`. -/
theorem length_rootWord (hP : P.length ≤ 2 ^ (d + 1)) (i : Fin 3) :
    (rootWord P i).length ≤ 2 ^ d := by
  rw [pow_succ] at hP
  fin_cases i <;> simp [rootWord, Word.half] <;> omega

/-- `|A(var i p)| ≤ 2^{d − |p|}` when `|P| ≤ 2^{d + 1}`. -/
theorem length_wordAt (hP : P.length ≤ 2 ^ (d + 1)) (i : Fin 3) {p : List (κ × Bool)}
    (hp : p.length ≤ d) : (wordAt T (rootWord P) i p).length ≤ 2 ^ (d - p.length) := by
  induction p with
  | nil => simpa [wordAt] using length_rootWord hP i
  | cons kb p ih =>
    obtain ⟨k, b⟩ := kb
    have hp' : p.length < d := by simpa using hp
    have ih := ih hp'.le
    rw [show d - p.length = d - (p.length + 1) + 1 by omega] at ih
    simpa [wordAt] using Word.length_child ih (first T i p k b)

/-- **Word gadgets** (Lemma W). On the subtrees of the roots `0` and `1`, `F_H(z^P(x))` is `1` on
the child constraints of a vertex whose word is split (its daughters agree identically), and the
word value, a letter or `1`, on those of a vertex whose word has length `≤ 1`. -/
theorem hostMap_zP_word {i : Fin 3} (hi : i ≠ 2) {p : List (κ × Bool)} (hp : p.length ≤ d)
    (hU : (wordAt T (rootWord P) i p).length ≤ 2 ^ (d - p.length)) (k : κ) :
    hostMap W (zP T zK P x) (T.con i p k) = Word.gadgetVal (wordAt T (rootWord P) i p) x := by
  obtain ⟨h1, h2, h21⟩ := W_pt_add_ne T (k := k) hp
  rw [hostMap_con T _ hp, zP_var T hp]
  simp only [treeVal, hi, ↓reduceIte]
  rcases lt_or_eq_of_le hp with hlt | heq
  · obtain ⟨b₁, hb₁⟩ := exists_child T hlt h1
    obtain ⟨b₂, hb₂⟩ := exists_child T hlt h2
    have hf₁ : first T i p k b₁ = true := decide_eq_true hb₁.symm
    have hf₂ : first T i p k b₂ = false := decide_eq_false (by rw [← hb₂]; exact h21)
    have hc : ∀ b, zP T zK P x (T.var i ((k, b) :: p)) =
        Word.eval (Word.child (wordAt T (rootWord P) i p) (first T i p k b)) x := fun b => by
      rw [zP_var T (by simp; omega)]
      simp only [treeVal, hi, ↓reduceIte, wordAt]
    rw [hb₁, hb₂, hc, hc, hf₁, hf₂]
    by_cases h2U : 2 ≤ (wordAt T (rootWord P) i p).length
    · rw [Word.gadgetVal, ite_eq_left h2U, rotProd_eq_iff, proposal_one,
        Word.eval_child_mul h2U, inv_inv]
    · rw [Word.child_of_lt (by omega), Word.child_of_lt (by omega), Word.eval_nil,
        rotProd_one_one, Word.gadgetVal, ite_eq_right h2U]
  · rw [zP_of_not T (not_isTreeVar_leaf T heq h1), zP_of_not T (not_isTreeVar_leaf T heq h2),
      rotProd_one_one]
    rw [heq, Nat.sub_self, pow_zero] at hU
    rw [Word.gadgetVal, ite_eq_right (by omega)]

/-- **Every daughter proposes `U(x)`** (Lemma W, proposal form): at each child constraint of a
vertex of the subtrees of the roots `0` and `1`, the solved equation for the value placed there
returns the word value of the vertex. -/
theorem proposal_word {i : Fin 3} (hi : i ≠ 2) {p : List (κ × Bool)} (hp : p.length ≤ d)
    (hU : (wordAt T (rootWord P) i p).length ≤ 2 ^ (d - p.length)) (k : κ) :
    proposal (pt T i p k) (Word.gadgetVal (wordAt T (rootWord P) i p) x)
      (zP T zK P x (W (T.con i p k) (pt T i p k + 1)))
      (zP T zK P x (W (T.con i p k) (pt T i p k + 2))) =
        Word.eval (wordAt T (rootWord P) i p) x := by
  have h := hostMap_zP_word T (zK := zK) (x := x) hi hp hU k
  rw [hostMap_con T _ hp, zP_var T hp, rotProd_eq_iff] at h
  simpa [treeVal, hi] using h.symm

/-- **The killer at a leaf**: `F_H(z^P(x))` is `zK p` on the child constraints of a variable
`var 2 p` of level `d + 1`. -/
theorem hostMap_zP_leaf {p : List (κ × Bool)} (hp : p.length = d) (k : κ) :
    hostMap W (zP T zK P x) (T.con 2 p k) = zK p := by
  obtain ⟨h1, h2, -⟩ := W_pt_add_ne T (i := 2) (k := k) hp.le
  rw [hostMap_con T _ hp.le, zP_var T hp.le, zP_of_not T (not_isTreeVar_leaf T hp h1),
    zP_of_not T (not_isTreeVar_leaf T hp h2), rotProd_one_one]
  simp [treeVal]

/-- On the subtree of the root `2`, `F_H(z^P(x))` does not depend on `x`. -/
theorem hostMap_zP_killer {p : List (κ × Bool)} (hp : p.length ≤ d) (k : κ)
    (x x' : Fin N → Bool) :
    hostMap W (zP T zK P x) (T.con 2 p k) = hostMap W (zP T zK P x') (T.con 2 p k) := by
  have h : ∀ r, zP T zK P x (W (T.con 2 p k) r) = zP T zK P x' (W (T.con 2 p k) r) := by
    intro r
    by_cases hv : IsTreeVar T (W (T.con 2 p k) r)
    · obtain ⟨⟨i, p'⟩, hp', e⟩ := hv
      obtain ⟨rfl, -⟩ := var_mem_con T hp hp' e.symm
      rw [← e, zP_var T hp', zP_var T hp']
      simp [treeVal]
    · rw [zP_of_not T hv, zP_of_not T hv]
  simp only [hostMap_apply, h]

/-- **The assignment, explicitly** (word part): on the subtrees of the roots `0` and `1`,
`y^P(x)` is `1` on the child constraints of a vertex whose word is split and the letter value (or
`1`) on those of a vertex whose word has length `≤ 1`. -/
theorem yP_word {i : Fin 3} (hi : i ≠ 2) {p : List (κ × Bool)} (hp : p.length ≤ d)
    (hP : P.length ≤ 2 ^ (d + 1)) (k : κ) :
    yP T zK P x (T.con i p k) = Word.gadgetVal (wordAt T (rootWord P) i p) x := by
  rw [yP_of_ne T (T.con_ne i p k hp), hostMap_zP_word T hi hp (length_wordAt T hP i hp)]

/-- **The assignment, explicitly** (killer part): `y^P(x)` is `zK p` on the child constraints of a
variable `var 2 p` of level `d + 1`. -/
theorem yP_leaf {p : List (κ × Bool)} (hp : p.length = d) (k : κ) :
    yP T zK P x (T.con 2 p k) = zK p := by
  rw [yP_of_ne T (T.con_ne 2 p k hp.le), hostMap_zP_leaf T hp k]

/-- **The assignment, explicitly** (outside the region): `y^P(x)_c = 1`. -/
theorem yP_of_not_inRegion {c : Fin m} (hc : ¬ InRegion T c) : yP T zK P x c = 1 := by
  rw [yP_of_ne T (fun h => hc (Or.inl h)), hostMap_zP_of_not_inRegion T hc]

/-- **Each output depends on at most one bit** when `|P| ≤ 2^{d + 1}`. -/
theorem dependsOnOne_yP (hP : P.length ≤ 2 ^ (d + 1)) (c : Fin m) :
    DependsOnOne fun x => yP T zK P x c := by
  by_cases hcj : c = j
  · subst hcj
    exact Or.inl fun x x' => by beta_reduce; rw [yP_self, yP_self]
  by_cases hB : ∃ i p k, p.length ≤ d ∧ T.con i p k = c
  · obtain ⟨i, p, k, hp, rfl⟩ := hB
    by_cases hi : i = 2
    · subst hi
      exact Or.inl fun x x' => by
        beta_reduce
        rw [yP_of_ne T hcj, yP_of_ne T hcj, hostMap_zP_killer T hp k]
    · have e : (fun x => yP T zK P x (T.con i p k)) =
          fun x => Word.gadgetVal (wordAt T (rootWord P) i p) x := funext fun x => by
        rw [yP_of_ne T hcj, hostMap_zP_word T hi hp (length_wordAt T hP i hp)]
      rw [e]
      exact Word.dependsOnOne_gadgetVal _
  · have hc : ¬ InRegion T c := by
      rintro (h | h)
      exacts [hcj h, hB h]
    exact Or.inl fun x x' => by
      beta_reduce
      rw [yP_of_ne T hcj, yP_of_ne T hcj, hostMap_zP_of_not_inRegion T hc,
        hostMap_zP_of_not_inRegion T hc]

end Design

/-! ## (V) Rigidity off the region, killers and the assembly -/

section Assembly

variable {G : Type} [Group G] {N n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*}
  {d : ℕ}

/-- **Rigidity off the region** (Theorem R for the region of the tree): every `z` with
`F_H(z)_c = 1` at every constraint `c` outside the region is constant off the tree, with a value
`g` such that `g³ = 1`. -/
def RigidOff (G : Type) [Group G] (T : TernaryTree W j κ d) : Prop :=
  ∀ z : Fin n → G, (∀ c, ¬ InRegion T c → hostMap W z c = 1) →
    ∃ g : G, g ^ 3 = 1 ∧ ∀ v, ¬ IsTreeVar T v → z v = g

/-- **A good candidate**: a tree variable `var 2 p` of level `d + 1` that occurs at two distinct
positions among its child constraints. -/
def Good (T : TernaryTree W j κ d) (p : List (κ × Bool)) : Prop :=
  p.length = d ∧ ∃ k₁ k₂ r₁ r₂, r₁ ≠ r₂ ∧ W (T.con 2 p k₁) r₁ = T.var 2 p ∧
    W (T.con 2 p k₂) r₂ = T.var 2 p

/-- The killer vector `zK` **kills** `g`: some good candidate `p` carries a value `zK p` that does
not commute with `g`. -/
def Kills (T : TernaryTree W j κ d) (zK : List (κ × Bool) → G) (g : G) : Prop :=
  ∃ p, Good T p ∧ ¬ Commute g (zK p)

/-- **Killers**: a killer vector on the subtree of the root `2`, trivial at the root, that kills
every non-central `g` with `g³ = 1`. -/
def HasKillers (G : Type) [Group G] (T : TernaryTree W j κ d) : Prop :=
  ∃ zK : List (κ × Bool) → G, zK [] = 1 ∧
    ∀ g : G, g ^ 3 = 1 → g ∉ Subgroup.center G → Kills T zK g

variable (T : TernaryTree W j κ d) {zK : List (κ × Bool) → G} {P : Word G N} {x : Fin N → Bool}

/-- **The propagated value is the word value** (Lemmas P and W). A point that is `1` off the tree
and agrees with `y^P(x)` on every tree constraint takes the value `U(x)` at every tree variable
of the subtrees of the roots `0` and `1` carrying the word `U`. -/
theorem propagated_eq [Nonempty κ] {z : Fin n → G} (hoff : ∀ v, ¬ IsTreeVar T v → z v = 1)
    (hcon : ∀ i p k, p.length ≤ d → hostMap W z (T.con i p k) = yP T zK P x (T.con i p k))
    {i : Fin 3} (hi : i ≠ 2) {p : List (κ × Bool)} (hp : p.length ≤ d) :
    z (T.var i p) = Word.eval (wordAt T (rootWord P) i p) x := by
  rw [eq_of_hostMap_eq T (z := z) (z' := zP T zK P x) (i := i)
    (fun v hv => by rw [hoff v hv, zP_of_not T hv])
    (fun i p k hp => by rw [hcon i p k hp, yP_of_ne T (T.con_ne i p k hp)]) hp, zP_var T hp]
  simp [treeVal, hi]

/-- **(⇐)** If `P(x) = 1`, then `y^P(x) = F_H(z^P(x))`. -/
theorem yP_mem_range (hK0 : zK [] = 1) (hx : Word.eval P x = 1) :
    yP T zK P x ∈ Set.range (hostMap W) :=
  ⟨zP T zK P x, (Function.update_eq_self_iff.2 (by rw [hostMap_zP_root, hx, hK0, one_mul])).symm⟩

/-- **(⇒)** Under rigidity off the region and killers for every non-central `g` with `g³ = 1`,
`y^P(x) ∈ Im F_H` forces `P(x) = 1`. -/
theorem eval_eq_one_of_mem_range [Nonempty κ] (hR : RigidOff G T) (hK0 : zK [] = 1)
    (hK : ∀ g : G, g ^ 3 = 1 → g ∉ Subgroup.center G → Kills T zK g)
    (hy : yP T zK P x ∈ Set.range (hostMap W)) : Word.eval P x = 1 := by
  obtain ⟨z, hz⟩ := hy
  have hzc : ∀ c, c ≠ j → hostMap W z c = hostMap W (zP T zK P x) c := fun c hc => by
    rw [hz, yP_of_ne T hc]
  obtain ⟨g, hg3, hg⟩ := hR z fun c hc => by
    rw [hzc c (fun h => hc (Or.inl h)), hostMap_zP_of_not_inRegion T hc]
  by_cases hgc : g ∈ Subgroup.center G
  · -- the central twist, then uniqueness of propagation
    have hz' : hostMap W (fun v => z v * g⁻¹) = hostMap W z := hostMap_mul_central W hgc hg3 z
    have hoff : ∀ v, ¬ IsTreeVar T v → z v * g⁻¹ = zP T zK P x v := fun v hv => by
      rw [hg v hv, zP_of_not T hv, mul_inv_cancel]
    have heq : (fun v => z v * g⁻¹) = zP T zK P x := by
      funext v
      by_cases hv : IsTreeVar T v
      · obtain ⟨⟨i, p⟩, hp, rfl⟩ := hv
        exact eq_of_hostMap_eq T (z := fun v => z v * g⁻¹) hoff
          (fun i p k hp => by rw [hz', hzc _ (T.con_ne i p k hp)]) hp
      · exact hoff v hv
    have h := congrFun hz j
    rw [yP_self, ← hz', heq, hostMap_zP_root, hK0, mul_one] at h
    exact h
  · -- the killer
    exfalso
    obtain ⟨p, ⟨hl, k₁, k₂, r₁, r₂, hr, h₁, h₂⟩, hnc⟩ := hK g hg3 hgc
    have key : ∀ k r, W (T.con 2 p k) r = T.var 2 p → z (T.var 2 p) = proposal r (zK p) g g := by
      intro k r hkr
      have hc := hzc _ (T.con_ne 2 p k hl.le)
      have hne : ∀ s, s ≠ r → z (W (T.con 2 p k) s) = g := fun s hs =>
        hg _ (not_isTreeVar_leaf T hl (by rw [← hkr]; exact (T.inj 2 p k hl.le).ne hs))
      rw [hostMap_zP_leaf T hl k, hostMap_eq_rotProd W z _ r, hkr, hne _ (fin3_ne r).1,
        hne _ (fin3_ne r).2.1] at hc
      exact (rotProd_eq_iff _ _ _ _ _).1 hc
    exact hnc ((proposal_killer_eq_iff hg3 (zK p) hr).1 ((key k₁ r₁ h₁).symm.trans (key k₂ r₂ h₂)))

/-- **The word program projects** (main statement): `y^P(x) ∈ Im F_H ↔ P(x) = 1`. -/
theorem yP_mem_range_iff [Nonempty κ] (hR : RigidOff G T) (hK0 : zK [] = 1)
    (hK : ∀ g : G, g ^ 3 = 1 → g ∉ Subgroup.center G → Kills T zK g) (P : Word G N)
    (x : Fin N → Bool) : yP T zK P x ∈ Set.range (hostMap W) ↔ Word.eval P x = 1 :=
  ⟨eval_eq_one_of_mem_range T hR hK0 hK, yP_mem_range T hK0⟩

end Assembly

/-! ## (VI) Killers -/

section Killers

variable {G : Type} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*}
  {d : ℕ} (T : TernaryTree W j κ d)

open Classical in
/-- **Transparency of a killer**: for a tree variable `u = var i ((k', b') :: p')`, the point
`h · δ_u` (the value `h` at `u`, `1` elsewhere) has image `h` on the parent constraint
`con i p' k'` and on the child constraints `con i ((k', b') :: p') k` of `u`, and `1` elsewhere. -/
theorem hostMap_mulSingle_var (h : G) {i : Fin 3} {k' : κ} {b' : Bool} {p' : List (κ × Bool)}
    (hp : ((k', b') :: p').length ≤ d) (c : Fin m) :
    hostMap W (Pi.mulSingle (T.var i ((k', b') :: p')) h) c =
      if c = T.con i p' k' ∨ ∃ k, c = T.con i ((k', b') :: p') k then h else 1 := by
  have hp' : p'.length < d := by simpa using hp
  have hmem : ∀ r, W c r = T.var i ((k', b') :: p') →
      c = T.con i p' k' ∨ ∃ k, c = T.con i ((k', b') :: p') k := by
    intro r hr
    rcases T.only i _ hp c r hr with ⟨h1, -⟩ | ⟨k, b, p, he, h2⟩ | ⟨k, h3⟩
    · exact absurd h1 (List.cons_ne_nil _ _)
    · obtain ⟨⟨rfl, -⟩, rfl⟩ := List.cons_eq_cons.1 he
      exact Or.inl h2
    · exact Or.inr ⟨k, h3⟩
  have hinj : ∀ r r', W c r = T.var i ((k', b') :: p') → W c r' = T.var i ((k', b') :: p') →
      r = r' := by
    intro r r' hr hr'
    rcases hmem r hr with rfl | ⟨k, rfl⟩
    · exact T.inj i p' k' hp'.le (hr.trans hr'.symm)
    · exact T.inj i _ k hp (hr.trans hr'.symm)
  rw [hostMap_mulSingle W c _ h hinj]
  refine if_congr ⟨fun ⟨r, hr⟩ => hmem r hr, ?_⟩ rfl rfl
  rintro (rfl | ⟨k, rfl⟩)
  · exact T.mem_child i p' k' b' hp'
  · exact T.mem_con i _ k hp

/-- **Killers for central values**: if every `g` with `g³ = 1` is central (for instance if `G` is
abelian), the trivial killer vector suffices. -/
theorem hasKillers_of_center (h : ∀ g : G, g ^ 3 = 1 → g ∈ Subgroup.center G) :
    HasKillers G T :=
  ⟨1, rfl, fun g hg hgc => absurd (h g hg) hgc⟩

/-- **One killer**: a good candidate carrying a value `h` that commutes with no non-central `g`
with `g³ = 1`. -/
theorem hasKillers_of_single (hd : 0 < d) {p : List (κ × Bool)} (hp : Good T p) (h : G)
    (hh : ∀ g : G, g ^ 3 = 1 → g ∉ Subgroup.center G → ¬ Commute g h) : HasKillers G T := by
  classical
  refine ⟨fun p' => if p' = p then h else 1, ?_, fun g hg hgc => ?_⟩
  · have : [] ≠ p := fun e => by
      have := hp.1
      rw [← e] at this
      simp at this
      omega
    simp [this]
  · exact ⟨p, hp, by simpa using hh g hg hgc⟩

/-- **One killer per non-central value**: distinct good candidates for the non-central `g` with
`g³ = 1` give killers. -/
theorem hasKillers_of_good (hd : 0 < d) (cand : G → List (κ × Bool))
    (hgood : ∀ g : G, g ^ 3 = 1 → g ∉ Subgroup.center G → Good T (cand g))
    (hinj : ∀ g g' : G, g ^ 3 = 1 → g ∉ Subgroup.center G → g' ^ 3 = 1 →
      g' ∉ Subgroup.center G → cand g = cand g' → g = g') :
    HasKillers G T := by
  classical
  have hex : ∀ g : G, g ∉ Subgroup.center G → ∃ a, ¬ Commute g a := by
    intro g hg
    by_contra H
    push Not at H
    exact hg (Subgroup.mem_center_iff.2 fun a => (H a).eq.symm)
  let S : G → Prop := fun g => g ^ 3 = 1 ∧ g ∉ Subgroup.center G
  let pick : G → G := fun g => if hg : g ∉ Subgroup.center G then (hex g hg).choose else 1
  refine ⟨fun p => if h : ∃ g, S g ∧ cand g = p then pick h.choose else 1, ?_, ?_⟩
  · beta_reduce
    rw [dite_eq_right]
    rintro ⟨g, ⟨hg3, hgc⟩, hp⟩
    have := (hgood g hg3 hgc).1
    rw [hp] at this
    simp at this
    omega
  · intro g hg3 hgc
    have h : ∃ g', S g' ∧ cand g' = cand g := ⟨g, ⟨hg3, hgc⟩, rfl⟩
    refine ⟨cand g, hgood g hg3 hgc, ?_⟩
    beta_reduce
    rw [dite_eq_left h]
    obtain ⟨⟨h3, hc⟩, he⟩ := h.choose_spec
    rw [hinj _ _ h3 hc hg3 hgc he]
    simp only [pick, dite_eq_left hgc]
    exact (hex g hgc).choose_spec

end Killers

/-! ## (VII) The projection -/

section Projection

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {N n m : ℕ}
  {W : Fin m → Fin 3 → Fin n} {j : Fin m} {κ : Type*} {d : ℕ}

omit [Group G] in
/-- If every coordinate of `y(x)` is constant or depends on a single bit, then
`x ↦ oneHot (y(x))` is a literal projection. -/
theorem isLitProj_oneHot {y : (Fin N → Bool) → Fin m → G}
    (h : ∀ c, DependsOnOne fun x => y x c) : IsLitProj fun x => oneHot (y x) := by
  refine isLitProj_of_bit fun ⟨c, g⟩ => ?_
  rcases h c with hc | ⟨σ, hσ⟩
  · exact Or.inl ⟨y (fun _ => false) c = g, fun x => by
      simp only [mem_oneHot]
      rw [show y x c = y (fun _ => false) c from hc x _]⟩
  · refine Or.inr ⟨σ, fun b => y (fun _ => b) c = g, fun x => ?_⟩
    simp only [mem_oneHot]
    rw [show y x c = y (fun _ => x σ) c from hσ x _ rfl]

variable (T : TernaryTree W j κ d) {zK : List (κ × Bool) → G}

/-- `x ↦ oneHot (y^P(x))` is a literal projection when `|P| ≤ 2^{d + 1}`. -/
theorem isLitProj_yP {P : Word G N} (hP : P.length ≤ 2 ^ (d + 1)) :
    IsLitProj fun x => oneHot (yP T zK P x) :=
  isLitProj_oneHot (dependsOnOne_yP T hP)

/-- **Projection of a word program** (Theorem 3.3‴, deterministic core). Under rigidity off the
region and killers, for every word program `P` over `G` of length `≤ 2^{d + 1}`,
`x ↦ oneHot (y^P(x))` is a literal projection sending the inputs with `P(x) = 1` into the one-hot
encodings of `Im F_H` and the others into those of its complement. -/
theorem projectsInto_yP [Nonempty κ] (hR : RigidOff G T) (hK0 : zK [] = 1)
    (hK : ∀ g : G, g ^ 3 = 1 → g ∉ Subgroup.center G → Kills T zK g) {P : Word G N}
    (hP : P.length ≤ 2 ^ (d + 1)) :
    ProjectsInto (imgA W) (imgB W) {x | Word.eval P x = 1} {x | Word.eval P x ≠ 1}
      fun x => oneHot (yP T zK P x) :=
  ⟨isLitProj_yP T hP, fun x hx => oneHot_mem_imgA.2 ((yP_mem_range_iff T hR hK0 hK P x).2 hx),
    fun x hx => oneHot_mem_imgB.2 fun h => hx ((yP_mem_range_iff T hR hK0 hK P x).1 h)⟩

/-- `oneHot (y^P(x))` is the one-hot encoding of a point of `Im F_H` iff `P(x) = 1`. -/
theorem oneHot_yP_mem_imgA_iff [Nonempty κ] (hR : RigidOff G T) (hK0 : zK [] = 1)
    (hK : ∀ g : G, g ^ 3 = 1 → g ∉ Subgroup.center G → Kills T zK g) (P : Word G N)
    (x : Fin N → Bool) : oneHot (yP T zK P x) ∈ imgA W ↔ Word.eval P x = 1 :=
  oneHot_mem_imgA.trans (yP_mem_range_iff T hR hK0 hK P x)

/-- **Every word program of length `≤ 2^{d + 1}` projects into the image pair**, given rigidity
off the region and killers. -/
theorem wordProjects [Nonempty κ] (hR : RigidOff G T) (hK : HasKillers G T) (P : Word G N)
    (hP : P.length ≤ 2 ^ (d + 1)) :
    ∃ π : (Fin N → Bool) → Finset (Fin m × G),
      ProjectsInto (imgA W) (imgB W) {x | Word.eval P x = 1} {x | Word.eval P x ≠ 1} π := by
  obtain ⟨zK, hK0, hK⟩ := hK
  exact ⟨_, projectsInto_yP T hR hK0 hK hP⟩

end Projection

/-! ## (VIII) `MOD_q` and the rungs -/

section Mod

variable {G : Type} [Group G] {N : ℕ}

/-- The word program `a^{x_1} ⋯ a^{x_N}`. -/
def modWord (a : G) (N : ℕ) : Word G N := List.ofFn fun α => ⟨α, 1, a⟩

/-- `a^{x_1} ⋯ a^{x_N}` has length `N`. -/
@[simp] theorem length_modWord (a : G) : (modWord a N).length = N := List.length_ofFn

/-- `a^{x_1} ⋯ a^{x_N} = a^{X(x)}`, `X(x)` the number of ones. -/
theorem eval_modWord (a : G) (x : Fin N → Bool) : Word.eval (modWord a N) x = a ^ ones x := by
  induction N with
  | zero => simp [Word.eval, modWord, ones]
  | succ N ih =>
    have h := ih (fun i => x i.succ)
    rw [Word.eval, modWord, List.map_ofFn, List.ofFn_succ, List.prod_cons]
    rw [Word.eval, modWord, List.map_ofFn] at h
    simp only [Function.comp_def, Letter.eval] at h ⊢
    rw [h, ones, ones, Fin.card_filter_univ_succ]
    cases x 0 <;> simp [pow_succ']

/-- `a^{x_1} ⋯ a^{x_N} = 1` iff the order of `a` divides the number of ones. -/
theorem eval_modWord_eq_one_iff {a : G} {q : ℕ} (ha : orderOf a = q) (x : Fin N → Bool) :
    Word.eval (modWord a N) x = 1 ↔ q ∣ ones x := by
  rw [eval_modWord, ← ha, orderOf_dvd_iff_pow_eq_one]

variable [Fintype G] [DecidableEq G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m}
  {κ : Type*} {d : ℕ} (T : TernaryTree W j κ d)

/-- **`MOD_q` projects** (Corollary C1): for `a` of order `q` and `N ≤ 2^{d + 1}`, under rigidity
off the region and killers, `x ↦ oneHot (y^P(x))` with `P = a^{x_1} ⋯ a^{x_N}` is a `MOD_q`
projection into the image pair. -/
theorem modProjects_yP [Nonempty κ] (hR : RigidOff G T) {zK : List (κ × Bool) → G}
    (hK0 : zK [] = 1) (hK : ∀ g : G, g ^ 3 = 1 → g ∉ Subgroup.center G → Kills T zK g) {a : G}
    {q : ℕ} (ha : orderOf a = q) (hN : N ≤ 2 ^ (d + 1)) :
    ModProjects (imgA W) (imgB W) q N fun x => oneHot (yP T zK (modWord a N) x) := by
  have hP := projectsInto_yP T hR hK0 hK (P := modWord a N) (by rw [length_modWord]; exact hN)
  refine ⟨hP.lit, fun x hx => hP.past x ((eval_modWord_eq_one_iff ha x).2
    (Nat.dvd_of_mod_eq_zero hx)), fun x hx => hP.future x fun h => ?_⟩
  have h0 := Nat.mod_eq_zero_of_dvd ((eval_modWord_eq_one_iff ha x).1 h)
  have h1 : ones x % q = 1 := hx
  omega

/-- **`MOD_q` projects into the image pair**, in the form of `ImageRung.exists_modProjects`, with
the tree, rigidity off the region and killers in place of `(Proj_N)` and `(Rig)`. -/
theorem exists_modProjects_word [Nonempty κ] (hR : RigidOff G T) (hK : HasKillers G T) {a : G}
    {q : ℕ} (ha : orderOf a = q) (hN : N ≤ 2 ^ (d + 1)) :
    ∃ π : (Fin N → Bool) → Finset (Fin m × G), ModProjects (imgA W) (imgB W) q N π := by
  obtain ⟨zK, hK0, hK⟩ := hK
  exact ⟨_, modProjects_yP T hR hK0 hK ha hN⟩

end Mod

section Rung

/-- **Rung AC⁰[p] for `Im F_H` through word programs.** Under the AC⁰[p] lower bound for
`MOD_q` (`hS`), for primes
`p ≠ q` and every depth `h` there are `ε > 0` and `t₀` such that, for every finite group `G` with
an element `a` of order `q` and every host `W` with a ternary tree of depth `d + 1` at a constraint
`j` (with `κ` nonempty), rigidity off its region, killers and `2^{d + 1} ≥ t₀`, every depth-`h`
AC⁰[p] program separating the one-hot encodings of `Im F_H` from those of its complement has `s`
entries with `exp((2^{d + 1})^ε) ≤ (q − 1) s + 1`. -/
theorem rung_AC0p_word (hS : SmolenskyBound) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] (a : G),
      orderOf a = q → ∀ {κ : Type*} [Nonempty κ] {n m d : ℕ} (W : Fin m → Fin 3 → Fin n)
      (j : Fin m) (T : TernaryTree W j κ d), RigidOff G T → HasKillers G T → t₀ ≤ 2 ^ (d + 1) →
      ∀ (f : (Fin m × G → Bool) → Bool) (s : ℕ), SeparatesStates (imgA W) (imgB W) f →
        HasAC {p} f s h → Real.exp (((2 ^ (d + 1) : ℕ) : ℝ) ^ ε) ≤ ((q - 1) * s + 1 : ℕ) := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0p_of_proj hS hp hq hpq h
  refine ⟨ε, hε, t₀, fun a ha κ _ n m d W j T hR hK ht f s hf hs => ?_⟩
  obtain ⟨π, hπ⟩ := exists_modProjects_word T hR hK ha le_rfl
  exact H _ _ _ π ht hπ f s hf hs

/-- **Rung AC⁰ for `Im F_H` through word programs** (`q = 2`). Under the AC⁰ lower bound for
parity (`hH`), for every
depth `h` there are `ε > 0` and `t₀` such that, for every finite group `G` with an element of
order `2` and every host with a ternary tree of depth `d + 1` at `j`, rigidity off its region,
killers and `2^{d + 1} ≥ t₀`, every depth-`h` AC⁰ separator of the image pair has at least
`exp((2^{d + 1})^ε)` entries. -/
theorem rung_AC0_word (hH : HastadBound) (h : ℕ) :
    ∃ ε > (0 : ℝ), ∃ t₀ : ℕ, ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] (a : G),
      orderOf a = 2 → ∀ {κ : Type*} [Nonempty κ] {n m d : ℕ} (W : Fin m → Fin 3 → Fin n)
      (j : Fin m) (T : TernaryTree W j κ d), RigidOff G T → HasKillers G T → t₀ ≤ 2 ^ (d + 1) →
      ∀ (f : (Fin m × G → Bool) → Bool) (s : ℕ), SeparatesStates (imgA W) (imgB W) f →
        HasAC ∅ f s h → Real.exp (((2 ^ (d + 1) : ℕ) : ℝ) ^ ε) ≤ s := by
  obtain ⟨ε, hε, t₀, H⟩ := rung_AC0_of_proj hH h
  refine ⟨ε, hε, t₀, fun a ha κ _ n m d W j T hR hK ht f s hf hs => ?_⟩
  obtain ⟨π, hπ⟩ := exists_modProjects_word T hR hK ha le_rfl
  exact H _ _ _ π ht hπ f s hf hs

end Rung

end WordRung

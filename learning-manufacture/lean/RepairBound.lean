import UniqueBit
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Repair bound: patching two repairs, one-touch constraints and the erased bit

Formalises the deterministic part of the repair bound for the host map `F_H = hostMap W`
(`HostMap.lean`). The paper result: on a random 3-uniform 4-regular host, with probability
tending to 1, some constant `K` independent of `n` bounds, for every impossible word
`y ∉ Im F_H`, the number of vertices `i` such that erasing the outputs incident to `i` makes `y`
possible. Its proof has two deterministic steps, a patching argument (two repairs at distant
vertices force two very different witnesses, step 1) and an entropy and pigeonhole count (few
far-apart witnesses fit near one word, step 2), joined by probabilistic counts on the random
host, which stay on paper. Its consequence for the erased root output of `TwoWorlds.lean` and
`UniqueBit.lean` is deterministic once the bound is given: with the outputs incident to each
vertex of a fixed set of more than `2 (|G| - 1) K` vertices masked in turn, a majority of exact
masked predictors returns the bit of the completion on every promised input. Here the bound
itself is a hypothesis (`StarBound`).

Setting. `G` is a group and `W : Fin m → Fin 3 → Fin n` are the scopes of a host, with positions
`0, 1, 2`. For `E : Finset (Fin m)` and a word `y : Fin m → G`, `z` is correct for `y` off `E`
(`CorrectOff W E y z`) if `F_H(z)_c = y_c` for every `c ∉ E`, and `y` is possible off `E`
(`PossibleOff W E y`) if some `z` is. For two assignments `w, w'`, `disagree w w'` is the set
`D = {v | w v ≠ w' v}`, and `scopeGraph W D` is the simple graph on `Fin n` with `u ~ v` iff
`u ≠ v`, `u, v ∈ D` and some scope contains both; `componentOf W D u₀` is the set of the `v ∈ D`
reachable from `u₀`. `incident W i` is the set `E_i` of the constraints whose scope contains
`i`; `i` repairs `y` (`Repairs W i y`) if `y` is possible off `E_i`; `StarBound G W K` says that
for every impossible `y`, every finite set of vertices that repair `y` has at most `K` elements.
For the root `j` and a visible tuple `u : {c // c ≠ j} → G`, `completions W j u` is the set
`{h | extRoot j u h ∈ Im F_H}` of honest completions (`TwoWorlds.extRoot`); it is `{g}` iff
`u ∈ UniqueBit.uniquePromise W j` with completion `g` (`completions_eq_singleton_iff`). The
masked completion set `maskedCompletions W j i u` is `{h | Repairs W i (extRoot j u h)}`, and
`maskVis W j i u` is the masked visible data, the outputs off `E_i ∪ {j}`. `majority S v` is
`true` iff more than half of the votes `v i`, `i ∈ S`, are `true`.

Positions, not variables. A scope may repeat a variable. "Constraint `c` meets a set exactly
once" is read on positions, `∃! r : Fin 3, W c r ∈ D`: a vertex that fills two positions of `c`
counts twice. On variables the one-touch lemma fails: a vertex `v ∈ D` at positions `0` and
`1`, with position `2` outside `D`, leaves the output unchanged as soon as
`w v * w v = w' v * w' v` (`hostMap_eq_of_repeated`), for instance for two involutions. For
scopes with three distinct variables the two readings agree.

Main results
1. Patching (step 1). `hostMap_piecewise` (set form): let `w` be correct for `y` off `E` and `w'`
   off `E'`, with `E`, `E'` disjoint; if `C` is closed under the scope graph on `D`, contains
   every `D`-vertex of the constraints of `E` and meets no constraint of `E'`, then the patch
   `z = C.piecewise w' w` (`w'` on `C`, `w` elsewhere) satisfies `F_H(z) = y`;
   `mem_range_of_patch`.
   **`exists_reachable`** : for `y ∉ Im F_H`, some `D`-vertex of a constraint of `E` and some
   `D`-vertex of a constraint of `E'` are joined by a path of the scope graph on `D`; otherwise
   the patch on the `D`-vertices reachable from those of `E` would satisfy `F_H(z) = y`.
   `exists_reachable_incident` : the case `E = E_i`, `E' = E_k`, with no scope containing both
   `i` and `k` (`disjoint_incident`).
2. One-touch constraints. **`hostMap_ne_of_oneTouch`** : if `w`, `w'` differ at exactly one
   position of `c`, the outputs at `c` differ (cancellation in `G`).
   `mem_union_of_existsUnique` : every constraint with exactly one `D`-position lies in
   `E ∪ E'`. `existsUnique_disagree_of_closed`, `mem_union_of_closed` : the same for a
   constraint with exactly one position in a closed `C ⊆ D`, since a second `D`-position would
   lie in `C`; `componentOf_subset`, `componentOf_closed` : components are such sets. Counts:
   `card_le_of_existsUnique`, `card_le_of_closed` (at most `|E| + |E'|` such constraints),
   **`card_le_eight_of_existsUnique`**, `card_le_eight_of_closed`,
   `card_le_eight_of_componentOf` (at most `8` when `|E|, |E'| ≤ 4`).
3. Entropy (step 2). **`sum_light_le`** : for a weight `p ≥ 0` of total mass `1` and
   `0 < δ < 1`, `∑_{p x < δ} p x ≤ H(p) / log (1/δ)`, with `H(p) = ∑ₓ negMulLog (p x)`;
   `sum_heavy_ge` : the points of weight `≥ δ` carry mass at least `1 - H(p) / log (1/δ)`;
   `card_heavy_le` : there are at most `1/δ` of them.
4. Pigeonhole (step 2). **`exists_ne_eqOn_of_patterns`** : for `t` assignments `ws r : V → G`
   and a set `S` of vertices whose patterns `(ws r v)_r` lie in a set of at most `M` tuples, if
   `|G|^M < t` two distinct assignments agree on `S`. **`le_pow_of_far`** : if moreover any two
   distinct assignments differ on more than `κ` vertices and `|S| ≥ |V| - κ`, then
   `t ≤ |G|^M`. Items 3 and 4 together: `patternLaw ws` is the empirical law of the patterns
   (`sum_patternLaw`); **`le_pow_of_entropy`** : if any two distinct assignments differ on more
   than `κ` vertices and `|V| H / log (1/δ) ≤ κ`, where `H` is the entropy of the pattern law and
   `0 < δ < 1`, then `t ≤ |G|^⌊1/δ⌋`.
5. The erased bit, under `StarBound G W K`. `starBound_self` : the bound holds with `K = n`;
   `repairs_of_mem_range`; `maskedCompletions_congr` : the masked completion set is a function
   of the masked visible data; `completions_subset_masked` : `g` always stays.
   (a) **`card_le_of_masked_ne`** : if `completions W j u = {g}`, at most `(|G| - 1) K`
   vertices have a masked completion set other than `{g}` (the union, over `h ≠ g`, of the
   vertices that repair the impossible word `extRoot j u h`).
   (b) **`majority_eq`** : for a fixed `S` with `|S| > 2 (|G| - 1) K` and predictors `P i` of
   the masked data at `i` that return `b g'` whenever the masked completion set is `{g'}`, the
   majority over `S` returns `b g` on every `u` with `completions W j u = {g}`;
   **`majority_eq_completion`** : the same on `Π`, with the bit `b (completion hu)`.
   (c) `repairs_of_update`, `impossible_and_repairs_of_update` : if the visible tuple of
   `F_H(x)` has the single completion `F_H(x)_j` and that of `F_H(update x i a)` has a
   completion `h ≠ F_H(x)_j`, then `extRoot j (visible W j x) h` is impossible and `i` repairs
   it; **`card_directions_le`**, `card_directions_le_of_promise` : at most `(|G| - 1) K` such
   directions `i`.

Comparison with the paper
- Step 1 stops at "a component must connect the two places". The paper's patch, "in each
  component take the side that gives the right outputs", is the patch on the union of the
  components that meet `E` (`exists_reachable`); the set form allows any closed `C`, and needs
  neither `C ⊆ D` nor connectivity of `C`.
- "At most eight constraints touch it in a single variable" is formalised on positions (above),
  and the bound `8` needs only `|E|, |E'| ≤ 4`, stated as card hypotheses (in a 4-regular host
  with scopes of distinct variables, `|E_i| = 4`), not as regularity.
- In 5 the hypothesis "`i` outside the scope of `j`" is not needed, which strengthens (a), (b)
  and (c): for `i` in the scope of `j`, `j ∈ E_i`, so `i` repairs every `extRoot j u h` and is
  among the vertices counted. The paper takes `|S| = 2 (|G| - 1) K + 1` (`118 K + 1` over
  `A₅`); every `|S| > 2 (|G| - 1) K` works.
- The predictors are typed as functions of `maskVis W j i u`, so they read only the outputs off
  `E_i ∪ {j}` by construction; exactness is asked only where the masked completion set is a
  singleton, a property of the masked data (`maskedCompletions_congr`).
- "At most `K` vertices" is stated for every finite set of repairing vertices; on `Fin n` this
  is the same as a bound on the set of all of them.
- Item 3 uses natural logarithms; the ratio `H(p) / log (1/δ)` does not depend on the base.
  In `le_pow_of_entropy` the vertices of heavy pattern (weight `≥ δ`) form the set `S` of
  item 4: their patterns take at most `1/δ` values (`card_heavy_le`) and they are all but at
  most `|V| H / log (1/δ)` vertices (`sum_heavy_ge`). In the paper the witnesses are at
  distance at least `κ n` (the role of `κ` here is played by `κ n / 2`); that separation and
  the entropy bound come from the random host and are not derived here.

Not formalised
- The star bound itself (`StarBound` with `K` independent of `n`) and every probabilistic count
  of the paper: the exclusion, on random hosts, of the sets of `5` to `κ n` variables that at
  most eight constraints meet at exactly one position, the spacing argument that turns step 1
  into a distance at least `κ n` between witnesses, the first-moment exponent
  `(n/3)(4 log 60 - H(π)) + o_t(n)` and the entropy threshold `5 log 60`, the constant bound on
  the number of witnesses near one word, the anchor-connectivity lemma and the connectivity of
  unique-completion seeds, and every statement on circuit size.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
`StarBound` is a hypothesis (the definition of a proposition, never postulated).
-/

namespace RepairBound

open Finset HostMap TwoWorlds UniqueBit

/-! ## Part A. Correct off a set of constraints, and the scope graph -/

section Disagree

variable {G : Type*} {n : ℕ}

/-- The disagreement set `D = {v | w v ≠ w' v}` of two assignments. -/
def disagree (w w' : Fin n → G) : Set (Fin n) :=
  {v | w v ≠ w' v}

@[simp] theorem mem_disagree {w w' : Fin n → G} {v : Fin n} :
    v ∈ disagree w w' ↔ w v ≠ w' v :=
  Iff.rfl

end Disagree

section Defs

variable {G : Type*} [Group G] {n m : ℕ}

/-- `z` is correct for `y` off `E`: `F_H(z)_c = y_c` for every constraint `c ∉ E`. -/
def CorrectOff (W : Fin m → Fin 3 → Fin n) (E : Finset (Fin m)) (y : Fin m → G)
    (z : Fin n → G) : Prop :=
  ∀ c, c ∉ E → hostMap W z c = y c

/-- `y` is possible off `E`: some `z` is correct for `y` off `E`. -/
def PossibleOff (W : Fin m → Fin 3 → Fin n) (E : Finset (Fin m)) (y : Fin m → G) : Prop :=
  ∃ z, CorrectOff W E y z

/-- **The scope graph on `D`.** `u ~ v` iff `u ≠ v`, `u, v ∈ D`, and the scope of some constraint
contains both. -/
def scopeGraph (W : Fin m → Fin 3 → Fin n) (D : Set (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u ∈ D ∧ v ∈ D ∧ ∃ c r s, W c r = u ∧ W c s = v
  symm := ⟨fun _ _ ⟨h, hu, hv, c, r, s, hr, hs⟩ => ⟨Ne.symm h, hv, hu, c, s, r, hs, hr⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem scopeGraph_adj {W : Fin m → Fin 3 → Fin n} {D : Set (Fin n)} {u v : Fin n} :
    (scopeGraph W D).Adj u v ↔ u ≠ v ∧ u ∈ D ∧ v ∈ D ∧ ∃ c r s, W c r = u ∧ W c s = v :=
  Iff.rfl

/-- The component of `u₀` in the scope graph on `D`, restricted to `D`: the `v ∈ D` reachable
from `u₀`. For `u₀ ∈ D` it is the vertex set of the connected component of `u₀`. -/
def componentOf (W : Fin m → Fin 3 → Fin n) (D : Set (Fin n)) (u₀ : Fin n) : Set (Fin n) :=
  {v | v ∈ D ∧ (scopeGraph W D).Reachable u₀ v}

theorem componentOf_subset {W : Fin m → Fin 3 → Fin n} {D : Set (Fin n)} {u₀ : Fin n} :
    componentOf W D u₀ ⊆ D :=
  fun _ hv => hv.1

/-- A component is closed under the scope graph. -/
theorem componentOf_closed {W : Fin m → Fin 3 → Fin n} {D : Set (Fin n)} {u₀ : Fin n} :
    ∀ u v, u ∈ componentOf W D u₀ → (scopeGraph W D).Adj u v → v ∈ componentOf W D u₀ :=
  fun _ _ hu huv => ⟨huv.2.2.1, hu.2.trans huv.reachable⟩

theorem possibleOff_of_mem_range {W : Fin m → Fin 3 → Fin n} {y : Fin m → G}
    (hy : y ∈ Set.range (hostMap W)) (E : Finset (Fin m)) : PossibleOff W E y := by
  obtain ⟨z, rfl⟩ := hy
  exact ⟨z, fun _ _ => rfl⟩

end Defs

/-! ## Part B. Patching two repairs -/

section Patch

variable {G : Type*} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- If `z` agrees with `w` on the whole scope of `c`, it has the same output at `c`. -/
theorem hostMap_eq_of_scope {z w : Fin n → G} {c : Fin m} (h : ∀ r, z (W c r) = w (W c r)) :
    hostMap W z c = hostMap W w c := by
  simp only [hostMap_apply, h]

/-- **Patching, set form.** Let `w` be correct for `y` off `E` and `w'` off `E'`, with `E`, `E'`
disjoint, and let `D` be their disagreement set. If `C` is closed under the scope graph on `D`,
contains every `D`-vertex of the constraints of `E`, and meets no constraint of `E'`, then the
patch `z = w'` on `C`, `z = w` elsewhere, satisfies `F_H(z) = y`. -/
theorem hostMap_piecewise {y : Fin m → G} {E E' : Finset (Fin m)} {w w' : Fin n → G}
    (hw : CorrectOff W E y w) (hw' : CorrectOff W E' y w') (hEE' : Disjoint E E')
    {C : Set (Fin n)} [DecidablePred (· ∈ C)]
    (hC : ∀ u v, u ∈ C → (scopeGraph W (disagree w w')).Adj u v → v ∈ C)
    (hE : ∀ c ∈ E, ∀ r, W c r ∈ disagree w w' → W c r ∈ C)
    (hE' : ∀ c ∈ E', ∀ r, W c r ∉ C) :
    hostMap W (C.piecewise w' w) = y := by
  funext c
  -- agreement with `w'` on the scope of `c` when every `D`-vertex of `c` is in `C`
  have toW' : (∀ r, W c r ∈ disagree w w' → W c r ∈ C) →
      hostMap W (C.piecewise w' w) c = hostMap W w' c := by
    intro h
    refine hostMap_eq_of_scope fun r => ?_
    by_cases hr : W c r ∈ C
    · simp [Set.piecewise, hr]
    · have : w (W c r) = w' (W c r) := by
        by_contra hne
        exact hr (h r hne)
      simp [Set.piecewise, hr, this]
  have toW : (∀ r, W c r ∈ disagree w w' → W c r ∉ C) →
      hostMap W (C.piecewise w' w) c = hostMap W w c := by
    intro h
    refine hostMap_eq_of_scope fun r => ?_
    by_cases hr : W c r ∈ C
    · have : w (W c r) = w' (W c r) := by
        by_contra hne
        exact h r hne hr
      simp [Set.piecewise, hr, this]
    · simp [Set.piecewise, hr]
  by_cases hcE : c ∈ E
  · have hcE' : c ∉ E' := Finset.disjoint_left.1 hEE' hcE
    rw [toW' (hE c hcE), hw' c hcE']
  by_cases hcE' : c ∈ E'
  · rw [toW (fun r _ => hE' c hcE' r), hw c hcE]
  by_cases hmeet : ∃ r, W c r ∈ disagree w w' ∧ W c r ∈ C
  · obtain ⟨r, hrD, hrC⟩ := hmeet
    rw [toW' ?_, hw' c hcE']
    intro s hsD
    by_cases hrs : W c r = W c s
    · rw [← hrs]
      exact hrC
    · exact hC _ _ hrC ⟨hrs, hrD, hsD, c, r, s, rfl, rfl⟩
  · push Not at hmeet
    rw [toW hmeet, hw c hcE]

/-- **Patching, set form, impossible word.** Under the hypotheses of `hostMap_piecewise`, `y` lies
in the image of `F_H`; so for `y ∉ Im F_H` no such `C` exists. -/
theorem mem_range_of_patch {y : Fin m → G} {E E' : Finset (Fin m)} {w w' : Fin n → G}
    (hw : CorrectOff W E y w) (hw' : CorrectOff W E' y w') (hEE' : Disjoint E E')
    {C : Set (Fin n)}
    (hC : ∀ u v, u ∈ C → (scopeGraph W (disagree w w')).Adj u v → v ∈ C)
    (hE : ∀ c ∈ E, ∀ r, W c r ∈ disagree w w' → W c r ∈ C)
    (hE' : ∀ c ∈ E', ∀ r, W c r ∉ C) :
    y ∈ Set.range (hostMap W) := by
  classical
  exact ⟨_, hostMap_piecewise hw hw' hEE' hC hE hE'⟩

/-- **Patching.** Let `y ∉ Im F_H`, `w` correct for `y` off `E`, `w'` correct off `E'`, with `E`,
`E'` disjoint, and `D` their disagreement set. Then some `D`-vertex of a constraint `c ∈ E` and
some `D`-vertex of a constraint `c' ∈ E'` are joined by a path of the scope graph on `D`. -/
theorem exists_reachable {y : Fin m → G} (hy : y ∉ Set.range (hostMap W))
    {E E' : Finset (Fin m)} {w w' : Fin n → G}
    (hw : CorrectOff W E y w) (hw' : CorrectOff W E' y w') (hEE' : Disjoint E E') :
    ∃ c ∈ E, ∃ c' ∈ E', ∃ r r', W c r ∈ disagree w w' ∧ W c' r' ∈ disagree w w' ∧
      (scopeGraph W (disagree w w')).Reachable (W c r) (W c' r') := by
  by_contra hno
  push Not at hno
  refine hy (mem_range_of_patch hw hw' hEE'
    (C := {v | v ∈ disagree w w' ∧ ∃ c ∈ E, ∃ r, W c r ∈ disagree w w' ∧
      (scopeGraph W (disagree w w')).Reachable (W c r) v}) ?_ ?_ ?_)
  · rintro u v ⟨-, c, hc, r, hr, hreach⟩ huv
    exact ⟨huv.2.2.1, c, hc, r, hr, hreach.trans huv.reachable⟩
  · intro c hc r hr
    exact ⟨hr, c, hc, r, hr, SimpleGraph.Reachable.refl _⟩
  · rintro c' hc' r' ⟨hr', c, hc, r, hr, hreach⟩
    exact hno c hc c' hc' r r' hr hr' hreach

end Patch

/-! ## Part C. One-touch constraints -/

section OneTouch

variable {G : Type*} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **One touch changes the product.** If `w` and `w'` differ at position `r` of constraint `c`
and agree at its two other positions, the outputs of `c` differ (cancellation in `G`). -/
theorem hostMap_ne_of_oneTouch {w w' : Fin n → G} {c : Fin m} {r : Fin 3}
    (hr : w (W c r) ≠ w' (W c r)) (hs : ∀ s, s ≠ r → w (W c s) = w' (W c s)) :
    hostMap W w c ≠ hostMap W w' c := by
  intro h
  simp only [hostMap_apply] at h
  fin_cases r
  · rw [hs 1 (by decide), hs 2 (by decide)] at h
    exact hr (mul_right_cancel (mul_right_cancel h))
  · rw [hs 0 (by decide), hs 2 (by decide)] at h
    exact hr (mul_left_cancel (mul_right_cancel h))
  · rw [hs 0 (by decide), hs 1 (by decide)] at h
    exact hr (mul_left_cancel h)

/-- **Why positions.** If a variable `v` fills positions `0` and `1` of `c`, assignments with equal
squares at `v` (for instance two distinct involutions) and equal values at position `2` give the
same output at `c`: a constraint can meet the disagreement set in one variable and keep its
output, so one-touch is counted on positions. -/
theorem hostMap_eq_of_repeated {w w' : Fin n → G} {c : Fin m} {v : Fin n} (h0 : W c 0 = v)
    (h1 : W c 1 = v) (h2 : w (W c 2) = w' (W c 2)) (hsq : w v * w v = w' v * w' v) :
    hostMap W w c = hostMap W w' c := by
  simp only [hostMap_apply, h0, h1, h2, hsq]

/-- A constraint with exactly one position in the disagreement set changes its output. -/
theorem hostMap_ne_of_existsUnique {w w' : Fin n → G} {c : Fin m}
    (h : ∃! r, W c r ∈ disagree w w') : hostMap W w c ≠ hostMap W w' c := by
  obtain ⟨r, hr, hu⟩ := h
  refine hostMap_ne_of_oneTouch hr fun s hs => ?_
  by_contra hne
  exact hs (hu s hne)

/-- **One-touch constraints lie in `E ∪ E'`.** If `w` is correct for `y` off `E`, `w'` off `E'`,
every constraint with exactly one position in their disagreement set lies in `E ∪ E'`. -/
theorem mem_union_of_existsUnique {y : Fin m → G} {E E' : Finset (Fin m)} {w w' : Fin n → G}
    (hw : CorrectOff W E y w) (hw' : CorrectOff W E' y w') {c : Fin m}
    (h : ∃! r, W c r ∈ disagree w w') : c ∈ E ∪ E' := by
  by_contra hc
  rw [Finset.mem_union, not_or] at hc
  exact hostMap_ne_of_existsUnique h ((hw c hc.1).trans (hw' c hc.2).symm)

omit [Group G] in
/-- A constraint with exactly one position in a set `C ⊆ D` closed under the scope graph on `D`
has exactly one position in `D`: another `D`-position would be the same vertex (a second
position in `C`) or a neighbour in the scope graph (in `C` by closure). -/
theorem existsUnique_disagree_of_closed {w w' : Fin n → G} {C : Set (Fin n)}
    (hCD : C ⊆ disagree w w')
    (hC : ∀ u v, u ∈ C → (scopeGraph W (disagree w w')).Adj u v → v ∈ C) {c : Fin m}
    (h : ∃! r, W c r ∈ C) : ∃! r, W c r ∈ disagree w w' := by
  obtain ⟨r, hr, hu⟩ := h
  refine ⟨r, hCD hr, fun s hs => hu s ?_⟩
  by_cases hrs : W c r = W c s
  · show W c s ∈ C
    rw [← hrs]
    exact hr
  · exact hC _ _ hr ⟨hrs, hCD hr, hs, c, r, s, rfl, rfl⟩

/-- **Constraints meeting a component once lie in `E ∪ E'`.** -/
theorem mem_union_of_closed {y : Fin m → G} {E E' : Finset (Fin m)} {w w' : Fin n → G}
    (hw : CorrectOff W E y w) (hw' : CorrectOff W E' y w') {C : Set (Fin n)}
    (hCD : C ⊆ disagree w w')
    (hC : ∀ u v, u ∈ C → (scopeGraph W (disagree w w')).Adj u v → v ∈ C) {c : Fin m}
    (h : ∃! r, W c r ∈ C) : c ∈ E ∪ E' :=
  mem_union_of_existsUnique hw hw' (existsUnique_disagree_of_closed hCD hC h)

/-- **Counting one-touch constraints.** Every finite set `T` of constraints with exactly one
position in the disagreement set has at most `|E| + |E'|` elements. -/
theorem card_le_of_existsUnique {y : Fin m → G} {E E' : Finset (Fin m)} {w w' : Fin n → G}
    (hw : CorrectOff W E y w) (hw' : CorrectOff W E' y w') {T : Finset (Fin m)}
    (hT : ∀ c ∈ T, ∃! r, W c r ∈ disagree w w') : T.card ≤ E.card + E'.card :=
  (card_le_card fun _ hc => mem_union_of_existsUnique hw hw' (hT _ hc)).trans
    (card_union_le E E')

/-- **At most eight one-touch constraints** when `|E|, |E'| ≤ 4`. -/
theorem card_le_eight_of_existsUnique {y : Fin m → G} {E E' : Finset (Fin m)}
    {w w' : Fin n → G} (hw : CorrectOff W E y w) (hw' : CorrectOff W E' y w')
    (hE : E.card ≤ 4) (hE' : E'.card ≤ 4) {T : Finset (Fin m)}
    (hT : ∀ c ∈ T, ∃! r, W c r ∈ disagree w w') : T.card ≤ 8 := by
  have := card_le_of_existsUnique hw hw' hT
  omega

/-- **Counting constraints that meet a component once**: at most `|E| + |E'|`. -/
theorem card_le_of_closed {y : Fin m → G} {E E' : Finset (Fin m)} {w w' : Fin n → G}
    (hw : CorrectOff W E y w) (hw' : CorrectOff W E' y w') {C : Set (Fin n)}
    (hCD : C ⊆ disagree w w')
    (hC : ∀ u v, u ∈ C → (scopeGraph W (disagree w w')).Adj u v → v ∈ C)
    {T : Finset (Fin m)} (hT : ∀ c ∈ T, ∃! r, W c r ∈ C) : T.card ≤ E.card + E'.card :=
  card_le_of_existsUnique hw hw' fun c hc => existsUnique_disagree_of_closed hCD hC (hT c hc)

/-- **At most eight constraints meet a component once** when `|E|, |E'| ≤ 4`. -/
theorem card_le_eight_of_closed {y : Fin m → G} {E E' : Finset (Fin m)} {w w' : Fin n → G}
    (hw : CorrectOff W E y w) (hw' : CorrectOff W E' y w') (hE : E.card ≤ 4)
    (hE' : E'.card ≤ 4) {C : Set (Fin n)} (hCD : C ⊆ disagree w w')
    (hC : ∀ u v, u ∈ C → (scopeGraph W (disagree w w')).Adj u v → v ∈ C)
    {T : Finset (Fin m)} (hT : ∀ c ∈ T, ∃! r, W c r ∈ C) : T.card ≤ 8 := by
  have := card_le_of_closed hw hw' hCD hC hT
  omega

/-- **At most eight constraints meet a component once**, for the component of any vertex in the
scope graph on the disagreement set, when `|E|, |E'| ≤ 4`. -/
theorem card_le_eight_of_componentOf {y : Fin m → G} {E E' : Finset (Fin m)}
    {w w' : Fin n → G} (hw : CorrectOff W E y w) (hw' : CorrectOff W E' y w')
    (hE : E.card ≤ 4) (hE' : E'.card ≤ 4) (u₀ : Fin n) {T : Finset (Fin m)}
    (hT : ∀ c ∈ T, ∃! r, W c r ∈ componentOf W (disagree w w') u₀) : T.card ≤ 8 :=
  card_le_eight_of_closed hw hw' hE hE' componentOf_subset componentOf_closed hT

end OneTouch

/-! ## Part D. Entropy and heavy mass -/

section Entropy

open Real

/-- **Light mass is bounded by entropy.** For a weight `p ≥ 0` with total mass `1` and
`0 < δ < 1`, the mass of the points of weight `< δ` is at most `H(p) / log (1/δ)`, where
`H(p) = ∑ₓ negMulLog (p x)`. -/
theorem sum_light_le {ι : Type*} [Fintype ι] {p : ι → ℝ} (h0 : ∀ x, 0 ≤ p x)
    (h1 : ∑ x, p x = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ x ∈ univ.filter (fun x => p x < δ), p x ≤ (∑ x, negMulLog (p x)) / log (1 / δ) := by
  have hlog : 0 < log (1 / δ) := by
    apply Real.log_pos
    rw [one_div]
    exact (one_lt_inv₀ hδ0).2 hδ1
  have hle1 : ∀ x, p x ≤ 1 := fun x =>
    h1 ▸ single_le_sum (fun y _ => h0 y) (mem_univ x)
  rw [le_div_iff₀ hlog, sum_mul]
  calc ∑ x ∈ univ.filter (fun x => p x < δ), p x * log (1 / δ)
      ≤ ∑ x ∈ univ.filter (fun x => p x < δ), negMulLog (p x) := by
        refine sum_le_sum fun x hx => ?_
        rw [mem_filter] at hx
        rcases (h0 x).eq_or_lt with h | h
        · rw [← h]
          simp
        · rw [negMulLog, one_div, log_inv]
          have : log (p x) ≤ log δ := log_le_log h hx.2.le
          nlinarith
    _ ≤ ∑ x, negMulLog (p x) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
          negMulLog_nonneg (h0 x) (hle1 x)

/-- **Heavy mass.** Under the hypotheses of `sum_light_le`, the points of weight `≥ δ` carry mass
at least `1 - H(p) / log (1/δ)`. -/
theorem sum_heavy_ge {ι : Type*} [Fintype ι] {p : ι → ℝ} (h0 : ∀ x, 0 ≤ p x)
    (h1 : ∑ x, p x = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - (∑ x, negMulLog (p x)) / log (1 / δ) ≤
      ∑ x ∈ univ.filter (fun x => δ ≤ p x), p x := by
  have hsplit := sum_filter_add_sum_filter_not univ (fun x => p x < δ) p
  simp only [not_lt] at hsplit
  have := sum_light_le h0 h1 hδ0 hδ1
  linarith

/-- **Few heavy points.** At most `1/δ` points have weight `≥ δ`: `δ · #{x | δ ≤ p x} ≤ 1`. -/
theorem card_heavy_le {ι : Type*} [Fintype ι] {p : ι → ℝ} (h0 : ∀ x, 0 ≤ p x)
    (h1 : ∑ x, p x = 1) (δ : ℝ) :
    δ * (univ.filter fun x => δ ≤ p x).card ≤ 1 := by
  calc δ * (univ.filter fun x => δ ≤ p x).card
      = ∑ _x ∈ univ.filter (fun x => δ ≤ p x), δ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ univ.filter (fun x => δ ≤ p x), p x :=
        sum_le_sum fun x hx => (mem_filter.1 hx).2
    _ ≤ ∑ x, p x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => h0 x
    _ = 1 := h1

end Entropy

/-! ## Part E. Pigeonhole on vertex patterns -/

section Pigeonhole

variable {V G : Type*} [Fintype G] [Nonempty G]

/-- **Pigeonhole on patterns.** Let `ws : Fin t → V → G` be `t` assignments, and `S` a set of
vertices whose patterns `(ws r v)_r`, `v ∈ S`, lie in a set of at most `M` tuples. If
`|G|^M < t`, two distinct assignments agree on `S`. -/
theorem exists_ne_eqOn_of_patterns {t M : ℕ} (ws : Fin t → V → G) {S : Set V}
    (hS : ∃ P : Finset (Fin t → G), P.card ≤ M ∧ ∀ v ∈ S, (fun r => ws r v) ∈ P)
    (ht : Fintype.card G ^ M < t) :
    ∃ r r', r ≠ r' ∧ ∀ v ∈ S, ws r v = ws r' v := by
  classical
  obtain ⟨P, hPM, hSP⟩ := hS
  have hcard : Fintype.card (P → G) < Fintype.card (Fin t) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right Fintype.card_pos hPM) ht
  obtain ⟨r, r', hne, hrr'⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r (p : P) => p.1 r) hcard
  exact ⟨r, r', hne, fun v hv => congrFun hrr' ⟨_, hSP v hv⟩⟩

/-- **Far assignments are few.** If moreover any two distinct `ws r` differ on more than `κ`
vertices and `S` has at least `|V| - κ` vertices, then `t ≤ |G|^M`. -/
theorem le_pow_of_far [Fintype V] [DecidableEq G] {t M κ : ℕ} (ws : Fin t → V → G)
    {S : Finset V}
    (hS : ∃ P : Finset (Fin t → G), P.card ≤ M ∧ ∀ v ∈ S, (fun r => ws r v) ∈ P)
    (hfar : ∀ r r', r ≠ r' → κ < (univ.filter fun v => ws r v ≠ ws r' v).card)
    (hSc : Fintype.card V - κ ≤ S.card) : t ≤ Fintype.card G ^ M := by
  classical
  by_contra ht
  obtain ⟨r, r', hne, hrr'⟩ :=
    exists_ne_eqOn_of_patterns ws (S := (S : Set V)) hS (not_le.1 ht)
  have hsub : (univ.filter fun v => ws r v ≠ ws r' v) ⊆ Sᶜ := by
    intro v hv
    rw [mem_compl]
    intro hvS
    exact (mem_filter.1 hv).2 (hrr' v hvS)
  have h1 := card_le_card hsub
  rw [card_compl] at h1
  have h2 := hfar r r' hne
  omega

end Pigeonhole

/-! ## Part F. Steps 3 and 4 together: entropy of the pattern law -/

section Combined

open Real

variable {V G : Type*} [Fintype V] [DecidableEq G]

/-- The empirical law of the patterns of `ws`: the fraction of the vertices `v` whose pattern
`(ws r v)_r` is `q`. -/
noncomputable def patternLaw {t : ℕ} (ws : Fin t → V → G) (q : Fin t → G) : ℝ :=
  ((univ.filter fun v => (fun r => ws r v) = q).card : ℝ) / Fintype.card V

theorem patternLaw_nonneg {t : ℕ} (ws : Fin t → V → G) (q : Fin t → G) :
    0 ≤ patternLaw ws q := by
  unfold patternLaw
  positivity

/-- The pattern law has total mass `1`. -/
theorem sum_patternLaw [Nonempty V] [Fintype G] {t : ℕ} (ws : Fin t → V → G) :
    ∑ q, patternLaw ws q = 1 := by
  unfold patternLaw
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _, card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- **Far-apart assignments with a low-entropy pattern law are few.** Let `ws : Fin t → V → G`
be assignments, any two distinct ones differing on more than `κ` vertices, and let `H` be the
entropy of their pattern law. If `|V| H / log (1/δ) ≤ κ` for some `0 < δ < 1`, then
`t ≤ |G|^⌊1/δ⌋`: the vertices of heavy pattern (weight `≥ δ`) have at most `1/δ` patterns
(`card_heavy_le`) and all but `|V| H / log (1/δ)` vertices (`sum_heavy_ge`), and
`le_pow_of_far` applies to them. -/
theorem le_pow_of_entropy [Nonempty V] [Fintype G] [Nonempty G] {t κ : ℕ} (ws : Fin t → V → G)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfar : ∀ r r', r ≠ r' → κ < (univ.filter fun v => ws r v ≠ ws r' v).card)
    (hκ : (Fintype.card V : ℝ) * ((∑ q, negMulLog (patternLaw ws q)) / log (1 / δ)) ≤ κ) :
    t ≤ Fintype.card G ^ ⌊1 / δ⌋₊ := by
  set P := univ.filter fun q => δ ≤ patternLaw ws q with hP
  set S := univ.filter fun v => (fun r => ws r v) ∈ P with hS
  have hPcard : P.card ≤ ⌊1 / δ⌋₊ := by
    apply Nat.le_floor
    have := card_heavy_le (patternLaw_nonneg ws) (sum_patternLaw ws) δ
    rw [le_div_iff₀ hδ0]
    linarith
  have hScard : S.card = ∑ q ∈ P, (univ.filter fun v => (fun r => ws r v) = q).card := by
    rw [card_eq_sum_card_fiberwise (s := S) (t := P) (f := fun v => fun r => ws r v)
      fun v hv => (mem_filter.1 hv).2]
    refine sum_congr rfl fun q hq => ?_
    congr 1
    ext v
    simp only [S, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
  have hSsum : ∑ q ∈ P, patternLaw ws q = (S.card : ℝ) / Fintype.card V := by
    unfold patternLaw
    rw [← sum_div, ← Nat.cast_sum, hScard]
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hmass := sum_heavy_ge (patternLaw_nonneg ws) (sum_patternLaw ws) hδ0 hδ1
  rw [← hP, hSsum, le_div_iff₀ hN] at hmass
  have hreal : (Fintype.card V : ℝ) ≤ S.card + κ := by nlinarith
  have hnat : Fintype.card V ≤ S.card + κ := by exact_mod_cast hreal
  exact le_pow_of_far ws (S := S) ⟨P, hPcard, fun v hv => (mem_filter.1 hv).2⟩ hfar
    (by omega)

end Combined

/-! ## Part G. Stars, repairs and the erased bit -/

section Star

variable {n m : ℕ}

/-- The constraints incident to a vertex `i` (the paper's `E_i`): those whose scope contains
`i`, at one position or more. -/
def incident (W : Fin m → Fin 3 → Fin n) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun c => ∃ r, W c r = i

theorem mem_incident {W : Fin m → Fin 3 → Fin n} {i : Fin n} {c : Fin m} :
    c ∈ incident W i ↔ ∃ r, W c r = i := by
  simp [incident]

/-- The incident sets of `i` and `k` are disjoint when no scope contains both vertices. -/
theorem disjoint_incident {W : Fin m → Fin 3 → Fin n} {i k : Fin n}
    (h : ∀ c r s, W c r = i → W c s ≠ k) : Disjoint (incident W i) (incident W k) := by
  rw [Finset.disjoint_left]
  intro c hi hk
  obtain ⟨r, hr⟩ := mem_incident.1 hi
  obtain ⟨s, hs⟩ := mem_incident.1 hk
  exact h c r s hr hs

end Star

section Repair

variable {G : Type*} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **Repair.** Vertex `i` repairs `y` if `y` is possible off `E_i`: erasing the outputs of
the constraints incident to `i` makes `y` possible. -/
def Repairs (W : Fin m → Fin 3 → Fin n) (i : Fin n) (y : Fin m → G) : Prop :=
  PossibleOff W (incident W i) y

/-- **The star bound** (a hypothesis, never postulated): for every impossible word `y`, every
finite set of vertices that repair `y` has at most `K` elements. -/
def StarBound (G : Type*) [Group G] (W : Fin m → Fin 3 → Fin n) (K : ℕ) : Prop :=
  ∀ y : Fin m → G, y ∉ Set.range (hostMap W) →
    ∀ R : Finset (Fin n), (∀ i ∈ R, Repairs W i y) → R.card ≤ K

/-- The star bound always holds with `K = n`, so it is a hypothesis about the size of `K`
(independent of `n` in the paper), never a contradictory one. -/
theorem starBound_self : StarBound G W n :=
  fun _ _ R _ => (card_le_univ R).trans_eq (Fintype.card_fin n)

/-- A possible word is repaired by every vertex: the star bound constrains impossible words
only. -/
theorem repairs_of_mem_range {y : Fin m → G} (hy : y ∈ Set.range (hostMap W)) (i : Fin n) :
    Repairs W i y :=
  possibleOff_of_mem_range hy _

/-- Possibility off `E` depends only on the coordinates off `E`. -/
theorem possibleOff_congr {E : Finset (Fin m)} {y y' : Fin m → G}
    (h : ∀ c, c ∉ E → y c = y' c) : PossibleOff W E y ↔ PossibleOff W E y' := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, fun c hc => (hz c hc).trans (h c hc)⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, fun c hc => (hz c hc).trans (h c hc).symm⟩

/-- **Patching at two vertices.** If `w` is correct for an impossible `y` off `E_i` and `w'`
off `E_k`, and no scope contains both `i` and `k`, a path of the scope graph on
the disagreement set joins a disagreement vertex of a constraint at `i` to one at `k`. -/
theorem exists_reachable_incident {y : Fin m → G} (hy : y ∉ Set.range (hostMap W)) {i k : Fin n}
    (hik : ∀ c r s, W c r = i → W c s ≠ k) {w w' : Fin n → G}
    (hw : CorrectOff W (incident W i) y w) (hw' : CorrectOff W (incident W k) y w') :
    ∃ c ∈ incident W i, ∃ c' ∈ incident W k, ∃ r r', W c r ∈ disagree w w' ∧
      W c' r' ∈ disagree w w' ∧
      (scopeGraph W (disagree w w')).Reachable (W c r) (W c' r') :=
  exists_reachable hy hw hw' (disjoint_incident hik)

end Repair

section Bit

variable {G : Type*} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m}

/-- The completion set of a visible tuple `u` at the root `j`: the `h` with
`extRoot j u h ∈ Im F_H`. -/
def completions (W : Fin m → Fin 3 → Fin n) (j : Fin m) (u : {c // c ≠ j} → G) : Set G :=
  {h | extRoot j u h ∈ Set.range (hostMap W)}

/-- The masked completion set at a vertex `i`: the `h` such that `extRoot j u h` is possible off
`E_i`, i.e. such that `i` repairs `extRoot j u h`. -/
def maskedCompletions (W : Fin m → Fin 3 → Fin n) (j : Fin m) (i : Fin n)
    (u : {c // c ≠ j} → G) : Set G :=
  {h | Repairs W i (extRoot j u h)}

/-- The masked visible data at `i`: the outputs off `E_i ∪ {j}`. -/
def maskVis (W : Fin m → Fin 3 → Fin n) (j : Fin m) (i : Fin n) (u : {c // c ≠ j} → G) :
    {c : Fin m // c ≠ j ∧ c ∉ incident W i} → G :=
  fun c => u ⟨c.1, c.2.1⟩

/-- The masked completion set is a function of the masked visible data. -/
theorem maskedCompletions_congr {i : Fin n} {u u' : {c // c ≠ j} → G}
    (h : maskVis W j i u = maskVis W j i u') :
    maskedCompletions W j i u = maskedCompletions W j i u' := by
  ext x
  refine possibleOff_congr fun c hc => ?_
  by_cases hcj : c = j
  · subst hcj
    simp
  · rw [extRoot_of_ne _ _ hcj, extRoot_of_ne _ _ hcj]
    exact congrFun h ⟨c, hcj, hc⟩

/-- Every completion survives the masking. -/
theorem completions_subset_masked (u : {c // c ≠ j} → G) (i : Fin n) :
    completions W j u ⊆ maskedCompletions W j i u :=
  fun _ h => possibleOff_of_mem_range h _

/-- For a tuple with the single completion `g`, every other `h` gives an impossible word. -/
theorem extRoot_not_mem_range {u : {c // c ≠ j} → G} {g h : G}
    (hu : completions W j u = {g}) (hh : h ≠ g) :
    extRoot j u h ∉ Set.range (hostMap W) := by
  intro hmem
  have : h ∈ completions W j u := hmem
  rw [hu] at this
  exact hh this

/-- **(a) Few vertices lose uniqueness.** Under the star bound with constant `K`, if `u` has the
single completion `g`, every finite set of vertices `i` whose masked completion set is not
`{g}` has at most `(|G| - 1) K` elements: such an `i` repairs `extRoot j u h` for some
`h ≠ g` (the value `g` always stays), an impossible word with at most `K` repairing vertices. -/
theorem card_le_of_masked_ne [Fintype G] {K : ℕ} (hK : StarBound G W K)
    {u : {c // c ≠ j} → G} {g : G} (hu : completions W j u = {g}) {R : Finset (Fin n)}
    (hR : ∀ i ∈ R, maskedCompletions W j i u ≠ {g}) :
    R.card ≤ (Fintype.card G - 1) * K := by
  classical
  have hg : g ∈ completions W j u := by
    rw [hu]
    exact Set.mem_singleton g
  have hsub : R ⊆ (univ.erase g).biUnion fun h =>
      R.filter fun i => h ∈ maskedCompletions W j i u := by
    intro i hi
    obtain ⟨h, hh, hne⟩ : ∃ h ∈ maskedCompletions W j i u, h ≠ g := by
      by_contra hno
      push Not at hno
      exact hR i hi (Set.eq_singleton_iff_unique_mem.2
        ⟨completions_subset_masked u i hg, hno⟩)
    exact mem_biUnion.2 ⟨h, mem_erase.2 ⟨hne, mem_univ h⟩, mem_filter.2 ⟨hi, hh⟩⟩
  have hcard : (univ.erase g).card = Fintype.card G - 1 := by
    rw [card_erase_of_mem (mem_univ g), card_univ]
  calc R.card ≤ _ := card_le_card hsub
    _ ≤ (univ.erase g).card * K := card_biUnion_le_card_mul _ _ _ fun h hh =>
        hK _ (extRoot_not_mem_range hu (mem_erase.1 hh).1) _ fun i hi => (mem_filter.1 hi).2
    _ = (Fintype.card G - 1) * K := by rw [hcard]

/-- The majority vote over `S`: `true` iff more than half of the votes `v i`, `i ∈ S`, are
`true`. -/
def majority {ι : Type*} (S : Finset ι) (v : ι → Bool) : Bool :=
  decide (S.card < 2 * (S.filter fun i => v i = true).card)

/-- **(b) Majority of masked predictors.** Under the star bound with constant `K`, let `S` be a
set of more than `2 (|G| - 1) K` vertices, and `P i` a predictor that reads only the masked
visible data at `i` and returns `b g'` whenever the masked completion set is `{g'}` (nothing is
assumed otherwise). Then, for every visible tuple `u` with the single completion `g`, the
majority of the `P i`, `i ∈ S`, is `b g`. The set `S` does not depend on `u`. -/
theorem majority_eq [Fintype G] {K : ℕ} (hK : StarBound G W K) {S : Finset (Fin n)}
    (hS : 2 * ((Fintype.card G - 1) * K) < S.card) (b : G → Bool)
    (P : (i : Fin n) → ({c : Fin m // c ≠ j ∧ c ∉ incident W i} → G) → Bool)
    (hP : ∀ i ∈ S, ∀ u g', maskedCompletions W j i u = {g'} → P i (maskVis W j i u) = b g')
    {u : {c // c ≠ j} → G} {g : G} (hu : completions W j u = {g}) :
    majority S (fun i => P i (maskVis W j i u)) = b g := by
  classical
  have hbad := card_le_of_masked_ne hK hu (R := S.filter fun i =>
    maskedCompletions W j i u ≠ {g}) fun i hi => (mem_filter.1 hi).2
  have hgood : ∀ i ∈ S, i ∉ S.filter (fun i => maskedCompletions W j i u ≠ {g}) →
      P i (maskVis W j i u) = b g := by
    intro i hi hib
    refine hP i hi u g ?_
    by_contra hne
    exact hib (mem_filter.2 ⟨hi, hne⟩)
  unfold majority
  cases hb : b g
  · have hsub : (S.filter fun i => P i (maskVis W j i u) = true) ⊆
        S.filter (fun i => maskedCompletions W j i u ≠ {g}) := by
      intro i hi
      rw [mem_filter] at hi
      by_contra hib
      rw [hgood i hi.1 hib, hb] at hi
      exact Bool.false_ne_true hi.2
    have := card_le_card hsub
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  · have hsub : (S.filter fun i => ¬ P i (maskVis W j i u) = true) ⊆
        S.filter (fun i => maskedCompletions W j i u ≠ {g}) := by
      intro i hi
      rw [mem_filter] at hi
      by_contra hib
      exact hi.2 (by rw [hgood i hi.1 hib, hb])
    have h1 := card_le_card hsub
    have h2 := card_filter_add_card_filter_not (s := S)
      (fun i => P i (maskVis W j i u) = true)
    simp only [decide_eq_true_eq]
    omega

/-- **(c) The bridge.** If the visible tuple of `F_H(update x i a)` has the completion `h`, then
`i` repairs `extRoot j (visible W j x) h`: off `E_i` the outputs of `x` and of
`update x i a` coincide. -/
theorem repairs_of_update (x : Fin n → G) (i : Fin n) (a : G) {h : G}
    (hh : extRoot j (visible W j (Function.update x i a)) h ∈ Set.range (hostMap W)) :
    Repairs W i (extRoot j (visible W j x) h) := by
  obtain ⟨z, hz⟩ := hh
  refine ⟨z, fun c hc => ?_⟩
  rw [hz]
  by_cases hcj : c = j
  · subst hcj
    simp
  · rw [extRoot_of_ne _ _ hcj, extRoot_of_ne _ _ hcj]
    have hci : ∀ r, W c r ≠ i := fun r hr => hc (mem_incident.2 ⟨r, hr⟩)
    simp only [visible, hostMap_apply, Function.update_of_ne (hci _)]

/-- **(c) The bridge, with the unique completion.** If the visible tuple of `F_H(x)` has the
single completion `g = F_H(x)_j` and that of `F_H(update x i a)` has a completion `h ≠ g`, then
`extRoot j (visible W j x) h` is impossible and `i` repairs it. -/
theorem impossible_and_repairs_of_update {x : Fin n → G}
    (hx : completions W j (visible W j x) = {hostMap W x j}) {i : Fin n} {a h : G}
    (hne : h ≠ hostMap W x j)
    (hh : extRoot j (visible W j (Function.update x i a)) h ∈ Set.range (hostMap W)) :
    extRoot j (visible W j x) h ∉ Set.range (hostMap W) ∧
      Repairs W i (extRoot j (visible W j x) h) :=
  ⟨extRoot_not_mem_range hx hne, repairs_of_update x i a hh⟩

/-- **(c) Few ambiguous directions.** Under the star bound with constant `K`, if the visible
tuple of `F_H(x)` has a single completion, every finite set of directions `i` such that some
`update x i a` has a visible tuple with a completion `h ≠ F_H(x)_j` has at most `(|G| - 1) K`
elements. -/
theorem card_directions_le [Fintype G] {K : ℕ} (hK : StarBound G W K) {x : Fin n → G}
    (hx : completions W j (visible W j x) = {hostMap W x j}) {R : Finset (Fin n)}
    (hR : ∀ i ∈ R, ∃ a h, h ≠ hostMap W x j ∧
      extRoot j (visible W j (Function.update x i a)) h ∈ Set.range (hostMap W)) :
    R.card ≤ (Fintype.card G - 1) * K := by
  refine card_le_of_masked_ne hK hx fun i hi heq => ?_
  obtain ⟨a, h, hne, hh⟩ := hR i hi
  have : h ∈ maskedCompletions W j i (visible W j x) := repairs_of_update x i a hh
  rw [heq] at this
  exact hne this

end Bit

/-! ## Part H. The same statements on the promise of `UniqueBit` -/

section Promise

variable {G : Type} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m}

/-- The completion set is `{g}` iff `u` lies in the promise `Π` of `UniqueBit` with completion
`g`. -/
theorem completions_eq_singleton_iff {u : {c // c ≠ j} → G} {g : G} :
    completions W j u = {g} ↔ ∃ hu : u ∈ uniquePromise W j, completion hu = g := by
  constructor
  · intro h
    have hg : g ∈ completions W j u := by
      rw [h]
      exact Set.mem_singleton g
    have hu : u ∈ uniquePromise W j := ⟨g, hg, fun x hx => by
      have : x ∈ completions W j u := hx
      rwa [h] at this⟩
    exact ⟨hu, (completion_unique hu hg).symm⟩
  · rintro ⟨hu, rfl⟩
    ext x
    exact ⟨completion_unique hu, fun hx => hx ▸ completion_spec hu⟩

/-- On the promise, the completion set is the singleton of the completion. -/
theorem completions_eq_completion {u : {c // c ≠ j} → G} (hu : u ∈ uniquePromise W j) :
    completions W j u = {completion hu} :=
  completions_eq_singleton_iff.2 ⟨hu, rfl⟩

/-- **(b) on the promise.** The majority of the masked predictors over `S` returns the bit of the
completion on every `u ∈ Π`. -/
theorem majority_eq_completion [Fintype G] {K : ℕ} (hK : StarBound G W K) {S : Finset (Fin n)}
    (hS : 2 * ((Fintype.card G - 1) * K) < S.card) (b : G → Bool)
    (P : (i : Fin n) → ({c : Fin m // c ≠ j ∧ c ∉ incident W i} → G) → Bool)
    (hP : ∀ i ∈ S, ∀ u g', maskedCompletions W j i u = {g'} → P i (maskVis W j i u) = b g')
    (u : {c // c ≠ j} → G) (hu : u ∈ uniquePromise W j) :
    majority S (fun i => P i (maskVis W j i u)) = b (completion hu) :=
  majority_eq hK hS b P hP (completions_eq_completion hu)

/-- **(c) on the promise.** If the visible tuple of `F_H(x)` lies in `Π`, at most `(|G| - 1) K`
directions `i` allow an update whose visible tuple has a completion other than `F_H(x)_j`. -/
theorem card_directions_le_of_promise [Fintype G] {K : ℕ} (hK : StarBound G W K)
    {x : Fin n → G} (hx : visible W j x ∈ uniquePromise W j) {R : Finset (Fin n)}
    (hR : ∀ i ∈ R, ∃ a h, h ≠ hostMap W x j ∧
      extRoot j (visible W j (Function.update x i a)) h ∈ Set.range (hostMap W)) :
    R.card ≤ (Fintype.card G - 1) * K :=
  card_directions_le hK (completions_eq_singleton_iff.2 ⟨hx, completion_visible hx⟩) hR

end Promise

end RepairBound

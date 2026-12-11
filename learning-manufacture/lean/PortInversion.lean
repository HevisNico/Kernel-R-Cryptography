import RepairBound
import WordGauge
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Port inversion: from bits at the ports to exact inversion on the same host

Formalises the deterministic and finite parts of the note on exact inversion through the ports
(after HOST-MAP §§1.12, 1.13 and 3.6). The note proposes the converse of `UniqueBit.lean` on random
ordered hosts: on a host with three properties, A (one-touch expansion and packing), B (few
variables sharing two constraints with one other variable) and C (propagation from the three-to-one
sites), a deterministic reduction enumerates every witness of a word of the host map
`F_H = hostMap W` (`HostMap.lean`) over `A₅` from predictors of the planted bit of HOST-MAP §1.13 at
the minority ports. The reduction rests on a star-deletion lemma (§1), an operation at a
three-to-one site whose fourth output is readable and splits the fibre (§2), a short splitting path
(§3), a finite check that the `60` answers at a site determine its value, an exact rounded recursion
that controls the propagation (§5), and a count of unavailable ports (§6). Those parts are proved
here. The properties A–C of random hosts, the probabilistic arguments and every circuit statement
stay on paper; the parts of A and B that the proofs use enter as hypotheses.

Setting. `G` is a group and `W : Fin m → Fin 3 → Fin n` are the scopes of a host, with positions
`0, 1, 2`. From `RepairBound.lean`: `incident W i` is the star `N(i)`, `CorrectOff W E y w` says
`F_H(w)_c = y_c` for every `c ∉ E`, `disagree w w'` is the disagreement set and `scopeGraph W D` the
scope graph on `D`. `BFree W i` says that no variable `v ≠ i` lies in two distinct constraints of
`N(i)` (`i` is outside B). `OneTouchExpansion W κ` says that every nonempty set `U` of at most `κ`
variables has more than `|U|` constraints with exactly one position in `U` (the expansion half of A,
with `κ` for the paper's `κ n`). `StarEq W i y` says that every `w` correct for `y` off `N(i)` is
`z[i ← w_i]` for some witness `z` of `y`; by `starEq_iff` it is the set equality of §1.

A left site `i` with minority line `c₀` (`LeftSite W i c₀`) fills position `2` of `c₀` and position
`0` of every other constraint of its star, each time at that position only; a right site
(`RightSite`) fills position `0` of `c₀` and position `2` of the others. The letters are
`letterL d x h = d x⁻¹ h x` and `letterR d x h = x h x⁻¹ d`. The left operation multiplies on the
left by `h` the visible outputs of `N(i)` off `c₀` (`mutVisL`), and the mutated word with fourth
letter `ℓ` is `extRoot c₀ (mutVisL W i c₀ h y) ℓ` (`TwoWorlds.extRoot`); the right operation
`mutVisR` multiplies on the right. For a finite group with decidable equality, `fibre W y` is the
finite set of witnesses of `y`; an operation `(b, i, c₀, h, ℓ) : Op G n m` acts on words by `opWord`
and on seeds by `opSeed` (`z_i ← h z_i` if `b = true`, `z_i ← z_i h` otherwise).
`GoodSite W allowed y b i c₀` says that `i` is allowed, is a left (`b = true`) or right site with
minority line `c₀` and at least one majority line, and satisfies `StarEq W i y`; `y` is `Settled`
when all its witnesses agree at every good site.

On `A₅` (`WordGauge.A5`, with the product of `Equiv.Perm`, `(σ τ)(i) = σ(τ(i))`), `bitA5` is the
planted bit of `WordGauge.lean`: the table
`010111011111000101100111000010011010010011101011011100001000` read in the lexicographic order
`evenLex` of the one-line notations of the even permutations. The finite check runs on codes:
`permCode σ = σ(0) + 5 σ(1) + 25 σ(2) + 125 σ(3) + 625 σ(4)`, `mulCode` is the product on codes,
`codeList` lists the `60` codes in the order of `evenLex` (`codeList_eq`) and `bitCode` reads the
bit from a mask on codes.

For §5, `roundStep M` is one rounded round with denominator `M`,
`(X, Y) ↦ (⌊M (V + 4 B³)/D⌋, ⌊M V/D⌋)` with `B = M² - X Y`, `U = 2 B + M² - X²`, `D = 27 M⁶` and
`V = D - U³`, started at `roundStart M = (⌊4M/27⌋, 0)`; `realStep` is the message recursion
`f(x, y) = (1 - a³ + (4/27) b₀³, 1 - a³)` with `b₀ = 1 - x y` (`bArg`) and `a = (2 b₀ + 1 - x²)/3`
(`aArg`), started at `(4/27, 0)`.

Main results
1. Star deletion (§1). `correctOff_update` : a witness changed at `i` is correct off `N(i)`.
   **`eq_update_of_correctOff`** : if `i` is outside B, the host has one-touch expansion up to `κ`,
   `w` is correct for `y` off `N(i)`, `z` is a witness of `y` and `|{v ≠ i | z_v ≠ w_v}| ≤ κ`, then
   `w = z[i ← w_i]` (`eq_of_ne_of_correctOff`: every line meeting the difference `U` exactly once
   lies in `N(i)`, by `RepairBound.hostMap_ne_of_oneTouch`, and more than `|U|` of them put a
   variable of `U` in two lines of `N(i)`). `starEq_iff`; `starEq_of_near` : `StarEq W i y` once
   every `w` correct off `N(i)` lies within `κ` of a witness off `i`. **`exists_witness_of_patch`**
   : for `w_i` correct for `y` off `N(i)` and `w_l` off `N(l)`, with disjoint stars and no path of
   the scope graph on the disagreement set `S` from an `S`-vertex of `N(i)` to one of `N(l)`, the
   patch (`RepairBound.hostMap_piecewise`) is a witness of `y` that differs from `w_i` only inside
   `S`; **`exists_eq_update_of_patch`** : if moreover `i` is outside B and `|S| ≤ κ`, then `w_i` is
   a witness changed at `i` only, so it is not a counterexample at `i`. `card_disagree_lt` : a
   nonempty `S` with `|S| ≤ κ` has `|S| < |N(i)| + |N(l)|`, so `|S| ≤ 7` for two stars of four
   lines.
2. The operation (§2). `hostMap_update_first`, `hostMap_update_last` : under `z_i ← h z_i` a
   majority output `d'` becomes `h d'` and the minority output `d` becomes `d z_i⁻¹ h z_i`;
   `hostMap_update_last_right`, `hostMap_update_first_right` : under `z_i ← z_i h`, `d' h` and
   `z_i h z_i⁻¹ d`; `hostMap_mutL`, `hostMap_mutR`. **`witnesses_mutL`**, `witnesses_mutR` : under
   `StarEq W i y` and one majority line, the witnesses of the mutated word with fourth letter `ℓ`
   are exactly the mutations of the witnesses of `y` whose letter is `ℓ`; with
   `update_mulL_injective`, `update_mulR_injective`, a bijection. `completions_mutL`,
   `completions_mutR` : the honest completions of the erased minority output
   (`RepairBound.completions`) are the letters of the witnesses of `y`. **`exists_conj_ne`** : if
   the centre is trivial and `x ≠ x'`, some `h` has `x⁻¹ h x ≠ x'⁻¹ h x'`; `center_A5`,
   `exists_conj_ne_A5`; `exists_letterL_ne`, `exists_letterR_ne`; `exists_split` : a designated `z₀`
   stays in a proper sub-fibre; **`exists_opWord_split`** : at a good site where two witnesses
   differ, some operation keeps the mutation of any designated witness among the new witnesses and
   strictly decreases the fibre.
3. Paths (§3). **`exists_path`**, `exists_path_le` (abstract) : if at every node that is not `Done`
   some operation strictly decreases the finite fibre and keeps the image of a designated element,
   then from a fibre of size at most `K` at most `K - 1` operations reach a `Done` node whose fibre
   holds the image of the designated element. `fibre_opWord`; **`exists_settling_path`** : over a
   group with trivial centre, for every witness `z` of `y`, fewer than `|F_H⁻¹(y)|` operations reach
   a settled word with the descendant of `z` among its witnesses. `mem_uniquePromise_mutL`,
   `mem_uniquePromise_mutR`, **`settled_mem_uniquePromise`** : at every good site of a settled word
   and for every `h`, the mutated visible tuple lies in the unique-completion promise `Π` of
   `UniqueBit.lean`, and its completion is the letter of any witness.
4. The code check (finite, `A₅`). `permCode_mul`, `permCode_injective`, `codeA5_mem`,
   `bitA5_eq_bitCode` and `exists_codeA5_eq` (from `|A₅| = 60`) transfer the kernel checks
   `checkLeft_eq`, `checkRight_eq` over the `3540` pairs `(d, g)` with `g ≠ 1` to
   `exists_bit_ne_left` (`b(d k g) ≠ b(d g k)` for some `k`) and `exists_bit_ne_right`
   (`b(k g d) ≠ b(g k d)`). **`exists_bitA5_letterL_ne`** : for every `d` and every `x ≠ x'`, the
   words `h ↦ b(d x⁻¹ h x)` and `h ↦ b(d x'⁻¹ h x')` differ; **`exists_bitA5_letterR_ne`** : the
   same for `h ↦ b(x h x⁻¹ d)`. `bitA5_letterL_injective`, `bitA5_letterR_injective` : the `60`
   answers determine the value at the site.
5. Propagation (§5). **`roundStep_iterate_95`** : with `M = 10⁹`, the 95th rounded round is
   `(999999791, 999999751)`, in exact integer arithmetic. `cube_compare`, `realStep_mono` : `f` is
   monotone in both arguments on `[0, 1]²` (since `a ≥ 2 b₀/3`); `realStep_mem`; `roundStep_le` :
   one rounded round stays below `f`; **`roundStep_iterate_le`** : `X_r/M ≤ x_r` and `Y_r/M ≤ y_r`
   for every `r` and every `M > 0`; **`realStep_iterate_95`** : `x₉₅ ≥ 999999791/10⁹` and
   `y₉₅ ≥ 999999751/10⁹`. `realStep_error` : if both arguments are at least `1 - e`, both outputs
   are at least `1 - 8 e³`.
6. Ports (§6). `card_filter_mem_le`, **`card_sites_le`** : if every site of `S₀` is a left or right
   site with minority line `μ i`, the sites whose minority line lies in a set `P` of ports number at
   most `2 |P|`; `card_minority_le` : a line is the minority line of at most two sites.

Comparison with the paper
- §1 is read on positions: a line meets `U` exactly once if `∃! r, W c r ∈ U`, as in
  `RepairBound.lean`; for scopes of three distinct variables this is the paper's reading. The
  expansion is a hypothesis on sets of at most `κ` variables (the paper's `κ n`) and `BFree` is
  "outside B" at the one site used. The lemma holds for every word `y`, honest or not, and needs no
  bound on the star sizes. In `exists_eq_update_of_patch` the separation of the components is a
  hypothesis; the paper derives it from the primal distance `> 12` and the bound on `|S|`.
- §2: the paper's site is first three times and last once (or the mirror); the bijection uses one
  majority line only, so the counts are not needed. The right letter is `(z_i h z_i⁻¹) d`, as in the
  paper. The two protected lines and the generation of `A₅` by the visible values are not modelled:
  the guaranteed answers are stated with the promise `Π` of `UniqueBit.lean`, and the sites kept
  away from the protected lines can be encoded in the free predicate `allowed` of `GoodSite`.
- §3: `exists_settling_path` is the existential path of the completeness proof, with `|F_H⁻¹(y)|` in
  place of the packing bound `K` (`exists_path_le` gives `K - 1` once `|F_H⁻¹(y)| ≤ K`); good sites
  are those of the current word, as in the paper. The enumeration of all paths, the oracle calls and
  the filling values are not formalised.
- The code check: the paper uses the usual composition; here `A₅` carries the product of
  `Equiv.Perm`, `(σ τ)(i) = σ(τ(i))`, and one-line notations are `List.ofFn σ`, as in
  `WordGauge.lean`. With the opposite product, `d x⁻¹ h x` reads `x h x⁻¹ d` and the two
  orientations exchange; both are proved, so the separation holds in either convention. Only
  distinctness is proved; the minimum distance `18` in both orientations is not formalised.
- §5: the rounded recursion is proved to stay below the real one, monotonicity being algebraic
  (`a³ - a'³ = (a - a')(a² + a a' + a'²)`). The note's "monotone by coupling" and the reading of
  `x, y` as message probabilities on the incidence tree are not formalised.
- §6: a line is the minority line of at most two sites (a site has its minority line at an extreme
  position), which gives `2 |P|`, sharper than the note's `3 |P|`.

Not formalised
- Property A on random ordered hosts (the expansion constant, the packing bound `K` and the
  separation of witnesses), property B (the `O(log n)` overlapping variables, by counting cycles of
  length four), property C and its robust version, the bound `B₀` on the defective sites with the
  colouring by the `K` groups and the primal-distance argument, local weak convergence,
  concentration and the conditioning on simplicity, the threshold `κ/2` and the constants `R`,
  `D_R`, `ε_*`; the enumeration over the exceptional sites, the propagation from `S₀`, the inversion
  of the path and the final checks, §4 (removing the generation condition), the oracle model at the
  ports, and every statement on circuit size, including the equivalence between image membership and
  the port predictors.

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only
(`roundStep_iterate_95` from `propext` alone); the finite checks use `decide +kernel`. `BFree`,
`OneTouchExpansion`, `StarEq`, `GoodSite` and `Settled` are hypotheses or definitions of
propositions, never postulated.
-/

namespace PortInversion

open Finset HostMap TwoWorlds UniqueBit RepairBound

/-! ## Part A. Star deletion (§1) -/

section Star

variable {G : Type*} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- `i` lies outside the set B: no variable `v ≠ i` lies in the scopes of two distinct constraints
of the star of `i`. -/
def BFree (W : Fin m → Fin 3 → Fin n) (i : Fin n) : Prop :=
  ∀ v, v ≠ i → ∀ c ∈ incident W i, ∀ c' ∈ incident W i,
    (∃ r, W c r = v) → (∃ r, W c' r = v) → c = c'

open Classical in
/-- **One-touch expansion up to `κ`** (property A): every nonempty set `U` of at most `κ`
variables has more than `|U|` constraints with exactly one position in `U`. -/
def OneTouchExpansion (W : Fin m → Fin 3 → Fin n) (κ : ℕ) : Prop :=
  ∀ U : Finset (Fin n), U.Nonempty → U.card ≤ κ →
    U.card < (univ.filter fun c => ∃! r, W c r ∈ U).card

/-- Changing a witness at `i` keeps it correct off the star of `i`. -/
theorem correctOff_update {y : Fin m → G} {z : Fin n → G} (hz : hostMap W z = y) (i : Fin n)
    (t : G) : CorrectOff W (incident W i) y (Function.update z i t) := by
  intro c hc
  have hni : ∀ r, W c r ≠ i := fun r h => hc (mem_incident.2 ⟨r, h⟩)
  rw [← hz]
  exact hostMap_eq_of_scope fun r => Function.update_of_ne (hni r) _ _

/-- **Star deletion, core.** Let `i` lie outside B, let the host have one-touch expansion up to
`κ`, let `w` be correct for `y` off the star of `i` and `z` a witness of `y`, and let at most `κ`
variables `v ≠ i` carry different values in `z` and `w`. Then `w` and `z` agree off `i`. -/
theorem eq_of_ne_of_correctOff [DecidableEq G] {i : Fin n} {κ : ℕ} (hB : BFree W i)
    (hκ : OneTouchExpansion W κ) {y : Fin m → G} {w z : Fin n → G}
    (hw : CorrectOff W (incident W i) y w) (hz : hostMap W z = y)
    (hd : (univ.filter fun v => v ≠ i ∧ z v ≠ w v).card ≤ κ) : ∀ v, v ≠ i → w v = z v := by
  classical
  set U := univ.filter fun v => v ≠ i ∧ z v ≠ w v with hU
  by_contra hne
  push Not at hne
  obtain ⟨v, hvi, hv⟩ := hne
  have hmemU : ∀ u, u ∈ U ↔ u ≠ i ∧ z u ≠ w u := fun u => by simp [hU]
  have hUne : U.Nonempty := ⟨v, (hmemU v).2 ⟨hvi, Ne.symm hv⟩⟩
  have hlt := hκ U hUne hd
  -- every constraint meeting `U` at exactly one position lies in the star of `i`
  have hsub : ∀ c, (∃! r, W c r ∈ U) → c ∈ incident W i := by
    intro c hc
    by_contra hci
    have hni : ∀ r, W c r ≠ i := fun r h => hci (mem_incident.2 ⟨r, h⟩)
    obtain ⟨r, hr, hu⟩ := hc
    refine hostMap_ne_of_oneTouch (w := z) (w' := w) (c := c) (r := r) ((hmemU _).1 hr).2
      (fun s hs => ?_) ((congrFun hz c).trans (hw c hci).symm)
    by_contra hne
    exact hs (hu s ((hmemU _).2 ⟨hni s, hne⟩))
  -- two such constraints sharing a variable of `U` contradict `BFree`
  have hle : (univ.filter fun c => ∃! r, W c r ∈ U).card ≤ U.card := by
    refine card_le_card_of_forall_subsingleton (fun c u => ∃ r, W c r = u) ?_ ?_
    · intro c hc
      obtain ⟨r, hr, -⟩ := (mem_filter.1 hc).2
      exact ⟨W c r, hr, r, rfl⟩
    · intro u hu c₁ hc₁ c₂ hc₂
      exact hB u ((hmemU u).1 hu).1 c₁ (hsub c₁ (mem_filter.1 hc₁.1).2) c₂
        (hsub c₂ (mem_filter.1 hc₂.1).2) hc₁.2 hc₂.2
  omega

/-- **Star deletion** (§1, the final step). Under the hypotheses of `eq_of_ne_of_correctOff`,
`w = z[i ← w_i]`: `w` is a witness of `y` changed at `i` only. -/
theorem eq_update_of_correctOff [DecidableEq G] {i : Fin n} {κ : ℕ} (hB : BFree W i)
    (hκ : OneTouchExpansion W κ) {y : Fin m → G} {w z : Fin n → G}
    (hw : CorrectOff W (incident W i) y w) (hz : hostMap W z = y)
    (hd : (univ.filter fun v => v ≠ i ∧ z v ≠ w v).card ≤ κ) :
    w = Function.update z i (w i) := by
  funext v
  by_cases hv : v = i
  · subst hv
    simp
  · rw [Function.update_of_ne hv]
    exact eq_of_ne_of_correctOff hB hκ hw hz hd v hv

/-- **The star-deletion identity at `i` for `y`**: every assignment correct for `y` off the star
of `i` is a witness of `y` changed at `i` only. -/
def StarEq (W : Fin m → Fin 3 → Fin n) (i : Fin n) (y : Fin m → G) : Prop :=
  ∀ w, CorrectOff W (incident W i) y w → ∃ z, hostMap W z = y ∧ w = Function.update z i (w i)

/-- `StarEq` is the set equality of §1:
`{w | F_H(w) = y off N(i)} = {z[i ← t] | F_H(z) = y, t ∈ G}`. -/
theorem starEq_iff {i : Fin n} {y : Fin m → G} :
    StarEq W i y ↔ {w | CorrectOff W (incident W i) y w} =
      {w | ∃ z t, hostMap W z = y ∧ w = Function.update z i t} := by
  constructor
  · intro h
    ext w
    constructor
    · intro hw
      obtain ⟨z, hz, hwz⟩ := h w hw
      exact ⟨z, _, hz, hwz⟩
    · rintro ⟨z, t, hz, rfl⟩
      exact correctOff_update hz i t
  · intro h w hw
    have : w ∈ {w | ∃ z t, hostMap W z = y ∧ w = Function.update z i t} := h ▸ hw
    obtain ⟨z, t, hz, rfl⟩ := this
    exact ⟨z, hz, by simp⟩

/-- **The identity from a near witness.** If every assignment correct for `y` off the star of `i`
lies within `κ` of a witness, off `i`, then `StarEq W i y` holds at every `i` outside B. -/
theorem starEq_of_near [DecidableEq G] {i : Fin n} {κ : ℕ} (hB : BFree W i)
    (hκ : OneTouchExpansion W κ) {y : Fin m → G}
    (hnear : ∀ w, CorrectOff W (incident W i) y w →
      ∃ z, hostMap W z = y ∧ (univ.filter fun v => v ≠ i ∧ z v ≠ w v).card ≤ κ) :
    StarEq W i y := fun w hw => by
  obtain ⟨z, hz, hd⟩ := hnear w hw
  exact ⟨z, hz, eq_update_of_correctOff hB hκ hw hz hd⟩

/-- **Patching two counterexamples** (§1). Let `w_i` be correct for `y` off the star of `i` and
`w_l` off the star of `l`, with disjoint stars, and let no path of the scope graph on their
disagreement set `S` join an `S`-vertex of the star of `i` to one of the star of `l`. Then the
patch, `w_l` on the components of `S` that meet the star of `i` and `w_i` elsewhere, is a witness
of `y` that differs from `w_i` only inside `S`. -/
theorem exists_witness_of_patch {y : Fin m → G} {i l : Fin n} {wi wl : Fin n → G}
    (hwi : CorrectOff W (incident W i) y wi) (hwl : CorrectOff W (incident W l) y wl)
    (hil : Disjoint (incident W i) (incident W l))
    (hsep : ∀ c ∈ incident W i, ∀ c' ∈ incident W l, ∀ r r', W c r ∈ disagree wi wl →
      W c' r' ∈ disagree wi wl →
      ¬ (scopeGraph W (disagree wi wl)).Reachable (W c r) (W c' r')) :
    ∃ z, hostMap W z = y ∧ ∀ v, z v ≠ wi v → v ∈ disagree wi wl := by
  classical
  set C : Set (Fin n) := {v | v ∈ disagree wi wl ∧ ∃ c ∈ incident W i, ∃ r,
    W c r ∈ disagree wi wl ∧ (scopeGraph W (disagree wi wl)).Reachable (W c r) v} with hC
  refine ⟨C.piecewise wl wi, hostMap_piecewise hwi hwl hil ?_ ?_ ?_, fun v hv => ?_⟩
  · rintro u v ⟨-, c, hc, r, hr, hreach⟩ huv
    exact ⟨huv.2.2.1, c, hc, r, hr, hreach.trans huv.reachable⟩
  · intro c hc r hr
    exact ⟨hr, c, hc, r, hr, SimpleGraph.Reachable.refl _⟩
  · rintro c' hc' r' ⟨hr', c, hc, r, hr, hreach⟩
    exact hsep c hc c' hc' r r' hr hr' hreach
  · by_cases hvC : v ∈ C
    · exact hvC.1
    · simp [Set.piecewise, hvC] at hv

/-- **Two counterexamples of one colour are impossible** (§1). Under the hypotheses of
`exists_witness_of_patch`, if moreover `i` lies outside B, the host has one-touch expansion up to
`κ` and the disagreement set of `w_i`, `w_l` has at most `κ` elements, then `w_i` is a witness of
`y` changed at `i` only: it is not a counterexample at `i`. -/
theorem exists_eq_update_of_patch [DecidableEq G] {y : Fin m → G} {i l : Fin n} {κ : ℕ}
    (hB : BFree W i) (hκ : OneTouchExpansion W κ) {wi wl : Fin n → G}
    (hwi : CorrectOff W (incident W i) y wi) (hwl : CorrectOff W (incident W l) y wl)
    (hil : Disjoint (incident W i) (incident W l))
    (hsep : ∀ c ∈ incident W i, ∀ c' ∈ incident W l, ∀ r r', W c r ∈ disagree wi wl →
      W c' r' ∈ disagree wi wl →
      ¬ (scopeGraph W (disagree wi wl)).Reachable (W c r) (W c' r'))
    (hS : (univ.filter fun v => wi v ≠ wl v).card ≤ κ) :
    ∃ z, hostMap W z = y ∧ wi = Function.update z i (wi i) := by
  classical
  obtain ⟨z, hz, hzS⟩ := exists_witness_of_patch hwi hwl hil hsep
  refine ⟨z, hz, eq_update_of_correctOff hB hκ hwi hz (le_trans (card_le_card ?_) hS)⟩
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  exact hzS v hv.2

/-- **The disagreement bound** (§1): if the disagreement set `S` of `w` (correct off `E`) and `w'`
(correct off `E'`) is nonempty with at most `κ` elements, one-touch expansion up to `κ` gives
`|S| < |E| + |E'|`; for two stars of four constraints, `|S| ≤ 7`. -/
theorem card_disagree_lt [DecidableEq G] {y : Fin m → G} {E E' : Finset (Fin m)}
    {w w' : Fin n → G} {κ : ℕ} (hκ : OneTouchExpansion W κ) (hw : CorrectOff W E y w)
    (hw' : CorrectOff W E' y w')
    (hne : (univ.filter fun v => w v ≠ w' v).Nonempty)
    (hS : (univ.filter fun v => w v ≠ w' v).card ≤ κ) :
    (univ.filter fun v => w v ≠ w' v).card < E.card + E'.card := by
  classical
  refine lt_of_lt_of_le (hκ _ hne hS) (card_le_of_existsUnique hw hw' fun c hc => ?_)
  have h := (mem_filter.1 hc).2
  simpa [disagree] using h

end Star

/-! ## Part B. The operation at a three-to-one site (§2) -/

section Operation

variable {G : Type*} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **A left site** with minority line `c₀`: `i` fills position `2` of `c₀` and no other position
of it, and position `0`, and no other, of every other constraint of its star (the paper's site
first three times and last once). -/
def LeftSite (W : Fin m → Fin 3 → Fin n) (i : Fin n) (c₀ : Fin m) : Prop :=
  (W c₀ 2 = i ∧ W c₀ 0 ≠ i ∧ W c₀ 1 ≠ i) ∧
    ∀ c ∈ incident W i, c ≠ c₀ → W c 0 = i ∧ W c 1 ≠ i ∧ W c 2 ≠ i

/-- **A right site** with minority line `c₀`: `i` fills position `0` of `c₀` and no other position
of it, and position `2`, and no other, of every other constraint of its star (last three times,
first once). -/
def RightSite (W : Fin m → Fin 3 → Fin n) (i : Fin n) (c₀ : Fin m) : Prop :=
  (W c₀ 0 = i ∧ W c₀ 1 ≠ i ∧ W c₀ 2 ≠ i) ∧
    ∀ c ∈ incident W i, c ≠ c₀ → W c 2 = i ∧ W c 0 ≠ i ∧ W c 1 ≠ i

/-- The left minority letter `d x⁻¹ h x`. -/
def letterL (d x h : G) : G := d * x⁻¹ * h * x

/-- The right minority letter `x h x⁻¹ d`. -/
def letterR (d x h : G) : G := x * h * x⁻¹ * d

/-- The left operation on the visible outputs, off the minority line `c₀`: the outputs of the
star of `i` are multiplied on the left by `h`, the others are kept. -/
def mutVisL (W : Fin m → Fin 3 → Fin n) (i : Fin n) (c₀ : Fin m) (h : G) (y : Fin m → G) :
    {c // c ≠ c₀} → G :=
  fun c => if c.1 ∈ incident W i then h * y c.1 else y c.1

/-- The right operation on the visible outputs: the outputs of the star of `i` are multiplied on
the right by `h`. -/
def mutVisR (W : Fin m → Fin 3 → Fin n) (i : Fin n) (c₀ : Fin m) (h : G) (y : Fin m → G) :
    {c // c ≠ c₀} → G :=
  fun c => if c.1 ∈ incident W i then y c.1 * h else y c.1

/-- An output off the star of `i` does not see a change at `i`. -/
theorem hostMap_update_of_not_mem {z : Fin n → G} {i : Fin n} {c : Fin m}
    (hc : c ∉ incident W i) (a : G) : hostMap W (Function.update z i a) c = hostMap W z c :=
  hostMap_eq_of_scope fun r => Function.update_of_ne (fun h => hc (mem_incident.2 ⟨r, h⟩)) _ _

/-- **Majority line, left.** If `i` fills position `0` of `c` only, the mutation
`z_i ← h z_i` multiplies the output of `c` on the left by `h`. -/
theorem hostMap_update_first {z : Fin n → G} {i : Fin n} {c : Fin m} (h0 : W c 0 = i)
    (h1 : W c 1 ≠ i) (h2 : W c 2 ≠ i) (h : G) :
    hostMap W (Function.update z i (h * z i)) c = h * hostMap W z c := by
  simp only [hostMap_apply, Function.update_of_ne h1, Function.update_of_ne h2, h0,
    Function.update_self, mul_assoc]

/-- **Minority line, left.** If `i` fills position `2` of `c` only, the mutation `z_i ← h z_i`
turns the output `d` of `c` into the letter `d z_i⁻¹ h z_i`. -/
theorem hostMap_update_last {z : Fin n → G} {i : Fin n} {c : Fin m} (h0 : W c 0 ≠ i)
    (h1 : W c 1 ≠ i) (h2 : W c 2 = i) (h : G) :
    hostMap W (Function.update z i (h * z i)) c = letterL (hostMap W z c) (z i) h := by
  simp only [hostMap_apply, letterL, Function.update_of_ne h0, Function.update_of_ne h1, h2,
    Function.update_self, mul_assoc, mul_inv_cancel_left]

/-- **Majority line, right.** If `i` fills position `2` of `c` only, the mutation
`z_i ← z_i h` multiplies the output of `c` on the right by `h`. -/
theorem hostMap_update_last_right {z : Fin n → G} {i : Fin n} {c : Fin m} (h0 : W c 0 ≠ i)
    (h1 : W c 1 ≠ i) (h2 : W c 2 = i) (h : G) :
    hostMap W (Function.update z i (z i * h)) c = hostMap W z c * h := by
  simp only [hostMap_apply, Function.update_of_ne h0, Function.update_of_ne h1, h2,
    Function.update_self, mul_assoc]

/-- **Minority line, right.** If `i` fills position `0` of `c` only, the mutation `z_i ← z_i h`
turns the output `d` of `c` into the letter `z_i h z_i⁻¹ d`. -/
theorem hostMap_update_first_right {z : Fin n → G} {i : Fin n} {c : Fin m} (h0 : W c 0 = i)
    (h1 : W c 1 ≠ i) (h2 : W c 2 ≠ i) (h : G) :
    hostMap W (Function.update z i (z i * h)) c = letterR (hostMap W z c) (z i) h := by
  simp only [hostMap_apply, letterR, Function.update_of_ne h1, Function.update_of_ne h2, h0,
    Function.update_self, mul_assoc, inv_mul_cancel_left]

/-- **The left mutation** (§2): at a left site, `z_i ← h z_i` multiplies the majority outputs on
the left by `h`, keeps the outputs off the star, and writes the letter `d z_i⁻¹ h z_i` on the
minority line, `d` its old output. -/
theorem hostMap_mutL {i : Fin n} {c₀ : Fin m} (hi : LeftSite W i c₀) (z : Fin n → G) (h : G) :
    hostMap W (Function.update z i (h * z i)) =
      extRoot c₀ (mutVisL W i c₀ h (hostMap W z)) (letterL (hostMap W z c₀) (z i) h) := by
  funext c
  by_cases hc : c = c₀
  · subst hc
    rw [extRoot_root]
    exact hostMap_update_last hi.1.2.1 hi.1.2.2 hi.1.1 h
  · rw [extRoot_of_ne _ _ hc]
    simp only [mutVisL]
    split_ifs with hci
    · obtain ⟨h0, h1, h2⟩ := hi.2 c hci hc
      exact hostMap_update_first h0 h1 h2 h
    · exact hostMap_update_of_not_mem hci _

/-- **The right mutation** (§2): at a right site, `z_i ← z_i h` multiplies the majority outputs on
the right by `h` and writes the letter `z_i h z_i⁻¹ d` on the minority line. -/
theorem hostMap_mutR {i : Fin n} {c₀ : Fin m} (hi : RightSite W i c₀) (z : Fin n → G) (h : G) :
    hostMap W (Function.update z i (z i * h)) =
      extRoot c₀ (mutVisR W i c₀ h (hostMap W z)) (letterR (hostMap W z c₀) (z i) h) := by
  funext c
  by_cases hc : c = c₀
  · subst hc
    rw [extRoot_root]
    exact hostMap_update_first_right hi.1.1 hi.1.2.1 hi.1.2.2 h
  · rw [extRoot_of_ne _ _ hc]
    simp only [mutVisR]
    split_ifs with hci
    · obtain ⟨h2, h0, h1⟩ := hi.2 c hci hc
      exact hostMap_update_last_right h0 h1 h2 h
    · exact hostMap_update_of_not_mem hci _

/-- The left mutation is injective (its inverse applies `h⁻¹` on the left). -/
theorem update_mulL_injective (i : Fin n) (h : G) :
    Function.Injective fun z : Fin n → G => Function.update z i (h * z i) := by
  intro z z' hzz
  funext v
  have hv := congrFun hzz v
  by_cases hvi : v = i
  · subst hvi
    simpa using hv
  · simpa [Function.update_of_ne hvi] using hv

/-- The right mutation is injective. -/
theorem update_mulR_injective (i : Fin n) (h : G) :
    Function.Injective fun z : Fin n → G => Function.update z i (z i * h) := by
  intro z z' hzz
  funext v
  have hv := congrFun hzz v
  by_cases hvi : v = i
  · subst hvi
    simpa using hv
  · simpa [Function.update_of_ne hvi] using hv

/-- **Bijection, left** (§2). At a left site `i` with minority line `c₀` and at least one majority
line, if the star-deletion identity holds at `i` for `y`, the witnesses of the mutated word with
fourth letter `ℓ` are exactly the mutations `z[i ← h z_i]` of the witnesses `z` of `y` whose
letter `d z_i⁻¹ h z_i` is `ℓ` (`d = y_{c₀}`). With `update_mulL_injective`, a bijection. -/
theorem witnesses_mutL {i : Fin n} {c₀ : Fin m} (hi : LeftSite W i c₀)
    (hmaj : ∃ c ∈ incident W i, c ≠ c₀) {y : Fin m → G} (hS : StarEq W i y) (h ℓ : G) :
    {w | hostMap W w = extRoot c₀ (mutVisL W i c₀ h y) ℓ} =
      (fun z => Function.update z i (h * z i)) ''
        {z | hostMap W z = y ∧ letterL (y c₀) (z i) h = ℓ} := by
  ext w'
  constructor
  · intro hw'
    simp only [Set.mem_ofPred_eq] at hw'
    have hc₀ : c₀ ∈ incident W i := mem_incident.2 ⟨2, hi.1.1⟩
    -- undo the mutation at `i`: the result is correct for `y` off the star of `i`
    set w := Function.update w' i (h⁻¹ * w' i) with hw
    have hwc : CorrectOff W (incident W i) y w := by
      intro c hc
      have hne : c ≠ c₀ := fun e => hc (e ▸ hc₀)
      rw [hostMap_update_of_not_mem hc, hw', extRoot_of_ne _ _ hne]
      simp [mutVisL, hc]
    obtain ⟨z, hz, hwz⟩ := hS w hwc
    have hoff : ∀ v, v ≠ i → w' v = z v := by
      intro v hv
      have := congrFun hwz v
      rw [Function.update_of_ne hv, hw, Function.update_of_ne hv] at this
      exact this
    have hw'z : w' = Function.update z i (w' i) := by
      funext v
      by_cases hv : v = i
      · subst hv
        simp
      · rw [Function.update_of_ne hv]
        exact hoff v hv
    -- one majority line forces `w'_i = h z_i`
    obtain ⟨c, hc, hcne⟩ := hmaj
    obtain ⟨h0, h1, h2⟩ := hi.2 c hc hcne
    have hout := congrFun hw' c
    rw [extRoot_of_ne _ _ hcne] at hout
    simp only [mutVisL, hc, ↓reduceIte] at hout
    rw [← hz] at hout
    have hval : w' i = h * z i := by
      simp only [hostMap_apply, h0, hoff _ h1, hoff _ h2] at hout
      have := mul_right_cancel (a := w' i) (b := z (W c 1) * z (W c 2)) (c := h * z i)
      simp only [mul_assoc] at hout this
      exact this hout
    have hw'z' : w' = Function.update z i (h * z i) := by
      rw [← hval]
      exact hw'z
    refine ⟨z, ⟨hz, ?_⟩, hw'z'.symm⟩
    have hl := congrFun hw' c₀
    rw [extRoot_root, hw'z', hostMap_mutL hi z h, extRoot_root, hz] at hl
    exact hl
  · rintro ⟨z, ⟨hz, hℓ⟩, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [hostMap_mutL hi z h, hz, hℓ]

/-- **Bijection, right** (§2): the mirror statement at a right site, with `z_i ← z_i h` and the
letter `z_i h z_i⁻¹ d`. -/
theorem witnesses_mutR {i : Fin n} {c₀ : Fin m} (hi : RightSite W i c₀)
    (hmaj : ∃ c ∈ incident W i, c ≠ c₀) {y : Fin m → G} (hS : StarEq W i y) (h ℓ : G) :
    {w | hostMap W w = extRoot c₀ (mutVisR W i c₀ h y) ℓ} =
      (fun z => Function.update z i (z i * h)) ''
        {z | hostMap W z = y ∧ letterR (y c₀) (z i) h = ℓ} := by
  ext w'
  constructor
  · intro hw'
    simp only [Set.mem_ofPred_eq] at hw'
    have hc₀ : c₀ ∈ incident W i := mem_incident.2 ⟨0, hi.1.1⟩
    set w := Function.update w' i (w' i * h⁻¹) with hw
    have hwc : CorrectOff W (incident W i) y w := by
      intro c hc
      have hne : c ≠ c₀ := fun e => hc (e ▸ hc₀)
      rw [hostMap_update_of_not_mem hc, hw', extRoot_of_ne _ _ hne]
      simp [mutVisR, hc]
    obtain ⟨z, hz, hwz⟩ := hS w hwc
    have hoff : ∀ v, v ≠ i → w' v = z v := by
      intro v hv
      have := congrFun hwz v
      rw [Function.update_of_ne hv, hw, Function.update_of_ne hv] at this
      exact this
    have hw'z : w' = Function.update z i (w' i) := by
      funext v
      by_cases hv : v = i
      · subst hv
        simp
      · rw [Function.update_of_ne hv]
        exact hoff v hv
    obtain ⟨c, hc, hcne⟩ := hmaj
    obtain ⟨h2, h0, h1⟩ := hi.2 c hc hcne
    have hout := congrFun hw' c
    rw [extRoot_of_ne _ _ hcne] at hout
    simp only [mutVisR, hc, ↓reduceIte] at hout
    rw [← hz] at hout
    have hval : w' i = z i * h := by
      simp only [hostMap_apply, h2, hoff _ h0, hoff _ h1] at hout
      exact mul_left_cancel (a := z (W c 0) * z (W c 1)) (by simpa only [mul_assoc] using hout)
    have hw'z' : w' = Function.update z i (z i * h) := by
      rw [← hval]
      exact hw'z
    refine ⟨z, ⟨hz, ?_⟩, hw'z'.symm⟩
    have hl := congrFun hw' c₀
    rw [extRoot_root, hw'z', hostMap_mutR hi z h, extRoot_root, hz] at hl
    exact hl
  · rintro ⟨z, ⟨hz, hℓ⟩, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [hostMap_mutR hi z h, hz, hℓ]

/-- **The honest completions of the erased minority output, left** (§3): under the hypotheses of
`witnesses_mutL`, they are the letters `d z_i⁻¹ h z_i` of the witnesses `z` of `y`. -/
theorem completions_mutL {i : Fin n} {c₀ : Fin m} (hi : LeftSite W i c₀)
    (hmaj : ∃ c ∈ incident W i, c ≠ c₀) {y : Fin m → G} (hS : StarEq W i y) (h : G) :
    completions W c₀ (mutVisL W i c₀ h y) =
      (fun z => letterL (y c₀) (z i) h) '' {z | hostMap W z = y} := by
  ext ℓ
  have key := witnesses_mutL hi hmaj hS h ℓ
  constructor
  · rintro ⟨w', hw'⟩
    have : w' ∈ {w | hostMap W w = extRoot c₀ (mutVisL W i c₀ h y) ℓ} := hw'
    rw [key] at this
    obtain ⟨z, ⟨hz, hℓ⟩, -⟩ := this
    exact ⟨z, hz, hℓ⟩
  · rintro ⟨z, hz, hℓ⟩
    have : Function.update z i (h * z i) ∈
        {w | hostMap W w = extRoot c₀ (mutVisL W i c₀ h y) ℓ} := key ▸ ⟨z, ⟨hz, hℓ⟩, rfl⟩
    exact ⟨_, this⟩

/-- **The honest completions of the erased minority output, right** (§3). -/
theorem completions_mutR {i : Fin n} {c₀ : Fin m} (hi : RightSite W i c₀)
    (hmaj : ∃ c ∈ incident W i, c ≠ c₀) {y : Fin m → G} (hS : StarEq W i y) (h : G) :
    completions W c₀ (mutVisR W i c₀ h y) =
      (fun z => letterR (y c₀) (z i) h) '' {z | hostMap W z = y} := by
  ext ℓ
  have key := witnesses_mutR hi hmaj hS h ℓ
  constructor
  · rintro ⟨w', hw'⟩
    have : w' ∈ {w | hostMap W w = extRoot c₀ (mutVisR W i c₀ h y) ℓ} := hw'
    rw [key] at this
    obtain ⟨z, ⟨hz, hℓ⟩, -⟩ := this
    exact ⟨z, hz, hℓ⟩
  · rintro ⟨z, hz, hℓ⟩
    have : Function.update z i (z i * h) ∈
        {w | hostMap W w = extRoot c₀ (mutVisR W i c₀ h y) ℓ} := key ▸ ⟨z, ⟨hz, hℓ⟩, rfl⟩
    exact ⟨_, this⟩

/-- **Trivial centre separates conjugations** (§2): if the centre of `G` is trivial and `x ≠ x'`,
some `h` has `x⁻¹ h x ≠ x'⁻¹ h x'`. -/
theorem exists_conj_ne (hG : Subgroup.center G = ⊥) {x x' : G} (hx : x ≠ x') :
    ∃ h, x⁻¹ * h * x ≠ x'⁻¹ * h * x' := by
  by_contra hno
  push Not at hno
  have hc : x' * x⁻¹ ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have := hno g
    calc g * (x' * x⁻¹) = x' * (x'⁻¹ * g * x') * x⁻¹ := by group
      _ = x' * (x⁻¹ * g * x) * x⁻¹ := by rw [this]
      _ = x' * x⁻¹ * g := by group
  rw [hG, Subgroup.mem_bot, mul_inv_eq_one] at hc
  exact hx hc.symm

/-- The left letters of two different values at `i` differ for some `h`. -/
theorem exists_letterL_ne (hG : Subgroup.center G = ⊥) (d : G) {x x' : G} (hx : x ≠ x') :
    ∃ h, letterL d x h ≠ letterL d x' h := by
  obtain ⟨h, hh⟩ := exists_conj_ne hG hx
  refine ⟨h, fun he => hh ?_⟩
  simp only [letterL, mul_assoc] at he
  simpa only [mul_assoc] using mul_left_cancel he

/-- The right letters of two different values at `i` differ for some `h`. -/
theorem exists_letterR_ne (hG : Subgroup.center G = ⊥) (d : G) {x x' : G} (hx : x ≠ x') :
    ∃ h, letterR d x h ≠ letterR d x' h := by
  obtain ⟨h, hh⟩ := exists_conj_ne hG (inv_injective.ne hx)
  refine ⟨h, fun he => hh ?_⟩
  simpa only [letterR, inv_inv] using mul_right_cancel he

/-- **Splitting a fibre** (§2). Let the centre of `G` be trivial, `F` a finite set of
assignments, `z₀ ∈ F`, and two members of `F` differ at `i`. For every `d` and both orientations,
some `h` makes the sub-fibre of the members whose letter equals that of `z₀` a proper subset of
`F` that contains `z₀`. -/
theorem exists_split [DecidableEq G] (hG : Subgroup.center G = ⊥) (b : Bool) (d : G)
    {F : Finset (Fin n → G)} {i : Fin n} {z₀ : Fin n → G} (hz₀ : z₀ ∈ F)
    (hF : ∃ z ∈ F, ∃ z' ∈ F, z i ≠ z' i) :
    ∃ h, z₀ ∈ F.filter (fun z => (if b then letterL d (z i) h else letterR d (z i) h) =
      (if b then letterL d (z₀ i) h else letterR d (z₀ i) h)) ∧
      (F.filter fun z => (if b then letterL d (z i) h else letterR d (z i) h) =
      (if b then letterL d (z₀ i) h else letterR d (z₀ i) h)) ⊂ F := by
  obtain ⟨z, hz, z', hz', hzz⟩ := hF
  -- `z₀` differs at `i` from `z` or from `z'`
  obtain ⟨u, hu, hne⟩ : ∃ u ∈ F, z₀ i ≠ u i := by
    by_cases h₁ : z₀ i = z i
    · exact ⟨z', hz', h₁ ▸ hzz⟩
    · exact ⟨z, hz, h₁⟩
  have hsep : ∃ h, (if b then letterL d (z₀ i) h else letterR d (z₀ i) h) ≠
      (if b then letterL d (u i) h else letterR d (u i) h) := by
    cases b
    · simpa using exists_letterR_ne hG d hne
    · simpa using exists_letterL_ne hG d hne
  obtain ⟨h, hh⟩ := hsep
  exact ⟨h, mem_filter.2 ⟨hz₀, rfl⟩, Finset.filter_ssubset.2 ⟨u, hu, fun he => hh he.symm⟩⟩

end Operation

/-! ## Part C. A short splitting path (§3) -/

section Path

/-- **Path existence, abstract** (§3). Nodes `s` carry finite fibres `fib s`; an operation `o`
moves a node to `act o s` and an element to `track o a`. If, at every node that is not `Done`,
some operation keeps the image of any designated element in the fibre and strictly decreases the
fibre, then from every node with a designated element `a` a path of fewer than `|fib s|`
operations reaches a `Done` node whose fibre contains the image of `a`. -/
theorem exists_path {σ α O : Type*} (fib : σ → Finset α) (act : O → σ → σ)
    (track : O → α → α) (Done : σ → Prop)
    (split : ∀ s a, a ∈ fib s → ¬ Done s →
      ∃ o, track o a ∈ fib (act o s) ∧ (fib (act o s)).card < (fib s).card)
    (s : σ) (a : α) (ha : a ∈ fib s) :
    ∃ p : List O, p.length < (fib s).card ∧ Done (p.foldl (fun t o => act o t) s) ∧
      p.foldl (fun b o => track o b) a ∈ fib (p.foldl (fun t o => act o t) s) := by
  induction hk : (fib s).card using Nat.strong_induction_on generalizing s a with
  | _ k ih =>
  by_cases hd : Done s
  · refine ⟨[], ?_, hd, ha⟩
    have := card_pos.2 ⟨a, ha⟩
    simp only [List.length_nil]
    omega
  · obtain ⟨o, ho, hlt⟩ := split s a ha hd
    obtain ⟨p, hp, hdone, hmem⟩ := ih _ (hk ▸ hlt) (act o s) (track o a) ho rfl
    refine ⟨o :: p, ?_, hdone, hmem⟩
    simp only [List.length_cons]
    omega

/-- **Path existence with a fibre bound** `K`: at most `K - 1` operations. -/
theorem exists_path_le {σ α O : Type*} (fib : σ → Finset α) (act : O → σ → σ)
    (track : O → α → α) (Done : σ → Prop)
    (split : ∀ s a, a ∈ fib s → ¬ Done s →
      ∃ o, track o a ∈ fib (act o s) ∧ (fib (act o s)).card < (fib s).card)
    {K : ℕ} (s : σ) (hK : (fib s).card ≤ K) (a : α) (ha : a ∈ fib s) :
    ∃ p : List O, p.length ≤ K - 1 ∧ Done (p.foldl (fun t o => act o t) s) ∧
      p.foldl (fun b o => track o b) a ∈ fib (p.foldl (fun t o => act o t) s) := by
  obtain ⟨p, hp, hd, hm⟩ := exists_path fib act track Done split s a ha
  exact ⟨p, by omega, hd, hm⟩

end Path

section Words

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n m : ℕ}
  {W : Fin m → Fin 3 → Fin n}

/-- The fibre of a word `y`: its witnesses. -/
def fibre (W : Fin m → Fin 3 → Fin n) (y : Fin m → G) : Finset (Fin n → G) :=
  univ.filter fun z => hostMap W z = y

/-- Membership in the fibre. -/
theorem mem_fibre {y : Fin m → G} {z : Fin n → G} : z ∈ fibre W y ↔ hostMap W z = y := by
  simp [fibre]

/-- An operation `(b, i, c₀, h, ℓ)`: orientation (`true` for a left site), site `i`, minority
line `c₀`, multiplier `h` and fourth letter `ℓ`. -/
abbrev Op (G : Type*) (n m : ℕ) := Bool × Fin n × Fin m × G × G

/-- The word after an operation: the majority outputs of the star multiplied by `h`, the
minority output replaced by `ℓ`. -/
def opWord (W : Fin m → Fin 3 → Fin n) : Op G n m → (Fin m → G) → Fin m → G
  | (true, i, c₀, h, ℓ), y => extRoot c₀ (mutVisL W i c₀ h y) ℓ
  | (false, i, c₀, h, ℓ), y => extRoot c₀ (mutVisR W i c₀ h y) ℓ

/-- The seed after an operation: `z_i ← h z_i` (left) or `z_i ← z_i h` (right). -/
def opSeed : Op G n m → (Fin n → G) → Fin n → G
  | (true, i, _, h, _), z => Function.update z i (h * z i)
  | (false, i, _, h, _), z => Function.update z i (z i * h)

omit [Fintype G] [DecidableEq G] in
/-- Every operation is injective on seeds. -/
theorem opSeed_injective (o : Op G n m) : Function.Injective (opSeed (n := n) o) := by
  obtain ⟨b, i, c₀, h, ℓ⟩ := o
  cases b
  · exact update_mulR_injective i h
  · exact update_mulL_injective i h

/-- **A good site** for the word `y` (§2): `i` is allowed (for instance, it touches no protected
line and its minority port is available), it is a left (`b = true`) or right site with minority
line `c₀` and at least one majority line, and the star-deletion identity holds at `i` for `y`. -/
def GoodSite (W : Fin m → Fin 3 → Fin n) (allowed : Fin n → Prop) (y : Fin m → G) (b : Bool)
    (i : Fin n) (c₀ : Fin m) : Prop :=
  allowed i ∧ cond b (LeftSite W i c₀) (RightSite W i c₀) ∧ (∃ c ∈ incident W i, c ≠ c₀) ∧
    StarEq W i y

/-- A word is settled when all its witnesses agree at every good site. -/
def Settled (W : Fin m → Fin 3 → Fin n) (allowed : Fin n → Prop) (y : Fin m → G) : Prop :=
  ∀ b i c₀, GoodSite W allowed y b i c₀ → ∀ z ∈ fibre W y, ∀ z' ∈ fibre W y, z i = z' i

/-- **The fibre after an operation at a good site** (§2): the image under the mutation of the
sub-fibre of the witnesses whose letter is `ℓ`. -/
theorem fibre_opWord {allowed : Fin n → Prop} {y : Fin m → G} {b : Bool} {i : Fin n}
    {c₀ : Fin m} (hg : GoodSite W allowed y b i c₀) (h ℓ : G) :
    fibre W (opWord W (b, i, c₀, h, ℓ) y) =
      ((fibre W y).filter fun z =>
        (if b then letterL (y c₀) (z i) h else letterR (y c₀) (z i) h) = ℓ).image
        (opSeed (b, i, c₀, h, ℓ)) := by
  obtain ⟨-, hsite, hmaj, hS⟩ := hg
  ext w
  rw [mem_fibre, mem_image]
  cases b
  · have key := Set.ext_iff.1 (witnesses_mutR hsite hmaj hS h ℓ) w
    simp only [Set.mem_ofPred_eq, Set.mem_image] at key
    simp only [mem_filter, mem_fibre, opWord, opSeed, Bool.false_eq_true, ↓reduceIte]
    exact key
  · have key := Set.ext_iff.1 (witnesses_mutL hsite hmaj hS h ℓ) w
    simp only [Set.mem_ofPred_eq, Set.mem_image] at key
    simp only [mem_filter, mem_fibre, opWord, opSeed, ↓reduceIte]
    exact key

/-- **A fourth letter splits the fibre** (§2). Over a group with trivial centre, at a good site
`(b, i, c₀)` of `y` where two witnesses differ, for every witness `a` some operation at that site
keeps the mutation of `a` among the witnesses of the new word and has strictly fewer witnesses
than `y`. -/
theorem exists_opWord_split (hG : Subgroup.center G = ⊥) {allowed : Fin n → Prop}
    {y : Fin m → G} {b : Bool} {i : Fin n} {c₀ : Fin m} (hg : GoodSite W allowed y b i c₀)
    {a : Fin n → G} (ha : a ∈ fibre W y) (hF : ∃ z ∈ fibre W y, ∃ z' ∈ fibre W y, z i ≠ z' i) :
    ∃ h ℓ : G, opSeed (b, i, c₀, h, ℓ) a ∈ fibre W (opWord W (b, i, c₀, h, ℓ) y) ∧
      (fibre W (opWord W (b, i, c₀, h, ℓ) y)).card < (fibre W y).card := by
  obtain ⟨h, hmem, hss⟩ := exists_split hG b (y c₀) ha hF
  refine ⟨h, if b then letterL (y c₀) (a i) h else letterR (y c₀) (a i) h, ?_, ?_⟩
  · rw [fibre_opWord hg]
    exact mem_image_of_mem _ hmem
  · rw [fibre_opWord hg, card_image_of_injective _ (opSeed_injective _)]
    exact card_lt_card hss

/-- **A settling path** (§3). Over a group with trivial centre, for every word `y` and every
witness `z` of `y`, a path of fewer than `|F_H⁻¹(y)|` operations reaches a settled word, and the
descendant of `z` is a witness of that word. -/
theorem exists_settling_path (hG : Subgroup.center G = ⊥) (allowed : Fin n → Prop)
    {y : Fin m → G} {z : Fin n → G} (hz : hostMap W z = y) :
    ∃ p : List (Op G n m), p.length < (fibre W y).card ∧
      Settled W allowed (p.foldl (fun t o => opWord W o t) y) ∧
      p.foldl (fun x o => opSeed o x) z ∈ fibre W (p.foldl (fun t o => opWord W o t) y) := by
  refine exists_path (fibre W) (opWord W) opSeed (Settled W allowed) ?_ y z (mem_fibre.2 hz)
  intro y a ha hd
  simp only [Settled, not_forall] at hd
  obtain ⟨b, i, c₀, hg, z₁, hz₁, z₂, hz₂, hne⟩ := hd
  obtain ⟨h, ℓ, hmem, hlt⟩ := exists_opWord_split hG hg ha ⟨z₁, hz₁, z₂, hz₂, hne⟩
  exact ⟨(b, i, c₀, h, ℓ), hmem, hlt⟩

end Words

section Promise

variable {G : Type} [Group G] {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **Guaranteed answers, left** (§3). If moreover all witnesses of `y` agree at `i`, the mutated
visible tuple lies in the unique-completion promise `Π` at `c₀` (`UniqueBit.uniquePromise`), and
its completion is the letter `d z_i⁻¹ h z_i`, for every `h`. -/
theorem mem_uniquePromise_mutL {i : Fin n} {c₀ : Fin m} (hi : LeftSite W i c₀)
    (hmaj : ∃ c ∈ incident W i, c ≠ c₀) {y : Fin m → G} (hS : StarEq W i y) {z₀ : Fin n → G}
    (hz₀ : hostMap W z₀ = y) (hag : ∀ z, hostMap W z = y → z i = z₀ i) (h : G) :
    ∃ hu : mutVisL W i c₀ h y ∈ uniquePromise W c₀,
      completion hu = letterL (y c₀) (z₀ i) h := by
  refine completions_eq_singleton_iff.1 ?_
  rw [completions_mutL hi hmaj hS h]
  ext ℓ
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Set.mem_singleton_iff]
    exact congrArg (fun x => letterL (y c₀) x h) (hag z hz)
  · intro hℓ
    exact ⟨z₀, hz₀, hℓ.symm⟩

/-- **Guaranteed answers, right** (§3). -/
theorem mem_uniquePromise_mutR {i : Fin n} {c₀ : Fin m} (hi : RightSite W i c₀)
    (hmaj : ∃ c ∈ incident W i, c ≠ c₀) {y : Fin m → G} (hS : StarEq W i y) {z₀ : Fin n → G}
    (hz₀ : hostMap W z₀ = y) (hag : ∀ z, hostMap W z = y → z i = z₀ i) (h : G) :
    ∃ hu : mutVisR W i c₀ h y ∈ uniquePromise W c₀,
      completion hu = letterR (y c₀) (z₀ i) h := by
  refine completions_eq_singleton_iff.1 ?_
  rw [completions_mutR hi hmaj hS h]
  ext ℓ
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Set.mem_singleton_iff]
    exact congrArg (fun x => letterR (y c₀) x h) (hag z hz)
  · intro hℓ
    exact ⟨z₀, hz₀, hℓ.symm⟩

/-- **Guaranteed answers at a settled word** (§3): at every good site of a settled word with a
witness `z₀`, for every `h`, the mutated visible tuple lies in `Π` at the minority line and its
completion is the letter of `z₀`. -/
theorem settled_mem_uniquePromise [Fintype G] [DecidableEq G] {allowed : Fin n → Prop}
    {y : Fin m → G} (hset : Settled W allowed y) {b : Bool} {i : Fin n} {c₀ : Fin m}
    (hg : GoodSite W allowed y b i c₀) {z₀ : Fin n → G} (hz₀ : hostMap W z₀ = y) (h : G) :
    ∃ hu : cond b (mutVisL W i c₀ h y) (mutVisR W i c₀ h y) ∈ uniquePromise W c₀,
      completion hu = cond b (letterL (y c₀) (z₀ i) h) (letterR (y c₀) (z₀ i) h) := by
  have hag : ∀ z, hostMap W z = y → z i = z₀ i := fun z hz =>
    hset b i c₀ hg z (mem_fibre.2 hz) z₀ (mem_fibre.2 hz₀)
  obtain ⟨-, hsite, hmaj, hS⟩ := hg
  cases b
  · exact mem_uniquePromise_mutR hsite hmaj hS hz₀ hag h
  · exact mem_uniquePromise_mutL hsite hmaj hS hz₀ hag h

end Promise

/-! ## Part D. The 60 answers determine the value at the site (§3, finite check on `A₅`) -/

section Code

open WordGauge Equiv

/-- The code of a permutation of `{0, …, 4}`: its one-line notation read in base `5`,
`σ(0) + 5 σ(1) + 25 σ(2) + 125 σ(3) + 625 σ(4)`. -/
def permCode (σ : Perm (Fin 5)) : ℕ :=
  (σ 0 : ℕ) + 5 * (σ 1 : ℕ) + 25 * (σ 2 : ℕ) + 125 * (σ 3 : ℕ) + 625 * (σ 4 : ℕ)

/-- The digit of rank `k` in base `5`. -/
def digit (c k : ℕ) : ℕ := c / 5 ^ k % 5

/-- The product on codes: `(στ)(i) = σ(τ(i))`. -/
def mulCode (c c' : ℕ) : ℕ :=
  digit c (digit c' 0) + 5 * digit c (digit c' 1) + 25 * digit c (digit c' 2) +
    125 * digit c (digit c' 3) + 625 * digit c (digit c' 4)

/-- The codes of the `60` even permutations, in the order of `evenLex` (lexicographic order of the
one-line notation). -/
def codeList : List ℕ :=
  [2930, 1830, 2230, 2410, 2710, 1110, 2790, 1190, 1490, 1670, 2070, 970, 2426, 2826, 1726, 2886,
   586, 1986, 1766, 2566, 366, 2146, 446, 1346, 2902, 1202, 2102, 2382, 2582, 482, 2642, 542, 742,
   1022, 1922, 222, 1778, 2678, 978, 2758, 558, 1358, 1138, 2538, 238, 1398, 298, 698, 2154, 1054,
   1454, 1634, 1934, 334, 2014, 414, 714, 894, 1294, 194]

/-- The planted bit as a mask on codes: bit `c` is the table entry of the even permutation of
code `c`. -/
def bitMask : ℕ :=
  (codeList.zip tableBits).foldl (fun acc p => if p.2 then acc + 2 ^ p.1 else acc) 0

/-- The planted bit of a code. -/
def bitCode (c : ℕ) : Bool := bitMask.testBit c

theorem digit_permCode (σ : Perm (Fin 5)) (i : Fin 5) : digit (permCode σ) i = σ i := by
  have h0 := (σ 0).isLt
  have h1 := (σ 1).isLt
  have h2 := (σ 2).isLt
  have h3 := (σ 3).isLt
  have h4 := (σ 4).isLt
  fin_cases i <;> simp only [digit, permCode] <;> norm_num <;> omega

/-- The code of a product is the product of the codes. -/
theorem permCode_mul (σ τ : Perm (Fin 5)) : permCode (σ * τ) = mulCode (permCode σ) (permCode τ) :=
  by
  have e : ∀ i : Fin 5, digit (permCode σ) (digit (permCode τ) i) = ((σ * τ) i : ℕ) := fun i => by
    rw [digit_permCode, digit_permCode, Perm.mul_apply]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (e 0)
    (congrArg (5 * ·) (e 1))) (congrArg (25 * ·) (e 2))) (congrArg (125 * ·) (e 3)))
    (congrArg (625 * ·) (e 4))).symm

theorem permCode_injective : Function.Injective permCode := by
  intro σ τ h
  ext i
  rw [← digit_permCode, ← digit_permCode, h]

theorem permCode_one : permCode 1 = 2930 := rfl

/-- The code of an element of `A₅`. -/
def codeA5 (g : A5) : ℕ := permCode g

theorem codeA5_injective : Function.Injective codeA5 :=
  permCode_injective.comp Subtype.val_injective

theorem codeA5_mul (g h : A5) : codeA5 (g * h) = mulCode (codeA5 g) (codeA5 h) :=
  permCode_mul g h

/-- Every element of `A₅` has its code in `codeList`. -/
theorem codeA5_mem : ∀ g : A5, codeA5 g ∈ codeList := by
  decide +kernel

/-- The planted bit through codes. -/
theorem bitA5_eq_bitCode : ∀ g : A5, bitA5 g = bitCode (codeA5 g) := by
  decide +kernel

theorem codeList_spec : codeList.length = 60 ∧ codeList.Nodup := by
  decide

/-- The code of a one-line notation. -/
def lineCode (l : List (Fin 5)) : ℕ :=
  (l.getD 0 0 : ℕ) + 5 * (l.getD 1 0 : ℕ) + 25 * (l.getD 2 0 : ℕ) + 125 * (l.getD 3 0 : ℕ) +
    625 * (l.getD 4 0 : ℕ)

/-- `codeList` lists the codes in the order of `evenLex`, so that `bitMask` carries the table. -/
theorem codeList_eq : codeList = evenLex.map lineCode := by
  decide +kernel

/-- Every code of `codeList` is the code of an element of `A₅` (`60` distinct codes, `|A₅| = 60`,
and `codeA5` is injective). -/
theorem exists_codeA5_eq {c : ℕ} (hc : c ∈ codeList) : ∃ g : A5, codeA5 g = c := by
  classical
  have hcard : (univ.image codeA5).card = codeList.toFinset.card := by
    rw [card_image_of_injective _ codeA5_injective, List.toFinset_card_of_nodup codeList_spec.2,
      codeList_spec.1, card_univ, card_alternatingGroup, Fintype.card_fin]
    rfl
  have hsub : univ.image codeA5 ⊆ codeList.toFinset := by
    intro x hx
    obtain ⟨g, -, rfl⟩ := mem_image.1 hx
    exact List.mem_toFinset.2 (codeA5_mem g)
  have heq := eq_of_subset_of_card_le hsub hcard.ge
  have : c ∈ univ.image codeA5 := heq ▸ List.mem_toFinset.2 hc
  obtain ⟨g, -, hg⟩ := mem_image.1 this
  exact ⟨g, hg⟩

/-- The left check on codes: for all `d` and `g ≠ 1`, some `k` has `b(d k g) ≠ b(d g k)`. -/
def checkLeft : Bool :=
  codeList.all fun d => codeList.all fun g => g == 2930 ||
    codeList.any fun k => bitCode (mulCode (mulCode d k) g) != bitCode (mulCode (mulCode d g) k)

/-- The right check on codes: for all `d` and `g ≠ 1`, some `k` has `b(k g d) ≠ b(g k d)`. -/
def checkRight : Bool :=
  codeList.all fun d => codeList.all fun g => g == 2930 ||
    codeList.any fun k => bitCode (mulCode (mulCode k g) d) != bitCode (mulCode (mulCode g k) d)

/-- **The left check**, by kernel evaluation (`3540` pairs `(d, g)`). -/
theorem checkLeft_eq : checkLeft = true := by
  decide +kernel

/-- **The right check**, by kernel evaluation. -/
theorem checkRight_eq : checkRight = true := by
  decide +kernel

/-- The left check on `A₅`: for every `d` and `g ≠ 1`, some `k` has `b(d k g) ≠ b(d g k)`. -/
theorem exists_bit_ne_left (d : A5) {g : A5} (hg : g ≠ 1) :
    ∃ k : A5, bitA5 (d * k * g) ≠ bitA5 (d * g * k) := by
  have h := checkLeft_eq
  simp only [checkLeft, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    bne_iff_ne] at h
  have hg' : codeA5 g ≠ 2930 := fun he =>
    hg (codeA5_injective (he.trans permCode_one.symm))
  obtain ⟨k', hk', hne⟩ := (h _ (codeA5_mem d) _ (codeA5_mem g)).resolve_left hg'
  obtain ⟨k, rfl⟩ := exists_codeA5_eq hk'
  refine ⟨k, ?_⟩
  rw [bitA5_eq_bitCode, bitA5_eq_bitCode, codeA5_mul, codeA5_mul, codeA5_mul, codeA5_mul]
  exact hne

/-- The right check on `A₅`: for every `d` and `g ≠ 1`, some `k` has `b(k g d) ≠ b(g k d)`. -/
theorem exists_bit_ne_right (d : A5) {g : A5} (hg : g ≠ 1) :
    ∃ k : A5, bitA5 (k * g * d) ≠ bitA5 (g * k * d) := by
  have h := checkRight_eq
  simp only [checkRight, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    bne_iff_ne] at h
  have hg' : codeA5 g ≠ 2930 := fun he =>
    hg (codeA5_injective (he.trans permCode_one.symm))
  obtain ⟨k', hk', hne⟩ := (h _ (codeA5_mem d) _ (codeA5_mem g)).resolve_left hg'
  obtain ⟨k, rfl⟩ := exists_codeA5_eq hk'
  refine ⟨k, ?_⟩
  rw [bitA5_eq_bitCode, bitA5_eq_bitCode, codeA5_mul, codeA5_mul, codeA5_mul, codeA5_mul]
  exact hne

/-- **The left answers separate the values at the site** (§3). For every `d` and every
`x ≠ x'` in `A₅`, the words `h ↦ b(d x⁻¹ h x)` and `h ↦ b(d x'⁻¹ h x')` differ. -/
theorem exists_bitA5_letterL_ne (d : A5) {x x' : A5} (hx : x ≠ x') :
    ∃ h, bitA5 (letterL d x h) ≠ bitA5 (letterL d x' h) := by
  have hg : x'⁻¹ * x ≠ 1 := fun he => hx (inv_mul_eq_one.1 he).symm
  obtain ⟨k, hk⟩ := exists_bit_ne_left d hg
  refine ⟨x' * (x'⁻¹ * x) * k * x'⁻¹, ?_⟩
  have e1 : letterL d x (x' * (x'⁻¹ * x) * k * x'⁻¹) = d * k * (x'⁻¹ * x) := by
    simp only [letterL]
    group
  have e2 : letterL d x' (x' * (x'⁻¹ * x) * k * x'⁻¹) = d * (x'⁻¹ * x) * k := by
    simp only [letterL]
    group
  rw [e1, e2]
  exact hk

/-- **The right answers separate the values at the site** (§3). For every `d` and every
`x ≠ x'` in `A₅`, the words `h ↦ b(x h x⁻¹ d)` and `h ↦ b(x' h x'⁻¹ d)` differ. -/
theorem exists_bitA5_letterR_ne (d : A5) {x x' : A5} (hx : x ≠ x') :
    ∃ h, bitA5 (letterR d x h) ≠ bitA5 (letterR d x' h) := by
  have hg : x' * x⁻¹ ≠ 1 := fun he => hx (mul_inv_eq_one.1 he).symm
  obtain ⟨k, hk⟩ := exists_bit_ne_right d hg
  refine ⟨x'⁻¹ * (x' * x⁻¹) * k * x', ?_⟩
  have e1 : letterR d x (x'⁻¹ * (x' * x⁻¹) * k * x') = k * (x' * x⁻¹) * d := by
    simp only [letterR]
    group
  have e2 : letterR d x' (x'⁻¹ * (x' * x⁻¹) * k * x') = (x' * x⁻¹) * k * d := by
    simp only [letterR]
    group
  rw [e1, e2]
  exact hk

/-- **Decoding, left**: for every `d`, the `60` answers `h ↦ b(d x⁻¹ h x)` determine `x`. -/
theorem bitA5_letterL_injective (d : A5) :
    Function.Injective fun x : A5 => fun h => bitA5 (letterL d x h) := by
  intro x x' hxx
  by_contra hx
  obtain ⟨h, hh⟩ := exists_bitA5_letterL_ne d hx
  exact hh (congrFun hxx h)

/-- **Decoding, right**: for every `d`, the `60` answers `h ↦ b(x h x⁻¹ d)` determine `x`. -/
theorem bitA5_letterR_injective (d : A5) :
    Function.Injective fun x : A5 => fun h => bitA5 (letterR d x h) := by
  intro x x' hxx
  by_contra hx
  obtain ⟨h, hh⟩ := exists_bitA5_letterR_ne d hx
  exact hh (congrFun hxx h)

/-- **The centre of `A₅` is trivial** (Mathlib, `|{0, …, 4}| ≥ 4`). -/
theorem center_A5 : Subgroup.center A5 = ⊥ :=
  alternatingGroup.center_eq_bot (by simp)

/-- **Separation in `A₅`** (§2): for `x ≠ x'` some `h` has `x⁻¹ h x ≠ x'⁻¹ h x'`. -/
theorem exists_conj_ne_A5 {x x' : A5} (hx : x ≠ x') : ∃ h, x⁻¹ * h * x ≠ x'⁻¹ * h * x' :=
  exists_conj_ne center_A5 hx

end Code

/-! ## Part E. The propagation recursion (§5) -/

section Propagation

/-- `B = M² - X Y`. -/
def numB (M X Y : ℕ) : ℕ := M ^ 2 - X * Y

/-- `U = 2 B + M² - X²`. -/
def numU (M X Y : ℕ) : ℕ := 2 * numB M X Y + M ^ 2 - X ^ 2

/-- `V = D - U³`, `D = 27 M⁶`. -/
def numV (M X Y : ℕ) : ℕ := 27 * M ^ 6 - numU M X Y ^ 3

/-- **One rounded round** with denominator `M`:
`(X, Y) ↦ (⌊M (V + 4 B³) / D⌋, ⌊M V / D⌋)`. -/
def roundStep (M : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (M * (numV M p.1 p.2 + 4 * numB M p.1 p.2 ^ 3) / (27 * M ^ 6),
    M * numV M p.1 p.2 / (27 * M ^ 6))

/-- The rounded start `(⌊4M/27⌋, 0)`. -/
def roundStart (M : ℕ) : ℕ × ℕ := (4 * M / 27, 0)

/-- **The 95th rounded round** with `M = 10⁹` (kernel arithmetic): `(999999791, 999999751)`. -/
theorem roundStep_iterate_95 :
    (roundStep (10 ^ 9))^[95] (roundStart (10 ^ 9)) = (999999791, 999999751) := by
  decide +kernel

/-- `b₀ = 1 - x y`. -/
def bArg (x y : ℝ) : ℝ := 1 - x * y

/-- `a = (2 b₀ + 1 - x²) / 3`. -/
noncomputable def aArg (x y : ℝ) : ℝ := (2 * bArg x y + 1 - x ^ 2) / 3

/-- **The message recursion** `f(x, y) = (1 - a³ + (4/27) b₀³, 1 - a³)`. -/
noncomputable def realStep (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - aArg p.1 p.2 ^ 3 + 4 / 27 * bArg p.1 p.2 ^ 3, 1 - aArg p.1 p.2 ^ 3)

theorem bArg_nonneg {x y : ℝ} (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ bArg x y := by
  unfold bArg
  nlinarith [mul_le_mul hx1 hy1 hy0 zero_le_one]

theorem two_thirds_bArg_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 / 3 * bArg x y ≤ aArg x y := by
  unfold aArg
  nlinarith [mul_le_mul hx1 hx1 hx0 zero_le_one]

/-- **The cube comparison.** If `0 ≤ b' ≤ b`, `a ≥ 2b/3`, `a' ≥ 2b'/3` and
`a - a' ≥ 2 (b - b')/3`, then `(4/27)(b³ - b'³) ≤ a³ - a'³` and `a'³ ≤ a³`. -/
theorem cube_compare {a a' b b' : ℝ} (hb' : 0 ≤ b') (hbb : b' ≤ b) (ha : 2 / 3 * b ≤ a)
    (ha' : 2 / 3 * b' ≤ a') (hd : 2 / 3 * (b - b') ≤ a - a') :
    4 / 27 * (b ^ 3 - b' ^ 3) ≤ a ^ 3 - a' ^ 3 ∧ a' ^ 3 ≤ a ^ 3 := by
  have hb : 0 ≤ b := hb'.trans hbb
  have h0a : 0 ≤ 2 / 3 * b := by positivity
  have h0a' : 0 ≤ 2 / 3 * b' := by positivity
  have p1 : 2 / 3 * b * (2 / 3 * b) ≤ a * a := mul_le_mul ha ha h0a (h0a.trans ha)
  have p2 : 2 / 3 * b * (2 / 3 * b') ≤ a * a' := mul_le_mul ha ha' h0a' (h0a.trans ha)
  have p3 : 2 / 3 * b' * (2 / 3 * b') ≤ a' * a' := mul_le_mul ha' ha' h0a' (h0a'.trans ha')
  have hT : 0 ≤ b * b + b * b' + b' * b' := by positivity
  have hS : 4 / 9 * (b * b + b * b' + b' * b') ≤ a * a + a * a' + a' * a' := by linarith
  have hdd : 0 ≤ 2 / 3 * (b - b') := by linarith
  have key : 2 / 3 * (b - b') * (4 / 9 * (b * b + b * b' + b' * b')) ≤
      (a - a') * (a * a + a * a' + a' * a') := mul_le_mul hd hS (by positivity) (hdd.trans hd)
  have e1 : a ^ 3 - a' ^ 3 = (a - a') * (a * a + a * a' + a' * a') := by ring
  have e2 : b ^ 3 - b' ^ 3 = (b - b') * (b * b + b * b' + b' * b') := by ring
  have hb3 : 0 ≤ (b - b') * (b * b + b * b' + b' * b') := mul_nonneg (by linarith) hT
  constructor
  · rw [e1, e2]
    nlinarith
  · have : 0 ≤ (a - a') * (a * a + a * a' + a' * a') := le_trans (by positivity) key
    linarith

/-- **Monotonicity** (§5): on `[0, 1]²`, `f` is monotone in both arguments. -/
theorem realStep_mono {x y x' y' : ℝ} (hx0 : 0 ≤ x) (hxx : x ≤ x') (hx1 : x' ≤ 1) (hy0 : 0 ≤ y)
    (hyy : y ≤ y') (hy1 : y' ≤ 1) :
    (realStep (x, y)).1 ≤ (realStep (x', y')).1 ∧ (realStep (x, y)).2 ≤ (realStep (x', y')).2 :=
  by
  have hb' : 0 ≤ bArg x' y' := bArg_nonneg hx1 (hy0.trans hyy) hy1
  have hxy : x * y ≤ x' * y' := mul_le_mul hxx hyy hy0 (hx0.trans hxx)
  have hbb : bArg x' y' ≤ bArg x y := by unfold bArg; linarith
  have hsq : x * x ≤ x' * x' := mul_le_mul hxx hxx hx0 (hx0.trans hxx)
  have hd : 2 / 3 * (bArg x y - bArg x' y') ≤ aArg x y - aArg x' y' := by
    unfold aArg
    nlinarith
  obtain ⟨h1, h2⟩ := cube_compare hb' hbb (two_thirds_bArg_le hx0 (hxx.trans hx1))
    (two_thirds_bArg_le (hx0.trans hxx) hx1) hd
  simp only [realStep]
  constructor <;> linarith

/-- `f` maps `[0, 1]²` into itself. -/
theorem realStep_mem {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ (realStep (x, y)).1 ∧ (realStep (x, y)).1 ≤ 1 ∧ 0 ≤ (realStep (x, y)).2 ∧
      (realStep (x, y)).2 ≤ 1 := by
  have hb := bArg_nonneg hx1 hy0 hy1
  have ha := two_thirds_bArg_le (y := y) hx0 hx1
  have ha0 : 0 ≤ aArg x y := (by positivity : (0 : ℝ) ≤ 2 / 3 * bArg x y).trans ha
  have ha1 : aArg x y ≤ 1 := by
    unfold aArg bArg
    nlinarith [mul_nonneg hx0 hy0]
  have h3 : aArg x y ^ 3 ≤ 1 := pow_le_one₀ ha0 ha1
  have h8 : (2 / 3 * bArg x y) ^ 3 ≤ aArg x y ^ 3 :=
    pow_le_pow_left₀ (by positivity) ha 3
  have hb3 : 0 ≤ bArg x y ^ 3 := by positivity
  have ha3 : 0 ≤ aArg x y ^ 3 := by positivity
  simp only [realStep]
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  nlinarith

/-- **The error contracts** (§5): if both arguments are at least `1 - e` (`0 ≤ e ≤ 1`), both
outputs are at least `1 - 8 e³`. -/
theorem realStep_error {e x y : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hx : 1 - e ≤ x) (hx1 : x ≤ 1)
    (hy : 1 - e ≤ y) (hy1 : y ≤ 1) :
    1 - 8 * e ^ 3 ≤ (realStep (x, y)).2 ∧ (realStep (x, y)).2 ≤ (realStep (x, y)).1 := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hb := bArg_nonneg hx1 hy0 hy1
  have ha := two_thirds_bArg_le (y := y) hx0 hx1
  have ha0 : 0 ≤ aArg x y := (by positivity : (0 : ℝ) ≤ 2 / 3 * bArg x y).trans ha
  have hxy : (1 - e) * (1 - e) ≤ x * y := mul_le_mul hx hy (by linarith) hx0
  have hxx : (1 - e) * (1 - e) ≤ x * x := mul_le_mul hx hx (by linarith) hx0
  have ha2 : aArg x y ≤ 2 * e := by
    unfold aArg bArg
    nlinarith
  have h8 : aArg x y ^ 3 ≤ (2 * e) ^ 3 := pow_le_pow_left₀ ha0 ha2 3
  have hb3 : 0 ≤ bArg x y ^ 3 := by positivity
  simp only [realStep]
  constructor <;> nlinarith

/-- **Rounding is a lower bound** (§5): for `X, Y ≤ M`, one rounded round stays below `f` at
`(X/M, Y/M)`, coordinatewise. -/
theorem roundStep_le {M X Y : ℕ} (hM : 0 < M) (hX : X ≤ M) (hY : Y ≤ M) :
    ((roundStep M (X, Y)).1 : ℝ) / M ≤ (realStep ((X : ℝ) / M, (Y : ℝ) / M)).1 ∧
      ((roundStep M (X, Y)).2 : ℝ) / M ≤ (realStep ((X : ℝ) / M, (Y : ℝ) / M)).2 := by
  have hXY : X * Y ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul hX hY
  have hXX : X ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hX 2
  have hB : numB M X Y ≤ M ^ 2 := Nat.sub_le _ _
  have hU : numU M X Y ≤ 3 * M ^ 2 := by unfold numU; omega
  have hU3 : numU M X Y ^ 3 ≤ 27 * M ^ 6 := by
    calc numU M X Y ^ 3 ≤ (3 * M ^ 2) ^ 3 := Nat.pow_le_pow_left hU 3
      _ = 27 * M ^ 6 := by ring
  have cB : (numB M X Y : ℝ) = (M : ℝ) ^ 2 - X * Y := by
    rw [numB, Nat.cast_sub hXY]
    push_cast
    ring
  have cU : (numU M X Y : ℝ) = 2 * numB M X Y + (M : ℝ) ^ 2 - X ^ 2 := by
    rw [numU, Nat.cast_sub (by omega)]
    push_cast
    ring
  have cV : (numV M X Y : ℝ) = 27 * (M : ℝ) ^ 6 - numU M X Y ^ 3 := by
    rw [numV, Nat.cast_sub hU3]
    push_cast
    ring
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hD : (0 : ℝ) < 27 * (M : ℝ) ^ 6 := by positivity
  have e1 : (realStep ((X : ℝ) / M, (Y : ℝ) / M)).1 =
      (numV M X Y + 4 * numB M X Y ^ 3 : ℝ) / (27 * (M : ℝ) ^ 6) := by
    simp only [realStep, aArg, bArg]
    rw [cV, cU, cB]
    field_simp
    ring
  have e2 : (realStep ((X : ℝ) / M, (Y : ℝ) / M)).2 =
      (numV M X Y : ℝ) / (27 * (M : ℝ) ^ 6) := by
    simp only [realStep, aArg, bArg]
    rw [cV, cU, cB]
    field_simp
    ring
  have d1 : ((roundStep M (X, Y)).1 : ℝ) ≤
      (M * (numV M X Y + 4 * numB M X Y ^ 3) : ℝ) / (27 * (M : ℝ) ^ 6) := by
    have := Nat.cast_div_le (α := ℝ) (m := M * (numV M X Y + 4 * numB M X Y ^ 3))
      (n := 27 * M ^ 6)
    simpa [roundStep] using this
  have d2 : ((roundStep M (X, Y)).2 : ℝ) ≤ (M * numV M X Y : ℝ) / (27 * (M : ℝ) ^ 6) := by
    have := Nat.cast_div_le (α := ℝ) (m := M * numV M X Y) (n := 27 * M ^ 6)
    simpa [roundStep] using this
  rw [e1, e2]
  constructor
  · rw [div_le_iff₀ hMr]
    calc ((roundStep M (X, Y)).1 : ℝ) ≤ _ := d1
      _ = _ := by field_simp
  · rw [div_le_iff₀ hMr]
    calc ((roundStep M (X, Y)).2 : ℝ) ≤ _ := d2
      _ = _ := by field_simp

/-- **The rounded iterates stay below the real ones** (§5): for every `r`, `X_r / M ≤ x_r` and
`Y_r / M ≤ y_r`, where `(x_r, y_r) = f^r(4/27, 0)`; moreover `X_r, Y_r ≤ M` and
`(x_r, y_r) ∈ [0, 1]²`. -/
theorem roundStep_iterate_le {M : ℕ} (hM : 0 < M) (r : ℕ) :
    ((((roundStep M)^[r] (roundStart M)).1 : ℝ) / M ≤ (realStep^[r] (4 / 27, 0)).1 ∧
      (((roundStep M)^[r] (roundStart M)).2 : ℝ) / M ≤ (realStep^[r] (4 / 27, 0)).2) ∧
    (((roundStep M)^[r] (roundStart M)).1 ≤ M ∧ ((roundStep M)^[r] (roundStart M)).2 ≤ M) ∧
    (0 ≤ (realStep^[r] (4 / 27, 0)).1 ∧ (realStep^[r] (4 / 27, 0)).1 ≤ 1 ∧
      0 ≤ (realStep^[r] (4 / 27, 0)).2 ∧ (realStep^[r] (4 / 27, 0)).2 ≤ 1) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  induction r with
  | zero =>
    simp only [Function.iterate_zero, id, roundStart, Nat.cast_zero, zero_div]
    refine ⟨⟨?_, le_rfl⟩, ⟨by omega, Nat.zero_le _⟩, by norm_num⟩
    rw [div_le_iff₀ hMr]
    calc ((4 * M / 27 : ℕ) : ℝ) ≤ ((4 * M : ℕ) : ℝ) / 27 := Nat.cast_div_le
      _ = 4 / 27 * M := by push_cast; ring
  | succ r ih =>
    obtain ⟨⟨hX, hY⟩, ⟨hXM, hYM⟩, hx0, hx1, hy0, hy1⟩ := ih
    set p := (roundStep M)^[r] (roundStart M) with hp
    set q := realStep^[r] (4 / 27, 0) with hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hp, ← hq]
    have hpX : (0 : ℝ) ≤ (p.1 : ℝ) / M := by positivity
    have hpY : (0 : ℝ) ≤ (p.2 : ℝ) / M := by positivity
    have hpX1 : (p.1 : ℝ) / M ≤ 1 := hX.trans hx1
    have hpY1 : (p.2 : ℝ) / M ≤ 1 := hY.trans hy1
    have hr := roundStep_le (X := p.1) (Y := p.2) hM hXM hYM
    have hm := realStep_mono hpX hX hx1 hpY hY hy1
    have hmem := realStep_mem hpX hpX1 hpY hpY1
    have hmem' := realStep_mem hx0 hx1 hy0 hy1
    have hq' : q = (q.1, q.2) := rfl
    have hp' : roundStep M p = roundStep M (p.1, p.2) := rfl
    rw [hp', hq']
    refine ⟨⟨hr.1.trans hm.1, hr.2.trans hm.2⟩, ⟨?_, ?_⟩, hmem'⟩
    · have h1 : ((roundStep M (p.1, p.2)).1 : ℝ) / M ≤ 1 := hr.1.trans hmem.2.1
      rw [div_le_one hMr] at h1
      exact_mod_cast h1
    · have h1 : ((roundStep M (p.1, p.2)).2 : ℝ) / M ≤ 1 := hr.2.trans hmem.2.2.2
      rw [div_le_one hMr] at h1
      exact_mod_cast h1

/-- **The 95th round of the message recursion** (§5):
`x₉₅ ≥ 999999791 / 10⁹` and `y₉₅ ≥ 999999751 / 10⁹`. -/
theorem realStep_iterate_95 :
    (999999791 : ℝ) / 10 ^ 9 ≤ (realStep^[95] (4 / 27, 0)).1 ∧
      (999999751 : ℝ) / 10 ^ 9 ≤ (realStep^[95] (4 / 27, 0)).2 := by
  have h := (roundStep_iterate_le (M := 10 ^ 9) (by norm_num) 95).1
  rw [roundStep_iterate_95] at h
  norm_num at h ⊢
  exact h

end Propagation

/-! ## Part F. Unavailable ports (§6) -/

section Ports

variable {n m : ℕ} {W : Fin m → Fin 3 → Fin n}

/-- **Removing ports, position form** (§6). If every site `i ∈ S₀` fills position `0` or `2` of
its minority line `μ i`, the sites whose minority line lies in a set `P` of ports number at most
`2 |P|`: each line has two extreme positions. -/
theorem card_filter_mem_le (S₀ : Finset (Fin n)) (μ : Fin n → Fin m)
    (hμ : ∀ i ∈ S₀, W (μ i) 0 = i ∨ W (μ i) 2 = i) (P : Finset (Fin m)) :
    (S₀.filter fun i => μ i ∈ P).card ≤ 2 * P.card := by
  classical
  have hsub : S₀.filter (fun i => μ i ∈ P) ⊆ P.biUnion fun c => {W c 0, W c 2} := by
    intro i hi
    obtain ⟨hiS, hiP⟩ := mem_filter.1 hi
    refine mem_biUnion.2 ⟨μ i, hiP, ?_⟩
    rcases hμ i hiS with h | h <;> simp [h]
  calc (S₀.filter fun i => μ i ∈ P).card ≤ (P.biUnion fun c => {W c 0, W c 2}).card :=
        card_le_card hsub
    _ ≤ ∑ c ∈ P, ({W c 0, W c 2} : Finset (Fin n)).card := card_biUnion_le
    _ ≤ ∑ _c ∈ P, 2 := sum_le_sum fun _ _ => card_le_two
    _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Removing ports** (§6). If every site of `S₀` is a left or right site with minority line
`μ i`, removing a set `P` of ports removes at most `2 |P|` sites of `S₀`. -/
theorem card_sites_le (S₀ : Finset (Fin n)) (μ : Fin n → Fin m)
    (hμ : ∀ i ∈ S₀, LeftSite W i (μ i) ∨ RightSite W i (μ i)) (P : Finset (Fin m)) :
    (S₀.filter fun i => μ i ∈ P).card ≤ 2 * P.card :=
  card_filter_mem_le S₀ μ (fun i hi => (hμ i hi).elim (fun h => Or.inr h.1.1)
    (fun h => Or.inl h.1.1)) P

/-- **One port, at most two sites** (§6): a line is the minority line of at most two sites. -/
theorem card_minority_le (S₀ : Finset (Fin n)) (μ : Fin n → Fin m)
    (hμ : ∀ i ∈ S₀, LeftSite W i (μ i) ∨ RightSite W i (μ i)) (c : Fin m) :
    (S₀.filter fun i => μ i = c).card ≤ 2 := by
  have := card_sites_le S₀ μ hμ {c}
  simpa using this

end Ports

end PortInversion

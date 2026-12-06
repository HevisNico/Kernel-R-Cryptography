# General.lean: the structural half of the dichotomy, for every deterministic system

Build: `lake build` in this folder (Lean v4.35.0, Mathlib v4.35.0, `warningAsError = true`).
`General` is added to `lakefile.toml` (lib + default target) and to `Audit.lean`
(`auditedModules`). Result: build succeeds, no `sorry`, audit reports
"914 declarations checked; only propext, Classical.choice, Quot.sound" (785 before).
Axioms: only the three standard ones. Nothing in the repository was modified; the work lives
in `learning-manufacture/lean/`.

## Framework (`General.System`)

* `System σ α`: `step : σ → α → σ`, `init : σ`.
* `runFrom s h = h.foldl step s`, `run h = runFrom init h`.
* `Reach A s`: `s` is reachable from `init` with lessons of `A : Set α` (repetitions allowed).
* `CommuteOn A`: `∀ s, Reach A s → ∀ a ∈ A, ∀ b ∈ A, step (step s a) b = step (step s b) a`.
* `OrderFree A`: `∀ s, Reach A s → ∀ l l', l ~ l' → (∀ x ∈ l, x ∈ A) → runFrom s l = runFrom s l'`.
* `Admissible K h`: `(h : Multiset α) = K` (h enumerates the curriculum K).
* `Predictable K`: `∀ h h', Admissible K h → Admissible K h' → run h = run h'`.
* `Paths K s = {h | Admissible K h ∧ run h = s}`; `Final A s`: `∀ a ∈ A, step s a = s`.
* `FairOrder A` (every lesson recurs forever), `runSeq`, `Stabilises f m g`.

## Statements proved

(1) Commutation implies order independence
* `runFrom_perm`: `CommuteOn A → l ~ l' → Reach A s → (∀ x ∈ l, x ∈ A) → runFrom s l = runFrom s l'`.
* `commuteOn_iff_orderFree`: `CommuteOn A ↔ OrderFree A`.
* `predictable_of_commuteOn`: `CommuteOn {x | x ∈ K} → Predictable K`.
* `predictable_not_commuteOn` (a counterexample): for an explicit system `witness : System ℕ Bool`,
  `Predictable {true,false}` holds but `CommuteOn` fails. Commutation is sufficient but not
  necessary for predictability from the initial state; it is necessary and sufficient for
  order independence from *every* reachable state.

(2) Predictable implies no secret path
* `paths_eq_admissible`: `Predictable K → Admissible K h → Paths K (run h) = {h' | Admissible K h'}`.
* `published_order_is_path`: `Predictable ↑l → Admissible ↑l h → l ∈ Paths ↑l (run h)`. The
  published listing of the curriculum is itself a path to the final.

(3) A secret past needs non-commuting lessons
* `secret_needs_noncommuting`: `Admissible K h → Admissible K h' → run h ≠ run h' →
  ∃ s a b, Reach {x | x ∈ K} s ∧ a ∈ K ∧ b ∈ K ∧ a ≠ b ∧ step (step s a) b ≠ step (step s b) a`.
* `final_unique_of_commuteOn`: `CommuteOn A →` two reachable finals are equal (this needs no
  monotonicity, termination or finiteness).
* `noncommuting_of_two_finals`: the contrapositive, with `a ≠ b`.
* `limit_final`: the limit of a stabilising fair run is a reachable final.
* `fair_limit_unique`: `CommuteOn A →` any two stabilising fair runs have the same limit.
  Stabilisation is a separate hypothesis (a counter mod 2 commutes and never stabilises). For the
  net it is `OrderNecessity.Net.run_final`.

(4) Bridge to the guarded `Net` (`General.NetBridge`)
* `sys N := ⟨N.step, fun _ => 0⟩`, `reach_iff : (sys N).Reach {L | L ∈ K} g ↔ N.Reach K g`,
  `final_iff` (definitional).
* **`commuteOn_of_noCompetition`: `N.NoCompetition K → (sys N).CommuteOn {L | L ∈ K}`.** Any
  two lessons of the curriculum commute at every reachable state of a competition-free net.
  The proof goes by induction along the DAG on a firing-count identity
  `[c fires on (g,a)] + [c fires on (g·a, b)] = [c fires on (g,b)] + [c fires on (g·b, a)]`
  (`FId`). It gives a per-port activation identity (`AId`), and then a four-case analysis at each
  cell: pulsed sets empty or not, equal or disjoint. The case analysis uses only two facts: a
  non-empty pulsed set is unchanged when another lesson goes first (monotonicity plus
  no competition), and distinct occurring sets are disjoint. It does not use `final_eq_formula`
  or uniformity.
* `competition_of_noncommuting`: a non-commuting pair at a reachable state ⇒ `∃ c, Competition K c`.
* `predictable_of_noCompetition`: `NoCompetition K → (sys N).Predictable K.val` (each lesson
  once, any order, same state).
* `order_trace_needs_competition'`: the same statement as
  `OrderNecessity.Net.order_trace_needs_competition`, proved via general (3) plus the bridge.
  This is an independent second proof that does not go through the explicit formula.
* `competition_not_noncommuting`: for a one-cell net `capZero` (cap 0) and `K = {{0,1},{0}}`,
  `Competition K 0` holds and `CommuteOn` holds. Competition is necessary for a secret past
  but does not imply non-commutation, so the converse of the bridge is false.

How these fit together for the net:
`two different reachable finals ⇒ ¬ CommuteOn ⇒ Competition`. Neither arrow reverses: the
first by `predictable_not_commuteOn`, the second by `competition_not_noncommuting`.

## Honest scope

* This is the **structural** half only. It characterises when the past *cannot* be hidden
  (commutation makes every enumeration of the curriculum a path) and what is *necessary* to hide
  it (a non-commuting pair at a reachable state). It says nothing about computational hardness:
  non-commutation does not make a path hard to find, sample or invert. Hardness stays
  conditional (Goldreich-type assumptions, `OrderGoldreich`/`Headline`).
* `Reach` allows repeated lessons. The Lean hypothesis `CommuteOn` is therefore slightly
  stronger than what the permutation proof uses, which is only states reached by prefixes of
  enumerations of `K`. The witness state in (3) is stated as reachable in this coarser sense.
* Predictability from `init` alone has no local characterisation here: `witness` shows that
  order independence can survive non-commutation (differences that cancel later).

## Relation to rewriting / concurrency theory (what is known vs new)

* Known: the permutation lemma for commuting actions is folklore. Mathlib has
  `List.Perm.foldl_eq'` with commutation at *all* states. In trace theory (Cartier–Foata 1969;
  Mazurkiewicz 1977), words equivalent under an independence relation act identically.
  The one-step diamond `step (step s a) b = step (step s b) a` is strong confluence of the
  labelled relation `s → step s a`. Confluence and uniqueness of normal forms (here: finals)
  follow directly, with no termination needed. Newman's lemma (1942), which needs termination
  and only local joinability, is not required because the joins are one-step and exact.
  `final_unique_of_commuteOn` is the usual "unique normal form" consequence. The
  stabilisation-plus-uniqueness pattern for fair runs is the "abelian property" of chip-firing /
  abelian sandpiles (Dhar 1990; Björner–Lovász–Shor 1991; Diaconis–Fulton).
* Restricting to reachable states (`CommuteOn` on `Reach A`) and the exact equivalence
  `CommuteOn ↔ OrderFree` are elementary but convenient formulations. They are probably
  folklore, not new mathematics.
* New, specific to this project: the bridge `commuteOn_of_noCompetition`, which says the
  guarded net's "no competition" condition (a condition on *which pulsed sets occur*) implies
  the diamond property on reachable states. This places `OrderNecessity` as an instance of the
  general framework and gives a second proof of `order_trace_needs_competition`. Also new are
  the two counterexamples, which separate the three notions (different finals, non-commutation,
  competition).

import SpineProof

/-! # The spine: from kernel-R's learner to `NP ⊄ P/poly` and `P ≠ NP`, with one open hypothesis

Textbook definitions and the final theorems only. Every proof is one line, `by exact` a theorem of
`SpineProof.lean`, whose definitions have the same bodies as the ones below (they are
non-recursive, or refer to repository and Mathlib types, so the two copies are definitionally
equal). Every decision of a non-decidable proposition uses the instance `Classical.propDecidable`,
written explicitly, here and in `SpineProof.lean`.

The chain (phase 1 of the spine design; links L0–L8).
* **The learner (L0–L2).** The natural learner writes a lesson iff it is disjoint from the current
  state (`learnStep`); it is literally one guarded cell, threshold 1 and cap 1, of kernel-R's
  network `OrderNecessity.Net` (`cell_eq_learn`). Its *lived pasts* are the states it can produce
  from the blank state, its *lived futures* the states from which it can still reach the full
  state. They are the packing unions `M2.arrowA c` and their complements `M2.arrowB c`
  (`livedPast_eq`, `livedFuture_eq`), disjoint iff the curriculum has no exact cover
  (`native_disjoint_iff`). Every invariant separates them, and the lived pasts are themselves an
  invariant iff there is no exact cover (`invariant_separates`, `livedPast_invariant_iff`).
* **Circuits (L4, L5).** `CircuitSizeLE f s`: `f` has a straight-line program over AND, OR, NOT,
  variables and constants with at most `s` entries (`MonoCircuit.NSeq`). Three strengths of the
  lower bound on a family of curricula, `SepLowerBound ⇒ InvLowerBound ⇒ MemLowerBound`
  (`sep_to_inv`, `inv_to_mem`). Hard-wiring one curriculum into a circuit for the native slice
  keeps its size (`hardwire`), so each strength refutes `NativeInPpoly` (`spine_mem`, `spine_inv`,
  `spine_sep`).
* **The hypothesis.** `MissingLowerBound`: the separator form on a sequence of `A₅` instance
  curricula (`instanceCurriculum`, the curriculum `C_b` of `GadgetCurriculum.lean` relabelled onto
  `Fin N` ports; no exact cover iff unsatisfiable, `instanceCurriculum_hasExactCover_iff`).
  `spine : MissingLowerBound → ¬ NativeInPpoly`.
* **Strings (L6).** `encodeEC` writes an instance as a bit string with a unary header;
  `ExactCoverLang` is the native-pair language as a set of strings; `nativeInPpoly_of_inPpoly`, so
  `spine_ec : MissingLowerBound → ¬ InPpoly ExactCoverLang`.
* **Classes (L7, L8).** `InP` and `InNP` on Mathlib's multi-stack Turing machines
  (`Turing.TM2ComputableInPolyTime`); `np_not_in_ppoly` and `p_ne_np`.

Orientation. `SeparatesNative` is `true` on lived pasts and `false` on lived futures, like
`M2.Separates` (`ArrowPair.lean`). CIRCUIT-RUNGS and `PinnedSplit.IsSeparator` use the opposite
orientation (`false` on lived pasts). One negation converts (`separatesNative_not`) and costs one
entry (`circuitSizeLE_not`), so no polynomial bound depends on the choice.

Status. This is a reduction pipeline, not a lower bound: all the difficulty is in
`MissingLowerBound`. It is the one open hypothesis, and it implies `NP ⊄ P/poly` (with `ECinNP`),
so it faces the known barriers (natural proofs, algebrisation). Two classical facts enter as
explicit hypotheses, defined as propositions and never postulated: `ECinNP` (Exact Cover is in NP;
immediate on paper, the witness is the selection vector of the lessons) and `PsubPpoly`
(`P ⊆ P/poly`; Savage 1972, Pippenger–Fischer 1979). Not formalised: those two facts on Mathlib's
Turing machines (each needs machine-level work: a verified verifier, a tableau simulation by
circuits), and the Cook–Levin step that makes the hypothesis canonical. Not in these files (later
phases): the rungs that test the hypothesis on weak classes (S1 and S2 are proved in
`GadgetCurriculum.lean` and `RankBounds.lean`; decision trees, degree invariants, AC⁰ and AC⁰[p]
through literal projections are not wired in), and the universality branch (`UniversalPair.lean`
with a size bound). Mathlib has no P, NP or P/poly: the definitions of Part D are ours, written
against Mathlib's Turing machine API so that a later library can replace them by proving them
equivalent. Everything else in the chain is proved.
-/

namespace Spine

open Finset
open scoped List

/-! ## Part A. The learner and its native pair -/

section Learner

variable {α : Type} [DecidableEq α]

/-- One lived step of the natural learner (kernel-R's guarded cell at threshold 1, cap 1):
lesson `L` is written iff it is disjoint from the current state `U`. -/
def learnStep (U L : Finset α) : Finset α := if Disjoint L U then U ∪ L else U

/-- The state reached by living the lessons of `c`, in this order, from the state `U`. -/
def learn (U : Finset α) (c : List (Finset α)) : Finset α := c.foldl learnStep U

/-- **Lived pasts**: the states produced from the blank state by living some sub-multiset of the
curriculum, in some order. -/
def LivedPast (c : List (Finset α)) : Set (Finset α) :=
  {w | ∃ c' : List (Finset α), c' <+~ c ∧ learn ∅ c' = w}

/-- **L1a.** Lived pasts are exactly the packing unions `M2.arrowA c`. -/
theorem livedPast_eq (c : List (Finset α)) : LivedPast c = M2.arrowA c := by
  exact SpineProof.livedPast_eq c

end Learner

section Native

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Lived futures**: the states from which living some sub-multiset of the curriculum reaches
the full state. -/
def LivedFuture (c : List (Finset α)) : Set (Finset α) :=
  {w | ∃ c' : List (Finset α), c' <+~ c ∧ learn w c' = univ}

/-- The curriculum has an exact cover of all ports: the full state is a lived past. -/
def HasExactCover (c : List (Finset α)) : Prop := (univ : Finset α) ∈ LivedPast c

/-- An **invariant** of the learner: it contains the blank state, excludes the full state, and is
closed under lived steps `w ↦ w ∪ L` (`L ∈ c`, `L` disjoint from `w`). -/
def IsInvariant (c : List (Finset α)) (I : Set (Finset α)) : Prop :=
  (∅ : Finset α) ∈ I ∧ (univ : Finset α) ∉ I ∧
    ∀ w L, w ∈ I → L ∈ c → Disjoint L w → w ∪ L ∈ I

/-- The state written in the port bits `x`. -/
def stateOf (x : α → Bool) : Finset α := univ.filter fun p => x p = true

/-- A **separator** of the native pair: `true` on every lived past, `false` on every lived
future, anything elsewhere. -/
def SeparatesNative (c : List (Finset α)) (f : (α → Bool) → Bool) : Prop :=
  (∀ x, stateOf x ∈ LivedPast c → f x = true) ∧ ∀ x, stateOf x ∈ LivedFuture c → f x = false

/-- The indicator of a set of states, as a function of the port bits (classical decision). -/
noncomputable def indicator (I : Set (Finset α)) : (α → Bool) → Bool :=
  fun x => @decide (stateOf x ∈ I) (Classical.propDecidable _)

/-- **L0.** Living a curriculum on one guarded cell of `OrderNecessity.Net` (threshold 1, cap 1:
kernel-R's idealised network, `HardHalf.oneCell`) produces the learner's state. -/
theorem cell_eq_learn (U : Finset α) (c : List (Finset α)) :
    c.foldl (fun g L => (HardHalf.oneCell α).step g L) (HardHalf.ind U) =
      HardHalf.ind (learn U c) := by
  exact SpineProof.cell_eq_learn U c

/-- **L1b.** Lived futures are exactly the complements of packing unions `M2.arrowB c`. -/
theorem livedFuture_eq (c : List (Finset α)) : LivedFuture c = M2.arrowB c := by
  exact SpineProof.livedFuture_eq c

/-- An exact cover in the sense of `Plurality.lean`: a sub-multiset of pairwise disjoint lessons
whose union is all ports. -/
theorem hasExactCover_iff (c : List (Finset α)) :
    HasExactCover c ↔ ∃ P, M2.ExactCover c univ P := by
  exact SpineProof.hasExactCover_iff c

/-- **L1c.** The native pair is disjoint iff the curriculum has no exact cover of all ports. -/
theorem native_disjoint_iff (c : List (Finset α)) :
    Disjoint (LivedPast c) (LivedFuture c) ↔ ¬ HasExactCover c := by
  exact SpineProof.native_disjoint_iff c

/-- **L2a.** Every invariant separates. -/
theorem invariant_separates {c : List (Finset α)} {I : Set (Finset α)} (hI : IsInvariant c I) :
    SeparatesNative c (indicator I) := by
  exact SpineProof.invariant_separates hI

/-- **L2b.** The lived pasts form an invariant (then the least one) iff there is no exact
cover. -/
theorem livedPast_invariant_iff (c : List (Finset α)) :
    IsInvariant c (LivedPast c) ↔ ¬ HasExactCover c := by
  exact SpineProof.livedPast_invariant_iff c

/-- **Orientation.** A test that is `false` on lived pasts and `true` on lived futures (the
orientation of CIRCUIT-RUNGS and `PinnedSplit.IsSeparator`) gives a separator by one negation. -/
theorem separatesNative_not {c : List (Finset α)} {g : (α → Bool) → Bool}
    (hA : ∀ x, stateOf x ∈ LivedPast c → g x = false)
    (hB : ∀ x, stateOf x ∈ LivedFuture c → g x = true) :
    SeparatesNative c (fun x => !g x) := by
  exact SpineProof.separatesNative_not hA hB

end Native

/-! ## Part B. Circuits -/

/-- **Circuit size.** `f` is an entry of a straight-line program with at most `s` entries, each
an input variable, a constant, or the AND / OR / NOT of earlier entries (`MonoCircuit.NSeq l k`,
NegPoly.lean: `l` newest first, `k` NOT entries; inputs and constants are counted). This is
De Morgan circuit size up to an additive `|X| + 2`. -/
def CircuitSizeLE {X : Type} (f : (X → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (l : List ((X → Bool) → Bool)) (k : ℕ), MonoCircuit.NSeq l k ∧ f ∈ l ∧ l.length ≤ s

/-- Every Boolean function of finitely many bits has a circuit of some finite size: a bound "no
circuit of size `s`" restricts size, never expressibility. -/
theorem exists_circuitSizeLE {X : Type} [Fintype X] [DecidableEq X] (f : (X → Bool) → Bool) :
    ∃ s, CircuitSizeLE f s := by
  exact SpineProof.exists_circuitSizeLE f

/-- A negation costs one entry. -/
theorem circuitSizeLE_not {X : Type} {f : (X → Bool) → Bool} {s : ℕ} (h : CircuitSizeLE f s) :
    CircuitSizeLE (fun x => !f x) (s + 1) := by
  exact SpineProof.CircuitSizeLE.not h

/-- **Separators exist.** With no exact cover the native pair has a separator (the indicator of
the lived pasts), with a circuit of some finite size. -/
theorem exists_separator_circuit {α : Type} [Fintype α] [DecidableEq α] {c : List (Finset α)}
    (h : ¬ HasExactCover c) : ∃ f s, SeparatesNative c f ∧ CircuitSizeLE f s := by
  exact SpineProof.exists_separator_circuit h

/-! ## Part C. The three lower bounds, the native slices and the missing lower bound -/

/-- **(Mem)** For every degree `e`, the lived pasts of some member `C i` (a curriculum on the ports
`Fin (N i)`) have no circuit of size `(N i + |C i| + 2)^e`. The weakest strength: no disjointness
is needed. -/
def MemLowerBound (N : ℕ → ℕ) (C : (i : ℕ) → List (Finset (Fin (N i)))) : Prop :=
  ∀ e : ℕ, ∃ i, ¬ CircuitSizeLE (indicator (LivedPast (C i))) ((N i + (C i).length + 2) ^ e)

/-- **(Inv)** No exact cover anywhere, and for every degree `e` some member has no invariant with
a circuit of size `(N i + |C i| + 2)^e`. -/
def InvLowerBound (N : ℕ → ℕ) (C : (i : ℕ) → List (Finset (Fin (N i)))) : Prop :=
  (∀ i, ¬ HasExactCover (C i)) ∧
    ∀ e : ℕ, ∃ i, ∀ I, IsInvariant (C i) I →
      ¬ CircuitSizeLE (indicator I) ((N i + (C i).length + 2) ^ e)

/-- **(Sep)** No exact cover anywhere (so separators exist and the bound is not vacuous), and for
every degree `e` some member has no separator with a circuit of size `(N i + |C i| + 2)^e`. -/
def SepLowerBound (N : ℕ → ℕ) (C : (i : ℕ) → List (Finset (Fin (N i)))) : Prop :=
  (∀ i, ¬ HasExactCover (C i)) ∧
    ∀ e : ℕ, ∃ i, ∀ f, SeparatesNative (C i) f →
      ¬ CircuitSizeLE f ((N i + (C i).length + 2) ^ e)

/-- (Sep) ⇒ (Inv): every invariant separates. -/
theorem sep_to_inv {N : ℕ → ℕ} {C : (i : ℕ) → List (Finset (Fin (N i)))}
    (h : SepLowerBound N C) : InvLowerBound N C := by
  exact SpineProof.sep_to_inv h

/-- (Inv) ⇒ (Mem): with no exact cover the lived pasts are an invariant. -/
theorem inv_to_mem {N : ℕ → ℕ} {C : (i : ℕ) → List (Finset (Fin (N i)))}
    (h : InvLowerBound N C) : MemLowerBound N C := by
  exact SpineProof.inv_to_mem h

/-- Variables of the native slice `(m, k)`: the incidence bits `(i, p)` ("lesson `i` holds port
`p`") and the state bits `p`. -/
abbrev NVar (m k : ℕ) := (Fin k × Fin m) ⊕ Fin m

/-- The curriculum written in the incidence bits. -/
def curOf {m k : ℕ} (x : NVar m k → Bool) : List (Finset (Fin m)) :=
  List.ofFn fun i : Fin k => univ.filter fun p => x (.inl (i, p)) = true

/-- The state written in the state bits. -/
def stOf {m k : ℕ} (x : NVar m k → Bool) : Finset (Fin m) :=
  univ.filter fun p => x (.inr p) = true

/-- **The native-pair function**, slice `(m, k)`: is the written state a lived past of the written
curriculum? This is Exact Cover of a target set by a sub-multiset of lessons, NP-complete
[classical: Karp 1972]. -/
noncomputable def nativeFn (m k : ℕ) (x : NVar m k → Bool) : Bool :=
  @decide (stOf x ∈ LivedPast (curOf x)) (Classical.propDecidable _)

/-- **Native ∈ P/poly**: one polynomial bounds the circuit size of every slice. -/
def NativeInPpoly : Prop :=
  ∃ e : ℕ, ∀ m k : ℕ, CircuitSizeLE (nativeFn m k) ((m + k + 2) ^ e)

/-- **L5 (hard-wiring).** A circuit for the slice `(m, |c|)` gives, by fixing the incidence bits
to those of `c`, a circuit of the same size for the lived pasts of `c`. One curriculum is enough
(TOPDOWN §1.3). -/
theorem hardwire {m : ℕ} (c : List (Finset (Fin m))) {s : ℕ}
    (h : CircuitSizeLE (nativeFn m c.length) s) : CircuitSizeLE (indicator (LivedPast c)) s := by
  exact SpineProof.hardwire c h

/-- **Spine, weakest hypothesis.** -/
theorem spine_mem {N : ℕ → ℕ} {C : (i : ℕ) → List (Finset (Fin (N i)))}
    (h : MemLowerBound N C) : ¬ NativeInPpoly := by
  exact SpineProof.spine_mem h

/-- **Spine, invariant form.** -/
theorem spine_inv {N : ℕ → ℕ} {C : (i : ℕ) → List (Finset (Fin (N i)))}
    (h : InvLowerBound N C) : ¬ NativeInPpoly := by
  exact SpineProof.spine_inv h

/-- **Spine, separator form.** -/
theorem spine_sep {N : ℕ → ℕ} {C : (i : ℕ) → List (Finset (Fin (N i)))}
    (h : SepLowerBound N C) : ¬ NativeInPpoly := by
  exact SpineProof.spine_sep h

/-- The instance curriculum `C_b` of the group system `(W, b)` (`GadgetCurriculum.curriculum`,
LINEAR-INVARIANTS §1.1: constraints `x_{W j 0} x_{W j 1} x_{W j 2} = b_j`), relabelled onto the
ports `Fin |Port m G|` by `Fintype.equivFin`, so that one native language contains every
member. -/
noncomputable def instanceCurriculum {n m : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) :
    List (Finset (Fin (Fintype.card (GadgetCurriculum.Port m G)))) :=
  (GadgetCurriculum.curriculum W b).map
    (Finset.map (Fintype.equivFin (GadgetCurriculum.Port m G)).toEmbedding)

/-- The relabelled instance curriculum has an exact cover iff `b` is satisfiable
(`GadgetCurriculum.satisfiable_iff_exists_exactCover`, transported along the relabelling). -/
theorem instanceCurriculum_hasExactCover_iff {n m : ℕ} {G : Type} [Group G] [Fintype G]
    [DecidableEq G] (W : Fin m → Fin 3 → Fin n) (b : Fin m → G) :
    HasExactCover (instanceCurriculum W b) ↔ GadgetCurriculum.Satisfiable W b := by
  exact SpineProof.instanceCurriculum_hasExactCover_iff W b

/-- Some `A₅` instance curriculum has no exact cover: two constraints on one scope with
right-hand sides `1` and `(0 1)(2 3)`. -/
theorem exists_instance_noCover :
    ∃ (W : Fin 2 → Fin 3 → Fin 3) (b : Fin 2 → alternatingGroup (Fin 5)),
      ¬ HasExactCover (instanceCurriculum W b) := by
  exact SpineProof.exists_instance_noCover

/-- **THE MISSING LOWER BOUND** [open]. Some sequence of `A₅` systems (hosts `W i`, right-hand
sides `b i`) has instance curricula with no exact cover and no polynomial-size circuit
separating lived pasts from lived futures. The size of member `i` is ports plus lessons plus 2;
for `A₅` there are `182 m i` ports and at most `60 n i + 3600 m i` lessons.

Why it is not vacuous.
1. *Separators exist.* The first conjunct of `SepLowerBound` is "no exact cover", which for these
   curricula is "unsatisfiable" (`instanceCurriculum_hasExactCover_iff`). Under it every member
   has a separator, and every separator has a circuit of some finite size
   (`exists_separator_circuit`, `exists_circuitSizeLE`), so "every separator has circuit size
   `> size^e`" is a genuine size bound on a nonempty set of functions. Without the conjunct a
   member with an exact cover would have no separator at all, and the bound would hold vacuously.
   Unsatisfiable `A₅` systems exist (`exists_instance_noCover`).
2. *It is not refuted by easy hosts.* The hosts are existentially quantified: P/poly is
   non-uniform, so a random or non-constructive sequence suffices (TOPDOWN §1.3). The ladder
   hosts `H_L` of CIRCUIT-RUNGS §3 are excluded as witnesses: on them the separation problem is in
   NC¹ [paper, sketch], so their separators have polynomial-size circuits. A universal statement
   ("every unsatisfiable `A₅` system") would fail on them; this existential one makes no claim
   about them. The candidate witnesses are expanding hosts.
3. *It is not trivial in weak classes.* `A₅` is perfect, so its instance curricula have no
   subspace invariant over any field (rung S1: `GadgetCurriculum.not_invariant_subInv` with
   `GadgetCurriculum.noHom_alternatingGroup_five`), and the least rank `r_min(2)` of an invariant
   given by `F₂`-linear features grows with the satisfiability width (rung S2:
   `GadgetCurriculum.rMin_two_bounds_alternatingGroup_five`).

Weaker hypotheses also close the spine: `InvLowerBound`, `MemLowerBound` for any family
(`spine_inv`, `spine_mem`). Being open, and implying `NP ⊄ P/poly` (with `ECinNP`), this
hypothesis is where all the difficulty lies. -/
def MissingLowerBound : Prop :=
  ∃ (n m : ℕ → ℕ) (W : (i : ℕ) → Fin (m i) → Fin 3 → Fin (n i))
    (b : (i : ℕ) → Fin (m i) → alternatingGroup (Fin 5)),
    SepLowerBound (fun i => Fintype.card (GadgetCurriculum.Port (m i) (alternatingGroup (Fin 5))))
      (fun i => instanceCurriculum (W i) (b i))

/-- **SPINE.** The missing lower bound implies that the native-pair language has no
polynomial-size circuits. -/
theorem spine (h : MissingLowerBound) : ¬ NativeInPpoly := by
  exact SpineProof.spine h

/-! ## Part D. Strings: P/poly, P, NP -/

/-- A language: a set of bit strings. -/
abbrev Language := Set (List Bool)

/-- **`L ∈ P/poly`**: for some `e`, at every length `N` the membership function has a circuit of
size `(N + 2)^e`. -/
def InPpoly (L : Language) : Prop :=
  ∃ e : ℕ, ∀ N : ℕ, CircuitSizeLE
    (fun x : Fin N → Bool => @decide (List.ofFn x ∈ L) (Classical.propDecidable _)) ((N + 2) ^ e)

/-- The encoding of an instance of the slice `(m, k)`: `1^m 0 1^k 0`, then the `k·m` incidence
bits (lesson-major, `finProdFinEquiv`), then the `m` state bits. The unary header makes the
encoding injective and self-delimiting. -/
def encodeEC {m k : ℕ} (x : NVar m k → Bool) : List Bool :=
  List.replicate m true ++ false :: (List.replicate k true ++ false ::
    (List.ofFn (fun t : Fin (k * m) => x (.inl (finProdFinEquiv.symm t))) ++
      List.ofFn (fun p : Fin m => x (.inr p))))

/-- **Exact Cover** (the native-pair language), as a set of strings. -/
def ExactCoverLang : Language :=
  {l | ∃ (m k : ℕ) (x : NVar m k → Bool), l = encodeEC x ∧ nativeFn m k x = true}

/-- The encoding of an instance lies in `ExactCoverLang` iff the native function accepts it. -/
theorem encodeEC_mem_iff {m k : ℕ} (x : NVar m k → Bool) :
    encodeEC x ∈ ExactCoverLang ↔ nativeFn m k x = true := by
  exact SpineProof.encodeEC_mem_iff x

/-- **L6.** `ExactCoverLang ∈ P/poly` gives `NativeInPpoly` (exponent `2e`). -/
theorem nativeInPpoly_of_inPpoly (h : InPpoly ExactCoverLang) : NativeInPpoly := by
  exact SpineProof.nativeInPpoly_of_inPpoly h

/-- **SPINE, string form.** One hypothesis, nothing else. -/
theorem spine_ec (h : MissingLowerBound) : ¬ InPpoly ExactCoverLang := by
  exact SpineProof.spine_ec h

open Turing Computability in
/-- **`L ∈ P`**: a bundled multi-stack Turing machine of Mathlib (`Turing.FinTM2`) outputs
`[decide (x ∈ L)]` on input `x` within `poly(|x|)` steps (`Turing.TM2ComputableInPolyTime`). -/
def InP (L : Language) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
    (fun x => @decide (x ∈ L) (Classical.propDecidable _)))

open Turing Computability in
/-- **`L ∈ NP`**: a polynomial-time verifier on pairs (input, witness), the pair encoded by
Mathlib's `encodingProd`, and a polynomial bound on the witness length. -/
def InNP (L : Language) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (e : ℕ),
    Nonempty (TM2ComputableInPolyTime
      (encodingProd (encodingList Bool) (encodingList Bool)).encode encodeBool V) ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ x.length ^ e + e ∧ V (x, w) = true

/-- `P ⊆ P/poly` [classical: Savage 1972; Pippenger–Fischer 1979. Not formalised: on Mathlib's
Turing machines it needs a tableau simulation by circuits]. -/
def PsubPpoly : Prop := ∀ L, InP L → InPpoly L

/-- `Exact Cover ∈ NP` [classical, immediate on paper: the witness is the selection vector of the
lessons. Not formalised: on Mathlib's Turing machines it needs a hand-written verified
machine]. -/
def ECinNP : Prop := InNP ExactCoverLang

/-- `NP ⊄ P/poly`. -/
def NPnotInPpoly : Prop := ∃ L, InNP L ∧ ¬ InPpoly L

/-- `P ≠ NP`. -/
def PneNP : Prop := ∃ L, InNP L ∧ ¬ InP L

/-- **L7.** With `Exact Cover ∈ NP` [classical] as a hypothesis: `NP ⊄ P/poly`. -/
theorem np_not_in_ppoly (hEC : ECinNP) (h : MissingLowerBound) : NPnotInPpoly := by
  exact SpineProof.np_not_in_ppoly hEC h

/-- **L8.** With `P ⊆ P/poly` and `Exact Cover ∈ NP` [both classical] as hypotheses: `P ≠ NP`. -/
theorem p_ne_np (hP : PsubPpoly) (hEC : ECinNP) (h : MissingLowerBound) : PneNP := by
  exact SpineProof.p_ne_np hP hEC h

end Spine

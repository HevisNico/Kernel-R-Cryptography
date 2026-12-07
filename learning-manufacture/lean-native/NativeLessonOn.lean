import Training.NativeLessonNet

/-! # M2 on an invariant set: `NetMatchOn` and `agreeOn`

M2's `NetMatch D θ C A` asks the native cell `D` to agree with `cellNet θ C` at **every** state
bounded by the cap and every lesson of `A`. For the detector and readout cells of the native
gadget (M3) this blanket form is infeasible for `e^dose < 2` (it would need
`a + q < thr ≤ e^dose · min a q`). What the gadget needs is agreement only at the
(state, pulsed set) pairs that occur. This file restates M2's matching condition on

* an invariant set `I` of states, and
* for each state `k`, a set `A k` of pulsed sets that occur at `k`,

and proves that the M2 conclusions survive:

* `NetMatchOn.step_eq`: at `k ∈ I`, `S ∈ A k`, the native step is the `cellNet` step;
* `agreeOn`: from a state of `I`, along every history whose lessons occur at the states reached
  (`Occurs`), the native run and the `cellNet` run coincide and stay in `I`, provided `I` is
  closed under the steps used;
* `agreeOn_fixed`, `reach_agreeOn`: the same with a state-independent lesson set (via M2's own
  `runFrom_agree` / `reach_agree`);
* `NetMatch.toOn`: M2's blanket `NetMatch` is the special case `I = {k ≤ C}`, `A k = A`;
* `NetMatchOn.of_fire`: for `θ ≤ 1`, the write clause follows from the fire clause when every
  cap count is `≥ 1` (so only the fire decisions have to be checked). -/

namespace RecursiveLearning.Native.Lesson
open KernelR.Hybrid Set RecursiveLearning.Native RecursiveLearning.Native.Batch

/-- **`NetMatch` on an invariant set.** At every state `k ∈ I` (bounded by `C`) and every
non-empty pulsed set `S ∈ A k` occurring there, the fire predicate of `D` is the linear threshold
and a silent native write is the capped `Net` write. -/
structure NetMatchOn (D : LessonSys) (θ C : ℕ) (I : Set Counts)
    (A : Counts → Set (Finset Port)) : Prop where
  bounded : ∀ k ∈ I, ∀ p, k p ≤ C
  fire : ∀ k ∈ I, ∀ S ∈ A k, S.Nonempty → (D.fire k S = true ↔ θ ≤ ∑ p ∈ S, k p)
  write : ∀ k ∈ I, ∀ S ∈ A k, S.Nonempty → D.fire k S = false →
    ∀ p ∈ S, min (k p + 1) (D.K p) = min (k p + 1) C

variable {D : LessonSys} {θ C : ℕ} {I : Set Counts} {A : Counts → Set (Finset Port)}

/-- M2's blanket `NetMatch` is `NetMatchOn` on all bounded states. -/
theorem NetMatch.toOn {A' : Set (Finset Port)} (m : NetMatch D θ C A') :
    NetMatchOn D θ C {k | ∀ p, k p ≤ C} (fun _ => A') :=
  ⟨fun _ hk => hk, fun k hk S hS ne => m.fire k hk S hS ne,
    fun k hk S hS ne hf => m.write k hk S hS ne hf⟩

/-- Restriction to a smaller invariant set and fewer lessons. -/
theorem NetMatchOn.mono {I' : Set Counts} {A' : Counts → Set (Finset Port)}
    (m : NetMatchOn D θ C I A) (hI : I' ⊆ I) (hA : ∀ k ∈ I', A' k ⊆ A k) :
    NetMatchOn D θ C I' A' :=
  ⟨fun k hk => m.bounded k (hI hk), fun k hk S hS => m.fire k (hI hk) S (hA k hk hS),
    fun k hk S hS => m.write k (hI hk) S (hA k hk hS)⟩

/-- **One step agrees** at the occurring pairs. -/
theorem NetMatchOn.step_eq (m : NetMatchOn D θ C I A) {k : Counts} (hk : k ∈ I)
    {S : Finset Port} (hS : S ∈ A k) : D.step k S = (cellNet θ C).step k S := by
  funext p
  rw [step_cellNet]
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp [LessonSys.step_not_mem (D := D) (Finset.notMem_empty p)]
  have hb := m.bounded k hk
  cases hf : D.fire k S
  · have nlt : ¬ θ ≤ ∑ q ∈ S, k q := fun h => by
      have := (m.fire k hk S hS ne).2 h; rw [hf] at this; exact Bool.false_ne_true this
    rw [LessonSys.step_silent hf]
    unfold LessonSys.write
    by_cases hp : p ∈ S
    · have w := m.write k hk S hS ne hf p hp
      simp only [hp, ↓reduceIte, w, ne, nlt, and_false, decide_false, true_and]
      have := hb p
      split_ifs <;> omega
    · simp [hp]
  · have le : θ ≤ ∑ q ∈ S, k q := (m.fire k hk S hS ne).1 hf
    rw [LessonSys.step_fire hf]
    simp [ne, le]

/-- **Only the fire decisions matter for `θ ≤ 1`.** If every cap count is `≥ 1`, the write clause
of `NetMatchOn` (with `C = 1`) follows from the fire clause: a silent `θ = 1` lesson has all its
pulsed ports at `0`, and a `θ = 0` lesson is never silent. -/
theorem NetMatchOn.of_fire (hθ : θ ≤ 1) (hK : ∀ p, 1 ≤ D.K p)
    (bounded : ∀ k ∈ I, ∀ p, k p ≤ 1)
    (fire : ∀ k ∈ I, ∀ S ∈ A k, S.Nonempty → (D.fire k S = true ↔ θ ≤ ∑ p ∈ S, k p)) :
    NetMatchOn D θ 1 I A := by
  refine ⟨bounded, fire, fun k hk S hS ne hf p hp => ?_⟩
  have n : ¬ θ ≤ ∑ q ∈ S, k q := fun h => by
    have := (fire k hk S hS ne).2 h; rw [hf] at this; exact Bool.false_ne_true this
  have z : k p = 0 := by
    have := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hp
    rcases Nat.lt_or_ge θ 1 with h | h
    · exact absurd (by omega) n
    · omega
  rw [z]
  have := hK p
  omega

/-- The lessons of a history occur at the states the native cell reaches. -/
def Occurs (D : LessonSys) (A : Counts → Set (Finset Port)) : Counts → List (Finset Port) → Prop
  | _, [] => True
  | k, S :: l => S ∈ A k ∧ Occurs D A (D.step k S) l

/-- **`agreeOn`.** If `I` is closed under the occurring steps, then from every state of `I`,
along every history whose lessons occur at the states reached, the native run and the run of
`cellNet θ C` coincide, and stay in `I`. -/
theorem agreeOn (m : NetMatchOn D θ C I A) (closed : ∀ k ∈ I, ∀ S ∈ A k, D.step k S ∈ I) :
    ∀ (l : List (Finset Port)) {k : Counts}, k ∈ I → Occurs D A k l →
      D.sys.runFrom k l = (General.NetBridge.sys (cellNet θ C)).runFrom k l ∧
        D.sys.runFrom k l ∈ I
  | [], _, hk, _ => ⟨rfl, hk⟩
  | S :: l, k, hk, ⟨hS, hl⟩ => by
    have ih := agreeOn m closed l (closed k hk S hS) hl
    simp only [General.System.runFrom_cons]
    have e : D.sys.step k S = (General.NetBridge.sys (cellNet θ C)).step k S :=
      m.step_eq hk hS
    rw [← e]
    exact ih

/-- `agreeOn` for a state-independent lesson set, through M2's `runFrom_agree`. -/
theorem agreeOn_fixed {A' : Set (Finset Port)} (m : NetMatchOn D θ C I (fun _ => A'))
    (closed : ∀ k ∈ I, ∀ S ∈ A', D.step k S ∈ I) (l : List (Finset Port)) {k : Counts}
    (hk : k ∈ I) (hl : ∀ S ∈ l, S ∈ A') :
    D.sys.runFrom k l = (General.NetBridge.sys (cellNet θ C)).runFrom k l ∧
      D.sys.runFrom k l ∈ I :=
  runFrom_agree (Inv := (· ∈ I)) closed (fun _ hs _ ha => m.step_eq hs ha) l hk hl

/-- Same reachable states (from birth) when the birth state lies in a closed invariant set. -/
theorem reach_agreeOn {A' : Set (Finset Port)} (m : NetMatchOn D θ C I (fun _ => A'))
    (closed : ∀ k ∈ I, ∀ S ∈ A', D.step k S ∈ I) (h0 : (fun _ => 0 : Counts) ∈ I) (s : Counts) :
    D.sys.Reach A' s ↔ (General.NetBridge.sys (cellNet θ C)).Reach A' s :=
  reach_agree (T₁ := D.sys) (T₂ := General.NetBridge.sys (cellNet θ C)) (Inv := (· ∈ I)) rfl h0
    closed (fun _ hs _ ha => m.step_eq hs ha) s

end RecursiveLearning.Native.Lesson

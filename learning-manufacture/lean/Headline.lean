import GoldKey

/-! # Headline: a learned state that stops by itself, is easy to compute from its history, and is
as hard to trace back as Goldreich's function is to invert

Everything lives in ONE model: kernel-R's idealised guarded network `OrderNecessity.Net`
(integer gains, whole doses, cap, no timing), instantiated as the Goldreich gadget
`OrderGoldreich.net P S` (cap `1`), under the side condition `hS : ∀ j, ∃ k k', S j k ≠ S j k'`.

`headline` proves:

1. **Stops by itself** (`run_final`, no premise): every fair run of the curriculum
   `{A_i, B_i, E}` reaches a state after which it never changes, which is reachable and a fixed
   point of every curriculum lesson. Also: after the honest life, and in any admissible history
   after its first `E`, nothing is ever written again; and any finite run on arbitrary lessons has
   at most `|Port|` writing lessons.
2. **Easy to compute from its history** (`soundness`, `realisable`): every admissible history `h`
   containing `E` ends at `post (f P S (xOf h))`; the honest life of `x` (`2 n + 1` lessons) ends
   at `post (f P S x)`. This is the forward direction of a one-way function, NOT order-independent
   prediction from the curriculum (see 4).
3. **Inversion equivalence** (`key_gives_preimage`, `preimage_gives_key`, `key_exists_iff`,
   `public_key_inj`): a history to `post y` gives a preimage of `y` (via `xOf`), a preimage gives
   a history (via `honest`); a history exists iff `y ∈ range f`; the state reveals exactly `y`.
4. **Dichotomy** (`prediction_excludes_secret`): *predictability before the run and an untraceable
   past are mutually exclusive; competition is the boundary.*
   * Without competition (any `Net`, any curriculum `K`), every reachable final equals
     `N.formula K`, every fair order ends there, and the explicit round-robin order (computable
     from `K` alone, without any secret) reaches every reachable final: tracing back is trivial.
   * The Goldreich net has competition at every race cell `R i false`, so the premise of
     kernel-R's prediction theorem fails there; and indeed distinct outputs give distinct reachable
     finals.

## Threat model (what this does and does not prove)

* Hardness is **conditional**: the equivalence holds for every `P`, `S` (including easy ones);
  hardness needs Goldreich's conjecture for suitable `P`, random `S`, uniform secret `x`.
  No cost or probability model is formalised (`xOf` is one pass, linear time: informal).
* It is a proof of **knowledge of a preimage**, not that the presenter lived the history, nor of
  training effort, data provenance or authorship; revealing the history reveals `x` (one-shot,
  transferable). Only inversion is covered: no second-history resistance (`f` need not be
  injective, free input bits give second histories).
* **Write integrity** is not needed for the equivalence (a statement about histories); it is
  needed only to read a device's state as evidence that someone lived a history.
* **Fresh pairs are easy**: anyone samples `x` and outputs `(post (f x), honest x)`; the claim is
  about **given** states `post y`.
* Admissibility (`E` after every pair has had two presentations) is a phase discipline checked by
  the verifier; inadmissible histories stop (1) but at an uncharacterised state. -/
namespace OrderNecessity

namespace Net

variable {n : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]

/-- The number of lessons of `Ls` that change the state, along the run starting at `g`. -/
def changes (N : Net n Port Line) : State Port → List (Lesson Line) → ℕ
  | _, [] => 0
  | g, L :: t => (if N.step g L = g then 0 else 1) + changes N (N.step g L) t

/-- Each state-changing lesson raises the total gain by at least one, and the total gain stays
below `card Port * cap`: so at most `card Port * cap - (current total)` lessons can still write. -/
theorem changes_add_sum_le (N : Net n Port Line) (Ls : List (Lesson Line)) :
    ∀ g : State Port, (∀ p, g p ≤ N.cap) →
      N.changes g Ls + ∑ p, g p ≤ Fintype.card Port * N.cap := by
  induction Ls with
  | nil =>
    intro g hg
    simp only [changes, Nat.zero_add]
    calc ∑ p, g p ≤ ∑ _p : Port, N.cap := Finset.sum_le_sum fun p _ => hg p
      _ = Fintype.card Port * N.cap := by simp
  | cons L t ih =>
    intro g hg
    have ih' := ih (N.step g L) (step_le_cap hg L)
    have mono : ∑ p, g p ≤ ∑ p, N.step g L p :=
      Finset.sum_le_sum fun p _ => step_ge g L p
    simp only [changes]
    split_ifs with h
    · omega
    · have strict : ∑ p, g p < ∑ p, N.step g L p := by
        apply Finset.sum_lt_sum (fun p _ => step_ge g L p)
        by_contra H
        push Not at H
        exact h (funext fun p => le_antisymm (H p (Finset.mem_univ p)) (step_ge g L p))
      omega

/-- From all-zero gains, any finite sequence of lessons changes the state at most
`card Port * cap` times. -/
theorem changes_le (N : Net n Port Line) (Ls : List (Lesson Line)) :
    N.changes (fun _ => 0) Ls ≤ Fintype.card Port * N.cap := by
  have := changes_add_sum_le N Ls (fun _ => 0) (fun _ => Nat.zero_le _)
  omega


variable {K : Finset (Lesson Line)}

/-- Round-robin over the curriculum: a fair order computable from `K` alone. -/
noncomputable def roundRobin (K : Finset (Lesson Line)) (hK : K.Nonempty) : FairOrder K where
  lesson i := K.toList.get ⟨i % K.toList.length, Nat.mod_lt _ (by
    rw [Finset.length_toList]; exact hK.card_pos)⟩
  mem i := Finset.mem_toList.1 (List.get_mem _ _)
  recurs L hL m := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 hL)
    have hlen : 0 < K.toList.length := by rw [Finset.length_toList]; exact hK.card_pos
    refine ⟨m * K.toList.length + j.val, ?_, ?_⟩
    · have := Nat.le_mul_of_pos_right m hlen; omega
    · rw [← hj]
      congr 1
      apply Fin.ext
      simp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- **No competition, no secret.** Without competition every reachable final is the formula,
every two fair orders end at the same state, and the round-robin order (built from `K` only)
reaches every reachable final: any reachable final is traced back without any secret. -/
theorem no_secret_without_competition (N : Net n Port Line) (nc : N.NoCompetition K) :
    (∀ g, N.Reach K g → N.Final K g → g = N.formula K) ∧
    (∀ σ τ : FairOrder K, ∃ m, ∀ i, m ≤ i → N.run σ.lesson i = N.run τ.lesson i) ∧
    (∀ (hK : K.Nonempty) (g : State Port), N.Reach K g → N.Final K g →
      ∃ m, ∀ i, m ≤ i → N.run (roundRobin K hK).lesson i = g) := by
  refine ⟨fun g hg fg => final_eq_formula nc hg fg, fun σ τ => fair_final_unique nc σ τ, ?_⟩
  intro hK g hg fg
  obtain ⟨m, hm⟩ := fair_run_converges nc (roundRobin K hK)
  exact ⟨m, fun i hi => (hm i hi).trans (final_eq_formula nc hg fg).symm⟩

end Net

namespace OrderGoldreich

open Finset

variable {n m : ℕ} {P : (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- Running the lessons `g` from state `s`. -/
theorem final_append (h g : List (Lsn n)) :
    final P S (h ++ g) = g.foldl (fun s l => (net P S).step s l.lesson) (final P S h) := by
  unfold final; rw [List.foldl_append]

/-- A prefix of an admissible history is admissible. -/
theorem admissible_prefix {a b : List (Lsn n)} (h : Admissible (a ++ b)) : Admissible a := by
  intro u w e
  exact h u (w ++ b) (by rw [e]; simp)


/-- The curriculum: every pair lesson `A_i`, `B_i`, and `E`. -/
def curriculum (n : ℕ) : Finset (Lesson (Line n)) :=
  insert lessonE ((univ : Finset (Fin n × Bool)).image fun q => pairL q.1 q.2)

theorem lesson_mem_curriculum (l : Lsn n) : l.lesson ∈ curriculum n := by
  cases l with
  | pair i v => exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, v), by simp, rfl⟩)
  | E => exact Finset.mem_insert_self _ _

theorem mem_curriculum {L : Lesson (Line n)} (h : L ∈ curriculum n) :
    (∃ i0 v0, L = pairL i0 v0) ∨ L = lessonE := by
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inr h
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
    exact Or.inl ⟨q.1, q.2, rfl⟩

/-- Every history's state is reachable on the curriculum. -/
theorem final_reach (h : List (Lsn n)) : (net P S).Reach (curriculum n) (final P S h) := by
  have : ∀ (h : List (Lsn n)) g, (net P S).Reach (curriculum n) g →
      (net P S).Reach (curriculum n) (h.foldl (fun s l => (net P S).step s l.lesson) g) := by
    intro h
    induction h with
    | nil => exact fun g hg => hg
    | cons l t ih => exact fun g hg => ih _ (.step hg (lesson_mem_curriculum l))
  exact this h _ .zero

/-- `post y` (with `y` in the range of `P`, e.g. `y = f x`) is a final of the curriculum. -/
theorem post_final (hS : ∀ j, ∃ k k', S j k ≠ S j k') (x : Fin n → Bool) :
    (net P S).Final (curriculum n) (post (f P S x)) :=
  fun L hL => step_post hS (fun _ => ⟨_, rfl⟩) L (mem_curriculum hL)

theorem kind_idx_eq_iff {a b : Kind n m} : a.idx = b.idx ↔ a = b :=
  ⟨Kind.idx_inj, fun e => e ▸ rfl⟩

variable (P S) in
/-- **The Goldreich net has competition** at every race cell `R i false`: lesson `A_i` pulses
`{rC i false}`, lesson `B_i` pulses `{rL i false, rC i false}` (already from the zero state). -/
theorem goldNet_competition (i : Fin n) :
    (net P S).Competition (curriculum n) (Kind.r i false : Kind n m).idx := by
  have pA : (net P S).pulsed (fun _ => 0) (pairL i true) (Kind.r i false : Kind n m).idx =
      {Port.rC i false} := by
    ext p
    rw [mem_pulsed_iff, kind_idx_eq_iff]
    cases p <;> simp [Port.kind, Port.src, Net.srcActive, pairL, lit] <;> aesop
  have pB : (net P S).pulsed (fun _ => 0) (pairL i false) (Kind.r i false : Kind n m).idx =
      {Port.rL i false, Port.rC i false} := by
    ext p
    rw [mem_pulsed_iff, kind_idx_eq_iff]
    cases p <;> simp [Port.kind, Port.src, Net.srcActive, pairL, lit] <;> aesop
  refine ⟨_, _, ⟨_, _, .zero, lesson_mem_curriculum (.pair i true), pA, by simp⟩,
    ⟨_, _, .zero, lesson_mem_curriculum (.pair i false), pB, by simp⟩, ?_, ?_⟩
  · intro h
    have := congrArg (Port.rL i false ∈ ·) h
    simp at this
  · rw [Finset.not_disjoint_iff]
    exact ⟨Port.rC i false, by simp, by simp⟩

/-- **Dichotomy: predictability before the run and an untraceable past are mutually exclusive;
competition is the boundary.**
(a) In any guarded net, without competition the final is the formula, the same for all fair
orders, and reached by the secret-free round-robin order: no secret past.
(b) Contrapositive: distinct reachable finals force competition.
(c) The Goldreich net does have competition (at every race cell `R i false`), and outputs that
differ give distinct reachable finals of the curriculum. -/
theorem prediction_excludes_secret (hS : ∀ j, ∃ k k', S j k ≠ S j k') :
    -- (a) any net, any curriculum: no competition ⇒ predictable and traceable without secret
    (∀ {c : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]
        (N : Net c Port Line) (K : Finset (Lesson Line)), N.NoCompetition K →
      (∀ g, N.Reach K g → N.Final K g → g = N.formula K) ∧
      (∀ σ τ : Net.FairOrder K, ∃ k, ∀ i, k ≤ i → N.run σ.lesson i = N.run τ.lesson i) ∧
      (∀ (hK : K.Nonempty) (g : State Port), N.Reach K g → N.Final K g →
        ∃ k, ∀ i, k ≤ i → N.run (Net.roundRobin K hK).lesson i = g)) ∧
    -- (b) any net: two different reachable finals ⇒ competition somewhere
    (∀ {c : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]
        (N : Net c Port Line) (K : Finset (Lesson Line)) (g h : State Port),
      N.Reach K g → N.Final K g → N.Reach K h → N.Final K h → g ≠ h →
      ∃ cell, N.Competition K cell) ∧
    -- (c) the Goldreich net: competition at every race cell; distinct outputs, distinct finals
    (∀ i : Fin n, (net P S).Competition (curriculum n) (Kind.r i false : Kind n m).idx) ∧
    (∀ x x' : Fin n → Bool, f P S x ≠ f P S x' →
      (net P S).Reach (curriculum n) (final P S (honest x)) ∧
      (net P S).Final (curriculum n) (final P S (honest x)) ∧
      (net P S).Reach (curriculum n) (final P S (honest x')) ∧
      (net P S).Final (curriculum n) (final P S (honest x')) ∧
      final P S (honest x) ≠ final P S (honest x')) := by
  refine ⟨fun N K nc => Net.no_secret_without_competition N nc,
    fun N K g h hg fg hh fh ne => Net.order_trace_needs_competition hg fg hh fh ne,
    fun i => goldNet_competition P S i, ?_⟩
  intro x x' ne
  have e : ∀ z, final P S (honest z) = post (f P S z) :=
    fun z => (realisable (P := P) hS z).2.2.2
  refine ⟨final_reach _, ?_, final_reach _, ?_, ?_⟩
  · rw [e]; exact post_final hS x
  · rw [e]; exact post_final hS x'
  · rw [e, e]; exact fun h => ne (post_inj h)

/-- **Headline.** In the single model `net P S` (Goldreich-wired guarded network, cap `1`):
(1) learning stops by itself, (2) at a state that is easy to compute from its history,
(3) from which recovering any admissible history is exactly inverting `f`, and
(4) this secrecy lives exactly where kernel-R's order-independent prediction cannot:
the net has competition, and without competition there is no secret. -/
theorem headline (hS : ∀ j, ∃ k k', S j k ≠ S j k') :
    -- (1) STOPS BY ITSELF: every fair run of the curriculum reaches a reachable fixed point
    (∀ σ : Net.FairOrder (curriculum n), ∃ k,
      (∀ i, k ≤ i → (net P S).run σ.lesson i = (net P S).run σ.lesson k) ∧
      (net P S).Reach (curriculum n) ((net P S).run σ.lesson k) ∧
      (net P S).Final (curriculum n) ((net P S).run σ.lesson k)) ∧
    -- (1') after the honest life, and after the first `E` of any admissible history, nothing is
    --      written; any finite run on arbitrary lessons has at most `|Port|` writing lessons
    (∀ (x : Fin n → Bool) (g : List (Lsn n)),
      final P S (honest x ++ g) = final P S (honest x)) ∧
    (∀ u w : List (Lsn n), Admissible (u ++ Lsn.E :: w) →
      final P S (u ++ Lsn.E :: w) = final P S (u ++ [Lsn.E])) ∧
    (∀ Ls : List (Lesson (Line n)),
      (net P S).changes (fun _ => 0) Ls ≤ Fintype.card (Port n m)) ∧
    -- (2) EASY TO COMPUTE FROM ITS HISTORY (closed form in the history)
    (∀ h : List (Lsn n), Admissible h → Lsn.E ∈ h →
      final P S h = post (f P S (xOf h))) ∧
    (∀ x : Fin n → Bool,
      final P S (honest x) = post (f P S x) ∧ xOf (honest x) = x ∧
        (honest x).length = 2 * n + 1) ∧
    -- (3) INVERSION EQUIVALENCE
    (∀ (y : Fin m → Bool) (h : List (Lsn n)), IsKey P S y h → f P S (xOf h) = y) ∧
    (∀ (y : Fin m → Bool) (x : Fin n → Bool), f P S x = y → IsKey P S y (honest x)) ∧
    (∀ y : Fin m → Bool, (∃ h : List (Lsn n), IsKey P S y h) ↔ ∃ x, f P S x = y) ∧
    (∀ y y' : Fin m → Bool, (post y : State (Port n m)) = post y' ↔ y = y') ∧
    -- (4) COMPETITION IS THE BOUNDARY: this net has competition (so kernel-R's prediction
    --     theorem does not apply), and in any net without competition there is no secret.
    (∀ i : Fin n, (net P S).Competition (curriculum n) (Kind.r i false : Kind n m).idx) ∧
    (∀ {c : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]
        (N : Net c Port Line) (K : Finset (Lesson Line)), N.NoCompetition K →
      (∀ (hK : K.Nonempty) (g : State Port), N.Reach K g → N.Final K g →
        ∃ k, ∀ i, k ≤ i → N.run (Net.roundRobin K hK).lesson i = g)) := by
  have fin : ∀ x : Fin n → Bool, final P S (honest x) = post (f P S x) :=
    fun x => (realisable (P := P) hS x).2.2.2
  refine ⟨fun σ => Net.run_final σ, ?_, ?_, ?_, fun h adm hE => soundness hS h adm hE,
    fun x => ⟨fin x, (realisable (P := P) hS x).2.2.1, honest_length x⟩,
    fun y h hk => key_gives_preimage hS hk, fun y x hx => preimage_gives_key hS hx,
    fun y => key_exists_iff hS y, fun y y' => public_key_inj,
    fun i => goldNet_competition P S i,
    fun N K nc => (Net.no_secret_without_competition N nc).2.2⟩
  · intro x g
    rw [final_append, fin x]
    exact final_post hS (fun j => ⟨_, rfl⟩) g
  · intro u w adm
    have hE : Lsn.E ∈ u ++ Lsn.E :: w := by simp
    have e : u ++ Lsn.E :: w = (u ++ [Lsn.E]) ++ w := by simp
    have admE : Admissible (u ++ [Lsn.E]) :=
      admissible_prefix (b := w) (by rw [← e]; exact adm)
    have s1 := soundness (P := P) hS _ adm hE
    have s2 := soundness (P := P) hS _ admE (by simp)
    have hx : xOf (u ++ Lsn.E :: w) = xOf (u ++ [Lsn.E]) := by
      funext i
      have h2 := adm u w rfl i
      rw [xOf_append_of (i := i) (by omega), xOf_append_of (i := i) (by omega)]
    rw [s1, s2, hx]
  · intro Ls
    simpa [net] using (net P S).changes_le Ls

end OrderGoldreich
end OrderNecessity

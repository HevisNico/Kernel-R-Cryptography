import MonoPoly

/-! # Circuits with few negations: Kardeş's recursive majority over Andreev's function

Circuits are straight-line programs over `{var, const, AND, OR, NOT}` (`NSeq l k`: exactly `k`
NOT entries; `HasNegCircuit f s t`: an entry of a program with `≤ s` entries and `≤ t` NOTs;
every gate, inputs and constants included, is counted).

Main results (all `sorry`-free):
* `recMaj_lower` (**Kardeş 2026, Lemma 2.1**): for `h` with `h 0 = 0`, `h 1 = 1` and monotone
  circuit size `≥ S`, every circuit for `recMaj h j` with at most `j` NOT gates has `≥ S`
  gates. `recMaj h 0 = h`, `recMaj h (j+1) (X, Y, Z) = maj3 (recMaj h j X) (recMaj h j Y) (h Z)`
  on disjoint blocks (`Blk`, `card_blk`: `(2^(j+1) - 1)` copies). Ingredients: substitution
  (`NSeq.subst`) and the oldest NOT gate (`NSeq.first_neg`).
* `recMaj_poly_sharp`, `recMaj_poly_exponential`: seeded with Andreev's function
  (`poly_exp_sharp`): the monotone NP function `recMaj (polyFn p t) j` on
  `n = (2^(j+1) - 1) p²` inputs, `p ≤ 128 t² (log₂ t + 1)`, needs `8^t / 2` gates with `≤ j`
  NOTs. With `t = log₂ n · log₂ log₂ n` this is superpolynomial for
  `j = log₂ n - 4 log₂ log₂ n - O(log log log n)` NOT gates (Fischer: `⌈log₂ (n+1)⌉` NOTs
  suffice for every function in P).
* `NetInv`, `netInv_circuit`: guarded networks with inverter cells anywhere in the DAG are
  circuits with as many NOT gates as inverter cells (`|Line| + n (Δ + 1 + cellCost Δ V)`
  gates); `fires_of_inv_empty`: without inverters this is `OrderNecessity.Net`.
  `netInv_recMaj_lower`, `nativeInv_recMaj_lower`: the bound for such networks
  (native fragment: `8^t ≤ 2 ((2^(j+1) - 1) p² + 33 n)` with `≤ j` inverter cells).

By-products of a first approach (Amano–Maruoka style; superseded, assembly not formalized):
* `boundary_cover` (Amano–Maruoka, Thm 3.2, for arbitrary comparable pairs): a circuit with
  `≤ t` NOTs yields `≤ 2^(t+1) - 1` monotone circuits of the same size covering every
  boundary pair `x ≤ y`, `f x = 0`, `f y = 1`.
* `approx_dichotomy`, `poly_adv`: `approx` without correctness; a monotone circuit of size `s`
  distinguishes random graphs from random dense inputs with advantage `≤ polyDelta`.
* `MonoSeq.orRestrict`: OR-restrictions keep monotone size. -/

namespace MonoCircuit

open Finset

set_option linter.unusedSectionVars false

section NegSeq

variable {X : Type} [DecidableEq X]

/-- `NSeq l k`: `l` (newest entry first) is a straight-line program over the variables `X`
whose entries are variables, constants, AND / OR of two earlier entries, or NOT of one earlier
entry, with exactly `k` NOT entries. -/
inductive NSeq : List ((X → Bool) → Bool) → ℕ → Prop
  | nil : NSeq [] 0
  | var {l k} (i : X) : NSeq l k → NSeq ((fun x => x i) :: l) k
  | const {l k} (b : Bool) : NSeq l k → NSeq ((fun _ => b) :: l) k
  | and {l k} {f g} : NSeq l k → f ∈ l → g ∈ l → NSeq ((fun x => f x && g x) :: l) k
  | or {l k} {f g} : NSeq l k → f ∈ l → g ∈ l → NSeq ((fun x => f x || g x) :: l) k
  | neg {l k} {f} : NSeq l k → f ∈ l → NSeq ((fun x => !f x) :: l) (k + 1)

/-- `f` has a circuit with at most `s` gates (inputs and constants included) of which at most
`t` are negation gates. -/
def HasNegCircuit (f : (X → Bool) → Bool) (s t : ℕ) : Prop :=
  ∃ l k, NSeq l k ∧ f ∈ l ∧ l.length ≤ s ∧ k ≤ t

/-- Monotone programs are programs without negations. -/
theorem MonoSeq.nseq {l : List ((X → Bool) → Bool)} (h : MonoSeq l) : NSeq l 0 := by
  induction h with
  | nil => exact .nil
  | var i _ ih => exact .var i ih
  | const b _ ih => exact .const b ih
  | and _ hf hg ih => exact .and ih hf hg
  | or _ hf hg ih => exact .or ih hf hg

theorem HasMonoCircuit.hasNegCircuit {f : (X → Bool) → Bool} {s : ℕ} (h : HasMonoCircuit f s) :
    HasNegCircuit f s 0 := by
  obtain ⟨l, hl, hf, hs⟩ := h
  exact ⟨l, 0, hl.nseq, hf, hs, le_rfl⟩

theorem HasMonoCircuit.mono_size {f : (X → Bool) → Bool} {s s' : ℕ} (h : HasMonoCircuit f s)
    (hs : s ≤ s') : HasMonoCircuit f s' := by
  obtain ⟨l, hl, hf, hls⟩ := h
  exact ⟨l, hl, hf, hls.trans hs⟩

/-! ## Boundary covering -/

/-- Choice along a list. -/
theorem list_choose {α β : Type} (R : α → β → Prop) :
    ∀ W : List α, (∀ w ∈ W, ∃ b, R w b) →
      ∃ V : List β, V.length = W.length ∧ (∀ w ∈ W, ∃ v ∈ V, R w v) ∧
        (∀ v ∈ V, ∃ w ∈ W, R w v)
  | [], _ => ⟨[], rfl, by simp, by simp⟩
  | w :: W, h => by
    obtain ⟨b, hb⟩ := h w List.mem_cons_self
    obtain ⟨V, hV, h1, h2⟩ := list_choose R W fun w' hw' => h w' (List.mem_cons_of_mem _ hw')
    refine ⟨b :: V, by simp [hV], ?_, ?_⟩
    · intro w' hw'
      rcases List.mem_cons.1 hw' with rfl | hw'
      · exact ⟨b, List.mem_cons_self, hb⟩
      · obtain ⟨v, hv, hR⟩ := h1 w' hw'
        exact ⟨v, List.mem_cons_of_mem _ hv, hR⟩
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨w, List.mem_cons_self, hb⟩
      · obtain ⟨w', hw', hR⟩ := h2 v hv
        exact ⟨w', List.mem_cons_of_mem _ hw', hR⟩

/-- A world for the program `l`: pairs `(h, h_ω)` whose first components list `l` and whose
second components form a monotone program (negation gates replaced by constants). -/
def IsWorld (l : List ((X → Bool) → Bool))
    (w : List (((X → Bool) → Bool) × ((X → Bool) → Bool))) : Prop :=
  w.map Prod.fst = l ∧ MonoSeq (w.map Prod.snd)

/-- The world `w` agrees with the program on the inputs `x` and `y`. -/
def Consistent (w : List (((X → Bool) → Bool) × ((X → Bool) → Bool))) (x y : X → Bool) :
    Prop :=
  ∀ q ∈ w, q.1 x = q.2 x ∧ q.1 y = q.2 y

theorem IsWorld.length {l : List ((X → Bool) → Bool)}
    {w : List (((X → Bool) → Bool) × ((X → Bool) → Bool))} (h : IsWorld l w) :
    (w.map Prod.snd).length = l.length := by
  rw [← h.1]; simp

theorem IsWorld.version {l : List ((X → Bool) → Bool)}
    {w : List (((X → Bool) → Bool) × ((X → Bool) → Bool))} (h : IsWorld l w)
    {f : (X → Bool) → Bool} (hf : f ∈ l) : ∃ v, (f, v) ∈ w := by
  rw [← h.1] at hf
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hf
  exact ⟨q.2, hq⟩

theorem IsWorld.circuit {l : List ((X → Bool) → Bool)}
    {w : List (((X → Bool) → Bool) × ((X → Bool) → Bool))} (h : IsWorld l w)
    {f v : (X → Bool) → Bool} (hv : (f, v) ∈ w) : HasMonoCircuit v l.length :=
  ⟨w.map Prod.snd, h.2, List.mem_map.2 ⟨(f, v), hv, rfl⟩, h.length.le⟩

theorem length_flatMap_two {α β : Type} (f g : α → β) (W : List α) :
    (W.flatMap fun w => [f w, g w]).length = 2 * W.length := by
  induction W with
  | nil => simp
  | cons a W ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring

/-- Extending every world by one gate. -/
theorem extend_worlds {l : List ((X → Bool) → Bool)} (hd : (X → Bool) → Bool)
    (W : List (List (((X → Bool) → Bool) × ((X → Bool) → Bool))))
    (hW : ∀ w ∈ W, IsWorld l w)
    (step : ∀ w, IsWorld l w → ∃ hv : (X → Bool) → Bool,
      MonoSeq (hv :: w.map Prod.snd) ∧ ∀ x y, Consistent w x y → hd x = hv x ∧ hd y = hv y) :
    ∃ W' : List (List (((X → Bool) → Bool) × ((X → Bool) → Bool))),
      W'.length = W.length ∧ (∀ w' ∈ W', IsWorld (hd :: l) w') ∧
      ∀ x y, (∃ w ∈ W, Consistent w x y) → ∃ w' ∈ W', Consistent w' x y := by
  obtain ⟨W', hlen, h1, h2⟩ := list_choose
    (fun w w' => ∃ hv, w' = (hd, hv) :: w ∧ MonoSeq (hv :: w.map Prod.snd) ∧
      ∀ x y, Consistent w x y → hd x = hv x ∧ hd y = hv y) W
    (fun w hw => by
      obtain ⟨hv, hm, hc⟩ := step w (hW w hw)
      exact ⟨_, hv, rfl, hm, hc⟩)
  refine ⟨W', hlen, ?_, ?_⟩
  · intro w' hw'
    obtain ⟨w, hw, hv, rfl, hm, -⟩ := h2 w' hw'
    exact ⟨by simp [(hW w hw).1], by simpa using hm⟩
  · rintro x y ⟨w, hw, hc⟩
    obtain ⟨w', hw', hv, rfl, -, hcv⟩ := h1 w hw
    refine ⟨_, hw', ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hcv x y hc
    · exact hc q hq

/-- The invariant behind the boundary covering. -/
theorem cover_aux {l : List ((X → Bool) → Bool)} {k : ℕ} (h : NSeq l k) :
    ∃ (W : List (List (((X → Bool) → Bool) × ((X → Bool) → Bool))))
      (𝓕 : List ((X → Bool) → Bool)),
      W.length ≤ 2 ^ k ∧ 𝓕.length + 1 ≤ 2 ^ k ∧ (∀ w ∈ W, IsWorld l w) ∧
      (∀ F ∈ 𝓕, HasMonoCircuit F l.length) ∧
      ∀ x y, Le x y → (∃ F ∈ 𝓕, F x = false ∧ F y = true) ∨ ∃ w ∈ W, Consistent w x y := by
  induction h with
  | nil =>
    refine ⟨[[]], [], by simp, by simp, ?_, by simp, ?_⟩
    · intro w hw
      simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨rfl, MonoSeq.nil⟩
    · intro x y _
      exact Or.inr ⟨[], by simp, fun q hq => by cases hq⟩
  | @var l k i _ ih =>
    obtain ⟨W, 𝓕, hW, h𝓕, hw, hF, hcov⟩ := ih
    obtain ⟨W', hlen, hw', hcons⟩ := extend_worlds (fun x => x i) W hw
      (fun w hwl => ⟨fun x => x i, hwl.2.var i, fun _ _ _ => ⟨rfl, rfl⟩⟩)
    refine ⟨W', 𝓕, hlen ▸ hW, h𝓕, hw', fun F hF' => (hF F hF').mono_size (by simp), ?_⟩
    intro x y hxy
    rcases hcov x y hxy with h | h
    · exact Or.inl h
    · exact Or.inr (hcons x y h)
  | @const l k b _ ih =>
    obtain ⟨W, 𝓕, hW, h𝓕, hw, hF, hcov⟩ := ih
    obtain ⟨W', hlen, hw', hcons⟩ := extend_worlds (fun _ => b) W hw
      (fun w hwl => ⟨fun _ => b, hwl.2.const b, fun _ _ _ => ⟨rfl, rfl⟩⟩)
    refine ⟨W', 𝓕, hlen ▸ hW, h𝓕, hw', fun F hF' => (hF F hF').mono_size (by simp), ?_⟩
    intro x y hxy
    rcases hcov x y hxy with h | h
    · exact Or.inl h
    · exact Or.inr (hcons x y h)
  | @and l k f g _ hf hg ih =>
    obtain ⟨W, 𝓕, hW, h𝓕, hw, hF, hcov⟩ := ih
    obtain ⟨W', hlen, hw', hcons⟩ := extend_worlds (fun x => f x && g x) W hw
      (fun w hwl => by
        obtain ⟨fv, hfv⟩ := hwl.version hf
        obtain ⟨gv, hgv⟩ := hwl.version hg
        refine ⟨fun x => fv x && gv x, hwl.2.and (List.mem_map.2 ⟨_, hfv, rfl⟩)
          (List.mem_map.2 ⟨_, hgv, rfl⟩), fun x y hc => ?_⟩
        have h1 := hc _ hfv
        have h2 := hc _ hgv
        simp only at h1 h2
        exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩)
    refine ⟨W', 𝓕, hlen ▸ hW, h𝓕, hw', fun F hF' => (hF F hF').mono_size (by simp), ?_⟩
    intro x y hxy
    rcases hcov x y hxy with h | h
    · exact Or.inl h
    · exact Or.inr (hcons x y h)
  | @or l k f g _ hf hg ih =>
    obtain ⟨W, 𝓕, hW, h𝓕, hw, hF, hcov⟩ := ih
    obtain ⟨W', hlen, hw', hcons⟩ := extend_worlds (fun x => f x || g x) W hw
      (fun w hwl => by
        obtain ⟨fv, hfv⟩ := hwl.version hf
        obtain ⟨gv, hgv⟩ := hwl.version hg
        refine ⟨fun x => fv x || gv x, hwl.2.or (List.mem_map.2 ⟨_, hfv, rfl⟩)
          (List.mem_map.2 ⟨_, hgv, rfl⟩), fun x y hc => ?_⟩
        have h1 := hc _ hfv
        have h2 := hc _ hgv
        simp only at h1 h2
        exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩)
    refine ⟨W', 𝓕, hlen ▸ hW, h𝓕, hw', fun F hF' => (hF F hF').mono_size (by simp), ?_⟩
    intro x y hxy
    rcases hcov x y hxy with h | h
    · exact Or.inl h
    · exact Or.inr (hcons x y h)
  | @neg l k f _ hf ih =>
    obtain ⟨W, 𝓕, hW, h𝓕, hw, hF, hcov⟩ := ih
    -- the versions of `f` become separators
    obtain ⟨V, hVlen, hV1, hV2⟩ := list_choose (fun w v => (f, v) ∈ w) W
      (fun w hw' => (hw w hw').version hf)
    -- every world splits into two
    let W' := W.flatMap fun w => [((fun x => !f x), fun _ => false) :: w,
      ((fun x => !f x), fun _ => true) :: w]
    have hW'len : W'.length = 2 * W.length := length_flatMap_two _ _ W
    refine ⟨W', 𝓕 ++ V, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hW'len, pow_succ]; omega
    · rw [List.length_append, hVlen, pow_succ]; omega
    · intro w' hw'
      simp only [W', List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw'
      obtain ⟨w, hw0, rfl | rfl⟩ := hw'
      · exact ⟨by simp [(hw w hw0).1], by simpa using (hw w hw0).2.const false⟩
      · exact ⟨by simp [(hw w hw0).1], by simpa using (hw w hw0).2.const true⟩
    · intro F hF'
      rcases List.mem_append.1 hF' with hF' | hF'
      · exact (hF F hF').mono_size (by simp)
      · obtain ⟨w, hw0, hfv⟩ := hV2 F hF'
        exact ((hw w hw0).circuit hfv).mono_size (by simp)
    · intro x y hxy
      rcases hcov x y hxy with ⟨F, hF', hsep⟩ | ⟨w, hw0, hc⟩
      · exact Or.inl ⟨F, List.mem_append_left _ hF', hsep⟩
      · obtain ⟨v, hv, hfv⟩ := hV1 w hw0
        have hcv := hc _ hfv
        simp only at hcv
        have hmono : Mono v :=
          (hw w hw0).2.monotone v (List.mem_map.2 ⟨_, hfv, rfl⟩)
        have hcons : ∀ b : Bool, f x = b → f y = b →
            Consistent ((((fun x => !f x), fun _ => !b) :: w)) x y := by
          intro b hx hy q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp [hx, hy]
          · exact hc q hq
        have hmem : ∀ b : Bool, (((fun x => !f x), fun _ => !b) :: w) ∈ W' := by
          intro b
          simp only [W', List.mem_flatMap]
          refine ⟨w, hw0, ?_⟩
          cases b <;> simp
        cases hx : f x <;> cases hy : f y
        · exact Or.inr ⟨_, hmem false, hcons false hx hy⟩
        · exact Or.inl ⟨v, List.mem_append_right _ hv, by rw [← hcv.1, hx],
            by rw [← hcv.2, hy]⟩
        · exfalso
          have := hmono x y hxy (by rw [← hcv.1, hx])
          rw [← hcv.2, hy] at this
          exact Bool.false_ne_true this
        · exact Or.inr ⟨_, hmem true, hcons true hx hy⟩

/-- **Boundary covering** (Amano–Maruoka, Theorem 3.2, for arbitrary comparable pairs). If `f`
has a circuit with `s` gates and at most `t` negations, there are at most `2^(t+1) - 1`
functions with monotone circuits of size `s` such that every pair `x ≤ y` with `f x = 0`,
`f y = 1` is separated (`F x = 0`, `F y = 1`) by one of them. -/
theorem boundary_cover {f : (X → Bool) → Bool} {s t : ℕ} (hf : HasNegCircuit f s t) :
    ∃ 𝓕 : List ((X → Bool) → Bool), 𝓕.length + 1 ≤ 2 ^ (t + 1) ∧
      (∀ F ∈ 𝓕, HasMonoCircuit F s) ∧
      ∀ x y, Le x y → f x = false → f y = true → ∃ F ∈ 𝓕, F x = false ∧ F y = true := by
  obtain ⟨l, k, hl, hfl, hs, hk⟩ := hf
  obtain ⟨W, 𝓕, hW, h𝓕, hw, hF, hcov⟩ := cover_aux hl
  obtain ⟨V, hVlen, hV1, hV2⟩ := list_choose (fun w v => (f, v) ∈ w) W
    (fun w hw' => (hw w hw').version hfl)
  refine ⟨𝓕 ++ V, ?_, ?_, ?_⟩
  · have : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hk
    rw [List.length_append, hVlen, pow_succ]; omega
  · intro F hF'
    rcases List.mem_append.1 hF' with hF' | hF'
    · exact (hF F hF').mono_size hs
    · obtain ⟨w, hw0, hfv⟩ := hV2 F hF'
      exact ((hw w hw0).circuit hfv).mono_size hs
  · intro x y hxy hx hy
    rcases hcov x y hxy with ⟨F, hF', hsep⟩ | ⟨w, hw0, hc⟩
    · exact ⟨F, List.mem_append_left _ hF', hsep⟩
    · obtain ⟨v, hv, hfv⟩ := hV1 w hw0
      have hcv := hc _ hfv
      simp only at hcv
      exact ⟨v, List.mem_append_right _ hv, by rw [← hcv.1, hx], by rw [← hcv.2, hy]⟩

/-! ## OR-restrictions -/

/-- Setting the variables of `z` to `1` in a monotone program gives a monotone program of the
same length. -/
theorem MonoSeq.orRestrict (z : X → Bool) {l : List ((X → Bool) → Bool)} (h : MonoSeq l) :
    ∃ l', MonoSeq l' ∧ l'.length = l.length ∧
      ∀ f ∈ l, (fun x => f (fun i => z i || x i)) ∈ l' := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, fun f hf => by cases hf⟩
  | @var l i _ ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    cases hz : z i
    · refine ⟨(fun x => x i) :: l', hl'.var i, by simp [hlen], ?_⟩
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · have : (fun x : X → Bool => (fun x : X → Bool => x i) (fun j => z j || x j)) =
            fun x => x i := by funext x; simp [hz]
        rw [this]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem f hf)
    · refine ⟨(fun _ => true) :: l', hl'.const true, by simp [hlen], ?_⟩
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · have : (fun x : X → Bool => (fun x : X → Bool => x i) (fun j => z j || x j)) =
            fun _ => true := by funext x; simp [hz]
        rw [this]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem f hf)
  | @const l b _ ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    refine ⟨(fun _ => b) :: l', hl'.const b, by simp [hlen], ?_⟩
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem f hf)
  | @and l f g _ hf hg ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    refine ⟨_ :: l', hl'.and (hmem f hf) (hmem g hg), by simp [hlen], ?_⟩
    intro f' hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem f' hf')
  | @or l f g _ hf hg ih =>
    obtain ⟨l', hl', hlen, hmem⟩ := ih
    refine ⟨_ :: l', hl'.or (hmem f hf) (hmem g hg), by simp [hlen], ?_⟩
    intro f' hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem f' hf')

theorem HasMonoCircuit.orRestrict (z : X → Bool) {f : (X → Bool) → Bool} {s : ℕ}
    (h : HasMonoCircuit f s) : HasMonoCircuit (fun x => f (fun i => z i || x i)) s := by
  obtain ⟨l, hl, hf, hs⟩ := h
  obtain ⟨l', hl', hlen, hmem⟩ := hl.orRestrict z
  exact ⟨l', hl', hmem f hf, hlen ▸ hs⟩

/-! ## The approximation method without correctness -/

section Dichotomy

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

/-- **Approximation dichotomy.** In the setting of `approx`, a function `h` with a monotone
circuit of size `s` (not assumed to be correct anywhere) either rejects at most
`s r^(r+1) β` negative tests, or accepts at most `s (2r)^(r+1) α` positive tests besides those
meeting some set `C` of at most `r` variables. -/
theorem approx_dichotomy (r α β : ℕ) (hr : 1 ≤ r) (a : P → X → Bool) (b : Q → X → Bool)
    (hα : ∀ S : Finset X, r + 1 ≤ S.card →
      (univ.filter fun p => ∀ i ∈ S, a p i = true).card ≤ α)
    (hβ : ∀ S : Finset X, r + 1 ≤ S.card →
      (univ.filter fun q => ∀ i ∈ S, b q i = false).card ≤ β)
    {h : (X → Bool) → Bool} {s : ℕ} (hh : HasMonoCircuit h s) :
    (univ.filter fun q => h (b q) = false).card ≤ s * (r ^ (r + 1) * β) ∨
      ∃ C : Finset X, C.card ≤ r ∧
        (univ.filter fun p => h (a p) = true).card ≤
          s * ((r + r) ^ (r + 1) * α) + (univ.filter fun p => ∃ i ∈ C, a p i = true).card := by
  obtain ⟨l, hl, hhl, hs⟩ := hh
  obtain ⟨EA, EB, hA, hB, happ⟩ := approx r α β hr a b hα hβ hl
  obtain ⟨F, hFw, hF1, hF2⟩ := happ h hhl
  by_cases hF : F = ∅
  · left
    subst hF
    have : (univ.filter fun q => h (b q) = false) ⊆ EB := by
      intro q hq
      by_contra hq'
      have := hF2 q hq' (fun C hC => by simp at hC)
      rw [(mem_filter.1 hq).2] at this
      exact Bool.false_ne_true this
    exact (card_le_card this).trans (hB.trans (Nat.mul_le_mul_right _ hs))
  · right
    obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 hF
    refine ⟨C, hFw C hC, ?_⟩
    have hsub : (univ.filter fun p => h (a p) = true) ⊆
        EA ∪ univ.filter fun p => ∃ i ∈ C, a p i = true := by
      intro p hp
      by_cases hpA : p ∈ EA
      · exact mem_union_left _ hpA
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _,
          hF1 p hpA (mem_filter.1 hp).2 C hC⟩)
    calc _ ≤ (EA ∪ univ.filter fun p => ∃ i ∈ C, a p i = true).card := card_le_card hsub
      _ ≤ EA.card + (univ.filter fun p => ∃ i ∈ C, a p i = true).card := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (hA.trans (Nat.mul_le_mul_right _ hs)) _

end Dichotomy

end NegSeq

/-! ## Distinguishing graphs from random dense inputs -/

section PolyAdv

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

/-- `1` for `true`, `0` for `false`. -/
def bv (b : Bool) : ℝ := if b = true then 1 else 0

theorem bv_nonneg (b : Bool) : 0 ≤ bv b := by unfold bv; split_ifs <;> norm_num

theorem bv_le_one (b : Bool) : bv b ≤ 1 := by unfold bv; split_ifs <;> norm_num

theorem expect_bv {Ω : Type} [Fintype Ω] (u : Ω → Bool) :
    𝔼 ω, bv (u ω) = ((univ.filter fun ω => u ω = true).card : ℝ) / Fintype.card Ω := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [bv]
  rw [Finset.sum_boole]

theorem expect_bv_nonneg {Ω : Type} [Fintype Ω] (u : Ω → Bool) : 0 ≤ 𝔼 ω, bv (u ω) :=
  Finset.expect_nonneg fun _ _ => bv_nonneg _

theorem expect_bv_le_one {Ω : Type} [Fintype Ω] (u : Ω → Bool) : 𝔼 ω, bv (u ω) ≤ 1 := by
  rw [expect_bv]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · rw [h]; simp
  · exact div_le_one_of_le₀ (by exact_mod_cast (card_filter_le _ _).trans (by simp))
      (by positivity)

/-- The distinguishing advantage allowed to a monotone circuit with `s` gates. -/
noncomputable def polyDelta (p d M s : ℕ) : ℝ :=
  max ((s * (d - 1) ^ d : ℕ) / (M ^ d : ℕ))
    ((s * (2 * (d - 1)) ^ d + (d - 1) * p ^ (d - 1) : ℕ) / (p ^ d : ℕ))

theorem polyDelta_nonneg (p d M s : ℕ) : 0 ≤ polyDelta p d M s :=
  le_max_of_le_left (by positivity)

/-- **Distinguishing bound.** A function with a monotone circuit of size `s` accepts a random
graph of degree `< d` with probability at most `polyDelta` more than a random input in which
every entry is absent with probability `1/M`. -/
theorem poly_adv (d M s : ℕ) (hd : 2 ≤ d) (hdp : d ≤ p ^ 2) (hM : 1 ≤ M)
    {h : (Ent p → Bool) → Bool}
    (hh : HasMonoCircuit h s) :
    𝔼 c : Fin d → ZMod p, bv (h (graphT c)) - 𝔼 ψ : Ent p → Fin M, bv (h (negT ψ)) ≤
      polyDelta p d M s := by
  classical
  have hr : 1 ≤ d - 1 := by omega
  have hrd : d - 1 + 1 = d := by omega
  have hdis := approx_dichotomy (X := Ent p) (P := Fin d → ZMod p) (Q := Ent p → Fin M)
    (d - 1) 1 (M ^ (p ^ 2 - d)) hr graphT negT
    (fun S hS => by
      have h' := pos_monomial_poly (p := p) (s := d) S (by omega)
      convert h' using 3)
    (fun S hS => by
      have h2 := neg_clause_poly (p := p) (M := M) S
      have h3 : M ^ (p ^ 2 - S.card) ≤ M ^ (p ^ 2 - d) := Nat.pow_le_pow_right hM (by omega)
      convert h2.trans h3 using 3)
    hh
  rw [hrd] at hdis
  -- the two counts
  set A := (univ.filter fun c : Fin d → ZMod p => h (graphT c) = true).card with hA
  set B := (univ.filter fun ψ : Ent p → Fin M => h (negT ψ) = false).card with hB
  set T := (univ.filter fun ψ : Ent p → Fin M => h (negT ψ) = true).card with hT
  have hcP : Fintype.card (Fin d → ZMod p) = p ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcQ : Fintype.card (Ent p → Fin M) = M ^ (p ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, card_ent]
  have hTB : T + B = M ^ (p ^ 2) := by
    rw [← hcQ, hT, hB]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Ent p → Fin M)))
      (fun ψ => h (negT ψ) = true)
    simp only [Bool.not_eq_true] at this
    rw [this, card_univ]
  have hAle : A ≤ p ^ d := by
    rw [← hcP]; exact (card_filter_le _ _).trans (by simp)
  have hpd : (0 : ℝ) < (p ^ d : ℕ) := by
    have := (Fact.out : p.Prime).pos; positivity
  have hMp : (0 : ℝ) < (M ^ (p ^ 2) : ℕ) := by positivity
  have hMd : (0 : ℝ) < (M ^ d : ℕ) := by positivity
  rw [expect_bv, expect_bv, hcP, hcQ]
  rw [← hA, ← hT]
  have hT' : (T : ℝ) = (M ^ (p ^ 2) : ℕ) - B := by
    rw [← hTB]; push_cast; ring
  have hfrac : (T : ℝ) / (M ^ (p ^ 2) : ℕ) = 1 - (B : ℝ) / (M ^ (p ^ 2) : ℕ) := by
    rw [hT', sub_div, div_self hMp.ne']
  rw [hfrac]
  have hA1 : (A : ℝ) / (p ^ d : ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hAle) hpd.le
  have hB1 : (B : ℝ) / (M ^ (p ^ 2) : ℕ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show B ≤ M ^ (p ^ 2) by omega)) hMp.le
  rcases hdis with hb | ⟨C, hC, ha⟩
  · -- few rejected negative tests
    have hsplit : M ^ (p ^ 2) = M ^ d * M ^ (p ^ 2 - d) := by
      rw [← pow_add]; congr 1; omega
    have hb' : (B : ℝ) / (M ^ (p ^ 2) : ℕ) ≤ ((s * (d - 1) ^ d : ℕ) : ℝ) / (M ^ d : ℕ) := by
      rw [div_le_div_iff₀ hMp hMd]
      have : B * M ^ d ≤ s * (d - 1) ^ d * M ^ (p ^ 2) := by
        rw [hsplit]
        calc B * M ^ d ≤ s * ((d - 1) ^ d * M ^ (p ^ 2 - d)) * M ^ d :=
              Nat.mul_le_mul_right _ hb
          _ = s * (d - 1) ^ d * (M ^ d * M ^ (p ^ 2 - d)) := by ring
      exact_mod_cast this
    calc (A : ℝ) / (p ^ d : ℕ) - (1 - (B : ℝ) / (M ^ (p ^ 2) : ℕ))
        ≤ (B : ℝ) / (M ^ (p ^ 2) : ℕ) := by linarith
      _ ≤ _ := hb'
      _ ≤ _ := le_max_left _ _
  · -- few accepted positive tests
    have hcl := pos_clause_poly (p := p) (s := d) (by omega) C
    have ha' : A ≤ s * (2 * (d - 1)) ^ d + (d - 1) * p ^ (d - 1) := by
      have h2 : d - 1 + (d - 1) = 2 * (d - 1) := by ring
      rw [h2, mul_one] at ha
      calc A ≤ _ := ha
        _ ≤ s * (2 * (d - 1)) ^ d + C.card * p ^ (d - 1) := Nat.add_le_add_left hcl _
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _
    calc (A : ℝ) / (p ^ d : ℕ) - (1 - (B : ℝ) / (M ^ (p ^ 2) : ℕ))
        ≤ (A : ℝ) / (p ^ d : ℕ) := by linarith
      _ ≤ ((s * (2 * (d - 1)) ^ d + (d - 1) * p ^ (d - 1) : ℕ) : ℝ) / (p ^ d : ℕ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast ha') hpd.le
      _ ≤ _ := le_max_right _ _

end PolyAdv

/-! ## Substitutions and the first negation gate -/

section Subst

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

/-- A substitution: every variable of `X` goes to a variable of `Y` or to a constant. -/
def Subst (X Y : Type) := X → Y ⊕ Bool

/-- The input on `X` obtained from an input on `Y`. -/
def Subst.apply (σ : Subst X Y) (y : Y → Bool) : X → Bool := fun i =>
  match σ i with
  | .inl v => y v
  | .inr b => b

/-- A substituted variable is a variable or a constant. -/
theorem NSeq.subst_var {L : List ((Y → Bool) → Bool)} {k : ℕ} (h : NSeq L k) (σ : Subst X Y)
    (i : X) : NSeq ((fun x : X → Bool => x i) ∘ σ.apply :: L) k := by
  cases hσ : σ i with
  | inl v =>
    have : ((fun x : X → Bool => x i) ∘ σ.apply) = fun y => y v := by
      funext y; simp [Subst.apply, hσ]
    rw [this]; exact h.var v
  | inr b =>
    have : ((fun x : X → Bool => x i) ∘ σ.apply) = fun _ => b := by
      funext y; simp [Subst.apply, hσ]
    rw [this]; exact h.const b

/-- **Substitution.** Substituting variables and constants into a program keeps its length and
its number of negations. -/
theorem NSeq.subst {l : List ((X → Bool) → Bool)} {k : ℕ} (h : NSeq l k) (σ : Subst X Y) :
    NSeq (l.map fun f => f ∘ σ.apply) k := by
  induction h with
  | nil => exact .nil
  | var i _ ih => exact ih.subst_var σ i
  | const b _ ih => exact ih.const b
  | and _ hf hg ih =>
    exact ih.and (List.mem_map_of_mem hf) (List.mem_map_of_mem hg)
  | or _ hf hg ih =>
    exact ih.or (List.mem_map_of_mem hf) (List.mem_map_of_mem hg)
  | neg _ hf ih => exact ih.neg (List.mem_map_of_mem hf)

/-- Programs without negations are monotone programs. -/
theorem NSeq.monoSeq {l : List ((X → Bool) → Bool)} {k : ℕ} (h : NSeq l k) (hk : k = 0) :
    MonoSeq l := by
  induction h with
  | nil => exact .nil
  | var i _ ih => exact (ih hk).var i
  | const b _ ih => exact (ih hk).const b
  | and _ hf hg ih => exact (ih hk).and hf hg
  | or _ hf hg ih => exact (ih hk).or hf hg
  | neg _ _ _ => omega

theorem nseq_zero_iff {l : List ((X → Bool) → Bool)} : NSeq l 0 ↔ MonoSeq l :=
  ⟨fun h => h.monoSeq rfl, fun h => h.nseq⟩

theorem HasMonoCircuit.subst {f : (X → Bool) → Bool} {s : ℕ} (h : HasMonoCircuit f s)
    (σ : Subst X Y) : HasMonoCircuit (f ∘ σ.apply) s := by
  obtain ⟨l, hl, hf, hs⟩ := h
  exact ⟨_, (hl.nseq.subst σ).monoSeq rfl, List.mem_map_of_mem hf, by simpa using hs⟩

/-- **The first negation gate.** A program with `k + 1` negations has a function `g` computed
by a strictly shorter monotone program (the input of its oldest negation gate) such that every
substitution making `g` constant turns the program into one with `k` negations. -/
theorem NSeq.first_neg {l : List ((X → Bool) → Bool)} {k' : ℕ} (h : NSeq l k') :
    ∀ k, k' = k + 1 → ∃ g : (X → Bool) → Bool, ∃ l₀, MonoSeq l₀ ∧ g ∈ l₀ ∧
      l₀.length < l.length ∧
      ∀ (σ : Subst X Y) (b : Bool), (∀ y, g (σ.apply y) = b) →
        NSeq (l.map fun f => f ∘ σ.apply) k := by
  induction h with
  | nil => intro k hk; omega
  | @var l k₀ i _ ih =>
    intro k hk
    obtain ⟨g, l₀, hl₀, hg, hlen, hσ⟩ := ih k hk
    refine ⟨g, l₀, hl₀, hg, by simp; omega, fun σ b hb => ?_⟩
    exact (hσ σ b hb).subst_var σ i
  | @const l k₀ c _ ih =>
    intro k hk
    obtain ⟨g, l₀, hl₀, hg, hlen, hσ⟩ := ih k hk
    refine ⟨g, l₀, hl₀, hg, by simp; omega, fun σ b hb => ?_⟩
    exact (hσ σ b hb).const c
  | @and l k₀ f f' _ hf hf' ih =>
    intro k hk
    obtain ⟨g, l₀, hl₀, hg, hlen, hσ⟩ := ih k hk
    refine ⟨g, l₀, hl₀, hg, by simp; omega, fun σ b hb => ?_⟩
    exact (hσ σ b hb).and (List.mem_map_of_mem hf) (List.mem_map_of_mem hf')
  | @or l k₀ f f' _ hf hf' ih =>
    intro k hk
    obtain ⟨g, l₀, hl₀, hg, hlen, hσ⟩ := ih k hk
    refine ⟨g, l₀, hl₀, hg, by simp; omega, fun σ b hb => ?_⟩
    exact (hσ σ b hb).or (List.mem_map_of_mem hf) (List.mem_map_of_mem hf')
  | @neg l k₀ f hl hf ih =>
    intro k hk
    have hk₀ : k₀ = k := by omega
    subst hk₀
    rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
    · -- this is the oldest negation gate
      subst h0
      refine ⟨f, l, hl.monoSeq rfl, hf, by simp, fun σ b hb => ?_⟩
      have : ((fun x => !f x) ∘ σ.apply) = fun _ => !b := by
        funext y; simp [hb y]
      simp only [List.map_cons, this]
      exact (hl.subst σ).const (!b)
    · obtain ⟨g, l₀, hl₀, hg, hlen, hσ⟩ := ih (k₀ - 1) (by omega)
      refine ⟨g, l₀, hl₀, hg, by simp; omega, fun σ b hb => ?_⟩
      have := (hσ σ b hb).neg (List.mem_map_of_mem hf)
      rwa [Nat.sub_add_cancel hpos] at this

end Subst

/-! ## Kardeş's recursive majority -/

section RecMaj

variable {Y : Type} [DecidableEq Y]

/-- Input variables of the depth-`j` recursion: `2^(j+1) - 1` disjoint copies of `Y`, as
`Blk Y (j+1) = (Blk Y j ⊕ Blk Y j) ⊕ Y` (left subtree, right subtree, fresh seed). -/
def Blk (Y : Type) : ℕ → Type
  | 0 => Y
  | j + 1 => (Blk Y j ⊕ Blk Y j) ⊕ Y

instance Blk.decEq : (j : ℕ) → DecidableEq (Blk Y j)
  | 0 => (inferInstance : DecidableEq Y)
  | j + 1 => letI := Blk.decEq j
      (inferInstance : DecidableEq ((Blk Y j ⊕ Blk Y j) ⊕ Y))

instance Blk.fintype [Fintype Y] : (j : ℕ) → Fintype (Blk Y j)
  | 0 => (inferInstance : Fintype Y)
  | j + 1 => letI := Blk.fintype j
      (inferInstance : Fintype ((Blk Y j ⊕ Blk Y j) ⊕ Y))

theorem card_blk [Fintype Y] (j : ℕ) :
    Fintype.card (Blk Y j) = (2 ^ (j + 1) - 1) * Fintype.card Y := by
  induction j with
  | zero =>
    rw [show Fintype.card (Blk Y 0) = Fintype.card Y from Fintype.card_congr (Equiv.refl _)]
    simp
  | succ j ih =>
    have h1 : Fintype.card (Blk Y (j + 1)) =
        Fintype.card (Blk Y j) + Fintype.card (Blk Y j) + Fintype.card Y := by
      rw [show Fintype.card (Blk Y (j + 1)) = Fintype.card ((Blk Y j ⊕ Blk Y j) ⊕ Y) from
        Fintype.card_congr (Equiv.refl _)]
      rw [Fintype.card_sum, Fintype.card_sum]
    rw [h1, ih]
    have h2 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    have h3 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    rw [h3]
    generalize 2 ^ (j + 1) = a at h2 ⊢
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show 2 * (b + 1) - 1 = 2 * b + 1 by omega]
    ring

/-- Three-input majority. -/
def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- **Recursive majority** (Kardeş): `T 0 = h`,
`T (j+1) (X, Y, Z) = maj3 (T j X) (T j Y) (h Z)` on disjoint blocks. -/
def recMaj (h : (Y → Bool) → Bool) : (j : ℕ) → (Blk Y j → Bool) → Bool
  | 0, x => h x
  | j + 1, x => maj3 (recMaj h j fun v => x (.inl (.inl v)))
      (recMaj h j fun v => x (.inl (.inr v))) (h fun y => x (.inr y))

theorem maj3_mono {a b c a' b' c' : Bool} (ha : a = true → a' = true) (hb : b = true → b' = true)
    (hc : c = true → c' = true) : maj3 a b c = true → maj3 a' b' c' = true := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> simp_all [maj3]

theorem recMaj_mono (h : (Y → Bool) → Bool) (hm : Mono h) : ∀ j, Mono (recMaj h j)
  | 0 => hm
  | j + 1 => by
    intro x y hxy
    exact maj3_mono (recMaj_mono h hm j _ _ fun v => hxy _)
      (recMaj_mono h hm j _ _ fun v => hxy _) (hm _ _ fun v => hxy _)

theorem recMaj_true (h : (Y → Bool) → Bool) (h1 : h (fun _ => true) = true) :
    ∀ j, recMaj h j (fun _ => true) = true
  | 0 => h1
  | j + 1 => by simp [recMaj, maj3, recMaj_true h h1 j, h1]

theorem recMaj_false (h : (Y → Bool) → Bool) (h0 : h (fun _ => false) = false) :
    ∀ j, recMaj h j (fun _ => false) = false
  | 0 => h0
  | j + 1 => by simp [recMaj, maj3, recMaj_false h h0 j, h0]

/-- `X := 1`, `Y := 0`, `Z := z`. -/
def σ₀ (j : ℕ) : Subst (Blk Y (j + 1)) Y
  | .inl (.inl _) => .inr true
  | .inl (.inr _) => .inr false
  | .inr y => .inl y

/-- `X := 1`, `Y := x`, `Z := z`. -/
def σ₁ (j : ℕ) (z : Y → Bool) : Subst (Blk Y (j + 1)) (Blk Y j)
  | .inl (.inl _) => .inr true
  | .inl (.inr v) => .inl v
  | .inr y => .inr (z y)

/-- `X := x`, `Y := 0`, `Z := z`. -/
def σ₂ (j : ℕ) (z : Y → Bool) : Subst (Blk Y (j + 1)) (Blk Y j)
  | .inl (.inl v) => .inl v
  | .inl (.inr _) => .inr false
  | .inr y => .inr (z y)

theorem recMaj_σ₀ (h : (Y → Bool) → Bool) (h0 : h (fun _ => false) = false)
    (h1 : h (fun _ => true) = true) (j : ℕ) :
    recMaj h (j + 1) ∘ (σ₀ j).apply = h := by
  funext z
  simp only [Function.comp, recMaj, Subst.apply, σ₀]
  rw [recMaj_true h h1, recMaj_false h h0]
  cases h z <;> simp [maj3]

theorem recMaj_σ₁ (h : (Y → Bool) → Bool) (h1 : h (fun _ => true) = true) (j : ℕ)
    (z : Y → Bool) (hz : h z = false) :
    recMaj h (j + 1) ∘ (σ₁ j z).apply = recMaj h j := by
  funext x
  simp only [Function.comp, recMaj, Subst.apply, σ₁]
  rw [recMaj_true h h1, hz]
  cases recMaj h j x <;> simp [maj3]

theorem recMaj_σ₂ (h : (Y → Bool) → Bool) (h0 : h (fun _ => false) = false) (j : ℕ)
    (z : Y → Bool) (hz : h z = true) :
    recMaj h (j + 1) ∘ (σ₂ j z).apply = recMaj h j := by
  funext x
  simp only [Function.comp, recMaj, Subst.apply, σ₂]
  rw [recMaj_false h h0, hz]
  cases recMaj h j x <;> simp [maj3]

theorem le_σ₀_σ₁ (j : ℕ) (z : Y → Bool) (x : Blk Y j → Bool) :
    Le ((σ₀ j).apply z) ((σ₁ j z).apply x) := by
  rintro ((v | v) | y) hv <;> simp_all [Subst.apply, σ₀, σ₁]

theorem le_σ₂_σ₀ (j : ℕ) (z : Y → Bool) (x : Blk Y j → Bool) :
    Le ((σ₂ j z).apply x) ((σ₀ j).apply z) := by
  rintro ((v | v) | y) hv <;> simp_all [Subst.apply, σ₀, σ₂]

/-- **Recursive-majority lemma** (Kardeş 2026, Lemma 2.1). Let `h` satisfy `h 0 = 0`,
`h 1 = 1` (monotonicity of `h` is not needed), and suppose every monotone circuit for `h` has at least `S` gates. Then
every circuit for `recMaj h j` with at most `j` negation gates has at least `S` gates. -/
theorem recMaj_lower (h : (Y → Bool) → Bool)
    (h0 : h (fun _ => false) = false) (h1 : h (fun _ => true) = true) (S : ℕ)
    (hS : ∀ s, HasMonoCircuit h s → S ≤ s) :
    ∀ j s, HasNegCircuit (recMaj h j) s j → S ≤ s := by
  intro j
  induction j with
  | zero =>
    rintro s ⟨l, k, hl, hf, hs, hk⟩
    have hk0 : k = 0 := by omega
    exact hS s ⟨l, hl.monoSeq hk0, hf, hs⟩
  | succ j ih =>
    rintro s ⟨l, k, hl, hf, hs, hk⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · -- no negation: `X := 1`, `Y := 0` leaves a monotone circuit for `h`
      apply hS s
      have := (HasMonoCircuit.subst ⟨l, hl.monoSeq hk0, hf, hs⟩ (σ₀ j))
      rwa [recMaj_σ₀ h h0 h1] at this
    · obtain ⟨g, l₀, hl₀, hg, hlen, hσ⟩ := hl.first_neg (Y := Blk Y j) (k - 1) (by omega)
      by_cases hS₀ : S ≤ l₀.length
      · omega
      -- `q z = g (1, 0, z)` has a small monotone circuit, so it differs from `h`
      have hq : HasMonoCircuit (g ∘ (σ₀ j).apply) l₀.length :=
        HasMonoCircuit.subst ⟨l₀, hl₀, hg, le_rfl⟩ (σ₀ j)
      have hne : g ∘ (σ₀ j).apply ≠ h := by
        intro heq
        rw [heq] at hq
        exact hS₀ (hS _ hq)
      obtain ⟨z, hz⟩ : ∃ z, g ((σ₀ j).apply z) ≠ h z := by
        by_contra hcon
        push Not at hcon
        exact hne (funext hcon)
      have hgm : Mono g := hl₀.monotone g hg
      have hlen' : (l.map fun f => f ∘ (σ₁ j z).apply).length ≤ s := by simpa using hs
      cases hqz : g ((σ₀ j).apply z) <;> cases hhz : h z <;> rw [hqz, hhz] at hz
      · exact absurd rfl hz
      · -- `q z = 0 < h z = 1`: `Y := 0`, `Z := z`, the gate input is `0`
        have hconst : ∀ x, g ((σ₂ j z).apply x) = false := by
          intro x
          by_contra hx
          have := hgm _ _ (le_σ₂_σ₀ j z x) (by simpa using hx)
          rw [hqz] at this; exact Bool.false_ne_true this
        refine ih s ⟨_, k - 1, hσ (σ₂ j z) false hconst, ?_, by simpa using hs, by omega⟩
        rw [← recMaj_σ₂ h h0 j z hhz]
        exact List.mem_map_of_mem hf
      · -- `q z = 1 > h z = 0`: `X := 1`, `Z := z`, the gate input is `1`
        have hconst : ∀ x, g ((σ₁ j z).apply x) = true := fun x =>
          hgm _ _ (le_σ₀_σ₁ j z x) hqz
        refine ih s ⟨_, k - 1, hσ (σ₁ j z) true hconst, ?_, hlen', by omega⟩
        rw [← recMaj_σ₁ h h1 j z hhz]
        exact List.mem_map_of_mem hf
      · exact absurd rfl hz

end RecMaj

/-! ## Instance: recursive majority over Andreev's function -/

section RecMajPoly

variable {p : ℕ} [Fact p.Prime]

theorem polyFn_mono (t : ℕ) : Mono (polyFn p t) := by
  intro x y hxy hx
  simp only [polyFn, decide_eq_true_eq] at hx ⊢
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, fun z => hxy _ (hc z)⟩

theorem polyFn_false (t : ℕ) : polyFn p t (fun _ => false) = false := by
  simp only [polyFn, decide_eq_false_iff_not, not_exists, not_forall]
  intro c
  exact ⟨0, by simp⟩

theorem polyFn_true (t : ℕ) : polyFn p t (fun _ => true) = true := by
  simp [polyFn]

/-- **Negation-limited lower bound.** With the parameters of `poly_exp_sharp`, every circuit
with at most `j` negation gates computing `recMaj (polyFn p t) j` (a monotone function in NP on
`(2^(j+1) - 1) p²` inputs, `card_blk`) has at least `8^t / 2` gates. -/
theorem recMaj_poly_sharp (t L j s : ℕ) (ht : 2 ≤ t) (hL : 2 ≤ L) (htL : t ≤ 2 ^ L)
    (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    (hc : HasNegCircuit (recMaj (polyFn p t) j) s j) : 8 ^ t ≤ 2 * s := by
  have := recMaj_lower (polyFn p t) (polyFn_false t) (polyFn_true t) ((8 ^ t + 1) / 2)
    (fun s' hs' => by have := poly_exp_sharp t L s' ht hL htL hp1 hp2 hs'; omega) j s hc
  omega

/-- **Negation-limited lower bound, packaged.** For all `t ≥ 2` and `j` there is a prime
`p ≤ 128 t² (log₂ t + 1)` such that the monotone function `recMaj (polyFn p t) j` on
`n = (2^(j+1) - 1) p²` inputs needs `8^t / 2` gates in every circuit with at most `j` negation
gates. With `t ≈ (log₂ n)^(1+ε)` this is superpolynomial for
`j = log₂ n - (4 + O(ε)) log₂ log₂ n`. -/
theorem recMaj_poly_exponential (t j : ℕ) (ht : 2 ≤ t) :
    ∃ p, ∃ _ : Fact p.Prime, p ≤ 128 * t ^ 2 * (Nat.log 2 t + 1) ∧
      Fintype.card (Blk (Ent p) j) = (2 ^ (j + 1) - 1) * p ^ 2 ∧
      Mono (recMaj (polyFn p t) j) ∧
      ∀ s, HasNegCircuit (recMaj (polyFn p t) j) s j → 8 ^ t ≤ 2 * s := by
  obtain ⟨p, hp, hle, hcard, hmono⟩ := poly_exponential_sharp t ht
  refine ⟨p, hp, hle, by rw [card_blk, hcard], recMaj_mono _ (polyFn_mono t) j, ?_⟩
  intro s hc
  have := recMaj_lower (polyFn p t) (polyFn_false t) (polyFn_true t) ((8 ^ t + 1) / 2)
    (fun s' hs' => by have := hmono s' hs'; omega) j s hc
  omega

end RecMajPoly

/-! ## Composition with a monotone program -/

section Compose

variable {X Z : Type} [DecidableEq X] [DecidableEq Z]

/-- **Composition.** A monotone program `m` over variables `Z`, fed with functions `σ z` already
computed by a program `l`, extends `l` by `|m|` gates without new negations. -/
theorem NSeq.compose {l : List ((X → Bool) → Bool)} {k : ℕ} (hl : NSeq l k)
    (σ : Z → (X → Bool) → Bool) (hσ : ∀ z, σ z ∈ l) {m : List ((Z → Bool) → Bool)}
    (hm : MonoSeq m) :
    ∃ l', NSeq l' k ∧ l'.length = m.length + l.length ∧ (∀ f ∈ l, f ∈ l') ∧
      ∀ F ∈ m, (fun x => F (fun z => σ z x)) ∈ l' := by
  induction hm with
  | nil => exact ⟨l, hl, by simp, fun f hf => hf, fun F hF => by cases hF⟩
  | @var m z _ ih =>
    obtain ⟨l', hl', hlen, hsub, hmem⟩ := ih
    refine ⟨(fun x => σ z x && σ z x) :: l', hl'.and (hsub _ (hσ z)) (hsub _ (hσ z)),
      by simp [hlen]; omega, fun f hf => List.mem_cons_of_mem _ (hsub f hf), ?_⟩
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · have : (fun x => σ z x && σ z x) = fun x => (fun y : Z → Bool => y z) (fun z => σ z x) := by
        funext x; simp
      rw [← this]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem F hF)
  | @const m b _ ih =>
    obtain ⟨l', hl', hlen, hsub, hmem⟩ := ih
    refine ⟨(fun _ => b) :: l', hl'.const b, by simp [hlen]; omega,
      fun f hf => List.mem_cons_of_mem _ (hsub f hf), ?_⟩
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem F hF)
  | @and m f g _ hf hg ih =>
    obtain ⟨l', hl', hlen, hsub, hmem⟩ := ih
    refine ⟨_ :: l', hl'.and (hmem f hf) (hmem g hg), by simp [hlen]; omega,
      fun f hf => List.mem_cons_of_mem _ (hsub f hf), ?_⟩
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem F hF)
  | @or m f g _ hf hg ih =>
    obtain ⟨l', hl', hlen, hsub, hmem⟩ := ih
    refine ⟨_ :: l', hl'.or (hmem f hf) (hmem g hg), by simp [hlen]; omega,
      fun f hf => List.mem_cons_of_mem _ (hsub f hf), ?_⟩
    intro F hF
    rcases List.mem_cons.1 hF with rfl | hF
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem F hF)

end Compose

/-! ## Guarded networks with inverter cells -/

section NetInv

open OrderNecessity

variable {n : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]

/-- A guarded network (`OrderNecessity.Net`) some of whose cells, the set `inv`, are
**inverter cells**: such a cell outputs the negation of what the guarded cell would compute.
(With one port and `θ = 0` it is a plain NOT of its source.) Inverter cells may sit anywhere in
the DAG. -/
structure NetInv (n : ℕ) (Port Line : Type) extends Net n Port Line where
  inv : Finset (Fin n)

namespace NetInv

/-- Synchronous propagation in topological order, with inverter cells. -/
def fires (N : NetInv n Port Line) (g : State Port) (L : Lesson Line) (c : Fin n) : Bool :=
  (decide (c ∈ N.inv) ^^
    N.toNet.firesWith (fun u => if _h : u < c then fires N g L u else false) g L c)
termination_by c.val
decreasing_by exact _h

theorem fires_eq (N : NetInv n Port Line) (g : State Port) (L : Lesson Line) (c : Fin n) :
    N.fires g L c = (decide (c ∈ N.inv) ^^ N.toNet.firesWith (N.fires g L) g L c) := by
  have same : N.toNet.pulsedWith (fun u => if _h : u < c then N.fires g L u else false) L c =
      N.toNet.pulsedWith (N.fires g L) L c := by
    unfold Net.pulsedWith
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨own, act⟩
      refine ⟨own, ?_⟩
      cases hs : N.src p with
      | line l => simpa [Net.srcActive, hs] using act
      | cell u =>
        have lt : u < c := own ▸ N.acyclic p u hs
        simpa [Net.srcActive, hs, lt] using act
    · rintro ⟨own, act⟩
      refine ⟨own, ?_⟩
      cases hs : N.src p with
      | line l => simpa [Net.srcActive, hs] using act
      | cell u =>
        have lt : u < c := own ▸ N.acyclic p u hs
        simpa [Net.srcActive, hs, lt] using act
  rw [fires, Net.firesWith, Net.firesWith, same]

/-- Without inverter cells the semantics is that of `OrderNecessity.Net`. -/
theorem fires_of_inv_empty (N : NetInv n Port Line) (hN : N.inv = ∅) (g : State Port)
    (L : Lesson Line) : ∀ c, N.fires g L c = N.toNet.fires g L c := by
  suffices H : ∀ j, ∀ c : Fin n, c.val = j → N.fires g L c = N.toNet.fires g L c from
    fun c => H c.val c rfl
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro c hc
  rw [fires_eq, Net.fires_eq, hN]
  simp only [notMem_empty, decide_false, Bool.false_xor, Net.firesWith, Net.pulsed]
  have : N.toNet.pulsedWith (N.fires g L) L c = N.toNet.pulsedWith (N.toNet.fires g L) L c := by
    unfold Net.pulsedWith
    apply Finset.filter_congr
    intro q _
    constructor
    · rintro ⟨own, act⟩
      refine ⟨own, ?_⟩
      cases hs : N.src q with
      | line l => simpa [Net.srcActive, hs] using act
      | cell u =>
        have lt : u < c := own ▸ N.acyclic q u hs
        have e := ih u.val (by rw [← hc]; exact lt) u rfl
        simpa [Net.srcActive, hs, e] using act
    · rintro ⟨own, act⟩
      refine ⟨own, ?_⟩
      cases hs : N.src q with
      | line l => simpa [Net.srcActive, hs] using act
      | cell u =>
        have lt : u < c := own ▸ N.acyclic q u hs
        have e := ih u.val (by rw [← hc]; exact lt) u rfl
        simpa [Net.srcActive, hs, e] using act
  rw [this]
  exact decide_eq_decide.2 Iff.rfl

end NetInv

variable [Fintype Line]

/-- The function computed by cell `c` of a network with inverter cells, in state `g`. -/
def netInvFn (N : NetInv n Port Line) (g : State Port) (c : Fin n) : (Line → Bool) → Bool :=
  fun x => N.fires g (lessonOf x) c

/-- Whether port `p` is pulsed, as a function of the input. -/
def actInv (N : NetInv n Port Line) (g : State Port) (p : Port) : (Line → Bool) → Bool :=
  fun x => Net.srcActive (N.fires g (lessonOf x)) (lessonOf x) (N.src p)

/-- The single guarded cell `c`, its ports reading fresh lines. -/
def cellNet (N : Net n Port Line) (c : Fin n) :
    Net 1 {p // N.owner p = c} {p // N.owner p = c} where
  owner := fun _ => 0
  src := fun q => .line q
  acyclic := fun _ _ h => by cases h
  threshold := fun _ => N.threshold c
  cap := N.cap

/-- A cell is the guarded single-cell function of its port activities, negated for inverters. -/
theorem netInvFn_eq (N : NetInv n Port Line) (g : State Port) (c : Fin n) :
    netInvFn N g c = fun x => (decide (c ∈ N.inv) ^^
      netFn (cellNet N.toNet c) (fun q => g q.1) 0 (fun q => actInv N g q.1 x)) := by
  funext x
  simp only [netInvFn]
  rw [NetInv.fires_eq]
  congr 1
  set y : {p // N.owner p = c} → Bool := fun q => actInv N g q.1 x with hy
  have key : N.toNet.pulsedWith (N.fires g (lessonOf x)) (lessonOf x) c =
      ((cellNet N.toNet c).pulsed (fun q => g q.1) (lessonOf y) 0).map
        (Function.Embedding.subtype _) := by
    ext p
    simp only [Net.pulsedWith, Net.mem_pulsed, mem_filter, mem_univ, true_and, mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨own, act⟩
      refine ⟨⟨p, own⟩, ⟨rfl, ?_⟩, rfl⟩
      have h' : y ⟨p, own⟩ = true := act
      simpa [cellNet, Net.srcActive, lessonOf] using h'
    · rintro ⟨q, ⟨-, act⟩, rfl⟩
      refine ⟨q.2, ?_⟩
      have h' : y q = true := by simpa [cellNet, Net.srcActive, lessonOf] using act
      exact h'
  simp only [netFn, Net.firesWith]
  rw [Net.fires_eq]
  simp only [key, map_nonempty, sum_map, Function.Embedding.coe_subtype]
  rfl

/-- **One cell with inverters.** A program holding the input variables and the cells before `c`
extends, with at most `Δ + 1 + cellCost Δ V` gates and one more negation if `c` is an inverter
cell, to one computing cell `c`. -/
theorem cellInv_step (N : NetInv n Port Line) (g : State Port) (hg : ∀ p, g p ≤ N.cap)
    (Δ V : ℕ) (c : Fin n) (hΔ : (N.portsOf c).card ≤ Δ)
    (hV : min (N.threshold c) (N.cap * Δ) ≤ V)
    (l : List ((Line → Bool) → Bool)) (k : ℕ) (hl : NSeq l k)
    (hvar : ∀ l₀ : Line, (fun x : Line → Bool => x l₀) ∈ l)
    (hprev : ∀ u : Fin n, u < c → netInvFn N g u ∈ l) :
    ∃ l', NSeq l' (k + if c ∈ N.inv then 1 else 0) ∧ (∀ f ∈ l, f ∈ l') ∧
      l'.length ≤ l.length + (Δ + 1 + cellCost Δ V) ∧ netInvFn N g c ∈ l' := by
  -- the guarded part of cell `c` as a monotone program over its ports
  set N' := cellNet N.toNet c
  set g' : State {p // N.owner p = c} := fun q => g q.1
  have hcard : Fintype.card {p // N.owner p = c} = (N.portsOf c).card := by
    rw [Fintype.card_subtype]; rfl
  obtain ⟨m₀, hm₀, hlen₀, hvar₀⟩ := vars_seq (univ : Finset {p // N.owner p = c}).toList
  obtain ⟨m, hext, hlenm, hΦ⟩ := cell_seq N' g' (fun q => hg q.1) Δ V 0
    (by
      have : N'.portsOf 0 = univ := by
        ext q; simp [Net.portsOf, N', cellNet]
      rw [this, card_univ, hcard]; exact hΔ)
    hV m₀ hm₀ (fun q => hvar₀ q (mem_toList.2 (mem_univ _)))
    (fun u hu => absurd hu (Fin.not_lt_zero u))
  -- feed it with the port activities
  have hσ : ∀ q : {p // N.owner p = c}, actInv N g q.1 ∈ l := by
    intro q
    cases hs : N.src q.1 with
    | line l₀ =>
      have : actInv N g q.1 = fun x => x l₀ := by
        funext x; simp [actInv, hs, Net.srcActive, lessonOf]
      rw [this]; exact hvar l₀
    | cell u =>
      have : actInv N g q.1 = netInvFn N g u := by
        funext x; simp [actInv, hs, Net.srcActive, netInvFn]
      rw [this]; exact hprev u (q.2 ▸ N.acyclic q.1 u hs)
  obtain ⟨l₁, hl₁, hlen₁, hsub₁, hmem₁⟩ :=
    hl.compose (fun q => actInv N g q.1) hσ hext.1
  have hΦ₁ := hmem₁ _ hΦ
  have hm_len : m.length ≤ Δ + cellCost Δ V := by
    rw [hlen₀, length_toList, card_univ, hcard] at hlenm; omega
  by_cases hc : c ∈ N.inv
  · refine ⟨(fun x => !netFn N' g' 0 (fun q => actInv N g q.1 x)) :: l₁, ?_,
      fun f hf => List.mem_cons_of_mem _ (hsub₁ f hf), by simp; omega, ?_⟩
    · simpa [hc] using hl₁.neg hΦ₁
    · rw [netInvFn_eq]
      simp only [hc, decide_true, Bool.true_xor]
      exact List.mem_cons_self
  · refine ⟨l₁, by simpa [hc] using hl₁, hsub₁, by omega, ?_⟩
    rw [netInvFn_eq]
    simp only [hc, decide_false, Bool.false_xor]
    exact hΦ₁

theorem card_filter_lt_succ (I : Finset (Fin n)) (j : ℕ) (hj : j < n) :
    (I.filter fun u => u.val < j).card + (if (⟨j, hj⟩ : Fin n) ∈ I then 1 else 0) ≤
      (I.filter fun u => u.val < j + 1).card := by
  split_ifs with h
  · have hsub : insert ⟨j, hj⟩ (I.filter fun u => u.val < j) ⊆
        I.filter fun u => u.val < j + 1 := by
      intro u hu
      rcases mem_insert.1 hu with rfl | hu
      · exact mem_filter.2 ⟨h, by simp⟩
      · exact mem_filter.2 ⟨(mem_filter.1 hu).1, by have := (mem_filter.1 hu).2; omega⟩
    have hnot : (⟨j, hj⟩ : Fin n) ∉ I.filter fun u => u.val < j := by simp
    have := card_le_card hsub
    rw [card_insert_of_notMem hnot] at this
    exact this
  · simp only [add_zero]
    exact card_le_card fun u hu => mem_filter.2 ⟨(mem_filter.1 hu).1,
      by have := (mem_filter.1 hu).2; omega⟩

/-- **Simulation with inverter cells.** If every cell has at most `Δ` ports, the state is below
the cap and `min θ_c (C Δ) ≤ V` for every cell, then every cell of a network with inverter
cells has a circuit with at most `|Line| + n (Δ + 1 + cellCost Δ V)` gates and at most as many
negation gates as there are inverter cells. -/
theorem netInv_circuit (N : NetInv n Port Line) (g : State Port) (hg : ∀ p, g p ≤ N.cap)
    (Δ V : ℕ) (hΔ : ∀ c, (N.portsOf c).card ≤ Δ)
    (hV : ∀ c, min (N.threshold c) (N.cap * Δ) ≤ V) (c : Fin n) :
    HasNegCircuit (netInvFn N g c) (Fintype.card Line + n * (Δ + 1 + cellCost Δ V))
      N.inv.card := by
  have H : ∀ j ≤ n, ∃ l : List ((Line → Bool) → Bool), ∃ k,
      NSeq l k ∧ k ≤ (N.inv.filter fun u => u.val < j).card ∧
      l.length ≤ Fintype.card Line + j * (Δ + 1 + cellCost Δ V) ∧
      (∀ l₀ : Line, (fun x : Line → Bool => x l₀) ∈ l) ∧
      ∀ u : Fin n, u.val < j → netInvFn N g u ∈ l := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨l, hl, hlen, hmem⟩ := vars_seq (univ : Finset Line).toList
      exact ⟨l, 0, hl.nseq, by simp, by simp [hlen],
        fun l₀ => hmem l₀ (mem_toList.2 (mem_univ _)),
        fun u hu => absurd hu (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨l, k, hl, hk, hlen, hvar, hprev⟩ := ih (by omega)
      obtain ⟨l', hl', hsub, hlen', hc⟩ := cellInv_step N g hg Δ V ⟨j, by omega⟩ (hΔ _)
        (hV _) l k hl hvar (fun u hu => hprev u (Fin.lt_def.1 hu))
      refine ⟨l', _, hl', ?_, by rw [Nat.succ_mul]; omega, fun l₀ => hsub _ (hvar l₀), ?_⟩
      · have := card_filter_lt_succ N.inv j (by omega)
        split_ifs at this ⊢ <;> omega
      · intro u hu
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
        · exact hsub _ (hprev u hu)
        · have : u = ⟨j, by omega⟩ := Fin.ext hu
          rw [this]; exact hc
  obtain ⟨l, k, hl, hk, hlen, -, hmem⟩ := H n le_rfl
  exact ⟨l, k, hl, hmem c c.2, hlen, hk.trans (card_le_card (filter_subset _ _))⟩

/-- **Networks with inverters anywhere.** A guarded network with fan-in at most `Δ`, a state
below the cap, and at most `j` inverter cells (anywhere in the DAG), one of whose cells
computes `recMaj (polyFn p t) j` on its `(2^(j+1) - 1) p²` input lines (parameters as in
`poly_exp_sharp`), satisfies `8^t ≤ 2 ((2^(j+1) - 1) p² + n (Δ + 1 + cellCost Δ (C Δ)))`. -/
theorem netInv_recMaj_lower {p : ℕ} [Fact p.Prime] (t L j : ℕ) (ht : 2 ≤ t) (hL : 2 ≤ L)
    (htL : t ≤ 2 ^ L) (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    {Port' : Type} [Fintype Port'] [DecidableEq Port']
    (N : NetInv n Port' (Blk (Ent p) j)) (g : State Port') (hg : ∀ q, g q ≤ N.cap) (Δ : ℕ)
    (hΔ : ∀ c, (N.portsOf c).card ≤ Δ) (hinv : N.inv.card ≤ j) (o : Fin n)
    (hcomp : ∀ x, netInvFn N g o x = recMaj (polyFn p t) j x) :
    8 ^ t ≤ 2 * ((2 ^ (j + 1) - 1) * p ^ 2 + n * (Δ + 1 + cellCost Δ (N.cap * Δ))) := by
  obtain ⟨l, k, hl, hf, hs, hk⟩ :=
    netInv_circuit N g hg Δ (N.cap * Δ) hΔ (fun _ => min_le_right _ _) o
  have : netInvFn N g o = recMaj (polyFn p t) j := funext hcomp
  rw [this] at hf
  rw [card_blk, card_ent] at hs
  exact recMaj_poly_sharp t L j _ ht hL htL hp1 hp2 ⟨l, k, hl, hf, hs, hk.trans hinv⟩

/-- **Native fragment with inverters anywhere.** A network of native cells (`NativeCells`: at
most three ports, `θ ≤ 1`) in a state below the cap, with at most `j` inverter cells, one of
whose cells computes `recMaj (polyFn p t) j` (parameters as in `poly_exp_sharp`), has `n` cells
with `8^t ≤ 2 ((2^(j+1) - 1) p² + 33 n)`. -/
theorem nativeInv_recMaj_lower {p : ℕ} [Fact p.Prime] (t L j : ℕ) (ht : 2 ≤ t) (hL : 2 ≤ L)
    (htL : t ≤ 2 ^ L) (hp1 : 64 * t ^ 2 * L < p) (hp2 : p ≤ 128 * t ^ 2 * L)
    {Port' : Type} [Fintype Port'] [DecidableEq Port']
    (N : NetInv n Port' (Blk (Ent p) j)) (hN : N.toNet.NativeCells) (g : State Port')
    (hg : ∀ q, g q ≤ N.cap) (hinv : N.inv.card ≤ j) (o : Fin n)
    (hcomp : ∀ x, netInvFn N g o x = recMaj (polyFn p t) j x) :
    8 ^ t ≤ 2 * ((2 ^ (j + 1) - 1) * p ^ 2 + 33 * n) := by
  obtain ⟨l, k, hl, hf, hs, hk⟩ := netInv_circuit N g hg 3 1 (fun c => (hN c).1) (fun c => by
    rcases (hN c).2 with h | h
    · rw [h]; omega
    · rw [h.1]; omega) o
  have : netInvFn N g o = recMaj (polyFn p t) j := funext hcomp
  rw [this] at hf
  rw [card_blk, card_ent] at hs
  have h33 : n * (3 + 1 + cellCost 3 1) = 33 * n := by simp [cellCost]; ring
  rw [h33] at hs
  exact recMaj_poly_sharp t L j _ ht hL htL hp1 hp2 ⟨l, k, hl, hf, hs, hk.trans hinv⟩

end NetInv

end MonoCircuit

import NativeCells
import MonoClique

/-! # Inverter-free guarded networks are monotone circuits

`OrderNecessity.Net` is kernel-R's guarded network without inverter cells: every cell is a
guarded threshold cell. With its state `g` frozen (the trained network), the firing of a cell
is a Boolean function of the lesson, read as an input vector `x : Line → Bool`
(`netFn N g c x`, lesson `{l | x l}`).

Main results:
* `fires_mono`, `netFn_mono`: **monotonicity**. Adding active lines never silences a cell.
* `thr_seq`: a weighted threshold `v ≤ Σ wⱼ yⱼ` over `d` functions of a monotone
  straight-line program, for all `v ≤ V` at once, costs `2 + 2 d (V + 1)` AND/OR gates.
* `cell_seq`, `net_circuit`: **simulation**. If every cell has at most `Δ` ports, the state is
  below the cap `C`, and `min θ_c (C Δ) ≤ V` for every cell, then every cell of the network
  has a monotone circuit with at most `|Line| + n (5 + 4Δ + 2Δ(V+1))` gates. With `V = C Δ`
  this is `|Line| + n · O(Δ² C)`: polynomial in fan-in and cap.
* `net_clique_lower_bound`: a network with `n` cells computing transversal `k`-clique satisfies
  the bound of `clique_lower_bound` with `s = |Edge| + n (5 + 4Δ + 2Δ(CΔ+1))`.
* `native_clique_superpoly`: in the native fragment (`NativeCells`: `≤ 3` ports, `θ ≤ 1`),
  a network computing transversal `k`-clique with `m = (2t)^(8t)`, `k = m + 1` has `n` cells
  with `(2t)^(4t²-2) ≤ 2 (N + 29 n)`, `N ≤ (2t)^(48t)` the number of input lines.
  So `n ≥ N ^ Ω(log N / log log N)`: unconditional and superpolynomial. -/

namespace MonoCircuit

open Finset OrderNecessity

set_option linter.unusedSectionVars false

/-! ## Weighted thresholds as monotone straight-line programs -/

section Thr

variable {X : Type} [DecidableEq X]

/-- `l'` extends the program `l`. -/
def Ext (l l' : List ((X → Bool) → Bool)) : Prop := MonoSeq l' ∧ ∀ f ∈ l, f ∈ l'

theorem Ext.refl {l : List ((X → Bool) → Bool)} (h : MonoSeq l) : Ext l l := ⟨h, fun _ hf => hf⟩

theorem Ext.trans {l₁ l₂ l₃ : List ((X → Bool) → Bool)} (h₁ : Ext l₁ l₂) (h₂ : Ext l₂ l₃) :
    Ext l₁ l₃ := ⟨h₂.1, fun f hf => h₂.2 f (h₁.2 f hf)⟩

/-- Weighted sum of the true entries. -/
def wsum (ys : List (ℕ × ((X → Bool) → Bool))) (x : X → Bool) : ℕ :=
  (ys.map fun q => if q.2 x = true then q.1 else 0).sum

/-- The threshold function `v ≤ Σ wⱼ yⱼ`. -/
def thr (ys : List (ℕ × ((X → Bool) → Bool))) (v : ℕ) : (X → Bool) → Bool :=
  fun x => decide (v ≤ wsum ys x)

theorem thr_nil (v : ℕ) : thr ([] : List (ℕ × ((X → Bool) → Bool))) v =
    fun _ => decide (v = 0) := by
  funext x; simp [thr, wsum]

theorem thr_aux (b : Bool) (w R v : ℕ) :
    decide (v ≤ (if b = true then w else 0) + R) = (decide (v ≤ R) || (b && decide (v - w ≤ R))) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
  cases b
  · simp
  · simp only [ite_true, true_and]; omega

theorem thr_cons (w : ℕ) (y : (X → Bool) → Bool) (ys : List (ℕ × ((X → Bool) → Bool))) (v : ℕ) :
    thr ((w, y) :: ys) v = fun x => thr ys v x || (y x && thr ys (v - w) x) := by
  funext x
  simp only [thr, wsum, List.map_cons, List.sum_cons]
  exact thr_aux _ _ _ _

/-- **Threshold DP.** All thresholds `v ≤ V` of a weighted sum of `d` functions of a monotone
straight-line program cost `2 + 2 d (V + 1)` further gates. -/
theorem thr_seq (V : ℕ) : ∀ (ys : List (ℕ × ((X → Bool) → Bool))) (l : List ((X → Bool) → Bool)),
    MonoSeq l → (∀ q ∈ ys, q.2 ∈ l) →
    ∃ l', Ext l l' ∧ l'.length ≤ l.length + (2 + 2 * ys.length * (V + 1)) ∧
      ∀ v ≤ V, thr ys v ∈ l' := by
  intro ys
  induction ys with
  | nil =>
    intro l hl _
    refine ⟨(fun _ => false) :: (fun _ => true) :: l,
      ⟨(hl.const true).const false, fun f hf => by simp [hf]⟩, by simp, ?_⟩
    intro v _
    rw [thr_nil]
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp
    · have : (fun _ : X → Bool => decide (v = 0)) = fun _ => false := by
        funext; simp; omega
      rw [this]; simp
  | cons q ys ih =>
    intro l hl hys
    obtain ⟨w, y⟩ := q
    have hy : y ∈ l := hys (w, y) (by simp)
    obtain ⟨l₁, hext, hlen, hthr⟩ := ih l hl fun q hq => hys q (by simp [hq])
    -- add the new thresholds `v = 0, …, j - 1`
    have step : ∀ j ≤ V + 1, ∃ l₂, Ext l₁ l₂ ∧ l₂.length ≤ l₁.length + 2 * j ∧
        ∀ v < j, thr ((w, y) :: ys) v ∈ l₂ := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨l₁, Ext.refl hext.1, by simp, fun v hv => absurd hv (by omega)⟩
      | succ j ihj =>
        intro hj
        obtain ⟨l₂, hext₂, hlen₂, hthr₂⟩ := ihj (by omega)
        have h1 : thr ys j ∈ l₂ := hext₂.2 _ (hthr j (by omega))
        have h2 : thr ys (j - w) ∈ l₂ := hext₂.2 _ (hthr (j - w) (by omega))
        have h3 : y ∈ l₂ := hext₂.2 _ (hext.2 _ hy)
        have hA := hext₂.1.and h3 h2
        have hO := hA.or (List.mem_cons_of_mem _ h1) List.mem_cons_self
        refine ⟨_, Ext.trans hext₂ ⟨hO, fun f hf => List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hf)⟩, by simp; omega, ?_⟩
        intro v hv
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hthr₂ v hv))
        · rw [thr_cons]; exact List.mem_cons_self
    obtain ⟨l₂, hext₂, hlen₂, hthr₂⟩ := step (V + 1) le_rfl
    refine ⟨l₂, Ext.trans hext hext₂, ?_, fun v hv => hthr₂ v (by omega)⟩
    simp only [List.length_cons]
    calc l₂.length ≤ l₁.length + 2 * (V + 1) := hlen₂
      _ ≤ l.length + (2 + 2 * ys.length * (V + 1)) + 2 * (V + 1) := by omega
      _ = l.length + (2 + 2 * (ys.length + 1) * (V + 1)) := by ring

theorem wsum_toList {ι : Type} (s : Finset ι) (w : ι → ℕ) (F : ι → (X → Bool) → Bool)
    (x : X → Bool) :
    wsum (s.toList.map fun p => (w p, F p)) x = ∑ p ∈ s, if F p x = true then w p else 0 := by
  simp only [wsum, List.map_map]
  exact Finset.sum_map_toList s _

end Thr

/-! ## Monotonicity of guarded networks -/

variable {n : ℕ} {Port Line : Type} [Fintype Port] [DecidableEq Port] [DecidableEq Line]
variable (N : Net n Port Line)

/-- **Monotonicity.** Activating more lines never silences a cell (for any fixed state). -/
theorem fires_mono (g : State Port) {L L' : Lesson Line} (hL : L ⊆ L') :
    ∀ c, N.fires g L c = true → N.fires g L' c = true := by
  suffices H : ∀ j, ∀ c : Fin n, c.val = j → N.fires g L c = true → N.fires g L' c = true from
    fun c => H c.val c rfl
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro c hc h
  rw [Net.fires_iff] at h ⊢
  have hsub : N.pulsed g L c ⊆ N.pulsed g L' c := by
    intro p hp
    rw [Net.mem_pulsed] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have ha := hp.2
    cases hs : N.src p with
    | line l =>
      rw [hs] at ha; simp only [Net.srcActive, decide_eq_true_eq] at ha ⊢; exact hL ha
    | cell u =>
      rw [hs] at ha; simp only [Net.srcActive] at ha ⊢
      have hu := N.acyclic p u hs
      rw [hp.1] at hu
      exact ih u.val (by rw [← hc]; exact Fin.lt_def.1 hu) u rfl ha
  exact ⟨h.1.mono hsub, h.2.trans (Finset.sum_le_sum_of_subset hsub)⟩

/-! ## Simulation by monotone circuits -/

variable [Fintype Line]

/-- The lesson of an input vector. -/
def lessonOf (x : Line → Bool) : Lesson Line := univ.filter fun l => x l = true

/-- The function computed by cell `c` of the network in state `g`. -/
def netFn (g : State Port) (c : Fin n) : (Line → Bool) → Bool :=
  fun x => N.fires g (lessonOf x) c

/-- Whether port `p` is pulsed, as a function of the input. -/
def actFn (g : State Port) (p : Port) : (Line → Bool) → Bool :=
  fun x => Net.srcActive (N.fires g (lessonOf x)) (lessonOf x) (N.src p)

theorem netFn_mono (g : State Port) (c : Fin n) : Mono (netFn N g c) := by
  intro x y hxy hx
  refine fires_mono N g ?_ c hx
  intro l hl
  simp only [lessonOf, mem_filter, mem_univ, true_and] at hl ⊢
  exact hxy l hl

theorem pulsed_eq (g : State Port) (x : Line → Bool) (c : Fin n) :
    N.pulsed g (lessonOf x) c = (N.portsOf c).filter fun p => actFn N g p x = true := by
  ext p
  rw [Net.mem_pulsed, Finset.mem_filter, Net.portsOf, Finset.mem_filter]
  simp only [mem_univ, true_and, actFn]

/-- The firing of a cell as two weighted thresholds of its port activities. -/
theorem netFn_eq (g : State Port) (c : Fin n) :
    netFn N g c = fun x =>
      thr ((N.portsOf c).toList.map fun p => (1, actFn N g p)) 1 x &&
        thr ((N.portsOf c).toList.map fun p => (g p, actFn N g p)) (N.threshold c) x := by
  funext x
  simp only [netFn, thr, wsum_toList]
  rw [Net.fires_eq, pulsed_eq, ← sum_filter, ← sum_filter, sum_const, smul_eq_mul, mul_one,
    Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_le_iff_ne_zero, ne_eq,
    card_eq_zero, ← nonempty_iff_ne_empty]

/-- The per-cell gate budget. -/
def cellCost (Δ V : ℕ) : ℕ := 5 + 4 * Δ + 2 * Δ * (V + 1)

/-- **One cell.** A program holding the input variables and the cells before `c` extends, with
at most `cellCost Δ V` gates, to one computing cell `c`. -/
theorem cell_seq (g : State Port) (hg : ∀ p, g p ≤ N.cap) (Δ V : ℕ) (c : Fin n)
    (hΔ : (N.portsOf c).card ≤ Δ) (hV : min (N.threshold c) (N.cap * Δ) ≤ V)
    (l : List ((Line → Bool) → Bool)) (hl : MonoSeq l)
    (hvar : ∀ l₀ : Line, (fun x : Line → Bool => x l₀) ∈ l)
    (hprev : ∀ u : Fin n, u < c → netFn N g u ∈ l) :
    ∃ l', Ext l l' ∧ l'.length ≤ l.length + cellCost Δ V ∧ netFn N g c ∈ l' := by
  set d := (N.portsOf c).card
  have hact : ∀ p ∈ N.portsOf c, actFn N g p ∈ l := by
    intro p hp
    have hown : N.owner p = c := (mem_filter.1 hp).2
    cases hs : N.src p with
    | line l₀ =>
      have : actFn N g p = fun x => x l₀ := by
        funext x; simp [actFn, hs, Net.srcActive, lessonOf]
      rw [this]; exact hvar l₀
    | cell u =>
      have : actFn N g p = netFn N g u := by
        funext x; simp [actFn, hs, Net.srcActive, netFn]
      rw [this]; exact hprev u (hown ▸ N.acyclic p u hs)
  have hys : ∀ (w : Port → ℕ), ∀ q ∈ (N.portsOf c).toList.map (fun p => (w p, actFn N g p)),
      q.2 ∈ l := by
    intro w q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hact p (mem_toList.1 hp)
  have hlen : ∀ (w : Port → ℕ),
      ((N.portsOf c).toList.map (fun p => (w p, actFn N g p))).length = d := by
    intro w; simp [d]
  by_cases hθ : N.threshold c ≤ N.cap * d
  · have hθV : N.threshold c ≤ V := by
      have : N.cap * d ≤ N.cap * Δ := Nat.mul_le_mul_left _ hΔ
      omega
    obtain ⟨l₁, hext₁, hlen₁, hthr₁⟩ := thr_seq 1 _ l hl (hys fun _ => 1)
    obtain ⟨l₂, hext₂, hlen₂, hthr₂⟩ := thr_seq (N.threshold c) _ l₁ hext₁.1
      (fun q hq => hext₁.2 _ (hys g q hq))
    have hA := hext₂.1.and (hext₂.2 _ (hthr₁ 1 le_rfl)) (hthr₂ _ le_rfl)
    refine ⟨_, Ext.trans (Ext.trans hext₁ hext₂) ⟨hA, fun f hf => List.mem_cons_of_mem _ hf⟩,
      ?_, ?_⟩
    · rw [hlen] at hlen₁ hlen₂
      have h1 : 2 * d * (N.threshold c + 1) ≤ 2 * Δ * (V + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hΔ) (by omega)
      simp only [List.length_cons, cellCost]
      omega
    · rw [netFn_eq]; exact List.mem_cons_self
  · -- the threshold exceeds every reachable sum: the cell never fires
    have hfalse : netFn N g c = fun _ => false := by
      funext x
      simp only [netFn, Net.fires_eq, decide_eq_false_iff_not, not_and]
      intro _ hle
      have : ∑ p ∈ N.pulsed g (lessonOf x) c, g p ≤ N.cap * d := by
        calc ∑ p ∈ N.pulsed g (lessonOf x) c, g p ≤ ∑ p ∈ N.portsOf c, g p := by
              rw [pulsed_eq]; exact sum_le_sum_of_subset (filter_subset _ _)
          _ ≤ ∑ _p ∈ N.portsOf c, N.cap := sum_le_sum fun p _ => hg p
          _ = N.cap * d := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    refine ⟨_, ⟨hl.const false, fun f hf => List.mem_cons_of_mem _ hf⟩, ?_, ?_⟩
    · simp only [List.length_cons, cellCost]; omega
    · rw [hfalse]; exact List.mem_cons_self

/-- The input variables as a program. -/
theorem vars_seq : ∀ ls : List Line, ∃ l : List ((Line → Bool) → Bool), MonoSeq l ∧
    l.length = ls.length ∧ ∀ l₀ ∈ ls, (fun x : Line → Bool => x l₀) ∈ l := by
  intro ls
  induction ls with
  | nil => exact ⟨[], MonoSeq.nil, rfl, fun _ h => by cases h⟩
  | cons a ls ih =>
    obtain ⟨l, hl, hlen, hmem⟩ := ih
    refine ⟨_, hl.var a, by simp [hlen], fun l₀ h => ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem l₀ h)

/-- **Simulation.** If every cell has at most `Δ` ports, the state is below the cap and
`min θ_c (C Δ) ≤ V` for every cell, then every cell of the network has a monotone circuit with
at most `|Line| + n · cellCost Δ V` gates. -/
theorem net_circuit (g : State Port) (hg : ∀ p, g p ≤ N.cap) (Δ V : ℕ)
    (hΔ : ∀ c, (N.portsOf c).card ≤ Δ) (hV : ∀ c, min (N.threshold c) (N.cap * Δ) ≤ V)
    (c : Fin n) :
    HasMonoCircuit (netFn N g c) (Fintype.card Line + n * cellCost Δ V) := by
  have H : ∀ j ≤ n, ∃ l : List ((Line → Bool) → Bool), MonoSeq l ∧
      l.length ≤ Fintype.card Line + j * cellCost Δ V ∧
      (∀ l₀ : Line, (fun x : Line → Bool => x l₀) ∈ l) ∧
      ∀ u : Fin n, u.val < j → netFn N g u ∈ l := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨l, hl, hlen, hmem⟩ := vars_seq (univ : Finset Line).toList
      refine ⟨l, hl, by simp [hlen], fun l₀ => hmem l₀ (mem_toList.2 (mem_univ _)),
        fun u hu => absurd hu (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨l, hl, hlen, hvar, hprev⟩ := ih (by omega)
      obtain ⟨l', hext, hlen', hc⟩ := cell_seq N g hg Δ V ⟨j, by omega⟩ (hΔ _) (hV _) l hl hvar
        (fun u hu => hprev u (Fin.lt_def.1 hu))
      refine ⟨l', hext.1, by rw [Nat.succ_mul]; omega, fun l₀ => hext.2 _ (hvar l₀), ?_⟩
      intro u hu
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · exact hext.2 _ (hprev u hu)
      · have : u = ⟨j, by omega⟩ := Fin.ext hu
        rw [this]; exact hc
  obtain ⟨l, hl, hlen, -, hmem⟩ := H n le_rfl
  exact ⟨l, hl, hmem c c.2, hlen⟩

/-! ## Lower bounds for inverter-free networks -/

/-- **Lower bound for guarded networks.** A network (fan-in `≤ Δ`, state below the cap `C`)
whose cell `o` computes transversal `k`-clique on the edge lines has
`s = |Edge| + n (5 + 4Δ + 2Δ(CΔ+1))` with `(k-1)^t ≤ s r^(r+1)` or `m^t ≤ 2 s (2r)^(r+1)`. -/
theorem net_clique_lower_bound {k m : ℕ} {Port : Type} [Fintype Port] [DecidableEq Port]
    (N : Net n Port (Edge k m)) (g : State Port) (hg : ∀ p, g p ≤ N.cap) (Δ : ℕ)
    (hΔ : ∀ c, (N.portsOf c).card ≤ Δ) (o : Fin n)
    (hcomp : ∀ x, netFn N g o x = cliqueFn k m x)
    (t r : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (htk : t ≤ k)
    (hr : 1 ≤ r) (htr : 2 * t ^ 2 ≤ r + 1) (hrm : 2 * r ≤ m ^ 2) :
    let s := Fintype.card (Edge k m) + n * cellCost Δ (N.cap * Δ)
    (k - 1) ^ t ≤ s * r ^ (r + 1) ∨ m ^ t ≤ 2 * (s * (r + r) ^ (r + 1)) := by
  have hc := net_circuit N g hg Δ (N.cap * Δ) hΔ (fun _ => min_le_right _ _) o
  have : netFn N g o = cliqueFn k m := funext hcomp
  rw [this] at hc
  exact clique_lower_bound k m t r _ hk hm htk hr htr hrm hc

/-- **Native fragment, superpolynomial.** A network of native cells (`NativeCells`: at most three
ports, `θ = 0`, or `θ = 1` with cap `1`), in a state below the cap, whose cell `o` computes
transversal `k`-clique with `m = (2t)^(8t)`, `k = m + 1`, has `n` cells with
`(2t)^(4t² - 2) ≤ 2 (N + 29 n)` and `N ^ (t / 13) ≤ 2 (N + 29 n)`, where `N ≤ (2t)^(48t)` is the
number of input lines. -/
theorem native_clique_superpoly (t : ℕ) (ht : 1 ≤ t) {Port : Type} [Fintype Port]
    [DecidableEq Port]
    (N : Net n Port (Edge ((2 * t) ^ (8 * t) + 1) ((2 * t) ^ (8 * t))))
    (hN : N.NativeCells) (g : State Port) (hg : ∀ p, g p ≤ N.cap) (o : Fin n)
    (hcomp : ∀ x, netFn N g o x = cliqueFn ((2 * t) ^ (8 * t) + 1) ((2 * t) ^ (8 * t)) x) :
    let Nv := Fintype.card (Edge ((2 * t) ^ (8 * t) + 1) ((2 * t) ^ (8 * t)))
    (2 * t) ^ (4 * t ^ 2 - 2) ≤ 2 * (Nv + 29 * n) ∧ Nv ≤ (2 * t) ^ (48 * t) ∧
      Nv ^ (t / 13) ≤ 2 * (Nv + 29 * n) := by
  have hc := net_circuit N g hg 3 1 (fun c => (hN c).1) (fun c => by
    rcases (hN c).2 with h | h
    · rw [h]; omega
    · rw [h.1]; omega) o
  have : netFn N g o = cliqueFn ((2 * t) ^ (8 * t) + 1) ((2 * t) ^ (8 * t)) := funext hcomp
  rw [this] at hc
  have h29 : n * cellCost 3 1 = 29 * n := by simp [cellCost]; ring
  rw [h29] at hc
  exact clique_superpoly t _ ht hc

end MonoCircuit

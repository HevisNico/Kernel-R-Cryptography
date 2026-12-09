import OrderHamilton
import LawCapped
import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # 2-port lessons, `3 ≤ t ≤ C`: Hamiltonian path through preload gadgets

`OrderHamilton.twoPort_lived_iff_hamPath` handles `t = 2`. For `t ≥ 3` the same target is not
enough: a vertex of degree 2 no longer blocks the peeling. The fix is to *preload* every vertex of
one side `A` of a bipartite graph with `t - 2` doses that are provably written before every
original edge at that vertex. Each preload dose is the root edge `{v, r}` of a private gadget `K`
(a multigraph on fresh ports, with root `r`):

* **stuck**  : while `v` keeps an original writer, no lesson of the gadget can be the last write;
* **release**: once only preload edges are left at `v`, the gadget peels completely.

`GadgetSpec t K` states these two properties as conditions on `K` alone (with `r = 0`):
every lesson has two ports, `r` has degree 2, every lesson `U` has
`t + |U| ≤ ∑_{p ∈ U} deg p + [r ∈ U]` (stuck), and `K` has a write order at threshold `t`
(release).

Main result
* `preload_lived_iff` : for `3 ≤ t ≤ C`, a gadget `K` with `GadgetSpec t K`, and a bipartite
  multigraph `E` with sides `A` and its complement, the target "`hamState s s'` on the graph
  vertices, plus `t - 2` on the side `A`, and full degree on every gadget port" is lived iff `E`
  has a Hamiltonian `s`–`s'` path.

Gadgets for every `t ≥ 3` are in `LawGadget.lean`.
-/

namespace LawPreload

open Finset D1

/-! ## Generic facts about write orders -/

section Generic

variable {α : Type*} [DecidableEq α]

theorem validOrder_append_list (t C : ℕ) :
    ∀ (A : Multiset (Finset α)) (l₁ l₂ : List (Finset α)),
      ValidOrder t C A (l₁ ++ l₂) ↔
        ValidOrder t C A l₁ ∧ ValidOrder t C (A + (l₁ : Multiset (Finset α))) l₂
  | A, [], l₂ => by simp [ValidOrder]
  | A, U :: l, l₂ => by
    have hA : A + ((U :: l : List (Finset α)) : Multiset (Finset α)) = (U ::ₘ A) + l := by
      rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    simp only [List.cons_append, ValidOrder, validOrder_append_list t C (U ::ₘ A) l l₂, hA,
      and_assoc]

/-- A write order only reads the counts of the ports it touches. -/
theorem validOrder_congr {t C : ℕ} :
    ∀ (l : List (Finset α)) (B B' : Multiset (Finset α)),
      (∀ T ∈ l, ∀ p ∈ T, cnt B p = cnt B' p) → ValidOrder t C B l → ValidOrder t C B' l
  | [], _, _, _, _ => trivial
  | T :: l, B, B', h, ⟨hT, hl⟩ => by
    have hTp : ∀ p ∈ T, cnt B p = cnt B' p := h T (List.mem_cons_self ..)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : load (cnt B') T = load (cnt B) T :=
        Finset.sum_congr rfl fun p hp => (hTp p hp).symm
      rw [this]; exact hT.1
    · obtain ⟨p, hp, hpC⟩ := hT.2
      exact ⟨p, hp, by rw [← hTp p hp]; exact hpC⟩
    · refine validOrder_congr l _ _ (fun U hU p hp => ?_) hl
      rw [cnt_cons, cnt_cons, h U (List.mem_cons_of_mem _ hU) p hp]

theorem validOrder_mono_cap {t C C' : ℕ} (hCC : C ≤ C') :
    ∀ (A : Multiset (Finset α)) (l : List (Finset α)), ValidOrder t C A l → ValidOrder t C' A l
  | _, [], _ => trivial
  | _, _ :: l, ⟨⟨h1, p, hp, h2⟩, hl⟩ =>
    ⟨⟨h1, p, hp, lt_of_lt_of_le h2 hCC⟩, validOrder_mono_cap hCC _ l hl⟩

/-- The degree of a writer, through the full counts. -/
theorem load_erase {S : Multiset (Finset α)} {T : Finset α} (hT : T ∈ S) :
    load (cnt (S.erase T)) T + T.card = load (cnt S) T := by
  unfold load
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  conv_rhs => rw [← Multiset.cons_erase hT]
  rw [cnt_cons, ite_eq_left hp]

theorem cnt_eq_zero_of {M : Multiset (Finset α)} {p : α} (h : ∀ T ∈ M, p ∉ T) : cnt M p = 0 := by
  unfold cnt
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  exact h

theorem cnt_finsetSum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (M : ι → Multiset (Finset α)) (p : α) : cnt (∑ i ∈ s, M i) p = ∑ i ∈ s, cnt (M i) p := by
  induction s using Finset.induction_on with
  | empty => simp [cnt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LawCapped.cnt_add, ih]

theorem cnt_singleton (T : Finset α) (p : α) :
    cnt ({T} : Multiset (Finset α)) p = if p ∈ T then 1 else 0 := by
  rw [← Multiset.cons_zero, cnt_cons, cnt_zero]; simp

theorem cnt_map_emb {β : Type*} [DecidableEq β] (e : β ↪ α) (A : Multiset (Finset β)) (b : β) :
    cnt (A.map (Finset.map e)) (e b) = cnt A b := by
  unfold cnt
  rw [Multiset.filter_map, Multiset.card_map]
  congr 2
  funext T
  simp [Function.comp]

theorem cnt_map_emb_out {β : Type*} [DecidableEq β] (e : β ↪ α) (A : Multiset (Finset β)) (p : α)
    (hp : ∀ b, e b ≠ p) : cnt (A.map (Finset.map e)) p = 0 := by
  refine cnt_eq_zero_of fun T hT hpT => ?_
  obtain ⟨U, -, rfl⟩ := Multiset.mem_map.1 hT
  obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hpT
  exact hp b rfl

/-- Write orders survive an injective renaming of the ports. -/
theorem validOrder_map {β : Type*} [DecidableEq β] {t C : ℕ} (e : β ↪ α) :
    ∀ (A : Multiset (Finset β)) (l : List (Finset β)), ValidOrder t C A l →
      ValidOrder t C (A.map (Finset.map e)) (l.map (Finset.map e))
  | _, [], _ => trivial
  | A, T :: l, ⟨⟨h1, p, hp, h2⟩, hl⟩ => by
    refine ⟨⟨?_, e p, Finset.mem_map_of_mem e hp, by rw [cnt_map_emb]; exact h2⟩, ?_⟩
    · unfold load
      rw [Finset.sum_map]
      simp only [cnt_map_emb]
      exact h1
    · have := validOrder_map e (T ::ₘ A) l hl
      rwa [Multiset.map_cons] at this

/-- A lesson through a port whose every lesson is a writer keeps all its copies. -/
theorem count_le_of_full {S c : Multiset (Finset α)} (hSc : S ≤ c) {w : α}
    (hw : cnt c w ≤ cnt S w) {T : Finset α} (hwT : w ∈ T) :
    Multiset.count T c ≤ Multiset.count T S := by
  have hle : S.filter (fun U => w ∈ U) ≤ c.filter (fun U => w ∈ U) :=
    Multiset.filter_le_filter _ hSc
  have heq := Multiset.eq_of_le_of_card_le hle hw
  have h1 := Multiset.count_filter_of_pos (p := fun U => w ∈ U) (s := c) hwT
  have h2 := Multiset.count_filter_of_pos (p := fun U => w ∈ U) (s := S) hwT
  rw [← h1, ← h2, heq]

end Generic

/-! ## The instance -/

variable {V : Type*} [DecidableEq V]

/-- Ports: graph vertices, and gadget ports `(vertex, copy, gadget port)`. -/
abbrev Port (V : Type*) := V ⊕ (V × ℕ × ℕ)

/-- The vertex a port belongs to. -/
def vtx : Port V → V
  | .inl v => v
  | .inr (v, _, _) => v

/-- Embedding of the graph vertices. -/
def eV : V ↪ Port V := Function.Embedding.inl

/-- Embedding of the ports of the `j`-th gadget at `v`. -/
def eG (v : V) (j : ℕ) : ℕ ↪ Port V :=
  ⟨fun b => Sum.inr (v, j, b), fun a b h => by simpa using h⟩

/-- An original edge. -/
def liftV (T : Finset V) : Finset (Port V) := T.map eV

/-- The root edge of the `j`-th gadget at `v`: its root `0` and `v`. -/
def rootEdge (v : V) (j : ℕ) : Finset (Port V) := {Sum.inl v, Sum.inr (v, j, 0)}

/-- The `j`-th gadget at `v`, with its root edge. -/
def copyM (K : Multiset (Finset ℕ)) (v : V) (j : ℕ) : Multiset (Finset (Port V)) :=
  rootEdge v j ::ₘ K.map (Finset.map (eG v j))

/-- `n` gadgets at every vertex of `A`. -/
def gadgets (K : Multiset (Finset ℕ)) (A : Finset V) (n : ℕ) : Multiset (Finset (Port V)) :=
  ∑ v ∈ A, ∑ j ∈ range n, copyM K v j

/-- The curriculum of the reduction. -/
def preCurr (E : Multiset (Finset V)) (K : Multiset (Finset ℕ)) (A : Finset V) (n : ℕ) :
    Multiset (Finset (Port V)) :=
  E.map liftV + gadgets K A n

/-- The target of the reduction. -/
def preTarget (K : Multiset (Finset ℕ)) (A : Finset V) (n : ℕ) (s s' : V) : Port V → ℕ
  | .inl v => hamState s s' v + if v ∈ A then n else 0
  | .inr (v, j, b) => if v ∈ A ∧ j < n then cnt K b + (if b = 0 then 1 else 0) else 0

/-- The gadget conditions (root `0`). -/
def GadgetSpec (t : ℕ) (K : Multiset (Finset ℕ)) : Prop :=
  (∀ U ∈ K, U.card = 2) ∧ cnt K 0 = 2 ∧
    (∀ U ∈ K, t + U.card ≤ load (cnt K) U + (if 0 ∈ U then 1 else 0)) ∧
    ∃ l : List (Finset ℕ), (l : Multiset (Finset ℕ)) = K ∧ ValidOrder t t 0 l

/-! ## Counting -/

theorem vtx_of_mem_copy {K : Multiset (Finset ℕ)} {v : V} {j : ℕ} {T : Finset (Port V)}
    (hT : T ∈ copyM K v j) {p : Port V} (hp : p ∈ T) : vtx p = v := by
  rcases Multiset.mem_cons.1 hT with rfl | hT
  · simp only [rootEdge, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> rfl
  · obtain ⟨U, -, rfl⟩ := Multiset.mem_map.1 hT
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hp
    rfl

theorem cnt_copy_inl (K : Multiset (Finset ℕ)) (v u : V) (j : ℕ) :
    cnt (copyM K v j) (Sum.inl u) = if u = v then 1 else 0 := by
  unfold copyM
  rw [cnt_cons, cnt_map_emb_out _ _ _ (fun b => by simp [eG])]
  by_cases h : u = v
  · subst h; simp [rootEdge]
  · simp [rootEdge, h]

theorem cnt_copy_inr (K : Multiset (Finset ℕ)) (v u : V) (j i b : ℕ) :
    cnt (copyM K v j) (Sum.inr (u, i, b)) =
      if u = v ∧ i = j then cnt K b + (if b = 0 then 1 else 0) else 0 := by
  unfold copyM
  rw [cnt_cons]
  have hroot : (Sum.inr (u, i, b) : Port V) ∈ rootEdge v j ↔ u = v ∧ i = j ∧ b = 0 := by
    simp [rootEdge]
  by_cases h : u = v ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h
    have : (Sum.inr (u, i, b) : Port V) = eG u i b := rfl
    rw [this, cnt_map_emb, ← this, ite_eq_left (And.intro rfl rfl)]
    by_cases hb : b = 0
    · subst hb; simp [rootEdge]
    · simp [rootEdge, hb]
  · rw [cnt_map_emb_out _ _ _ ?_, ite_eq_right h]
    · have : ¬ (u = v ∧ i = j ∧ b = 0) := fun h' => h ⟨h'.1, h'.2.1⟩
      simp [hroot, this]
    · intro b' h'
      change Sum.inr (v, j, b') = Sum.inr (u, i, b) at h'
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
      exact h ⟨h'.1.symm, h'.2.1.symm⟩

theorem cnt_gadgets_inl (K : Multiset (Finset ℕ)) (A : Finset V) (n : ℕ) (u : V) :
    cnt (gadgets K A n) (Sum.inl u) = if u ∈ A then n else 0 := by
  unfold gadgets
  rw [cnt_finsetSum]
  simp only [cnt_finsetSum, cnt_copy_inl]
  have : ∀ v ∈ A, (∑ _j ∈ range n, if u = v then 1 else 0) = if u = v then n else 0 := by
    intro v _; split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]

theorem cnt_gadgets_inr (K : Multiset (Finset ℕ)) (A : Finset V) (n : ℕ) (u : V) (i b : ℕ) :
    cnt (gadgets K A n) (Sum.inr (u, i, b)) =
      if u ∈ A ∧ i < n then cnt K b + (if b = 0 then 1 else 0) else 0 := by
  unfold gadgets
  rw [cnt_finsetSum]
  simp only [cnt_finsetSum, cnt_copy_inr]
  have : ∀ v ∈ A, (∑ j ∈ range n,
      if u = v ∧ i = j then cnt K b + (if b = 0 then 1 else 0) else 0) =
      if u = v then (if i < n then cnt K b + (if b = 0 then 1 else 0) else 0) else 0 := by
    intro v _
    by_cases h : u = v
    · simp only [h, true_and, ite_true]
      rw [Finset.sum_ite_eq]
      simp
    · simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  by_cases h1 : u ∈ A <;> by_cases h2 : i < n <;> simp [h1, h2]

theorem cnt_liftV_inl (E : Multiset (Finset V)) (u : V) :
    cnt (E.map liftV) (Sum.inl u) = cnt E u := cnt_map_emb eV E u

theorem cnt_liftV_inr (E : Multiset (Finset V)) (z : V × ℕ × ℕ) :
    cnt (E.map liftV) (Sum.inr z) = 0 :=
  cnt_map_emb_out eV E _ (fun b => by simp [eV])

theorem mem_gadgets {K : Multiset (Finset ℕ)} {A : Finset V} {n : ℕ} {T : Finset (Port V)} :
    T ∈ gadgets K A n ↔ ∃ v ∈ A, ∃ j < n, T ∈ copyM K v j := by
  unfold gadgets
  simp [Multiset.mem_sum]

theorem gadgets_mono (K : Multiset (Finset ℕ)) {A A' : Finset V} (h : A' ⊆ A) (n : ℕ) :
    gadgets K A' n ≤ gadgets K A n := by
  unfold gadgets
  rw [← Finset.sum_sdiff h]
  exact Multiset.le_add_left _ _

omit [DecidableEq V] in
theorem liftV_card (T : Finset V) : (liftV T).card = T.card := Finset.card_map _

omit [DecidableEq V] in
/-- Sub-families of lifted edges are lifts of sub-families. -/
theorem le_map_liftV {E : Multiset (Finset V)} {M : Multiset (Finset (Port V))}
    (h : M ≤ E.map liftV) : ∃ M₀ ≤ E, M = M₀.map liftV := by
  let un : Finset (Port V) → Finset V := fun U => U.preimage Sum.inl Sum.inl_injective.injOn
  have hun : ∀ T : Finset V, un (liftV T) = T := by
    intro T; ext y; simp [un, liftV, eV]
  refine ⟨M.map un, ?_, ?_⟩
  · have := Multiset.map_le_map (f := un) h
    rwa [Multiset.map_map, show un ∘ liftV = id from funext hun, Multiset.map_id] at this
  · rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id M]
    refine Multiset.map_congr rfl fun U hU => ?_
    obtain ⟨T, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le h hU)
    simp [Function.comp, hun]

/-! ## The gadgets have a write order -/

/-- One gadget and its root edge are written from any state with at most `t - 3` doses at `v`
and nothing on its private ports. -/
theorem validOrder_copy {t C : ℕ} (htC : t ≤ C) {K : Multiset (Finset ℕ)} (hK : GadgetSpec t K)
    (v : V) (j : ℕ) (B : Multiset (Finset (Port V))) (hB : cnt B (Sum.inl v) + 3 ≤ t)
    (hBz : ∀ b, cnt B (Sum.inr (v, j, b)) = 0) :
    ∃ l : List (Finset (Port V)), (l : Multiset (Finset (Port V))) = copyM K v j ∧
      ValidOrder t C B l := by
  obtain ⟨-, hr, -, lK, hlK, hvK⟩ := hK
  refine ⟨lK.map (Finset.map (eG v j)) ++ [rootEdge v j], ?_, ?_⟩
  · rw [← Multiset.coe_add, ← Multiset.map_coe, hlK, Multiset.coe_singleton, copyM,
      Multiset.add_comm, Multiset.singleton_add]
  · rw [validOrder_append]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := validOrder_map (eG v j) 0 lK (validOrder_mono_cap htC 0 lK hvK)
      rw [Multiset.map_zero] at h1
      refine validOrder_congr _ 0 B (fun T hT p hp => ?_) h1
      obtain ⟨U, -, rfl⟩ := List.mem_map.1 hT
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hp
      rw [cnt_zero]; exact (hBz b).symm
    · have hsum : cnt (B + ((lK.map (Finset.map (eG v j)) : List _) : Multiset _)) (Sum.inl v) +
          cnt (B + ((lK.map (Finset.map (eG v j)) : List _) : Multiset _)) (Sum.inr (v, j, 0)) =
          cnt B (Sum.inl v) + 2 := by
        rw [← Multiset.map_coe, hlK, LawCapped.cnt_add, LawCapped.cnt_add, hBz,
          cnt_map_emb_out _ _ _ (fun b => by simp [eG])]
        have : (Sum.inr (v, j, 0) : Port V) = eG v j 0 := rfl
        rw [this, cnt_map_emb, hr]
      unfold load rootEdge
      rw [Finset.sum_pair (by simp)]
      omega
    · refine ⟨Sum.inl v, by simp [rootEdge], ?_⟩
      rw [← Multiset.map_coe, hlK, LawCapped.cnt_add,
        cnt_map_emb_out _ _ _ (fun b => by simp [eG])]
      omega

/-- The `n` gadgets at one vertex have a write order from any state empty on their ports. -/
theorem validOrder_block {t C : ℕ} (htC : t ≤ C) {K : Multiset (Finset ℕ)} (hK : GadgetSpec t K)
    (v : V) : ∀ n, n + 2 ≤ t →
      ∃ l : List (Finset (Port V)), (l : Multiset (Finset (Port V))) = ∑ j ∈ range n, copyM K v j ∧
        ValidOrder t C 0 l
  | 0, _ => ⟨[], by simp, trivial⟩
  | n + 1, hn => by
    obtain ⟨l, hl, hvl⟩ := validOrder_block htC hK v n (by omega)
    have hcl : cnt (l : Multiset (Finset (Port V))) (Sum.inl v) = n := by
      rw [hl, cnt_finsetSum]; simp [cnt_copy_inl]
    have hcz : ∀ b, cnt (l : Multiset (Finset (Port V))) (Sum.inr (v, n, b)) = 0 := by
      intro b
      rw [hl, cnt_finsetSum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [cnt_copy_inr, ite_eq_right]
      rintro ⟨-, rfl⟩; simp at hj
    obtain ⟨l', hl', hvl'⟩ := validOrder_copy htC hK v n (l : Multiset (Finset (Port V)))
      (by omega) hcz
    refine ⟨l ++ l', ?_, ?_⟩
    · rw [← Multiset.coe_add, hl, hl', Finset.sum_range_succ]
    · rw [validOrder_append_list, Multiset.zero_add]
      exact ⟨hvl, hvl'⟩

/-- All gadgets have a write order from the empty state. -/
theorem validOrder_gadgets {t C : ℕ} (htC : t ≤ C) {K : Multiset (Finset ℕ)}
    (hK : GadgetSpec t K) (n : ℕ) (hn : n + 2 ≤ t) (A : Finset V) :
    ∃ l : List (Finset (Port V)), (l : Multiset (Finset (Port V))) = gadgets K A n ∧
      ValidOrder t C 0 l := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[], by simp [gadgets], trivial⟩
  | insert a A ha ih =>
    obtain ⟨l, hl, hvl⟩ := ih
    obtain ⟨la, hla, hvla⟩ := validOrder_block htC hK a n hn
    refine ⟨la ++ l, ?_, ?_⟩
    · rw [← Multiset.coe_add, hla, hl, gadgets, gadgets, Finset.sum_insert ha]
    · rw [validOrder_append_list, Multiset.zero_add]
      refine ⟨hvla, validOrder_congr l 0 _ (fun T hT p hp => ?_) hvl⟩
      have hTg : T ∈ gadgets K A n := by rw [← hl]; exact Multiset.mem_coe.2 hT
      obtain ⟨v, hv, j, -, hTc⟩ := mem_gadgets.1 hTg
      have hpv := vtx_of_mem_copy hTc hp
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      rw [cnt_zero, hla, cnt_finsetSum]
      symm
      refine Finset.sum_eq_zero fun i _ => cnt_eq_zero_of fun U hU hpU => hva ?_
      rw [← hpv, vtx_of_mem_copy hU hpU]

/-! ## The path is written after the gadgets -/

/-- Living a bipartite path in order after the preload is a write order. -/
theorem validOrder_pathPre {t C : ℕ} (htC : t ≤ C) (A : Finset V) (n : ℕ) (hn : n + 2 = t) :
    ∀ (Q : List V) (a : V) (B : Multiset (Finset (Port V))), (a :: Q).Nodup →
      (∀ T ∈ pathEdges (a :: Q), (T ∩ A).card = 1) →
      (∀ v ∈ Q, cnt B (Sum.inl v) = if v ∈ A then n else 0) →
      cnt B (Sum.inl a) ≤ (if a ∈ A then n else 0) + 1 →
      ValidOrder t C B ((pathEdges (a :: Q)).map liftV)
  | [], _, _, _, _, _, _ => trivial
  | b :: R, a, B, h, hbip, h0, ha => by
    have hab : a ≠ b := fun e => (List.nodup_cons.1 h).1 (e ▸ List.mem_cons_self ..)
    have hb0 := h0 b (List.mem_cons_self ..)
    have hcard : ({a, b} ∩ A).card = 1 := hbip {a, b} (by simp [pathEdges])
    have hone : (if a ∈ A then n else 0) + (if b ∈ A then n else 0) = n := by
      by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A
      · have : ({a, b} ∩ A) = {a, b} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · rintro (rfl | rfl) <;> simp_all
        rw [this, Finset.card_pair hab] at hcard; omega
      · simp [haA, hbA]
      · simp [haA, hbA]
      · have : ({a, b} ∩ A) = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        rw [this] at hcard; simp at hcard
    rw [pathEdges, List.map_cons]
    refine ⟨⟨?_, Sum.inl b, by simp [liftV, eV], ?_⟩, ?_⟩
    · unfold load liftV
      rw [Finset.sum_map, Finset.sum_pair hab]
      simp only [eV, Function.Embedding.inl_apply]
      omega
    · rw [hb0]; split_ifs <;> omega
    · refine validOrder_pathPre htC A n hn R b _ (List.nodup_cons.1 h).2
        (fun T hT => hbip T (by rw [pathEdges]; exact List.mem_cons_of_mem _ hT))
        (fun v hv => ?_) ?_
      · have hva : v ≠ a := fun e => (List.nodup_cons.1 h).1 (e ▸ List.mem_cons_of_mem _ hv)
        have hvb : v ≠ b := fun e => (List.nodup_cons.1 (List.nodup_cons.1 h).2).1 (e ▸ hv)
        rw [cnt_cons, h0 v (List.mem_cons_of_mem _ hv)]
        simp [liftV, eV, hva, hvb]
      · rw [cnt_cons, hb0]; simp [liftV, eV]

/-! ## Main theorem -/

/-- **Preload reduction.** For `3 ≤ t ≤ C`, a gadget `K` meeting `GadgetSpec t K`, and a
bipartite multigraph `E` on `V` (every edge has two ports, exactly one in `A`), the target
`preTarget` is lived iff `E` has a Hamiltonian `s`–`s'` path. -/
theorem preload_lived_iff [Fintype V] {t C : ℕ} (ht : 3 ≤ t) (htC : t ≤ C)
    {K : Multiset (Finset ℕ)} (hK : GadgetSpec t K) {E : Multiset (Finset V)} {A : Finset V}
    (hE : ∀ T ∈ E, T.card = 2 ∧ (T ∩ A).card = 1) {s s' : V} (hss : s ≠ s') :
    (∃ S, Lived t C (preCurr E K A (t - 2)) (preTarget K A (t - 2) s s') S) ↔
      ∃ P, HamPath E s s' P := by
  set n := t - 2 with hn
  have hn2 : n + 2 = t := by omega
  obtain ⟨hK2, hKr, hKstuck, hKrel⟩ := hK
  constructor
  · rintro ⟨S, hL⟩
    obtain ⟨hSc, -, hg, -, hD⟩ := (lived_iff htC _ _ S).1 hL
    -- every gadget lesson is a writer
    have hGS : gadgets K A n ≤ S := by
      rw [Multiset.le_iff_count]
      intro U
      by_cases hU : U ∈ gadgets K A n
      · obtain ⟨v, hv, j, hj, hUc⟩ := mem_gadgets.1 hU
        obtain ⟨b, hb⟩ : ∃ b, Sum.inr (v, j, b) ∈ U := by
          rcases Multiset.mem_cons.1 hUc with rfl | hU'
          · exact ⟨0, by simp [rootEdge]⟩
          · obtain ⟨U₀, hU₀, rfl⟩ := Multiset.mem_map.1 hU'
            obtain ⟨b, hb⟩ := Finset.card_pos.1 (by rw [hK2 U₀ hU₀]; omega)
            exact ⟨b, Finset.mem_map_of_mem (eG v j) hb⟩
        have hfull : cnt (preCurr E K A n) (Sum.inr (v, j, b)) ≤ cnt S (Sum.inr (v, j, b)) := by
          rw [← hg, preCurr, LawCapped.cnt_add, cnt_liftV_inr, cnt_gadgets_inr]
          simp [preTarget, hv, hj]
        calc Multiset.count U (gadgets K A n)
            ≤ Multiset.count U (preCurr E K A n) :=
              Multiset.count_le_of_le U (Multiset.le_add_left _ _)
          _ ≤ Multiset.count U S := count_le_of_full hSc hfull hb
      · rw [Multiset.count_eq_zero.2 hU]; exact Nat.zero_le _
    -- the other writers are original edges
    have hM : S - gadgets K A n ≤ E.map liftV := by
      have := tsub_le_tsub_right hSc (gadgets K A n)
      rwa [preCurr, add_tsub_cancel_right] at this
    obtain ⟨M₀, hM₀E, hM₀⟩ := le_map_liftV hM
    have hS : S = gadgets K A n + M₀.map liftV := by
      rw [← hM₀, add_tsub_cancel_of_le hGS]
    have hdeg : ∀ v, cnt M₀ v = hamState s s' v := by
      intro v
      have := congrFun hg (Sum.inl v)
      rw [hS, LawCapped.cnt_add, cnt_gadgets_inl, cnt_liftV_inl] at this
      simp only [preTarget] at this
      omega
    -- the original writers form a forest
    have hD2 : Degenerate 2 M₀ := by
      intro M' hM' h0
      by_contra hcon
      simp only [not_exists, not_and, not_lt] at hcon
      set A₁ := A.filter (fun v => 0 < cnt M' v) with hA₁
      set S' := M'.map liftV + gadgets K A₁ n with hS'
      have hS'S : S' ≤ S := by
        rw [hS, hS', add_comm]
        exact add_le_add (gadgets_mono K (Finset.filter_subset _ _) n) (Multiset.map_le_map hM')
      have hS'0 : S' ≠ 0 := by
        intro h; rw [hS'] at h
        have := (add_eq_zero.1 h).1
        exact h0 (Multiset.map_eq_zero.1 this)
      obtain ⟨T', hT', hlow⟩ := hD S' hS'S hS'0
      have hlow' := load_erase hT'
      rcases Multiset.mem_add.1 hT' with hT | hT
      · obtain ⟨T, hTM, rfl⟩ := Multiset.mem_map.1 hT
        have hTE : T ∈ E := Multiset.mem_of_le (hM'.trans hM₀E) hTM
        obtain ⟨hT2, hTA⟩ := hE T hTE
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [hTA]; omega)
        have hxA₁ : x ∈ A₁ := by
          rw [hA₁, Finset.mem_filter]
          refine ⟨(Finset.mem_inter.1 hx).2, ?_⟩
          unfold cnt
          exact Multiset.card_pos_iff_exists_mem.2 ⟨T, Multiset.mem_filter.2
            ⟨hTM, (Finset.mem_inter.1 hx).1⟩⟩
        have hc := hcon T hTM
        have hl1 := load_erase hTM
        have hload : load (cnt S') (liftV T) ≥ load (cnt M') T + n := by
          unfold load liftV
          rw [Finset.sum_map]
          simp only [hS', eV, Function.Embedding.inl_apply, LawCapped.cnt_add, cnt_liftV_inl,
            cnt_gadgets_inl, Finset.sum_add_distrib]
          have : n ≤ ∑ p ∈ T, if p ∈ A₁ then n else 0 :=
            le_trans (by simp [hxA₁] : n ≤ if x ∈ A₁ then n else 0)
              (Finset.single_le_sum (f := fun p => if p ∈ A₁ then n else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_inter.1 hx).1)
          unfold load at *
          omega
        rw [liftV_card, hT2] at hlow'
        rw [hT2] at hl1
        omega
      · obtain ⟨v, hv, j, hj, hTc⟩ := mem_gadgets.1 hT
        have hvA : v ∈ A := (Finset.mem_filter.1 hv).1
        have hvM : 0 < cnt M' v := (Finset.mem_filter.1 hv).2
        rcases Multiset.mem_cons.1 hTc with rfl | hT''
        · have hcard : (rootEdge v j).card = 2 := Finset.card_pair (by simp)
          have : load (cnt S') (rootEdge v j) = cnt M' v + n + (cnt K 0 + 1) := by
            unfold load rootEdge
            rw [Finset.sum_pair (by simp)]
            simp only [hS', LawCapped.cnt_add, cnt_liftV_inl, cnt_liftV_inr, cnt_gadgets_inl,
              cnt_gadgets_inr, hv, hj, and_self, ite_true]
            omega
          rw [hcard, this, hKr] at hlow'
          omega
        · obtain ⟨U, hU, rfl⟩ := Multiset.mem_map.1 hT''
          have hst := hKstuck U hU
          have : load (cnt S') (U.map (eG v j)) = load (cnt K) U + (if 0 ∈ U then 1 else 0) := by
            unfold load
            rw [Finset.sum_map]
            simp only [show ∀ b, eG v j b = Sum.inr (v, j, b) from fun _ => rfl, hS',
              LawCapped.cnt_add, cnt_liftV_inr, cnt_gadgets_inr, hv, hj, and_self, ite_true,
              zero_add]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          rw [Finset.card_map, this] at hlow'
          omega
    obtain ⟨P, hnd, hmem, hh, hl, he⟩ :=
      path_of_degrees _ Finset.univ s s' M₀ rfl (Finset.mem_univ _) (Finset.mem_univ _) hss
        (fun T hT => (hE T (Multiset.mem_of_le hM₀E hT)).1)
        (fun v => by rw [hdeg v]; simp [hamState]) hD2
    exact ⟨P, hnd, fun v => (hmem v).2 (Finset.mem_univ v), hh, hl,
      fun T hT => Multiset.mem_of_le hM₀E (he T hT)⟩
  · rintro ⟨P, hPnd, hall, hh, hl, he⟩
    obtain ⟨Q, rfl⟩ : ∃ Q, P = s :: Q := by
      cases P with
      | nil => simp at hh
      | cons x Q => simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨Q, hh ▸ rfl⟩
    have hpath : (pathEdges (s :: Q) : Multiset (Finset V)) ≤ E := by
      rw [Multiset.le_iff_subset (Multiset.coe_nodup.2 (pathEdges_nodup hPnd))]
      intro T hT; exact he T (Multiset.mem_coe.1 hT)
    have hpdeg : ∀ v, cnt (pathEdges (s :: Q) : Multiset (Finset V)) v = hamState s s' v := by
      intro v
      have h := cnt_pathEdges hPnd (List.cons_ne_nil s Q) v
      rw [hh, hl] at h
      simp only [Option.some.injEq, hall v, ite_true] at h
      unfold hamState
      by_cases hvs : v = s
      · subst hvs; simp [Ne.symm hss] at h ⊢; omega
      · by_cases hvt : v = s'
        · subst hvt; simp [hvs, Ne.symm hvs] at h ⊢; omega
        · simp [hvs, hvt, Ne.symm hvs, Ne.symm hvt] at h ⊢; omega
    obtain ⟨lg, hlg, hvg⟩ := validOrder_gadgets htC ⟨hK2, hKr, hKstuck, hKrel⟩ n (by omega) A
    set Sp := ((pathEdges (s :: Q) : Multiset (Finset V))).map liftV with hSp
    refine ⟨gadgets K A n + Sp, (lived_iff htC _ _ _).2 ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [preCurr, add_comm (E.map liftV)]
      exact add_le_add le_rfl (Multiset.map_le_map hpath)
    · intro T hT
      rcases Multiset.mem_add.1 hT with hT | hT
      · obtain ⟨v, -, j, -, hTc⟩ := mem_gadgets.1 hT
        rcases Multiset.mem_cons.1 hTc with rfl | hT'
        · exact ⟨Sum.inl v, by simp [rootEdge]⟩
        · obtain ⟨U, hU, rfl⟩ := Multiset.mem_map.1 hT'
          exact Finset.card_pos.1 (by rw [Finset.card_map, hK2 U hU]; omega)
      · obtain ⟨T₀, hT₀, rfl⟩ := Multiset.mem_map.1 hT
        exact Finset.card_pos.1 (by
          rw [liftV_card, (hE T₀ (Multiset.mem_of_le hpath hT₀)).1]; omega)
    · funext p
      rcases p with v | ⟨v, j, b⟩
      · rw [LawCapped.cnt_add, cnt_gadgets_inl, hSp, cnt_liftV_inl, hpdeg]
        simp only [preTarget]; omega
      · rw [LawCapped.cnt_add, cnt_gadgets_inr, hSp, cnt_liftV_inr, add_zero]
        rfl
    · intro T hT hP
      have hT' : T ∈ E.map liftV := by
        have : preCurr E K A n - (gadgets K A n + Sp) = E.map liftV - Sp := by
          rw [preCurr, add_comm (E.map liftV), add_tsub_add_eq_tsub_left]
        rw [this] at hT
        exact Multiset.mem_of_le (Multiset.sub_le_self _ _) hT
      obtain ⟨T₀, hT₀, rfl⟩ := Multiset.mem_map.1 hT'
      obtain ⟨hT2, hTA⟩ := hE T₀ hT₀
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [hTA]; omega)
      have h1 := hP.1
      unfold load liftV at h1
      rw [Finset.sum_map] at h1
      simp only [eV, Function.Embedding.inl_apply, preTarget, Finset.sum_add_distrib] at h1
      have hham : T₀.card ≤ ∑ p ∈ T₀, hamState s s' p := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun p _ => by unfold hamState; split_ifs <;> omega
      have hA : n ≤ ∑ p ∈ T₀, if p ∈ A then n else 0 :=
        le_trans (by simp [(Finset.mem_inter.1 hx).2])
          (Finset.single_le_sum (f := fun p => if p ∈ A then n else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_inter.1 hx).1)
      omega
    · have hvp := validOrder_pathPre htC A n hn2 Q s (lg : Multiset (Finset (Port V))) hPnd
        (fun T hT => (hE T (he T hT)).2)
        (fun v _ => by rw [hlg, cnt_gadgets_inl]) (by rw [hlg, cnt_gadgets_inl]; omega)
      have hv : ValidOrder t C 0 (lg ++ (pathEdges (s :: Q)).map liftV) := by
        rw [validOrder_append_list, Multiset.zero_add]; exact ⟨hvg, hvp⟩
      intro S' hS' h0
      refine validOrder_degenerate hv S' ?_ (fun h => h0 (Multiset.le_zero.1 h))
      rw [Multiset.zero_add, ← Multiset.coe_add, hlg, ← Multiset.map_coe]
      exact hS'

end LawPreload

import TwoWorlds

/-! # Tables are cheap: `r` labelled inputs have a circuit of size `6 r - 5`

A finite table of labelled inputs is the most direct certificate that a Boolean function is hard:
a table `T` with labels `ℓ` defeats size `s` if every circuit of size `s` errs on some row. This
file shows that such a certificate must be long. Any `r` distinct inputs, labelled arbitrarily,
are labelled correctly by a decision tree with `r` leaves, and the decision tree compiles into a
straight-line program of `6 r - 5` entries. Hence a table that defeats size `s` has more than
`s / 6` rows, whatever the host, the encoding or the labels.

Setting. Inputs are Boolean vectors `x : X → Bool` over an index type `X` (finite or not). The
circuit model is that of `ImageBridge.lean` and `UniqueBit.lean`: `CircuitSizeLE f s` says that
`f` is an entry of a straight-line program over variables, constants, AND, OR and NOT
(`MonoCircuit.NSeq`, `SpineProof.lean`) with at most `s` entries; a variable and a constant cost
one entry each. `mux k f₁ f₀` is the multiplexer `x ↦ (x k ∧ f₁ x) ∨ (¬ x k ∧ f₀ x)`, that is
`if x k then f₁ x else f₀ x`. A table is a `Finset` `T` of inputs with a labelling
`ℓ : (X → Bool) → Bool` (only its values on `T` matter); `Defeats T ℓ s` says that every `f` with
`CircuitSizeLE f s` has `f x ≠ ℓ x` for some `x ∈ T`. In the application `X = {i // i ≠ j} × G`
and the rows are the one-hot encodings `visHot u` of visible tuples (`TwoWorlds.lean`).

Main results
1. Gates. `circuitSizeLE_const`, `circuitSizeLE_var` : a constant and a projection have size `1`;
   `circuitSizeLE_and`, `circuitSizeLE_or` : the two programs side by side
   (`SpineProof.nseq_append`) and one gate, size `s + t + 1` (as `UniqueBit.circuitSizeLE_or`);
   **`circuitSizeLE_mux`** : the multiplexer of programs of sizes `s` and `t` has size
   `s + t + 5` (one variable, one NOT, two AND, one OR, the variable shared by both branches);
   `mux_apply` : it is `if x k then f₁ x else f₀ x`.
2. **`exists_label_circuit`** (decision-tree labelling): for every `T` and every `ℓ` there is `f`
   with `CircuitSizeLE f (6 (|T| - 1) + 1)` and `f x = ℓ x` for every `x ∈ T`. Strong induction
   on `T`: if `T` has at most one element, a constant; otherwise two distinct rows differ at a
   coordinate `k`, `T` splits by the value of `x k` into two nonempty parts `T₁`, `T₀`, and
   `mux k f₁ f₀` costs `(6 |T₁| - 5) + (6 |T₀| - 5) + 5 = 6 |T| - 5`.
   `exists_label_circuit_card` : size `6 |T|` for `T` nonempty (the constant `c = 6`).
3. The table bound. **`Defeats.le`** : if `T` defeats size `s`, then `s ≤ 6 (|T| - 1)`;
   `Defeats.nonempty` (for `s ≥ 1`), **`Defeats.lt`** : `s < 6 |T|` for `s ≥ 1`;
   **`Defeats.div_lt`** : `s / 6 < |T|`; `not_defeats` : a table of `r` rows never defeats size
   `6 r - 5`; `defeats_zero` : every table defeats size `0` (no program has zero entries), so the
   bound `s ≤ 6 (|T| - 1)` is attained by the empty table.
4. Encoded tables. `exists_encoded_circuit` : the same for rows given by any injective encoding
   `enc : α ↪ (X → Bool)` and labels `L : α → Bool` of the codes.
5. One-hot rows of a host. `visHot_injective`, `visHotEmb`. For a group `G` with decidable
   equality, a host `W`, a root `j` and a bit `b : G → Bool`, let `U` be a finite set of visible
   tuples with unique honest completions (`U ⊆ Π` in the notation of `UniqueBit.lean`).
   **`exists_bit_table_circuit`** : some `F` of size `6 (|U| - 1) + 1` gives `F (visHot u) = b g`
   for every `u ∈ U` and every honest completion `g` of `u`. `BitDefeats W j b U s` : every `F`
   of size `s` errs on some row `(u, g)` of `U`; **`BitDefeats.le`**, `BitDefeats.lt`,
   **`BitDefeats.div_lt`** : such a table has more than `s / 6` rows; `BitDefeats.div_lt_a5` :
   the case `G = A₅`.

Remarks
- **Whatever the host.** The bound uses nothing but the distinctness of the rows: no property of
  the host, the encoding or the labels enters. In particular a certificate of a bit lower bound
  for a host family in the form of `UniqueBit.BitLowerBoundHost` at degree `e`, given as a table
  of honest rows of the member `i`, must have more than `(n i + m i + 2)^e / 6` rows.
- **Constant.** The multiplexer costs `5` entries (`x k`, `¬ x k`, two AND, one OR), so the
  recursion `S(r₀ + r₁) = S(r₀) + S(r₁) + 5`, `S(1) = 1`, gives `S(r) = 6 r - 5`. The variable
  `x k` is shared by the two branches; without sharing the cost would be `6` and `c = 7`.
- The bound is about the number of rows, not their length: the rows may have any number of
  coordinates, and the decision tree reads at most `r - 1` of them (not formalised).

Status. Everything here is proved, from `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace TableBound

open Finset HostMap SpineProof TwoWorlds

/-! ## Part A. Gates -/

section Gates

variable {X : Type}

/-- A constant is a program of one entry. -/
theorem circuitSizeLE_const (c : Bool) : CircuitSizeLE (fun _ : X → Bool => c) 1 :=
  ⟨_, 0, MonoCircuit.NSeq.nil.const c, List.mem_singleton_self _, le_rfl⟩

/-- A projection (one variable) is a program of one entry. -/
theorem circuitSizeLE_var (k : X) : CircuitSizeLE (fun x : X → Bool => x k) 1 :=
  ⟨_, 0, MonoCircuit.NSeq.nil.var k, List.mem_singleton_self _, le_rfl⟩

/-- **Binary AND.** The two programs side by side (`nseq_append`) and one AND gate. -/
theorem circuitSizeLE_and {f g : (X → Bool) → Bool} {s t : ℕ} (hf : CircuitSizeLE f s)
    (hg : CircuitSizeLE g t) : CircuitSizeLE (fun x => f x && g x) (s + t + 1) := by
  obtain ⟨l₁, k₁, h₁, hf₁, hl₁⟩ := hf
  obtain ⟨l₂, k₂, h₂, hg₂, hl₂⟩ := hg
  refine ⟨_, _, (nseq_append h₁ h₂).and (List.mem_append_left _ hf₁)
    (List.mem_append_right _ hg₂), List.mem_cons_self, ?_⟩
  simp only [List.length_cons, List.length_append]
  omega

/-- **Binary OR.** The two programs side by side (`nseq_append`) and one OR gate. -/
theorem circuitSizeLE_or {f g : (X → Bool) → Bool} {s t : ℕ} (hf : CircuitSizeLE f s)
    (hg : CircuitSizeLE g t) : CircuitSizeLE (fun x => f x || g x) (s + t + 1) := by
  obtain ⟨l₁, k₁, h₁, hf₁, hl₁⟩ := hf
  obtain ⟨l₂, k₂, h₂, hg₂, hl₂⟩ := hg
  refine ⟨_, _, (nseq_append h₁ h₂).or (List.mem_append_left _ hf₁)
    (List.mem_append_right _ hg₂), List.mem_cons_self, ?_⟩
  simp only [List.length_cons, List.length_append]
  omega

/-- The multiplexer on the coordinate `k`: `f₁` where `x k` holds, `f₀` elsewhere. -/
def mux (k : X) (f₁ f₀ : (X → Bool) → Bool) : (X → Bool) → Bool :=
  fun x => (x k && f₁ x) || (!x k && f₀ x)

theorem mux_apply (k : X) (f₁ f₀ : (X → Bool) → Bool) (x : X → Bool) :
    mux k f₁ f₀ x = if x k = true then f₁ x else f₀ x := by
  cases h : x k <;> simp [mux, h]

/-- **The multiplexer costs five entries.** The programs of `f₁` and `f₀` side by side, then
`x k`, `¬ x k`, `x k ∧ f₁`, `¬ x k ∧ f₀` and their OR; the variable `x k` serves both
branches. -/
theorem circuitSizeLE_mux (k : X) {f₁ f₀ : (X → Bool) → Bool} {s t : ℕ}
    (hf₁ : CircuitSizeLE f₁ s) (hf₀ : CircuitSizeLE f₀ t) :
    CircuitSizeLE (mux k f₁ f₀) (s + t + 5) := by
  obtain ⟨l₁, k₁, h₁, hm₁, hl₁⟩ := hf₁
  obtain ⟨l₀, k₀, h₀, hm₀, hl₀⟩ := hf₀
  have hv := (nseq_append h₁ h₀).var k
  have hn := hv.neg List.mem_cons_self
  have ha₁ := hn.and (f := fun x => x k) (g := f₁) (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm₁)))
  have ha₀ := ha₁.and (f := fun x => !x k) (g := f₀)
    (List.mem_cons_of_mem _ List.mem_cons_self) (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm₀))))
  refine ⟨_, _, ha₀.or (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self,
    List.mem_cons_self, ?_⟩
  simp only [List.length_cons, List.length_append]
  omega

end Gates

/-! ## Part B. Decision-tree labelling -/

section Label

variable {X : Type}

/-- **Decision-tree labelling.** Any table `T` of inputs, with any labels `ℓ`, is labelled
correctly by a circuit of size `6 (|T| - 1) + 1`. Strong induction on `T`: a table with at most
one row takes a constant; otherwise two distinct rows differ at some coordinate `k`, the rows
with `x k` and those without form two smaller nonempty tables, and `mux k f₁ f₀` combines their
circuits at the cost of five entries. -/
theorem exists_label_circuit (T : Finset (X → Bool)) (ℓ : (X → Bool) → Bool) :
    ∃ f, CircuitSizeLE f (6 * (T.card - 1) + 1) ∧ ∀ x ∈ T, f x = ℓ x := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases h : ∃ a ∈ T, ∃ b ∈ T, a ≠ b
    · obtain ⟨a, ha, b, hb, hab⟩ := h
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hab
      have hex : (∃ y ∈ T, y k = true) ∧ ∃ y ∈ T, ¬ y k = true := by
        cases ha' : a k <;> cases hb' : b k <;> rw [ha', hb'] at hk
        · exact absurd rfl hk
        · exact ⟨⟨b, hb, hb'⟩, a, ha, by simp [ha']⟩
        · exact ⟨⟨a, ha, ha'⟩, b, hb, by simp [hb']⟩
        · exact absurd rfl hk
      obtain ⟨⟨y₁, hy₁, hy₁k⟩, y₀, hy₀, hy₀k⟩ := hex
      have hs₁ : T.filter (fun x => x k = true) ⊂ T := filter_ssubset.2 ⟨y₀, hy₀, hy₀k⟩
      have hs₀ : T.filter (fun x => ¬ x k = true) ⊂ T :=
        filter_ssubset.2 ⟨y₁, hy₁, not_not.2 hy₁k⟩
      have hp₁ : 0 < (T.filter fun x => x k = true).card :=
        card_pos.2 ⟨y₁, mem_filter.2 ⟨hy₁, hy₁k⟩⟩
      have hp₀ : 0 < (T.filter fun x => ¬ x k = true).card :=
        card_pos.2 ⟨y₀, mem_filter.2 ⟨hy₀, hy₀k⟩⟩
      have hc := card_filter_add_card_filter_not (s := T) fun x => x k = true
      obtain ⟨f₁, hf₁, he₁⟩ := ih _ hs₁
      obtain ⟨f₀, hf₀, he₀⟩ := ih _ hs₀
      refine ⟨mux k f₁ f₀, (circuitSizeLE_mux k hf₁ hf₀).mono (by omega), fun x hx => ?_⟩
      by_cases hxk : x k = true
      · simp only [mux_apply, hxk, ↓reduceIte, he₁ x (mem_filter.2 ⟨hx, hxk⟩)]
      · simp only [mux_apply, hxk, Bool.false_eq_true, ↓reduceIte, he₀ x (mem_filter.2 ⟨hx, hxk⟩)]
    · simp only [not_exists, not_and, not_not] at h
      rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨_, (circuitSizeLE_const false).mono (by omega), by simp⟩
      · refine ⟨_, (circuitSizeLE_const (ℓ a)).mono (by omega), fun x hx => ?_⟩
        rw [h x hx a ha]

/-- **Decision-tree labelling, size `6 r`.** A nonempty table of `r` rows is labelled correctly
by a circuit of size `6 r`. -/
theorem exists_label_circuit_card {T : Finset (X → Bool)} (hT : T.Nonempty)
    (ℓ : (X → Bool) → Bool) : ∃ f, CircuitSizeLE f (6 * T.card) ∧ ∀ x ∈ T, f x = ℓ x := by
  obtain ⟨f, hf, he⟩ := exists_label_circuit T ℓ
  have := hT.card_pos
  exact ⟨f, hf.mono (by omega), he⟩

end Label

/-! ## Part C. The table bound -/

section Defeat

variable {X : Type}

/-- **A table defeats size `s`** if every circuit of size `s` errs on one of its rows. -/
def Defeats (T : Finset (X → Bool)) (ℓ : (X → Bool) → Bool) (s : ℕ) : Prop :=
  ∀ f, CircuitSizeLE f s → ∃ x ∈ T, f x ≠ ℓ x

variable {T : Finset (X → Bool)} {ℓ : (X → Bool) → Bool} {s : ℕ}

/-- **The table bound.** A table that defeats size `s` has `s ≤ 6 (|T| - 1)`: otherwise the
decision-tree circuit of `exists_label_circuit` has size at most `s` and errs nowhere. -/
theorem Defeats.le (h : Defeats T ℓ s) : s ≤ 6 * (T.card - 1) := by
  by_contra hs
  obtain ⟨f, hf, he⟩ := exists_label_circuit T ℓ
  obtain ⟨x, hx, hne⟩ := h f (hf.mono (by omega))
  exact hne (he x hx)

/-- A table that defeats a positive size has a row (the constants have size `1`). -/
theorem Defeats.nonempty (h : Defeats T ℓ s) (hs : 0 < s) : T.Nonempty := by
  obtain ⟨x, hx, -⟩ := h _ ((circuitSizeLE_const (X := X) false).mono hs)
  exact ⟨x, hx⟩

/-- **The table bound, `s < 6 |T|`**, for a positive size. -/
theorem Defeats.lt (h : Defeats T ℓ s) (hs : 0 < s) : s < 6 * T.card := by
  have h₁ := (h.nonempty hs).card_pos
  have h₂ := h.le
  omega

/-- **The table bound, `|T| > s / 6`**, for a positive size. -/
theorem Defeats.div_lt (h : Defeats T ℓ s) (hs : 0 < s) : s / 6 < T.card := by
  have := h.lt hs
  omega

/-- A table of `r` rows never defeats size `6 r - 5`, i.e. `6 (r - 1) + 1`. -/
theorem not_defeats (T : Finset (X → Bool)) (ℓ : (X → Bool) → Bool) :
    ¬ Defeats T ℓ (6 * (T.card - 1) + 1) := fun h => by
  have := h.le
  omega

/-- Every table defeats size `0`: no program has zero entries. So `Defeats.le` is attained by
the empty table, and `Defeats.lt` needs `s ≥ 1`. -/
theorem defeats_zero (T : Finset (X → Bool)) (ℓ : (X → Bool) → Bool) : Defeats T ℓ 0 := by
  rintro f ⟨l, k, -, hf, hl⟩
  rw [Nat.le_zero, List.length_eq_zero_iff] at hl
  subst hl
  exact absurd hf List.not_mem_nil

end Defeat

/-! ## Part D. Encoded tables -/

section Encoded

variable {X α : Type}

/-- **Encoded tables.** Rows given by an injective encoding `enc` of codes `u ∈ U`, with labels
`L u` on the codes, are labelled correctly by a circuit of size `6 (|U| - 1) + 1`. -/
theorem exists_encoded_circuit (enc : α ↪ (X → Bool)) (U : Finset α) (L : α → Bool) :
    ∃ f, CircuitSizeLE f (6 * (U.card - 1) + 1) ∧ ∀ u ∈ U, f (enc u) = L u := by
  classical
  obtain ⟨f, hf, he⟩ := exists_label_circuit (U.map enc)
    fun y => decide (∃ u, enc u = y ∧ L u = true)
  refine ⟨f, by rwa [card_map] at hf, fun u hu => ?_⟩
  rw [he _ (mem_map_of_mem enc hu)]
  cases h : L u <;> simp [h, enc.injective.eq_iff]

end Encoded

/-! ## Part E. One-hot rows of a host -/

section OneHot

variable {G : Type} [DecidableEq G] {m : ℕ}

/-- The one-hot encoding of visible tuples is injective: `u i` is the unique `h` with
`X_{i,h} = 1`. -/
theorem visHot_injective (j : Fin m) :
    Function.Injective (visHot : ({i // i ≠ j} → G) → {i // i ≠ j} × G → Bool) := by
  intro u u' h
  funext i
  have := congrFun h (i, u i)
  simp only [visHot, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

/-- The one-hot encoding of visible tuples, as an embedding. -/
def visHotEmb (j : Fin m) : ({i // i ≠ j} → G) ↪ ({i // i ≠ j} × G → Bool) :=
  ⟨visHot, visHot_injective j⟩

end OneHot

section Bit

variable {G : Type} [Group G] [DecidableEq G] {n m : ℕ}

/-- **The bit table circuit.** If every visible tuple of `U` has a unique honest completion
(`U ⊆ Π`, `UniqueBit.uniquePromise`), some `F` of size `6 (|U| - 1) + 1` on the one-hot
coordinates gives `F (visHot u) = b g` for every `u ∈ U` and every honest completion `g` of
`u`: it solves the bit `b` on `U`. -/
theorem exists_bit_table_circuit (W : Fin m → Fin 3 → Fin n) (j : Fin m) (b : G → Bool)
    (U : Finset ({i // i ≠ j} → G))
    (hU : ∀ u ∈ U, ∃! g, extRoot j u g ∈ Set.range (hostMap W)) :
    ∃ F : ({i // i ≠ j} × G → Bool) → Bool, CircuitSizeLE F (6 * (U.card - 1) + 1) ∧
      ∀ u ∈ U, ∀ g, extRoot j u g ∈ Set.range (hostMap W) → F (visHot u) = b g := by
  classical
  obtain ⟨F, hF, he⟩ := exists_encoded_circuit (visHotEmb j) U
    fun u => decide (∃ g, extRoot j u g ∈ Set.range (hostMap W) ∧ b g = true)
  refine ⟨F, hF, fun u hu g hg => ?_⟩
  have hFu : F (visHot u) = _ := he u hu
  rw [hFu]
  obtain ⟨g₀, -, huniq⟩ := hU u hu
  cases h : b g
  · refine decide_eq_false fun ⟨g', hg', hb⟩ => ?_
    rw [(huniq g' hg').trans (huniq g hg).symm, h] at hb
    exact Bool.false_ne_true hb
  · exact decide_eq_true ⟨g, hg, h⟩

/-- **A bit table defeats size `s`**: every `F` of size `s` on the one-hot coordinates errs on
some row, a visible tuple `u ∈ U` with an honest completion `g` and `F (visHot u) ≠ b g`. -/
def BitDefeats (W : Fin m → Fin 3 → Fin n) (j : Fin m) (b : G → Bool)
    (U : Finset ({i // i ≠ j} → G)) (s : ℕ) : Prop :=
  ∀ F : ({i // i ≠ j} × G → Bool) → Bool, CircuitSizeLE F s →
    ∃ u ∈ U, ∃ g, extRoot j u g ∈ Set.range (hostMap W) ∧ F (visHot u) ≠ b g

variable {W : Fin m → Fin 3 → Fin n} {j : Fin m} {b : G → Bool} {U : Finset ({i // i ≠ j} → G)}
  {s : ℕ}

/-- **The bit table bound.** A table of visible tuples with unique completions that defeats size
`s` for the bit `b` has `s ≤ 6 (|U| - 1)`. -/
theorem BitDefeats.le (hU : ∀ u ∈ U, ∃! g, extRoot j u g ∈ Set.range (hostMap W))
    (h : BitDefeats W j b U s) : s ≤ 6 * (U.card - 1) := by
  by_contra hs
  obtain ⟨F, hF, he⟩ := exists_bit_table_circuit W j b U hU
  obtain ⟨u, hu, g, hg, hne⟩ := h F (hF.mono (by omega))
  exact hne (he u hu g hg)

/-- **The bit table bound, `s < 6 |U|`**, for a positive size. -/
theorem BitDefeats.lt (hU : ∀ u ∈ U, ∃! g, extRoot j u g ∈ Set.range (hostMap W))
    (h : BitDefeats W j b U s) (hs : 0 < s) : s < 6 * U.card := by
  obtain ⟨u, hu, -⟩ := h _ ((circuitSizeLE_const false).mono hs)
  have h₁ := card_pos.2 ⟨u, hu⟩
  have h₂ := h.le hU
  omega

/-- **The bit table bound, `|U| > s / 6`**: no table of at most `s / 6` honest rows with unique
completions defeats every circuit of size `s` for the erased bit, whatever the host. -/
theorem BitDefeats.div_lt (hU : ∀ u ∈ U, ∃! g, extRoot j u g ∈ Set.range (hostMap W))
    (h : BitDefeats W j b U s) (hs : 0 < s) : s / 6 < U.card := by
  have := h.lt hU hs
  omega

end Bit

/-- **The bit table bound over `A₅`.** -/
theorem BitDefeats.div_lt_a5 {n m : ℕ} {W : Fin m → Fin 3 → Fin n} {j : Fin m} {b : A₅ → Bool}
    {U : Finset ({i // i ≠ j} → A₅)} {s : ℕ}
    (hU : ∀ u ∈ U, ∃! g, extRoot j u g ∈ Set.range (hostMap W))
    (h : BitDefeats W j b U s) (hs : 0 < s) : s / 6 < U.card :=
  h.div_lt hU hs

end TableBound

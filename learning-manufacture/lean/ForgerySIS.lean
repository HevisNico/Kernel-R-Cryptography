import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # Forging a training run yields a short vector of the update lattice (SIS)

**Setting.** Weights live in `α → R` for any commutative ring `R`; the case of interest is
`R = ZMod q`, the fixed-point arithmetic of a training run with `B`-bit two's-complement weights
(`q = 2^B`), where addition wraps around. Each example `i : ι` has a fixed update vector `u i`
(for the hinge or perceptron loss on a linear model, `u i = η·y_i·x_i`). A run presents a list of
batches; at each step an arbitrary rule (`guard`, any function of the current weights and the
example) decides which members of the batch update, and the step adds their update vectors. This
covers SGD with batch size 1, minibatches, and any stop-on-success rule.

**Main results.**
* `brunG_eq`: the final weights are `∑ (count of updates of i) • u i`, whatever the guard.
* `forgery_gives_short_kernel_vector`: if an honest run in which `e` updates and a forged run that
  never presents `e` end at the same weights, then `z = (update counts of the honest run) −
  (update counts of the forged run)` is a nonzero integer vector with `∑ z_i • u i = 0`, and
  `|z_i| ≤` the larger number of updates of the two runs.

So a forger yields a short nonzero vector of the lattice `{z : ∑ z_i • u i = 0 (mod q)}`: a solution
of the Short Integer Solution problem (SIS) for the matrix whose columns are the update vectors.
When these columns are uniformly random modulo `q`, SIS is as hard on average as standard lattice
problems are in the worst case (Ajtai 1996; Micciancio–Regev 2007; Gentry–Peikert–Vaikuntanathan
2008; Micciancio–Peikert 2013 for `q = 2^B`). That hardness is an assumption and is not proved here.
-/

namespace D1

variable {α ι R : Type*} [DecidableEq ι] [CommRing R]

/-- One step: the members of the batch selected by the guard add their update vectors. -/
def gstep (u : ι → α → R) (guard : (α → R) → ι → Bool) (w : α → R) (B : Multiset ι) : α → R :=
  w + ((B.filter fun i => guard w i = true).map u).sum

/-- Updates of one step. -/
def gwrit (guard : (α → R) → ι → Bool) (w : α → R) (B : Multiset ι) : Multiset ι :=
  B.filter fun i => guard w i = true

/-- A run over a list of batches, and the multiset of all updates. -/
def grun (u : ι → α → R) (guard : (α → R) → ι → Bool) : (α → R) → List (Multiset ι) → (α → R)
  | w, [] => w
  | w, B :: bs => grun u guard (gstep u guard w B) bs

def gall (u : ι → α → R) (guard : (α → R) → ι → Bool) : (α → R) → List (Multiset ι) → Multiset ι
  | _, [] => 0
  | w, B :: bs => gwrit guard w B + gall u guard (gstep u guard w B) bs

omit [DecidableEq ι] in
/-- **The final weights are the sum of the update vectors of all updates.** -/
theorem brunG_eq (u : ι → α → R) (guard : (α → R) → ι → Bool) :
    ∀ (w : α → R) (bs : List (Multiset ι)), grun u guard w bs = w + ((gall u guard w bs).map u).sum
  | w, [] => by simp [grun, gall]
  | w, B :: bs => by
    rw [grun, gall, brunG_eq u guard _ bs, gstep, Multiset.map_add, Multiset.sum_add, gwrit, add_assoc]

omit [DecidableEq ι] in
theorem mem_of_mem_gall (u : ι → α → R) (guard : (α → R) → ι → Bool) :
    ∀ (w : α → R) (bs : List (Multiset ι)) (i : ι), i ∈ gall u guard w bs → ∃ B ∈ bs, i ∈ B
  | _, [], i, h => by simp [gall] at h
  | w, B :: bs, i, h => by
    rw [gall, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨B, List.mem_cons_self .., Multiset.mem_of_mem_filter h⟩
    · obtain ⟨B', hB', hi⟩ := mem_of_mem_gall u guard _ bs i h
      exact ⟨B', List.mem_cons_of_mem _ hB', hi⟩

/-- A multiset sum of update vectors as a finite sum with integer counts. -/
theorem sum_map_eq_sum_count [Fintype ι] (u : ι → α → R) (M : Multiset ι) :
    (M.map u).sum = ∑ i, ((M.count i : ℕ) : ℤ) • u i := by
  rw [Finset.sum_multiset_map_count]
  rw [← Finset.sum_subset (Finset.subset_univ M.toFinset) (fun i _ hi => by
    rw [Multiset.mem_toFinset] at hi; rw [Multiset.count_eq_zero.2 hi]; simp)]
  exact Finset.sum_congr rfl fun i _ => by rw [natCast_zsmul]

/-- **A forgery gives a short nonzero vector of the update lattice.** -/
theorem forgery_gives_short_kernel_vector [Fintype ι] (u : ι → α → R)
    (guard : (α → R) → ι → Bool) (bs bs' : List (Multiset ι)) (e : ι)
    (he : e ∈ gall u guard 0 bs) (hnot : ∀ B ∈ bs', e ∉ B)
    (hsame : grun u guard 0 bs = grun u guard 0 bs') :
    let z : ι → ℤ := fun i => ((gall u guard 0 bs).count i : ℤ) - ((gall u guard 0 bs').count i : ℤ)
    z ≠ 0 ∧ (∑ i, z i • u i) = 0 ∧
      ∀ i, |z i| ≤ max (Multiset.card (gall u guard 0 bs)) (Multiset.card (gall u guard 0 bs')) := by
  intro z
  have hs := hsame
  rw [brunG_eq, brunG_eq, zero_add, zero_add, sum_map_eq_sum_count, sum_map_eq_sum_count] at hs
  refine ⟨fun h0 => ?_, ?_, fun i => ?_⟩
  · have h1 : z e = 0 := by rw [h0]; rfl
    have h2 : (gall u guard 0 bs').count e = 0 := by
      rw [Multiset.count_eq_zero]
      intro hm
      obtain ⟨B, hB, hi⟩ := mem_of_mem_gall u guard 0 bs' e hm
      exact hnot B hB hi
    have h3 := Multiset.count_pos.2 he
    simp only [z, h2] at h1
    omega
  · simp only [z, sub_smul, Finset.sum_sub_distrib]
    rw [hs, sub_self]
  · have a1 := Multiset.count_le_card i (gall u guard 0 bs)
    have a2 := Multiset.count_le_card i (gall u guard 0 bs')
    simp only [z]
    rw [abs_le]
    constructor <;> push_cast <;> omega

end D1

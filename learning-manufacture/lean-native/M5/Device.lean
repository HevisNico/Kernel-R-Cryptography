import M5.StarB

/-! # M5c: the final statements, and the one open single-cell step for unbounded lives

* `native_keys_iff_preimage_device`: on every device of the ±0.3 % box, the recovery `b` carried
  and never reset, for **every admissible history** (`ifaceAll`): lived histories ↔ preimages,
  from a budgeted network certificate on `ifaceAll` (`NetCertB`).
* `native_keys_iff_preimage_bounded`: the same on the bounded interface (`ifaceB`).

**What is not closed.**
1. `NetCertB` itself (for a given predicate): the certificate is decidable cell by cell
   (`planOK`, `decide +kernel`), and the generator `py2/certgen.py` finds one along every bounded
   life it was run on (352 lives, 11 predicates); the quantification over **all** reachable
   (state, lesson) pairs is not done in Lean.
2. For unbounded lives `NetCertB ifaceAll` is **false for `D*`**: after `R`, a repeated `E` lets
   the roots fire `O` up to `0.64` before the guard `oE` arrives, more than any allowance at the
   capped recovery (`≤ 0.31`): the guard *does* write (the simulator's extra doses on `oE`), and
   at the capped budget the tree's late children need `0.37 > 3/10`. Closing this needs the
   single-cell step `SkewedFireStepWrite` below — late pulses beyond the allowance are allowed
   on *write-tolerant* ports and may raise their gain up to the cap — together with a banded
   grid invariant for those ports (OR ports: gains `[3.888, 4.012]` at every `z ∈ [z0, log cap]`,
   which the certificates already use; ports at their `Net` cap: read as count `1` anywhere in
   `[grid 1, log cap]`). -/

namespace OrderNecessity.NativeGold

open Finset KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Lesson
  RecursiveLearning.Native.Batch RecursiveLearning.Native.M4 OrderNecessity.M4 OrderNecessity.M5
  RecursiveLearning.Native.M4.Cert

variable {n m : ℕ} {P : Fin m → (Fin 5 → Bool) → Bool} {S : Fin m → Fin 5 → Fin n}

/-- **The key equivalence on the real device, every admissible history.** -/
theorem native_keys_iff_preimage_device {WQ : WinQ n m}
    {C : List (Lsn n) → Lsn n → Kind n m → Batch × Plan × ℚ} {Bd : List (Lsn n) → Kind n m → ℝ}
    (dev : Device n m) (nc : NetCertB P S ifaceAll dev WQ C Bd) (y : Fin m → Bool)
    (x : Fin n → Bool) :
    (∃ h : List (Lsn n), Admissible h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (realisationStar P S dev).readOf (devRunS P S dev h) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y :=
  native_keys_iff_preimage_certB (ι := ifaceAll) dev nc y x

/-- **The key equivalence on the real device, bounded interface.** -/
theorem native_keys_iff_preimage_bounded {WQ : WinQ n m}
    {C : List (Lsn n) → Lsn n → Kind n m → Batch × Plan × ℚ} {Bd : List (Lsn n) → Kind n m → ℝ}
    (dev : Device n m) (nc : NetCertB P S ifaceB dev WQ C Bd) (y : Fin m → Bool)
    (x : Fin n → Bool) :
    (∃ h : List (Lsn n), AdmissibleB h ∧ Lsn.R ∈ h ∧ Lsn.F ∈ h ∧
        (realisationStar P S dev).readOf (devRunS P S dev h) = post y ∧ xOf h = x) ↔
      GoldLocal.f P S x = y :=
  native_keys_iff_preimage_certB (ι := ifaceB) dev nc y x

end OrderNecessity.NativeGold

namespace RecursiveLearning.Native.M4
open KernelR.Hybrid RecursiveLearning.Native RecursiveLearning.Native.Batch
  RecursiveLearning.Native.M4.Skew

/-- **Named open obligation (unbounded lives): the skewed FIRE step with writes on tolerant
ports.** As `SkewedFireStepBandT`, except that a pulse at a port of `Tol` may arrive up to `4/5`
after `T` (its pulse current is over before the reopening, so the cell cannot fire again); such a
port's ERROR section may then overlap READY after the reopening, so its log-gain may rise, never
above the cap; every other port keeps its gain. -/
def SkewedFireStepWrite (Λ bHi : ℝ) : Prop :=
  ∀ {θ : Fin 1 → Parameters} {level rest hi T : ℝ} {s : Snapshot 1} {S Tol : Finset Port}
    {a : Port → ℝ} {p0 : Port},
    @PhysicalBox 1 θ (3 / 1000) → BatchConfig θ level → InRelativeBox (3 / 1000) 1 level →
    (∀ p, InRelativeBox (3 / 1000) (2 / 25) ((θ 0).thresholds.error p) ∧
      InRelativeBox (3 / 1000) (1 / 200) ((θ 0).thresholds.auxReady p)) →
    RestState θ s →
    (7 / 100 ≤ s.x 0 .b ∧ s.x 0 .b ≤ bHi) →
    s.pending = arrivalQueue S a → p0 ∈ S → (∀ p ∈ S, s.time ≤ a p ∧ a p + 24 ≤ rest) →
    (∀ p ∈ S, T - a p ≤ 1) → 0 ≤ hi → hi ≤ 1 →
    1 / 10 + 1 / 10000 + ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (T - a p) < level →
    level ≤ 1 / 10 + ∑ p ∈ S, Real.exp (s.x 0 (.z p)) * R (a p0 + hi - a p) →
    (∀ p ∈ S, a p0 + hi < a p + 6 / 5) →
    (∀ p ∈ S, a p ≤ T + Λ ∨ (p ∈ Tol ∧ a p ≤ T + 4 / 5)) →
    ∃ u tf count, Reach θ s u [tf] count ∧ RestState θ u ∧ u.time = rest ∧ u.pending = [] ∧
      (∀ q, q ∉ Tol → u.x 0 (.z q) = s.x 0 (.z q)) ∧
      (∀ q ∈ Tol, s.x 0 (.z q) ≤ u.x 0 (.z q) ∧
        u.x 0 (.z q) ≤ max (s.x 0 (.z q)) (Real.log ((θ 0).cap q))) ∧
      T < tf ∧ tf ≤ a p0 + hi ∧
      s.x 0 .b ≤ u.x 0 .b ∧ u.x 0 .b ≤ s.x 0 .b + (S.card : ℝ) / 10

end RecursiveLearning.Native.M4

import Training.NativeBatchClip

/-! # M1 obligations: status (this file no longer contains `sorry`)

The two obligations that were open here are discharged:

* **O1 — multi-port settle-and-write** (`settle_write`): proved in
  `Training/NativeBatchWrite.lean` (`Batch.settle_write`, and the stronger
  `Batch.settle_write_at_cap`, which allows the write to land on the cap).
* **O3 — clipping** (`settle_write_clipped`): proved in
  `Training/NativeBatchClip.lean` (`Batch.Clip.settle_write_clipped`).
* **O2 — early quiet** was already proved (`early_quiet`).

Hence `native_batch_step : NativeBatchStep` holds outright, and
`Batch.Clip.native_batch_step_unique` adds uniqueness of the outcome and
of the FIRE dates over every complete execution.

What remains outside this file is not a proof obligation of M1 as stated
(see `results_O1.md`). -/

namespace RecursiveLearning.Native.Batch
open KernelR.Hybrid

/-- O1 (unclipped). -/
theorem settle_write' {θ ε level} (box : @PhysicalBox 1 θ ε) (config : BatchConfig θ level) :
    SettleWrite θ level :=
  settle_write box config

/-- O1 + O3 (clipped). -/
theorem settle_write_clipped' {θ ε level} (box : @PhysicalBox 1 θ ε)
    (config : BatchConfig θ level) : SettleWriteClipped θ level :=
  Clip.settle_write_clipped box config

/-- The full M1 target. -/
theorem native_batch_step' : NativeBatchStep :=
  native_batch_step_of_settleClipped settle_write_clipped'

end RecursiveLearning.Native.Batch

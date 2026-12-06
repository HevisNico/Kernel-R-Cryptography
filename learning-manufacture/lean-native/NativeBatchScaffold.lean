import Training.NativeBatch

/-! # SCAFFOLD for M1 — this file contains `sorry`

Everything proved lives in `Training/NativeBatch.lean`, which builds with
`-DwarningAsError=true` and has no `sorry`. This file only names the
remaining obligations and shows that they close the target.

Remaining obligations:

* **O1 — multi-port settle-and-write** (`settle_write`). After a silent
  batch pulse, up to three ports go SILENT → ERROR → READY with
  overlapping ERROR sections while the main cell is READY and has no
  input. Needed sub-lemmas, by analogy with `Training/Driven.lean` (which
  does the same for the pre-FIRE period):
  - O1a: an explicit multi-port solution `settleValues`: `q` relaxes to
    `1/10`; each `m_q` relaxes (READY) or decays at its mode rate
    (SILENT `ls q`, ERROR `le q`); `z_q = z_q⁰ + 8 (m_q^entry − m_q)` while
    in ERROR; `b` is constant; the energy is a `linearConvolution` of the
    work (`HybridErrorTailFlowExistence` already has the one-port version);
  - O1b: a `Plan`/`planCount` induction over the SILENT→ERROR and
    ERROR→READY contacts, taken in their time order (`plan_event` pattern);
  - O1c: an energy reserve bound with up to three overlapping ERROR
    sections (the one-port bound is in `silent_write_exists`);
  - O1d: the final quiet wait to `RestState` (the one-port wait is the
    tail of `silent_write_exists`; it is port-agnostic).
* **O3 — clipping** (`settle_write_clipped`). Without `room`, `errorAct`
  switches off when `z_q` reaches `log cap_q` inside an ERROR section; the
  flow must be cut at that contact and continued with the write off
  (`HybridClipping` has the budgets, not the existence).
* **O2 — early quiet** is *proved* (`early_quiet`).
-/

namespace RecursiveLearning.Native.Batch
open KernelR.Hybrid

/-- O1 (unclipped). -/
theorem settle_write {θ ε level} (_box : @PhysicalBox 1 θ ε) (_config : BatchConfig θ level) :
    SettleWrite θ level := by
  sorry

/-- O1 + O3 (clipped). -/
theorem settle_write_clipped {θ ε level} (_box : @PhysicalBox 1 θ ε)
    (_config : BatchConfig θ level) : SettleWriteClipped θ level := by
  sorry

/-- The full M1 target, modulo `settle_write_clipped` only. -/
theorem native_batch_step : NativeBatchStep :=
  native_batch_step_of_settleClipped settle_write_clipped

end RecursiveLearning.Native.Batch

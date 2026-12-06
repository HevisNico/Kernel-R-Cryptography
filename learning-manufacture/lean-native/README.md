# Native batch step (bridge M1), in kernel-R's native cell semantics

`NativeBatch.lean` proves most of bridge M1 between the cryptographic Lean, which lives on the idealised `Net`, and kernel-R's native hybrid cell (`model/CELL.md`). It has no `sorry` and uses only the standard axioms. The proved part covers a 3-port cell at rest, in either fabrication box (±0.3 % or ±10 %), receiving a simultaneous batch S:

- **FIRE branch, every batch of 1–3 ports:** the cell fires once, then rests, and every gain and b is unchanged (`batch_fire_exists`, `native_batch_step_fire_all`).
- **A fire never writes b** (`early_quiet`): every batch stays below FIRE until all of its MARK sections have ended.
- **Silent branch up to the end of the pulse** (`batch_silent_entry`).
- **Both branches for a single port** (`native_batch_step_singleton`).
- **Firing is monotone** in the summed drive and in S (`batchFires_mono`, `batchFires_subset`).
- **The full `NativeBatchStep`** follows from the remaining obligations (`native_batch_step_of_obligations`).

`NativeBatchScaffold.lean` names the open obligations, each stated with `sorry`:

| Obligation | Content | Estimate |
|---|---|---|
| O1 | the multi-port write after the pulse: overlapping ERROR sections give exactly one dose per port of S | 1.5–3 weeks |
| O3 | clipping at the cap | about 1 week |

Details are in `NativeBatch_results.md`.

**Building.** These files import kernel-R's native modules (`Training.SilentStep`, `Training.FiringStep`, `Training.JointRead`), so they compile inside kernel-R's `research/recursive-learning/native` package:
1. Copy `NativeBatch.lean` to `research/recursive-learning/native/Training/` in a kernel-R checkout.
2. Run `lake env lean -DwarningAsError=true Training/NativeBatch.lean` there.

Adding `import Training.NativeBatch` to `NativeAudit.lean` lets kernel-R's native audit cover it. The scaffold contains `sorry` and must not be built as part of the audited package.

These files are not part of this repository's own Lake package or CI.

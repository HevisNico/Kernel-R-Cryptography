# Native batch step (bridge M1)

This folder proves, in kernel-R's native hybrid-cell semantics (`model/CELL.md`), that a guarded cell responds to a batch lesson exactly as the idealised `Net` cell of `learning-manufacture/lean/` does. It is the first bridge between the cryptographic Lean, which lives on `Net`, and the physical cell model.

## Statement

`NativeBatchStep` (defined in `NativeBatch.lean`; proved as `native_batch_step` in `NativeBatchClip.lean`):

**Hypotheses.**
- A 3-port native cell at rest.
- Fabrication parameters in the ±0.3 % box or the ±10 % box.
- Thresholds in the `BatchConfig` range: ERROR entry in [0.07, 0.08], ERROR exit ≥ 0.005, FIRE level in [0.95, 1.05].
- b in [0.07, 0.10].
- A duplicate-free batch S of ports, all delivered now, with the next delivery at least 24 time units later.

**Conclusion.** The execution reaches rest with b unchanged, and exactly one of the following holds:
- **Fire.** The cell fires exactly once and every gain is unchanged.
- **Silent.** The cell does not fire, every port p ∈ S ends at min(z_p + dose, log cap), and every other port is unchanged.

The dose is 8·(ERROR entry threshold − ERROR exit threshold), which is 0.6 at the nominal thresholds.

**Uniqueness** (`native_batch_step_unique`). If the next delivery is strictly later than `rest`, every execution complete through `rest` has the same end state, the same b, and the same firing date in the fire branch.

## Files

| File | Content |
|---|---|
| `NativeBatch.lean` | The statement. The monotone firing score: firing is monotone in the summed drive Σ_{p∈S} e^{z_p} and in S (`batchFires_mono`, `batchFires_subset`). The singleton batch, both branches. The fire branch for every batch (`batch_fire_exists`). No MARK section is active at the firing instant, so a fire writes no b (`early_quiet`). The silent branch up to the end of the pulse (`batch_silent_entry`). Assembly from the two write obligations. |
| `NativeBatchWrite.lean` | O1, the multi-port write after the pulse (`settle_write`, `settle_write_at_cap`). Overlapping ERROR sections on up to three ports each deposit exactly one dose. Each port's planned gain is invariant under the flows and under the ERROR entry and exit jumps. The energy reserve stays in [50, 100]. Every write ends within one time unit of the end of the pulse. |
| `NativeBatchClip.lean` | O3, clipping at the cap (`settle_write_clipped`): when a gain reaches log cap inside an ERROR section the write stops there. Also the full target `native_batch_step` and uniqueness `native_batch_step_unique`. |
| `NativeBatchScaffold.lean` | Restates the former obligations and the target from the proofs (`native_batch_step'`). |

## Checks

- **No `sorry`.** Every file builds with `-DwarningAsError=true`.
- **Axioms.** `#print axioms` on `native_batch_step` and `native_batch_step_unique` gives only `propext`, `Classical.choice` and `Quot.sound`.
- **kernel-R's native audit passes** once the three modules are imported in `research/recursive-learning/native/NativeAudit.lean`: 6,643 declarations from 88 modules.

## Building

These files import kernel-R's native modules (`Training.SilentStep`, `Training.FiringStep`, `Training.JointRead`), so they compile inside kernel-R's `research/recursive-learning/native` package:

```bash
cp NativeBatch*.lean <kernel-R>/research/recursive-learning/native/Training/
cd <kernel-R>/research/recursive-learning/native
lake env lean -DwarningAsError=true Training/NativeBatchClip.lean
```

These files are not part of this repository's own Lake package or CI.

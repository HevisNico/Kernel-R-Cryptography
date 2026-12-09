# Native bridges M1 and M2, and the cell-level match of the M3 gadget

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

## Bridge M2: the native cell realises a discrete lesson system, and the dichotomy applies to it

**Statements** (all proved, no `sorry`).
- **Discrete system** (`NativeLesson.lean`). The state is the per-port dose counts k, clipped at certified cap counts K. A lesson is a port set S. A lesson fires if the score Σ_{p∈S} e^{min(z0_p + k_p·d_p, log cap_p)} reaches the firing threshold. Otherwise every port of S gains one dose.
  - The only cap hypothesis is log cap ≤ z0 + K·dose. A grid level arbitrarily close under the cap is harmless (`Grid.z_write`).
  - At rest the native fire decision lies in a window of relative width about 1.2·10⁻⁴, so a relative margin of 1/8000 decides it (`certified_of_relMargin`).
- **Realisation** (`native_lesson_step`, `native_lesson_run`, with `_unique` versions). A native schedule with lessons spaced by at least 24 time units executes the discrete system step for step: same counts, same number of FIREs, and b unchanged. Every complete execution ends in that state.
- **Dichotomy** (`NativeLessonDichotomy.lean`). The discrete system is a `General.System`.
  - Without competition, every spaced native enumeration of the curriculum ends at the gains of an explicit formula (`run_eq_formula`, `native_final_formula`).
  - A port with a moving lesson makes the system circuit-complete in the sense of `Universal` (`CircuitComplete`, alias `OWFComplete`) (`native_owfComplete`).
  - `native_dichotomy` combines the two.
- **Relation to `Net`** (`NativeLessonNet.lean`). Under `NetMatch`, the native system and a one-cell `Net` have the same runs, reachable states and admissible paths (`agree`).
  - Covered: θ = 1 with cap 1 at fan-in ≤ 3, which includes the race cell of `netRace` (`nativeRace`), and θ = 0 cells.
  - Limit, proved: a port that reaches its cap in one dose always fires (`one_dose_cap_fires`). So a cap-1 cell with θ ≥ 2 has no native counterpart. Together with native fan-in 3, this is what bridge M3 must handle.
- **The ±0.3 % box** (`NativeLessonT2.lean`). `t2BoxMargin`: every device in the box fires exactly where the nominal design (cap counts 5, 3, 5) does. The proof is a certified rational interval check over the 1152 cases, run by `decide +kernel` (kernel reduction, no extra axiom). Hence, unconditionally:
  - `box_realises_nominal`: every device in the box realises the same discrete system;
  - `nominal_dichotomy`: the dichotomy holds for that system.
- **Per device** (`NativeLessonDevice.lean`). `device_realises_own_system`, `device_dichotomy`, `device_final_formula`: any device whose own reachable scores clear its own firing level with relative margin 1/8000 realises its own discrete system, with cap counts computed from its own constants, and the dichotomy applies to it. The only box-dependent hypotheses left are those of M1.

## The M3 gadget's cells match the native cell along admissible histories

**Statements** (proved, no `sorry`; the 42 main theorems use only the standard axioms).
- `NativeLessonOn.lean`: `NetMatchOn D θ C I A` (agreement on an invariant set I and occurring pulsed sets A), `step_eq`, `agreeOn`, `reach_agreeOn`, `NetMatch.toOn`, and `of_fire` (for θ ≤ 1 only fire decisions need checking).
- `GadgetTable.lean`: the per-cell table along admissible histories. `race_table`: the race cell's pulsed set is one of {rL,rC}, {rC}, {rL,rW}, {rW}, ∅. `det_table` and `read_table` give the analogous tables for detector and readout cells, and dose counts stay ≤ 1.
- `NativeCellDesigns.lean`: native parameters per cell type: dose 3/5, cap 4, FIRE level 1.
  - Race cell: birth gains (0.43, 1, 1), cap counts (4, 3, 3).
  - Detector and readout cells: gains 1.2, cap count 3.
  - θ = 0 cells: gains 2, cap count 2.

  Each design is certified for the whole ±0.3 % box by a `decide +kernel` interval check, with minimum slack 8–25 %.
- `NativeGadgetM2.lean`: `gadget_M2CellMatchOn`, and **`native_keys_iff_preimage_M4On`**: the native gadget's key ↔ preimage equivalence, assuming only the timing obligation M4 along admissible histories.
- `gadgetCells_not_M2CellMatch`: the scaffold's `M2CellMatch`, which quantifies over all reachable states including non-admissible orders, is false for native cells. The restricted form above is what the key equivalence uses.

## Bridge M5: b across lessons

See [`M5/README.md`](M5/README.md). With the guard `oE` at 49/20, `native_keys_iff_preimage_star` gives the key equivalence on the real device with b carried, for lives of the honest shape. The timing certificate is proved for the race, `U'`, `U` and detector cells (`netCertB_of_upper`) and remains open for the tree nodes and readouts. The shape condition is the gadget's interface restricted to the honest shape (`AdmissibleH` in `lean/NativeHonest.lean`, identical to `AdmissibleB`), on which the key equivalence holds in both directions; a front end that enforces it is proved in the discrete model only (`lean/NativeInterface.lean`).

## Bridge M4: timing between cells

See [`M4/README.md`](M4/README.md). The native key equivalence `native_keys_iff_preimage` is proved for every device in the ±0.3 % box; the single-cell statement `SkewedFireStep` is a theorem. The drift of b across lessons is handled in M5.

## Files

| File | Content |
|---|---|
| `NativeBatch.lean` | The statement. The monotone firing score: firing is monotone in the summed drive Σ_{p∈S} e^{z_p} and in S (`batchFires_mono`, `batchFires_subset`). The singleton batch, both branches. The fire branch for every batch (`batch_fire_exists`). No MARK section is active at the firing instant, so a fire writes no b (`early_quiet`). The silent branch up to the end of the pulse (`batch_silent_entry`). Assembly from the two write obligations. |
| `NativeBatchWrite.lean` | O1, the multi-port write after the pulse (`settle_write`, `settle_write_at_cap`). Overlapping ERROR sections on up to three ports each deposit exactly one dose. Each port's planned gain is invariant under the flows and under the ERROR entry and exit jumps. The energy reserve stays in [50, 100]. Every write ends within one time unit of the end of the pulse. |
| `NativeBatchClip.lean` | O3, clipping at the cap (`settle_write_clipped`): when a gain reaches log cap inside an ERROR section the write stops there. Also the full target `native_batch_step` and uniqueness `native_batch_step_unique`. |
| `NativeBatchScaffold.lean` | Restates the former obligations and the target from the proofs (`native_batch_step'`). |
| `NativeLesson.lean` | M2: the discrete lesson system, the grid and its score, the native fire decision, the step-for-step realisation and its uniqueness. |
| `NativeLessonDichotomy.lean` | M2: the `General.System` instance, commutation, the closed formula, the moving lesson, circuit-completeness, `native_dichotomy`. |
| `NativeLessonNet.lean` | M2: agreement with a one-cell `Net` (`NetMatch`, `agree`), the native race, the one-dose-cap limit. |
| `NativeLessonNominal.lean` | M2: the nominal design (cap counts 5, 3, 5) and the box statement `T2BoxMargin`, with its consequences as hypotheses (`*_of_t2`). |
| `NativeLessonT2.lean` | M2: `t2BoxMargin` proved by a certified interval check; unconditional `box_realises_nominal` and `nominal_dichotomy`. |
| `NativeLessonDevice.lean` | M2: per-device results (`OwnMargin`, `device_realises_own_system`, `device_dichotomy`, `device_final_formula`). |
| `NativeLessonOn.lean` | M2 on an invariant set: `NetMatchOn`, `agreeOn`. |
| `NativeCellDesigns.lean` | Native parameters per gadget cell type, certified over the ±0.3 % box. |
| `GadgetTable.lean` | The per-cell (state, pulsed set) table of the M3 gadget along admissible histories. |
| `NativeGadgetM2.lean` | `gadget_M2CellMatchOn`, `native_keys_iff_preimage_M4On`, `gadgetCells_not_M2CellMatch`. |

## Checks

- **No `sorry`.** Every file builds with `-DwarningAsError=true`.
- **Axioms.** `#print axioms` on `native_batch_step` and `native_batch_step_unique` gives only `propext`, `Classical.choice` and `Quot.sound`.
- **M2.** The 39 main theorems of the `NativeLesson*` files depend only on `propext`, `Classical.choice` and `Quot.sound`.
- **kernel-R's native audit passes** once the three modules are imported in `research/recursive-learning/native/NativeAudit.lean`: 6,643 declarations from 88 modules.

## Building

These files import kernel-R's native modules (`Training.SilentStep`, `Training.FiringStep`, `Training.JointRead`), so they compile inside kernel-R's `research/recursive-learning/native` package:

```bash
cp NativeBatch*.lean <kernel-R>/research/recursive-learning/native/Training/
cd <kernel-R>/research/recursive-learning/native
lake env lean -DwarningAsError=true Training/NativeBatchClip.lean
```

The M2 files also import the dichotomy modules of `learning-manufacture/lean/`. Copy them into the same package as one extra library:

```bash
cp NativeLesson*.lean <kernel-R>/research/recursive-learning/native/Training/
cp ../lean/{OrderNecessity,General,Plurality,OrderGoldreichL,HardHalf,Universal}.lean <kernel-R>/research/recursive-learning/native/
cat >> <kernel-R>/research/recursive-learning/native/lakefile.toml <<'TOML'

[[lean_lib]]
name = "Dichotomy"
roots = ["OrderNecessity", "General", "Plurality", "OrderGoldreichL", "HardHalf", "Universal"]
TOML
cd <kernel-R>/research/recursive-learning/native
lake build Dichotomy
for f in NativeLesson NativeLessonDichotomy NativeLessonNet NativeLessonNominal NativeLessonT2 NativeLessonDevice; do
  lake env lean -DwarningAsError=true Training/$f.lean
done
```

For the gadget-level files, also copy the M3 modules and add one more library:

```bash
cp NativeLessonOn.lean NativeCellDesigns.lean <kernel-R>/research/recursive-learning/native/Training/
cp GadgetTable.lean NativeGadgetM2.lean ../lean/{NativeCells,NativeGadget,NativeGadgetScaffold}.lean <kernel-R>/research/recursive-learning/native/
cat >> <kernel-R>/research/recursive-learning/native/lakefile.toml <<'TOML'

[[lean_lib]]
name = "GadgetM2"
roots = ["NativeCells", "NativeGadget", "NativeGadgetScaffold", "GadgetTable", "NativeGadgetM2"]
TOML
cd <kernel-R>/research/recursive-learning/native
lake build Training.NativeLessonOn Training.NativeCellDesigns GadgetM2
```

These files are not part of this repository's own Lake package or CI.

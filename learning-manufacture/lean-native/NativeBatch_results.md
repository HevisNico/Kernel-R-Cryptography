# M1 `native_batch_step`: Lean feasibility results

Files, in this folder (they compile inside kernel-R's `research/recursive-learning/native` package, see README.md):
- `research/recursive-learning/native/Training/NativeBatch.lean`, 928 lines, with a copy at `m1lean/NativeBatch.lean`. It has no `sorry`. It builds with `lake env lean -DwarningAsError=true` and with `lake build Training.NativeBatch`.
- `research/recursive-learning/native/Training/NativeBatchScaffold.lean`, with a copy at `m1lean/NativeBatchScaffold.lean`. It holds the open obligations as `sorry`: exactly 2 declarations.
- The package is a copy of kernel-R `proof/lean` plus `research/recursive-learning` (branch `research/history-rewrite`). The mathlib packages are symlinked, and the `.lake/build` of kernel_r is reused (replayed, not rebuilt). Lean 4.35.0. The kernel-R repo was not modified.

Axioms: every theorem listed below depends only on `propext`, `Classical.choice` and `Quot.sound`. This was checked with `#print axioms` (see `m1lean/ax.lean`).

## The statement (`NativeBatchStep`, Section 1)

The setting is a single cell (`Snapshot 1`) with fabrication `PhysicalBox θ ε` (either box) and a `BatchConfig θ level`. The config fixes the nominal main, MARK and SILENT thresholds, a realised FIRE level in [19/20, 21/20], and per-port ERROR entry in [0.07, 0.08] with exit in [0.005, entry). These are the hypotheses of the existing legs. The other hypotheses:
- the cell is in `RestState` with b ∈ [0.07, 0.10];
- the batch is a duplicate-free list `L`, and the queue is `L.map (⟨0,p,now⟩) ++ later`;
- `now + 24 ≤ rest`, and `later` is due after `rest`.

Conclusion (`BatchOutcome`): ∃ u n, `Runs θ s u n`, `RestState u`, `u.time = rest`, `u.pending = later`, b unchanged, and

- **either** `BatchFires s S level`, n = 1, and every z is unchanged;
- **or** ¬`BatchFires`, n = 0, z_q = min(z_q + dose_q, log cap_q) for q ∈ S, and z_q is unchanged for q ∉ S.

Notes on the statement:
- `BatchFires s S level` means ∃ t ∈ [now, now+1], level ≤ readyPulse(q₀, G_S, now, t), where G_S = Σ_{p∈S} e^{z_p}. It is the exact native firing predicate.
- `dose_q = 8·(error_q − auxReady_q)` is the realised whole dose. It is 0.6 only at the nominal thresholds 0.08/0.005, so "0.6·1_S" in the plan should read "dose·1_S".
- **The council's margin μ is not needed for the dichotomy.** The branch is decided by excluded middle on `BatchFires`. μ is only needed to *predict* the branch from discrete data. For that, `batchFires_mono` and `batchFires_subset` show the branch is a monotone function of G_S (and q₀), which is the monotone score M2 asks for.

## Proved (no sorry)

| Theorem | Content |
|---|---|
| `native_batch_step_singleton` | **The \|S\|=1 case, both branches, unconditional apart from `room`** (e^{z+dose} ≤ 7/2, which implies no clipping). It is a direct reduction to `firing_step_exists` and `silent_step_exists`. |
| `batch_fire_exists`, `native_batch_step_fire_all` | **The FIRE branch for every batch** (\|S\| = 1, 2, 3, every box). It shows exactly one FIRE at the first contact tf ∈ (now+17/360, now+1], then rest, all z and b unchanged, queue `later`. Built from same-date admission (`admit_all_runs`, sequential `arrive` jumps), the n-port `Driven` machinery (`driven_run_exists`) and `fire_rest_exists`, which already accepts any number of SILENT sensors. |
| `early_quiet` (obligation O2, discharged) | Every batch, including three ports at the wide-box cap (G ≤ 66/5), stays below every admissible FIRE level for 17/360 units. So every batch sensor is SILENT, not MARK, at the FIRE: **a fire writes no b**. This is the council's failure mode (i) for MARK, closed. It needs a new response bound, `response t ≤ a·t·e^{−t/2}` (`response_le_damped`). The crude bound a·t is enough only for G ≤ 64/5 (`batch_early_quiet`). That covers ≤2 ports, or any batch in the ε = 3/1000 box (`batchDrive_le_of_tight`). |
| `batch_silent_entry` | **The silent branch up to the end of the pulse, for every batch.** It runs to now+1 with no FIRE: every batch sensor goes READY→MARK→SILENT in whatever order its rates give, all pulses expire (`expire_all_runs`, sequential `rawEnd`), no z or b changes, other sensors stay in the rest band. Each batch sensor ends above its ERROR entry threshold, decaying from 4/5 since its own SILENT date S_q < now + 1/20. |
| `native_batch_step_of_settle` (+ `_tight`) | The full dichotomy for every batch, **assuming O1** (`SettleWrite`, a Prop hypothesis), with `room` and G ≤ 64/5. The `_tight` version drops the G bound in the ε = 3/1000 box. |
| `native_batch_step_of_obligations`, `native_batch_step_of_settleClipped` | **`NativeBatchStep` exactly as stated, assuming only O1+O3** (`SettleWriteClipped`). |
| `batchFires_mono`, `batchFires_subset`, `min_dose_of_room`, `batchDrive_le_*` | Supporting lemmas. |

## Remaining obligations

All are concentrated in the silent write after the pulse. The scaffold file shows `native_batch_step : NativeBatchStep` follows from `settle_write_clipped` alone.

- **O1, multi-port settle-and-write** (`SettleWrite`). Starting state: the end of `batch_silent_entry`, with the main cell READY and no input. Up to 3 sensors go SILENT→ERROR→READY with *overlapping* ERROR sections. The cell reaches rest with Δz_q = dose_q on S and nothing else written. There is no existing n-port machinery: `silent_entry_exists`, `silent_write_exists` and the kernel `errorTail*` flows are all for one (cell, port). Sub-lemmas, modelled on `Training/Driven.lean` (895 lines), which does this for the pre-FIRE period:
  - (a) An explicit n-port solution: q relaxes; each m_q relaxes or decays at its mode rate; z_q = z_q⁰ + 8(m_q^entry − m_q) during ERROR; b is constant; energy is a `linearConvolution` of the work.
  - (b) A `Plan`/`planCount` event induction over the ERROR entry and exit contacts, taken in time order.
  - (c) An energy-reserve bound with ≤3 simultaneous ERROR sections.
  - (d) The final quiet wait to `RestState`. This is port-agnostic, and the tail of `silent_write_exists` adapts directly.
  - With L = [] the same lemma is the empty-batch case: a plain quiet wait.
  - The numerics look safe: ERROR sections end by about now+2 ≪ rest, and q < level throughout because q only relaxes after now+1.
  - **Difficulty: medium-high, about 700–1000 lines, 1.5–3 weeks expert-equivalent.** There is a close template, so this is mostly bookkeeping. No new mathematics is expected.
- **O3, clipping** (`SettleWriteClipped` minus `SettleWrite`). Without `room`, `errorAct` switches off when z_q reaches log cap_q inside an ERROR section. The field is discontinuous in x there, so the flow must be cut at that contact and continued with the write off. `HybridClipping` provides budgets, not flow existence. Even the one-port leg does not cover this today: `silent_step_exists` assumes e^{z+dose} ≤ 7/2 < cap.
  - **Difficulty: medium, about 1 week** on top of O1. If the gadget's z0 and per-port caps are chosen so that clipping happens only at an exact multiple of the dose, a weaker "lands exactly at the cap" variant may suffice.
- **Optional, cheap: uniqueness.** Add "every complete execution has the same end and FIRE dates". The pattern is `trained_read_exists` (`RestState.complete` + `ParameterExecution.observational_unique`, `emissionTimes_unique`). About 30–60 lines per branch; not done here for lack of time.

## Does the two-port JointRead machinery generalise?

**Yes, for the FIRE branch, completely.** `staggered_read_exists` is a two-port instance of two components that are already n-port:
- `Driven.lean` handles any set of live pulses, any MARK/SILENT order, and the summed drive `drivenAmplitude`;
- `fire_rest_exists` takes `FiredPort` for every port, idle or SILENT.

The only new pieces were same-date admission of a list of deliveries (`admit_all_runs`) and an early-quiet bound covering G up to 3 caps. Existence needed no confluence lemma: the arrivals are taken in list order. `HybridJumpConfluence` and `HybridRawJumpConfluence` are needed only for the uniqueness corollary (every interleaving agrees).

**No, for the silent branch after the pulse.** JointRead never writes. The write legs are explicit one-port solutions (`readyProtectedValues θ s 0 p`, `errorTailValues θ e 0 p`). O1 needs an n-port analogue of `Driven` for the post-pulse SILENT/ERROR/READY period.

## Effort estimate

- **Done here** (about 2 h): the statement; the singleton case; the FIRE branch for all S; the silent branch through the end of the pulse for all S; O2; and the reduction of the full target to O1+O3.
- **Remaining:** O1 at about 1.5–3 weeks, plus O3 at about 1 week, plus uniqueness at 1–2 days. **Total: about 3–4 weeks expert-equivalent.** This sits at the low end of the council's 3–6 weeks for M1, because the FIRE half and the pre-write half are now done.

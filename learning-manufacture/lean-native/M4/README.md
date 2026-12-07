# M4 for the native gadget: timing between cells

**Status.** M4 is proved. The single-cell statement `SkewedFireStep` (FIRE batches whose pulses arrive on several dates) is now a theorem (`M4/SkewFire.lean`), so `native_keys_iff_preimage` takes only a `Device` in the ±0.3 % box. The drift of b across lessons (M5) remains open, see below.

What is proved:
- `M4CoincidenceOn (net P S) (gadgetCells P S) Phys (AdmPair P S)`, for an explicit `Phys`: the native execution of the whole network, in kernel-R's parameterized semantics.
- From it, the final theorem `OrderNecessity.NativeGold.M4.native_keys_iff_preimage`.

Proof hygiene:
- There is no `sorry`.
- Every new file compiles with `-DwarningAsError=true`.
- The 29 main theorems (listed in `ax.lean`, output in `ax.log`) depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Caveat on the interface.** M4's `Phys : State → Lesson → State` restarts every lesson from a canonical rest state with recovery `b = 2/25`. The real device carries `b` over from one lesson to the next, and `b` drifts upward. This is not closed; see §6.

## Build

The files compile inside kernel-R's `research/recursive-learning/native` package, after the M2 and gadget files (see `lean-native/README.md`), as one more library:

```toml
[[lean_lib]]
name = "GadgetM4"
roots = ["M4.Latency", "M4.Cell", "M4.SkewFlow", "M4.SkewTimeline", "M4.SkewRun", "M4.SkewFire", "M4.Network", "M4.Gadget"]
```

Files, in `lean-native/M4/`:

| File | Content |
|---|---|
| `Latency.lean` | Monotone READY response; the FIRE-date window; rational enclosures of the unit response; 7 latency certificates. |
| `Cell.lean` | One cell of a lesson. The named obligation `SkewedFireStep`; `empty_step` and `sameDate_step` (proved from M1); `cell_step` (all cases); `skewedFireStep_sameDate`. |
| `Network.lean` | The native execution of one lesson of any `Net`: `Realisation`, `route`, `lessonStart`, `endState`, `Phys`. The composition theorem `phys_eq_of_cells`; `incoming_eq` and `queue_eq`. |
| `Gadget.lean` | Gadget devices, delays and windows. `fire_match` and `step_match`. Timing certificates per cell type (`timing_r/ua/ub/d/t/o`). `cell_run`, `gadget_M4CoincidenceOn`, and `M4.native_keys_iff_preimage`. |

## 1. Native execution of one lesson (`Network.lean`)

**The setup.** A `Realisation N` gives:
- per cell: device parameters `θ c`, FIRE level, birth log-gains `z0 c`, and cap counts `K c`;
- per port: a native slot and a `delay`. A line port receives the lesson's pulse at `T + delay`. A cell port receives a pulse `delay > 0` after each FIRE of its source cell.

**One lesson.**
- At the start, every cell is at the canonical rest state `restSnap`. Its log-gains are at the counts `g`, and its queue holds the lesson's line pulses.
- FIREs are routed by `route : Router n`.
- This is a `ParameterExecution (familyParameters θ) route`: kernel-R's native semantics of the whole network.
- `endState` is the end, at `T + span`, of a complete execution. `Phys` reads counts back from the log-gains: `0` at the birth level, `1` above it.

**`phys_eq_of_cells`.** Suppose every cell, fed by cells that follow a description `Spec` of their FIRE dates, has a run to rest that follows its own description and ends at counts `target`. Then `Phys g L = target`. The proof is kernel-R's `acyclic_network_states` (forward wires, uniqueness of complete runs).

**`incoming_eq` / `queue_eq`.** The queue of cell `j` holds exactly one delivery per pulsed port, at that port's arrival date (`arrDate`).

## 2. One cell (`Cell.lean`)

`cell_step` covers the three cases (`Timing`):
- **No delivery.** `empty_step` is proved: wait at rest, no FIRE, nothing written.
- **One date for every delivery.** `sameDate_step` is proved: wait at rest, then M1 as a same-date batch. The silent branch uses `native_lesson_step`. The FIRE branch uses `batch_fire_exists`, and its FIRE date is bounded by `fire_date_window`.
- **Several dates, FIRE branch.** This case uses `SkewedFireStep`, which is **not proved**.

**What `SkewedFireStep` says.** It assumes:
- a rested cell in the ±0.3 % box, M1's `BatchConfig`, and `b ∈ [7/100, 1/10]`;
- one delivery per port of `S`, port `p` at `a p`;
- a leader `p0 ∈ S` whose pulse alone reaches the level by `hi`, and no FIRE within `lo` even with all the drive at once;
- **(H1)** `a p0 + hi < a p + 6/5` for every `p`;
- **(H2)** `a p ≤ a q + lo + 12/5` for all `p, q`.

It concludes that the cell fires exactly once, at a date `tf` with `a q + lo < tf ≤ a p0 + hi` for some `q`. It writes no gain and is back at rest by `rest`.

**Why the constants are plausible (not proved).**
- **(H1), early pulses.** An ERROR section starts at least `1.2` after its pulse arrives (MARK ends ≈ 0.04; SILENT lasts `ln(10)/L_s ≥ 1.17` with ERROR entry `0.08 ± 0.3 %`). So the FIRE comes before any ERROR, and nothing is written.
- **(H2), late pulses.** After the FIRE, the protection lasts at least `0.96 + ln(5/2)/0.3 > 4`, even after two protected MARK sections (`b ≤ 0.3`). An ERROR section ends less than `1.6` after its pulse arrives. So a late pulse stays inside the protection.

**Consistency with M1.** `skewedFireStep_sameDate` proves that the same-date instance of the hypothesis is M1.

## 3. Latency certificates (`Latency.lean`)

**The tools.**
- `readyPulse_strictMonoOn_rest`: from rest with `G ≥ 1/10`, the response is strictly increasing on the pulse. The slope of the unit response is at least `1/40`.
- `fire_date_window`: if `1/10 + 1/10⁴ + G·h(lo) < level ≤ 1/10 + G·h(hi)`, then the contact date lies in `(t0 + lo, t0 + hi]`.

**The enclosures.** The response enclosures at the seven dates come from `Real.exp_bound` (12 Taylor terms) and `log 4 ∈ [1.386294, 1.386295]`.

**The seven certificates**, for every FIRE level in `[0.997, 1.003]`:

| certificate | drive | latency bound | used for |
|---|---|---|---|
| `latLo_or3` | `G ≤ 12.036` (3 OR ports at the cap) | `> 0.055` | `U'`, `U` |
| `latLo_or2` | `G ≤ 8.024` | `> 0.086` | tree nodes (slots ⊆ {0,1}) |
| `latHi_or1` | one OR port, `g ≥ 3.8883` | `≤ 0.204` | every OR cell |
| `latLo_u1`, `latHi_u1` | one dosed unit port, `g ∈ [2.1727, 2.2002]` | `(0.443, 0.461]` | single `dP`/`dQ`/`oE`/`oZ` |
| `latLo_u2` | `G ≤ 4.4004` | `> 0.171` | `D` on `{dP, dQ}` |
| `latLo_u3` | `G ≤ 6.6005` | `> 0.107` | `O` with several ports |

Race cells use M1's bound `(0, 1]` and need no certificate.

## 4. Gadget design (`Gadget.lean`) — the changes

- **Physical OR cells: `orPhys`.** `U'`, `U` and the tree nodes now have birth gains `39/10` and cap count `1`; before, they used M2's `orDesign` (gains `2`).
  - **Why.** With gains `2`, the depth-5 tree spreads by about `L(2) − L(4) = 0.34` per level. When `R` comes after `R`, both roots fire, and the losing root's `oZ` could then arrive more than `0.74` before the winner and be written: (H1) at `O` fails. With `3.9`, the spread per level is `≤ 0.118`.
  - **Effect on the discrete gadget.** `gadgetCells` is unchanged: an OR cell's step is the identity at every admissible pair in both designs (`fire_match`, `step_match`). `orPhys` passes `CapCheck` and `MarginCheck` (`decide +kernel`).
- **Line schedules and wire delays (`delayOf`).**
  - Race lines arrive at the lesson date.
  - Line `d` reaches `dP` at `43/50`; line `e` reaches `oE` at `7/10`.
  - Every wire takes `1/50`, except the race → `U` wires, which take `3/25`.
- **No re-timing cell is needed** under M4's interface. The `Net` and its run analysis are untouched.
- **Devices (`Device`).** Every cell is in kernel-R's ±0.3 % box, with `BatchConfig`, FIRE level and ERROR thresholds ±0.3 %, and birth gains ±0.3 % of `physDesign`.

## 5. Timing certificates per layer (proved: `timing_*`, `winOf`)

FIRE windows are given relative to the lesson date. `R` is the read lesson; "other" means the pair lessons, `E` and `F`. Tree level `ℓ` runs from `4` (the nodes reading the detectors) to `0` (the root).

| cell | window, other lessons | window, `R` | arrival spread vs. allowance |
|---|---|---|---|
| race | (0, 1] | — | lines, same date (M1) |
| `U'` | [0.075, 1.224] | — | 1.0 ≤ 0.055 + 2.4 |
| `U` | [0.15, 1.448] | — | 1.149 ≤ 2.455 |
| `D` | [0.341, 1.929] | [1.303, 1.321] | `{dP,dQ}` (E only): H1 slack 0.131 |
| tree `ℓ` | [0.341 + 0.106(5−ℓ), 1.929 + 0.224(5−ℓ)] | [1.303 + 0.106(5−ℓ), 1.321 + 0.224(5−ℓ)] | worst (root): 2.06 ≤ 2.486 |
| `O` | [0.807, 1.161] | [1.96, 2.922] | other lessons, leader `oE`: H2 slack 0.138; `R` after `R`: H1 slack 0.131 |

**What the certificates establish.**
- Every arrival is in `[0, 5]`, and every activity ends long before `rest = 30`. The spacing condition is `arrival + 24 ≤ 30`.
- The read lesson's depth 5 is bounded explicitly: the root fires in `[1.833, 2.441]` and the readout fires in `[1.96, 2.922]`.

**How the cases are justified.**
- **Silence propagates.** By the `Spec` invariant, a cell has a FIRE date iff the synchronous `Net` cell fires. This uses `fire_match`, which rests on M2's tables (`occ_mem`, `det_table`, `read_table`).
- **Which cells see several dates.** Multi-date batches occur only in FIRE cases with a leader:
  - OR cells: any port leads;
  - `D` on `{dP, dQ}`: `dQ` leads, at count 1 (`det_table`);
  - `O` with `oE`: `oE` leads, at count 1 (`read_table` A);
  - `O` on `{oZT, oZF}` in `R`: the dosed root leads (`read_table` B).
- **Same-date batches.** Silent batches with several ports occur only at race cells, all on one date. So every silent case goes through M1.

## 6. What remains

1. **`SkewedFireStep`** (in `M4/Cell.lean`). A single-cell hybrid-execution theorem: an n-port staggered admission, then a FIRE, then pulses arriving during the refractory period. It is the FIRE-branch analogue of M1's O1. The building blocks exist: `Driven.lean` (admitting new pulses), `fire_rest_exists`, and `Refractory.lean`. Late *deliveries* during the refractory period are not covered by those modules yet. Its same-date instance is proved.

2. **Drift of `b` across lessons (interface gap).** M4 as stated by the scaffold resets the cell state between lessons.
   - **Where `b` rises.** Protected MARK sections raise `b` at OR cells, at `D` (late `dQ` in `E` after `R`) and at `O` (late roots). `b` never decreases, so over a long curriculum it reaches its cap `1.1`.
   - **What that costs.** The protection after a FIRE then shrinks to about `1.8`, and the late-arrival allowance drops from `2.4` to about `0.2` for learning ports (`0.8` for OR ports at the cap).
   - **Consequence for this gadget.** `py/redesign.py` shows the gadget then fails at the readout in the pair, `E` and `F` lessons. The root arrival window is about `1.6–2.1` wide, against a tolerance of about `1.2`.
   - **A partial redesign.** A trained clock relay `CR` on line `e`, with a clock port on every tree node, re-times the tree in the non-read lessons. It closes the pair and `F` lessons (slack `0.15`). The `E` lesson still fails at `D` (slack `−0.29`) and at the tree nodes reading the detectors (slack `−0.09`).
   - **Untested remainder.** Restricting `E` and `R` to one presentation each removes the cases behind `E`'s failures, but the numerical check was not redone with that restriction.
   - **Not formalised.** Changing the `Net` and redoing its run analysis was not attempted. A faithful version would need an M4 with every rest start, `b ∈ [7/100, 11/10]`, and a contract with the smaller allowances.

3. **Inherited and unchanged.** The M1/M2 regime: the ±0.3 % box, `BatchConfig`, and lessons spaced by `≥ 24`. Here each lesson occupies `[0, 30]`.


## Update: `SkewedFireStep` proved

- `SkewFlow.lean`: one general flow for every mode of the cell, covering a protected MARK section that raises b while the cell is in FAST or SLOW.
- `SkewTimeline.lean`: a fixed timeline of 6 events per port and 3 for the main cell.
- `SkewRun.lean`: an induction that takes the due events one at a time and flows between them.
- `SkewFire.lean`: `skewedFireStep`.
- **Stronger hypothesis.** The theorem needs a minimal arrival lead of 1/20 instead of 0. Otherwise the earliest pulse's MARK can still be running at the FIRE. Every M4 skew certificate uses a lead of at least 0.055, so the `lo` hypotheses of `timing_or`, `timing_orKind` and `timing_unit_skew` (in `Gadget.lean`), and of `Timing.skew` (in `Cell.lean`), were tightened accordingly.
- **Margins.** About 0.007 on the leader condition and 0.024 on the spread condition: a sensor is READY again at most 1.592 after its pulse, and the cell reopens at least 4.016 after the FIRE.

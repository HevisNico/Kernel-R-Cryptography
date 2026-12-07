# Bridge M5: the recovery variable b across lessons

## What happens to b

b only rises. It gains exactly 1/10 per whole MARK section under protection, and is capped at 11/10. This happens only in a FIRE batch whose pulses arrive on several dates; the earliest pulse's own MARK section is never protected. Race cells keep b = 2/25 for their whole life.

## What M5 requires

**One change to M4: the guard `oE` arrives at 49/20.**
- With the guard at 7/10 (M4's choice), the readout `O` fires at about 1.15. The two tree roots then reach `O` 0.78–0.90 after that FIRE, in every tree-active pair lesson and in `E` and `F`.
- Each such lesson adds two protected MARK sections to `O`. From b ≈ 0.65 the roots' ERROR outlasts the shortened refractory period, and a wrong port is written.
- M4's early guard relied on b being reset at every lesson.
- With the guard at 49/20, the roots arrive before the FIRE, whatever b is.
- Everywhere else, late pulses stay within 0.30 of the FIRE, so b up to its cap changes nothing observable.

## Validation (`sim/`)

Event-exact network simulations, with b carried and nothing reset, on corner, mixed and random devices of the ±0.3 % box:
- **Single-cell simulator:** identical bit for bit to `dichotomy/read-at-entry/cell.py` (`cmp_ref.py`).
- **Bounded histories:** 36/36 runs are exact on every port.
- **Unbounded 47-lesson lives:** 24/24 runs have no functional failure. The only anomaly is extra doses on `oE`, a port already at its `Net` cap.
- **Other guard dates:** 2.45 and 2.60 both work; 2.30 fails over long lives.
- **Spacing and energy:** lesson spacing and the energy gate change nothing (minimum reserve 96.76).

## Lean

All files are proved, with no `sorry`; the main theorems use only the standard axioms.

| File | Content |
|---|---|
| `M4/SkewFlow.lean`, `SkewTimeline.lean`, `SkewRun.lean`, `SkewFire.lean` | The skewed-FIRE machinery with capped recovery. `bU_le_card`: the earliest pulse's MARK section is never protected. M4's `skewedFireStep` is re-proved unchanged. |
| `M4/SkewCarried.lean` | `skewedFireStepCarried`: the skewed FIRE step at any carried b in [0.07, 1.1], with exact cap handling and a b-dependent late allowance. |
| `M5/Carry.lean`, `CellBand.lean`, `GadgetCarry.lean` | One lesson from carried cells, the cell step with b tracking, and the b band along histories. |
| `M5/Wide.lean` | `sameDateStepWide` and `skewedFireStepBand_at`, formerly open, now proved. |
| `M5/Star.lean` | The design with the guard at 49/20, and **`native_keys_iff_preimage_star`**: the key equivalence on the real device, with b carried and never reset, for lives of the honest shape (each pair at most twice; E, R and F at most once). |

**Open.**
- **`CarriedTimingStar`.** The network timing certificate with per-lesson, per-cell FIRE windows. It is checked numerically, with minimum margin 0.40 at `O`. Windows valid for every predicate at once cannot exist, so the certificate must be computed per predicate.
- **The bounded-shape condition.** The proof needs it; the device does not. Extra doses on `oE` leave the exact grid that the invariant tracks.

Both are being closed.

## Build

The files compile inside kernel-R's `research/recursive-learning/native` package, after the M2, gadget and M4 files (see `../README.md`), with:

```toml
[[lean_lib]]
name = "GadgetM4"
roots = ["M4.Latency", "M4.Cell", "M4.SkewFlow", "M4.SkewTimeline", "M4.SkewRun", "M4.SkewFire", "M4.SkewCarried", "M4.Network", "M4.Gadget"]

[[lean_lib]]
name = "GadgetM5"
roots = ["M5.Carry", "M5.CellBand", "M5.Wide", "M5.GadgetCarry", "M5.Star"]
```

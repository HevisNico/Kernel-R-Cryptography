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

## Update: a certificate framework, and the device theorem

| File | Content |
|---|---|
| `SkewT.lean`, `CellT.lean`, `StarT.lean` | A sharper skewed step (`skewedFireStepCarriedT`, and `skewedFireStepCarriedW` with no leading pulse), with a per-port recovery bound. `CarriedTimingStar.toT`: the old timing hypothesis implies the new one. |
| `Cert.lean` | Rational cell checks run by `decide +kernel` (`skewOK`, `sameOK`, `singleOK`, response enclosed to about 1e-5), with soundness. |
| `NetCert.lean`, `StarB.lean` | `netCertB_sound`: a network certificate `NetCertB` gives the timing statement, with a recovery budget tracked by the invariant `devRun_invSB`. Nothing is assumed about the actual b. |
| `CertXorAnd.lean`, `CertMaj.lean` | 1944 local certificates for the xorAnd and MAJ5 per-output predicates, checked in Lean. |
| `Device.lean` | `native_keys_iff_preimage_device` (every admissible history, b carried, every device in the box) and `native_keys_iff_preimage_bounded` (the bounded interface), both assuming `NetCertB` on the histories considered. The single-cell write step for repeated lessons is stated as `SkewedFireStepWrite`. |

**What the certificates show.**
- No predicate-uniform, b-free certificate exists: late tree children need up to 0.37, above the cap allowance 3/10, so the recovery budget is required.
- On 352 bounded lives (11 predicates), every local check and budget check passes numerically.

## Update: coverage of the certificate by the lower cells

| File | Content |
|---|---|
| `CoverTab.lean` | The finite certificate tables of the race cells (27 batches), `U'` (53), `U` (125) and detectors (87), each with plan, FIRE decision, allowance and window, and the checks, all by `decide +kernel`: every entry passes `planOK`, and every batch the parameterisation below can present is in its table. |
| `Cover.lean` | The cone abstraction and the reduction. A lower cell's batch is built from its counts, its pulsed set and its sources' windows (`lowB`), so coverage holds at every state (`lower_covers`). `phaseB` gives the (state, lesson) pairs of the bounded interface in closed form (`pre`, `mid`, `out`). In each phase every lower batch is a closed term found in its table (`lower_found`). A budget potential pays for the declared late pulses (`pot_step`). |

**Proved** (no `sorry`, no `native_decide`, standard axioms only).
- `netCertB_of_upper`: on every device of the box, for every predicate `P` and wiring `S`, `NetCertB P S ifaceB dev` holds as soon as the tree nodes and readouts meet their part of it (`UpperCert`), with the lower cells' windows as inputs. Hence `native_keys_iff_preimage_upper`.
- The `2n` race cells and, per output, the 96 cells `U'`, `U` and `D` need no further hypothesis. Every lower allowance is at most 3/10, valid at any recovery, except one `U` batch (a wiring that repeats a variable at positions 0, 1 and one of 2, 3, 4), which needs 0.3575 and is paid by the potential.

**Numerically.** With these lower windows, on the 352 bounded lives (11 predicates) every lower batch lies in the tables, and every tree and readout batch has a passing plan within `lamOf`/`lamW` of the accumulated budget (largest allowance 0.38).

**Still open.**
- **`UpperCert`.** The 62 tree nodes and the readout of each output, per predicate. Their windows depend on which of the 32 detectors fire, and their allowances exceed 3/10 in some pair lessons, so the budget must be counted along the life.
- **Unbounded lives.** A repeated E after R fires O 0.64 before the guard, beyond the capped allowance, so `NetCertB` is false for those lives under this design. The gadget's `Admissible` interface allows them. Restricting the interface to the honest shape keeps the key equivalence in both directions: `AdmissibleH` and `keysH_iff_preimage` in `lean/NativeHonest.lean` (the same predicate as `AdmissibleB`). A front end enforcing it is proved in the discrete model (`lean/NativeInterface.lean`), not natively.

## Build

The files compile inside kernel-R's `research/recursive-learning/native` package, after the M2, gadget and M4 files (see `../README.md`), with:

```toml
[[lean_lib]]
name = "GadgetM4"
roots = ["M4.Latency", "M4.Cell", "M4.SkewFlow", "M4.SkewTimeline", "M4.SkewRun", "M4.SkewFire", "M4.SkewCarried", "M4.Network", "M4.Gadget"]

[[lean_lib]]
name = "GadgetM5"
roots = ["M5.Carry", "M5.CellBand", "M5.Wide", "M5.GadgetCarry", "M5.Star", "M5.SkewT", "M5.CellT", "M5.StarT", "M5.Cert", "M5.NetCert", "M5.StarB", "M5.Device", "M5.CertXorAnd", "M5.CertMaj", "M5.CoverTab", "M5.Cover"]
```

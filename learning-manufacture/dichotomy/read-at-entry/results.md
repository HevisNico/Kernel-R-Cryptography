# Native kernel-R cell: is reading the lived a single bit, and does each read write b?

Scratch study, development only. Model: `model/CELL.md`, nominal constants, one cell, energy gate open
(min E observed 96.7 across all runs). Read-only on repos.

## Simulator

The repos have no event-detecting native simulator I could reuse as-is:
- `research/order-necessity/timed/native2.py` is a fixed-step Euler integrator (dt=1e-4).
- `research/reset-remainder` holds only a `.pyc`.
- `timed-presents/*.py` are discrete abstract models, not the native ODE.

So I wrote `cell.py`. It integrates piecewise with DOP853 (rtol 1e-10) and has event detection for every
first crossing within the current mode (q_fire, q_fast, q_reopen, m_mark/silent/error/ready). Cap contacts
are projected exactly. A settle pass applies coincident crossings. A raw pulse goes on being admitted
after an aux or main READY return. Each port has one slot. W and E are integrated. MARK and ERROR
sections are accounted per port.

Validation (`validate.py`, `validate.txt`):
- A whole ERROR section while READY gives Δz = 0.6000000 (error < 1e-15).
- A whole MARK section under protection gives Δb = 0.1000000 (error < 1e-13).
- Timing: MARK runs [0.020, 0.040] after pulse onset and ERROR [1.100, 1.250].
- SLOW duration is ln(5/2)/b (11.4536 at b0 = 0.08 and 0.833 at the cap, which matches D(1.1) = 1.833 in `docs/RESET_RATE_SATURATION.md`).

Files: `t1.py`/`t1.json`/`t1an.txt` (T1 grid), `t2.py`/`t2.txt`/`t2.json` and `t23b.py`/`t23b.json` (T2, T3).

## Two structural facts that drive everything

1. **Firing latency depends on the admitted gain sum.** From rest (q = r = 0.1) a probe on port set S gives
   q − r = G_S·h(u), with G_S = Σ_{i∈S} e^{z_i}. The cell fires iff G_S ≥ 0.9/h(1) = 1.6139. The latency L
   solves h(L) = 0.9/G_S, so L is strictly decreasing in G_S. It runs from L = 1.0 at threshold to L = 0.195
   at G = 4 (one capped port) and L = 0.057 at G = 12 (three capped ports).
2. **The triggering pulse's own MARK always ends before a firing from rest.** The pulse's MARK spans
   [0.02, 0.04] after onset, but the shortest possible latency from rest is 0.057 > 0.04. So its MARK is never
   protected and writes no b. Its ERROR section [1.10, 1.25] always falls in FAST/SLOW (SLOW ≥ 0.833), so it
   writes no z either.

## T1: is it one bit? KILLED

Grid: 6 dose levels per port (k = 0..5 whole doses above log 0.3, with k = 5 at the cap ln 4), giving
216 learned states (H(z) = 7.755 bits). Probes: 7 port subsets, one canonical pulse each on a fresh cell.
Mutual information per probe (deterministic, so MI = H(observation)):

| probe | fire bit only | fire + latency, exact | δ = 1e-3 | δ = 1e-2 | δ = 0.05 | reopen time | SLOW duration | p_F amplitude/shape |
|---|---|---|---|---|---|---|---|---|
| single port (each of 0, 1, 2) | 1.000 | **1.792** | 1.792 | 1.792 | 1.792 | 1.792 (= latency) | 1.000 | 0 |
| two ports | 0.764 | **3.837** | 3.725 | 3.614 | 2.905 | 3.837 | 0.764 | 0 |
| three ports | 0.270 | **5.571** | 5.279 | 4.414 | 2.751 | 5.571 | 0.270 | 0 |
| all 7 probes jointly (fresh copies) | | 7.507 of 7.755 | 7.507 | 7.507 | 7.181 | | | |

Notes on the table:
- Latency is strictly monotone in G over the whole grid. The smallest gap between distinct G values is 3.3e-5 time units.
- The fire bit alone carries at most 1 bit; latency carries the rest.
- **p_F carries no information about z beyond its date.** It is the canonical a·e^{-a(t−F)} on [F, F+1) with fixed amplitude a and width 1.
- **SLOW duration does not depend on z.** It equals ln2.5/b(F+1) and is a function of b only.
- **Reopen time repeats the latency.** It is F + 1 + ln2.5/b, so on its own it adds no new information about z. It does reveal b.
- The cell emits no other output current.

**If z is continuous rather than on whole doses**, one single-port probe returns G as a real number through L.
For G uniform on [1.614, 4], timing resolution δ gives these distinguishable latency levels:

| δ | levels | bits per probe |
|---|---|---|
| 1e-2 | 81 | 6.3 |
| 1e-3 | 734 | 9.5 |
| 1e-4 | ≥ 3132 | ≥ 11.6 (lower bound, limited by sampling) |

Timing precision is the only limit.

**Probes needed to reveal z exactly (dose grid).** Strategy:
1. Probe ports one at a time. A non-firing probe writes exactly one z dose, which the reader knows.
2. When some port j fires alone, its latency gives g_j exactly.
3. Probe each remaining port paired with j. G then exceeds threshold, so the pair fires, its latency gives
   g_i exactly, and nothing is written.

Results:
- **3 to 6 probes (mean 3.7)** reveal all three gains exactly.
- **50% of states are read with zero writes.**
- The mean number of z doses written by the reader is 0.71, all known to the reader.

Two further z-dependent channels:
- **Non-firing probes act as a staircase.** Each one adds +0.6 to z on its port, so "number of probes until
  first fire" reads k directly (run E: no, no, no, fire).
- **Residual q is a short-term memory.** A failed probe leaves q above rest with time constant 1/κ = 2. The
  next probe 1.25 units later fired with latency 0.354 instead of 0.653 at the same g.

## T2: does each read write b? KILLED

**Single-probe reads from rest never write anything.**
- Across all 1512 T1 runs, every firing run had Δb = 0 and Δz = 0. Every non-firing run wrote exactly 1.000 z dose per pulsed port.
- **20 identical reads in a row (run A, g1 = 4) changed nothing.** Every read gave L = 0.19479432, b = 0.08,
  z unchanged and reopen 12.6484 after onset. The read is repeatable and changes no state.

**When b is written, the cause is not the entry.** b grows only through MARK sections that overlap protection:
- **(a) Knock during the present.** A pulse arriving in FAST or SLOW gets a whole protected MARK, so b gains
  one whole dose (0.1). Its ERROR section writes no z as long as SLOW is still running.
- **(b) Pre-charged entry.** If an earlier sub-threshold pulse has raised q, the triggering pulse can fire
  inside its own MARK window. The result is a **partial b dose**:

  | offset d of trigger after priming pulse (run C) | b written per read |
  |---|---|
  | 0.20 to 0.50 | 0 (fire after MARK) |
  | 0.52 to 0.74 | partial, 0.057 to 0.953 doses |
  | 0.76 to 1.08 | 1.000 (whole) |
  | 1.10 to 1.28 | partial z, 0.23 to 1.0 doses, because the priming pulse's ERROR section overlaps READY; b falls back to 0.96 to 0.25 doses |

- **(c) Late re-admission (run D).** A same-port pulse is still active when the aux returns to READY. Its
  remaining current drives a new MARK under protection, giving a whole b dose. In the same run, g = 1.2 also
  wrote a partial z of 0.72 doses before the fire.
- **Firing without a MARK of its own.** In run D the second pulse caused the fire while the aux was SILENT, so it had no MARK at that time.

**b cap (run F: each read followed by a knock during FAST).**

| reads | Δb per read | b after |
|---|---|---|
| 1 to 10 | whole dose | 0.18, 0.28, …, 1.08 (monotone) |
| 11 | 0.2 dose | cap 1.1 |
| 12 onward | 0 | 1.1 |

- At the cap, SLOW lasts 0.833 and the refractory floor is 1.833 (`D(11/10)`).
- z is unchanged throughout. After the cap, reads continue normally; nothing is recorded any more.

**A shrinking present lets knocks write z and turn into reads (run B: knock fixed at +3 after each probe).**
- As b grows, SLOW shrinks (6.11, 3.93, 2.89, …).
- From read 3, the knock's ERROR section falls in READY and writes **+0.6 into z2 at reads 3, 4 and 5**.
- From read 6, the knock arrives after reopen and **fires as a second read**. Its MARK is then unprotected,
  so b freezes at 0.58 and never reaches the cap.

**Does reading change z?** A firing read from rest never changes z. Inputs around a read do write z whenever
an ERROR section overlaps READY: failed probes, pre-charged entries with long offsets, and knocks after the
present has shortened. All writes are monotone. z never decreases and b never decreases.

## T3: can the present be sealed? NOT under reachable native dynamics

**What decides reopen.** SLOW obeys q' = −b(t)·q, independent of input. Reopen happens at the first τ with
∫ b dt over SLOW = ln(5/2). b' ≥ 0 always; there is no law that lowers b. So any cell with b > 0 reopens
within ln2.5/b(F+1). Measured SLOW durations match the prediction to 1e-6:

| b | SLOW duration |
|---|---|
| 0.001 | 916.29 |
| 0.01 | 91.63 |
| 0.08 | 11.454 |
| 1.1 | 0.833 |

**Sealing needs b = 0 exactly.** At b = 0, q stays at 0.25 in SLOW through t = 1500 with no reopen, which is
the `RESET_ZERO_RECOVERY` lock. That state is admissible but unreachable from birth: b0 = 0.08 and b only rises.

**Input cannot seal; it unseals.** Knocks during SLOW add protected MARK doses, so the present gets *shorter*:
three knocks moved reopen from 13.65 to 6.78. Even a b = 0 cell is sealed only while no MARK occurs. One
exposed MARK gives b = 0.1 (`zero_recovery_repaired_by_mark`), and the cell then reopens.

**Energy cannot seal either.** Closing the energy gate stops b' but not the decay of q.

**What a reset would have to erase.**
- Natively, re-entry needs no reset at all. Reopening is automatic and erases nothing: q is continuous at
  0.1, and z and b are kept.
- To *seal* the present, a reset would have to erase b (the record of protected MARK sections) down to 0, and
  then block every later MARK.
- To *forbid re-reading*, the native law offers nothing: firing reads from rest leave the state unchanged, and
  an unlimited number of them can follow.
- The `reset-window` model (scalar load, protection window vs request period) is a separate abstraction. Its
  terminal saturation (blocked requests) has no counterpart here, because the native SLOW always ends when b > 0.

## Verdict on the hypothesis

The owner's hypothesis is "read = entry at 0+, one bit, and each read writes a whole b dose irreversibly".
**It does not hold in the native model.**

**Leak channels:**
1. **Firing latency (main channel).** Latency is a strictly monotone function of the admitted gain sum. Per probe on the dose grid it gives 1.8 bits (one port), 3.8 bits (two ports) and 5.6 bits (three ports). For continuous z it gives about 6 to 12 bits, limited only by timing resolution. Three to six probes reveal z exactly.
2. **Reopen time.** It equals latency + 1 + ln2.5/b, so it repeats the latency and also reveals b (the count of protected MARK doses).
3. **Repeatable reads.** A firing read from rest writes neither b nor z, so it can be repeated without limit with identical results.
4. **Failed probes as a staircase.** Each non-firing probe writes exactly +0.6 to z, which is known and countable, so the number of probes until first fire reads the dose count.
5. **Residual sub-threshold q.** It decays with time constant 2 and shifts the next latency.
6. **b is written by knocks, not by entries.** b grows only from MARK sections overlapping protection: pulses arriving during the present, or pre-charged entries. These doses come out partial or whole depending on timing, stop at the cap after about 10 doses, and are skipped entirely once the present shrinks below the knock offset.
7. **No sealed present.** For any b > 0 the present ends after ln2.5/b. b = 0 is unreachable, and a knock undoes it.

What does hold: the p_F waveform and amplitude carry nothing, SLOW duration carries nothing about z, all
writes are monotone, and a firing read from rest never writes z.

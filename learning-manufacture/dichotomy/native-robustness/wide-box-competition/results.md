# Keeping competition in a wide fabrication box (kernel-R native cell)

This continues `../wide-box/` and reuses its scripts and conventions (`pcell.py`, `ana.py`, `law.py`, `chain.py`, `aux.py`, `t1_ana.sample`; run everything with `PYTHONPATH=../wide-box`).

Conventions carried over:
- All 41 constants are perturbed independently by ±ε.
- The law centres are fixed. The per-port parameters, initial gains, initial b₀ and the protocol are design.
- The per-device margin is μ = 1/8000, relative to the device's own G*.



## Headline

| mechanism | best certified ε | analytic ceiling | what limits it |
|---|---|---|---|
| (a) one cell, race `{0,2}`/`{1,2}`, winner **readable in the cell** | **5.01 %** | 5.04 % | The readable-race ceiling (§2a, (1+E)/2 bound). After one write, the blocked lesson's score rises only by one dose on one of its two ports. The in-cell readout forces the two race ports to carry equal weight. |
| (a′) same race, outcome stored but **not readable** inside the cell | 8.09 % | → 8.139 % (Theorem A), not attained | Theorem A. The ports that record the winner must weigh ≈ 0, so nothing in the cell can see them. |
| (c) composition: flag cell → coincidence port of two guarded learners | **8.139 %** | 8.139 % (Theorem A) | Theorem A, attained. The flag's flip and the learners' readout flips sit at margin μ. All timing slacks are ≥ 0.013. |
| (b) temporal competition (blocked regime, whole doses), outcome read through b | 7.16 % with b₀ = 0.08 (7.95 % with 2 knocks per port) | – | Readout window between knocked and unknocked reopen dates; with 2 knocks, the b cap. |
| (b′) same, b₀ chosen by design | **10.82 %** with b₀ = 0.005; 11.05 % with b₀ = 10⁻³; 11.105 % with b₀ = 10⁻⁴ | **1/9 = 11.11 %** (law) | A knock adds (m_mark − m_silent)/2, which is > 0 only while m_mark(1−ε) > m_silent(1+ε). The refractory time scale grows like 1/b₀. |

Every G-based competition, whatever it uses (one cell, coincidence, or composition), is capped by Theorem A at 8.139 % once all devices of the box must agree. The knock (b) mechanism is the only one found that goes past it. Its race outcome sits in b and is read by timing, not by the G* threshold.

## 1. Task 1: do designs A and B contain a non-commuting pair? (`task1.py` → `task1.txt`; `sim2.py task1` → `sim_task1.txt`)

**Discrete state the designs realise.** The state is the dose counts of the learning ports.
- Every reachable (state, lesson) has a box-constant outcome with margin μ (previous study).
- Singletons are silent at k = 0 and fire at k = 1. Every |S| ≥ 2 lesson fires from birth.
- So k ∈ {0,1}ⁿ, and a lesson acts either as the identity (FIRE) or as "write port i" (an undosed singleton).

**Exhaustive enumeration** over all reachable states and all lesson pairs:

| system | reachable states | lessons | non-commuting (state, pair) |
|---|---|---|---|
| A, one learning cell | 2 | 1 | **0** |
| B, one learning cell (all 7 subsets) | 8 | 7 | **0** |
| A, 2 learning cells → 2-input AND, no AND creep | 4 | 3 | **0** |
| B, 2 learning cells → AND, no AND creep | 64 | 63 | **0** |
| A, same, on a device with C_AND,j(θ) > g0_AND,j(θ) | 9 | 3 | **4** |
| B, same, on such a device | 256 | 63 | **7,488** |

**Answer: no, for the designs' discrete system.**
- Single-port writes on one cell commute.
- Multi-port lessons never write.
- AND cells are non-learning, and each learning cell sees only its own lines.

**The only non-commutation is physical and comes from fabrication creep in the AND cells.**
- Design A sets C_AND = w. On a device with C(θ) > g0(θ), a silent AND run with one input pulsed writes one capped creep dose. That dose is ≤ ln((1+ε)/(1−ε)) = 0.155 < d_min, so it is reached in one dose.
- Example: state (L1 dosed, L2 undosed, no creep), lessons x = {L2} and y = {L1, L2}.
  - Order y, x creeps both AND ports.
  - Order x, y makes the AND fire with no creep.
- Event-exact check at ε = 7.75 %: AND Δz = (0.155, 0.155) versus (0, 0).
- Creep never changes any outcome, because the AND margins already use w(1+ε). So this is unusable as competition.
- It is removed by setting C_AND = w(1−ε)/(1+ε), so that z₀ ≥ ln C on every device. Event-exact Δz is then 0 in both orders. The composition design below uses this.

## 2. Task 2: widest box with genuine competition

### Validation standard (same as the previous study)

1. An exact box certificate: corners plus monotonicity for the margins, latencies, aux times and reopen times.
2. 801 sampled devices per cell type (nominal + 600 uniform + 200 vertices), using the closed-form engine (`validate2.py` → `val_*.txt`).
3. Event-exact runs (`pcell.Cell`) at the worst sampled device for every slack and margin, at 4 random devices, and at **constructed worst-case devices** (`sim2.py` → `sim_*.txt`). These include persistent multi-lesson histories.
4. Event-exact failure just beyond each ceiling (`fail.py` → `fail.txt`).

### Why every G-based mechanism is capped by Theorem A

Native competition needs a reachable flip. If no reachable (state, S) changes outcome along reachable states, each lesson acts as a constant map: either the identity, or a capped write on S. Capped writes on ports commute, so there is no non-commuting pair.

A flip on a reachable state, robust on every device of a convex box, is exactly Theorem A's situation. Its proof uses only that the fire functional is homogeneous of degree 1 in the gains, so skewed (coincidence) inputs do not escape it.

### (a) Race inside one cell (`race_search.py`, `race_cert.py` → `race_cert.txt`)

**Ceilings.** Ports 0 and 1 have gain a, port 2 has gain c, x = c/(a+c) and E = e^{d_min}.

The race needs four things:
- `{0,2}` and `{1,2}` silent at birth: (a+c)(1+ε) ≤ G*min/(1+μ);
- after one lesson, the other one fires: (a + cE)(1−ε) ≥ G*max(1+μ);
- the state then freezes, which is automatic;
- the winner lives in which of ports 0 and 1 was written.

Results:
- **Formal race:** the requirement is (1−x) + xE ≥ R*(1+μ)²(1+ε)/(1−ε). The supremum is Theorem A, approached as x → 1. Sample values: 5.04 % at x = ½ (Lean's uniform `nativeRace_netMatch` form, 2g < thr ≤ g(1+e^d)), 7.88 % at x = 0.95, 8.09 % at x = 0.99.
- **Readable race:** the only lessons that tell the two outcomes apart are `{0}` or `{1}`. `{0,2}` must fire in both outcomes, and `{0,1}`, `{2}` and `{0,1,2}` are symmetric.
  - A one-dose readout gives E²/(2E−1), which is 3.35 %.
  - A two-dose count readout is better: the number of silent `{0}` presentations before FIRE is 1 vs 2. But the readout states make `{0,2}` at (1,0,0) a flip of ratio (1−x)E + x.
  - Together with the race flip (1−x) + xE, this forces x = ½. The ceiling is (1+E)/2 ≥ R*(1+μ)²(1+ε)/(1−ε), which is **5.04 %**.

**Designs (aux of design A on every port: M = 46, L_m = 20, L_s = 1.72, L_e = 9.4; skew 0):**

| | g0 | C | lesson family | reachable states | certified ε* | binding |
|---|---|---|---|---|---|---|
| R (readable) | (0.7006, 0.7006, 0.6930) | (3.1726, 3.1726, 2.2684) | {0,2}, {1,2}, {0}, {1}, all words | 17 | **5.012 %** | fire margin 1.25e-4 (race / readout flips) |
| F (formal) | (0.0112, 0.0112, 1.2630) | (0.03, 0.03, 2.15) | {0,2}, {1,2}, all words | 3 | **8.089 %** | fire margin 1.25e-4 |

**Validation of R at ±5.01 %:**
- Sampled: own table equals the certified table on 801/801 devices, and the race and readout hold on every device. The minimum per-device margin is 7.4e-4 (the exact corner value is 1.25e-4). The M1 slacks are ≥ 0.12.
- Event-exact: 204 single-lesson runs per device with 0 G-rule mismatches and dose error ≤ 1.6e-15. Persistent histories at 14 devices (2 constructed):
  - `02 12 12 02 0 0 0` → FIRE pattern [0,1,1,1, 0,1,1];
  - `12 02 02 12 0 0 0` → [0,1,1,1, 0,0,1].

  The readout counts 1 vs 2 identify the winner. b drift is 0.
- At ±6 %, the constructed min-silent device fires on `{0,2}` at birth, so the race is lost. The min-fire device leaves `{1,2}` silent after `{0,2}`, so nothing is blocked.

**Validation of F at ±8.08 %:**
- 801/801 devices pass, and the M1 slacks are ≥ 0.054.
- Event-exact histories `02 12 12 02 02 12` and the reverse order end at (1,0,1) and (0,1,1) at every device tested.
- At ±9 % it fails the same two ways.

### (c) Race by composition (`comp.py`, `comp_opt.py`, `comp_final.py` → `comp_final.txt`)

**Design.** The cells are:
- **F**, the flag: a design-A singleton learner;
- **A** and **B**, guarded learners. Port 0 is the learning lesson and readout port. Port 1 is a non-learning coincidence input that receives F's FIRE.

The lessons are:
- `a` = {F₀ at 0, A₀ at t₀};
- `b` = {F₀ at 0, B₀ at t₀};
- readouts `rA` = {A₀} and `rB` = {B₀}.

Every lesson word is admissible.

How the race works:
1. The first race lesson writes F and its own learner. F is silent, so the learner gets port 0 alone and stays silent.
2. From then on, F fires at t₁ ∈ [L_min, L_max]. The other learner receives port 0 and port 1 in coincidence, fires, and is blocked forever.
3. `rA`/`rB` read the winner: a dosed port 0 fires alone.

All parameters, at ε* = 8.139 %:

| parameter | value |
|---|---|
| g0 of F, A₀, B₀ and w (port 1) | 1.27274 = G*min/((1+ε)(1+1.001μ)) |
| C of F, A₀, B₀ | 2.04945 = g0·e^{d_min} |
| C₁ | 1.08115 = w(1−ε)/(1+ε) (no creep) |
| t₀ | 0.7804 |
| aux (every port) | M = 45.15, L_m = 19.93, L_s = 1.738, L_e = 38.39 |
| CELL.md energy bound | 429 < 500 |
| b range in the certificate | up to b_max |

**Certificate.** Exact, with t₁ scanned over F's latency range [0.338, 0.999]:
- **ε\* = 8.1392 %, equal to Theorem A.**
- Margins: the F flip and the A/B readout flip sit at 1.25e-4. The coincidence margin is 0.139.
- The tightest slacks are 0.013 to 0.015: a dosed learner's FIRE against the MARK end of ports 0 and 1 when F's pulse arrives.

**Validation at ±8.139 %:**
- Sampled: 801 F devices and 801 learner devices give all margins ≥ μ (minimum 1.25e-4 on both silent and fire sides) and all slacks > 0 (minimum 0.021).
- Event-exact histories on persistent F, A and B cells:
  - `a b b a rA rB` gives `a:F.A.B. b:FFA.BF b:FFA.BF a:FFAFB. rA:AF rB:B.`;
  - the mirror history and a third history give the mirror results.

  This held for 21 device combinations, including 2 constructed (F at min fire margin, latest t₁; A/B at min silent and min fire margins). All were OK, with Δb = 0.
- The guarded-learner cases (undosed or dosed port 0 against 9 values of t₁ × 3 values of b, and port 1 alone) gave 0 violations in 810 runs.

**Beyond.** With weights re-optimised at the box, a flag F at the min-fire corner does not fire after its dose: G/G* = 0.988 at 8.3 % and 0.873 at 10 % (`fail.txt`).

This mechanism reaches the M2 law ceiling because the coincidence skew is only |t₀ − t₁| ≤ 0.44, and the M4 depth-4 spread never enters. If its outputs feed a depth-4 AND chain, design A's 7.76 % binds again.

### (b) Temporal competition, blocked regime, whole doses (`temporal.py` → `temporal.txt`)

**Design (one cell; every port has C = g0(1−ε)/(1+ε), so z never moves):**
- Port 0 is **A**, strong: gA = 1.5 to 2 × G*max/(1−ε).
- Ports 1 and 2 are **B**, weak: wB = 0.4·G*min/(1+ε).
- Lessons α = {A} and β = {B} occupy consecutive slots Δ apart.

The two orders:
- **α → β (blocked regime):** A fires. β arrives inside the refractory, and its whole MARK runs under protection. So b += Σ(m_mark − m_silent)/2, exactly one whole knock per B port, and there is no z.
- **β → α:** β is silent and its aux cycle ends before α arrives. Then A fires and b is unchanged.

This is a non-commuting pair at birth, and its trace b is monotone. Used write-once, as the Universal compiler uses copies, the outcome is permanent.

**Readout Π:** α at 0, then α again at t_p.
- In a knocked cell the reopen comes earlier, so the second α fires.
- In an unknocked cell the second α falls entirely inside the refractory: no FIRE, one knock.

**Certificate conditions (exact):**
- A's MARK ends before its FIRE: from rest, after β's residual charge, and after a reopen.
- Each aux cycle ends after its pulse ends.
- β lies entirely inside A's refractory.
- b stays below the cap.
- The readout window holds: t_p ≥ F + T(b₀(1−ε) + 2δ_min) and t_p + 1 ≤ F + T(b₀(1+ε)), where T(b) = ln(q_f/q_fast)/a + ln(q_fast/q_reopen)/b.
- The knock is δ_min = ½(1−ε)(1·(1−ε) − 0.8(1+ε)), which vanishes at ε = 1/9.

| b₀ | knocks per B port | certified ε* | binding | t_p (readout time) |
|---|---|---|---|---|
| 0.08 (CELL.md nominal) | 1 | **7.159 %** | readout window | 9.0 |
| 0.08 | 2 (burst) | 7.954 % | b cap (b₀ + knocks + probe < b_max) | 8.1 |
| 0.07 | 1 | 7.585 % | readout window | 10.1 |
| 0.02 | 1 | 9.99 % | readout window | 32 |
| 0.005 | 1 | **10.82 %** | readout window | 126 |
| 10⁻³ / 10⁻⁴ / 10⁻⁵ | 1 | 11.05 / 11.105 / 11.111 % | readout window | 625 / 6.2e3 / 6.2e4 |

**Validated designs:**
- (b₀ = 0.005, gA = 3.3267, wB = 0.4710, Δ = 1.7321, t_p = 123.855) at **±10.8 %**;
- (b₀ = 0.08, gA = 3.9803, wB = 0.5241, Δ = 1.6149, t_p = 8.998) at ±7.15 %.

The aux on every port is M = 46, L_m = 20, L_s = 1.6, L_e = 40.

Results:
- **Sampled:** 801/801 devices have every slack > 0. The tightest is A's MARK end versus FIRE (0.020 to 0.022). The readout slacks are 2.5 at 10.8 % and 0.11 at 7.15 %.
- **Event-exact:** at 17 devices per box, including the two constructed corners "latest knocked reopen" and "earliest unknocked reopen":
  - α→β gives exactly 1.000000 knock with Δz = 0, and the probe fires twice;
  - β→α gives Δb = 0, and the probe fires once (with one whole probe knock).
- **Beyond 1/9:** at ±11.5 %, a device with m_mark(1−ε) < m_silent(1+ε) gives Δb = 0 in α→β. The probe cannot tell the orders apart.

If instead the outcome is read through B's z (B learning, a one-dose readout flip), Theorem A applies again (≤ 8.139 %).

## 3. Task 3: the M2 ceiling under the per-device statement (`yield3.py` → `yield3.txt`)

**Theorem A was already per-device.** Its μ = 1/8000 is relative to each device's own G*, and it is attained.

**Does it still bind? Yes, if every device of a convex box must satisfy `OwnMargin`.** Fix a bounded (k, S). Its score/threshold is continuous in θ, and the levels min(z₀ + jd, ln C) are continuous even where ownK jumps. If two devices disagreed, the segment between them would contain a device at the threshold exactly, which breaks `OwnMargin`.

So "devices differ in which lessons fire" is impossible for all devices at once: they must share the table on every bounded state. And by §2, native G-based competition needs a reachable flip. So **competition on every device of the box ⇒ ε ≤ 8.139 %**.

**What replaces it, if devices may realise different systems** (Lean `device_realises_own_system` and `device_dichotomy`, with per-device calibration of the curriculum):

| design | ε | `OwnMargin` holds | own system has a flip (native competition on that device) | own table = centre table |
|---|---|---|---|---|
| nominal 3-port grid | 0.3 % | 100 % | 100 % | 81 % (port-1 cap-count ambiguity) |
| nominal | 10 % | 99.6 % | 99.6 % | 4.0 % |
| nominal | 20 % | 99.6 % | 99.6 % | 0.4 % |
| design A cell | 10 % | 100 % | 99.9 % | 87.5 % |
| design A cell | 20 % | 100 % | 78.9 % | 52.5 % |

(4,000 devices per row.)

- **M2 has no ceiling per device.** Failures are only the 1/8000 slabs around each device's own threshold, about 0.4 % of devices for the 3-port grid and ≈ 0 for one port, at any width.
- **8.139 % is replaced by three things:**
  1. a **yield**: the measure of those slabs;
  2. the hypotheses that the Lean statement still takes from M1: `PhysicalBox` (ε ∈ {3/1000, 1/10}), the `BatchConfig` threshold windows, and the b band; plus law orderings such as m_mark > m_silent, which gives 1/9 for knocks;
  3. **the loss of device-independent function.** At 10 %, only 4 % of nominal devices share the centre table, so a fixed curriculum or compiler (`NetMatch` to a fixed Net) needs per-device calibration. Requiring the same function on all devices brings back Theorem A for the outcomes that function uses: Lemma C-type ceilings of 5.04 % for a readable in-cell race and 8.139 % for any flip.

## Scripts (this folder; `PYTHONPATH=../wide-box`)

| script | role | output |
|---|---|---|
| `task1.py`, `sim2.py task1` | commutation enumeration; creep example, event-exact | `task1.txt`, `sim_task1.txt` |
| `law2.py` | Theorem A, readable/formal race ceilings, knock law limit | `law2.txt` |
| `cellcheck.py` | exact certificate of a cell's discrete system for any lesson family | (library) |
| `race_search.py`, `race_cert.py` | race design search; final designs, ε* | `race_readout.txt`, `race_formal.txt`, `race_cert.txt` |
| `comp.py`, `comp_opt.py`, `comp_final.py` | composition-race certificate, aux/t₀ optimisation, ε* | `comp_final.txt`, `comp_final.json` |
| `temporal.py` | knock-race certificate and ε* vs b₀ | `temporal.txt` |
| `validate2.py` | 801-point sampled validation (`R`, `F`, `comp`, `temp`) | `val_*.txt`, `val_*.json` |
| `sim2.py` | event-exact validation at worst and constructed devices | `sim_*.txt` |
| `fail.py` | event-exact failures beyond each ceiling | `fail.txt` |
| `yield3.py` | per-device `OwnMargin` / flip / same-table yields | `yield3.txt` |


The per-point validation JSON files (`val_*.json`) are not committed; `validate2.py` regenerates them, and the `val_*.txt` summaries are included.

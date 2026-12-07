# Widening the tolerance box of the native bridges by design (law fixed)

Starting point: `dichotomy/native-robustness/`
(copied: `pcell.py`, `ana.py`, `t1_ana.py`, `t4.py`). The law is kernel-R `model/CELL.md`; no repository was modified.

**Headline.** The best certified half-width is **ε = 7.76%** (design A; analytic optimum of the design class 7.79%).
M1, per-device M2 and M4 (depth 4, 2-input coincidence cells) all hold at ±1%, ±3% and ±7.75%.
**±10% is impossible for any design**: per-device M2 has a law-only ceiling at **ε_A = 8.139%** (Theorem A below).
M4 at depth 4 is the constraint that binds first, at 7.79%.

## 0. What is law and what is design (reading of CELL.md)

| class | parameters | CELL.md wording |
|---|---|---|
| **Law (centre fixed)** | a = ln 4, κ = 1/2, r = 1/10, r_m = 1/40, actuation factors 8 and ½, b_max = 1.1, energy pump, canonical pulse shape | "Fixed constants" |
| **Law (centre fixed)** | q_fire, q_fast, q_reopen, m_mark, m_silent, m_error, m_ready | "fixed charge thresholds" in `Parameters.thresholds`; the finite-chain theorem uses the nominal values |
| **Design** | per port and per cell: C_i, L_m,i, L_s,i, L_e,i, M_i | "The five per-port parameters are chosen independently for each cell and port" |
| **Design (initial state)** | initial gains g0_i, initial b0 and the b operating range | listed as "nominal initial …" values |
| **Design (protocol)** | wiring, fan-in ≤ 3, which cells learn (cap = g0), curriculum (which subsets and dose counts), source schedules, delays, intra-lesson skew, lesson spacing | "supplied by each experimental protocol" |

As in the earlier study, **all 41 constants**, law and design alike, are fabrication-perturbed independently by ±ε around their centres.

One consequence matters for the bound: the dose d = 8(m_error − m_ready) and the G* parameters (q_fire, r, a, κ) belong to the law. If the thresholds were per-port design, Theorem A's ceiling would move.

## 1. Mechanisms of the ±10% failures of the nominal design (`mech.py` → `mech.txt`)

Exact box extremes are computed from monotonicity, using corners for the aux closed forms and (a, κ).

**(a) Partial b dose (FIRE inside a MARK window).**

slack_a = L(G_max) − [skew + MARK_end_max], with:
- L(G) solving G·h(L) = q_fire − r;
- MARK_end = u0 + ln(m_mark/m_silent)/L_m, where M·h(u0) = m_mark − r_m.

At nominal, G_max = 3C = 12, so L = 0.057 against MARK_end = 0.040: slack 0.017.

| ε | L_min | MARK_end range | slack, skew 0 | slack, skew 0.01 |
|---|---|---|---|---|
| 0.3% | 0.0565 | [0.0392, 0.0408] | +0.016 | +0.006 |
| 3% | 0.0516 | [0.0324, 0.0481] | +0.004 | −0.007 |
| 10% | 0.0409 | [0.0166, 0.0697] | **−0.029** | −0.039 |

- Zero crossing: ε = 3.77% at skew 0, 3.55% at skew 1e-3, 1.56% at skew 1e-2.
- At the worst ±10% corner, L drops by 28% (C +10%: −0.0055; q_fire −10%: −0.0067; a +10%: −0.0053).
- MARK_end grows by 74%. The dominant term is ln(m_mark/m_silent): m_mark +10% adds +0.0106 and m_silent −10% adds +0.0094. M, L_m and a each move it by only about 0.002.
- **The cause is a large G_max (three capped ports at C = 4) set against the threshold ratio m_mark/m_silent. This is design-curable** with lower caps, a larger M and a larger L_m.

**(b) Partial z dose (near-threshold FIRE after ERROR onset).**

slack_b = ERROR_start_min − F_max.
- ERROR_start = MARK_end + ln(m_silent/m_error)/L_s, with range [0.904, 1.341] at ±10%.
- ERROR_start_min falls below 1 for ε > 4.85%.
- F_max approaches 1 (the pulse end) once M2's margin is lost: L(G*(1+x)) = 0.999, 0.935 and 0.852 for x = 1/8000, 1% and 3%.
- So (b) needs two things together: M2 margin lost (ε > 0.81%) and the nominal L_s (ε > 4.85%).
- **Design-curable**: give lower L_s and keep the firing states away from G*.

**(c) M2.**
- The nominal grid (g0 = .3/1.2/.3, C = 4, all subsets, all lesson words) keeps a per-device margin ≥ 1/8000 only up to **ε = 0.809%**.
- Port 1's level k = 2 sits 0.4% under its cap, so the cap count already becomes box-dependent at ε = 0.076%.
- At ±10%, G* ∈ [1.326, 1.949], a ratio of 1.47. One dose multiplies the gain by e^d, with d ∈ [0.450, 0.770]. This combination is **law-limited**: see Theorem A.

**(d) M4.** A 2-input AND with each input silent alone needs ρ(S) ≥ R*(1+ε)/(1−ε)·(1+μ)², where:
- ρ(S) = max_t[H(t) + H(t−S)]/h(1) ≤ 2;
- R* = G*max/G*min.

Required ρ is 1.19 at 3% (S ≤ 3.30) and **1.80 at 10%** (S ≤ 0.55). The nominal layer-1 spread at 10% is 0.96, so **even layer 2 fails** under exact corners.

## 2. Law bounds (Task 3)

**Theorem A (M2 learning ceiling).** Suppose some subset S is silent at a reachable state k and fires at the state k′ reached after one more silent lesson. Then the per-device margin μ over the box requires

  e^{d_min(ε)}·(1−ε)/(1+ε) ≥ (1+μ)²·G*max(ε)/G*min(ε),

where d_min = 8(1−ε)(0.1(1−ε) − 0.025(1+ε)) and G* = (q_fire − r)/h(1; a, κ). With μ = 1/8000 this gives **ε ≤ ε_A = 0.081392**.

*Proof.*
1. From rest, the READY equation is linear: q − r = Σ g_i H(t − s_i). For zero skew, h is increasing on [0, 1] (its peak is at u* = ln(a/κ)/(a − κ) = 1.15 > 1). So the cell fires iff G_S ≥ G*(θ).
2. One lesson adds at most one dose per port. The dose is d_i = 8(m_error,i − m_ready,i) by the CELL.md full-dose identity, and cap projection only lowers it.
3. Each level is min(g0·e^{kd}, C), so G_S(k′) ≤ e^{max_i d_i}·G_S(k) pointwise in θ.
4. The parameters of G_S split into three disjoint groups: {g0, C} (design), {kz, m_error, m_ready} (dose) and {q_fire, r, a, κ} (G*). Each is perturbed independently in the box.
5. G_S is homogeneous of degree 1 in {g0, C}. Take θ₂ = (g0 and C at (1−ε), every d_i = d_min, G* parameters at their maximum), and θ₁ = (g0 and C at (1+ε), d_min, G* parameters at their minimum).
6. Then G*max(1+μ) ≤ G_S(k′; θ₂) ≤ e^{d_min}·G_S(k; θ₂) = e^{d_min}·(1−ε)/(1+ε)·G_S(k; θ₁) ≤ e^{d_min}·(1−ε)/(1+ε)·G*min/(1+μ). ∎

**Corollaries.**
- If every lesson word is admissible, any cell with a learnable fire contains such a single-lesson flip. Along the lesson path to the firing state, S is presentable at every state. So **no design satisfies per-device M2 at ±10%**.
- Per-device margins over a convex box are equivalent to a θ-independent outcome table with margin μ. If two devices disagree on a pair, the segment between them contains a device with G = G* exactly, by the intermediate value theorem.
- Theorem A is attained: g_i = G*min/((1+ε)(1+μ)) with one-dose flips.

**Lemma B (AND ceiling, law only).**
- Single input silent requires w(1+ε)·h(1) ≤ thr_min/(1+μ).
- Both inputs firing at skew S requires ρ(S)·w(1−ε)·h(1) ≥ thr_max(1+μ).
- Together: ρ(S) ≥ R*(1+ε)/(1−ε)·(1+μ)². Since ρ ≤ 2, ε ≤ 11.81% even at zero skew.
- With depth, the input spread grows by the AND latency spread, which is set by the law ratio range [2(1−ε)/(1+ε)/R*, 2].

**M4 ceiling for this architecture** (2-input coincidence cells, no clock; `edge.py`, `edge2.py`).

At fixed ε, every margin other than the silent-side ones improves monotonically with g0 and w:
- both-input margins grow with w;
- latency spreads L(cx) − L(cy) shrink as c grows.

So the optimum puts every silent margin at exactly μ, i.e. g0 = w = G*min/((1+ε)(1+μ)). The learning cap is optimal at C = g0·e^{d_min}: it clips the fast side without weakening the slowest fire. A lower cap is worse (checked: 7.53%).

| depth | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| ε*, one-port-flip learning cells (A class), cap = g0·e^{d_min} | 8.139 (M2) | 8.139 | 8.139 | **7.789** | 7.395 | 7.016 |
| same, without cap | 8.139 | 8.139 | 8.041 | 7.641 | 7.252 | 6.865 |
| 3-port cells, all 7 subsets (B class) | 8.139 | 8.139 | 7.820 | **7.393** | | |
| 2-port cells, all subsets | 8.139 | 8.139 | 7.900 | 7.478 | | |

**One M1 slack was missing from the earlier study and is needed: ERROR onset after pulse end.**

In a *silent* run, if a port's ERROR starts while any pulse of the lesson is still active (t < 1 + skew), z grows while current is still entering q. A near-threshold silent state can then cross q_fire late, after a partial z dose.

The event-exact simulator found this in a first version of design B at ±10%: ERROR onset 0.915, a singleton at k = 0 fired at the end of its pulse after a 0.32-dose z write, and the closed-form G-rule said silent. The slack es_min − (1 + skew) > 0 is now part of every certificate and sample, and design B was re-optimised with it (L_s 2.0 → 1.72).

**M1 is not law-limited below ε_A.**
- This includes fire latency against the end of the MARK window at threshold. MARK_end is designable through M and L_m, within the CELL.md work bound < 500. G_max is designable through caps. ERROR onset is designable through L_s.
- With the aux design re-optimised at ε = 8.13% and **b up to b_max**, all M1 slacks, including ERROR-after-pulse, stay ≥ 0.166 (A) and ≥ 0.0515 (B) (`m1opt_A_0813.txt`, `m1opt_B_0813.txt`).
- The only law-fixed piece is reopen − F ≥ ln(q_fire/q_fast)/a + ln(q_fast/q_reopen)/b. It binds only if b is allowed up to b_max; it disappears if the b band is limited to [0.07, 0.1].

## 3. The designs (`design.py`)

Both designs use the same learning principle: one dose flips a **singleton** from silent to FIRE. Every subset of ≥ 2 ports fires from birth, with Δz = Δb = 0. A dosed port never receives another dose, because every subset containing it fires. The cap count is therefore 1 for every θ.

| | A ("widest") | B ("batch", all 7 subsets) |
|---|---|---|
| learning cell | 1 port used (or singleton lessons only) | 3 ports, every S ⊆ {0,1,2} |
| g0 (each port) | 1.287 | 1.302 |
| C (learning port) | 2.084 (= g0·e^{d_min}) | 2.121 |
| M, L_m, L_s, L_e (learning ports) | 46, 20, 1.72, 9.4 | 55, 33, 1.72, 15.6 |
| CELL.md work bound at box max | 358 < 500 | 480 < 500 |
| AND cells | ports 0,1: w = C = 1.287; nominal aux; third port unused | w = C = 1.302 |
| skew within a lesson | n/a | ≤ 1e-3 |
| b range | [0.07, b_max]; spacing ≥ reopen + aux cycle (≈ 15 at b = 0.07) | same |
| certified ε* (exact extremes, `certify.py`) | **7.758%** | **7.361%** |

Notes on the design choices:
- Non-learning AND ports with C = g0 may creep up to C(θ) ≤ w(1+ε). This stays inside the worst-case range already used, so no extra margin is needed.
- Compared with nominal, the main changes are: caps lowered from 4 to about 2.1, which keeps the fastest fire 8.5× slower than at G = 12; MARK shortened (larger M and L_m); SILENT lengthened (L_s 1.96 → 1.7–2.0); ERROR stays short.

## 4. Validation: nominal + 600 uniform + 200 corners per box, closed-form engine (`validate.py` → `val_*.txt`)

M4 sampling draws every AND cell independently from the 801 devices and takes the worst over them, as in t4b.

| design / box | M1 min slack (b / z-pre / z-post / arrival / readmit / ERROR-after-pulse) | M2 min per-device margin; table flips | M4 layer-4 margins (single / both) | verdict |
|---|---|---|---|---|
| A ±1% | .438 / .694 / .872 / .465 / .358 / .212 | 0.179; 0 | .218 / .532 | all hold |
| A ±3% | .390 / .584 / .739 / .420 / .309 / .165 | 0.130; 0 | .149 / .375 | all hold |
| A ±7.75% | .301 / .212 / .466 / .336 / .200 / .061 | 3.5e-4; 0 | 3.5e-4 / .0051 | **all hold** |
| A ±10% | .266 / .101 / .393 / .304 / .151 / .015 | 5.2e-3 sampled, **38 flips** | layer 2 single **−0.063**; layer 3: a coincident pair is silent | **M2 and M4 fail** |
| B ±1% | .088 / .702 / .565 / .109 / .293 / .204 | 0.169; 0 | .204 / .440 | all hold |
| B ±3% | .079 / .594 / .441 / .101 / .245 / .157 | 0.120; 0 | .136 / .292 | all hold |
| B ±7.35% | .062 / .286 / .174 / .087 / .147 / .062 | 4.5e-4; 0 | 4.5e-4 / .0047 | **all hold** |
| B ±10% | .056 / .145 / .032 / .085 / .091 / .008 | 7.8e-4 sampled, **66 flips** | layer 2: a coincident pair is silent | **M2 and M4 fail** |

**Sampled vs exact.** The sampled worst margins coincide with the exact corner values (single-input margin 3.5e-4 at A ±7.75%; layer-4 both-input margin 0.0051 in both). At ±10%, sampling finds no device below 1/8000, but the outcome flips prove zero-margin devices exist (convexity). The exact M1 slack of the redesigned B at ±10% is negative for z-post (−0.149, with b at b_max). This is conservative (F_max = 1) and follows the M2 loss.

**Event-exact validation** (`sim.py` with `pcell.py` → `sim_*.txt`). Runs cover the worst point for each of the 6 M1 slacks, the worst M2 point and 4 random points. Each covers the full reachable grid × all subsets × skews {0, 1e-3} × b ∈ {0.07, b0, b_max}. AND cells were run at the worst devices of each layer, at that layer's input spread, in both orders, and with a single input.
- **A ±7.75%:** 66 runs; **B ±7.35%:** 7,392 runs.
  - 0 violations; dose error ≤ 1e-15; 0 G-rule mismatches; |F_sim − F_ana| ≤ 1e-11; min E ≥ 96.2.
  - AND cells fire at the analytic dates (to 1e-6) at S = 0.53 / 0.79 / 1.06 (A) and 0.69 / 0.93 / 1.18 (B). Single inputs stay silent; dz = 0.
- **±10%:** learning cells show no dichotomy violation in the sampled worst points. At ±10%, A's layer-2 worst single-input device **fires on one input** (event-exact), confirming the M4 failure.
- **Constructed adversarial device** (`adversarial.py` → `adversarial.txt`): the minimum silent margin combined with the earliest-ERROR aux corner.
  - At ε*, the singleton stays silent with a whole (cap-clipped) dose and db = 0.
  - At ±10% the undosed singleton *fires* (G*/g0 − 1 = −0.063 for A, −0.074 for B): a direct M2 failure.

## 5. What limits ε

1. **Per-device M2: law ceiling 8.139%** for any design with a learnable fire (Theorem A). One dose multiplies G by at most e^{d_min} = e^{0.523} at 8%. Meanwhile G* varies by 1.25 and the gains by (1+ε)/(1−ε).
2. **M4 at depth 4 binds first: 7.79%.** The weakest learned fire sits just above threshold, so its latency approaches 1. Layer-1 spread [0.34, 0.86] plus about 0.26 per AND layer reaches S = 1.06 at layer 4. There, ρ(S) only just meets R*(1+ε)/(1−ε) (Lemma B). A clocked or re-timing third port is the only escape, and it is outside "2-input coincidence".
3. **M1 is not binding** with the redesigned aux: slacks ≥ 0.06 at ε* (the tightest are ERROR-after-pulse and the MARK end in B), and still ≥ 0.05 at 8.13%.

The price of the wide box is restricted learning:
- learning is singleton-only; a batch lesson with |S| ≥ 2 always FIREs;
- the extreme designs have no genuine pair learning;
- curricula restricted to presenting a subset only after several doses are the only way around Theorem A, and they forfeit "all lesson words admissible".

## Scripts

All scripts are in this folder. Run them from here with numpy and scipy. The per-point validation JSON files (`val_*.json`, about 0.9 MB each) are not committed; `validate.py` regenerates them, and the `val_*.txt` summaries are included.

| script | role | output |
|---|---|---|
| `law.py` | G*, d ranges; Theorem A and Lemma B ε | `law.txt` |
| `mech.py` | Task 1 mechanisms, nominal design | `mech.txt` |
| `chain.py`, `edge.py`, `edge2.py` | exact depth-D M4 chain, edge-design optimum | `edge.txt`, `edge2.txt` |
| `aux.py`, `m1opt.py` | M1 aux slacks, aux-design optimisation | `m1opt_*.txt` |
| `m2search.py` | multi-port M2 design search, all subsets and lesson words | `m2search.txt` |
| `design.py`, `certify.py` | designs A and B; exact certificate and ε* bisection | `certify.txt` |
| `adversarial.py` | event-exact check at the constructed worst silent device | `adversarial.txt` |
| `validate.py` | 801-point sampled boxes | `val_*.txt`, `val_*.json` |
| `sim.py` | event-exact validation | `sim_*.txt` |

# M3 bridge: a fan-in-3, θ ≤ 1 gadget for Goldreich's function and for every circuit

**Status: proved.** Nothing is left as a `sorry`. Every module builds with `warningAsError = true`, and `lake build` runs `Audit.lean`'s `#audit_project`. The audit now covers the three new modules. Every declaration of every audited module depends only on `propext`, `Classical.choice` and `Quot.sound`. What is still open is recorded as two named `Prop`s in `NativeGadgetScaffold.lean`: `M2CellMatch` and `M4Coincidence`. The theorems there take them as explicit hypotheses. **Note:** `M2CellMatch` as stated quantifies over every reachable state, including non-admissible orders, and is false for native cells (e^dose < 2), so `native_keys_iff_preimage` here is vacuous for them. The follow-up proves the restricted form `M2CellMatchOn … AdmPair` along admissible histories.

**Build.** `lake build` in `learning-manufacture/lean` compiles every module with warnings as errors and runs the audit: 4978 declarations, only `propext`, `Classical.choice` and `Quot.sound`. The audit step takes about 11 minutes and about 7 GB of memory.

| File | Content |
|---|---|
| `NativeCells.lean` | The native fragment `Net.NativeCells`; unfolding lemmas for θ = 0 and θ = 1 cells; the **cell decomposition** `Net.step_eq_cell`; `nativeCells_embed` (ports ↪ `Fin 3`); `card_port_le`. |
| `NativeGadget.lean` | The gadget `NativeGold.net P S` and its full run analysis, the key equivalence, `nativeCells`, the circuit compiler and `goldEmbedding`. |
| `NativeGadgetScaffold.lean` | The M2/M4 interface: `M2CellMatch` and `M4Coincidence` as named Props; `transfer_step`, `transfer_run`, `gadget_cells_M2_shape` and `native_keys_iff_preimage` are proved from them. |

## 1. The native fragment (`NativeCells.lean`)

```lean
def Net.portsOf (c : Fin n) : Finset Port := univ.filter fun p => N.owner p = c
def Net.NativeCells : Prop :=
  ∀ c, (N.portsOf c).card ≤ 3 ∧ (N.threshold c = 0 ∨ (N.threshold c = 1 ∧ N.cap = 1))
```

This is exactly what M2 matches:
- θ = 1 with cap 1 (`netMatch_one`, which allows native K > 1);
- θ = 0 with any cap (`netMatch_zero`, a cell that never writes);
- at most 3 ports.

`one_dose_cap_fires` excludes cap-1 cells with θ ≥ 2. Because `Net` has one uniform cap, cap = 1 is required as soon as one θ = 1 cell exists.

**Cell decomposition (`Net.step_eq_cell`, proved for every `Net`).** Take a port `p` of cell `c`. One lesson `L` of the whole network acts on `p` exactly as one lesson of M2's single cell `cellNet (portsOf c) θ_c C` would. That single cell starts from the state `g` restricted to `c`, and its lesson is the pulsed set of `c` in `(g, L)`. Here `cellNet` is M2's definition, re-declared verbatim over an arbitrary port type. So a multi-cell `Net` is a family of one-cell `Net`s that are coupled only through their pulsed sets. `nativeCells_embed` relabels each cell's ports into M2's `Port = Fin 3`.

## 2. The gadget design (`NativeGadget.lean`)

**Why the old minterm cannot be re-wired.** With θ ≤ 1, a cell fires iff some pulsed port is at its threshold. So within one lesson every cell computes an OR of lines, filtered by the gains, and no AND is possible by firing. The only non-monotone operation is the **write**: a pulsed port of a *silent* cell gains a dose. The gadget therefore computes AND by **inhibiting a write**. The gain written that way is read in a later lesson, and the same lesson erases it.

```
 lines a_i b_i c_i w                race R(i,v)   θ=1  rL←lit(i,v)  rC←c_i  rW←w        (3 ports)
                                    U'(j,y)       θ=0  ←R(S_j2,¬y2) ←R(S_j3,¬y3) ←R(S_j4,¬y4)
                                    U (j,y)       θ=0  ←R(S_j0,¬y0) ←R(S_j1,¬y1) ←U'(j,y)
 line d ───────────► dP ┐
                        ├ D(j,y)    θ=1  detector; dQ is the inhibitor (trained to 1 before E)
 U(j,y) ───────────► dQ ┘
 D(j,y) ──► zM ──► T(j, P_j(y), leaf (30+y)/2)    binary OR trees, θ=0, 31 nodes per (j,v)
 T(j,v,root) ──► oZ(j,v) ┐
 line e ───────► oE(j)   ┴ O(j)     θ=1  readout (oE is a guard, filled by the first lesson)
 (y ranges over Fin 32, read as the 5-bit word dec y)
```

**Lessons.**
- `pair i v = {lit(i,v), c_i, e}`.
- `E = {all a_i, b_i, d, e, w}`.
- `R = {d}`.
- `F = {w, e}`.

**Interface (`Admissible`).** `E` comes only after every pair has been presented twice. `R` and `F` come only after some `E`. A **key** for `post y` is an admissible history that contains `R` and `F` and ends at `post y`.

**Run analysis (every step is a proved theorem).**
- **Pairs before `E`** (`step_pre`). The race works as in `OrderGoldreichL`: `x_i` is the first letter. The inhibitor `dQ(j,y)` is filled the first time `U(j,y)` fires, which is the second presentation of a bit of `S j`. The guard `oE` is filled by the very first lesson. Nothing else moves. This needs no hypothesis on `S`; the old gadget needed non-constant tuples.
- **`E`** (`step_E`).
  - `R(i,v)` fires iff `x_i = v`.
  - `U(j,y)` fires iff `y ≠ x∘S_j` (`fires_U_E`).
  - `D(j,y)` is therefore silent only for `y = x∘S_j`, so exactly `dP(j, x∘S_j)` is written.
  - The losing `rL` and `rW` ports are filled.
  - `O` is held by its guard.
- **`R`** (`step_mid`). The race is silent.
  - `D(j,y)` fires iff its `dP` holds a dose, i.e. iff `y = x∘S_j`.
  - The tree is an OR (`fires_tree`, `fires_root`), so `T(j,v,root)` fires iff `P_j(x∘S_j) = v`.
  - `oZ(j, f(x)_j)` is written.
  - Every other `dP` is written, which erases the minterm.
- **`F`** (`step_mid`, `step_out`). The winning `rW` ports are filled, which erases `x` from the race cells.
- **Public state `post y`**: every learning port is 1 except the losing readout port `oZ(j, ¬y_j)`. It depends only on `y` (`post_inj`).
- **Stability.** `post y` is fixed by every lesson (`step_out`). Between `E` and `R` the state is fixed by pairs and by `E`. `F` may come before or after `R` (`run_mid`, `run_out`).

## 3. Statements proved

**Key equivalence for arbitrary per-output predicates and arbitrary wiring.** There are no hypotheses on `S`.
- `soundness`: `Admissible h → R ∈ h → F ∈ h → final P S h = post (GoldLocal.f P S (xOf h))`.
- `final_hiding`.
- `realisable x`: `honest x` (each pair twice with letter `x_i`, then `E, R, F`) is admissible, contains `R` and `F`, has `xOf = x`, and ends at `post (f x)`.
- `honest_length`: `2n + 3`.
- `key_gives_preimage` (the extractor is `xOf`, linear) and `preimage_gives_key` (the encoder is `honest`, linear).
- `keys_iff_preimage`: `(∃ h, IsKey P S y h ∧ xOf h = x) ↔ f P S x = y`.
- `key_iff_sat`: `(∃ h, IsKey P S y h) ↔ HardHalf.goldCSP P S y` is satisfiable. This is the **same CSP** as the old gadget's `HardHalf.key_iff_sat`, so `HardHalf.gold_width_lower_bound` applies verbatim to certificates of native unforgeability.
- `gold_key_iff_sat`: the Goldreich instance, with predicate `xorAnd` on every output.
- `converse_transfer`: as in `HardHalf`.

**Circuits (HardHalf's compiler, `C.chkP`, `C.chkS h2`).**
- `circuit_keygen`, `circuit_key_inverts`, `circuit_transfer`.
- `goldEmbedding C h2 : Universal.Embedding (natSys C.chkP (C.chkS h2)) (fun h => Admissible h ∧ R ∈ h ∧ F ∈ h) C`. This is the analogue of `Universal.goldEmbedding`.
- `goldEmbedding_props`: both transfer inequalities, and the exact key ↔ preimage correspondence.

**Native fragment.** `nativeCells : (net P S).NativeCells`.

**Size (`size_bound`).**

| | old `GoldLocal.net` | new `NativeGold.net` |
|---|---|---|
| cells | 2n + 35m | **2n + 159m** (proved: `size n m = 2n + 159m`) |
| ports | 4n + 194m | 6n + 351m (counted by hand; proved bound: ≤ 3·(2n + 159m)) |
| max fan-in | 32 | **3** |
| θ | {0, 1, 5} | **{0, 1}**, cap 1 |
| key length | 2n + 1 | 2n + 3 |

Per output, the new gadget has 32 `U'`, 32 `U`, 32 detectors, 62 tree nodes and 1 readout. The blow-up is linear, a factor below 4.6 in cells. Through HardHalf's compiler, a circuit with `G` gates gives `n+G` race bits and `G+m` outputs: `2(n+G) + 159(G+m)` cells.

**Logic depth** (requested by the coordinator). Depth is counted in non-learning (θ = 0) cells between two learning cells within one lesson.
- In `E`: race → `U'` → `U` → `D`, so depth 2, with 3-input cells.
- In `R`: `D` → 5 binary tree levels → `O`, so depth 5, with 2-input cells.

The widest tolerance box found in simulation was checked at depth 4, so the tree is one level too deep. Two alternatives were not done:
- a 3-input bottom level, which gives depth 4 but uses 3-input cells;
- a re-timing lesson in the middle of the tree.

`U'` and `U` could be split into binary cells (depth 3 in `E`).

## 4. Connection to M2, and what M4 must provide (`NativeGadgetScaffold.lean`)

**Proved.**
- `gadget_cells_M2_shape c`: every cell's ports embed into `Fin 3`. The cell is either θ = 1 with cap = 1 or θ = 0. Every network lesson acts on it as `cellNet θ_c 1` presented with its pulsed set (`pulsedSub`).
- `Net.transfer_step` and `Net.transfer_run` (for any `Net`): take a native network outcome `Phys` and native per-cell systems `D` (M2's `LessonSys.step`, relabelled). If they satisfy
  - `M2CellMatch N D K`: at every reachable state and lesson of `K`, `D c` steps like `cellNet θ_c C` on the pulsed set of `c`; and
  - `M4Coincidence N D Phys K`: at every reachable state and lesson, `Phys` restricted to cell `c` equals `D c` presented with exactly the synchronous pulsed set of `c`,

  then `Phys = N.step` lesson by lesson, and along every history over `K`.
- `native_keys_iff_preimage`: under the same two Props on the gadget's curriculum, a physical admissible history with `R` and `F` reaches `post y` iff its race input is a preimage of `y`.

**Named obligations.**
1. **`M4Coincidence`.** This is the timing between cells, and it is genuinely open. Every upstream FIRE that the synchronous `Net` counts must reach the cell inside its coincidence window, and no other pulse may. Concretely, for this gadget:
   - depth 2 in `E` (3-input cells), depth 5 in `R` (2-input cells);
   - at most 3 ports per cell;
   - the clean lessons the guard needs, e.g. `oE` must arrive with or before any `oZ` in pair, `E` and `F` lessons.
2. **`M2CellMatch` at the occurring pairs.** M2's `NetMatch.step_eq` gives it when the pulsed set lies in the cell's family `A` and the state is ≤ cap. The score inequalities have to be checked per cell type. The occurring (state, pulsed set) pairs are worked out by hand from the run analysis; they are not formalised as a theorem. Here `r = e^dose ≈ 1.82` and `a, c, q, …` are the birth gains `e^{z0}`.

   | cell | pulsed sets that occur (state) | feasible? |
   |---|---|---|
   | race `R(i,v)` (rL, rC, rW) | `{rL,rC}` at (0,0) silent, (0,1) and (1,1) fire; `{rC}` at 0/1; `{rL,rW}` at (0,0) silent, (1,0) and (1,1) fire; `{rW}` at 0/1 | **yes, even blanket `netMatch_one`**: `a = 1`, `c = w = 2`, `thr ∈ (3, 3.64]` |
   | detector `D` (dP, dQ) | `{dQ}` at 0/1; `{dP,dQ}` at (0,1), (1,1); `{dP}` at 0/1 | **reachable form only**: `a = q = 1`, `thr ∈ (1, 1.82]`. Blanket `NetMatch` (all bounded states) needs `a+q < thr ≤ r·min(a,q)`, which is impossible for `r < 2`. |
   | readout `O` (oZT, oZF, oE) | `{oE}` at 0/1; `{oE}∪…` with oE = 1; `{oZ_v}` at 0/1; `{oZT,oZF}` with one at 1 | reachable form only; same reason as `D` |
   | θ = 0 cells | anything | `netMatch_zero`: `thr ≤ e^{z0}` on every port |

   So M2 must be applied in its reachable-state form. M2's own `runFrom_agree` / `reach_agree` already work on an invariant set; only the statement of `NetMatch` quantifies over all bounded states.

   **Design consequence, found here.** The old two-cell race of `OrderGoldreichL`/`HardHalf`, with ports `rL, rC` and `E` pulsing `{rL}` alone, is not natively realisable even in the reachable form. The cell would need `a + c < thr ≤ min(r·a, r·c)`, which is impossible for `r < 2`. That is why the race cell here has the third port `rW` (line `w`, in `E` and in the erasure lesson `F`): no lesson pulses `rL` alone.
3. **Inherited from M1/M2** and unchanged: rest, spacing, the b band, same-date batches. Native competition lessons that write (the race's 2-port pulsed sets `{rL,rC}` are of this kind) set the tolerance box for competition; see `dichotomy/native-robustness/`.

## 5. What remains

- **M4**: prove `M4Coincidence` for this gadget, i.e. finite coincidence-window certificates at depth 2 (`E`) and 5 (`R`). Alternatively reduce `R`'s depth to 4.
- **M2 refinement**: restate `NetMatch` on an invariant set of (state, lesson) pairs, then check the `D` and `O` score windows above for the device box. This is a small change to M2: its agreement lemmas already take an invariant.
- **Formal table of occurring pulsed sets**: section 4's table is derived by hand from the run analysis; it is not a Lean theorem.
- **Not proved here**: polynomial-time statements about the maps. They are evidently linear: `honest` has length `2n+3` and `xOf` is one pass.

## The honest shape and the interface (discrete model)

| File | Content |
|---|---|
| `NativeHonest.lean` | `HonestShape`, `AdmissibleH` (prefix-closed, contains every honest key); `keysH_iff_preimage`, `keyH_iff_sat`, `keyH_iff_key`; `native_keysH_iff_preimage` (under the scaffold's M2/M4 hypotheses, with the same caveat on `M2CellMatch` as above); `admissible_post`: on every admissible history, complete or not, a final `post y` has `y = f (xOf h)`. |
| `NetFront.lean` | `Net.front`: a network behind a front end, each back-end line driven by a front-end cell and each back-end cell given a garble port. The front end runs alone (`front_step_fr`); with the garble silent the back end runs on the driven lines (`front_step_gd`); with it firing nothing of the back end is written (`front_step_gd_garble`). `step_empty`. `fires_union` and `no_pair_detector`: with thresholds at most 1, firing is an OR of the presented lines. |
| `NativeInterface.lean` | The front end `ifront` (7n + 13 cells, cap 1) and the composite `iface P S`. `iface_step` (one lesson = an abstract machine step), `iface_step_multi` (two or more lines write nothing), `iface_run`, `effective_admissibleH`, `effective_iff` (the interface accepts exactly `AdmissibleH`), `xI_eq_first`, **`iface_post_or_fail`**, `iface_check`, `iface_honest`, `iface_keys_iff_preimage`, `iface_forge_iff_sat`. |

**Scope.** These are statements about the discrete model `Net`. The detector (θ = 2) and the E gate (θ = n + 1) are not native cells, and the garble port raises the fan-in of gadget cells to four, so the composite is outside `NativeCells`. A native interface cannot detect two lines at once by firing (`no_pair_detector`). The native and timed interfaces are not built.

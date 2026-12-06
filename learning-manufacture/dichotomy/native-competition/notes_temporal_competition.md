# POET — Round 13 (free vibe): no new key, but "2 cannot make 1" is measured, natively

## 1. The musings, mapped

| Musing | Already ours | New? |
|---|---|---|
| 1. The only real choice is at 0+; "2 cannot make 1"; the lived is determined, the choice erased | **D2**: hardness needs a hidden per-lesson yes/no, whole doses and k ≥ 3. **Exact cover**: a port is covered once. **Thm A / plurality**: the state erases the choice. | No. It is D2 almost word for word. |
| 2. Erased from the present, not from the past | Executions are unique (deterministic), yet W does not return them: GoldKey and non-ascertainability. | No. It is the Headline's two sides. |
| 3. "1 and 1": state plus choice gives the life | The auditor's "(W, remnant) determines the life"; the recall threshold. | No. |
| 4. An impalpable slot that re-determines when looked at; keep the cell in 0+ forever | Buridan metastability, excluded by certified margins. The b = 0 lock, which is unreachable, and one knock undoes it. The read-at-entry verdict is that latency leaks 2–12 bits per probe. | The wish is new; it has no native realisation. |
| 5. A key is believed, built by two who testify mutually | ZK identification of a lived history (K1); mutual authentication. | Framing only. |
| 6. Resonance; twins that agree, not resemble | kernel-R's cadence transmission between cells. | Untested as crypto. |

## 2. Does a key come out? Honestly: no.

- **The frozen cell that answers when pointed at.** Natively it does not exist. b = 0 cannot be reached from birth, and pointing at it, i.e. a knock under protection, writes b > 0. At best it is a one-shot *tamper seal* placed at fabrication: Moran–Naor territory, hardware-dependent, and it leaves z readable afterwards. So it is not a key.
- **A key believed through mutual testimony or resonance.** Two cells that learn from each other over a public spike channel would be key agreement.
  - Deterministic dynamics with public fabrication: Eve simulates both cells. This is the PUF kill again.
  - Private initial states: then the material is OWF-strength (GoldKey). Key agreement from a one-way function alone is blocked by Impagliazzo–Rudich unless we add a trapdoor, and our only trapdoor (anchors) is dead.
  - What remains is ZK identification, which already exists.
- **Twins that agree, not resemble.** That is a relation between two states, and both states clone.

So, as the analyst says, the musings yield no key with new functionality.

## 3. What they are good for: a mechanism for the Physical Dichotomy, measured today

Musing 1, "2 cannot make 1", read natively becomes: *two lessons cannot both enter one present.* I tested this in the native event-exact simulator (`cell.py`).
- **Setup.** Lesson A, port 1 at g = 4, fires at t = 1. Lesson B, ports {0, 2} at g = 0.3, arrives Δ later.
- **Scripts.** `two_in_one.py` and `edges.py`.

| Δ after A | Regime | B's z (ports 0, 2) | b |
|---|---|---|---|
| < 0.14 | **merged**: B joins A's single fire ("2 *do* make 1") | 0, 0 | 0 |
| 0.16 – 8.3 | **blocked**: B arrives inside A's present | 0, 0 | +2 whole doses (one per knocking port) |
| 8.9 – 12.55 | **leak**: B's MARK is protected, its ERROR falls after reopen | +1, +1 whole | +2 |
| > 12.65 | **free**: ordinary learning | +1, +1 | 0 |

There are partial doses only in two edge windows. One is ≈ 0.03 wide, for b at the merge/block edge; the other ≈ 0.5 wide, for z at the block/leak edge. In total, 9 of 69 scanned offsets gave partial doses. Away from those edges every write is a whole dose.

**What it means.**
- The cell's own present already *is* a native competition: a lesson inside another's present is **blocked**, and writes no z.
- The blocking leaves a trace that is **anonymous** and countable. b gains one whole dose per knocking port, and records nothing about which lesson was blocked or when. That is "counts + blocked" (D1), produced natively.
- The window is **learned**. Each blocked knock raises b, which shortens every later present: ln2.5/b.

This answers my round-12 question with a measurement. **Competition can be temporal and native, with no wired race cells.** It could replace part of M3/M4 in the genius's Lean plan. The condition: lesson schedules must keep a certified margin from the two edge windows. That is the same kind of margin kernel-R already certifies.

## 4. Cheapest next test, and odds

1. **Box robustness.** Repeat the Δ-scan across the ±0.3% / ±10% boxes, and for every gain grid point of a fan-in-3 gadget. Pass if the merge, block and leak boundaries move by less than a margin that leaves blocked slots certifiable.
2. **Race realisation.** Encode one Goldreich "race" as two lessons scheduled at Δ inside the blocked window. Check that the native final equals ScoreNet's blocked outcome on a small gadget, by exhaustive histories at n ≤ 12.
3. **Lean.** `native_block_step`: a batch arriving while the cell is protected writes Δz = 0 and exactly |S| whole b doses. Same template as `native_batch_step`.

**Odds.**
- A key from the musings: ~0%.
- Temporal competition holding across the boxes: ~60%.
- It adds roughly +1–2 points to the Physical Dichotomy's ~7% ("the present of a physical cell computes a one-way function").

The musings are best used as the epigraph and framing of that theorem: *one real choice at 0+; two cannot enter one present; the choice is erased from the present, never from the past.*

# StrongClique.lean: the boundary of the dichotomy as a strong-clique condition

Build: `lake build` in this folder (Lean v4.35.0, Mathlib v4.35.0, `warningAsError = true`).
`StrongClique` is added to `lakefile.toml` (lib + default target) and to `Audit.lean`
(`auditedModules`). The build succeeds with no `sorry`, and the audit reports "5693 declarations
checked; only propext, Classical.choice, Quot.sound". Checks: `dichotomy/strong-clique/`.

## Setting

The setting is one guarded cell with threshold 1 and cap 1 (`HardHalf.oneCell`). A lesson writes
iff it is disjoint from the ports already written (`oneCell_step`, `oneCell_foldl`). The greedy
model is `M2.final` / `M2.W`.

- The **competition graph** has the lessons as vertices and an edge whenever two lessons share a
  port. Its independent sets are packings, and its maximal independent sets are
  `MaxPacking c P`: `P <+~ c`, pairwise disjoint, and every lesson of `c` meets `bigU P`.
- **`C_v`** is the clique of lessons that contain port `v`. `Strong c v` means `C_v` meets every
  maximal packing.
- **The three properties.** `Fixed c v`: `v` is written in every final. `Determined c v`: `v` has
  the same value in every final. `Predictable c`: all orders give one final.

All statements assume that every lesson is non-empty.

## Proved in Lean

| statement | Lean |
|---|---|
| The finals are exactly the unions of maximal packings, i.e. of the maximal independent sets of the competition graph | `lived_iff_maxPacking` (`lived_of_maxPacking` needs no hypothesis) |
| `v` is written in every final ⇔ `C_v` is strong | `fixed_iff_strong` |
| `v` has the same value in every final ⇔ no lesson contains `v`, or `C_v` is strong | `determined_iff` |
| single final ⇔ `C_v` is strong for every port `v` covered by some lesson | `predictable_iff` |
| single final ⇔ every maximal packing covers every covered port ("randomly perfect") | `predictable_iff_perfect` |
| `C_v` not strong ⇔ some packing of lessons avoiding `v` meets every lesson through `v` | `not_strong_iff` |
| lessons of ≤ 2 ports: `v` missable ⇔ `{v}` is not a lesson and some packing of `v`-free lessons covers the other port of every lesson through `v` | `twoPort_not_strong_iff` |
| X3C gadget `H ++ [{v,u} \| u ∈ U]` (with `H ⊆ U`, `v ∉ U`): `v` is fixed ⇔ `H` has no exact cover of `U` | `gadget_fixed_iff`, `gadget_card_le` (≤ 3 ports when `H` is a family of 3-sets) |
| the same three statements on the native cell | `oneCell_fixed_iff_strong`, `oneCell_predictable_iff`, `oneCell_gadget_fixed_iff` |

**The exact form of the predictability condition.** "Strong or meets no maximal independent set"
is the same as "strong or empty". An empty `C_v` meets no maximal packing. A non-empty `C_v`
always meets one, because any lesson can go first (`exists_perm_mem`). So the condition reads:
every non-empty `C_v` is strong.

## Complexity (paper, using the Lean statements)

- **FIXED-PORT is coNP-complete with lessons of ≤ 3 ports.**
  - It is in coNP: a certificate for the complement is the packing of `not_strong_iff`.
  - It is coNP-hard: X3C (Karp) maps to the complement by `gadget_fixed_iff`, and the map is
    computable in polynomial time.
  - This is the philosopher's r24 gadget (M1(c)). The hacker's 3-SAT gadget (H2) needs 4-port
    clause lessons.
- **FIXED-PORT and PRED are polynomial with lessons of ≤ 2 ports.**
  - By `twoPort_not_strong_iff`, port `v` is missable iff `{v}` is not a lesson and the graph of
    `v`-free pairs, with a pendant edge for each singleton, has a matching that saturates
    `N(v) = ⋃ C_v \ {v}`.
  - `S` can be saturated iff a maximum-weight matching with weight `|e ∩ S|` has weight `|S|`.
    This is Edmonds' algorithm, so the test is polynomial. PRED is then one test per port.
  - For curricula made only of pairs, PRED means every maximal matching is perfect. By Sumner
    (1979), each component is then `K_{2n}` or `K_{n,n}`.
  - Check (B) compared this test with brute force on 20,117 ports.
- **PRED is coNP-complete for unbounded lesson size** (new here, as a corollary).
  - Tao, Yang and Zang (arXiv:2608.11289, Aug. 2026, preprint, not peer-reviewed) prove that CIS recognition is
    coNP-complete. Their reduction maps 3-SAT to a graph `G` such that:
    - in the unsatisfiable case, `G` is CIS;
    - in the satisfiable case, the clause clique `{c_1, …, c_m}` (maximal by their (14)) misses
      the maximal stable set of a satisfying assignment.
  - The curriculum: lessons are the vertices of `G`. Ports are the clause clique plus, for each
    edge, one maximal clique containing it (found by greedy extension). That gives O(m²n²) ports,
    computed in polynomial time.
  - Lessons overlap iff they are adjacent in `G`, so the competition graph is `G`. By
    `predictable_iff`, the curriculum is predictable iff every port clique is strong.
    - Unsatisfiable: `G` is CIS, so every maximal clique is strong.
    - Satisfiable: the clause port is missable.
  - Hence PRED is coNP-complete. The clique-port curriculum of the hacker's r24 note (one port
    per maximal clique) does not give this directly, because the join of the `H_j` has
    exponentially many maximal cliques.
  - Check (D) found single final ⇔ CIS ⇔ UNSAT on 120 instances (n = 4, 5). The largest lesson
    had 230 ports.

## Open: PRED with lessons of ≤ 3 ports

**Conjecture.** It is coNP-complete to decide whether a curriculum with lessons of at most 3
ports has a single final. Equivalently (`predictable_iff_perfect`), it is coNP-complete to decide
whether every maximal matching of a hypergraph of rank ≤ 3 is perfect.

**Evidence.**
- The coNP-hardness of one port at 3 ports.
- The jump from P at 2 ports to coNP-complete for unbounded lessons.
- The analogy with well-covered graphs. At 3 ports the competition graph is the line graph of a
  rank-3 hypergraph, hence `K_{1,4}`-free. Well-coveredness is coNP-complete for `K_{1,4}`-free
  graphs (Caro–Sebő–Tarsi) but polynomial for claw-free ones (Tankus–Tarsi). Claw-free CIS graphs
  are also recognised in polynomial time (Alcón–Gutierrez–Milanič).

**What blocks.**
1. **The Tao–Yang–Zang reduction needs large lessons.** A patch vertex of `H_j` is adjacent to
   all of `H_i` (i ≠ j), which contains independent sets of size `|Z_i| + 1 = n − 2`. In a 3-port
   curriculum, each lesson's neighbourhood is a union of at most 3 cliques, so it has no
   independent set larger than 3. So for n ≥ 6 these joins cannot be realised. Splitting a large lesson into a ring of 3-port pieces does not work either: a
   ring can be taken partly, and the free ring port is a new defect even in the unsatisfiable
   case.
2. **One detector port plus patches meets a mod-3 obstruction.**
   - In the gadget `H ∪ {{v,u}}`, a maximal packing that takes `{v,u₀}` leaves
     `R = U \ ({u₀} ∪ ⋃T)` uncovered, with `|R| ≡ 2 (mod 3)`. This happens whatever the
     instance, so a patch family `Π` must cover every such `R` (and its own fresh ports) in every
     maximal packing.
   - The patch lessons meet `U` in 1, 2 or 3 ports. Any family of such parts with sum ≥ 5 has a
     non-empty subfamily whose sum is divisible by 3 (the Davenport constant of ℤ₃ is 3). So a
     patch packing that covers `|R| ≥ 5` contains a sub-packing `Q` covering `3k` ports of `U`.
   - Whenever `H` packs `U \ ⋃Q`, the union of `Q` and that packing is a `v`-free cover of `U`.
     Then `v` is missable in a NO instance.
   - A reduction would therefore need X3C instances promised to have no such partial cover, and
     the hardness would have to be re-proved for that promise problem.
3. **Search** (`search_patches.py`, |U| = 6). None of the following makes the gadget predictable
   on even the first of the 10 test instances without an exact cover:
   - 1,988 patch families invariant under Sym(U) × Sym(Z) (|Z| ≤ 5) or under Sym(U) alone
     (|Z| ≤ 2);
   - 60,000 random families (≤ 14 lessons, |Z| ≤ 4).
   - Random 3-port curricula are almost never predictable: 6 of 3,000 in the census. Their
     smallest missability witness has 1 or 2 lessons, so random instances are not where the
     hardness would live.

The next step would be a promise version of X3C that excludes the partial covers of item 2,
or a parity gadget built on 3-uniform `K^{(3)}_{3n}` / `K_{n,n,n}` blocks. Those blocks are
randomly perfect: every maximal matching is perfect.

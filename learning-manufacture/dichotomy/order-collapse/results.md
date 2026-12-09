# D1: does order collapse hold beyond t = 1?

**Verdict.** Order collapse to a static per-port CSP holds **only for t = 1**, whatever the lesson size (k = 2, 3, 4). It also holds for the degenerate dose rule b1, which reduces to t = 1.

For every t ≥ 2 rule tested, the count/history-language CSP has spurious solutions:
- a: t = 2, C = 2, dose 1;
- x: t = 2, C = 3;
- b2 and b3: t = 2, C = 2, doses {1, 2};
- c: t = 3, C = 3;
- d: t = 3, C = 2 and t = 4, C = 2, with per-port saturation.

These spurious solutions are writer sets that satisfy every per-port count constraint, have every non-writer blocked, and belong to a genuine public key, yet no lived order realises them. The D1 kill criterion is **triggered** for t = 2, cap 2, doses {1, 2}, and already for dose 1.

**What replaces collapse.** The exact characterisation is always **CSP(Γ_R) plus one global, hereditary "degeneracy" condition on the writer set**:
- for t = 2 it is M1's forest condition;
- for t = 3 it is 2-degeneracy;
- for saturation it is a capped-weight version.

The minimal obstructions have **unbounded size**: cycles of any length for t = 2, and minimum-degree-3 configurations (K4, prism, …) for t = 3. Explicit families embed them in genuine keys. So no bounded-arity constraint over the writer variables captures the order condition.

## 1. Setting and the reduction used

**Rule.** Ports g_p ∈ {0..C}. A lesson T writes iff Σ_{p∈T} g_p < t and some port of T is below C. A write adds dose d to each port, capped at C.

**Dose variants:**
- **a, c, d, e, x:** d = 1.
- **b1:** d = 2 if the summed state is 0, else 1.
- **b2:** d_T ∈ {1, 2} fixed per lesson and public (random).
- **b3:** d_T ∈ {1, 2} chosen freely by the learner and hidden, so it is part of the secret.
- **d (2, 2) is identical to a.** A write needs Σ ≤ 1, so no port is ever at the cap.

**Two facts give an exact, order-free search.** Both are proved below and checked by brute force.
1. **Non-writers can be postponed.** State and guard are monotone. A lesson blocked (or a no-op) at its time is still blocked at the end. So a lived history equals a writer assignment a such that:
   - (i) some order of the writers is valid;
   - (ii) every non-writer is a no-op at the final state, i.e. Σ_T g ≥ t or all its ports are at C.
2. **State depends only on the writer set.** The state after a set of writes is F(a)_p = min(C, Σ_{writers ∋ p} d). Hence the last writer T of an order sees exactly F(a − T), so R(a) = ∨_T [R(a − T) ∧ guard(F(a − T), T, d_T)]. This is a subset DP.
   - **Fixed-dose rules (all except b1):** the reachable family is hereditary, and guards only get easier when writers are removed. So **greedy peeling is exact**: repeatedly delete any writer that would pass its guard if it came last.

**Static sets compared:**
- **S_static (counts):** g = min(C, Σ d), plus every non-writer blocked at g.
- **S_Γ:** additionally, at every port, the doses of the writers through p must be realisable on an isolated port. This is the per-port history language Γ_R:
  - t ≤ C, dose 1: #writers ≤ t;
  - b2/b3: dose multiset ∈ {∅, 1, 2, 11, 12};
  - b1: {∅, 1, 11, 2};
  - saturation (t > C): no per-port bound; g = C only says "≥ C writers".

  Results are reported against S_Γ, the strongest per-port static set. The counts-only table, `raw_count.jsonl`, gives identical numbers wherever the two coincide (a, c, d, e) and is weaker elsewhere.

**Order collapse holds iff,** for every genuine g (one reached by some lived order), {a ∈ S_Γ : F(a) = g} = {a reachable : F(a) = g}.

**Bounded-arity diagnostic.** mc(a) is the size of the smallest unreachable sub-assignment (a "circuit") inside an unreachable a. If every spurious solution contains a circuit of size ≤ r, then constraints of arity r over the writer variables would repair the CSP.

**Protocol:**
- n ∈ {8, 10, 12}; k ∈ {n, ≈1.3n, ≈1.5n} distinct random s-sets (s = 3; s = 2 and 4 for e).
- The hidden-dose rules b1 and b3 use 3^k assignments, so k ≤ 11.
- 100 instances per cell, 90 cells, 9,000 instances in all.
- **Every assignment is enumerated exactly** (2^k or 3^k), with no sampling.
- Seeds: zlib.crc32("rule,n,k").

**Checks:**
- **DP against brute force:** all k! lived orders of the full curriculum (times all dose choices for b3), 250 instances with n ≤ 8 and k ≤ 7: **0 mismatches**.
- **Random lived orders at n = 12, k = 16 (k = 10 for b1/b3):** 3,000 orders × 100 instances; **no outcome outside the DP set**.
- **Closed forms (§2) against the DP:** all assignments, every instance with k ≤ 14: **0 mismatches**.

## 2. Exact characterisations (proved; verified on every enumerated assignment)

**Theorem (order = degeneracy).** Take dose 1 and t ≤ C, so the cap never clips because a write needs Σ ≤ t − 1. Then (L, g, S) is a lived history iff all three of the following hold:
1. g_p = #{T ∈ S : p ∈ T} for all p;
2. every T ∉ S has Σ_{p∈T} g_p ≥ t;
3. the **co-port multigraph** G(S), with one vertex per writer and |T ∩ U| parallel edges between T and U, is **(t − 1)-degenerate**.

*Proof.* The last writer T sees Σ_{p∈T} #(other writers on p) = deg_{G(S)}(T). Removing it leaves G(S − T), an induced subgraph. Peeling a vertex of degree ≤ t − 1 is exactly a valid last step, and degrees only drop, so greedy peeling decides it. ∎

(iii) implies #writers per port ≤ t, since t + 1 writers on a port form K_{t+1}.

| t | (iii) means | Local? |
|---|---|---|
| 1 | no edges, i.e. a packing | **Yes:** equivalent to the per-port count ≤ 1. This is Plurality.lean's `cover_reachable`. |
| 2 | **forest** (no two writers share two ports, no cycles). Verifies and characterises M1's condition. | No |
| 3 | 2-degenerate | No |

**t = 2 as a component count.** For fixed g, every count-consistent S has the same |S| = Σg/3 and the same number of edges n₂ = #{p : g_p = 2}. So "forest" ⇔ **G(S) has exactly |S| − n₂ connected components**. This is a global connectivity statement, not a local one.

**b2 / b3 (t = 2, C = 2, doses {1, 2}).** Lived ⇔ the following hold:
- (counts) g_p = min(2, Σ d) for all p;
- non-writers blocked;
- G(S) is a simple forest;
- every dose-2 writer has degree ≤ 1;
- no edge joins two dose-2 writers.

A dose-2 write saturates its ports, so it must come last on each of them and its unique earlier neighbour must be dose-1. For b3 the doses are part of the unknown.

**b1 (dose 2 iff Σ = 0).** No dose-1 write can ever happen. The first one would need Σ = 1, but before it every port is 0 or 2. So every writer is dose 2 and the rule is t = 1 with value 2.
- Inverse: an exact cover of {p : g_p = 2} by writers.
- **Collapse holds** once the unary constraint "no dose-1 writer" is added. Every spurious S_Γ solution in the data has mc = 1, i.e. it is exactly that unary violation.

**d (guard + saturation, t > C).** Lived ⇔ the following hold:
- g_p < C ⇒ #writers on p = g_p, and g_p = C ⇒ ≥ C;
- every non-writer is a no-op at g;
- **capped peeling** succeeds: repeatedly remove a writer T with Σ_{p∈T} min(C, #other remaining writers on p) ≤ t − 1 and some port with #other < C.

Greedy peeling is exact because the condition is monotone. There is no simpler closed form. It is a degeneracy with capped weights.

## 3. Enumeration results (S_Γ static, genuine keys only)

The "worst min-circuit" column is computed per instance: the maximum, over that instance's spurious solutions, of the smallest unreachable sub-assignment contained in it. Its histogram is over instances.

| rule | collapse? | instances with spurious solutions | spurious ÷ reachable solutions (pooled) | worst min-circuit per instance, n = 8 → 12 |
|---|---|---|---|---|
| e: t=1, s=2 | **yes** | 0 / 900 | 0 (0 even for non-genuine g) | — |
| e: t=1, s=4 | **yes** | 0 / 900 | 0 (0 even for non-genuine g) | — |
| b1: dose 2 iff Σ=0 | **yes, plus a unary constraint** | 217 / 800 | 0.035 | always 1 |
| a: t=2, C=2 | **no** (forest) | 633 / 900 | 0.079 | 2 → up to 4 |
| x: t=2, C=3 | **no** (forest) | 632 / 900 | 0.073 | 2 → up to 4 |
| b2: fixed doses {1,2} | **no** (forest + dose-2 leaves) | 827 / 900 | 0.33 | 2 → up to 4 |
| b3: free doses {1,2} | **no** (same, doses hidden) | 794 / 800 | 0.50 | 2 → up to 5 |
| c: t=3, C=3 | **no** (2-degenerate) | 702 / 900 | 0.094 | 3 → up to 8 |
| d: t=3, C=2, sat | **no** (capped peeling) | 899 / 900 | **15.7** | 3 → up to 8 |
| d: t=4, C=2, sat | **no** (capped peeling) | 900 / 900 | **4.8** | 3 → up to 11 |

**Per-cell detail** (from `table_gamma.md`, abbreviated):
- **a:** spurious solutions in 20 % of instances at (n, k) = (8, 8), 36 % at (12, 12) and 100 % at (12, 18). Worst-case min-circuit sizes at (12, 18): {2: 1, 3: 16, 4: 83}.
- **c:** at (12, 18), {6: 1, 7: 50, 8: 49}.
- **d, t = 4:** at (12, 18), {9: 7, 10: 58, 11: 35}.

In all three, the circuit size grows with n.

**Reading.**
1. **Spurious solutions are common.** The per-port CSP accepts writer sets that no order realises, in most instances once k ≳ 1.3n.
2. **The order condition carries different weight by rule:**
   - dose-1 rules: it removes about 8–9 % extra solutions;
   - dose {1, 2} rules: about 33–50 %;
   - saturation rules: the count CSP is loose by a factor of 5–16, so the order condition carries most of the information.
3. **The obstructions are not local.** Their minimal size grows with n and they generally share no common port. For example, for rule a at (12, 18), all 4- to 6-circuits have no common port.
   - Only 2-circuits are binary: two writers sharing two ports.
   - Only part of the 3-circuits are binary or per-port: three writers on a single port.

## 4. Explicit counterexamples

**(A) t = 2, unbounded cycle family.** This covers rules a and x, b2 with all doses 1, and b3. Fix L ≥ 3. The ports are c₀..c_{L−1}, x₀..x_{L−1} and y₁, y₂, y₃, so n = 2L + 3. The curriculum has k = L + 3 lessons:
- Tᵢ = {cᵢ, cᵢ₊₁ (mod L), xᵢ};
- Y = {y₁, y₂, y₃};
- Q₀ = {c₀, y₁, y₂};
- Q_L = {c_{L−1}, x_{L−1}, y₃}.

The public state is g(c) = 2 and g(x) = g(y) = 1.
- **Reachable:** S′ = {Q₀, T₀, …, T_{L−2}, Q_L} is a path, so it is lived (genuine key).
- **Spurious:** S = {T₀, …, T_{L−1}, Y} has identical counts, and every non-writer has Σ ≥ 3. But S contains the L-cycle, so **no order** realises it: the last cycle lesson always sees 2.
- **Minimality:** every proper subfamily of the cycle is a path and is reachable. So the minimal obstruction has size L.
- **Checks:** confirmed by the DP for L = 3..6 (`planted.log`, mc = L), and by all 720 / 5,040 lived orders for L = 3 / 4. Those orders reach g 60 / 135 times, and never with writer set S.

**(B) t = 3, C = 3, min-degree-3 family.** Lessons are the vertices of a 3-regular graph and ports are its edges: K4 gives mc = 4, the prism gives mc = 6, and so on. Add j isolated lessons. A random search finds a 2-degenerate S′ with the same g. For example, for K4 with j = 1 (n = 9):
- S = {012, 034, 135, 245, 678};
- S′ = {128, 136, 247, 035, 045}.

S is static and spurious, and the key is genuine (`planted3.log`).

**(C) Smallest random hits, one per rule:**
- **a**, n = 8: S = {014, 016, 357}. The first two lessons share two ports.
- **b2:** S = {027 (d = 2), 127 (d = 1), 136 (d = 2)}.
- **d (3, 2):** S = {013, 016, 037, 126, 146}, g = 22121021, minimal obstruction of size 3.

More examples are in the `ex` field of `raw_gamma.jsonl`.

## 5. What this means for the dichotomy programme

1. **The inverse problem is not CSP(Γ_R) for t ≥ 2.** It is **CSP(Γ_R) ∧ a global hereditary order constraint**: "G(S) is (t − 1)-degenerate", or capped peeling under saturation.
   - The constraint can be checked in polynomial time for a given S by greedy peeling, so the inverse problem stays in NP.
   - It cannot be written as constraints of bounded arity over the writer variables. The minimal obstructions are unbounded, and the hereditary reachable family satisfies every r-ary relation that the L-cycle satisfies, for r < L.
   - For t = 2 it is an *induced-forest* condition on the lesson-overlap graph. Induced forest / feedback-vertex-set type conditions are themselves NP-hard in general and are not finite-template CSPs.
   - With auxiliary variables (a parent pointer per writer plus depth labels of domain Θ(k)) it becomes a CSP, but only over a domain that grows with the instance. This is outside the finite-template Schaefer / Feder–Vardi / Bulatov–Zhuk setting.
2. **Only t = 1 gives a finite template.** The "rule → Γ_R → polymorphism" map gives a genuine finite-template CSP only for rules whose degeneracy order is 0, i.e. where a writer must see an all-silent context. That is the t = 1 family at every lesson size, plus degenerate dose rules such as b1 that reduce to it.
   - D2 must therefore attach to each rule the pair (Γ_R, peeling order), not Γ_R alone, or restrict the dichotomy claim to the order-collapsing class.
   - A natural conjecture to test in D2: the order-collapsing rules are exactly those whose guard can be violated through a single port's history.
3. **Consequences for hardness and tractability:**
   - Adding the global constraint can only turn tractable Γ_R into hard problems, never the reverse. The hardness side ("exactly one of k ≥ 3", t = 1) is untouched.
   - The tractable side of a dichotomy for t ≥ 2 rules cannot be read from polymorphisms of Γ_R alone. A rule with a "nice" Γ_R can still be hard through the induced-forest / degeneracy part.
   - Saturation rules are the extreme case. Their count CSP is so loose that the order constraint carries most of the information. Γ_R ("≥ C writers") is nearly trivial and the hardness, if any, lives in the peeling condition.
4. **Practical consequence.** M1's encoding is the correct one: exact counts plus lazy cycle cuts (CEGAR). For t = 3 the analogue is lazy cuts on non-2-degenerate subfamilies; for saturation, an explicit order (precedence) encoding as in capped.py.
   - On random curricula the global constraint binds in most instances, but it rejects only about 8 % of the CSP's solutions for dose-1 rules. That is consistent with M1 needing ≤ 5 CEGAR rounds.
5. **Proposed restatement of the order-collapse lemma (for D4):**
   - "Every solution of Γ_R that is (t − 1)-degenerate is reachable" holds for all t ≤ C with dose 1 (theorem above). It is Lean-able by the same postponement argument as `cover_reachable` plus induction on peeling.
   - Collapse to Γ_R alone holds iff t = 1.

## Files (this folder)
| File | Contents |
|---|---|
| `oc.c` | Exact enumerator: DP over assignments, static sets, circuits, closed-form check |
| `common.py` | Rules, generator, simulator |
| `run.py`, `summarize.py` | Driver (3 workers) and tables |
| `verify.py` | Brute force over all orders |
| `check_lean_statement.py`, `check_lean_statement.log` | The statement of `lean/OrderDegeneracy.lean` against every order, degeneracy by its definition |
| `check_deniability.py`, `check_deniability.log` | Deniable lessons (`lean/Deniability.lean`): guarded learner, unguarded control, witness gadget, by exact search |
| `check_perceptron.py`, `check_perceptron.log` | Rosenblatt's perceptron (`lean/Perceptron.lean`): the bridge in exact rationals, the second pass, the witness gadget; a small experiment with negative examples |
| `check_hinge.py`, `check_hinge.log` | SGD on the hinge loss (`lean/HingeSGD.lean`): the bridge for eight learning rates, the witness gadget at η = 1, Hamiltonian paths at η = 1/2, any sequence with repetitions |
| `check_minibatch.py`, `check_minibatch.log` | Minibatch SGD on the hinge loss (`lean/MinibatchSGD.lean`): padded and uniform equivalences, the honest step, the unconditional direction, and a bias input (`lean/BiasSGD.lean`) |
| `check_pegasos.py`, `check_pegasos.log` | Pegasos (`lean/Pegasos.lean`): the order-free average, padded and uniform equivalences, the honest run |
| `check_sis.py`, `check_sis.log` | Forgery ⇒ short kernel vector (`lean/ForgerySIS.lean`), by simulation in Z_q |
| `check_hamilton.py`, `check_hamilton.log` | 2-port lessons at t = 2: reachability by exact search against Hamiltonian s–t paths (`lean/OrderHamilton.lean`); t = 1 against perfect matching |
| `sample_check.py` | Random-order check |
| `planted.py`, `planted3.py` | Families A and B |
| `raw_gamma.jsonl` | Per-instance results for S_Γ |
| `raw_count.jsonl` | Per-instance results for counts-only static |
| `table_gamma.md` | Full per-cell table |
| `gamma.log`, `count.log`, `planted*.log` | Run logs |

Reproduce: `gcc -O2 -o oc oc.c; GAMMA=1 python3 run.py <rules> 100; python3 summarize.py raw.jsonl`. Total CPU is about 5 min.

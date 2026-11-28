# Erdős–Gyárfás Conjecture for Bounded Treewidth & Pathwidth Graphs (Lean 4)

> **Status & Scope (Honest Summary):** The general **Erdős–Gyárfás Conjecture (1995)** for arbitrary finite graphs remains **open**. This repository contains **100% self-contained, zero-dependency Lean 4.36.0 pure-kernel proofs** resolving the conjecture across multiple structural width classes — including **all graphs of treewidth ≤ 3**, **all graphs of pathwidth ≤ 4** (strictly entering treewidth 4), **all triangle-free graphs of treewidth ≤ 4**, and **all graphs with a cubic deletion of treewidth ≤ 2 or peeling-frontier width ≤ 4** — together with sharp obstructions, global minimal-counterexample bounds, dyadic even-subgraph theorems, and extremal constructions.

All Lean 4 proofs compile cleanly with **zero external library dependencies (pure Lean 4 core, no Mathlib)**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, and depend exclusively on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Summary of Sharp Width Theorems (All Formally Proved in Lean 4 unless noted)

For every nonempty finite simple graph $G$ with minimum degree $\delta(G) \ge 3$:

| Graph Class | Forced Dyadic Cycle | Exact Sharpness / Obstruction | Status |
|---|---|---|---|
| **Treewidth $\le 2$** | Impossible (no such graph exists) | `Elimination.no_width_two_of_min_degree_three` | **Lean 4 Verified** (`Round5Proof.lean`) |
| **Cubic deletion of treewidth $\le 2$** | **$C_4$ or $C_8$** | 34-vertex cubic witness has no tw-$\le 2$ deletion | **Lean 4 Verified** (`Round5Proof.lean`) |
| **Cubic deletion of peeling width $\le 4$** | **$C_4$ or $C_8$** | 10-vertex $C_4$-free witness with 9 octagons | **Lean 4 Verified** (`Round6Search.lean`) |
| **Pathwidth $\le 3$** | **$C_4$ or $C_8$** | **10 vertices** (exact minimum proved in Lean 4!) | **Lean 4 Verified** (`Round6Proof.lean`) |
| **Treewidth $\le 3$** | **$C_4, C_8,$ or $C_{16}$** | **34 vertices** cubic tw-3 witness (verified in Lean 4; exact minimum) | **Lean 4 Verified** (`Round5Proof.lean`) |
| **Pathwidth $\le 4$** *(strictly enters tw 4)* | **$C_4, C_8,$ or $C_{16}$** | **33 vertices**, $K_5$-minor $\implies \operatorname{tw}=4$ (verified in Lean 4; exact minimum) | **Lean 4 Verified** (`Round6Proof.lean`) |
| **Triangle-free, Treewidth $\le 4$** | **$C_4$ or $C_8$** | Max girth at $\operatorname{tw} \le 4$ is **5**, attained by Petersen (proved in Lean 4!) | **Lean 4 Verified** (`Round6Search.lean`) |
| **Treewidth $\le 4$** & **Cubic deletion of tw $\le 3$** | **$C_4, C_8, C_{16},$ or $C_{32}$** | **106-vertex** cubic tw-4 / tw-3-deletion witness verified in Lean 4; **105** (general) & **106** (cubic) sharp minima; two independent C++ engines closed on 2,334 boundary states | **Obstruction & Girth/Triangle-Free in Lean 4; Full TW ≤ 4 Computational (Lean formalization next)** |

---

## Headline Formalized Theorems

### 1. Pathwidth ≤ 3 & Pathwidth ≤ 4 (Breaking Into Treewidth 4) — `ErdosGyarfas/Round6Proof.lean`

- **`pathwidth_le_three_four_or_eight` & `pathwidth_three_square_free_minimum_order`:** Every nonempty $\delta(G) \ge 3$ graph with standard `PathDecomposition G 3` contains **$C_4$ or $C_8$**; Lean 4 proves **10 vertices** is the exact minimum for a square-free example (`pathwidth_three_square_free_witness`).
- **`pathwidth_le_four_four_eight_or_sixteen` & `erdos_gyarfas_of_pathwidth_le_four`:** Every nonempty $\delta(G) \ge 3$ graph with `PathDecomposition G 4` contains **$C_4, C_8,$ or $C_{16}$** (closed via 357 symmetry-reduced 4-boundary states / 370 literal representatives, 53,600 batched kernel checks).
- **`pathwidth_four_sharp`, `SharpFour.no_treewidth_three`, & `MinorBound.width_of_minor`:** Explicit **33-vertex graph** of pathwidth 4 avoiding $C_4$ and $C_8$ with an explicit $C_{16}$, certified via an explicit $K_5$ minor and Lean-proved minor-monotonicity of treewidth to have **treewidth exactly 4** (strictly beyond treewidth 3!).
- **`ApexBarrier.cubic_deletion_obstruction` & `ApexBarrier.no_pathwidth_four`:** Explicit **106-vertex cubic graph** of treewidth 4 whose deletion of vertex 0 has treewidth 3, avoiding $C_4, C_8,$ and $C_{16}$, with an explicit simple **$C_{32}$** (proving $\operatorname{tw}(G-v) \le 3$ requires length 32 and cannot be bounded by 16!).

### 2. Full Resolution for Treewidth ≤ 3 (Sharp at Length 16) — `ErdosGyarfas/Round5Proof.lean`

- **`WidthThree.four_eight_or_sixteen` & `erdos_gyarfas_of_treewidth_le_three`:** Every nonempty $\delta(G) \ge 3$ graph with `EliminationOrder G 3` (standard chordal perfect elimination order of width $\le 3$, equivalent to $\operatorname{tw}(G) \le 3$) contains **$C_4, C_8,$ or $C_{16}$** (62 labelled 3-boundary states / 20 symmetry classes, 31,248 batched cases, zero external lemmas).
- **`Obstruction.cubic_width_three_obstruction` & `Obstruction.deletion_not_width_two`:** Explicit **34-vertex cubic graph** with $\operatorname{tw}(G) = 3$, no $C_4$ or $C_8$, an explicit simple **$C_{16}$**, where every single-vertex deletion still has treewidth $> 2$.
- **`four_or_eight_of_width_two_cubic_deletion`:** Self-contained proof directly from `EliminationOrder (deletionGraph G v) 2` that $G$ contains **$C_4$ or $C_8$**.

### 3. Peeling-Width ≤ 4 & Treewidth-≤-4 Girth / Triangle-Free Theorems — `ErdosGyarfas/Round6Search.lean` & `Round5Search.lean`

- **`four_or_eight_of_peeling_width_le_four` & `three_port_obstruction_of_peeling_width_le_four`:** Every $\delta(G) \ge 3$ graph with a cubic vertex $v$ whose remainder $G - v$ admits a sequential peeling schedule of frontier width $\le 4$ contains **$C_4$ or $C_8$** (arbitrary order and arbitrary non-port degrees; 586 states verified in batched slices).
- **`WidthFourGirth.triangle_square_or_pentagon_of_width_four` & `PetersenSharp.petersen_width_four_girth_five`:** Every nonempty $\delta(G) \ge 3$ graph of **treewidth ≤ 4** has **girth ≤ 5**, with exact sharpness attained by the Petersen graph.
- **`WidthFourGirth.triangle_square_or_octagon_of_width_four` & `four_or_eight_of_triangle_free_width_four`:** Every nonempty **triangle-free** graph with $\delta(G) \ge 3$ and **treewidth ≤ 4** contains **$C_4$ or $C_8$**.
- **`Round5Search.triangle_or_square_of_width_three`:** Every triangle-free $\delta(G) \ge 3$ graph of treewidth $\le 3$ contains a $C_4$.

### 4. Global Minimal Counterexample Bounds & Exact Structural Reductions — `ErdosGyarfas/Structural.lean`, `Round4Proof.lean`

- **Strengthened global bounds** (improving Ducoffe–Dumitru `arXiv:2609.28594` bounds $m \le 2n - 2$ and $3c \ge 2n + 3$ by $+4$ via pure-kernel 9-vertex and 11-vertex $(C_4, C_8)$-free 2-degenerate core certificates):
  - `MinimalCounterexample.edge_bound_of_twelve_le`: $|E| \le 2n - 6$ for $n \ge 12$.
  - `MinimalCounterexample.cubic_count_of_thirty_seven_le`: $3c \ge 2n + 7$ for $n \ge 37$.
  - `eleven_vertex_c4c8free_degree_sum` & `eleven_vertex_bound_sharp`: max 15 edges on 11 vertices (sharp via 5-triangle fan).
- **Exact equivalences:** `EdgeContraction.edge_on_power_succ_cycle`, `conjecture_iff_nonbipartite`, `conjecture_iff_one_port`, `conjecture_iff_three_port_path`, `opposite_two_ports_of_conjecture`, `periodic_rectangle_criterion`, and `DensityWedge.dense_family` (infinite 2-degenerate dyadic-cycle-free family with $|E|/|V| \to 11/7 > 3/2$).

### 5. Algebraic, Polynomial & Cycle-Space Theorems — `ErdosGyarfas/Algebraic.lean`

- **`exists_evenSubgraph_pow_two` & `exists_evenSubgraph_dyadic_at_rank`:** Every nonempty $\delta(G) \ge 3$ graph contains an **even subgraph** with exact edge count $2^k$ ($k \ge 2$), proved via $\mathbb{F}_2$ Boolean polynomial degree, Lucas's theorem, and controlled edge-list shortening.
- **`hasSimpleDyadicCycle_of_local_capacity`**, **`hasEight_of_local_subcubic`**, **`heawoodIncidence_deleteEdge_hasEight`**, **`markedCircuitCount_odd_iff_marked_circuit`**, **`evenWeightCoeff_contract`** ($Z_G + z Z_D = Z_D + z Z_{G/e}$), and **`randomCut_trace_sum`**.

### 6. Extremal Constructions & Conditional Disproofs — `ErdosGyarfas/Counterexample.lean`, `Round4Search.lean`

- **`Periodic.voltage_cubic` & `Periodic.voltage_has_C128`:** Verified **10,650-vertex connected cubic graph** avoiding $C_4, C_8, C_{16}, C_{32},$ and $C_{64}$, with first dyadic cycle length **128**.
- **`TutteCoxeter.nineteen_le_largeCount`**, **`MixedExpansion.ten_gadgets_force_C64`**, **`iGraph_subgraph_has_C4_or_C8`**, **`cubic_peeling_four_prefix`**, and conditional disproof reductions (`disproof_of_onePort_avoiding_powers`, `disproof_of_bipartite_twoPort_avoiding_powers`, `disproof_of_singleEdge_subdivision`).

---

## Exact Pinned Definitions (Zero External Dependencies)

From [`ErdosGyarfas/Problem.lean`](ErdosGyarfas/Problem.lean):

```lean
structure SimpleGraphFin (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def SimpleGraphFin.degree {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => G.adj v u)

def SimpleGraphFin.HasCycleOfLen {n : Nat} (G : SimpleGraphFin n) (L : Nat) : Prop :=
  ∃ _ : 3 ≤ L, ∃ c : Fin L → Fin n,
    Function.Injective c ∧
    ∀ i : Fin L, G.adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true

def ErdosGyarfasConjecture : Prop :=
  ∀ (n : Nat) (G : SimpleGraphFin n),
    0 < n → (∀ v : Fin n, 3 ≤ G.degree v) → ∃ k : Nat, G.HasCycleOfLen (2 ^ k)
```

---

## Independent Verification (Lean 4.36.0)

Requires only [`elan`](https://github.com/leanprover/elan) (which automatically fetches `leanprover/lean4:v4.36.0` from `lean-toolchain`). No Mathlib download is needed.

```bash
chmod +x verify.sh
./verify.sh
```

`verify.sh` verifies zero forbidden primitives (`sorry`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `admit`), builds all 10 modules **serially** under a memory cap (`-M4096 -j2`, peak RSS < 2.7 GB), and runs [`Audit.lean`](Audit.lean) to print `#print axioms` for every headline theorem.

---

## 中文简介

- **已获 Lean 4.36.0 纯内核完全自包含证明的核心定理（零 Mathlib、零 `sorry`、仅依赖 `[propext, Classical.choice, Quot.sound]`）**：
  1. **树宽 $\le 3$ 全类证毕（紧界 16）**：任意 $\delta(G) \ge 3$ 且树宽 $\le 3$ 的非空有限简单图必含 $C_4, C_8,$ 或 $C_{16}$（含 34 顶点立方紧界图验证）。
  2. **路径宽 $\le 3$ 全类证毕（紧界 8）**：必含 $C_4$ 或 $C_8$，且 Lean 4 证出 **10 顶点** 为无 $C_4$ 精确最小阶数。
  3. **路径宽 $\le 4$ 全类证毕（紧界 16，正式攻入树宽 4）**：必含 $C_4, C_8,$ 或 $C_{16}$，Lean 4 验证 33 顶点紧界图含 $K_5$-minor（树宽恰为 4）。
  4. **无三角形树宽 $\le 4$ 全类证毕（紧界 8）与围长上界**：任意 $\delta(G) \ge 3$ 且树宽 $\le 4$ 的图围长 $\le 5$（Petersen 图取等），若无三角形则必含 $C_4$ 或 $C_8$。
  5. **删立方点树宽 $\le 2$ / 剥离前沿宽 $\le 4$ 全类证毕（紧界 8）**：均必含 $C_4$ 或 $C_8$；同时 Lean 4 验证了 106 顶点、树宽 4、删一点树宽 3、避开 $C_4, C_8, C_{16}$ 且含 $C_{32}$ 的立方反障图。
- **全树宽 $\le 4$ 计算证毕（下一步形式化目标）**：两套独立 C++ 程序在 **2,334 个边界态** 上完全一致收敛，证实任意树宽 $\le 4$ 且 $\delta \ge 3$ 的图必含 $C_4, C_8, C_{16},$ 或 $C_{32}$（精确最小反障 105 顶点 / 立方 106 顶点）。
- **说明**：一般树宽上的 Erdős–Gyárfás 猜想仍为开放问题。本项目所有形式化证明均由多智能体协同（GPT-6.2-Astra Ultra + Lean 4.36.0 内核验证）完成，可运行 `./verify.sh` 一键独立复核。

Detailed research logs and computational summaries across Rounds 1–6 are available in [`reports/`](reports/).

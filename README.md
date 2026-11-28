# Erdős–Gyárfás Conjecture for Graphs of Treewidth ≤ 3 (and Structural/Algebraic Results) in Lean 4

> **Status & Scope (Honest Summary):** The general **Erdős–Gyárfás Conjecture (1995)** for arbitrary finite graphs remains **open**. This repository contains a **100% self-contained, zero-dependency Lean 4.36.0 pure-kernel proof** resolving the conjecture for **every finite simple graph of treewidth at most 3** (the first nontrivial treewidth for graphs of minimum degree $\ge 3$), proving the sharp cycle-length bound $4, 8,$ or $16$, together with new global minimal-counterexample bounds, dyadic even-subgraph theorems, and extremal graph constructions.

All Lean 4 proofs compile cleanly with **zero external library dependencies (pure Lean 4 core)**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, and depend exclusively on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Headline Formalized Theorems

### 1. Full Resolution for Treewidth ≤ 3 (Sharp at Length 16) — `ErdosGyarfas/Round5Proof.lean`

Every nonempty finite simple graph with minimum degree $\delta(G) \ge 3$ necessarily has treewidth $\ge 3$ (`Elimination.no_width_two_of_min_degree_three`). We formally prove the exact sharp theorem at treewidth $\le 3$:

| Theorem | Formal Statement | Location |
|---|---|---|
| **`WidthThree.four_eight_or_sixteen`** | Every nonempty finite simple graph $G$ with $\delta(G) \ge 3$ and `EliminationOrder G 3` (standard chordal perfect elimination order of width $\le 3$, equivalent to $\operatorname{tw}(G) \le 3$) contains a simple cycle of length **$4, 8,$ or $16$**. | `ErdosGyarfas/Round5Proof.lean` |
| **`erdos_gyarfas_of_treewidth_le_three`** | Immediate corollary: $\exists k,\ G.\mathrm{HasCycleOfLen}(2^k)$ for every nonempty $\delta(G) \ge 3$ graph of treewidth $\le 3$. | `ErdosGyarfas/Round5Proof.lean` |
| **`Obstruction.cubic_width_three_obstruction`** | **Exact sharpness:** An explicit **34-vertex cubic graph** with $\operatorname{tw}(G) = 3$, **no $C_4$**, **no $C_8$**, and an explicit simple **$C_{16}$** (exhaustive external verification confirms 34 is the minimum order avoiding $C_4, C_8$ at treewidth 3). | `ErdosGyarfas/Round5Proof.lean` |
| **`four_or_eight_of_width_two_cubic_deletion`** | **Self-contained treewidth-≤-2 cubic-deletion theorem:** If $\delta(G) \ge 3$ and deleting a cubic vertex $v$ leaves `EliminationOrder (G - v) 2` (treewidth $\le 2$, including all series-parallel and outerplanar remainders), then $G$ contains **$C_4$ or $C_8$**. | `ErdosGyarfas/Round5Proof.lean` |
| **`Obstruction.deletion_not_width_two`** | Every single-vertex deletion of the 34-vertex obstruction still has treewidth $> 2$. | `ErdosGyarfas/Round5Proof.lean` |

### 2. Global Minimal Counterexample Bounds & Exact Structural Reductions — `ErdosGyarfas/Structural.lean`, `Round4Proof.lean`, `Round5Search.lean`

For any counterexample $G$ minimizing order $n = |V(G)|$ and then edge count $m = |E(G)|$ (with $c$ vertices of degree 3):

- **Strengthened global bounds** (improving Ducoffe–Dumitru `arXiv:2609.28594` bounds $m \le 2n - 2$ and $3c \ge 2n + 3$ by $+4$ via pure-kernel 9-vertex and 11-vertex $(C_4, C_8)$-free 2-degenerate core certificates):
  - `MinimalCounterexample.edge_bound_of_twelve_le`: $m \le 2n - 6$ for $n \ge 12$.
  - `MinimalCounterexample.cubic_count_of_thirty_seven_le`: $3c \ge 2n + 7$ for $n \ge 37$.
  - `eleven_vertex_c4c8free_degree_sum` & `eleven_vertex_bound_sharp`: max 15 edges on 11 vertices (sharp via 5-triangle fan).
- **Exact equivalences & structural reductions:**
  - `EdgeContraction.edge_on_power_succ_cycle`: every edge of a globally minimal counterexample lies on a simple odd cycle of length $2^k + 1$ ($k \ge 1$).
  - `conjecture_iff_nonbipartite`: a globally minimal counterexample **cannot be bipartite**.
  - `conjecture_iff_one_port`: $\text{EG} \iff$ every graph with at most one vertex of degree 2 (and all others $\ge 3$) has a $2^k$-cycle.
  - `conjecture_iff_three_port_path`: $\text{EG} \iff$ every 2-degenerate dyadic-cycle-free graph $H$ with 3 marked ports $S = \{a,b,c\}$ satisfying $\deg_H(x) + \mathbf{1}_{x \in S} \ge 3$ has a simple port-to-port path of length $2^k - 2$ ($k \ge 2$).
  - `opposite_two_ports_of_conjecture`: $\text{EG} \implies$ no single edge in a bipartite $\delta \ge 3$ graph hits all $2^k$-cycles.
  - `periodic_rectangle_criterion` & `periodic_partial_matching_hasPower`: exact modular criterion $4 \nmid (a + b)$ for dyadic cycles in periodic partial matchings.
  - `DensityWedge.dense_family`: explicit infinite family of 2-degenerate dyadic-cycle-free graphs ($7t+1$ vertices, $11t$ edges, ratio $\to 11/7 > 3/2$) refuting pure 2-degeneracy density shortcuts.
- **Triangle-or-square girth bound at treewidth ≤ 3 (`ErdosGyarfas/Round5Search.lean`):** Every triangle-free graph with $\delta(G) \ge 3$ and treewidth $\le 3$ contains a $C_4$.

### 3. Algebraic, Polynomial & Cycle-Space Theorems — `ErdosGyarfas/Algebraic.lean`

- **`exists_evenSubgraph_pow_two` & `exists_evenSubgraph_dyadic_at_rank`:** Every nonempty finite simple graph with $\delta(G) \ge 3$ contains an **even subgraph** (all degrees even) with **exact edge count $2^k$ ($k \ge 2$)** — specifically $q$ or $2q$ where $q = 2^{\lfloor \log_2(m - n + 1) \rfloor}$ — proved via $\mathbb{F}_2$ Boolean polynomial degree, Lucas's theorem, and controlled edge-list shortening.
- **`hasSimpleDyadicCycle_of_local_capacity` & `hasEight_of_local_subcubic`:** Local Chevalley–Warning single-cycle forcing whenever $b(R) \ge q$, $U(R) < 2q$, and $q < 2g(R)$ (with rank lowered by 1 for bipartite graphs, proving e.g. `heawoodIncidence_deleteEdge_hasEight`).
- **`markedCircuitCount_odd_iff_marked_circuit`:** $\mathbb{F}_2$ single-circuit filter (parity of even subsets of $S$ containing $e$ is 1 iff $S$ is a single simple cycle through $e$).
- **`evenWeightCoeff_contract` & `randomCut_trace_sum`:** Exact edge-contraction enumerator identity $Z_G + z Z_D = Z_D + z Z_{G/e}$ and random-cut non-backtracking trace formula.

### 4. Extremal Constructions & Conditional Disproofs — `ErdosGyarfas/Counterexample.lean`, `Round4Search.lean`

- **`Periodic.voltage_cubic` & `Periodic.voltage_has_C128`:** Verified **10,650-vertex connected cubic graph** (71-sheet cyclic cover of Petersen with oriented $H_{15}$ gadgets) avoiding $C_4, C_8, C_{16}, C_{32},$ and $C_{64}$, with first dyadic cycle length **128** (exact cycle length set $\{3,5,6,7\} \cup [9,15] \cup [66,10650]$ verified independently).
- **`TutteCoxeter.nineteen_le_largeCount` & `MixedExpansion.ten_gadgets_force_C64`:** Exact optimality of the 370-vertex $H_7/H_{15}$ Tutte–Coxeter construction avoiding $C_4, C_8, C_{16}, C_{32}$.
- **`iGraph_subgraph_has_C4_or_C8`**, **`PortParity.cubic_three_ports_monochrome`**, **`cubic_peeling_four_prefix`**, and conditional disproof reductions (`disproof_of_onePort_avoiding_powers`, `disproof_of_bipartite_twoPort_avoiding_powers`, `disproof_of_singleEdge_subdivision`).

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

From [`ErdosGyarfas/Round5Proof.lean`](ErdosGyarfas/Round5Proof.lean) (standard chordal-completion characterization of treewidth $\le w$):

```lean
def EliminationOrder {n : Nat} (G : SimpleGraphFin n) (width : Nat) : Prop :=
  ∃ (K : SimpleGraphFin n) (rank : Fin n → Fin n), Function.Injective rank ∧
    (∀ a b, G.adj a b = true → K.adj a b = true) ∧
    (∀ a, (later K rank a).length ≤ width) ∧
    (∀ a b c, b ∈ later K rank a → c ∈ later K rank a → b ≠ c → K.adj b c = true)
```

---

## Independent Verification (Lean 4.36.0)

Requires only [`elan`](https://github.com/leanprover/elan) (which automatically fetches `leanprover/lean4:v4.36.0` from `lean-toolchain`). No Mathlib download is needed.

```bash
chmod +x verify.sh
./verify.sh
```

`verify.sh` checks that zero forbidden primitives (`sorry`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `admit`) appear anywhere in `ErdosGyarfas/`, builds all 8 modules **serially** under a memory cap (`-M4096 -j2`, peak RSS < 2.7 GB), and runs [`Audit.lean`](Audit.lean) to print `#print axioms` for every headline theorem.

---

## 中文简介

- **核心突破（已获 Lean 4.36.0 纯内核完全自包含证明）**：任意最小度 $\delta(G) \ge 3$ 且**树宽 $\le 3$** 的非空有限简单图 $G$ 必包含长度为 **4、8 或 16** 的简单圈（即**对全部树宽 ≤ 3 图证毕 Erdős–Gyárfás 猜想**），并且 16 是精确紧界（Lean 4 同文件验证了一个 34 顶点、树宽恰为 3、不含 $C_4, C_8$ 但含 $C_{16}$ 的立方图）。
- **其他已形式化核心结果**：树宽 ≤ 2 删立方点必含 $C_4/C_8$（全自包含）、极小反例新上界 $|E| \le 2n - 6$ ($n \ge 12$) 与 $3c \ge 2n + 7$ ($n \ge 37$)、非二分图/单端口/三端口精确等价归约、任意 $\delta \ge 3$ 图的 $2^k$ 边偶子图存在定理、以及 10,650 顶点零 $C_4..C_{64}$ 立方图构造。
- **说明**：一般树宽上的 Erdős–Gyárfás 猜想仍为开放问题。本项目全部形式化证明由多智能体协同（GPT-6.2-Astra Ultra + Lean 4.36.0 内核验证）完成，无 Mathlib 依赖，可直接运行 `./verify.sh` 独立复核。

Detailed research logs and computational summaries across Rounds 1–5 are available in [`reports/`](reports/).

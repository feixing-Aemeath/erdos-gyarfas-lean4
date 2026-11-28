# The Erdős–Gyárfás Conjecture for Graphs of Treewidth ≤ 4 (and Related Width & Structural Results) in Lean 4

> **Scope & Status:** The general **Erdős–Gyárfás Conjecture (1995)** for arbitrary finite graphs remains **open**. This repository provides **100% self-contained, zero-dependency Lean 4.36.0 pure-kernel proofs** establishing the conjecture for **every finite simple graph of treewidth ≤ 4** (and therefore every graph of treewidth ≤ 3, every apex-of-treewidth-3 graph of arbitrary apex degree, and every graph of pathwidth ≤ 4), together with the **girth and triangle-free hierarchy through treewidth ≤ 5**, peeling-width theorems, global minimal-counterexample bounds, algebraic even-subgraph theorems, and reproducible C++ verifiers for external minimum-order computations.

- **Readable Mathematical Paper:** [`paper/main.pdf`](paper/main.pdf) (18-page typeset PDF) · [`paper/main.tex`](paper/main.tex) (English LaTeX source) · [`paper/paper_zh.md`](paper/paper_zh.md) (Full Chinese Markdown)
- **Independent Audits:** Third-party audit snapshots and evidence archives are preserved on branches [`audit/round5-round6-2026-11-28`](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/tree/audit/round5-round6-2026-11-28) and [`audit/round7-final-2026-11-28`](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/tree/audit/round7-final-2026-11-28). All six release issues raised in the Round 7 final audit (`F1`–`F6`) have been resolved in this commit: finite `maxHeartbeats` budgets in `Structural.lean` so `bash verify.sh` and `bash verify.sh --audit` pass cleanly; complete two-centroid minimum-order-30 package (`r7_pw5_triangle_extract.cpp`, `r7_pw5_triangle_twjoin.cpp`, `r7_pw5_triangle_centroid.cpp`) with fail-closed prefix checks; `<cstdint>` portability fixes and corrected CLI commands with completion markers in `computational/README.md`; complete width-5 triangle-cap, 80-vertex minor verifier (`verify_graph80_tw5.py`), and cage inputs (`r7_tw5_cages.txt`); exact statement-to-evidence correspondence table in both papers plus the missing $\delta(G) \ge 3$ clause; and citations to Hu–Shen (`arXiv:2308.05675`), Hegde–Sandeep–Shashank (`arXiv:2410.22842`), and Exoo (`arXiv:1403.5636`) for the $H_{15}$ replacement block.
- **Verification Standard:** Pure Lean 4.36.0 core (zero Mathlib or third-party dependencies), zero `sorry`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats 0`. All **381 modules / 673,518 declarations** and all **75 headline theorems** depend exclusively on `[propext, Classical.choice, Quot.sound]`, enforced mechanically by [`VerifyAllAxioms.lean`](VerifyAllAxioms.lean) and [`verify.sh`](verify.sh).

---

## Master Table of Bounded-Width Theorems (All Nonempty Finite Simple Graphs with $\delta(G) \ge 3$)

We explicitly separate **length-bound sharpness witnesses** (which prove the cycle-length upper bound cannot be lowered, verified in Lean 4) from **minimum vertex orders** (excluding all smaller orders, noting whether the exclusion is proved in Lean 4 or via external exhaustive C++ computation in [`computational/`](computational/README.md)).

| Graph Class | Forced Dyadic Cycle (Lean 4) | Cycle-Length Sharpness Witness (Lean 4) | Minimum Vertex Order & Evidence Level | Main Module |
|---|---|---|---|---|
| **Treewidth $\le 2$** | Impossible (no such graph exists) | — | — | `Round5Proof.lean` |
| **Cubic deletion of treewidth $\le 2$** | **$C_4$ or $C_8$** | Every deletion of the 34v witness has $\operatorname{tw} \ge 3$ | — | `Round5Proof.lean` |
| **Cubic deletion of peeling width $\le 4$** *(custom deficient-frontier parameter)* | **$C_4$ or $C_8$** | 10-vertex cubic witness (no $C_4$, explicit $C_8$) | **10** (Lean 4 universal proof for $\operatorname{pw}\le 3$; external check for peeling) | `Round6Search.lean` |
| **Pathwidth $\le 3$** | **$C_4$ or $C_8$** | **10-vertex** cubic witness (no $C_4$, explicit $C_8$) | **10** (**Lean 4 universal theorem** `pathwidth_three_square_free_minimum_order`) | `Round6Proof.lean` |
| **Treewidth $\le 3$** | **$C_4, C_8,$ or $C_{16}$** | **34-vertex** cubic witness ($\operatorname{tw}=3$, no $C_4, C_8$, explicit $C_{16}$) | **34** (existence in Lean 4; $\le 33$ excluded by external C++, `computational/minimum_literal.cpp`) | `Round5Proof.lean` |
| **Pathwidth $\le 4$** *(strictly enters $\operatorname{tw}=4$)* | **$C_4, C_8,$ or $C_{16}$** | **33-vertex** witness ($K_5$ minor $\implies \operatorname{tw}=\operatorname{pw}=4$, no $C_4, C_8$, explicit $C_{16}$) | **33** (existence in Lean 4; $\le 32$ excluded by external C++, `computational/r6_path_transfer.cpp`) | `Round6Proof.lean` |
| **Treewidth $\le 4$** *(and apex-of-$\operatorname{tw}\le 3$ of arbitrary apex degree)* | **$C_4, C_8, C_{16},$ or $C_{32}$** | **106-vertex** cubic witness (`Round6Proof`) & **105-vertex** witness (`Round7Search`), both $\operatorname{tw}=4$, deletion $\operatorname{tw}=3$, no $C_4, C_8, C_{16}$, explicit $C_{32}$ | **105** (general) / **106** (cubic) (both witnesses in Lean 4; $\le 104$ excluded by external C++, `computational/r6_minimum.cpp`) | `Round7Proof.lean` & `Round7Search.lean` |
| **Triangle-free, Treewidth $\le 3$** | **$C_4$** (girth $\le 4$) | — | — | `Round5Search.lean` |
| **Triangle-free, Treewidth $\le 4$** | **$C_4$ or $C_8$** (general girth $\le 5$) | Petersen graph (exact $\operatorname{tw}=4$, girth 5, explicit $C_8$) | **10** (Petersen) | `Round6Search.lean` |
| **Triangle-free, Treewidth $\le 5$** | **$C_4, C_8,$ or $C_{16}$** (general girth $\le 6$) | Heawood (exact $\operatorname{tw}=5$, girth 6); **30-vertex** cubic witness (exact $\operatorname{tw}=5$, no $C_3, C_4, C_8$, explicit $C_{16}$) | **30** (witness in Lean 4; $\le 29$ excluded across both centroid cases by external C++, `computational/r7_pw5_triangle_{extract,twjoin,centroid}.cpp`) | `Round7Search.lean` |
| **Pathwidth $\le 5$** *(external computation only)* | **$C_4, C_8,$ or $C_{16}$** *(not yet in Lean 4)* | 24-vertex cubic witness (`computational/r7_pw5_center_witness.edges`) | **24** (external C++ transfer + literal-DFS semantic cross-check, `computational/r7_pw5_{transfer,literal,center}.cpp`) | `computational/` |

---

## Headline Formalized Theorems

### 1. Full Resolution for Treewidth ≤ 4 (Sharp at Length 32) — `ErdosGyarfas/Round7Proof.lean` & `Round7Search.lean`

- **`WidthFour.four_eight_sixteen_or_thirtytwo` & `erdos_gyarfas_of_treewidth_le_four`:** Every nonempty finite simple graph $G$ with $\delta(G) \ge 3$ and `EliminationOrder G 4` ($\operatorname{tw}(G) \le 4$) contains a simple cycle of length **$4, 8, 16,$ or $32$**. Proved by structural induction over rooted 4-tree decompositions using a one-sided sound symbolic abstraction (upper-bounded boundary degrees, lower-bounded witnessed simple path-forests across 27 four-terminal and 111 five-terminal shapes), compressing 2,334 exact states to 1,672 $S_4$-orbits and 14 weak root-rejection profiles across 270 serially verified modules (peak RSS 1,219 MiB).
- **`four_eight_sixteen_or_thirtytwo_of_apex_treewidth_three` & `four_eight_sixteen_or_thirtytwo_of_width_three_cubic_deletion`:** Deleting any vertex $v$ (arbitrary degree $\ge 3$) leaving `EliminationOrder (G - v) 3` forces $C_4, C_8, C_{16},$ or $C_{32}$ directly via `ApexWidth.of_deletion`.
- **Sharpness Witnesses (`Round6Proof.ApexBarrier.cubic_deletion_obstruction` & `Round7Search.Minimum105.width_four_sharpness_witness`):** Formal Lean 4 verification of both the **106-vertex cubic** graph and the **105-vertex** graph (104 degree-3 vertices, 1 degree-4 vertex), each of exact treewidth 4 with a cubic deletion of exact treewidth 3, avoiding $C_4, C_8, C_{16}$ and containing an explicit simple $C_{32}$.

### 2. Full Resolution for Treewidth ≤ 3 & Pathwidth ≤ 3, 4 — `Round5Proof.lean` & `Round6Proof.lean`

- **`Round5Proof.WidthThree.four_eight_or_sixteen` & `erdos_gyarfas_of_treewidth_le_three`:** Every nonempty $\delta(G) \ge 3$ graph with `EliminationOrder G 3` contains **$C_4, C_8,$ or $C_{16}$** (62 labelled 3-boundary states / 20 symmetry classes, 31,248 batched cases). Sharpness via `Obstruction.cubic_width_three_obstruction` (34-vertex cubic graph, exact $\operatorname{tw}=3$, no $C_4, C_8$, explicit $C_{16}$, every single-vertex deletion has $\operatorname{tw} > 2$).
- **`Round5Proof.four_or_eight_of_width_two_cubic_deletion`:** Self-contained proof directly from `EliminationOrder (deletionGraph G v) 2` that $G$ contains $C_4$ or $C_8$.
- **`Round6Proof.pathwidth_le_three_four_or_eight` & `pathwidth_three_square_free_minimum_order`:** Every nonempty $\delta(G) \ge 3$ graph with `PathDecomposition G 3` contains **$C_4$ or $C_8$** (8 boundary states, 320 checks); Lean 4 universally proves **10** is the exact minimum square-free order (`pathwidth_three_square_free_witness`).
- **`Round6Proof.pathwidth_le_four_four_eight_or_sixteen` & `erdos_gyarfas_of_pathwidth_le_four`:** Every nonempty $\delta(G) \ge 3$ graph with `PathDecomposition G 4` contains **$C_4, C_8,$ or $C_{16}$** (357 symmetry-reduced states / 370 representatives, 53,280 width-4 checks; 53,600 combined across widths 3 and 4). Sharpness via `pathwidth_four_sharp` (33-vertex witness with explicit $K_5$ minor).
- **`Round6Proof.MinorBound.width_of_minor`:** Minor-model lower bound on treewidth: if $G$ admits disjoint connected branch sets forming a minor model of minimum degree $\ge d$, then every `EliminationOrder G w` satisfies $d \le w$ (in particular, a $K_5$ minor certifies $\operatorname{tw}(G) \ge 4$).

### 3. Girth & Triangle-Free Hierarchy Through Treewidth ≤ 5 and Peeling Width ≤ 4 — `Round5Search.lean`, `Round6Search.lean`, `Round7Search.lean`

- **`Round5Search.triangle_or_square_of_width_three`:** Every nonempty $\delta(G) \ge 3$ graph of treewidth $\le 3$ has girth $\le 4$ (triangle-free $\implies C_4$).
- **`Round6Search.WidthFourGirth.triangle_square_or_pentagon_of_width_four` & `four_or_eight_of_triangle_free_width_four`:** At treewidth $\le 4$, maximum girth is **5** (attained by Petersen, `petersen_width_four_girth_five`), and every triangle-free graph contains **$C_4$ or $C_8$**.
- **`Round7Search.WidthFiveGirth.girth_le_six_of_width_five` & `four_eight_or_sixteen_of_triangle_free_width_five`:** At treewidth $\le 5$, maximum girth is **6** (attained by Heawood, `heawood_width_five_girth_six`), and every triangle-free graph contains **$C_4, C_8,$ or $C_{16}$** (sharp via a 30-vertex cubic graph of exact treewidth 5, `triangle_free_width_five_sharpness`).
- **`Round6Search.four_or_eight_of_peeling_width_le_four`:** If deleting a cubic vertex leaves sequential deficient-frontier peeling width $\le 4$, then $G$ contains $C_4$ or $C_8$.
- **`Round7Search.certificate_iff_eliminationOrder`:** Formal equivalence between `Round5Search.EliminationCertificate G k` and `Round5Proof.Elimination.EliminationOrder G k`.

### 4. Global Minimal Counterexample Bounds, Algebraic & Extremal Results — `Structural.lean`, `Algebraic.lean`, `Counterexample.lean`

- **Strengthened global bounds on a lexicographically minimal counterexample** (minimizing $n = |V|$ then $m = |E|$, with $c$ cubic vertices):
  - `MinimalCounterexample.edge_bound_of_twelve_le`: $m \le 2n - 6$ for $n \ge 12$, and `MinimalCounterexample.cubic_count_of_thirty_seven_le`: $3c \ge 2n + 7$ for $n \ge 37$ — improving the bounds $m \le 2n - 2$ and $3c \ge 2n + 3$ of Ducoffe–Dumitru (`arXiv:2609.28594`) by $+4$ via pure-kernel 9- and 11-vertex core certificates.
  - Formalizations of Ducoffe–Dumitru Lemma 2.1 (`EdgeContraction.edge_on_power_succ_cycle`: every edge of a minimal counterexample lies on a $(2^k+1)$-cycle) and Theorem 4.2 (`conjecture_iff_one_port`: equivalence with a single degree-2 vertex), together with `conjecture_iff_nonbipartite`, `conjecture_iff_three_port_path`, and the $11/7$-density 2-degenerate family `DensityWedge.dense_family`.
- **Algebraic cycle-space theorems (`Algebraic.lean`):** `exists_evenSubgraph_pow_two` (every nonempty $\delta \ge 3$ graph contains an even subgraph of size $2^k$, $k \ge 2$), local Chevalley–Warning single-cycle forcing (`hasSimpleDyadicCycle_of_local_capacity`), `markedCircuitCount_odd_iff_marked_circuit`, and the contraction identity `evenWeightCoeff_contract` ($Z_G + z Z_D = Z_D + z Z_{G/e}$).
- **10,650-vertex cubic construction (`Counterexample.lean`):** Uses Exoo's 15-vertex three-port replacement block $H_{15}$ (`arXiv:1403.5636`, Section 3) on a new 71-sheet cyclic cover of the Petersen graph with chosen cyclic voltages and oriented ports.
  - *Formally verified in Lean 4:* cubic regularity (`Periodic.voltage_cubic`) and an explicit simple 128-cycle (`Periodic.voltage_has_C128`).
  - *Externally verified computationally (and independently confirmed in the Round 5 audit):* connectedness and avoidance of $C_4, C_8, C_{16}, C_{32}, C_{64}$.
  - *Unverified externally:* completeness of the full cycle-length interval $[66, 10650]$.

---

## Independent Verification (Lean 4.36.0)

Requires only [`elan`](https://github.com/leanprover/elan) (which automatically installs `leanprover/lean4:v4.36.0` from `lean-toolchain`) and Python 3. No Mathlib download is needed.

```bash
chmod +x verify.sh
./verify.sh          # Full serial build of all 381 modules (-M 3072 -j 2, peak RSS <= 2.62 GiB) + strict axiom gates
./verify.sh --audit  # Run code scan + VerifyAllAxioms.lean + Audit.lean parser on existing .olean cache
```

`verify.sh` enforces four independent hard gates (any failure exits non-zero):
1. Code-level static scan across all Lean files (comments stripped) banning `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `skipKernelTC`, `maxHeartbeats 0`, and `set_option debug.*`.
2. Strictly serial topological compilation (`1` Lean process at a time, `-M 3072 -j 2`) to prevent memory spikes.
3. [`VerifyAllAxioms.lean`](VerifyAllAxioms.lean): exact raw-type signature checks + official `Lean.collectAxioms` across **every declaration in all 381 `ErdosGyarfas.*` modules** (673,518 declarations).
4. [`Audit.lean`](Audit.lean) piped into [`scripts/check_audit_output.py`](scripts/check_audit_output.py): strict parser verifying all 75 headline theorems match 1-to-1 with only `{propext, Classical.choice, Quot.sound}`.

---

## 中文简介

- **核心进展（全部经 Lean 4.36.0 纯内核无 Mathlib 独立证明，`381` 模块、`673,518` 条声明仅依赖 `[propext, Classical.choice, Quot.sound]`）**：
  1. **全树宽 $\le 4$ 证毕（紧界 32）**：任意 $\delta(G) \ge 3$ 且树宽 $\le 4$ 的非空有限简单图必含 $C_4, C_8, C_{16},$ 或 $C_{32}$（涵盖任意度数删一点后树宽 $\le 3$ 的全部 apex 图）；Lean 4 同仓验证 106 点立方与 105 点混合度紧界见证图。
  2. **全树宽 $\le 3$（紧界 16）、路径宽 $\le 3$（紧界 8，Lean 4 全称证出最小无 $C_4$ 阶数为 10）、路径宽 $\le 4$（紧界 16，33 点 $K_5$-minor 树宽 4 见证）**与**删立方点树宽 $\le 2$ / 剥离宽 $\le 4$（紧界 8）**全部证毕。
  3. **树宽 $\le 3, 4, 5$ 围长与无三角形定理阶梯**：树宽 $\le 3$ 围长 $\le 4$ 且无三角形含 $C_4$；树宽 $\le 4$ 围长 $\le 5$（Petersen 取等）且无三角形含 $C_4/C_8$；树宽 $\le 5$ 围长 $\le 6$（Heawood 取等）且无三角形含 $C_4/C_8/C_{16}$（30 点树宽 5 立方图取等）。
- **自然语言可读论文**：英文排版 PDF 见 [`paper/main.pdf`](paper/main.pdf)（LaTeX 源码 [`paper/main.tex`](paper/main.tex)），完整中文可读版见 [`paper/paper_zh.md`](paper/paper_zh.md)。
- **外部计算复现与历史审计**：全部外部最小阶与路径宽 5 / 树宽 5 计算程序见 [`computational/`](computational/README.md)；独立第三方第五、六轮审计存档于分支 `audit/round5-round6-2026-11-28`，所提全部工程与措辞问题已在本版修复完毕。

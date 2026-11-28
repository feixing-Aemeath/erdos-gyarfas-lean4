# Reproducible External Computational Verifiers

All **main bounded-width theorems** (treewidth $\le 3$, treewidth $\le 4$, apex-of-treewidth-3, pathwidth $\le 3$, pathwidth $\le 4$, peeling-frontier width $\le 4$, treewidth $\le 4$ girth/triangle-free, treewidth $\le 5$ girth/triangle-free) and all **cycle-length sharpness witnesses** (10, 33, 34, 105, 106, 30 vertices, Petersen, Heawood) are **formally verified inside the pure Lean 4.36.0 kernel** in `ErdosGyarfas/`.

This directory provides self-contained C++20 and Python 3 sources for every **external computational result** reported in the paper:
1. Exact **minimum vertex orders** for length-bound witnesses ($\le 33$ excluded for treewidth 3, $\le 32$ for pathwidth 4, $\le 104$ for treewidth 4, $\le 29$ for triangle-free treewidth 5, $\le 23$ for pathwidth 5),
2. The computational **pathwidth $\le 5 \implies C_4 \lor C_8 \lor C_{16}$** closure (70,798 $S_5$-orbits + literal transition cross-check, sharp minimum order 24),
3. The **treewidth $\le 5$ triangle-count lower bound** ($\ge 3$ triangles required to avoid $C_4, C_8, C_{16}$ for $\delta(G) \ge 3$),
4. Exact treewidth certification for the **80-vertex treewidth-5 witness** and **classical cages** (Heawood 5, McGee 7, Coxeter 7, Tutte–Coxeter 8).

> **Compiler & Completion-Marker Policy:**
> - **Compiler:** Requires a C++20 compiler (`clang++` or `g++` 14+, tested on macOS Apple Clang and Linux GCC 14.2 with `-std=c++20 -O2` or `-O3`). All files include explicit standard headers (including `<cstdint>`). Most programs include `r4_direct_heap.hpp` (optional heap cap `-DR4_HEAP_MIB=...`) and run in under 256 MiB RAM.
> - **Always inspect the completion marker:** Some search binaries exit with code `0` even if a user-supplied state, operation, or heap cap is hit (`CAPPED`, `limit`, `feasible -1`). Do **not** treat exit code `0` alone as a completed exhaustion; check the exact completion line listed under each command below.

---

## Reproduction Commands (run from `computational/`)

### 1. Exact Minimum Order 34 for $(C_4, C_8)$-Free Treewidth $\le 3$
```bash
c++ -std=c++20 -O3 -DR4_HEAP_MIB=128 minimum_literal.cpp -o /tmp/min_tw3
# Argument is max interior vertex count (1..31; total order = interior + 3):
/tmp/min_tw3 31
# Expected completion: 13,988 eligible root completions excluded through interior cost 30 (order 33);
# first witness constructed at interior cost 31 (order 34).

# Independent 3-terminal summary closure (args: mode target profile max_interior max_ops out_prefix):
c++ -std=c++20 -O3 -DR4_HEAP_MIB=128 r5_transfer.cpp -o /tmp/r5_transfer
/tmp/r5_transfer tree 16 mixed 100 100000000 /tmp/tw3_16
# Expected completion: 19 states, 460,532 candidates, `found 0 limited 0`.
```

### 2. Exact Minimum Order 33 for $(C_4, C_8)$-Free Pathwidth $\le 4$
```bash
c++ -std=c++20 -O3 r6_path_transfer.cpp -o /tmp/r6_path_transfer
# Args: width max_forbidden_len state_cap max_leaf_depth (29 forgotten vertices = order 33):
/tmp/r6_path_transfer 4 8 350000 29
# Expected completion: `WITNESS order 33` (336,824 stored states; must NOT print `CAPPED`).
# Note: omitting the 4th argument (`29`) hits the 350,000-state cap at depth 28 (`CAPPED`) with exit 0.

# Independent literal-graph closure for pathwidth 4 (forbidding 4, 8, 16):
c++ -std=c++20 -O3 r6_path_literal.cpp -o /tmp/r6_path_literal
/tmp/r6_path_literal
# Expected completion: 370 literal states, 53,280 transitions (27,322 degree, 24,856 cycle, 1,102 successor).
```

### 3. Exact Minimum Order 105 (General) / 106 (Cubic) for $(C_4, C_8, C_{16})$-Free Treewidth $\le 4$
```bash
# Independent 4-terminal symbolic & literal closures (2,334 boundary states):
c++ -std=c++20 -O3 -DR4_HEAP_MIB=172 r6_four_boundary.cpp -o /tmp/eg6_literal
c++ -std=c++20 -O3 -DR4_HEAP_MIB=172 r6_four_symbolic.cpp -o /tmp/eg6_symbolic
/tmp/eg6_symbolic tree d32 130 12000 60000000 22000000000 /tmp/eg6_all_sym
# Expected completion: 2,334 states, `found 0 closed 1 limit none`.

# Centroid exclusion through order 104 and witness reconstruction at order 105:
c++ -std=c++20 -O3 -DR4_HEAP_MIB=190 r6_minimum.cpp -o /tmp/eg6_min
/tmp/eg6_min 105 /tmp/eg6_minimum exact
/tmp/eg6_min 105 /tmp/eg6_center exact half
# Expected completion: `center 104 ... found 0`, then `center 105 ... found 1`, `all_centers_through 105 found 1`.
# Cubic minimum 106 follows immediately from parity of odd-degree vertices and the Lean-verified 106-vertex witness.
```

### 4. Exact Minimum Order 30 for Triangle-Free $(C_4, C_8)$-Free Treewidth $\le 5$ (Both Centroid Cases)
A weighted centroid of the 5-clique/6-clique incidence tree of a spanning 5-tree of order $N \le 29$ ($m = N - 5 \le 24$) falls into exactly two exhaustive cases:
- **Case A (Shared 5-face pair split):** two 5-terminal pieces of interior cost at most $\lceil 2m/3 \rceil \le 16$ glued across a common 5-clique (`r7_pw5_triangle_extract.cpp` + `r7_pw5_triangle_twjoin.cpp`).
- **Case B (6-bag centroid):** arbitrarily many 5-terminal pieces of interior cost $< m/3$ ($\le 7$) glued onto the six 5-faces of a central 6-clique (`r7_pw5_triangle_centroid.cpp`).

Both programs fail closed (exit code `2`) if the prefix catalogue terminates early due to any state, operation, or heap cap, or if the exported prefix depth is below $\lceil 2(N-5)/3 \rceil$.

```bash
c++ -std=c++20 -O2 -DR4_HEAP_MIB=170 r7_pw5_triangle_extract.cpp -o /tmp/r7extract
c++ -std=c++20 -O2 r7_pw5_triangle_twjoin.cpp -o /tmp/r7fivejoin
c++ -std=c++20 -O2 -DR4_HEAP_MIB=150 r7_pw5_triangle_centroid.cpp -o /tmp/r7sixcenter

# Case A (5-face pair split through order 29, required prefix = 16):
/tmp/r7extract 16 105000 /tmp/r7tri16.data
# Expected completion: `found 0 closed 0 stop order P 136 J 373 ...` and `exported 136`.
/tmp/r7fivejoin /tmp/r7tri16.data 29 /tmp/r7tri29_none.edges
# Expected completion: `order 29 ... root_masks 531592 found 0`.

# Case B (6-bag centroid through order 29):
/tmp/r7sixcenter 29
# Expected completion: `six_centers_through 29 max_piece_cost 7 bag_states 92 accepted 0`.

# Positive control at order 30 (required prefix = 17):
/tmp/r7extract 17 105000 /tmp/r7tri17.data
/tmp/r7fivejoin /tmp/r7tri17.data 30 /tmp/r7tri30.edges
# Expected completion: `witness 30 ...`, `order 30 ... found 1`.
```

### 5. Computational Pathwidth $\le 5 \implies C_4 \lor C_8 \lor C_{16}$ and Minimum Order 24
```bash
c++ -std=c++20 -O3 r7_pw5_transfer.cpp -o /tmp/r7_pw5
# Args: target_length state_cap out_prefix:
/tmp/r7_pw5 16 100000 /tmp/pw5_16
# Expected completion: 70,798 states, 13,593,216 moves, `result closed`.

# Literal-graph semantic cross-check over all 70,798 retained states and 13,593,216 moves:
c++ -std=c++20 -O3 r7_pw5_literal.cpp -o /tmp/r7_pw5_lit
/tmp/r7_pw5_lit 16 100000 1
# Expected completion: `all_agree 1`.
# Note: this cross-checks every transition and root decision via literal-graph DFS on the retained state set.

# Centered split exclusion through order 23 & witness at order 24 (saved in r7_pw5_center_witness.edges):
c++ -std=c++20 -O3 r7_pw5_center.cpp -o /tmp/r7_pw5_center
/tmp/r7_pw5_center 24 /tmp/pw5_24
# Expected completion: all orders <= 23 rejected; first witness at order 24.
```

### 6. Treewidth $\le 5$ Triangle-Count Bound ($\ge 3$ Triangles for $\delta(G) \ge 3$ Avoiding $C_4, C_8, C_{16}$)
```bash
# (a) Complete literal 5-terminal / 6-terminal catalogue allowing at most 1 triangle (proves interior cost <= 15,
# hence any tw<=5 graph with <= 2 triangles rooted at a bag containing one triangle has order <= 6 + 15 = 21):
c++ -std=c++20 -O2 r7_pw5_graft_triangle_cap.cpp -o /tmp/r7tricap
/tmp/r7tricap 16 100000 1000000000 /tmp/r7tricap16 1
# Expected completion: `found 0 closed 1 stop fixed P 1019 J 2750 root 36652` (max interior cost 15).

# (b) Closest-two-triangles edge-extension exclusion through order 32 (excludes order <= 21 and up to 32):
c++ -std=c++20 -O2 r7_pw5_graft_two_lower.cpp -o /tmp/r7twolower
/tmp/r7twolower 32 0 27 2000000000
# Expected completion: all 82 distance cases (bow tie + distances 1..27) report exhausted with 0 survivors.
```

### 7. Exact Treewidth 5 of the 80-Vertex Witness & Classical Cages (Heawood, McGee, Coxeter, Tutte–Coxeter)
```bash
# (a) 80-vertex witness: verify degrees, no C4/C8/C16, explicit C32, width-5 elimination order,
#     and explicit 22-vertex minor matching r7_tw5_graph80_kernel.txt:
python3 verify_graph80_tw5.py
# Expected completion: `GRAPH80_VERIFIED_OK: ... width_upper=5 minor22_edges=40/40`.

# (b) Exact treewidth solver on the 22-vertex minor and on named cages (regenerate cages via r7_tw5_bases.py):
python3 r7_tw5_bases.py   # regenerates r7_tw5_cages.txt (Heawood, McGee, Coxeter, Tutte-Coxeter)
c++ -std=c++20 -O3 -DR4_HEAP_MIB=128 r7_tw5_named.cpp -o /tmp/r7_named
/tmp/r7_named r7_tw5_graph80_kernel.txt
# Expected completion: `graph80 width 4 feasible 0` and `graph80 width 5 feasible 1 ... checked 5`.

/tmp/r7_named r7_tw5_cages.txt Heawood
/tmp/r7_named r7_tw5_cages.txt McGee
/tmp/r7_named r7_tw5_cages.txt Coxeter
/tmp/r7_named r7_tw5_cages.txt TutteCoxeter
# Expected completion: every width < tw(G) reports `feasible 0` (must NOT be `feasible -1`),
# and exact width reports `feasible 1 ... checked <tw>` (Heawood=5, McGee=7, Coxeter=7, Tutte-Coxeter=8).
```

### 8. Independent Reproduction of Width-5 Girth & Triangle-Free Closures (Also Formally Proved in Lean 4)
```bash
c++ -std=c++20 -O2 -DR4_HEAP_MIB=128 r7_tw5_transfer.cpp -o /tmp/r7_tw5
/tmp/r7_tw5 g6 30 120000 3000000 /tmp/r7_girth
# Expected completion: `found 0 closed 1 stop fixed P 8 J 11`.
/tmp/r7_tw5 t16 30 120000 3000000 /tmp/r7_tri16
# Expected completion: `found 0 closed 1 stop fixed P 33 J 98`.
```

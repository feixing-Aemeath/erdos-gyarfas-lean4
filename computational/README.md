# Reproducible External Computational Verifiers

All **universal bounded-width theorems** (treewidth $\le 3$, treewidth $\le 4$, apex-of-treewidth-3, pathwidth $\le 3$, pathwidth $\le 4$, peeling-frontier width $\le 4$, treewidth $\le 4$ girth/triangle-free, treewidth $\le 5$ girth/triangle-free) and all **cycle-length sharpness witnesses** (10, 33, 34, 105, 106, 30 vertices, Petersen, Heawood) are **formally verified inside the pure Lean 4.36.0 kernel** in `ErdosGyarfas/` with zero external dependencies.

This directory provides the self-contained C++20 sources for every **external computational result** mentioned in the paper and reports — specifically:
1. Exact **minimum vertex orders** for length-bound witnesses (excluding all smaller orders: $\le 33$ for treewidth 3, $\le 32$ for pathwidth 4, $\le 104$ for treewidth 4, $\le 29$ for triangle-free treewidth 5, $\le 23$ for pathwidth 5),
2. The computational **pathwidth $\le 5 \implies C_4 \lor C_8 \lor C_{16}$** closure (70,798 $S_5$-orbits, sharp minimum order 24),
3. Exact treewidths of classical cages (Heawood 5, McGee 7, Coxeter 7, Tutte–Coxeter 8) and the 80-vertex treewidth-5 first-$C_{32}$ witness.

Every program includes `r4_direct_heap.hpp` (an optional hard heap-memory guard `-DR4_HEAP_MIB=...`) and runs in well under 256 MB RAM.

---

## Reproduction Commands (from `computational/`)

### 1. Exact Minimum Order 34 for $(C_4, C_8)$-Free Treewidth $\le 3$
```bash
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=128 minimum_literal.cpp -o /tmp/min_tw3
/tmp/min_tw3 34 /tmp/tw3_min
# Independent 3-terminal summary closure:
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=128 r5_transfer.cpp -o /tmp/r5_transfer
/tmp/r5_transfer tree 16 mixed /tmp/tw3_16
```

### 2. Exact Minimum Order 33 for $(C_4, C_8)$-Free Pathwidth $\le 4$
```bash
clang++ -std=c++20 -O3 r6_path_transfer.cpp -o /tmp/r6_path_transfer
/tmp/r6_path_transfer 4 8 /tmp/pw4_8
clang++ -std=c++20 -O3 r6_path_literal.cpp -o /tmp/r6_path_literal
```

### 3. Exact Minimum Order 105 (General) / 106 (Cubic) for $(C_4, C_8, C_{16})$-Free Treewidth $\le 4$
```bash
# Independent 4-terminal symbolic & literal closures (2,334 boundary states):
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=172 r6_four_boundary.cpp -o /tmp/eg6_literal
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=172 r6_four_symbolic.cpp -o /tmp/eg6_symbolic
/tmp/eg6_symbolic tree d32 130 12000 60000000 22000000000 /tmp/eg6_all_sym
# Centroid exclusion through order 104 and witness reconstruction at order 105:
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=190 r6_minimum.cpp -o /tmp/eg6_min
/tmp/eg6_min 105 /tmp/eg6_minimum exact
/tmp/eg6_min 105 /tmp/eg6_center exact half
```

### 4. Computational Pathwidth $\le 5 \implies C_4 \lor C_8 \lor C_{16}$ and Minimum Order 24
```bash
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=192 r7_pw5_transfer.cpp -o /tmp/r7_pw5
/tmp/r7_pw5 d16 /tmp/pw5_16
# Independent literal-graph DFS verifier:
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=192 r7_pw5_literal.cpp -o /tmp/r7_pw5_lit
# Centered split exclusion through order 23 & witness at order 24 (saved in r7_pw5_center_witness.edges):
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=192 r7_pw5_center.cpp -o /tmp/r7_pw5_center
/tmp/r7_pw5_center 24 /tmp/pw5_24
```

### 5. Exact Minimum Order 30 for Triangle-Free $(C_4, C_8)$-Free Treewidth $\le 5$, Exact Cage Treewidths & 80-Vertex Witness
```bash
# 5-terminal / 6-terminal triangle-free closure & centroid exclusion through order 29:
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=128 r7_tw5_transfer.cpp -o /tmp/r7_tw5
/tmp/r7_tw5 g6 30 120000 3000000 /tmp/r7_girth
/tmp/r7_tw5 t16 30 120000 3000000 /tmp/r7_tri16
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=128 r7_pw5_triangle_centroid.cpp -o /tmp/r7_tri_centroid
# Exact treewidth decision engine (Heawood=5, McGee=7, Coxeter=7, Tutte-Coxeter=8):
clang++ -std=c++20 -O3 -DR4_HEAP_MIB=128 r7_tw5_named.cpp -o /tmp/r7_named
```
Saved witness edge lists:
- `r7_pw5_center_witness.edges`: 24-vertex cubic graph of exact pathwidth 5 avoiding $C_4, C_8$ (330 cycles of length 16).
- `r7_tw5_graph80.edges`: 80-vertex graph of exact treewidth 5 avoiding $C_4, C_8, C_{16}$ (765,819 cycles of length 32).

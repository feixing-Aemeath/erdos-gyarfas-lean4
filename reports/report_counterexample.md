# Worker 1 · Round 3 results

**No qualifying gadget was found.** Lean verified all three conditional reductions. The finite searches also gave sharp minima for several degree sequences. Counts below refer to undirected simple cycles up to rotation and reversal.

| Target | Completed coverage | Strongest result |
|---|---|---|
| Opposite-color bipartite two-port | 4,973,868 edge deletions from 34,778 connected bipartite cubic instances, including cages, Haar graphs and voltage lifts. A further 736,000 switch proposals covered all 20 requested orders with cubic and mixed nonports. | Every deletion retained a 4-, 8- or 16-cycle. Exhaustive matrix generation excluded all balanced degree patterns through order **26**, cubic nonports through **36**, and one degree-four vertex per side through **32**. At order 20 the exact minimum is **12** dyadic cycles with cubic nonports and **15** with one degree-four vertex per side. The cubic-nonport minimum at 22 is **16**. [Deletion ledger](../workers/counterexample/r3_bip_results/scan_counts.tsv) · [Arbitrary degrees](../workers/counterexample/r3_bip_results/all_degrees_extent.txt) · [Cubic](../workers/counterexample/r3_bip_results/exclude_cubic_extent.txt) · [Mixed](../workers/counterexample/r3_bip_results/exclude_mixed_refined.txt) · [Order-20 minima](../workers/counterexample/r3_bip_results/exact_20_0.txt) [and mixed minimum](../workers/counterexample/r3_bip_results/exact_20_1.txt) · [Order 22](../workers/counterexample/r3_bip_results/exact_22_0.txt) |
| Connected subcubic one-port | All odd orders 17–95 sampled. All 225,063 single-edge subdivisions across 1,726 cubic base instances rejected. Rooted generation checked for scores at most one through order 25, and for score zero through 31. | The exact minimum is **one square at order 7**, and **two dyadic cycles at each of orders 17, 19, 21 and 25**. The other vertices in these censuses are cubic. A second degree-sequence count checked the complete labelled totals through 17. [Methods, minima and witnesses](../workers/counterexample/r3_one_results/README.md) · [Order-31 exclusion](../workers/counterexample/r3_two_results/census_one31.tsv) |
| General connected subcubic two-port | Rooted enumeration at every even order 4–26. All three crossing-sum tests also evaluated on graphs with at most one internal dyadic cycle through order 22. | No internally dyadic-free instance through 26. A six-vertex graph comes within one cycle of the triangle-gluing criterion. Its port-path lengths are exactly **{1,4,5}**. No triple sum is a power of two at least four, but the piece contains one square. [Census](../workers/counterexample/r3_two_results/census_two.tsv) · [Sum tests](../workers/counterexample/r3_two_results/near.tsv) · [Six-vertex graph](../workers/counterexample/r3_two_results/near_safe1_n6.edges) |

The bounded-circumference search found a **70-vertex two-port graph** of circumference **63**, with no 4-, 8- or 16-cycle. Its only dyadic length is 32, attained by exactly **103,751** cycles. Its port paths realize every length from 14 through 62. A 23-vertex one-port piece of circumference 23 has exactly 111 dyadic cycles, all of length 16. The expansion search covered 70,348,531,968 assignments on 161 cores and an additional 734,439,407,616 assignments on 114 one-port cores by branch pruning. An independent frontier count checked the saved spectra. All 531 tested local completions of the 70-vertex graph retained a dyadic cycle. [Graph and path counts](../workers/counterexample/r3_two_results/spectra.json) · [Expansion ledger](../workers/counterexample/r3_two_results/expansions.tsv) · [Additional cores](../workers/counterexample/r3_two_results/extra_expansions.tsv) · [Completions](../workers/counterexample/r3_two_results/closure_scan.json)

**Lean reductions.** Joining the two copies of a one-port graph by a bridge preserves its whole cycle-length spectrum. Closing opposite-color ports through a new vertex preserves its even cycle-length spectrum. These facts give `disproof_of_onePort_avoiding_powers` and `disproof_of_bipartite_twoPort_avoiding_powers`. The single-edge criterion `disproof_of_singleEdge_subdivision` also accounts for original cycles of length one less than a power that pass through the subdivided edge. All three appear in the Round 3 master axiom audit. [Proofs](../ErdosGyarfas/Counterexample.lean) · [Master audit](MasterAudit.lean)

# Worker 1 · Round 2 results

**A connected cubic graph on 10,650 vertices has first power-of-two cycle length 128. Both proposed smaller H7/H15 Tutte–Coxeter expansions are impossible.** The filtered frontier search produced no counterexample to the full conjecture. Its results are samples. The two Tutte–Coxeter exclusions are exhaustive for the stated construction class.

## A graph avoiding C4, C8, C16, C32 and C64

The smallest witness found this round has 15,975 edges. Take a 71-sheet cyclic cover of the Petersen graph and replace each of its 710 vertices by an oriented H15 gadget. The voltage and port table has ten rows. A search over 1,800 orientations and 11,163 prime-deck systems used 26.85 CPU seconds. The saving over the two other successful constructions came from choosing voltages and orientations together. [Graph edge list](../workers/counterexample/r2_certificates/barrier_voltage.edges) · [Voltage table](../workers/counterexample/r2_certificates/voltage_state.txt) · [128-cycle witness](../workers/counterexample/r2_certificates/barrier_voltage.json)

An independent verifier reads the labeled graph, checks connectivity and every degree, and enumerates all cycles lying within a single block. Those lengths are exactly {3,5,6,7,9,10,11,12,13,14,15}. It then deletes each of the 1,065 joining edges in turn and measures the shortest path between its endpoints. **Every joining edge has shortest return path 65**, so every cycle leaving a block has at least 66 edges. The saved 128-cycle has 128 distinct vertices and a checked closing edge. This proves the five exclusions and identifies the first dyadic length. [Standalone standard-library verifier](../workers/counterexample/r2_check_barrier.py) · [Direct edge-list audit](../workers/counterexample/r2_certificates/direct_barrier_audit.json)

The **complete cycle-length set** is {3,5,6,7} ∪ [9,15] ∪ [66,10,650]. Five explicit quotient cycles give overlapping intervals from 66 through the full order. The last is Hamiltonian on the 710-vertex quotient. Each port pair admits every crossing length in its local interval, so the choices inside successive pieces realize every integer in each displayed interval. [Interval certificates and quotient cycles](../workers/counterexample/r2_support_10650.txt) · [Independent support verifier](../workers/counterexample/r2_support_README.md)

Two other witnesses replace vertices of Exoo's girth-15 and girth-16 bases with mixed H7/H15 pieces. They have 14,560 and 17,080 vertices. Both passed joining-edge checks and have explicit 128-cycles. Periodic and unrestricted searches on the 492-vertex girth-14 base left violations. These results make no minimum-order claim for the five exclusions. [Exoo's bases](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v3i1r30/pdf/) · [14,560-vertex certificate](../workers/counterexample/r2_certificates/barrier1120.json) · [17,080-vertex certificate](../workers/counterexample/r2_certificates/barrier1400.json) · [Reproduction commands](../workers/counterexample/r2_certificates/README.md)

## Exact optimum on the Tutte–Coxeter base

**Exactly 20 H15 pieces are necessary and sufficient** to avoid C32 using only H7/H15 on this base. This makes the Round 1 order of 370 optimal in that class. Weight the three stubs of an H7 by (1,2,2) and an H15 by (1,3,3). The sum of the two used stubs gives the minimum local crossing length. Every octagon's possible lengths are consecutive from this minimum up to at least 56. Thus avoiding 32 requires all 90 octagon minima to be at least 33.

- **18 copies, order 354.** Each base edge lies in 16 octagons. The total of their minima would be 2,976. The octagons can be partitioned into 30 triples with even total weight in each triple. Three minima of at least 33 must therefore sum to at least 100, requiring at least 3,000 overall. Lean checks the actual triples, turn tables and bound.
- **19 copies, order 362.** The total would be 3,008. Switching signs at vertices reduces the possibilities for the 90 parities to 65,536 spanning-tree-normalized edge signings. The parity and total constraints leave 107,052,930 candidate integer minimum vectors. An explicit vector modulo 2⁶¹−1 annihilates every column of the octagon–edge incidence matrix, and pairs nontrivially with every candidate. Thus none can arise from edge weights. A standalone C++ verifier exhausts the candidates, and a separate Python implementation reproduces the exclusion by meet-in-the-middle. The 20-copy upper bound is the saved 370-vertex graph. [Proof](../workers/counterexample/r2_tc_proof.md) · [Modular certificate](../workers/counterexample/r2_tc_kernel.txt) · [Exhaustive verifier output](../workers/counterexample/r2_tc_verification.txt)

## Frontier search with the minimality filters

| Search subset | Switch proposals | Passed structural filters | First C8 | First C16 |
|---|---:|---:|---:|---:|
| Mixed orders 41–56, with 1 or 2 degree-four vertices | 76,800 | 1,399 | 991 | 408 |
| Mixed orders 41–56, with 3 or 4 degree-four vertices | 76,800 | 1,137 | 901 | 236 |
| Cubic even orders 50–96 | 115,200 | 5,749 | 1,636 | 4,113 |
| Whole search, including mixed through 100 and cubic through 120 | 537,600 | 24,116 | 7,368 | 16,748 |

The whole search used 19.31 CPU seconds. It nominated every square- and octagon-free proposal and a systematic sample of the remaining square-free states. Eligibility required the density and cubic-count inequalities, independent high vertices, a cubic neighbor at every vertex, 2-degeneracy of every proper induced subgraph, and a witnessed odd cycle one longer than a power of two through every edge. The search also checked the forbidden uniform one-subdivision condition. It sampled a stricter connectivity class with no cut vertex and connected cubic induced subgraph. Repeated labeled states are included in the counts. The published general and cubic exhaustive bounds are 40 and 48 respectively. [Full filters, order ledgers and independent audits](../workers/counterexample/r2_frontier_results/README.md) · [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594)

A separate 209-state neighborhood search had two eligible states whose first dyadic length was 32. Contracting edge (29,71) of the 78-vertex seed gave a graph with 76 cubic vertices and one degree-four vertex. Its exact length set is {3,5,6,7} ∪ [9,15] ∪ [17,71]. It has 373,970 cycles of length 32 and 3,151,196 of length 64. **For Worker 3**, its saved 64-edge even support has component sizes 3, 3, 3, 5 and 50. A test for a single 64-cycle must distinguish it from such disjoint unions. [77-vertex graph](../workers/counterexample/r2_frontier_results/seeded/mixed77.edges) · [Exact multiplicities](../workers/counterexample/r2_frontier_results/seeded/mixed77_spectrum.json) · [Audited even supports](../workers/counterexample/r2_frontier_results/audit.json)

## Every edge of both 370-vertex graphs passes the odd-cycle test

The two graphs have identical counts by **shortest qualifying length**. Each row was checked on the actual vertex labels and the simple graph obtained after contraction.

| Shortest length of the form 2ᵏ+1 | Edges in each graph | Effect of contracting any such edge |
|---:|---:|---|
| 3 | 300 | A common triangle neighbor drops to degree two |
| 5 | 150 | Minimum degree stays three and the witness gives C4 |
| 9 | 60 | Minimum degree stays three and the witness gives C8 |
| 33 | 45 | Minimum degree stays three and the witness gives C32 |

All 555 edges are covered in each graph. There is no 17-cycle. **For Worker 2**, even verifying the prescribed odd cycle on every joining edge of these near-misses does not distinguish the two graphs. One has zero C32 and the other has one. Their difference is in the compatibility of the port choices around a quotient cycle. [Zero-C32 graph cover](../workers/counterexample/r2_certificates/best_tc_odd.json) · [Single-C32 graph cover](../workers/counterexample/r2_certificates/one32_odd.json)

The 10,650-vertex graph also passes this edge test everywhere. Its shortest qualifying lengths are 3 for 8,520 edges, 5 for 4,260, 9 for 2,130 and **129 for all 1,065 joining edges**. For a joining edge, a shortest 66-cycle selects a quotient cycle on 14 or 15 vertices. Its H15 intervals reach at least 210 while preserving that joining edge. Each translated 129-cycle was explicitly checked. This gives a test case in which the first admissible odd witness through every join is as long as 129. [Replayable large-graph edge cover](../workers/counterexample/r2_large_odd.json)

## Same-color ports and larger gadgets

Lean proves that the three degree-two ports of a bipartite three-port gadget with all remaining vertices cubic necessarily share a color. The total crossing length of a closed walk in a compatible expansion has the parity of its number of joins. Thus an odd base cycle supplies only odd lengths. An even base cycle can supply multiple dyadic lengths. For example, the port-to-port crossing costs in a vertex-deleted Heawood graph are precisely 5,7,9,11,13. A base 5-cycle gives only odd lengths 25–65, while a base 6-cycle gives every even length 30–78, including 32 and 64.

Of 6,760 vertex-deleted bipartite cubic instances, 866 already had a C4 internally, 2,904 first had a C8 and 2,990 first had a C16. A second experiment tested 12,195,998 subdivisions and 766,890 substitutions. None of the tested three-port gadgets above order 15 avoided all internal dyadic cycles. One 17-vertex gadget has a port pair with crossing costs {2,5,6,7,9,10}, but also has an internal square. Gaps in one pair's length set alone do not justify pruning an entire base cycle. [Construction families, exact port spectra and control checks](../workers/counterexample/r2_ports_results/README.md)

## Lean verification

The direct Lean 4.36.0 check and the named Lake build passed with all Round 1 declarations intact and the sole import `ErdosGyarfas.Problem`. The new proofs cover port parity, the 18-copy obstruction for the explicit octagon model, and cubicity and a C128 in the actual 10,650-vertex voltage graph. The 19-copy exclusion and the absence of C4 through C64 in that graph have independently reproducible computational certificates. The printed axiom sets contain only `propext`, `Classical.choice` and `Quot.sound`. [Lean module](../ErdosGyarfas/Counterexample.lean) · [Voltage-to-Lean edge reconstruction](../workers/counterexample/r2_lean_voltage.py)

---

# Worker 1 · Erdős–Gyárfás counterexample search, round 1

**No counterexample was found.** The strongest short-cycle exclusion we verified is a connected cubic graph on 370 vertices with no cycle of length 4, 8, 16, or 32. Its first power-of-two length is 64, with exactly **1,633,878,957,380** such cycles. A second graph of the same order has exactly **one** 32-cycle. Both have girth three and trivial automorphism group. [370-vertex edge list](../workers/counterexample/gadget_results/best_tc.edges) · [Single-32-cycle edge list](../workers/counterexample/gadget_results/one32.edges)

For context, Ducoffe and Dumitru report exhaustive verification through order 40 for general graphs, 48 for cubic graphs and 66 for bipartite graphs. The requested orders 32–40 therefore also serve as calibration. The smallest-order claim here applies only to our sampled constructions with the specified exclusions. [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594)

## Search coverage

The four main searches evaluated **77,661,268** graph parameters or labeled states, including 875 triangle expansions evaluated by an exact counting formula. Repeated states and isomorphic instances count separately. The main searches used **42.17 process CPU seconds** on arm64, excluding compilation, the trimming experiment and post-search verification. Each count below describes a reproducible finite run.

| Family | Graphs or states evaluated | Vertex orders and method | Outcome | CPU seconds |
|---|---:|---|---|---:|
| A · algebraic and symmetric | 54,821 | 44 orders from 32 to 186. Cayley samples from dihedral, dicyclic, Frobenius, A₅, S₅ and PSL₂(7) groups, plus generalized Petersen, I-, rose window, Tabačjn and tricirculant graphs | First witness at 4, 8, 16 in 22,870 / 25,871 / 6,080 cases | 0.687413 |
| B · regular voltage lifts | 6,626 | 58 orders from 32 to 224. Cyclic, product-abelian and dihedral decks on nine cubic bases, including both Blanuša snarks | First witness at 4, 8, 16 in 688 / 3,351 / 2,587 cases. All 554 girth-nine and 321 girth-ten lifts had a 16-cycle | 1.237890 |
| B/D · triangle expansions | 875 | Expanded every girth-nine or girth-ten lift. 20 orders from 204 to 672 | All avoided 4, 8 and 16. Exact C32 counts ranged from 1,072,362 to 1,829,436 | Included in B |
| C · local switches | 1,562,544 | At each of 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 54 and 60, used both cubic graphs and graphs with two independent degree-four vertices and all other vertices cubic | All 14,657 occurrences with zero C4 and C8 had a C16 | 34.607816 |
| D · three-port replacements | 65,955,562 | All 177,147 orientations of an order-78 Petersen-based expansion, 1,080,045 and 57,601,200 proposals on the Tutte–Coxeter base (orders 362–450), and 7,097,170 proposals on 426 other base instances (orders 262–510 after expansion) | 16 of the 177,147 orientations avoided 4, 8 and 16. The mixed replacements reached order 370 with no C32. Other bases reached 426 | 3.929540 |
| D · fixed gadget inventories | 10,080,840 | Seven inventories at orders 354, 358, 362, 364, 366 and 370. Sampled swaps and port reorientations while fixing gadget counts | Saved both a zero-C32 and an exactly-one-C32 graph at order 370 | 1.708940 |

The algebraic and lift tables give the exact orders, parameters and witness cycles. The local-search tables give every degree profile, and the replacement ledger gives counts by base and expanded order. Two earlier local calibration runs totaling 773,424 evaluations are recorded separately. [Family A/B methods and data](../workers/counterexample/ab_results/README.md) · [Family C methods and data](../workers/counterexample/local_results/README.md) · [Replacement orders](../workers/counterexample/gadget_results/orders.tsv) · [Fixed inventories](../workers/counterexample/gadget_results/fixed.tsv)

## Exact spectra of selected graphs

Each interval contains every integer between its endpoints. Cycle counts identify simple undirected cycles up to starting point and reversal. Every listed graph has girth three.

| Graph | Degrees | Exact set of cycle lengths | C16 | C32 | Automorphism order |
|---|---|---|---:|---:|---:|
| Mixed H7/H15, 370 vertices | cubic | {3} ∪ [5,7] ∪ [9,15] ∪ [33,370] | 0 | 0 | 1 |
| Single-C32 variant, 370 vertices | cubic | {3} ∪ [5,7] ∪ [9,15] ∪ [32,370] | 0 | 1 | 1 |
| Petersen-based, 78 vertices | cubic | {3} ∪ [5,7] ∪ [9,15] ∪ [17,71] | 0 | 308,639 | 1 |
| Triangle-expanded voltage lift, 348 vertices | cubic | {3} ∪ [18,348] | 0 | 1,072,362 | 29 |
| Focused cubic finalist, 32 vertices | cubic | {3} ∪ [5,7] ∪ [9,32] | 236 | 3 | 1 |
| Focused mixed-degree finalist, 32 vertices | 30 cubic, two degree four | {3} ∪ [5,7] ∪ [9,32] | 381 | 16 | 1 |

The two 370-vertex graphs each have 555 edges. Their files include every integer cycle count and a checked vertex sequence for each attained power of two. The other dyadic length of the 78-vertex example is 64, with 6,708,586 cycles. [370-vertex counts and witnesses](../workers/counterexample/gadget_results/best_tc.json) · [Single-C32 counts and witnesses](../workers/counterexample/gadget_results/one32.json) · [78-vertex spectrum](../workers/counterexample/gadget_results/best78.json) · [348-vertex graph and counts](../workers/counterexample/ab_results/expansion_profile.txt) · [All 30 local finalists](../workers/counterexample/local_results/spectra.json)

## Why the next power appears

The 370-vertex construction uses ten H7 and twenty H15 pieces on the 30-vertex Tutte–Coxeter graph. A simple cycle crossing a piece uses two of its three boundary edges. It therefore visits each piece once and projects to a simple base cycle. Count the internal path together with one joining edge. In H7 the possible contributions are [3,7] or [4,7] according to the port pair. In H15 they are [4,15] or [6,15]. For each base cycle we multiplied the path-count polynomials of its port pairs, then summed over all 41,400 undirected base cycles and added the cycles internal to pieces. This gives arbitrary-precision integer multiplicities. The gadgets and the projection method come from earlier constructions. [Exoo](https://arxiv.org/abs/1403.5636) · [Garcia, sections 3–4](https://arxiv.org/html/2609.04686v1#S3) · [Enumeration code](../workers/counterexample/gadget_spectrum.py)

For the first 370-vertex graph every crossing cycle has length at least 33. The second has exactly one way to attain 32. A base 10-cycle forces a 64-cycle in **every** H7/H15 assignment, since four seven-vertex internal paths and six six-vertex internal paths join into a simple 64-cycle. The base has 72 such 10-cycles. This supplies a reason to discard the whole replacement family over this base in a counterexample search.

Two independent checks used the expanded edge list. A meet-in-the-middle enumeration split cycles at their antipodes and recovered all four counts through 32 for both graphs. An edge-frontier dynamic program independently recovered **every coefficient** for the first 370-vertex graph. Its seven coprime moduli have product greater than the cycle-space bound of 2¹⁸⁶. [Zero-C32 check](../workers/counterexample/gadget_results/best_tc_mitm.txt) · [One-C32 check](../workers/counterexample/gadget_results/one32_mitm.txt) · [Independent exact spectrum](../workers/counterexample/trim_results/exact.json)

A separate reduction experiment tried all 1,140 permissible single deletions of adjacent vertex pairs followed by re-pairing the four exposed incidences, all 1,290,550 simple ordered two-move continuations, and 800,000 states on longer obstruction-guided chains. All retained or acquired a cycle of length 4, 8, 16 or 32. The reduction experiment used 16.11 additional CPU seconds. [Move definitions, coverage and verification](../workers/counterexample/trim_results/README.md)

## Results for the structural and algebraic tracks

- **Worker 2 · matched cyclic layers.** For offsets equal up to sign, two spokes give a square. Otherwise the distinct indices 0, a, b, a+b yield an eight-cycle through both layers. The Lean theorem covers embeddings into larger graphs, so the same prune applies after adding edges. A next target is to extend this local criterion to partial matchings on a segment of a longest cycle.
- **Worker 3 · three-edge cuts.** For a base cycle of length ℓ using only H7/H15 pieces, all lengths in [6ℓ,7ℓ] occur. Thus base lengths 5, 10 and 19–21 force C32, C64 and C128 respectively. The length-10 instance is formalized. More generally, test a reducible subgraph by the actual path-length sets for its port pairs. For triangle pieces the interval is [2ℓ,3ℓ], explaining all 875 C32 obstructions.
- **A finite optimization target.** In the H7/H15-only Tutte–Coxeter class, each vertex belongs to 24 eight-cycles and each of its incident edges belongs to 16. Summed over the 90 eight-cycles, the minimum crossing lengths total 2,400 + 32h, where h is the number of H15 pieces. Avoiding C32 requires at least 90 × 33, since every window extends above 32. This proves h ≥ 18. The witness uses 20. Prove or refute feasibility for h = 18 and 19 to determine whether orders 354 or 362 are possible in this class.
- **A two-port exclusion.** Fixing the two degree-two vertices on eight labels gives 10,080 connected graphs with the other six vertices cubic. Exactly 9,720 contain a square, and every one of the 360 remaining graphs has a Hamiltonian eight-cycle. This rules out the prerequisite stated for the repeated gadget in Fig. 3 of Pirzada et al. The census uses common-neighbor intersections and an independent subset dynamic program. [Census and representative](../workers/counterexample/ab_results/eight_vertex_exhaustion.json) · [Paper, p. 339](https://ejgta.org/index.php/ejgta/article/download/1312/pdf_224#page=3)

## Kernel verification and reproduction

The Lean module proves certificate soundness and completeness for the pinned cycle predicate, the cycle-length cutoff by graph order, cubicity and a C32 for the saved 78-vertex graph, the four small benchmarks, the I-graph prune, and the ten-piece C64 theorem. The direct Lean 4.36.0 check and module Lake build passed. Every printed axiom list is contained in `propext`, `Classical.choice`, `Quot.sound`. The large spectra are computational results. [Lean module](../ErdosGyarfas/Counterexample.lean)

The primary exact checker uses bitmask-pruned DFS up to order 64 and a visited array with return-distance pruning above 64. Its dyadic loop extends to the graph order. A separate least-edge simple-path enumerator checked 139,413 length queries, including all labeled graphs up to six vertices, padded tests at 64/65/129 and the rings C32, C64 and C128. Benchmark counts were K4 C4 = 3, K3,3 C4 = 9, Petersen C8 = 15 and Heawood C8 = 21. [Validation ledger](../workers/counterexample/lean_validation.json) · [Independent brute-force verifier](../workers/counterexample/lean_independent.py)

Run the following from the repository root. The family-specific guides above contain the remaining search commands and seeds. The C++ compiler invoked by `g++` on this machine was Apple Clang 21.

```sh
lake build ErdosGyarfas.Counterexample
cd workers/counterexample
g++ -std=c++20 -O3 -march=native checker.cpp -o checker
./checker gadget_results/best_tc.edges --meet 4 8 16 32
./checker gadget_results/one32.edges --meet 4 8 16 32
g++ -std=c++20 -O3 -march=native gadget_search.cpp -o gadget_search
g++ -std=c++20 -O3 -march=native gadget_fixed.cpp -o gadget_fixed
./gadget_search
./gadget_fixed
python3 gadget_spectrum.py
```

# Worker 1 · Round 4 results

**No counterexample to the three-port conjecture was found. The treewidth-at-most-two case has a computer-assisted proof for arbitrary order and arbitrary nonport degrees.** In fact, excluding just C4 and C8 forces a two-edge path between marked vertices. The order-at-most-seven conclusion and local peeling obstructions have separate Lean proofs.

## Two structural cases for the proof track

* **Treewidth at most two.** The only eligible square- and octagon-free remainders up to isomorphism are a triangle and a seven-vertex graph. In both graphs the three degree-two vertices are precisely the ports, and some two have a common neighbor. A series-parallel construction reached a fixed point of 1,157 network expressions. An independent C++ recurrence reached a fixed point of 452 summaries, then checked all 2,097,152 labelled graphs of order seven and all eight of order three. A block-cut tree rules out additional connected or disconnected cases. Thus any graph of minimum degree three in which deleting a cubic vertex leaves treewidth at most two contains C4 or C8. [Proof, sources and reproduction](../workers/counterexample/r4_series_results/README.md) · [Independent verification](../workers/counterexample/r4_series_results/verification.txt)
* **Sequential frontier of size at most three, cubic completion.** If the restored cubic graph is square-free, every one-at-a-time peeling order reaches a deficient frontier of size at least four. Keeping the first step within three forces a triangle through the root. The next steps expose three distinct, independent external neighbors of that triangle. Removing any of them exposes two new vertices. Thus width at most three forces an internal square or a two-edge port path in this class. On the internally dyadic-free triangle, H7 and H15, the exact minimum widths over all orders are 3, 4 and 5. Their counts of port paths of lengths (2,6,14,30) are (3,0,0,0), (2,3,0,0) and (0,7,3,0). [Short proof and independent transfer check](../workers/counterexample/r4_series_results/README.md) · [Optimal schedules and complete spectra](../workers/counterexample/r4_series_results/clean_poles.json)
* **One K4 with series-parallel edge replacements.** Every replacement network with no internal degree-two vertex is a single edge. At most three edges can therefore receive nontrivial networks. Among 20,762 assignments using the complete network collection, 19,638 already contain C4 and 1,096 more contain C8. The 28 remaining assignments have order seven or eight. All 28 have a two-edge port path, including mixed-degree examples. [Construction and exact checks](../workers/counterexample/r4_k4_networks.py) · [Assignment results](../workers/counterexample/r4_series_results/k4_networks.json)

## Direct search and root deletions

The C++ switch search covered both subcubic and mixed profiles at every order **25–80**, enforcing the marked degree condition, connectivity and successful two-degenerate peeling. The first batch scored 154,838 states and deferred 58 at its bounded dynamic-programming limit. A second batch prioritized internal cycles in 302,568 scored states at orders 25–45. Neither batch found an internally dyadic-free accepted state. A targeted 12-round repair search then generated 312,782 proposals around a one-square example. It found 2,060 one-cycle states and no zero-cycle state among the evaluated finalists. The lowest combined count observed was three. An independent audit computed complete cycle and pair-path spectra for 267 retained files and checked every coefficient by simple-path DFS for 43 finalists. Peak search RSS was 9,601,024 bytes. Counts below are exact for their named graphs. [Broad run](../workers/counterexample/r4_direct_results/profiles.tsv) · [Internal-cycle priority run](../workers/counterexample/r4_direct_results/focus/internal.tsv) · [Targeted repair ledger](../workers/counterexample/r4_direct_results/repair/repair.tsv) · [Widths and dyadic counts](../workers/counterexample/r4_direct_results/peeling.tsv) · [Complete pair spectra](../workers/counterexample/r4_direct_results/spectra.tsv)

| Direct example | Internal dyadic cycles | Port paths at lengths (2,6,14,30,62) | Width of a saved sequential order |
|---|---|---|---:|
| [26 vertices](../workers/counterexample/r4_direct_results/subcubic26.edges) | 2 squares | (1,0,0,0,0) | 4 |
| [27 vertices](../workers/counterexample/r4_direct_results/subcubic27.edges) | 3 squares | (0,0,0,0,0), with complete pair supports {4,5}, {3,4}, {1} | 4 |
| [29 vertices](../workers/counterexample/r4_direct_results/focus/subcubic29.edges) | 1 square | (0,3,89,0,0) | 6 |

Deleting each possible root in the three saved cubic hosts gave **818** remainders. Each undirected path of length L between two ports closes uniquely to a cycle of length L+2 through the root. Subtracting the through-root counts from the host counts gives the internal counts. Full per-pair profiles cover every fitting length, including 126 and 254 on the 369-vertex remainders.

| Host | Port paths after deletion | Sequential frontier widths obtained |
|---|---|---|
| [best78](../workers/counterexample/r4_remainders_results/best78_dyadic.tsv), 78 choices | Every deletion has zero at 2, 6 and 14. At length 30 the range is 94,940–191,644. | 7–9 across the saved orders. The optimum for root 14 is exactly 7. |
| [best_tc](../workers/counterexample/r4_remainders_results/best_tc_dyadic.tsv), 370 choices | Every deletion eliminates 2, 6, 14 and 30 simultaneously. Every deletion retains internal C64 and at least 199,370,107,162 length-62 paths. | 14–18 across the saved orders. For root 363 the optimum is between 7 and 14. |
| [one32](../workers/counterexample/r4_remainders_results/one32_dyadic.tsv), 370 choices | Exactly 32 deletions turn the unique C32 into one length-30 port path. The other 338 leave that cycle inside and have zero length-30 port paths. Every deletion retains internal C64 and length-62 paths. | 14–19 across the saved orders. For root 365 the optimum is between 7 and 14. |

For example, deleting vertex 363 of best_tc gives pair supports [7,13] ∪ [32,368], [8,12] ∪ [31,368], and {1} ∪ [4,5] ∪ [34,368]. It leaves 1,353,039,222,805 internal 64-cycles. A separate calculation on the expanded edge list checked all 1,104 labelled-pair path coefficients and all 371 internal coefficients at this root. It used seven coprime moduli with product greater than the cycle-space bound 2¹⁸⁶ and peaked at 210,337,792 bytes RSS. [Independent coefficient audit](../workers/counterexample/r4_remainders_results/root363_independent.json)

A smaller control of order 15 and treewidth two has exact optimum frontier width four. Every port pair has exactly the lengths {7,8,9,10}, so all forbidden port lengths vanish. Its three internal squares explain why it falls outside the treewidth-two theorem. [Exact pair profiles for best_tc](../workers/counterexample/r4_remainders_results/best_tc.jsonl.gz) · [All-root methodology and independent DFS checks](../workers/counterexample/r4_remainders_results/README.md) · [Small control](../workers/counterexample/r4_remainders_results/triangle_diamonds_summary.json) · [Width bounds and schedules](../workers/counterexample/r4_remainders_results/selected_width_bounds.json)

## Lean verification

`dyadic_completion_iff` accounts for every dyadic cycle after adjoining the root. `disproof_of_threePort_remainder` proves the conditional reduction, and `threePort_at_most_seven_square_or_two` proves that the marked degree condition through order seven forces an internal square or a two-edge port path. `portPath_of_exterior_path` turns a suitable exterior path of length 2^k−4 into a forbidden port path. `triangle_external_neighbors` and `triangle_frontier_after_exterior` prove the triangle-neighborhood and frontier steps used above. The stronger `cubic_peeling_four_prefix` formally proves that the width reaches four within three legal removals after deleting the root. The full series-parallel classification is supported by the two independent finite computations. The Round 4 leaf passed the pinned Lean 4.36.0 compiler with `-M 3072 -j 2` in 0.51 seconds at 480,706,560 bytes peak RSS. All 20 audited declarations use only standard axioms. [Lean statements](../ErdosGyarfas/Round4Search.lean) · [Pinned compiler and axiom output](../workers/counterexample/r4_lean_audit.txt)

# Worker B · Round 5 results

**Every nonempty finite simple graph of treewidth at most three and minimum degree at least three contains a 4-, 8-, or 16-cycle. The minimum order avoiding both 4 and 8 is 34.** These are computer-assisted results for arbitrary degrees and all orders. The 34-vertex cubic witness has exactly 195 cycles of length 16, exactly 176 of length 32, treewidth three and pathwidth five. For **pathwidth at most three**, 4 or 8 already suffices. The smallest square-free example there has ten vertices and nine octagons. [Proof and reproduction](../workers/counterexample/r5_transfer_results/README.md) · [Original-edge witness audit](../workers/counterexample/r5_transfer_results/witness_audit.json)

Two independent computations establish the treewidth-three result. A C++ transfer closed on 19 three-terminal summaries after 460,532 candidate operations. An explicit-graph implementation independently closed on 19 boundary-preserving isomorphism classes and checked all 33 degree-eligible root completions. A separate direct-graph C++ implementation checked the sharp order bound, excluding all 13,988 eligible root completions through order 33 before constructing a graph at order 34. The four-length run including 32 closed separately. The argument uses three-vertex boundaries in a chosen decomposition. [Summary closure](../workers/counterexample/r5_transfer_results/tree_16_mixed.tsv) · [Explicit catalogue](../workers/counterexample/r5_transfer_results/concrete.json) · [Independent minimum-order calculation](../workers/counterexample/r5_transfer_results/minimum_literal.tsv)

**Every triangle-free partial 3-tree of minimum degree at least three contains a square.** In a width-three elimination order, take the first vertex with an earlier neighbor. If it has two earlier neighbors, their other later neighbors overlap, giving a square. If it has one, its own two later neighbors intersect that earlier neighbor’s two remaining neighbors, giving a triangle. The later-neighbor clique bound puts the two pairs in a common set of size at most three in both cases. Lean proves this directly for the elimination-certificate definition of width at most three. [Lean proof](../ErdosGyarfas/Round5Search.lean)

**Peeling width four admits exactly four internally square- and octagon-free three-port remainders.** Two have order seven and cubic completions, and two have order eight with one degree-four vertex. Allowing width at most four adds just the triangle. Every admissible marking has two ports with a common neighbor. Consequently such a rooted completion must have an internal 4- or 8-cycle or a square through its cubic root. The unrestricted reverse search counted 586 intermediate isomorphism classes, with four left at order 17 and no successors at order 18. The C++ verifier and an independent forward cubic search provide cross-checks. [All five marked graphs](../workers/counterexample/r5_transfer_results/reverse8.json) · [Independent C++ counts](../workers/counterexample/r5_transfer_results/reverse_verify.txt) · [Optimal schedules and port spectra](../workers/counterexample/r5_peel_witnesses.json)

| Graph | Certified treewidth | Evidence |
|---|---:|---|
| H7 | 2 | Elimination order and triangle |
| H15 | 3 | Elimination order and minimum-degree-three minor |
| best78 | 6 | Original-graph order and exhaustive width-five rejection on a 19-vertex minor |
| best_tc | 11 | Original-graph order and an exact layout calculation on the Tutte–Coxeter quotient |
| barrier_voltage | 89–99 | Fourier and nonbacktracking-walk cut inequalities on the 710-vertex quotient and an elimination order on all 10,650 vertices. Its exact width remains unresolved. |

The search exhausted all eight local substitutions on 57 labelled cubic width-three bases, including Halin graphs through order 30, prisms, necklaces and cubic duals of stacked tetrahedra. None produced a width-three graph avoiding 4, 8 and 16. On 86 cubic cores, all 4,221,352 choices of three edge subdivisions yielded only the order-seven pole up to the four successful labelled choices. For a width-three necklace of k substituted diamonds avoiding 4 and 8, the sharp minimum number of 16-cycles is 49k for every k ≥ 2. [Width certificates](../workers/counterexample/r5_width_results/README.md) · [Voltage lower bound](../workers/counterexample/r5_width_results/fiber_certificate.json) · [Construction and necklace certificates](../workers/counterexample/r5_gadget_results/README.md)

The Round 5 search leaf proves the girth bound, exact peeling width four and internal dyadic-cycle avoidance for H7, and the elimination-tree separator lemmas. Its finite catalogue checks cover all 19 templates, 61 orientations, 430 terminal paths, the canonical child tuples and all 152 final root cases. The search-track argument assembles these cases for arbitrary elimination trees using the decomposition proof above. The prescribed Lean 4.36.0 run completed without warnings in 32.34 seconds at 875.19 MiB peak RSS. All 400 axiom audits use only standard Lean axioms. [Lean source](../ErdosGyarfas/Round5Search.lean) · [Compiler and axiom audit](../workers/counterexample/r5_lean_audit.txt)

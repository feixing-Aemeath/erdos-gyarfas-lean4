> **Note:** Internal workspace scratch paths have been converted to plain references. All formalized algebraic theorems reside in [`ErdosGyarfas/Algebraic.lean`](../ErdosGyarfas/Algebraic.lean).

# Algebraic track · Round 3

**A prescribed simple dyadic cycle can be forced by a local rank and capacity test. Bipartiteness lowers the required rank by one.** In particular, deleting any edge of a square-free cubic bipartite graph on 14 vertices leaves a simple 8-cycle. The local test has a real limitation at length 16. The proposed girth-nine, rank-16, capacity-31 hypotheses are mutually incompatible. The general Erdős–Gyárfás conjecture and the opposite-color two-port problem at unrestricted order remain open in this work. [Lean proofs](../ErdosGyarfas/Algebraic.lean) · Public theorem audit (`../workers/algebraic/audit.lean`)

## Local Chevalley–Warning and its range

Let $R$ embed injectively and edge-preservingly in $G$. Write $b=m_R-(n_R-1)$ for the rank lower bound, $U=\sum_v\lfloor d_R(v)/2\rfloor$, and $q=2^k$. For connected nonempty $R$, $b$ is its cycle rank. Only cycles of $R$ enter the girth test, so extra edges in $G$ cause no problem. [Formal statements](../ErdosGyarfas/Algebraic.lean)

| Assumptions, in addition to $q\le b$ | Guaranteed support in $R$ |
|---|---|
| No capacity assumption | A positive multiple $w$ of $q$, with $w\le U$ and $w+(b-q)\le U+1$ |
| $U<3q$ or $U+1<b+2q$ | $w=q$ or $2q$ |
| $U<2q$ or $U+1<b+q$ | $w=q$ |
| Either exact-weight test above, and $q<2g(R)$ | A single simple $q$-cycle, also present in $G$ |

The proof removes $b-q$ edges with at most two odd endpoints, applies the polynomial parity argument to the remaining edges and uses the capacity loss to bound the selection. At minimum degree three this yields the full window $q\le b\le2q$, including its upper endpoint. Thus a dyadic rank $b$ also gives an even support of size $b/2$ or $b$. A seeded exact code enumeration checked 180 graph-scale pairs on 108 connected graphs of orders 6 through 22. The exact-weight capacity test applied to 20 pairs and the two-weight test to 122. The universal inclusion of every lower dyadic scale fails on the explicit 72-vertex example below. Experiments (`../workers/algebraic/r3_obstructions.py`)

- **Octagons.** At girth at least five, $m_R\ge n_R+7$ and $U\le15$ force a simple $C_8$. A subcubic $R$ has $U\le n_R$, so the same conclusion holds on at most 15 vertices with that edge surplus. All 14-vertex cubic graphs of girth at least five qualify.
- **Bipartite ports.** In a bipartite even support, summing degrees in one color class gives the edge count, hence even weight. Add one free Boolean coordinate to the weight test. A multiple of the even modulus forces this extra bit to zero on every even selection. Chevalley–Warning now works at $b\ge q-1$. In particular a square-free bipartite graph with $m\ge n+6$ and $U\le15$ has a $C_8$. On 14 vertices the result also covers mixed degrees. If the ports have opposite colors and every other vertex has degree at least three, there is a $C_4$ or $C_8$. In a square-free instance, disjoint second neighborhoods imply that a vertex of degree $d$ has at least $2d$ vertices in its own color class. Handshaking gives at least 20 edges, ruling out a class of size six or less. Both classes therefore have size seven and every degree is at most three. The labeled Heawood graph has 21 octagons. Direct DFS found exactly 13 after each of its 21 edge deletions, and Lean proves existence after every deletion. [Lean module](../ErdosGyarfas/Algebraic.lean) · Direct DFS (`../workers/algebraic/r3_obstructions.py`)
- **Length 16.** Lean proves the requested implication at $b\ge16$, $U\le31$, $g\ge9$. To see its hypotheses cannot occur, peel vertices of degree zero or one. The surviving 2-core has order $N\le U\le31$, and its edge surplus is at least 15, giving average degree $d\ge 2+30/N\ge92/31$. The irregular Moore bound at girth nine gives $N\ge1+d(1+(d-1)+(d-1)^2+(d-1)^3)>43$. More generally, at dyadic $q\ge16$, $U<2q$ gives $N<2q$ and $d\ge2+2(q-1)/(2q-1)>2.9$. Girth $>q/2$ requires $N\ge1+d\sum_{j=0}^{q/4-1}(d-1)^j>2q$. At $q/4=4$ the lower bound exceeds 32, and each subsequent term exceeds eight. The same obstruction applies when shortening constructs a residual graph of rank at least $q$ and capacity below $2q$. This feasibility argument uses the published Moore bound outside Lean. [Alon, Hoory and Linial](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf)

## Non-backtracking traces and the two-port obstruction

Lean proves that every cyclically non-backtracking closed walk of length $3\le L<2g$ in a graph of girth at least $g$ is injective. Between two visits to the same vertex, the shorter cyclic arc would contain a simple cycle of length at most $L/2$. For an unoriented simple cycle, exactly one of its $2L$ rotations and reflections puts the least vertex first and its smaller cycle neighbor second. Lean counts those canonical words independently and proves $\operatorname{tr}B^L=2L C_L$ under the girth bound. Thus $\operatorname{tr}B^8=16C_8$ at girth at least five, in particular for every $C_4$-free bipartite graph. The Lean trace counts rooted directed-edge walks. Python independently multiplies the sparse directed-edge transition matrix. [Lean module](../ErdosGyarfas/Algebraic.lean) · Trace and cycle checks (`../workers/algebraic/r3_obstructions.py`)

| Graph | Girth | $\operatorname{tr}B^8$ | $C_8$ | $\operatorname{tr}B^{16}$ | $C_{16}$ |
|---|---:|---:|---:|---:|---:|
| Heawood | 6 | 336 | 21 | 128,016 | 0 |
| Heawood after one deletion | 6 | 208 | 13 | 47,888 | 0 |
| 72-vertex hexagon expansion | 6 | 0 | 0 | 72,768 | 1,890 |
| Its 144-vertex bipartite double cover | 6 | 0 | 0 | 145,536 | 3,780 |
| Double cover after the deletion used in the script | 6 | 0 | 0 | 134,016 | 3,489 |
| Explicit 4,368-vertex bipartite cubic graph | 18 | 0 | 0 | 0 | 0 |

For cubic graphs of girth at least five, the Bass formula gives an exact spectral obstruction. With adjacency matrix $A$, $16C_8=\operatorname{tr}A^8-16\operatorname{tr}A^6+849n$. The paired roots of $x^2-\lambda x+2$ contribute $\lambda^8-16\lambda^6+80\lambda^4-128\lambda^2+32$, the extra signed unit eigenvalues contribute $2(m-n)$, and $\operatorname{tr}A^2=3n$, $\operatorname{tr}A^4=15n$. The code checks the eighth-moment identity independently of the Hashimoto trace. At length 16, even subtracting $\operatorname{tr}B^8$ leaves 127,680 primitive rooted walks on Heawood, which has only 14 vertices. [Bass formula derivation](https://arxiv.org/abs/1706.00851) · Exact integer checks (`../workers/algebraic/r3_obstructions.py`)

The last graph uses two copies of $\mathrm{SL}_2(\mathbf F_{13})$. Join $(0,X)$ to $(1,XH)$ for $H$ equal to the identity or one of the matrices with rows $(7,11),(8,9)$ and $(6,2),(7,9)$. Left multiplication acts transitively on each side. BFS from one representative per side visits all 4,368 vertices, sees 766 vertices through distance eight and certifies girth 18. Deleting any edge preserves both exclusions and leaves two opposite-color degree-two vertices. This rules out forcing either of these two fixed lengths even in the bipartite two-port class. Construction and verifier (`../workers/algebraic/r3_obstructions.py`)

## Edge deletion, contraction and the marked coefficient

Write $Z_G$ for the integer weight enumerator of even edge sets, $D=G-e$ for a deleted edge $e=uv$, and $P_{uv,D}$ for the enumerator of supports in $D$ with precisely $u,v$ odd. Splitting on the edge bit gives $Z_G=Z_D+zP_{uv,D}$. Lean proves this for each coefficient and for **every prescribed boundary**, with its two endpoint bits toggled. Specializing the deleted edge variable to zero also commutes with the marked circuit polynomial on every surviving squarefree monomial. [Deletion identities](../ErdosGyarfas/Algebraic.lean)

For a residual support $T\subseteq E(D)$, the integer marked coefficient on $T\cup\{e\}$ is $2^{r(T)}$ if $T$ has boundary $\{u,v\}$ and zero otherwise. Its parity therefore retains exactly the rank-zero residuals with that boundary. Such a forest consists of a single path apart from isolated vertices. The resulting exact recurrence for unoriented cycle supports is $C_{k+1}(G)=C_{k+1}(D)+F_k(D;u,v)$, where $F$ counts those residual paths. The Lean positivity theorem connects this count to the pinned cycle definition. [Marked and single-cycle recurrences](../ErdosGyarfas/Algebraic.lean)

At an edge contained in no triangle, simple contraction identifies its endpoints without coalescing other edge coordinates. A retained selection in $G/e$ is even exactly when its lift to $D$ has empty boundary or boundary $\{u,v\}$. In the second case the unique even lift to $G$ restores $e$ and gains one unit of weight. Thus $Z_{G/e}=Z_D+P_{uv,D}$, and eliminating $P$ gives $Z_G+zZ_D=Z_D+zZ_{G/e}$. The implementation keeps the old label $v$ as an isolated vertex, which contributes no edges. The no-common-neighbor hypothesis matters for a simple contraction at an edge of a triangle. [Support lifting and weights](../ErdosGyarfas/Algebraic.lean)

## Prescribing an edge and testing 2-degenerate density

**An arbitrary edge can miss every dyadic even support.** In a bridgeless cubic necklace of three diamonds, the marked connector occurs in exactly 8, 24, 24 and 8 supports at weights 9, 10, 11 and 12. These are all possibilities. Lean proves connectivity after every single-edge deletion and excludes every power of two through the mark. The failure also occurs in a *bipartite* bridgeless cubic graph of order 30 and rank 16. Join five copies of $K_{3,3}$ minus a terminal edge in a ring. A used connector forces all five. Every block must supply an internal path of length at least three. Lean proves the resulting 20–30 edge interval for each connector, verifies connectivity after every deletion, and exhibits an internal square. Enumeration of all $2^{16}$ words gives marked multiplicities 1,024, 5,120, 10,240, 10,240, 5,120 and 1,024 at weights 20, 22, 24, 26, 28 and 30. The statements concern the named graph classes. Whether additional global minimality assumptions yield a prescribed-edge theorem remains unresolved. Three-diamond checks (`../workers/algebraic/r2_strengthenings.py`) · Bipartite check (`../workers/algebraic/r3_obstructions.py`)

**Even 2-connected, 2-degenerate graphs avoiding every dyadic cycle can exceed $3n/2$ edges.** Take Worker 2’s eight-vertex, eleven-edge block $B$ with labels as in the census. Its simple cycles have lengths 3, 5, 6 and 7. Between terminals 0 and 4 its path polynomial is $z^2+3z^3+2z^4$. Identify the exit with the entrance of successive blocks in a chain of $t=2^j-1$ copies, $j\ge2$, and close the chain by a three-edge path. Each simple cycle crossing between blocks uses this path and one terminal path per block. Its length ranges from $2t+3=2^{j+1}+1$ through $4t+3=2^{j+2}-1$. Each block is 2-connected. Deleting any single vertex leaves the chain connected around the other side or through the affected block. For 2-degeneracy, peel the six interior vertices of each block in order 3, 6, 7, 1, 2, 5, then peel the remaining path and isolated vertices. Base census (`../workers/structural/R2ExperCores12Full.txt`) · Construction and verification (`../workers/algebraic/r3_obstructions.py`)

| Blocks | Vertices $7t+3$ | Edges $11t+3$ | Crossing lengths | Even supports at 8 / 16 / 32 |
|---:|---:|---:|---|---|
| 3 | 24 | 36 | 9–15 | 39 / 660 / 0 |
| 7 | 52 | 80 | 17–31 | 259 / 21,875 / 13,268,507 |
| 15 | 108 | 168 | 33–63 | 1,275 / 538,335 / 20,154,095,325 |
| 31 | 220 | 344 | 65–127 | 5,611 / 10,349,815 / 15,028,149,231,601 |

In this family $Z=Z_B^t+z^3P_{04,B}^t$, from the two possible boundary states. The ratio $m/n$ approaches $11/7$. Four blocks sharing just one vertex already give a smaller 29-vertex, 44-edge example. In the 2-connected family there are $3t+2$ degree-two vertices. Deleting a cubic vertex from a graph of minimum degree three can create at most three such vertices. Density and 2-connectivity alone therefore leave out a relevant minimum-counterexample constraint. Weight polynomials, connectivity and peeling checks (`../workers/algebraic/r3_obstructions.py`)

---

# Algebraic track · Round 2

**The girth bridge and a squarefree polynomial distinguish individual simple cycles among even supports.** They give an exact test for a saving-one detour and a way to subtract the internal gadget contribution from a weight coefficient. The two 370-vertex examples show how sharply the connected and disconnected counts can diverge. [Lean module](../ErdosGyarfas/Algebraic.lean) · Exact data (`../workers/algebraic/r2_diag_results.json`)

## Proven bridges

1. A nonempty even support of size $L$ in a host with no cycle of length at most $L/2$ contains a simple $L$-cycle in the selected support itself. The proof extracts one cycle and shows any nonempty even remainder would contain a second, exceeding the edge budget. The rank theorem then gives a dyadic simple cycle whenever the minimum degree is at least three and the girth exceeds its rank power.
2. For a squarefree canonical edge support $S$, the integer coefficient of $X^S$ in the marked product counts disjoint factorizations into two even parts, with $e$ in the designated part. For even $S\ni e$ this coefficient is $2^{r(S)-1}$. In all cases its parity is odd exactly when $S$ is a simple cycle through $e$. If every cycle through the mark has length at least $\tau$ and every cycle has length at least $g$, any marked even support of size $L<\tau+g$ has coefficient exactly one.
3. Let $R_L$ count rooted, oriented simple cycles. For even $L\ge3$, if the host has no even cycle of length at most $L/2$, summing the cyclic non-backtracking trace over all $2^n$ labeled cuts gives $2\cdot2^{n-L}R_L$ when $L\le n$. Equivalently the expected trace is $2^{1-L}R_L$. When $L>n$ both counts vanish. The proof counts exactly the two alternating color patterns on the vertices of an injective word.
4. Given even $C$ of size $L+1$, an even $Y$ saves one edge precisely when $|Y|+1=2|C\cap Y|$. Translation $Y\mapsto C\triangle Y$ bijects these solutions with weight-$L$ even outputs. A family of edge-disjoint ear replacements satisfies the equation precisely when its total old path length exceeds the total replacement length by one. A marked coefficient odd on the output is equivalent to a simple cycle. Theorem-by-theorem audit (`../workers/algebraic/audit.lean`)

On the 72-vertex cubic graph, $b=37$, the rank power is 32, the girth is six and $A_4=A_8=0$. All 108 edges lie on induced 9-cycles. Each has a certified induced witness with an external neighbor at each cycle vertex and no external two-edge shortcut between distinct cycle vertices. Thus even these local hypotheses cannot guarantee a saving-one rearrangement or the pair of weights 4 and 8. Direct enumeration counts 48 induced 9-cycles and 1,890 simple 16-cycles. Lean also verifies a 16-cycle. [Finite certificates](../ErdosGyarfas/Algebraic.lean) · Counts (`../workers/algebraic/r2_strengthenings.py`)

## Exact dyadic coefficients

$A_L$ counts all even edge sets, $C_L$ counts simple cycles once each, and a component refers to a nonisolated component of the selected cubic support. The two 370-vertex graphs have 555 edges, rank 186 and rank power 128. The 78-vertex graph has 117 edges, rank 40 and rank power 32. Full component counts (`../workers/algebraic/r2_diag_results.json`) · Every component-length partition (`../workers/algebraic/r2_diag_shapes.tsv.gz`)

| $L$ | $A_L$ best_tc | $A_L$ one32 | $A_L$ best78 |
|---:|---:|---:|---:|
| 4 | 0 | 0 | 0 |
| 8 | 4,900 | 4,900 | 220 |
| 16 | 14,381,680 | 14,381,680 | 27,345 |
| 32 | 166,063,122,722,460 | 166,063,122,722,461 | 56,174,110 |
| 64 | 645,063,792,783,797,073,696,476 | 645,063,813,519,314,530,403,108 | 57,751,954,343 |

| $L$ | $C_L$ best_tc | $C_L$ one32 | $C_L$ best78 |
|---:|---:|---:|---:|
| 4, 8, 16 | 0 | 0 | 0 |
| 32 | 0 | 1 | 308,639 |
| 64 | 1,633,878,957,380 | 1,637,087,946,327 | 6,708,586 |

All weight-eight words on the three graphs consist of a triangle and a pentagon. At 16, both 370-vertex graphs have 55,680 two-component, 1,135,200 three-component and 13,190,800 four-component words. At 32 their entire disconnected distributions agree. The most frequent partition, nine triangles and one pentagon, occurs 78,683,224,802,000 times in each. The 124 length partitions in `best_tc` gain exactly one new partition in `one32`, the single 32-cycle. At 64 the three graphs respectively have 5,182, 5,306 and 2,683 different partitions. Compressed exact partition table (`../workers/algebraic/r2_diag_shapes.tsv.gz`)

At 32 the marked simple-cycle count vanishes on all 555 edges of `best_tc`. It equals one on precisely 32 edges of `one32`. At 64, every edge of `best_tc` belongs to between 117,434,185,162 and 393,722,202,185 simple cycles. After grouping by length and reducing modulo two, 292 edges retain an odd count. This illustrates the loss of information incurred by adding monomials of the same degree. Every edge of both 370-vertex graphs belongs to a 65-cycle. Per-edge counts at seven lengths (`../workers/algebraic/r2_diag_marked.tsv`)

## Why 6,285,065 detours fragment

A cycle leaving a three-port gadget uses two of its joins and projects to a cycle of the base. In `best_tc` its minimum length is 33. Every internal simple cycle has at most 15 edges. Consequently every weight-32 even support is confined to the gadgets, and even two internal cycles could cover at most 30 edges. Every saving-one output therefore has at least three components. In `one32`, the unique crossing cycle of length 32 adds exactly one to the same internal contribution. More generally, if each joining edge has shortest marked cycle at least $\tau$ and $L<\tau+g$, subtracting $[z^L]\prod_i Z_i$ from $A_L$ counts single crossing cycles exactly. At $L=32$ this subtraction returns zero and one for the two graphs. [Crossing-cycle lengths](report_counterexample.md) · Weight computation (`../workers/algebraic/r2_diagnostics.py`)

For one fixed induced source cycle per graph, these are exact counts of **simple** detours $Y$, grouped by the number of components in $C\triangle Y$.

| Source | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| best_tc, $C_{33}$ | 0 | 190,100 | 1,888,705 | 2,517,920 | 1,373,104 | 288,288 | 26,012 | 928 | 8 | 6,285,065 |
| one32, $C_{33}$ | 0 | 39,896 | 770,255 | 1,883,656 | 1,723,359 | 620,564 | 96,948 | 5,472 | 91 | 5,140,241 |
| best78, $C_{17}$ | 153 | 264 | 92 | 0 | 0 | 0 | 0 | 0 | 0 | 509 |

For example, a 49-cycle overlapping the chosen `best_tc` source in 25 edges produces components of lengths 7, 12 and 13. For the chosen `one32` source, exactly one unrestricted even detour yields the unique 32-cycle. That detour is a disjoint 32-cycle and 33-cycle. Among all 52 sources of length 33 in `one32`, nine have a two-step chord. Of the 43 induced sources, 16 are disjoint from the target and 27 give a simple detour to the target. All 42 sources in `best_tc` and all eight 17-cycle sources in `best78` are induced. These counts explain why choosing a simple detour or imposing odd weight does not supply the required connected output. Source cycles and explicit witnesses (`../workers/algebraic/r2_diag_results.json`) · Detour partitions (`../workers/algebraic/r3_detour_components.tsv`) · Independent detour calculation (`../workers/algebraic/r3_detour_components.py`)

For the enumerations, each gadget contributes an integer polynomial for every parity condition on its ports. Multiplication over the projected even selections counts edge sets and their component lengths. A second calculation eliminates binary variables directly on the supplied edge lists, with maximum bag sizes 14, 14 and 8. It reproduced all fifteen coefficients in both ordinary coordinates and coordinates translated by the source cycle. The direct check uses no gadget data. Transfer calculation (`../workers/algebraic/r2_diagnostics.py`) · Component partitions (`../workers/algebraic/r2_diag_shapes.py`) · Raw-edge independent check (`../workers/algebraic/r2_diag_edge_dp.py`)

---

# Algebraic track · Round 1

**Lean proves that every nonempty finite simple graph of minimum degree at least three contains an even subgraph with exactly $2^k$ edges for some $k\ge2$.** Here “even” means every vertex has even degree in the selected edges. More precisely, for $n=|V|$, $m=|E|$, $b=m-n+1$, and $q=2^{\lfloor\log_2 b\rfloor}$, the selected size can be $q$ or $2q$. The proof covers disconnected graphs. For a connected graph, $b$ is its cycle-space dimension. The pinned Erdős–Gyárfás conjecture remains open in this work. [Lean module](../ErdosGyarfas/Algebraic.lean) · [Pinned statement](../ErdosGyarfas/Problem.lean)

A cubic host makes every nonempty component of the even support a simple cycle. Several such components can have dyadic total length while each has a different length. Even 2-connectivity of the host does not force a cycle at either guaranteed size. The 94-vertex cubic example below has $q=32$ and longest cycle 22.

## A. Polynomial proof of the even-subgraph theorem

1. **Read the weight using polynomial degree.** For a Boolean edge vector of weight $w$, the elementary symmetric polynomial $e_{2^j}$ equals bit $j$ of $w$ over $\mathbb F_2$. Prescribing a residue modulo $q=2^k$ costs degree at most $1+2+\cdots+2^{k-1}=q-1$. An indicator of degree strictly below the Boolean cube dimension has even parity across the cube. Each term of bounded degree misses a coordinate, so its two slices cancel. Lean proves this for every residue and for affine edge indicators. The coding-theoretic divisibility result also appears in the literature. [Abbe, Alon, Bandeira and Sandon, p. 11](https://web.math.princeton.edu/~nalon/PDFS/annulus7.pdf)
2. **Impose the even-degree equations.** With one variable per available edge, $n-1$ vertex equations suffice. Handshaking supplies the last. If at least $n-1+q$ edges remain, the indicator for an even selection of size divisible by $q$ has degree at most $n-1+q-1$. The empty selection is one solution, so there is another. This argument uses a bound on the *total weight*. The Alon–Friedland–Kalai regular-subgraph theorem also imposes degree hypotheses when deducing regularity from vertexwise divisibility. [Alon, Friedland and Kalai, Theorems 3.1 and 4.3](https://www.cs.tau.ac.il/~nogaa/PDFS/Publications/Regular%20subgraphs%20of%20almost%20regular%20graphs.pdf)
3. **Shorten the edge list while controlling odd vertices.** Repeated application of step 2 with $q=1$ extracts disjoint even sets until fewer than $n$ edges remain. Their union $Y$ has at least $b$ edges. Choose $D\subseteq Y$ with exactly $b-q$ edges and at most two odd vertices. To obtain any prescribed smaller size, start with $Y$ and peel an edge at an odd vertex whenever one exists. Otherwise peel any edge. This maintains the bound of two odd vertices. Exactly $n-1+q$ edges remain in $R=G-D$.
4. **Exclude the unwanted multiples.** Write $U(F)=\sum_v\lfloor d_F(v)/2\rfloor$. Every even set in $F$ has size at most $U(F)$. Since $d_G(v)\ge3$, $U(G)\le 2m-2n=2b-2$. The odd-vertex bound gives $U(D)\ge |D|-1$, and rounding down gives $U(R)+U(D)\le U(G)$. Consequently $U(R)\le b+q-1<3q$. Step 2 on $R$ gives positive weight $q$ or $2q$. A nonempty even edge set in a simple graph has at least three edges, so its dyadic weight is at least four.

The Python implementation tested this shortening argument and a separate proof that splits vertices into cubic trees. The connected inputs included **all 1,885 labelled graphs** of minimum degree at least three on 4–6 vertices (1, 26 and 1,858 respectively), plus 45 prisms, seeded cubic graphs and augmented graphs on 8–36 vertices. Twelve of the 45 required deleting vertices in the cubic expansion. The direct construction also passed on disjoint unions of two through six copies of $K_4$. These experiments check constructions independently of the universal Lean proof. Code and graph constructors (`../workers/algebraic/route_a_polynomial.py`) · Recorded output (`../workers/algebraic/route_a_results.txt`)

## B. What the weight enumerator can distinguish

Write $A_L$ for the number of even edge sets of size $L$ and $C_L$ for the number of unoriented simple cycles of length $L$. Each row is an exact enumeration. Graph encodings and independent checks (`../workers/algebraic/route_b_code.py`) · 22-vertex construction (`../workers/algebraic/route_a_polynomial.py`)

| Graph | $L$ | $A_L$ | $C_L$ |
|---|---:|---:|---:|
| 16-vertex cubic graph 1 | 16 | 14 | 0 |
| 16-vertex cubic graph 2 | 16 | 14 | 6 |
| 22-vertex cubic chain of four blocks | 8 | 102 | 0 |
| Same chain | 16 | 545 | 0 |
| $K_6$ | 8 | 195 | 0 |

The first pair has identical **entire** cycle-space and cut-space enumerators. Both graphs are 3-edge-connected. Direct enumeration of all cuts matched the MacWilliams transforms, and a separate vertex DFS matched the simple-cycle counts. On a 32-vertex cubic sample, 153 codewords have weight 32 and 54 are Hamilton cycles. A separate bridged cubic example has a cut of weight one. Minimum degree three alone gives no dual-distance-three guarantee. Exact enumerator checks (`../workers/algebraic/route_b_code.py`) · [MacWilliams identity](https://doi.org/10.1002/j.1538-7305.1963.tb04003.x)

In a 16-vertex cubic graph formed by replacing three consecutive outer Petersen vertices with triangles, six weight-16 words consist of a disjoint triangle and 13-cycle. Such a word is minimal among dyadic even subsets of its own support. Its only nonempty proper even subsets have sizes 3 and 13. This rules out extracting a circuit merely by minimizing over dyadic witnesses. Component-size enumeration (`../workers/algebraic/route_a_polynomial.py`)

**Linear-programming obstruction.** At 12 vertices, 18 edges and dimension 7, the integer spectrum $1+z^3+3z^5+15z^6+21z^7+9z^9+45z^{10}+30z^{11}+3z^{12}$ avoids positive dyadic weights. Its exact MacWilliams transform has nonnegative integer coefficients, total $2^{11}$, $B_1=B_2=0$, $B_3=14$ and $B_4=18$. It also satisfies the cubic, four-cycle-free triangle bound. An independent SciPy/HiGHS run reproduced these coefficients. These constraints admit a numerical solution that the graph theorem excludes from graphic realization. Integer certificate (`../workers/algebraic/route_b_code.py`) · Optional MILP search (`../workers/algebraic/route_b_lp_search.py`)

**Keeping the edge identities recovers circuits.** In $\mathbb F_2[X_e]/(X_e^2:e\in E)$, let $Z=\sum_{Y\text{ even}}X^Y$ and let $M_e$ retain the terms of $Z$ containing a fixed edge $e$. For an even support $S\ni e$, the coefficient of $X^S$ in $M_e Z$ equals $2^{r(S)-1}\bmod2$, where $r(S)$ is the cycle rank of $S$. Indeed it counts even subsets of $S$ containing $e$, since the complementary subset is then even. Exactly half qualify, as $S$ itself has coordinate $e=1$. The surviving supports are precisely the simple cycles through $e$. Coefficient-level tests passed on the triangular prism, cube, $K_5$ and $K_{3,3}$. On the cube every edge belongs to two 4-cycles and four 8-cycles. Grouping terms solely by length cancels both signals in characteristic two. A proof using this filter still needs a reason for some individual dyadic monomial to survive. Coefficient tests (`../workers/algebraic/route_a_polynomial.py`)

## C. Non-backtracking walks and random cuts

For dyadic $L\ge4$, the directed-edge non-backtracking matrix $B$ gives $P=\operatorname{tr} B^L-\operatorname{tr} B^{L/2}$ rooted, oriented primitive cyclic walks. Every proper period of $L$ divides $L/2$. Put $D=\sum_v P(G-v)$. A walk visiting $s$ distinct vertices contributes $n-s$ to $D$. If every walk revisits a vertex, $D\ge(n-L+1)P$ for $L\le n$. In a subcubic host the bound improves to $(n-L+2)P$. A walk with just one repeated vertex would split there into two otherwise disjoint simple cycles, requiring four incident edges. Taking $h=2$ for subcubic hosts and $h=1$ generally gives $2Lh C_L \ge (n-L+h)P-D$. Lean proves the general strict deletion criterion for **any explicit list of closed adjacent words**. The trace interpretation and the subcubic refinement are mathematical arguments checked by the script. Trace and DFS implementations (`../workers/algebraic/route_c_traces.py`)

| Graph | $L$ | $P$ | $D$ | Certified lower bound on $C_L$ | Exact $C_L$ |
|---|---:|---:|---:|---:|---:|
| Petersen | 8 | 240 | 480 | 15 | 15 |
| Petersen with all ten vertices expanded into triangles | 8 | 480 | 11,520 | 0 | 0 |
| Same 30-vertex graph | 16 | 66,240 | 1,179,840 | 0 | 165 |

All 480 length-eight walks in the second row use six vertices. Sampling crossing edges of a uniform vertex bipartition provides another certificate. If $e$ is the shortest even cycle length and $L<2e$ is even, every surviving cyclic non-backtracking walk of length $L$ is simple. A repetition would split the walk into two closed segments, each containing a cycle in the bipartite subgraph. Thus the expected trace is $2L\,2^{1-L}C_L$. All 512 Petersen bipartitions up to complement gave trace sum 960 at $L=8$. Two of 256 seeded cuts gave a positive trace at $L=16$ in the expanded graph. The 72-vertex cubic example with girth six and no 8-cycle shows why a dyadic length just above the girth need not succeed. Random-cut and girth checks (`../workers/algebraic/route_c_traces.py`)

## Implications for the other tracks

- **Counterexample search.** Every candidate must have an even support of size $q$ or $2q$. A missing support at both sizes flags an encoding or enumeration error. For a cubic candidate, inspect the component sizes of each surviving word. In a four-cycle-free cubic graph an 8-edge word is either a simple 8-cycle or a vertex-disjoint triangle and pentagon. Counting those pairs gives an exact correction to $A_8$. The adjacency-row overlap test supplies a separate exact check at length four. Weight and row checks (`../workers/algebraic/route_b_code.py`)
- **Structural proof.** A 2-connected cubic graph on 94 vertices has $b=48$, hence $q=32$, and circumference 22. Its sixteen disjoint leaf squares yield even sets of both 32 and 64 edges. It has 16 simple 4-cycles, 32 simple 8-cycles and 128 simple 16-cycles. A proof seeking a single circuit may need a different dyadic length than the one delivered by the weight theorem. The construction, every one-vertex deletion, and all simple-cycle lengths are reproducible. Construction and complete cycle enumeration (`../workers/algebraic/route_c_scale.py`)

## Lean theorem inventory and reproduction

All declarations below are in `ErdosGyarfas.Algebraic`. The pinned Lean 4.36.0 compiler and `lake build ErdosGyarfas.Algebraic` finished without diagnostics. The audit covers all 46 public theorems. Both main existence theorems depend on exactly `propext`, `Classical.choice` and `Quot.sound`. Every other public theorem uses a subset of these axioms. Axiom audit (`../workers/algebraic/audit.lean`)

| Public theorem group | Exact declaration names |
|---|---|
| Handshaking and binary addition | `handshake`, `minDegree_edge_bound`, `xor_count_identity`, `xor_degree_parity`, `evenSubgraph_xor`, `evenSubgraph_subcubic_degrees` |
| Simple-cycle certificates and witness | `hasCycleFour_of_commonCount`, `hasCycleFour_iff_commonCount`, `hasCycleFour_iff_rowDistance`, `hasCycle_of_deletion_count`, `cycle_length_le_order`, `eight_even_edges_without_eight_cycle` |
| Binary weight and residue | `elementary_pow_two`, `edgeCount_eq_pow_iff`, `residueTest_iff` |
| Boolean degree | `lowDegree_const`, `lowDegree_coord`, `lowDegree_mono`, `lowDegree_xor`, `lowDegree_and`, `lowDegree_parity_zero`, `lowDegree_second_point`, `lowDegree_elementary`, `lowDegree_residueTest` |
| Weight congruences for families | `weight_residue_parity`, `exists_nonzero_weight_residue`, `exists_evenSubgraph_dyadic_of_family` |
| Canonical edge lists | `mem_edgeList`, `edgeList_nodup`, `edgeList_length`, `fromEdgeList_adj`, `fromEdgeList_supported`, `edgeCount_fromEdgeList`, `degree_fromEdgeList` |
| Selection and shortening | `large_even_partition`, `even_edges_select_length`, `sum_edgeDegree`, `capacity_odd_balance`, `capacity_minDegree`, `capacity_remove`, `even_length_le_capacity`, `even_at_last_vertex`, `evenSelection_mod_pow`, `even_edges_min_size` |
| Minimum-degree-three theorems | `exists_evenSubgraph_dyadic_at_rank`, `exists_evenSubgraph_pow_two` |

<details><summary>41 private proof lemmas</summary>

`sumMap_add`, `sumMap_zero`, `sumMap_swap`, `countP_sumMap`, `adj_split`, `lower_sumMap`, `pascal_zero`, `elementary_pascal`, `pascal_two_steps`, `pascal_double`, `pascal_double_degree`, `pascal_one`, `residueTest_bits`, `and_xor_left`, `and_xor_right`, `cubeParity_xor`, `cubeParity_independent`, `cubeParity_false`, `cubeParity_singleton`, `lowDegree_matchBit`, `lowDegree_equalResidue`, `small_multiple`, `omitted_of_collision`, `omitted_walks_bound`, `oddVertices_cover`, `peelDegree`, `peel_boundary`, `shorten_boundary`, `selectPositions_perm`, `selectionLength_test`, `selectionIncidence_test`, `lowDegree_allRows`, `selected_zero_iff`, `evenSelection_core`, `capSum_mono`, `capSum_const`, `capSum_test`, `capSum_single`, `cap_append`, `edgeList_canonical`, `edgeDegree_edgeList`.

</details>

Run from the repository root. The four graph checks use only the Python standard library.

```sh
LEAN_PATH=.lake/build/lib/lean lean ErdosGyarfas/Algebraic.lean
lake build ErdosGyarfas.Algebraic
lake env lean workers/algebraic/audit.lean
python3 workers/algebraic/route_a_polynomial.py
python3 workers/algebraic/route_b_code.py
python3 workers/algebraic/route_c_traces.py
PYTHONDONTWRITEBYTECODE=1 python3 workers/algebraic/route_c_scale.py
```

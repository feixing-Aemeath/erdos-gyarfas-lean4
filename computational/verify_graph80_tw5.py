#!/usr/bin/env python3
"""Independent certificate verifier for the 80-vertex treewidth-5 witness.

Verifies directly on `r7_tw5_graph80.edges`, `r7_tw5_graph80.json`, and
`r7_tw5_graph80_kernel.txt`:
1. 80 vertices, 122 edges, 76 vertices of degree 3 and 4 vertices of degree 4.
2. Zero simple cycles of lengths 4, 8, and 16 (exhaustive DFS), plus an explicit
   verified simple 32-cycle.
3. The elimination order in `r7_tw5_graph80.json` replays with fill width 5
   (certifying tw(G) <= 5).
4. Explicit disjoint connected branch sets in `r7_tw5_graph80.edges` realizing
   the 22-vertex minor `r7_tw5_graph80_kernel.txt`, which `r7_tw5_named` proves
   has no width-4 elimination order (certifying tw(G) >= 5, hence tw(G) = 5).
"""

from __future__ import annotations

import json
from collections import Counter, deque
from itertools import product
from pathlib import Path


def load_edges(path: Path) -> tuple[int, list[set[int]]]:
    toks = list(map(int, path.read_text(encoding="utf-8").split()))
    n, m = toks[0], toks[1]
    adj = [set() for _ in range(n)]
    for i in range(m):
        u, v = toks[2 + 2 * i], toks[3 + 2 * i]
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)
    assert sum(len(s) for s in adj) == 2 * m
    return n, adj


def has_cycle_of_len(adj: list[set[int]], target: int) -> list[int] | None:
    n = len(adj)
    for start in range(n):
        used = [False] * n
        used[start] = True
        path = [start]

        def dfs(u: int, depth: int) -> list[int] | None:
            if depth == target:
                if start in adj[u] and path[1] < u:
                    return list(path)
                return None
            for w in adj[u]:
                if w > start and not used[w]:
                    used[w] = True
                    path.append(w)
                    res = dfs(w, depth + 1)
                    if res is not None:
                        return res
                    path.pop()
                    used[w] = False
            return None

        res = dfs(start, 1)
        if res is not None:
            return res
    return None


def find_component_assignment(
    comp: set[int], adj: list[set[int]], kverts: list[int], knb: list[int], needed_pairs: set[tuple[int, int]]
) -> tuple[set[int], ...]:
    """Partition a subset of `comp` into disjoint subsets attached to `knb` realizing `needed_pairs`."""
    m = len(knb)
    if not needed_pairs:
        return tuple(set() for _ in range(m))
    # Case A: a single branch absorbs all of `comp` if needed_pairs is a star centered at one index
    for center_pos, center_k in enumerate(knb):
        if all(center_k in pair for pair in needed_pairs):
            out = [set() for _ in range(m)]
            out[center_pos] = set(comp)
            return tuple(out)
    # Case B: small component (<= 7 vertices): exhaustive assignment into {0..m-1}
    if len(comp) <= 7:
        clist = sorted(comp)
        for assign in product(range(m), repeat=len(clist)):
            parts = [set() for _ in range(m)]
            for v, kpos in zip(clist, assign):
                parts[kpos].add(v)
            # Check connectivity of {kverts[knb[i]]} | parts[i]
            ok = True
            full = [{kverts[knb[i]]} | parts[i] for i in range(m)]
            for b in full:
                s0 = next(iter(b))
                q = deque([s0])
                vis = {s0}
                while q:
                    x = q.popleft()
                    for y in adj[x]:
                        if y in b and y not in vis:
                            vis.add(y)
                            q.append(y)
                if vis != b:
                    ok = False
                    break
            if not ok:
                continue
            pos_of = {knb[i]: i for i in range(m)}
            if all(any(y in full[pos_of[b]] for x in full[pos_of[a]] for y in adj[x]) for a, b in needed_pairs):
                return tuple(parts)
    # Case C: larger component needing all 3 pairwise edges among m=3 kernel vertices (rooted K3 minor)
    assert m == 3
    sub = {x: adj[x] & comp for x in comp}
    anchors = [[x for x in comp if kverts[k] in adj[x]] for k in knb]
    for p0, p1, p2 in product(*anchors):
        if len({p0, p1, p2}) < 3:
            continue
        q = deque([[p0]])
        paths: list[list[int]] = []
        while q and len(paths) < 300:
            path = q.popleft()
            u = path[-1]
            if u == p1:
                paths.append(path)
                continue
            if len(path) >= 12:
                continue
            for w in sub[u]:
                if w != p2 and w not in path:
                    q.append(path + [w])
        for path in paths:
            pset = set(path)
            q2 = deque([p2])
            g2 = {p2}
            while q2:
                x = q2.popleft()
                for y in sub[x]:
                    if y not in pset and y not in g2:
                        g2.add(y)
                        q2.append(y)
            for i in range(len(path) - 1):
                g0 = set(path[: i + 1])
                g1 = set(path[i + 1 :])
                if any(y in g0 for x in g2 for y in sub[x]) and any(y in g1 for x in g2 for y in sub[x]):
                    return (g0, g1, g2)
    raise AssertionError(f"Could not realize {needed_pairs} on component of size {len(comp)}")


def main() -> None:
    base = Path(__file__).resolve().parent
    n, adj = load_edges(base / "r7_tw5_graph80.edges")
    degs = Counter(len(s) for s in adj)
    assert n == 80 and degs == Counter({3: 76, 4: 4}), degs

    # 1. Exact short-cycle exclusions and explicit C32
    for L in (4, 8, 16):
        assert has_cycle_of_len(adj, L) is None, f"Unexpected C_{L}"
    c32 = has_cycle_of_len(adj, 32)
    assert c32 is not None and len(c32) == 32 and len(set(c32)) == 32
    for i in range(32):
        assert c32[(i + 1) % 32] in adj[c32[i]]

    # 2. Verify width-5 elimination order on original graph
    meta = json.loads((base / "r7_tw5_graph80.json").read_text(encoding="utf-8"))
    order = meta["elimination_order"]
    assert len(order) == n and set(order) == set(range(n))
    cur = [set(s) for s in adj]
    live = set(range(n))
    max_width = 0
    for v in order:
        nb = list(cur[v] & live)
        max_width = max(max_width, len(nb))
        live.remove(v)
        for i in range(len(nb)):
            for j in range(i + 1, len(nb)):
                cur[nb[i]].add(nb[j])
                cur[nb[j]].add(nb[i])
    assert max_width == 5, f"Expected width 5, got {max_width}"

    # 3. Verify explicit 22-vertex minor matching r7_tw5_graph80_kernel.txt
    kverts = meta["kernel_vertices"]
    kset = set(kverts)
    kidx = {v: i for i, v in enumerate(kverts)}
    lines = [ln.strip() for ln in (base / "r7_tw5_graph80_kernel.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    hdr = lines[0].split()
    kn, km = int(hdr[1]), int(hdr[2])
    assert kn == len(kverts) == 22
    kedges = {tuple(sorted(map(int, ln.split()))) for ln in lines[1:]}
    assert len(kedges) == km

    direct_edges = {
        (i, j)
        for i in range(kn)
        for j in range(i + 1, kn)
        if kverts[j] in adj[kverts[i]]
    }

    branch = [{v} for v in kverts]
    seen: set[int] = set()
    for v in range(n):
        if v in kset or v in seen:
            continue
        q = deque([v])
        seen.add(v)
        comp: set[int] = set()
        while q:
            x = q.popleft()
            comp.add(x)
            for y in adj[x]:
                if y not in kset and y not in seen:
                    seen.add(y)
                    q.append(y)
        knb = sorted({kidx[y] for x in comp for y in adj[x] if y in kset})
        needed = {
            (a, b)
            for idx_a, a in enumerate(knb)
            for b in knb[idx_a + 1 :]
            if (a, b) in kedges and (a, b) not in direct_edges
        }
        parts = find_component_assignment(comp, adj, kverts, knb, needed)
        for k, part in zip(knb, parts):
            branch[k] |= part

    all_v: set[int] = set()
    for i, b in enumerate(branch):
        assert b and not (all_v & b), f"Overlapping branch set {i}"
        all_v |= b
        s0 = next(iter(b))
        q = deque([s0])
        vis = {s0}
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y in b and y not in vis:
                    vis.add(y)
                    q.append(y)
        assert vis == b, f"Disconnected branch set {i}"

    realized = {
        (i, j)
        for i in range(len(branch))
        for j in range(i + 1, len(branch))
        if any(y in branch[j] for x in branch[i] for y in adj[x])
    }
    assert kedges.issubset(realized), f"Missing minor edges: {kedges - realized}"
    print(
        f"GRAPH80_VERIFIED_OK: n={n} m=122 degs={dict(degs)} no_C4_C8_C16=True "
        f"C32_verified=True width_upper=5 minor22_edges={len(kedges)}/{len(realized)}"
    )


if __name__ == "__main__":
    main()

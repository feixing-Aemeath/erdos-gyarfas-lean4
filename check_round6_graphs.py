"""Independently check the three Round 6 concrete graphs using Python stdlib.

This checks graph data and certificates; it does not prove the universal Lean
theorems or the externally claimed minimum orders 33, 105, or 106.
"""

from pathlib import Path
from collections import Counter
import argparse, ast, itertools, json, random, re, time

if not __debug__:
    raise SystemExit("Run without Python -O: this verifier requires assertions.")

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo-root', type=Path,
                    default=Path(__file__).resolve().parents[2],
                    help='Repository root (default: inferred from this script).')
parser.add_argument('--output', type=Path,
                    help='Optional destination for JSON results; no file is written by default.')
args = parser.parse_args()
ROOT = args.repo_root.resolve()
SRC = (ROOT / 'ErdosGyarfas/Round6Proof.lean').read_text()

def block(name, start=0):
    a = SRC.index('namespace ' + name, start)
    return SRC[a:SRC.index('end ' + name, a)]

def literal(text, name):
    m = re.search(r'(?m)^(?:private )?def ' + re.escape(name) + r'\b', text)
    assert m, name
    a = text.index('[', text.index(':=', m.start()))
    depth = 0
    for b in range(a, len(text)):
        depth += (text[b] == '[') - (text[b] == ']')
        if depth == 0:
            return ast.literal_eval(text[a:b+1])
    raise AssertionError(name)

def adjacency(rows):
    n = len(rows)
    assert all(len(row) == len(set(row)) for row in rows)
    assert all(0 <= v < n and v != u for u,row in enumerate(rows) for v in row)
    assert all(u in rows[v] for u,row in enumerate(rows) for v in row)
    return [set(row) for row in rows]

def connected(g, vertices=None):
    vertices = set(range(len(g))) if vertices is None else set(vertices)
    if not vertices: return False
    seen = {next(iter(vertices))}
    q = list(seen)
    for u in q:
        for v in g[u] & vertices - seen:
            seen.add(v); q.append(v)
    return seen == vertices

def cycle_counts(g, lengths):
    maximum = max(lengths)
    out = dict.fromkeys(lengths, 0)
    for root in range(len(g)):
        path = [root]
        def visit(u, seen):
            depth = len(path)
            if depth in out and root in g[u] and path[1] < u:
                out[depth] += 1
            if depth == maximum: return
            for v in g[u]:
                if v > root and not (seen >> v) & 1:
                    path.append(v)
                    visit(v, seen | (1 << v))
                    path.pop()
        visit(root, 1 << root)
    return out

def cycle_valid(g, seq, length):
    return len(seq) == len(set(seq)) == length and all(seq[(i+1) % length] in g[u] for i,u in enumerate(seq))

def pathwidth_certificate(g, text, width):
    left, right = literal(text, 'left'), literal(text, 'right')
    assert len(left) == len(right) == len(g)
    assert all(0 <= a <= b for a,b in zip(left,right))
    sizes = [sum(a <= i <= b for a,b in zip(left,right)) for i in range(max(right)+1)]
    assert max(sizes) <= width+1
    assert all(max(left[u],left[v]) <= min(right[u],right[v]) for u,row in enumerate(g) for v in row)
    return {'bags':len(sizes), 'maximum_bag_size':max(sizes), 'certified_pathwidth_upper_bound':width}

def minor_certificate(g, groups, required_degree):
    assert groups and all(groups)
    assert sum(map(len,groups)) == len(set().union(*map(set,groups)))
    assert all(connected(g, part) for part in groups)
    quotient = [set() for _ in groups]
    for i,j in itertools.combinations(range(len(groups)),2):
        if any(g[u] & set(groups[j]) for u in groups[i]):
            quotient[i].add(j); quotient[j].add(i)
    assert min(map(len,quotient)) >= required_degree
    return {'branch_sizes':list(map(len,groups)), 'minor_min_degree':min(map(len,quotient))}

def find_minor_lower_bound(g, target, trials=96):
    for trial in range(trials):
        rng = random.Random(trial)
        h = {u:set(row) for u,row in enumerate(g)}
        parts = {u:{u} for u in h}
        while h:
            md = min(map(len,h.values()))
            if md >= target:
                groups = [sorted(parts[u]) for u in h]
                check = minor_certificate(g, groups, target)
                return dict(check, trial=trial, groups=groups)
            v = rng.choice([u for u in h if len(h[u]) == md])
            if not h[v]:
                del h[v]; del parts[v]; continue
            choices = list(h[v])
            if trial % 3 == 0:
                score = min(len(h[v] & h[u]) for u in choices)
                choices = [u for u in choices if len(h[v] & h[u]) == score]
            elif trial % 3 == 1:
                score = min(len(h[u]) for u in choices)
                choices = [u for u in choices if len(h[u]) == score]
            u = rng.choice(choices)
            both = (h[u] | h[v]) - {u,v}
            for z in h[v]: h[z].discard(v)
            for z in both: h[z].add(u)
            h[u] = both
            parts[u] |= parts.pop(v)
            del h[v]
    return None

def metadata(g):
    return {'vertices':len(g),'edges':sum(map(len,g))//2,'degrees':dict(sorted(Counter(map(len,g)).items())),'connected':connected(g)}

start = time.monotonic()
results = {}
small = block('SmallWitness')
masks = literal(small, 'mask')
g10 = adjacency([[v for v in range(10) if (masks[u] >> v) & 1] for u in range(10)])
r10 = dict(metadata(g10), **pathwidth_certificate(g10, small, 3), cycle_counts=cycle_counts(g10,[4,8]))
assert r10['degrees'] == {3:10} and r10['cycle_counts'] == {4:0,8:9}
results['ten'] = r10
print('10 vertex result:',json.dumps(r10),flush=True)

sharp = block('SharpFour')
g33 = adjacency(literal(sharp,'neighbors'))
r33 = dict(metadata(g33), **pathwidth_certificate(g33, sharp, 4), cycle_counts=cycle_counts(g33,[4,8,16]))
assert min(map(len,g33)) >= 3 and r33['cycle_counts'] == {4:0,8:0,16:429}
assert cycle_valid(g33,literal(sharp,'sixteen'),16)
groups33 = literal(block('SharpFour',SRC.index('end MinorBound')),'branch')
r33['K5_minor'] = minor_certificate(g33,groups33,4)
r33['exact_treewidth'] = r33['exact_pathwidth'] = 4
results['thirty_three'] = r33
print('33 vertex result:',json.dumps(r33),flush=True)

apex = block('ApexBarrier')
g106 = adjacency(literal(apex,'neighbors'))
r106 = dict(metadata(g106),cycle_counts=cycle_counts(g106,[4,8,16]))
assert r106['degrees'] == {3:106} and r106['cycle_counts'] == {4:0,8:0,16:0}
assert cycle_valid(g106,literal(apex,'ring'),32)
r106['explicit_C32_valid'] = True
later = literal(apex,'laterBag')
assert len(later) == 105 and all(len(row) <= 3 for row in later)
assert all(len(row) == len(set(row)) and all(a < b < 105 for b in row) for a,row in enumerate(later))
completion = [set(row) for row in later]
for a,row in enumerate(later):
    for b in row: completion[b].add(a)
deleted = [{v-1 for v in g106[u] if v != 0} for u in range(1,106)]
assert all(deleted[a] <= completion[a] for a in range(105))
assert all(c in completion[b] for row in later for b,c in itertools.combinations(row,2))
r106['deletion_0_treewidth_upper_bound'] = 3
r106['treewidth_upper_bound_by_reinserting_0'] = 4
lower = find_minor_lower_bound(g106,4)
r106['independent_treewidth_lower_minor'] = lower
if lower: r106['exact_treewidth'] = 4
lower_del = find_minor_lower_bound(deleted,3)
assert lower_del is not None
r106['deletion_0_exact_treewidth'] = 3
results['one_hundred_six'] = r106
print('106 vertex result:',json.dumps({k:v for k,v in r106.items() if k!='independent_treewidth_lower_minor'}),flush=True)
print('106 independent lower-bound minor:',json.dumps({k:v for k,v in lower.items() if k!='groups'}) if lower else 'not found',flush=True)
results['elapsed_seconds'] = time.monotonic()-start
if args.output is not None:
    args.output.write_text(json.dumps(results, indent=2), encoding='utf-8')
print('elapsed_seconds',results['elapsed_seconds'],flush=True)

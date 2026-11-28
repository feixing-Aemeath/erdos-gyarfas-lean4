"""Labelled incidence and LCF inputs, in the repository's base-graph format."""
from itertools import combinations
from pathlib import Path
D = Path(__file__).resolve().parent
def generate():
    pair = lambda a,b: tuple(sorted((a,b)))
    heawood = {pair(i,7+(i+j)%7) for i in range(7) for j in (0,1,3)}
    mcgee = {pair(i,(i+1)%24) for i in range(24)}
    mcgee.update(pair(i,(i+(12,7,-7)[i%3])%24) for i in range(24))
    pts = list(combinations(range(6),2))
    lines = [L for L in combinations(range(15),3) if len(set().union(*(set(pts[x]) for x in L)))==6]
    tutte = {(p,15+j) for j,L in enumerate(lines) for p in L}
    triples = [frozenset(t) for t in combinations(range(7),3)]
    fano = {frozenset((i,(i+1)%7,(i+3)%7)) for i in range(7)}
    vertices = [v for v in triples if v not in fano]
    coxeter = {(i,j) for i,j in combinations(range(28),2) if vertices[i].isdisjoint(vertices[j])}
    return [('Heawood',14,heawood),('McGee',24,mcgee),('Coxeter',28,coxeter),('TutteCoxeter',30,tutte)]
def write(path,graphs):
    with path.open('w') as fp:
        for name,n,edges in graphs:
            assert all(sum(i in e for e in edges)==3 for i in range(n))
            print(name,n,len(edges),file=fp)
            for a,b in sorted(edges):print(a,b,file=fp)
if __name__=='__main__':
    gs=generate()
    write(D/'r7_tw5_cages.txt',gs)
    write(D/'r7_tw5_heawood.txt',gs[:1])

"""Exact polynomial audit of the specified trace decomposition."""
from pathlib import Path
from itertools import permutations, product, combinations
from collections import Counter
import re
def parse(src):
    pat=r'⟨\(([^)]*)\), \(([^)]*)\), \(([^)]*)\), ([-\d]+)⟩'
    for l in src.splitlines():
        m=re.search(pat,l)
        if not m:continue
        w=tuple(tuple(map(int,x.split(','))) for x in m.groups()[:3])
        for k in range(l.count("turn (")):w=tuple((a[2],a[0],a[1]) for a in w)
        yield w, int(m[4])
def parity(ex):
    return (-1)**sum(a>b for a,b in combinations(ex,2))
def expand(t):
    out=Counter()
    for w,s in t:
        for sigma in permutations(range(3)):
            seq=tuple(tuple(w[j][i] for j in sigma) for i in range(3))
            out[seq]+=s*parity(sigma)
    return out
def norm():
    perms=list(permutations(range(3)))
    for px,py,pz in product(perms,repeat=3):
        yield (px,py,pz),parity(px)*parity(py)*parity(pz)
def shift(e):return e[-1:]+e[:-1]
def audit(src):
    edges=list(parse(src[src.index("def edges :"):src.index("theorem edges_length")]))
    assert len(edges)==14
    target=Counter(dict(norm()))
    c=Counter()
    for e,s in expand(edges).items():
        for v in [e,shift(e),shift(shift(e))]:
            c[v]+=s
    assert c==Counter({e:3*s for e,s in target.items()})
    print('14 weighted terms verified independently over integers. All 216 coefficients and all signs match 3 × product.')
    total=Counter()
    for p in permutations(range(3)):
        block='block'+''.join(map(str,p))
        terms=list(parse(src.split('private def '+block+' :')[1].split('private def')[0]))
        assert len(terms)==6
        expected=Counter()
        for px in permutations(range(3)):
            for pz in permutations(range(3)):
                expected[(px,tuple(p[i] for i in px),pz)]=parity(p)*parity(pz)
        assert expected==expand(terms)
        total.update(expected)
    assert total==target
    print('Six blocks of 36 monomials verified independently. The final mixed-permanent identity matches exactly.')
if __name__=='__main__':audit(Path('Submission/TraceExpansion.lean').read_text())

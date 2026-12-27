"""Finite tests for OrbitBasis and OrbitContraction. No third-party dependencies.

Run at the repository root. The Frobenius and trace calculations use an
irreducible polynomial T^3 + A*T^2 + B*T + C with a nonzero quadratic term.
"""
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from random import Random
import re
import sys


def parse_table(src):
    if src.suffix == '.txt':
        return [tuple(map(int, a)) + (int(s),) for *a, s in
                (line.split() for line in src.read_text().splitlines())]
    words = r'\(\s*([012])\s*,\s*([012])\s*,\s*([012])\s*\)'
    pat = '⟨\\s*' + r'\s*,\s*'.join([words]*3) + r'\s*,\s*(-?\d+)\s*⟩'
    entries = re.findall(pat, src.read_text(encoding="utf-8").split("def edges : List Edge :=")[1].split("]")[0])
    assert len(entries) == 14, (src,entries)
    return [tuple(int(''.join(row[i:i+3])) for i in (0,3,6)) + (int(row[9]),)
            for row in entries]


WORDS = tuple(100*a + 10*b + c for a,b,c in product(range(3),repeat=3))
ROT = {w : w//10 + 100*(w%10) for w in WORDS}
assert len({max(w,ROT[w],ROT[ROT[w]]) for w in WORDS}) == 11


def check(p, tables):
    A,B,C = next((a,b,c) for a,b,c in product(range(1,p),range(p),range(1,p))
                  if all((t**3+a*t*t+b*t+c)%p for t in range(p)))
    one=(1,0,0)
    zero=(0,0,0)
    gen=(0,1,0)

    def mul(X,Y):
        x,y,z=X
        u,v,w=Y
        c4=z*w
        c3=y*w+z*v-A*c4
        return ((x*u-C*c3)%p,(x*v+y*u-B*c3-C*c4)%p,
                (x*w+y*v+z*u-A*c3-B*c4)%p)

    def sub(X,Y): return tuple((x-y)%p for x,y in zip(X,Y))
    def power(x,n):
        r=one
        while n:
            if n&1:r=mul(x,r)
            x=mul(x,x)
            n>>=1
        return r

    def trace(X):
        x,y,z=X
        return (3*x-A*y+(A*A-2*B)*z)%p

    def norm(x):
        y=power(x,1+p+p*p)
        assert y[1:]==(0,0)
        return y[0]

    elements=list(product(range(p),repeat=3))
    def values(x):
        F=(x,power(x,p),power(x,p*p))
        assert power(F[2],p)==x
        assert sum(t[0] for t in F)%p==trace(x)
        powers=[(one,t,mul(t,t)) for t in F]
        M={w:mul(mul(powers[0][w//100],powers[1][w//10%10]), powers[2][w%10]) for w in WORDS}
        assert M[222][0]==norm(x)**2%p
        assert M[221][0]==(norm(x)**2*power(F[2],p**3-2)[0])%p
        for w in WORDS:
            assert power(M[w],p)==M[ROT[w]]
        return M

    rng=Random(p)
    triples=[tuple(rng.sample(elements,3)) for _ in range(18)]+[(one,gen,zero),(one,gen,gen)]
    tested={x for tri in triples for x in tri}
    mem={}
    for x in elements:
        v=values(x)
        if x in tested:mem[x]=v
    G=[power(gen,i) for i in range(5)]
    @lru_cache(None)
    def single(a,b,c,x,y,z):
        u,v,w=mem[x][a],mem[y][b],mem[z][c]
        direct=trace(mul(mul(u,v),w))
        expansion=sum(u[i]*v[j]*trace(mul(G[i+j],w))
                      for i,j in product(range(3),repeat=2))%p
        assert direct==expansion
        return expansion
    for table in tables:
        for tri in triples:
            lhs=0
            x,y,z=tri
            for i,j,k in permutations(range(3)):
                perm=(j-i)*(k-i)*(k-j)//2
                lhs+=perm*sum(s*single(a,b,c,tri[i],tri[j],tri[k]) for a,b,c,s in table)
            rhs=3*norm(mul(mul(sub(y,x),sub(z,x)),sub(z,y)))
            assert (lhs-rhs)%p==0
    print(f'p={p}, cubic T^3+{A}T^2+{B}T+{C}, {p**3} labels, '
          f'{single.cache_info().currsize} contractions, {len(tables)*len(triples)} trace identities.')


if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without -O so assertions are active.")
    tables=[parse_table(Path(t)) for t in (sys.argv[1:] or ['Submission/TraceExpansion.lean'])]
    for p in (2,3,5,7,11,13,17,19): check(p,tables)

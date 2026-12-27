"""Reproduce the 70-position layout before the two-place shift from its 14 signed trace terms.

The search covers this particular orientation and a single nonoverlapping
block per word in each row. It does not assert an unrestricted lower bound.
No external packages are required. Run with Python 3.10+ without -O.
"""
from collections import Counter
from itertools import permutations, product, combinations

# The words in each row, and a multiplicative splitting of the weights.
A = ('222','120','112','110','210','022','020','012','010')
B = ('221','012','111','211','021','011')
C = ('102','202','100','002','000','201')
U = (1,3,9,9,-3,-1,3,-3,9)
V = (1,1,3,-3,1,-3)
W = (-1,-1,-3,1,-1,-1)
# Distinct oriented triples whose signed traces are required.
E = {(0,2,4),(0,5,2),(1,1,5),(1,3,3),(1,5,1),(2,0,4),(3,0,3),
     (3,4,1),(4,4,0),(5,3,2),(6,2,1),(6,3,0),(7,0,2),(8,0,0)}

def parity(t):
    return (-1)**sum(x>y for x,y in combinations(t,2))

def verify():
    counts = Counter()
    for i,j,k in E:
        words = A[i],B[j],C[k]
        weight = U[i]*V[j]*W[k]
        for perm in permutations(range(3)):
            # Expand the determinant and rotate all three exponents under Frobenius.
            digits = tuple(tuple(words[r][s] for r in perm) for s in range(3))
            for _ in range(3):
                counts[digits] += parity(perm)*weight
                digits = digits[1:]+digits[:1]
    expected = Counter({t:9*parity(t[0])*parity(t[1])*parity(t[2])
                        for t in product(tuple(permutations('012')),repeat=3)})
    assert len(expected)==216 and counts==expected

def recover(d,p,q,r,s,t):
    a=(0,q-p,d-s,d-r,d+p-q-2*r+s,r-p,s-p,d-q,d-q-r+s)
    b=(0,d+p-q-t,d-s,d+p-q-r,r-p,d-q)
    c=(q+r-s,p,q,r,s,t)
    return a,b,c

def check_elimination():
    # The unknowns a[1:9], b[1:6], c[0] form a 14 by 14 system.
    # Full rank mod 101 proves uniqueness over the rationals. A linear
    # formula satisfying all equations on a basis gives a right inverse.
    matrix = [[int(i==u) for u in range(1,9)]+[int(j==v) for v in range(1,6)]
              +[int(k==0)] for i,j,k in sorted(E)]
    for col in range(14):
        pivot=next(row for row in range(col,14) if matrix[row][col])
        matrix[col],matrix[pivot]=matrix[pivot],matrix[col]
        inv=pow(matrix[col][col],-1,101)
        for row in range(col+1,14):
            factor=matrix[row][col]*inv
            matrix[row]=[(x-factor*y)%101 for x,y in zip(matrix[row],matrix[col])]
    for k0 in range(6):
        params=tuple(int(k0==i) for i in range(6))
        a,b,c=recover(*params)
        assert a[0]==b[0]==0 and c[1:]==params[1:]
        assert all(a[i]+b[j]+c[k]==params[0] for i,j,k in E)

def search(d):
    # The 14 equations a[i]+b[j]+c[k]=d for (i,j,k) in E, together
    # with a[0]=b[0]=0, leave c[1] through c[5] free. All other offsets
    # follow from these equations by successive elimination.
    for p,q,r,s,t in permutations(range(d+1),5):
        h=q+r-s
        if not (0<=h<=d) or h in (p,q,r,s,t): continue
        a,b,c=recover(d,p,q,r,s,t)
        if min(a)<0 or max(a)>d or len(set(a))!=9:continue
        if min(b)<0 or max(b)>d or len(set(b))!=6:continue
        assert all(a[i]+b[j]+c[k]==d for i,j,k in E)
        z={d-u:k for k,u in enumerate(c)}
        hit={(i,j,z[x+y]) for i,x in enumerate(a) for j,y in enumerate(b) if x+y in z}
        if all(len({A[i],B[j],C[k]})<3 for i,j,k in hit-E):
            yield a,b,c,hit-E

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    verify()
    check_elimination()
    for d in range(8,14):
        layouts=list(search(d))
        print(f'd={d}, before shift={5*d+5}, after shift={5*d+3}, compatible layouts: {len(layouts)}')
        if d<13:assert not layouts
        else:
            assert ((0,1,3,5,6,7,9,11,13),(0,1,3,4,7,11),(0,1,2,8,10,11),{(7,1,1)}) in layouts
            print('Verified 216 signed coefficients and recovered the stated layout.')

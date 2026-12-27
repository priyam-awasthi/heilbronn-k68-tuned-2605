"""Enumerate the shifted 68-position construction with fixed words.

The 14 oriented terms, one block for each listed word in each row, and
the two initial control blocks are fixed. Every other A block begins
at position 3 or later after shifting, and every other B block begins
at position 3 or later. Apart from the two fixed words 222 and 111, use
the full coordinate ranges. Allow arbitrary nonnegative integer offsets
including overlaps. Off-target block triples must miss the selected
degree, except for exact alignments with two identical words.

This is a restricted minimum. This search does not consider changing the
orientations, introducing extra words or cancelling misaligned terms.
Run using Python 3.10+ without -O. No third-party libraries are required.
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
    # Before subtracting two from row A, positions are a[i]+u, b[j]+v,
    # c[k]+4-s. The selected degree after subtracting two is d+2.
    # An unwanted contribution needs delta = s-u-v, where s is 0..4.
    # The word 222 has only u=2 after the twist and 111 has only v=0.
    tests=[]
    for i,j,k in product(range(9), range(6), range(6)):
        if (i,j,k) in E:
            continue
        low = -2-(0 if B[j]=='111' else 2)
        high = 4-(2 if A[i]=='222' else 0)
        repeated = len({A[i], B[j], C[k]}) < 3
        tests.append((i,j,k,low,high,repeated))
    early = [q for q in tests if q[1]!=1 and q[2]!=5]
    late = [q for q in tests if q[1]==1 or q[2]==5]

    def clean(a,b,c,checks):
        for i,j,k,low,high,repeated in checks:
            delta=a[i]+b[j]+c[k]-d
            if low <= delta <= high and not (repeated and delta==0):
                return False
        return True

    # All offsets enter an active edge, so they lie in [0,d].
    # q-p, r-p, s-p are offsets of noninitial A blocks, all at least 5.
    # b[3]=d+p-q-r and b[1]=d+p-q-t must each be at least 3.
    # Finally c[0]=q+r-s is nonnegative, and d-s is at least 5.
    for p in range(d+1):
        for q in range(p+5,d+1):
            for r in range(p+5,d+p-q-2):
                for s in range(p+5,min(q+r,d-5)+1):
                    a,b,c=recover(d,p,q,r,s,0)
                    if c[0]>d or min(a[1:])<5 or min(b[2:])<3:
                        continue
                    if not clean(a,b,c,early):
                        continue
                    for t in range(d+p-q-2):
                        a,b,c=recover(d,p,q,r,s,t)
                        if clean(a,b,c,late):
                            yield a,b,c


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    verify()
    check_elimination()
    # Increasing d can always be done by moving row C uniformly to the
    # right. Hence the empty search at d=64 excludes every d <= 64.
    assert not list(search(64))
    expected = ((0,5,15,25,30,35,45,55,65), (0,5,15,20,35,55), (0,5,10,40,50,55))
    assert list(search(65)) == [expected]
    print("All 216 signs verified. No placement of width <=67 in this restricted class.")
    print("Exactly one placement of width 68. Offsets before the twist shift:", expected)

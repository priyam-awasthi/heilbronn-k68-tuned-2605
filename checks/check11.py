"""Optional tests of all unordered triples of distinct labels for normalized K68.

Run from the root of K68 using Python 3.10+ and NumPy. Keep BLAS thread count small.
python3 checks/check11.py              # GF(1331)
python3 checks/check11.py --prime 13   # GF(2197)
"""
import argparse
from pathlib import Path
from itertools import product
from math import comb
import re
import numpy as np


def read_layout():
    source = Path("Submission/GiraudinRows.lean").read_text(encoding="utf-8")
    def parse(name):
        return re.search(r'def ' + name + r'.*?:=\s*!\[(.*?)\]', source, re.S).group(1)
    def row(letter):
        words = re.findall(r'\((\d),\s*(\d),\s*(\d)\)',parse('word' + letter))
        offsets = [int(a) for a in parse('off' + letter).split(',')]
        weights = [int(a) for a in parse('wt' + letter).split(',')]
        assert len(words) == len(offsets) == len(weights)
        return [(tuple(map(int, w)), h, c) for w,h,c in zip(words,offsets,weights)]
    return [row(a) for a in 'ABC']


def check(p):
    def mul(t,v):
        x,y,z=t
        u,w,h=v
        # Use T^3 + T^2 + 2 for both primes.
        hi = y*h+z*w-z*h
        return (x*u-2*hi)%p, (x*w+y*u-2*z*h)%p, (x*h+y*w+z*u-hi)%p

    assert all((t**3+t*t+2)%p for t in range(p))
    def power(x,n):
        a=(1,0,0)
        while n:
            if n&1:
                a=mul(a,x)
            x=mul(x,x)
            n >>= 1
        return a

    def trace(x):
        return (3*x[0] - x[1] + x[2])%p

    elements = list(product(range(p),repeat=3))
    n = len(elements)
    norm = {x : power(x,1+p+p**2)[0] for x in elements}
    diff = np.array([[norm[tuple((b-a)%p for a,b in zip(x,y))] for y in elements]
                     for x in elements],dtype=np.int32)
    assert np.count_nonzero(diff)==n*(n-1)
    rows = np.zeros((3,68,n),dtype=np.int32)
    # Multiplication by beta^2 moves the first two A coefficients
    # to zero. Divide that row polynomial by T^2 and compensate in C.
    twist = (0,0,1)
    inverse = power(twist,p**3-2)
    assert mul(twist,inverse)==(1,0,0)
    for r,terms in enumerate(read_layout()):
        for (u,v,w),h,c in terms:
            for i,x in enumerate(elements):
                m=power(x,u+v*p+w*p**2)
                if r==0:
                    for j,y in enumerate(mul(twist,m)):
                        if 5*h+j<2: assert y==0
                        rows[0,max(0,5*h+j-2),i]+=c*y
                elif r==1:
                    rows[1,5*h:5*h+3,i]+=c*np.array(m,dtype=np.int32)
                else:
                    m=mul(inverse,m)
                    for j in range(5):
                        rows[2,5*h+4-j,i]+=c*trace(mul(power((0,1,0),j),m))
    scale = np.array([pow(norm[x]**2,-1,p) if norm[x] else 1 for x in elements],
                     dtype=np.int32)
    rows *= scale
    rows %= p
    a,b,c = rows
    for i,x in enumerate(elements):
        nm=norm[x]**2 * scale[i] % p
        assert a[0,i]==nm
        assert b[0,i]==nm*power(power(x,p*p),p**3-2)[0] % p
        assert c[0,i]==(-scale[i]*trace(mul(power((0,1,0),2),power(x,1+2*p*p))))%p
        if any(x):
            assert list(a[:3,i])==[1,0,0]
            assert list(b[:3,i])==list(power(power(x,p*p),p**3-2))
    # For each fixed label i, compute just the remaining square with labels j,k > i.
    # A matrix entry in each cyclic component is the product of the row j
    # with a convolution of the row i against all k. Subtract the transpose
    # to obtain the alternating sum. Every multiply-add is exact in binary32:
    v = [r.astype(np.float32) for r in (a,b,c)]
    support = [np.flatnonzero(r.any(axis=1)) for r in v]
    coeff = []
    for h in range(3):
        others = [support[(h+1)%3],support[(h+2)%3]]
        t = 67-others[0][:,None]-others[1][None,:]
        coeff.append(np.where(t[:,:,None]>=0,v[h][t],0).transpose(2,0,1).copy())
    # With nonzero support sizes x,y,z the three matrix products
    # have a total of at most xy+yz+zx nonzero triple products per entry.
    x,y,z = map(len,support)
    assert (x*y+y*z+z*x)*(p-1)**3 < 2**24
    assert 9*(p-1)**6 < 2**31
    # The difference of two such nonnegative sums stays within the same interval.
    blocks = [v[r][support[r]].copy() for r in range(3)]
    for i in range(n-2):
        mats=[r[:,i+1:] for r in blocks]
        data=sum((mats[(h+1)%3].T @ coeff[h][i]) @ mats[(h+2)%3] for h in range(3))
        actual=(data-data.T).astype(np.int32)%p
        d=diff[i,i+1:]
        expected=(9*scale[i]*d[:,None]*d[None,:]*diff[i+1:,i+1:]
                  *scale[i+1:,None]*scale[None,i+1:])%p
        assert np.array_equal(actual,expected), (p,elements[i])
    print(f'p={p}: all {comb(n,3)} unordered distinct triples passed.')

if __name__ == '__main__':
    if not __debug__: raise SystemExit("Run without -O so assertions are active.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prime',type=int,choices=(11,13),default=11)
    check(parser.parse_args().prime)

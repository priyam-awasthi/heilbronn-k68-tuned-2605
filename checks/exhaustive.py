"""Optional normalized K68 determinant test with NumPy, using the exact Lean tables.

Run from the root of the repository. The test visits every ordered triple
of labels, including zero and repetitions, in each selected representation.

python3 checks/exhaustive.py                # one cubic at each prime
python3 checks/exhaustive.py --models       # 40 models at 5 and 7 models at 7
python3 checks/exhaustive.py --all-models   # all 40 + 112 monic irreducible cubics

Each model gives a different power basis for the same abstract cubic field.
The count across models is a count of test cases, with repetitions.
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


def check(p,A,B,C):
    def mul(t,v):
        x,y,z=t
        u,w,h=v
        # Reduce the product using T^3 = -A T^2 - B T - C.
        top=z*h
        hi = y*h+z*w-A*top
        return (x*u-C*hi)%p, (x*w+y*u-B*hi-C*top)%p, (x*h+y*w+z*u-A*hi-B*top)%p
    assert all((t**3+A*t*t+B*t+C)%p for t in range(p))
    def power(x,n):
        a=(1,0,0)
        while n:
            if n&1:
                a=mul(a,x)
            x=mul(x,x)
            n >>= 1
        return a

    def trace(x):
        return (3*x[0] - A*x[1] + (A*A-2*B)*x[2])%p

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
    use = np.nonzero(np.any(c,axis=1))[0]
    pairs = np.zeros((n,n,len(use)),dtype=np.int32)
    for r,k in enumerate(use):
        for i in range(68-k):
            pairs[:,:,r]+=np.outer(a[i],b[67-i-k])
    pairs=(pairs-pairs.swapaxes(0,1))%p
    # The p=7 inner products are bounded by 68 * 6^2.
    data = ((pairs @ c[use])%p).astype(np.int8)
    for i in range(n):
        actual = (data[i,:,:]+data[:,:,i]+data[:,i,:].T)%p
        expected = (9*scale[i]*diff[i,:,None]*diff[i,None,:]*diff
                    *scale[:,None]*scale[None,:])%p
        assert np.array_equal(actual,expected), (p,elements[i])
    print(f'p={p}, cubic coefficients {A},{B},{C}: {n**3} ordered triples, including {comb(n,3)} unordered distinct triples, all passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--models',action='store_true',help='40 models at p=5 and 7 at p=7')
    group.add_argument('--all-models',action='store_true',help='all 152 models')
    args=parser.parse_args()
    total=0
    for p in (5,7):
        polys=[(A,B,C) for A,B,C in product(range(p),repeat=3)
               if all((t**3+A*t*t+B*t+C)%p for t in range(p))]
        assert len(polys)==(p**3-p)//3
        if args.models and p==7:
            polys=[next(q for q in polys if q[0]==j and q[1]==j) for j in range(p)]
        elif not (args.models or args.all_models):
            polys=[(1,0,1)]
        total+=len(polys)*p**9
        for t in polys: check(p,*t)
        print(f'Validated {len(polys)} cubic models at p={p}, {len(polys)*p**9} ordered triples combined.')
    print(f'{total} ordered-triple tests across all selected models passed.')

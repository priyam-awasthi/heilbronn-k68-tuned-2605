"""Exact two-label witnesses for the restricted normal average.

For each nonzero label v different from 1, use source columns with labels
(1,1,v). Choose a primitive right kernel vector realizing the first two
rows' divisibility threshold. Compensate the third row with high random
digits in the first column and check all permutations. Requires Python
3.10+ and the local kernel.py test with its prime certificates.
"""
from collections import Counter
from itertools import permutations, product
from math import gcd
from random import Random
import re
from kernel import ROWS, K, evaluate, prime_for


def blocks(row):
    def array(key):
        src = re.search(r'def ' + key + row + r'\b.*?:=\s*!\[(.*?)\]', ROWS, re.S)
        return src.group(1)
    words = [tuple(map(int, a)) for a in re.findall(
        r'\((\d),\s*(\d),\s*(\d)\)', array('word'))]
    return list(zip(words, map(int, array('off').split(',')),
                    map(int, array('wt').split(',')), strict=True))


def test(r):
    b = prime_for(r)
    B = r*b
    m = K-1
    h = r*B**m
    M = 4800*K**2*r**3
    rng = Random(863+r)
    tables = [blocks(row) for row in 'ABC']
    assert K == 68
    assert all((t**3+t*t+1) % r for t in range(r))

    def mul(x,y):
        a,b,c = x
        d,e,f = y
        # T^3 = -1-T^2 and T^4 = 1-T+T^2.
        t3 = b*f+c*e
        t4 = c*f
        return (a*d-t3+t4)%r, (a*e+b*d-t4)%r, (a*f+b*e+c*d-t3+t4)%r

    def power(x,n):
        z = (1,0,0)
        while n:
            if n&1:
                z = mul(z,x)
            x = mul(x,x)
            n //= 2
        return z

    def digits(x):
        norm,y,z = power(x,1+r+r*r)
        assert not y and not z and norm
        scale = pow(norm,-2,r)
        result = [[0]*K for _ in range(3)]
        for row,table in enumerate(tables):
            for (a,e,c),d,w in table:
                v = power(x,a+e*r+c*r*r)
                if row==0:
                    # Scale by beta^2 then remove the two zero low coefficients.
                    v = mul(v,(0,0,1))
                    for j,y in enumerate(v):
                        loc = 5*d+j-2
                        if loc<0:
                            assert y==0
                        else:
                            result[row][loc] += w*y
                elif row==2:
                    # beta^(-2) = -1-beta in this power basis.
                    v = mul(v,(-1,-1,0))
                    for s in range(5):
                        # Trace(1), Trace(T), Trace(T^2) = 3,-1,1.
                        t = 3*v[0]-v[1]+v[2]
                        result[row][5*d+4-s] += w*t
                        v = mul(v,(0,1,0))
                else:
                    for j,y in enumerate(v):
                        result[row][5*d+j] += w*y
        return [[a*scale % r or r for a in row] for row in result]

    one = (1,0,0)
    A = digits(one)
    hits = Counter()
    for v in product(range(r),repeat=3):
        if not any(v) or v==one:
            continue
        C = digits(v)
        j = next(i for i in range(3) if A[1][i]!=C[1][i])
        T = h//B**j
        assert T % r**3==0 and A[0][:3]==C[0][:3]==[1,r,r]
        d1 = [rng.randrange(4*r,M-4*r) for _ in range(K)]
        d2 = [t+rng.choice((-1,1)) for t in d1]
        d0 = list(d1)
        # r B^(m-j) = T. Use these j effective positions to cancel
        # T times the first j terms of the third-coordinate difference.
        for t in range(j):
            d0[m-j+t] -= C[2][t]-A[2][t]+r*(d2[t]-d1[t])
        d0[m] = rng.randrange(M)
        assert all(0<=t<M for d in (d0,d1,d2) for t in d)
        columns = []
        for label,d in ((A,d0),(A,d1),(C,d2)):
            row3 = [a+r*y for a,y in zip(label[2],d)]
            columns.append([evaluate(row,B)%h for row in (*label[:2],row3)])
        assert gcd(columns[2][1]-columns[1][1],h) == B**j
        assert (T//r*(columns[2][1]-columns[1][1])) % h
        assert (r**2*(columns[2][1]-columns[1][1])) % h
        # Altering any one of the first m digits breaks this relation.
        assert all((r*B**a)%h for a in range(m))
        for p in permutations(range(3)):
            exceptional = p.index(2)
            for s in (0,-h):
                w = (1,s-1-T,T)
                x = tuple(w[i] for i in p)
                assert gcd(*x)==1 and all(x) and sum(x)==s
                assert x[exceptional] % r**3 == 0
                assert all(sum(x[l]*columns[p[l]][a] for l in range(3)) % h == 0
                           for a in range(3))
                hits[j] += 1
    assert sum(hits.values()) == (r**3-2)*12 and len(hits)==3
    print(f"r={r}: {sum(hits.values())} restricted kernel witnesses for all "
          f"{r**3-2} labels v distinct from 0,1. First different digits: {dict(hits)}.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are active.')
    for r in (5,7):
        test(r)

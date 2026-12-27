"""Finite singular fibres with a nontrivial main orbit and a small auxiliary prime.

This models the repeated-label branch. In each direction we use one exact
CRT lift per column. Both equal-residue patterns occur. The controlled
coordinates and auxiliary sets are synthetic, so this is a test of the
shell and kernel calculations only. No external packages are required.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt

G = ((1, 1, 0), (0, 1, 0), (5, 4, 1))


def multiply(rows, x):
    return tuple(sum(a*b for a, b in zip(row, x)) for row in rows)


def prime_above(n):
    v = n + 1
    while any(v % d == 0 for d in range(2, isqrt(v)+1)):
        v += 1
    return v


def solve(r, b, m, M):
    B = r*b
    h = r*B**m
    Q = h*h // M**m
    q = prime_above(Q)
    N = h*q
    assert (prime_above(r-1), prime_above(b-1)) == (r, b)
    assert r*M < b and h < q < h*h and h*h < q*M**m <= 2*h*h
    inv = pow(q, -1, h)

    def lift(u, v):
        return v + q * ((u-v)*inv % h)

    digits = [sum(d*B**j for j, d in enumerate(ds))
              for ds in product(range(M), repeat=m)]
    assert len(set(f % b**m for f in digits)) == M**m
    loaded = {}
    for d, z in product(digits, (7, 11)):
        source = (1, 2, 3 + r*d)
        v = (1, 1, z)
        col = tuple(lift(a, c) + low for a, c, low in
                    zip(multiply(G, source), v, (0, 0, N)))
        assert all(low <= a < low+N for a, low in zip(col, (0, 0, N)))
        assert tuple(a % q for a in col) == v
        assert tuple(a % h for a in col) == tuple(a % h for a in multiply(G, source))
        loaded[d, z] = col

    counts = [0, 0]
    checks = 0
    directions = set()
    for ds in product(digits, repeat=3):
        if ds[0] == ds[1]:
            continue
        S = ((1, 1, 1), (2, 2, 2), tuple(3+r*d for d in ds))
        D = gcd(h, S[2][1]-S[2][0], S[2][2]-S[2][0])
        E, I = h, h*D
        assert D >= r and h % D == 0
        # The index of the row lattice is h*D. The last two
        # differences of a row have h/D choices along one cyclic line.
        support = set()
        for kind, residues in enumerate(((7, 7, 7), (7, 7, 11))):
            cols = [loaded[pair] for pair in zip(ds, residues)]
            if len(set(cols)) != 3:
                continue
            Y = tuple(zip(*cols))
            assert Y[0][0] and len(set(Y[0])) == len(set(Y[1])) == 1
            a, b1, c = Y[2]
            assert len({a, b1, c}) == 3  # distinct projections
            y = (b1-c, c-a, a-b1)
            g = gcd(*y)
            x = tuple(t//g for t in y)
            assert gcd(*x) == 1 and all(x) and sum(x) == 0
            assert multiply(Y, x) == (0, 0, 0)
            assert all(t % h == 0 for t in multiply(S, x))
            assert max(map(abs, x)) <= 2*(2*N)**2
            # E annihilates the quotient. On source kernels all row
            # pairings are divisible by E and primitivity makes this sharp.
            assert gcd(h, *multiply(S, x)) == E
            if kind:
                assert x[2] % q == (x[0]+x[1]) % q == 0
            counts[kind] += 1
            support.add(x)
            directions.add(x)

        ordinary, special = Counter(), Counter()
        Z = Fraction()
        for x in support:
            norm2 = sum(t*t for t in x)
            R = 1 << ((norm2.bit_length()-1)//2)
            assert R*R <= norm2 < 4*R*R
            # Nonzero coordinates and primitivity leave at most one
            # unordered exceptional pair. Both orders occur in the score.
            lines = [i for i in range(3) if x[i] % q == 0]
            assert len(lines) <= 1
            ordinary[R] += 1
            for i in lines:
                special[R, i] += 1
            # Exact rational lower bound for the score on this support.
            Z += Fraction(1 + 2*q*q*len(lines), (isqrt(norm2-1)+1)**3)
        A = 1 + Fraction(E**3, I*q)*Z
        assert A >= 1 and E**3*Z <= I*q*A
        assert D*A == D + Fraction(h*h, q)*Z
        for R, n in ordinary.items():
            assert n <= 125*R**3*Z
            # Divide by the common plane factor and N^6/I^2.
            assert Fraction(n*q*q*E**3, q**3*I*R**3) <= 125*A
            checks += 1
        for (R, i), n in special.items():
            assert n*q*q <= 512*R**3*Z
            assert Fraction(n*q*E**3, I*R**3) <= 512*A
            checks += 1

    assert min(counts) > 0 and checks > 0
    # Reverse the order of summation. For a fixed primitive direction,
    # condition on two columns. The third has at most one admissible prefix.
    for x in sorted(directions)[:64]:
        i = next(i for i, t in enumerate(x) if t % b)
        image = Counter((x[i]*f) % b**m for f in digits)
        assert max(image.values()) == 1
        j, k = (i+1) % 3, (i+2) % 3
        total = sum(image[(-x[j]*s-x[k]*t) % b**m]
                    for s, t in product(digits, repeat=2))
        assert total <= M**(2*m)
    print(f'h={h}, q={q}, prefix={m}: {counts[0]} all equal and '
          f'{counts[1]} two equal residue triples, {checks} shell checks')
    return sum(counts), checks


if __name__ == '__main__':
    data = [solve(*args) for args in ((5, 31, 1, 5), (2, 7, 2, 3), (2, 7, 3, 3))]
    print(f'{sum(n for n, _ in data)} distinct-projection singular triples and '
          f'{sum(c for _, c in data)} shell checks passed.')

#!/usr/bin/env python3
"""Check all exceptional coefficients in a toy modulus and exact mixed lifts.

This test uses the two local digit assumptions, independently of the finite
field encoding.  The integer lifts are in the centered box with L = 1 and
q = h^2 + 1.  The kernel theorem needs no primality assumption on q.
"""

from itertools import product, permutations
from math import gcd
from random import Random


def evaluate(digits, base):
    value = 0
    for d in reversed(digits):
        value = base * value + d
    return value


def det(a):
    (u, v, w), (x, y, z), (s, t, p) = a
    return u * (y * p - z * t) + v * (z * s - x * p) + w * (x * t - y * s)


def check_toy():
    r, b = 2, 3
    base = r * b
    h = r * base**5
    labels = list(product(range(1, r + 1), repeat=3))
    def first(label):
        return evaluate([1, r, r, *label], base)

    varying = 0
    count = 0
    accepted = 0
    for x, y in product(labels, repeat=2):
        e, ep = evaluate(x, base), evaluate(y, base)
        a, ap = first(x), first(y)
        ai = pow(a, -1, h)
        j = next((i for i in range(3) if x[i] != y[i]), None)
        step = 1 if j is None else h // base**j
        for t in range(h):
            s = (-(ap - a) * t * ai) % h
            varying += s != 0
            ok = (e * s + (ep - e) * t) % h == 0
            assert ok == (t % step == 0)
            if ok:
                assert s == 0
                if j is not None:
                    assert t % (r**3) == 0
                accepted += 1
            count += 1
    assert varying > 0
    return count, accepted


def check_lift(r, b, j, order, rng):
    n = 68
    base = r * b
    h = r * base ** (n - 1)

    def digits():
        return [rng.randrange(1, r + 1) for _ in range(n)]

    a, e = digits(), digits()
    a[:3] = [1, r, r]
    if j is None:
        ap, ep = a[:], e[:]
    else:
        ap, ep = digits(), digits()
        ap[:3] = a[:3]
        ep[:j] = e[:j]
        ep[j] = e[j] % r + 1
    a, ap, e, ep = (evaluate(row, base) for row in (a, ap, e, ep))
    d = a * ep - ap * e
    g = gcd(h, d)
    assert g == (h if j is None else base**j)
    assert gcd(a, h) == 1
    t = h // g * rng.randrange(1, g + 1)
    s = (-(ap - a) * t * pow(a, -1, h)) % h
    assert (e * s + (ep - e) * t) % h == 0
    assert s == 0
    w = [s - t - 1 + h * rng.choice((-1, 0, 1)), 1, t]
    c, cp = rng.randrange(h), rng.randrange(h)
    rows = [[a, a, ap], [e, e, ep], [c, -w[0] * c - t * cp, cp]]
    rows = [[v % h for v in row] for row in rows]
    for row in rows:
        assert sum(x * y for x, y in zip(row, w)) % h == 0

    # Apply independent elementary transformations of determinant one.
    mat = [[int(i == k) for k in range(3)] for i in range(3)]
    for _ in range(12):
        i, k = rng.sample(range(3), 2)
        u = rng.randrange(h)
        mat[i] = [(x + u * y) % h for x, y in zip(mat[i], mat[k])]
    assert det(mat) % h == 1
    mixed = [[sum(mat[i][l] * rows[l][k] for l in range(3)) % h
              for k in range(3)] for i in range(3)]
    z = []
    for c0, c1, c2 in mixed:
        z0, z2 = c0 + h * rng.choice((-1, 0, 1)), c2 + h * rng.choice((-1, 0, 1))
        z1 = -w[0] * z0 - t * z2
        assert z1 % h == c1
        z.append([z0, z1, z2])
    w = [w[k] for k in order]
    z = [[row[k] for k in order] for row in z]
    nbox = h * (h * h + 1)
    assert all(0 <= x + nbox // 2 < nbox for row in z for x in row)
    assert det(z) == 0
    assert all(sum(x * y for x, y in zip(row, w)) == 0 for row in z)
    assert sum(w) % h == 0
    if j is not None:
        assert w[order.index(2)] % (r**3) == 0
    return sum(w) != 0


if __name__ == "__main__":
    total, accepted = check_toy()
    rng = Random(3323)
    nonzero = 0
    count = 0
    for r, b in ((2, 3), (5, 7), (7, 11), (11, 101), (101, 1000000007)):
        for j, order, _ in product((0, 1, 2, None), permutations(range(3)), range(15)):
            nonzero += check_lift(r, b, j, order, rng)
            count += 1
    print(f"Toy modulus: {total} exceptional coefficients, {accepted} admissible.")
    print(f"68-digit mixed lifts: {count} singular matrices, {nonzero} nonzero sums.")

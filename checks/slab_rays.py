"""Exact checks for the fixed-height slab, CRT lifts and projected fibres.

Each small main modulus h has a prime q just above h² with q = 1 mod h.
Choose the identity linear map and a permitted translation of the slab's
quadratic graph. For a single main residue, enumerate *every* lift with L=1.
The prescribed translation puts two distinct lifts on the ray (1,0,3),
so the sharp bound of two is attained as well as checked.
"""
from collections import Counter
from itertools import product
from math import gcd, isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_slab(h):
    # q ≥ 12000 leaves room for the first coordinates 1 and 2 in the slab.
    q = next(k*h + 1 for k in range(h, 2*h)
             if k*h + 1 >= 12000 and is_prime(k*h + 1))
    assert h*h < q <= 2*h*h and gcd(h, q) == 1
    height = 2
    w = q // (1000 * height**2)
    a = 31
    shift = (a, 0, 3*a + 2)
    radius = 3 * height * w
    assert w >= 3 and q >= 2000 * height**2
    assert all(radius < (i*a) % q < q - radius for i in range(1, 3*height + 1))
    eta = next(t for t in range(2, q) if pow(t, (q-1)//2, q) == q-1)

    # At (x,y)=(1,0) and (2,0), the translated quadratic graph has
    # height 3*(x+a). The two prescribed lift parameters differ by q-1,
    # a multiple of h, so their full main residue is the same.
    n = h*q
    target0 = a + 1 + q*(h//2)
    target1 = target0 - (q-1)
    main = (target0 % h, 0, (3*target0) % h)
    inv = pow(q, -1, h)
    rays = Counter()
    directions = Counter()
    seen = set()
    for x, y in product(range(w), range(q)):
        pt = ((shift[0] + x) % q, (shift[1] + y) % q,
              (shift[2] + x*x - eta*y*y) % q)
        assert pt[0] != 0
        scale = pow(pt[0], -1, q)
        directions[(pt[1]*scale % q, pt[2]*scale % q)] += 1
        z = tuple(v + q*((m-v)*inv % h) + u
                  for m, v, u in zip(main, pt, (0, 0, n)))
        assert all(t <= p < t+n and p % h == m and p % q == v
                   for p, m, t, v in zip(z, main, (0, 0, n), pt))
        if z[0] in (target0, target1) and z[1] == 0 and z[2] == 3*z[0]:
            seen.add(z[0])
        g = gcd(*z)
        rays[tuple(v//g for v in z)] += 1

    assert seen == {target0, target1}
    assert max(rays.values()) == max(directions.values()) == rays[(1, 0, 3)] == 2
    size = w*q
    assert sum(rays.values()) == size and q*q <= 8000*size
    pair_num = sum(k*k for k in rays.values())
    # Divide by size² to obtain the probability for two independent lifts.
    assert pair_num <= 2*size and pair_num*q*q <= 16000*size*size
    print(f"h={h}, q={q}, w={w}, lifts={size}, "
          f"sharp projected fibres={sum(v == 2 for v in rays.values())}")
    return size


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    moduli = (100, 110, 120, 125, 133, 145, 151)
    total = sum(check_slab(h) for h in moduli)
    print(f"Checked {total} lifts for {len(moduli)} height-two slab examples.")

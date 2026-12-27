"""Finite models for KernelAverage.lean, standard Python 3.10+.

The first test evaluates the normal sums in both orders, grouping the
score by squared length to avoid a numerical approximation to the norm.
The last digit is free and summed exactly. The second test uses real
K68 parameters and the equal-label source at the field element one.
"""
from collections import Counter
from itertools import permutations, product
from math import gcd
from random import Random


def evaluate(digits, base):
    return sum(v*base**j for j, v in enumerate(digits))


def recover(residue, r, b, m):
    """Recover the choices j < m in F = sum u_j (r b)^j mod b^m."""
    inv = pow(r, -1, b**m)
    for j in range(m):
        d = residue % b
        yield d
        residue = (residue-d)//b * inv % b**(m-1-j)


def toy(r, b, M, k):
    assert r*M < b
    m, q = k-1, 5
    base = r*b
    h = r*base**m
    n = M**m
    # The last random digit does not affect a source modulo h.
    assert r * base**m == h
    tails = [r*evaluate(u, base) for u in product(range(M), repeat=m)]
    assert len(set(v % (b**m) for v in tails)) == n
    # Distinct fixed offsets, with the pivot equal to 1 modulo the base.
    u = tuple(evaluate(d, base) for d in (
        [1]+[r]*m, [1]*k, [r]*k))
    v = tuple(evaluate(d, base) for d in (
        [1]+[r]*m, [1]*m+[r], [r]*m+[1]))
    normal_count = column_checks = tight = line = 0
    unit_indices = set()
    for labels in ((u,u,u), (u,u,v), (v,u,v)):
        first, second, third = tuple(zip(*labels))
        digits = list(product(range(n), repeat=3))
        entries = [tuple((a+tails[j]) % h for j, a in zip(row, third)) for row in digits]
        xs, ws, hits = [], [], []
        by_normal, bound = Counter(), Counter()
        for x in product(range(-b-1, b+2), repeat=3):
            if gcd(*x) != 1:
                continue
            normal_count += 1
            i = next(i for i in range(3) if x[i] % b)
            unit_indices.add(i)
            # Include zero coordinates for the sharp case (1,-1,0).
            # The geometric score below uses only nonzero coordinates.
            sharp = not all(x)
            pairs = sum((x[i]+x[j]) % q == x[t] % q == 0
                        for i,j,t in permutations(range(3)))
            assert pairs in (0,2)
            norm2 = sum(v*v for v in x)
            numerator = 1 + pairs*q*q
            if not sharp:
                bound[norm2] += numerator
                line += bool(pairs)
            if any(sum(a*c for a,c in zip(x, row)) % h for row in (first,second)):
                continue
            a, c, d = x
            found = [idx for idx,(s,t,f) in enumerate(entries) if (a*s+c*t+d*f)%h == 0]
            kept = {digits[idx][:i] + digits[idx][i+1:] for idx in found}
            # Every triple of prefixes has M^3 extensions. Once the other
            # two complete columns and one last digit are kept we lose none.
            assert len(kept)==len(found) <= n**2
            assert len(found)*M**3 <= M**(2*k+1)
            tight += len(found)==n**2
            column_checks += len(entries)
            if sharp:
                continue
            xs.append(x)
            ws.append((norm2,numerator))
            hits.append(len(found))
            by_normal[norm2] += numerator*len(found)
        # Re-evaluate directly with the columns as the outer loop.
        by_digits = Counter()
        for s,t,f in entries:
            for (a,c,d),(norm2,numerator) in zip(xs,ws):
                if (a*s+c*t+d*f)%h == 0:
                    by_digits[norm2] += numerator
        assert by_normal == by_digits
        assert sum(hits)>0 and sum(by_normal.values())>0
        assert all(by_digits[u]*M**m <= n**3*bound[u] for u in bound)
    assert line and tight and len(unit_indices)==3
    print(f"k={k}, b={b}, M={M}: {normal_count} primitive normal/offset choices, "
          f"{column_checks} effective digit triples, {tight} sharp counts. Both orders agree.")


def large(r,b):
    # The two b values are also Lucas-certified in the kernel test.
    k = 68
    m = k-1
    M = 4800*k**2*r**3
    assert r*M < 600*k**2*r**2*M < b <= 1200*k**2*r**2*M
    rng = Random(92317+r)
    base, mod = r*b, b**m
    h = r*base**m
    # At label 1 every word and scale equals 1. For beta^3+beta^2+1=0,
    # beta^(-1)=-beta^2-beta and beta^(-2)=-1-beta. The trace multipliers
    # in the last row run from Tr(beta^(-2)) to Tr(beta^2).
    coeffs = [0]*k
    for block,weight in [(0,-1),(1,-1),(2,-3),(8,1),(10,-1),(11,-1)]:
        for i, trace in enumerate((-2,0,3,-1,1)):
            coeffs[5*block+4-i] = weight*trace
    offset = evaluate([d % r or r for d in coeffs], base)
    count = 0
    for a,c in ((1,1), (2,3), (b,1), (b+1,-1), (-5,17)):
        x = (a,c,-a-c)
        assert gcd(*x)==1 and sum(x)==0
        for perm in permutations(range(3)):
            y = tuple(x[i] for i in perm)
            for _ in range(4):
                center = [rng.randrange(M//4, M//2) for _ in range(m)]
                limit = M//(8*max(abs(a),abs(c)))
                delta = [rng.randint(-limit,limit) for _ in range(m)]
                u = [[z+t*d for z,d in zip(center,delta)]+[rng.randrange(M)]
                     for t in (c,-a,0)]
                u = [u[i] for i in perm]
                assert all(0<=d<M for v in u for d in v)
                rows = [(offset+r*evaluate(v,base)) % h for v in u]
                assert sum(j*v for j,v in zip(y,rows)) % h == 0
                for i in range(3):
                    if y[i]%b==0:
                        continue
                    target = -sum(y[j]*rows[j] for j in range(3) if j!=i)
                    target = target*pow(y[i],-1,mod) % mod
                    assert (rows[i]-target)%mod==0
                    F = (target-offset)*pow(r,-1,mod)%mod
                    assert list(recover(F,r,b,m)) == u[i][:m]
                    # Any one changed effective digit violates this relation.
                    assert all((y[i]*r*base**j)%mod for j in range(m))
                    assert y[i]*r*base**m % h == 0
                    count += 1
    print(f"r={r}, k={k}: {count} exact recoveries from {m} digits under the kernel constraint.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    toy(2,7,3,3)
    toy(3,7,2,4)
    large(5,235538100000000001)
    large(7,1290024108576000001)

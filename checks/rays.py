"""Finite regression tests. Run at the repository root with Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path
import re

def check_rays():
    # A translated graph of an anisotropic quadratic form over F_q.
    total = exceptional = tight = examples = 0
    for q in (3, 5, 7):
        a = min(set(range(1, q)) - {n*n % q for n in range(q)})
        V = {(x, y, (x*x - a*y*y + 1) % q) for x, y in product(range(q), repeat=2)}
        assert (0, 0, 0) not in V
        for u, v in combinations(V, 2):
            for t in range(2, q):
                assert tuple((x + t*(y-x)) % q for x, y in zip(u, v)) not in V
        for h, L in product((2, 3, 4), (1, 2, 3)):
            if gcd(h, q) != 1:
                continue
            examples += 1
            N = h*q*L
            layers = defaultdict(Counter)
            for x, y, z in product(range(N), range(N), range(N, 2*N)):
                w = x % q, y % q, z % q
                if w not in V:
                    continue
                exceptional += (z % q == 0)
                g = gcd(x, y, z)
                key = (x % h, y % h, z % h), (x//g, y//g, z//g)
                layers[key][w] += 1
            counts = Counter()
            pair_sum = Counter()
            for (main, ray), kinds in layers.items():
                assert len(kinds) <= 2 and max(kinds.values()) <= L
                count = sum(kinds.values())
                assert count <= 2*L
                tight += (count == 2*L)
                counts[main] += count
                pair_sum[main] += count**2
            assert len(counts) == h**3
            for key, weight in counts.items():
                assert weight == len(V)*L**3
                assert Fraction(pair_sum[key], weight**2) <= Fraction(2, len(V)*L**2)
            total += len(layers)
    assert exceptional > 0 and tight > 0
    print(f"{examples} boxes, {total} nonempty fibres, {tight} sharp cases, "
          f"{exceptional} columns of height zero modulo q.")

def check_exponent():
    s = Path("Submission.lean").read_text(encoding="utf-8")
    n, d = map(int, re.search(r"\.Bound \(\((\d+) : ℚ\) / (\d+)\)",s).groups())
    eta = Fraction(n, d)
    assert gcd(n, d) == 1
    k = int(re.search(r"def giraudinRowWidth .*?4800 \* (\d+)\^2",
                Path("Submission/GiraudinPrimeParameters.lean").read_text(encoding="utf-8")).group(1))
    u = k-1
    # K68-Tuned (delta = 2/u): M ~ r^(3-2/u), B ~ r^(6-2/u)
    hdeg = 6*u-1
    tdeg = 6*u-2
    mdeg = 3*u-2
    qdeg = 2*hdeg - mdeg - 3
    ndeg = hdeg+qdeg
    twoalpha = 3*ndeg-tdeg
    assert twoalpha == 39*u-10
    assert f"η < 4 / {twoalpha+2}" in Path("Submission/GiraudinFamily.lean").read_text(encoding="utf-8")
    gamma = twoalpha*eta/(4-2*eta)
    assert 0 < gamma < 1 and eta == 2*gamma/(gamma+Fraction(twoalpha, 2))
    assert Fraction(4611686018427387904,714254471769520018650107) < Fraction(4,619517) < Fraction(4,39*u+2) < eta < Fraction(4,twoalpha+2)
    assert Fraction(4,30+120*u+2) < Fraction(4,21+120*u+2) < eta
    assert Fraction(4,9+48*u+2)<eta
    assert Fraction(twoalpha, 2) - 2*qdeg - mdeg <= -1
    assert 2*hdeg == qdeg + mdeg + 3
    slab = Path("Submission/GiraudinSlabBounds.lean").read_text(encoding="utf-8")
    assert f"(4 * giraudinPrimeConstant)^{2*u} * r^{qdeg}" in slab
    assert 'def liftMultiplicity (_r _b _q : ℕ) : ℕ := 1' in Path('Submission/GiraudinScales.lean').read_text(encoding='utf-8')
    assert f'γ + {twoalpha} / 2' in Path('Submission/Interpolation.lean').read_text(encoding='utf-8')
    assert 2*gamma - 2 < 0 and gamma-1 < 0
    # The two endpoints and an interior value of each interval. None
    # of these polynomial and floor comparisons needs primality.
    C=600*4800*k**4
    cases=0
    for r,j in product((5, 7, 11, 17, 61), sorted({2, 3, 5, 23, u})):
        lo=C*r**5
        M=4800*k*k*r**3
        Q=C**(2*j) * r**(9*j-1)
        for b in (lo+1, 3*lo//2, 2*lo):
            B=r*b
            h=r*B**j
            t=B**j // 2
            assert h<=Q<=h*h<=Q*(4*r**3)**j*r**3<=Q*M**j*r**3
            for q in (Q+1, 3*Q//2, 2*Q):
                N=h*q
                V=r**3*B**(2*j)*q**3
                assert V*t<=N**3<=3*V*t
                assert C**(8*j)*r**(39*j)*t<=N**3<=24*(2*C)**(8*j)*r**(39*j)*t
                # Equality and upper bound in the squared pair-rate argument.
                P=M**j
                pair=Fraction(N**3,t*q**4*P**2)
                assert pair==Fraction(h,t)*Fraction(h**2,q*P)/P
                assert pair<=Fraction(3*r**4,P)<=Fraction(3,r**2)
                cases+=1
    print(f"Checked {cases} parameter choices including the complete prefix.")
    print(f"k={k}, N degree {ndeg}, doubled base exponent {twoalpha}, "
          f"eta={eta}, gamma={gamma}, limiting value {Fraction(4,twoalpha+2)}.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check_exponent()
    check_rays()

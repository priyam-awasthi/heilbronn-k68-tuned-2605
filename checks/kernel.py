"""Finite audit of the two-row kernel argument for the normalized 68-position table.

Run from the root of the repository with Python 3.10+ and no extra packages.
The real-modulus tests certify the solution classes by exact integer gcds.
Smaller examples also enumerate the actual solutions independently.
With one different label, test the divisibility of its fixed coordinate.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run without -O so assertions are active.")

K = 68
SOURCE = Path("Submission")
ROWS = (SOURCE / "GiraudinRows.lean").read_text(encoding="utf-8")


def read_table(row):
    """Read the actual unscaled column terms, including signs, from Lean."""
    def body(key):
        pattern = rf"def {key}{row}\b.*?:=\s*!\[(.*?)\]"
        return re.search(pattern, ROWS, re.S).group(1)

    words = [tuple(map(int, x)) for x in
             re.findall(r"\((\d),\s*(\d),\s*(\d)\)", body("word"))]
    offsets = list(map(int, body("off").split(",")))
    weights = list(map(int, body("wt").split(",")))
    assert len(words) == len(offsets) == len(weights)
    assert len(set(offsets)) == len(offsets)
    pos = rf"def pos{row} .*?:= 5 \* off{row} z\.1 \+ z\.2\.val"
    # A has a two-degree shift after multiplication by the square of
    # the basis generator. B uses the unshifted power-basis coordinates.
    if row == "B":
        assert re.search(pos, ROWS)
    else:
        assert re.search(pos + r" - 2", ROWS)
        assert "shiftedBase p x (wordA z.1) z.2" in ROWS
    return list(zip(words, offsets, weights))


def verify_model():
    assert "else (Algebra.norm (ZMod p) x ^ 2)⁻¹" in ROWS
    assert "Polynomial.C (sourceScale p (x j)) *" in ROWS
    assert "source_first_fixed" in ROWS and "source_second_separates" in ROWS
    bounds = (SOURCE / "GiraudinPrimeParameters.lean").read_text(encoding="utf-8")
    main = (SOURCE / "GiraudinBadLifts.lean").read_text(encoding="utf-8")
    assert "4800 * 68^2 * r^3" in bounds
    assert "600 * 68^2 * r^2 * giraudinRowWidth r" in bounds
    assert "r * (r * B₂)^67" in main


def prime_for(r):
    # A Lucas certificate for each prime b. All prime factors of b-1 are small.
    b, witness = {5: (235538100000000001, 22), 7: (1290024108576000001, 17)}[r]
    width = 4800 * K**2 * r**3
    lo = 600 * K**2 * r**2 * width
    assert r * width < lo < b <= 2 * lo
    remaining = b - 1
    assert pow(witness, b - 1, b) == 1
    for p in range(2, 110):
        if remaining % p:
            continue
        assert all(p % j for j in range(2, p))
        assert gcd(pow(witness, (b - 1) // p, b) - 1, b) == 1
        while remaining % p == 0:
            remaining //= p
    assert remaining == 1
    return b


def evaluate(digits, base):
    value = 0
    for digit in reversed(digits):
        value = base * value + digit
    return value


def normalized_columns(r, base):
    """Power basis of GF(r)[T] / (T^3 + T^2 + 1)."""
    assert all((t**3 + t*t + 1) % r for t in range(r))
    tables = [read_table(row) for row in "AB"]
    assert tables[0][0] == ((2, 2, 2), 0, 1)
    assert tables[1][0] == ((2, 2, 1), 0, 1)

    def mul(x, y):
        v = [0] * 5
        for i, u in enumerate(x):
            for j, t in enumerate(y):
                v[i + j] += u * t
        for k in (4, 3):
            v[k-1] -= v[k]
            v[k-3] -= v[k]
        return tuple(a % r for a in v[:3])

    def power(x, exponent):
        result = (1, 0, 0)
        while exponent:
            if exponent & 1:
                result = mul(result, x)
            x = mul(x, x)
            exponent >>= 1
        return result

    labels = set()
    for x in product(range(r), repeat=3):
        if x == (0, 0, 0):
            continue
        frob = (x, power(x, r), power(x, r*r))
        norm, v, w = mul(mul(*frob[:2]), frob[2])
        assert norm != 0 and v == w == 0
        scale = pow(norm**2, -1, r)
        inv = power(frob[2], r**3 - 2)
        assert mul(inv, frob[2]) == (1, 0, 0)
        assert inv not in labels
        labels.add(inv)

        def digits(table, shift):
            row = [0] * K
            for word, offset, weight in table:
                value = (1, 0, 0)
                for elt, exp in zip(frob, word):
                    value = mul(value, power(elt, exp))
                if shift:
                    value = mul(value, (0, 0, 1))
                for i, c in enumerate(value):
                    pos = 5*offset + i - shift
                    if pos < 0:
                        assert c == 0
                    else:
                        row[pos] += weight * c * scale
            # The positive representatives of zero are r, as in positiveSourceDigits.
            return tuple(d % r or r for d in row)

        a, e = digits(tables[0], 2), digits(tables[1], 0)
        assert a[:3] == (1, r, r)
        assert e[:3] == tuple(t or r for t in inv)
        assert all(1 <= d <= r for d in a + e)
        yield evaluate(a, base), evaluate(e, base), e[:3]


def real_modulus(r):
    b = prime_for(r)
    base = r * b
    h = r * base**(K - 1)
    columns = list(normalized_columns(r, base))
    n = len(columns)
    assert n == r**3 - 1
    # If all three labels agree, the first row alone is a unit.
    for a, e, _ in columns:
        assert gcd(a, h) == 1
        assert a * (-2*h) % h == e * (-2*h) % h == 0

    by_digit = Counter()
    witnesses = 0
    for (a, e, low), (c, f, other) in combinations(columns, 2):
        j = next(i for i in range(3) if low[i] != other[i])
        by_digit[j] += 2
        # The two equations are a*s+(c-a)*t = e*s+(f-e)*t = 0 mod h.
        # Since a is a unit, every solution has t a multiple of h/g, where
        # g = gcd(h, a*f-c*e). It gives s = 0 exactly when g divides c-a.
        # The reversed pair gives the same g and negates c-a.
        g = gcd(h, a*f - c*e)
        assert g == base**j
        # The generator of the exceptional coordinate is h/g. Since
        # every other solution shifts or scales this generator, one
        # divisibility test per pair certifies all exceptional values.
        assert (h // g) % (r**3) == 0
        assert (c - a) % base**3 == 0 and (c - a) % g == 0
        assert (f - e) % g == 0
        # Verify a lifted generator for both choices of the repeated label.
        for aa, ee, cc, ff, s in ((a, e, c, f, h), (c, f, a, e, -h)):
            t = h // g
            assert (aa*s + (cc-aa)*t) % h == 0
            assert (ee*s + (ff-ee)*t) % h == 0
            # For each possible position of the distinct label, form a
            # primitive normal. Exactly that coordinate is a multiple of r^3.
            for k in range(3):
                w=[1,s-t-1]
                w.insert(k,t)
                assert sum(w)==s and [i for i in range(3) if w[i] % (r**3)==0]==[k]
                assert w[(k+1)%3]+w[(k+2)%3]==s-t
            witnesses += 1
    # For each missing zero label, exactly r^(2-j)*(r-1) pairs per orientation
    # disappear from the count over the complete field.
    expected = [(r**3 - 2) * r**(2-j) * (r-1) for j in range(3)]
    assert [by_digit[j] for j in range(3)] == expected
    assert sum(by_digit.values()) == witnesses == n*(n-1)
    print(f"GF({r**3}): b={b} (Lucas certified), h=r*(r*b)^67 ({h.bit_length()} bits), "
          f"{n} constant-label cases, {witnesses} ordered distinct pairs. "
          f"First difference at digit 0/1/2: {expected}. All kernel classes, including {3*witnesses} exceptional-coordinate witnesses, passed.")


def synthetic():
    # r=2, b=3. Shorter moduli make literal enumeration possible. Each label
    # has three independent second-row digits, including all repeated labels.
    labels = list(product((1, 2), repeat=3))
    rows = [(evaluate((1, 2, 2, *x), 6), evaluate(x, 6)) for x in labels]
    for depth in (2, 6):
        h = 2 * 6**depth
        checked = hits = lifted = nonzero_tail = exceptional = 0
        for (a, e), (c, f) in product(rows, repeat=2):
            assert gcd(a, h) == 1
            da, de = c-a, f-e
            nonzero_tail += da % h != 0
            if depth == 2:
                candidates = product(range(h), repeat=2)
            else:
                # The unit coefficient uniquely fixes one s for each t.
                slope = -da*pow(a, -1, h) % h
                candidates = ((slope*t % h, t) for t in range(h))
            found = 0
            for s, t in candidates:
                checked += 1
                if (a*s+da*t) % h or (e*s+de*t) % h:
                    continue
                assert s == 0
                if depth >= 5 and de:
                    assert t % (2**3)==0
                    exceptional += 1
                found += 1
                for shift in (-2, 1):
                    S, T = s+shift*h, t-shift*h
                    assert S != 0 and S % h == 0
                    if depth >= 5 and de:
                        assert T % (2**3)==0
                    assert (a*S+da*T) % h == (e*S+de*T) % h == 0
                    lifted += 1
            assert found == gcd(h, a*f-c*e)
            hits += found
        if depth >= 5:
            assert exceptional == 8*(4+2*6+6**2)
            print(f"All {exceptional} exceptional residue classes satisfy cube divisibility.")
        assert nonzero_tail == (0 if depth == 2 else 56)
        print(f"Synthetic h={h}: 64 row pairs including 8 repeats, {checked} candidate "
              f"residue pairs tested, all {hits} solutions and {lifted} nonzero lifts passed.")


if __name__ == "__main__":
    verify_model()
    synthetic()
    for prime in (5, 7):
        real_modulus(prime)

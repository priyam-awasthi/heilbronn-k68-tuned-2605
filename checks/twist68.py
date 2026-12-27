"""Exact test of the 68-position determinant over a generic cubic algebra.

Run python3 checks/twist68.py at the root of the repository. No libraries
are needed. The coefficient arithmetic uses the Laurent ring
Z[a,b,c,1/a] and the relation t^3 = a + b*t + c*t^2. The trace is the
matrix trace of multiplication. Label monomials are viewed as independent
vectors with three coordinates during the first comparison. Only the
final signed expansion uses their Frobenius rotations.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import re


if not __debug__:
    raise SystemExit("Run without -O so the exact checks remain active.")


ONE = {(0, 0, 0): 1}


def add(*args):
    out = Counter()
    for f in args:
        out.update(f)
    return {k: v for k, v in out.items() if v}


def shift(f, w, a=0, b=0, c=0):
    return {(i+a, j+b, k+c): w*v for (i, j, k), v in f.items() if w*v}


def mul(f, g):
    return add(*(shift(f, w, a, b, c) for (a, b, c), w in g.items()))


@lru_cache(None)
def coord(n, i):
    """Coefficient of t^i in t^n, for 0 <= i <= 2."""
    if 0 <= n < 3:
        return ONE if i == n else {}
    if n >= 3:
        return add(shift(coord(n-3, i), 1, a=1),
                   shift(coord(n-2, i), 1, b=1),
                   shift(coord(n-1, i), 1, c=1))
    return shift(add(coord(n+3, i),
                     shift(coord(n+1, i), -1, b=1),
                     shift(coord(n+2, i), -1, c=1)), 1, a=-1)


@lru_cache(None)
def trace(n):
    return add(*(coord(n+i, i) for i in range(3)))


def sign(perm):
    return (-1)**sum(x > y for x, y in combinations(perm, 2))


def source_data():
    rows = Path("Submission/GiraudinRows.lean").read_text(encoding="utf-8")
    contraction = Path("Submission/OrbitContraction.lean").read_text(encoding="utf-8")
    assert "def posA (z : IA) := 5 * offA z.1 + z.2.val - 2" in rows
    assert "def posB (z : IB) := 5 * offB z.1 + z.2.val" in rows
    assert "def posC (z : IC) := 5 * offC z.1 + (4 - z.2.val)" in rows
    assert "galoisField3Basis p (2 : Fin 3)" in contraction
    assert "mono p x a * twist p" in contraction
    assert "mono p x (wordC z.1) * (twist p)⁻¹" in rows
    assert "posA a + posB b + posC c = 67" in rows

    def vector(key):
        return re.search(r'def ' + key + r'\b.*?:=\s*!\[(.*?)\]', rows, re.S)[1]

    def blocks(row):
        groups = re.findall(r'\((\d),\s*(\d),\s*(\d)\)', vector('word' + row))
        words = [''.join(q) for q in groups]
        offsets = list(map(int, vector("off" + row).split(",")))
        weights = list(map(int, vector("wt" + row).split(",")))
        return list(zip(offsets, words, weights, strict=True))
    data = [blocks(r) for r in "ABC"]
    assert data[0][0] == (0, "222", 1) and data[1][0] == (0, "221", 1)
    raw = Path("Submission/TraceExpansion.lean").read_text(encoding="utf-8")
    text = raw.split('def edges : List Edge :=')[1].split(']')[0]
    table = []
    for edge in re.findall(r'⟨([^⟩]+)⟩', text):
        digits = re.findall(r'-?\d+', edge)
        assert len(digits) == 10
        a, b, c = (''.join(digits[i:i+3]) for i in (0, 3, 6))
        table.append((a, b, c, int(digits[-1])))
    assert len(table) == 14
    return data, table


def determinant_terms(target, words, powers, f):
    for order in permutations(range(3)):
        key = tuple((words[i], powers[i]) for i in order)
        target[key] = add(target.get(key, {}), shift(f, sign(order)))


def compare():
    for n in range(-2, 7):
        a, b, c = (coord(n, i) for i in range(3))
        assert coord(n+1, 0) == shift(c, 1, a=1)
        assert coord(n+1, 1) == add(a, shift(c, 1, b=1))
        assert coord(n+1, 2) == add(b, shift(c, 1, c=1))
    data, table = source_data()
    actual, expected = {}, {}
    total = discarded = 0
    for (a, u, g), (b, v, h), (c, w, l) in product(*data):
        for i, j, s in product(range(3), range(3), range(5)):
            total += 1
            da, db, dc = max(5*a+i-2, 0), 5*b+j, 5*c+4-s
            assert 0 <= da < 68 and 0 <= db < 68 and 0 <= dc < 68
            if 5*a+i < 2:
                # The word 222 gives the squared norm, a base-field scalar.
                assert u == '222' and not coord(2, i)
                discarded += 1
                continue
            assert (da+db+dc == 67) == (a+b+c == 13 and i+j == s)
            if da+db+dc != 67:
                continue
            for r, t in product(range(3), repeat=2):
                if u == "222" and r != 0:
                    continue
                f = mul(coord(r+2, i), trace(t+s-2))
                determinant_terms(actual, (u, v, w), (r, j, t), shift(f, g*h*l))
    for u, v, w, weight in table:
        for i, j, k in product(range(3), repeat=3):
            if u == '222' and i != 0:
                continue
            determinant_terms(expected, (u, v, w), (i, j, k), shift(trace(i+j+k), 3*weight))
    actual = {k: v for k, v in actual.items() if v}
    expected = {k: v for k, v in expected.items() if v}
    assert actual == expected
    assert total == 14580 and discarded == 1080
    print(f"Checked {total} placements, including {discarded} discarded zero terms.")
    print(f"All {len(actual)} nonzero generic coordinate coefficients match.")

    signed = Counter()
    for a, b, c, w in table:
        for perm in permutations(range(3)):
            mat = tuple(tuple((a, b, c)[j][i] for j in perm) for i in range(3))
            for _ in range(3):
                signed[mat] += sign(perm)*3*w
                mat = mat[1:]+mat[:1]
    direct = {t: 9*sign(t[0])*sign(t[1])*sign(t[2])
              for t in product(tuple(permutations("012")), repeat=3)}
    assert len(direct) == 216 and dict(signed) == direct
    print("All 216 signed coefficients match nine times the Vandermonde norm.")


if __name__ == "__main__":
    compare()

#!/usr/bin/env python3
"""Independent exact-rational and finite-field checker for K68-Tuned (delta = 2/67).

Run from the repository root with Python 3.10+ and assertions enabled (no -O).
Covers:
  1. Exact integer root ceiling s(r) = min { s : r^132 <= s^67 } bounds.
  2. Window, base-prime ratio b/M^2 <= 1/6, growth ratio theta^67 <= r^2/4^67,
     and 68-term sum <= 68 + r^2/4^63 across small and extreme primes (up to 10^500).
  3. Auxiliary prime scale Q = (4*C)^134 * r^600 bounds: h < Q <= h^2,
     h^2 <= Q * M^67 * r^3, and N^3 / tau exponent 2603.
  4. Uniform 33/r^3 stratified divisor-moment bound and positive Taylor identity
     for all r >= 5.
  5. Exhaustive pairwise 2x2 minor r-adic valuation check (v_p in {0, 1, 2}) for
     all nonzero label pairs in F_{p^3} at p = 5, 7 (131,874 ordered pairs).
  6. Target rational ordering and 300-digit verifier limit.
  7. Five explicit negative controls (wrong delta, wrong s, wrong Q, bad target,
     and wrong minor-depth claim).
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd

K = 68
M_EXP = K - 1  # 67
C0 = 600 * K * K
C1 = 4800 * K * K
C = C0 * C1


def s_ceil(r: int) -> int:
    target = r ** 132
    lo, hi = 0, r * r + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 67 >= target:
            hi = mid
        else:
            lo = mid + 1
    assert lo ** 67 >= target and (lo == 0 or (lo - 1) ** 67 < target)
    return lo


def check_scales_for_r(r: int) -> float:
    assert r >= 5
    s = s_ceil(r)
    assert 1 <= s <= r * r
    assert r ** 132 <= s ** 67 <= (2 ** 67) * (r ** 132)
    assert r <= 2 * s
    assert 3 * r <= 2 * s

    M = C1 * r * s
    assert M % r == 0
    assert M <= C1 * (r ** 3)
    assert r ** 199 <= M ** 67

    Qb = C0 * (r ** 2) * M
    assert Qb == C * (r ** 3) * s
    b_lo, b_hi = Qb + 1, 2 * Qb

    # Window & base-prime bounds
    assert r * M < b_lo
    assert 100 * (6 * K * K * (r ** 3) * M) <= r * b_lo - 1
    assert 4 * b_hi * s <= r * M * M
    assert 6 * b_hi <= M * M
    assert 2 * b_hi <= M * M

    # Ratios and growth sums
    ratio_b = F(b_hi, M * M)
    theta_hi = F(r * b_hi, M * M)
    assert ratio_b <= F(1, 6)
    assert theta_hi <= F(r * r, 4 * s)
    assert theta_hi ** 67 <= F(r * r, 4 ** 67)
    sum_b = sum(ratio_b ** j for j in range(68))
    sum_theta = sum(theta_hi ** j for j in range(68))
    assert sum_b <= 2
    assert sum_theta <= F(68) + F(r * r, 4 ** 63)

    # Branch 3 (depth <= 2) check
    tail_j = sum(ratio_b ** (j + 1) for j in range(67))
    assert tail_j <= F(1, 3)
    b3 = (2 + r) + (1 + r + r * r) * tail_j
    assert b3 <= 3 * r * r

    # Stratified divisor moment <= 33 / r^3
    n = r ** 3 - 1
    W3 = F(2) + 3 * r * (F(68) + F(r * r, 4 ** 63))
    assert W3 <= 2 + 204 * r + r ** 3
    tot = (n * W3 + 3 * n * (2 * n + 5 * (r ** 3))) / F(n ** 3)
    assert tot <= F(33, r ** 3)

    # Positive Taylor certificate for 33*(r^3-1)^2 - r^3*(6*(r^3-1)+16*r^3+204*r+2)
    t = r - 5
    taylor = (
        36658
        + 99600 * t
        + 71595 * t ** 2
        + 23358 * t ** 3
        + 3921 * t ** 4
        + 330 * t ** 5
        + 11 * t ** 6
    )
    direct = 33 * (n ** 2) - (r ** 3) * (6 * n + 16 * (r ** 3) + 204 * r + 2)
    assert taylor == direct and taylor > 0

    # Auxiliary prime scale Q = (4*C)^134 * r^600
    B_lo, B_hi = r * b_lo, r * b_hi
    assert (C ** 67) * (r ** 400) <= B_lo ** 67
    assert B_hi ** 67 <= ((4 * C) ** 67) * (r ** 400)
    h_lo, h_hi = r * (B_lo ** 67), r * (B_hi ** 67)
    tau_lo, tau_hi = (B_lo ** 67) // 3, (B_hi ** 67) // 2

    Q = ((4 * C) ** 134) * (r ** 600)
    assert 8000 <= Q
    assert h_hi <= Q
    assert Q <= h_lo ** 2
    assert h_hi ** 2 <= Q * (M ** 67) * (r ** 3)

    # Sample volume N^3 / tau exponent = 2603
    q_lo, q_hi = Q + 1, 2 * Q
    N_lo, N_hi = h_lo * q_lo, h_hi * q_hi
    assert N_lo ** 3 >= (C ** 536) * (r ** 2603) * tau_hi
    assert N_hi ** 3 <= 3 * (2 ** 3) * ((4 * C) ** 536) * (r ** 2603) * tau_lo

    # Pair deletion exponent check: r * h^2 / (q * M^134) <= 1 / r
    assert F(h_hi * h_hi * r, q_lo * (M ** 134)) <= F(1, r)

    # Base bounds compatibility (r^4 <= r*b <= 2*C*r^6)
    assert r ** 4 <= B_lo and B_hi <= 2 * C * (r ** 6)
    return float(tot * (r ** 3))


def check_phi_stratification(p: int) -> int:
    c0, c1, c2 = next(
        (d, e, f)
        for f in range(p)
        for d in range(1, p)
        for e in range(p)
        if all((t ** 3 - f * t * t - e * t - d) % p for t in range(p))
    )

    def mul(x, y):
        a, b, c = x
        d, e, f = y
        z0, z1, z2, z3, z4 = a * d, a * e + b * d, a * f + b * e + c * d, b * f + c * e, c * f
        z3 += c2 * z4
        z2 += c1 * z4 + c2 * z3
        z1 += c0 * z4 + c1 * z3
        z0 += c0 * z3
        return z0 % p, z1 % p, z2 % p

    def pow_f(x, n):
        out = (1, 0, 0)
        while n:
            if n & 1:
                out = mul(out, x)
            x = mul(x, x)
            n >>= 1
        return out

    def relabel(x):
        return pow_f(pow_f(x, p * p), p ** 3 - 2)

    def v_p(n):
        if n == 0:
            return 999
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return v

    b = p + 1
    while gcd(b, p) != 1:
        b += 1
    B = p * b

    labels = [x for x in product(range(p), repeat=3) if any(x)]
    phis = {x: relabel(x) for x in labels}
    assert len(set(phis.values())) == len(labels)
    assert max(Counter(v[0] for v in phis.values()).values()) <= p ** 2
    assert max(Counter((v[0], v[1]) for v in phis.values()).values()) <= p

    r0 = {x: (1 + p * B + p * B * B) % (p ** 3) for x in labels}
    r1 = {
        x: ((phis[x][0] or p) + (phis[x][1] or p) * B + (phis[x][2] or p) * B * B) % (p ** 3)
        for x in labels
    }
    pairs = 0
    for x in labels:
        for y in labels:
            if x == y:
                continue
            minor = (r0[x] * r1[y] - r0[y] * r1[x]) % (p ** 3)
            vp = v_p(minor)
            if phis[x][0] != phis[y][0]:
                assert vp == 0
            elif phis[x][1] != phis[y][1]:
                assert vp == 1
            else:
                assert phis[x][2] != phis[y][2]
                assert vp == 2
            pairs += 1
    return pairs


def check_target_rationals() -> None:
    prev = F(4000000000000, 2615000000000001)
    prev_lim = F(4, 2615)
    new_num, new_den = 4000000000000, 2605000000000001
    new = F(new_num, new_den)
    lim = F(4, 2605)
    assert gcd(new_num, new_den) == 1
    assert len(str(new_num)) <= 300 and len(str(new_den)) <= 300
    assert 0 < new <= F(5, 6)
    assert prev < prev_lim < new < lim
    # Check gamma formula
    gamma = F(2603) * new / (4 - 2 * new)
    assert 0 <= gamma < 1
    assert (gamma + F(2603, 2)) * new == 2 * gamma
    # Representative exponent theorem in Interpolation.lean
    g_rep = F(2603, 2605)
    assert 2 * g_rep / (g_rep + F(2603, 2)) == F(4, 2607) > prev_lim


def negative_controls() -> None:
    # 1. delta = 3/67 fails theta^67 <= r^2 / 4^67
    r = 10 ** 20 + 7
    target_bad = r ** 131
    s_bad = 0
    lo, hi = 0, r * r + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 67 >= target_bad:
            hi = mid
        else:
            lo = mid + 1
    s_bad = lo
    theta_bad = F(r * r, 4 * s_bad)
    assert not (theta_bad ** 67 <= F(r * r, 4 ** 67)), "Negative control 1 failed"

    # 2. s = s_ceil(r) - 1 violates r^132 <= s^67
    r2 = 1009
    assert not ((s_ceil(r2) - 1) ** 67 >= r2 ** 132), "Negative control 2 failed"

    # 3. Auxiliary prime scale exponent 599 fails h^2 <= Q * M^67 * r^3 asymptotically
    #    (with b_hi = 2*C0*r^2*M and s >= r^(132/67), h^2/(M^67*r^3) >= (2*C0)^134 * r^600).
    s2 = s_ceil(r2)
    M2 = C1 * r2 * s2
    b_hi2 = 2 * C0 * (r2 ** 2) * M2
    h_hi2 = r2 * ((r2 * b_hi2) ** 67)
    Q_tight_bad = ((2 * C0) ** 134) * (r2 ** 599)
    assert not (h_hi2 ** 2 <= Q_tight_bad * (M2 ** 67) * (r2 ** 3)), "Negative control 3 failed"

    # 4. Endpoint 4/2605 is excluded (gamma = 1)
    lim = F(4, 2605)
    assert not (F(2603) * lim / (4 - 2 * lim) < 1), "Negative control 4 failed"

    # 5. Claiming r^3 | minor when only phi0 matches fails for p=5
    assert check_phi_stratification(5) == 124 * 123
    # Actually confirm there exists a pair with phi0 equal, phi1 unequal, v_p = 1 < 2
    p = 5
    b = 6
    B = p * b
    minor_example = ((1 + p * B + p * B * B) * (2 + 2 * B + 1 * B * B) -
                     (1 + p * B + p * B * B) * (2 + 1 * B + 1 * B * B)) % (p ** 3)
    assert minor_example % (p ** 2) != 0, "Negative control 5 failed"


def main() -> None:
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    for r in [5, 7, 11, 13, 17, 101, 1009, 10 ** 9 + 7, 10 ** 50 + 7, 10 ** 100 + 7, 10 ** 500 + 7]:
        val = check_scales_for_r(r)
        if r in (5, 7, 101, 10 ** 9 + 7, 10 ** 500 + 7):
            print(f"r={r if r < 10**12 else f'~10^{len(str(r))-1}':<11} | tot*r^3={val:.4f} <= 33")
    for p in (5, 7):
        cnt = check_phi_stratification(p)
        print(f"p={p}: {cnt} ordered nonzero pairs verified (exact v_p in {{0,1,2}})")
    check_target_rationals()
    negative_controls()
    print("OK: K68-Tuned exact checks and 5 negative controls passed.")


if __name__ == "__main__":
    main()

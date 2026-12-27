# Heilbronn triangle · K68-Tuned (`η = 4000000000000/2605000000000001`)

**Target**: [`Race.bound`](Submission.lean) proving `BigOSpeedrun.HeilbronnTriangle.Bound ((4000000000000 : ℚ) / 2605000000000001)` for all sufficiently large `n` (open limit `4/2605 ≈ 0.001535508637`).

This improves on the live Lean Verified Rank 1 bound from [bigospeedrun/verifier #387](https://github.com/bigospeedrun/verifier/issues/387) (`pumpkinhe4d/heilbronn-lean` @ `c8efbafe67a9ff426328bac7ea72112a1f3505c4`), which proves `4000000000000/2615000000000001` (open limit `4/2615 ≈ 0.001529636711`). Gain: `+0.3839%` (sample-size exponent denominator reduced from `2615` to `2605`).

> **Verification status**: **NOT YET COMPILED LOCALLY** (`lake`/`lean` are not installed on the preparing host). All exact arithmetic, finite-field pairwise minor valuations (`p = 5, 7`), negative controls, and static Lean hygiene checks pass locally (`checks/check_tuned_k68.py`, `checks/check_static.py`). Full compilation with `leanprover/lean4:v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` plus transitive axiom audit is configured in [`.github/workflows/lean.yml`](.github/workflows/lean.yml) and must pass green in CI before opening a verifier issue.

## What changed over K68 (`c8efbafe67a9ff426328bac7ea72112a1f3505c4`)

K68 sets `M = 4800 * 68^2 * r^3` (`deg_r = 3`), giving `b ≍ r^5`, `B = rb ≍ r^6`, `h = r B^67 ≍ r^403`, `τ ≍ r^402`, `q ≍ r^602`, `N = hq ≍ r^1005`, and `N^3/τ ≍ r^2613`.

This package applies the `δ = 2/67` digit-width tuning (cf. `checks65/tuned_digits.py` in `pumpkinhe4d/heilbronn-lean`) directly to the **verified K68** 68-position encoding—without needing the conditional `Research65` / `SamplingFamily` hypothesis:

1. **Tuned digit width** (`Submission/GiraudinPrimeParameters.lean`): define `giraudinRoot r = min { s : r^132 ≤ s^67 } ≍ r^(132/67)` and set `M = 4800 * 68^2 * r * giraudinRoot r ≍ r^(199/67)`.
   - `r | M`, `r * M < b`, and the composite determinant-window bound `100 * (6 * 68^2 * r^3 * M) ≤ r * b - 1` still hold verbatim.
   - Base-prime ratio `b / M^2 ≤ r / (4 * giraudinRoot r) ≤ 1/6` for all `r ≥ 5`, so `∑_{j<68} (b/M^2)^j ≤ 2`.
   - Growth ratio `θ = r * b / M^2 ≤ r^2 / (4 * giraudinRoot r)` satisfies `θ^67 ≤ r^2 / 4^67`, so `∑_{j<68} θ^j ≤ 68 + r^2 / 4^63`.
2. **Three-coordinate `φ` stratification** (`Submission/GiraudinMomentApplication.lean`): the second row at positions `0, 1, 2` encodes all three coordinates `(φ₀, φ₁, φ₂)` of `galoisField3Relabel r x = (x^(r^2))⁻¹`, while row 0 is congruent to `1` modulo `r` and constant across nonzero labels at positions `< 3`.
   - `φ₀(a) ≠ φ₀(b)` forces `r`-minor depth `0` (moment `≤ 2`, repeated-pair prob `≤ 3/n`).
   - `φ₀(a) = φ₀(b), φ₁(a) ≠ φ₁(b)` forces `r`-minor depth `≤ 1` (moment `≤ 2 + 2r`, fiber size `≤ r^2`).
   - `φ₀(a) = φ₀(b), φ₁(a) = φ₁(b), φ₂(a) ≠ φ₂(b)` forces `r`-minor depth `≤ 2` (moment `≤ 3r^2`, fiber size `≤ r`).
   - `a = b = c` uses the growth-series bound `W₃ = 2 + 3r(68 + r^2/4^63)` (triple prob `= 1/n^2`).
   - Combined via a positive Taylor identity around `r = 5`, the **exact same `33 / r^3` budget** holds for every prime `r ≥ 5`.
3. **Shrunk auxiliary prime & sample-size exponent** (`Submission/GiraudinSlabBounds.lean`, `Submission/GiraudinCardinality.lean`, `Submission/Interpolation.lean`, `Submission/GiraudinFamily.lean`):
   - `B^67 ≍ r^400`, `τ ≍ r^400`, `h = r B^67 ≍ r^401`.
   - `giraudinPrefixScale r = (4 * giraudinPrimeConstant)^134 * r^600` (down from `r^602`), still satisfying `h ≤ Q ≤ h^2` and `h^2 ≤ Q * M^67 * r^3` for all `r ≥ 5`.
   - `N^3 / τ ≍ r^(3*1001 - 400) = r^2603` (down from `r^2613`), giving `giraudinAlpha γ = γ + 2603/2` and every rational `0 ≤ η < 4/2605`.

### Files modified relative to `pumpkinhe4d/heilbronn-lean` @ `c8efbafe`

Only 10 of the 63 `.lean` files are modified (~84% unchanged): `Submission.lean`, `Submission/GiraudinPrimeParameters.lean`, `Submission/GiraudinMomentApplication.lean`, `Submission/GiraudinSlabBounds.lean`, `Submission/GiraudinCardinality.lean`, `Submission/GiraudinScales.lean`, `Submission/Interpolation.lean`, `Submission/GiraudinFamily.lean`, `Submission/GiraudinSampleLaw.lean` (3 `giraudinRowWidth_pos` lines), and `Submission/GiraudinConfiguration.lean` (1 `giraudinRowWidth_pos` line). `Research65/` and `checks65/` are omitted from this submission package.

> **Derivation disclosure**: Because ~84% of `.lean` source files are identical to `pumpkinhe4d/heilbronn-lean`, Big O Speedrun's automated derivation report will flag high overlap against issue #387. This package explicitly credits upstream authors and notes that the contribution is the `δ = 2/67` digit tuning and three-coordinate `φ` stratification applied to K68.

## Verification commands

```sh
python3 -B checks/check_static.py
python3 -B checks/check_tuned_k68.py
lake exe cache get
lake build Submission
```

`Submission/HeilbronnStatement.lean` is byte-identical to `bigospeedrun/verifier`'s `challenges/heilbronn-triangle/VerifierStatement.lean` (SHA-256 `efc9772011b2104ba2cb51bd672e1bb974ab1a29f2384922e1c62f54307e32cb`, Git blob `bff8ba7bc805b881893123eb9b26e348b2bb6ee8`).

## Credits & AI disclosure

- Underlying composite-modulus & Frobenius-digit construction: **David Niedbala Giraudin** ([hexagonmath.org/pdf/2611.00095v1](https://hexagonmath.org/pdf/2611.00095v1)).
- K68 base proof (`c8efbafe67a9ff426328bac7ea72112a1f3505c4`, issue #387): **Alex "pumpkinhe4d" Lipkinz** (with OpenAI Codex).
- Earlier Lean formalizations & improvements: **Max Petersen (@mvp593)**, **pompompur-in** (#350, #374), **André Röhrig**, **Ivan Blinov** (`Blinov-LICENSE`, `Blinov-NOTICE`), and **OpenAI** (`openai/math`, Apache-2.0).
- Verifier target statement adapter: **@joshuacortez** (with Claude, Anthropic).
- K68-Tuned (`δ = 2/67` + three-coordinate `φ` stratification) packaging: prepared with assistance from **Antigravity (Google DeepMind)**.
- Licensed under Apache-2.0 (`LICENSE`, `NOTICE`).

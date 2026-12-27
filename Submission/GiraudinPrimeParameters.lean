/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified by Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Specialize the construction and its dependent bounds to k = 68. -/
/- Modified 2026 (K68-Tuned): shrink row-three digit width to M ≍ r^(199/67)
   (δ = 2/67) using three-coordinate φ stratification. -/
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.CompositeWindow
import Submission.GiraudinLift

namespace Heilbronn.Giraudin

/-- Existence of a natural `67`-th root ceiling of `r ^ 132`. -/
theorem exists_giraudin_root (r : ℕ) : ∃ s : ℕ, r^132 ≤ s^67 := by
  refine ⟨r^2, ?_⟩
  by_cases hr : r = 0
  · subst hr; simp
  · calc
      r^132 ≤ r^134 := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr) (by decide)
      _ = (r^2)^67 := by ring

/-- Smallest natural `s` with `r^132 ≤ s^67`, so `s ≍ r^(132/67)`. -/
noncomputable def giraudinRoot (r : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_giraudin_root r)

theorem giraudinRoot_pow_ge (r : ℕ) : r^132 ≤ giraudinRoot r ^ 67 := by
  classical
  exact Nat.find_spec (exists_giraudin_root r)

theorem giraudinRoot_pos {r : ℕ} (hr : 0 < r) : 0 < giraudinRoot r := by
  by_contra h
  have hz : giraudinRoot r = 0 := by omega
  have hge := giraudinRoot_pow_ge r
  rw [hz] at hge
  have : 0 < r^132 := pow_pos hr 132
  norm_num at hge
  omega

theorem giraudinRoot_le_sq (r : ℕ) : giraudinRoot r ≤ r^2 := by
  classical
  apply Nat.find_min'
  by_cases hr : r = 0
  · subst hr; simp
  · calc
      r^132 ≤ r^134 := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr) (by decide)
      _ = (r^2)^67 := by ring

theorem giraudinRoot_pow_le {r : ℕ} (hr : 1 ≤ r) :
    giraudinRoot r ^ 67 ≤ 2^67 * r^132 := by
  classical
  by_cases h1 : giraudinRoot r ≤ 1
  · calc
      giraudinRoot r ^ 67 ≤ 1^67 := Nat.pow_le_pow_left h1 67
      _ = 1 := by norm_num
      _ ≤ 2^67 * r^132 := Nat.mul_pos (by positivity) (pow_pos (by omega) 132)
  · have hlt : giraudinRoot r - 1 < giraudinRoot r := by omega
    have hpred : (giraudinRoot r - 1)^67 < r^132 := by
      have hn : ¬ r^132 ≤ (giraudinRoot r - 1)^67 :=
        Nat.find_min (exists_giraudin_root r) hlt
      omega
    have htwo : giraudinRoot r ≤ 2 * (giraudinRoot r - 1) := by omega
    calc
      giraudinRoot r ^ 67 ≤ (2 * (giraudinRoot r - 1))^67 := Nat.pow_le_pow_left htwo 67
      _ = 2^67 * (giraudinRoot r - 1)^67 := by ring
      _ ≤ 2^67 * r^132 := Nat.mul_le_mul_left _ hpred.le

theorem giraudin_le_two_mul_root {r : ℕ} (hr : 1 ≤ r) : r ≤ 2 * giraudinRoot r := by
  have h1 : r^67 ≤ (2 * giraudinRoot r)^67 := calc
    r^67 ≤ r^132 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ giraudinRoot r ^ 67 := giraudinRoot_pow_ge r
    _ ≤ 2^67 * giraudinRoot r ^ 67 := Nat.le_mul_of_pos_left _ (by positivity)
    _ = (2 * giraudinRoot r)^67 := by ring
  by_contra h
  have hlt : 2 * giraudinRoot r < r := by omega
  have hpow : (2 * giraudinRoot r)^67 < r^67 := Nat.pow_lt_pow_left hlt (by decide)
  exact (not_lt_of_ge h1) hpow

/-- Tuned row-three digit range at `k = 68`: `M = 4800 * 68^2 * r * giraudinRoot r ≍ r^(199/67)`. -/
noncomputable def giraudinRowWidth (r : ℕ) : ℕ := 4800 * 68^2 * r * giraudinRoot r

theorem giraudinRowWidth_pos {r : ℕ} (hr : 0 < r) : 0 < giraudinRowWidth r := by
  unfold giraudinRowWidth
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) hr) (giraudinRoot_pos hr)

theorem giraudinRowWidth_le_cubic (r : ℕ) : giraudinRowWidth r ≤ 4800 * 68^2 * r^3 := by
  unfold giraudinRowWidth
  calc
    4800 * 68^2 * r * giraudinRoot r ≤ 4800 * 68^2 * r * r^2 :=
      Nat.mul_le_mul_left _ (giraudinRoot_le_sq r)
    _ = 4800 * 68^2 * r^3 := by ring

theorem giraudinRowWidth_pow67_ge (r : ℕ) : r^199 ≤ giraudinRowWidth r ^ 67 := by
  unfold giraudinRowWidth
  calc
    r^199 = r^67 * r^132 := by ring
    _ ≤ r^67 * giraudinRoot r ^ 67 := Nat.mul_le_mul_left _ (giraudinRoot_pow_ge r)
    _ = (r * giraudinRoot r)^67 := by ring
    _ ≤ (4800 * 68^2 * (r * giraudinRoot r))^67 :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by norm_num)) 67
    _ = (4800 * 68^2 * r * giraudinRoot r)^67 := by ring

/-- The source's prime-search threshold `Q = 600 k² r² M`. -/
noncomputable def giraudinPrimeSearchBound (r : ℕ) : ℕ :=
  600 * 68^2 * r^2 * giraudinRowWidth r

/-- The fixed coefficient in Giraudin's main-prime search interval. -/
def giraudinPrimeConstant : ℕ := 600 * 68^2 * 4800 * 68^2

/-- The main-prime search bound equals `giraudinPrimeConstant * r^3 * giraudinRoot r`. -/
theorem giraudinPrimeSearchBound_eq (r : ℕ) :
    giraudinPrimeSearchBound r = giraudinPrimeConstant * r^3 * giraudinRoot r := by
  unfold giraudinPrimeSearchBound giraudinRowWidth giraudinPrimeConstant
  ring

/-- The chosen main auxiliary prime lies in the tuned `r^3 * giraudinRoot r` interval. -/
theorem auxiliary_prime_rpow5_bounds {r b : ℕ}
    (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r) :
    giraudinPrimeConstant * r^3 * giraudinRoot r < b ∧
      b ≤ 2 * giraudinPrimeConstant * r^3 * giraudinRoot r := by
  rw [giraudinPrimeSearchBound_eq r] at hlo hhi
  exact ⟨hlo, by simpa [Nat.mul_assoc] using hhi⟩

/-- Bertrand's postulate supplies the auxiliary prime used in Giraudin's
composite modulus. The additional inequality `r M < B₂` is the source's
`L₃ < B₂` requirement. -/
theorem exists_giraudin_auxiliary_prime (r : ℕ) (hr : 0 < r) :
    ∃ q, Nat.Prime q ∧ giraudinPrimeSearchBound r < q ∧
      q ≤ 2 * giraudinPrimeSearchBound r ∧
      r * giraudinRowWidth r < q := by
  have hM : 0 < giraudinRowWidth r := giraudinRowWidth_pos hr
  have hQ : 0 < giraudinPrimeSearchBound r := by
    unfold giraudinPrimeSearchBound
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hr 2)) hM
  obtain ⟨q, hq, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (giraudinPrimeSearchBound r) hQ.ne'
  refine ⟨q, hq, hlo, hhi, ?_⟩
  have hfactor : 2 ≤ 600 * 68^2 * r := by omega
  have hQfactor : giraudinPrimeSearchBound r =
      (600 * 68^2 * r) * (r * giraudinRowWidth r) := by
    unfold giraudinPrimeSearchBound
    ring
  have hprod : r * giraudinRowWidth r <
      (600 * 68^2 * r) * (r * giraudinRowWidth r) := by
    have hA : 0 < r * giraudinRowWidth r := Nat.mul_pos hr hM
    have hA2 : r * giraudinRowWidth r < 2 * (r * giraudinRowWidth r) := by omega
    exact lt_of_lt_of_le hA2 (Nat.mul_le_mul_right _ hfactor)
  calc
    r * giraudinRowWidth r < giraudinPrimeSearchBound r := by rw [hQfactor]; exact hprod
    _ < q := hlo

/-- The tuned prime interval satisfies the composite determinant-window bound
and the sharp ratio bound `4 * r * q * giraudinRoot r ≤ r^2 * M`. -/
theorem giraudin_parameter_bounds (r q : ℕ) (hr : 0 < r)
    (hlo : giraudinPrimeSearchBound r < q)
    (hhi : q ≤ 2 * giraudinPrimeSearchBound r) :
    100 * (6 * (68 : ℤ)^2 * (r : ℤ)^3 *
      (giraudinRowWidth r : ℤ)) ≤ (r : ℤ) * q - 1 ∧
    4 * (q : ℤ) * (giraudinRoot r : ℤ) ≤ (r : ℤ) * (giraudinRowWidth r : ℤ)^2 := by
  have hQ : 600 * (68 : ℤ)^2 * (r : ℤ)^2 *
      (giraudinRowWidth r : ℤ) < (q : ℤ) := by
    have h := hlo
    simp [giraudinPrimeSearchBound] at h
    exact_mod_cast h
  have hQupper : q ≤ 1200 * 68^2 * r^2 * giraudinRowWidth r := by
    have h := hhi
    simp [giraudinPrimeSearchBound] at h ⊢
    nlinarith [h]
  have hrz : 0 < (r : ℤ) := by exact_mod_cast hr
  have hbase := CompositeWindow.giraudin_base_bound
    (k := 68) (r := (r : ℤ)) (M := (giraudinRowWidth r : ℤ))
    (B₂ := (q : ℤ)) (B := (r : ℤ) * q) hrz hQ rfl
  have hratio_nat : 4 * q * giraudinRoot r ≤ r * giraudinRowWidth r ^ 2 := calc
    4 * q * giraudinRoot r
        ≤ 4 * (1200 * 68^2 * r^2 * giraudinRowWidth r) * giraudinRoot r := by gcongr
    _ = r * (4800 * 68^2 * r * giraudinRoot r) * giraudinRowWidth r := by ring
    _ = r * giraudinRowWidth r ^ 2 := by unfold giraudinRowWidth; ring
  exact ⟨by simpa using hbase, by exact_mod_cast hratio_nat⟩

/-- For the tuned width `M ≍ r^(199/67)`, the base-prime ratio `q / M^2` is
still at most `1/2`, so every finite geometric sum `∑ (q/M^2)^j` is at most `2`. -/
theorem giraudin_b_geometric_sum (r q n : ℕ) (hr : 0 < r)
    (hlo : giraudinPrimeSearchBound r < q)
    (hhi : q ≤ 2 * giraudinPrimeSearchBound r) :
    ∑ j ∈ Finset.range n,
      ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j ≤ 2 := by
  have hparam := (giraudin_parameter_bounds r q hr hlo hhi).2
  have htwo := giraudin_le_two_mul_root (by omega : 1 ≤ r)
  have hreal : 2 * (q : ℝ) ≤ (giraudinRowWidth r : ℝ)^2 := by
    have hnat : 2 * q * giraudinRoot r ≤ giraudinRoot r * giraudinRowWidth r ^ 2 := calc
      2 * q * giraudinRoot r = (2 * (2 * q * giraudinRoot r)) / 2 := by
        rw [Nat.mul_div_right _ (by decide)]
      _ = (4 * q * giraudinRoot r) / 2 := by ring_nf
      _ ≤ (r * giraudinRowWidth r ^ 2) / 2 := Nat.div_le_div_right (by exact_mod_cast hparam)
      _ ≤ (2 * giraudinRoot r * giraudinRowWidth r ^ 2) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ htwo)
      _ = giraudinRoot r * giraudinRowWidth r ^ 2 := by
        rw [show 2 * giraudinRoot r * giraudinRowWidth r ^ 2 =
          2 * (giraudinRoot r * giraudinRowWidth r ^ 2) by ring, Nat.mul_div_right _ (by decide)]
    have hspos : 0 < giraudinRoot r := giraudinRoot_pos hr
    have hnat' : 2 * q ≤ giraudinRowWidth r ^ 2 :=
      Nat.le_of_mul_le_mul_left (by simpa [mul_comm, mul_left_comm, mul_assoc] using hnat) hspos
    exact_mod_cast hnat'
  have hwidth : 0 < giraudinRowWidth r := giraudinRowWidth_pos hr
  have hwidthR : (0 : ℝ) < (giraudinRowWidth r : ℝ) := by exact_mod_cast hwidth
  have hden : 0 < (giraudinRowWidth r : ℝ)^2 := sq_pos_of_pos hwidthR
  have hratio : 0 ≤ (q : ℝ) / (giraudinRowWidth r : ℝ)^2 := by positivity
  have hratio' : (q : ℝ) / (giraudinRowWidth r : ℝ)^2 ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    nlinarith [hreal]
  calc
    ∑ j ∈ Finset.range n,
        ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j ≤
      ∑ j ∈ Finset.range n, (1 / (2 : ℝ))^j := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ hratio hratio' j
    _ ≤ 2 := sum_geometric_two_le n

/-- Under `δ = 2/67`, the growth ratio `r * q / M^2` satisfies
`(r * q / M^2)^67 ≤ r^2 / 4^67`, so its 68-term sum is at most `68 + r^2 / 4^63`. -/
theorem giraudin_theta_growth_sum (r q : ℕ) (hr : 0 < r)
    (hlo : giraudinPrimeSearchBound r < q)
    (hhi : q ≤ 2 * giraudinPrimeSearchBound r) :
    ∑ j ∈ Finset.range 68,
      (((r : ℝ) * q) / (giraudinRowWidth r : ℝ)^2)^j ≤ 68 + (r : ℝ)^2 / 4^63 := by
  have hparam : 4 * (q : ℝ) * (giraudinRoot r : ℝ) ≤ (r : ℝ) * (giraudinRowWidth r : ℝ)^2 := by
    exact_mod_cast (giraudin_parameter_bounds r q hr hlo hhi).2
  have hMpos : (0 : ℝ) < giraudinRowWidth r := by exact_mod_cast giraudinRowWidth_pos hr
  have hspos : (0 : ℝ) < giraudinRoot r := by exact_mod_cast giraudinRoot_pos hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hroot : (r : ℝ)^132 ≤ (giraudinRoot r : ℝ)^67 := by
    exact_mod_cast giraudinRoot_pow_ge r
  let θ : ℝ := ((r : ℝ) * q) / (giraudinRowWidth r : ℝ)^2
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ : θ ≤ (r : ℝ)^2 / (4 * (giraudinRoot r : ℝ)) := by
    dsimp [θ]
    rw [div_le_div_iff₀ (sq_pos_of_pos hMpos) (by positivity)]
    nlinarith [hparam, hrpos]
  have hθpow : θ^67 ≤ (r : ℝ)^2 / 4^67 := by
    calc
      θ^67 ≤ ((r : ℝ)^2 / (4 * (giraudinRoot r : ℝ)))^67 := pow_le_pow_left₀ hθ0 hθ 67
      _ = (r : ℝ)^134 / (4^67 * (giraudinRoot r : ℝ)^67) := by rw [div_pow]; ring
      _ ≤ (r : ℝ)^134 / (4^67 * (r : ℝ)^132) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = (r : ℝ)^2 / 4^67 := by
        rw [show (r : ℝ)^134 = (r : ℝ)^2 * (r : ℝ)^132 by ring]
        field_simp
  have hterm (j : ℕ) (hj : j ∈ Finset.range 68) : θ^j ≤ 1 + (r : ℝ)^2 / 4^67 := by
    have hjle : j ≤ 67 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hle1 : θ ≤ 1
    · calc
        θ^j ≤ 1^j := pow_le_pow_left₀ hθ0 hle1 j
        _ = 1 := one_pow j
        _ ≤ 1 + (r : ℝ)^2 / 4^67 := le_add_of_nonneg_right (by positivity)
    · have hgt1 : 1 ≤ θ := le_of_not_ge hle1
      calc
        θ^j ≤ θ^67 := pow_le_pow_right₀ hgt1 hjle
        _ ≤ (r : ℝ)^2 / 4^67 := hθpow
        _ ≤ 1 + (r : ℝ)^2 / 4^67 := le_add_of_nonneg_left zero_le_one
  calc
    ∑ j ∈ Finset.range 68, θ^j
        ≤ ∑ _j ∈ Finset.range 68, (1 + (r : ℝ)^2 / 4^67) := Finset.sum_le_sum hterm
    _ = 68 + (68 / 4^67 : ℝ) * (r : ℝ)^2 := by simp; ring
    _ ≤ 68 + (1 / 4^63 : ℝ) * (r : ℝ)^2 := by
      have : (68 / 4^67 : ℝ) ≤ 1 / 4^63 := by norm_num
      nlinarith [sq_nonneg (r : ℝ)]
    _ = 68 + (r : ℝ)^2 / 4^63 := by ring

/-- Keep a compatibility alias for callers that only need the `b/M^2` ratio bound. -/
theorem giraudin_theta_geometric_sum (r q n : ℕ) (hr : 0 < r)
    (hlo : giraudinPrimeSearchBound r < q)
    (hhi : q ≤ 2 * giraudinPrimeSearchBound r) :
    ∑ j ∈ Finset.range n,
      ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j ≤ 2 :=
  giraudin_b_geometric_sum r q n hr hlo hhi

/-- Finite powers of the reciprocal of an integer prime at least two have
the geometric-series bound needed for the `r`-adic tail in the divisor moment. -/
theorem giraudin_inverse_prime_geometric_sum (r n : ℕ) (hr : 2 ≤ r) :
    ∑ j ∈ Finset.range n, (1 / (r : ℝ)) ^ j ≤ 2 := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hratio : 0 ≤ (1 / (r : ℝ)) := by positivity
  have hratio' : (1 / (r : ℝ)) ≤ (1 / (2 : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < r) (by positivity : (0 : ℝ) < 2)]
    nlinarith
  calc
    ∑ j ∈ Finset.range n, (1 / (r : ℝ)) ^ j ≤
        ∑ j ∈ Finset.range n, (1 / (2 : ℝ)) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ hratio hratio' j
    _ ≤ 2 := sum_geometric_two_le n

/-- The finite initial sum of powers `r, …, r^(j+1)` is at most twice
its largest term when `r ≥ 2`; this is the first inner-series estimate in the
source's divisor-moment bound. -/
theorem giraudin_prime_initial_sum_le (r j : ℕ) (hr : 2 ≤ r) :
    ∑ i ∈ Finset.range (j + 1), (r : ℝ) ^ (i + 1) ≤
      2 * (r : ℝ) ^ (j + 1) := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  induction j with
  | zero => simp; nlinarith
  | succ j ih =>
      rw [show j.succ + 1 = (j + 1) + 1 by omega, Finset.sum_range_succ]
      have hpow : 2 * (r : ℝ) ^ (j + 1) ≤ (r : ℝ) ^ (j + 2) := by
        calc
          2 * (r : ℝ) ^ (j + 1) ≤ (r : ℝ) * (r : ℝ) ^ (j + 1) := by
            gcongr
          _ = (r : ℝ) ^ (j + 2) := by
            rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
            ring
      have hnonneg : 0 ≤ (r : ℝ) ^ (j + 2) := pow_nonneg (by positivity) _
      nlinarith

/-- The positive-exponent tail of the reciprocal-prime geometric series is
bounded by one, as used after the initial `j+1` levels in the source's double sum. -/
theorem giraudin_inverse_prime_geometric_tail (r n : ℕ) (hr : 2 ≤ r) :
    ∑ j ∈ Finset.range n, (1 / (r : ℝ)) ^ (j + 1) ≤ 1 := by
  have hsum := giraudin_inverse_prime_geometric_sum r n hr
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hratio' : (1 / (r : ℝ)) ≤ (1 / (2 : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < r) (by positivity : (0 : ℝ) < 2)]
    nlinarith
  calc
    ∑ j ∈ Finset.range n, (1 / (r : ℝ)) ^ (j + 1) =
        (1 / (r : ℝ)) * ∑ j ∈ Finset.range n, (1 / (r : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ]
      ring
    _ ≤ (1 / (2 : ℝ)) * 2 :=
      mul_le_mul hratio' hsum (by positivity) (by norm_num)
    _ = 1 := by norm_num

/-- Combining the `r^(j+1)` inner-series factor with the `j`th power of
`q/M²` produces the source's exact geometric ratio `rq/M²`. -/
theorem giraudin_moment_weight_identity (r q M : ℝ) (j : ℕ) :
    (q / M^2) ^ j * r ^ (j + 1) = r * ((r * q / M^2) ^ j) := by
  rw [div_pow, div_pow, mul_pow, pow_succ]
  field_simp
  ring

/-- The two inner ranges in the source's divisor-moment estimate combine
into at most `3 r^(j+1)`: the initial powers contribute at most twice the top
power and the later reciprocal-prime tail contributes at most once. -/
theorem giraudin_moment_inner_sum_le (r j n : ℕ) (hr : 2 ≤ r) :
    (∑ i ∈ Finset.range (j + 1), (r : ℝ) ^ (i + 1)) +
      (∑ s ∈ Finset.range n,
        (r : ℝ) ^ (j + 2 + s) * (1 / (r : ℝ)) ^ (2 * (s + 1))) ≤
      3 * (r : ℝ) ^ (j + 1) := by
  have hfirst := giraudin_prime_initial_sum_le r j hr
  have htail := giraudin_inverse_prime_geometric_tail r n hr
  have hrne : (r : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)
    exact ne_of_gt hpos
  have hsecond :
      (∑ s ∈ Finset.range n,
        (r : ℝ) ^ (j + 2 + s) * (1 / (r : ℝ)) ^ (2 * (s + 1))) =
        (r : ℝ) ^ (j + 1) *
          ∑ s ∈ Finset.range n, ((r : ℝ)⁻¹) ^ (s + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hnum : (r : ℝ) ^ (j + 2 + s) =
        (r : ℝ) ^ (j + 1) * (r : ℝ) ^ (s + 1) := by
      rw [show j + 2 + s = (j + 1) + (s + 1) by omega, pow_add]
    have hden : (1 / (r : ℝ)) ^ (2 * (s + 1)) =
        ((r : ℝ)⁻¹) ^ (s + 1) * ((r : ℝ)⁻¹) ^ (s + 1) := by
      rw [show 2 * (s + 1) = (s + 1) + (s + 1) by omega, pow_add, one_div]
    rw [hnum, hden]
    have hcancel : (r : ℝ) ^ (s + 1) * ((r : ℝ)⁻¹) ^ (s + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hrne, one_pow]
    calc
      ((r : ℝ) ^ (j + 1) * (r : ℝ) ^ (s + 1)) *
          (((r : ℝ)⁻¹) ^ (s + 1) * ((r : ℝ)⁻¹) ^ (s + 1)) =
          (r : ℝ) ^ (j + 1) *
            ((r : ℝ) ^ (s + 1) * ((r : ℝ)⁻¹) ^ (s + 1)) *
            ((r : ℝ)⁻¹) ^ (s + 1) := by ring
      _ = (r : ℝ) ^ (j + 1) * ((r : ℝ)⁻¹) ^ (s + 1) := by
        rw [hcancel]
        ring
  have htail' :
      ∑ s ∈ Finset.range n, ((r : ℝ)⁻¹) ^ (s + 1) ≤ 1 := by
    simpa only [one_div] using htail
  rw [hsecond]
  have hpownonneg : 0 ≤ (r : ℝ) ^ (j + 1) := pow_nonneg (by positivity) _
  nlinarith [mul_le_mul_of_nonneg_left htail' hpownonneg]

/-- The no-`r` part of the source moment estimate is also bounded by two:
its ratio `q/M²` is no larger than the source's `(rq)/M²` ratio. -/
theorem giraudin_moment_initial_series_bound (r q M k : ℕ)
    (hr : 2 ≤ r) (hM : 0 < M)
    (hgeom : ∑ j ∈ Finset.range k,
      (((r : ℝ) * q) / (M : ℝ)^2) ^ j ≤ 2) :
    ∑ j ∈ Finset.range k, ((q : ℝ) / (M : ℝ)^2) ^ j ≤ 2 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hden : 0 < (M : ℝ)^2 := sq_pos_of_pos hMpos
  have hq : 0 ≤ (q : ℝ) := by positivity
  have hratio : 0 ≤ (q : ℝ) / (M : ℝ)^2 := by positivity
  have hratio' : (q : ℝ) / (M : ℝ)^2 ≤
      ((r : ℝ) * q) / (M : ℝ)^2 := by
    rw [div_le_iff₀ hden]
    have hqle : (q : ℝ) ≤ (r : ℝ) * q := by
      nlinarith [mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hrR)]
    field_simp [ne_of_gt hden]
    simpa [mul_comm] using hqle
  calc
    ∑ j ∈ Finset.range k, ((q : ℝ) / (M : ℝ)^2)^j ≤
        ∑ j ∈ Finset.range k, (((r : ℝ) * q) / (M : ℝ)^2)^j := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ hratio hratio' j
    _ ≤ 2 := hgeom

/-- Split the moment's source-depth range into its zero level, the initial
levels `1` through `j+1`, and the remaining levels `j+2+s`. -/
theorem giraudin_moment_range_index_split {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (j k : ℕ) (hjk : j + 2 ≤ k) :
    (∑ i ∈ Finset.range k, f i) =
      f 0 + (∑ i ∈ Finset.range (j + 1), f (i + 1)) +
        ∑ s ∈ Finset.range (k - (j + 2)), f (j + 2 + s) := by
  have hhead : (∑ i ∈ Finset.range (j + 2), f i) =
      f 0 + ∑ i ∈ Finset.range (j + 1), f (i + 1) := by
    rw [show j + 2 = 1 + (j + 1) by omega, Finset.sum_range_add]
    simp only [Finset.sum_range_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    omega
  calc
    (∑ i ∈ Finset.range k, f i) =
        ∑ i ∈ Finset.range ((j + 2) + (k - (j + 2))), f i := by
      exact congrArg (fun n => ∑ i ∈ Finset.range n, f i)
        (Nat.add_sub_of_le hjk).symm
    _ = (∑ i ∈ Finset.range (j + 2), f i) +
        ∑ s ∈ Finset.range (k - (j + 2)), f (j + 2 + s) := by
      rw [Finset.sum_range_add]
    _ = _ := by rw [hhead]

/-- The mixed tail at depth `j + 2 + s` has exactly the reciprocal-prime
exponent used by the source's finite arithmetic tail. This records the index
shift explicitly when transferring the actual joint-tail estimate to the
arithmetic divisor-moment sum. -/
theorem giraudin_mixed_tail_weight_index_identity (r q M j s : ℕ) :
    ((q : ℝ) / (M : ℝ)^2)^j * (r : ℝ)^(j + 2 + s) *
        (1 / (r : ℝ))^(2 * ((j + 2 + s) - j - 1)) =
      ((q : ℝ) / (M : ℝ)^2)^j *
        ((r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
  have hindex : (j + 2 + s) - j - 1 = s + 1 := by omega
  rw [hindex]
  ring

/-- For one auxiliary depth, the actual mixed-tail weights over all 69
source levels are bounded by the initial and reciprocal-prime sums in the
source's divisor-moment estimate. -/
theorem giraudin_actual_tail_inner_sum_bound (r q M j : ℕ) (hj : j < 68)
    (hr : 0 < r) :
    (∑ i ∈ Finset.range 69,
      (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j *
        (1 / (r : ℝ))^(2 * (i - j - 1))) ≤
      ((q : ℝ) / (M : ℝ)^2)^j *
        (1 + (∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
          ∑ s ∈ Finset.range 68,
            (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
  let a : ℝ := ((q : ℝ) / (M : ℝ)^2)^j
  let f : ℕ → ℝ := fun i => (r : ℝ)^i * a *
    (1 / (r : ℝ))^(2 * (i - j - 1))
  have hsplit := giraudin_moment_range_index_split f j 69 (by omega)
  have hzero : f 0 = a := by
    simp [f]
  have hinitial : ∀ i < j + 1, f (i + 1) = a * (r : ℝ)^(i + 1) := by
    intro i hi
    have hexp : (i + 1) - j - 1 = 0 := by omega
    simp [f, hexp, mul_comm]
  have htailCount : 69 - (j + 2) ≤ 68 := by omega
  have hqreal : 0 ≤ (q : ℝ) := by exact_mod_cast Nat.zero_le q
  have ha : 0 ≤ a := pow_nonneg
    (div_nonneg hqreal (sq_nonneg (M : ℝ))) j
  have htail :
      (∑ s ∈ Finset.range (69 - (j + 2)), f (j + 2 + s)) ≤
        a * ∑ s ∈ Finset.range 68,
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)) := by
    have heq : ∀ s, f (j + 2 + s) = a *
        ((r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
      intro s
      have hindex : (j + 2 + s) - j - 1 = s + 1 := by omega
      change (r : ℝ)^(j + 2 + s) * a *
        (1 / (r : ℝ))^(2 * ((j + 2 + s) - j - 1)) = _
      rw [hindex]
      ring
    calc
      _ = a * ∑ s ∈ Finset.range (69 - (j + 2)),
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)) := by
        simp_rw [heq]
        rw [Finset.mul_sum]
      _ ≤ a * ∑ s ∈ Finset.range 68,
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)) := by
        apply mul_le_mul_of_nonneg_left _ ha
        rw [show 68 = (69 - (j + 2)) + (68 - (69 - (j + 2))) by omega,
          Finset.sum_range_add]
        simp only [le_add_iff_nonneg_right]
        apply Finset.sum_nonneg
        intro s hs
        positivity
  have hinitial' :
      (∑ i ∈ Finset.range (j + 1), f (i + 1)) ≤
        a * ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1) := by
    calc
      _ = ∑ i ∈ Finset.range (j + 1), a * (r : ℝ)^(i + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hinitial i (Finset.mem_range.mp hi)
      _ = a * ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1) := by
        rw [← Finset.mul_sum]
      _ ≤ a * ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1) := le_rfl
  rw [hsplit, hzero]
  calc
    a + (∑ i ∈ Finset.range (j + 1), f (i + 1)) +
        (∑ s ∈ Finset.range (69 - (j + 2)), f (j + 2 + s)) ≤
      a + a * ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1) +
        a * ∑ s ∈ Finset.range 68,
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)) := by
      linarith
    _ = a * (1 + (∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
        ∑ s ∈ Finset.range 68,
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by ring

/-- Combining the fixed-depth actual-tail estimate over all 68 auxiliary
levels gives the exact arithmetic expression bounded by the source's
`2 + 6r` estimate. -/
theorem giraudin_actual_tail_double_sum_bound (r q M : ℕ)
    (hr : 2 ≤ r) (hM : 0 < M)
    (hgeom : ∑ j ∈ Finset.range 68,
      (((r : ℝ) * q) / (M : ℝ)^2)^j ≤ 2) :
    (∑ j ∈ Finset.range 68,
      ∑ i ∈ Finset.range 69,
        (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j *
          (1 / (r : ℝ))^(2 * (i - j - 1))) ≤
      2 + 6 * (r : ℝ) := by
  have hrpos : 0 < r := by omega
  have hsum :
      (∑ j ∈ Finset.range 68,
        ∑ i ∈ Finset.range 69,
          (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j *
            (1 / (r : ℝ))^(2 * (i - j - 1))) ≤
        ∑ j ∈ Finset.range 68,
          ((q : ℝ) / (M : ℝ)^2)^j *
            (1 + (∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
              ∑ s ∈ Finset.range 68,
                (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
    apply Finset.sum_le_sum
    intro j hj
    exact giraudin_actual_tail_inner_sum_bound r q M j
      (Finset.mem_range.mp hj) hrpos
  have hbase := giraudin_moment_initial_series_bound r q M 68 hr hM hgeom
  have hqnonneg : 0 ≤ (q : ℝ) := by exact_mod_cast Nat.zero_le q
  have hMnonneg : 0 ≤ (M : ℝ) := by positivity
  have hratio_nonneg : 0 ≤ (q : ℝ) / (M : ℝ)^2 :=
    div_nonneg hqnonneg (sq_nonneg (M : ℝ))
  have hfinite :
      (∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j *
        ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
          ∑ s ∈ Finset.range 68,
            (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)))) ≤
        6 * (r : ℝ) := by
    have hterm : ∀ j ∈ Finset.range 68,
        ((q : ℝ) / (M : ℝ)^2)^j *
          ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range 68,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) ≤
          3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
      intro j hj
      have hi := giraudin_moment_inner_sum_le r j 68 hr
      have hfactor := giraudin_moment_weight_identity
        (r : ℝ) (q : ℝ) (M : ℝ) j
      calc
        _ ≤ ((q : ℝ) / (M : ℝ)^2)^j * (3 * (r : ℝ)^(j + 1)) :=
          mul_le_mul_of_nonneg_left hi (pow_nonneg hratio_nonneg j)
        _ = 3 * (((q : ℝ) / (M : ℝ)^2)^j * (r : ℝ)^(j + 1)) := by ring
        _ = 3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
          rw [hfactor]
          ring
    calc
      _ ≤ ∑ j ∈ Finset.range 68,
          3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
        apply Finset.sum_le_sum
        intro j hj
        exact hterm j hj
      _ = 3 * (r : ℝ) *
          ∑ j ∈ Finset.range 68, (((r : ℝ) * q) / (M : ℝ)^2)^j := by
        rw [Finset.mul_sum]
      _ ≤ 6 * (r : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hgeom
          (by positivity : 0 ≤ 3 * (r : ℝ))
        nlinarith
  have hrewrite :
      (∑ j ∈ Finset.range 68,
        ((q : ℝ) / (M : ℝ)^2)^j *
          (1 + (∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range 68,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)))) =
      (∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j) +
        ∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j *
          ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range 68,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
    let a : ℕ → ℝ := fun j => ((q : ℝ) / (M : ℝ)^2)^j
    let X : ℕ → ℝ := fun j =>
      ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)
    let Y : ℕ → ℝ := fun j =>
      ∑ s ∈ Finset.range 68,
        (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))
    change (∑ j ∈ Finset.range 68, a j * (1 + X j + Y j)) =
      (∑ j ∈ Finset.range 68, a j) +
        ∑ j ∈ Finset.range 68, a j * (X j + Y j)
    calc
      _ = ∑ j ∈ Finset.range 68,
          (a j + (a j * X j + a j * Y j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (∑ j ∈ Finset.range 68, a j) +
          ∑ j ∈ Finset.range 68, (a j * X j + a j * Y j) :=
        Finset.sum_add_distrib
      _ = _ := by
        have hsum :
            (∑ j ∈ Finset.range 68, (a j * X j + a j * Y j)) =
              ∑ j ∈ Finset.range 68, a j * (X j + Y j) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        exact congrArg (fun z => (∑ j ∈ Finset.range 68, a j) + z) hsum
  calc
    _ ≤ ∑ j ∈ Finset.range 68,
        ((q : ℝ) / (M : ℝ)^2)^j *
          (1 + (∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range 68,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := hsum
    _ = _ := hrewrite
    _ ≤ 2 + 6 * (r : ℝ) := add_le_add hbase hfinite

/-- The finite `j`-sum in the divisor-moment argument is at most `6r`
whenever the source geometric ratio has partial sums bounded by two. -/
theorem giraudin_moment_finite_series_bound (r q M : ℕ) (k n : ℕ)
    (hr : 2 ≤ r) (hM : 0 < M)
    (hgeom : ∑ j ∈ Finset.range k,
      (((r : ℝ) * q) / (M : ℝ)^2) ^ j ≤ 2) :
    ∑ j ∈ Finset.range k, ((q : ℝ) / (M : ℝ)^2) ^ j *
      ((∑ i ∈ Finset.range (j + 1), (r : ℝ) ^ (i + 1)) +
        ∑ s ∈ Finset.range n,
          (r : ℝ) ^ (j + 2 + s) * (1 / (r : ℝ)) ^ (2 * (s + 1))) ≤
      6 * (r : ℝ) := by
  have hrR : 0 ≤ (r : ℝ) := by positivity
  have hterm : ∀ j ∈ Finset.range k,
      ((q : ℝ) / (M : ℝ)^2) ^ j *
        ((∑ i ∈ Finset.range (j + 1), (r : ℝ) ^ (i + 1)) +
          ∑ s ∈ Finset.range n,
            (r : ℝ) ^ (j + 2 + s) * (1 / (r : ℝ)) ^ (2 * (s + 1))) ≤
      3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2) ^ j := by
    intro j hj
    have hi := giraudin_moment_inner_sum_le r j n hr
    have hfactor := giraudin_moment_weight_identity (r : ℝ) (q : ℝ) (M : ℝ) j
    calc
      _ ≤ ((q : ℝ) / (M : ℝ)^2)^j * (3 * (r : ℝ)^(j+1)) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
        calc
          _ = 3 * (((q : ℝ) / (M : ℝ)^2)^j * (r : ℝ)^(j+1)) := by ring
          _ = 3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by rw [hfactor]; ring
  calc
    _ ≤ ∑ j ∈ Finset.range k,
        3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
      apply Finset.sum_le_sum
      intro j hj
      exact hterm j hj
    _ = 3 * (r : ℝ) *
        ∑ j ∈ Finset.range k, (((r : ℝ) * q) / (M : ℝ)^2)^j := by
      rw [Finset.mul_sum]
    _ ≤ 6 * (r : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 3 * (r : ℝ))
      nlinarith

/-- The finite arithmetic contribution to the source's conditional divisor
moment is bounded by `2 + 6r`; only the probabilistic joint-tail estimate is
needed to apply this bound to the random variable. -/
theorem giraudin_moment_finite_arithmetic_bound (r q M k n : ℕ)
    (hr : 2 ≤ r) (hM : 0 < M)
    (hgeom : ∑ j ∈ Finset.range k,
      (((r : ℝ) * q) / (M : ℝ)^2) ^ j ≤ 2) :
    (∑ j ∈ Finset.range k, ((q : ℝ) / (M : ℝ)^2) ^ j) +
      ∑ j ∈ Finset.range k, ((q : ℝ) / (M : ℝ)^2) ^ j *
        ((∑ i ∈ Finset.range (j + 1), (r : ℝ) ^ (i + 1)) +
          ∑ s ∈ Finset.range n,
            (r : ℝ) ^ (j + 2 + s) * (1 / (r : ℝ)) ^ (2 * (s + 1))) ≤
      2 + 6 * (r : ℝ) := by
  have hbase := giraudin_moment_initial_series_bound r q M k hr hM hgeom
  have htail := giraudin_moment_finite_series_bound r q M k n hr hM hgeom
  linarith

/-- The tuned finite divisor-moment arithmetic bound instantiated at
`M ≍ r^(199/67)` (`δ = 2/67`). -/
theorem giraudin_actual_parameter_moment_arithmetic_bound (r q n : ℕ)
    (hr : 2 ≤ r) (hlo : giraudinPrimeSearchBound r < q)
    (hhi : q ≤ 2 * giraudinPrimeSearchBound r) :
    (∑ j ∈ Finset.range 68,
        ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j) +
      ∑ j ∈ Finset.range 68,
        ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j *
          ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range n,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) ≤
      2 + 3 * (r : ℝ) * (68 + (r : ℝ)^2 / 4^63) := by
  have hbase := giraudin_b_geometric_sum r q 68 (by omega) hlo hhi
  have hgrowth := giraudin_theta_growth_sum r q (by omega) hlo hhi
  have hterm : ∀ j ∈ Finset.range 68,
      ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j *
        ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
          ∑ s ∈ Finset.range n,
            (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) ≤
      3 * (r : ℝ) * (((r : ℝ) * q) / (giraudinRowWidth r : ℝ)^2)^j := by
    intro j _
    have hi := giraudin_moment_inner_sum_le r j n hr
    have hfactor := giraudin_moment_weight_identity (r : ℝ) (q : ℝ) (giraudinRowWidth r : ℝ) j
    calc
      _ ≤ ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j * (3 * (r : ℝ)^(j + 1)) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 3 * (((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j * (r : ℝ)^(j + 1)) := by ring
      _ = 3 * (r : ℝ) * (((r : ℝ) * q) / (giraudinRowWidth r : ℝ)^2)^j := by
        rw [hfactor]; ring
  have htail :
      ∑ j ∈ Finset.range 68,
        ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j *
          ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range n,
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) ≤
      3 * (r : ℝ) * (68 + (r : ℝ)^2 / 4^63) := calc
    _ ≤ ∑ j ∈ Finset.range 68,
        3 * (r : ℝ) * (((r : ℝ) * q) / (giraudinRowWidth r : ℝ)^2)^j :=
      Finset.sum_le_sum hterm
    _ = 3 * (r : ℝ) * ∑ j ∈ Finset.range 68,
        (((r : ℝ) * q) / (giraudinRowWidth r : ℝ)^2)^j := by rw [Finset.mul_sum]
    _ ≤ 3 * (r : ℝ) * (68 + (r : ℝ)^2 / 4^63) :=
      mul_le_mul_of_nonneg_left hgrowth (by positivity)
  linarith

/-- Choosing the auxiliary prime by Bertrand makes the deterministic
composite-modulus exclusion hold simultaneously for every independent choice
of row-three digits, for any fixed triple of distinct labels. -/
theorem exists_giraudin_composite_excluding_samples (p : ℕ)
    [Fact p.Prime] (hp : 5 ≤ p) (x : Fin 3 → GaloisField p 3)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2) :
    ∃ q, Nat.Prime q ∧ ∀ u : GiraudinDigitSample (giraudinRowWidth p),
      ((p : ℤ) * q) ^ 67 < 2 * |(integerDigitEvaluationMatrix 68
        ((p : ℤ) * q) (giraudinSampleDigits x u)).det| := by
  have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
  obtain ⟨q, hq, hlo, hhi, hwidth⟩ :=
    exists_giraudin_auxiliary_prime p hp0
  have hQ : 600 * (68 : ℤ)^2 * (p : ℤ)^2 *
      (giraudinRowWidth p : ℤ) < (q : ℤ) := by
    have h := hlo
    simp [giraudinPrimeSearchBound] at h
    exact_mod_cast h
  have hM : 1 ≤ giraudinRowWidth p := giraudinRowWidth_pos hp0
  refine ⟨q, hq, ?_⟩
  intro u
  exact exclude_giraudinSampleDigits hp x h01 h02 h12 u (q : ℤ) hM hQ

/-- The construction parameters can be chosen with an arbitrarily large
source prime `r > 18`, together with its auxiliary prime `B₂`. -/
theorem exists_large_giraudin_prime_pair (R : ℕ) :
    ∃ r q, Nat.Prime r ∧ R ≤ r ∧ 18 < r ∧ Nat.Prime q ∧
      giraudinPrimeSearchBound r < q ∧ q ≤ 2 * giraudinPrimeSearchBound r ∧
      r * giraudinRowWidth r < q := by
  obtain ⟨r, hR, hr⟩ := Nat.exists_infinite_primes (max R 19)
  have hrpos : 0 < r := hr.pos
  obtain ⟨q, hq, hlo, hhi, hwidth⟩ := exists_giraudin_auxiliary_prime r hrpos
  refine ⟨r, q, hr, ?_, ?_, hq, hlo, hhi, hwidth⟩
  · exact le_trans (le_max_left _ _) hR
  · exact lt_of_lt_of_le (by decide : 18 < 19) (le_trans (le_max_right _ _) hR)

/-- A single parameter choice simultaneously supplies the source prime, the
Bertrand auxiliary prime, and the finite arithmetic divisor-moment bound used
later in the construction. -/
theorem exists_large_giraudin_pair_with_moment_bound (R n : ℕ) :
    ∃ r q, Nat.Prime r ∧ R ≤ r ∧ 18 < r ∧ Nat.Prime q ∧
      giraudinPrimeSearchBound r < q ∧
      q ≤ 2 * giraudinPrimeSearchBound r ∧
      r * giraudinRowWidth r < q ∧
      (∑ j ∈ Finset.range 68,
          ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j) +
        ∑ j ∈ Finset.range 68,
          ((q : ℝ) / (giraudinRowWidth r : ℝ)^2)^j *
            ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
              ∑ s ∈ Finset.range n,
                (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) ≤
        2 + 3 * (r : ℝ) * (68 + (r : ℝ)^2 / 4^63) := by
  obtain ⟨r, q, hr, hR, hr18, hq, hlo, hhi, hwidth⟩ :=
    exists_large_giraudin_prime_pair R
  have hmoment := giraudin_actual_parameter_moment_arithmetic_bound
    r q n (by omega) hlo hhi
  exact ⟨r, q, hr, hR, hr18, hq, hlo, hhi, hwidth, hmoment⟩

end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.giraudinPrimeSearchBound_eq
#print axioms Heilbronn.Giraudin.auxiliary_prime_rpow5_bounds
#print axioms Heilbronn.Giraudin.exists_giraudin_auxiliary_prime
#print axioms Heilbronn.Giraudin.giraudin_parameter_bounds
#print axioms Heilbronn.Giraudin.giraudin_theta_geometric_sum
#print axioms Heilbronn.Giraudin.giraudin_prime_initial_sum_le
#print axioms Heilbronn.Giraudin.giraudin_inverse_prime_geometric_sum
#print axioms Heilbronn.Giraudin.giraudin_inverse_prime_geometric_tail
#print axioms Heilbronn.Giraudin.giraudin_moment_inner_sum_le
#print axioms Heilbronn.Giraudin.giraudin_moment_weight_identity
#print axioms Heilbronn.Giraudin.giraudin_moment_range_index_split
#print axioms Heilbronn.Giraudin.giraudin_mixed_tail_weight_index_identity
#print axioms Heilbronn.Giraudin.giraudin_actual_tail_inner_sum_bound
#print axioms Heilbronn.Giraudin.giraudin_actual_tail_double_sum_bound
#print axioms Heilbronn.Giraudin.giraudin_moment_finite_series_bound
#print axioms Heilbronn.Giraudin.giraudin_moment_initial_series_bound
#print axioms Heilbronn.Giraudin.giraudin_moment_finite_arithmetic_bound
#print axioms Heilbronn.Giraudin.giraudin_actual_parameter_moment_arithmetic_bound
#print axioms Heilbronn.Giraudin.exists_giraudin_composite_excluding_samples
#print axioms Heilbronn.Giraudin.exists_large_giraudin_prime_pair
#print axioms Heilbronn.Giraudin.exists_large_giraudin_pair_with_moment_bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

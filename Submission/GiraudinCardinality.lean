/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified by Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Recompute the volume, sample and floor bounds for the full prefix and label saving. -/
import Submission.GiraudinScales
import Submission.Interpolation

namespace Heilbronn.Giraudin

open Heilbronn.Interpolation

variable {γ : ℝ}

noncomputable section
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

/-- Cancel the power of B occurring in the cutoff scale without dividing. -/
theorem main_modulus_volume_exponent_identity (r b q : ℕ) :
    let B : ℝ := (r : ℝ) * b
    (liftBoxSize r b q : ℝ)^3 =
      ((r : ℝ)^3 * B^134 * (q : ℝ)^3) * B^67 := by
  simp only [liftBoxSize, liftMultiplicity, one_mul, giraudinMainModulus,
    Nat.cast_mul, Nat.cast_pow]
  ring

/-- The tuned Bertrand interval gives the exact `r^400` scale for `(r * b)^67`. -/
theorem giraudin_B_pow67_bounds {r b : ℕ} (hr : 1 ≤ r)
    (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r) :
    (giraudinPrimeConstant : ℝ)^67 * (r : ℝ)^400 ≤ ((r : ℝ) * b)^67 ∧
      ((r : ℝ) * b)^67 ≤ (4 * (giraudinPrimeConstant : ℝ))^67 * (r : ℝ)^400 := by
  have hlo' : giraudinPrimeConstant * r^3 * giraudinRoot r < b := by
    rw [giraudinPrimeSearchBound_eq] at hlo
    exact hlo
  have hhi' : b ≤ 2 * giraudinPrimeConstant * r^3 * giraudinRoot r := by
    rw [giraudinPrimeSearchBound_eq] at hhi
    nlinarith
  have hbl : giraudinPrimeConstant * r^4 * giraudinRoot r ≤ r * b := calc
    _ = r * (giraudinPrimeConstant * r^3 * giraudinRoot r) := by ring
    _ ≤ r * b := Nat.mul_le_mul_left _ hlo'.le
  have hbu : r * b ≤ 2 * giraudinPrimeConstant * r^4 * giraudinRoot r := calc
    r * b ≤ r * (2 * giraudinPrimeConstant * r^3 * giraudinRoot r) :=
      Nat.mul_le_mul_left _ hhi'
    _ = _ := by ring
  have hlow_nat : giraudinPrimeConstant^67 * r^400 ≤ (r * b)^67 := calc
    giraudinPrimeConstant^67 * r^400
        = giraudinPrimeConstant^67 * r^268 * r^132 := by ring
    _ ≤ giraudinPrimeConstant^67 * r^268 * giraudinRoot r ^ 67 :=
      Nat.mul_le_mul_left _ (giraudinRoot_pow_ge r)
    _ = (giraudinPrimeConstant * r^4 * giraudinRoot r)^67 := by ring
    _ ≤ (r * b)^67 := Nat.pow_le_pow_left hbl 67
  have hhigh_nat : (r * b)^67 ≤ (4 * giraudinPrimeConstant)^67 * r^400 := calc
    (r * b)^67
        ≤ (2 * giraudinPrimeConstant * r^4 * giraudinRoot r)^67 :=
      Nat.pow_le_pow_left hbu 67
    _ = (2 * giraudinPrimeConstant)^67 * r^268 * giraudinRoot r ^ 67 := by ring
    _ ≤ (2 * giraudinPrimeConstant)^67 * r^268 * (2^67 * r^132) :=
      Nat.mul_le_mul_left _ (giraudinRoot_pow_le hr)
    _ = (4 * giraudinPrimeConstant)^67 * r^400 := by ring
  exact ⟨by exact_mod_cast hlow_nat, by exact_mod_cast hhigh_nat⟩

/-- Exact cutoff comparison with q retained as a separate variable. -/
theorem volume_cutoff_ratio_bounds {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b) :
    (r : ℝ)^3 * ((r : ℝ) * b)^134 * (q : ℝ)^3 ≤
        (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ∧
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ≤
        3 * ((r : ℝ)^3 * ((r : ℝ) * b)^134 * (q : ℝ)^3) := by
  let B : ℝ := (r : ℝ) * b
  let N : ℝ := liftBoxSize r b q
  let V : ℝ := (r : ℝ)^3 * B^134 * (q : ℝ)^3
  have hcut := cutoff_bounds hr hb
  have hτpos : 0 < (cutoff r b : ℝ) := lt_of_lt_of_le (by positivity) hcut.1
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hbase : N^3 = V * B^67 :=
    main_modulus_volume_exponent_identity r b q
  have hdenhi : (cutoff r b : ℝ) ≤ B^67 := by
    have hhalf : (cutoff r b : ℝ) ≤ B^67 / 2 := hcut.2
    linarith only [hhalf, hτpos]
  have hdenlo : B^67 ≤ 3 * (cutoff r b : ℝ) := by
    have hthird : B^67 / 3 ≤ (cutoff r b : ℝ) := hcut.1
    linarith only [hthird]
  constructor
  · apply (le_div_iff₀ hτpos).2
    exact (mul_le_mul_of_nonneg_left hdenhi hV).trans_eq hbase.symm
  · apply (div_le_iff₀ hτpos).2
    calc
      N^3 = V * B^67 := hbase
      _ ≤ V * (3 * (cutoff r b : ℝ)) := mul_le_mul_of_nonneg_left hdenlo hV
      _ = 3 * V * (cutoff r b : ℝ) := by ring

/-- At the tuned exponent scale, the volume has degree
`3 + 800 + 3 * 600 = 2603`. -/
private theorem short_lift_volume_power (r C : ℝ) :
    r^3 * (C^67 * r^400)^2 * (C^134 * r^600)^3 = C^536 * r^2603 := by
  ring

/-- The full two-sided volume/cutoff estimate, with all three prime
parameters eliminated in favor of the source prime r. -/
theorem giraudin_volume_cutoff_prime_power_bounds {r b q : ℕ}
    (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinPrefixScale r ≤ q)
    (hqhi : q ≤ 2 * giraudinPrefixScale r) :
    (giraudinPrimeConstant : ℝ)^536 * (r : ℝ)^2603 ≤
        (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ∧
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ≤
        (3 * 2^3 * (4 * (giraudinPrimeConstant : ℝ))^536) *
          (r : ℝ)^2603 := by
  let C := (giraudinPrimeConstant : ℝ)
  let x := (r : ℝ)
  let B := x * b
  have hratio := volume_cutoff_ratio_bounds (q := q) hr hb
  have hB67 := giraudin_B_pow67_bounds (by omega) hbl hbu
  have hB134_lo : (C^67 * x^400)^2 ≤ B^134 := by
    have hsq := pow_le_pow_left₀ (by positivity) hB67.1 2
    simpa only [← pow_mul, show 67 * 2 = 134 by norm_num] using hsq
  have hB134_hi : B^134 ≤ ((4 * C)^67 * x^400)^2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hB67.2 2
    simpa only [← pow_mul, show 67 * 2 = 134 by norm_num] using hsq
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hqloR : C^134 * x^600 ≤ (q : ℝ) := by
    have hh : (giraudinPrefixScale r : ℝ) ≤ q := Nat.cast_le.mpr hqlo
    have h4 : C^134 * x^600 ≤ (4 * C)^134 * x^600 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ hC (by linarith only [hC]) 134
    exact h4.trans (by simpa only [C, x, giraudinPrefixScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hh)
  have hqhiR : (q : ℝ) ≤ 2 * ((4 * C)^134 * x^600) := by
    have hh : (q : ℝ) ≤ ((2 * giraudinPrefixScale r : ℕ) : ℝ) := Nat.cast_le.mpr hqhi
    simpa only [C, x, giraudinPrefixScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hh
  constructor
  · calc
      C^536 * x^2603 =
          x^3 * (C^67 * x^400)^2 * (C^134 * x^600)^3 :=
        (short_lift_volume_power _ _).symm
      _ ≤ x^3 * B^134 * (q : ℝ)^3 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hB134_lo (by positivity))
          (pow_le_pow_left₀ (by positivity) hqloR 3) (by positivity) (by positivity)
      _ ≤ (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := hratio.1
  · calc
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ≤
          3 * (x^3 * B^134 * (q : ℝ)^3) := hratio.2
      _ ≤ 3 * (x^3 * ((4 * C)^67 * x^400)^2 * (2 * ((4 * C)^134 * x^600))^3) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul
            (mul_le_mul_of_nonneg_left hB134_hi (by positivity))
            (pow_le_pow_left₀ (by positivity) hqhiR 3) (by positivity) (by positivity))
          (by norm_num)
      _ = (3 * 2^3 * (4 * C)^536) * x^2603 := by ring


/-- The exact volume bounds imply constant-factor bounds for the real
sampling scale at the interpolation exponent. -/
theorem realSampleSize_fixed_factor_bounds {r b q : ℕ}
    (hr : 5 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinPrefixScale r ≤ q)
    (hqhi : q ≤ 2 * giraudinPrefixScale r) :
    (giraudinPrimeConstant : ℝ)^268 * (r : ℝ)^(giraudinAlpha γ) ≤
        realSampleSize γ r b q ∧
      realSampleSize γ r b q ≤
        Real.sqrt (3 * 2^3 * (4 * (giraudinPrimeConstant : ℝ))^536) *
          (r : ℝ)^(giraudinAlpha γ) := by
  have hX := giraudin_volume_cutoff_prime_power_bounds (by omega) hb hbl hbu hqlo hqhi
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have halpha : (r : ℝ)^(giraudinAlpha γ) =
      (r : ℝ)^γ * (r : ℝ)^(2603/2 : ℝ) := by
    rw [giraudinAlpha_eq, Real.rpow_add hrpos]
  have hpow : (r : ℝ)^(2603 : ℝ) = ((r : ℝ)^(2603/2 : ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    norm_num
  have hpow' : (r : ℝ)^2603 = (r : ℝ)^(2603 : ℝ) := by norm_num
  have hCpow : (giraudinPrimeConstant : ℝ)^536 =
      ((giraudinPrimeConstant : ℝ)^268)^2 := by
    rw [show 536 = 268 * 2 by norm_num, ← pow_mul]
  have hlowroot : (giraudinPrimeConstant : ℝ)^268 * (r : ℝ)^(2603/2 : ℝ) ≤
      Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, ← hCpow, ← hpow]
    rw [← hpow']
    exact hX.1
  let K : ℝ := 3 * 2^3 * (4 * (giraudinPrimeConstant : ℝ))^536
  have hCpos : 0 < (giraudinPrimeConstant : ℝ) := by norm_num [giraudinPrimeConstant]
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by norm_num) hCpos.le) _)
  have hupproot : Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) ≤
      Real.sqrt K * (r : ℝ)^(2603/2 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ)) _)
    · rw [mul_pow, Real.sq_sqrt hK]
      rw [← hpow, ← hpow']
      simpa [K] using hX.2
  unfold realSampleSize
  constructor
  · rw [halpha]
    calc
      (giraudinPrimeConstant : ℝ)^268 *
          ((r : ℝ)^γ * (r : ℝ)^(2603/2 : ℝ)) =
          (r : ℝ)^γ *
            ((giraudinPrimeConstant : ℝ)^268 * (r : ℝ)^(2603/2 : ℝ)) := by ring
      _ ≤ (r : ℝ)^γ *
          Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) :=
        mul_le_mul_of_nonneg_left hlowroot
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ r) γ)
  · calc
      (r : ℝ)^γ *
          Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) ≤
          (r : ℝ)^γ * (Real.sqrt K * (r : ℝ)^(2603/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hupproot
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ r) γ)
      _ = Real.sqrt K *
          ((r : ℝ)^γ * (r : ℝ)^(2603/2 : ℝ)) := by ring
      _ = Real.sqrt K * (r : ℝ)^(giraudinAlpha γ) := by rw [← halpha]

/-- Flooring preserves fixed-factor growth once the real scale exceeds two. -/
theorem sampleCount_fixed_factor_bounds {r b q : ℕ}
    (hr : 5 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinPrefixScale r ≤ q)
    (hqhi : q ≤ 2 * giraudinPrefixScale r)
    (hlarge : 2 ≤ realSampleSize γ r b q) :
    ((giraudinPrimeConstant : ℝ)^268 / 2) * (r : ℝ)^(giraudinAlpha γ) ≤
        (sampleCount γ r b q : ℝ) ∧
      (sampleCount γ r b q : ℝ) ≤
        Real.sqrt (3 * 2^3 * (4 * (giraudinPrimeConstant : ℝ))^536) *
          (r : ℝ)^(giraudinAlpha γ) := by
  have hreal := realSampleSize_fixed_factor_bounds (γ := γ) hr hb hbl hbu hqlo hqhi
  have hfloor := sampleCount_floor_bounds (γ := γ) (r := r) (b := b) (q := q) (by omega) hb
  have hhalf := sampleCount_half_lower (r := r) (b := b) (by omega) hb hlarge
  constructor
  · calc
      ((giraudinPrimeConstant : ℝ)^268 / 2) * (r : ℝ)^(giraudinAlpha γ) ≤
          realSampleSize γ r b q / 2 := by nlinarith [hreal.1]
      _ ≤ (sampleCount γ r b q : ℝ) := hhalf
  · exact le_trans hfloor.1 hreal.2

/-- The constant in the exact volume lower bound is already enough to make
the real sample scale at least two throughout the admissible parameter range. -/
theorem realSampleSize_ge_two {r b q : ℕ} (hγ : 0 ≤ γ)
    (hr : 5 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinPrefixScale r ≤ q)
    (hqhi : q ≤ 2 * giraudinPrefixScale r) :
    2 ≤ realSampleSize γ r b q := by
  have hX := giraudin_volume_cutoff_prime_power_bounds (by omega) hb hbl hbu hqlo hqhi
  have hpc : (4 : ℝ) ≤ giraudinPrimeConstant := by
    norm_num [giraudinPrimeConstant]
  have hCpow' : (giraudinPrimeConstant : ℝ) ≤
      (giraudinPrimeConstant : ℝ)^536 :=
    le_self_pow₀ (by linarith) (by norm_num : 536 ≠ 0)
  have hCpow : (4 : ℝ) ≤ (giraudinPrimeConstant : ℝ)^536 :=
    hpc.trans hCpow'
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hrpowNat : (1 : ℝ) ≤ (r : ℝ)^2603 := one_le_pow₀ hrR
  have hvol : 4 ≤ (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by
    have hmul := mul_le_mul hCpow hrpowNat (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    nlinarith [hX.1]
  have hgamma : 0 ≤ 2 * γ := by positivity
  have hrpow : (1 : ℝ) ≤ (r : ℝ)^(2 * γ) := Real.one_le_rpow hrR hgamma
  have hsq := realSampleSize_sq_rpow (γ := γ) (r := r) (b := b) (q := q) (by omega) hb
  have hsq4 : 4 ≤ realSampleSize γ r b q ^ 2 := by
    rw [hsq]
    calc
      4 = 1 * 4 := by ring
      _ ≤ (r : ℝ)^(2 * γ) *
          ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) :=
        mul_le_mul hrpow hvol (by norm_num) (by positivity)
      _ = (r : ℝ)^(2 * γ) *
          (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by ring
  have hnonneg : 0 ≤ realSampleSize γ r b q := by
    unfold realSampleSize
    positivity
  nlinarith

#print axioms main_modulus_volume_exponent_identity
#print axioms giraudin_r_times_b_sixth_power_bounds
#print axioms volume_cutoff_ratio_bounds
#print axioms giraudin_volume_cutoff_prime_power_bounds

end
end Heilbronn.Giraudin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

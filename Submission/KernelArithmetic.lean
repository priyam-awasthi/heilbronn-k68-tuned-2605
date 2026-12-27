/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE. -/
import Submission.GiraudinBadLifts

/-! A kernel relation for two equal labels. The first row is a unit modulo
the composite modulus. If the second row separates the remaining label at
digit j, the first row agrees through that digit. Eliminating the sum of
the three coefficients leaves a unit times the j-th power of the base. -/

namespace Heilbronn.Giraudin

set_option maxHeartbeats 1500000

def prefixEval (r b : ℕ) (d : ℕ → ℤ) := ∑ j ∈ Finset.range 68, d j * ((r : ℤ) * (b : ℤ)) ^ j

private theorem prefix_split (r b : ℕ) (d : ℕ → ℤ) (k : ℕ) (hk : k ≤ 68) :
    ∃ u : ℤ, prefixEval r b d =
      (∑ i ∈ Finset.range k, d i * ((r : ℤ) * b) ^ i) + ((r : ℤ) * b) ^ k * u := by
  let B : ℤ := (r : ℤ) * b
  let f : ℕ → ℤ := fun i => d i * B ^ i
  have he := Finset.sum_range_add f k (68 - k)
  rw [Nat.add_sub_of_le hk] at he
  refine ⟨∑ j ∈ Finset.range (68 - k), d (k + j) * B ^ j, ?_⟩
  change (∑ i ∈ Finset.range 68, f i) =
    (∑ i ∈ Finset.range k, f i) + B ^ k * (∑ j ∈ Finset.range (68 - k), d (k + j) * B ^ j)
  rw [he, Finset.mul_sum]
  apply congrArg (fun z : ℤ => (∑ i ∈ Finset.range k, f i) + z)
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [f]
  rw [pow_add]
  ring

private theorem prefix_one (r b : ℕ) (a : ℕ → ℤ) (h0 : a 0 = 1) :
    ∃ u : ℤ, prefixEval r b a = 1 + ((r : ℤ) * b) * u := by
  obtain ⟨u, hu⟩ := prefix_split r b a 1 (by decide)
  exact ⟨u, by simpa only [Finset.sum_range_one, h0, pow_zero, pow_one, mul_one] using hu⟩

private theorem prefix_difference (r b : ℕ) (a a' : ℕ → ℤ) (j : ℕ) (hj : j < 68)
    (heq : ∀ i < j, a i = a' i) :
    ∃ u : ℤ, prefixEval r b a' - prefixEval r b a =
      ((r : ℤ) * b) ^ j * (a' j - a j + ((r : ℤ) * b) * u) := by
  obtain ⟨u, hu⟩ := prefix_split r b a (j + 1) (by omega)
  obtain ⟨v, hv⟩ := prefix_split r b a' (j + 1) (by omega)
  have he :
      (∑ i ∈ Finset.range j, a i * ((r : ℤ) * b) ^ i) =
        ∑ i ∈ Finset.range j, a' i * ((r : ℤ) * b) ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq i (Finset.mem_range.mp hi)]
  refine ⟨v - u, ?_⟩
  rw [Finset.sum_range_succ, he, pow_succ] at hu
  rw [Finset.sum_range_succ, pow_succ] at hv
  rw [hv, hu]
  ring

/-- A nonzero leading difference of absolute value below r gives a
unit modulo both prime factors, including all their powers. -/
private theorem kernel_cancel {r b : ℕ} [Fact r.Prime] [Fact b.Prime] (hrb : r < b)
    (d k s : ℤ) (hd : d ≠ 0) (hsmall : |d| < (r : ℤ))
    (hdiv : (giraudinMainModulus r b : ℤ) ∣ (d + ((r : ℤ) * b) * k) * s) :
    (giraudinMainModulus r b : ℤ) ∣ s := by
  have hcop (p : ℕ) (hp : p.Prime) (hle : r ≤ p) (hbase : (p : ℤ) ∣ (r : ℤ) * b) :
      Nat.Coprime p (d + ((r : ℤ) * b) * k).natAbs := by
    rw [hp.coprime_iff_not_dvd, ← Int.natCast_dvd]
    intro h
    have hh := dvd_sub h (dvd_mul_of_dvd_left hbase k)
    rw [add_sub_cancel_right] at hh
    exact hd (Int.eq_zero_of_abs_lt_dvd hh (lt_of_lt_of_le hsmall (by exact_mod_cast hle)))
  have hr := hcop r (Fact.out : r.Prime) le_rfl (dvd_mul_right _ _)
  have hb := hcop b (Fact.out : b.Prime) hrb.le (dvd_mul_left _ _)
  have hunit : Nat.Coprime (giraudinMainModulus r b) (d + ((r : ℤ) * b) * k).natAbs :=
    hr.mul_left (Nat.Coprime.pow_left 67 (hr.mul_left hb))
  rw [Int.natCast_dvd, Int.natAbs_mul] at hdiv
  rw [Int.natCast_dvd]
  exact hunit.dvd_of_dvd_mul_left hdiv

theorem kernel_sum_constant {r b : ℕ} [Fact r.Prime] [Fact b.Prime] (hrb : r < b)
    (a : ℕ → ℤ) (s : ℤ) (h0 : a 0 = 1)
    (hrow : (giraudinMainModulus r b : ℤ) ∣ prefixEval r b a * s) :
    (giraudinMainModulus r b : ℤ) ∣ s := by
  obtain ⟨u, hu⟩ := prefix_one r b a h0
  rw [hu] at hrow
  have hsmall : |(1 : ℤ)| < (r : ℤ) := by
    rw [abs_one]
    exact_mod_cast (Fact.out : r.Prime).one_lt
  exact kernel_cancel hrb 1 u s one_ne_zero hsmall hrow

/-- A difference among the first three digits leaves at least three
powers of r after cancelling the base factor in the determinant. -/
private theorem kernel_cube_of_scaled {r b j : ℕ} [Fact r.Prime] [Fact b.Prime]
    (hj : j < 3) (t : ℤ)
    (ht : (giraudinMainModulus r b : ℤ) ∣ ((r : ℤ) * b) ^ j * t) :
    (r : ℤ) ^ 3 ∣ t := by
  let B : ℤ := (r : ℤ) * b
  have hp : B ^ j * (r : ℤ) ^ 3 ∣ B ^ (j + 3) := by
    refine ⟨(b : ℤ) ^ 3, ?_⟩
    rw [pow_add, mul_assoc]
    exact congrArg (fun a : ℤ => B ^ j * a) (mul_pow (r : ℤ) (b : ℤ) 3)
  have hq : B ^ (j + 3) ∣ (giraudinMainModulus r b : ℤ) := by
    simp only [giraudinMainModulus, Nat.cast_mul, Nat.cast_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow B (by omega : j + 3 ≤ 67)) _
  have hr : (0 : ℤ) < r := by exact_mod_cast (Fact.out : r.Prime).pos
  have hb : (0 : ℤ) < b := by exact_mod_cast (Fact.out : b.Prime).pos
  have hB : B ^ j ≠ 0 := pow_ne_zero j (mul_pos hr hb).ne'
  obtain ⟨m, hm⟩ := dvd_trans (dvd_trans hp hq) ht
  refine ⟨m, ?_⟩
  apply mul_left_cancel₀ hB
  rw [← mul_assoc]
  exact hm

theorem kernel_sum_and_cube {r b : ℕ} [Fact r.Prime] [Fact b.Prime] (hrb : r < b)
    (a a' e e' : ℕ → ℤ) (s t : ℤ)
    (h0 : a 0 = 1)
    (ha : ∀ j < 3, a j = a' j)
    (he : ∃ j < 3, e j ≠ e' j)
    (he1 : ∀ j < 3, 1 ≤ e j ∧ e j ≤ (r : ℤ))
    (he2 : ∀ j < 3, 1 ≤ e' j ∧ e' j ≤ (r : ℤ))
    (hrow1 : (giraudinMainModulus r b : ℤ) ∣
      prefixEval r b a * s + (prefixEval r b a' - prefixEval r b a) * t)
    (hrow2 : (giraudinMainModulus r b : ℤ) ∣
      prefixEval r b e * s + (prefixEval r b e' - prefixEval r b e) * t) :
    (giraudinMainModulus r b : ℤ) ∣ s ∧ (r : ℤ) ^ 3 ∣ t := by
  let j := Nat.find he
  have hj : j < 3 := (Nat.find_spec he).1
  have hne : e j ≠ e' j := (Nat.find_spec he).2
  have hei : ∀ i < j, e i = e' i := by
    intro i hi
    by_contra hn
    exact (Nat.not_lt_of_ge (Nat.find_min' he ⟨lt_trans hi hj, hn⟩)) hi
  let B : ℤ := (r : ℤ) * b
  let d : ℤ := e' j - e j
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hsmall : |d| < (r : ℤ) := by
    have h₁ := he1 j hj
    have h₂ := he2 j hj
    dsimp only [d]
    rw [abs_lt]
    omega
  obtain ⟨w, hw⟩ := prefix_one r b a h0
  obtain ⟨u, hu⟩ := prefix_difference r b a a' j (by omega) (fun i hi => ha i (by omega))
  obtain ⟨v, hv⟩ := prefix_difference r b e e' j (by omega) hei
  rw [← ha j (by omega), sub_self, zero_add] at hu
  have hdet := dvd_sub (dvd_mul_of_dvd_right hrow2 (prefixEval r b a))
    (dvd_mul_of_dvd_right hrow1 (prefixEval r b e))
  have hid :
      prefixEval r b a * (prefixEval r b e * s + (prefixEval r b e' - prefixEval r b e) * t) -
      prefixEval r b e * (prefixEval r b a * s + (prefixEval r b a' - prefixEval r b a) * t) =
        (d + B * (v + w * d + B * w * v - prefixEval r b e * u)) * (B ^ j * t) := by
    rw [hv, hu, hw]
    dsimp only [d, B]
    ring
  rw [hid] at hdet
  have hbt := kernel_cancel hrb d (v + w * d + B * w * v - prefixEval r b e * u)
    (B ^ j * t) hd hsmall hdet
  have htail : (giraudinMainModulus r b : ℤ) ∣ (prefixEval r b a' - prefixEval r b a) * t := by
    rw [hu, show ((r : ℤ) * b) ^ j * ((r : ℤ) * b * u) * t =
      B ^ j * t * (B * u) by dsimp only [B]; ring]
    exact dvd_mul_of_dvd_left hbt (B * u)
  have hfirst := dvd_sub hrow1 htail
  rw [add_sub_cancel_right] at hfirst
  exact ⟨kernel_sum_constant hrb a s h0 hfirst, kernel_cube_of_scaled hj t hbt⟩

theorem kernel_sum_arithmetic {r b : ℕ} [Fact r.Prime] [Fact b.Prime] (hrb : r < b)
    (a a' e e' : ℕ → ℤ) (s t : ℤ)
    (h0 : a 0 = 1)
    (ha : ∀ j < 3, a j = a' j)
    (he : ∃ j < 3, e j ≠ e' j)
    (he1 : ∀ j < 3, 1 ≤ e j ∧ e j ≤ (r : ℤ))
    (he2 : ∀ j < 3, 1 ≤ e' j ∧ e' j ≤ (r : ℤ))
    (hrow1 : (giraudinMainModulus r b : ℤ) ∣
      prefixEval r b a * s + (prefixEval r b a' - prefixEval r b a) * t)
    (hrow2 : (giraudinMainModulus r b : ℤ) ∣
      prefixEval r b e * s + (prefixEval r b e' - prefixEval r b e) * t) :
    (giraudinMainModulus r b : ℤ) ∣ s := by
  exact (kernel_sum_and_cube hrb a a' e e' s t h0 ha he he1 he2 hrow1 hrow2).1

#print axioms kernel_sum_constant
#print axioms kernel_sum_arithmetic

end Heilbronn.Giraudin

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Submission.GiraudinSlabLaw
import Submission.GiraudinBadLifts
import Mathlib.NumberTheory.Bertrand

/-! Slab-law bounds and the choice of the §4 prime. Support and nonzero determinant
lemmas adapted from the local reference `AuxiliarySamplingSupport` and `SmallDeterminantWeight`. -/
namespace OAI


noncomputable section

namespace Problem355.AuxiliarySampling

open scoped BigOperators
open Heilbronn.Giraudin.LiftingProbability

namespace Law

variable {q H : ℕ} [Fact q.Prime]

theorem exists_outcome_of_weight_pos (L : Law q H) (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    ∃ ω : L.Outcome, ∀ i, p i ∈ L.sets ω := by
  classical
  have hinc : 0 < inclusionMass L.weight L.sets p := by
    by_contra hn
    have hn' : inclusionMass L.weight L.sets p ≤ 0 := le_of_not_gt hn
    have hbad : auxiliaryWeight q L.size L.weight L.sets p ≤ 0 := by
      unfold auxiliaryWeight
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn'
    exact (not_le_of_gt hpositive) hbad
  by_contra hn
  have hnone : ∀ ω : L.Outcome, ¬ (∀ i, p i ∈ L.sets ω) := by
    intro ω hω
    exact hn ⟨ω, hω⟩
  have hz : inclusionMass L.weight L.sets p = 0 := by
    unfold inclusionMass
    apply Finset.sum_eq_zero
    intro ω hω
    exact ite_eq_right (hnone ω)
  exact (ne_of_gt hinc) hz

theorem support_of_weight_pos (L : Law q H) (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    (∀ i, p i ≠ 0) ∧
      (AffineIndependent (ZMod q) p ∨ ∃ i j, i ≠ j ∧ p i = p j) ∧
      (AffineIndependent (ZMod q) p → ∀ x : Fin 3 → ℤ,
        (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0) := by
  classical
  obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos p hpositive
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact L.zero_not_mem ω (hi ▸ hω i)
  · by_cases hinj : Function.Injective p
    · exact Or.inl (AuxiliarySet.affineIndependent_of_mem_cap (L.isCap ω) hω hinj)
    · right
      simp only [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨i, j, heq, hne⟩ := hinj
      exact ⟨i, j, hne, heq⟩
  · intro hAI x hx hne
    exact L.short_relation ω p hω hAI.injective x hx hne

theorem matrix_short_kernel_excluded (L : Law q H)
    (A : Matrix (Fin 3) (Fin 3) (ZMod q))
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets A.col)
    (hAI : AffineIndependent (ZMod q) A.col)
    (x : Fin 3 → ℤ) (hx : ∀ i, |x i| ≤ (H : ℤ)) (hne : x ≠ 0) :
    A.mulVec (fun i => (x i : ZMod q)) ≠ 0 := by
  intro hrel
  have hno := (L.support_of_weight_pos A.col hpositive).2.2 hAI x hx hne
  apply hno
  funext i
  have hi := congrFun hrel i
  simpa [Matrix.mulVec, Matrix.col, dotProduct, Finset.sum_apply, mul_comm] using hi

theorem slab_density_le {h : ℕ} (L : Law q (2 * h)) :
    (q : ℝ)^3 / L.size ≤ 8000 * (q : ℝ) * (h : ℝ)^2 := by
  have hs : (q : ℝ)^2 ≤ 2000 * (2 * (h : ℝ))^2 * L.size := by
    exact_mod_cast L.size_lower
  apply (div_le_iff₀ (by exact_mod_cast L.size_pos)).mpr
  calc
    (q : ℝ)^3 = (q : ℝ) * (q : ℝ)^2 := by ring
    _ ≤ (q : ℝ) * (2000 * (2 * (h : ℝ))^2 * L.size) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    _ = _ := by ring

theorem slab_weight_le_all {h : ℕ} (L : Law q (2 * h)) (p : Fin 3 → Fin 3 → ZMod q) :
    auxiliaryWeight q L.size L.weight L.sets p ≤
      (2 * 8000^2) * (q : ℝ)^2 * (h : ℝ)^4 := by
  calc
    _ ≤ 2 * ((q : ℝ)^3 / L.size)^2 := L.weight_le_two p
    _ ≤ 2 * (8000 * (q : ℝ) * (h : ℝ)^2)^2 := by
      gcongr
      exact L.slab_density_le
    _ = _ := by ring

theorem slab_weight_le_distinct {h : ℕ} (L : Law q (2 * h))
    (p : Fin 3 → Fin 3 → ZMod q) (hne : ∃ i j, p i ≠ p j) :
    auxiliaryWeight q L.size L.weight L.sets p ≤ (4 * 8000) * (q : ℝ) * (h : ℝ)^2 := by
  obtain ⟨i, j, hij⟩ := hne
  linarith only [L.weight_le_four p i j hij, L.slab_density_le]

end Law
end Problem355.AuxiliarySampling
end
end OAI
namespace OAI


noncomputable section

namespace Problem355.SmallDeterminantWeight

theorem intCast_ne_zero_of_abs_lt {q : ℕ} {t : ℤ}
    (ht : t ≠ 0) (hsmall : |t| < (q : ℤ)) : (t : ZMod q) ≠ 0 := by
  intro hzero
  have hdvd : (q : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp hzero
  have hle := Int.le_abs_of_dvd ht hdvd
  omega

theorem det_map_ne_zero {q : ℕ} (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    (A.map (Int.castRingHom (ZMod q))).det ≠ 0 := by
  have hd := (Int.castRingHom (ZMod q)).map_det A
  change (A.det : ZMod q) = (A.map (Int.castRingHom (ZMod q))).det at hd
  rw [← hd]
  exact intCast_ne_zero_of_abs_lt hdet hsmall

theorem affineIndependent_columns {q : ℕ} [Fact q.Prime]
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) := by
  exact (Matrix.linearIndependent_cols_of_det_ne_zero
    (det_map_ne_zero A hdet hsmall)).affineIndependent

end Problem355.SmallDeterminantWeight
end
end OAI

namespace Heilbronn.Giraudin

/- Modified by Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Use Bertrand at the quadratic scale, with fixed slab height two. -/
/-- The prime just above h² is coprime to h and large enough for a height-two slab. -/
theorem exists_giraudin_slab_prime (h : ℕ) (hh : 100 ≤ h) :
    ∃ q, q.Prime ∧ h^2 < q ∧ q ≤ 2*h^2 ∧ h.Coprime q ∧
      2000 * (2 * 1)^2 ≤ q := by
  have hp : 0 < h := by omega
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (h^2) (pow_ne_zero _ hp.ne')
  have hle : h ≤ h^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  refine ⟨q, hq, hlo, hhi, ?_, ?_⟩
  · rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro hd
    exact (not_le_of_gt (hle.trans_lt hlo)) (Nat.le_of_dvd hp hd)
  · calc
      2000 * (2 * 1)^2 ≤ 100^2 := by norm_num
      _ ≤ h^2 := Nat.pow_le_pow_left hh 2
      _ ≤ q := hlo.le

end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.exists_giraudin_slab_prime
#print axioms OAI.Problem355.AuxiliarySampling.Law.slab_weight_le_distinct

/- Modified by Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   The 67-digit saving and the label split permit a smaller auxiliary prime. -/
/- Modified 2026 (K68-Tuned): reduce auxiliary prime scale from r^602 to r^600
   under M ≍ r^(199/67). -/
namespace Heilbronn.Giraudin

set_option exponentiation.threshold 10000
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Auxiliary scale after using `δ = 2/67` digit tuning:
degree `2 * 401 - 199 - 3 = 600`. -/
def giraudinPrefixScale (r : ℕ) : ℕ := (4 * giraudinPrimeConstant)^134 * r^600

/-- The upper envelope for h² differs from Q by a factor at most M^67 r³.
The lower bound Q ≤ h² preserves the earlier logarithmic majorant. -/
theorem prefix_scale_bounds {r b : ℕ} (hr : 5 ≤ r)
    (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r) :
    giraudinMainModulus r b ≤ giraudinPrefixScale r ∧
    giraudinPrefixScale r ≤ giraudinMainModulus r b ^ 2 ∧
    giraudinMainModulus r b ^ 2 ≤ giraudinPrefixScale r * giraudinRowWidth r ^ 67 * r ^ 3 := by
  let C := giraudinPrimeConstant
  have hc : 2 ≤ C := by norm_num [C, giraudinPrimeConstant]
  have hr' : 0 < r := by omega
  have hlo' : C * r^3 * giraudinRoot r ≤ b := by
    rw [giraudinPrimeSearchBound_eq] at hlo
    exact hlo.le
  have hhi' : b ≤ 2 * (C * r^3 * giraudinRoot r) := by
    rw [giraudinPrimeSearchBound_eq] at hhi
    exact hhi
  have hbl : C * r^4 * giraudinRoot r ≤ r * b := calc
    _ = r * (C * r^3 * giraudinRoot r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hlo'
  have hbu : r * b ≤ 2 * C * r^4 * giraudinRoot r := calc
    _ ≤ r * (2 * (C * r^3 * giraudinRoot r)) := Nat.mul_le_mul_left _ hhi'
    _ = _ := by ring
  have hBpow_lo : C^67 * r^400 ≤ (r * b)^67 := calc
    C^67 * r^400 = C^67 * r^268 * r^132 := by ring
    _ ≤ C^67 * r^268 * giraudinRoot r ^ 67 :=
      Nat.mul_le_mul_left _ (giraudinRoot_pow_ge r)
    _ = (C * r^4 * giraudinRoot r)^67 := by ring
    _ ≤ (r * b)^67 := Nat.pow_le_pow_left hbl 67
  have hBpow_hi : (r * b)^67 ≤ (4 * C)^67 * r^400 := calc
    (r * b)^67 ≤ (2 * C * r^4 * giraudinRoot r)^67 := Nat.pow_le_pow_left hbu 67
    _ = (2 * C)^67 * r^268 * giraudinRoot r ^ 67 := by ring
    _ ≤ (2 * C)^67 * r^268 * (2^67 * r^132) :=
      Nat.mul_le_mul_left _ (giraudinRoot_pow_le (by omega))
    _ = (4 * C)^67 * r^400 := by ring
  have hMpow : r^199 ≤ giraudinRowWidth r ^ 67 := giraudinRowWidth_pow67_ge r
  change giraudinMainModulus r b ≤ (4 * C)^134 * r^600 ∧
    (4 * C)^134 * r^600 ≤ giraudinMainModulus r b ^ 2 ∧
    giraudinMainModulus r b ^ 2 ≤ (4 * C)^134 * r^600 * giraudinRowWidth r ^ 67 * r ^ 3
  refine ⟨?_, ?_, ?_⟩
  · calc
      giraudinMainModulus r b = r * (r * b)^67 := rfl
      _ ≤ r * ((4 * C)^67 * r^400) := Nat.mul_le_mul_left _ hBpow_hi
      _ = (4 * C)^67 * r^401 := by ring
      _ ≤ (4 * C)^134 * r^600 := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by omega) (by decide))
        (Nat.pow_le_pow_right hr' (by decide))
  · have h4 : 4^134 ≤ r^202 := calc
      4^134 ≤ r^134 := Nat.pow_le_pow_left (by omega : 4 ≤ r) 134
      _ ≤ r^202 := Nat.pow_le_pow_right hr' (by decide)
    calc
      (4 * C)^134 * r^600 = C^134 * 4^134 * r^600 := by ring
      _ ≤ C^134 * r^202 * r^600 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
      _ = (r * (C^67 * r^400))^2 := by ring
      _ ≤ giraudinMainModulus r b ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hBpow_lo) 2
  · calc
      giraudinMainModulus r b ^ 2 = (r * (r * b)^67)^2 := rfl
      _ ≤ (r * ((4 * C)^67 * r^400))^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hBpow_hi) 2
      _ = (4 * C)^134 * r^600 * r^199 * r^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMpow)

/-- Bertrand's interval at the prefix scale simultaneously supplies
the congruence, coprimality and slab-density requirements. -/
theorem exists_giraudin_prefix_prime {r b : ℕ} (hr : 5 ≤ r)
    (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r) :
    ∃ q, q.Prime ∧ giraudinPrefixScale r < q ∧ q ≤ 2 * giraudinPrefixScale r ∧
      (giraudinMainModulus r b < q ∧
        giraudinMainModulus r b ^ 2 ≤ q * giraudinRowWidth r ^ 67 * r ^ 3) ∧
      q ≤ 2 * giraudinMainModulus r b ^ 2 ∧
      (giraudinMainModulus r b).Coprime q ∧ 2000 * (2 * 1)^2 ≤ q := by
  obtain ⟨hl, hu, hscaled⟩ := prefix_scale_bounds hr hlo hhi
  have hr' : 0 < r := by omega
  have hc : 0 < 4 * giraudinPrimeConstant := by norm_num [giraudinPrimeConstant]
  have hw : 8000 ≤ giraudinPrefixScale r := calc
    8000 ≤ (5 : ℕ)^6 := by norm_num
    _ ≤ r^6 := Nat.pow_le_pow_left hr 6
    _ ≤ r^600 := Nat.pow_le_pow_right hr' (by decide)
    _ ≤ giraudinPrefixScale r := Nat.le_mul_of_pos_left _ (pow_pos hc 134)
  obtain ⟨q, hq, hqlo, hqhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (giraudinPrefixScale r) (by omega)
  have hhq := hl.trans_lt hqlo
  refine ⟨q, hq, hqlo, hqhi, ⟨hhq, hscaled.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqlo.le))⟩,
    hqhi.trans (Nat.mul_le_mul_left _ hu), ?_, ?_⟩
  · have hb : 0 < b := (Nat.zero_le _).trans_lt hlo
    have hh : 0 < giraudinMainModulus r b := by
      unfold giraudinMainModulus
      positivity
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro hd
    exact (not_le_of_gt hhq) (Nat.le_of_dvd hh hd)
  · exact (show 2000 * (2 * 1)^2 ≤ 8000 by norm_num).trans (hw.trans hqlo.le)

#print axioms exists_giraudin_prefix_prime
end Heilbronn.Giraudin

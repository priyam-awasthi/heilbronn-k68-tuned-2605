/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE. -/
import Submission.KernelArithmetic

/-!
For a repeated label, the first two rows are constant on the repeated pair.
An integral kernel vector for any lift therefore satisfies one congruence
in its coordinate sum and one exceptional coordinate per deterministic row.
Eliminating that exceptional coordinate forces the coordinate sum to vanish
modulo the full main modulus.
-/

namespace Heilbronn.Giraudin

open Matrix OrbitSampling
open scoped BigOperators Matrix

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

private lemma kernel_entry {r b M : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 68 → Fin M)
    (a j : Fin 3) (ha : a ≠ 2) :
    giraudinSampleResidues b x u j a =
      (prefixEval r b (positiveSourceDigits x a j) : ZMod (giraudinMainModulus r b)) := by
  change giraudinResidueMatrix (q := giraudinMainModulus r b)
    x ((r : ℤ) * (b : ℤ)) (u 0) (fun i t => u i.succ t) a j = _
  rw [giraudinResidueMatrix_apply]
  apply congrArg (Int.cast : ℤ → ZMod (giraudinMainModulus r b))
  unfold prefixEval
  apply Finset.sum_congr rfl
  intro v hv
  simp only [giraudinSampleDigits, dif_pos (Finset.mem_range.mp hv), if_neg ha]

private lemma equal_label_digits {r : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (a j i : Fin 3) (hji : x j = x i) :
    positiveSourceDigits x a j = positiveSourceDigits x a i := by
  have he : sourcePositionPolynomialMatrix r x a j =
      sourcePositionPolynomialMatrix r x a i := by
    simp only [sourcePositionPolynomialMatrix, Matrix.of_apply, hji]
  funext v
  unfold positiveSourceDigits
  rw [he]

private lemma repeated_except_one {α : Type*} (x : Fin 3 → α)
    (hrep : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2) :
    ∃ i k : Fin 3, ∀ j, j ≠ k → x j = x i := by
  rcases hrep with h | h | h
  · refine ⟨0, 2, ?_⟩
    intro j hj
    fin_cases j
    · rfl
    · exact h.symm
    · exact (hj rfl).elim
  · refine ⟨0, 1, ?_⟩
    intro j hj
    fin_cases j
    · rfl
    · exact (hj rfl).elim
    · exact h.symm
  · refine ⟨1, 0, ?_⟩
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · rfl
    · exact h.symm

private lemma kernel_row_sum (f w : Fin 3 → ℤ) (i k : Fin 3)
    (heq : ∀ j, j ≠ k → f j = f i) :
    f i * (∑ j, w j) + (f k - f i) * w k = ∑ j, f j * w j := by
  have hd : (∑ j, (f j - f i) * w j) = (f k - f i) * w k := by
    apply Fintype.sum_eq_single k
    intro j hj
    rw [heq j hj, sub_self, zero_mul]
  rw [← hd]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma kernel_row_dvd {r b M : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 68 → Fin M)
    (w : Fin 3 → ℤ)
    (hw : Matrix.transpose (giraudinSampleResidues b x u) *ᵥ
      (fun j => (w j : ZMod (giraudinMainModulus r b))) = 0)
    (i k : Fin 3) (heq : ∀ j, j ≠ k → x j = x i) (a : Fin 3) (ha : a ≠ 2) :
    (giraudinMainModulus r b : ℤ) ∣
      prefixEval r b (positiveSourceDigits x a i) * (∑ j, w j) +
      (prefixEval r b (positiveSourceDigits x a k) -
        prefixEval r b (positiveSourceDigits x a i)) * w k := by
  let f (j : Fin 3) := prefixEval r b (positiveSourceDigits x a j)
  have he : ∀ j, j ≠ k → f j = f i := by
    intro j hj
    unfold f
    rw [equal_label_digits x a j i (heq j hj)]
  change (giraudinMainModulus r b : ℤ) ∣ f i * (∑ j, w j) + (f k - f i) * w k
  rw [kernel_row_sum f w i k he]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sum]
  calc
    _ = ∑ j, giraudinSampleResidues b x u j a *
        (w j : ZMod (giraudinMainModulus r b)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Int.cast_mul, kernel_entry x u a j ha]
    _ = 0 := congrFun hw a

private theorem kernel_two_labels {r b M : ℕ} [Fact r.Prime] [Fact b.Prime]
    (hrb : r < b) (x : Fin 3 → GaloisField r 3) (hx : ∀ i, x i ≠ 0)
    (u : Fin 3 → Fin 68 → Fin M) (w : Fin 3 → ℤ)
    (hw : Matrix.transpose (giraudinSampleResidues b x u) *ᵥ
      (fun j => (w j : ZMod (giraudinMainModulus r b))) = 0)
    (i k : Fin 3) (heq : ∀ j, j ≠ k → x j = x i) (hik : x i ≠ x k) :
    (giraudinMainModulus r b : ℤ) ∣ (∑ j, w j) ∧ (r : ℤ) ^ 3 ∣ w k := by
  have hrow := kernel_row_dvd x u w hw i k heq
  have h0 : positiveSourceDigits x 0 i 0 = 1 := by
    have hval : (1 : ZMod r).val = 1 := by
      simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (Fact.out : Nat.Prime r).one_lt
    simp [positiveSourceDigits, source_first_one x i (hx i), hval]
  refine kernel_sum_and_cube hrb
    (positiveSourceDigits x 0 i) (positiveSourceDigits x 0 k)
    (positiveSourceDigits x 1 i) (positiveSourceDigits x 1 k)
    (∑ j, w j) (w k) h0 ?_ ?_
    (fun j _ => positiveSourceDigits_interval x 1 i j)
    (fun j _ => positiveSourceDigits_interval x 1 k j)
    (hrow 0 (by decide)) (hrow 1 (by decide))
  · intro v hv
    simp only [positiveSourceDigits, source_first_fixed x i k (hx i) (hx k) v hv]
  · obtain ⟨v, hv, hne⟩ := source_second_separates x i k (hx i) (hx k) hik
    refine ⟨v, hv, fun he => hne ?_⟩
    rw [← positiveSourceDigits_cast x 1 i v, ← positiveSourceDigits_cast x 1 k v, he]

/-- A source matrix with a repeated nonzero label has coordinate sum zero
modulo the main modulus on its right kernel. -/
theorem giraudin_source_kernel_sum_dvd {r b M : ℕ} [Fact r.Prime] [Fact b.Prime]
    (hrb : r < b) (x : Fin 3 → GaloisField r 3) (hx : ∀ i, x i ≠ 0)
    (u : Fin 3 → Fin 68 → Fin M)
    (hrep : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2)
    (w : Fin 3 → ℤ)
    (hw : Matrix.transpose (giraudinSampleResidues b x u) *ᵥ
      (fun j => (w j : ZMod (giraudinMainModulus r b))) = 0) :
    (giraudinMainModulus r b : ℤ) ∣ ∑ j, w j := by
  obtain ⟨i, k, heq⟩ := repeated_except_one x hrep
  have hrow := kernel_row_dvd x u w hw i k heq
  have h0 : positiveSourceDigits x 0 i 0 = 1 := by
    have hval : (1 : ZMod r).val = 1 := by
      simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (Fact.out : Nat.Prime r).one_lt
    simp [positiveSourceDigits, source_first_one x i (hx i), hval]
  by_cases hik : x i = x k
  · have hh := hrow 0 (by decide)
    rw [← equal_label_digits x 0 i k hik, sub_self, zero_mul, add_zero] at hh
    exact kernel_sum_constant hrb (positiveSourceDigits x 0 i) _ h0 hh
  · exact (kernel_two_labels hrb x hx u w hw i k heq hik).1

/-- Exactly two equal labels force divisibility in one fixed coordinate.
The distinguished coordinate depends only on the labels, so it can be
chosen before the digit strings and the primitive normal are sampled. -/
theorem kernel_dvd_except {r b M : ℕ} [Fact r.Prime] [Fact b.Prime]
    (hrb : r < b) (x : Fin 3 → GaloisField r 3) (hx : ∀ i, x i ≠ 0)
    (hrep : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2)
    (hne : ¬ (x 0 = x 1 ∧ x 0 = x 2)) :
    ∃ k : Fin 3, ∀ (u : Fin 3 → Fin 68 → Fin M) (w : Fin 3 → ℤ),
      Matrix.transpose (giraudinSampleResidues b x u) *ᵥ
        (fun j => (w j : ZMod (giraudinMainModulus r b))) = 0 →
          (r : ℤ) ^ 3 ∣ w k := by
  obtain ⟨i, k, heq⟩ := repeated_except_one x hrep
  have hik : x i ≠ x k := by
    intro hi
    have hc (j : Fin 3) : x j = x i := by
      by_cases hj : j = k
      · exact (congrArg x hj).trans hi.symm
      · exact heq j hj
    exact hne ⟨(hc 0).trans (hc 1).symm, (hc 0).trans (hc 2).symm⟩
  refine ⟨k, ?_⟩
  intro u w hw
  exact (kernel_two_labels hrb x hx u w hw i k heq hik).2

#print axioms kernel_dvd_except

/-- Pull a right kernel back to the original source matrix modulo h. -/
theorem lift_kernel_source {r b q L M : ℕ} [Fact r.Prime] [Fact b.Prime]
    [NeZero (giraudinMainModulus r b)]
    (x : Fin 3 → GaloisField r 3)
    (u : Fin 3 → Fin 68 → Fin M)
    {shift : Fin 3 → ℤ}
    {z : Fin 3 → IntegerSampling.Box (L * (giraudinMainModulus r b * q)) 3 shift}
    (hz : (fun i => IntegerSampling.residue (giraudinMainModulus r b) (z i)) ∈
      orbitFinset (MainGroup (giraudinMainModulus r b)) (giraudinSampleResidues b x u))
    (w : Fin 3 → ℤ) (hw : integralMatrix z *ᵥ w = 0) :
    Matrix.transpose (giraudinSampleResidues b x u) *ᵥ
      (fun j => (w j : ZMod (giraudinMainModulus r b))) = 0 := by
  let h := giraudinMainModulus r b
  obtain ⟨G, hG⟩ := integralMatrix_reduction_of_mem_orbit h q L shift
    (giraudinSampleResidues b x u) z hz
  have hred := (Int.castRingHom (ZMod h)).map_mulVec (integralMatrix z) w
  rw [hw] at hred
  have hk : (integralMatrix z).map (Int.cast : ℤ → ZMod h) *ᵥ
      (fun j => (w j : ZMod h)) = 0 := by
    funext j
    change (((integralMatrix z).map (Int.castRingHom (ZMod h))) *ᵥ
      ((Int.castRingHom (ZMod h)) ∘ w)) j = 0
    exact (hred j).symm.trans (map_zero (Int.castRingHom (ZMod h)))
  rw [hG, ← Matrix.mulVec_mulVec] at hk
  have hu : IsUnit G.val := (Matrix.isUnit_iff_isUnit_det G.val).mpr (by
    rw [G.prop]
    exact isUnit_one)
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [hk, Matrix.mulVec_zero]

/-- Passing to the main orbit and lifting to an integer box preserves the
coordinate-sum constraint on the right kernel. -/
theorem giraudin_lift_kernel_sum_dvd {r b q L M : ℕ} [Fact r.Prime] [Fact b.Prime]
    [NeZero (giraudinMainModulus r b)]
    (hrb : r < b) (x : Fin 3 → GaloisField r 3) (hx : ∀ i, x i ≠ 0)
    (u : Fin 3 → Fin 68 → Fin M)
    (hrep : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2)
    {shift : Fin 3 → ℤ}
    {z : Fin 3 → IntegerSampling.Box (L * (giraudinMainModulus r b * q)) 3 shift}
    (hz : (fun i => IntegerSampling.residue (giraudinMainModulus r b) (z i)) ∈
      orbitFinset (MainGroup (giraudinMainModulus r b)) (giraudinSampleResidues b x u))
    (w : Fin 3 → ℤ) (hw : integralMatrix z *ᵥ w = 0) :
    (giraudinMainModulus r b : ℤ) ∣ ∑ j, w j := by
  apply giraudin_source_kernel_sum_dvd hrb x hx u hrep w
  exact lift_kernel_source (q := q) (L := L) (shift := shift) (z := z) x u hz w hw

end

end Heilbronn.Giraudin

/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE. -/
import Submission.KernelSum
import Submission.DigitPrefix
import Submission.GiraudinPrimeOrbit
import Submission.GiraudinFixedDet
import Submission.NormalScore

/-!
For a fixed primitive normal and fixed labels, reduce the third source row
modulo b^67. One coefficient of the normal is a unit. Thus two complete
digit strings and the final digit of the remaining string determine all
three strings, provided the normal belongs to the source kernel.
-/

namespace Heilbronn.Giraudin

open Matrix OAI.Problem355 OAI.Problem355.PrimitiveNormal
open scoped BigOperators Matrix

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

private lemma kernel_unit_index {b : ℕ} [Fact b.Prime] (x : Fin 3 → ℤ)
    (hx : PrimitiveNormal.IsPrimitive x) :
    ∃ i : Fin 3, IsUnit (x i : ZMod (b ^ 67)) := by
  obtain ⟨i, hi⟩ : ∃ i, (x i : ZMod b) ≠ 0 := by
    by_contra! h
    obtain ⟨y, hy⟩ := (PrimitiveNormal.isPrimitive_iff_exists_dot_eq_one x).mp hx
    have hc : (∑ j, (x j : ZMod b) * (y j : ZMod b)) = 1 := by
      simpa only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_one] using
        congrArg (fun n : ℤ => (n : ZMod b)) hy
    simp [h] at hc
  refine ⟨i, ?_⟩
  apply (PrimePowerGL.prime_power_reflects_units b 67 (Fact.out : b.Prime)
    (by decide) (x i : ZMod (b ^ 67))).mp
  rw [map_intCast, isUnit_iff_ne_zero]
  exact hi

private lemma kernel_third_sum {r b M : ℕ} [Fact r.Prime] [Fact b.Prime]
    (z : Fin 3 → GaloisField r 3) (x : Fin 3 → ℤ) (u : Fin 3 → Fin 68 → Fin M)
    (hu : Matrix.transpose (giraudinSampleResidues b z u) *ᵥ
      (fun i => (x i : ZMod (giraudinMainModulus r b))) = 0) :
    (∑ j, (giraudinSampleIntegerMatrix z ((r : ℤ) * b) u 2 j : ZMod (b ^ 67)) *
      (x j : ZMod (b ^ 67))) = 0 := by
  have hd : b ^ 67 ∣ giraudinMainModulus r b := by
    rw [giraudinMainModulus, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hr : (∑ j, (giraudinSampleIntegerMatrix z ((r : ℤ) * b) u 2 j :
      ZMod (giraudinMainModulus r b)) * (x j : ZMod (giraudinMainModulus r b))) = 0 :=
    congrFun hu 2
  let S : ℤ := ∑ j, giraudinSampleIntegerMatrix z ((r : ℤ) * b) u 2 j * x j
  have hs : (S : ZMod (giraudinMainModulus r b)) = 0 := by
    simpa only [S, Int.cast_sum, Int.cast_mul] using hr
  have hdiv : ((b ^ 67 : ℕ) : ℤ) ∣ S :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hd)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd S _).mp hs)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd S (b ^ 67)).mpr hdiv
  simpa only [S, Int.cast_sum, Int.cast_mul] using he

private lemma kernel_digits_unique {r b M : ℕ} [Fact r.Prime] [Fact b.Prime]
    (hwidth : r * M < b) (z : Fin 3 → GaloisField r 3) (x : Fin 3 → ℤ)
    (i : Fin 3) (hi : IsUnit (x i : ZMod (b ^ 67)))
    (u v : Fin 3 → Fin 68 → Fin M)
    (hu : Matrix.transpose (giraudinSampleResidues b z u) *ᵥ
      (fun j => (x j : ZMod (giraudinMainModulus r b))) = 0)
    (hv : Matrix.transpose (giraudinSampleResidues b z v) *ᵥ
      (fun j => (x j : ZMod (giraudinMainModulus r b))) = 0)
    (heq : ∀ j, j ≠ i → u j = v j) (hlast : u i 67 = v i 67) : u = v := by
  let f (w : Fin 3 → Fin 68 → Fin M) (j : Fin 3) :=
    (giraudinSampleIntegerMatrix z ((r : ℤ) * b) w 2 j : ZMod (b ^ 67)) *
      (x j : ZMod (b ^ 67))
  have hsingle : (∑ j, (f u j - f v j)) = f u i - f v i := by
    apply Fintype.sum_eq_single i
    intro j hj
    unfold f
    rw [sample_third_eq_of_row_eq (b := b) z j u v (heq j hj), sub_self]
  have hfu : (∑ j, f u j) = 0 := kernel_third_sum z x u hu
  have hfv : (∑ j, f v j) = 0 := kernel_third_sum z x v hv
  rw [Finset.sum_sub_distrib, hfu, hfv, sub_self] at hsingle
  have h : f u i = f v i := sub_eq_zero.mp hsingle.symm
  funext j
  by_cases hj : j = i
  · subst j
    refine sample_third_eq_of_last (b := b) z i hwidth u v ?_ hlast
    unfold f at h
    exact hi.mul_right_cancel h
  · exact heq j hj

/-- At most M^137 of the M^204 digit arrays can have a given primitive normal. -/
theorem kernel_digit_sum_le {r b M : ℕ} [Fact r.Prime] [Fact b.Prime]
    (hwidth : r * M < b) (z : Fin 3 → GaloisField r 3) (x : Fin 3 → ℤ)
    (hx : PrimitiveNormal.IsPrimitive x) :
    (∑ u : Fin 3 → Fin 68 → Fin M,
      if Matrix.transpose (giraudinSampleResidues b z u) *ᵥ
        (fun i => (x i : ZMod (giraudinMainModulus r b))) = 0
      then (1 : ℝ) else 0) ≤ (M : ℝ)^137 := by
  classical
  obtain ⟨i, hi⟩ := kernel_unit_index (b := b) x hx
  let T := (Finset.univ : Finset (Fin 3)).erase i
  have ht : T.card = 2 := by
    unfold T
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let S := Finset.univ.filter (fun u : Fin 3 → Fin 68 → Fin M =>
    Matrix.transpose (giraudinSampleResidues b z u) *ᵥ
      (fun j => (x j : ZMod (giraudinMainModulus r b))) = 0)
  let F : ↥S → (↥T → Fin 68 → Fin M) × Fin M :=
    fun u => (fun j => u.val j.val, u.val i 67)
  have hF : Function.Injective F := by
    intro a c h
    have hrest : (fun j : ↥T => a.val j.val) = (fun j : ↥T => c.val j.val) :=
      congrArg Prod.fst h
    apply Subtype.ext
    refine kernel_digits_unique hwidth z x i hi a.val c.val
      (Finset.mem_filter.mp a.property).2 (Finset.mem_filter.mp c.property).2 ?_
      (congrArg Prod.snd h)
    intro j hj
    exact congrFun hrest ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
  have hc := Fintype.card_le_of_injective F hF
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ht] at hc
  rw [← pow_mul, ← pow_succ] at hc
  have hs : S.card ≤ M ^ 137 := hc
  rw [Finset.sum_boole]
  change (S.card : ℝ) ≤ (M : ℝ)^137
  exact_mod_cast hs

/-- Uniform probability bound for the source kernel at a fixed normal. -/
theorem kernel_digit_average_le {r b M : ℕ} [Fact r.Prime] [Fact b.Prime]
    (hM : 0 < M) (hwidth : r * M < b)
    (z : Fin 3 → GaloisField r 3) (x : Fin 3 → ℤ)
    (hx : PrimitiveNormal.IsPrimitive x) :
    1 / (M : ℝ)^204 * (∑ u : Fin 3 → Fin 68 → Fin M,
      if Matrix.transpose (giraudinSampleResidues b z u) *ᵥ
        (fun i => (x i : ZMod (giraudinMainModulus r b))) = 0
      then (1 : ℝ) else 0) ≤ 1 / (M : ℝ)^67 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  calc
    _ ≤ 1 / (M : ℝ)^204 * (M : ℝ)^137 :=
      mul_le_mul_of_nonneg_left (kernel_digit_sum_le hwidth z x hx) (by positivity)
    _ = _ := by
      rw [show (M : ℝ)^204 = (M : ℝ)^67 * (M : ℝ)^137 from pow_add (M : ℝ) 67 137]
      field_simp

/-- Right-kernel condition on the source before applying the common matrix. -/
def kernelPred {r M : ℕ} [Fact r.Prime] (b : ℕ) (z : Fin 3 → GaloisField r 3)
    (u : Fin 3 → Fin 68 → Fin M) (x : Fin 3 → ℤ) : Prop :=
  Matrix.transpose (giraudinSampleResidues b z u) *ᵥ
    (fun i => (x i : ZMod (giraudinMainModulus r b))) = 0

open scoped Classical in
private theorem kernel_point_score_le {r b M : ℕ} [Fact r.Prime] [Fact b.Prime]
    (hM : 0 < M) (hwidth : r * M < b) (q N : ℕ)
    (z : Fin 3 → GaloisField r 3) (x : Fin 3 → ℤ) (hx : PrimitiveNormal.IsPrimitive x) :
    (∑ u : Fin 3 → Fin 68 → Fin M,
      (1 / (M : ℝ)^204) * (if kernelPred b z u x then score q N x else 0)) ≤
      (1 / (M : ℝ)^67) * score q N x := by
  classical
  calc
    _ = (1 / (M : ℝ)^204 * (∑ u : Fin 3 → Fin 68 → Fin M,
        if Matrix.transpose (giraudinSampleResidues b z u) *ᵥ
          (fun i => (x i : ZMod (giraudinMainModulus r b))) = 0
        then (1 : ℝ) else 0)) * score q N x := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : kernelPred b z u x
      · have h' := h
        unfold kernelPred at h'
        simp only [if_pos h, if_pos h', mul_one]
      · have h' := h
        unfold kernelPred at h'
        simp only [if_neg h, if_neg h', mul_zero, zero_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (kernel_digit_average_le hM hwidth z x hx) (score_nonneg q N x)

/-- Average at fixed normal first. The resulting factor M⁻⁶⁷ multiplies
the total geometric score over the deterministic box of primitive normals. -/
theorem kernel_score_average_le {r b M q N : ℕ} [Fact r.Prime] [Fact b.Prime]
    (hM : 0 < M) (hwidth : r * M < b) (hq : 0 < q) (hN : 1 ≤ N)
    (z : Fin 3 → GaloisField r 3) :
    (∑ u : Fin 3 → Fin 68 → Fin M,
      (1 / (M : ℝ)^204) * scoreSum q N (kernelPred b z u)) ≤
      (1 / (M : ℝ)^67) * (scoreConstant * Real.log (4 * (N : ℝ))) := by
  classical
  calc
    _ = ∑ x ∈ normalBox (2 * N), ∑ u : Fin 3 → Fin 68 → Fin M,
        (1 / (M : ℝ)^204) * (if kernelPred b z u x then score q N x else 0) := by
      simp_rw [scoreSum_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ (1 / (M : ℝ)^67) * (∑ x ∈ normalBox (2 * N), score q N x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x hx
      exact kernel_point_score_le hM hwidth q N z x ((mem_normalBox _ x).mp hx).1
    _ ≤ _ := mul_le_mul_of_nonneg_left (score_total q N hq hN) (by positivity)

/-- If a source condition always forces a prescribed coordinate to be
divisible by r^3, only that restricted score is needed. The restriction
is uniform in the digits, so it remains after the order of summation changes. -/
theorem kernel_score_average_le_dvd {r b M q N : ℕ}
    [Fact r.Prime] [Fact b.Prime] [Fact q.Prime]
    (hM : 0 < M) (hwidth : r * M < b) (hq : 0 < q) (hN : 1 ≤ N)
    (z : Fin 3 → GaloisField r 3) (hrq : r < q) (k : Fin 3)
    (hdvd : ∀ (u : Fin 3 → Fin 68 → Fin M) (x : Fin 3 → ℤ),
      kernelPred b z u x → (r : ℤ)^3 ∣ x k) :
    (∑ u : Fin 3 → Fin 68 → Fin M,
      (1 / (M : ℝ)^204) * scoreSum q N (kernelPred b z u)) ≤
      (1 / (M : ℝ)^67) * (scoreConstant * Real.log (4 * (N : ℝ)) / (r : ℝ)^3) := by
  classical
  calc
    _ = ∑ x ∈ normalBox (2 * N), ∑ u : Fin 3 → Fin 68 → Fin M,
        (1 / (M : ℝ)^204) * (if kernelPred b z u x then score q N x else 0) := by
      simp_rw [scoreSum_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ (1 / (M : ℝ)^67) * (∑ x ∈ normalBox (2 * N),
        if (r : ℤ)^3 ∣ x k then score q N x else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x hx
      by_cases h : (r : ℤ)^3 ∣ x k
      · rw [if_pos h]
        exact kernel_point_score_le hM hwidth q N z x ((mem_normalBox _ x).mp hx).1
      · have ho : ∀ u : Fin 3 → Fin 68 → Fin M, ¬kernelPred b z u x :=
          fun u hu => h (hdvd u x hu)
        simp [h, ho]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (score_total_dvd q N r (Fact.out : r.Prime).pos hrq hN k) (by positivity)

end

end Heilbronn.Giraudin

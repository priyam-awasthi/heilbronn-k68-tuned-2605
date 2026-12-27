/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified by Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Charge the non-affine cases to a weighted count of admissible primitive normals. -/
import Submission.GiraudinCompositeMoment
import Submission.GiraudinFixedDet
import Submission.GiraudinZeroCount
import Submission.GiraudinSlabBounds

/-! Proposition 5.1 for the actual two-prime modulus and slab sampling law. -/
namespace Heilbronn.Giraudin

noncomputable section

open Matrix OAI.Problem355 OrbitSampling LiftingProbability PrimitiveNormal
open scoped BigOperators Matrix

set_option exponentiation.threshold 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

private theorem coordinate_abs_le (x : Fin 3 → ℤ) (i : Fin 3) :
    |(x i : ℝ)| ≤ ‖toEuclidean x‖ := by
  change ‖(toEuclidean x).ofLp i‖ ≤ ‖toEuclidean x‖
  exact PiLp.norm_apply_le _ _

/-- Short integer kernels are incompatible with affine independence.
A congruence from the two deterministic rows gives divisibility by h.
Below h/4 in norm this congruence is an exact affine relation. -/
private theorem short_affine_impossible {h q : ℕ} [Fact q.Prime]
    (hh : 1 ≤ h) (hhq : h < q)
    (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ)
    (hx : x ≠ 0) (hker : A *ᵥ x = 0)
    (hs : (h : ℤ) ∣ ∑ i, x i)
    (hai : AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col) :
    (h : ℝ) < 4 * ‖toEuclidean x‖ := by
  by_contra! hsmall
  have hhR : (0 : ℝ) < h := by exact_mod_cast (show 0 < h from hh)
  have hsumR : |∑ i, (x i : ℝ)| < (h : ℝ) := by
    calc
      _ ≤ ∑ i, |(x i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, ‖toEuclidean x‖ :=
        Finset.sum_le_sum (fun i _ => coordinate_abs_le x i)
      _ < _ := by
        rw [Fin.sum_univ_three]
        linarith
  have hzero : (∑ i, x i) = 0 := by
    by_contra hn
    have hu : (h : ℤ) ≤ |∑ i, x i| := Int.le_abs_of_dvd hn hs
    have hl₀ : ((h : ℤ) : ℝ) ≤ ((|∑ i, x i| : ℤ) : ℝ) :=
      Int.cast_le.mpr hu
    have hl : (h : ℝ) ≤ |∑ i, (x i : ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sum] using hl₀
    exact (not_lt_of_ge hl) hsumR
  have hshort (i : Fin 3) : |x i| < (q : ℤ) := by
    have hb : |(x i : ℝ)| < (q : ℝ) := by
      have hc : (h : ℝ) < q := by exact_mod_cast hhq
      linarith [coordinate_abs_le x i]
    exact_mod_cast hb
  apply ShortRelations.mulVec_ne_zero_of_sum_eq_zero
    (A := A.map (Int.castRingHom (ZMod q))) hai hzero hshort hx
  have hred := (Int.castRingHom (ZMod q)).map_mulVec A x
  rw [hker] at hred
  funext i
  change ((A.map (Int.castRingHom (ZMod q))) *ᵥ
    ((Int.castRingHom (ZMod q)) ∘ x)) i = 0
  exact (hred i).symm.trans (map_zero (Int.castRingHom (ZMod q)))

/-- Uniform composite row data for the two Smith forms in the construction. -/
def compositeRowData {r B₂ : ℕ} (hr : r.Prime) (hB : B₂.Prime) (hrB : r ≠ B₂)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (a : PrimePowerData r 68 (Matrix.transpose (matrixColumnResidues (r ^ 68) A)))
    (b : PrimePowerData B₂ 67 (Matrix.transpose (matrixColumnResidues (B₂ ^ 67) A))) :
    ZeroDeterminantCount.RowData := by
  let E := r ^ a.e * B₂ ^ b.e
  let P := r ^ a.b * B₂ ^ b.b
  let h := giraudinMainModulus r B₂
  have he : 0 < E := Nat.mul_pos (pow_pos hr.pos _) (pow_pos hB.pos _)
  have hp : 0 < P := Nat.mul_pos (pow_pos hr.pos _) (pow_pos hB.pos _)
  have heh : E ≤ h := by
    dsimp [h]
    rw [giraudin_main_modulus_factor]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hr.pos a.e_le_k)
      (Nat.pow_le_pow_right hB.pos b.e_le_k)
  refine ⟨h, E, P * E, (rowLatticeAt h A).toIntSubmodule, he.trans_le heh, he,
    Nat.mul_pos hp he, heh, giraudin_rowLattice_multiple hr hB hrB A a b,
    giraudin_rowLattice_index hr hB hrB A a b, ?_, ?_⟩
  · have h₁ : (E : ℝ) ≤ h := by exact_mod_cast heh
    have h₂ : (E : ℝ) ≤ ((P * E : ℕ) : ℝ) := by
      exact_mod_cast (show E ≤ P * E from by simpa only [one_mul] using Nat.mul_le_mul_right E (show 1 ≤ P from hp))
    calc
      (E : ℝ)^3 = (E : ℝ) * (E : ℝ)^2 := by ring
      _ ≤ ((P * E : ℕ) : ℝ) * (h : ℝ)^2 := by gcongr
  · intro T R hER hnorm hprimitive
    have hb (x : Fin 3 → ℤ) (hx : x ∈ T) (i : Fin 3) :
        -(↑(2 * R) : ℤ) ≤ x i ∧ x i ≤ ↑(2 * R) := by
      have hh := abs_le.mp ((coordinate_abs_le x i).trans (hnorm x hx).le)
      exact_mod_cast hh
    have hm := composite_pairing_moment hr hB hrB A a b T (2 * R) hER hb
      (fun x hx => (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx))
    change (∑ x ∈ T, (PairingDivisor.pairingDivisor (rowLatticeAt h A) x : ℝ)^3) ≤
      2048 * (R : ℝ)^3 * ((P * E : ℕ) : ℝ)
    dsimp [h, P, E]
    rw [giraudin_main_modulus_factor]
    convert hm using 1
    push_cast
    ring

private theorem le_log_square {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) / Real.log 2 ≤
      (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlower : Real.log (2 : ℝ) ≤ Real.log (2 * N) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hratio : 1 ≤ Real.log (2 * N) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by simpa using hlower)
  have hscale : 4 * N ≤ (2 * N) ^ 2 := by nlinarith
  have h : Real.log (4 * N) ≤ 2 * Real.log (2 * N) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hscale
  calc
    _ ≤ (2 * Real.log (2 * N)) / Real.log 2 := div_le_div_of_nonneg_right h hlog2.le
    _ = 2 * (Real.log (2 * N) / Real.log 2) := by ring
    _ ≤ 2 * (Real.log (2 * N) / Real.log 2) ^ 2 := by nlinarith
    _ = _ := by ring

/-- Total mass available to the weighted primitive normals in the box. -/
def normalBudget (N : ℕ) : ℝ := scoreConstant * Real.log (4 * (N : ℝ))

theorem normalBudget_pos {N : ℕ} (hN : 1 ≤ N) : 0 < normalBudget N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact mul_pos scoreConstant_pos (Real.log_pos (by linarith))

/-- Charge the kernel condition before taking the expectation over source digits.
The logarithmic normal budget is paid by the second log in the final bound. -/
def normalLoss (h q N : ℕ) (P : (Fin 3 → ℤ) → Prop) : ℝ :=
  ((h : ℝ)^2 / ((q : ℝ) * normalBudget N)) * scoreSum q N P

theorem normalLoss_nonneg {h q N : ℕ} (hN : 1 ≤ N) (P : (Fin 3 → ℤ) → Prop) :
    0 ≤ normalLoss h q N P := by
  exact mul_nonneg (div_nonneg (sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (normalBudget_pos hN).le)) (scoreSum_nonneg _ _ _)

/-- The factor 1 + loss/D keeps the first Smith divisor out of the loss term. -/
def normalFactor (h q N : ℕ) (P : (Fin 3 → ℤ) → Prop) (D : ℝ) : ℝ :=
  1 + normalLoss h q N P / D

theorem normalFactor_one {h q N : ℕ} (hN : 1 ≤ N) (P : (Fin 3 → ℤ) → Prop)
    {D : ℝ} (hD : 0 < D) : 1 ≤ normalFactor h q N P D :=
  le_add_of_nonneg_right (div_nonneg (normalLoss_nonneg hN P) hD.le)

private theorem normalFactor_controls {h q N : ℕ} {D E : ℝ} (hN : 1 ≤ N) (hq : 0 < q)
    (P : (Fin 3 → ℤ) → Prop) (hD : 0 < D) (hE : 0 < E) (he : E ≤ (h : ℝ)) :
    E^3 * scoreSum q N P ≤ D * E * (q : ℝ) * ((1 + normalBudget N) * normalFactor h q N P D) := by
  have hb := normalBudget_pos hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : 0 ≤ normalLoss h q N P := normalLoss_nonneg hN P
  have hs := scoreSum_nonneg q N P
  calc
    _ = E * E^2 * scoreSum q N P := by ring
    _ ≤ E * (h : ℝ)^2 * scoreSum q N P := by gcongr
    _ = D * E * (q : ℝ) * (normalBudget N * (normalLoss h q N P / D)) := by
      unfold normalLoss
      field_simp <;> ring
    _ ≤ D * E * (q : ℝ) * ((1 + normalBudget N) * normalFactor h q N P D) := by
      have ha : normalBudget N ≤ 1 + normalBudget N := le_add_of_nonneg_left zero_le_one
      have hc : normalLoss h q N P / D ≤ normalFactor h q N P D :=
        le_add_of_nonneg_left zero_le_one
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul ha hc (by positivity) (by positivity)) (by positivity)

def normalLogConstant : ℝ :=
  2 / (Real.log 2)^2 + 4 * scoreConstant / Real.log 2

theorem normalLogConstant_nonneg : 0 ≤ normalLogConstant := by
  have := scoreConstant_pos
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold normalLogConstant
  positivity

private theorem normal_log_bound {N : ℕ} (hN : 1 ≤ N) :
    Real.log (4 * (N : ℝ)) / Real.log 2 * (1 + normalBudget N) ≤
      normalLogConstant * (Real.log (2 * (N : ℝ)))^2 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hc := scoreConstant_pos
  have h4 : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hscale : 4 * (N : ℝ) ≤ (2 * (N : ℝ))^2 := by nlinarith
  have h : Real.log (4 * (N : ℝ)) ≤ 2 * Real.log (2 * (N : ℝ)) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hscale
  calc
    _ = Real.log (4 * (N : ℝ)) / Real.log 2 +
        (scoreConstant / Real.log 2) * (Real.log (4 * (N : ℝ)))^2 := by
      unfold normalBudget
      ring
    _ ≤ 2 / (Real.log 2)^2 * (Real.log (2 * (N : ℝ)))^2 +
        (scoreConstant / Real.log 2) * (2 * Real.log (2 * (N : ℝ)))^2 := by
      apply add_le_add (le_log_square hn)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h 2) (by positivity)
    _ = _ := by unfold normalLogConstant; ring

/-- Weight for the column residues modulo the auxiliary prime. -/
def slabMatrixWeight {q : ℕ} [Fact q.Prime] (aux : AuxiliarySampling.Law q (2 * 1))
    (A : Matrix (Fin 3) (Fin 3) ℤ) : ℝ :=
  auxiliaryWeight q aux.size aux.weight aux.sets (A.map (Int.castRingHom (ZMod q))).col

/-- The constant combines the two independent determinant cases. -/
def fibreConstant : ℝ :=
  normalLogConstant * ZeroGlobalCount.countConstant 8 (2 * 8000^2) (4 * 8000) +
    8 * (FixedDetReduction.anisotropicConstant * 1000^6 * 144) * 3^2 * 4^6

theorem fibreConstant_nonneg : 0 ≤ fibreConstant := by
  unfold fibreConstant
  have hz := ZeroGlobalCount.countConstant_nonneg (Ca := 8) (Cg := 2 * 8000^2)
    (Cd := 4 * 8000) (by norm_num) (by norm_num) (by norm_num)
  have hn := FixedDetReduction.anisotropicConstant_pos.le
  have hc := normalLogConstant_nonneg
  positivity

/-- The extra moment contributes at most 33/r³ on top of the original 33/r³. -/
def slabCountConstant : ℝ := 2 * fibreConstant

theorem slabCountConstant_nonneg : 0 ≤ slabCountConstant :=
  mul_nonneg (by norm_num) fibreConstant_nonneg

/-- Fixed-determinant weighted count, including the singular fibre with distinct projections. -/
theorem slab_fixed_det_count {r B₂ q N : ℕ} (hr : r.Prime) (hB : B₂.Prime) (hrB : r ≠ B₂)
    [Fact q.Prime] (hN : 1 ≤ N)
    (hparam : giraudinMainModulus r B₂ < q)
    (P : (Fin 3 → ℤ) → Prop)
    (A₀ : Matrix (Fin 3) (Fin 3) ℤ)
    (a : PrimePowerData r 68 (Matrix.transpose (matrixColumnResidues (r ^ 68) A₀)))
    (b : PrimePowerData B₂ 67 (Matrix.transpose (matrixColumnResidues (B₂ ^ 67) A₀)))
    (aux : AuxiliarySampling.Law q (2 * 1))
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ)) (t : ℤ) (ht : |t| < (q : ℤ))
    (hdet : ∀ A ∈ S, A.det = t)
    (hsums : ∀ A ∈ S, ∀ x : Fin 3 → ℤ, A *ᵥ x = 0 →
      (giraudinMainModulus r B₂ : ℤ) ∣ ∑ i, x i)
    (hP : ∀ A ∈ S, ∀ x : Fin 3 → ℤ, A *ᵥ x = 0 → P x)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ rowLatticeAt (giraudinMainModulus r B₂) A₀)
    (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ ((2 * N : ℕ) : ℤ)) :
    (∑ A ∈ S, slabMatrixWeight aux A) ≤
      (fibreConstant * normalFactor (giraudinMainModulus r B₂) q N P
        ((r ^ a.b * B₂ ^ b.b : ℕ) : ℝ)) * (Real.log (2 * (N : ℝ)))^2 * (N : ℝ)^6 /
        ((((r ^ a.b * B₂ ^ b.b) * (r ^ a.e * B₂ ^ b.e) : ℕ) : ℝ))^2 := by
  let D := compositeRowData hr hB hrB A₀ a b
  let X : ℝ := ((r ^ a.b * B₂ ^ b.b : ℕ) : ℝ)
  let F := normalFactor D.h q N P X
  have hX : 0 < X := by
    have hrp := hr.pos
    have hb := hB.pos
    unfold X
    positivity
  have hF : 1 ≤ F := normalFactor_one hN P hX
  have hF0 : 0 ≤ F := zero_le_one.trans hF
  change (∑ A ∈ S, slabMatrixWeight aux A) ≤
    (fibreConstant * F) * (Real.log (2 * (N : ℝ)))^2 * (N : ℝ)^6 / (D.I : ℝ)^2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hI : (0 : ℝ) < D.I := by exact_mod_cast D.I_pos
  let C₀ := ZeroGlobalCount.countConstant 8 (2 * 8000^2) (4 * 8000)
  let C₁ : ℝ := FixedDetReduction.anisotropicConstant * 1000^6 * 144
  have hC₀ : 0 ≤ C₀ := ZeroGlobalCount.countConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg FixedDetReduction.anisotropicConstant_pos.le (by norm_num)) (by norm_num)
  have hzconst : normalLogConstant * C₀ ≤ fibreConstant := by
    change _ ≤ _ + 8 * C₁ * (3:ℝ)^2 * 4^6
    exact le_add_of_nonneg_right (by positivity)
  have hnconst : 8 * C₁ * (3:ℝ)^2 * 4^6 ≤ fibreConstant := by
    change _ ≤ normalLogConstant * C₀ + _
    have := normalLogConstant_nonneg
    exact le_add_of_nonneg_left (by positivity)
  by_cases ht₀ : t = 0
  · have hq' : D.E < q := lt_of_le_of_lt D.E_le_h hparam
    have hEq : IsUnit (D.E : ZMod q) := by
      rw [isUnit_iff_ne_zero, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt D.E_pos hq'
    have hb := normalBudget_pos hN
    have hA : 1 ≤ (1 + normalBudget N) * F := by
      exact hF.trans (le_mul_of_one_le_left hF0 (le_add_of_nonneg_right hb.le))
    have hi : (D.I : ℝ) = X * (D.E : ℝ) := by
      change (((r ^ a.b * B₂ ^ b.b) * (r ^ a.e * B₂ ^ b.e) : ℕ) : ℝ) = _
      exact Nat.cast_mul _ _
    have he : (D.E : ℝ) ≤ (D.h : ℝ) := by exact_mod_cast D.E_le_h
    have hsc : (D.E : ℝ)^3 * scoreSum q N P ≤
        (D.I : ℝ) * (q : ℝ) * ((1 + normalBudget N) * F) := by
      rw [hi]
      exact normalFactor_controls hN (Fact.out : q.Prime).pos P hX
        (by exact_mod_cast D.E_pos) he
    have hzero := ZeroGlobalCount.weighted_count_le_log D q N hN hEq P
      ((1 + normalBudget N) * F) hA hsc S hP
      (slabMatrixWeight aux) 8 (2 * 8000^2) (4 * 8000) (by norm_num) (by norm_num) (by norm_num)
      (fun A _ => Sampling.auxiliaryWeight_nonneg q aux.size aux.weight aux.sets aux.weight_nonneg _)
      (fun A hA => (hdet A hA).trans ht₀) hrows hheight hproj hbound
      (fun A _ hweights => by
        obtain ⟨ω, hw⟩ := aux.exists_outcome_of_weight_pos
          (A.map (Int.castRingHom (ZMod q))).col hweights
        exact ⟨aux.sets ω, aux.isCap ω, hw⟩)
      (fun A _ hAI => aux.weight_le_eight _ hAI)
      (fun A _ => by
        simpa only [slabMatrixWeight, Nat.cast_one, one_pow, mul_one] using
          (AuxiliarySampling.Law.slab_weight_le_all (h := 1) aux
            (A.map (Int.castRingHom (ZMod q))).col))
      (fun A _ hd => by
        simpa only [slabMatrixWeight, Nat.cast_one, one_pow, mul_one] using
          (AuxiliarySampling.Law.slab_weight_le_distinct (h := 1) aux
            (A.map (Int.castRingHom (ZMod q))).col hd))
      (fun A hA x hx hxker hAI _ =>
        short_affine_impossible D.h_one hparam A x hx.ne_zero hxker (hsums A hA x hxker) hAI)
    calc
      _ ≤ C₀ * (N : ℝ)^6 / (D.I : ℝ)^2 * (Real.log (4 * (N : ℝ)) / Real.log 2) *
          ((1 + normalBudget N) * F) := hzero
      _ = C₀ * (N : ℝ)^6 / (D.I : ℝ)^2 * F *
          (Real.log (4 * (N : ℝ)) / Real.log 2 * (1 + normalBudget N)) := by ring
      _ ≤ C₀ * (N : ℝ)^6 / (D.I : ℝ)^2 * F *
          (normalLogConstant * (Real.log (2 * (N : ℝ)))^2) :=
        mul_le_mul_of_nonneg_left (normal_log_bound hN) (by positivity)
      _ = ((normalLogConstant * C₀) * F) * (Real.log (2 * (N : ℝ)))^2 *
          (N : ℝ)^6 / (D.I : ℝ)^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hzconst hF0) (sq_nonneg _))
          (by positivity)) (sq_nonneg _)
  · have : NeZero D.h := ⟨Nat.ne_of_gt D.h_one⟩
    have hnF : 8 * C₁ * (3 : ℝ)^2 * 4^6 ≤ fibreConstant * F :=
      hnconst.trans (le_mul_of_one_le_right fibreConstant_nonneg hF)
    have hnorm : ∀ A ∈ S, ∀ i, ‖IntegralPlaneLattice.castVec (A i)‖ ≤ 4 * (N : ℝ) := by
      intro A hA i
      have hcoord (j : Fin 3) : |IntegralPlaneLattice.castVec (A i) j| ≤ 2 * (N : ℝ) := by
        change |(A i j : ℝ)| ≤ _
        have hcast : (↑|A i j| : ℝ) ≤ (↑(((2 * N : ℕ) : ℤ)) : ℝ) :=
          Int.cast_le.mpr (hbound A hA i j)
        simpa only [Int.cast_abs, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
          Nat.cast_mul, Nat.cast_ofNat] using hcast
      have hl := LatticeCoordinates.euclidean_norm_le_of_coord_bound
        (IntegralPlaneLattice.castVec (A i)) (2 * (N : ℝ)) (by positivity) hcoord
      simp only [Fintype.card_fin, Nat.cast_ofNat] at hl
      exact hl.trans (by
        have hs : Real.sqrt (3 : ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
        nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 2 * (N : ℝ) by positivity)])
    have hc := RowLatticeFixedDet.card_le D.h (A₀.map (Int.castRingHom (ZMod D.h)))
      (4 * (N : ℝ)) (by linarith) S hrows hnorm t ht₀ hdet
    have hidx : (rowLatticeAt D.h A₀).index = D.I := D.index_eq
    rw [show RowLattice.integerRowLattice D.h (A₀.map (Int.castRingHom (ZMod D.h))) =
      rowLatticeAt D.h A₀ from rfl, hidx] at hc
    have hlog : Real.log (2 * (4 * (N : ℝ))) ≤ 3 * Real.log (2 * (N : ℝ)) := by
      have hs : 2 * (4 * (N : ℝ)) ≤ (2 * (N : ℝ))^3 := by nlinarith [sq_nonneg ((N : ℝ) - 1), mul_nonneg (sub_nonneg.mpr hNr) (sq_nonneg (N : ℝ))]
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hs
    calc
      (∑ A ∈ S, slabMatrixWeight aux A) ≤ ∑ _A ∈ S, (8 : ℝ) := by
        apply Finset.sum_le_sum
        intro A hA
        apply aux.weight_le_eight
        exact SmallDeterminantWeight.affineIndependent_columns A ((hdet A hA).symm ▸ ht₀)
          (by rwa [hdet A hA])
      _ = 8 * (S.card : ℝ) := by simp [mul_comm]
      _ ≤ 8 * (C₁ * Real.log (2 * (4 * (N : ℝ)))^2 * (4 * (N : ℝ))^6 / (D.I : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hc (by norm_num)
      _ ≤ 8 * (C₁ * (3 * Real.log (2 * (N : ℝ)))^2 * (4 * (N : ℝ))^6 / (D.I : ℝ)^2) := by
        have hh : 1 ≤ 2 * (4 * (N : ℝ)) := by linarith
        gcongr
        exact Real.log_nonneg hh
      _ = (8 * C₁ * 3^2 * 4^6) * (Real.log (2 * (N : ℝ)))^2 * (N : ℝ)^6 /
          (D.I : ℝ)^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnF (sq_nonneg _)) (by positivity)) (sq_nonneg _)

#print axioms slab_fixed_det_count

end
end Heilbronn.Giraudin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
